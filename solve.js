// A faster drop-in for makefun-diff 1.0.0 (MIT, make.fun's own code, derived from
// jsdiff 9.0.0): run(input) returns exactly makefun-diff's patch of { old, new },
// as one JSON string, for every input. Written from the rule in the house
// baseline's vendor/makefun-diff/index.js header, not by copying its code.
//
// Speed comes from three changes over the reference:
//  1. Lines are interned once to small integer ids, so the search compares ints.
//  2. Myers's greedy search runs on flat Int32Array V-rows (no path objects, no
//     linked-list components, no allocation per step); the rows are kept, so the
//     exact edit script is recovered by backtracking.
//  3. The patch is built from the recovered runs with plain loops.
//
// The search reproduces the reference's choices exactly: the common prefix, then
// the common suffix, then Myers's greedy search from the first lines, keeping on
// each diagonal the path furthest into the old text, taking the deletion when a
// deletion and an insertion reach the same point, never moving past either text's
// end, pruning no edge diagonal, and following every run of equal lines as far as
// it goes; the first path to reach both ends is the script.

/** The patch's first word. */
export const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
export const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/**
 * Myers's greedy search over the id arrays a (length n) and b (length m).
 * Returns { D, K }: (D, K) is the first (d, k) whose snake reaches both ends.
 * The furthest-x rows are kept in a module-level flat buffer, row d at offset
 * d*d, entry j (diagonal k = 2j - d) at d*d + j, so backtrack can recover the
 * exact edit script; the buffer is reused across cases and grows by doubling.
 * -1 marks a diagonal the search left undefined.
 */
let flat = new Int32Array(0);
let flatCap = 0;

function myers(a, b, n, m) {
  if (flatCap === 0) {
    flatCap = 1024;
    flat = new Int32Array((flatCap + 1) * (flatCap + 1));
  }
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) { x++; y++; }
  flat[0] = x;
  if (x >= n && y >= m) return { D: 0, K: 0 };
  for (let d = 1; ; d++) {
    if (d > flatCap) {
      const ncap = flatCap * 2;
      const nf = new Int32Array((ncap + 1) * (ncap + 1));
      nf.set(flat);
      flat = nf;
      flatCap = ncap;
    }
    const base = d * d;
    const pbase = (d - 1) * (d - 1);
    let vd = -1; // furthest x on diagonal k - 1 at d - 1 (the previous j's vi)
    let k = -d;
    for (let j = 0; j <= d; j++, k += 2) {
      const vi = j < d ? flat[pbase + j] : -1; // furthest x on diagonal k + 1 at d - 1
      // Fast path: the unguarded pick max(vd + 1, vi). It is the guarded pick
      // unless the winner is not a legal move, or both diagonals are undefined:
      // a deletion past the old text's end (x > n), an insertion past the new
      // text's end (y > m), or (vd & vi) < 0, which holds exactly when both
      // are -1. Those cases fall back to the guarded computation below.
      x = vd + 1 >= vi ? vd + 1 : vi;
      y = x - k;
      if ((vd & vi) < 0 || x > n || y > m) {
        const canDel = vd >= 0 && vd < n;
        const canIns = vi >= 0 && vi - k <= m;
        if (!canDel && !canIns) { flat[base + j] = -1; vd = vi; continue; }
        // Deletion when it reaches at least as far into the old text (the tie-break).
        x = canDel && (!canIns || vd + 1 >= vi) ? vd + 1 : vi;
        y = x - k;
      }
      while (x < n && y < m && a[x] === b[y]) { x++; y++; }
      flat[base + j] = x;
      if (x >= n && y >= m) return { D: d, K: k };
      vd = vi;
    }
  }
}

/**
 * The edit script's runs, in order, recovered by backtracking the stored rows
 * from (D, K). Each run is { kind, count } with kind KEEP, DELETE or INSERT.
 */
function backtrack(n, m, D, K) {
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  let d = D;
  let k = K;
  let x = n;
  while (d > 0) {
    const pbase = (d - 1) * (d - 1);
    const jj = (k + d) >> 1; // index of diagonal k in row d
    const vd = jj > 0 ? flat[pbase + jj - 1] : -1;
    const vi = jj < d ? flat[pbase + jj] : -1;
    const canDel = vd >= 0 && vd < n;
    const canIns = vi >= 0 && vi - k <= m;
    let del;
    if (canDel && (!canIns || vd + 1 >= vi)) del = true;
    else if (canIns) del = false;
    else throw new Error('makefun-diff: backtrack found no predecessor');
    const x1 = del ? vd + 1 : vi;
    push(KEEP, x - x1); // the snake from the edit to (x, y)
    push(del ? DELETE : INSERT, 1);
    if (del) { x = vd; k = k - 1; }
    else { x = vi; k = k + 1; }
    d--;
  }
  push(KEEP, x); // the d = 0 snake from (0, 0)
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;

  // Intern every distinct line to an integer id (one Map for both texts, so
  // equal lines share an id and id equality is line equality).
  const ids = new Map();
  let nextId = 0;
  const A = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = aLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    A[i] = id;
  }
  const B = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = bLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    B[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const N = n - prefix - suffix;
  const M = m - prefix - suffix;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (N === 0) {
    if (M > 0) runs.push({ kind: INSERT, count: M });
  } else if (M === 0) {
    runs.push({ kind: DELETE, count: N });
  } else {
    const a = A.subarray(prefix, n - suffix);
    const b = B.subarray(prefix, m - suffix);
    const { D, K } = myers(a, b, N, M);
    runs.push(...backtrack(N, M, D, K));
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}
