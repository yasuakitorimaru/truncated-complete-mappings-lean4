#!/usr/bin/env python3
"""
Stage 1 (Experimental Exploration) for Truncated Complete Mappings in Carryless Arithmetic.

Reproduces the computational discovery process used before Lean 4 formalization:
  1. Exact solution counts for base-2 (XOR) truncated complete mappings (n = 1..8).
  2. Z3 SAT/UNSAT sweep for base-2 (n = 1..20) and base-3 (n = 1..27).
  3. Verification of the explicit O(n) constructive algorithm for n = 4k (k = 1..100).

Requirements: python3, z3 (on PATH).
"""

from itertools import permutations
import shutil
import subprocess
import sys


def add_base_b(x: int, y: int, b: int) -> int:
    """Carryless (digitwise mod b) addition."""
    res, place = 0, 1
    while x > 0 or y > 0:
        res += ((x % b + y % b) % b) * place
        x //= b
        y //= b
        place *= b
    return res


def digit_sum_base_b(n: int, b: int) -> int:
    s = 0
    for i in range(n):
        s = add_base_b(s, i, b)
    return s


def to_base(n: int, b: int) -> str:
    if n == 0:
        return "0"
    digits = []
    while n > 0:
        digits.append(str(n % b))
        n //= b
    return "".join(reversed(digits))


def count_xor_complete_mappings(n: int) -> int:
    cnt = 0
    for p in permutations(range(n)):
        xs = [i ^ p[i] for i in range(n)]
        if max(xs, default=-1) < n and len(set(xs)) == n:
            cnt += 1
    return cnt


def z3_check_base_b(n: int, b: int, timeout: int = 10) -> str:
    """Check existence of a truncated base-b complete mapping on {0, ..., n-1} via Z3."""
    if digit_sum_base_b(n, b) != 0:
        return "unsat (digit-sum != 0)"
    pairs = [(i, j) for i in range(n) for j in range(n) if add_base_b(i, j, b) < n]
    lines = [f"(declare-const x_{i}_{j} Bool)" for i, j in pairs]

    def assert_exactly_one(vs: list[str]) -> bool:
        if not vs:
            return False
        lines.append(f"(assert (or {' '.join(vs)}))")
        if len(vs) <= 10:
            for a in range(len(vs)):
                for c in range(a + 1, len(vs)):
                    lines.append(f"(assert (not (and {vs[a]} {vs[c]})))")
        else:
            lines.append(f"(assert ((_ at-most 1) {' '.join(vs)}))")
        return True

    for i in range(n):
        if not assert_exactly_one([f"x_{i}_{j}" for j in range(n) if add_base_b(i, j, b) < n]):
            return "unsat (empty row)"
    for j in range(n):
        if not assert_exactly_one([f"x_{i}_{j}" for i in range(n) if add_base_b(i, j, b) < n]):
            return "unsat (empty col)"
    for k in range(n):
        if not assert_exactly_one([f"x_{i}_{j}" for i, j in pairs if add_base_b(i, j, b) == k]):
            return "unsat (empty output)"

    lines.append("(check-sat)")
    try:
        res = subprocess.run(
            ["z3", "-in"],
            input="\n".join(lines),
            text=True,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
        return res.stdout.splitlines()[0].strip() if res.stdout.strip() else "error"
    except subprocess.TimeoutExpired:
        return "timeout"


def build_matched_pairs(m: int):
    """Binary-recursive matched 2-regular XOR-triple cover of {1, ..., 3m}."""
    if m == 0:
        return []
    if m == 1:
        return [((3, 1, 2), (3, 1, 2))]
    half = build_matched_pairs(m // 2)
    n_half = 3 * (m // 2)
    res = []
    if m % 2 == 0:
        (a1, b1, c1), (_, b1p, c1p) = half[0]
        assert a1 == n_half
        res.append(((2 * n_half, 2 * b1, 2 * c1), (2 * n_half, 2 * b1 + 1, 2 * c1 + 1)))
        res.append(((1, 2 * b1p, 2 * b1p + 1), (1, 2 * c1p, 2 * c1p + 1)))
        for (a, b, c), (_, bp, cp) in half[1:]:
            res.append(((2 * a, 2 * b, 2 * c), (2 * a, 2 * b + 1, 2 * c + 1)))
            res.append(((2 * a + 1, 2 * bp, 2 * cp + 1), (2 * a + 1, 2 * bp + 1, 2 * cp)))
    else:
        res.append(((2 * n_half + 3, 1, 2 * n_half + 2), (2 * n_half + 3, 1, 2 * n_half + 2)))
        for (a, b, c), (_, bp, cp) in half:
            res.append(((2 * a, 2 * b, 2 * c), (2 * a, 2 * b + 1, 2 * c + 1)))
            res.append(((2 * a + 1, 2 * bp, 2 * cp + 1), (2 * a + 1, 2 * bp + 1, 2 * cp)))
    return res


def construct_xor_cm(k: int) -> list[int]:
    """Explicit O(n) construction of a truncated XOR-complete mapping on {0, ..., 4k - 1}."""
    m = (k - 1) // 3
    r = (k - 1) % 3 + 1
    ordered = []
    for t1, t2 in build_matched_pairs(m):
        for x, y, z in (t1, t2):
            ordered.extend([(x, y, z), (y, z, x), (z, x, y)])
    if r == 1:
        ordered.extend([(0, 0, 0), (0, 0, 0)])
    elif r == 2:
        u = 3 * m + 1
        ordered.extend([(0, 0, 0), (0, u, u), (u, 0, u), (u, u, 0)])
    else:
        u, v = 3 * m + 1, 3 * m + 2
        ordered.extend([(0, u, u), (u, 0, u), (u, u, 0)])
        ordered.extend([(0, v, v), (v, 0, v), (v, v, 0)])

    seen_a = [0] * k
    seen_b = [0] * k
    seen_c = [0] * k
    pi = [-1] * (4 * k)
    for a, b, c in ordered:
        u = seen_a[a]
        seen_a[a] += 1
        v = seen_b[b]
        seen_b[b] += 1
        w = seen_c[c]
        seen_c[c] += 1
        s = u ^ v ^ w
        pi[4 * a + 2 * u] = 4 * b + v + 2 * s
        pi[4 * a + 2 * u + 1] = 4 * b + v + 2 * (1 - s)
    return pi


def main() -> int:
    print("=== 1. Exact counts of truncated XOR-complete mappings (n = 1..8) ===")
    counts = [count_xor_complete_mappings(n) for n in range(1, 9)]
    for n, c in enumerate(counts, start=1):
        print(f"  n={n}: {c}")
    print(f"  Sequence: {counts}\n")

    if shutil.which("z3") is None:
        print("z3 not found on PATH; skipping Z3 sweep.", file=sys.stderr)
    else:
        print("=== 2. Z3 sweep: Base 2 (XOR), n = 1..20 ===")
        for n in range(1, 21):
            status = z3_check_base_b(n, 2)
            print(f"  n={n:2d} (base 2: {to_base(n, 2):>5s}): {status}")

        print("\n=== 3. Z3 sweep: Base 3 (carryless mod 3), n = 1..27 (digit-sum = 0) ===")
        for n in range(1, 28):
            if digit_sum_base_b(n, 3) != 0:
                continue
            status = z3_check_base_b(n, 3)
            print(f"  n={n:2d} (base 3: {to_base(n, 3):>4s}): {status}")

    print("\n=== 4. Constructive XOR-CM verification for n = 4k (k = 1..100) ===")
    for k in range(1, 101):
        n = 4 * k
        pi = construct_xor_cm(k)
        assert sorted(pi) == list(range(n)), f"pi is not a permutation for n={n}"
        xors = [i ^ pi[i] for i in range(n)]
        assert sorted(xors) == list(range(n)), f"i ^ pi[i] is not a permutation for n={n}"
    print("  Verified all 100 cases (n = 4, 8, ..., 400).")
    print(f"  Example n=12: {construct_xor_cm(3)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
