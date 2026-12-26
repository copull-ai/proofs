#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
# https://github.com/copull-ai/proofs
"""Rebuild all overlap integrals and prove rational inequalities on whole cells.

This replay uses Bernstein coefficients. It needs no Lean installation, compiled
code, data from the search, network connection or third-party packages.
The last step checks the arithmetic in the smoothing argument in README.md.
Run with python3 -IB verify_1c_bernstein_and_smoothing.py [--self-test] [--check-complete].
"""

import argparse
import ast
import hashlib
import json
import re
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / "proof" / "BarnardSteinerbergerLBChecked.lean"
COMPLETE = HERE / "proof" / "BarnardSteinerbergerComplete.lean"
COMPLETE_SHA256 = "2f8eb92da96a508e7dffc1c69bcbfb4e316d12737f4d59ba6ec94e51770e563f"
WITNESS = HERE / "witness.json"
LEAN_SHA256 = "132fe9b2ca9c304c9b229cb931d3a8c5d28d044e94dd04245c7ccd936b13c642"
WITNESS_SHA256 = "06a50a96968b21360595af5dbe0a90c8f92a09227d8b105a08d5dfea45f4469a"
PREVIOUS = Q(410378195722515456620959705443425185743805, 10**42)
TARGET = Q(4103781957225154566209597054434251857438050263112890056497048678810129421334635,
           10**79)
EPSILON = Q(1, 10**80)


def require(condition, message):
    # Remains active under python -O.
    if not condition:
        raise ValueError(message)


def display(rational, digits=90):
    """Only for printing. No decision uses a rounded value."""
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(rational.numerator) / rational.denominator)


def read_data(*, complete=False):
    proof, fingerprint = (COMPLETE, COMPLETE_SHA256) if complete else (LEAN, LEAN_SHA256)
    raw, source = WITNESS.read_bytes(), proof.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == WITNESS_SHA256, "changed witness")
    require(hashlib.sha256(source).hexdigest() == fingerprint, "changed Lean source")
    w = json.loads(raw)
    require(set(w) == set("D QB BC T0 A lat pieces deltas cnum cden".split()), "keys")
    require((w["D"], w["QB"], w["BC"]) == (32, 158, 320), "degree or scale")
    require(w["cden"] == 10**79 and Q(w["cnum"], w["cden"]) == TARGET, "threshold")

    # Read the literal data of this particular unmodified source. No Lean
    # program is executed. negSucc n is -(n+1), including when n = 0.
    text = source.decode("utf-8")
    nums = re.findall(r"noncomputable def boundNum : Nat := nat_lit (\d+)", text)
    require(nums == [str(w["cnum"])], "Lean numerator")
    literal = text.split("noncomputable def wit : Witness where", 1)[1]
    literal = literal.split("/-- Leading words", 1)[0].strip()

    def signed(match):
        n = int(match[2], 16)
        return str(n if match[1] == "ofNat" else -n - 1)

    literal = re.sub(r"Int\.(ofNat|negSucc) \(nat_lit (0x[0-9a-f]+)\)", signed, literal)
    fields = dict(re.findall(r"^ *(\w+) := (.+?)(?=^\s*\w+ := |\Z)",
                             literal, re.MULTILINE | re.DOTALL))
    keys = {"qb": "QB", "deg": "D", "t0": "T0", "spike": "A", "lat": "lat",
            "pieces": "pieces", "deltas": "deltas"}
    require(set(fields) == set(keys) | {"wd", "cnum", "cden"}, "Lean witness fields")
    for field, key in keys.items():
        value = ast.literal_eval(fields[field].strip())
        # Lean's pairs are represented as two-element arrays in JSON.
        require(json.loads(json.dumps(value)) == w[key], "different Lean field " + field)
    require(fields["wd"].strip() == "12096", "digit width")
    numerator = "Int.ofNat (10 * boundNum + 1)" if complete else "Int.ofNat boundNum"
    denominator = "Int.ofNat (10 ^ 80)" if complete else "Int.ofNat (10 ^ 79)"
    require(fields["cnum"].strip() == numerator, "Lean bound")
    require(fields["cden"].strip() == denominator, "Lean denominator")
    return w, text


def leading_words(text):
    """Read the leading-word table in either of the two pinned proof files."""
    block = text.split("noncomputable def leads : List Lead := [", 1)[1]
    block = block.split("]\n\n", 1)[0]
    rows = []
    for exp, head, tail in re.findall(r"⟨(\d+), nat_lit (\d+),\s*\[([^\]]*)\]\s*⟩", block):
        rows.append([int(exp), int(head)] + list(map(int, re.findall(r"nat_lit (\d+)", tail))))
    require(len(rows) == 52 and sum(len(r) - 1 for r in rows) == 2706, "Lean table shape")
    return rows


def compare_leads(text, path):
    """Compare the original C program's --leads output with the original Lean table."""
    rows = leading_words(text)
    require(rows == [list(map(int, x.split())) for x in path.read_text().splitlines()],
            "C output differs from Lean envelopes")


def complete_input(w, text):
    """Encode the fixed data for acorr_complete_check.c, with one final LF."""
    def hexes(values):
        return " ".join(format(value, "x") for value in values)

    # Metadata and the exponent and length of each table row are decimal.
    # All other tokens are signed hexadecimal integers, without a prefix.
    rows = leading_words(text)
    qnum, qden = 10 * w["cnum"] + 1, 10 * w["cden"]
    require(Q(qnum, qden) == TARGET + EPSILON, "pre-smoothing threshold")
    meta = [w["QB"], w["D"], w["BC"], len(w["lat"]), len(w["pieces"]),
            len(w["deltas"]), len(rows), 80, 79, 42]
    lines = [" ".join(map(str, meta)), hexes([w["cnum"], int(PREVIOUS * 10**42)]),
             hexes([w["T0"], w["A"], qnum, qden])]
    for field in ("lat", "pieces", "deltas"):
        lines.extend(hexes(row) for row in w[field])
    for exponent, *words in rows:
        lines.append(f"{exponent} {len(words)} " + hexes(words))
    return ("\n".join(lines) + "\n").encode("ascii")


def check_complete():
    """Compare every byte of the C input with the witness and second Lean file."""
    w, text = read_data(complete=True)
    expected = complete_input(w, text)
    require((HERE / "complete-input.txt").read_bytes() == expected, "different complete C input")
    return hashlib.sha256(expected).hexdigest()


def translate(p, offset):
    """Coefficients of p(offset+x) in increasing order, by Horner's rule."""
    out = []
    for a in reversed(p):
        out = [a] + out
        for i in range(len(out) - 1):
            out[i] += out[i + 1] * offset
    return out


def subtract(a, b):
    n = max(len(a), len(b))
    return [x - y for x, y in zip(a + [0] * (n - len(a)), b + [0] * (n - len(b)))]


def certify(p, width, label, limit=9):
    """Prove p >= 0 on [0,width]. Return leaves, maximum depth and a lower bound."""
    n = len(p) - 1
    den = factorial(n)
    # For p(width*u) in degree n, the j-th Bernstein coefficient is
    # sum_{k<=j} p_k width^k choose(j,k) / choose(n,k). Multiply through by n!.
    v = [c * width**k * (den // comb(n, k)) for k, c in enumerate(p)]
    initial = [sum(comb(j, k) * v[k] for k in range(j + 1)) for j in range(n + 1)]

    def visit(b, depth):
        require(min(b[0], b[-1]) >= 0, "negative endpoint in " + label)
        if min(b) >= 0:
            return 1, depth, Q(min(b), den << (n * depth))
        require(depth < limit, "subdivision inconclusive in " + label)
        # de Casteljau at 1/2, with denominator 2^n cleared at every split.
        left, right = [], []
        for r in range(n + 1):
            left.append(b[0] << (n - r))
            right.append(b[-1] << (n - r))
            b = [x + y for x, y in zip(b, b[1:])]
        a = visit(left, depth + 1)
        b = visit(right[::-1], depth + 1)
        return a[0] + b[0], max(a[1], b[1]), min(a[2], b[2])

    return visit(initial, 0)


def moments(p, h, fac):
    """fac times each integral of u^q p(u) from 0 to h."""
    powers = [h**k * (fac // k) for k in range(1, 2 * len(p))]
    return [sum(c * powers[q + i] for i, c in enumerate(p)) for q in range(len(p))]


def fixed(mx, p, sign):
    """Integrate over the full first piece, shifting the second by sign*z."""
    return [sign**k * sum(mx[j-k] * comb(j, k) * p[j] for j in range(k, len(p)))
            for k in range(len(p))]


def wedge(p, q, fac):
    """fac times the integral of p(v-z) q(v) from 0 to z via the beta integral."""
    facts = [factorial(i) for i in range(2 * len(p))]
    coeff = [0] * len(facts)
    for k, a in enumerate(p):
        for j, b in enumerate(q):
            coeff[k + j + 1] += a * b * (-1)**k * facts[k] * facts[j]
    return [c * (fac // facts[i]) for i, c in enumerate(coeff)]


def overlap(mx, my, p, q, fac, use_first_end, negative_shift):
    """Primitive difference for limits max(0,-z), min(h_i,h_j-z)."""
    correction = wedge(p, q, fac)
    end = fixed(mx, q, 1) if use_first_end else subtract(fixed(my, p, -1), correction)
    start = [-x for x in correction] if negative_shift else []
    return subtract(end, start)


def reconstruct(knots, pieces, widths, mm, cells, fac):
    degree = len(pieces[0]) - 1
    total = [[0] * (2 * degree + 2) for _ in cells]
    count = 0
    # X=B*x, H=B*t, u=X-S_i, z=H-(S_j-S_i), v=u+z. For positive t only i<=j
    # can contribute. Cache each of the four possible endpoint choices.
    for i, pi in enumerate(pieces):
        for j in range(i, len(pieces)):
            d = knots[j] - knots[i]
            changes = (0, -widths[i], widths[j], widths[j] - widths[i])
            forms = {}
            for k, (lo, hi) in enumerate(cells):
                if lo - d >= widths[j] or hi - d <= -widths[i]:
                    continue
                require(not any(lo - d < cut < hi - d for cut in changes), "missing cut")
                flags = hi - d <= widths[j] - widths[i], lo < d
                if flags not in forms:
                    forms[flags] = overlap(mm[i], mm[j], pi, pieces[j], fac, *flags)
                for power, coeff in enumerate(translate(forms[flags], lo - d)):
                    total[k][power] += coeff
                count += 1
    return total, count


def verify(w):
    degree, B = w["D"], 1 << w["QB"]
    scale = (1 << w["BC"]) * B**degree
    atom = w["A"] * B**degree
    fac = factorial(2 * degree + 1)
    knots = [i * w["T0"] + j * B for i, j in w["lat"]]
    pieces = [[c * B**(degree - k) for k, c in enumerate(row)] for row in w["pieces"]]
    require(len(knots) == 19 and len(pieces) == 18, "piece count")
    require(all(len(row) == degree + 1 for row in pieces), "coefficient count")
    require(knots == sorted(set(knots)) and 0 < knots[0] < B == knots[-1], "support")
    require(atom > 0, "atom")
    widths = [v - u for u, v in zip(knots, knots[1:])]
    density = [certify(p, h, f"density {i}") for i, (p, h) in enumerate(zip(pieces, widths))]
    mm = [moments(p, h, fac) for p, h in zip(pieces, widths)]
    mass = fac * B * atom + sum(v[0] for v in mm)
    require(mass > 0, "mass")
    diffs = sorted({y - x for x in knots for y in knots if y > x})
    require(diffs == [i * w["T0"] + j * B for i, j in w["deltas"]], "differences")
    breaks = sorted({0, *knots, *diffs})
    cells = list(zip(breaks, breaks[1:]))
    require(len(cells) == 33, "cell count")
    total, count = reconstruct(knots, pieces, widths, mm, cells, fac)
    require(count == 636, "overlap count")

    q = TARGET + EPSILON
    checks = []
    last = None
    for k, ((lo, hi), coeff) in enumerate(zip(cells, total)):
        if last is not None:
            require(last == coeff[0], "bulk correlation discontinuity")
        last = sum(c * (hi - lo)**i for i, c in enumerate(coeff))
        if lo >= knots[0]:
            i = max(i for i, s in enumerate(knots) if s <= lo)
            require(hi <= knots[i + 1], "crossing a density knot")
            for j, value in enumerate(translate(pieces[i], lo - knots[i])):
                coeff[j] += fac * B * atom * value
        # The normalized density is now fac*B*coeff / mass^2.
        residual = [c * fac * B * q.denominator for c in coeff]
        residual[0] -= q.numerator * mass**2
        checks.append(certify(residual, hi - lo, f"correlation {k}"))
    require(last == 0 and not any(total[-1][1:]), "tail is not constant")
    plateau = Q(total[-1][0] * fac * B, mass**2)
    require(plateau < PREVIOUS + 3 * Q(1, 10**44), "negative control")

    # Either one box of width eps or two of width eps/2 have total support
    # width eps. The latter gives a continuous density even for the atom.
    half = EPSILON / 2
    stretch = 1 - 2 * half
    require(0 < half and 0 < stretch == 1 - EPSILON < 1, "support")
    lower = stretch * q
    require(lower > TARGET > PREVIOUS, "insufficient smoothing margin")
    leaves = sum(row[0] for row in density + checks)
    depth = max(row[1] for row in density + checks)
    require((leaves, depth) == (71, 2), "unexpected subdivision")
    return {
        "witness_sha256": WITNESS_SHA256, "lean_sha256": LEAN_SHA256,
        "lean_witness_literals_match": True, "degree": degree,
        "density_intervals": len(density), "correlation_intervals": len(checks),
        "overlap_integrals": count, "bernstein_leaves": leaves, "maximum_depth": depth,
        "mass_before_normalization_approx": display(Q(mass, fac * B * scale), 22),
        "previous": display(PREVIOUS), "c": display(TARGET),
        "difference": display(TARGET - PREVIOUS), "q": display(q),
        "smoothing_width": display(EPSILON), "continuous_box_widths": [display(half)] * 2,
        "after_smoothing_minus_c": display(lower - TARGET, 165),
        "larger_target_refuted_on_plateau": True,
    }


def self_test():
    """Compare the overlap identity with a direct antiderivative at rational endpoints."""
    def evaluate(p, x):
        return sum(c * x**i for i, c in enumerate(p))

    def direct(p, q, h, g, z):
        lo, hi = max(Q(0), -z), min(h, g - z)
        if lo >= hi:
            return 0
        return sum(Q(a * b * comb(j, k), i + k + 1) * z**(j - k)
                   * (hi**(i+k+1) - lo**(i+k+1))
                   for i, a in enumerate(p) for j, b in enumerate(q) for k in range(j + 1))

    samples = [[1, 0, 0, 0], [0, 2, 0, 0], [1, -1, 1, 2], [-7, 1, 4, 0], [5, 4, 3, -2]]
    fac = factorial(7)
    for p, q, h, g in product(samples, samples, [1, 3], [2, 3]):
        mx, my = moments(p, h, fac), moments(q, g, fac)
        for k in range(-10, 11):
            z, result = Q(k, 3), 0
            if -h < z < g:
                form = overlap(mx, my, p, q, fac, h <= g - z, z < 0)
                result = evaluate(form, z)
            require(Q(result, fac) == direct(p, q, h, g, z), "overlap formula")
    for p, i, j in product(samples, range(-4, 5), range(-3, 4)):
        require(evaluate(translate(p, i), j) == evaluate(p, i + j), "translation")
    require(certify([1, -4, 4], 1, "square")[2] == 0, "interior zero")
    for bad in ([2, -12, 12], [-1, 4, 1], [1, -2]):
        try:
            certify(bad, 1, "bad")
        except ValueError as exc:
            require("negative endpoint" in str(exc), "wrong rejection reason")
        else:
            raise ValueError("negative polynomial accepted")
    try:
        certify([1, -4, 4], 1, "budget", limit=0)
    except ValueError as exc:
        require("inconclusive" in str(exc), "wrong subdivision failure")
    else:
        raise ValueError("inconclusive certificate accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-leads", type=Path, help="text output of acorr_check --leads")
    parser.add_argument("--self-test", action="store_true", help="also check small rational cases")
    parser.add_argument("--check-complete", action="store_true",
                        help="also check the second Lean file and the complete C input")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    data, lean = read_data()
    if args.compare_leads:
        compare_leads(lean, args.compare_leads)
    if args.check_complete:
        input_digest = check_complete()
    report = verify(data)
    if args.check_complete:
        report["complete_input_sha256"] = input_digest
    if args.compare_leads:
        report["c_leading_words_matched"] = 2706
    if args.self_test:
        report["small_tests"] = "2100 overlaps, 315 translations, interior zero and 4 rejections"
    print(json.dumps(report, indent=2))
