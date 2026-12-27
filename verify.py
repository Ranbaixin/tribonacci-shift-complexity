"""Recompute the finite checks and emit a deterministic summary to stdout."""

from hashlib import sha256
from pathlib import Path
import json
import re
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import arithmetic
import direct_rows
import endpoints
import factors
import graphs
import presentation
from shared import SOURCE_SHA256, CheckError, digest, read_source, require

SUMMARY_SHA256 = "aafda38a1b009c49f9f0f4325904c39c1de64695aebf60109c78af7ecf616feb"


def middle_table(text):
    """Read expected counts from Section 4 and Appendix A."""
    lines = text.splitlines()

    def integers(line):
        return list(map(int, re.findall(r"-?\d+", line)))

    expected = {}
    rows = lines[489:495]
    edges, entries = integers(lines[1192]), integers(lines[1197])
    for line, edge_count, support in zip(rows, edges, entries, strict=True):
        epsilon, x, starts, parents, size, failures = integers(line)
        expected[epsilon, x] = [starts, parents, size, edge_count, failures, support]
    require(len(expected) == 6, "middle table shape")
    return expected


def compare_middle(edges, other_edges, failures, other_failures):
    require(edges == other_edges, "labelled middle graphs disagree")
    require(failures == other_failures, "signed step 53 rows disagree")


def compare_polynomials(text):
    polynomial = graphs.coefficients()
    printed = direct_rows.printed_polynomial(text)
    require({i: c for i, c in enumerate(polynomial) if c} == printed,
            "polynomial expansion disagrees with appendix")
    return polynomial, printed


def middle_checks(text, rows, fibres, entries):
    polynomial, printed = compare_polynomials(text)
    expected = middle_table(text)
    raw_fibres = direct_rows.legal_rows(entries)
    require(tuple(map(tuple, raw_fibres)) == fibres, "fibre mismatch")
    results = []
    for epsilon in (-1, 0):
        starts, parents = graphs.compressed_parents(rows, fibres, epsilon)
        roots, small, observations = direct_rows.raw_parents(entries, raw_fibres, epsilon)
        for x in range(3):
            count = len(starts[x])
            require(count == len(roots[x]) and len(parents[x]) == len(small[x]),
                    "parent graph counts disagree")
            edges = graphs.middle_graph(parents, starts[x])
            failures = graphs.horner(edges, count, polynomial)
            raw = direct_rows.raw_graph(small, roots[x])
            direct, rejected = direct_rows.powers(raw, count, printed)
            normalized = direct_rows.relabel(raw, raw_fibres[x], observations[x])
            compare_middle(edges, normalized, failures, direct)
            numbers = [count, len(parents[x]), len(edges), sum(map(len, edges)),
                       len(failures), sum(len(row) for _, row in failures)]
            require(numbers == expected[epsilon, x], f"middle table at {epsilon}/{x}")
            results.append(dict(epsilon=epsilon, x=x, counts=numbers,
                                graph_sha256=digest(edges), step_53_sha256=digest(failures),
                                step_54_nonzero=0, omit_p17_rejected=rejected))
            del edges, raw, normalized
    totals = list(map(sum, zip(*(item["counts"] for item in results))))
    require(totals == [998, 616, 153869, 204166, 93, 372], "middle totals")
    return dict(by_type=results, totals=totals)


def verify(text):
    rows = presentation.parse(text)
    entries = direct_rows.parse(text)
    require(entries == [(row.word, row.seeds, row.children) for row in rows],
            "appendix parsers disagree")
    presentation.check_rows(rows, presentation.STARTS)
    fibres = presentation.closure(rows, presentation.STARTS)
    pairs = presentation.stability(rows, fibres)
    details, counts, series = graphs.neighbours(rows, fibres)
    weights, live, factor_rows, leaves = factors.compute()
    overlap, examples = endpoints.check(entries, weights, live, series)
    sizes, depths, grid = graphs.basis(rows, series)
    inequalities, curvature = arithmetic.signs(series, live, weights)
    return {
        "source_sha256": SOURCE_SHA256,
        "presentation": {
            "prefixes": 2 * len(rows),
            "seed_equalities": 6 * len(rows),
            "fibres": list(map(len, fibres)),
            "pair_cases_by_type": pairs,
        },
        "neighbours": {
            "offsets": details,
            "j6_to_96_sha256": digest([series[t] for t in (-1, 0, 1)]),
            "centre_j6_to_11": series[0][:6],
            "left_centre_refinement": counts,
        },
        "factors": {
            "shifts": len(live),
            "rows_sha256": digest(factor_rows),
            "examples_43_to_45": leaves,
            "extra_shifts": factor_rows[-len(factors.EXTRA):],
        },
        "paths": {"overlaps": overlap, "endpoint_examples": examples},
        "middle": middle_checks(text, rows, fibres, entries),
        "extended": {
            "closures": sizes,
            "depths_and_sizes_sha256": digest(depths),
            "grid_sha256": digest(grid),
        },
        "determinants": arithmetic.determinants(series, grid),
        "inequalities": inequalities,
        "lattice": arithmetic.lattice(text, curvature),
        "algebra": arithmetic.algebra(text),
    }


def encode(result):
    return (json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("ascii")


def check_summary(data):
    require(sha256(data).hexdigest() == SUMMARY_SHA256, "summary SHA-256 mismatch")


def main():
    text = read_source(sys.argv)
    data = encode(verify(text))
    check_summary(data)
    sys.stdout.buffer.write(data)


if __name__ == "__main__":
    try:
        main()
    except (CheckError, OSError) as error:
        raise SystemExit(f"verification failed: {error}") from None
