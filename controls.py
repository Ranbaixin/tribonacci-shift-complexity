"""Adversarial controls on the pinned input and on selected finite checks."""

from dataclasses import replace
from pathlib import Path
import json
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
import verify
from shared import CheckError, check_source, read_source, require


def controls(text):
    rejected = []

    def reject(name, reason, operation):
        try:
            operation()
        except CheckError as error:
            require(str(error).startswith(reason), f"unexpected failure in {name}: {error}")
            rejected.append(name)
        else:
            raise CheckError(f"bad input accepted in {name}")

    data = text.encode("utf-8")
    reject("truncated", "wrong TeX byte count", lambda: check_source(data[:-1]))
    reject("extra byte", "wrong TeX byte count", lambda: check_source(data + b" "))
    changed = bytes([data[0] ^ 1]) + data[1:]
    reject("one changed byte", "wrong TeX SHA-256", lambda: check_source(changed))

    # The following tests modify in-memory values after successful authentication.
    rows = presentation.parse(text)
    starts = presentation.STARTS
    presentation.check_rows(rows, starts)
    lines = text.splitlines()
    lines[1131] = lines[1130]
    reject("duplicate row", "wrong appendix row number",
           lambda: presentation.parse("\n".join(lines)))
    wrong_skip = [replace(rows[0], skips=("2", rows[0].skips[1])), *rows[1:]]
    reject("changed skip", "prefix at 0/0", lambda: presentation.check_rows(wrong_skip, starts))
    wrong_seed = rows.copy()
    wrong_seed[11] = replace(rows[11], seeds=(2, *rows[11].seeds[1:]))
    reject("changed seed", "seed identity at 0/0",
           lambda: presentation.check_rows(wrong_seed, starts))
    lines = text.splitlines()
    lines[1176] = lines[1176].replace("-4,", "-3,")
    reject("changed polynomial", "polynomial expansion",
           lambda: verify.compare_polynomials("\n".join(lines)))

    fibres = presentation.closure(rows, starts)
    _, sharing, series = graphs.neighbours(rows, fibres)
    for mode in ("dense", "disjoint"):
        altered = dict(sharing, first_row=sharing[mode])
        reject(f"{mode} count in place of first-row count", "first-row joint counts",
               lambda: graphs.check_sharing(altered))
    entries = direct_rows.parse(text)
    distinct, raw = endpoints.enumerate_paths(entries, 6, 1, 0)
    require(distinct[0] == series[0][0] == 44 and raw == 105, "path baseline")
    reject("counting raw paths", "wrong live count",
           lambda: endpoints.compare_count(raw, series[0][0]))

    exact, _ = endpoints.enumerate_paths(entries, 13, 6, 0)
    require(exact == [339, 342, 305] and exact[0] == series[0][13 - 6], "split baseline")
    for name, value in zip(("mixed endpoints", "first low word only"), exact[1:]):
        reject(name, "wrong live count",
               lambda: endpoints.compare_count(value, series[0][13 - 6]))

    edges, labels = factors.factor_graph("0")
    machine = factors.minimize(edges, labels, 0)
    reject("illegal 111", "undefined test word", lambda: factors.run(machine, "111"))

    # Rebuild the smallest actual graph by both routes before corrupting a
    # destination and a sign, preserving all row counts in each experiment.
    p, printed = verify.compare_polynomials(text)
    roots, parents = graphs.compressed_parents(rows, fibres, 0)
    graph = graphs.middle_graph(parents, roots[2])
    count = len(roots[2])
    failures = graphs.horner(graph, count, p)
    other_fibres = direct_rows.legal_rows(entries)
    raw_roots, small, obs = direct_rows.raw_parents(entries, other_fibres, 0)
    raw = direct_rows.raw_graph(small, raw_roots[2])
    bad, omitted = direct_rows.powers(raw, count, printed)
    normalized = direct_rows.relabel(raw, other_fibres[2], obs[2])
    verify.compare_middle(graph, normalized, failures, bad)
    require(len(failures) == 6 and count == omitted == 61, "middle baseline")

    damaged = normalized.copy()
    label, target = damaged[0][0]
    damaged[0] = ((label, (target + 1) % len(graph)), *damaged[0][1:])
    reject("changed destination", "labelled middle graphs",
           lambda: verify.compare_middle(graph, damaged, failures, bad))
    q, value = bad[0][1][0]
    bad[0][1][0] = (q, -value)
    reject("changed step 53 sign", "signed step 53 rows",
           lambda: verify.compare_middle(graph, normalized, failures, bad))
    reject("step 53 in place of 54", "Horner identity",
           lambda: graphs.check_zero(dict(failures[0][1]), failures[0][0]))

    # An extra coefficient at i=54 leaves every earlier check unchanged.
    wrong_poly = p + [0] * (54 - len(p)) + [1]
    reject("extra unit at step 54 (Horner)", "Horner identity at step 54",
           lambda: graphs.horner(graph, count, wrong_poly))
    reject("extra unit at step 54 (direct)", "direct step 54",
           lambda: direct_rows.powers(raw, count, {**printed, 54: 1}))

    curvature = arithmetic.second([a - b for a, b in zip(series[-1], series[0])])
    arithmetic.lattice(text, curvature)
    lines = text.splitlines()
    lines[740] = lines[740].replace("144700772", "144700773")
    reject("changed axis vector", "K21 axis",
           lambda: arithmetic.lattice("\n".join(lines), curvature))
    reject("empty result", "summary SHA-256 mismatch", lambda: verify.check_summary(b"{}"))
    return {"rejected": rejected, "omit_p17_rejected_on_smallest_graph": omitted}


if __name__ == "__main__":
    try:
        print(json.dumps(controls(read_source(sys.argv)), sort_keys=True))
    except (CheckError, OSError) as error:
        raise SystemExit(f"control failed: {error}") from None
