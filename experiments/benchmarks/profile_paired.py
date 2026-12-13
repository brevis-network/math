"""Separate, instrumented check of the main expense in the short-box case."""

import argparse
from collections import Counter
from contextlib import ExitStack
from functools import wraps
import json
import os
from time import perf_counter_ns
from unittest.mock import patch

from cases import BY_KEY
from time_solver import machine
import ball
from paired import PairedLog


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("case", choices=tuple(BY_KEY))
    cli.add_argument("--cpu", type=int)
    args = cli.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    case = BY_KEY[args.case]
    case.check()
    spent, count = Counter(), Counter()

    def observe(name):
        function = getattr(ball, name)

        @wraps(function)
        def measured(*argv, **kwargs):
            start = perf_counter_ns()
            try:
                return function(*argv, **kwargs)
            finally:
                elapsed = perf_counter_ns()-start
                spent[name] += elapsed
                count[name] += 1
        return measured

    with ExitStack() as stack:
        # Disjoint operations. Any fallback from interval to fixed arithmetic
        # is called by the parent, theta_component.
        for name in ("theta_interval","theta_fixed","negative_transform","positive_log_table"):
            stack.enter_context(patch.object(ball, name, observe(name)))
        start = perf_counter_ns()
        solver = PairedLog(case.p, case.g, case.h)
        value = solver.solve()
        total = perf_counter_ns()-start
    if value != case.least or solver.stats["paired_boxes"] or sum(spent.values()) > total:
        raise ArithmeticError("profile branch mismatch")
    if count["theta_interval"] != solver.stats["theta"]:
        raise ArithmeticError("unexpected call count")
    print(json.dumps(dict(**machine(), case=case.key, wall_ns=total, answer=value, calls=count,
                          components_ns=spent, remainder_ns=total-sum(spent.values()),
                          theta_fraction=(spent["theta_interval"]+spent["theta_fixed"])/total,
                          stats=solver.stats), sort_keys=True),flush=True)


if __name__ == "__main__":
    main()
