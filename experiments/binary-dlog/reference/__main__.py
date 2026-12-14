"""Inspect the standard parameters and run small examples from the paper."""

import argparse
import json
from .binary import Binary
from .solve import parameters, discrete_log


def describe(p):
    info = dict(n=p.n, d=p.d, s=p.s, q=p.q, M=p.M, S0=p.S0, L=p.L,
                prime_powers=dict(p.small))
    if p.L > 1:
        rows, columns = p.lean_shape
        reduced_rows, reduced_columns = p.reduced_shape
        info["curve_order"] = p.curve_order
        info["twist_order"] = p.twist_order
        info["lean"] = dict(rows=rows,columns=columns)
        info["python"] = dict(rows=reduced_rows,columns=reduced_columns)
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command",required=True)
    layout = sub.add_parser("size",help="show the parameters without constructing a grid")
    layout.add_argument("degree",type=int)
    run = sub.add_parser("solve",help="give coefficients as integers with constant bit first")
    for key in ("modulus","base","target"):
        run.add_argument(key,type=lambda value: int(value,0))
    run.add_argument("--build-table",action="store_true",
                     help="start the full construction if L>1 (exceptionally large)")
    args = parser.parse_args()
    try:
        if args.command == "size":
            print(json.dumps(describe(parameters(args.degree)),indent=2))
            return
        F = Binary(args.modulus)
        if not (0 < args.base < F.order and 0 < args.target < F.order):
            parser.error("use nonzero elements of degree below the modulus degree")
        cfg = parameters(F.bits)
        if cfg.L > 1 and not args.build_table:
            rows, columns = cfg.reduced_shape
            parser.error(f"standard parameters would need {rows:,} rows and "
                         f"{columns:,} columns. The grid has not been built. "
                         "Use 'size' for details or --build-table to start it.")
        r = discrete_log(args.modulus,args.base,args.target)
        record = dict(order=r.order,exponent=r.exponent,
                      base_to_order=F.power(args.base,r.order))
        if r.exponent is None:
            record["target_to_order"] = F.power(args.target,r.order)
        else:
            record["base_to_exponent"] = F.power(args.base,r.exponent)
        print(json.dumps(record))
    except (ArithmeticError,ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
