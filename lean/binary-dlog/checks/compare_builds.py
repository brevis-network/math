"""Compare the two archived exports, treating only binder metadata as ignorable.

If used on other builds this deliberately fails on other kinds of change.
It does not alter either proof, or establish the soundness of a kernel.
"""

import argparse
import hashlib
import json
from itertools import zip_longest
from pathlib import Path
import re


def require(test,text):
    if not test:
        raise ValueError(text)


def compare(original, rebuilt):
    names = {}
    changes = {}
    h1, h2 = hashlib.sha256(), hashlib.sha256()
    with original.open("rb") as left, rebuilt.open("rb") as right:
        for row,(a,b) in enumerate(zip_longest(left,right),1):
            require(a is not None and b is not None, "different record counts")
            h1.update(a)
            h2.update(b)
            if a.startswith(b'{"in":'):
                item = json.loads(a)
                n = item["in"]
                v = item.get("str",item.get("num"))
                names[n] = v["pre"],v.get("str",v.get("i"))
            if a == b:
                continue
            x,y = json.loads(a),json.loads(b)
            require(set(x) == set(y) == {"in","num"}, f"unexpected change at {row}")
            require(x["in"] == y["in"] and x["num"]["pre"] == y["num"]["pre"],
                    f"different name indices at {row}")
            n = x["in"]
            require(names[names[n][0]][1] == "_hyg","expected a hygiene suffix")
            changes[n] = []
            p = names[n][0]
            parts = []
            while p:
                p,part = names[p]
                parts.append(str(part))
            print("record",row,"name",n,".".join(reversed(parts)),
                  f"{x['num']['i']} -> {y['num']['i']}")
    print("Original",h1.hexdigest())
    print("Rebuilt ",h2.hexdigest())
    if not changes:
        print("Exact byte equality.")
        return
    # Every use of a changed index must be the displayed binder name or
    # a number in an unrelated namespace of expression indices.
    selected = re.compile(rb"\b(?:" + b"|".join(str(k).encode() for k in changes) + rb")\b")
    with original.open("rb") as stream:
        for row,raw in enumerate(stream,1):
            if not selected.search(raw):
                continue
            item = json.loads(raw)
            if "in" in item:
                part = item.get("str",item.get("num"))
                require(part["pre"] not in changes, "changed name used as prefix")
                continue
            require("ie" in item,"changed index outside expressions")
            kind, = set(item) - {"ie"}
            if kind == "app":
                continue
            require(kind in {"lam","forallE"}, f"unclassified reference at {row}")
            n = item[kind]["name"]
            if n in changes:
                changes[n].append((kind,item["ie"]))
    for n, uses in changes.items():
        print("Binder name index",n,"used at",uses)
    print("All differing name records occur only as displayed binder names.")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("original",type=Path)
    args.add_argument("rebuilt",type=Path)
    opt = args.parse_args()
    compare(opt.original,opt.rebuilt)
