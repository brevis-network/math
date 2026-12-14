"""Direct circle computation for q=128, N=108, d=3 over Z/16513."""
from pathlib import Path
from tempfile import TemporaryDirectory
from math import gcd
import argparse
import json

from grid_hermite import BinaryField, build, q, L

folder = Path(__file__).resolve().parent
M = q**3 - 1
alpha = q
cubic = [90, 96, 1, 1]
k = BinaryField(131)
table = [[k.mul(a, b) for b in range(q)] for a in range(q)]


def mul(a, b):
    x, y, z = table[a & 127], table[(a >> 7) & 127], table[a >> 14]
    u, v, w = b & 127, (b >> 7) & 127, b >> 14
    A, B, C = x[u], x[v] ^ y[u], x[w] ^ y[v] ^ z[u]
    D, E = y[w] ^ z[v], z[w]
    # alpha^3 = alpha^2 + 96 alpha + 90
    D ^= E
    C ^= table[96][E] ^ D
    B ^= table[90][E] ^ table[96][D]
    A ^= table[90][D]
    return A ^ (B << 7) ^ (C << 14)


def power(x, n):
    if n < 0:
        assert x
        n %= M
    y = 1
    while n:
        if n & 1:
            y = mul(y, x)
        x = mul(x, x)
        n >>= 1
    return y


def add(U, V):
    if U is None:
        return V
    if V is None:
        return U
    x, y = U
    v, w = V
    if x == v and (y != w or not x):
        return None
    s = x ^ mul(y, power(x, -1)) if x == v else mul(y ^ w, power(x ^ v, -1))
    X = mul(s, s) ^ s ^ x ^ v
    return X, mul(s, x ^ X) ^ y ^ X


def lift():
    # The absolute extension degree 21 is odd. Use the binary half-trace.
    a = alpha ^ mul(13, power(alpha, -2))
    t = 0
    for j in range(11):
        t ^= power(a, 4**j)
    assert mul(t, t) ^ t == a
    y0 = mul(alpha, t)
    for y in (y0, y0 ^ alpha):
        P = alpha, y
        Q = add((power(alpha, q), power(y, q)), (alpha, alpha ^ y))
        assert Q in [(58, 112), (58, 112 ^ 58)]
        V, W = add(P, Q), add(P, (Q[0], Q[0] ^ Q[1]))
        # The normalized Velu map cancels the pair's y correction.
        if (alpha ^ V[0] ^ W[0], y ^ V[1] ^ W[1]) == (1, 95):
            return P, Q
    raise ArithmeticError("neither lift maps to the marked point")


def field_encoding():
    K = BinaryField(16553)
    b = K.power(2, q+1)
    assert K.power(b, 7) ^ b == 1
    emb = [0]
    for i in range(7):
        c = K.power(b, i)
        emb += [x ^ c for x in emb]
    assert [emb[v] for v in (13, 109, 1, 95)] == [3580, 3236, 1, 15822]
    return {z: x for x, z in enumerate(emb)}


def construct(labels):
    convert = field_encoding()
    data = {convert[x]: c for x, c in labels.items()}
    # Clearing denominators of x + 58*x/(x+58)^2 = 1 gives the cubic.
    r2 = k.mul(58, 58)
    assert cubic == [r2, r2 ^ 58, 1, 1]
    assert all(k.power(x, 3) ^ k.power(x, 2) ^ k.mul(96, x) ^ 90 for x in range(q))
    # alpha is primitive. The finite-field check is performed after solving.
    assert M == 127*L
    assert power(alpha, M) == 1 and all(power(alpha, M//p) != 1 for p in (7, 127, 337))
    P, Q = lift()
    assert len(data) == 75 and gcd(data[0], L) == 1
    base = power(alpha, 127 * pow(data[0], -1, L))
    assert all(power(alpha ^ z, 127) == power(base, c) for z, c in data.items())
    label0 = data.pop(0)
    zs = sorted(data)
    def trace(x):
        t = 0
        for _ in range(7):
            t ^= x
            x = k.mul(x, x)
        return t
    C = k.power(13, 64)
    assert zs == [x for x in range(1, q) if trace(x ^ k.mul(C, k.power(x, -1)))]
    assert gcd(L, *(c-label0 for c in data.values())) == 1
    exponents = [1, 123456, 654321, 42, 2026, 1900001, 62599, 1471, 2, 3, 7, 337]
    targets = [power(alpha, j) for j in exponents]
    targets += [alpha ^ 1, power(alpha, 2) ^ alpha ^ 1,
                power(alpha, 19) ^ power(alpha, 14) ^ 1, power(alpha, 1701) ^ power(alpha, 32)]
    assert 0 not in targets and len(set(targets)) == len(targets)
    return dict(q=q, d=3, m=L, modulus=131, cubic=cubic, alpha=alpha,
                zs=zs, labels=[data[z] for z in zs], label0=label0, targets=targets,
                curveB=13, quotientB=109, pointY=P[1], frobeniusQ=list(Q), marked=[1, 95])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="grid-hermite-d3-") as tmp:
        systems, index, delta, labels, kernel = build(Path(tmp), 3)
    assert kernel == [25] and len(index) == len(delta) == 76
    assert delta[1] == 1 and gcd(delta[0], L) == 7
    data = construct(labels)
    print("independently checked", len(data["zs"])+1, "source labels")
    print("P", (alpha, data["pointY"]), "Frobenius increment", data["frobeniusQ"])
    print("normalized (d_O,d_Z)", tuple(delta[:2]), "label0", data["label0"])
    convert = field_encoding()
    xs = [None] + [convert[x] for x in index[1:]]
    report = dict(systems=systems, anti_x=xs, delta=delta,
                  labels_checked=len(data["zs"])+1, normalization="d_Z=1")
    for name, content in [("input", data), ("results", report)]:
        path = folder / f"grid_hermite_d3_{name}.json"
        if args.save:
            path.write_text(json.dumps(content, indent=2)+"\n")
        else:
            assert json.loads(path.read_text()) == content


if __name__ == "__main__":
    main()
