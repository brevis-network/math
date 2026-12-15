"""Fixed integer checks for paper/poly.tex and notes/blocks.md.

Run with python3 checks/cyclotomic.py. Only Python's standard library is used.
The scaled fixtures specify H directly. Three further fixtures obtain H
from the formula for D in paper/poly.tex. The asymptotic existence of large
N and L is a separate argument. No curve or discrete logarithm is computed.
"""

from collections import Counter
from math import gcd, prod


# Each row gives m, N, H and (s, unit) pairs. The last group includes s > m.
UNIT_CASES = (
    (160, 2, 20, (
        (1, 0x2),
        (20, 0x9fa1bbd7),
        (21, 0x14de57440),
        (40, 0x4ac84265eb2cf2d4),
        (109, 0xbe85413c3ee6da0d72e5742310c66f7f776708c2387),
        (110, 0x3e14c854397db40ef938722481350268e277453cfb51),
        (78, 0x78262bd395caadfbd86ca9b22d38ed2),
        (65, 0x583a33c25e0b8c45a5f98dd46),
    )),
    (320, 10, 20, (
        (1, 0x1),
        (20, 0x2f6b78b4),
        (21, 0x77b4ce4b),
        (40, 0x88faab5524086f08),
        (179, int(
            "b9e95e92825c850ef05a365669589f2358d4e3b22d2426a8a4ffdc68f0e5e0d5e8751a1", 16)),
        (180, int(
            "24d38edb7f4202b66ae1efb5d26c06d66a6b3d398611eea121df442b4fadef2d57515955", 16)),
        (37, 0x1ba2e82fbde0437),
        (177, int(
            "996466a6c6f3aab5a751fdd089ac7a59b7bf39ff7f115f39ee2344afbde75884dec815", 16)),
    )),
    (512, 14, 14, (
        (1, 0x1),
        (14, 0x41389f),
        (15, 0x933353),
        (28, 0x13025fd3f842),
        (359, int(
            "251965d9cb38723535234672c93c6b89dd1ca50556c96eddcaf9400646aea03524b89b0c"
            "f99a3f62852fead6436ffff0d3ec85249ee83ef5e83f0b88c00590c7dd1490d10cf7f1", 16)),
        (360, int(
            "5ef879b431f198d47f128c44718c1752cac047a576840c4b7225bc98b2002222bd81940a"
            "7911edb15dc9dc7798525053a6db5ed270cc1e09023e1cc1da80f0e818f6d3353ea5e3", 16)),
        (109, 0x11ac176049c79e60c1cf4fcd1ff3ba43d28185ad0b5a),
        (313, int(
            "1043adfba2f5ca83594f1a4968121479f9a842dd8dcec99dca4039d83bd802e9f8198d43"
            "20c7ed8d9287c4916b875bd5557b93df562777ddb4f7c72bace05", 16)),
    )),
    (1024, 10, 10, (
        (1, 0x2),
        (10, 0x7c00),
        (11, 0x23525),
        (20, 0x9503abe1),
        (1099, int(
            "447efd72ee5cefb03f58ef7bade0d640771b17ddaef6f44f8d48ae779885c1099ade1b71"
            "52411d863606d31b97497d2592e21cbe925bc0b2d11f4b3ac14a14e3ba7ad5e6489c8df1"
            "2b6c7132bac50807b3f6cb6f7c7efc21267e9615a15fd1d77bf3e54ea1bb1db88216be18"
            "f944e2555307b71e657a1ccfbc2355aff4233558a04ae16f8d2cd63dbc4a541c25ff97c4"
            "967c086004577c4229a1519c78ab45f00efe66ea4fb3d0659514b93ad42135befce4dae7"
            "55ac9e8f387bd526ba04d73b88a258c08d66ccdb23f3ade8c1bd2dc001925fc7dad4958b"
            "b4a", 16)),
        (1100, int(
            "a0582b9d7effdc8362150848b95827ba7ecaf9aea351b311c4643e55d85f4944f4eed337"
            "4ecfd6e60b0d7f334c5a6cacd074fc7c6529a1733fe91667ee9ace04fbae17b2cba66dce"
            "5cca01375b388970a66a34737bf0c21eba7c7b9f25a040ecfa63f5171502f9330a3ac963"
            "01f0e0214fdd6c6e1f340b27856438af71f79c075fdf5fb982d37ac4645c7b6f0a48f428"
            "2d40e61a398c3452cc04921e93b73373b192f88f83d185f351b07e0c3031c919dc0327e0"
            "50a183ee75e87a77ad06c64e6f857c508b1c872b35bdacfb6e5128b666b3c8ecff322269"
            "2311", 16)),
        (123, 0xf64ba5555fde9df82f972e6bd1c476b4aeca3ea23f884557),
        (442, int(
            "d77aba39c2d32f88079f4c87e25844fcce18fbd0763898784d446118e5a9009a2904f05e"
            "7b967ff34d6f5cb9bbe86abf3d275ca56b834dcf9c4f156fb3ed6314866970ad5b21375d"
            "af43a29e9571baea6ebcc50c7bbb342", 16)),
    )),
)


def cyclotomic_factors(x, n):
    """Compute Phi_e(x) in increasing divisor order and check exact division."""
    factors = {}
    assert x > 1 and x % 6 == 0
    for e in range(1, n + 1):
        if n % e:
            continue
        denominator = prod(f for d, f in factors.items() if e % d == 0)
        value, remainder = divmod(x**e - 1, denominator)
        assert remainder == 0 and value > 0 and gcd(value, 6) == 1
        phi = sum(gcd(j, e) == 1 for j in range(1, e + 1))
        assert value <= (x + 1)**phi
        factors[e] = value
    assert prod(factors.values()) == x**n - 1
    return list(factors.values())


def even_root(target, n, step):
    """Lift the simple root 1 by exactly one ternary digit in each round."""
    y = 1
    modulus = 3
    assert target % 3 == 1 and n % 3 != 0
    for _ in range(1, step):
        lifts = [y + c*modulus for c in range(3)
                 if (pow(y + c*modulus, n, 3*modulus) - target) % (3*modulus) == 0]
        assert len(lifts) == 1
        y = lifts[0]
        modulus *= 3
    if y % 2:
        y += modulus
    assert 0 < y < 2*modulus and y % 2 == 0
    assert (y**n - target) % modulus == 0
    return y


def unit_factors(z, precision, m, n, step, counts):
    """Check the signs of (X^N-1) and of the residue for the final root."""
    assert n % 2 == 0 and n % 3 and step % n == 0
    assert 0 < z < 3**precision and z % 3
    digit = 3**step
    first_modulus = 3**min(step, precision)
    first = z % first_modulus
    if first % 2 == 0:
        first += first_modulus
    factors = [first]
    # Work modulo the full last block, including any digits above s.
    cap = 3**(((precision+step-1)//step)*step)
    current = first
    for j in range(step, precision, step):
        base = 3**j
        modulus = base*digit
        # If j+step exceeds precision, the same integer z lifts the target.
        ratio = (z * pow(current, -1, modulus)) % modulus
        v, rem = divmod(ratio - 1, base)
        assert rem == 0
        r = next(r for r in (2, 4, 6) if (v + r) % 3 == 0)
        ys = [1 + digit] * (r-1) + [even_root(-v-r+1, n, step)]
        assert (v + sum(y**n for y in ys)) % digit == 0
        correction = 1
        for y in ys:
            x = 3**(j//n) * y
            factors.extend(cyclotomic_factors(x, n))
            correction = correction*(x**n-1) % cap
        assert correction % modulus == ratio
        current = current*correction % cap
        assert (current-z) % modulus == 0
        counts[f"r={r}"] += 1
    assert all(0 < f <= 3**m and gcd(f, 6) == 1 for f in factors)
    assert (prod(factors)-z) % 3**precision == 0
    counts["factors"] += len(factors)
    return factors


def check_units():
    counts = Counter()
    for m, n, step, fixtures in UNIT_CASES:
        for precision, z in fixtures:
            factors = unit_factors(z, precision, m, n, step, counts)
            assert all(f*f <= 3**m for f in factors)
            counts["cases"] += 1
    assert counts["cases"] == 32 and counts["factors"] == 6448
    assert all(counts[f"r={r}"] for r in (2, 4, 6))
    print("Scaled unit products", dict(sorted(counts.items())))

    # Use the exact step formula from the manuscript and short local targets.
    exact = Counter()
    for m, n, s in ((32, 2, 16), (640, 10, 150), (1008, 14, 278)):
        phi = sum(gcd(j, n) == 1 for j in range(1, n+1))
        step = n * (m // (4*n*phi))
        assert m >= 8*n*phi and (s+step-1)//step <= n
        factors = unit_factors(3**s-2, s, m, n, step, exact)
        assert len(factors) <= 1+6*n*n
        assert all(f*f <= 3**m for f in factors)
        exact["cases"] += 1
    print("Manuscript step formula", dict(sorted(exact.items())))


def signed_increments(total, m, length, digits, n, step, counts):
    """Combine actual short unit products with signed base-Y carries."""
    y = 3**m
    radix = y**length
    rounds = (digits+length-1)//length
    assert 0 < total < y**digits and total % 2
    current = total
    terms = []
    largest = 0
    for i in range(rounds):
        c = current % radix
        if not c:
            block = 0
            counts["zero blocks"] += 1
        else:
            v = 0
            while c % 3 == 0:
                c //= 3
                v += 1
            if v >= m:
                counts["whole powers of Y"] += 1
            parts = unit_factors(c, length*m-v, m, n, step, counts)
            largest = max(largest, len(parts))
            block = 3**v * prod(parts)
            shift, rest = divmod(v, m)
            chain = [y]*(i*length+shift) + [3**rest] + parts
            assert all(b % 2 and 0 < b <= y for b in chain)
            assert prod(chain) == block * radix**i
            terms.append(block * radix**i)
        current, rem = divmod(current-block, radix)
        assert rem == 0
        assert total == sum(terms)+current*radix**(i+1)
    assert abs(current) < 1+2*y**largest
    counts["negative tails"] += current < 0
    counts["zero tails"] += current == 0
    sign = -1 if current < 0 else 1
    tail = abs(current)
    power = radix**rounds
    while tail:
        tail, digit = divmod(tail, y)
        if digit:
            pieces = (digit,) if digit % 2 else (digit-1, 1)
            counts["even digits split"] += len(pieces) == 2
            terms.extend(sign*c*power for c in pieces)
        power *= y
    assert all(delta % 2 for delta in terms)
    assert sum(terms) == total and len(terms) % 2
    assert sum(map(abs, terms)) <= 5*y**(length*rounds+largest)
    assert len(terms) <= rounds+2*(largest+2)
    return terms


def check_signed_telescope(steps, v, modulus):
    """The additive net W_j=j gives an exact test including v=0."""
    endpoints = [0]
    for delta in steps:
        endpoints.append((endpoints[-1] + delta) % modulus)
    weights = [(h*v+1)**2 % modulus for h in endpoints]
    # Products are formed without division, including when a weight vanishes.
    suffix = [1]*(len(weights)+1)
    for i in range(len(weights)-1, -1, -1):
        suffix[i] = weights[i]*suffix[i+1] % modulus
    left, prefix = 0, 1
    for i, delta in enumerate(steps):
        # C_{-b,v}=-C_{b,v}. Exclude positions, even at repeated endpoints.
        other = prefix*suffix[i+2] % modulus
        left += (delta % modulus)*((endpoints[i+1]+endpoints[i])*v+2)*other
        prefix = prefix*weights[i] % modulus
    end = endpoints[-1]
    right = end*(end*v+2)*prod(weights[1:-1])
    assert (left-right) % modulus == 0


def check_blocks():
    counts = Counter()
    for i in range(600):
        digits = 3 + i % 5
        y = 3**12
        total = 2*i+1 + 2*((i*i+i+1) % (y//2))*y**(digits-1)
        steps = signed_increments(total, 12, 1, digits, 2, 2, counts)
        assert any(delta < 0 for delta in steps)
        check_signed_telescope(steps, i % 11 - 5, 257)
        counts["negative fixtures"] += 1
    # With two-digit blocks, 3^399 has unit part 1 at precision 1, so
    # the first block matches the entire integer and leaves a zero tail.
    for total in (3**399, 3**400, 5*3**601, 3**800-2):
        steps = signed_increments(total, 200, 2, 5, 10, 10, counts)
        check_signed_telescope(steps, 3, 65537)
        counts["two-digit block fixtures"] += 1
    assert counts["negative tails"] == 603 and counts["zero tails"] == 1
    assert counts["whole powers of Y"] and counts["zero blocks"]
    assert counts["even digits split"]
    print("Signed blocks", dict(sorted(counts.items())))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked")
    check_units()
    check_blocks()
    # Explicit repeated endpoints, a zero internal weight, and signed jumps.
    for steps in ((1, -1, 3), (3, -3, 5, -1, -1), (-1, 5, -3)):
        # Negative control at v=0. Using |delta| would change the residue.
        assert 2*sum(map(abs, steps)) % 17 != 2*sum(steps) % 17
        for v in (-1, 0, 1):
            for p in (2, 3, 17):
                check_signed_telescope(steps, v, p)
    print("Additional signed telescope cases", 27, "sign controls", 3)


if __name__ == "__main__":
    main()
