"""Direct test of the binary statement using integer masks. Python 3.9+."""
from collections import defaultdict


def census(n):
    # A k-window at offset i is a translated mask of k low bits.
    pop = [bin(x).count("1") for x in range(1 << n)]
    rev = [int(format(x, f"0{n}b")[::-1], 2) for x in range(1 << n)]
    masks = [[((1 << k) - 1) << i for i in range(n - k + 1)]
             for k in range(1, n + 1)]
    digit = [(n+1)**w for w in range(n+1)]
    moments, decks = defaultdict(list), defaultdict(list)
    for x in range(1 << n):
        key, deck = [], []
        for row in masks:
            weights = [pop[x & mask] for mask in row]
            key.extend((sum(weights), sum(w*w for w in weights)))
            # Digits in base n+1 are the multiplicities of the weights.
            deck.append(sum(digit[w] for w in weights))
        moments[tuple(key)].append(x)
        decks[tuple(deck)].append(x)

    def bad(groups):
        result = set()
        for group in groups.values():
            members = set(group)
            for x in group:
                if rev[x] not in members:
                    raise AssertionError("reversal missing")
                if members - {x, rev[x]}:
                    result.add(x)
        return result

    a, b = bad(moments), bad(decks)
    if not b <= a:
        raise AssertionError("full tie lost")
    if n == 11:
        for x in (int("00100111001", 2), int("00110110001", 2)):
            if x not in a - b:
                raise AssertionError("separation missing")
    # Weight each individual word by (1/3)^ones (2/3)^zeros.
    return (len(a), len(b), len(moments), len(decks),
            sum(2**(n-pop[x]) for x in a))


if __name__ == "__main__":
    print("n bad_moment bad_full moment_keys full_keys 3^n*Pr_bad_moment(p=1/3)")
    for n in range(1, 15):
        print(n, *census(n))
