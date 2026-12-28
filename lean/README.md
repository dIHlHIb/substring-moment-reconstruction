# Lean check

Lean 4.19.0 and its bundled core library suffice. Run `sh build.sh` in this directory.
The build checks one source at a time. The final module Main.lean prints the dependencies.
No theorem uses more than propext, Classical.choice and Quot.sound.

**Theorem 1 holds for every real bias strictly between zero and one.**

By dIHlHIb. AI systems wrote this extension. No human has reviewed it. An independent AI reader compared the added Lean statements with the text.
The RelRoots directory contains MIT-licensed arithmetic by the same author from
reliability-roots-high-connectivity. Powers.lean extracts the list and power definitions
and lemmas needed from Graph.lean. Ring, Field, Order, Rationals, Sequences and Reals
supply the checked algebra and Cauchy construction without a separate dependency.

## What is proved and what is not

| Paper | Lean | Status |
|---|---|---|
| Theorem 1, rational p | `main_theorem1` | proved |
| The same bound for ambiguity with full data | `main_theorem1_full` | proved |
| Fixed alphabets, rational letter probabilities | `main_alphabet_theorem1` | proved |
| Fixed alphabets, positive real probabilities | `real_alphabet_theorem1` | proved |
| Theorem 1, real p, moments and full data | `real_uniform`, `real_theorem1` | proved |
| Theorem 2 (algorithm, bit cost, failure probability) | none | **not formalized** |
| §1 full data determine both moments | `main_full_to_moments` | proved |
| §1 counts of readouts, remarks on full data | none | not formalized |
| §2 mirror sums, antisymmetric ternary split h, g | `Mirror.lean`, `main_sameMoments_iff` | proved |
| §2 identity (1), both halves; §3 rows | `Identity.lean`, `main_rows` | proved |
| §2 cyclotomic split, §§3–4 estimates (first proof of Theorem 1) | none | not formalized, not needed |
| §5 the data fix D (input of the sign recovery) | `main_D` | proved |
| §7 interleaving construction, every t | `main_interleave` | proved |
| §7 lower bound on the number of ambiguous words | none | not formalized |
| §7 length-8 example, page 1 length-11 example | `Examples.lean` | proved by `decide` |
| §8 second proof of Theorem 1 | see "How the proof goes" | proved |

## The final statement, compared with Theorem 1

Paper, Theorem 1: *Let the bits of x be independent, each one with fixed probability p strictly
between zero and one. For some c(p) > 0 and all sufficiently large n, the probability that there
exists a binary word y of length n outside {x, x^R} with the same recorded numbers is at most
exp(−c(p)n).*

Lean, `main_theorem1`:

```lean
theorem main_theorem1 (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousMoments x) →
        b2 ^ (n / 2) * (W.map (weight a c)).sum ≤ b1 ^ (n / 2) * (a + c) ^ n
```

Line by line:

* *bits of x, length n*: `Word n = Fin n → Bool`. Positions are numbered from 0 (the paper starts at 1).
* *recorded numbers*: `momA x k` and `momB x k` sum `w` and `w^2` over all `n + 1 − k` windows of length `k`. `SameMoments x y` asks for equality for every `1 ≤ k ≤ n`.
* *some y outside {x, x^R} with the same recorded numbers*: `AmbiguousMoments x := ∃ y, SameMoments x y ∧ y ≠ x ∧ y ≠ rev x`.
* *independent bits with probability p*: `p = a/(a+c)` with positive integers `a, c`. `weight a c x` is a product with one factor for each letter, `a` for a one and `c` for a zero. So `weight a c x / (a+c)^n` is the probability of the word `x`.
* *the probability that ...*: `W` is any list of distinct ambiguous words. For the list of all of them, `(W.map (weight a c)).sum / (a+c)^n` is the probability of ambiguity.
* *at most exp(−c(p) n) for all large n*: the bound is `(b1/b2)^⌊n/2⌋` for `n ≥ n0`. Since `⌊n/2⌋ ≥ n/3` for `n ≥ 2`, this is at most `exp(−c n)` with `c = log(b2/b1)/3`. (If `b1 = 0` the bound is 0.)
* *fixed p*: the constants depend only on `K₀`. They are uniform over all rational `p` with `1/(K₀+1) ≤ p ≤ K₀/(K₀+1)`, and every rational `p` strictly between 0 and 1 is of this kind for some `K₀`.

## Real probabilities

`RealMass.lean` defines iidMass by summing the products of the letter probabilities of the
listed words. `event_list` proves that the entire event has a duplicate-free enumeration.
`real_theorem1` uses that enumeration and the probabilities p and 1−p. For all sufficiently
large n the probability P of ambiguity satisfies b₂^⌊n/2⌋ P ≤ b₁^⌊n/2⌋ with b₁ < b₂.
The bound holds for both types of records. Only its rewriting using exp and log is external.

`Approx.transfer` rounds D times each letter probability upward. For an alphabet of size k
and D ≥ k, the weights sum to at most D+k. If every probability is at least 1/K, the
sum is at most 2K times each weight. The proof uses the integer inequality
D(D+k)^n ≤ D^n(D+(k+2)^n). For each fixed n a positive violation of the real bound
would therefore contradict the integer bound at a sufficiently large D.
`real_uniform` works whenever p and 1−p are at least 1/K. Use K+1 for the interval above.

## The alphabet statement

The paper says: for iid letters from a fixed finite alphabet with fixed positive probabilities, recording both moments of every singleton and two-letter indicator determines the word up to reversal, outside an exponentially small event.

```lean
theorem main_alphabet_theorem1 (k : Nat) (w : Fin k → Nat) (hw : ∀ e, 1 ≤ w e) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      ∀ W : List (AWord k n), W.Nodup → (∀ x, x ∈ W → AmbiguousJoint x) →
        b2 ^ (n / 2) * (W.map (aweight w)).sum
          ≤ k * k * (b1 ^ (n / 2) * ((List.finRange k).map w).sum ^ n)
```

* Letter `e` of `Fin k` has probability `w e / Σ w`, and `aweight w x` is the product of the weights of the letters of `x`.
* `AmbiguousJoint x` says that some `y ∉ {x, x^R}` has `JointSame x y`. `JointSame` means equal moments for the indicator word `pairInd c d` of every `{c, d}`; the case `c = d` gives the singletons.
* The original integer statement above allows dependence on w. The strengthened `alphabet_uniform` uses a bound on total weight divided by each letter weight. Every positive indicator mass contains the weight of at least one letter, which gives the needed uniform binary bound.
* `real_alphabet_uniform` and `real_alphabet_theorem1` in RealAlphabet.lean give the geometric bound with factor k² on the entire ambiguity event for arbitrary positive real letter probabilities summing to one. For fixed k the constants are uniform when the probabilities are bounded below by 1/K.

## How the proof goes

This is the second proof of Theorem 1 in the paper (Section 8). It does not use cyclotomic polynomials or the Fourier estimates of Sections 3–4.

* **Split pair** (`main_split_pair`). For an ambiguous pair, `h = x − y` and `g = x − y^R` are nonzero, antisymmetric and ternary with disjoint supports, and `h g ≡ 0 mod z^(n+1) − 1`.
* **Polynomials modulo 3** (`Poly.lean`, `Factor.lean`). `P3` is the ring of polynomials over the field with three elements. Division with remainder shows that irreducible polynomials are prime (`main_irreducible_prime`). Every nonzero polynomial is a constant times a product of irreducibles (`factorization`). If the product divides `h g`, its factors can be distributed: `D₁ | h`, `D₂ | g`, `D₁ D₂` is the whole product (`distribute`).
* **Number of pairs** (`Count.lean`). Only the multiplicities matter for the at most `3^T` polynomials of degree below `T`, and at most `(n+1)/T` factors have degree `T` or more. So all candidates for `D₁`, and for `D₂`, lie in one list of length `(n+2)^(3^T) · 2^b` with `T b ≤ n + 1`.
* **Prefix injection** (`main_prefix_injection`). An antisymmetric ternary `h` divisible by `D` modulo 3 is determined by its first `⌈(n − deg D)/2⌉` entries. The difference of two such sequences has entries between −2 and 2, so it is zero once it is zero modulo 3.
* **Families** (`main_families`). For each `d`, taking `T = 8d` gives for large `n` a list of at most `2^(n/d)` assignments that covers all split pairs. An `Assignment` (`Assign.lean`) has two sets `V, W` of sequences and prefix lengths `r, s ≤ m = ⌊n/2⌋`, here with `r + s ≤ m + 1`. A ternary member of `V` is determined by its first `r` entries, and likewise for `W` with `s`.
* **Half vector** (`wmass_half`). Only `v = (x_j − x_{n−1−j})_{j<m}` matters. Its entries are independent, with weights `a²+c²` at 0 and `ac` at ±1.
* **Label bound** (`bound_labels`). For an assignment with `r ≤ s`, the event has weight at most `E^r Q^(s−r) B^(m−s)`, where `B = a²+c²`, `Q = (a+c)²` and `E = B + 4ac`.
* **Pivot bound** (`bound_pivots`, from the rows of §3). The event has weight at most `3^r B^⌊(m−r+1)/2⌋ Q^(m−⌊(m−r+1)/2⌋)`.
* **Combination** (`assignment_bound`). With `J = 17((K₀+1)^4 − 1)`, the weight `X` of one assignment satisfies `B^J X^(J+2) ≤ B^m Q^((J+1)m+J)`. This decays like `(B/Q)^(m/(J+2))`. Summing over the assignments gives `theorem1`, stated with the recursive sum `wmass`. `Explicit.lean` restates it with products over letters and lists of words.

## Files

`Sums`, `Defs`, `Mirror`, `Identity`, `Full`, `Interleave`, `Alphabet`, `Examples`, `Square`,
`Pivot`, `Measure`, `Counting`, `Bridge`, `Assign`, `Bounds`, `Combine`, `Reduce`, `Asymp`,
`Cyclic`, `Poly`, `Factor`, `Count`, `Theorem1`, `Family`, `AlphabetProb`, `Explicit`, `Checks`,
`RealMass`, `RealBinary`, `RealAlphabet` and `Main`, in build order after the RelRoots arithmetic.

The original version reports that each of the following mutations made a proof fail. The new build checks the unmodified statements.

* weakening the prefix-injection condition to `n ≤ d + 2r + 1`, or dropping `D 0 ≠ 0` there;
* weakening the degree condition on a divisor pair to `n ≤ deg D₁ + deg D₂ + 1`, or strengthening the prefix condition to `r + s ≤ m`;
* replacing `z^N − 1` by `z^N + 1`, or stating the cyclic product modulo `z^n − 1`;
* the cut-off `T = d` instead of `T = 8d`;
* counting `2^T` instead of `3^T` polynomials of degree below `T`;
* counting constants as irreducible (this breaks the degree count in `Count.lean`);
* dropping "distinct" for the list `W` in Theorem 1;
* replacing 17 by 16 in the constant `J`;
* replacing the factor `k²` by `k` in the alphabet bound;
* changing one bit of the length-11 example, or an expected point mass of `wmass`.
