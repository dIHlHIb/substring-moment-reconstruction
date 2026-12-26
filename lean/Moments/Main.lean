import Moments.RealAlphabet
import Moments.Checks
import Moments.Explicit
import Moments.Alphabet
import Moments.Square
/-!
# Main statements and their axioms

The real-bias results are `real_theorem1` and `real_alphabet_theorem1`.
Their integer-weight counterparts follow below.
Definitions needed to read `main_theorem1`:

* `Defs.lean`: `Word`, `rev`, `win`, `momA`, `momB`, `SameMoments`, `AmbiguousMoments`;
* `Explicit.lean`: `weight a c x`, the product over the letters of `x` of `a` (for a one) or `c`
  (for a zero), built from `prodFin`.

The alphabet version also uses `AWord`, `arev`, `pairInd`, `JointSame` (`Alphabet.lean`),
`AmbiguousJoint` (`AlphabetProb.lean`) and `aweight` (`Explicit.lean`). The remaining results are
steps of the paper or of the proof. Each line below restates a proved result with its full type.
-/

namespace Moments

/-- Same moments ⇔ same mirror sums and zero product sums of `h = x - y`, `g = x - y^R`. -/
theorem main_sameMoments_iff {n : Nat} (x y : Word n) :
    SameMoments x y ↔ SameMirror x y ∧
      ∀ k, 1 ≤ k → k ≤ n → sumTo (fun i => win (hDiff x y) i k * win (gDiff x y) i k) (n + 1 - k) = 0 :=
  sameMoments_iff x y

/-- Full data determine the moments. -/
theorem main_full_to_moments {n : Nat} {x y : Word n} (h : SameFull x y) : SameMoments x y :=
  sameFull_sameMoments h

/-- Identity (1), first half, and the rows of Section 3. -/
theorem main_rows {n : Nat} {x y : Word n} (hxy : SameMoments x y) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    sumTo (fun i => hDiff x y i * pre (gDiff x y) (j - 1 - i)) (j - 1)
      = pre (hDiff x y) j * pre (gDiff x y) j :=
  rows hxy j hj1 hj

/-- The cyclic product: `h g ≡ 0 mod z^(n+1) - 1`. -/
theorem main_cyclic {n : Nat} {x y : Word n} (hxy : SameMoments x y) :
    ∀ t, t < n + 1 → fold (n + 1) 3 (conv (hDiff x y) (gDiff x y)) t = 0 :=
  cyclic_product hxy

/-- Section 5 input: the moments determine `D`, and `2 D` is a sum of squared window weights of `v`. -/
theorem main_D {n : Nat} {x y : Word n} (hxy : SameMoments x y) (j : Nat) (hj : j ≤ n) :
    Dcoef x j = Dcoef y j :=
  (D_determined hxy j hj).1

/-- Irreducible polynomials over the field with three elements are prime. -/
theorem main_irreducible_prime {f a b : P3} (hf : Irr f) (hab : Dv f (a * b)) : Dv f a ∨ Dv f b := by
  by_cases hb : Dv f b
  · exact Or.inr hb
  · obtain ⟨k, hk⟩ := a.2.2
    exact Or.inl (irr_prime hf hb k a hk hab)

/-- Prefix injection modulo 3: if `D` has degree `d` and `D 0 ≠ 0`, an antisymmetric sequence
of length `n` divisible by `D` is determined modulo 3 by its first `r` entries, once `n ≤ d + 2 r`. -/
theorem main_prefix_injection (D : P3) (d n r : Nat) (hD : Deg D d) (h0 : D.1 0 ≠ 0) (hr : n ≤ d + 2 * r)
    (h h' : Nat → Int) (ah : Antisym h n) (ah' : Antisym h' n) (dh : DvSeq n D h) (dh' : DvSeq n D h')
    (agree : ∀ j, j < r → h j = h' j) : ∀ j, h j % 3 = h' j % 3 :=
  prefix_injection3 D d n r hD h0 hr h h' ah ah' dh dh' agree

/-- The families of assignments that replace the frequency splits: size `2^{o(n)}`. -/
theorem main_families : ∀ d, 1 ≤ d → ∃ n1, ∀ n, n1 ≤ n → ∃ F : SplitFamily n, F.fam.length ^ d ≤ 2 ^ n :=
  families

/-- Every ambiguous pair gives a split pair (including the cyclic product). -/
theorem main_split_pair {n : Nat} {x y : Word n} (hxy : SameMoments x y) (h1 : y ≠ x) (h2 : y ≠ rev x) :
    SplitPair n (hDiff x y) (gDiff x y) :=
  splitPair_of_ambiguous hxy h1 h2

/-- **Theorem 1.** For every `K₀ ≥ 1` there are integers `b₁ < b₂` and `n₀` such that for all
`n ≥ n₀` and all positive integers `a ≤ K₀ c`, `c ≤ K₀ a`: any list `W` of distinct words of length
`n`, each ambiguous for the two moments, has total weight at most `(b₁/b₂)^⌊n/2⌋ (a+c)^n`.
Dividing by `(a+c)^n` gives the probability for independent bits equal to 1 with probability
`p = a/(a+c)`. No further hypothesis. -/
theorem main_theorem1 (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousMoments x) →
        b2 ^ (n / 2) * (W.map (weight a c)).sum ≤ b1 ^ (n / 2) * (a + c) ^ n :=
  theorem1_explicit K₀ hK₀

/-- The same bound for ambiguity with full composition data. -/
theorem main_theorem1_full (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousFull x) →
        b2 ^ (n / 2) * (W.map (weight a c)).sum ≤ b1 ^ (n / 2) * (a + c) ^ n :=
  theorem1_full K₀ hK₀

/-- **Alphabet version**, for letters of `Fin k` with integer weights `w e ≥ 1`. -/
theorem main_alphabet_theorem1 (k : Nat) (w : Fin k → Nat) (hw : ∀ e, 1 ≤ w e) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      ∀ W : List (AWord k n), W.Nodup → (∀ x, x ∈ W → AmbiguousJoint x) →
        b2 ^ (n / 2) * (W.map (aweight w)).sum
          ≤ k * k * (b1 ^ (n / 2) * ((List.finRange k).map w).sum ^ n) :=
  alphabet_explicit k w hw

/-- Section 7: for every `t = m + 1` and nonpalindromic separator, ambiguity for full data. -/
theorem main_interleave {m : Nat} (s : Word m) (hs : s ≠ rev s) :
    SameFull (inter s) (inter (rev s)) ∧ AmbiguousFull (inter s) ∧ AmbiguousMoments (inter s) :=
  interleave_ambiguous s hs

/-- Alphabets: the orientation step. -/
theorem main_alphabet {a n : Nat} (x y : AWord a n)
    (hx : ∀ c d : Fin a, ¬ AmbiguousMoments (pairInd c d x)) (hxy : JointSame x y) :
    y = x ∨ y = arev x :=
  alphabet_orientation x y hx hxy

end Moments

#print axioms Moments.main_sameMoments_iff
#print axioms Moments.main_full_to_moments
#print axioms Moments.main_rows
#print axioms Moments.main_cyclic
#print axioms Moments.main_D
#print axioms Moments.main_irreducible_prime
#print axioms Moments.main_prefix_injection
#print axioms Moments.main_families
#print axioms Moments.main_split_pair
#print axioms Moments.main_theorem1
#print axioms Moments.main_theorem1_full
#print axioms Moments.main_alphabet_theorem1
#print axioms Moments.main_interleave
#print axioms Moments.main_alphabet
#print axioms Moments.example11_moments
#print axioms Moments.example8
#print axioms RelRoots.Real.complete
#print axioms Moments.Approx.transfer
#print axioms Moments.event_list
#print axioms Moments.real_uniform
#print axioms Moments.real_theorem1
#print axioms Moments.alphabet_uniform
#print axioms Moments.real_alphabet_uniform
#print axioms Moments.real_alphabet_theorem1
