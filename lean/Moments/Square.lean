import Moments.Identity
/-!
# Section 5 of the paper, first step: the data determine `D`

Write `c = x + x^R` and `v = x - x^R`, with prefix sums `V`. Then
`4 B_k = Σ_i w_{i,k}(c)^2 + Σ_i w_{i,k}(v)^2`, the mirror sums fix `c`, and
`Σ_i w_{i,k}(v)^2 = 2 D_{n-k}` with `D_j = Σ_{i≤j} V_i^2 - Σ_{i≤j} V_i V_{j-i}`.
So equal moments give equal `D`, which is the input of the root extraction in Section 5.
-/

namespace Moments

/-- `c = x + x^R`. -/
def cSum {n : Nat} (x : Word n) (j : Nat) : Int := bit x j + bit (rev x) j
/-- `v = x - x^R`. -/
def vDiff {n : Nat} (x : Word n) (j : Nat) : Int := bit x j - bit (rev x) j

/-- `D_j = Σ_{i≤j} V_i^2 - Σ_{i≤j} V_i V_{j-i}` for the prefix sums `V` of `v = x - x^R`. -/
def Dcoef {n : Nat} (x : Word n) (j : Nat) : Int :=
  sumTo (fun i => pre (vDiff x) i * pre (vDiff x) i) (j + 1)
    - sumTo (fun i => pre (vDiff x) i * pre (vDiff x) (j - i)) (j + 1)

theorem vDiff_antisym {n : Nat} (x : Word n) : Antisym (vDiff x) n := by
  intro j hj
  unfold vDiff
  rw [bit_rev x j hj, bit_rev x (n - 1 - j) (by omega)]
  have : n - 1 - (n - 1 - j) = j := by omega
  rw [this]; omega

theorem cSum_sym {n : Nat} (x : Word n) : Sym (cSum x) n := by
  intro j hj
  unfold cSum
  rw [bit_rev x j hj, bit_rev x (n - 1 - j) (by omega)]
  have : n - 1 - (n - 1 - j) = j := by omega
  rw [this]; omega

theorem four_momB {n : Nat} (x : Word n) (k : Nat) (hk : k ≤ n) :
    4 * momB x k = sumTo (fun i => win (cSum x) i k * win (cSum x) i k) (n + 1 - k)
      + sumTo (fun i => win (vDiff x) i k * win (vDiff x) i k) (n + 1 - k) := by
  have cross := cross_antisym_sym (vDiff_antisym x) (cSum_sym x) k hk
  unfold momB
  rw [← sumTo_mul_left, ← sumTo_add]
  have e : ∀ i, i < n + 1 - k → 4 * (win (bit x) i k * win (bit x) i k)
      = win (cSum x) i k * win (cSum x) i k + win (vDiff x) i k * win (vDiff x) i k
        + 2 * (win (vDiff x) i k * win (cSum x) i k) := by
    intro i hi
    have w2 : 2 * win (bit x) i k = win (cSum x) i k + win (vDiff x) i k := by
      unfold cSum vDiff; rw [win_add, win_sub]; omega
    have : 4 * (win (bit x) i k * win (bit x) i k)
        = (2 * win (bit x) i k) * (2 * win (bit x) i k) := by
      generalize win (bit x) i k = a
      calc 4 * (a * a) = 2 * (2 * (a * a)) := by omega
        _ = 2 * (a * (2 * a)) := by rw [Int.mul_left_comm a 2 a]
        _ = (2 * a) * (2 * a) := (Int.mul_assoc _ _ _).symm
    rw [this, w2]
    generalize win (cSum x) i k = a; generalize win (vDiff x) i k = b
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]; omega
  rw [sumTo_congr e, sumTo_add, sumTo_mul_left, cross]; omega

/-- Equal moments give equal `Σ_i w_{i,k}(v)^2` at every length. -/
theorem vEnergy_eq {n : Nat} {x y : Word n} (hxy : SameMoments x y) (k : Nat) (hk1 : 1 ≤ k)
    (hk : k ≤ n) :
    sumTo (fun i => win (vDiff x) i k * win (vDiff x) i k) (n + 1 - k)
      = sumTo (fun i => win (vDiff y) i k * win (vDiff y) i k) (n + 1 - k) := by
  have hm : SameMirror x y := ((sameMoments_iff x y).1 hxy).1
  have cc : sumTo (fun i => win (cSum x) i k * win (cSum x) i k) (n + 1 - k)
      = sumTo (fun i => win (cSum y) i k * win (cSum y) i k) (n + 1 - k) := by
    apply sumTo_congr; intro i hi
    have : win (cSum x) i k = win (cSum y) i k := by
      apply win_congr; intro j _ hj
      unfold cSum; rw [bit_rev x j (by omega), bit_rev y j (by omega)]; exact hm j (by omega)
    rw [this]
  have := four_momB x k hk; have := four_momB y k hk
  have := (hxy k hk1 hk).2
  omega

/-- **Section 5.** Equal moments give the same polynomial `D` (all coefficients `0 ≤ j ≤ n`;
the upper half is its mirror image in the paper). Moreover `2 D_j` is the sum of squared
window weights of `v` at length `n - j`. -/
theorem D_determined {n : Nat} {x y : Word n} (hxy : SameMoments x y) (j : Nat) (hj : j ≤ n) :
    Dcoef x j = Dcoef y j ∧
    2 * Dcoef x j = sumTo (fun i => win (vDiff x) i (n - j) * win (vDiff x) i (n - j))
      (n + 1 - (n - j)) := by
  have ex := product_expansion (vDiff_antisym x) (vDiff_antisym x) j hj
  have ey := product_expansion (vDiff_antisym y) (vDiff_antisym y) j hj
  have hD : 2 * Dcoef x j = sumTo (fun i => win (vDiff x) i (n - j) * win (vDiff x) i (n - j))
      (n + 1 - (n - j)) := by rw [ex]; unfold Dcoef; omega
  refine ⟨?_, hD⟩
  by_cases hjn : j = n
  · subst hjn
    have z : ∀ (z : Word j), sumTo (fun i => win (vDiff z) i (j - j) * win (vDiff z) i (j - j))
        (j + 1 - (j - j)) = 0 := fun z => sumTo_eq_zero (fun i _ => by simp [win_zero])
    have := z x; have := z y
    unfold Dcoef at *; omega
  · have := vEnergy_eq hxy (n - j) (by omega) (by omega)
    unfold Dcoef at *; omega

end Moments
