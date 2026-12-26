import Moments.Reduce
import Moments.Asymp
import Moments.Cyclic
/-!
# From split families to the probability bound

`splitPair_of_ambiguous` collects what `h = x - y`, `g = x - y^R` satisfy for an ambiguous pair.
`theorem1_of_split` proves the exponential bound from families of assignments of
subexponential size. Such families are constructed in `Family.lean`, which
also states the result without this hypothesis (`theorem1`).
-/

namespace Moments
open Classical

/-- The conditions that `h = x - y` and `g = x - y^R` satisfy for an ambiguous pair (proved in
`splitPair_of_ambiguous`): both vanish from `n` on, are antisymmetric (`h_{n-1-j} = -h_j`),
take values in `{-1, 0, 1}` with disjoint supports, are both nonzero, and their product is
divisible by `z^(n+1) - 1` (`fold` reduces modulo `z^(n+1) - 1`; three blocks suffice since the
product has degree below `2n`). -/
def SplitPair (n : Nat) (h g : Nat → Int) : Prop :=
  (∀ j, n ≤ j → h j = 0 ∧ g j = 0) ∧ Antisym h n ∧ Antisym g n ∧
  (∀ j, j < n → (h j = -1 ∨ h j = 0 ∨ h j = 1) ∧ (g j = -1 ∨ g j = 0 ∨ g j = 1) ∧ h j * g j = 0) ∧
  (∃ j, j < n ∧ h j ≠ 0) ∧ (∃ j, j < n ∧ g j ≠ 0) ∧
  (∀ t, t < n + 1 → fold (n + 1) 3 (conv h g) t = 0)

/-- A finite list of assignments for length `n` (half length `n / 2`) such that every split pair
`h, g` lies in `V × W` of one of them. Constructed in `Family.lean`. -/
structure SplitFamily (n : Nat) where
  fam : List (Assignment (n / 2))
  dims : ∀ A ∈ fam, A.r + A.s ≤ n / 2 + 1
  cover : ∀ h g : Nat → Int, SplitPair n h g → ∃ A ∈ fam, A.V h ∧ A.W g

theorem splitPair_of_ambiguous {n : Nat} {x y : Word n} (hxy : SameMoments x y) (h1 : y ≠ x)
    (h2 : y ≠ rev x) : SplitPair n (hDiff x y) (gDiff x y) := by
  have hm := ((sameMoments_iff x y).1 hxy).1
  have w := wit_of_ambiguous hxy h1 h2
  refine ⟨fun j hj => ⟨?_, ?_⟩, hDiff_antisym hm, gDiff_antisym hm, fun j hj => ?_, ?_, ?_,
    cyclic_product hxy⟩
  · unfold hDiff; rw [bit_out x j hj, bit_out y j hj]; rfl
  · unfold gDiff; rw [bit_out x j hj, bit_out (rev y) j hj]; rfl
  · have := split_props hm j hj
    refine ⟨by omega, by omega, this.1⟩
  · obtain ⟨j, hj, hne⟩ := w.2.1; exact ⟨j, by omega, hne⟩
  · obtain ⟨j, hj, hne⟩ := w.2.2.1; exact ⟨j, by omega, hne⟩

theorem tmass_lsum (ω : Int → Nat) (k : Nat) {α : Type} (F : α → List Int → Nat) :
    ∀ L : List α, tmass ω k (fun u => (L.map (fun A => F A u)).sum)
      = (L.map (fun A => tmass ω k (F A))).sum := by
  intro L; induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact tmass_zero ω k
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := tmass_add ω k (F a) (fun u => (L.map (fun A => F A u)).sum)
    simp only at this; rw [this, ih]

theorem le_lsum {α : Type} (f : α → Nat) : ∀ (L : List α) (A : α), A ∈ L → f A ≤ (L.map f).sum := by
  intro L; induction L with
  | nil => intro A h; cases h
  | cons a L ih =>
    intro A h
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; omega
    · have := ih A h; omega

theorem lsum_le {α : Type} (f : α → Nat) (C M : Nat) : ∀ L : List α, (∀ A ∈ L, C * f A ≤ M) →
    C * (L.map f).sum ≤ L.length * M := by
  intro L; induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    omega

/-- **The bound of Theorem 1 from split families.** For every bias bound `K₀`, there are
integers `b₁ < b₂` such that, for all large `n` and every rational bias `p = a/(a+c)` with
`a ≤ K₀ c` and `c ≤ K₀ a`, the probability that a random word is ambiguous for the moments
is at most `(b₁/b₂)^⌊n/2⌋`. Here `wmass a c n P` is the weight `Σ_x a^{#1(x)} c^{#0(x)}` of the
words satisfying `P`, so `wmass a c n P / (a+c)^n` is the probability of `P`. -/
theorem theorem1_of_split
    (H : ∀ d, 1 ≤ d → ∃ n1, ∀ n, n1 ≤ n → ∃ F : SplitFamily n, F.fam.length ^ d ≤ 2 ^ n)
    (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      b2 ^ (n / 2) * wmass a c n (fun x => ind (AmbiguousMoments x)) ≤ b1 ^ (n / 2) * (a + c) ^ n := by
  obtain ⟨J, hJ⟩ : ∃ J, J = 17 * ((K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1) := ⟨_, rfl⟩
  have hXY := ratio_choice K₀ (J + 2)
  generalize hβ1 : (J + 2) * (K₀ + 1) + 1 = β1 at hXY
  have hY1 : 1 ≤ (β1 + 1) ^ (J + 2) * K₀ := Nat.mul_le_mul (Nat.pow_pos (by omega)) hK₀
  generalize hY : (β1 + 1) ^ (J + 2) * K₀ = Y at hY1
  obtain ⟨n1, hn1⟩ := H ((J + 2) * (4 * Y)) (Nat.mul_pos (show 0 < J + 2 by omega) (show 0 < 4 * Y by omega))
  refine ⟨β1, β1 + 1, by omega, n1 + 2 * (2 * (Y * J) + 2 * Y), ?_⟩
  intro n hn a c ha hc h1 h2
  obtain ⟨F, hK⟩ := hn1 n (by omega)
  generalize hL : F.fam = L at hK
  have hdims : ∀ A ∈ L, A.r + A.s ≤ n / 2 + 1 := hL ▸ F.dims
  have hcover : ∀ h g : Nat → Int, SplitPair n h g → ∃ A ∈ L, A.V h ∧ A.W g := hL ▸ F.cover
  -- the probability bound for one assignment
  have hS := large_m K₀ J β1 (β1 + 1) L.length (n / 2) n hK₀ hXY (by rw [hY]; exact hK)
    (by omega) (by rw [hY]; omega) (by omega)
  have hB : 1 ≤ a * a + c * c := by have := Nat.mul_le_mul ha ha; omega
  have CJ := choice_J K₀ a c hK₀ ha hc h1 h2
  rw [← hJ] at CJ
  have each : ∀ A ∈ L, ((β1 + 1) ^ (n / 2) * L.length) * tmass (hw a c) (n / 2) (fun u => ind (A.Ev u))
      ≤ β1 ^ (n / 2) * ((a + c) * (a + c)) ^ (n / 2) := by
    intro A hA
    exact per_m (a * a + c * c) ((a + c) * (a + c)) K₀ J (n / 2) L.length _ β1 (β1 + 1) hB (Q_le_2B a c)
      (bias_B K₀ a c h1 h2) (assignment_bound a c (n / 2) J A (hdims A hA) CJ hB) hS
  have hsum := lsum_le (fun A => tmass (hw a c) (n / 2) (fun u => ind (A.Ev u))) _ _ L each
  -- the union bound over the family
  have hsum' : (β1 + 1) ^ (n / 2) * (L.map (fun A => tmass (hw a c) (n / 2) (fun u => ind (A.Ev u)))).sum
      ≤ β1 ^ (n / 2) * ((a + c) * (a + c)) ^ (n / 2) := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · rw [List.length_eq_zero_iff.1 h0]; simp
    · apply Nat.le_of_mul_le_mul_left _ h0
      calc L.length * ((β1 + 1) ^ (n / 2) * _) = ((β1 + 1) ^ (n / 2) * L.length) * _ := by ac_rfl
        _ ≤ _ := hsum
  have hamb : ∀ x : Word n, ind (AmbiguousMoments x)
      ≤ (L.map (fun A => ind (A.Ev (half x)))).sum := by
    intro x
    by_cases hx : AmbiguousMoments x
    · obtain ⟨y, hxy, hy1, hy2⟩ := hx
      obtain ⟨A, hA, hv, hw⟩ := hcover _ _ (splitPair_of_ambiguous hxy hy1 hy2)
      have := le_lsum (fun A => ind (A.Ev (half x))) L A hA
      have hev : A.Ev (half x) := ⟨_, _, wit_of_ambiguous hxy hy1 hy2, hv, hw⟩
      simp only [ind, hev, if_true] at this
      simp only [ind, show AmbiguousMoments x from ⟨y, hxy, hy1, hy2⟩, if_true]; exact this
    · simp only [ind, hx, if_false]; exact Nat.zero_le _
  have hw1 := wmass_mono a c n _ _ hamb
  have hw2 := wmass_half a c n (fun u => (L.map (fun A => ind (A.Ev u))).sum)
  have hw3 := tmass_lsum (hw a c) (n / 2) (fun A u => ind (A.Ev u)) L
  simp only at hw2 hw3
  rw [hw2, hw3] at hw1
  have hn2 : (a + c) ^ n = (a + c) ^ (n % 2) * ((a + c) * (a + c)) ^ (n / 2) := by
    conv => lhs; rw [← Nat.mod_add_div n 2]
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_two]
  calc (β1 + 1) ^ (n / 2) * wmass a c n (fun x => ind (AmbiguousMoments x))
      ≤ (β1 + 1) ^ (n / 2) * ((a + c) ^ (n % 2) *
          (L.map (fun A => tmass (hw a c) (n / 2) (fun u => ind (A.Ev u)))).sum) := Nat.mul_le_mul_left _ hw1
    _ = (a + c) ^ (n % 2) * ((β1 + 1) ^ (n / 2) *
          (L.map (fun A => tmass (hw a c) (n / 2) (fun u => ind (A.Ev u)))).sum) := by ac_rfl
    _ ≤ (a + c) ^ (n % 2) * (β1 ^ (n / 2) * ((a + c) * (a + c)) ^ (n / 2)) := Nat.mul_le_mul_left _ hsum'
    _ = _ := by rw [hn2]; ac_rfl

end Moments
