import Moments.Defs
/-!
# Section 2 of the paper: mirror sums and the product identity

`SameMoments x y` holds exactly when the mirror sums `x_j + x_{n-1-j}` agree and, at every
length, the window weights of `h = x - y` and `g = x - y^R` have zero sum of products.
-/

namespace Moments

theorem bit_nonneg {n : Nat} (x : Word n) (j : Nat) : 0 ≤ bit x j := by
  unfold bit; split <;> (try split) <;> omega

theorem bit_le_one {n : Nat} (x : Word n) (j : Nat) : bit x j ≤ 1 := by
  unfold bit; split <;> (try split) <;> omega

theorem bit_rev {n : Nat} (x : Word n) (j : Nat) (hj : j < n) :
    bit (rev x) j = bit x (n - 1 - j) := by
  unfold bit rev
  simp only [hj, dite_true]
  have : n - 1 - j < n := by omega
  simp only [this, dite_true]

theorem win_add (f g : Nat → Int) (i k : Nat) :
    win (fun j => f j + g j) i k = win f i k + win g i k := sumTo_add _ _ _

theorem win_sub (f g : Nat → Int) (i k : Nat) :
    win (fun j => f j - g j) i k = win f i k - win g i k := sumTo_sub _ _ _

theorem win_congr {f g : Nat → Int} {i k : Nat} (h : ∀ j, i ≤ j → j < i + k → f j = g j) :
    win f i k = win g i k :=
  sumTo_congr (fun j hj => h (i + j) (by omega) (by omega))

theorem win_zero (f : Nat → Int) (i : Nat) : win f i 0 = 0 := rfl

/-- A window read backwards. -/
theorem win_reflect (f : Nat → Int) (n i k : Nat) (hik : i + k ≤ n) :
    win f (n - k - i) k = win (fun j => f (n - 1 - j)) i k := by
  unfold win
  rw [← sumTo_rev]
  apply sumTo_congr; intro j hj; congr 1; omega

/-- Prefix sums. -/
def pre (f : Nat → Int) (i : Nat) : Int := sumTo f i

theorem pre_succ (f : Nat → Int) (i : Nat) : pre f (i + 1) = pre f i + f i := rfl

theorem win_eq_pre (f : Nat → Int) (i k : Nat) : win f i k = pre f (i + k) - pre f i := by
  unfold win pre; rw [sumTo_split]; omega

/-- Sum of all windows of length `k` of a sequence supported on `0, …, n-1`. -/
def sumWin (f : Nat → Int) (n k : Nat) : Int := sumTo (fun i => win f i k) (n + 1 - k)

/-- Closed form through `Q(a) = Σ_{i<a} pre f i`. -/
theorem sumWin_closed (f : Nat → Int) (n k : Nat) (hk : k ≤ n + 1) :
    sumWin f n k = sumTo (pre f) (n + 1) - sumTo (pre f) k - sumTo (pre f) (n + 1 - k) := by
  unfold sumWin
  have h1 : sumTo (fun i => win f i k) (n + 1 - k)
      = sumTo (fun i => pre f (k + i)) (n + 1 - k) - sumTo (pre f) (n + 1 - k) := by
    rw [← sumTo_sub]; apply sumTo_congr; intro i _; rw [win_eq_pre, Nat.add_comm i k]
  have h2 := sumTo_split (pre f) k (n + 1 - k)
  have h3 : k + (n + 1 - k) = n + 1 := by omega
  rw [h3] at h2
  rw [h1]; omega

/-- The second difference of window sums recovers mirror sums (paper, Section 2). -/
theorem second_difference (f : Nat → Int) (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 * sumWin f n k - sumWin f n (k - 1) - sumWin f n (k + 1) = f (k - 1) + f (n - k) := by
  rw [sumWin_closed f n k (by omega), sumWin_closed f n (k-1) (by omega),
    sumWin_closed f n (k+1) (by omega)]
  have e1 : sumTo (pre f) (k + 1) = sumTo (pre f) k + pre f k := rfl
  have e2 : sumTo (pre f) k = sumTo (pre f) (k - 1) + pre f (k - 1) := by
    have := sumTo_succ (pre f) (k - 1); rwa [Nat.sub_add_cancel hk1] at this
  have e3 : sumTo (pre f) (n + 1 - (k - 1)) = sumTo (pre f) (n + 1 - k) + pre f (n + 1 - k) := by
    have : n + 1 - (k - 1) = (n + 1 - k) + 1 := by omega
    rw [this]; rfl
  have e4 : sumTo (pre f) (n + 1 - k) = sumTo (pre f) (n + 1 - (k + 1)) + pre f (n - k) := by
    have : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
    rw [this]; simp only [sumTo_succ]; congr 2; omega
  have p1 : pre f k = pre f (k - 1) + f (k - 1) := by
    have := sumTo_succ f (k - 1); unfold pre; rwa [Nat.sub_add_cancel hk1] at this
  have p2 : pre f (n + 1 - k) = pre f (n - k) + f (n - k) := by
    have : n + 1 - k = (n - k) + 1 := by omega
    unfold pre; rw [this]; rfl
  omega

theorem momA_eq (x : Word n) (k : Nat) : momA x k = sumWin (bit x) n k := rfl

theorem sumWin_zero (f : Nat → Int) (n : Nat) : sumWin f n 0 = 0 :=
  sumTo_eq_zero (fun _ _ => rfl)

theorem sumWin_top (f : Nat → Int) (n : Nat) : sumWin f n (n + 1) = 0 := by
  unfold sumWin; simp

/-- Equal first moments give equal mirror sums. -/
theorem mirror_of_momA {n : Nat} (x y : Word n)
    (h : ∀ k, 1 ≤ k → k ≤ n → momA x k = momA y k) :
    ∀ j, j < n → bit x j + bit x (n - 1 - j) = bit y j + bit y (n - 1 - j) := by
  intro j hj
  have hall : ∀ k, k ≤ n + 1 → sumWin (bit x) n k = sumWin (bit y) n k := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [sumWin_zero, sumWin_zero]
    by_cases ht : k = n + 1
    · subst ht; rw [sumWin_top, sumWin_top]
    exact h k (by omega) (by omega)
  have ex := second_difference (bit x) n (j + 1) (by omega) (by omega)
  have ey := second_difference (bit y) n (j + 1) (by omega) (by omega)
  rw [hall (j+1) (by omega), hall (j + 1 - 1) (by omega), hall (j + 1 + 1) (by omega)] at ex
  have : n - (j + 1) = n - 1 - j := by omega
  rw [this] at ex ey
  simp only [Nat.add_sub_cancel] at ex ey
  omega

/-! ## Antisymmetric and symmetric sequences -/

/-- `f_{n-1-j} = -f_j` on the word. -/
def Antisym (f : Nat → Int) (n : Nat) : Prop := ∀ j, j < n → f (n - 1 - j) = - f j
/-- `f_{n-1-j} = f_j` on the word. -/
def Sym (f : Nat → Int) (n : Nat) : Prop := ∀ j, j < n → f (n - 1 - j) = f j

theorem win_antisym {f : Nat → Int} {n : Nat} (hf : Antisym f n) (i k : Nat) (hik : i + k ≤ n) :
    win f (n - k - i) k = - win f i k := by
  rw [win_reflect f n i k hik]
  unfold win; rw [← sumTo_neg]
  exact sumTo_congr (fun j hj => hf (i + j) (by omega))

theorem win_sym {f : Nat → Int} {n : Nat} (hf : Sym f n) (i k : Nat) (hik : i + k ≤ n) :
    win f (n - k - i) k = win f i k := by
  rw [win_reflect f n i k hik]
  exact sumTo_congr (fun j hj => hf (i + j) (by omega))

theorem sumWin_antisym {f : Nat → Int} {n : Nat} (hf : Antisym f n) (k : Nat) (hk : k ≤ n) :
    sumWin f n k = 0 := by
  have h := sumTo_rev (fun i => win f i k) (n + 1 - k)
  have h2 : sumTo (fun i => win f ((n + 1 - k) - 1 - i) k) (n + 1 - k)
      = sumTo (fun i => - win f i k) (n + 1 - k) := by
    apply sumTo_congr; intro i hi
    have : n + 1 - k - 1 - i = n - k - i := by omega
    rw [this, win_antisym hf i k (by omega)]
  rw [h2, sumTo_neg] at h
  unfold sumWin; omega

theorem cross_antisym_sym {f s : Nat → Int} {n : Nat} (hf : Antisym f n) (hs : Sym s n)
    (k : Nat) (hk : k ≤ n) :
    sumTo (fun i => win f i k * win s i k) (n + 1 - k) = 0 := by
  have h := sumTo_rev (fun i => win f i k * win s i k) (n + 1 - k)
  have h2 : sumTo (fun i => win f ((n + 1 - k) - 1 - i) k * win s ((n + 1 - k) - 1 - i) k)
        (n + 1 - k)
      = sumTo (fun i => - (win f i k * win s i k)) (n + 1 - k) := by
    apply sumTo_congr; intro i hi
    have : n + 1 - k - 1 - i = n - k - i := by omega
    rw [this, win_antisym hf i k (by omega), win_sym hs i k (by omega), Int.neg_mul]
  simp only at h
  rw [h2, sumTo_neg] at h
  omega

/-! ## The split `h = x - y`, `g = x - y^R` -/

/-- `h = x - y` as an integer sequence. -/
def hDiff {n : Nat} (x y : Word n) (j : Nat) : Int := bit x j - bit y j
/-- `g = x - y^R` as an integer sequence. -/
def gDiff {n : Nat} (x y : Word n) (j : Nat) : Int := bit x j - bit (rev y) j

/-- Mirror sums of `x` and `y` agree. -/
def SameMirror {n : Nat} (x y : Word n) : Prop :=
  ∀ j, j < n → bit x j + bit x (n - 1 - j) = bit y j + bit y (n - 1 - j)

theorem hDiff_antisym {n : Nat} {x y : Word n} (hm : SameMirror x y) : Antisym (hDiff x y) n := by
  intro j hj
  have := hm j hj
  unfold hDiff; omega

theorem gDiff_antisym {n : Nat} {x y : Word n} (hm : SameMirror x y) : Antisym (gDiff x y) n := by
  intro j hj
  have := hm j hj
  have h2 : n - 1 - (n - 1 - j) = j := by omega
  unfold gDiff
  rw [bit_rev y j hj, bit_rev y (n - 1 - j) (by omega), h2]; omega

/-- On mirror-compatible pairs, at each position one of `h, g` vanishes and `h + g = x - x^R`;
all entries lie in `{-1, 0, 1}`. -/
theorem split_props {n : Nat} {x y : Word n} (hm : SameMirror x y) (j : Nat) (hj : j < n) :
    hDiff x y j * gDiff x y j = 0 ∧ hDiff x y j + gDiff x y j = bit x j - bit x (n - 1 - j) ∧
    -1 ≤ hDiff x y j ∧ hDiff x y j ≤ 1 ∧ -1 ≤ gDiff x y j ∧ gDiff x y j ≤ 1 := by
  have m := hm j hj
  unfold hDiff gDiff; rw [bit_rev y j hj]
  have a0 := bit_nonneg x j; have a1 := bit_le_one x j
  have b0 := bit_nonneg x (n-1-j); have b1 := bit_le_one x (n-1-j)
  have c0 := bit_nonneg y j; have c1 := bit_le_one y j
  have d0 := bit_nonneg y (n-1-j); have d1 := bit_le_one y (n-1-j)
  refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
  -- each bit is 0 or 1
  have hx : bit x j = 0 ∨ bit x j = 1 := by omega
  have hy : bit y j = 0 ∨ bit y j = 1 := by omega
  have hy' : bit y (n-1-j) = 0 ∨ bit y (n-1-j) = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;>
    rw [hx, hy, hy'] <;> (first | decide | omega)

/-- **Characterization (paper, Section 2).** Two words have the same moments `A_k, B_k` for
all `1 ≤ k ≤ n` exactly when their mirror sums agree and, for every `1 ≤ k ≤ n`, the window
weights of `h = x - y` and `g = x - y^R` have zero sum of products. -/
theorem sameMoments_iff {n : Nat} (x y : Word n) :
    SameMoments x y ↔ SameMirror x y ∧
      ∀ k, 1 ≤ k → k ≤ n →
        sumTo (fun i => win (hDiff x y) i k * win (gDiff x y) i k) (n + 1 - k) = 0 := by
  -- common algebra
  have key : SameMirror x y → ∀ k, k ≤ n →
      momB x k - momB y k
        = sumTo (fun i => win (hDiff x y) i k * win (gDiff x y) i k) (n + 1 - k) := by
    intro hm k hk
    let s : Nat → Int := fun j => bit x j + bit x (n - 1 - j)
    have hs : Sym s n := by
      intro j hj; show bit x (n-1-j) + bit x (n-1-(n-1-j)) = bit x j + bit x (n-1-j)
      have : n - 1 - (n - 1 - j) = j := by omega
      rw [this]; omega
    have hcross := cross_antisym_sym (hDiff_antisym hm) hs k hk
    have e : momB x k - momB y k = sumTo (fun i => win (hDiff x y) i k * win (gDiff x y) i k
        + win (hDiff x y) i k * win s i k) (n + 1 - k) := by
      unfold momB
      rw [← sumTo_sub]
      apply sumTo_congr; intro i hi
      have wy : win (bit y) i k = win s i k + win (gDiff x y) i k - win (bit x) i k := by
        rw [← win_add, ← win_sub]; apply win_congr; intro j _ hj2
        have := hm j (by omega)
        unfold gDiff; rw [bit_rev y j (by omega)]; simp only [s]; omega
      have wh : win (hDiff x y) i k = win (bit x) i k - win (bit y) i k := win_sub _ _ _ _
      rw [wh, wy]
      generalize win (bit x) i k = a
      generalize win s i k = b
      generalize win (gDiff x y) i k = c
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      simp only [Int.mul_comm, Int.mul_left_comm]
      omega
    rw [e, sumTo_add, hcross, Int.add_zero]
  constructor
  · intro h
    have hm : SameMirror x y := mirror_of_momA x y (fun k h1 h2 => (h k h1 h2).1)
    refine ⟨hm, fun k h1 h2 => ?_⟩
    rw [← key hm k h2, (h k h1 h2).2]; omega
  · rintro ⟨hm, hp⟩ k h1 h2
    constructor
    · have ha := sumWin_antisym (hDiff_antisym hm) k h2
      unfold sumWin at ha
      have : sumTo (fun i => win (hDiff x y) i k) (n + 1 - k) = momA x k - momA y k := by
        unfold momA; rw [← sumTo_sub]; exact sumTo_congr (fun i _ => win_sub _ _ _ _)
      omega
    · have := key hm k h2; rw [hp k h1 h2] at this; omega

end Moments
