import Moments.Identity
/-!
# The cyclic product: `h g ≡ 0 mod z^(n+1) - 1`

Sequences are functions `Nat → Int`; `conv f g` is the coefficient sequence of the product of
the polynomials `Σ f_i z^i` and `Σ g_i z^i`, and `fold N M p t = Σ_{q<M} p_{t+qN}` is the
coefficient of `z^t` after reduction modulo `z^N - 1` (when `p` vanishes from `M N` on).
-/

namespace Moments

/-- Coefficients of the product of two polynomials. -/
def conv (f g : Nat → Int) (k : Nat) : Int := sumTo (fun i => f i * g (k - i)) (k + 1)

/-- Multiplication by `z`. -/
def sh (f : Nat → Int) (k : Nat) : Int := if k = 0 then 0 else f (k - 1)

/-- Multiplication by `1 - z`. -/
def dif (f : Nat → Int) (k : Nat) : Int := f k - sh f k

/-- Coefficient of `z^t` of `p mod z^N - 1`, summing `M` blocks. -/
def fold (N M : Nat) (p : Nat → Int) (t : Nat) : Int := sumTo (fun q => p (t + q * N)) M

theorem conv_comm (f g : Nat → Int) (k : Nat) : conv f g k = conv g f k := by
  unfold conv
  rw [← sumTo_rev]; apply sumTo_congr; intro i hi
  have e1 : k + 1 - 1 - i = k - i := by omega
  have e2 : k - (k - i) = i := by omega
  rw [e1, e2, Int.mul_comm]

theorem conv_sh_left (f g : Nat → Int) (k : Nat) : conv (sh f) g k = sh (conv f g) k := by
  cases k with
  | zero => simp [conv, sh]
  | succ k =>
    unfold conv
    rw [sumTo_succ']
    simp only [sh, if_true, Int.zero_mul, Int.zero_add, Nat.add_one_ne_zero, if_false]
    apply sumTo_congr; intro i hi
    simp only [Nat.add_sub_cancel, show k + 1 - (i + 1) = k - i by omega]

theorem conv_sh_right (f g : Nat → Int) (k : Nat) : conv f (sh g) k = sh (conv f g) k := by
  rw [conv_comm, conv_sh_left]; unfold sh; split
  · rfl
  · rw [conv_comm]

theorem conv_dif_left (f g : Nat → Int) (k : Nat) : conv (dif f) g k = dif (conv f g) k := by
  unfold dif; rw [← conv_sh_left]; unfold conv
  rw [← sumTo_sub]; apply sumTo_congr; intro i _; rw [Int.sub_mul]

theorem conv_dif_right (f g : Nat → Int) (k : Nat) : conv f (dif g) k = dif (conv f g) k := by
  unfold dif; rw [← conv_sh_right]; unfold conv
  rw [← sumTo_sub]; apply sumTo_congr; intro i _; rw [Int.mul_sub]

theorem dif_pre (h : Nat → Int) : dif (pre h) = sh h := by
  funext k; cases k with
  | zero => simp [dif, sh, pre]
  | succ k => simp only [dif, sh, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, pre_succ]; omega

theorem fold_sh (N M : Nat) (p : Nat → Int) (hN : 1 ≤ N) (hp : ∀ k, M * N ≤ k + 1 → p k = 0)
    (s : Nat) (hs : s < N) : fold N M p s = fold N M (sh p) ((s + 1) % N) := by
  by_cases h : s + 1 < N
  · rw [Nat.mod_eq_of_lt h]; unfold fold; apply sumTo_congr; intro q _
    simp only [sh, show s + 1 + q * N ≠ 0 by omega, if_false, show s + 1 + q * N - 1 = s + q * N by omega]
  · have e : s + 1 = N := by omega
    rw [e, Nat.mod_self]
    cases M with
    | zero => rfl
    | succ M =>
      unfold fold
      rw [sumTo_succ, sumTo_succ']
      simp only [sh, Nat.zero_add, Nat.zero_mul, if_true, Int.zero_add]
      have hz : p (s + M * N) = 0 := hp _ (by rw [Nat.succ_mul]; omega)
      rw [hz, Int.add_zero]; apply sumTo_congr; intro q _
      have : (q + 1) * N ≠ 0 := by rw [Nat.succ_mul]; omega
      simp only [this, if_false]; congr 1; rw [Nat.succ_mul]; omega

theorem fold_dif_zero (N M : Nat) (p : Nat → Int) (c : Int) (hN : 1 ≤ N) (hp : ∀ k, M * N ≤ k + 1 → p k = 0)
    (hc : ∀ t, t < N → fold N M p t = c) : ∀ t, t < N → fold N M (dif p) t = 0 := by
  intro t ht
  have e : fold N M (dif p) t = fold N M p t - fold N M (sh p) t := by
    unfold fold dif; rw [sumTo_sub]
  have e2 : fold N M (sh p) t = c := by
    by_cases h0 : t = 0
    · have := fold_sh N M p hN hp (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega, Nat.mod_self, ← h0] at this
      rw [← this]; exact hc _ (by omega)
    · have := fold_sh N M p hN hp (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht] at this
      rw [← this]; exact hc _ (by omega)
  rw [e, e2, hc t ht]; omega

theorem sh_supp {p : Nat → Int} {K : Nat} (hp : ∀ k, K ≤ k → p k = 0) : ∀ k, K + 1 ≤ k → sh p k = 0 := by
  intro k hk; simp only [sh, show k ≠ 0 by omega, if_false]; exact hp _ (by omega)

theorem dif_supp {p : Nat → Int} {K : Nat} (hp : ∀ k, K ≤ k → p k = 0) : ∀ k, K + 1 ≤ k → dif p k = 0 := by
  intro k hk; simp only [dif, sh_supp hp k hk, hp k (by omega)]; rfl

/-- **Generic cyclic product.** If `H, G` (prefix sums of `h, g`) vanish from `n` on and satisfy
identity (1) in its two halves, then `h g ≡ 0 mod z^(n+1) - 1`. -/
theorem cyclic_generic (n : Nat) (h g : Nat → Int)
    (hh : ∀ k, n ≤ k → h k = 0) (hg : ∀ k, n ≤ k → g k = 0)
    (hH : ∀ k, n ≤ k → pre h k = 0) (hG : ∀ k, n ≤ k → pre g k = 0)
    (I1 : ∀ j, j ≤ n → conv (pre h) (pre g) j = sumTo (fun i => pre h i * pre g i) (j + 1))
    (I2 : ∀ t, t ≤ n → sumTo (fun i => pre h (t + i) * pre g (n - i)) (n - t + 1)
      = sumTo (fun i => pre h (t + i) * pre g (t + i)) (n - t + 1)) :
    ∀ t, t < n + 1 → fold (n + 1) 3 (conv h g) t = 0 := by
  let H := pre h; let G := pre g
  let P := conv H G
  let T := sumTo (fun i => H i * G i) (n + 1)
  -- support of `P`
  have hP : ∀ k, 2 * n + 1 ≤ k → P k = 0 := by
    intro k hk; apply sumTo_eq_zero; intro i hi
    by_cases hi' : n ≤ i
    · show H i * G (k - i) = 0; rw [show H i = 0 from hH i hi', Int.zero_mul]
    · show H i * G (k - i) = 0; rw [show G (k - i) = 0 from hG _ (by omega), Int.mul_zero]
  -- upper coefficients
  have up : ∀ t, t < n → P (n + 1 + t) + sumTo (fun i => H i * G i) (t + 1) = T := by
    intro t ht
    have s1 : P (n + 1 + t) = sumTo (fun i => H (t + 1 + i) * G (n - i)) (n + 1) := by
      show sumTo _ (n + 1 + t + 1) = _
      rw [show n + 1 + t + 1 = (t + 1) + (n + 1) by omega, sumTo_split]
      rw [sumTo_eq_zero (fun i hi => by
        show H i * G (n + 1 + t - i) = 0; rw [show G (n + 1 + t - i) = 0 from hG _ (by omega), Int.mul_zero])]
      rw [Int.zero_add]; apply sumTo_congr; intro i hi
      show H (t + 1 + i) * G (n + 1 + t - (t + 1 + i)) = _
      rw [show n + 1 + t - (t + 1 + i) = n - i by omega]
    have s2 : sumTo (fun i => H (t + 1 + i) * G (n - i)) (n + 1)
        = sumTo (fun i => H (t + 1 + i) * G (n - i)) (n - (t + 1) + 1) := by
      rw [show n + 1 = (n - (t + 1) + 1) + (t + 1) by omega, sumTo_split]
      rw [sumTo_eq_zero (f := fun i => H (t + 1 + (n - (t + 1) + 1 + i)) * G (n - (n - (t + 1) + 1 + i)))
        (fun i hi => by simp only; rw [show H (t + 1 + (n - (t + 1) + 1 + i)) = 0 from hH _ (by omega), Int.zero_mul])]
      rw [Int.add_zero]
    have s3 := I2 (t + 1) (by omega)
    have s4 : T = sumTo (fun i => H i * G i) (t + 1) + sumTo (fun i => H (t + 1 + i) * G (t + 1 + i)) (n - (t + 1) + 1) := by
      show sumTo _ (n + 1) = _
      rw [show n + 1 = (t + 1) + (n - (t + 1) + 1) by omega, sumTo_split]
    rw [s1, s2]; simp only [H, G] at s3 s4 ⊢; rw [s3, s4]; omega
  -- the fold of `P` is constant
  have hc : ∀ t, t < n + 1 → fold (n + 1) 3 P t = T := by
    intro t ht
    unfold fold; simp only [sumTo, Int.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [hP (t + 2 * (n + 1)) (by omega), Int.add_zero]
    rw [show P t = sumTo (fun i => H i * G i) (t + 1) from I1 t (by omega)]
    by_cases htn : t < n
    · have := up t htn; rw [show t + (n + 1) = n + 1 + t by omega]; omega
    · rw [show t = n by omega, hP (n + (n + 1)) (by omega)]; simp [T]
  have hsuppP : ∀ k, 3 * (n + 1) ≤ k + 1 → P k = 0 := fun k hk => hP k (by omega)
  have d1 := fold_dif_zero (n + 1) 3 P T (by omega) hsuppP hc
  have hsupp1 : ∀ k, 3 * (n + 1) ≤ k + 1 → dif P k = 0 := fun k hk => dif_supp hP k (by omega)
  have d2 := fold_dif_zero (n + 1) 3 (dif P) 0 (by omega) hsupp1 d1
  -- `dif (dif P) = sh (sh (conv h g))`
  have eq : dif (dif P) = sh (sh (conv h g)) := by
    have f1 : ∀ f g : Nat → Int, conv (dif f) g = dif (conv f g) := fun f g => funext (conv_dif_left f g)
    have f2 : ∀ f g : Nat → Int, conv f (dif g) = dif (conv f g) := fun f g => funext (conv_dif_right f g)
    have f3 : ∀ f g : Nat → Int, conv (sh f) g = sh (conv f g) := fun f g => funext (conv_sh_left f g)
    have f4 : ∀ f g : Nat → Int, conv f (sh g) = sh (conv f g) := fun f g => funext (conv_sh_right f g)
    calc dif (dif P) = conv (dif H) (dif G) := by rw [f1, f2]
      _ = conv (sh h) (sh g) := by rw [dif_pre h, dif_pre g]
      _ = _ := by rw [f3, f4]
  rw [eq] at d2
  -- supports of `conv h g` and its shift
  have hc0 : ∀ k, 2 * n ≤ k → conv h g k = 0 := by
    intro k hk; apply sumTo_eq_zero; intro i hi
    by_cases hi' : n ≤ i
    · rw [hh i hi', Int.zero_mul]
    · rw [hg _ (by omega), Int.mul_zero]
  have hc1 := sh_supp hc0
  intro t ht
  rw [fold_sh (n + 1) 3 (conv h g) (by omega) (fun k hk => hc0 k (by omega)) t ht]
  rw [fold_sh (n + 1) 3 (sh (conv h g)) (by omega) (fun k hk => hc1 k (by omega)) _ (Nat.mod_lt _ (by omega))]
  exact d2 _ (Nat.mod_lt _ (by omega))

end Moments

namespace Moments

theorem bit_out {n : Nat} (x : Word n) (k : Nat) (hk : n ≤ k) : bit x k = 0 := by
  unfold bit; simp [show ¬ k < n by omega]

theorem pre_out {f : Nat → Int} {n : Nat} (hf : Antisym f n) (hz : ∀ k, n ≤ k → f k = 0) :
    ∀ k, n ≤ k → pre f k = 0 := by
  intro k hk
  have := sumTo_split f n (k - n)
  rw [show n + (k - n) = k by omega] at this
  unfold pre; rw [this, show sumTo f n = 0 from pre_total_antisym hf, sumTo_eq_zero (fun i _ => hz _ (by omega))]
  rfl

/-- **Cyclic product.** If `x, y` have the same moments then `h g ≡ 0 mod z^(n+1) - 1`
for `h = x - y`, `g = x - y^R`. -/
theorem cyclic_product {n : Nat} {x y : Word n} (hxy : SameMoments x y) :
    ∀ t, t < n + 1 → fold (n + 1) 3 (conv (hDiff x y) (gDiff x y)) t = 0 := by
  have hm := ((sameMoments_iff x y).1 hxy).1
  have hz : ∀ k, n ≤ k → hDiff x y k = 0 := fun k hk => by
    unfold hDiff; rw [bit_out x k hk, bit_out y k hk]; rfl
  have gz : ∀ k, n ≤ k → gDiff x y k = 0 := fun k hk => by
    unfold gDiff; rw [bit_out x k hk, bit_out (rev y) k hk]; rfl
  exact cyclic_generic n _ _ hz gz (pre_out (hDiff_antisym hm) hz) (pre_out (gDiff_antisym hm) gz)
    (fun j hj => identity_one hxy j hj) (fun t ht => identity_one_upper hxy t ht)

end Moments
