import Moments.Counting
import Moments.Square
/-!
# Bernoulli weights on words

`wmass a c n F` is the sum over all words `x` of length `n` of `F x · a^(#ones) · c^(#zeros)`.
For `p = a/(a+c)` this is `(a+c)^n` times the expectation of `F` under independent bits with
`P(one) = p`. It is built by adding an outer pair of independent bits around a shorter word,
so every word of length `n` occurs exactly once.
-/

namespace Moments

/-- Weight of one bit: `a` for a one, `c` for a zero. -/
def bw (a c : Nat) (b : Bool) : Nat := if b then a else c

/-- The word `b z b'` of length `n + 2`. -/
def wrap {n : Nat} (b : Bool) (z : Word n) (b' : Bool) : Word (n + 2) := fun i =>
  if h0 : i.val = 0 then b else if h1 : i.val = n + 1 then b' else z ⟨i.val - 1, by omega⟩

/-- Weighted sum over all words of length `n`. -/
def wmass (a c : Nat) : (n : Nat) → (Word n → Nat) → Nat
  | 0, F => F (fun i => i.elim0)
  | 1, F => a * F (fun _ => true) + c * F (fun _ => false)
  | n + 2, F => bw a c true * bw a c true * wmass a c n (fun z => F (wrap true z true))
      + bw a c true * bw a c false * wmass a c n (fun z => F (wrap true z false))
      + bw a c false * bw a c true * wmass a c n (fun z => F (wrap false z true))
      + bw a c false * bw a c false * wmass a c n (fun z => F (wrap false z false))

theorem wmass_mono (a c : Nat) : ∀ (n : Nat) (F G : Word n → Nat), (∀ x, F x ≤ G x) →
    wmass a c n F ≤ wmass a c n G := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F G h
    match n with
    | 0 => exact h _
    | 1 => simp only [wmass]; have := h (fun _ => true); have := h (fun _ => false)
           have := Nat.mul_le_mul_left a (h (fun _ => true))
           have := Nat.mul_le_mul_left c (h (fun _ => false)); omega
    | k + 2 =>
      simp only [wmass]
      have h1 := ih k (by omega) _ _ (fun z => h (wrap true z true))
      have h2 := ih k (by omega) _ _ (fun z => h (wrap true z false))
      have h3 := ih k (by omega) _ _ (fun z => h (wrap false z true))
      have h4 := ih k (by omega) _ _ (fun z => h (wrap false z false))
      have := Nat.mul_le_mul_left (bw a c true * bw a c true) h1
      have := Nat.mul_le_mul_left (bw a c true * bw a c false) h2
      have := Nat.mul_le_mul_left (bw a c false * bw a c true) h3
      have := Nat.mul_le_mul_left (bw a c false * bw a c false) h4
      omega

/-- Weight of one half coordinate `x_j - x_{n-1-j}`: `a² + c²` for `0`, `a c` for `±1`. -/
def hw (a c : Nat) (t : Int) : Nat := if t = 0 then a * a + c * c else a * c

/-- The half vector `(x_j - x_{n-1-j})_{j < n/2}`. -/
def half {n : Nat} (x : Word n) : List Int := (List.range (n / 2)).map (fun j => vDiff x j)

theorem bit_wrap_zero {n : Nat} (b b' : Bool) (z : Word n) :
    bit (wrap b z b') 0 = if b then 1 else 0 := by
  unfold bit wrap; simp

theorem bit_wrap_last {n : Nat} (b b' : Bool) (z : Word n) :
    bit (wrap b z b') (n + 1) = if b' then 1 else 0 := by
  unfold bit wrap; simp

theorem bit_wrap_mid {n : Nat} (b b' : Bool) (z : Word n) (j : Nat) (hj : j < n) :
    bit (wrap b z b') (j + 1) = bit z j := by
  unfold bit wrap
  have h1 : j + 1 < n + 2 := by omega
  have h2 : j + 1 ≠ n + 1 := by omega
  simp [h1, h2, hj]

theorem half_wrap {n : Nat} (b b' : Bool) (z : Word n) :
    half (wrap b z b') = ((if b then 1 else 0) - (if b' then 1 else 0)) :: half z := by
  unfold half
  have e : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [e, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · unfold vDiff; rw [bit_rev _ 0 (by omega)]
    rw [bit_wrap_zero, show n + 2 - 1 - 0 = n + 1 from by omega, bit_wrap_last]
  · apply List.map_congr_left
    intro j hj
    simp at hj
    simp only [Function.comp]
    unfold vDiff
    rw [bit_rev _ (j + 1) (by omega), bit_rev _ j (by omega),
      show n + 2 - 1 - (j + 1) = (n - 1 - j) + 1 from by omega,
      bit_wrap_mid _ _ _ j (by omega), bit_wrap_mid _ _ _ (n - 1 - j) (by omega)]

/-- **Transfer to half vectors.** -/
theorem wmass_half (a c : Nat) : ∀ (n : Nat) (F : List Int → Nat),
    wmass a c n (fun x => F (half x)) = (a + c) ^ (n % 2) * tmass (hw a c) (n / 2) F := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F
    match n with
    | 0 => simp [wmass, half, tmass]
    | 1 => simp [wmass, half, tmass, Nat.add_mul]
    | k + 2 =>
      simp only [wmass, half_wrap]
      have e : (k + 2) / 2 = k / 2 + 1 := by omega
      have e2 : (k + 2) % 2 = k % 2 := by omega
      rw [e, e2]
      simp only [bw, if_true, if_false, Bool.false_eq_true]
      simp only [show (1 : Int) - 1 = 0 from rfl, show (1 : Int) - 0 = 1 from rfl,
        show (0 : Int) - 1 = -1 from rfl, show (0 : Int) - 0 = 0 from rfl]
      have i0 := ih k (by omega) (fun l => F (0 :: l))
      have i1 := ih k (by omega) (fun l => F (1 :: l))
      have i2 := ih k (by omega) (fun l => F ((-1) :: l))
      simp only at i0 i1 i2
      rw [i0, i1, i2]
      simp only [tmass, tri, hw]
      simp only [show ((-1 : Int) = 0) = False from by decide, show ((1 : Int) = 0) = False from by decide,
        if_true, if_false]
      generalize (a + c) ^ (k % 2) = P
      generalize tmass (hw a c) (k / 2) (fun l => F ((-1) :: l)) = T1
      generalize tmass (hw a c) (k / 2) (fun l => F (0 :: l)) = T0
      generalize tmass (hw a c) (k / 2) (fun l => F (1 :: l)) = T2
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl

theorem tri_hw (a c : Nat) : tri (hw a c) = (a + c) * (a + c) := by
  simp only [tri, hw]
  simp only [show ((-1 : Int) = 0) = False from by decide, show ((1 : Int) = 0) = False from by decide,
    if_true, if_false]
  simp only [Nat.add_mul, Nat.mul_add]; ac_rfl

theorem wmass_one (a c n : Nat) : wmass a c n (fun _ => 1) = (a + c) ^ n := by
  have := wmass_half a c n (fun _ => 1)
  simp only at this
  rw [this, tmass_const, tri_hw, Nat.mul_one, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1; omega

end Moments
