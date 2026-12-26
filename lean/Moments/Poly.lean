import Moments.Cyclic
/-!
# The polynomial ring over the field with three elements

`P3` is the type of polynomials `Σ a_i z^i` with coefficients in `{0, 1, 2}`, computed modulo 3.
The ring laws are inherited from the convolution `conv` of integer sequences.
-/

namespace Moments

/-! ## Laws of `conv` over the integers -/

theorem sumTo_triangle (F : Nat → Nat → Int) : ∀ n,
    sumTo (fun i => sumTo (fun j => F j (i - j)) (i + 1)) n
      = sumTo (fun j => sumTo (fun l => F j l) (n - j)) n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih, sumTo_succ (fun j => sumTo (fun l => F j l) (n + 1 - j)) n]
    have e : sumTo (fun j => sumTo (fun l => F j l) (n + 1 - j)) n
        = sumTo (fun j => sumTo (fun l => F j l) (n - j)) n + sumTo (fun j => F j (n - j)) n := by
      rw [← sumTo_add]; apply sumTo_congr; intro j hj
      rw [show n + 1 - j = (n - j) + 1 by omega, sumTo_succ]
    rw [e, show n + 1 - n = 1 by omega, sumTo_succ (fun j => F j (n - j)) n, Nat.sub_self]
    simp only [sumTo]; omega

theorem sumTo_mul_right (c : Int) (f : Nat → Int) (n : Nat) :
    sumTo (fun i => f i * c) n = sumTo f n * c := by
  rw [Int.mul_comm, ← sumTo_mul_left]; apply sumTo_congr; intro i _; rw [Int.mul_comm]

theorem conv_assoc (f g h : Nat → Int) (k : Nat) : conv (conv f g) h k = conv f (conv g h) k := by
  have T := sumTo_triangle (fun j l => f j * (g l * h (k - j - l))) (k + 1)
  have e1 : conv (conv f g) h k
      = sumTo (fun i => sumTo (fun j => f j * (g (i - j) * h (k - j - (i - j)))) (i + 1)) (k + 1) := by
    unfold conv; apply sumTo_congr; intro i _
    rw [← sumTo_mul_right]; apply sumTo_congr; intro j hj
    rw [show k - j - (i - j) = k - i by omega, Int.mul_assoc]
  rw [e1, T]; unfold conv; apply sumTo_congr; intro j hj
  rw [← sumTo_mul_left, show k + 1 - j = k - j + 1 by omega]

theorem conv_add (f g h : Nat → Int) (k : Nat) :
    conv f (fun i => g i + h i) k = conv f g k + conv f h k := by
  unfold conv; rw [← sumTo_add]; apply sumTo_congr; intro i _; rw [Int.mul_add]

/-- The monomial `c z^j`. -/
def mono (c : Int) (j : Nat) (i : Nat) : Int := if i = j then c else 0

theorem conv_mono (c : Int) (j : Nat) (f : Nat → Int) (k : Nat) :
    conv (mono c j) f k = if k < j then 0 else c * f (k - j) := by
  unfold conv
  by_cases h : k < j
  · rw [if_pos h]; apply sumTo_eq_zero; intro i hi
    simp only [mono, show i ≠ j by omega, if_false, Int.zero_mul]
  · rw [if_neg h, show k + 1 = j + (1 + (k - j)) by omega, sumTo_split, sumTo_split,
      sumTo_eq_zero (fun i hi => by simp only [mono, show i ≠ j by omega, if_false, Int.zero_mul]),
      sumTo_eq_zero (f := fun i => mono c j (j + (1 + i)) * f (k - (j + (1 + i))))
        (fun i hi => by simp only [mono, show j + (1 + i) ≠ j by omega, if_false, Int.zero_mul])]
    simp [sumTo, mono]

/-- If `f, g` have degrees at most `d, e`, the coefficient `d + e` of `f g` is `f_d g_e`. -/
theorem conv_topcoef (f g : Nat → Int) (d e : Nat) (hf : ∀ i, d < i → f i = 0) (hg : ∀ i, e < i → g i = 0) :
    conv f g (d + e) = f d * g e := by
  unfold conv
  rw [show d + e + 1 = d + (e + 1) by omega, sumTo_split,
    sumTo_eq_zero (fun i hi => by rw [hg (d + e - i) (by omega), Int.mul_zero]), sumTo_succ',
    sumTo_eq_zero (fun i hi => by rw [hf (d + (i + 1)) (by omega), Int.zero_mul])]
  simp only [Nat.add_zero, Nat.add_sub_cancel_left, Int.add_zero, Int.zero_add]

theorem conv_beyond (f g : Nat → Int) (d e : Nat) (hf : ∀ i, d ≤ i → f i = 0) (hg : ∀ i, e ≤ i → g i = 0)
    (k : Nat) (hk : d + e ≤ k + 1) : conv f g k = 0 := by
  unfold conv; apply sumTo_eq_zero; intro i hi
  by_cases h : d ≤ i
  · rw [hf i h, Int.zero_mul]
  · rw [hg (k - i) (by omega), Int.mul_zero]

theorem sumTo_mod {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i % 3 = g i % 3) → sumTo f n % 3 = sumTo g n % 3 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h; rw [sumTo_succ, sumTo_succ]
    have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

/-! ## The type `P3` -/

/-- Finite support. -/
def Fs (f : Nat → Int) : Prop := ∃ k, ∀ i, k ≤ i → f i = 0

/-- Polynomials over the field with three elements, by their coefficients in `{0, 1, 2}`. -/
def P3 : Type := { f : Nat → Int // (∀ i, f i % 3 = f i) ∧ Fs f }

/-- Reduction modulo 3. -/
def mk (f : Nat → Int) (h : Fs f) : P3 :=
  ⟨fun i => f i % 3, fun i => Int.emod_emod_of_dvd _ (Int.dvd_refl 3),
    by obtain ⟨k, hk⟩ := h; exact ⟨k, fun i hi => by show f i % 3 = 0; rw [hk i hi]; rfl⟩⟩

theorem P3.ext' {a b : P3} (h : ∀ i, a.1 i % 3 = b.1 i % 3) : a = b :=
  Subtype.ext (funext fun i => by have := h i; rw [a.2.1 i, b.2.1 i] at this; exact this)

theorem mk_eq {f g : Nat → Int} {hf : Fs f} {hg : Fs g} (h : ∀ i, f i % 3 = g i % 3) : mk f hf = mk g hg :=
  Subtype.ext (funext h)

theorem P3.cases3 (a : P3) (i : Nat) : a.1 i = 0 ∨ a.1 i = 1 ∨ a.1 i = 2 := by
  have := a.2.1 i; omega

theorem fs_conv {f g : Nat → Int} (hf : Fs f) (hg : Fs g) : Fs (conv f g) := by
  obtain ⟨d, hd⟩ := hf; obtain ⟨e, he⟩ := hg
  exact ⟨d + e, fun k hk => conv_beyond f g d e hd he k (by omega)⟩

theorem fs_add {f g : Nat → Int} (hf : Fs f) (hg : Fs g) : Fs (fun i => f i + g i) := by
  obtain ⟨d, hd⟩ := hf; obtain ⟨e, he⟩ := hg
  exact ⟨d + e, fun k hk => by simp only; rw [hd k (by omega), he k (by omega)]; rfl⟩

theorem fs_neg {f : Nat → Int} (hf : Fs f) : Fs (fun i => - f i) := by
  obtain ⟨d, hd⟩ := hf; exact ⟨d, fun k hk => by simp only; rw [hd k hk]; rfl⟩

theorem fs_mono (c : Int) (j : Nat) : Fs (mono c j) :=
  ⟨j + 1, fun i hi => by simp only [mono, show i ≠ j by omega, if_false]⟩

instance : Mul P3 := ⟨fun a b => mk (conv a.1 b.1) (fs_conv a.2.2 b.2.2)⟩
instance : Add P3 := ⟨fun a b => mk (fun i => a.1 i + b.1 i) (fs_add a.2.2 b.2.2)⟩
instance : Neg P3 := ⟨fun a => mk (fun i => - a.1 i) (fs_neg a.2.2)⟩

/-- The monomial `c z^j`. -/
def mon (c : Int) (j : Nat) : P3 := mk (mono c j) (fs_mono c j)
/-- The constant 1. -/
def one3 : P3 := mon 1 0
/-- The zero polynomial. -/
def zero3 : P3 := mon 0 0

theorem mul_coef (a b : P3) (i : Nat) : (a * b).1 i = conv a.1 b.1 i % 3 := rfl
theorem add_coef (a b : P3) (i : Nat) : (a + b).1 i = (a.1 i + b.1 i) % 3 := rfl
theorem neg_coef (a : P3) (i : Nat) : (-a).1 i = (- a.1 i) % 3 := rfl
theorem mon_coef (c : Int) (j i : Nat) : (mon c j).1 i = (if i = j then c else 0) % 3 := rfl
theorem zero_coef (i : Nat) : zero3.1 i = 0 := by
  show (mono 0 0 i) % 3 = 0; unfold mono; split <;> rfl

theorem mul_mod3 {a b c d : Int} (h1 : a % 3 = b % 3) (h2 : c % 3 = d % 3) : a * c % 3 = b * d % 3 := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem conv_mod {f f' g g' : Nat → Int} (h1 : ∀ i, f i % 3 = f' i % 3) (h2 : ∀ i, g i % 3 = g' i % 3) (k : Nat) :
    conv f g k % 3 = conv f' g' k % 3 := by
  unfold conv; exact sumTo_mod _ (fun i _ => mul_mod3 (h1 i) (h2 _))

theorem mk_mul {f g : Nat → Int} (hf : Fs f) (hg : Fs g) : mk f hf * mk g hg = mk (conv f g) (fs_conv hf hg) :=
  mk_eq (fun i => conv_mod (fun j => by show f j % 3 % 3 = _; omega) (fun j => by show g j % 3 % 3 = _; omega) i)

theorem mul_comm3 (a b : P3) : a * b = b * a := mk_eq (fun i => by rw [conv_comm])

theorem mul_assoc3 (a b c : P3) : a * b * c = a * (b * c) := by
  apply mk_eq; intro i
  rw [conv_mod (f := (a * b).1) (f' := conv a.1 b.1) (g' := c.1) (fun j => by rw [mul_coef]; omega) (fun _ => rfl) i,
    conv_mod (g := (b * c).1) (g' := conv b.1 c.1) (f' := a.1) (fun _ => rfl) (fun j => by rw [mul_coef]; omega) i,
    conv_assoc]

instance : Std.Commutative (α := P3) (· * ·) := ⟨mul_comm3⟩
instance : Std.Associative (α := P3) (· * ·) := ⟨mul_assoc3⟩

theorem add_comm3 (a b : P3) : a + b = b + a := mk_eq (fun i => by rw [Int.add_comm])
theorem add_assoc3 (a b c : P3) : a + b + c = a + (b + c) := by
  apply P3.ext'; intro i; simp only [add_coef]; omega
theorem zero_add3 (a : P3) : zero3 + a = a := by
  apply P3.ext'; intro i; rw [add_coef, zero_coef]; omega
theorem add_neg3 (a : P3) : a + -a = zero3 := by
  apply P3.ext'; intro i; rw [add_coef, neg_coef, zero_coef]; omega

theorem mul_add3 (a b c : P3) : a * (b + c) = a * b + a * c := by
  apply P3.ext'; intro i
  rw [mul_coef, add_coef, mul_coef, mul_coef,
    conv_mod (g := (b + c).1) (g' := fun i => b.1 i + c.1 i) (f' := a.1) (fun _ => rfl)
      (fun j => by rw [add_coef]; show _ = (b.1 j + c.1 j) % 3; omega) i, conv_add]
  omega

theorem add_mul3 (a b c : P3) : (b + c) * a = b * a + c * a := by
  rw [mul_comm3, mul_add3, mul_comm3 a, mul_comm3 a]

theorem mon_mul (c : Int) (j : Nat) (a : P3) (i : Nat) :
    (mon c j * a).1 i = (if i < j then 0 else c * a.1 (i - j)) % 3 := by
  rw [mul_coef, conv_mod (f' := mono c j) (g' := a.1) (fun k => by rw [mon_coef]; unfold mono; omega) (fun _ => rfl),
    conv_mono]

theorem one_mul3 (a : P3) : one3 * a = a := by
  apply P3.ext'; intro i; unfold one3; rw [mon_mul]; simp

theorem mul_zero3 (a : P3) : a * zero3 = zero3 := by
  rw [mul_comm3]; apply P3.ext'; intro i; unfold zero3; rw [mon_mul, mon_coef]; simp

theorem neg_of_add {a b : P3} (h : a + b = zero3) : b = -a := by
  apply P3.ext'; intro i
  have := congrArg (fun p : P3 => p.1 i) h; simp only [add_coef, zero_coef] at this
  rw [neg_coef]; omega

theorem mul_neg3 (a b : P3) : a * -b = -(a * b) := by
  apply neg_of_add; rw [← mul_add3, add_neg3, mul_zero3]

/-! ## Degrees -/

/-- `a` has degree exactly `d`. -/
def Deg (a : P3) (d : Nat) : Prop := a.1 d ≠ 0 ∧ ∀ i, d < i → a.1 i = 0

theorem deg_unique {a : P3} {d e : Nat} (h1 : Deg a d) (h2 : Deg a e) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · exact absurd (h1.2 e h) h2.1
  · exact h
  · exact absurd (h2.2 d h) h1.1

theorem deg_below : ∀ (k : Nat) (a : P3), (∀ i, k ≤ i → a.1 i = 0) → a = zero3 ∨ ∃ d, d < k ∧ Deg a d := by
  intro k; induction k with
  | zero => intro a h; exact Or.inl (P3.ext' fun i => by rw [h i (by omega), zero_coef])
  | succ k ih =>
    intro a h
    by_cases hk : a.1 k = 0
    · rcases ih a (fun i hi => by
        by_cases e : i = k
        · rw [e]; exact hk
        · exact h i (by omega)) with h0 | ⟨d, hd, hD⟩
      · exact Or.inl h0
      · exact Or.inr ⟨d, by omega, hD⟩
    · exact Or.inr ⟨k, by omega, hk, fun i hi => h i (by omega)⟩

theorem deg_exists (a : P3) : a = zero3 ∨ ∃ d, Deg a d := by
  obtain ⟨k, hk⟩ := a.2.2
  rcases deg_below k a hk with h | ⟨d, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, h⟩

theorem not_deg_zero (d : Nat) : ¬ Deg zero3 d := fun h => h.1 (zero_coef d)

theorem mul_ne3 {x y : Int} (hx : x = 0 ∨ x = 1 ∨ x = 2) (hy : y = 0 ∨ y = 1 ∨ y = 2) (h1 : x ≠ 0) (h2 : y ≠ 0) :
    x * y % 3 ≠ 0 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

theorem deg_mul {a b : P3} {d e : Nat} (ha : Deg a d) (hb : Deg b e) : Deg (a * b) (d + e) := by
  constructor
  · rw [mul_coef, conv_topcoef _ _ _ _ ha.2 hb.2]
    exact mul_ne3 (a.cases3 d) (b.cases3 e) ha.1 hb.1
  · intro i hi
    rw [mul_coef, conv_beyond a.1 b.1 (d + 1) (e + 1) (fun i hi => ha.2 i hi) (fun i hi => hb.2 i hi) i (by omega)]
    rfl

theorem mul_eq_zero3 {a b : P3} (h : a * b = zero3) (ha : a ≠ zero3) : b = zero3 := by
  rcases deg_exists a with h0 | ⟨d, hd⟩
  · exact absurd h0 ha
  rcases deg_exists b with h0 | ⟨e, he⟩
  · exact h0
  · have := deg_mul hd he; rw [h] at this; exact absurd this (not_deg_zero _)

theorem mul_cancel3 {a b c : P3} (ha : a ≠ zero3) (h : a * b = a * c) : b = c := by
  have h1 : a * (b + -c) = zero3 := by rw [mul_add3, mul_neg3, h, add_neg3]
  have h2 := mul_eq_zero3 h1 ha
  apply P3.ext'; intro i
  have := congrArg (fun p : P3 => p.1 i) h2; simp only [add_coef, neg_coef, zero_coef] at this
  omega

theorem deg_one : Deg one3 0 := by
  refine ⟨by unfold one3; rw [mon_coef]; decide, fun i hi => ?_⟩
  unfold one3; rw [mon_coef, if_neg (by omega)]; rfl

/-- A nonzero constant is its own inverse. -/
theorem unit_sq {a : P3} (h : Deg a 0) : a * a = one3 := by
  have hd := deg_mul h h
  apply P3.ext'; intro i
  by_cases hi : i = 0
  · subst hi
    have e := conv_topcoef a.1 a.1 0 0 h.2 h.2
    rw [mul_coef, show conv a.1 a.1 0 = a.1 0 * a.1 0 from e]; unfold one3; rw [mon_coef]
    rcases a.cases3 0 with h1 | h1 | h1
    · exact absurd h1 h.1
    · rw [h1]; rfl
    · rw [h1]; rfl
  · rw [hd.2 i (by omega), deg_one.2 i (by omega)]

/-- **Division with remainder.** -/
theorem division (f : P3) (e : Nat) (hf : Deg f e) : ∀ (k : Nat) (a : P3), (∀ i, k ≤ i → a.1 i = 0) →
    ∃ q r, a = q * f + r ∧ ∀ i, e ≤ i → r.1 i = 0 := by
  intro k; induction k with
  | zero =>
    intro a h
    exact ⟨zero3, a, by rw [mul_comm3, mul_zero3, zero_add3], fun i _ => h i (by omega)⟩
  | succ k ih =>
    intro a h
    by_cases hk : k < e
    · exact ⟨zero3, a, by rw [mul_comm3, mul_zero3, zero_add3], fun i _ => h i (by omega)⟩
    -- subtract `c z^(k-e) f` with `c = a_k f_e`
    let c := a.1 k * f.1 e
    have hb : ∀ i, k ≤ i → (a + -(mon c (k - e) * f)).1 i = 0 := by
      intro i hi
      rw [add_coef, neg_coef, mon_mul, if_neg (by omega)]
      by_cases hik : i = k
      · subst hik
        rw [show i - (i - e) = e by omega]
        show (a.1 i + -(a.1 i * f.1 e * f.1 e % 3) % 3) % 3 = 0
        have h0 := hf.1
        rcases f.cases3 e with h | h | h
        · exact absurd h h0
        · rw [h]; omega
        · rw [h]; omega
      · rw [h i (by omega), hf.2 (i - (k - e)) (by omega), Int.mul_zero]; rfl
    obtain ⟨q, r, hq, hr⟩ := ih _ hb
    refine ⟨q + mon c (k - e), r, ?_, hr⟩
    have : a = (a + -(mon c (k - e) * f)) + mon c (k - e) * f := by
      apply P3.ext'; intro i; simp only [add_coef, neg_coef]; omega
    rw [this, hq, add_mul3]
    apply P3.ext'; intro i; simp only [add_coef]; omega

end Moments
