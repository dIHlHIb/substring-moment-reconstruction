/-!
# Elementary inequalities for the choice of constants

Pure natural-number lemmas: Bernoulli-type bounds and the choice of `J`, `β₁ < β₂`.
-/

namespace Moments

/-- Bernoulli: `y^k (y + k) ≤ y (y+1)^k`. -/
theorem bern (y : Nat) : ∀ k, y ^ k * (y + k) ≤ y * (y + 1) ^ k := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ (k + 1) * (y + (k + 1)) ≤ y ^ k * (y + k) * (y + 1) := by
      rw [Nat.pow_succ]
      have : y * (y + (k + 1)) ≤ (y + k) * (y + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        have := Nat.mul_comm k y; omega
      calc y ^ k * y * (y + (k + 1)) = y ^ k * (y * (y + (k + 1))) := by rw [Nat.mul_assoc]
        _ ≤ y ^ k * ((y + k) * (y + 1)) := Nat.mul_le_mul_left _ this
        _ = _ := by rw [Nat.mul_assoc]
    calc _ ≤ _ := h1
      _ ≤ y * (y + 1) ^ k * (y + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- `(y+1)^y ≥ 2 y^y` for `y ≥ 1`. -/
theorem two_le_ratio (y : Nat) (hy : 1 ≤ y) : 2 * y ^ y ≤ (y + 1) ^ y := by
  have h := bern y y
  have : y * (2 * y ^ y) ≤ y * (y + 1) ^ y := by
    calc y * (2 * y ^ y) = y ^ y * (y + y) := by rw [show y + y = 2 * y by omega]; ac_rfl
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- `18 x^(17x) ≤ (x+1)^(17x)` for `x ≥ 1`. -/
theorem eighteen (x : Nat) (hx : 1 ≤ x) : 18 * x ^ (17 * x) ≤ (x + 1) ^ (17 * x) := by
  have h := bern x (17 * x)
  have : x * (18 * x ^ (17 * x)) ≤ x * (x + 1) ^ (17 * x) := by
    calc x * (18 * x ^ (17 * x)) = x ^ (17 * x) * (x + 17 * x) := by
          rw [show x + 17 * x = 18 * x by omega]; ac_rfl
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- `(b+1)^p (b - p) ≤ b^(p+1)` for `p ≤ b`. -/
theorem shift_pow (b : Nat) : ∀ p, p ≤ b → (b + 1) ^ p * (b - p) ≤ b ^ (p + 1) := by
  intro p; induction p with
  | zero => intro _; simp
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    have key : (b + 1) * (b - (p + 1)) ≤ (b - p) * b := by
      obtain ⟨d, rfl⟩ : ∃ d, b = p + 1 + d := ⟨b - (p + 1), by omega⟩
      have e1 : p + 1 + d - (p + 1) = d := by omega
      have e2 : p + 1 + d - p = d + 1 := by omega
      rw [e1, e2]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have := Nat.mul_comm p d; omega
    calc (b + 1) ^ (p + 1) * (b - (p + 1)) = (b + 1) ^ p * ((b + 1) * (b - (p + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (b + 1) ^ p * ((b - p) * b) := Nat.mul_le_mul_left _ key
      _ = (b + 1) ^ p * (b - p) * b := by rw [Nat.mul_assoc]
      _ ≤ b ^ (p + 1) * b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ b (p + 1)]

/-- With `b = p (K+1) + 1`: `(b+1)^p K < b^p (K+1)`. -/
theorem ratio_choice (K p : Nat) :
    (p * (K + 1) + 1 + 1) ^ p * K < (p * (K + 1) + 1) ^ p * (K + 1) := by
  generalize hb : p * (K + 1) + 1 = b
  have hpb : p ≤ b := by
    have : p ≤ p * (K + 1) := Nat.le_mul_of_pos_right p (by omega)
    omega
  have h := shift_pow b p hpb
  have hbig : b * K + 1 ≤ (b - p) * (K + 1) := by
    have e : (b - p) * (K + 1) = b * K + b - p * K - p := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
    have : p * (K + 1) = p * K + p := by rw [Nat.mul_add, Nat.mul_one]
    have : p * K ≤ b * K := Nat.mul_le_mul_right K hpb
    omega
  have hbp : 1 ≤ b ^ p := Nat.pow_pos (by omega : 0 < b)
  apply Classical.byContradiction; intro hno
  have hno : b ^ p * (K + 1) ≤ (b + 1) ^ p * K := by omega
  have c1 : (b - p) * (b ^ p * (K + 1)) ≤ (b - p) * ((b + 1) ^ p * K) := Nat.mul_le_mul_left _ hno
  have c2 : (b - p) * ((b + 1) ^ p * K) ≤ b ^ p * (b * K) := by
    calc (b - p) * ((b + 1) ^ p * K) = (b + 1) ^ p * (b - p) * K := by
          rw [Nat.mul_comm (b - p), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm K]
      _ ≤ b ^ (p + 1) * K := Nat.mul_le_mul_right _ h
      _ = b ^ p * (b * K) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have c3 : b ^ p * (b * K + 1) ≤ b ^ p * ((b - p) * (K + 1)) := Nat.mul_le_mul_left _ hbig
  have c4 : b ^ p * ((b - p) * (K + 1)) = (b - p) * (b ^ p * (K + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (b ^ p) (b - p), Nat.mul_assoc]
  rw [Nat.mul_add, Nat.mul_one] at c3
  omega

/-- If `u^e ≤ v^e` with `e ≥ 1` then `u ≤ v`. -/
theorem le_of_pow_le_pow {u v e : Nat} (he : 1 ≤ e) (h : u ^ e ≤ v ^ e) : u ≤ v := by
  apply Classical.byContradiction; intro hno
  have := Nat.pow_lt_pow_left (show v < u by omega) (show e ≠ 0 by omega)
  omega

/-- Geometric gain: if `Y + 1 ≤ X` and `Y ≥ 1`, then `2^(m / Y) Y^m ≤ X^m`. -/
theorem gain (X Y m : Nat) (hY : 1 ≤ Y) (hXY : Y + 1 ≤ X) : 2 ^ (m / Y) * Y ^ m ≤ X ^ m := by
  have hm : m = Y * (m / Y) + m % Y := (Nat.div_add_mod m Y).symm
  generalize m / Y = q at hm; generalize m % Y = r at hm
  subst hm
  have h2 := two_le_ratio Y hY
  have step : ∀ q, 2 ^ q * Y ^ (Y * q) ≤ (Y + 1) ^ (Y * q) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.pow_add, Nat.pow_succ]
      calc 2 ^ q * 2 * (Y ^ (Y * q) * Y ^ Y) = (2 ^ q * Y ^ (Y * q)) * (2 * Y ^ Y) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ (Y + 1) ^ (Y * q) * (Y + 1) ^ Y := Nat.mul_le_mul ih h2
        _ = _ := by rw [Nat.pow_add]
  calc 2 ^ q * Y ^ (Y * q + r) = (2 ^ q * Y ^ (Y * q)) * Y ^ r := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ (Y + 1) ^ (Y * q) * Y ^ r := Nat.mul_le_mul_right _ (step q)
    _ ≤ X ^ (Y * q) * X ^ r := Nat.mul_le_mul (Nat.pow_le_pow_left hXY _) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← Nat.pow_add]

/-- Per half-length `m`: from the per-assignment bound to a geometric bound. -/
theorem per_m (B Q K₀ J m K T β1 β2 : Nat) (hB : 1 ≤ B) (hQB : Q ≤ 2 * B)
    (hK0 : (K₀ + 1) * B ≤ K₀ * Q)
    (hT : B ^ J * T ^ (J + 2) ≤ B ^ m * Q ^ ((J + 1) * m + J))
    (S : β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J * K₀ ^ m ≤ β1 ^ (m * (J + 2)) * (K₀ + 1) ^ m) :
    β2 ^ m * K * T ≤ β1 ^ m * Q ^ m := by
  have e1 : m * (J + 2) + J = m + ((J + 1) * m + J) := by
    rw [Nat.mul_comm m (J + 2), Nat.add_mul, Nat.add_mul]; omega
  have main : (β2 ^ m * K * T) ^ (J + 2) * (B ^ J * (K₀ + 1) ^ m * 2 ^ J)
      ≤ (β1 ^ m * Q ^ m) ^ (J + 2) * (B ^ J * (K₀ + 1) ^ m * 2 ^ J) := by
    calc (β2 ^ m * K * T) ^ (J + 2) * (B ^ J * (K₀ + 1) ^ m * 2 ^ J)
        = (β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J) * (B ^ J * T ^ (J + 2)) * (K₀ + 1) ^ m := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
      _ ≤ (β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J) * (B ^ m * Q ^ ((J + 1) * m + J)) * (K₀ + 1) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT)
      _ = (β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J) * ((K₀ + 1) * B) ^ m * Q ^ ((J + 1) * m + J) := by
          rw [Nat.mul_pow]; ac_rfl
      _ ≤ (β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J) * (K₀ * Q) ^ m * Q ^ ((J + 1) * m + J) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK0 _))
      _ = (β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J * K₀ ^ m) * Q ^ (m * (J + 2) + J) := by
          rw [Nat.mul_pow, e1, Nat.pow_add Q m]; ac_rfl
      _ ≤ (β1 ^ (m * (J + 2)) * (K₀ + 1) ^ m) * Q ^ (m * (J + 2) + J) := Nat.mul_le_mul_right _ S
      _ = β1 ^ (m * (J + 2)) * (K₀ + 1) ^ m * Q ^ (m * (J + 2)) * Q ^ J := by
          rw [Nat.pow_add Q]; ac_rfl
      _ ≤ β1 ^ (m * (J + 2)) * (K₀ + 1) ^ m * Q ^ (m * (J + 2)) * (2 * B) ^ J :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQB _)
      _ = (β1 ^ m * Q ^ m) ^ (J + 2) * (B ^ J * (K₀ + 1) ^ m * 2 ^ J) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ac_rfl
  have hpos : 0 < B ^ J * (K₀ + 1) ^ m * 2 ^ J :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  exact le_of_pow_le_pow (by omega) (Nat.le_of_mul_le_mul_right main hpos)

/-- The condition `S` of `per_m` for large `m`, from a growth bound on `K`. -/
theorem large_m (K₀ J β1 β2 K m n : Nat) (hK₀ : 1 ≤ K₀)
    (hXY : β2 ^ (J + 2) * K₀ < β1 ^ (J + 2) * (K₀ + 1))
    (hK : K ^ ((J + 2) * (4 * (β2 ^ (J + 2) * K₀))) ≤ 2 ^ n) (hn : n ≤ 2 * m + 1)
    (hm : 2 * ((β2 ^ (J + 2) * K₀) * J) + 2 * (β2 ^ (J + 2) * K₀) ≤ m) (hβ2 : 1 ≤ β2) :
    β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J * K₀ ^ m ≤ β1 ^ (m * (J + 2)) * (K₀ + 1) ^ m := by
  generalize hY : β2 ^ (J + 2) * K₀ = Y at hXY hK hm
  generalize hX : β1 ^ (J + 2) * (K₀ + 1) = X at hXY
  have hY1 : 1 ≤ Y := by
    rw [← hY]; exact Nat.mul_le_mul (Nat.pow_pos (by omega)) hK₀
  have g := gain X Y m hY1 hXY
  -- `K^(J+2) 2^J ≤ 2^(m/Y)`
  have hq : K ^ (J + 2) * 2 ^ J ≤ 2 ^ (m / Y) := by
    apply le_of_pow_le_pow (show 1 ≤ 4 * Y by omega)
    have dm := Nat.div_add_mod m Y
    have ml := Nat.mod_lt m (show 0 < Y by omega)
    have e : n + J * (4 * Y) ≤ m / Y * (4 * Y) := by
      have : J * (4 * Y) = 4 * (Y * J) := by rw [Nat.mul_comm Y J, ← Nat.mul_assoc, Nat.mul_comm J 4, Nat.mul_assoc]
      have : m / Y * (4 * Y) = 4 * (Y * (m / Y)) := by
        rw [Nat.mul_comm (m / Y), Nat.mul_assoc]
      omega
    calc (K ^ (J + 2) * 2 ^ J) ^ (4 * Y) = K ^ ((J + 2) * (4 * Y)) * 2 ^ (J * (4 * Y)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 2 ^ n * 2 ^ (J * (4 * Y)) := Nat.mul_le_mul_right _ hK
      _ = 2 ^ (n + J * (4 * Y)) := by rw [Nat.pow_add]
      _ ≤ 2 ^ (m / Y * (4 * Y)) := Nat.pow_le_pow_right (by omega) e
      _ = (2 ^ (m / Y)) ^ (4 * Y) := by rw [Nat.pow_mul]
  calc β2 ^ (m * (J + 2)) * K ^ (J + 2) * 2 ^ J * K₀ ^ m
      = (K ^ (J + 2) * 2 ^ J) * Y ^ m := by
        rw [← hY, Nat.mul_pow, Nat.mul_comm m (J + 2), Nat.pow_mul]; ac_rfl
    _ ≤ 2 ^ (m / Y) * Y ^ m := Nat.mul_le_mul_right _ hq
    _ ≤ X ^ m := g
    _ = _ := by rw [← hX, Nat.mul_pow, Nat.mul_comm m (J + 2), Nat.pow_mul]

/-! ## Bias bounds -/

theorem two_ac (a c : Nat) : 2 * (a * c) ≤ a * a + c * c := by
  rcases Nat.le_total a c with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    simp only [Nat.mul_add, Nat.add_mul]; have := Nat.mul_comm d a; omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = c + d := ⟨a - c, by omega⟩
    simp only [Nat.mul_add, Nat.add_mul]; have := Nat.mul_comm d c; omega

theorem Q_expand (a c : Nat) : (a + c) * (a + c) = a * a + c * c + 2 * (a * c) := by
  simp only [Nat.mul_add, Nat.add_mul]; have := Nat.mul_comm c a; omega

theorem Q_le_2B (a c : Nat) : (a + c) * (a + c) ≤ 2 * (a * a + c * c) := by
  rw [Q_expand]; have := two_ac a c; omega

theorem bias_B (K₀ a c : Nat) (h1 : a ≤ K₀ * c) (h2 : c ≤ K₀ * a) :
    (K₀ + 1) * (a * a + c * c) ≤ K₀ * ((a + c) * (a + c)) := by
  rw [Q_expand]
  have e1 : a * a ≤ K₀ * (a * c) := by
    calc a * a ≤ (K₀ * c) * a := Nat.mul_le_mul_right _ h1
      _ = K₀ * (a * c) := by ac_rfl
  have e2 : c * c ≤ K₀ * (a * c) := by
    calc c * c ≤ (K₀ * a) * c := Nat.mul_le_mul_right _ h2
      _ = K₀ * (a * c) := by ac_rfl
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  have : K₀ * (2 * (a * c)) = 2 * (K₀ * (a * c)) := by ac_rfl
  omega

/-- `Q² = E B + z²` with `z = 2ac`. -/
theorem QQ_eq (a c : Nat) : ((a + c) * (a + c)) * ((a + c) * (a + c))
    = (a * a + c * c + 4 * (a * c)) * (a * a + c * c) + (2 * (a * c)) * (2 * (a * c)) := by
  rw [Q_expand]
  generalize a * a + c * c = B; generalize a * c = z
  simp only [Nat.add_mul, Nat.mul_add]
  have : 2 * z * B = B * (2 * z) := Nat.mul_comm _ _
  have : 4 * z * B = 2 * (B * (2 * z)) := by
    rw [show 4 * z * B = 2 * (2 * z * B) by rw [show 4 = 2 * 2 from rfl, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]]
    rw [Nat.mul_comm (2 * z) B]
  omega

/-- The integer `J = 17 x` with `x + 1 = (K₀+1)^4` satisfies the condition of `assignment_bound`. -/
theorem choice_J (K₀ a c : Nat) (hK₀ : 1 ≤ K₀) (_ha : 1 ≤ a) (_hc : 1 ≤ c) (h1 : a ≤ K₀ * c) (h2 : c ≤ K₀ * a) :
    9 * ((a * a + c * c + 4 * (a * c)) * (a * a + c * c)) ^ (17 * ((K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1))
        * ((a + c) * (a + c))
      ≤ (a * a + c * c) * ((a + c) * (a + c)) ^ (2 * (17 * ((K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1))) := by
  have hQQ := QQ_eq a c
  have hQ2B := Q_le_2B a c
  -- `Q ≤ L·ac`
  have hL : (a + c) * (a + c) ≤ (K₀ + 1) * (K₀ + 1) * (a * c) := by
    have u1 : a + c ≤ (K₀ + 1) * c := by rw [Nat.add_mul, Nat.one_mul]; omega
    have u2 : a + c ≤ (K₀ + 1) * a := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc (a + c) * (a + c) ≤ ((K₀ + 1) * c) * ((K₀ + 1) * a) := Nat.mul_le_mul u1 u2
      _ = _ := by ac_rfl
  have hz : ((a + c) * (a + c)) * ((a + c) * (a + c))
      ≤ ((K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1))) * ((2 * (a * c)) * (2 * (a * c))) := by
    have hz1 : (a + c) * (a + c) ≤ (K₀ + 1) * (K₀ + 1) * (2 * (a * c)) :=
      Nat.le_trans hL (Nat.mul_le_mul_left ((K₀ + 1) * (K₀ + 1)) (show a * c ≤ 2 * (a * c) by omega))
    calc _ ≤ ((K₀ + 1) * (K₀ + 1) * (2 * (a * c))) * ((K₀ + 1) * (K₀ + 1) * (2 * (a * c))) :=
          Nat.mul_le_mul hz1 hz1
      _ = _ := by ac_rfl
  have hM16 : 1 ≤ (K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1 := by
    have u : 2 ≤ K₀ + 1 := by omega
    have u2 : 2 * 2 ≤ (K₀ + 1) * (K₀ + 1) := Nat.mul_le_mul u u
    have u4 : (2 * 2) * (2 * 2) ≤ (K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) := Nat.mul_le_mul u2 u2
    omega
  have hMx : (K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) = ((K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1) + 1 := by
    omega
  rw [hMx] at hz
  generalize (K₀ + 1) * (K₀ + 1) * ((K₀ + 1) * (K₀ + 1)) - 1 = x at hz hM16 ⊢
  generalize (a + c) * (a + c) = Q at *
  generalize a * a + c * c + 4 * (a * c) = E at *
  generalize a * a + c * c = B at *
  generalize 2 * (a * c) = z at *
  have hEB : (x + 1) * (E * B) ≤ x * (Q * Q) := by
    have u1 : (x + 1) * (Q * Q) = (x + 1) * (E * B) + (x + 1) * (z * z) := by rw [hQQ, Nat.mul_add]
    have u2 : (x + 1) * (Q * Q) = x * (Q * Q) + Q * Q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h18 := eighteen x hM16
  have hx : 0 < x ^ (17 * x) := Nat.pow_pos (by omega)
  have k1 : 18 * (E * B) ^ (17 * x) ≤ (Q * Q) ^ (17 * x) := by
    have : x ^ (17 * x) * (18 * (E * B) ^ (17 * x)) ≤ x ^ (17 * x) * (Q * Q) ^ (17 * x) := by
      calc x ^ (17 * x) * (18 * (E * B) ^ (17 * x)) = (18 * x ^ (17 * x)) * (E * B) ^ (17 * x) := by ac_rfl
        _ ≤ (x + 1) ^ (17 * x) * (E * B) ^ (17 * x) := Nat.mul_le_mul_right _ h18
        _ = ((x + 1) * (E * B)) ^ (17 * x) := by rw [Nat.mul_pow (x + 1)]
        _ ≤ (x * (Q * Q)) ^ (17 * x) := Nat.pow_le_pow_left hEB _
        _ = _ := by rw [Nat.mul_pow x]
    exact Nat.le_of_mul_le_mul_left this hx
  calc 9 * (E * B) ^ (17 * x) * Q ≤ 9 * (E * B) ^ (17 * x) * (2 * B) := Nat.mul_le_mul_left _ hQ2B
    _ = (18 * (E * B) ^ (17 * x)) * B := by
        rw [show 18 = 9 * 2 from rfl]; ac_rfl
    _ ≤ (Q * Q) ^ (17 * x) * B := Nat.mul_le_mul_right _ k1
    _ = _ := by rw [Nat.pow_mul Q 2, Nat.pow_two, Nat.mul_comm]

end Moments
