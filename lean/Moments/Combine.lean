import Moments.Bounds
/-!
# Combining the two bounds for one assignment

With `B = a²+c²`, `Q = (a+c)²`, `E = a²+c²+4ac`, and an integer `J` with
`9 (E B)^J Q ≤ B Q^(2J)`, every assignment with `r + s ≤ m + 1` satisfies
`B^J W^(J+2) ≤ B^m Q^((J+1) m + J)`.
-/

namespace Moments
open Classical

theorem hw_sum (a c : Nat) : hw a c 0 + 2 * hw a c (-1) + 2 * hw a c 1 = a * a + c * c + 4 * (a * c) := by
  simp only [hw, show ((-1 : Int) = 0) = False from by decide, show ((1 : Int) = 0) = False from by decide,
    if_true, if_false]; omega

theorem pow_le_pow_of_le' {x y : Nat} (h : x ≤ y) (k : Nat) : x ^ k ≤ y ^ k := Nat.pow_le_pow_left h k

/-- F1: `B · X16 · Q^(2r) ≤ (E B)^r Q^(m+1)`. -/
theorem F1 (B Q E m r s : Nat) (hBQ : B ≤ Q) (hr : 1 ≤ r) (hrs : r ≤ s) (hd : r + s ≤ m + 1) :
    B * (E ^ r * Q ^ (s - r) * B ^ (m - s)) * Q ^ (2 * r) ≤ (E * B) ^ r * Q ^ (m + 1) := by
  have e1 : 1 + (m - s) = r + (m + 1 - s - r) := by omega
  have e2 : (s - r) + 2 * r + (m + 1 - s - r) = m + 1 := by omega
  calc B * (E ^ r * Q ^ (s - r) * B ^ (m - s)) * Q ^ (2 * r)
      = E ^ r * (B ^ (1 + (m - s)) * (Q ^ (s - r) * Q ^ (2 * r))) := by
        rw [Nat.pow_add, Nat.pow_one]; ac_rfl
    _ = E ^ r * (B ^ r * B ^ (m + 1 - s - r) * (Q ^ (s - r) * Q ^ (2 * r))) := by
        rw [e1, Nat.pow_add]
    _ ≤ E ^ r * (B ^ r * Q ^ (m + 1 - s - r) * (Q ^ (s - r) * Q ^ (2 * r))) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left hBQ _
    _ = (E * B) ^ r * Q ^ ((s - r) + 2 * r + (m + 1 - s - r)) := by
        rw [Nat.mul_pow, Nat.pow_add, Nat.pow_add]; ac_rfl
    _ = (E * B) ^ r * Q ^ (m + 1) := by rw [e2]

/-- F2: `X17² · B^r ≤ 9^r B^m Q^(m+r)`. -/
theorem F2 (B Q m r : Nat) (hBQ : B ≤ Q) (hrm : r ≤ m) :
    (3 ^ r * (B ^ ((m - r + 1) / 2) * Q ^ (m - (m - r + 1) / 2))) ^ 2 * B ^ r
      ≤ 9 ^ r * B ^ m * Q ^ (m + r) := by
  let p := (m - r + 1) / 2
  have hp1 : m ≤ 2 * p + r := by omega
  have hp2 : 2 * p + r ≤ m + 1 := by omega
  have e1 : 2 * p + r = m + (2 * p + r - m) := by omega
  have e2 : 2 * (m - p) + (2 * p + r - m) = m + r := by omega
  calc (3 ^ r * (B ^ p * Q ^ (m - p))) ^ 2 * B ^ r
      = (3 ^ r) ^ 2 * (B ^ (2 * p + r) * Q ^ (2 * (m - p))) := by
        rw [Nat.pow_two, Nat.pow_two, Nat.pow_add, Nat.two_mul, Nat.two_mul, Nat.pow_add, Nat.pow_add]
        ac_rfl
    _ = 9 ^ r * (B ^ m * B ^ (2 * p + r - m) * Q ^ (2 * (m - p))) := by
        have eB : B ^ (2 * p + r) = B ^ m * B ^ (2 * p + r - m) := by
          rw [← Nat.pow_add]; congr 1
        rw [eB, ← Nat.pow_mul, Nat.mul_comm r 2, Nat.pow_mul]
    _ ≤ 9 ^ r * (B ^ m * Q ^ (2 * p + r - m) * Q ^ (2 * (m - p))) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left hBQ _
    _ = 9 ^ r * B ^ m * Q ^ (m + r) := by
        rw [← e2, Nat.pow_add]; ac_rfl

end Moments

namespace Moments
open Classical

theorem pow_swap (x a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

/-- The exponent algebra of the combination, over opaque quantities. -/
theorem combine_alg (B Q E W r J m : Nat) (hB : 0 < B) (hQ : 0 < Q)
    (h1 : (B * W * Q ^ (2 * r)) ^ J ≤ ((E * B) ^ r * Q ^ (m + 1)) ^ J)
    (h2 : W ^ 2 * B ^ r ≤ 9 ^ r * B ^ m * Q ^ (m + r))
    (h3 : (9 * (E * B) ^ J * Q) ^ r ≤ (B * Q ^ (2 * J)) ^ r) :
    B ^ J * W ^ (J + 2) ≤ B ^ m * Q ^ ((J + 1) * m + J) := by
  have hF : 0 < B ^ r * (Q ^ (2 * r)) ^ J * Q ^ r :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos (Nat.pow_pos hQ))) (Nat.pow_pos hQ)
  apply Nat.le_of_mul_le_mul_right _ hF
  calc B ^ J * W ^ (J + 2) * (B ^ r * (Q ^ (2 * r)) ^ J * Q ^ r)
      = (B * W * Q ^ (2 * r)) ^ J * (W ^ 2 * B ^ r) * Q ^ r := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add]; ac_rfl
    _ ≤ ((E * B) ^ r * Q ^ (m + 1)) ^ J * (9 ^ r * B ^ m * Q ^ (m + r)) * Q ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = (9 * (E * B) ^ J * Q) ^ r * ((Q ^ (m + 1)) ^ J * B ^ m * Q ^ (m + r)) := by
        simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm J r]; ac_rfl
    _ ≤ (B * Q ^ (2 * J)) ^ r * ((Q ^ (m + 1)) ^ J * B ^ m * Q ^ (m + r)) :=
        Nat.mul_le_mul_right _ h3
    _ = B ^ m * Q ^ ((J + 1) * m + J) * (B ^ r * (Q ^ (2 * r)) ^ J * Q ^ r) := by
        rw [Nat.mul_pow, pow_swap Q (2 * J) r, ← Nat.pow_mul Q (2 * r) J, ← Nat.pow_mul Q (m + 1) J]
        have e1 : (Q ^ r) ^ (2 * J) = Q ^ (2 * r * J) := by
          rw [← Nat.pow_mul]; congr 1; rw [Nat.mul_comm 2 J, Nat.mul_comm 2 r, Nat.mul_assoc,
            Nat.mul_comm 2 J, ← Nat.mul_assoc, Nat.mul_comm r J]
        rw [e1]
        have e2 : (J + 1) * m + J = (m + 1) * J + m := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm J m]; omega
        rw [e2, Nat.pow_add Q ((m + 1) * J) m, Nat.pow_add Q m r]
        ac_rfl

theorem assignment_bound_aux (a c m J : Nat) (A : Assignment m) (hrs : A.r ≤ A.s)
    (hd : A.r + A.s ≤ m + 1)
    (CJ : 9 * ((a * a + c * c + 4 * (a * c)) * (a * a + c * c)) ^ J * ((a + c) * (a + c))
      ≤ (a * a + c * c) * ((a + c) * (a + c)) ^ (2 * J)) (hpos : 1 ≤ a * a + c * c) :
    (a * a + c * c) ^ J * tmass (hw a c) m (fun u => ind (A.Ev u)) ^ (J + 2)
      ≤ (a * a + c * c) ^ m * ((a + c) * (a + c)) ^ ((J + 1) * m + J) := by
  let B := a * a + c * c
  let Q := (a + c) * (a + c)
  let E := a * a + c * c + 4 * (a * c)
  let W := tmass (hw a c) m (fun u => ind (A.Ev u))
  show B ^ J * W ^ (J + 2) ≤ B ^ m * Q ^ ((J + 1) * m + J)
  have hBQ : B ≤ Q := B_le_Q a c
  by_cases hr0 : A.r = 0
  · have : W = 0 := by
      show tmass (hw a c) m (fun u => ind (A.Ev u)) = 0
      rw [tmass_congr (hw a c) m _ (fun _ => 0) (fun u hu => by
        simp only [ind]; rw [if_neg]
        rintro ⟨h, g, w, hv, _⟩
        obtain ⟨j, hj, _, _⟩ := A.nonzero_prefix h hv (wit_h_tern w hu) w.2.1
        omega)]
      exact tmass_zero _ _
    rw [this]; simp
  have hr : 1 ≤ A.r := by omega
  have L : W ≤ E ^ A.r * Q ^ (A.s - A.r) * B ^ (m - A.s) := by
    have := bound_labels a c m A hrs
    rw [hw_sum, tri_hw] at this; exact this
  have P : W ≤ 3 ^ A.r * (B ^ ((m - A.r + 1) / 2) * Q ^ (m - (m - A.r + 1) / 2)) := bound_pivots a c m A
  have h1 : (B * W * Q ^ (2 * A.r)) ^ J ≤ ((E * B) ^ A.r * Q ^ (m + 1)) ^ J := by
    apply Nat.pow_le_pow_left
    calc B * W * Q ^ (2 * A.r) ≤ B * (E ^ A.r * Q ^ (A.s - A.r) * B ^ (m - A.s)) * Q ^ (2 * A.r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ L)
      _ ≤ _ := F1 B Q E m A.r A.s hBQ hr hrs hd
  have h2 : W ^ 2 * B ^ A.r ≤ 9 ^ A.r * B ^ m * Q ^ (m + A.r) := by
    calc W ^ 2 * B ^ A.r ≤ (3 ^ A.r * (B ^ ((m - A.r + 1) / 2) * Q ^ (m - (m - A.r + 1) / 2))) ^ 2 * B ^ A.r :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P 2)
      _ ≤ _ := F2 B Q m A.r hBQ A.hr
  have h3 : (9 * (E * B) ^ J * Q) ^ A.r ≤ (B * Q ^ (2 * J)) ^ A.r := Nat.pow_le_pow_left CJ _
  have hQpos : 0 < Q := Nat.lt_of_lt_of_le hpos hBQ
  exact combine_alg B Q E W A.r J m hpos hQpos h1 h2 h3

/-- **Bound for one assignment.** -/
theorem assignment_bound (a c m J : Nat) (A : Assignment m) (hd : A.r + A.s ≤ m + 1)
    (CJ : 9 * ((a * a + c * c + 4 * (a * c)) * (a * a + c * c)) ^ J * ((a + c) * (a + c))
      ≤ (a * a + c * c) * ((a + c) * (a + c)) ^ (2 * J)) (hpos : 1 ≤ a * a + c * c) :
    (a * a + c * c) ^ J * tmass (hw a c) m (fun u => ind (A.Ev u)) ^ (J + 2)
      ≤ (a * a + c * c) ^ m * ((a + c) * (a + c)) ^ ((J + 1) * m + J) := by
  by_cases hrs : A.r ≤ A.s
  · exact assignment_bound_aux a c m J A hrs hd CJ hpos
  · have := assignment_bound_aux a c m J A.swap (by show A.s ≤ A.r; omega)
      (by show A.s + A.r ≤ m + 1; omega) CJ hpos
    have e : tmass (hw a c) m (fun u => ind (A.swap.Ev u)) = tmass (hw a c) m (fun u => ind (A.Ev u)) :=
      tmass_congr _ _ _ _ (fun u _ => by simp only [ind, A.ev_swap u])
    rw [e] at this; exact this

end Moments
