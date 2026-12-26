import Moments.Theorem1
import Moments.Count
/-!
# The families of assignments

For a split pair `h, g` of length `n` the product `h g` is divisible by `z^(n+1) - 1`. Factor
`z^(n+1) - 1` into irreducibles over the field with three elements. Each factor divides `h` or
`g`, so `D₁ ∣ h` and `D₂ ∣ g` with `deg D₁ + deg D₂ = n + 1`, all modulo 3. An antisymmetric
ternary `h` divisible by `D₁` modulo 3 is determined by its first `⌈(n - deg D₁)/2⌉` entries:
a difference of two ternary entries is at most 2 in absolute value, so it is 0 as soon as it is
0 modulo 3. By `Count.lean` the possible `D₁, D₂` lie in a list of subexponential size.
-/

namespace Moments
open Classical

/-- A sequence vanishing from `n` on, as a polynomial modulo 3. -/
def red (n : Nat) (h : Nat → Int) (hz : ∀ k, n ≤ k → h k = 0) : P3 := mk h ⟨n, hz⟩

/-- `D` divides `h` modulo 3. -/
def DvSeq (n : Nat) (D : P3) (h : Nat → Int) : Prop :=
  ∃ hz : ∀ k, n ≤ k → h k = 0, Dv D (red n h hz)

theorem low_zero3 (D u : P3) (h0 : D.1 0 ≠ 0) (r : Nat) (hz : ∀ k, k < r → (D * u).1 k = 0) :
    ∀ k, k < r → u.1 k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have e := hz k hk
    rw [mul_coef] at e; unfold conv at e
    rw [sumTo_succ', sumTo_eq_zero (fun i hi => by
      rw [ih (k - (i + 1)) (by omega) (by omega), Int.mul_zero]), Int.add_zero, Nat.sub_zero] at e
    apply Classical.byContradiction; intro hne
    exact mul_ne3 (D.cases3 0) (u.cases3 k) h0 hne e

/-- **Prefix injection modulo 3.** -/
theorem prefix_injection3 (D : P3) (d n r : Nat) (hD : Deg D d) (h0 : D.1 0 ≠ 0) (hr : n ≤ d + 2 * r)
    (h h' : Nat → Int) (ah : Antisym h n) (ah' : Antisym h' n) (dh : DvSeq n D h) (dh' : DvSeq n D h')
    (agree : ∀ j, j < r → h j = h' j) : ∀ j, h j % 3 = h' j % 3 := by
  obtain ⟨zh, q, eq⟩ := dh
  obtain ⟨zh', q', eq'⟩ := dh'
  have cu : ∀ k, (D * (q + -q')).1 k = (h k - h' k) % 3 := by
    intro k
    rw [mul_add3, mul_neg3, ← eq, ← eq', add_coef, neg_coef]
    show (h k % 3 + -(h' k % 3) % 3) % 3 = _
    omega
  have high : ∀ k, n ≤ k + r → h k - h' k = 0 := by
    intro k hk
    by_cases hkn : n ≤ k
    · rw [zh k hkn, zh' k hkn]; rfl
    · have j1 := ah (n - 1 - k) (by omega)
      have j2 := ah' (n - 1 - k) (by omega)
      rw [show n - 1 - (n - 1 - k) = k by omega] at j1 j2
      rw [j1, j2, agree (n - 1 - k) (by omega)]; omega
  have lowu := low_zero3 D (q + -q') h0 r (fun k hk => by rw [cu, agree k hk, Int.sub_self]; rfl)
  have u0 : q + -q' = zero3 := by
    rcases deg_exists (q + -q') with h | ⟨e, he⟩
    · exact h
    · exfalso
      have her : r ≤ e := by
        apply Classical.byContradiction; intro h; exact he.1 (lowu e (by omega))
      apply (deg_mul hD he).1
      rw [cu, high _ (by omega)]; rfl
  intro j
  have := cu j
  rw [u0, mul_zero3, zero_coef] at this
  omega

/-- What is needed of a pair of divisors. -/
def Good (n : Nat) (P : P3 × P3) : Prop :=
  P.1.1 0 ≠ 0 ∧ P.2.1 0 ≠ 0 ∧ ∃ d e, Deg P.1 d ∧ Deg P.2 e ∧ n ≤ d + e

theorem inj_side {n : Nat} {D : P3} {d : Nat} (hD : Deg D d) (h0 : D.1 0 ≠ 0) (h h' : Nat → Int)
    (hv : Antisym h n ∧ DvSeq n D h) (hv' : Antisym h' n ∧ DvSeq n D h')
    (t : ∀ j, j < n / 2 → h j = -1 ∨ h j = 0 ∨ h j = 1) (t' : ∀ j, j < n / 2 → h' j = -1 ∨ h' j = 0 ∨ h' j = 1)
    (hag : ∀ j, j < min ((n - d + 1) / 2) (n / 2) → h j = h' j) : ∀ j, j < n / 2 → h j = h' j := by
  intro j hj
  by_cases hm : (n - d + 1) / 2 ≤ n / 2
  · have := prefix_injection3 D d n ((n - d + 1) / 2) hD h0 (by omega) h h' hv.1 hv'.1 hv.2 hv'.2
      (fun i hi => hag i (by omega)) j
    have := t j hj; have := t' j hj; omega
  · exact hag j (by omega)

theorem zero_side (n : Nat) (D : P3) : Antisym (fun _ => 0) n ∧ DvSeq n D (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, zero3, by rw [mul_zero3]; exact P3.ext' fun i => by rw [zero_coef]; rfl⟩

/-- A good pair of divisors gives an assignment. -/
theorem good_assignment (n : Nat) (P : P3 × P3) (hP : Good n P) : ∃ A : Assignment (n / 2),
    A.r + A.s ≤ n / 2 + 1 ∧ (∀ h, Antisym h n → DvSeq n P.1 h → A.V h) ∧ (∀ g, Antisym g n → DvSeq n P.2 g → A.W g) := by
  obtain ⟨c1, c2, d, e, hd, he, hde⟩ := hP
  refine ⟨{ V := fun h => Antisym h n ∧ DvSeq n P.1 h, W := fun g => Antisym g n ∧ DvSeq n P.2 g,
            r := min ((n - d + 1) / 2) (n / 2), s := min ((n - e + 1) / 2) (n / 2),
            injV := fun h h' hv hv' t t' hag => inj_side hd c1 h h' hv hv' t t' hag,
            injW := fun h h' hv hv' t t' hag => inj_side he c2 h h' hv hv' t t' hag,
            zeroV := zero_side n P.1, zeroW := zero_side n P.2,
            hr := Nat.min_le_right _ _, hs := Nat.min_le_right _ _ }, ?_, fun h a b => ⟨a, b⟩, fun g a b => ⟨a, b⟩⟩
  show min ((n - d + 1) / 2) (n / 2) + min ((n - e + 1) / 2) (n / 2) ≤ n / 2 + 1
  omega

/-- A trivial assignment, used for list entries that are not good. -/
def trivialA (m : Nat) : Assignment m where
  V := fun h => ∀ j, h j = 0
  W := fun g => ∀ j, g j = 0
  r := 0
  s := 0
  injV := fun h h' a b _ _ _ j _ => by rw [a j, b j]
  injW := fun h h' a b _ _ _ j _ => by rw [a j, b j]
  zeroV := fun _ => rfl
  zeroW := fun _ => rfl
  hr := Nat.zero_le _
  hs := Nat.zero_le _

noncomputable def assign (n : Nat) (P : P3 × P3) : Assignment (n / 2) :=
  if h : Good n P then Classical.choose (good_assignment n P h) else trivialA _

/-! ## The polynomial `z^N - 1` -/

/-- `z^N - 1` modulo 3. -/
def cyc (N : Nat) : P3 := mon 1 N + mon 2 0

theorem deg_cyc {N : Nat} (hN : 1 ≤ N) : Deg (cyc N) N := by
  constructor
  · unfold cyc; rw [add_coef, mon_coef, mon_coef, if_pos rfl, if_neg (by omega)]; decide
  · intro i hi; unfold cyc; rw [add_coef, mon_coef, mon_coef, if_neg (by omega), if_neg (by omega)]; rfl

theorem cyc_zero {N : Nat} (hN : 1 ≤ N) : (cyc N).1 0 ≠ 0 := by
  unfold cyc; rw [add_coef, mon_coef, mon_coef, if_pos rfl, if_neg (by omega)]; decide

theorem cyc_mul (N : Nat) (C : P3) (k : Nat) :
    (cyc N * C).1 k = ((if k < N then 0 else C.1 (k - N)) - C.1 k) % 3 := by
  unfold cyc
  rw [add_mul3, add_coef, mon_mul, mon_mul, if_neg (Nat.not_lt_zero k), Nat.sub_zero]
  split <;> omega

/-- If the product `h g` reduces to 0 modulo `z^N - 1`, then `z^N - 1` divides it modulo 3. -/
theorem cyc_dvd (N : Nat) (p : Nat → Int) (hs : ∀ k, 2 * N ≤ k → p k = 0)
    (hc : ∀ t, t < N → p t + p (t + N) = 0) (hf : Fs p) : Dv (cyc N) (mk p hf) := by
  have fC : Fs (fun i => if i < N then p (i + N) else 0) :=
    ⟨N, fun i hi => by simp only [show ¬ i < N by omega, if_false]⟩
  refine ⟨mk _ fC, ?_⟩
  apply P3.ext'; intro k
  rw [cyc_mul]
  show p k % 3 % 3 = ((if k < N then 0 else (if k - N < N then p (k - N + N) else 0) % 3)
    - (if k < N then p (k + N) else 0) % 3) % 3 % 3
  by_cases h1 : k < N
  · simp only [h1, if_true]; have := hc k h1; omega
  · simp only [h1, if_false]
    by_cases h2 : k - N < N
    · simp only [h2, if_true, show k - N + N = k by omega]; omega
    · simp only [h2, if_false, hs k (by omega)]; rfl

theorem const_ne_of_mul {a b : P3} (h : (a * b).1 0 ≠ 0) : a.1 0 ≠ 0 ∧ b.1 0 ≠ 0 := by
  have e : (a * b).1 0 = a.1 0 * b.1 0 % 3 := by rw [mul_coef]; simp [conv, sumTo]
  rw [e] at h
  exact ⟨fun h0 => h (by rw [h0, Int.zero_mul]; rfl), fun h0 => h (by rw [h0, Int.mul_zero]; rfl)⟩

/-- **The family** for length `n` and cut-off `T`, with its size. -/
theorem exists_family (n T : Nat) : ∃ (F : SplitFamily n) (b : Nat), T * b ≤ n + 1 ∧
    F.fam.length = ((n + 2) ^ 3 ^ T * 2 ^ b) * ((n + 2) ^ 3 ^ T * 2 ^ b) := by
  obtain ⟨L, u, hL, hu, hfac⟩ := factorization (n + 1) (cyc (n + 1)) (deg_cyc (by omega))
  have hdeg : Deg (prod3 L) (n + 1) := by
    rcases deg_exists (prod3 L) with h | ⟨D, hD⟩
    · exfalso; rw [h, mul_zero3] at hfac
      have := deg_cyc (N := n + 1) (by omega); rw [hfac] at this; exact not_deg_zero _ this
    · have := deg_unique (deg_cyc (N := n + 1) (by omega)) (by rw [hfac]; exact deg_mul hu hD)
      rw [Nat.zero_add] at this; rw [this]; exact hD
  have hc0 : (prod3 L).1 0 ≠ 0 := by
    have := cyc_zero (N := n + 1) (by omega); rw [hfac] at this; exact (const_ne_of_mul this).2
  have hlen := length_le_deg hL hdeg
  let S := cands T (n + 1) L
  let Ps := S.flatMap (fun a => S.map (fun b => (a, b)))
  refine ⟨⟨Ps.map (assign n), ?_, ?_⟩, (L.filter (fun x => !small T x)).length, length_big T hL hdeg, ?_⟩
  · intro A hA
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hA
    unfold assign; split
    · next h => exact (Classical.choose_spec (good_assignment n P h)).1
    · exact Nat.zero_le _
  · intro h g hs
    obtain ⟨hz, ah, ag, _, _, _, hfold⟩ := hs
    have zh : ∀ k, n ≤ k → h k = 0 := fun k hk => (hz k hk).1
    have zg : ∀ k, n ≤ k → g k = 0 := fun k hk => (hz k hk).2
    have hsupp : ∀ k, 2 * n ≤ k → conv h g k = 0 := fun k hk => conv_beyond h g n n zh zg k (by omega)
    have hdv : Dv (cyc (n + 1)) (red n h zh * red n g zg) := by
      unfold red; rw [mk_mul]
      refine cyc_dvd (n + 1) _ (fun k hk => hsupp k (by omega)) (fun t ht => ?_) _
      have := hfold t ht
      unfold fold at this
      simp only [sumTo, Int.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at this
      rw [hsupp (t + 2 * (n + 1)) (by omega), Int.add_zero] at this; exact this
    have hdv' : Dv (prod3 L) (red n h zh * red n g zg) := by
      obtain ⟨c, hc⟩ := hdv; exact ⟨u * c, by rw [hc, hfac]; ac_rfl⟩
    obtain ⟨I, J, hI, hJ, hIJ, dI, dJ⟩ := distribute L hL _ _ hdv'
    have hgood : Good n (prod3 I, prod3 J) := by
      have hc := const_ne_of_mul (a := prod3 I) (b := prod3 J) (by rw [hIJ]; exact hc0)
      refine ⟨hc.1, hc.2, ?_⟩
      rcases deg_exists (prod3 I) with h | ⟨d, hd⟩
      · exact absurd (by show (prod3 I).1 0 = 0; rw [h, zero_coef]) hc.1
      rcases deg_exists (prod3 J) with h | ⟨e, he⟩
      · exact absurd (by show (prod3 J).1 0 = 0; rw [h, zero_coef]) hc.2
      have := deg_unique hdeg (by rw [← hIJ]; exact deg_mul hd he)
      exact ⟨d, e, hd, he, by omega⟩
    have hmem : (prod3 I, prod3 J) ∈ Ps :=
      List.mem_flatMap.2 ⟨_, mem_cands T (n + 1) hI hlen, List.mem_map.2 ⟨_, mem_cands T (n + 1) hJ hlen, rfl⟩⟩
    refine ⟨assign n (prod3 I, prod3 J), List.mem_map.2 ⟨_, hmem, rfl⟩, ?_⟩
    unfold assign; rw [dif_pos hgood]
    have spec := Classical.choose_spec (good_assignment n _ hgood)
    exact ⟨spec.2.1 h ah ⟨zh, dI⟩, spec.2.2 g ag ⟨zg, dJ⟩⟩
  · show (Ps.map (assign n)).length = _
    rw [List.length_map, length_flatMap_const _ S.length (fun _ => by rw [List.length_map])]
    show (cands T (n + 1) L).length * (cands T (n + 1) L).length = _
    rw [length_cands]

/-! ## Growth -/

theorem poly_le_exp (C : Nat) : ∃ n1, ∀ n, n1 ≤ n → (n + 2) ^ C ≤ 2 ^ (n / 2) := by
  generalize ha : 4 * C + 4 = a
  refine ⟨4 * a ^ C + 8, fun n hn => ?_⟩
  have h1 : n + 2 ≤ a * 2 ^ ((n + 2) / a) := by
    have dm := Nat.div_add_mod (n + 2) a
    have ml := Nat.mod_lt (n + 2) (show 0 < a by omega)
    have h2 : (n + 2) / a + 1 ≤ 2 ^ ((n + 2) / a) := Nat.lt_two_pow_self
    have h3 := Nat.mul_le_mul_left a h2
    rw [Nat.mul_add, Nat.mul_one] at h3; omega
  have h4 : 4 * (C * ((n + 2) / a)) ≤ n + 2 := by
    calc 4 * (C * ((n + 2) / a)) = (4 * C) * ((n + 2) / a) := by rw [Nat.mul_assoc]
      _ ≤ a * ((n + 2) / a) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n + 2 := Nat.mul_div_le _ _
  have h5 : a ^ C ≤ 2 ^ (a ^ C) := Nat.le_of_lt Nat.lt_two_pow_self
  calc (n + 2) ^ C ≤ (a * 2 ^ ((n + 2) / a)) ^ C := Nat.pow_le_pow_left h1 C
    _ = a ^ C * 2 ^ (C * ((n + 2) / a)) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm ((n + 2) / a) C]
    _ ≤ 2 ^ (a ^ C) * 2 ^ (C * ((n + 2) / a)) := Nat.mul_le_mul_right _ h5
    _ = 2 ^ (a ^ C + C * ((n + 2) / a)) := by rw [Nat.pow_add]
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Families of subexponential size exist.** -/
theorem families : ∀ d, 1 ≤ d → ∃ n1, ∀ n, n1 ≤ n → ∃ F : SplitFamily n, F.fam.length ^ d ≤ 2 ^ n := by
  intro d hd
  obtain ⟨n1, h1⟩ := poly_le_exp (3 ^ (8 * d) * (2 * d))
  refine ⟨n1 + 1, fun n hn => ?_⟩
  obtain ⟨F, b, hb, hlen⟩ := exists_family n (8 * d)
  refine ⟨F, ?_⟩
  have h2 := h1 n (by omega)
  have hb' : 8 * (d * b) ≤ n + 1 := by rw [← Nat.mul_assoc]; exact hb
  calc F.fam.length ^ d = (n + 2) ^ (3 ^ (8 * d) * (2 * d)) * 2 ^ (b * (2 * d)) := by
        rw [hlen, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 2 ^ (n / 2) * 2 ^ (b * (2 * d)) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (n / 2 + b * (2 * d)) := by rw [Nat.pow_add]
    _ ≤ 2 ^ n := by
        apply Nat.pow_le_pow_right (by omega)
        have : b * (2 * d) = 2 * (d * b) := by ac_rfl
        omega

/-- **Theorem 1**, with no hypothesis. For every bias bound `K₀` there are integers `b₁ < b₂` such
that for all large `n` and every bias `p = a/(a+c)` with `a ≤ K₀ c`, `c ≤ K₀ a`, a random word
of length `n` is ambiguous for the two moments with probability at most `(b₁/b₂)^⌊n/2⌋`. -/
theorem theorem1 (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      b2 ^ (n / 2) * wmass a c n (fun x => ind (AmbiguousMoments x)) ≤ b1 ^ (n / 2) * (a + c) ^ n :=
  theorem1_of_split families K₀ hK₀

end Moments
