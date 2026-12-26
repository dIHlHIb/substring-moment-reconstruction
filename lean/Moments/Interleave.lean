import Moments.Full
/-!
# Section 7 of the paper: interleaving with `01`

For a separator word `s` of length `m = t - 1`, `inter s` is
`0 1 s_0 0 1 s_1 ⋯ 0 1 s_{m-1} 0 1`, of length `3m + 2 = 3t - 1`.
Reversing only the separator keeps the full composition data.
-/

namespace Moments

/-- Position `3j` holds `0`, position `3j+1` holds `1`, position `3j+2` holds `s_j`. -/
def inter {m : Nat} (s : Word m) : Word (3 * m + 2) := fun i =>
  if h : i.val % 3 = 2 then s ⟨i.val / 3, by omega⟩ else decide (i.val % 3 = 1)

theorem bit_inter {m : Nat} (s : Word m) (i : Nat) (hi : i < 3 * m + 2) :
    bit (inter s) i = if i % 3 = 2 then bit s (i / 3) else if i % 3 = 1 then 1 else 0 := by
  unfold bit inter
  simp only [hi, dite_true]
  by_cases h2 : i % 3 = 2
  · have : i / 3 < m := by omega
    simp [h2, this]
  · by_cases h1 : i % 3 = 1 <;> simp [h1, h2]

/-- Prefix counts of ones of an interleaved word. -/
theorem pre_inter {m : Nat} (s : Word m) : ∀ i, i ≤ 3 * m + 2 →
    pre (bit (inter s)) i = (i / 3 : Nat) + pre (bit s) (i / 3) + (if i % 3 = 2 then 1 else 0) := by
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro hi
    rw [pre_succ, ih (by omega), bit_inter s i (by omega)]
    by_cases h2 : i % 3 = 2
    · have e1 : (i + 1) / 3 = i / 3 + 1 := by omega
      have e2 : (i + 1) % 3 ≠ 2 := by omega
      rw [e1, pre_succ]; simp only [h2, e2, if_true, if_false]; push_cast; omega
    · by_cases h1 : i % 3 = 1
      · have e1 : (i + 1) / 3 = i / 3 := by omega
        have e2 : (i + 1) % 3 = 2 := by omega
        rw [e1]; simp only [h2, h1, e2, if_true, if_false]; omega
      · have e1 : (i + 1) / 3 = i / 3 := by omega
        have e2 : (i + 1) % 3 ≠ 2 := by omega
        rw [e1]; simp only [h2, h1, e2, if_false]; omega

theorem pre_rev {m : Nat} (s : Word m) (u : Nat) (hu : u ≤ m) :
    pre (bit (rev s)) u = pre (bit s) m - pre (bit s) (m - u) := by
  have hs := sumTo_split (bit s) (m - u) u
  have e : m - u + u = m := by omega
  rw [e] at hs
  have h2 : sumTo (fun j => bit s (m - u + j)) u = pre (bit (rev s)) u := by
    unfold pre
    rw [← sumTo_rev]
    apply sumTo_congr; intro j hj
    rw [bit_rev s j (by omega)]; congr 1; omega
  unfold pre at *; omega

/-- The window involution: start `3u₁+e₁`, end `3u₂+e₂` ↦ start `3(m-u₂)+e₁`, end `3(m-u₁)+e₂`. -/
def flip (m k i : Nat) : Nat := 3 * (m - (i + k) / 3) + i % 3

theorem win_inter_flip {m : Nat} (s : Word m) (k i : Nat) (hik : i + k ≤ 3 * m + 2) :
    win (bit (inter (rev s))) (flip m k i) k = win (bit (inter s)) i k := by
  rw [win_eq_pre, win_eq_pre]
  unfold flip
  have a1 : (3 * (m - (i + k) / 3) + i % 3 + k) / 3 = m - i / 3 := by omega
  have a2 : (3 * (m - (i + k) / 3) + i % 3 + k) % 3 = (i + k) % 3 := by omega
  have a3 : (3 * (m - (i + k) / 3) + i % 3) / 3 = m - (i + k) / 3 := by omega
  have a4 : (3 * (m - (i + k) / 3) + i % 3) % 3 = i % 3 := by omega
  rw [pre_inter (rev s) _ (by omega), pre_inter (rev s) _ (by omega), a1, a2, a3, a4,
    pre_inter s _ (by omega), pre_inter s _ (by omega),
    pre_rev s _ (by omega), pre_rev s _ (by omega)]
  have b1 : m - (m - i / 3) = i / 3 := by omega
  have b2 : m - (m - (i + k) / 3) = (i + k) / 3 := by omega
  rw [b1, b2]
  have c1 : ((m - i / 3 : Nat) : Int) = (m : Int) - ((i / 3 : Nat) : Int) := by omega
  have c2 : ((m - (i + k) / 3 : Nat) : Int) = (m : Int) - (((i + k) / 3 : Nat) : Int) := by omega
  rw [c1, c2]; omega

theorem windowCount_inter_rev {m : Nat} (s : Word m) (k : Nat) (w : Int) :
    windowCount (inter (rev s)) k w = windowCount (inter s) k w := by
  unfold windowCount
  rw [← sumTo_involution _ (3 * m + 2 + 1 - k) (flip m k)]
  · apply sumTo_congr; intro i hi
    rw [win_inter_flip s k i (by omega)]
  · intro i hi; unfold flip; omega
  · intro i hi; unfold flip; omega

theorem inter_rev_ne {m : Nat} (s : Word m) (hs : s ≠ rev s) : inter (rev s) ≠ inter s := by
  intro h
  apply hs
  funext j
  have := congrFun h ⟨3 * j.val + 2, by omega⟩
  unfold inter at this
  have e2 : (3 * j.val + 2) % 3 = 2 := by omega
  have e3 : (3 * j.val + 2) / 3 = j.val := by omega
  simp only [e2, e3, dite_true] at this
  exact this.symm

theorem inter_ne_rev {m : Nat} (s t : Word m) : inter t ≠ rev (inter s) := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  unfold inter rev at this
  have e : (3 * m + 2 - 1 - 0) % 3 = 1 := by omega
  simp [e] at this

/-- **Section 7.** For every separator length `m` (so `n = 3m + 2 = 3t - 1`) and every
nonpalindromic separator `s`, the interleaved word has a competitor with the same full data
outside its reversal orbit, hence also one with the same two moments. -/
theorem interleave_ambiguous {m : Nat} (s : Word m) (hs : s ≠ rev s) :
    SameFull (inter s) (inter (rev s)) ∧ AmbiguousFull (inter s) ∧ AmbiguousMoments (inter s) := by
  have hf : SameFull (inter s) (inter (rev s)) :=
    fun k _ _ w => (windowCount_inter_rev s k w).symm
  have ha : AmbiguousFull (inter s) := ⟨inter (rev s), hf, inter_rev_ne s hs, inter_ne_rev s _⟩
  exact ⟨hf, ha, ambiguousFull_moments ha⟩

end Moments
