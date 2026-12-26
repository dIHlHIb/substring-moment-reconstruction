import Moments.RealBinary
/-! Finite alphabets with positive real probabilities.
Author dIHlHIb. AI-assisted, without human review. -/
namespace Moments
open RelRoots CRing OField Classical
noncomputable section

theorem real_alphabet_uniform (k K : Nat) (hk : 1 ≤ K) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      ∀ p : Fin k → Real, (∀ i, 0 < p i) → sumL p (List.finRange k) = 1 →
      (∀ i, 1 ≤ nc K * p i) →
      ∀ W : List (AWord k n), W.Nodup → (∀ x, x ∈ W → AmbiguousJoint x) →
        nc (b2 ^ (n/2)) * iidMass p W ≤ nc (k*k * b1 ^ (n/2)) := by
  obtain ⟨b1,b2,hb,n0,h⟩ := alphabet_uniform k (2*K) (by omega)
  refine ⟨b1,b2,hb,n0,fun n hn p hp hs hK W nd amb => ?_⟩
  apply Approx.transfer (List.finRange k) p K hp hs hK
  intro w hw ratio
  have integer := h n hn w hw ratio
  rw [Nat.mul_assoc (k*k)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) integer
  refine Nat.le_trans (sum_map_mono W _ _ (fun x => aweight_le w n x)) ?_
  rw [← amass_lsum w n (fun (x y : AWord k n) => if y = x then 1 else 0) W]
  exact amass_mono w n _ _ (fun y => sum_point AmbiguousJoint y W nd amb)

/-- Probability of the full joint ambiguity event for an arbitrary
positive real iid letter law on Fin k. -/
theorem real_alphabet_theorem1 (k : Nat) (p : Fin k → Real)
    (hp : ∀ i, 0 < p i) (hs : sumL p (List.finRange k) = 1) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      nc (b2 ^ (n/2)) *
        eventMass (List.finRange k) mem_finRange' p (AmbiguousJoint (n:=n)) ≤
          nc (k*k * b1 ^ (n/2)) := by
  obtain ⟨K,hk,g⟩ := reciprocal_bound p hp (List.finRange k)
  obtain ⟨b1,b2,hb,n0,h⟩ := real_alphabet_uniform k K hk
  refine ⟨b1,b2,hb,n0,fun n hn => ?_⟩
  have hw := Classical.choose_spec (event_list (List.finRange k) mem_finRange'
    (AmbiguousJoint (n:=n)))
  exact h n hn p hp hs (fun i => g i (mem_finRange' i)) _ hw.1
    (fun x hx => (hw.2 x).mp hx)

end
end Moments
