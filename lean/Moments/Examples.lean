import Moments.Interleave
/-!
# Concrete words from the paper, checked by evaluation in the kernel (`decide`)
-/

namespace Moments

/-- A word from a string of `0`/`1` characters. -/
def ofString (s : String) : Word s.length := fun i => s.toList.getD i.val '0' == '1'

instance {n : Nat} : DecidableEq (Word n) := fun x y =>
  decidable_of_iff (∀ i : Fin n, x i = y i) ⟨funext, fun h _ => h ▸ rfl⟩

instance {n : Nat} (x y : Word n) : Decidable (SameMoments x y) :=
  decidable_of_iff (∀ k, k < n + 1 → 1 ≤ k → momA x k = momA y k ∧ momB x k = momB y k)
    ⟨fun h k h1 h2 => h k (by omega) h1, fun h k _ h1 => h k h1 (by omega)⟩

/-- Length-11 example on page 1 of the paper: equal moments at every length. -/
theorem example11_moments :
    SameMoments (ofString "00100111001") (ofString "00110110001") := by decide

/-- ... but different numbers of windows of length 3 with no ones (0 versus 1). -/
theorem example11_not_full :
    windowCount (ofString "00100111001") 3 0 = 0 ∧ windowCount (ofString "00110110001") 3 0 = 1 := by
  decide

theorem example11_not_reversal :
    ofString "00110110001" ≠ ofString "00100111001" ∧
    ofString "00110110001" ≠ rev (ofString "00100111001") := by decide

/-- Length-8 example (Sections 1 and 7): `01001101` and `01101001`. -/
theorem example8 :
    SameFull (ofString "01001101") (ofString "01101001") ∧
    ofString "01101001" ≠ ofString "01001101" ∧
    ofString "01101001" ≠ rev (ofString "01001101") := by
  refine ⟨?_, by decide, by decide⟩
  have : ofString "01001101" = inter (m := 2) (fun i => if i.val = 0 then false else true) := by
    decide
  have h2 : ofString "01101001" = inter (rev (n := 2) (fun i => if i.val = 0 then false else true)) := by
    decide
  rw [this, h2]
  exact (interleave_ambiguous _ (by decide)).1

end Moments
