import Main15
import Witness

namespace Order15

/-- The exact extremal value at the counterexample to the logarithm formula. -/
theorem exact_fifteen : isMaximum 15 5 := by
  refine ⟨force_fifteen, ?_⟩
  intro m hm
  obtain ⟨T,hT⟩ := Witness.tight
  by_contra! gt
  apply T.contains_iff.mp (hm T)
  intro l hl hp
  have lt := hT l hl hp
  omega

theorem strict_at_fifteen : isMaximum 15 5 ∧ Nat.log 2 15 + 1 < 5 :=
  ⟨exact_fifteen, by decide⟩

end Order15
