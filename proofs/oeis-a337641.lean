import OMAStatements.S_oeis_a337641
import Mathlib

namespace OMA.A337641proof
open OMA.S_oeis_a337641

theorem thm : type_of% @OMA.S_oeis_a337641.main := by
  intro n
  unfold maxSides
  by_cases h : n < 43
  · interval_cases n <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    decide

end OMA.A337641proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337641.main := OMA.A337641proof.thm
