import OMAStatements.S_oeis_a359859
import Mathlib

namespace OMA.A359859proof

open OMA.S_oeis_a359859

/-- For `n = 1` the two centers see each other at squared distance 1, giving 2 circles, while
`4 * A001859(0) = 0`. -/
lemma card_one : (circles 1).card = 2 := by decide

theorem a359859_false : ¬ (type_of% @OMA.S_oeis_a359859.main) := by
  intro h
  have := h 1 (by norm_num)
  rw [card_one] at this
  revert this; decide

end OMA.A359859proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359859.main) := OMA.A359859proof.a359859_false
