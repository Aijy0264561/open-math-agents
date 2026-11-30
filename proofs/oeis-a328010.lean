import OMAStatements.S_oeis_a328010
import Mathlib

namespace OMA.A328010proof
open OMA.S_oeis_a328010

theorem thm : type_of% @OMA.S_oeis_a328010.main := by
  intro n
  show step^[n + 10] 17 = step^[n] 17
  rw [Function.iterate_add_apply, show step^[10] 17 = 17 by decide]

end OMA.A328010proof

theorem OMA.solution : type_of% @OMA.S_oeis_a328010.main := OMA.A328010proof.thm
