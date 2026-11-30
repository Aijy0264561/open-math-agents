import OMAStatements.S_oeis_a240567
import Mathlib

namespace OMA.A240567proof
open OMA.S_oeis_a240567

theorem thm : type_of% @OMA.S_oeis_a240567.main := by
  intro n h
  unfold a
  rw [if_neg (by omega)]

end OMA.A240567proof

theorem OMA.solution : type_of% @OMA.S_oeis_a240567.main := OMA.A240567proof.thm
