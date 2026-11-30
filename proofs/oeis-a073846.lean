import OMAStatements.S_oeis_a073846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a073846.main := by
  intro n hn
  unfold OMA.S_oeis_a073846.a
  constructor
  · rw [if_neg (by omega)]
    congr 1
    omega
  · rw [if_pos (by omega)]
    congr 1
    omega
