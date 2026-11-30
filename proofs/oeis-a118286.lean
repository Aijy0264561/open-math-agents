import OMAStatements.S_oeis_a118286
import Mathlib

namespace OMA.A118286proof
open OMA.S_oeis_a118286

theorem thm : type_of% @OMA.S_oeis_a118286.main := by
  intro k _
  unfold a
  split_ifs <;> omega

end OMA.A118286proof

theorem OMA.solution : type_of% @OMA.S_oeis_a118286.main := OMA.A118286proof.thm
