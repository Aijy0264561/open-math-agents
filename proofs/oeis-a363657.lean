import OMAStatements.S_oeis_a363657
import Mathlib

namespace OMA.A363657proof
open OMA.S_oeis_a363657

theorem thm : type_of% @OMA.S_oeis_a363657.main := by
  intro h
  obtain ⟨k, hk0, hk1, -⟩ := h 1 ⟨one_pos, fun k h0 h1 => absurd h1 (by omega)⟩
  omega

end OMA.A363657proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363657.main := OMA.A363657proof.thm
