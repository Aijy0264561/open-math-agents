import OMAStatements.S_oeis_a346071
import Mathlib

namespace OMA.A346071proof
open OMA.S_oeis_a346071

theorem thm : type_of% @OMA.S_oeis_a346071.main := by
  intro t ht
  refine ⟨⟨by omega, by omega, by omega, by ring⟩, ⟨by omega, by omega, by omega, by ring⟩,
    ⟨by omega, by omega, by omega, by ring⟩, by omega, by omega, by omega⟩

end OMA.A346071proof

theorem OMA.solution : type_of% @OMA.S_oeis_a346071.main := OMA.A346071proof.thm
