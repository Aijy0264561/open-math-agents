import OMAStatements.S_oeis_a303255
import Mathlib

namespace OMA.A303255proof
open OMA.S_oeis_a303255

theorem rep1 : IsWondrousRepresentation 2 [2] := by
  unfold IsWondrousRepresentation
  decide

theorem rep2 : IsWondrousRepresentation 2 [2, 2, 1, 2] := by
  unfold IsWondrousRepresentation
  decide

theorem disproof : ¬ (type_of% @OMA.S_oeis_a303255.main) := by
  intro h
  obtain ⟨w, -, huniq⟩ := h 2 le_rfl
  have e : ([2] : List ℕ) = [2, 2, 1, 2] := (huniq _ rep1).trans (huniq _ rep2).symm
  exact absurd e (by decide)

end OMA.A303255proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303255.main) := OMA.A303255proof.disproof
