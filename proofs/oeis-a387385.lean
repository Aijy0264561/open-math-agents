import OMAStatements.S_oeis_a387385
import Mathlib

namespace OMA.A387385proof
open OMA.S_oeis_a387385

theorem zero_mem (parts : List ℕ) : 0 ∈ offsets parts := by
  cases parts <;> simp [offsets, List.scanl]

theorem thm : type_of% @OMA.S_oeis_a387385.main := by
  intro hC parts _ hadm
  obtain ⟨t, ht⟩ := (hC _ hadm).nonempty
  simp only [Set.mem_setOf_eq] at ht
  have hs : t ∈ starts parts := by
    simp only [starts, Set.mem_setOf_eq]
    exact ⟨by simpa using ht 0 (zero_mem parts), ht⟩
  have hmem : entry parts ∈ starts parts := Nat.sInf_mem ⟨t, hs⟩
  refine ⟨⟨hmem, fun x hx => Nat.sInf_le hx⟩, ?_⟩
  simp only [starts, Set.mem_setOf_eq] at hmem
  exact hmem.1

end OMA.A387385proof

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := OMA.A387385proof.thm
