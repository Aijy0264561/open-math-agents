import OMAStatements.S_oeis_a048669
import Mathlib

open OMA.S_oeis_a048669 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a048669.main) := by
  intro h
  have hub : ¬ BddAbove {m : ℕ | CoprimeBlock 1 m} := by
    rintro ⟨B, hB⟩
    have hmem : B + 1 ∈ {m : ℕ | CoprimeBlock 1 m} := fun i =>
      ⟨i, le_refl _, by push_cast; omega, by simp⟩
    have := hB hmem
    omega
  have hg : g 1 = 0 := by
    unfold g
    exact Nat.sSup_of_not_bddAbove hub
  obtain ⟨hc, -⟩ := h.1 1 one_pos
  rw [hg] at hc
  obtain ⟨k, h1, h2, -⟩ := hc 0
  push_cast at h2
  omega
