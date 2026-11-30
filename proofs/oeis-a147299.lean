import OMAStatements.S_oeis_a147299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a147299.main := by
  intro n hn
  constructor
  · obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup (Finset.Ioo 0 n)
      ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩ (OMA.S_oeis_a147299.radAt n)
    exact ⟨m, Set.mem_Ioo.mpr (Finset.mem_Ioo.mp hm), heq.symm⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact Finset.le_sup (f := OMA.S_oeis_a147299.radAt n) (Finset.mem_Ioo.mpr (Set.mem_Ioo.mp hm))
