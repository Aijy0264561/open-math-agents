import OMAStatements.S_oeis_a078943
import Mathlib

open OMA.S_oeis_a078943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078943.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [a, Nat.add_sub_cancel, L, List.headD_cons]
  split_ifs with h
  · right
    omega
  · left
    rfl
