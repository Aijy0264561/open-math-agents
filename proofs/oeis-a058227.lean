import OMAStatements.S_oeis_a058227
import Mathlib

namespace OMA.A058227proof

open OMA.S_oeis_a058227

lemma a_succ (n : ℕ) : a (n + 1) = a n + 4 * (n + 1) * (2 ^ (n + 1) - 1) := by
  unfold a; rw [Finset.sum_Icc_succ_top (by omega)]; ring

theorem a058227 : type_of% @OMA.S_oeis_a058227.main := by
  refine ⟨fun n => ?_, by simp [a], fun n hn => ?_⟩
  · induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [a_succ]
      have h : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h]
      rw [ih]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, a_succ]

end OMA.A058227proof

theorem OMA.solution : type_of% @OMA.S_oeis_a058227.main := OMA.A058227proof.a058227
