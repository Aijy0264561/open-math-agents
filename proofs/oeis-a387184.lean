import OMAStatements.S_oeis_a387184
import Mathlib

namespace OMA.A387184proof

open OMA.S_oeis_a387184

theorem part1 (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : InSeq (n ^ 2 * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < n ^ 2 * (k + 1) := by positivity
  obtain ⟨M, hM⟩ : ∃ M, n ^ 2 * (k + 1) = M + 1 := ⟨n ^ 2 * (k + 1) - 1, by omega⟩
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hMk : k + 1 < M := by nlinarith
  rw [hM]
  refine ⟨k, k + 1, M, by omega, by omega, hMk, by omega, ⟨k.factorial * M.factorial * (k + 1) * n, ?_⟩⟩
  simp only [Nat.factorial_succ]
  rw [← hM]
  ring

theorem part2 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : InSeq (p ^ 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨M, hM⟩ : ∃ M, p ^ 2 = M + 1 := ⟨p ^ 2 - 1, by have : 0 < p ^ 2 := (by positivity); omega⟩
  have hM4 : 4 < M := by nlinarith
  rw [hM]
  refine ⟨3, 4, M, by norm_num, by norm_num, hM4, by omega, ⟨12 * M.factorial * p, ?_⟩⟩
  have h3 : (3 : ℕ).factorial = 6 := rfl
  have h4 : (4 : ℕ).factorial = 24 := rfl
  rw [h3, h4, Nat.factorial_succ M, ← hM]
  ring

end OMA.A387184proof

open OMA.A387184proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main := by
  refine ⟨part1, part2, ⟨1 / 8, by norm_num, ?_⟩⟩
  rw [Filter.eventually_atTop]
  refine ⟨16, fun n hn => ?_⟩
  set q := n / 4 with hq
  have hsub : (Finset.Icc 2 q).image (fun j => 4 * j) ⊆
      (Finset.Icc 1 n).filter (fun d : ℕ => ¬ Squarefree d ∧ d ≠ 4 ∧ OMA.S_oeis_a387184.InSeq d) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · intro h
      have := h 2 ⟨j, by ring⟩
      norm_num at this
    · have := part1 2 j le_rfl hj.1
      simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using this
  have hcard : ((Finset.Icc 2 q).image (fun j => 4 * j)).card = q - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Icc]
    omega
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  have hnat : n ≤ 8 * (q - 1) := by omega
  have hreal : (n : ℝ) ≤ 8 * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hle' := (Nat.cast_le (α := ℝ)).mpr hle
  linarith
