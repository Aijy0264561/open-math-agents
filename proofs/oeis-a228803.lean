import OMAStatements.S_oeis_a228803
import Mathlib

open OMA.S_oeis_a228803 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228803.main) := by
  rintro ⟨hr, hm⟩
  have hinf : (setOf IsDenominator).Infinite := by
    have := Set.infinite_range_of_injective hm.injective
    rw [hr] at this
    exact this
  have h1 : IsDenominator 1 :=
    ⟨[1], by simp, by simp, by norm_num [continuedFraction]⟩
  have hmem : (1 : ℕ) ∈ Set.range a := by
    rw [hr]
    exact h1
  obtain ⟨n, hn⟩ := hmem
  have hlt : Nat.nth IsDenominator 0 < Nat.nth IsDenominator (n + 1) :=
    Nat.nth_strictMono hinf (by omega)
  have hpos : 0 < Nat.nth IsDenominator 0 := by
    obtain ⟨L, -, -, h⟩ := Nat.nth_mem_of_infinite hinf 0
    rw [← h]
    exact Rat.den_pos _
  unfold a at hn
  omega
