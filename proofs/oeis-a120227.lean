import OMAStatements.S_oeis_a120227
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a120227.main := by
  intro hD
  set fs : Finset (Polynomial ℤ) := {X + C 5, C 5 * X + C 1} with hfs_def
  have hd1 : (X + C (5 : ℤ)).degree = 1 := degree_X_add_C 5
  have hd2 : (C (5 : ℤ) * X + C 1).degree = 1 := degree_linear (by norm_num)
  have hfs : ∀ f ∈ fs, f.degree = 1 ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [hfs_def, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨hd1, irreducible_of_degree_eq_one_of_isRelPrime_coeff hd1 ?_, ?_⟩
      · simp [coeff_X]
        exact isRelPrime_one_right
      · rw [leadingCoeff_X_add_C]
        norm_num
    · refine ⟨hd2, irreducible_of_degree_eq_one_of_isRelPrime_coeff hd2 ?_, ?_⟩
      · simp [coeff_X]
        exact isRelPrime_one_left
      · rw [leadingCoeff_linear (by norm_num)]
        norm_num
  have hloc : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ) := by
    intro p hp
    by_cases h5 : p = 5
    · subst h5
      refine ⟨1, fun f hf => ?_⟩
      rw [hfs_def, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp <;> decide
    · refine ⟨0, fun f hf => ?_⟩
      rw [hfs_def, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · simp only [eval_add, eval_X, eval_C, Nat.cast_zero, zero_add]
        intro h
        have h' : p ∣ 5 := by exact_mod_cast h
        exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h')
      · simp only [eval_add, eval_mul, eval_X, eval_C, Nat.cast_zero, mul_zero, zero_add]
        intro h
        have h' : p ∣ 1 := by exact_mod_cast h
        exact hp.one_lt.ne' (Nat.dvd_one.mp h')
  have hinf := hD fs hfs hloc
  have hset : Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime} :=
    Set.infinite_coe_iff.mp hinf
  refine hset.mono (fun n hn => ?_)
  have h1 := hn (X + C 5) (by rw [hfs_def]; simp)
  have h2 := hn (C 5 * X + C 1) (by rw [hfs_def]; simp)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h1 h2
  have e1 : ((n : ℤ) + 5).natAbs = 5 + n := by omega
  have e2 : ((5 : ℤ) * n + 1).natAbs = 5 * n + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩
