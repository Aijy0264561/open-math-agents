import OMAStatements.S_oeis_a308816
import Mathlib

namespace OMA.A308816proof

open Polynomial

theorem no_root (q : ℕ) (hq : q.Prime) (x : ℤ) : x ^ 2 ≠ 2 * (q : ℤ) ^ 2 := by
  intro h
  have hn : x.natAbs ^ 2 = 2 * q ^ 2 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  generalize x.natAbs = a at hn
  have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ⟨q ^ 2, hn⟩
  obtain ⟨b, hb⟩ := h2a
  rw [hb] at hn
  have hq2 : q ^ 2 = 2 * b ^ 2 := by nlinarith
  have h2q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 2, hq2⟩
  have hq2' : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
  subst hq2'
  have hb : b ^ 2 = 2 := by omega
  have hb1 : b ≤ 1 := by nlinarith
  interval_cases b <;> omega

theorem not3 (q : ℕ) (hq : q.Prime) : ¬ (3 : ℤ) ∣ 1 - 2 * (q : ℤ) ^ 2 := by
  by_cases h3 : q = 3
  · subst h3
    decide
  · have hr : q % 3 = 1 ∨ q % 3 = 2 := by
      have : ¬ 3 ∣ q := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
      omega
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + q % 3 := ⟨q / 3, (Nat.div_add_mod q 3).symm⟩
    rcases hr with hr | hr
    · rw [hr] at hk
      subst hk
      push_cast
      intro h
      have e : (1 : ℤ) - 2 * (3 * (k : ℤ) + 1) ^ 2 = 3 * (-(6 * (k : ℤ) ^ 2) - 4 * k) - 1 := by ring
      rw [e] at h
      omega
    · rw [hr] at hk
      subst hk
      push_cast
      intro h
      have e : (1 : ℤ) - 2 * (3 * (k : ℤ) + 2) ^ 2 = 3 * (-(6 * (k : ℤ) ^ 2) - 8 * k - 2) - 1 := by ring
      rw [e] at h
      omega

end OMA.A308816proof

open Polynomial OMA.A308816proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a308816.main := by
  intro hH q hq
  set g : Polynomial ℤ := X ^ 2 - C (2 * (q : ℤ) ^ 2) with hg
  have hgm : g.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hgd : g.natDegree = 2 := natDegree_X_pow_sub_C
  have hgirr : Irreducible g := by
    rw [hgm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [mem_roots hgm.ne_zero, IsRoot, hg] at hx
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
    exact no_root q hq x (by linarith)
  set fs : Finset (Polynomial ℤ) := {X, g} with hfs
  have hcond : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨by rw [degree_X], irreducible_X, by rw [leadingCoeff_X]; norm_num⟩
    · refine ⟨?_, hgirr, by rw [hgm.leadingCoeff]; norm_num⟩
      rw [degree_eq_natDegree hgm.ne_zero, hgd]
      exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2)
  have hloc : ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (ℓ : ℤ) ∣ f.eval (n : ℤ) := by
    intro ℓ hℓ
    have hℓ1 : ¬ (ℓ : ℤ) ∣ 1 := by
      intro h
      have : ℓ ∣ 1 := by exact_mod_cast h
      exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
    by_cases h1 : (ℓ : ℤ) ∣ 1 - 2 * (q : ℤ) ^ 2
    · have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        push_cast at h1
        omega
      have hℓ3 : ℓ ≠ 3 := by
        rintro rfl
        exact not3 q hq (by exact_mod_cast h1)
      refine ⟨2, fun f hf => ?_⟩
      rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · simp only [eval_X]
        intro h
        have : ℓ ∣ 2 := by exact_mod_cast h
        exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
      · rw [hg]
        simp only [eval_sub, eval_pow, eval_X, eval_C]
        intro h
        have h3 : (ℓ : ℤ) ∣ 3 := by
          have := dvd_sub h h1
          have e : ((2 : ℕ) : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2 - (1 - 2 * (q : ℤ) ^ 2) = 3 := by push_cast; ring
          rwa [e] at this
        have : ℓ ∣ 3 := by exact_mod_cast h3
        exact hℓ3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp this)
    · refine ⟨1, fun f hf => ?_⟩
      rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · simpa using hℓ1
      · rw [hg]
        simpa using h1
  have hinf := hH fs hcond hloc
  have hset : Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime} :=
    Set.infinite_coe_iff.mp hinf
  have hset2 := hset.sdiff (Set.finite_Iic (2 * q))
  refine hset2.mono (fun n hn => ?_)
  obtain ⟨hn1, hn2⟩ := hn
  simp only [Set.mem_Iic, not_le] at hn2
  have hX := hn1 X (by rw [hfs]; simp)
  have hG := hn1 g (by rw [hfs]; simp)
  simp only [eval_X, Int.natAbs_natCast] at hX
  rw [hg] at hG
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hG
  have hlt : 2 * q ^ 2 < n ^ 2 := by nlinarith
  have e : ((n : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2) = ((n ^ 2 - 2 * q ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    ring
  rw [e, Int.natAbs_natCast] at hG
  exact ⟨hX, hlt, hG⟩
