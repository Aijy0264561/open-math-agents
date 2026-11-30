import OMAStatements.S_oeis_a010846
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a010846.main) := by
  intro h
  have h1 := h 1 one_pos
  unfold OMA.S_oeis_a010846.a at h1
  have e1 : {k : ℕ | k ≤ 1 ∧ Nat.primeFactors k ⊆ Nat.primeFactors 1} = {0, 1} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hk, -⟩
      omega
    · rintro (rfl | rfl) <;> simp
  have e2 : {k : ℕ | k ≤ 1 ∧ k ∣ 1 ^ ((Nat.divisors k).card - 1)} = {1} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, one_pow, Nat.dvd_one]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · rintro rfl
      simp
  have c1 : Nat.card {k : ℕ // k ≤ 1 ∧ Nat.primeFactors k ⊆ Nat.primeFactors 1} = 2 := by
    change Nat.card ↥{k : ℕ | k ≤ 1 ∧ Nat.primeFactors k ⊆ Nat.primeFactors 1} = 2
    rw [e1, Nat.card_coe_set_eq, Set.ncard_pair (by norm_num)]
  have c2 : Nat.card {k : ℕ // k ≤ 1 ∧ k ∣ 1 ^ ((Nat.divisors k).card - 1)} = 1 := by
    change Nat.card ↥{k : ℕ | k ≤ 1 ∧ k ∣ 1 ^ ((Nat.divisors k).card - 1)} = 1
    rw [e2, Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [c1, c2] at h1
  omega
