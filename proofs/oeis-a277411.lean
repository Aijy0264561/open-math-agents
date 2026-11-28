import OMAStatements.S_oeis_a277411
import Mathlib

namespace OMA.A277411proof

open OMA.S_oeis_a277411 PowerSeries

lemma base_succ (m : ℕ) : base (m + 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [base, ih]; simp

lemma base_eq (m : ℕ) : base m = if m = 0 then 0 else 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [base_succ]; simp

lemma pt_eq (r i : ℕ) : productTerm r i = if 2 ≤ i ∧ i < r then r.choose i else 0 := by
  unfold productTerm
  rw [base_eq, base_eq]
  split_ifs <;> omega

lemma S_eq (r : ℕ) (hr : 2 ≤ r) : ∑ i ∈ Finset.range (r + 1), productTerm r i + (r + 2) = 2 ^ r := by
  simp only [pt_eq]
  rw [← Finset.sum_filter, ← Nat.sum_range_choose r,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun i => 2 ≤ i ∧ i < r)]
  congr 1
  have hset : (Finset.range (r + 1)).filter (fun i => ¬ (2 ≤ i ∧ i < r)) = {0, 1, r} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  ring

lemma closed (n : ℕ) (hn : 1 ≤ n) :
    2 * (a n : ℤ) = 8 * (2 ^ n - 1) - n * (n + 7) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hS := S_eq (n + 2) (by omega)
    have hl : a (n + 1) = a n + ∑ i ∈ Finset.range (n + 2 + 1), productTerm (n + 2) i := rfl
    have hS' : ((∑ i ∈ Finset.range (n + 2 + 1), productTerm (n + 2) i : ℕ) : ℤ) =
        2 ^ (n + 2) - (n + 4) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hS; push_cast at this ⊢; linarith
    rw [hl]; push_cast at hS' ⊢; rw [hS']
    rw [pow_succ, pow_succ] at *
    linear_combination ih

lemma closedQ (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2 := by
  have := closed n hn
  have h : ((2 * (a n : ℤ) : ℤ) : ℚ) = ((8 * (2 ^ n - 1) - n * (n + 7) : ℤ) : ℚ) := by rw [this]
  push_cast at h; linarith

lemma recQ (n : ℕ) (hn : 4 < n) : (a n : ℚ) =
    5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
  rw [closedQ _ (by omega), closedQ (m + 4) (by omega), closedQ (m + 3) (by omega),
    closedQ (m + 2) (by omega), closedQ (m + 1) (by omega)]
  push_cast
  ring

lemma vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 3 ∧ a 3 = 13 ∧ a 4 = 38 := by decide

lemma denom_mul (φ : PowerSeries ℚ) : φ * ((1 - X) ^ 3 * (1 - 2 * X)) =
    φ - C 5 * (X ^ 1 * φ) + C 9 * (X ^ 2 * φ) - C 7 * (X ^ 3 * φ) + C 2 * (X ^ 4 * φ) := by
  simp only [map_ofNat]; ring

lemma numer_eq : (X ^ 2 * (3 - 2 * X) : PowerSeries ℚ) = C 3 * X ^ 2 - C 2 * X ^ 3 := by
  simp only [map_ofNat]; ring

lemma gf_a : gf * ((1 - X) ^ 3 * (1 - 2 * X)) = X ^ 2 * (3 - 2 * X) := by
  unfold gf
  rw [denom_mul, numer_eq]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  obtain ⟨v0, v1, v2, v3, v4⟩ := vals
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 : ∀ j, j ≤ 5 → (j ≤ m + 5 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 4 → (m + 5 = j ↔ False) := fun j hj => by simp; omega
    have r := recQ (m + 5) (by omega)
    simp (disch := omega) only [h1, h2, if_true, if_false, mul_zero, sub_zero] at r ⊢
    linear_combination r

theorem a277411 : type_of% @OMA.S_oeis_a277411.main := ⟨gf_a, recQ, closedQ⟩

end OMA.A277411proof

theorem OMA.solution : type_of% @OMA.S_oeis_a277411.main := OMA.A277411proof.a277411
