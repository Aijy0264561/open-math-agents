import OMAStatements.S_oeis_a110668
import Mathlib

namespace OMA.A110668proof

open OMA.S_oeis_a110668 PowerSeries

lemma arr_zero (m : ℕ) : arr m 0 = 0 := by
  cases m with
  | zero => simp [arr, a0]
  | succ m => rw [arr]

lemma row_step (m : ℕ) : (mk fun n => (arr (m + 1) n : ℚ)) * (1 - X) = mk fun n => (arr m n : ℚ) := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp [arr_zero]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk,
      show arr (m + 1) (n + 1) = arr m (n + 1) + arr (m + 1) n by rw [arr]]
    push_cast; ring

lemma per_shift (q x : ℕ) : per (6 * q + x) = per x := by
  unfold per; rw [Nat.mul_add_mod]

lemma a0_shift (q x : ℕ) : a0 (6 * q + x) = 6 * q * per x + a0 x := by
  unfold a0; rw [per_shift]; push_cast; ring

lemma rec_a0 (n : ℕ) (hn : 4 ≤ n) :
    a0 n - 2 * a0 (n - 1) + 3 * a0 (n - 2) - 2 * a0 (n - 3) + a0 (n - 4) = 0 := by
  obtain ⟨q, c, h1, h2, rfl⟩ : ∃ q c, 4 ≤ c ∧ c < 10 ∧ n = 6 * q + c :=
    ⟨(n - 4) / 6, 4 + (n - 4) % 6, by omega, by omega, by omega⟩
  have key : ∀ j, j ≤ 4 → a0 (6 * q + c - j) = 6 * q * per (c - j) + a0 (c - j) :=
    fun j hj => by rw [Nat.add_sub_assoc (by omega), a0_shift]
  have hP : per c - 2 * per (c - 1) + 3 * per (c - 2) - 2 * per (c - 3) + per (c - 4) = 0 := by
    interval_cases c <;> decide
  have hA : a0 c - 2 * a0 (c - 1) + 3 * a0 (c - 2) - 2 * a0 (c - 3) + a0 (c - 4) = 0 := by
    interval_cases c <;> decide
  rw [a0_shift, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num), key 4 (by norm_num)]
  linear_combination (6 * (q : ℤ)) * hP + hA

lemma vals : a0 0 = 0 ∧ a0 1 = 1 ∧ a0 2 = 0 ∧ a0 3 = -3 := by decide

lemma gf0 : (mk fun n => (arr 0 n : ℚ)) * (1 - X + X ^ 2) ^ 2 = X * (1 - 2 * X) := by
  rw [show (mk fun n => (arr 0 n : ℚ)) * (1 - X + X ^ 2) ^ 2 =
      (mk fun n => (arr 0 n : ℚ)) - C 2 * (X ^ 1 * mk fun n => (arr 0 n : ℚ))
        + C 3 * (X ^ 2 * mk fun n => (arr 0 n : ℚ)) - C 2 * (X ^ 3 * mk fun n => (arr 0 n : ℚ))
        + X ^ 4 * mk fun n => (arr 0 n : ℚ) by simp only [map_ofNat]; ring,
    show (X * (1 - 2 * X) : PowerSeries ℚ) = X ^ 1 - C 2 * X ^ 2 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  simp only [arr]
  obtain ⟨v0, v1, v2, v3⟩ := vals
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 : ∀ j, j ≤ 4 → (j ≤ m + 4 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 3 → (m + 4 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 4 → m + 4 - j = m + (4 - j) := fun j hj => by omega
    have r := rec_a0 (m + 4) (by omega)
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      sub_zero, add_zero] at r ⊢
    have r' : ((a0 (m + 4) - 2 * a0 (m + 3) + 3 * a0 (m + 2) - 2 * a0 (m + 1) + a0 m : ℤ) : ℚ) = 0 := by
      rw [r]; simp
    push_cast at r'
    linear_combination r'

theorem a110668 : type_of% @OMA.S_oeis_a110668.main := by
  have e : G * (1 - X) ^ 3 = mk fun n => (arr 0 n : ℚ) := by
    unfold G
    rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, row_step, row_step, row_step]
  linear_combination (-(1 - X + X ^ 2) ^ 2) * e - gf0

end OMA.A110668proof

theorem OMA.solution : type_of% @OMA.S_oeis_a110668.main := OMA.A110668proof.a110668
