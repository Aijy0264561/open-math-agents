import OMAStatements.S_oeis_a072134
import Mathlib

namespace OMA.A072134proof

open OMA.S_oeis_a072134 PowerSeries

lemma v_eq (k : ℕ) : v k = 2 * 3 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [v, ih]; ring

lemma a_even (m : ℕ) (hm : 2 ≤ m) : a (2 * m) = 2 * 3 ^ m - 1 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * m / 2 - 1 = (m - 1) by omega, v_eq, show m - 1 + 1 = m by omega]
  ring

lemma a_odd (m : ℕ) (hm : 1 ≤ m) : a (2 * m + 1) = 2 * 3 ^ m + 1 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * m + 1) / 2 - 1 = (m - 1) by omega, v_eq, show m - 1 + 1 = m by omega]
  ring

lemma rec_a (n : ℕ) (hn : 5 < n) : a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) - 1 = 2 * (p + 2) + 1 by omega, show 2 * (p + 3) - 2 = 2 * (p + 2) by omega,
      show 2 * (p + 3) - 3 = 2 * (p + 1) + 1 by omega, a_even _ (by omega), a_odd _ (by omega),
      a_even _ (by omega), a_odd _ (by omega)]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) + 1 - 1 = 2 * (p + 3) by omega,
      show 2 * (p + 3) + 1 - 2 = 2 * (p + 2) + 1 by omega,
      show 2 * (p + 3) + 1 - 3 = 2 * (p + 2) by omega, a_odd _ (by omega), a_even _ (by omega),
      a_odd _ (by omega), a_even _ (by omega)]
    ring

lemma real_a (n : ℕ) (hn : 2 < n) : (a n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
    (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3) := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [a_even m (by omega), pow_mul]
    norm_num
    rw [show ((2 : ℝ) * m - 1) / 2 = (m : ℝ) - 1 / 2 by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    field_simp
    ring
  · rw [a_odd m (by omega), pow_succ, pow_mul]
    norm_num
    ring

lemma vals : a 0 = 3 ∧ a 1 = 5 ∧ a 2 = 6 ∧ a 3 = 7 ∧ a 4 = 17 ∧ a 5 = 19 := by decide

lemma denom_mul (φ : PowerSeries ℤ) : (1 + X) * (1 - 3 * X ^ 2) * φ =
    φ + X ^ 1 * φ - C 3 * (X ^ 2 * φ) - C 3 * (X ^ 3 * φ) := by
  simp only [map_ofNat]; ring

lemma numer_eq : (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) =
    C 3 + C 8 * X ^ 1 + C 2 * X ^ 2 - C 11 * X ^ 3 - C 9 * X ^ 4 - C 3 * X ^ 5 := by
  simp only [map_ofNat]; ring

lemma gf_a : (1+X)*(1-3*X^2)*mk a = (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) := by
  rw [denom_mul, numer_eq]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk, coeff_C]
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := vals
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h1 : ∀ j, j ≤ 6 → (j ≤ m + 6 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 5 → (m + 6 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 6 → m + 6 - j = m + (6 - j) := fun j hj => by omega
    have r := rec_a (m + 6) (by omega)
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      sub_zero, add_zero] at r ⊢
    linear_combination r

theorem a072134 : type_of% @OMA.S_oeis_a072134.main := ⟨gf_a, real_a, rec_a⟩

end OMA.A072134proof

theorem OMA.solution : type_of% @OMA.S_oeis_a072134.main := OMA.A072134proof.a072134
