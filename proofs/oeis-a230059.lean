import OMAStatements.S_oeis_a230059
import Mathlib

namespace OMA.A230059proof
open OMA.S_oeis_a230059 PowerSeries

theorem sq6 (x : ℤ) : ∃ t : ℤ, x^2 = 12 * t + (x % 6) * (x % 6) := by
  refine ⟨3 * (x/6)^2 + (x/6) * (x % 6), ?_⟩
  have hx : x = 6 * (x/6) + x % 6 := by omega
  conv_lhs => rw [hx]
  ring

theorem e (x c : ℤ) : (x + c - 1)^2 - 1 = x^2 + 2*(c-1)*x + ((c-1)*(c-1) - 1) := by ring

theorem rec6 (j : ℕ) :
    a (j+8) - a (j+7) - a (j+6) + a (j+4) + a (j+3) - a (j+2) = 0 := by
  simp only [a, if_neg (show ¬ (j+8 ≤ 1) by omega), if_neg (show ¬ (j+7 ≤ 1) by omega),
    if_neg (show ¬ (j+6 ≤ 1) by omega), if_neg (show ¬ (j+4 ≤ 1) by omega),
    if_neg (show ¬ (j+3 ≤ 1) by omega), if_neg (show ¬ (j+2 ≤ 1) by omega)]
  push_cast
  obtain ⟨t, ht⟩ := sq6 (j : ℤ)
  rw [e _ 8, e _ 7, e _ 6, e _ 4, e _ 3, e _ 2, ht]
  have hx : (j:ℤ) = 6 * ((j:ℤ)/6) + (j:ℤ) % 6 := by omega
  have h0 := Int.emod_nonneg (j : ℤ) (by norm_num : (6:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (j : ℤ) (by norm_num : (0:ℤ) < 6)
  generalize (j : ℤ) % 6 = r at *
  interval_cases r <;> omega

theorem rec2 (j : ℕ) :
    2 * a (j+5) = -2 * a (j+2) - 4 * a (j+3) - 4 * a (j+4) +
      ((j+5 : ℕ) : ℤ)^2 - 5 * ((j+5 : ℕ) : ℤ) + 2 := by
  simp only [a, if_neg (show ¬ (j+5 ≤ 1) by omega), if_neg (show ¬ (j+4 ≤ 1) by omega),
    if_neg (show ¬ (j+3 ≤ 1) by omega), if_neg (show ¬ (j+2 ≤ 1) by omega)]
  push_cast
  obtain ⟨t, ht⟩ := sq6 (j : ℤ)
  rw [e _ 5, e _ 4, e _ 3, e _ 2, show ((j:ℤ) + 5)^2 = (j:ℤ)^2 + 10 * j + 25 by ring, ht]
  have hx : (j:ℤ) = 6 * ((j:ℤ)/6) + (j:ℤ) % 6 := by omega
  have h0 := Int.emod_nonneg (j : ℤ) (by norm_num : (6:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (j : ℤ) (by norm_num : (0:ℤ) < 6)
  generalize (j : ℤ) % 6 = r at *
  interval_cases r <;> omega

theorem Q_eq : ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℤ) =
    1 - X^1 - X^2 + X^4 + X^5 - X^6 := by ring

theorem R_eq : (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) = X^5 + X^6 - X^7 := by ring

theorem gf : PowerSeries.mk a * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
    (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) := by
  rw [Q_eq, R_eq]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow]
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp [a]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    have := rec6 j
    simp only [show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega, show 4 ≤ j + 8 by omega,
      show 5 ≤ j + 8 by omega, show 6 ≤ j + 8 by omega, if_true,
      show j + 8 ≠ 5 by omega, show j + 8 ≠ 6 by omega, show j + 8 ≠ 7 by omega, if_false,
      show j + 8 - 1 = j + 7 by omega, show j + 8 - 2 = j + 6 by omega,
      show j + 8 - 4 = j + 4 by omega, show j + 8 - 5 = j + 3 by omega,
      show j + 8 - 6 = j + 2 by omega]
    linarith

theorem thm : type_of% @OMA.S_oeis_a230059.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  rw [show j + 5 - 3 = j + 2 by omega, show j + 5 - 2 = j + 3 by omega,
    show j + 5 - 1 = j + 4 by omega]
  have := rec2 j
  linarith

end OMA.A230059proof

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := OMA.A230059proof.thm
