import OMAStatements.S_oeis_a000698
import Mathlib

namespace OMA.A000698proof

open OMA.S_oeis_a000698 PowerSeries

def d (k : ℕ) : ℚ := (Nat.doubleFactorial (2 * k - 1) : ℚ)

lemma d_succ (m : ℕ) : d (m + 1) = (2 * (m : ℚ) + 1) * d m := by
  unfold d
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast; ring

lemma sum_Icc_range (f : ℕ → ℚ) (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem a000698 : type_of% @OMA.S_oeis_a000698.main := by
  intro a ⟨h0, hrec⟩
  have a1 : a 1 = 1 := by rw [hrec 1 (by norm_num)]; simp
  refine ⟨a1, fun n hn => ?_⟩
  -- the series
  set D : ℚ⟦X⟧ := mk d with hDdef
  set A : ℚ⟦X⟧ := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hAdef
  have hc : constantCoeff D ≠ 0 := by simp [hDdef, d]
  set E := D⁻¹
  have hDE : D * E = 1 := PowerSeries.mul_inv_cancel D hc
  -- D satisfies D = 1 + X D + 2 X^2 D'
  have hD : D = 1 + X * D + 2 * X ^ 2 * d⁄dX ℚ D := by
    ext n
    rw [show (1 + X * D + 2 * X ^ 2 * d⁄dX ℚ D : ℚ⟦X⟧) = 1 + X * D + C 2 * (X ^ 2 * d⁄dX ℚ D) by
      simp only [map_ofNat]; ring]
    simp only [map_add, coeff_C_mul, coeff_one, coeff_X_pow_mul', hDdef, coeff_mk]
    rcases n with _ | n
    · simp [d]
    · rw [coeff_succ_X_mul, coeff_mk, d_succ, if_neg (Nat.succ_ne_zero _)]
      rcases n with _ | n
      · norm_num
      · rw [if_pos (show 2 ≤ n + 1 + 1 by omega), show n + 1 + 1 - 2 = n by omega, coeff_derivative,
          coeff_mk, d_succ]
        push_cast; ring
  -- D * A = D - 1
  have hDA : D * A = D - 1 := by
    ext n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub]
    simp only [hDdef, hAdef, coeff_mk, coeff_one]
    rcases n with _ | n
    · simp [d]
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, if_pos rfl, mul_zero, add_zero, if_neg (Nat.succ_ne_zero _)]
      have hr := hrec (n + 1) (by omega)
      have hsplit : ∑ k ∈ Finset.range (n + 1), d k * (if n + 1 - k = 0 then (0 : ℚ) else (a (n + 1 - k) : ℚ)) =
          (a (n + 1) : ℚ) + ∑ k ∈ Finset.Ico 1 (n + 1), d k * (a (n + 1 - k) : ℚ) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        congr 1
        · simp [d, Nat.doubleFactorial]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [if_neg (by omega)]
      rw [hsplit, hr]
      push_cast
      simp only [d]
      ring
  have hA : A = 1 - E := by
    have : (D * A) * E = (D - 1) * E := by rw [hDA]
    rw [mul_comm D A, mul_assoc, hDE, mul_one, sub_mul, hDE, one_mul] at this
    exact this
  -- derivative relations
  have hder : d⁄dX ℚ D * E + D * d⁄dX ℚ E = 0 := by
    have := congrArg (d⁄dX ℚ) hDE
    rw [Derivation.leibniz, derivative_one] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have h1 : d⁄dX ℚ E + d⁄dX ℚ D * E ^ 2 = 0 := by
    linear_combination E * hder - d⁄dX ℚ E * hDE
  have hAd : d⁄dX ℚ A = - d⁄dX ℚ E := by
    rw [hA, map_sub, derivative_one, zero_sub]
  -- the quadratic differential equation for A
  have key : A = X + 2 * X ^ 2 * d⁄dX ℚ A - X * A + A ^ 2 := by
    rw [hAd, hA]
    linear_combination (2 * X ^ 2) * h1 + E ^ 2 * hD + (X * E - E) * hDE
  -- coefficient n + 1
  have hc1 := congrArg (coeff (n + 1)) key
  rw [show (X + 2 * X ^ 2 * d⁄dX ℚ A - X * A + A ^ 2 : ℚ⟦X⟧) =
      X + C 2 * (X ^ 2 * d⁄dX ℚ A) - X * A + A * A by simp only [map_ofNat]; ring] at hc1
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, coeff_X] at hc1
  rw [if_neg (by omega), if_pos (by omega), show n + 1 - 2 = n - 1 by omega, coeff_derivative,
    show n - 1 + 1 = n by omega, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc1
  simp only [hAdef, coeff_mk] at hc1
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hc1
  simp only [Nat.sub_self, if_pos rfl, mul_zero, zero_mul, add_zero, if_neg (show n + 1 ≠ 0 by omega),
    if_neg (show n ≠ 0 by omega), Nat.cast_sub (show 1 ≤ n by omega)] at hc1
  have hs : ∑ k ∈ Finset.range n, (if k + 1 = 0 then (0 : ℚ) else (a (k + 1) : ℚ)) *
      (if n + 1 - (k + 1) = 0 then 0 else (a (n + 1 - (k + 1)) : ℚ)) =
      ∑ k ∈ Finset.Icc 1 n, (a k : ℚ) * (a (n + 1 - k) : ℚ) := by
    rw [sum_Icc_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hs] at hc1
  have goalQ : (a (n + 1) : ℚ) = (2 * (n : ℚ) - 1) * a n + ∑ k ∈ Finset.Icc 1 n, (a k : ℚ) * a (n + 1 - k) := by
    push_cast at hc1
    linear_combination hc1
  exact_mod_cast goalQ

end OMA.A000698proof

theorem OMA.solution : type_of% @OMA.S_oeis_a000698.main := OMA.A000698proof.a000698
