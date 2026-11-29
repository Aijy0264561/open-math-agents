import OMAStatements.S_oeis_a270309
import Mathlib

namespace OMA.A270309proof

open OMA.S_oeis_a270309

lemma sum_Icc_range (f : ℕ → ℕ) (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma pairs (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The row sum is twice the half-row sum of squares. -/
lemma row_half (n : ℕ) : rowSum n = 2 * ∑ k ∈ Finset.range n, t n (k + 1) ^ 2 := by
  unfold rowSum
  rw [sum_Icc_range, two_mul, Finset.sum_range_add, two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    unfold T; rw [if_pos (by omega)]
  · rw [← Finset.sum_range_reflect (fun k => t n (k + 1) ^ 2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    unfold T; rw [if_neg (by omega)]
    congr 2; omega

lemma sq_sum (m : ℕ) : 6 * ∑ j ∈ Finset.range m, (j + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma even_half (m : ℕ) : ∑ k ∈ Finset.range (2 * m), t (2 * m) (k + 1) ^ 2 =
    2 * ∑ j ∈ Finset.range m, (j + 1) ^ 2 := by
  rw [pairs]
  have e : ∀ j ∈ Finset.range m, t (2 * m) (2 * j + 1) ^ 2 + t (2 * m) (2 * j + 1 + 1) ^ 2 =
      (m - j) ^ 2 + (j + 1) ^ 2 := by
    intro j hj
    have h1 : t (2 * m) (2 * j + 1) = m - j := by unfold t; split_ifs <;> omega
    have h2 : t (2 * m) (2 * j + 1 + 1) = j + 1 := by unfold t; split_ifs <;> omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => (j + 1) ^ 2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1; omega

lemma odd_sum (m : ℕ) : 3 * (∑ j ∈ Finset.range m, ((2 * j + 3) ^ 2 + (2 * j + 2) ^ 2) + 1) =
    (m + 1) * (2 * m + 1) * (4 * m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

lemma odd_half (m : ℕ) : ∑ k ∈ Finset.range (2 * m + 1), t (2 * m + 1) (k + 1) ^ 2 =
    ∑ j ∈ Finset.range m, ((2 * j + 3) ^ 2 + (2 * j + 2) ^ 2) + 1 := by
  rw [Finset.sum_range_succ, pairs]
  have hlast : t (2 * m + 1) (2 * m + 1) ^ 2 = 1 := by
    have : t (2 * m + 1) (2 * m + 1) = 1 := by unfold t; split_ifs <;> omega
    rw [this]; rfl
  rw [hlast]
  congr 1
  have e : ∀ j ∈ Finset.range m, t (2 * m + 1) (2 * j + 1) ^ 2 + t (2 * m + 1) (2 * j + 1 + 1) ^ 2 =
      (2 * (m - 1 - j) + 3) ^ 2 + (2 * j + 2) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : t (2 * m + 1) (2 * j + 1) = 2 * (m - 1 - j) + 3 := by unfold t; split_ifs <;> omega
    have h2 : t (2 * m + 1) (2 * j + 1 + 1) = 2 * j + 2 := by unfold t; split_ifs <;> omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_range_reflect (fun j => (2 * j + 3) ^ 2) m

theorem a270309 : type_of% @OMA.S_oeis_a270309.main := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [row_half, even_half]
    unfold A002492
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have := sq_sum m
    nlinarith [this]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, row_half, odd_half, Nat.mul_div_cancel_left _ (by norm_num)]
    unfold A100157
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) - 1 = 4 * k + 3 by omega]
    have := odd_sum k
    nlinarith [this]

end OMA.A270309proof

theorem OMA.solution : type_of% @OMA.S_oeis_a270309.main := OMA.A270309proof.a270309
