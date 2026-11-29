import OMAStatements.S_oeis_a193659
import Mathlib

namespace OMA.A193659proof

open OMA.S_oeis_a193659

/-- The binomial transform. -/
def B (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f k

def rz (k : ℕ) : ℤ := (r k : ℤ)

lemma r_succ (k : ℕ) : rz (k + 1) = ∑ j ∈ Finset.range (k + 1), (2 * (k : ℤ) + 1 - j) * rz j := by
  unfold rz
  rw [r, Fin.sum_univ_eq_sum_range (fun i => (k + i + 1) * r (k - i)) (k + 1), Nat.cast_sum,
    ← Finset.sum_range_reflect (fun j => (2 * (k : ℤ) + 1 - j) * (r j : ℤ))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show k + 1 - 1 - i = k - i by omega, Nat.cast_sub (by omega : i ≤ k)]
  push_cast; ring

lemma r_step (k : ℕ) : rz (k + 2) = ((k : ℤ) + 3) * rz (k + 1) + 2 * ∑ j ∈ Finset.range (k + 1), rz j := by
  have h1 := r_succ (k + 1)
  have h0 := r_succ k
  rw [Finset.sum_range_succ] at h1
  have hs : ∑ j ∈ Finset.range (k + 1), (2 * ((k + 1 : ℕ) : ℤ) + 1 - j) * rz j =
      ∑ j ∈ Finset.range (k + 1), (2 * (k : ℤ) + 1 - j) * rz j + 2 * ∑ j ∈ Finset.range (k + 1), rz j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hs] at h1
  push_cast at h1
  linear_combination h1 - h0

lemma r_rec (k : ℕ) : rz (k + 3) = ((k : ℤ) + 5) * rz (k + 2) - ((k : ℤ) + 1) * rz (k + 1) := by
  have h1 := r_step (k + 1)
  have h0 := r_step k
  rw [Finset.sum_range_succ] at h1
  push_cast at h1 h0
  linear_combination h1 - h0

lemma L1 (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (k + 1) = B f (n + 1) - B f n := by
  have e1 : B f (n + 1) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (k + 1) +
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) + f 0 := by
    unfold B
    rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have e2 : B f n = ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * f (k + 1) + f 0 := by
    unfold B
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have e3 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  linarith

lemma L2 (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) * ((k : ℤ) * f k) =
      ((n : ℤ) + 1) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Nat.add_one_mul_choose_eq n k
  have h : (((n + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    exact_mod_cast this.symm
  push_cast
  linear_combination f (k + 1) * h

lemma a_eq (n : ℕ) : (a n : ℤ) = B rz n := by
  unfold a B rz
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega), show n - (n - k) = k by omega]

theorem a193659 : type_of% @OMA.S_oeis_a193659.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, a_eq]
  have key : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℤ) *
      (rz (k + 3) - (((k : ℤ) * rz (k + 2)) + 5 * rz (k + 2)) + ((k : ℤ) * rz (k + 1) + rz (k + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [r_rec]; ring
  have e3 : ∀ M, ∑ k ∈ Finset.range (M + 1), (M.choose k : ℤ) * rz (k + 3) =
      B rz (M + 3) - 3 * B rz (M + 2) + 3 * B rz (M + 1) - B rz M := by
    intro M
    have a1 := L1 (fun k => rz (k + 2)) M
    have b1 := L1 (fun k => rz (k + 1)) (M + 1)
    have b0 := L1 (fun k => rz (k + 1)) M
    have c2 := L1 rz (M + 2)
    have c1 := L1 rz (M + 1)
    have c0 := L1 rz M
    unfold B at a1 b1 b0 c2 c1 c0 ⊢
    linear_combination a1 + b1 - b0 + c2 - 2 * c1 + c0
  have e2 : ∀ M, ∑ k ∈ Finset.range (M + 1), (M.choose k : ℤ) * rz (k + 2) =
      B rz (M + 2) - 2 * B rz (M + 1) + B rz M := by
    intro M
    have b0 := L1 (fun k => rz (k + 1)) M
    have c1 := L1 rz (M + 1)
    have c0 := L1 rz M
    unfold B at b0 c1 c0 ⊢
    linear_combination b0 + c1 - c0
  have e1 := L1 rz (m + 1)
  have k2 := L2 (fun k => rz (k + 2)) m
  have k1 := L2 (fun k => rz (k + 1)) m
  have s := key
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at s
  rw [show ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℤ) * (5 * rz (k + 2)) =
      5 * ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℤ) * rz (k + 2) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring] at s
  rw [k2, k1, e3, e2, e3, e2, e1] at s
  push_cast at s ⊢
  linear_combination s

end OMA.A193659proof

theorem OMA.solution : type_of% @OMA.S_oeis_a193659.main := OMA.A193659proof.a193659
