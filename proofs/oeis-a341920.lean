import OMAStatements.S_oeis_a341920
import Mathlib

namespace OMA.A341920proof
open OMA.S_oeis_a341920

theorem chooseStep (n : ℕ) :
    ((Nat.choose (3 * (n + 1)) (n + 1) : ℕ) : ℚ) =
      (Nat.choose (3 * n) n : ℚ) * ((3 * n + 1) * (3 * n + 2) * (3 * n + 3)) /
        ((n + 1) * (2 * n + 1) * (2 * n + 2)) := by
  have h1 := Nat.add_one_mul_choose_eq (3 * n) n
  have h2 := Nat.choose_mul_succ_eq (3 * n + 1) (n + 1)
  have h3 := Nat.choose_mul_succ_eq (3 * n + 2) (n + 1)
  rw [show 3 * n + 1 + 1 - (n + 1) = 2 * n + 1 by omega] at h2
  rw [show 3 * n + 2 + 1 - (n + 1) = 2 * n + 2 by omega] at h3
  rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega] at h2
  rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
  have q1 : ((3 * n + 1 : ℕ) : ℚ) * (Nat.choose (3 * n) n : ℚ) =
      (Nat.choose (3 * n + 1) (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast h1
  have q2 : (Nat.choose (3 * n + 1) (n + 1) : ℚ) * ((3 * n + 2 : ℕ) : ℚ) =
      (Nat.choose (3 * n + 2) (n + 1) : ℚ) * ((2 * n + 1 : ℕ) : ℚ) := by exact_mod_cast h2
  have q3 : (Nat.choose (3 * n + 2) (n + 1) : ℚ) * ((3 * n + 2 + 1 : ℕ) : ℚ) =
      (Nat.choose (3 * n + 2 + 1) (n + 1) : ℚ) * ((2 * n + 2 : ℕ) : ℚ) := by exact_mod_cast h3
  push_cast at q1 q2 q3
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  have hn3 : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  have e1 : (Nat.choose (3 * n + 1) (n + 1) : ℚ) = (3 * n + 1) * (Nat.choose (3 * n) n : ℚ) / (n + 1) := by
    rw [eq_div_iff hn1]; linarith
  have e2 : (Nat.choose (3 * n + 2) (n + 1) : ℚ) =
      (Nat.choose (3 * n + 1) (n + 1) : ℚ) * (3 * n + 2) / (2 * n + 1) := by
    rw [eq_div_iff hn2]; linarith
  have e3 : (Nat.choose (3 * n + 2 + 1) (n + 1) : ℚ) =
      (Nat.choose (3 * n + 2) (n + 1) : ℚ) * (3 * n + 2 + 1) / (2 * n + 2) := by
    rw [eq_div_iff hn3]; linarith
  rw [e3, e2, e1]
  field_simp
  ring

theorem thm : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h53 : 5 * (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  simp only [a]
  push_cast
  rw [chooseStep]
  have : (0 : ℚ) < n := by linarith
  field_simp
  ring

end OMA.A341920proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := OMA.A341920proof.thm
