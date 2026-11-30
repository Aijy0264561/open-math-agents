import OMAStatements.S_oeis_a072251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  have h4 : ∀ k : ℕ, (3 : ℤ) ∣ 4 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨4 * c + 1, by rw [pow_succ]; linarith⟩
  obtain ⟨c, hc⟩ := h4 n
  have hd : (3 : ℤ) ∣ (46 - 12 * (n : ℤ)) * 4 ^ n - 1 :=
    ⟨(46 - 12 * (n : ℤ)) * c + 15 - 4 * n, by linear_combination (46 - 12 * (n : ℤ)) * hc⟩
  unfold OMA.S_oeis_a072251.a
  rw [Int.mul_ediv_cancel' hd, pow_succ, pow_mul]
  ring
