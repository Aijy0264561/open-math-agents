import OMAStatements.S_oeis_a348840
import Mathlib

namespace OMA.A348840proof

open OMA.S_oeis_a348840

lemma up (h k y : ℕ) :
    walks h (k + 1) (y + 1) = walks h k y + walks h k (y + 1) + walks h k (y + 2) := by
  cases h <;> rw [walks]

lemma axis (h k : ℕ) : walks (h + 1) k 0 = walks h k 0 + walks h k 1 := by
  cases k <;> rw [walks]

lemma start (k : ℕ) : walks 0 (k + 1) 0 = 0 := by rw [walks]

lemma z0 (h y : ℕ) : walks h 0 (y + 2) = 0 := by
  cases h
  · rw [walks]; simp
  · rw [walks]

lemma w00 : walks 0 0 0 = 0 := by rw [walks]; simp
lemma w01 : walks 0 0 1 = 1 := by rw [walks]; simp

lemma a01 (h : ℕ) : walks (h + 1) 0 1 = 0 := by rw [walks]

lemma a00 (h : ℕ) : walks (h + 1) 0 0 = 1 := by
  induction h with
  | zero => rw [axis, w00, w01]
  | succ h ih => rw [axis, ih, a01]


-- k = 1
lemma w11 (h : ℕ) : walks h 1 1 = 1 := by
  rw [up]; cases h
  · rw [w00, w01, z0]
  · rw [a00, a01, z0]

lemma w12 (h : ℕ) : walks h 1 2 = if h = 0 then 1 else 0 := by
  rw [up]; cases h
  · rw [w01, z0, z0]; rfl
  · rw [a01, z0, z0]; rfl

lemma w13 (h y : ℕ) : walks h 1 (y + 3) = 0 := by
  rw [up, z0, z0, z0]

lemma w10 (h : ℕ) : walks h 1 0 = h := by
  induction h with
  | zero => exact start 0
  | succ h ih => rw [axis, ih, w11]

-- k = 2
lemma w21 (h : ℕ) : walks (h + 1) 2 1 = h + 2 := by
  rw [up, w10, w11, w12]; simp

lemma w22 (h : ℕ) : walks (h + 1) 2 2 = 1 := by
  rw [up, w11, w12, w13]; simp

lemma w20 (h : ℕ) : 2 * walks (h + 1) 2 0 = (h + 1) * ((h + 1) + 1) + 2 := by
  induction h with
  | zero =>
    rw [axis, start]
    rw [up, w10, w11, w12]; simp
  | succ h ih =>
    rw [axis, w21]
    nlinarith [ih]

-- k = 3
lemma w31 (h : ℕ) : 2 * walks (h + 1) 3 1 = (h + 1) * ((h + 1) + 1) + 2 * h + 8 := by
  rw [up, w21, w22]
  have := w20 h
  omega

lemma w30 (h : ℕ) : (walks (h + 1) 3 0 : ℚ) =
    -11 + 19 * ((h : ℚ) + 5) / 3 - 3 * ((h : ℚ) + 5) ^ 2 / 2 + ((h : ℚ) + 5) ^ 3 / 6 := by
  induction h with
  | zero =>
    rw [axis, start, up]
    have h1 : walks 0 2 0 = 0 := start 1
    have h2 : walks 0 2 1 = 2 := by rw [up, w10, w11, w12]; rfl
    have h3 : walks 0 2 2 = 2 := by rw [up, w11, w12, w13]; rfl
    rw [h1, h2, h3]; norm_num
  | succ h ih =>
    rw [axis]
    have := w31 h
    have e : ((walks (h + 1) 3 1 : ℕ) : ℚ) = ((h : ℚ) + 1) * ((h : ℚ) + 2) / 2 + h + 4 := by
      have : ((2 * walks (h + 1) 3 1 : ℕ) : ℚ) = (((h + 1) * ((h + 1) + 1) + 2 * h + 8 : ℕ) : ℚ) := by
        rw [this]
      push_cast at this; linarith
    push_cast
    rw [ih, e]; ring

theorem a348840 : type_of% @OMA.S_oeis_a348840.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · unfold T
    rw [if_pos (by omega), show n - 1 - (n - 2) = 1 by omega, w10]
  · unfold T
    rw [if_pos (by omega), show n - 1 - (n - 3) = 2 by omega]
    obtain ⟨h, rfl⟩ : ∃ h, n = h + 4 := ⟨n - 4, by omega⟩
    rw [show h + 4 - 3 = h + 1 by omega]
    have := w20 h
    omega
  · unfold T
    rw [if_pos (by omega), show n - 1 - (n - 4) = 3 by omega]
    obtain ⟨h, rfl⟩ : ∃ h, n = h + 5 := ⟨n - 5, by omega⟩
    rw [show h + 5 - 4 = h + 1 by omega, w30]
    push_cast; ring

end OMA.A348840proof

theorem OMA.solution : type_of% @OMA.S_oeis_a348840.main := OMA.A348840proof.a348840
