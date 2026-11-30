import OMAStatements.S_oeis_a004062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a004062.main := by
  intro k hk
  have h5 : 5 ∣ 6 ^ k - 1 := by
    have := Nat.sub_dvd_pow_sub_pow 6 1 k
    simpa using this
  have hR : 6 ^ k - 1 = 5 * OMA.S_oeis_a004062.repunit6 k := by
    unfold OMA.S_oeis_a004062.repunit6
    exact (Nat.mul_div_cancel' h5).symm
  constructor
  · intro hp
    exact ⟨5, _, by norm_num, hp, hR⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    rw [hR] at hpq
    have hd : (5 : ℕ) ∣ p * q := Dvd.intro _ hpq
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h | h
    · have hp5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
      subst hp5
      have := Nat.eq_of_mul_eq_mul_left (by norm_num) hpq
      rw [this]
      exact hq
    · have hq5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
      subst hq5
      have : 5 * OMA.S_oeis_a004062.repunit6 k = 5 * p := by rw [hpq]; ring
      have := Nat.eq_of_mul_eq_mul_left (by norm_num) this
      rw [this]
      exact hp
