import OMAStatements.S_oeis_a079322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a079322.main := by
  intro n hn
  rcases (by omega : n ≤ 10 ∨ 11 ≤ n) with hs | hb
  · interval_cases n
    · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 310361) (by decide) (by norm_num) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by norm_num) (by decide)
  · intro hp
    have hmem : 11 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by norm_num, hb⟩
    have h1 : 11 ^ 11 ∣ Finset.prod (Finset.Icc 1 n) (fun k : ℕ => k ^ k) :=
      Finset.dvd_prod_of_mem (fun k : ℕ => k ^ k) hmem
    have h2 : 11 ∣ Finset.prod (Finset.Icc 1 n) (fun k : ℕ => k ^ k) :=
      (dvd_pow_self 11 (by norm_num)).trans h1
    have h3 : 11 ∣ Finset.prod (Finset.Icc 1 n) (fun k : ℕ => k ^ k) + 11 :=
      Nat.dvd_add h2 (dvd_refl 11)
    have hpos : 0 < Finset.prod (Finset.Icc 1 n) (fun k : ℕ => k ^ k) :=
      Finset.prod_pos (fun k hk => by
        have := (Finset.mem_Icc.mp hk).1
        positivity)
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3
    omega
