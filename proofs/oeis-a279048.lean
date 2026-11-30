import OMAStatements.S_oeis_a279048
import Mathlib

namespace OMA.A279048proof

theorem bits (c : ℕ) (hc : 0 < c) : ∀ K r, r < 2 ^ K →
    ∃ s : Finset ℕ, (∀ d ∈ s, ∃ i < K, d = c * 2 ^ i) ∧ s.sum (fun d => d) = c * r := by
  intro K
  induction K with
  | zero =>
    intro r hr
    refine ⟨∅, by simp, ?_⟩
    have : r = 0 := by simpa using hr
    simp [this]
  | succ K ih =>
    intro r hr
    by_cases h : r < 2 ^ K
    · obtain ⟨s, hs, hsum⟩ := ih r h
      refine ⟨s, fun d hd => ?_, hsum⟩
      obtain ⟨i, hi, rfl⟩ := hs d hd
      exact ⟨i, by omega, rfl⟩
    · have hp : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      obtain ⟨s, hs, hsum⟩ := ih (r - 2 ^ K) (by omega)
      have hnot : c * 2 ^ K ∉ s := by
        intro hm
        obtain ⟨i, hi, he⟩ := hs _ hm
        have h2 : 2 ^ K = 2 ^ i := Nat.eq_of_mul_eq_mul_left hc he
        have h3 : 2 ^ i < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hi
        omega
      refine ⟨insert (c * 2 ^ K) s, fun d hd => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hd with hd | hd
        · exact ⟨K, by omega, hd⟩
        · obtain ⟨i, hi, rfl⟩ := hs d hd
          exact ⟨i, by omega, rfl⟩
      · rw [Finset.sum_insert hnot, hsum, ← mul_add]
        congr 1
        omega

end OMA.A279048proof

open OMA.A279048proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  refine ⟨b, ?_⟩
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  have hN : 2 ^ b * (2 ^ a * b) = 2 ^ (b + a) * b := by rw [pow_add]; ring
  rw [hN]
  intro m hm0 hmle
  have hbpos : 0 < b := hb.pos
  rcases eq_or_lt_of_le hmle with h | h
  · exact ⟨{m}, fun d hd => by rw [Finset.mem_singleton.mp hd, h], by simp⟩
  · have hq : m / b < 2 ^ (b + a) := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
    obtain ⟨s2, hs2, hs2sum⟩ := bits b hbpos (b + a) (m / b) hq
    rcases (by omega : b = 1 ∨ 1 < b) with h1 | h1
    · subst h1
      refine ⟨s2, fun d hd => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := hs2 d hd
        simpa using pow_dvd_pow 2 hi.le
      · rw [hs2sum]; simp
    · have hr : m % b < 2 ^ (b + a) := lt_of_lt_of_le (Nat.mod_lt _ hbpos)
        (hb2.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      obtain ⟨s1, hs1, hs1sum⟩ := bits 1 one_pos (b + a) (m % b) hr
      have hdisj : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨i, -, rfl⟩ := hs1 d hd1
        obtain ⟨j, -, hj⟩ := hs2 _ hd2
        have hdv : b ∣ 2 ^ i := ⟨2 ^ j, by rw [one_mul] at hj; exact hj⟩
        have hcop : Nat.Coprime b (2 ^ i) :=
          Nat.Coprime.pow_right i ((Nat.coprime_two_left.mpr hb).symm)
        have := Nat.Coprime.eq_one_of_dvd hcop hdv
        omega
      refine ⟨s1 ∪ s2, fun d hd => ?_, ?_⟩
      · rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨i, hi, rfl⟩ := hs1 d hd
          rw [one_mul]
          exact (pow_dvd_pow 2 hi.le).mul_right b
        · obtain ⟨i, hi, rfl⟩ := hs2 d hd
          rw [mul_comm (2 ^ (b + a))]
          exact Nat.mul_dvd_mul_left b (pow_dvd_pow 2 hi.le)
      · rw [Finset.sum_union hdisj, hs1sum, hs2sum, one_mul]
        exact Nat.mod_add_div m b
