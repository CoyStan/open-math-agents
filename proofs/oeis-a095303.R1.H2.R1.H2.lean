import OMAReductions.R_oeis_a095303_R1_H2_R1

/-!
Modulo `8`: a square is `0`, `1` or `4`, while for odd `y` the number `y ^ m + 2` is `3` when `m`
is even and `y + 2` when `m` is odd, which is a square residue only for `y ≡ 7`.
-/

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H2 := by
  intro x y m _ hy hor heq
  have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases x % 8 <;> simp
  have hy2 : y ^ 2 % 8 = 1 := by
    have h8 : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hodd : y % 8 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]; exact Nat.odd_iff.mp hy
    rw [Nat.pow_mod]
    interval_cases y % 8 <;> simp_all
  have hpow : ∀ k : ℕ, y ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul, Nat.pow_mod, hy2]; simp
  have hrhs : (y ^ m + 2) % 8 = (y ^ m % 8 + 2) % 8 := by omega
  rw [heq, hrhs] at hx
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [hpow k] at hx; omega
  · have hodd : y ^ (2 * k + 1) % 8 = y % 8 := by
      rw [pow_succ, Nat.mul_mod, hpow k]; simp
    rw [hodd] at hx
    rcases hor with h7 | he
    · have h8 : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hodd' : y % 8 % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]; exact Nat.odd_iff.mp hy
      omega
    · rcases he with ⟨j, hj⟩; omega
