import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1

/-!
For each `n ≤ 1000` with `n ≡ 2 (mod 4)` an exponent `l ≤ 10` with `n - 2 ^ l` squarefree is found
by search, with squarefreeness by trial division, all evaluated in the kernel.
-/

namespace OMA.P_step

def noSq (k : ℕ) : ℕ → ℕ → Bool
  | 0, d => Nat.blt k (d * d)
  | f + 1, d => Nat.blt k (d * d) || (!(k % (d * d) == 0) && noSq k f (d + 1))

lemma noSq_sound (k : ℕ) : ∀ (f d : ℕ), noSq k f d = true →
    ∀ m, d ≤ m → m * m ≤ k → ¬ m * m ∣ k := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmp _
    simp only [noSq, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmp hdvd
    simp only [noSq, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h2 m hlt hmp hdvd

def isSqf (k : ℕ) : Bool := Nat.ble 1 k && noSq k k 2

lemma isSqf_sound {k : ℕ} (h : isSqf k = true) : Squarefree k := by
  simp only [isSqf, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  exact noSq_sound k k 2 h.2 x hx.two_le (Nat.le_of_dvd (by omega) hdvd) hdvd

def scanL (n : ℕ) : ℕ → Bool
  | 0 => Nat.ble 1 n && isSqf (n - 1)
  | l + 1 => (Nat.ble (2 ^ (l + 1)) n && isSqf (n - 2 ^ (l + 1))) || scanL n l

lemma scanL_sound (n : ℕ) : ∀ l, scanL n l = true →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro l
  induction l with
  | zero =>
    intro h
    simp only [scanL, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨n - 1, 0, isSqf_sound h.2, by simp; omega⟩
  | succ l ih =>
    intro h
    simp only [scanL, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨n - 2 ^ (l + 1), l + 1, isSqf_sound h2, by omega⟩
    · exact ih h

def allL : ℕ → Bool
  | 0 => true
  | n + 1 => (!((n + 1) % 4 == 2) || scanL (n + 1) 10) && allL n

lemma allL_sound : ∀ N, allL N = true → ∀ n, n % 4 = 2 → n ≤ N →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro N
  induction N with
  | zero => intro _ n h1 h2; omega
  | succ N ih =>
    intro h n h1 h2
    simp only [allL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rcases h.1 with h' | h'
      · exact absurd h1 h'
      · exact scanL_sound _ 10 h'
    · exact ih h.2 n h1 (by omega)

set_option maxRecDepth 100000 in
lemma allL_1000 : allL 1000 = true := by decide +kernel

end OMA.P_step

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H1 := by
  intro n h1 h2
  exact OMA.P_step.allL_sound 1000 OMA.P_step.allL_1000 n h1 h2
