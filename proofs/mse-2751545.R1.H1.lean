import OMAReductions.R_mse_2751545_R1

/-!
For each `n ≤ 3000` an even `a = 2 b` with `4 n + 3 - 2 b ^ 2` prime is found by search, with
primality by trial division, all evaluated in the kernel.
-/

namespace OMA.P_step

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => Nat.blt p (d * d)
  | f + 1, d => Nat.blt p (d * d) || (!(p % d == 0) && noDiv p f (d + 1))

lemma noDiv_sound (p : ℕ) : ∀ (f d : ℕ), noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmp _
    simp only [noDiv, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmp hdvd
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h2 m hlt hmp hdvd

def isP (p : ℕ) : Bool := Nat.ble 2 p && noDiv p p 2

lemma isP_sound {p : ℕ} (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms => ?_⟩
  exact noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hms)

def scanB (n : ℕ) : ℕ → Bool
  | 0 => isP (4 * n + 3)
  | b + 1 => (Nat.ble (2 * (b + 1) * (b + 1)) (4 * n + 3) &&
      isP (4 * n + 3 - 2 * (b + 1) * (b + 1))) || scanB n b

lemma scanB_sound (n : ℕ) : ∀ b, scanB n b = true →
    ∃ a p : ℕ, p.Prime ∧ 8 * n + 6 = a ^ 2 + 2 * p := by
  intro b
  induction b with
  | zero =>
    intro h
    exact ⟨0, 4 * n + 3, isP_sound h, by ring⟩
  | succ b ih =>
    intro h
    simp only [scanB, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · refine ⟨2 * (b + 1), 4 * n + 3 - 2 * (b + 1) * (b + 1), isP_sound h2, ?_⟩
      have e : (2 * (b + 1)) ^ 2 = 2 * (2 * (b + 1) * (b + 1)) := by ring
      omega
    · exact ih h

def allB : ℕ → Bool
  | 0 => scanB 0 80
  | n + 1 => scanB (n + 1) 80 && allB n

lemma allB_sound : ∀ N, allB N = true → ∀ n, n ≤ N →
    ∃ a p : ℕ, p.Prime ∧ 8 * n + 6 = a ^ 2 + 2 * p := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    obtain rfl : n = 0 := by omega
    exact scanB_sound 0 80 h
  | succ N ih =>
    intro h n hn
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact scanB_sound _ 80 h.1
    · exact ih h.2 n (by omega)

set_option maxRecDepth 100000 in
lemma allB_3000 : allB 3000 = true := by decide +kernel

end OMA.P_step

theorem OMA.solution : OMA.R_mse_2751545_R1.H1 := by
  intro n h1
  exact OMA.P_step.allB_sound 3000 OMA.P_step.allB_3000 n h1
