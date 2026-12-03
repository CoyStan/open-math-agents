import OMAStatements.S_mo_284119

-- Problem: Random cuts of the disk and tetrahedron face areas
-- Upstream: formal-conjectures statements/mo-284119.lean:0 (declaration OMA.S_mo_284119.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P284119

open MeasureTheory Set Real
open scoped Pointwise
open OMA.S_mo_284119

/-! ### Part 1: Tetrahedron face areas -/

lemma length_nonneg (v : TetraAreas.Point) : 0 ≤ TetraAreas.length v :=
  Real.sqrt_nonneg _

lemma dot_self_nonneg (v : TetraAreas.Point) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma length_sq (v : TetraAreas.Point) : TetraAreas.length v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg v)

lemma dot_self_eq_zero_iff (v : TetraAreas.Point) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    simp only [dotProduct, Fin.sum_univ_three] at h
    funext i
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rintro rfl; simp

lemma length_pos_iff (v : TetraAreas.Point) : 0 < TetraAreas.length v ↔ v ≠ 0 := by
  rw [TetraAreas.length, Real.sqrt_pos]
  constructor
  · intro h h0; subst h0; simp at h
  · intro h
    have h0 := dot_self_nonneg v
    have hne : v ⬝ᵥ v ≠ 0 := fun heq => h ((dot_self_eq_zero_iff v).mp heq)
    exact lt_of_le_of_ne h0 hne.symm

lemma lagrange_id (x y : TetraAreas.Point) :
    (crossProduct x y) ⬝ᵥ (crossProduct x y) + (x ⬝ᵥ y) ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, crossProduct, Fin.sum_univ_three, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

lemma length_add_le (x y : TetraAreas.Point) :
    TetraAreas.length (x + y) ≤ TetraAreas.length x + TetraAreas.length y := by
  have hx := length_nonneg x
  have hy := length_nonneg y
  have hxy := length_nonneg (x + y)
  have hlag := lagrange_id x y
  have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    have := dot_self_nonneg (crossProduct x y)
    linarith
  have hdot : x ⬝ᵥ y ≤ TetraAreas.length x * TetraAreas.length y := by
    nlinarith [length_sq x, length_sq y, mul_nonneg hx hy]
  have hadd_sq : TetraAreas.length (x + y) ^ 2 = (x ⬝ᵥ x) + 2 * (x ⬝ᵥ y) + (y ⬝ᵥ y) := by
    rw [length_sq]
    simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three]
    ring
  nlinarith [length_sq x, length_sq y]

lemma length_add_lt_of_cross_ne_zero {x y : TetraAreas.Point} (h : crossProduct x y ≠ 0) :
    TetraAreas.length (x + y) < TetraAreas.length x + TetraAreas.length y := by
  have hx := length_nonneg x
  have hy := length_nonneg y
  have hxy := length_nonneg (x + y)
  have hlag := lagrange_id x y
  have hpos : 0 < (crossProduct x y) ⬝ᵥ (crossProduct x y) := by
    have h0 := dot_self_nonneg (crossProduct x y)
    exact lt_of_le_of_ne h0 (fun heq => h ((dot_self_eq_zero_iff _).mp heq.symm))
  have hcs : (x ⬝ᵥ y) ^ 2 < (x ⬝ᵥ x) * (y ⬝ᵥ y) := by linarith
  have hdot : x ⬝ᵥ y < TetraAreas.length x * TetraAreas.length y := by
    nlinarith [length_sq x, length_sq y, mul_nonneg hx hy]
  have hadd_sq : TetraAreas.length (x + y) ^ 2 = (x ⬝ᵥ x) + 2 * (x ⬝ᵥ y) + (y ⬝ᵥ y) := by
    rw [length_sq]
    simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three]
    ring
  nlinarith [length_sq x, length_sq y]

lemma length_neg (x : TetraAreas.Point) : TetraAreas.length (-x) = TetraAreas.length x := by
  simp only [TetraAreas.length, dotProduct, Pi.neg_apply, Fin.sum_univ_three]
  congr 1; ring

lemma cross_sub_eq (u v w : TetraAreas.Point) :
    crossProduct (v - u) (w - u) = crossProduct v w + crossProduct w u + crossProduct u v := by
  funext i; fin_cases i <;>
    simp [crossProduct] <;> ring

lemma cross_cross_eq₁ (a b c : TetraAreas.Point) :
    crossProduct (crossProduct c a) (crossProduct a b) = (a ⬝ᵥ crossProduct b c) • a := by
  funext i; fin_cases i <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma cross_cross_eq₂ (a b c : TetraAreas.Point) :
    crossProduct (crossProduct a b) (crossProduct b c) = (a ⬝ᵥ crossProduct b c) • b := by
  funext i; fin_cases i <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma cross_cross_eq₃ (a b c : TetraAreas.Point) :
    crossProduct (crossProduct b c) (crossProduct c a) = (a ⬝ᵥ crossProduct b c) • c := by
  funext i; fin_cases i <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma part1 (a b c d : ℝ) :
    TetraAreas.Realizes a b c d ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a < b + c + d ∧ b < a + c + d ∧ c < a + b + d ∧ d < a + b + c := by
  constructor
  · rintro ⟨u, v, w, hdet, ha, hb, hc, hd⟩
    set A := crossProduct v w
    set B := crossProduct w u
    set C := crossProduct u v
    set D := -(A + B + C)
    have hA : TetraAreas.length A = 2 * a := by
      simp only [TetraAreas.faceArea, sub_zero] at ha; linarith
    have hB : TetraAreas.length B = 2 * b := by
      simp only [TetraAreas.faceArea, sub_zero] at hb; linarith
    have hC : TetraAreas.length C = 2 * c := by
      simp only [TetraAreas.faceArea, sub_zero] at hc; linarith
    have hD : TetraAreas.length D = 2 * d := by
      rw [length_neg, ← cross_sub_eq u v w]
      simp only [TetraAreas.faceArea] at hd; linarith
    have hBC : crossProduct B C ≠ 0 := by
      have h1 : crossProduct B C = (u ⬝ᵥ crossProduct v w) • u := by
        simpa [B, C] using cross_cross_eq₁ u v w
      rw [h1]
      intro h0
      have hu : u = 0 := by
        funext i
        have hi := congr_fun h0 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left hdet
      subst hu; simp [A] at hdet
    have hCA : crossProduct C A ≠ 0 := by
      have h1 : crossProduct C A = (u ⬝ᵥ crossProduct v w) • v := by
        simpa [C, A] using cross_cross_eq₂ u v w
      rw [h1]
      intro h0
      have hv : v = 0 := by
        funext i
        have hi := congr_fun h0 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left hdet
      subst hv; simp [A] at hdet
    have hAB : crossProduct A B ≠ 0 := by
      have h1 : crossProduct A B = (u ⬝ᵥ crossProduct v w) • w := by
        simpa [A, B] using cross_cross_eq₃ u v w
      rw [h1]
      intro h0
      have hw : w = 0 := by
        funext i
        have hi := congr_fun h0 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left hdet
      subst hw; simp [A] at hdet
    have hA_ne : A ≠ 0 := fun h0 => by simp [h0] at hAB
    have hB_ne : B ≠ 0 := fun h0 => by simp [h0] at hBC
    have hC_ne : C ≠ 0 := fun h0 => by simp [h0] at hCA
    have hD_ne : D ≠ 0 := by
      intro h0
      have hsum : A + B + C = 0 := neg_eq_zero.mp h0
      have hdetA : A ⬝ᵥ crossProduct B C = (u ⬝ᵥ crossProduct v w) ^ 2 := by
        have h1 : crossProduct B C = (u ⬝ᵥ crossProduct v w) • u := by
          simpa [B, C] using cross_cross_eq₁ u v w
        rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm]
        ring
      have h0' : (A + B + C) ⬝ᵥ crossProduct B C = 0 := by rw [hsum]; simp
      have hBdot : B ⬝ᵥ crossProduct B C = 0 := by
        simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
      have hCdot : C ⬝ᵥ crossProduct B C = 0 := by
        simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
      have hABCdot : (A + B + C) ⬝ᵥ crossProduct B C = A ⬝ᵥ crossProduct B C := by
        rw [add_dotProduct, add_dotProduct, hBdot, hCdot, add_zero, add_zero]
      rw [hABCdot, hdetA] at h0'
      exact hdet (sq_eq_zero_iff.mp h0')
    have ha_pos : 0 < a := by linarith [(length_pos_iff A).mpr hA_ne]
    have hb_pos : 0 < b := by linarith [(length_pos_iff B).mpr hB_ne]
    have hc_pos : 0 < c := by linarith [(length_pos_iff C).mpr hC_ne]
    have hd_pos : 0 < d := by linarith [(length_pos_iff D).mpr hD_ne]
    have h1 : TetraAreas.length (B + C) < TetraAreas.length B + TetraAreas.length C :=
      length_add_lt_of_cross_ne_zero hBC
    have h2 : TetraAreas.length (C + A) < TetraAreas.length C + TetraAreas.length A :=
      length_add_lt_of_cross_ne_zero hCA
    have h3 : TetraAreas.length (A + B) < TetraAreas.length A + TetraAreas.length B :=
      length_add_lt_of_cross_ne_zero hAB
    have ha_lt : a < b + c + d := by
      have hEq : A = -((B + C) + D) := by dsimp [D]; abel
      have hle : TetraAreas.length A ≤ TetraAreas.length (B + C) + TetraAreas.length D := by
        rw [hEq, length_neg]; exact length_add_le _ _
      linarith
    have hb_lt : b < a + c + d := by
      have hEq : B = -((C + A) + D) := by dsimp [D]; abel
      have hle : TetraAreas.length B ≤ TetraAreas.length (C + A) + TetraAreas.length D := by
        rw [hEq, length_neg]; exact length_add_le _ _
      linarith
    have hc_lt : c < a + b + d := by
      have hEq : C = -((A + B) + D) := by dsimp [D]; abel
      have hle : TetraAreas.length C ≤ TetraAreas.length (A + B) + TetraAreas.length D := by
        rw [hEq, length_neg]; exact length_add_le _ _
      linarith
    have hd_lt : d < a + b + c := by
      have hEq : D = -((A + B) + C) := rfl
      have hle : TetraAreas.length D ≤ TetraAreas.length (A + B) + TetraAreas.length C := by
        rw [hEq, length_neg]; exact length_add_le _ _
      linarith
    exact ⟨ha_pos, hb_pos, hc_pos, hd_pos, ha_lt, hb_lt, hc_lt, hd_lt⟩
  · rintro ⟨ha, hb, hc, hd, habcd, hbacd, hcabd, hdabc⟩
    set α := 2 * a
    set β := 2 * b
    set γ := 2 * c
    set δ := 2 * d
    set lo := max |α - β| |γ - δ|
    set hi := min (α + β) (γ + δ)
    have hlo_lt_hi : lo < hi := by
      dsimp only [lo, hi]
      rw [max_lt_iff, lt_min_iff, lt_min_iff, abs_lt, abs_lt, abs_lt, abs_lt]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> linarith
    set s := (lo + hi) / 2
    have hlo_nonneg : 0 ≤ lo := le_trans (abs_nonneg _) (le_max_left _ _)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_gt_lo : lo < s := by dsimp [s]; linarith
    have hs_lt_hi : s < hi := by dsimp [s]; linarith
    have h1a : |α - β| < s := lt_of_le_of_lt (le_max_left _ _) hs_gt_lo
    have h1b : s < α + β := lt_of_lt_of_le hs_lt_hi (min_le_left _ _)
    have h2a : |γ - δ| < s := lt_of_le_of_lt (le_max_right _ _) hs_gt_lo
    have h2b : s < γ + δ := lt_of_lt_of_le hs_lt_hi (min_le_right _ _)
    rw [abs_lt] at h1a h2a
    set x₁ := (s ^ 2 + α ^ 2 - β ^ 2) / (2 * s)
    have hy₁_sq_pos : 0 < α ^ 2 - x₁ ^ 2 := by
      have hfac : (2 * s) ^ 2 * (α ^ 2 - x₁ ^ 2) =
          (α + β + s) * (α + β - s) * (s + α - β) * (s + β - α) := by
        dsimp [x₁]; field_simp [ne_of_gt hs_pos]; ring
      have hprod : 0 < (α + β + s) * (α + β - s) * (s + α - β) * (s + β - α) := by
        have p1 : 0 < α + β + s := by linarith
        have p2 : 0 < α + β - s := by linarith
        have p3 : 0 < s + α - β := by linarith
        have p4 : 0 < s + β - α := by linarith
        positivity
      have h2s : 0 < (2 * s) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    set y₁ := √(α ^ 2 - x₁ ^ 2)
    have hy₁_pos : 0 < y₁ := Real.sqrt_pos.mpr hy₁_sq_pos
    have hy₁_sq : y₁ ^ 2 = α ^ 2 - x₁ ^ 2 := Real.sq_sqrt (le_of_lt hy₁_sq_pos)
    set x₂ := (δ ^ 2 - s ^ 2 - γ ^ 2) / (2 * s)
    have hz₂_sq_pos : 0 < γ ^ 2 - x₂ ^ 2 := by
      have hfac : (2 * s) ^ 2 * (γ ^ 2 - x₂ ^ 2) =
          (γ + δ + s) * (γ + δ - s) * (s + γ - δ) * (s + δ - γ) := by
        dsimp [x₂]; field_simp [ne_of_gt hs_pos]; ring
      have hprod : 0 < (γ + δ + s) * (γ + δ - s) * (s + γ - δ) * (s + δ - γ) := by
        have p1 : 0 < γ + δ + s := by linarith
        have p2 : 0 < γ + δ - s := by linarith
        have p3 : 0 < s + γ - δ := by linarith
        have p4 : 0 < s + δ - γ := by linarith
        positivity
      have h2s : 0 < (2 * s) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    set z₂ := √(γ ^ 2 - x₂ ^ 2)
    have hz₂_pos : 0 < z₂ := Real.sqrt_pos.mpr hz₂_sq_pos
    have hz₂_sq : z₂ ^ 2 = γ ^ 2 - x₂ ^ 2 := Real.sq_sqrt (le_of_lt hz₂_sq_pos)
    set A : TetraAreas.Point := ![x₁, y₁, 0]
    set B : TetraAreas.Point := ![s - x₁, -y₁, 0]
    set C : TetraAreas.Point := ![x₂, 0, -z₂]
    have hΔ_eq : A ⬝ᵥ crossProduct B C = s * y₁ * z₂ := by
      simp [A, B, C, dotProduct, crossProduct, Fin.sum_univ_three]
      ring
    set Δ := A ⬝ᵥ crossProduct B C
    have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
    set lam := (√Δ)⁻¹
    have hlam_sq : lam * (lam * Δ) = 1 := by
      dsimp [lam]
      have h1 : (√Δ)⁻¹ * (√Δ)⁻¹ = (√Δ ^ 2)⁻¹ := by ring
      rw [← mul_assoc, h1, Real.sq_sqrt (le_of_lt hΔ_pos), inv_mul_cancel₀ (ne_of_gt hΔ_pos)]
    set u : TetraAreas.Point := lam • crossProduct B C
    set v : TetraAreas.Point := lam • crossProduct C A
    set w : TetraAreas.Point := lam • crossProduct A B
    have hvw : crossProduct v w = A := by
      dsimp [v, w]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, cross_cross_eq₁ A B C]
      change (lam * (lam * Δ)) • A = A
      rw [hlam_sq, one_smul]
    have hwu : crossProduct w u = B := by
      dsimp [w, u]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, cross_cross_eq₂ A B C]
      change (lam * (lam * Δ)) • B = B
      rw [hlam_sq, one_smul]
    have huv : crossProduct u v = C := by
      dsimp [u, v]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, cross_cross_eq₃ A B C]
      change (lam * (lam * Δ)) • C = C
      rw [hlam_sq, one_smul]
    refine ⟨u, v, w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvw]
      dsimp [u]
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
      have hne1 : lam ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hΔ_pos))
      exact mul_ne_zero hne1 (ne_of_gt hΔ_pos)
    · simp only [TetraAreas.faceArea, sub_zero, hvw, TetraAreas.length]
      have hAdot : A ⬝ᵥ A = α ^ 2 := by
        simp [A, dotProduct, Fin.sum_univ_three]
        linear_combination hy₁_sq
      rw [hAdot, Real.sqrt_sq (by linarith)]
      dsimp [α]; ring
    · simp only [TetraAreas.faceArea, sub_zero, hwu, TetraAreas.length]
      have hBdot : B ⬝ᵥ B = β ^ 2 := by
        simp [B, dotProduct, Fin.sum_univ_three]
        have hx1 : 2 * s * x₁ = s ^ 2 + α ^ 2 - β ^ 2 := by
          dsimp [x₁]; field_simp [ne_of_gt hs_pos]
        linear_combination hy₁_sq - hx1
      rw [hBdot, Real.sqrt_sq (by linarith)]
      dsimp [β]; ring
    · simp only [TetraAreas.faceArea, sub_zero, huv, TetraAreas.length]
      have hCdot : C ⬝ᵥ C = γ ^ 2 := by
        simp [C, dotProduct, Fin.sum_univ_three]
        linear_combination hz₂_sq
      rw [hCdot, Real.sqrt_sq (by linarith)]
      dsimp [γ]; ring
    · simp only [TetraAreas.faceArea, cross_sub_eq, hvw, hwu, huv, TetraAreas.length]
      have hABCdot : (A + B + C) ⬝ᵥ (A + B + C) = δ ^ 2 := by
        simp [A, B, C, dotProduct, Fin.sum_univ_three]
        have hx2 : 2 * s * x₂ = δ ^ 2 - s ^ 2 - γ ^ 2 := by
          dsimp [x₂]; field_simp [ne_of_gt hs_pos]
        linear_combination hz₂_sq + hx2
      rw [hABCdot, Real.sqrt_sq (by linarith)]
      dsimp [δ]; ring

/-! ### Part 2: Polar coordinates, F properties, and wedge areas -/

lemma det_prod_clm (a b c d : ℝ) :
    (LinearMap.toContinuousLinearMap
      (LinearMap.prod
        (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ)
        (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))).det = a * d - b * c := by
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [B, LinearMap.toMatrix_apply, LinearEquiv.finTwoArrow]

noncomputable def R (r u : ℝ) : ℝ := r * cos u + √(1 - (r * sin u) ^ 2)

lemma one_sub_r_sin_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    0 < 1 - (r * sin u) ^ 2 := by
  have h1 : (r * sin u) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow]
    have hs : sin u ^ 2 ≤ 1 := sin_sq_le_one u
    nlinarith [sq_nonneg r]
  nlinarith

lemma abs_r_sin_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    |r * sin u| < 1 := by
  rw [abs_mul, abs_of_nonneg hr0]
  calc r * |sin u| ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one u) hr0
    _ = r := mul_one r
    _ < 1 := hr1

lemma r_cos_lt_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    |r * cos u| < √(1 - (r * sin u) ^ 2) := by
  have h1 : (r * cos u) ^ 2 < 1 - (r * sin u) ^ 2 := by
    have hsc : (r * cos u) ^ 2 + (r * sin u) ^ 2 = r ^ 2 := by
      have := sin_sq_add_cos_sq u
      linear_combination r ^ 2 * this
    nlinarith
  have hsq : |r * cos u| ^ 2 < √(1 - (r * sin u) ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (le_of_lt (one_sub_r_sin_sq_pos hr0 hr1 u))]
    exact h1
  nlinarith [abs_nonneg (r * cos u), Real.sqrt_nonneg (1 - (r * sin u) ^ 2)]

lemma R_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) : 0 < R r u := by
  have h := r_cos_lt_sqrt hr0 hr1 u
  rw [abs_lt] at h
  dsimp [R]
  linarith

lemma continuous_R (r : ℝ) : Continuous (R r) := by
  unfold R
  fun_prop

lemma polar_mem_disk_iff {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : 0 < ρ) (u : ℝ) :
    (ρ * cos u - r) ^ 2 + (ρ * sin u) ^ 2 ≤ 1 ↔ ρ ≤ R r u := by
  have hid : (ρ * cos u - r) ^ 2 + (ρ * sin u) ^ 2 =
      (ρ - r * cos u) ^ 2 + (r * sin u) ^ 2 := by
    have := sin_sq_add_cos_sq u
    linear_combination (ρ ^ 2 - r ^ 2) * this
  rw [hid]
  have hpos := one_sub_r_sin_sq_pos hr0 hr1 u
  have hlt := r_cos_lt_sqrt hr0 hr1 u
  rw [abs_lt] at hlt
  have hsq : √(1 - (r * sin u) ^ 2) ^ 2 = 1 - (r * sin u) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  dsimp [R]
  constructor
  · intro h
    nlinarith [Real.sqrt_nonneg (1 - (r * sin u) ^ 2)]
  · intro h
    have hlo : -√(1 - (r * sin u) ^ 2) ≤ ρ - r * cos u := by linarith
    have hhi : ρ - r * cos u ≤ √(1 - (r * sin u) ^ 2) := by linarith
    nlinarith

lemma cap_zero : DiskCDF.cap 0 = 0 := by
  simp [DiskCDF.cap]

lemma cap_nonneg {v : ℝ} (hv0 : 0 ≤ v) : 0 ≤ DiskCDF.cap v := by
  unfold DiskCDF.cap
  have h1 : 0 ≤ Real.arcsin v := Real.arcsin_nonneg.mpr hv0
  have h2 : 0 ≤ v * √(1 - v ^ 2) := mul_nonneg hv0 (Real.sqrt_nonneg _)
  linarith

lemma continuous_cap : Continuous DiskCDF.cap := by
  unfold DiskCDF.cap
  fun_prop

lemma continuous_F_uncurry : Continuous (fun p : ℝ × ℝ => DiskCDF.F p.1 p.2) := by
  unfold DiskCDF.F
  have := continuous_cap
  fun_prop

lemma hasDerivAt_cap {v : ℝ} (hv : |v| < 1) :
    HasDerivAt DiskCDF.cap (√(1 - v ^ 2)) v := by
  rw [abs_lt] at hv
  have hpos : 0 < 1 - v ^ 2 := by nlinarith
  have hne : 1 - v ^ 2 ≠ 0 := ne_of_gt hpos
  have hsqrt_pos : 0 < √(1 - v ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : √(1 - v ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have h1 := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)
  have h2 := h1.sqrt hne
  have h3 := (hasDerivAt_id v).mul h2
  have h4 := Real.hasDerivAt_arcsin (by linarith : v ≠ -1) (by linarith : v ≠ 1)
  have h5 := (h3.add h4).div_const 2
  have hderiv : (1 * √(1 - v ^ 2) + v * ((0 - (2 : ℕ) * v ^ (2 - 1)) / (2 * √(1 - v ^ 2))) +
      1 / √(1 - v ^ 2)) / 2 = √(1 - v ^ 2) := by
    have hsq : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    norm_num
    field_simp [hsqrt_ne]
    nlinarith
  rw [← hderiv]
  exact h5

lemma F_zero (r : ℝ) : DiskCDF.F r 0 = 0 := by
  simp [DiskCDF.F, cap_zero]

lemma F_pi (r : ℝ) : DiskCDF.F r π = π / 2 := by
  simp [DiskCDF.F, cap_zero]

lemma F_pi_sub (r x : ℝ) :
    DiskCDF.F r (π - x) + DiskCDF.F r x = π / 2 + 2 * DiskCDF.cap (r * sin x) := by
  simp only [DiskCDF.F, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

lemma hasDerivAt_F_x {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    HasDerivAt (DiskCDF.F r) ((R r u) ^ 2 / 2) u := by
  have h1 := (hasDerivAt_id u).div_const 2
  have hsc := (Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)
  have h2 := (hsc.const_mul (r ^ 2)).div_const 2
  have hrsin := (Real.hasDerivAt_sin u).const_mul r
  have hcap := hasDerivAt_cap (abs_r_sin_lt_one hr0 hr1 u)
  have h3 := hcap.comp u hrsin
  have htot := (h1.add h2).add h3
  have hderiv : 1 / 2 + r ^ 2 * (cos u * cos u + sin u * -sin u) / 2 +
      √(1 - (r * sin u) ^ 2) * (r * cos u) = (R r u) ^ 2 / 2 := by
    unfold R
    have hsq : √(1 - (r * sin u) ^ 2) ^ 2 = 1 - (r * sin u) ^ 2 :=
      Real.sq_sqrt (le_of_lt (one_sub_r_sin_sq_pos hr0 hr1 u))
    have hsc1 := sin_sq_add_cos_sq u
    nlinarith
  rw [← hderiv]
  exact htot

lemma strictMono_F {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    StrictMono (DiskCDF.F r) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_F_x hr0 hr1 u).deriv]
  have := R_pos hr0 hr1 u
  positivity

/-! ### Polar diffeomorphism and wedge area -/

noncomputable def polar (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * cos p.2 - r, p.1 * sin p.2)

noncomputable def polarDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.prod
      (cos p.2 • LinearMap.fst ℝ ℝ ℝ + (-(p.1 * sin p.2)) • LinearMap.snd ℝ ℝ ℝ)
      (sin p.2 • LinearMap.fst ℝ ℝ ℝ + (p.1 * cos p.2) • LinearMap.snd ℝ ℝ ℝ))

lemma polarDeriv_det (p : ℝ × ℝ) : (polarDeriv p).det = p.1 := by
  rw [polarDeriv, det_prod_clm]
  have := sin_sq_add_cos_sq p.2
  linear_combination p.1 * this

lemma hasFDerivAt_polar (r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (polar r) (polarDeriv p) p := by
  have hcos := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hsin := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hcos).sub_const r
  have hy := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hsin
  have h := hx.prodMk hy
  have hL : polarDeriv p =
      (p.1 • (-sin p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) + cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.1 • (cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) + sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    ext <;> simp [polarDeriv]
  rw [hL]
  exact h

lemma injOn_polar (r : ℝ) : InjOn (polar r) (Ioi (0 : ℝ) ×ˢ Ioo 0 π) := by
  rintro ⟨ρ₁, u₁⟩ ⟨hρ₁, hu₁⟩ ⟨ρ₂, u₂⟩ ⟨hρ₂, hu₂⟩ heq
  simp only [polar, Prod.mk.injEq] at heq
  rcases heq with ⟨hx, hy⟩
  have hx' : ρ₁ * cos u₁ = ρ₂ * cos u₂ := by linarith
  have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
    have h1 := sin_sq_add_cos_sq u₁
    have h2 := sin_sq_add_cos_sq u₂
    have := congrArg (· ^ 2) hx'
    have := congrArg (· ^ 2) hy
    nlinarith
  have hρ : ρ₁ = ρ₂ := by nlinarith [mem_Ioi.mp hρ₁, mem_Ioi.mp hρ₂]
  subst hρ
  have hcos : cos u₁ = cos u₂ := mul_left_cancel₀ (ne_of_gt (mem_Ioi.mp hρ₁)) hx'
  have hu : u₁ = u₂ := Real.injOn_cos (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂) hcos
  exact Prod.ext rfl hu

lemma wedge_eq_image {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskWedge.wedge r x =
      polar r '' {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ R r p.2 ∧ p.2 ∈ Ioo 0 x} := by
  ext z
  simp only [DiskWedge.wedge, mem_image, Prod.exists]
  constructor
  · rintro ⟨hdisk, ρ, hρ, u, hu, rfl⟩
    refine ⟨ρ, u, ⟨hρ, ?_, hu⟩, rfl⟩
    exact (polar_mem_disk_iff hr0 hr1 hρ u).mp hdisk
  · rintro ⟨ρ, u, ⟨hρ, hle, hu⟩, rfl⟩
    refine ⟨(polar_mem_disk_iff hr0 hr1 hρ u).mpr hle, ρ, hρ, u, hu, rfl⟩

lemma wedge_iff_arccos {r x : ℝ} (hx1 : x ≤ π) (z : ℝ × ℝ) :
    z ∈ DiskWedge.wedge r x ↔
      z.1 ^ 2 + z.2 ^ 2 ≤ 1 ∧ 0 < z.2 ∧
        Real.arccos ((z.1 + r) / √((z.1 + r) ^ 2 + z.2 ^ 2)) < x := by
  constructor
  · rintro ⟨hdisk, ρ, hρ, u, ⟨hu0, hux⟩, rfl⟩
    have hsin_pos : 0 < sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (lt_of_lt_of_le hux hx1)
    have hrad : √((ρ * cos u - r + r) ^ 2 + (ρ * sin u) ^ 2) = ρ := by
      have h1 : (ρ * cos u - r + r) ^ 2 + (ρ * sin u) ^ 2 = ρ ^ 2 := by
        have := sin_sq_add_cos_sq u
        linear_combination ρ ^ 2 * this
      rw [h1, Real.sqrt_sq (le_of_lt hρ)]
    refine ⟨hdisk, mul_pos hρ hsin_pos, ?_⟩
    rw [hrad]
    have hdiv : (ρ * cos u - r + r) / ρ = cos u := by
      field_simp [ne_of_gt hρ]; ring
    rw [hdiv, Real.arccos_cos (le_of_lt hu0) (le_of_lt (lt_of_lt_of_le hux hx1))]
    exact hux
  · rintro ⟨hdisk, hz2, harc⟩
    set ρ := √((z.1 + r) ^ 2 + z.2 ^ 2)
    have hρ_sq_pos : 0 < (z.1 + r) ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg (z.1 + r)]
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_sq_pos
    have hρ_sq : ρ ^ 2 = (z.1 + r) ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hρ_sq_pos)
    set t := (z.1 + r) / ρ
    have ht_lt1 : t < 1 := by
      dsimp [t]; rw [div_lt_one hρ_pos]
      nlinarith [sq_pos_of_pos hz2]
    have ht_gt_neg1 : -1 < t := by
      dsimp [t]; rw [lt_div_iff₀ hρ_pos]
      nlinarith [sq_pos_of_pos hz2]
    set u := Real.arccos t
    have hu_pos : 0 < u := Real.arccos_pos.mpr ht_lt1
    have hcos : cos u = t := Real.cos_arccos (le_of_lt ht_gt_neg1) (le_of_lt ht_lt1)
    have hsin : sin u = z.2 / ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - t ^ 2 = (z.2 / ρ) ^ 2 := by
        dsimp [t]; field_simp [ne_of_gt hρ_pos]; nlinarith
      rw [h1, Real.sqrt_sq (le_of_lt (div_pos hz2 hρ_pos))]
    refine ⟨hdisk, ρ, hρ_pos, u, ⟨hu_pos, harc⟩, ?_⟩
    ext
    · dsimp; rw [hcos]; dsimp [t]; field_simp [ne_of_gt hρ_pos]; ring
    · dsimp; rw [hsin]; field_simp [ne_of_gt hρ_pos]

lemma measurableSet_wedge {r x : ℝ} (hx1 : x ≤ π) :
    MeasurableSet (DiskWedge.wedge r x) := by
  have heq : DiskWedge.wedge r x =
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1} ∩ {z : ℝ × ℝ | 0 < z.2} ∩
        {z : ℝ × ℝ | Real.arccos ((z.1 + r) / √((z.1 + r) ^ 2 + z.2 ^ 2)) < x} := by
    ext z; simp [wedge_iff_arccos hx1, and_assoc]
  rw [heq]
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const

lemma measurableSet_reflectedWedge {r x : ℝ} (hx1 : x ≤ π) :
    MeasurableSet (DiskWedge.reflectedWedge r x) :=
  (measurableSet_wedge hx1).preimage (by fun_prop)

lemma measurableSet_centerRay (r : ℝ) : MeasurableSet (DiskWedge.centerRay r) := by
  have heq : DiskWedge.centerRay r =
      {p : ℝ × ℝ | p.2 = 0} ∩ {p : ℝ × ℝ | -r < p.1} ∩ {p : ℝ × ℝ | p.1 ^ 2 ≤ 1} := by
    ext p; simp [DiskWedge.centerRay, and_assoc]
  rw [heq]
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · exact measurableSet_eq_fun measurable_snd measurable_const
  · exact measurableSet_lt measurable_const measurable_fst
  · exact measurableSet_le (by fun_prop) measurable_const

lemma measurableSet_inwardWedge {r a b : ℝ} (ha1 : a ≤ π) (hb1 : b ≤ π) :
    MeasurableSet (DiskWedge.inwardWedge r a b) :=
  ((measurableSet_wedge ha1).union (measurableSet_reflectedWedge hb1)).union
    (measurableSet_centerRay r)

lemma volume_wedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ π) :
    volume (DiskWedge.wedge r x) = ENNReal.ofReal (DiskCDF.F r x) := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ R r p.2 ∧ p.2 ∈ Ioo 0 x}
  have hS_meas : MeasurableSet S := by
    have : S = {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 ≤ R r p.2} ∩ (univ ×ˢ Ioo 0 x) := by
      ext p; simp [S, and_assoc]
    rw [this]
    refine (MeasurableSet.inter ?_ ?_).inter (MeasurableSet.univ.prod measurableSet_Ioo)
    · exact measurableSet_lt measurable_const measurable_fst
    · exact measurableSet_le measurable_fst ((continuous_R r).measurable.comp measurable_snd)
  have hS_sub : S ⊆ Ioi (0 : ℝ) ×ˢ Ioo 0 π := by
    rintro ⟨ρ, u⟩ ⟨hρ, _, hu0, hux⟩
    exact ⟨hρ, hu0, lt_of_lt_of_le hux hx1⟩
  have hvol : volume (DiskWedge.wedge r x) = ∫⁻ p in S, ENNReal.ofReal p.1 := by
    rw [wedge_eq_image hr0 hr1, ← setLIntegral_one]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
      (fun p _ => (hasFDerivAt_polar r p).hasFDerivWithinAt)
      ((injOn_polar r).mono hS_sub)]
    apply setLIntegral_congr_fun hS_meas
    intro p hp
    dsimp only
    rw [polarDeriv_det, abs_of_pos hp.1, mul_one]
  rw [hvol]
  rw [← lintegral_indicator hS_meas]
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod, lintegral_prod_symm _ (measurable_fst.ennreal_ofReal.indicator hS_meas).aemeasurable]
  have hinner : ∀ u : ℝ,
      ∫⁻ ρ, S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, u) =
        (Ioo 0 x).indicator (fun u => ENNReal.ofReal ((R r u) ^ 2 / 2)) u := by
    intro u
    by_cases hu : u ∈ Ioo 0 x
    · rw [indicator_of_mem hu]
      have hfun : (fun ρ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, u)) =
          (Ioc 0 (R r u)).indicator (fun ρ => ENNReal.ofReal ρ) := by
        funext ρ
        by_cases hρ : ρ ∈ Ioc 0 (R r u)
        · rw [indicator_of_mem hρ, indicator_of_mem]
          exact ⟨hρ.1, hρ.2, hu⟩
        · rw [indicator_of_notMem hρ, indicator_of_notMem]
          intro hmem; exact hρ ⟨hmem.1, hmem.2.1⟩
      rw [hfun, lintegral_indicator measurableSet_Ioc]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le (le_of_lt (R_pos hr0 hr1 u))]
        rw [integral_id]; ring_nf
      · exact continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ using le_of_lt hρ.1
    · rw [indicator_of_notMem hu]
      have hzero : (fun ρ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, u)) =
          fun _ => 0 := by
        funext ρ
        rw [indicator_of_notMem]
        intro hmem; exact hu hmem.2.2
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_F_x hr0 hr1 u)
      (((continuous_R r).pow 2).div_const 2 |>.intervalIntegrable _ _)]
    rw [F_zero, sub_zero]
  · exact (((continuous_R r).pow 2).div_const 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · filter_upwards with u; positivity

lemma measurePreserving_reflect :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2)) volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

lemma volume_reflectedWedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ π) :
    volume (DiskWedge.reflectedWedge r x) = ENNReal.ofReal (DiskCDF.F r x) := by
  rw [DiskWedge.reflectedWedge,
    measurePreserving_reflect.measure_preimage (measurableSet_wedge hx1).nullMeasurableSet,
    volume_wedge hr0 hr1 hx0 hx1]

lemma volume_y_eq_zero : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
  have hsub : {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext p; simp
  rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma volume_centerRay (r : ℝ) : volume (DiskWedge.centerRay r) = 0 :=
  measure_mono_null (fun _ hp => hp.1) volume_y_eq_zero

lemma measure_union_eq_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm (le_trans (measure_union_le s t) (by rw [ht, add_zero]))
    (measure_mono subset_union_left)

lemma F_nonneg {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 ≤ x) : 0 ≤ DiskCDF.F r x := by
  rw [← F_zero r]
  exact (strictMono_F hr0 hr1).monotone hx0

lemma volume_inwardWedge {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ π) (hb0 : 0 ≤ b) (hb1 : b ≤ π) :
    volume (DiskWedge.inwardWedge r a b) = ENNReal.ofReal (DiskCDF.F r a + DiskCDF.F r b) := by
  rw [DiskWedge.inwardWedge, measure_union_eq_of_null (volume_centerRay r)]
  have hdisj : Disjoint (DiskWedge.wedge r a) (DiskWedge.reflectedWedge r b) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    have hz1 : 0 < z.2 := ((wedge_iff_arccos ha1 z).mp h1).2.1
    have hz2 : 0 < -z.2 := ((wedge_iff_arccos hb1 (z.1, -z.2)).mp h2).2.1
    linarith
  rw [measure_union hdisj (measurableSet_reflectedWedge hb1),
    volume_wedge hr0 hr1 ha0 ha1, volume_reflectedWedge hr0 hr1 hb0 hb1,
    ← ENNReal.ofReal_add (F_nonneg hr0 hr1 ha0) (F_nonneg hr0 hr1 hb0)]

lemma volume_otherDisk : volume DiskOtherPieces.disk = ENNReal.ofReal π := by
  have heq : DiskOtherPieces.disk =
      (DiskWedge.wedge 0 π ∪ DiskWedge.reflectedWedge 0 π) ∪
        {p : ℝ × ℝ | p.2 = 0 ∧ p.1 ^ 2 ≤ 1} := by
    ext p
    simp only [DiskOtherPieces.disk, mem_union, mem_ofPred_eq]
    constructor
    · intro hp
      rcases lt_trichotomy p.2 0 with hlt | heq0 | hgt
      · left; right
        rw [DiskWedge.reflectedWedge, mem_preimage, wedge_iff_arccos le_rfl]
        refine ⟨by simpa using hp, by linarith, ?_⟩
        apply Real.arccos_lt_pi.mpr
        have hrad_pos : 0 < √((p.1 + 0) ^ 2 + (-p.2) ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1])
        rw [lt_div_iff₀ hrad_pos]
        have hsq : √((p.1 + 0) ^ 2 + (-p.2) ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
        nlinarith [sq_pos_of_neg hlt]
      · right; exact ⟨heq0, by nlinarith⟩
      · left; left
        rw [wedge_iff_arccos le_rfl]
        refine ⟨hp, hgt, ?_⟩
        apply Real.arccos_lt_pi.mpr
        have hrad_pos : 0 < √((p.1 + 0) ^ 2 + p.2 ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1])
        rw [lt_div_iff₀ hrad_pos]
        have hsq : √((p.1 + 0) ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
        nlinarith [sq_pos_of_pos hgt]
    · rintro ((h1 | h2) | ⟨h0, hle⟩)
      · exact h1.1
      · simpa using h2.1
      · nlinarith
  have hnull : volume {p : ℝ × ℝ | p.2 = 0 ∧ p.1 ^ 2 ≤ 1} = 0 :=
    measure_mono_null (fun _ hp => hp.1) volume_y_eq_zero
  rw [heq, measure_union_eq_of_null hnull]
  have hdisj : Disjoint (DiskWedge.wedge 0 π) (DiskWedge.reflectedWedge 0 π) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    have hz1 : 0 < z.2 := ((wedge_iff_arccos le_rfl z).mp h1).2.1
    have hz2 : 0 < -z.2 := ((wedge_iff_arccos le_rfl (z.1, -z.2)).mp h2).2.1
    linarith
  rw [measure_union hdisj (measurableSet_reflectedWedge le_rfl),
    volume_wedge le_rfl zero_lt_one (le_of_lt Real.pi_pos) le_rfl,
    volume_reflectedWedge le_rfl zero_lt_one (le_of_lt Real.pi_pos) le_rfl,
    F_pi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

lemma wedge_mono {r a b : ℝ} (hab : a ≤ b) :
    DiskWedge.wedge r a ⊆ DiskWedge.wedge r b := by
  rintro z ⟨hdisk, ρ, hρ, u, ⟨hu0, hua⟩, hz⟩
  exact ⟨hdisk, ρ, hρ, u, ⟨hu0, lt_of_lt_of_le hua hab⟩, hz⟩

lemma inwardWedge_subset_disk (r a b : ℝ) :
    DiskWedge.inwardWedge r a b ⊆ DiskOtherPieces.disk := by
  rintro z ((h1 | h2) | h3)
  · exact h1.1
  · simpa [DiskOtherPieces.disk] using h2.1
  · simp only [DiskOtherPieces.disk, mem_ofPred_eq]
    rw [h3.1]; nlinarith [h3.2.2]

lemma part2 (r a b : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < π) :
    DiskAnswer.realizesCut r a b ↔ DiskCDF.F r a + DiskCDF.F r b < π / 2 := by
  have ha1 : a < π := by linarith
  have hb1 : b < π := by linarith
  have hpb0 : 0 < π - b := by linarith
  have hpa0 : 0 < π - a := by linarith
  have hpb1 : π - b < π := by linarith
  have hpa1 : π - a < π := by linarith
  have hapb : a < π - b := by linarith
  have hbpa : b < π - a := by linarith
  have hsm := strictMono_F hr0 hr1
  have hA1 : volume.real (DiskWedge.inwardWedge r a b) = DiskCDF.F r a + DiskCDF.F r b := by
    rw [Measure.real, volume_inwardWedge hr0 hr1 (le_of_lt ha0) (le_of_lt ha1)
      (le_of_lt hb0) (le_of_lt hb1)]
    exact ENNReal.toReal_ofReal (add_nonneg (F_nonneg hr0 hr1 (le_of_lt ha0))
      (F_nonneg hr0 hr1 (le_of_lt hb0)))
  have hA2 : volume.real (DiskOtherPieces.upperPiece r a b) =
      DiskCDF.F r (π - b) - DiskCDF.F r a := by
    rw [Measure.real, DiskOtherPieces.upperPiece,
      measure_sdiff (wedge_mono (le_of_lt hapb)) (measurableSet_wedge (le_of_lt ha1)).nullMeasurableSet
        (by rw [volume_wedge hr0 hr1 (le_of_lt ha0) (le_of_lt ha1)]; exact ENNReal.ofReal_ne_top),
      volume_wedge hr0 hr1 (le_of_lt hpb0) (le_of_lt hpb1),
      volume_wedge hr0 hr1 (le_of_lt ha0) (le_of_lt ha1),
      ← ENNReal.ofReal_sub _ (F_nonneg hr0 hr1 (le_of_lt ha0))]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hsm hapb)))
  have hA3 : volume.real (DiskOtherPieces.lowerPiece r a b) =
      DiskCDF.F r (π - a) - DiskCDF.F r b := by
    have hsub : DiskWedge.reflectedWedge r b ⊆ DiskWedge.reflectedWedge r (π - a) :=
      preimage_mono (wedge_mono (le_of_lt hbpa))
    rw [Measure.real, DiskOtherPieces.lowerPiece,
      measure_sdiff hsub (measurableSet_reflectedWedge (le_of_lt hb1)).nullMeasurableSet
        (by rw [volume_reflectedWedge hr0 hr1 (le_of_lt hb0) (le_of_lt hb1)]; exact ENNReal.ofReal_ne_top),
      volume_reflectedWedge hr0 hr1 (le_of_lt hpa0) (le_of_lt hpa1),
      volume_reflectedWedge hr0 hr1 (le_of_lt hb0) (le_of_lt hb1),
      ← ENNReal.ofReal_sub _ (F_nonneg hr0 hr1 (le_of_lt hb0))]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hsm hbpa)))
  have hA4 : volume.real (DiskOtherPieces.oppositePiece r a b) =
      π - (DiskCDF.F r (π - b) + DiskCDF.F r (π - a)) := by
    rw [Measure.real, DiskOtherPieces.oppositePiece,
      measure_sdiff (inwardWedge_subset_disk r (π - b) (π - a))
        (measurableSet_inwardWedge (le_of_lt hpb1) (le_of_lt hpa1)).nullMeasurableSet
        (by rw [volume_inwardWedge hr0 hr1 (le_of_lt hpb0) (le_of_lt hpb1)
              (le_of_lt hpa0) (le_of_lt hpa1)]; exact ENNReal.ofReal_ne_top),
      volume_otherDisk,
      volume_inwardWedge hr0 hr1 (le_of_lt hpb0) (le_of_lt hpb1) (le_of_lt hpa0) (le_of_lt hpa1),
      ← ENNReal.ofReal_sub _ (add_nonneg (F_nonneg hr0 hr1 (le_of_lt hpb0))
        (F_nonneg hr0 hr1 (le_of_lt hpa0)))]
    have hlt1 : DiskCDF.F r (π - b) < π / 2 := by rw [← F_pi r]; exact hsm hpb1
    have hlt2 : DiskCDF.F r (π - a) < π / 2 := by rw [← F_pi r]; exact hsm hpa1
    exact ENNReal.toReal_ofReal (by linarith)
  rw [DiskAnswer.realizesCut, hA1, hA2, hA3, hA4, part1]
  have hFa_pos : 0 < DiskCDF.F r a := by rw [← F_zero r]; exact hsm ha0
  have hFb_pos : 0 < DiskCDF.F r b := by rw [← F_zero r]; exact hsm hb0
  have hFpb_lt : DiskCDF.F r (π - b) < π / 2 := by rw [← F_pi r]; exact hsm hpb1
  have hFpa_lt : DiskCDF.F r (π - a) < π / 2 := by rw [← F_pi r]; exact hsm hpa1
  have hFa_lt_Fpb : DiskCDF.F r a < DiskCDF.F r (π - b) := hsm hapb
  have hFb_lt_Fpa : DiskCDF.F r b < DiskCDF.F r (π - a) := hsm hbpa
  have hcap_a : 0 ≤ DiskCDF.cap (r * sin a) :=
    cap_nonneg (mul_nonneg hr0 (le_of_lt (Real.sin_pos_of_pos_of_lt_pi ha0 ha1)))
  have hcap_b : 0 ≤ DiskCDF.cap (r * sin b) :=
    cap_nonneg (mul_nonneg hr0 (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hb0 hb1)))
  have hsym_a := F_pi_sub r a
  have hsym_b := F_pi_sub r b
  constructor
  · intro h; linarith
  · intro hlt
    refine ⟨by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 3: Radial law -/

lemma disk_one_eq_otherDisk : DiskRadialLaw.disk 1 = DiskOtherPieces.disk := by
  ext z
  simp only [DiskRadialLaw.disk, DiskRadialLaw.radius, DiskOtherPieces.disk, mem_preimage, mem_Iic,
    mem_ofPred_eq]
  rw [Real.sqrt_le_one]

lemma volume_radialDisk {r : ℝ} (hr : 0 ≤ r) :
    volume (DiskRadialLaw.disk r) = ENNReal.ofReal (π * r ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have h0 : DiskRadialLaw.disk 0 = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [DiskRadialLaw.disk, DiskRadialLaw.radius, mem_preimage, mem_Iic, mem_singleton_iff,
        Prod.mk.injEq]
      rw [Real.sqrt_le_left (le_refl 0)]
      constructor
      · intro h; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl, rfl⟩; norm_num
    rw [h0, measure_singleton]; simp
  · have himg : DiskRadialLaw.disk r = r • DiskOtherPieces.disk := by
      ext ⟨x, y⟩
      simp only [DiskRadialLaw.disk, DiskRadialLaw.radius, DiskOtherPieces.disk, mem_preimage,
        mem_Iic, Set.mem_smul_set, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, Prod.exists,
        Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨x / r, y / r, ?_, by field_simp [ne_of_gt hrpos], by field_simp [ne_of_gt hrpos]⟩
        rw [Real.sqrt_le_left (le_of_lt hrpos)] at h
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hrpos
        rw [div_pow, div_pow, ← add_div, div_le_one hr2]
        exact h
      · rintro ⟨u, v, huv, rfl, rfl⟩
        rw [Real.sqrt_le_left (le_of_lt hrpos)]
        nlinarith [sq_nonneg r]
    rw [himg, Measure.addHaar_smul volume r DiskOtherPieces.disk, volume_otherDisk]
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    rw [hfr, abs_pow, abs_of_pos hrpos, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

lemma measurable_radius : Measurable DiskRadialLaw.radius := by
  unfold DiskRadialLaw.radius
  fun_prop

instance isProbabilityMeasure_areaLaw : IsProbabilityMeasure DiskRadialLaw.areaLaw := by
  constructor
  rw [DiskRadialLaw.areaLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, disk_one_eq_otherDisk, volume_otherDisk,
    ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top]

lemma part3 :
    Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw =
      Measure.map Real.sqrt (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw) :=
    Measure.isFiniteMeasure_map DiskRadialLaw.areaLaw DiskRadialLaw.radius
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply measurable_radius measurableSet_Iic,
    Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic]
  rw [DiskRadialLaw.areaLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_radius measurableSet_Iic),
    Measure.restrict_apply (Real.continuous_sqrt.measurable measurableSet_Iic)]
  by_cases ht0 : t < 0
  · have h1 : DiskRadialLaw.radius ⁻¹' Iic t = ∅ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (Real.sqrt_nonneg _)
    have h2 : Real.sqrt ⁻¹' Iic t = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (Real.sqrt_nonneg _)
    rw [h1, h2, empty_inter, empty_inter, measure_empty, mul_zero, measure_empty]
  · push Not at ht0
    by_cases ht1 : t < 1
    · have h1 : DiskRadialLaw.radius ⁻¹' Iic t ∩ DiskRadialLaw.disk 1 = DiskRadialLaw.disk t := by
        ext z
        simp only [DiskRadialLaw.disk, mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h => h.1, fun h => ⟨h, le_trans h (le_of_lt ht1)⟩⟩
      have h2 : Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 (t ^ 2) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨hx, hx0, _⟩
          exact ⟨hx0, (Real.sqrt_le_left ht0).mp hx⟩
        · rintro ⟨hx0, hxt⟩
          exact ⟨(Real.sqrt_le_left ht0).mpr hxt, hx0, lt_of_le_of_lt hxt (by nlinarith)⟩
      rw [h1, h2, volume_radialDisk ht0, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]
    · push Not at ht1
      have h1 : DiskRadialLaw.radius ⁻¹' Iic t ∩ DiskRadialLaw.disk 1 = DiskRadialLaw.disk 1 := by
        ext z
        simp only [DiskRadialLaw.disk, mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h => h.2, fun h => ⟨le_trans h ht1, h⟩⟩
      have h2 : Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
        exact ⟨fun h => h.2, fun ⟨hx0, hx1⟩ =>
          ⟨le_trans (Real.sqrt_le_one.mpr (le_of_lt hx1)) ht1, hx0, hx1⟩⟩
      rw [h1, h2, disk_one_eq_otherDisk, volume_otherDisk, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top]

/-! ### Part 4: Rotation invariance -/

lemma part4 (shift : ℝ × ℝ → UnitAddCircle) (hshift : Measurable shift) :
    let U := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    MeasurePreserving
      (fun z : (ℝ × ℝ) × ℝ × ℝ =>
        (DiskRadialLaw.radius z.1, shift z.1 + (z.2.1 : UnitAddCircle), shift z.1 + (z.2.2 : UnitAddCircle)))
      (DiskRadialLaw.areaLaw.prod (U.prod U))
      ((Measure.map Real.sqrt U).prod (volume.prod volume)) := by
  intro U
  have : IsFiniteMeasure U := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (Measure.map Real.sqrt U) :=
    Measure.isFiniteMeasure_map U Real.sqrt
  have hU_eq : U = (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hmk : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) U volume := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
    rw [zero_add] at h
    rwa [← hU_eq] at h
  have hsh : ∀ c : UnitAddCircle,
      MeasurePreserving (fun q : ℝ × ℝ => (c + (q.1 : UnitAddCircle), c + (q.2 : UnitAddCircle)))
        (U.prod U) (volume.prod volume) := fun c =>
    ((measurePreserving_add_left volume c).comp hmk).prod
      ((measurePreserving_add_left volume c).comp hmk)
  set Φ : (ℝ × ℝ) × ℝ × ℝ → ℝ × UnitAddCircle × UnitAddCircle :=
    fun z => (DiskRadialLaw.radius z.1, shift z.1 + (z.2.1 : UnitAddCircle),
      shift z.1 + (z.2.2 : UnitAddCircle))
  have hΦ_meas : Measurable Φ := by
    refine Measurable.prodMk (measurable_radius.comp measurable_fst) (Measurable.prodMk ?_ ?_)
    · exact (hshift.comp measurable_fst).add
        ((QuotientAddGroup.continuous_mk.measurable).comp (measurable_fst.comp measurable_snd))
    · exact (hshift.comp measurable_fst).add
        ((QuotientAddGroup.continuous_mk.measurable).comp (measurable_snd.comp measurable_snd))
  refine ⟨hΦ_meas, ?_⟩
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hΦ_meas hS, Measure.prod_apply (hΦ_meas hS), Measure.prod_apply hS]
  have hstep : ∀ p : ℝ × ℝ,
      (U.prod U) (Prod.mk p ⁻¹' (Φ ⁻¹' S)) =
        (volume.prod volume) (Prod.mk (DiskRadialLaw.radius p) ⁻¹' S) := by
    intro p
    have hpre : Prod.mk p ⁻¹' (Φ ⁻¹' S) =
        (fun q : ℝ × ℝ => (shift p + (q.1 : UnitAddCircle), shift p + (q.2 : UnitAddCircle))) ⁻¹'
          (Prod.mk (DiskRadialLaw.radius p) ⁻¹' S) := rfl
    rw [hpre, (hsh (shift p)).measure_preimage (hS.preimage measurable_prodMk_left).nullMeasurableSet]
  simp_rw [hstep]
  rw [← part3, lintegral_map (measurable_measure_prodMk_left hS) measurable_radius]

/-! ### Part 5: Integral formula and strict inequality -/

def goodSet (f : ℝ → ℝ) : Set DiskModel.Sample :=
  {z | z ∈ DiskModel.cube ∧
    DiskCDF.F (f z.1) (π * z.2.1) + DiskCDF.F (f z.1) (π * z.2.2) < π / 2}

lemma measurableSet_cube : MeasurableSet DiskModel.cube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

lemma measurableSet_goodSet {f : ℝ → ℝ} (hf : Measurable f) : MeasurableSet (goodSet f) := by
  have heq : goodSet f = DiskModel.cube ∩
      {z : DiskModel.Sample | DiskCDF.F (f z.1) (π * z.2.1) + DiskCDF.F (f z.1) (π * z.2.2) < π / 2} := rfl
  rw [heq]
  refine measurableSet_cube.inter (measurableSet_lt ?_ measurable_const)
  have h1 : Measurable (fun z : DiskModel.Sample => DiskCDF.F (f z.1) (π * z.2.1)) :=
    continuous_F_uncurry.measurable.comp
      ((hf.comp measurable_fst).prodMk (measurable_const.mul (measurable_fst.comp measurable_snd)))
  have h2 : Measurable (fun z : DiskModel.Sample => DiskCDF.F (f z.1) (π * z.2.2)) :=
    continuous_F_uncurry.measurable.comp
      ((hf.comp measurable_fst).prodMk (measurable_const.mul (measurable_snd.comp measurable_snd)))
  exact h1.add h2

lemma sum_lt_one_of_F_add_lt {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hF : DiskCDF.F r (π * x) + DiskCDF.F r (π * y) < π / 2) : x + y < 1 := by
  by_contra hge
  push Not at hge
  have hle : π - π * x ≤ π * y := by nlinarith [Real.pi_pos]
  have hmono : DiskCDF.F r (π - π * x) ≤ DiskCDF.F r (π * y) :=
    (strictMono_F hr0 hr1).monotone hle
  have hsym := F_pi_sub r (π * x)
  have hsin : 0 < sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [hx.2, Real.pi_pos])
  have hcap : 0 ≤ DiskCDF.cap (r * sin (π * x)) := cap_nonneg (mul_nonneg hr0 (le_of_lt hsin))
  linarith

lemma measurePreserving_swap3 :
    MeasurePreserving (fun z : DiskModel.Sample => (z.1, z.2.2, z.2.1)) volume volume :=
  (MeasurePreserving.id volume).prod Measure.measurePreserving_swap

lemma measurePreserving_psi :
    MeasurePreserving (fun z : DiskModel.Sample => (z.1, 1 - z.2.2, z.2.1)) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, p.2)) volume volume :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (fun p : ℝ × ℝ => (1 - p.2, p.1)) volume volume :=
    h1.comp Measure.measurePreserving_swap
  exact (MeasurePreserving.id volume).prod h2

lemma chance_eq_two_mul_goodSet {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u ∧ f u < 1) :
    DiskAnswer.chance f = 2 * volume.real (goodSet f) := by
  set E₁ : Set DiskModel.Sample := {z | z ∈ DiskAnswer.physicalEvent f ∧ z.2.1 < z.2.2}
  set E₂ : Set DiskModel.Sample := {z | z ∈ DiskAnswer.physicalEvent f ∧ z.2.2 < z.2.1}
  have hunion : DiskAnswer.physicalEvent f = E₁ ∪ E₂ := by
    ext z
    simp only [E₁, E₂, mem_union, mem_ofPred_eq]
    constructor
    · intro hz
      rcases lt_or_gt_of_ne hz.2.1 with hlt | hgt
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hgt⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro z h1 h2; linarith [h1.2, h2.2]
  have hpsi_pre : (fun z : DiskModel.Sample => (z.1, 1 - z.2.2, z.2.1)) ⁻¹' goodSet f = E₁ := by
    ext ⟨u, s, t⟩
    simp only [mem_preimage, goodSet, E₁, DiskAnswer.physicalEvent, DiskModel.cube, mem_prod,
      mem_Ioo, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hu, ⟨ht1, ht0⟩, hs⟩, hF⟩
      have hst : s < t := by
        have hsum := sum_lt_one_of_F_add_lt (hf01 u hu).1 (hf01 u hu).2 ⟨ht1, ht0⟩ hF
        linarith
      have hmax : max s t = t := max_eq_right (le_of_lt hst)
      have hmin : min s t = s := min_eq_left (le_of_lt hst)
      refine ⟨⟨⟨hu, hs, by linarith, by linarith⟩, ne_of_lt hst, ?_⟩, hst⟩
      rw [hmax, hmin]
      exact (part2 (f u) (π * (1 - t)) (π * s) (hf01 u hu).1 (hf01 u hu).2
        (mul_pos Real.pi_pos ht1) (mul_pos Real.pi_pos hs.1)
        (by nlinarith [Real.pi_pos])).mpr hF
    · rintro ⟨⟨⟨hu, hs, ht⟩, _, hcut⟩, hst⟩
      have hmax : max s t = t := max_eq_right (le_of_lt hst)
      have hmin : min s t = s := min_eq_left (le_of_lt hst)
      rw [hmax, hmin] at hcut
      refine ⟨⟨hu, ⟨by linarith, by linarith⟩, hs⟩, ?_⟩
      exact (part2 (f u) (π * (1 - t)) (π * s) (hf01 u hu).1 (hf01 u hu).2
        (mul_pos Real.pi_pos (by linarith)) (mul_pos Real.pi_pos hs.1)
        (by nlinarith [Real.pi_pos])).mp hcut
  have hswap_pre : (fun z : DiskModel.Sample => (z.1, z.2.2, z.2.1)) ⁻¹' E₁ = E₂ := by
    ext ⟨u, s, t⟩
    simp only [mem_preimage, E₁, E₂, DiskAnswer.physicalEvent, DiskModel.cube, mem_prod, mem_Ioo,
      mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hu, ht, hs⟩, hne, hcut⟩, hts⟩
      rw [max_comm, min_comm] at hcut
      exact ⟨⟨⟨hu, hs, ht⟩, hne.symm, hcut⟩, hts⟩
    · rintro ⟨⟨⟨hu, hs, ht⟩, hne, hcut⟩, hts⟩
      rw [max_comm, min_comm]
      exact ⟨⟨⟨hu, ht, hs⟩, hne.symm, hcut⟩, hts⟩
  have hE₁_meas : MeasurableSet E₁ := by
    rw [← hpsi_pre]
    exact (measurableSet_goodSet hf).preimage (by fun_prop)
  have hE₂_meas : MeasurableSet E₂ := by
    rw [← hswap_pre]
    exact hE₁_meas.preimage (by fun_prop)
  have hvol1 : volume E₁ = volume (goodSet f) := by
    rw [← hpsi_pre]
    exact measurePreserving_psi.measure_preimage (measurableSet_goodSet hf).nullMeasurableSet
  have hvol2 : volume E₂ = volume E₁ := by
    rw [← hswap_pre]
    exact measurePreserving_swap3.measure_preimage hE₁_meas.nullMeasurableSet
  have hfin : volume (goodSet f) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun z hz => hz.1))
    rw [DiskModel.cube, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    simp
  rw [DiskAnswer.chance, Measure.real, Measure.real, hunion, measure_union hdisj hE₂_meas,
    hvol2, hvol1, ENNReal.toReal_add hfin hfin]
  ring

lemma two_mul_goodSet_eq_integralValue {f : ℝ → ℝ} (hf : Measurable f) :
    2 * volume.real (goodSet f) = DiskAnswer.integralValue f := by
  unfold DiskAnswer.integralValue
  congr 1
  set P : DiskModel.Sample → Prop :=
    fun z => DiskCDF.F (f z.1) (π * z.2.1) + DiskCDF.F (f z.1) (π * z.2.2) < π / 2
  set g : DiskModel.Sample → ℝ := fun z => if P z then 1 else 0
  have hS_meas : MeasurableSet {z | P z} := by
    refine measurableSet_lt ?_ measurable_const
    have h1 : Measurable (fun z : DiskModel.Sample => DiskCDF.F (f z.1) (π * z.2.1)) :=
      continuous_F_uncurry.measurable.comp
        ((hf.comp measurable_fst).prodMk (measurable_const.mul (measurable_fst.comp measurable_snd)))
    have h2 : Measurable (fun z : DiskModel.Sample => DiskCDF.F (f z.1) (π * z.2.2)) :=
      continuous_F_uncurry.measurable.comp
        ((hf.comp measurable_fst).prodMk (measurable_const.mul (measurable_snd.comp measurable_snd)))
    exact h1.add h2
  have hg_ind : g = ({z | P z}).indicator (fun _ => (1 : ℝ)) := by
    funext z; simp [g, Set.indicator]
  have hvol_eq : volume.real (goodSet f) = ∫ z in DiskModel.cube, g z := by
    rw [hg_ind, integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, Measure.restrict_apply hS_meas, inter_comm]
    rfl
  rw [hvol_eq]
  set U := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure U := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hcube_rest : (volume : Measure DiskModel.Sample).restrict DiskModel.cube = U.prod (U.prod U) := by
    rw [DiskModel.cube, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hcube_rest]
  have hg_int : Integrable g (U.prod (U.prod U)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun z => ?_)
    · rw [hg_ind]; exact measurable_const.indicator hS_meas
    · dsimp [g]; split_ifs <;> norm_num
  rw [MeasureTheory.integral_prod g hg_int]
  apply integral_congr_ae
  filter_upwards [hg_int.prod_right_ae] with u hu
  exact MeasureTheory.integral_prod (fun p : ℝ × ℝ => g (u, p)) hu

lemma hasDerivAt_F_r {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt (fun t => DiskCDF.F t θ) (sin θ * R r θ) r := by
  have h1 := hasDerivAt_const r (θ / 2)
  have h2 := ((hasDerivAt_pow 2 r).mul_const (sin θ * cos θ)).div_const 2
  have hsin := (hasDerivAt_id r).mul_const (sin θ)
  have hcap := hasDerivAt_cap (abs_r_sin_lt_one hr0 hr1 θ)
  have h3 := hcap.comp r hsin
  have htot := (h1.add h2).add h3
  have hderiv : 0 + (2 : ℕ) * r ^ (2 - 1) * (sin θ * cos θ) / 2 +
      √(1 - (r * sin θ) ^ 2) * (1 * sin θ) = sin θ * R r θ := by
    unfold R; norm_num; ring
  rw [← hderiv]
  exact htot

lemma strictMonoOn_F_r {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    StrictMonoOn (fun r => DiskCDF.F r θ) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact (continuous_F_uncurry.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_F_r (le_of_lt hr.1) hr.2).deriv]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1) (R_pos (le_of_lt hr.1) hr.2 θ)

lemma part5 :
    DiskAnswer.chance Real.sqrt = DiskAnswer.integralValue Real.sqrt ∧
    DiskAnswer.chance id = DiskAnswer.integralValue id ∧
    DiskAnswer.chance Real.sqrt < DiskAnswer.chance id := by
  have hsqrt_01 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ √u ∧ √u < 1 := fun u ⟨h0, h1⟩ =>
    ⟨Real.sqrt_nonneg u, (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  have hid_01 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ id u ∧ id u < 1 := fun u ⟨h0, h1⟩ =>
    ⟨le_of_lt h0, h1⟩
  have hch_sqrt := chance_eq_two_mul_goodSet Real.continuous_sqrt.measurable hsqrt_01
  have hch_id := chance_eq_two_mul_goodSet measurable_id hid_01
  refine ⟨hch_sqrt.trans (two_mul_goodSet_eq_integralValue Real.continuous_sqrt.measurable),
          hch_id.trans (two_mul_goodSet_eq_integralValue measurable_id), ?_⟩
  rw [hch_sqrt, hch_id]
  have hsub : goodSet Real.sqrt ⊆ goodSet id := by
    rintro ⟨u, x, y⟩ ⟨⟨hu, hx, hy⟩, hF⟩
    refine ⟨⟨hu, hx, hy⟩, ?_⟩
    dsimp only [id] at hF ⊢
    have hu_lt : u < √u := by
      have hsq : u ^ 2 < u := by nlinarith [hu.1, hu.2]
      calc u = √(u ^ 2) := (Real.sqrt_sq (le_of_lt hu.1)).symm
        _ < √u := Real.sqrt_lt_sqrt (sq_nonneg u) hsq
    have hFx : DiskCDF.F u (π * x) < DiskCDF.F (√u) (π * x) :=
      strictMonoOn_F_r (mul_pos Real.pi_pos hx.1) (by nlinarith [hx.2, Real.pi_pos])
        ⟨le_of_lt hu.1, le_of_lt hu.2⟩
        ⟨Real.sqrt_nonneg u, le_of_lt (hsqrt_01 u hu).2⟩ hu_lt
    have hFy : DiskCDF.F u (π * y) < DiskCDF.F (√u) (π * y) :=
      strictMonoOn_F_r (mul_pos Real.pi_pos hy.1) (by nlinarith [hy.2, Real.pi_pos])
        ⟨le_of_lt hu.1, le_of_lt hu.2⟩
        ⟨Real.sqrt_nonneg u, le_of_lt (hsqrt_01 u hu).2⟩ hu_lt
    linarith
  set W : Set DiskModel.Sample :=
    {z | z ∈ DiskModel.cube ∧
      DiskCDF.F z.1 (π * z.2.1) + DiskCDF.F z.1 (π * z.2.2) < π / 2 ∧
      π / 2 < DiskCDF.F (√z.1) (π * z.2.1) + DiskCDF.F (√z.1) (π * z.2.2)}
  have hW_sub : W ⊆ goodSet id \ goodSet Real.sqrt := by
    rintro z ⟨hcube, h1, h2⟩
    refine ⟨⟨hcube, h1⟩, ?_⟩
    rintro ⟨_, hbad⟩
    linarith
  have hW_open : IsOpen W := by
    have hcube_open : IsOpen DiskModel.cube :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hc1 : Continuous (fun z : DiskModel.Sample =>
        DiskCDF.F z.1 (π * z.2.1) + DiskCDF.F z.1 (π * z.2.2)) :=
      (continuous_F_uncurry.comp (continuous_fst.prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
      (continuous_F_uncurry.comp (continuous_fst.prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
    have hc2 : Continuous (fun z : DiskModel.Sample =>
        DiskCDF.F (√z.1) (π * z.2.1) + DiskCDF.F (√z.1) (π * z.2.2)) :=
      (continuous_F_uncurry.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
      (continuous_F_uncurry.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
    have heq : W = DiskModel.cube ∩
        ({z | DiskCDF.F z.1 (π * z.2.1) + DiskCDF.F z.1 (π * z.2.2) < π / 2} ∩
         {z | π / 2 < DiskCDF.F (√z.1) (π * z.2.1) + DiskCDF.F (√z.1) (π * z.2.2)}) := rfl
    rw [heq]
    exact hcube_open.inter ((isOpen_lt hc1 continuous_const).inter (isOpen_lt continuous_const hc2))
  have hW_nonempty : W.Nonempty := by
    set h : ℝ → ℝ := fun r => DiskCDF.F r (π / 4)
    have hcont : ContinuousOn h (Icc 0 1) :=
      (continuous_F_uncurry.comp (continuous_id.prodMk continuous_const)).continuousOn
    have h0 : h 0 = π / 8 := by
      dsimp [h, DiskCDF.F]; rw [zero_mul, cap_zero]; ring
    have h1 : h 1 = π / 4 + 1 / 2 := by
      dsimp [h, DiskCDF.F, DiskCDF.cap]
      rw [one_pow, one_mul, one_mul, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq : (√2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq]
      have hsq2 : √(1 - 1 / 2) = √2 / 2 := by
        have hpos : (0 : ℝ) ≤ √2 / 2 := by positivity
        rw [← Real.sqrt_sq hpos, hsq]; norm_num
      rw [hsq2]
      have hmul : √2 / 2 * (√2 / 2) = 1 / 2 := by
        rw [← sq, hsq]
      linarith
    have hmem : π / 4 ∈ Icc (h 0) (h 1) := by
      rw [h0, h1]; constructor <;> linarith [Real.pi_pos]
    rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem with ⟨r₀, ⟨hr0_ge, hr0_le⟩, hr0_eq⟩
    have hr0_pos : 0 < r₀ := by
      refine lt_of_le_of_ne hr0_ge ?_
      intro heq; rw [← heq, h0] at hr0_eq; linarith [Real.pi_pos]
    have hr0_lt1 : r₀ < 1 := by
      refine lt_of_le_of_ne hr0_le ?_
      intro heq; rw [heq, h1] at hr0_eq; linarith
    set u₀ := (r₀ + r₀ ^ 2) / 2
    have hu0_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu0_lt_r0 : u₀ < r₀ := by dsimp [u₀]; nlinarith
    have hr0_sq_lt : r₀ ^ 2 < u₀ := by dsimp [u₀]; nlinarith
    have hu0_lt1 : u₀ < 1 := lt_trans hu0_lt_r0 hr0_lt1
    have hr0_lt_sqrt : r₀ < √u₀ := by
      calc r₀ = √(r₀ ^ 2) := (Real.sqrt_sq (le_of_lt hr0_pos)).symm
        _ < √u₀ := Real.sqrt_lt_sqrt (sq_nonneg r₀) hr0_sq_lt
    have hsm_r := strictMonoOn_F_r (by linarith [Real.pi_pos] : 0 < π / 4)
      (by linarith [Real.pi_pos] : π / 4 < π)
    have hF_u0 : DiskCDF.F u₀ (π / 4) < π / 4 :=
      calc DiskCDF.F u₀ (π / 4) < DiskCDF.F r₀ (π / 4) :=
            hsm_r ⟨le_of_lt hu0_pos, le_of_lt hu0_lt1⟩ ⟨hr0_ge, hr0_le⟩ hu0_lt_r0
        _ = π / 4 := hr0_eq
    have hF_su0 : π / 4 < DiskCDF.F (√u₀) (π / 4) :=
      calc π / 4 = DiskCDF.F r₀ (π / 4) := hr0_eq.symm
        _ < DiskCDF.F (√u₀) (π / 4) :=
            hsm_r ⟨hr0_ge, hr0_le⟩
              ⟨Real.sqrt_nonneg u₀, le_of_lt (hsqrt_01 u₀ ⟨hu0_pos, hu0_lt1⟩).2⟩ hr0_lt_sqrt
    refine ⟨(u₀, 1 / 4, 1 / 4), ⟨⟨⟨hu0_pos, hu0_lt1⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩⟩
    · have hpi4 : π * (1 / 4 : ℝ) = π / 4 := by ring
      rw [hpi4]; linarith
    · have hpi4 : π * (1 / 4 : ℝ) = π / 4 := by ring
      rw [hpi4]; linarith
  have hW_pos : 0 < volume W := hW_open.measure_pos volume hW_nonempty
  have hdiff_pos : 0 < volume (goodSet id \ goodSet Real.sqrt) :=
    lt_of_lt_of_le hW_pos (measure_mono hW_sub)
  have hfin_id : volume (goodSet id) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun z hz => hz.1))
    rw [DiskModel.cube, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    simp
  have hfin_sqrt : volume (goodSet Real.sqrt) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_id (measure_mono hsub)
  have hlt_vol : volume (goodSet Real.sqrt) < volume (goodSet id) := by
    have heq : volume (goodSet id) = volume (goodSet Real.sqrt) + volume (goodSet id \ goodSet Real.sqrt) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_goodSet measurable_id).diff (measurableSet_goodSet Real.continuous_sqrt.measurable)),
        union_sdiff_cancel hsub]
    rw [heq]
    exact ENNReal.lt_add_right hfin_sqrt (ne_of_gt hdiff_pos)
  have hlt_real : volume.real (goodSet Real.sqrt) < volume.real (goodSet id) :=
    ENNReal.toReal_strict_mono hfin_id hlt_vol
  linarith

end OMA.P284119

theorem OMA.solution : type_of% @OMA.S_mo_284119.main := by
  exact ⟨OMA.P284119.part1, OMA.P284119.part2, OMA.P284119.part3, OMA.P284119.part4, OMA.P284119.part5⟩
