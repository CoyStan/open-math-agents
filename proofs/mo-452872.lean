import OMAStatements.S_mo_452872

-- Problem: Spatial smoothness for a nonlocal Kuramoto ODE
-- Upstream: formal-conjectures statements/mo-452872.lean:0 (declaration OMA.S_mo_452872.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace OMA.P452872

abbrev T (d : ℕ) := OMA.S_mo_452872.Torus d
abbrev X (d : ℕ) := C(T d, ℝ)
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev NCLM (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

abbrev NCLE (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A ≃L[ℝ] B

def nfId (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] : NCLM A A :=
  ContinuousLinearMap.id ℝ A

def nfFst (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NCLM (A × B) A :=
  ContinuousLinearMap.fst ℝ A B

def nfSnd (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NCLM (A × B) B :=
  ContinuousLinearMap.snd ℝ A B

noncomputable def proj (d : ℕ) (z : E d) : T d :=
  fun i => (z.ofLp i : AddCircle (1 : ℝ))

/-! ### Module 1: Translation invariance of `interactionBall` and `interaction` -/

lemma mem_interactionBall_iff (d : ℕ) (ε : ℝ) (x y : T d) :
    y ∈ OMA.S_mo_452872.interactionBall d ε x ↔
      y - x ∈ OMA.S_mo_452872.interactionBall d ε 0 := by
  simp only [OMA.S_mo_452872.interactionBall, Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply]
  congr! 2 with i
  have h : dist (y i) (x i) = dist (y i - x i) 0 := by
    simpa [sub_eq_add_neg] using (dist_add_right (y i) (x i) (-x i)).symm
  rw [h]

lemma isClosed_interactionBall (d : ℕ) (ε : ℝ) (x : T d) :
    IsClosed (OMA.S_mo_452872.interactionBall d ε x) := by
  refine isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).dist continuous_const).pow 2

lemma measurableSet_interactionBall (d : ℕ) (ε : ℝ) (x : T d) :
    MeasurableSet (OMA.S_mo_452872.interactionBall d ε x) :=
  (isClosed_interactionBall d ε x).measurableSet

lemma interaction_eq_shifted (d : ℕ) (ε σ : ℝ) (u : OMA.S_mo_452872.State d) (x : T d) :
    OMA.S_mo_452872.interaction d ε σ u x =
      (σ * ε ^ (d + 2))⁻¹ *
        ∫ z in OMA.S_mo_452872.interactionBall d ε 0, Real.sin (u (x + z) - u x) := by
  unfold OMA.S_mo_452872.interaction
  congr 1
  have h1 : ∫ y in OMA.S_mo_452872.interactionBall d ε x, Real.sin (u y - u x) =
      ∫ y, (OMA.S_mo_452872.interactionBall d ε x).indicator (fun y => Real.sin (u y - u x)) y :=
    (integral_indicator (measurableSet_interactionBall d ε x)).symm
  have h2 : ∫ z in OMA.S_mo_452872.interactionBall d ε 0, Real.sin (u (x + z) - u x) =
      ∫ z, (OMA.S_mo_452872.interactionBall d ε 0).indicator (fun z => Real.sin (u (x + z) - u x)) z :=
    (integral_indicator (measurableSet_interactionBall d ε 0)).symm
  rw [h1, h2, ← integral_add_left_eq_self
    (fun y => (OMA.S_mo_452872.interactionBall d ε x).indicator (fun y => Real.sin (u y - u x)) y) x]
  congr 1 with z
  by_cases hz : z ∈ OMA.S_mo_452872.interactionBall d ε 0
  · have hxz : x + z ∈ OMA.S_mo_452872.interactionBall d ε x := by
      rw [mem_interactionBall_iff]; simpa using hz
    simp [hz, hxz]
  · have hxz : x + z ∉ OMA.S_mo_452872.interactionBall d ε x := by
      rw [mem_interactionBall_iff]; simpa using hz
    simp [hz, hxz]

/-! ### Module 2: L¹ Lipschitz bound and uniqueness of `IsSolution` -/

lemma measurePreserving_add_prod (d : ℕ) :
    MeasurePreserving (fun p : T d × T d => (p.1 + p.2, p.2))
      ((volume : Measure (T d)).prod volume) ((volume : Measure (T d)).prod volume) := by
  have hmeas : Measurable (fun p : T d × T d => (p.1 + p.2, p.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hmeas (hs.prod ht)]
  rw [Measure.prod_apply_symm (hmeas (hs.prod ht))]
  have hinner : ∀ y : T d,
      volume ((fun x : T d => (x, y)) ⁻¹' ((fun p : T d × T d => (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ => volume s) y := by
    intro y
    by_cases hy : y ∈ t
    · simp only [Set.indicator_of_mem hy]
      have hset : (fun x : T d => (x, y)) ⁻¹'
          ((fun p : T d × T d => (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t)) =
          (fun x : T d => x + y) ⁻¹' s := by
        ext x; simp [hy]
      rw [hset]
      exact (MeasureTheory.measurePreserving_add_right volume y).measure_preimage hs.nullMeasurableSet
    · simp only [Set.indicator_of_notMem hy]
      have hset : (fun x : T d => (x, y)) ⁻¹'
          ((fun p : T d × T d => (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x; simp [hy]
      rw [hset, measure_empty]
  simp_rw [hinner]
  rw [lintegral_indicator ht, setLIntegral_const]

lemma aestronglyMeasurable_comp_add (d : ℕ) {f : T d → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun p : T d × T d => f (p.1 + p.2))
      ((volume : Measure (T d)).prod volume) :=
  (hf.comp_fst (ν := (volume : Measure (T d)))).comp_measurePreserving (measurePreserving_add_prod d)

lemma aestronglyMeasurable_interaction (d : ℕ) (ε σ : ℝ) (u : OMA.S_mo_452872.State d) :
    AEStronglyMeasurable (OMA.S_mo_452872.interaction d ε σ u) volume := by
  have heq : OMA.S_mo_452872.interaction d ε σ u =
      fun x => (σ * ε ^ (d + 2))⁻¹ *
        ∫ z, (OMA.S_mo_452872.interactionBall d ε 0).indicator
          (fun z => Real.sin (u (x + z) - u x)) z := by
    ext x
    rw [interaction_eq_shifted, integral_indicator (measurableSet_interactionBall d ε 0)]
  rw [heq]
  refine AEStronglyMeasurable.const_mul ?_ _
  have hu : AEStronglyMeasurable (u : T d → ℝ) volume := Lp.aestronglyMeasurable u
  have h_add : AEStronglyMeasurable (fun p : T d × T d => u (p.1 + p.2))
      ((volume : Measure (T d)).prod volume) :=
    aestronglyMeasurable_comp_add d hu
  have h_fst : AEStronglyMeasurable (fun p : T d × T d => u p.1)
      ((volume : Measure (T d)).prod volume) :=
    hu.comp_fst (ν := (volume : Measure (T d)))
  have h_sin : AEStronglyMeasurable (fun p : T d × T d => Real.sin (u (p.1 + p.2) - u p.1))
      ((volume : Measure (T d)).prod volume) :=
    Real.continuous_sin.comp_aestronglyMeasurable (h_add.sub h_fst)
  have h_ind : AEStronglyMeasurable
      (Function.uncurry fun x z : T d =>
        (OMA.S_mo_452872.interactionBall d ε 0).indicator
          (fun z => Real.sin (u (x + z) - u x)) z)
      ((volume : Measure (T d)).prod (volume : Measure (T d))) := by
    have hset : MeasurableSet ((Set.univ : Set (T d)) ×ˢ OMA.S_mo_452872.interactionBall d ε 0) :=
      MeasurableSet.univ.prod (measurableSet_interactionBall d ε 0)
    have hEq : (Function.uncurry fun x z : T d =>
        (OMA.S_mo_452872.interactionBall d ε 0).indicator
          (fun z => Real.sin (u (x + z) - u x)) z) =
      (Set.univ ×ˢ OMA.S_mo_452872.interactionBall d ε 0).indicator
        (fun p : T d × T d => Real.sin (u (p.1 + p.2) - u p.1)) := by
      ext ⟨x, z⟩
      by_cases hz : z ∈ OMA.S_mo_452872.interactionBall d ε 0 <;> simp [hz]
    rw [hEq]
    exact h_sin.indicator hset
  exact h_ind.integral_prod_right'

lemma integrableOn_sin_shift (d : ℕ) (ε : ℝ) (u : OMA.S_mo_452872.State d) (x : T d) :
    IntegrableOn (fun z => Real.sin (u (x + z) - u x))
      (OMA.S_mo_452872.interactionBall d ε 0) volume := by
  have hm : AEStronglyMeasurable (fun z => Real.sin (u (x + z) - u x))
      (volume.restrict (OMA.S_mo_452872.interactionBall d ε 0)) :=
    (Real.continuous_sin.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable u).comp_measurePreserving
        (MeasureTheory.measurePreserving_add_left volume x)).sub
        aestronglyMeasurable_const)).mono_measure Measure.restrict_le_self
  exact (MemLp.of_bound hm 1 (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrable le_rfl

lemma memLp_interaction (d : ℕ) (ε σ : ℝ) (u : OMA.S_mo_452872.State d) :
    MemLp (OMA.S_mo_452872.interaction d ε σ u) 1 volume := by
  refine MemLp.of_bound (aestronglyMeasurable_interaction d ε σ u)
    (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [interaction_eq_shifted, Real.norm_eq_abs, abs_mul]
  gcongr
  calc |∫ z in OMA.S_mo_452872.interactionBall d ε 0, Real.sin (u (x + z) - u x)|
      = ‖∫ z in OMA.S_mo_452872.interactionBall d ε 0, Real.sin (u (x + z) - u x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in OMA.S_mo_452872.interactionBall d ε 0, ‖Real.sin (u (x + z) - u x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in OMA.S_mo_452872.interactionBall d ε 0, (1 : ℝ) := by
        refine setIntegral_mono_on (integrableOn_sin_shift d ε u x).norm
          (integrableOn_const (hs := measure_ne_top _ _))
          (measurableSet_interactionBall d ε 0) (fun z _ => ?_)
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    _ = (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal := by
        simp [Measure.real]

noncomputable def interactionLp (d : ℕ) (ε σ : ℝ) (u : OMA.S_mo_452872.State d) :
    OMA.S_mo_452872.State d :=
  (memLp_interaction d ε σ u).toLp (OMA.S_mo_452872.interaction d ε σ u)

noncomputable def lipConst (d : ℕ) (ε σ : ℝ) : ℝ≥0 :=
  ⟨2 * |(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal,
    by positivity⟩

lemma lipschitzWith_interactionLp (d : ℕ) (ε σ : ℝ) :
    LipschitzWith (lipConst d ε σ) (interactionLp d ε σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u₁ u₂
  have h_dist : dist (interactionLp d ε σ u₁) (interactionLp d ε σ u₂) =
      (∫⁻ x, ‖OMA.S_mo_452872.interaction d ε σ u₁ x -
        OMA.S_mo_452872.interaction d ε σ u₂ x‖ₑ).toReal := by
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (interactionLp d ε σ u₁) (interactionLp d ε σ u₂),
      (memLp_interaction d ε σ u₁).coeFn_toLp,
      (memLp_interaction d ε σ u₂).coeFn_toLp] with x hsub h1 h2
    rw [hsub, Pi.sub_apply]
    change ‖(interactionLp d ε σ u₁ : T d → ℝ) x - (interactionLp d ε σ u₂ : T d → ℝ) x‖ₑ = _
    rw [interactionLp, interactionLp, h1, h2]
  have h_u : dist u₁ u₂ = (∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ).toReal := by
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₂] with x hsub
    rw [hsub, Pi.sub_apply]
  set c := |(σ * ε ^ (d + 2))⁻¹|
  set B := OMA.S_mo_452872.interactionBall d ε 0
  have h_ptwise : ∀ x : T d,
      ‖OMA.S_mo_452872.interaction d ε σ u₁ x - OMA.S_mo_452872.interaction d ε σ u₂ x‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ z in B, (‖u₁ (x + z) - u₂ (x + z)‖ₑ + ‖u₁ x - u₂ x‖ₑ) := by
    intro x
    rw [interaction_eq_shifted, interaction_eq_shifted, ← mul_sub]
    rw [← integral_sub (integrableOn_sin_shift d ε u₁ x) (integrableOn_sin_shift d ε u₂ x),
      enorm_mul]
    have hc : ‖(σ * ε ^ (d + 2))⁻¹‖ₑ = ENNReal.ofReal c := by
      rw [Real.enorm_eq_ofReal_abs]
    rw [hc]
    gcongr
    calc ‖∫ z in B, (Real.sin (u₁ (x + z) - u₁ x) - Real.sin (u₂ (x + z) - u₂ x))‖ₑ
        ≤ ∫⁻ z in B, ‖Real.sin (u₁ (x + z) - u₁ x) - Real.sin (u₂ (x + z) - u₂ x)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z in B, (‖u₁ (x + z) - u₂ (x + z)‖ₑ + ‖u₁ x - u₂ x‖ₑ) := by
          refine lintegral_mono fun z => ?_
          have hsin : |Real.sin (u₁ (x + z) - u₁ x) - Real.sin (u₂ (x + z) - u₂ x)| ≤
              |u₁ (x + z) - u₂ (x + z)| + |u₁ x - u₂ x| := by
            calc |Real.sin (u₁ (x + z) - u₁ x) - Real.sin (u₂ (x + z) - u₂ x)|
                ≤ |(u₁ (x + z) - u₁ x) - (u₂ (x + z) - u₂ x)| := Real.abs_sin_sub_sin_le _ _
              _ = |(u₁ (x + z) - u₂ (x + z)) - (u₁ x - u₂ x)| := by ring_nf
              _ ≤ |u₁ (x + z) - u₂ (x + z)| + |u₁ x - u₂ x| := abs_sub _ _
          simp only [Real.enorm_eq_ofReal_abs]
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hsin
  have h_ae1 : AEMeasurable (fun p : T d × T d => ‖u₁ (p.1 + p.2) - u₂ (p.1 + p.2)‖ₑ)
      ((volume : Measure (T d)).prod (volume.restrict B)) := by
    have hsub := ((aestronglyMeasurable_comp_add d (Lp.aestronglyMeasurable u₁)).sub
      (aestronglyMeasurable_comp_add d (Lp.aestronglyMeasurable u₂))).enorm
    exact hsub.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h_ae2 : AEMeasurable (fun p : T d × T d => ‖u₁ p.1 - u₂ p.1‖ₑ)
      ((volume : Measure (T d)).prod (volume.restrict B)) :=
    (((Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂)).comp_fst
      (ν := (volume : Measure (T d)).restrict B)).enorm
  have h_lint : ∫⁻ x, ‖OMA.S_mo_452872.interaction d ε σ u₁ x -
      OMA.S_mo_452872.interaction d ε σ u₂ x‖ₑ ≤
      (2 * ENNReal.ofReal c * volume B) * ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ := by
    calc ∫⁻ x, ‖OMA.S_mo_452872.interaction d ε σ u₁ x -
            OMA.S_mo_452872.interaction d ε σ u₂ x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal c * ∫⁻ z in B, (‖u₁ (x + z) - u₂ (x + z)‖ₑ + ‖u₁ x - u₂ x‖ₑ) :=
          lintegral_mono h_ptwise
      _ = ENNReal.ofReal c *
            ∫⁻ x, ∫⁻ z in B, (‖u₁ (x + z) - u₂ (x + z)‖ₑ + ‖u₁ x - u₂ x‖ₑ) :=
          lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal c *
            ∫⁻ z in B, ∫⁻ x, (‖u₁ (x + z) - u₂ (x + z)‖ₑ + ‖u₁ x - u₂ x‖ₑ) := by
          rw [lintegral_lintegral_swap (h_ae1.add h_ae2)]
      _ = ENNReal.ofReal c *
            ∫⁻ z in B, (2 * ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ) := by
          congr 1
          refine lintegral_congr fun z => ?_
          have h1 : AEMeasurable (fun x : T d => ‖u₁ (x + z) - u₂ (x + z)‖ₑ) volume :=
            (((Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂)).comp_measurePreserving
              (MeasureTheory.measurePreserving_add_right volume z)).enorm
          rw [lintegral_add_left' h1]
          have hshift : ∫⁻ x : T d, ‖u₁ (x + z) - u₂ (x + z)‖ₑ =
              ∫⁻ x : T d, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ :=
            lintegral_add_right_eq_self (fun x => ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ) z
          rw [hshift, two_mul]
      _ = (2 * ENNReal.ofReal c * volume B) * ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ := by
          rw [setLIntegral_const]
          ring
  have h_fin_u : ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ ≠ ⊤ := by
    have hlt := (Lp.memLp (u₁ - u₂)).eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_enorm] at hlt
    have heq : ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ =
        ∫⁻ x, ‖((u₁ - u₂ : OMA.S_mo_452872.State d) : T d → ℝ) x‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂] with x hsub
      rw [hsub, Pi.sub_apply]
    rw [heq]
    exact hlt.ne
  rw [h_dist, h_u]
  calc (∫⁻ x, ‖OMA.S_mo_452872.interaction d ε σ u₁ x -
          OMA.S_mo_452872.interaction d ε σ u₂ x‖ₑ).toReal
      ≤ ((2 * ENNReal.ofReal c * volume B) *
          ∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ).toReal := by
        refine ENNReal.toReal_mono ?_ h_lint
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
          (measure_ne_top _ _)) h_fin_u
    _ = ↑(lipConst d ε σ) * (∫⁻ x, ‖(u₁ : T d → ℝ) x - (u₂ : T d → ℝ) x‖ₑ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (abs_nonneg _)]
        rfl

lemma isSolution_unique {d : ℕ} {ε σ : ℝ} {u₁ u₂ : ℝ → OMA.S_mo_452872.State d}
    (h₁ : OMA.S_mo_452872.IsSolution d ε σ u₁)
    (h₂ : OMA.S_mo_452872.IsSolution d ε σ u₂)
    (h0 : u₁ 0 = u₂ 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), u₁ t = u₂ t := by
  intro t ht
  have hderiv : ∀ {u : ℝ → OMA.S_mo_452872.State d},
      OMA.S_mo_452872.IsSolution d ε σ u →
      ∀ s ∈ Set.Ico (0 : ℝ) (t + 1),
        HasDerivWithinAt u (interactionLp d ε σ (u s)) (Set.Ici s) s := by
    intro u hu s hs
    obtain ⟨v, hv_deriv, hv_ae⟩ := hu.2 s hs.1
    have hv_eq : v = interactionLp d ε σ (u s) := by
      ext1
      filter_upwards [hv_ae, (memLp_interaction d ε σ (u s)).coeFn_toLp] with x h1 h2
      exact h1.trans h2.symm
    rw [← hv_eq]
    exact hv_deriv.mono (Set.Ici_subset_Ici.mpr hs.1)
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => interactionLp d ε σ) (s := fun _ => Set.univ)
    (K := lipConst d ε σ) (a := 0) (b := t + 1)
    (fun _ _ => (lipschitzWith_interactionLp d ε σ).lipschitzOnWith)
    (h₁.1.mono (fun _ hx => hx.1))
    (hderiv h₁)
    (fun _ _ => Set.mem_univ _)
    (h₂.1.mono (fun _ hx => hx.1))
    (hderiv h₂)
    (fun _ _ => Set.mem_univ _)
    h0
  exact heq ⟨ht, by linarith⟩

/-! ### Module 3: Vector field Φ on C(T d, ℝ) and its analyticity -/

noncomputable def transL (d : ℕ) (z : T d) : X d →L[ℝ] X d :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => f (x + z), f.continuous.comp (continuous_id.add continuous_const)⟩
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
    1
    (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact ContinuousMap.norm_coe_le_norm f (x + z))

lemma transL_apply (d : ℕ) (z : T d) (f : X d) (x : T d) :
    transL d z f x = f (x + z) := rfl

lemma norm_transL_le (d : ℕ) (z : T d) : ‖transL d z‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def diffL (d : ℕ) (z : T d) : X d →L[ℝ] X d :=
  transL d z - ContinuousLinearMap.id ℝ (X d)

lemma diffL_apply (d : ℕ) (z : T d) (f : X d) (x : T d) :
    diffL d z f x = f (x + z) - f x := rfl

lemma norm_diffL_le (d : ℕ) (z : T d) : ‖diffL d z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  calc ‖diffL d z f‖ = ‖transL d z f - f‖ := rfl
    _ ≤ ‖transL d z f‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ 1 * ‖f‖ + ‖f‖ := add_le_add ((transL d z).le_opNorm f |>.trans
        (mul_le_mul_of_nonneg_right (norm_transL_le d z) (norm_nonneg f))) le_rfl
    _ = 2 * ‖f‖ := by ring

lemma continuous_transL_apply (d : ℕ) (f : X d) :
    Continuous (fun z : T d => transL d z f) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖transL d z f - transL d z₀ f‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change dist (f (x + z)) (f (x + z₀)) ≤ ε / 2
    refine (hδf ?_).le
    simpa [dist_add_left] using hz
  linarith

lemma continuous_diffL_apply (d : ℕ) (f : X d) :
    Continuous (fun z : T d => diffL d z f) :=
  (continuous_transL_apply d f).sub continuous_const

noncomputable def evalCLM (d : ℕ) (x : T d) : X d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f x)

noncomputable def sinMap (d : ℕ) (g : X d) : X d :=
  ⟨fun x => Real.sin (g x), Real.continuous_sin.comp g.continuous⟩

lemma lipschitzWith_sinMap (d : ℕ) : LipschitzWith 1 (sinMap d) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ContinuousMap.norm_le _ (dist_nonneg)]
  intro x
  change |Real.sin (f x) - Real.sin (g x)| ≤ dist f g
  exact (Real.abs_sin_sub_sin_le (f x) (g x)).trans (by
    rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (f - g) x)

noncomputable def Phi (d : ℕ) (ε σ : ℝ) (f : X d) : X d :=
  (σ * ε ^ (d + 2))⁻¹ •
    ∫ z in OMA.S_mo_452872.interactionBall d ε 0, sinMap d (diffL d z f)

lemma Phi_apply (d : ℕ) (ε σ : ℝ) (f : X d) (x : T d) :
    Phi d ε σ f x =
      (σ * ε ^ (d + 2))⁻¹ *
        ∫ z in OMA.S_mo_452872.interactionBall d ε 0, Real.sin (f (x + z) - f x) := by
  unfold Phi
  change (σ * ε ^ (d + 2))⁻¹ *
      evalCLM d x (∫ z in OMA.S_mo_452872.interactionBall d ε 0, sinMap d (diffL d z f)) = _
  congr 1
  have hint : IntegrableOn (fun z => sinMap d (diffL d z f))
      (OMA.S_mo_452872.interactionBall d ε 0) volume :=
    ((lipschitzWith_sinMap d).continuous.comp (continuous_diffL_apply d f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
  rw [← (evalCLM d x).integral_comp_comm hint]
  rfl

lemma Phi_transL (d : ℕ) (ε σ : ℝ) (z : T d) (f : X d) :
    Phi d ε σ (transL d z f) = transL d z (Phi d ε σ f) := by
  ext x
  rw [transL_apply, Phi_apply, Phi_apply]
  congr 1
  refine setIntegral_congr_fun (measurableSet_interactionBall d ε 0) fun w _ => ?_
  simp only [transL_apply, add_right_comm]

lemma lipschitzWith_Phi (d : ℕ) (ε σ : ℝ) :
    LipschitzWith (lipConst d ε σ) (Phi d ε σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  set B := OMA.S_mo_452872.interactionBall d ε 0
  have hint1 : IntegrableOn (fun z => sinMap d (diffL d z f)) B volume :=
    (((lipschitzWith_sinMap d).continuous.comp (continuous_diffL_apply d f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint2 : IntegrableOn (fun z => sinMap d (diffL d z g)) B volume :=
    (((lipschitzWith_sinMap d).continuous.comp (continuous_diffL_apply d g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [dist_eq_norm, Phi, Phi, ← smul_sub, ← integral_sub hint1 hint2, norm_smul, Real.norm_eq_abs]
  have h_le : ‖∫ z in B, (sinMap d (diffL d z f) - sinMap d (diffL d z g))‖ ≤
      (volume B).toReal * (2 * ‖f - g‖) := by
    calc ‖∫ z in B, (sinMap d (diffL d z f) - sinMap d (diffL d z g))‖
        ≤ ∫ z in B, ‖sinMap d (diffL d z f) - sinMap d (diffL d z g)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in B, (2 * ‖f - g‖) := by
          refine setIntegral_mono_on (hint1.sub hint2).norm
            (integrableOn_const (hs := measure_ne_top _ _))
            (measurableSet_interactionBall d ε 0) (fun z _ => ?_)
          calc ‖sinMap d (diffL d z f) - sinMap d (diffL d z g)‖
              = dist (sinMap d (diffL d z f)) (sinMap d (diffL d z g)) := (dist_eq_norm _ _).symm
            _ ≤ 1 * dist (diffL d z f) (diffL d z g) := by
                simpa using (lipschitzWith_sinMap d).dist_le_mul (diffL d z f) (diffL d z g)
            _ = ‖diffL d z (f - g)‖ := by rw [one_mul, dist_eq_norm, ← map_sub]
            _ ≤ ‖diffL d z‖ * ‖f - g‖ := (diffL d z).le_opNorm _
            _ ≤ 2 * ‖f - g‖ := by gcongr; exact norm_diffL_le d z
      _ = (volume B).toReal * (2 * ‖f - g‖) := by
          simp [Measure.real, smul_eq_mul]
  calc |(σ * ε ^ (d + 2))⁻¹| * ‖∫ z in B, (sinMap d (diffL d z f) - sinMap d (diffL d z g))‖
      ≤ |(σ * ε ^ (d + 2))⁻¹| * ((volume B).toReal * (2 * ‖f - g‖)) := by gcongr
    _ = ↑(lipConst d ε σ) * dist f g := by
        rw [dist_eq_norm]; change _ = (2 * |(σ * ε ^ (d + 2))⁻¹| * (volume B).toReal) * ‖f - g‖
        ring

/-! #### Power series of `Phi` at 0 with radius ∞ -/

noncomputable def sinCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) else 0

lemma abs_sinCoeff_le (n : ℕ) : |sinCoeff n| ≤ 1 / (n.factorial : ℝ) := by
  unfold sinCoeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  · simp

lemma hasSum_sinCoeff (r : ℝ) : HasSum (fun n => sinCoeff n * r ^ n) (Real.sin r) := by
  have h := Real.hasSum_sin r
  have hcomp : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab; dsimp at hab; omega
  rw [← hcomp.hasSum_iff (f := fun n => sinCoeff n * r ^ n)]
  · convert h using 1
    ext k
    dsimp only [Function.comp_apply, sinCoeff]
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [if_pos hmod, hdiv]
    ring
  · intro n hn
    simp only [Set.mem_range, not_exists] at hn
    have heven : n % 2 ≠ 1 := by
      intro hodd
      exact hn (n / 2) (by omega)
    simp [sinCoeff, heven]

lemma norm_finset_prod_le {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → X d) :
    ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, ContinuousMap.norm_le _ zero_le_one]
      intro x; simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

noncomputable def phiMultilinear (d : ℕ) (ε σ : ℝ) (n : ℕ) :
    MultilinearMap ℝ (fun _ : Fin n => X d) (X d) where
  toFun fs :=
    ((σ * ε ^ (d + 2))⁻¹ * sinCoeff n) •
      ∫ z in OMA.S_mo_452872.interactionBall d ε 0, ∏ i : Fin n, diffL d z (fs i)
  map_update_add' fs i f g := by
    classical
    set B := OMA.S_mo_452872.interactionBall d ε 0
    have hint : ∀ h : X d,
        IntegrableOn (fun z => ∏ j : Fin n, diffL d z (Function.update fs i h j)) B volume := by
      intro h
      refine (continuous_finsetProd _ fun j _ =>
        continuous_diffL_apply d _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn
    rw [← smul_add, ← integral_add (hint f) (hint g)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_interactionBall d ε 0) fun z _ => ?_
    have hupd : ∀ h : X d,
        ∏ j : Fin n, diffL d z (Function.update fs i h j) =
          diffL d z h * ∏ j ∈ Finset.univ.erase i, diffL d z (fs j) := by
      intro h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hupd (f + g), hupd f, hupd g, map_add, add_mul]
  map_update_smul' fs i r f := by
    classical
    set B := OMA.S_mo_452872.interactionBall d ε 0
    rw [smul_comm, ← integral_smul r]
    congr 1
    refine setIntegral_congr_fun (measurableSet_interactionBall d ε 0) fun z _ => ?_
    have hupd : ∀ h : X d,
        ∏ j : Fin n, diffL d z (Function.update fs i h j) =
          diffL d z h * ∏ j ∈ Finset.univ.erase i, diffL d z (fs j) := by
      intro h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hupd (r • f), hupd f, map_smul, smul_mul_assoc]

lemma norm_phiMultilinear_le (d : ℕ) (ε σ : ℝ) (n : ℕ) (fs : Fin n → X d) :
    ‖phiMultilinear d ε σ n fs‖ ≤
      (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal *
        (2 ^ n / (n.factorial : ℝ))) * ∏ i : Fin n, ‖fs i‖ := by
  set B := OMA.S_mo_452872.interactionBall d ε 0
  have hint : IntegrableOn (fun z => ∏ i : Fin n, diffL d z (fs i)) B volume :=
    (continuous_finsetProd _ fun i _ =>
      continuous_diffL_apply d _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
  change ‖((σ * ε ^ (d + 2))⁻¹ * sinCoeff n) • ∫ z in B, ∏ i : Fin n, diffL d z (fs i)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h_int : ‖∫ z in B, ∏ i : Fin n, diffL d z (fs i)‖ ≤
      (volume B).toReal * (2 ^ n * ∏ i : Fin n, ‖fs i‖) := by
    calc ‖∫ z in B, ∏ i : Fin n, diffL d z (fs i)‖
        ≤ ∫ z in B, ‖∏ i : Fin n, diffL d z (fs i)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in B, (2 ^ n * ∏ i : Fin n, ‖fs i‖) := by
          refine setIntegral_mono_on hint.norm
            (integrableOn_const (hs := measure_ne_top _ _))
            (measurableSet_interactionBall d ε 0) (fun z _ => ?_)
          calc ‖∏ i : Fin n, diffL d z (fs i)‖
              ≤ ∏ i : Fin n, ‖diffL d z (fs i)‖ := norm_finset_prod_le _ _
            _ ≤ ∏ i : Fin n, (2 * ‖fs i‖) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                  (fun i _ => ((diffL d z).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (norm_diffL_le d z) (norm_nonneg _)))
            _ = 2 ^ n * ∏ i : Fin n, ‖fs i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (volume B).toReal * (2 ^ n * ∏ i : Fin n, ‖fs i‖) := by
          simp [Measure.real, smul_eq_mul]
  calc |(σ * ε ^ (d + 2))⁻¹| * |sinCoeff n| * ‖∫ z in B, ∏ i : Fin n, diffL d z (fs i)‖
      ≤ |(σ * ε ^ (d + 2))⁻¹| * (1 / (n.factorial : ℝ)) *
          ((volume B).toReal * (2 ^ n * ∏ i : Fin n, ‖fs i‖)) := by
        gcongr
        exact abs_sinCoeff_le n
    _ = |(σ * ε ^ (d + 2))⁻¹| * (volume B).toReal * (2 ^ n / (n.factorial : ℝ)) *
          ∏ i : Fin n, ‖fs i‖ := by ring

noncomputable def phiSeries (d : ℕ) (ε σ : ℝ) : FormalMultilinearSeries ℝ (X d) (X d) :=
  fun n => (phiMultilinear d ε σ n).mkContinuous
    (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal *
      (2 ^ n / (n.factorial : ℝ)))
    (norm_phiMultilinear_le d ε σ n)

lemma norm_phiSeries_le (d : ℕ) (ε σ : ℝ) (n : ℕ) :
    ‖phiSeries d ε σ n‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal *
        (2 ^ n / (n.factorial : ℝ)) :=
  (phiMultilinear d ε σ n).mkContinuous_norm_le (by positivity) (norm_phiMultilinear_le d ε σ n)

lemma phiSeries_radius_eq_top (d : ℕ) (ε σ : ℝ) :
    (phiSeries d ε σ).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  refine (phiSeries d ε σ).le_radius_of_summable_norm ?_
  have hsum : Summable (fun n : ℕ =>
      (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal) *
        ((2 * (r : ℝ)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (2 * (r : ℝ))).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  calc ‖phiSeries d ε σ n‖ * (r : ℝ) ^ n
      ≤ (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal *
          (2 ^ n / (n.factorial : ℝ))) * (r : ℝ) ^ n := by
        gcongr; exact norm_phiSeries_le d ε σ n
    _ = (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal) *
          ((2 * (r : ℝ)) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow]; ring

lemma hasFPowerSeriesOnBall_Phi (d : ℕ) (ε σ : ℝ) :
    HasFPowerSeriesOnBall (Phi d ε σ) (phiSeries d ε σ) 0 ⊤ where
  r_le := by rw [phiSeries_radius_eq_top]
  r_pos := ENNReal.zero_lt_top
  hasSum := by
    intro f _
    rw [zero_add]
    have hnorm_sum : Summable (fun n : ℕ => ‖phiSeries d ε σ n (fun _ => f)‖) := by
      have hsum : Summable (fun n : ℕ =>
          (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal) *
            ((2 * ‖f‖) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (2 * ‖f‖)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
      calc ‖phiSeries d ε σ n (fun _ => f)‖
          ≤ ‖phiSeries d ε σ n‖ * ∏ _i : Fin n, ‖f‖ := (phiSeries d ε σ n).le_opNorm _
        _ = ‖phiSeries d ε σ n‖ * ‖f‖ ^ n := by simp
        _ ≤ (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal *
              (2 ^ n / (n.factorial : ℝ))) * ‖f‖ ^ n := by
            gcongr; exact norm_phiSeries_le d ε σ n
        _ = (|(σ * ε ^ (d + 2))⁻¹| * (volume (OMA.S_mo_452872.interactionBall d ε 0)).toReal) *
              ((2 * ‖f‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    have hsummable : Summable (fun n : ℕ => phiSeries d ε σ n (fun _ => f)) :=
      hnorm_sum.of_norm
    suffices heq : (∑' n : ℕ, phiSeries d ε σ n (fun _ => f)) = Phi d ε σ f by
      rw [← heq]; exact hsummable.hasSum
    ext x
    set B := OMA.S_mo_452872.interactionBall d ε 0
    have heval := (evalCLM d x).map_tsum hsummable
    change evalCLM d x (∑' n : ℕ, phiSeries d ε σ n (fun _ => f)) = Phi d ε σ f x
    rw [heval, Phi_apply]
    have hterm : ∀ n : ℕ, evalCLM d x (phiSeries d ε σ n (fun _ => f)) =
        (σ * ε ^ (d + 2))⁻¹ * ∫ z in B, sinCoeff n * (f (x + z) - f x) ^ n := by
      intro n
      change (σ * ε ^ (d + 2))⁻¹ * sinCoeff n *
        evalCLM d x (∫ z in B, ∏ _i : Fin n, diffL d z f) = _
      have hint : IntegrableOn (fun z => ∏ _i : Fin n, diffL d z f) B volume :=
        (continuous_finsetProd _ fun _ _ =>
          continuous_diffL_apply d f).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.integrableOn
      rw [← (evalCLM d x).integral_comp_comm hint, mul_assoc, ← integral_const_mul]
      congr 2
      ext z
      simp [evalCLM, diffL_apply]
    simp_rw [hterm, tsum_mul_left]
    congr 1
    symm
    have hswap : ∫ z in B, (∑' n : ℕ, sinCoeff n * (f (x + z) - f x) ^ n) =
        ∑' n : ℕ, ∫ z in B, sinCoeff n * (f (x + z) - f x) ^ n := by
      refine integral_tsum (fun n => ?_) ?_
      · exact (continuous_const.mul
          (((f.continuous.comp (continuous_const.add continuous_id)).sub
            continuous_const).pow n)).aestronglyMeasurable
      · refine ne_of_lt ?_
        calc ∑' n : ℕ, ∫⁻ z in B, ‖sinCoeff n * (f (x + z) - f x) ^ n‖ₑ
            ≤ ∑' n : ℕ, volume B * ENNReal.ofReal ((2 * ‖f‖) ^ n / (n.factorial : ℝ)) := by
              refine ENNReal.tsum_le_tsum fun n => ?_
              calc ∫⁻ z in B, ‖sinCoeff n * (f (x + z) - f x) ^ n‖ₑ
                  ≤ ∫⁻ _ in B, ENNReal.ofReal ((2 * ‖f‖) ^ n / (n.factorial : ℝ)) := by
                    refine lintegral_mono fun z => ?_
                    rw [Real.enorm_eq_ofReal_abs]
                    refine ENNReal.ofReal_le_ofReal ?_
                    rw [abs_mul, abs_pow]
                    have hdiff : |f (x + z) - f x| ≤ 2 * ‖f‖ := by
                      calc |f (x + z) - f x| ≤ |f (x + z)| + |f x| := abs_sub _ _
                        _ ≤ ‖f‖ + ‖f‖ := add_le_add
                            (ContinuousMap.norm_coe_le_norm f _)
                            (ContinuousMap.norm_coe_le_norm f _)
                        _ = 2 * ‖f‖ := by ring
                    calc |sinCoeff n| * |f (x + z) - f x| ^ n
                        ≤ (1 / (n.factorial : ℝ)) * (2 * ‖f‖) ^ n := by
                          gcongr; exact abs_sinCoeff_le n
                      _ = (2 * ‖f‖) ^ n / (n.factorial : ℝ) := by ring
                _ = volume B * ENNReal.ofReal ((2 * ‖f‖) ^ n / (n.factorial : ℝ)) := by
                    rw [setLIntegral_const, mul_comm]
          _ = volume B * ∑' n : ℕ, ENNReal.ofReal ((2 * ‖f‖) ^ n / (n.factorial : ℝ)) := by
              rw [ENNReal.tsum_mul_left]
          _ < ⊤ := by
              refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
                (Real.summable_pow_div_factorial (2 * ‖f‖))]
              exact ENNReal.ofReal_lt_top
    rw [← hswap]
    refine setIntegral_congr_fun (measurableSet_interactionBall d ε 0) (fun z _ => ?_)
    exact (hasSum_sinCoeff (f (x + z) - f x)).tsum_eq.symm

/-! #### Lifting `HasFPowerSeriesOnBall` on `X` to `C(K, X)` for compact `K` -/

noncomputable def liftMultilinear {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    MultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun γs :=
    ⟨fun k => p n (fun i => γs i k),
      (p n).cont.comp (continuous_pi fun i => (γs i).continuous)⟩
  map_update_add' γs i f g := by
    classical
    ext k
    change p n (fun j => Function.update γs i (f + g) j k) =
      p n (fun j => Function.update γs i f j k) + p n (fun j => Function.update γs i g j k)
    have h1 : (fun j => Function.update γs i (f + g) j k) =
        Function.update (fun j => γs j k) i (f k + g k) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j => Function.update γs i f j k) =
        Function.update (fun j => γs j k) i (f k) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h3 : (fun j => Function.update γs i g j k) =
        Function.update (fun j => γs j k) i (g k) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h1, h2, h3, (p n).map_update_add]
  map_update_smul' γs i r f := by
    classical
    ext k
    change p n (fun j => Function.update γs i (r • f) j k) =
      r • p n (fun j => Function.update γs i f j k)
    have h1 : (fun j => Function.update γs i (r • f) j k) =
        Function.update (fun j => γs j k) i (r • f k) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j => Function.update γs i f j k) =
        Function.update (fun j => γs j k) i (f k) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h1, h2, (p n).map_update_smul]

lemma norm_liftMultilinear_le {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ E F) (n : ℕ) (γs : Fin n → C(K, E)) :
    ‖liftMultilinear (K := K) p n γs‖ ≤ ‖p n‖ * ∏ i, ‖γs i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro k
  change ‖p n (fun i => γs i k)‖ ≤ ‖p n‖ * ∏ i, ‖γs i‖
  calc ‖p n (fun i => γs i k)‖
      ≤ ‖p n‖ * ∏ i, ‖γs i k‖ := (p n).le_opNorm _
    _ ≤ ‖p n‖ * ∏ i, ‖γs i‖ := by
        gcongr with i _
        exact ContinuousMap.norm_coe_le_norm (γs i) k

noncomputable def liftSeries {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(K, E) C(K, F) :=
  fun n => (liftMultilinear (K := K) p n).mkContinuous ‖p n‖ (norm_liftMultilinear_le p n)

lemma contDiff_comp_continuousMap {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    (hf : HasFPowerSeriesOnBall f p 0 ⊤) (hf_cont : Continuous f) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun γ : C(K, E) => (⟨fun k => f (γ k), hf_cont.comp γ.continuous⟩ : C(K, F))) := by
  have hnorm : ∀ n, ‖liftSeries (K := K) p n‖ ≤ ‖p n‖ :=
    fun n => (liftMultilinear (K := K) p n).mkContinuous_norm_le (norm_nonneg _)
      (norm_liftMultilinear_le p n)
  have hrad : (liftSeries (K := K) p).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have hrp : (r : ℝ≥0∞) < p.radius := lt_of_lt_of_le ENNReal.coe_lt_top hf.r_le
    refine (liftSeries (K := K) p).le_radius_of_summable_norm ?_
    have hsum := p.summable_norm_mul_pow hrp
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum
    gcongr
    exact hnorm n
  have hps : HasFPowerSeriesOnBall
      (fun γ : C(K, E) => (⟨fun k => f (γ k), hf_cont.comp γ.continuous⟩ : C(K, F)))
      (liftSeries (K := K) p) 0 ⊤ := by
    refine ⟨by rw [hrad], ENNReal.zero_lt_top, ?_⟩
    intro γ _
    rw [zero_add]
    have hsum_norm : Summable (fun n => ‖liftSeries (K := K) p n (fun _ => γ)‖) := by
      have hlt : (‖γ‖₊ : ℝ≥0∞) < p.radius := lt_of_lt_of_le ENNReal.coe_lt_top hf.r_le
      have hsum := p.summable_norm_mul_pow hlt
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
      calc ‖liftSeries (K := K) p n (fun _ => γ)‖
          ≤ ‖liftSeries (K := K) p n‖ * ∏ _i : Fin n, ‖γ‖ :=
            (liftSeries (K := K) p n).le_opNorm _
        _ = ‖liftSeries (K := K) p n‖ * (‖γ‖₊ : ℝ) ^ n := by simp
        _ ≤ ‖p n‖ * (‖γ‖₊ : ℝ) ^ n := by gcongr; exact hnorm n
    have hsummable : Summable (fun n => liftSeries (K := K) p n (fun _ => γ)) :=
      hsum_norm.of_norm
    suffices heq : (∑' n, liftSeries (K := K) p n (fun _ => γ)) =
        ⟨fun k => f (γ k), hf_cont.comp γ.continuous⟩ by
      rw [← heq]; exact hsummable.hasSum
    ext k
    let ev : C(K, F) →L[ℝ] F :=
      LinearMap.mkContinuous
        { toFun := fun η => η k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun η => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm η k)
    change ev (∑' n, liftSeries (K := K) p n (fun _ => γ)) = f (γ k)
    rw [ev.map_tsum hsummable]
    have hmem : γ k ∈ Metric.eball (0 : E) ⊤ := by simp
    simpa [ev, liftSeries, liftMultilinear] using (hf.hasSum hmem).tsum_eq
  have han : AnalyticOnNhd ℝ
      (fun γ : C(K, E) => (⟨fun k => f (γ k), hf_cont.comp γ.continuous⟩ : C(K, F))) Set.univ := by
    rw [← Metric.eball_top (0 : C(K, E))]
    exact hps.analyticOnNhd
  exact han.contDiff

/-! ### Module 4: Local ODE flow and C^∞ dependence on initial data -/

lemma norm_fderiv_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : ℝ} {x : E}
    (hK : 0 ≤ K) (hf : ∀ a b, ‖f a - f b‖ ≤ K * ‖a - b‖) (hd : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  have hderiv : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hd' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    simpa [Function.comp_def] using hd'.comp_hasDerivAt 0 h1
  have htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (x + t • v) - f x)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖fderiv ℝ f x v‖) := by
    have hs := hderiv.tendsto_slope_zero_right
    simpa [slope_def_module] using hs.norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htpos]
  calc t⁻¹ * ‖f (x + t • v) - f x‖
      ≤ t⁻¹ * (K * ‖(x + t • v) - x‖) := by
        gcongr; exact hf _ _
    _ = t⁻¹ * (K * (t * ‖v‖)) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    _ = K * ‖v‖ := by field_simp [htpos.ne']

noncomputable def stepSize (d : ℕ) (ε σ : ℝ) : ℝ :=
  (2 * (lipConst d ε σ : ℝ) + 1)⁻¹

lemma stepSize_pos (d : ℕ) (ε σ : ℝ) : 0 < stepSize d ε σ := by
  unfold stepSize
  positivity

lemma stepSize_mul_lip_lt_half (d : ℕ) (ε σ : ℝ) :
    stepSize d ε σ * (lipConst d ε σ : ℝ) < 1 / 2 := by
  unfold stepSize
  have hpos : 0 < 2 * (lipConst d ε σ : ℝ) + 1 := by positivity
  rw [inv_mul_lt_iff₀ hpos]
  linarith

abbrev StepI (d : ℕ) (ε σ : ℝ) := ↥(Set.Icc (0 : ℝ) (stepSize d ε σ))
abbrev PathY (d : ℕ) (ε σ : ℝ) := C(StepI d ε σ, X d)

instance (d : ℕ) (ε σ : ℝ) : Nonempty (StepI d ε σ) :=
  ⟨⟨0, le_rfl, (stepSize_pos d ε σ).le⟩⟩

noncomputable def extI (d : ℕ) (ε σ : ℝ) (η : PathY d ε σ) (t : ℝ) : X d :=
  η (Set.projIcc 0 (stepSize d ε σ) (stepSize_pos d ε σ).le t)

lemma continuous_extI (d : ℕ) (ε σ : ℝ) (η : PathY d ε σ) :
    Continuous (extI d ε σ η) :=
  η.continuous.comp continuous_projIcc

lemma norm_extI_le (d : ℕ) (ε σ : ℝ) (η : PathY d ε σ) (t : ℝ) :
    ‖extI d ε σ η t‖ ≤ ‖η‖ :=
  ContinuousMap.norm_coe_le_norm η _

noncomputable def volterra (d : ℕ) (ε σ : ℝ) : NCLM (PathY d ε σ) (PathY d ε σ) :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        ⟨fun s => ∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η τ, by
          have hc : Continuous (fun t : ℝ => ∫ τ in (0 : ℝ)..t, extI d ε σ η τ) :=
            intervalIntegral.continuous_primitive
              (fun a b => (continuous_extI d ε σ η).intervalIntegrable a b) 0
          exact hc.comp continuous_subtype_val⟩
      map_add' := fun η₁ η₂ => by
        ext1 s
        change ∫ τ in (0 : ℝ)..(s : ℝ), (extI d ε σ η₁ τ + extI d ε σ η₂ τ) =
          (∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η₁ τ) +
          (∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η₂ τ)
        exact intervalIntegral.integral_add
          ((continuous_extI d ε σ η₁).intervalIntegrable _ _)
          ((continuous_extI d ε σ η₂).intervalIntegrable _ _)
      map_smul' := fun r η => by
        ext1 s
        change ∫ τ in (0 : ℝ)..(s : ℝ), r • extI d ε σ η τ =
          r • ∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η τ
        exact intervalIntegral.integral_smul r _ }
    (stepSize d ε σ)
    (fun η => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (stepSize_pos d ε σ).le (norm_nonneg η))]
      intro s
      change ‖∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η τ‖ ≤ stepSize d ε σ * ‖η‖
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖η‖)
        (a := 0) (b := (s : ℝ)) (f := extI d ε σ η)
        (fun τ _ => norm_extI_le d ε σ η τ)
      have hs : |(s : ℝ) - 0| ≤ stepSize d ε σ := by
        rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
      calc ‖∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ η τ‖
          ≤ ‖η‖ * |(s : ℝ) - 0| := h1
        _ ≤ ‖η‖ * stepSize d ε σ := mul_le_mul_of_nonneg_left hs (norm_nonneg η)
        _ = stepSize d ε σ * ‖η‖ := mul_comm _ _)

lemma norm_volterra_le (d : ℕ) (ε σ : ℝ) : ‖volterra d ε σ‖ ≤ stepSize d ε σ :=
  LinearMap.mkContinuous_norm_le _ (stepSize_pos d ε σ).le _

noncomputable def constY (d : ℕ) (ε σ : ℝ) : NCLM (X d) (PathY d ε σ) :=
  LinearMap.mkContinuous
    { toFun := fun y₀ => ContinuousMap.const (StepI d ε σ) y₀
      map_add' := fun _ _ => by ext s; rfl
      map_smul' := fun _ _ => by ext s; rfl }
    1
    (fun y₀ => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg y₀)]
      intro s; exact le_rfl)

lemma norm_constY_le (d : ℕ) (ε σ : ℝ) : ‖constY d ε σ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def PhiY (d : ℕ) (ε σ : ℝ) (γ : PathY d ε σ) : PathY d ε σ :=
  ⟨fun s => Phi d ε σ (γ s), (lipschitzWith_Phi d ε σ).continuous.comp γ.continuous⟩

lemma contDiff_PhiY (d : ℕ) (ε σ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (PhiY d ε σ) :=
  contDiff_comp_continuousMap (hasFPowerSeriesOnBall_Phi d ε σ)
    (lipschitzWith_Phi d ε σ).continuous

lemma dist_eq_norm_pathY (d : ℕ) (ε σ : ℝ) (γ₁ γ₂ : PathY d ε σ) :
    dist γ₁ γ₂ = ‖γ₁ - γ₂‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (norm_nonneg (γ₁ - γ₂))]
    intro s
    rw [dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) s
  · rw [ContinuousMap.norm_le _ dist_nonneg]
    intro s
    change ‖γ₁ s - γ₂ s‖ ≤ dist γ₁ γ₂
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_le dist_nonneg).mp le_rfl s

lemma lipschitzWith_PhiY (d : ℕ) (ε σ : ℝ) :
    LipschitzWith (lipConst d ε σ) (PhiY d ε σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro γ₁ γ₂
  rw [dist_eq_norm_pathY, ContinuousMap.norm_le _ (by positivity)]
  intro s
  change ‖Phi d ε σ (γ₁ s) - Phi d ε σ (γ₂ s)‖ ≤ ↑(lipConst d ε σ) * dist γ₁ γ₂
  calc ‖Phi d ε σ (γ₁ s) - Phi d ε σ (γ₂ s)‖
      = dist (Phi d ε σ (γ₁ s)) (Phi d ε σ (γ₂ s)) := (dist_eq_norm _ _).symm
    _ ≤ ↑(lipConst d ε σ) * dist (γ₁ s) (γ₂ s) :=
        (lipschitzWith_Phi d ε σ).dist_le_mul _ _
    _ ≤ ↑(lipConst d ε σ) * dist γ₁ γ₂ := by
        gcongr
        rw [dist_eq_norm, dist_eq_norm_pathY]
        exact ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) s

noncomputable def picard (d : ℕ) (ε σ : ℝ) (y₀ : X d) (γ : PathY d ε σ) : PathY d ε σ :=
  constY d ε σ y₀ + volterra d ε σ (PhiY d ε σ γ)

noncomputable def contrConst (d : ℕ) (ε σ : ℝ) : ℝ≥0 :=
  ⟨stepSize d ε σ * (lipConst d ε σ : ℝ),
    mul_nonneg (stepSize_pos d ε σ).le (lipConst d ε σ).coe_nonneg⟩

lemma contrConst_lt_one (d : ℕ) (ε σ : ℝ) : contrConst d ε σ < 1 := by
  rw [← NNReal.coe_lt_coe]
  change stepSize d ε σ * (lipConst d ε σ : ℝ) < 1
  linarith [stepSize_mul_lip_lt_half d ε σ]

lemma contractingWith_picard (d : ℕ) (ε σ : ℝ) (y₀ : X d) :
    ContractingWith (contrConst d ε σ) (picard d ε σ y₀) := by
  refine ⟨contrConst_lt_one d ε σ, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro γ₁ γ₂
  rw [dist_eq_norm_pathY, picard, picard, add_sub_add_left_eq_sub, ← map_sub]
  calc ‖volterra d ε σ (PhiY d ε σ γ₁ - PhiY d ε σ γ₂)‖
      ≤ ‖volterra d ε σ‖ * ‖PhiY d ε σ γ₁ - PhiY d ε σ γ₂‖ := (volterra d ε σ).le_opNorm _
    _ ≤ stepSize d ε σ * (↑(lipConst d ε σ) * dist γ₁ γ₂) := by
        refine mul_le_mul (norm_volterra_le d ε σ) ?_
          (by rw [← dist_eq_norm_pathY]; exact dist_nonneg) (stepSize_pos d ε σ).le
        rw [← dist_eq_norm_pathY]
        exact (lipschitzWith_PhiY d ε σ).dist_le_mul γ₁ γ₂
    _ = ↑(contrConst d ε σ) * dist γ₁ γ₂ := by
        change _ = (stepSize d ε σ * ↑(lipConst d ε σ)) * dist γ₁ γ₂
        ring

noncomputable def solY (d : ℕ) (ε σ : ℝ) (y₀ : X d) : PathY d ε σ :=
  (contractingWith_picard d ε σ y₀).fixedPoint (picard d ε σ y₀)

lemma solY_eq (d : ℕ) (ε σ : ℝ) (y₀ : X d) :
    solY d ε σ y₀ = constY d ε σ y₀ + volterra d ε σ (PhiY d ε σ (solY d ε σ y₀)) :=
  ((contractingWith_picard d ε σ y₀).fixedPoint_isFixedPt).symm

lemma solY_unique (d : ℕ) (ε σ : ℝ) (y₀ : X d) (γ : PathY d ε σ)
    (hγ : γ = constY d ε σ y₀ + volterra d ε σ (PhiY d ε σ γ)) :
    γ = solY d ε σ y₀ :=
  (contractingWith_picard d ε σ y₀).fixedPoint_unique hγ.symm

lemma continuous_solY (d : ℕ) (ε σ : ℝ) : Continuous (solY d ε σ) := by
  have hq : (contrConst d ε σ : ℝ) < 1 := by
    exact_mod_cast contrConst_lt_one d ε σ
  have h1q : 0 < 1 - (contrConst d ε σ : ℝ) := sub_pos.mpr hq
  let K : ℝ≥0 := ⟨(1 - (contrConst d ε σ : ℝ))⁻¹, by positivity⟩
  have hlip : LipschitzWith K (solY d ε σ) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    have hle : dist (solY d ε σ y₁) (solY d ε σ y₂) ≤
        dist y₁ y₂ + (contrConst d ε σ : ℝ) * dist (solY d ε σ y₁) (solY d ε σ y₂) := by
      have hnorm_nonneg : ∀ f : PathY d ε σ, 0 ≤ ‖f‖ := fun f =>
        (norm_nonneg (f ⟨0, le_rfl, (stepSize_pos d ε σ).le⟩)).trans
          (ContinuousMap.norm_coe_le_norm f _)
      have hnorm_add : ∀ f g : PathY d ε σ, ‖f + g‖ ≤ ‖f‖ + ‖g‖ := fun f g => by
        rw [ContinuousMap.norm_le _ (add_nonneg (hnorm_nonneg f) (hnorm_nonneg g))]
        intro s
        exact (norm_add_le (f s) (g s)).trans
          (add_le_add (ContinuousMap.norm_coe_le_norm f s) (ContinuousMap.norm_coe_le_norm g s))
      have hrew : solY d ε σ y₁ - solY d ε σ y₂ =
          constY d ε σ (y₁ - y₂) +
            volterra d ε σ (PhiY d ε σ (solY d ε σ y₁) - PhiY d ε σ (solY d ε σ y₂)) := by
        conv_lhs => rw [solY_eq d ε σ y₁, solY_eq d ε σ y₂]
        simp only [map_sub]; abel
      calc dist (solY d ε σ y₁) (solY d ε σ y₂)
          = ‖solY d ε σ y₁ - solY d ε σ y₂‖ := dist_eq_norm_pathY d ε σ _ _
        _ = ‖constY d ε σ (y₁ - y₂) +
              volterra d ε σ (PhiY d ε σ (solY d ε σ y₁) - PhiY d ε σ (solY d ε σ y₂))‖ := by
            rw [hrew]
        _ ≤ ‖constY d ε σ (y₁ - y₂)‖ +
              ‖volterra d ε σ (PhiY d ε σ (solY d ε σ y₁) - PhiY d ε σ (solY d ε σ y₂))‖ :=
            hnorm_add _ _
        _ ≤ 1 * ‖y₁ - y₂‖ +
              stepSize d ε σ * ((lipConst d ε σ : ℝ) * dist (solY d ε σ y₁) (solY d ε σ y₂)) := by
            refine add_le_add ?_ ?_
            · exact ((constY d ε σ).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (norm_constY_le d ε σ) (norm_nonneg (y₁ - y₂)))
            · exact ((volterra d ε σ).le_opNorm _).trans
                (mul_le_mul (norm_volterra_le d ε σ)
                  (by rw [← dist_eq_norm_pathY]; exact (lipschitzWith_PhiY d ε σ).dist_le_mul _ _)
                  (by rw [← dist_eq_norm_pathY]; exact dist_nonneg) (stepSize_pos d ε σ).le)
        _ = dist y₁ y₂ + (contrConst d ε σ : ℝ) * dist (solY d ε σ y₁) (solY d ε σ y₂) := by
            rw [one_mul, ← dist_eq_norm]; change _ = _ + (stepSize d ε σ * _) * _; ring
    have hmul : (1 - (contrConst d ε σ : ℝ)) * dist (solY d ε σ y₁) (solY d ε σ y₂) ≤ dist y₁ y₂ := by
      linarith
    change dist (solY d ε σ y₁) (solY d ε σ y₂) ≤ (1 - (contrConst d ε σ : ℝ))⁻¹ * dist y₁ y₂
    rw [inv_mul_eq_div, le_div_iff₀' h1q]
    exact hmul
  exact hlip.continuous

lemma contDiff_solY (d : ℕ) (ε σ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solY d ε σ) := by
  let H : X d × PathY d ε σ → X d × PathY d ε σ :=
    fun p => (p.1, p.2 - constY d ε σ p.1 - volterra d ε σ (PhiY d ε σ p.2))
  have hH_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) H := by
    refine contDiff_fst.prodMk ?_
    exact (contDiff_snd.sub ((constY d ε σ).contDiff.comp contDiff_fst)).sub
      ((volterra d ε σ).contDiff.comp ((contDiff_PhiY d ε σ).comp contDiff_snd))
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let a : X d × PathY d ε σ := (y₀, solY d ε σ y₀)
  let dPhi : NCLM (PathY d ε σ) (PathY d ε σ) := fderiv ℝ (PhiY d ε σ) (solY d ε σ y₀)
  let A : NCLM (PathY d ε σ) (PathY d ε σ) :=
    (volterra d ε σ).comp dPhi
  have hPhi_diff : DifferentiableAt ℝ (PhiY d ε σ) (solY d ε σ y₀) :=
    (contDiff_PhiY d ε σ).differentiable (by simp) _
  have hdPhi_le : ‖dPhi‖ ≤ (lipConst d ε σ : ℝ) := by
    refine norm_fderiv_le_of_lipschitz (E := PathY d ε σ) (F := PathY d ε σ)
      (f := PhiY d ε σ) (K := (lipConst d ε σ : ℝ)) (x := solY d ε σ y₀)
      (lipConst d ε σ).coe_nonneg ?_ hPhi_diff
    intro γ₁ γ₂
    have hnn : 0 ≤ ‖γ₁ - γ₂‖ :=
      (norm_nonneg ((γ₁ - γ₂) ⟨0, le_rfl, (stepSize_pos d ε σ).le⟩)).trans
        (ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) _)
    rw [ContinuousMap.norm_le _ (mul_nonneg (lipConst d ε σ).coe_nonneg hnn)]
    intro s
    change ‖Phi d ε σ (γ₁ s) - Phi d ε σ (γ₂ s)‖ ≤ (lipConst d ε σ : ℝ) * ‖γ₁ - γ₂‖
    calc ‖Phi d ε σ (γ₁ s) - Phi d ε σ (γ₂ s)‖
        = dist (Phi d ε σ (γ₁ s)) (Phi d ε σ (γ₂ s)) := (dist_eq_norm _ _).symm
      _ ≤ (lipConst d ε σ : ℝ) * dist (γ₁ s) (γ₂ s) :=
          (lipschitzWith_Phi d ε σ).dist_le_mul _ _
      _ = (lipConst d ε σ : ℝ) * ‖(γ₁ - γ₂) s‖ := by rw [dist_eq_norm]; rfl
      _ ≤ (lipConst d ε σ : ℝ) * ‖γ₁ - γ₂‖ :=
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) s)
            (lipConst d ε σ).coe_nonneg
  have hA_lt : ‖A‖ < 1 := by
    calc ‖A‖ ≤ ‖volterra d ε σ‖ * ‖dPhi‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ stepSize d ε σ * (lipConst d ε σ : ℝ) :=
          mul_le_mul (norm_volterra_le d ε σ) hdPhi_le
            (norm_nonneg dPhi) (stepSize_pos d ε σ).le
      _ < 1 := by linarith [stepSize_mul_lip_lt_half d ε σ]
  let u : (NCLM (PathY d ε σ) (PathY d ε σ))ˣ := Units.oneSub A hA_lt
  have hu_val : (u : NCLM (PathY d ε σ) (PathY d ε σ)) =
      nfId (PathY d ε σ) - A := rfl
  let U : NCLE (PathY d ε σ) (PathY d ε σ) :=
    { toLinearEquiv :=
        { toFun := (u : NCLM (PathY d ε σ) (PathY d ε σ))
          map_add' := map_add _
          map_smul' := map_smul _
          invFun := (↑u⁻¹ : NCLM (PathY d ε σ) (PathY d ε σ))
          left_inv := fun y => by
            change ((↑u⁻¹ * ↑u : NCLM (PathY d ε σ) (PathY d ε σ)) y) = y
            simp
          right_inv := fun y => by
            change ((↑u * ↑u⁻¹ : NCLM (PathY d ε σ) (PathY d ε σ)) y) = y
            simp }
      continuous_toFun := (u : NCLM (PathY d ε σ) (PathY d ε σ)).continuous
      continuous_invFun := (↑u⁻¹ : NCLM (PathY d ε σ) (PathY d ε σ)).continuous }
  let DH : NCLE (X d × PathY d ε σ) (X d × PathY d ε σ) :=
    { toLinearEquiv :=
        { toFun := fun p => (p.1, U p.2 - constY d ε σ p.1)
          map_add' := fun p q => by
            ext <;> simp [map_add]; abel
          map_smul' := fun r p => by
            ext <;> simp [map_smul, smul_sub]
          invFun := fun q => (q.1, U.symm (q.2 + constY d ε σ q.1))
          left_inv := fun p => by
            ext
            · rfl
            · simp [sub_add_cancel]
          right_inv := fun q => by
            ext
            · rfl
            · simp [add_sub_cancel_right] }
      continuous_toFun := continuous_fst.prodMk
        ((U.continuous.comp continuous_snd).sub ((constY d ε σ).continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (U.symm.continuous.comp (continuous_snd.add ((constY d ε σ).continuous.comp continuous_fst))) }
  have hH_fd : HasFDerivAt H (DH : NCLM (X d × PathY d ε σ) (X d × PathY d ε σ)) a := by
    have h1 : HasFDerivAt (fun p : X d × PathY d ε σ => p.1)
        (nfFst (X d) (PathY d ε σ)) a := (nfFst (X d) (PathY d ε σ)).hasFDerivAt
    have h2_snd : HasFDerivAt (fun p : X d × PathY d ε σ => p.2)
        (nfSnd (X d) (PathY d ε σ)) a := (nfSnd (X d) (PathY d ε σ)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : X d × PathY d ε σ =>
        p.2 - constY d ε σ p.1 - volterra d ε σ (PhiY d ε σ p.2))
        ((nfSnd (X d) (PathY d ε σ) -
          (constY d ε σ).comp (nfFst (X d) (PathY d ε σ))) -
          A.comp (nfSnd (X d) (PathY d ε σ))) a := by
      refine (h2_snd.sub ((constY d ε σ).hasFDerivAt.comp a h1)).sub ?_
      have hc : HasFDerivAt (fun γ => volterra d ε σ (PhiY d ε σ γ)) A (solY d ε σ y₀) :=
        (volterra d ε σ).hasFDerivAt.comp _ hPhi_diff.hasFDerivAt
      exact HasFDerivAt.comp (f := fun p : X d × PathY d ε σ => p.2)
        (g := fun γ => volterra d ε σ (PhiY d ε σ γ)) a hc h2_snd
    have hprod := h1.prodMk h2
    have hderiv_eq : (DH : NCLM (X d × PathY d ε σ) (X d × PathY d ε σ)) =
        (nfFst (X d) (PathY d ε σ)).prod
          ((nfSnd (X d) (PathY d ε σ) - (constY d ε σ).comp (nfFst (X d) (PathY d ε σ))) -
            A.comp (nfSnd (X d) (PathY d ε σ))) := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      refine Prod.ext rfl ?_
      change U y - constY d ε σ x = (y - constY d ε σ x) - A y
      change (u : NCLM (PathY d ε σ) (PathY d ε σ)) y - constY d ε σ x = _
      rw [hu_val]
      simp [nfId, sub_eq_add_neg]
      abel
    rw [hderiv_eq]
    exact hprod
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hHa : H a = (y₀, 0) := by
    refine Prod.ext rfl ?_
    change solY d ε σ y₀ - constY d ε σ y₀ - volterra d ε σ (PhiY d ε σ (solY d ε σ y₀)) = 0
    rw [sub_sub, sub_eq_zero]
    exact solY_eq d ε σ y₀
  have hcd_a : ContDiffAt ℝ (↑(⊤ : ℕ∞)) H a := hH_cd.contDiffAt
  have hinv_cd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (hcd_a.localInverse hH_fd hn) (y₀, 0) := by
    rw [← hHa]
    exact hcd_a.to_localInverse hH_fd hn
  have hstrict : HasStrictFDerivAt H (DH : NCLM (X d × PathY d ε σ) (X d × PathY d ε σ)) a := by
    have hs := hcd_a.hasStrictFDerivAt hn
    rwa [hH_fd.fderiv] at hs
  have hleft : ∀ᶠ p in nhds a, hcd_a.localInverse hH_fd hn (H p) = p :=
    hstrict.eventually_left_inverse
  have hcont_sec : ContinuousAt (fun y : X d => (y, solY d ε σ y)) y₀ :=
    (continuous_id.prodMk (continuous_solY d ε σ)).continuousAt
  have hev : (fun y : X d => (hcd_a.localInverse hH_fd hn (y, 0)).2) =ᶠ[nhds y₀] solY d ε σ := by
    filter_upwards [hcont_sec.preimage_mem_nhds hleft] with y hy
    have hHy : H (y, solY d ε σ y) = (y, 0) := by
      refine Prod.ext rfl ?_
      change solY d ε σ y - constY d ε σ y - volterra d ε σ (PhiY d ε σ (solY d ε σ y)) = 0
      rw [sub_sub, sub_eq_zero]
      exact solY_eq d ε σ y
    rw [← hHy]
    exact congrArg Prod.snd hy
  have hsec_cd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : X d => (hcd_a.localInverse hH_fd hn (y, 0)).2) y₀ :=
    contDiffAt_snd.comp y₀ (hinv_cd.comp y₀ (contDiffAt_id.prodMk contDiffAt_const))
  exact hsec_cd.congr_of_eventuallyEq hev.symm

noncomputable def flowStep (d : ℕ) (ε σ : ℝ) (s : StepI d ε σ) (y₀ : X d) : X d :=
  solY d ε σ y₀ s

lemma contDiff_flowStep (d : ℕ) (ε σ : ℝ) (s : StepI d ε σ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (flowStep d ε σ s) := by
  let ev : NCLM (PathY d ε σ) (X d) :=
    LinearMap.mkContinuous
      { toFun := fun η => η s
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun η => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm η s)
  exact ev.contDiff.comp (contDiff_solY d ε σ)

lemma flowStep_zero (d : ℕ) (ε σ : ℝ) (y₀ : X d) :
    flowStep d ε σ ⟨0, le_rfl, (stepSize_pos d ε σ).le⟩ y₀ = y₀ := by
  unfold flowStep
  rw [solY_eq d ε σ y₀, ContinuousMap.add_apply]
  change y₀ + ∫ τ in (0 : ℝ)..(0 : ℝ), extI d ε σ (PhiY d ε σ (solY d ε σ y₀)) τ = y₀
  simp

lemma hasDerivWithinAt_solY (d : ℕ) (ε σ : ℝ) (y₀ : X d) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (stepSize d ε σ)) :
    HasDerivWithinAt
      (fun τ => solY d ε σ y₀ (Set.projIcc 0 (stepSize d ε σ) (stepSize_pos d ε σ).le τ))
      (Phi d ε σ (solY d ε σ y₀ ⟨t, ht⟩))
      (Set.Icc 0 (stepSize d ε σ)) t := by
  let g : ℝ → X d := fun τ =>
    y₀ + ∫ s in (0 : ℝ)..τ, extI d ε σ (PhiY d ε σ (solY d ε σ y₀)) s
  have hg_deriv : HasDerivAt g (Phi d ε σ (solY d ε σ y₀ ⟨t, ht⟩)) t := by
    have hcont := continuous_extI d ε σ (PhiY d ε σ (solY d ε σ y₀))
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt
    have hval : extI d ε σ (PhiY d ε σ (solY d ε σ y₀)) t = Phi d ε σ (solY d ε σ y₀ ⟨t, ht⟩) := by
      simp [extI, Set.projIcc_of_mem _ ht, PhiY]
    rw [hval] at hftc
    exact hftc.const_add y₀
  refine hg_deriv.hasDerivWithinAt.congr ?_ ?_
  · intro τ hτ
    have h := congrFun (congrArg DFunLike.coe (solY_eq d ε σ y₀)) ⟨τ, hτ⟩
    simpa [g, Set.projIcc_of_mem _ hτ, constY, volterra] using h
  · have h := congrFun (congrArg DFunLike.coe (solY_eq d ε σ y₀)) ⟨t, ht⟩
    simpa [g, Set.projIcc_of_mem _ ht, constY, volterra] using h

lemma solY_transL (d : ℕ) (ε σ : ℝ) (z : T d) (y₀ : X d) :
    solY d ε σ (transL d z y₀) =
      ⟨fun s => transL d z (solY d ε σ y₀ s),
        (transL d z).continuous.comp (solY d ε σ y₀).continuous⟩ := by
  symm
  refine solY_unique d ε σ (transL d z y₀) _ ?_
  ext1 s
  rw [ContinuousMap.add_apply]
  have h := congrFun (congrArg DFunLike.coe (solY_eq d ε σ y₀)) s
  change transL d z (solY d ε σ y₀ s) =
    transL d z y₀ +
      ∫ τ in (0 : ℝ)..(s : ℝ),
        Phi d ε σ (transL d z (solY d ε σ y₀ (Set.projIcc 0 (stepSize d ε σ) (stepSize_pos d ε σ).le τ)))
  rw [h, ContinuousMap.add_apply]
  change transL d z (y₀ + ∫ τ in (0 : ℝ)..(s : ℝ), extI d ε σ (PhiY d ε σ (solY d ε σ y₀)) τ) = _
  rw [map_add]
  congr 1
  have hint := (continuous_extI d ε σ (PhiY d ε σ (solY d ε σ y₀))).intervalIntegrable (μ := volume) 0 (s : ℝ)
  rw [← (transL d z).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact (Phi_transL d ε σ z _).symm

/-! ### Module 5: Global flow, ODE solution, and translation equivariance -/

noncomputable def stepMap (d : ℕ) (ε σ : ℝ) : X d → X d :=
  flowStep d ε σ ⟨stepSize d ε σ, (stepSize_pos d ε σ).le, le_rfl⟩

lemma contDiff_stepMap_iterate (d : ℕ) (ε σ : ℝ) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((stepMap d ε σ)^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp (contDiff_flowStep d ε σ _)

noncomputable def globalFlow (d : ℕ) (ε σ : ℝ) (t : ℝ) (y₀ : X d) : X d :=
  let δ := stepSize d ε σ
  let n := ⌊t / δ⌋₊
  flowStep d ε σ (Set.projIcc 0 δ (stepSize_pos d ε σ).le (t - n * δ)) ((stepMap d ε σ)^[n] y₀)

lemma contDiff_globalFlow (d : ℕ) (ε σ : ℝ) (t : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (globalFlow d ε σ t) :=
  (contDiff_flowStep d ε σ _).comp (contDiff_stepMap_iterate d ε σ _)

lemma globalFlow_zero (d : ℕ) (ε σ : ℝ) (y₀ : X d) :
    globalFlow d ε σ 0 y₀ = y₀ := by
  unfold globalFlow
  simp only [zero_div, Nat.floor_zero, Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero,
    id_eq, Set.projIcc_left]
  exact flowStep_zero d ε σ y₀

lemma globalFlow_eq_on_block (d : ℕ) (ε σ : ℝ) (y₀ : X d) (k : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ)) :
    globalFlow d ε σ t y₀ =
      solY d ε σ ((stepMap d ε σ)^[k] y₀)
        (Set.projIcc 0 (stepSize d ε σ) (stepSize_pos d ε σ).le (t - k * stepSize d ε σ)) := by
  have hδ : 0 < stepSize d ε σ := stepSize_pos d ε σ
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hdiv : ((k + 1 : ℕ) : ℝ) * stepSize d ε σ / stepSize d ε σ = (k + 1 : ℕ) :=
      mul_div_cancel_right₀ _ hδ.ne'
    have hfl : ⌊((k + 1 : ℕ) : ℝ) * stepSize d ε σ / stepSize d ε σ⌋₊ = k + 1 := by
      rw [hdiv, Nat.floor_natCast]
    unfold globalFlow
    dsimp only
    rw [hfl, sub_self, Set.projIcc_left, flowStep_zero, Function.iterate_succ_apply']
    have hsub : ((k + 1 : ℕ) : ℝ) * stepSize d ε σ - (k : ℝ) * stepSize d ε σ = stepSize d ε σ := by
      push_cast; ring
    rw [hsub, Set.projIcc_right]
    rfl
  · have hge : (k : ℝ) ≤ t / stepSize d ε σ := (le_div_iff₀ hδ).mpr ht.1
    have hlt' : t / stepSize d ε σ < ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hδ).mpr hlt
    have hfl : ⌊t / stepSize d ε σ⌋₊ = k := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hge)]
      exact ⟨hge, by simpa [Nat.cast_add, Nat.cast_one] using hlt'⟩
    unfold globalFlow flowStep
    dsimp only
    rw [hfl]

lemma hasDerivWithinAt_globalFlow_block (d : ℕ) (ε σ : ℝ) (y₀ : X d) (k : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ)) :
    HasDerivWithinAt (fun τ => globalFlow d ε σ τ y₀) (Phi d ε σ (globalFlow d ε σ t y₀))
      (Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ)) t := by
  have hδ : 0 < stepSize d ε σ := stepSize_pos d ε σ
  have ht_sub : t - (k : ℝ) * stepSize d ε σ ∈ Set.Icc (0 : ℝ) (stepSize d ε σ) := by
    constructor
    · linarith [ht.1]
    · have : ((k + 1 : ℕ) : ℝ) * stepSize d ε σ = (k : ℝ) * stepSize d ε σ + stepSize d ε σ := by
        push_cast; ring
      linarith [ht.2]
  have hd1 := hasDerivWithinAt_solY d ε σ ((stepMap d ε σ)^[k] y₀) (t - k * stepSize d ε σ) ht_sub
  have hd_sub : HasDerivWithinAt (fun τ : ℝ => τ - (k : ℝ) * stepSize d ε σ) 1
      (Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ)) t :=
    (hasDerivAt_id t |>.sub_const ((k : ℝ) * stepSize d ε σ)).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun τ : ℝ => τ - (k : ℝ) * stepSize d ε σ)
      (Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ))
      (Set.Icc 0 (stepSize d ε σ)) := by
    intro τ hτ
    have : ((k + 1 : ℕ) : ℝ) * stepSize d ε σ = (k : ℝ) * stepSize d ε σ + stepSize d ε σ := by
      push_cast; ring
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcomp := hd1.scomp t hd_sub hmaps
  rw [one_smul] at hcomp
  have hval : globalFlow d ε σ t y₀ =
      solY d ε σ ((stepMap d ε σ)^[k] y₀) ⟨t - k * stepSize d ε σ, ht_sub⟩ := by
    rw [globalFlow_eq_on_block d ε σ y₀ k t ht, Set.projIcc_of_mem _ ht_sub]
  rw [hval]
  refine hcomp.congr ?_ ?_
  · intro τ hτ
    exact globalFlow_eq_on_block d ε σ y₀ k τ hτ
  · exact globalFlow_eq_on_block d ε σ y₀ k t ht

lemma hasDerivWithinAt_globalFlow (d : ℕ) (ε σ : ℝ) (y₀ : X d) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ => globalFlow d ε σ τ y₀) (Phi d ε σ (globalFlow d ε σ t y₀))
      (Set.Ici 0) t := by
  have hδ : 0 < stepSize d ε σ := stepSize_pos d ε σ
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
  · have h0mem : (0 : ℝ) ∈ Set.Icc ((0 : ℕ) * stepSize d ε σ) (((0 + 1 : ℕ) : ℝ) * stepSize d ε σ) := by
      simp [hδ.le]
    have hblk := hasDerivWithinAt_globalFlow_block d ε σ y₀ 0 0 h0mem
    simp only [Nat.cast_zero, zero_mul, Nat.zero_add, Nat.cast_one, one_mul] at hblk
    exact hblk.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ)
  · set k := ⌊t / stepSize d ε σ⌋₊
    have hge : (k : ℝ) * stepSize d ε σ ≤ t :=
      (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg htpos.le hδ.le))
    have hlt : t < ((k + 1 : ℕ) : ℝ) * stepSize d ε σ := by
      have := Nat.lt_floor_add_one (t / stepSize d ε σ)
      have h' : t / stepSize d ε σ < ((k + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using this
      exact (div_lt_iff₀ hδ).mp h'
    rcases eq_or_lt_of_le hge with hkt | hklt
    · have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hkt
        simp at hkt
        linarith
      set m := k - 1
      have hkm : m + 1 = k := by omega
      have hmk_le : (m : ℝ) * stepSize d ε σ ≤ (k : ℝ) * stepSize d ε σ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ k)) hδ.le
      have hkk1_le : (k : ℝ) * stepSize d ε σ ≤ ((k + 1 : ℕ) : ℝ) * stepSize d ε σ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hδ.le
      have ht_left : t ∈ Set.Icc ((m : ℝ) * stepSize d ε σ) (((m + 1 : ℕ) : ℝ) * stepSize d ε σ) := by
        rw [hkm]
        exact ⟨hmk_le.trans hkt.le, hkt.symm.le⟩
      have ht_right : t ∈ Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ) :=
        ⟨hkt.le, hlt.le⟩
      have hdL := hasDerivWithinAt_globalFlow_block d ε σ y₀ m t ht_left
      have hdR := hasDerivWithinAt_globalFlow_block d ε σ y₀ k t ht_right
      have hdU := hdL.union hdR
      have hunion : Set.Icc ((m : ℝ) * stepSize d ε σ) (((m + 1 : ℕ) : ℝ) * stepSize d ε σ) ∪
          Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ) =
          Set.Icc ((m : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ) := by
        rw [hkm]
        exact Set.Icc_union_Icc_eq_Icc hmk_le hkk1_le
      rw [hunion] at hdU
      have hmem : Set.Icc ((m : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ) ∈ nhds t := by
        refine Icc_mem_nhds ?_ hlt
        have hmk_lt : ((m : ℝ) + 1) * stepSize d ε σ = (k : ℝ) * stepSize d ε σ := by
          have : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm
          rw [this]
        linarith
      exact (hdU.hasDerivAt hmem).hasDerivWithinAt
    · have hd := hasDerivWithinAt_globalFlow_block d ε σ y₀ k t ⟨hklt.le, hlt.le⟩
      have hmem : Set.Icc ((k : ℝ) * stepSize d ε σ) (((k + 1 : ℕ) : ℝ) * stepSize d ε σ) ∈ nhds t :=
        Icc_mem_nhds hklt hlt
      exact (hd.hasDerivAt hmem).hasDerivWithinAt

lemma globalFlow_transL (d : ℕ) (ε σ : ℝ) (z : T d) (t : ℝ) (y₀ : X d) :
    globalFlow d ε σ t (transL d z y₀) = transL d z (globalFlow d ε σ t y₀) := by
  have hstep : ∀ s : StepI d ε σ, ∀ f : X d,
      flowStep d ε σ s (transL d z f) = transL d z (flowStep d ε σ s f) := by
    intro s f
    unfold flowStep
    rw [solY_transL]
    rfl
  have hiter : ∀ n : ℕ, (stepMap d ε σ)^[n] (transL d z y₀) =
      transL d z ((stepMap d ε σ)^[n] y₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hstep _ _
  unfold globalFlow
  dsimp only
  rw [hiter, hstep]

noncomputable def toState (d : ℕ) : X d →L[ℝ] OMA.S_mo_452872.State d :=
  ContinuousMap.toLp (α := T d) (E := ℝ) (1 : ℝ≥0∞) (volume : Measure (T d)) ℝ

lemma toLp_Phi_ae (d : ℕ) (ε σ : ℝ) (f : X d) :
    ∀ᵐ x : T d,
      ((toState d (Phi d ε σ f) : T d → ℝ) x) =
        OMA.S_mo_452872.interaction d ε σ (toState d f) x := by
  have hf_ae : (toState d f : T d → ℝ) =ᵐ[volume] f :=
    ContinuousMap.coeFn_toLp (p := (1 : ℝ≥0∞)) (𝕜 := ℝ) (volume : Measure (T d)) f
  filter_upwards [ContinuousMap.coeFn_toLp (p := (1 : ℝ≥0∞)) (𝕜 := ℝ) (volume : Measure (T d)) (Phi d ε σ f),
    hf_ae] with x hPhi hx
  change ((ContinuousMap.toLp (α := T d) (E := ℝ) (1 : ℝ≥0∞) (volume : Measure (T d)) ℝ (Phi d ε σ f) : T d → ℝ) x) = _
  rw [hPhi, Phi_apply, interaction_eq_shifted]
  congr 1
  have hshift_ae : ∀ᵐ z : T d, (toState d f : T d → ℝ) (x + z) = f (x + z) :=
    (MeasureTheory.measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hf_ae
  refine setIntegral_congr_ae (measurableSet_interactionBall d ε 0) ?_
  filter_upwards [hshift_ae] with z hz _
  rw [hz, hx]

lemma isSolution_globalFlow (d : ℕ) (ε σ : ℝ) (y₀ : X d) :
    OMA.S_mo_452872.IsSolution d ε σ (fun t => toState d (globalFlow d ε σ t y₀)) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => toState d (globalFlow d ε σ τ y₀))
        (toState d (Phi d ε σ (globalFlow d ε σ t y₀))) (Set.Ici 0) t := by
    intro t ht
    exact (toState d).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_globalFlow d ε σ y₀ t ht)
  refine ⟨fun t ht => (hderiv t ht).continuousWithinAt, fun t ht => ?_⟩
  exact ⟨toState d (Phi d ε σ (globalFlow d ε σ t y₀)), hderiv t ht,
    toLp_Phi_ae d ε σ (globalFlow d ε σ t y₀)⟩

/-! ### Module 6: Smoothness of translations of smooth torus functions & Final Proof -/

lemma continuous_proj (d : ℕ) : Continuous (proj d) := by
  refine continuous_pi fun i => ?_
  exact QuotientAddGroup.continuous_mk.comp
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

lemma surjective_proj (d : ℕ) : Function.Surjective (proj d) := by
  intro x
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Quotient.out (x i)), ?_⟩
  ext i
  change ((Quotient.out (x i) : ℝ) : AddCircle (1 : ℝ)) = x i
  exact Quotient.out_eq (x i)

lemma isOpenMap_proj (d : ℕ) : IsOpenMap (proj d) := by
  have h1 : IsOpenMap (EuclideanSpace.equiv (Fin d) ℝ : E d → (Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenMap
  have h2 : IsOpenMap (fun f : Fin d → ℝ => fun i => (f i : AddCircle (1 : ℝ))) := by
    intro U hU
    rw [isOpen_pi_iff] at hU ⊢
    intro y hy
    rcases hy with ⟨f, hfU, rfl⟩
    obtain ⟨I, u, hu_open, hfu⟩ := hU f hfU
    refine ⟨I, fun i => ((↑) : ℝ → AddCircle (1 : ℝ)) '' u i,
      fun i hi => ⟨QuotientAddGroup.isOpenMap_coe (u i) (hu_open i hi).1,
        ⟨f i, (hu_open i hi).2, rfl⟩⟩, ?_⟩
    intro z hz
    have hchoose : ∀ i : Fin d, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z i ∧ (i ∈ I → r ∈ u i) := by
      intro i
      by_cases hi : i ∈ I
      · rcases hz i hi with ⟨r, hr, hrz⟩
        exact ⟨r, hrz, fun _ => hr⟩
      · exact ⟨Quotient.out (z i), Quotient.out_eq (z i), fun h => absurd h hi⟩
    choose g hg1 hg2 using hchoose
    exact ⟨g, hfu fun i hi => hg2 i hi, funext hg1⟩
  exact h2.comp h1

lemma isQuotientMap_proj (d : ℕ) : Topology.IsQuotientMap (proj d) :=
  (isOpenMap_proj d).isQuotientMap (continuous_proj d) (surjective_proj d)

lemma proj_add (d : ℕ) (z₁ z₂ : E d) : proj d (z₁ + z₂) = proj d z₁ + proj d z₂ := by
  ext i
  exact AddCircle.coe_add (1 : ℝ) (z₁.ofLp i) (z₂.ofLp i)

lemma proj_sub (d : ℕ) (z₁ z₂ : E d) : proj d (z₁ - z₂) = proj d z₁ - proj d z₂ := by
  ext i
  exact AddCircle.coe_sub (1 : ℝ) (z₁.ofLp i) (z₂.ofLp i)

lemma fderiv_comp_proj_eq {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : T d → Y) {z₁ z₂ : E d} (h : proj d z₁ = proj d z₂) :
    fderiv ℝ (fun z => f (proj d z)) z₁ = fderiv ℝ (fun z => f (proj d z)) z₂ := by
  have heq : (fun z => f (proj d z)) = (fun z => f (proj d (z + (z₁ - z₂)))) := by
    ext z
    rw [proj_add, proj_sub, h, sub_self, add_zero]
  have hd : fderiv ℝ (fun z => f (proj d (z + (z₁ - z₂)))) z₂ =
      fderiv ℝ (fun z => f (proj d z)) (z₂ + (z₁ - z₂)) :=
    fderiv_comp_add_right (f := fun z => f (proj d z)) (x := z₂) (z₁ - z₂)
  rw [add_sub_cancel] at hd
  rw [← hd, ← heq]

noncomputable def transMap {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : C(T d, Y)) (h : E d) : C(T d, Y) :=
  ⟨fun x => f (x + proj d h), f.continuous.comp (continuous_id.add continuous_const)⟩

lemma continuous_transMap {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : C(T d, Y)) : Continuous (transMap f) := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hcontT : Continuous (fun z : T d =>
      (⟨fun x => f (x + z), f.continuous.comp (continuous_id.add continuous_const)⟩ : C(T d, Y))) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ, hδf⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun z hz => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖(⟨fun x => f (x + z), f.continuous.comp (continuous_id.add continuous_const)⟩ : C(T d, Y)) -
        ⟨fun x => f (x + z₀), f.continuous.comp (continuous_id.add continuous_const)⟩‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [ContinuousMap.sub_apply, ← dist_eq_norm]
      exact (hδf (by simpa [dist_add_left] using hz)).le
    linarith
  exact hcontT.comp (continuous_proj d)

noncomputable def flipApply {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : C(T d, NCLM (E d) Y)) : NCLM (E d) C(T d, Y) :=
  LinearMap.mkContinuous
    { toFun := fun v : E d =>
        ⟨fun x => φ x v, (ContinuousLinearMap.apply ℝ Y v).continuous.comp φ.continuous⟩
      map_add' := fun v w => by ext x; exact map_add (φ x) v w
      map_smul' := fun r v => by ext x; exact map_smul (φ x) r v }
    ‖φ‖
    (fun v => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg v))]
      intro x
      exact ((φ x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ x) (norm_nonneg v)))

noncomputable def flipCLM {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NCLM C(T d, NCLM (E d) Y) (NCLM (E d) C(T d, Y)) :=
  LinearMap.mkContinuous
    { toFun := fun φ : C(T d, NCLM (E d) Y) => flipApply φ
      map_add' := fun φ₁ φ₂ => by ext v x; rfl
      map_smul' := fun r φ => by ext v x; rfl }
    1
    (fun φ => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v => by
        rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg v))]
        intro x
        exact ((φ x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ x) (norm_nonneg v)))

lemma contDiff_transMap_nat (d : ℕ) :
    ∀ (n : ℕ) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : C(T d, Y)),
      ContDiff ℝ (n : WithTop ℕ∞) (fun z : E d => f (proj d z)) →
      ContDiff ℝ (n : WithTop ℕ∞) (transMap f) := by
  intro n
  induction n with
  | zero =>
      intro Y _ _ f _
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_transMap f
  | succ n ih =>
      intro Y _ _ f hf
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hf
      obtain ⟨hf_diff, _, hf_cd⟩ := hf
      let df_fun : T d → NCLM (E d) Y :=
        fun x => fderiv ℝ (fun z => f (proj d z)) (Function.surjInv (surjective_proj d) x)
      have hdf_comp : ∀ z : E d, df_fun (proj d z) = fderiv ℝ (fun w => f (proj d w)) z := by
        intro z
        exact fderiv_comp_proj_eq f (Function.surjInv_eq (surjective_proj d) (proj d z))
      have hdf_cont : Continuous df_fun := by
        rw [(isQuotientMap_proj d).continuous_iff]
        have heq : df_fun ∘ proj d = fderiv ℝ (fun w => f (proj d w)) := funext hdf_comp
        rw [heq]
        exact hf_cd.continuous
      let df : C(T d, NCLM (E d) Y) := ⟨df_fun, hdf_cont⟩
      have hhas : ∀ h : E d, HasFDerivAt (transMap f) (flipCLM (transMap df h)) h := by
        intro h
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have huc : UniformContinuous df :=
          CompactSpace.uniformContinuous_of_continuous df.continuous
        rw [Metric.uniformContinuous_iff] at huc
        obtain ⟨η, hη, hηdf⟩ := huc ε hε
        have hproj0 : ContinuousAt (proj d) 0 := (continuous_proj d).continuousAt
        rw [Metric.continuousAt_iff] at hproj0
        obtain ⟨r, hr, hrp⟩ := hproj0 η hη
        filter_upwards [Metric.ball_mem_nhds (0 : E d) hr] with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))]
        intro x
        simp only [ContinuousMap.sub_apply]
        change ‖f (x + proj d (h + v)) - f (x + proj d h) - df (x + proj d h) v‖ ≤ ε * ‖v‖
        obtain ⟨z₀, rfl⟩ := surjective_proj d x
        let ψ : E d → Y := fun w => f (proj d w) - df (proj d z₀ + proj d h) w
        have hψ_diff : ∀ w ∈ Metric.ball (z₀ + h) r,
            HasFDerivAt ψ (df (proj d w) - df (proj d z₀ + proj d h)) w := by
          intro w _
          have h1 := (hf_diff w).hasFDerivAt
          rw [← hdf_comp w] at h1
          exact h1.sub (df (proj d z₀ + proj d h)).hasFDerivAt
        have hψ_bound : ∀ w ∈ Metric.ball (z₀ + h) r,
            ‖df (proj d w) - df (proj d z₀ + proj d h)‖ ≤ ε := by
          intro w hw
          rw [Metric.mem_ball, dist_eq_norm] at hw
          have hdist : dist (proj d w) (proj d z₀ + proj d h) < η := by
            have hsub : proj d w - (proj d z₀ + proj d h) = proj d (w - (z₀ + h)) := by
              rw [proj_sub, proj_add]
            have hp := hrp (by simpa [dist_zero_right] using hw)
            have h0 : proj d 0 = 0 := by ext i; simp [proj]
            rw [h0] at hp
            calc dist (proj d w) (proj d z₀ + proj d h)
                = dist (proj d w - (proj d z₀ + proj d h)) 0 := by
                  simpa [sub_eq_add_neg] using
                    (dist_add_right (proj d w) (proj d z₀ + proj d h) (-(proj d z₀ + proj d h))).symm
              _ = dist (proj d (w - (z₀ + h))) 0 := by rw [hsub]
              _ < η := hp
          rw [← dist_eq_norm]; exact (hηdf hdist).le
        have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := ψ) (f' := fun w => df (proj d w) - df (proj d z₀ + proj d h))
          (s := Metric.ball (z₀ + h) r) (C := ε)
          (fun w hw => (hψ_diff w hw).hasFDerivWithinAt)
          hψ_bound (convex_ball _ _)
          (Metric.mem_ball_self hr)
          (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv)
        have hsub_eq : ψ (z₀ + h + v) - ψ (z₀ + h) =
            f (proj d z₀ + proj d (h + v)) - f (proj d z₀ + proj d h) -
              df (proj d z₀ + proj d h) v := by
          simp only [ψ, proj_add, map_add]
          abel
        rw [hsub_eq, add_sub_cancel_left] at hmvt
        exact hmvt
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun h => (hhas h).differentiableAt, fun htop => absurd htop (by simp), ?_⟩
      have hfderiv_eq : fderiv ℝ (transMap f) = fun h => flipCLM (transMap df h) :=
        funext fun h => (hhas h).fderiv
      rw [hfderiv_eq]
      refine (flipCLM (d := d) (Y := Y)).contDiff.comp (ih df ?_)
      have heq : (fun z : E d => df (proj d z)) = fderiv ℝ (fun w => f (proj d w)) :=
        funext hdf_comp
      rw [heq]
      exact hf_cd

lemma contDiff_transL_proj (d : ℕ) (v₀ : X d)
    (hv₀ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E d => v₀ (proj d z))) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun h : E d => transL d (proj d h) v₀) := by
  rw [contDiff_infty] at hv₀ ⊢
  intro n
  exact contDiff_transMap_nat d n v₀ (hv₀ n)

end OMA.P452872

theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d _hd ε σ _hε _hσ u hsol h0 t ht
  obtain ⟨v₀, hv₀_smooth, hv₀_ae⟩ := h0
  have hv₀_cont : Continuous v₀ :=
    (OMA.P452872.isQuotientMap_proj d).continuous_iff.mpr hv₀_smooth.continuous
  let v₀C : OMA.P452872.X d := ⟨v₀, hv₀_cont⟩
  let u_smooth : ℝ → OMA.S_mo_452872.State d :=
    fun τ => OMA.P452872.toState d (OMA.P452872.globalFlow d ε σ τ v₀C)
  have hu_smooth_sol : OMA.S_mo_452872.IsSolution d ε σ u_smooth :=
    OMA.P452872.isSolution_globalFlow d ε σ v₀C
  have hu0 : u 0 = u_smooth 0 := by
    ext1
    have h1 := ContinuousMap.coeFn_toLp (p := (1 : ℝ≥0∞)) (𝕜 := ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure (OMA.P452872.T d))
      (OMA.P452872.globalFlow d ε σ 0 v₀C)
    filter_upwards [hv₀_ae, h1] with x hx1 hx2
    rw [← hx1]
    change v₀ x = (ContinuousMap.toLp (α := OMA.P452872.T d) (E := ℝ) (1 : ℝ≥0∞)
      (MeasureTheory.volume : MeasureTheory.Measure (OMA.P452872.T d)) ℝ
      (OMA.P452872.globalFlow d ε σ 0 v₀C) : OMA.P452872.T d → ℝ) x
    rw [hx2, OMA.P452872.globalFlow_zero]
    rfl
  have hu_eq : u t = u_smooth t :=
    OMA.P452872.isSolution_unique hsol hu_smooth_sol hu0 t ht
  refine ⟨OMA.P452872.globalFlow d ε σ t v₀C, ?_, ?_⟩
  · have heq : (fun z : OMA.P452872.E d => OMA.P452872.globalFlow d ε σ t v₀C (OMA.P452872.proj d z)) =
        fun z => OMA.P452872.evalCLM d 0
          (OMA.P452872.globalFlow d ε σ t (OMA.P452872.transL d (OMA.P452872.proj d z) v₀C)) := by
      ext z
      rw [OMA.P452872.globalFlow_transL]
      change OMA.P452872.globalFlow d ε σ t v₀C (OMA.P452872.proj d z) =
        OMA.P452872.globalFlow d ε σ t v₀C (0 + OMA.P452872.proj d z)
      rw [zero_add]
    change ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : OMA.P452872.E d => OMA.P452872.globalFlow d ε σ t v₀C (OMA.P452872.proj d z))
    rw [heq]
    exact (OMA.P452872.evalCLM d 0).contDiff.comp
      ((OMA.P452872.contDiff_globalFlow d ε σ t).comp
        (OMA.P452872.contDiff_transL_proj d v₀C hv₀_smooth))
  · rw [hu_eq]
    exact (ContinuousMap.coeFn_toLp (p := (1 : ℝ≥0∞)) (𝕜 := ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure (OMA.P452872.T d))
      (OMA.P452872.globalFlow d ε σ t v₀C)).symm
