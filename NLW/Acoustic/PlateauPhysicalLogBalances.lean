module

public import NLW.Acoustic.GraphJoinVanishingAssembly

/-! # Physical finite-magnitude cutoffs on the plateau

The cutoff transitions lie in the two intervals where the limiting measure
vanishes. The cutoff is constructed in the physical magnitude and then
pulled back to the compactified carrier.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (Metric.closedBall (0 : Space) 1)

/-- The two smooth transitions delimiting a physical magnitude interval. -/
@[expose] def physicalLogCutoff (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) *
    Real.smoothTransition ((d - t) / (d - c))

private theorem contDiff_physicalLogCutoff (a b c d : ℝ) :
    ContDiff ℝ ∞ (physicalLogCutoff a b c d) := by
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private theorem physicalLogCutoff_nonneg (a b c d t : ℝ) :
    0 ≤ physicalLogCutoff a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem physicalLogCutoff_le_one (a b c d t : ℝ) :
    physicalLogCutoff a b c d t ≤ 1 := by
  unfold physicalLogCutoff
  simpa only [one_mul] using
    mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one

private theorem physicalLogCutoff_eq_zero_left {a b c d t : ℝ}
    (hab : a < b) (ht : t ≤ a) : physicalLogCutoff a b c d t = 0 := by
  unfold physicalLogCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le)), zero_mul]

private theorem physicalLogCutoff_eq_zero_right {a b c d t : ℝ}
    (hcd : c < d) (ht : d ≤ t) : physicalLogCutoff a b c d t = 0 := by
  unfold physicalLogCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hcd.le)), mul_zero]

private theorem physicalLogCutoff_eq_one {a b c d t : ℝ}
    (hab : a < b) (hcd : c < d) (ht : t ∈ Icc b c) :
    physicalLogCutoff a b c d t = 1 := by
  have hl : 1 ≤ (t - a) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
    exact sub_le_sub_right ht.1 a
  have hr : 1 ≤ (d - t) / (d - c) := by
    rw [le_div_iff₀ (sub_pos.mpr hcd), one_mul]
    exact sub_le_sub_left ht.2 d
  simp only [physicalLogCutoff, Real.smoothTransition.one_of_one_le hl,
    Real.smoothTransition.one_of_one_le hr, mul_one]

/-- In step 1 of the proof of Proposition 8.1, the derivative of the physical cutoff is confined to
the two intervals used for the spectral gaps. -/
theorem deriv_physicalLogCutoff_eq_zero_of_not_mem {a b c d t : ℝ}
    (hab : a < b) (hcd : c < d) (ht : t ∉ Icc a b ∪ Icc c d) :
    deriv (physicalLogCutoff a b c d) t = 0 := by
  by_cases ha : t < a
  · have h : physicalLogCutoff a b c d =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (isOpen_Iio.eventually_mem ha).mono fun _ hs ↦
        physicalLogCutoff_eq_zero_left hab (mem_Iio.mp hs).le
    exact h.deriv_eq.trans (deriv_const t 0)
  by_cases hd : d < t
  · have h : physicalLogCutoff a b c d =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (isOpen_Ioi.eventually_mem hd).mono fun _ hs ↦
        physicalLogCutoff_eq_zero_right hcd (mem_Ioi.mp hs).le
    exact h.deriv_eq.trans (deriv_const t 0)
  have hb : b < t := lt_of_not_ge fun h ↦ ht (Or.inl ⟨le_of_not_gt ha, h⟩)
  have hc : t < c := lt_of_not_ge fun h ↦ ht (Or.inr ⟨h, le_of_not_gt hd⟩)
  have h : physicalLogCutoff a b c d =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    (isOpen_Ioo.eventually_mem (show t ∈ Ioo b c from ⟨hb, hc⟩)).mono fun _ hs ↦
      physicalLogCutoff_eq_one hab hcd ⟨hs.1.le, hs.2.le⟩
  exact h.deriv_eq.trans (deriv_const t 1)

/-- Step 1 of the proof of Proposition 8.1. A balance on the unweighted finite face and vanishing
mass in the two transition intervals give stationarity on the rescaled slice for every smooth ray
test. The cutoff is one on the intervening interval. -/
theorem exists_graphJoin_finiteLogFace_stationary_cutoff_of_gap_balance
    {outer δ c : ℝ} (μ : Measure (Carrier outer))
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ)
    {a lo hi d : ℝ} (_ha : 0 < a) (hal : a < lo) (hhd : hi < d)
    {u : Ray → ℝ} (hu : Measurable u)
    (hA : Continuous (fun z : Ray × ℝ ↦ logFaceRayField k m Ω δ c z.1 z.2)) :
    let g (x : Carrier outer) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ν := Measure.map g (μ.restrict (graphJoinFiniteLogFace outer))
    (∀ᵐ x ∂ν, x 10 ∉ Icc a lo ∪ Icc hi d) →
    (∀ F : Ray → ℝ, ContDiff ℝ ∞ F → (∀ x, x 10 ∉ Icc a d → F x = 0) →
      ∫ x, fderiv ℝ F x (logFaceRayField k m Ω δ c x (u x)).1 +
        (logFaceRayField k m Ω δ c x (u x)).2 * F x ∂ν = 0) →
    ∃ ψ : ℝ → ℝ≥0, Measurable ψ ∧ (∀ t, ψ t ≤ 1) ∧
      (∀ t, t / (1 - t) ∈ Icc lo hi → ψ t = 1) ∧
      let νψ := logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer) g
        (fun x ↦ ψ x.val.2.2.2.1)
      (∀ᵐ x ∂νψ, a ≤ x 10) ∧
      ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
        ∫ x, fderiv ℝ f x (logFaceRayField k m Ω δ c x (u x)).1 +
          (logFaceRayField k m Ω δ c x (u x)).2 * f x ∂νψ = 0 := by
  intro g ν hgap hweak
  let χ := physicalLogCutoff a lo hi d
  let π : Ray →L[ℝ] ℝ := ContinuousLinearMap.proj 10
  let ψ (t : ℝ) : ℝ≥0 := Real.toNNReal (χ (t / (1 - t)))
  let w (x : Carrier outer) := ψ x.val.2.2.2.1
  have hχ : ContDiff ℝ ∞ χ := contDiff_physicalLogCutoff _ _ _ _
  have hχ₀ (t : ℝ) : 0 ≤ χ t := physicalLogCutoff_nonneg _ _ _ _ _
  have hψ : Measurable ψ :=
    continuous_real_toNNReal.measurable.comp
      (hχ.continuous.measurable.comp (measurable_id.div (measurable_const.sub measurable_id)))
  have hw : Measurable w := hψ.comp measurable_carrier_u
  have hg : Measurable g :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hwg (x : Carrier outer) : (w x : ℝ) = χ (g x 10) := by
    change (Real.toNNReal (χ (graphJoinCompactMagnitude x.val)) : ℝ) =
      χ (graphJoinRayCoordinates graphJoinCompactMagnitude x.val 10)
    rw [graphJoinRayCoordinates_magnitude, Real.coe_toNNReal _ (hχ₀ _)]
  refine ⟨ψ, hψ, ?_, ?_, ?_, ?_⟩
  · intro t
    apply NNReal.coe_le_coe.mp
    change (Real.toNNReal (χ (t / (1 - t))) : ℝ) ≤ 1
    rw [Real.coe_toNNReal _ (hχ₀ _)]
    exact physicalLogCutoff_le_one _ _ _ _ _
  · intro t ht
    apply NNReal.coe_injective
    change (Real.toNNReal (χ (t / (1 - t))) : ℝ) = 1
    rw [Real.coe_toNNReal _ (hχ₀ _)]
    exact physicalLogCutoff_eq_one hal hhd ht
  · change ∀ᵐ y ∂Measure.map g
      ((μ.restrict (graphJoinFiniteLogFace outer)).withDensity fun x ↦ (w x : ℝ≥0∞)),
        a ≤ y 10
    have hset : MeasurableSet {y : Ray | a ≤ y 10} :=
      measurableSet_le measurable_const π.continuous.measurable
    refine (ae_map_iff hg.aemeasurable hset).mpr ?_
    rw [ae_withDensity_iff hw.coe_nnreal_ennreal]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    change a ≤ g x 10
    by_contra! h
    have hz : (w x : ℝ) = 0 :=
      (hwg x).trans (physicalLogCutoff_eq_zero_left hal h.le)
    have hz' : w x = 0 := NNReal.coe_injective (by simpa only [NNReal.coe_zero] using hz)
    exact hx (by simp [hz'])
  · intro f hf
    let A := logFaceRayField k m Ω δ c
    let L (x : Ray) := fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x
    let F : Ray → ℝ := (fun y : Ray ↦ χ (y 10)) * f
    have hχπ : ContDiff ℝ ∞ (fun y : Ray ↦ χ (y 10)) := hχ.comp π.contDiff
    have hF : ContDiff ℝ ∞ F := hχπ.mul hf
    have hFzero (x : Ray) (hx : x 10 ∉ Icc a d) : F x = 0 := by
      have hz : χ (x 10) = 0 := by
        by_cases h : x 10 < a
        · exact physicalLogCutoff_eq_zero_left hal h.le
        · have h' : d < x 10 := lt_of_not_ge fun hd ↦ hx ⟨le_of_not_gt h, hd⟩
          exact physicalLogCutoff_eq_zero_right hhd h'.le
      change χ (x 10) * f x = 0
      rw [hz, zero_mul]
    have hLm : Measurable L := by
      let G (z : Ray × ℝ) := fderiv ℝ f z.1 (A z.1 z.2).1 + (A z.1 z.2).2 * f z.1
      have hG : Continuous G :=
        (((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply hA.fst).add
          (hA.snd.mul (hf.continuous.comp continuous_fst))
      exact hG.measurable.comp (measurable_id.prodMk hu)
    have hLm' : Measurable (fun x ↦ χ (x 10) * L x) :=
      hχπ.continuous.measurable.mul hLm
    have hweighted :
        ∫ x, χ (x 10) * L x ∂ν = 0 := by
      calc
        (∫ x, χ (x 10) * L x ∂ν) =
            ∫ x, fderiv ℝ F x (A x (u x)).1 + (A x (u x)).2 * F x ∂ν := by
          refine integral_congr_ae (hgap.mono fun x hx ↦ ?_)
          have hdχ : deriv χ (x 10) = 0 :=
            deriv_physicalLogCutoff_eq_zero_of_not_mem hal hhd hx
          have h := logFaceRadialCutoff_transport (k₁ := k) (m := m) Ω δ c
            hχ hf x (u x)
          dsimp only [L, A, F]
          simpa only [hdχ, zero_mul, mul_zero, add_zero] using h
        _ = 0 := hweak F hF hFzero
    change ∫ x, L x ∂logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer) g w = 0
    unfold logFaceRescaledMeasure
    rw [integral_map_of_stronglyMeasurable hg hLm.stronglyMeasurable,
      integral_withDensity_eq_integral_smul hw]
    calc
      (∫ x, w x • L (g x) ∂μ.restrict (graphJoinFiniteLogFace outer)) =
          ∫ x, χ (g x 10) * L (g x) ∂μ.restrict (graphJoinFiniteLogFace outer) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          change (w x : ℝ) * L (g x) = χ (g x 10) * L (g x)
          rw [hwg x]
      _ = ∫ x, χ (x 10) * L x ∂ν :=
        (integral_map_of_stronglyMeasurable hg hLm'.stronglyMeasurable).symm
      _ = 0 := hweighted

end NLW
