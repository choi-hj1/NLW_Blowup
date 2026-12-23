module

public import NLW.Acoustic.ShiftedCommutedTangential

import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! # Strong tangential slots of periodic Dirichlet jets

Compact sampling identifies the derivative of a translated smooth value slot.
The isometric mean-value estimate gives a uniform quotient bound, which
passes to the energy closure and identifies the strong derivative there.
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

noncomputable section

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "Chart" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space
local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "W" => PeriodicEnergySlots I R
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)
local notation "S∞" => Lp ℝ ∞ (periodicEnergyMeasure R)

private theorem strongSlots_translate_zero (a : S₂) :
    periodicEnergySourceTranslate R 0 a = a := by
  have he : periodicEnergyShift 0 = (id : Domain → Domain) := by
    funext z
    exact Prod.ext (add_zero z.1) rfl
  have h (g : Domain → Domain) (hg : g = id)
      (hm : MeasurePreserving g (periodicEnergyMeasure R) (periodicEnergyMeasure R)) :
      Lp.compMeasurePreserving g hm a = a := by
    subst g
    exact Lp.compMeasurePreserving_id_apply a
  exact h _ he _

private theorem strongSlots_lp_eq_zero_of_neg (hR : R < 0) (a : S₂) : a = 0 := by
  have hμ : periodicEnergyMeasure R = 0 := by
    rw [periodicEnergyMeasure, Metric.closedBall_eq_empty.mpr hR,
      Measure.restrict_empty, Measure.prod_zero]
  have hae : ae (periodicEnergyMeasure R) = ⊥ := by rw [hμ, ae_zero]
  apply Lp.ext
  rw [hae]
  exact Filter.eventually_bot

private theorem hasDerivAt_periodicEnergyValue_core (k : I) (φ : ℝ →+ OuterTorus)
    (hφ : ∀ t : ℝ, periodicEnergyCover (t • d k) = (φ t, 0))
    (f : periodicDirichletCore R) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ periodicEnergySourceTranslate R (φ u)
      ((periodicDirichletCoreInclusion d R f).val none))
      (periodicEnergySourceTranslate R (φ t)
        ((periodicDirichletCoreInclusion d R f).val (some k))) t := by
  by_cases hR : 0 ≤ R
  · let K := PeriodicEnergyCell R
    let s := periodicEnergySample R hR
    let ν := (periodicEnergyMeasure R).map s
    have hs : MeasurePreserving s (periodicEnergyMeasure R) ν :=
      ⟨measurable_periodicEnergySample R hR, rfl⟩
    let J : C(K, ℝ) →L[ℝ] S₂ :=
      (Lp.compMeasurePreservingₗᵢ ℝ s hs).toContinuousLinearMap.comp
        (ContinuousMap.toLp 2 ν ℝ)
    have hsample (u : ℝ) (i : Option I) (b : C(K, ℝ))
        (hb : ∀ x : K, b x = periodicEnergyJet d f.val
          (periodicEnergyCover (periodicEnergyCellInclusion R x + u • d k)) i) :
        J b = periodicEnergySourceTranslate R (φ u)
          ((periodicDirichletCoreInclusion d R f).val i) := by
      let a := (memLp_periodicEnergyJet d f i).toLp _
      let hm := measurePreserving_periodicEnergyShift R (φ u)
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 ν ℝ b) hs,
        hs.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp ν (𝕜 := ℝ) (p := 2) b),
        Lp.coeFn_compMeasurePreserving a hm,
        hm.quasiMeasurePreserving.ae (memLp_periodicEnergyJet d f i).coeFn_toLp,
        periodicEnergySample_cover_ae R hR] with z hz₁ hz₂ hz₃ hz₄ hz₅
      have hshift : periodicEnergyCover (periodicEnergyCellInclusion R (s z) + u • d k) =
          periodicEnergyShift (φ u) z := by
        rw [periodicEnergyCover_add, hz₅, hφ]
        exact Prod.ext rfl (add_zero z.2)
      change (Lp.compMeasurePreserving s hs (ContinuousMap.toLp 2 ν ℝ b)) z =
        (Lp.compMeasurePreserving (periodicEnergyShift (φ u)) hm a) z
      rw [hz₁, hz₃, Function.comp_apply, Function.comp_apply, hz₂, hz₄, hb, hshift]
    let F : Chart → ℝ := f.val ∘ periodicEnergyCover
    let X : Chart × K → Chart := fun p ↦ periodicEnergyCellInclusion R p.2 + p.1
    have hX : Continuous X :=
      ((periodicEnergyCellInclusion R).continuous.comp continuous_snd).add continuous_fst
    have hf : Differentiable ℝ F := f.property.1.differentiable (by simp)
    let g : C(Chart × K, ℝ) := ⟨F ∘ X, f.property.1.continuous.comp hX⟩
    let D : C(Chart × K, Chart →L[ℝ] ℝ) :=
      ⟨fun p ↦ fderiv ℝ F (X p), (f.property.1.continuous_fderiv (by simp)).comp hX⟩
    have hD (a : Chart) (x : K) : HasFDerivAt (fun y ↦ g (y, x)) (D (a, x)) a := by
      change HasFDerivAt (fun y ↦ F (periodicEnergyCellInclusion R x + y))
        (fderiv ℝ F (X (a, x))) a
      have h := (hf (X (a, x))).hasFDerivAt.comp a
        ((hasFDerivAt_id a).const_add (periodicEnergyCellInclusion R x))
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h
    have hline : HasDerivAt (fun u : ℝ ↦ u • d k) (d k) t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (d k))
    have hc := (hasFDerivAt_curry g D hD (t • d k)).comp_hasDerivAt t hline
    have hp : HasDerivAt (fun u : ℝ ↦ J (g.curry (u • d k)))
        (J (evalDerivative (D.curry (t • d k)) (d k))) t :=
      J.hasFDerivAt.comp_hasDerivAt t hc
    have hvalue (u : ℝ) : J (g.curry (u • d k)) =
        periodicEnergySourceTranslate R (φ u)
          ((periodicDirichletCoreInclusion d R f).val none) :=
      hsample u none _ (fun _ ↦ rfl)
    have hderiv : J (evalDerivative (D.curry (t • d k)) (d k)) =
        periodicEnergySourceTranslate R (φ t)
          ((periodicDirichletCoreInclusion d R f).val (some k)) := by
      apply hsample t (some k)
      intro x
      exact (periodicEnergyJet_some_cover d hf (X (t • d k, x)) k).symm
    rw [hderiv] at hp
    exact hp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hvalue u).symm)
  · have hz := strongSlots_lp_eq_zero_of_neg R (lt_of_not_ge hR)
    rw [hz (periodicEnergySourceTranslate R (φ t)
      ((periodicDirichletCoreInclusion d R f).val (some k)))]
    exact (hasDerivAt_const t (0 : S₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ hz (periodicEnergySourceTranslate R (φ u)
        ((periodicDirichletCoreInclusion d R f).val none)))

private theorem norm_periodicEnergyValue_core_differenceQuotient_le
    (k : I) (φ : ℝ →+ OuterTorus)
    (hφ : ∀ t : ℝ, periodicEnergyCover (t • d k) = (φ t, 0))
    (f : periodicDirichletCore R) (t : ℝ) :
    ‖t⁻¹ • (periodicEnergySourceTranslate R (φ t)
      ((periodicDirichletCoreInclusion d R f).val none) -
      (periodicDirichletCoreInclusion d R f).val none)‖ ≤
      ‖(periodicDirichletCoreInclusion d R f).val (some k)‖ := by
  let a := (periodicDirichletCoreInclusion d R f).val none
  let b := (periodicDirichletCoreInclusion d R f).val (some k)
  change ‖t⁻¹ • (periodicEnergySourceTranslate R (φ t) a - a)‖ ≤ ‖b‖
  by_cases ht : t = 0
  · simp only [ht, inv_zero, zero_smul, norm_zero, norm_nonneg]
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ periodicEnergySourceTranslate R (φ (t * y)) a)
        (t • periodicEnergySourceTranslate R (φ (t * x)) b) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_periodicEnergyValue_core d R k φ hφ f (t * x)).scomp x
        ((hasDerivAt_id x).const_mul t)
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ ↦ (hd x).hasDerivWithinAt)
    (C := ‖t‖ * ‖b‖) (fun x _ ↦ by rw [norm_smul, LinearIsometry.norm_map])
  simp only [mul_one, mul_zero, map_zero, strongSlots_translate_zero] at hnorm
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  exact (div_le_iff₀ (norm_pos_iff.mpr ht)).2 (hnorm.trans_eq (mul_comm _ _))

private def strongSlotsQuotient (φ : ℝ →+ OuterTorus) (t : ℝ) : V →L[ℝ] S₂ :=
  t⁻¹ • (((periodicEnergySourceTranslate R (φ t)).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ S₂).comp (periodicEnergyProj d R none))

/-- The value-slot difference quotient is bounded by the matching tangential slot. -/
theorem norm_periodicEnergyValue_differenceQuotient_le
    (k : I) (φ : ℝ →+ OuterTorus)
    (hφ : ∀ t : ℝ, periodicEnergyCover (t • d k) = (φ t, 0))
    (v : V) (t : ℝ) :
    ‖t⁻¹ • (periodicEnergySourceTranslate R (φ t) (v.val none) - v.val none)‖ ≤
      ‖v.val (some k)‖ := by
  change ‖strongSlotsQuotient d R φ t v‖ ≤ ‖periodicEnergyProj d R (some k) v‖
  exact isClosed_property (denseRange_periodicDirichletCoreInclusion d R)
    (isClosed_le (strongSlotsQuotient d R φ t).continuous.norm
      (periodicEnergyProj d R (some k)).continuous.norm)
    (fun f ↦ norm_periodicEnergyValue_core_differenceQuotient_le d R k φ hφ f t) v

/-- The strong `L²` tangential derivative of the value slot is the matching jet slot (Section 5.5,
and Proposition 5.3(ii) for the derivatives along `Ω`). -/
theorem tendsto_periodicEnergyValue_differenceQuotient
    (k : I) (φ : ℝ →+ OuterTorus)
    (hφ : ∀ t : ℝ, periodicEnergyCover (t • d k) = (φ t, 0))
    (v : V) :
    Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (φ t) (v.val none) - v.val none))
      (𝓝[≠] 0) (𝓝 (v.val (some k))) := by
  let Q := strongSlotsQuotient d R φ
  let P := periodicEnergyProj d R (some k)
  change Tendsto (fun t : ℝ ↦ Q t v) (𝓝[≠] 0) (𝓝 (P v))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp
    (denseRange_periodicDirichletCoreInclusion d R) v (ε / 3) hthird
  let w := periodicDirichletCoreInclusion d R f
  have hcore : Tendsto (fun t : ℝ ↦ Q t w) (𝓝[≠] 0) (𝓝 (P w)) := by
    change Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (φ t) (w.val none) - w.val none))
      (𝓝[≠] 0) (𝓝 (w.val (some k)))
    have h := (hasDerivAt_periodicEnergyValue_core d R k φ hφ f 0).tendsto_slope_zero
    simpa only [zero_add, map_zero, strongSlots_translate_zero] using h
  have hP : dist (P w) (P v) ≤ dist v w := by
    calc
      dist (P w) (P v) = ‖P (v - w)‖ := by
        rw [dist_comm (P w) (P v), dist_eq_norm, map_sub]
      _ ≤ ‖v - w‖ := norm_periodicDirichletEnergy_slot_le d R (v - w) (some k)
      _ = dist v w := (dist_eq_norm v w).symm
  filter_upwards [Metric.tendsto_nhds.mp hcore (ε / 3) hthird] with t ht
  have hQ : dist (Q t v) (Q t w) ≤ dist v w := by
    have h : ‖Q t (v - w)‖ ≤ ‖P (v - w)‖ :=
      norm_periodicEnergyValue_differenceQuotient_le d R k φ hφ (v - w) t
    have hslot : ‖P (v - w)‖ ≤ ‖v - w‖ :=
      norm_periodicDirichletEnergy_slot_le d R (v - w) (some k)
    simpa only [dist_eq_norm, map_sub] using h.trans hslot
  have hnear : dist v w < ε / 3 := hf
  calc
    dist (Q t v) (P v) ≤
        dist (Q t v) (Q t w) + dist (Q t w) (P w) + dist (P w) (P v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith only [hQ, hP, ht, hnear]

/-- Tangential absorption for matched torus flows (Section 5.5, and Proposition 5.3(ii) for the
small variation of the coefficients along `Ω`). -/
theorem sum_norm_tangentialDerivative_le_of_matchingDirections [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I) {C ε : ℝ}
    (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (σ : W), (∀ k ∈ T, σ (some k) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hθ : ∀ k ∈ T, ∀ t : ℝ, periodicEnergyCover (t • d k) = (θ k t, 0))
    {u : V} {s : W} (hs : ∀ k ∈ T, s (some k) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    {u' : I → V} (hu' : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicDirichletTranslate d R (θ k t) u - u)) (𝓝[≠] 0) (𝓝 (u' k)))
    {s' : I → W} (hs' : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySlotTranslate R (θ j t) s - s)) (𝓝[≠] 0) (𝓝 (s' j)))
    {A' : I → PeriodicEnergyCoefficients I R} (hA' : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' j)))
    {A'' : I → I → Option I → S∞}
    (hA'' : ∀ j ∈ T, ∀ k ∈ T, ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (θ k t) (A' j i (some k)) - A' j i (some k))) (𝓝[≠] 0)
        (𝓝 (A'' j k i)))
    (hε : ∀ j ∈ T, ∀ k ∈ T, ∀ i, ‖A' j i (some k)‖ ≤ ε)
    (hsmall : C * ε * (Fintype.card (Option I) * T.card) < 1) :
    ∑ j ∈ T, ‖u' j‖ ≤ C * (∑ j ∈ T, (‖s' j‖ + ‖periodicEnergyFlux R (A' j) u.val‖ +
        ∑ k ∈ T, ∑ i, ‖A'' j k i‖ * ‖u‖)) /
      (1 - C * ε * (Fintype.card (Option I) * T.card)) := by
  exact sum_norm_tangentialDerivative_le d R A θ T hC h0
    (fun k hk v ↦ tendsto_periodicEnergyValue_differenceQuotient d R k (θ k) (hθ k hk) v)
    hs hu hu' hs' hA' hA'' hε hsmall

end

end NLW
