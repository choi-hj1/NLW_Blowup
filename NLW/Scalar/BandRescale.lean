module

public import NLW.Scalar.LiftedStationary

/-! # Stationarity under band rescaling

A continuous linear change of coordinates transports the weak stationary
identity by pulling back the test. It also transports almost-everywhere
laws and sets of full measure.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pulling a test back by a continuous linear equivalence pulls its
topological support back by the same equivalence. -/
theorem tsupport_comp_continuousLinearEquiv (T : E ≃L[ℝ] E) (f : E → ℝ) :
    tsupport (f ∘ T) = T ⁻¹' tsupport f :=
  (T.toHomeomorph.preimage_closure (Function.support f)).symm

/-- The pulled-back test has compact support because the inverse
coordinate map is continuous. -/
theorem hasCompactSupport_comp_continuousLinearEquiv (T : E ≃L[ℝ] E)
    {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (f ∘ T) := by
  change IsCompact (tsupport (f ∘ T))
  rw [tsupport_comp_continuousLinearEquiv]
  exact (T.toHomeomorph.image_symm ▸ hf.image T.symm.continuous)

/-- The chain rule identifies the transported stationary integrand at
the image point with the source integrand of the pulled-back test. -/
theorem stationaryIntegrand_comp_continuousLinearEquiv (T : E ≃L[ℝ] E)
    (Z : E → E) (q : E → ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (T x)) :
    stationaryIntegrand (T ∘ Z ∘ T.symm) (q ∘ T.symm) f (T x) =
      stationaryIntegrand Z q (f ∘ T) x := by
  have hderiv := hf.hasFDerivAt.comp x (T : E →L[ℝ] E).hasFDerivAt
  simp only [stationaryIntegrand, Function.comp_apply, T.symm_apply_apply,
    hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The stationary pairing after a linear change of coordinates equals
the source pairing of the pulled-back test. -/
theorem integral_stationaryIntegrand_map_continuousLinearEquiv
    (T : E ≃L[ℝ] E) (Z : E → E) (q : E → ℝ) {f : E → ℝ}
    (hf : Differentiable ℝ f) :
    (∫ y, stationaryIntegrand (T ∘ Z ∘ T.symm) (q ∘ T.symm) f y ∂μ.map T) =
      ∫ x, stationaryIntegrand Z q (f ∘ T) x ∂μ := by
  have hT : MeasurableEmbedding (T : E → E) := T.toHomeomorph.measurableEmbedding
  rw [hT.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    stationaryIntegrand_comp_continuousLinearEquiv T Z q (hf (T x)))

/-- The stationary integrand is integrable after the coordinate change
exactly when the source integrand for the pulled-back test is integrable. -/
theorem integrable_stationaryIntegrand_map_continuousLinearEquiv_iff
    (T : E ≃L[ℝ] E) (Z : E → E) (q : E → ℝ) {f : E → ℝ}
    (hf : Differentiable ℝ f) :
    Integrable (stationaryIntegrand (T ∘ Z ∘ T.symm) (q ∘ T.symm) f) (μ.map T) ↔
      Integrable (stationaryIntegrand Z q (f ∘ T)) μ := by
  have hT : MeasurableEmbedding (T : E → E) := T.toHomeomorph.measurableEmbedding
  rw [hT.integrable_map_iff]
  exact integrable_congr (Eventually.of_forall fun x ↦
    stationaryIntegrand_comp_continuousLinearEquiv T Z q (hf (T x)))

/-- Weak stationarity for smooth compactly supported tests passes to the
pushforward with the conjugated vector field and the pulled-back rate. -/
theorem integral_stationaryIntegrand_map_continuousLinearEquiv_eq_zero
    (T : E ≃L[ℝ] E) {Z : E → E} {q : E → ℝ}
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ y, stationaryIntegrand (T ∘ Z ∘ T.symm) (q ∘ T.symm) f y ∂μ.map T) = 0 := by
  rw [integral_stationaryIntegrand_map_continuousLinearEquiv T Z q
    (hf.differentiable (by simp))]
  exact hstationary _ (hf.comp T.contDiff) (hasCompactSupport_comp_continuousLinearEquiv T hfc)

/-- A law on source coordinates holds almost everywhere exactly when
its pullback by the inverse holds almost everywhere for the pushforward. -/
theorem ae_map_continuousLinearEquiv_iff (T : E ≃L[ℝ] E) (P : E → Prop) :
    (∀ᵐ y ∂μ.map T, P (T.symm y)) ↔ ∀ᵐ x ∂μ, P x := by
  let e := T.toHomeomorph.toMeasurableEquiv
  change (∀ᵐ y ∂μ.map e, P (e.symm y)) ↔ _
  rw [← e.map_ae μ, eventually_map]
  simp only [e.symm_apply_apply]

/-- Concentration on a source set is equivalent to concentration on
its image under the coordinate change. -/
theorem ae_mem_image_map_continuousLinearEquiv_iff (T : E ≃L[ℝ] E) (K : Set E) :
    (∀ᵐ y ∂μ.map T, y ∈ T '' K) ↔ ∀ᵐ x ∂μ, x ∈ K := by
  have himage : T '' K = T.symm ⁻¹' K :=
    (congrFun T.toHomeomorph.preimage_symm K).symm
  rw [himage]
  exact ae_map_continuousLinearEquiv_iff T (· ∈ K)

/-- A measure carried by a compact set remains carried by the compact
image set under the coordinate change. -/
theorem isCompact_image_and_map_compl_eq_zero (T : E ≃L[ℝ] E) {K : Set E}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    IsCompact (T '' K) ∧ μ.map T (T '' K)ᶜ = 0 :=
  ⟨hK.image T.continuous, mem_ae_iff.mp ((ae_mem_image_map_continuousLinearEquiv_iff T K).mpr hμ)⟩

end NLW
