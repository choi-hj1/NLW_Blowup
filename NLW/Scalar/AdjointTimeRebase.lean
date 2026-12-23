module

public import NLW.Scalar.AdjointPair
public import NLW.Scalar.CarrierCutoff
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Translation of the scalar adjoint in time

A new time origin translates the coefficients, the compact test, and the residual.
The spatial Fourier transform acts on each time slice, so all the weighted norms
in the two adjoint inequalities are invariant under this change of origin.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

/-- The old coordinates as a function of the new time and the same spatial point. -/
@[expose] def adjointTimeRebase {X : Type*} [TopologicalSpace X] (a₀ : ℝ) :
    (ℝ × X) ≃ₜ (ℝ × X) :=
  (Homeomorph.addRight a₀).prodCongr (Homeomorph.refl X)

/-- Translation adds the endpoint to the time coordinate only. -/
@[simp]
theorem adjointTimeRebase_apply {X : Type*} [TopologicalSpace X] (a₀ : ℝ) (z : ℝ × X) :
    adjointTimeRebase a₀ z = (z.1 + a₀, z.2) := rfl

/-- The new time coordinate is the old time minus the endpoint. -/
@[simp]
theorem adjointTimeRebase_symm_apply {X : Type*} [TopologicalSpace X] (a₀ : ℝ) (z : ℝ × X) :
    (adjointTimeRebase a₀).symm z = (z.1 - a₀, z.2) := by
  apply (adjointTimeRebase a₀).injective
  rw [Homeomorph.apply_symm_apply, adjointTimeRebase_apply, sub_add_cancel]

/-- Lebesgue translation in time preserves the product with any s-finite spatial measure. -/
theorem measurePreserving_adjointTimeRebase {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [SFinite μ] (a₀ : ℝ) :
    MeasurePreserving (adjointTimeRebase a₀) (volume.prod μ) (volume.prod μ) :=
  (measurePreserving_add_right volume a₀).prod (MeasurePreserving.id μ)

/-- Translation preserves the extended Lebesgue norm on the product. -/
theorem eLpNorm_adjointTimeRebase {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [SFinite μ] (a₀ : ℝ) (q : ℝ≥0∞) (f : ℝ × X → E) :
    eLpNorm (f ∘ adjointTimeRebase a₀) q (volume.prod μ) =
      eLpNorm f q (volume.prod μ) := by
  let e := (adjointTimeRebase (X := X) a₀).toMeasurableEquiv
  have he := MeasurableEmbedding.eLpNorm_map_measure
    (g := f) (p := q) (μ := volume.prod μ) e.measurableEmbedding
  change eLpNorm f q (Measure.map (adjointTimeRebase a₀) (volume.prod μ)) =
    eLpNorm (f ∘ adjointTimeRebase a₀) q (volume.prod μ) at he
  rw [(measurePreserving_adjointTimeRebase μ a₀).map_eq] at he
  exact he.symm

/-- Membership in the Lebesgue space is preserved in both directions. -/
theorem memLp_adjointTimeRebase_iff {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [SFinite μ] (a₀ : ℝ) (q : ℝ≥0∞) (f : ℝ × X → E) :
    MemLp (f ∘ adjointTimeRebase a₀) q (volume.prod μ) ↔
      MemLp f q (volume.prod μ) := by
  let e := (adjointTimeRebase (X := X) a₀).toMeasurableEquiv
  have he := MeasurableEmbedding.memLp_map_measure_iff
    (g := f) (p := q) (μ := volume.prod μ) e.measurableEmbedding
  change MemLp f q (Measure.map (adjointTimeRebase a₀) (volume.prod μ)) ↔
    MemLp (f ∘ adjointTimeRebase a₀) q (volume.prod μ) at he
  rw [(measurePreserving_adjointTimeRebase μ a₀).map_eq] at he
  exact he.symm

/-- Translation preserves the real-valued Lebesgue norm on the product. -/
theorem lpNorm_adjointTimeRebase {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [SFinite μ] (a₀ : ℝ) (q : ℝ≥0∞) (f : ℝ × X → E) :
    lpNorm (f ∘ adjointTimeRebase a₀) q (volume.prod μ) =
      lpNorm f q (volume.prod μ) :=
  congrArg ENNReal.toReal (eLpNorm_adjointTimeRebase μ a₀ q f)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem adjointTimeRebase_eq_add (a₀ : ℝ) :
    (adjointTimeRebase a₀ : ScalarCoordinates n → ScalarCoordinates n) =
      fun z ↦ z + (a₀, 0) := by
  funext z
  rcases z with ⟨t, y⟩
  simp only [adjointTimeRebase_apply, Prod.mk_add_mk, add_zero]

/-- A smooth compact test remains smooth and compact after translation. An
endpoint strictly before its support becomes a strict positive-time restriction. -/
theorem adjointTimeRebase_test {w : ScalarCoordinates n → E} {a₀ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hbefore : ∀ z ∈ tsupport w, a₀ < z.1) :
    ContDiff ℝ ∞ (w ∘ adjointTimeRebase a₀) ∧
      HasCompactSupport (w ∘ adjointTimeRebase a₀) ∧
      ∀ z ∈ tsupport (w ∘ adjointTimeRebase a₀), 0 < z.1 := by
  refine ⟨hw.comp ?_, hc.comp_homeomorph _, ?_⟩
  · rw [adjointTimeRebase_eq_add]
    exact contDiff_id.add contDiff_const
  · intro z hz
    rw [tsupport_comp_eq_preimage] at hz
    have hb := hbefore (adjointTimeRebase a₀ z) hz
    rw [adjointTimeRebase_apply] at hb
    exact (lt_add_iff_pos_left _).mp hb

/-- A constant directional derivative pulls back under the new time coordinate. -/
theorem fderiv_comp_adjointTimeRebase (a₀ : ℝ) (u : ScalarCoordinates n → E)
    (z : ScalarCoordinates n) :
    fderiv ℝ (u ∘ adjointTimeRebase a₀) z = fderiv ℝ u (adjointTimeRebase a₀ z) := by
  rw [adjointTimeRebase_eq_add]
  exact fderiv_comp_add_right (a₀, 0)

/-- The derivative of a time-only shift translates with that shift. -/
theorem deriv_adjointTimeRebase (a₀ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ c (s + a₀)) t = deriv c (t + a₀) :=
  deriv_comp_add_const c a₀ t

/-- The half-divergence transport intertwines with time translation. -/
theorem scalarTransport_adjointTimeRebase (a₀ : ℝ)
    (B : Fin n → ScalarCoordinates n → ℝ) (u : ScalarCoordinates n → E) :
    scalarTransport (fun i ↦ B i ∘ adjointTimeRebase a₀) (u ∘ adjointTimeRebase a₀) =
      scalarTransport B u ∘ adjointTimeRebase a₀ := by
  ext z
  simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.smul_apply', Function.comp_apply, fderiv_comp_adjointTimeRebase,
    show ∀ i, (B i ∘ adjointTimeRebase a₀) • (u ∘ adjointTimeRebase a₀) =
      (B i • u) ∘ adjointTimeRebase a₀ from fun _ ↦ rfl]

/-- Spatial divergence form intertwines with time translation. -/
theorem scalarDivergenceOperator_adjointTimeRebase (a₀ : ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (u : ScalarCoordinates n → E) :
    scalarDivergenceOperator (fun i j ↦ g i j ∘ adjointTimeRebase a₀)
        (u ∘ adjointTimeRebase a₀) =
      scalarDivergenceOperator g u ∘ adjointTimeRebase a₀ := by
  have hflux (i : Fin n) :
      (∑ j, (g i j ∘ adjointTimeRebase a₀) •
          fun z ↦ fderiv ℝ (u ∘ adjointTimeRebase a₀) z (scalarSpatialDirection j)) =
        (∑ j, g i j • fun z ↦ fderiv ℝ u z (scalarSpatialDirection j)) ∘
          adjointTimeRebase a₀ := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply', Function.comp_apply,
      fderiv_comp_adjointTimeRebase]
  funext z
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, hflux, Function.comp_apply]
  simp only [fderiv_comp_adjointTimeRebase]

/-- The scalar differential expression with a time-dependent shift, with the
same transport and divergence form as `scalarShiftedOperator`. The inner
multiplication by the shift is differentiated by the outer transport. -/
@[expose] noncomputable def scalarTimeShiftedOperator
    (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ → ℝ) (u : ScalarCoordinates n → E) : ScalarCoordinates n → E :=
  let A := fun w ↦ scalarTransport B w + (fun z : ScalarCoordinates n ↦ c z.1) • w
  A (A u) + scalarDivergenceOperator g u + V • u

/-- A constant time shift recovers the operator of the formal adjoint pair. -/
theorem scalarTimeShiftedOperator_const (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ) (u : ScalarCoordinates n → E) :
    scalarTimeShiftedOperator B g V (fun _ ↦ c) u =
      scalarShiftedOperator B g V c u := rfl

/-- The full expression for the shifted adjoint intertwines with translation,
including the term from differentiating a variable shift. -/
theorem scalarTimeShiftedOperator_adjointTimeRebase (a₀ : ℝ)
    (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ → ℝ) (u : ScalarCoordinates n → E) :
    scalarTimeShiftedOperator (fun i ↦ B i ∘ adjointTimeRebase a₀)
        (fun i j ↦ g i j ∘ adjointTimeRebase a₀) (V ∘ adjointTimeRebase a₀)
        (fun t ↦ c (t + a₀)) (u ∘ adjointTimeRebase a₀) =
      scalarTimeShiftedOperator B g V c u ∘ adjointTimeRebase a₀ := by
  let A := fun w : ScalarCoordinates n → E ↦ scalarTransport B w + (fun z : ScalarCoordinates n ↦ c z.1) • w
  let A' := fun w : ScalarCoordinates n → E ↦
    scalarTransport (fun i ↦ B i ∘ adjointTimeRebase a₀) w +
      (fun z : ScalarCoordinates n ↦ c (z.1 + a₀)) • w
  have hA (w : ScalarCoordinates n → E) :
      A' (w ∘ adjointTimeRebase a₀) = A w ∘ adjointTimeRebase a₀ := by
    dsimp only [A, A']
    rw [scalarTransport_adjointTimeRebase]
    rfl
  change A' (A' (u ∘ adjointTimeRebase a₀)) + _ + _ = (A (A u) + _ + _) ∘ _
  rw [hA, hA, scalarDivergenceOperator_adjointTimeRebase]
  rfl

/-- The operator of the formal adjoint pair intertwines for either constant shift. -/
theorem scalarShiftedOperator_adjointTimeRebase (a₀ : ℝ)
    (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ) (u : ScalarCoordinates n → E) :
    scalarShiftedOperator (fun i ↦ B i ∘ adjointTimeRebase a₀)
        (fun i j ↦ g i j ∘ adjointTimeRebase a₀) (V ∘ adjointTimeRebase a₀) c
        (u ∘ adjointTimeRebase a₀) =
      scalarShiftedOperator B g V c u ∘ adjointTimeRebase a₀ := by
  simpa only [scalarTimeShiftedOperator_const] using
    scalarTimeShiftedOperator_adjointTimeRebase a₀ B g V (fun _ ↦ c) u

/-- The residual of the translated test has the same spacetime Lebesgue norm. -/
theorem lpNorm_scalarTimeShiftedOperator_adjointTimeRebase (a₀ : ℝ)
    (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ → ℝ) (u : ScalarCoordinates n → E) :
    lpNorm (scalarTimeShiftedOperator (fun i ↦ B i ∘ adjointTimeRebase a₀)
        (fun i j ↦ g i j ∘ adjointTimeRebase a₀) (V ∘ adjointTimeRebase a₀)
        (fun t ↦ c (t + a₀)) (u ∘ adjointTimeRebase a₀)) 2 volume =
      lpNorm (scalarTimeShiftedOperator B g V c u) 2 volume := by
  rw [scalarTimeShiftedOperator_adjointTimeRebase, Measure.volume_eq_prod]
  exact lpNorm_adjointTimeRebase volume a₀ 2 _

/-- The rebased scale starts at the old value of the scale at the new origin. -/
theorem carrierScale_adjointTimeRebase (h δ a₀ t : ℝ) :
    carrierScale h δ (t + a₀) = carrierScale (h * Real.exp (-δ * a₀)) δ t := by
  rw [carrierScale, carrierScale, mul_add, add_comm (-δ * t), Real.exp_add, mul_assoc]

/-- The fast oscillator phase uses the rebased scale with no additional shift. -/
theorem carrier_phase_adjointTimeRebase (h δ a₀ t : ℝ) :
    1 / (δ * carrierScale h δ (t + a₀)) =
      1 / (δ * ((h * Real.exp (-δ * a₀)) * Real.exp (-δ * t))) := by
  rw [carrierScale_adjointTimeRebase, carrierScale]

/-- On the phase torus, translation adds the initial angle `Ω a₀ / ε`.
The arbitrary period can be specialized to `2 * Real.pi`. -/
theorem adjoint_torus_angle_rebase (T : ℝ) (Ω : Fin 2 → ℝ) (ε a₀ t : ℝ) :
    (fun i ↦ (↑(Ω i * (t + a₀) / ε) : AddCircle T)) =
      (fun i ↦ (↑(Ω i * a₀ / ε) : AddCircle T)) +
        (fun i ↦ (↑(Ω i * t / ε) : AddCircle T)) := by
  funext i
  rw [Pi.add_apply, ← AddCircle.coe_add]
  congr 1
  rw [mul_add, add_div, add_comm]

/-- The rapidly oscillating potential retains its form with the new initial
scale, while the remainder potential is pulled back by time translation. -/
theorem adjoint_potential_rebase (a₀ h δ : ℝ) (p : ℕ) (P : ℝ → ℝ)
    (W : ScalarCoordinates n → ℝ) :
    (fun z ↦ (carrierScale h δ z.1)⁻¹ ^ 2 * (p : ℝ) *
        P (1 / (δ * carrierScale h δ z.1)) ^ (p - 1) + W z) ∘ adjointTimeRebase a₀ =
      (fun z ↦ (carrierScale (h * Real.exp (-δ * a₀)) δ z.1)⁻¹ ^ 2 * (p : ℝ) *
        P (1 / (δ * carrierScale (h * Real.exp (-δ * a₀)) δ z.1)) ^ (p - 1) +
        (W ∘ adjointTimeRebase a₀) z) := by
  funext z
  simp only [Function.comp_apply, adjointTimeRebase_apply, carrierScale_adjointTimeRebase]

/-- Spatial Fourier transform of a time slice, with Euclidean frequency norm. -/
@[expose] noncomputable def adjointSpatialFourier (w : ScalarCoordinates n → ℂ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕 (fun y : EuclideanSpace ℝ (Fin n) ↦ w (z.1, y.ofLp)) z.2

/-- The spatial Fourier transform commutes with translation in time. -/
theorem adjointSpatialFourier_adjointTimeRebase (a₀ : ℝ) (w : ScalarCoordinates n → ℂ) :
    adjointSpatialFourier (w ∘ adjointTimeRebase a₀) =
      adjointSpatialFourier w ∘ adjointTimeRebase a₀ := by
  funext z
  simp only [adjointSpatialFourier, Function.comp_apply, adjointTimeRebase_apply]

/-- A Fourier multiplier depending on the carrier scale has an invariant
spacetime norm when the initial scale is also rebased. -/
theorem lpNorm_adjointSpatialFourier_adjointTimeRebase (a₀ h δ : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (w : ScalarCoordinates n → ℂ) :
    lpNorm (fun z ↦ m (carrierScale (h * Real.exp (-δ * a₀)) δ z.1) z.2 •
        adjointSpatialFourier (w ∘ adjointTimeRebase a₀) z) 2 volume =
      lpNorm (fun z ↦ m (carrierScale h δ z.1) z.2 • adjointSpatialFourier w z) 2 volume := by
  rw [adjointSpatialFourier_adjointTimeRebase, Measure.volume_eq_prod]
  simpa only [Function.comp_def, adjointTimeRebase_apply, carrierScale_adjointTimeRebase] using
    lpNorm_adjointTimeRebase volume a₀ 2
      (fun z ↦ m (carrierScale h δ z.1) z.2 • adjointSpatialFourier w z)

/-- Both basic-adjoint left-hand norms and the large-shift low-frequency norm
are invariant. The frequency magnitudes are Euclidean Japanese brackets. -/
theorem lpNorm_adjoint_fourier_terms_rebase (a₀ h δ : ℝ) (w : ScalarCoordinates n → ℂ) :
    let h' := h * Real.exp (-δ * a₀)
    let w' := w ∘ adjointTimeRebase a₀
    let d := fun u : ScalarCoordinates n → ℂ ↦ fun z ↦ fderiv ℝ u z (1, 0)
    let r := fun H (ξ : EuclideanSpace ℝ (Fin n)) ↦ min 1 (H * japaneseBracket ξ)
    let low := fun (H : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) ↦
      if H * japaneseBracket ξ ≤ 2 then H⁻¹ else 0
    (lpNorm (fun z ↦ japaneseBracket z.2 • adjointSpatialFourier w' z) 2 volume =
      lpNorm (fun z ↦ japaneseBracket z.2 • adjointSpatialFourier w z) 2 volume) ∧
    (lpNorm (fun z ↦ r (carrierScale h' δ z.1) z.2 • adjointSpatialFourier (d w') z) 2 volume =
      lpNorm (fun z ↦ r (carrierScale h δ z.1) z.2 • adjointSpatialFourier (d w) z) 2 volume) ∧
    (lpNorm (fun z ↦ low (carrierScale h' δ z.1) z.2 • adjointSpatialFourier w' z) 2 volume =
      lpNorm (fun z ↦ low (carrierScale h δ z.1) z.2 • adjointSpatialFourier w z) 2 volume) := by
  dsimp only
  simp only [fderiv_comp_adjointTimeRebase]
  exact ⟨lpNorm_adjointSpatialFourier_adjointTimeRebase a₀ h δ (fun _ ↦ japaneseBracket) w,
    lpNorm_adjointSpatialFourier_adjointTimeRebase a₀ h δ
      (fun H ξ ↦ min 1 (H * japaneseBracket ξ)) (fun z ↦ fderiv ℝ w z (1, 0)),
    lpNorm_adjointSpatialFourier_adjointTimeRebase a₀ h δ
      (fun H ξ ↦ if H * japaneseBracket ξ ≤ 2 then H⁻¹ else 0) w⟩

/-- The unweighted time derivative in the large-shift estimate preserves its
physical spacetime norm. -/
theorem lpNorm_adjoint_time_derivative_rebase (a₀ : ℝ) (w : ScalarCoordinates n → E) :
    lpNorm (fun z ↦ fderiv ℝ (w ∘ adjointTimeRebase a₀) z (1, 0)) 2 volume =
      lpNorm (fun z ↦ fderiv ℝ w z (1, 0)) 2 volume := by
  rw [Measure.volume_eq_prod]
  simp only [fderiv_comp_adjointTimeRebase]
  exact lpNorm_adjointTimeRebase volume a₀ 2 (fun z ↦ fderiv ℝ w z (1, 0))

/-- The inverse-scale term in the large-shift estimate preserves its physical
spacetime norm. -/
theorem lpNorm_adjoint_inv_scale_rebase (a₀ h δ : ℝ) (w : ScalarCoordinates n → E) :
    lpNorm (fun z ↦ (carrierScale (h * Real.exp (-δ * a₀)) δ z.1)⁻¹ •
        w (adjointTimeRebase a₀ z)) 2 volume =
      lpNorm (fun z ↦ (carrierScale h δ z.1)⁻¹ • w z) 2 volume := by
  rw [Measure.volume_eq_prod]
  simpa only [Function.comp_def, adjointTimeRebase_apply, carrierScale_adjointTimeRebase] using
    lpNorm_adjointTimeRebase volume a₀ 2
      (fun z ↦ (carrierScale h δ z.1)⁻¹ • w z)

omit [NormedSpace ℝ E] in
/-- The range of scales attained on the test support is independent of the
choice of time origin. -/
theorem carrierScale_image_tsupport_adjointTimeRebase (a₀ h δ : ℝ) (w : ScalarCoordinates n → E) :
    (fun z : ScalarCoordinates n ↦ carrierScale (h * Real.exp (-δ * a₀)) δ z.1) ''
        tsupport (w ∘ adjointTimeRebase a₀) =
      (fun z : ScalarCoordinates n ↦ carrierScale h δ z.1) '' tsupport w := by
  rw [tsupport_comp_eq_preimage]
  have he : (fun z : ScalarCoordinates n ↦ carrierScale (h * Real.exp (-δ * a₀)) δ z.1) =
      (fun z : ScalarCoordinates n ↦ carrierScale h δ z.1) ∘ adjointTimeRebase a₀ := by
    funext z
    simp only [Function.comp_apply, adjointTimeRebase_apply, carrierScale_adjointTimeRebase]
  rw [he, image_comp, image_preimage_eq _ (adjointTimeRebase a₀).surjective]

omit [NormedSpace ℝ E] in
/-- A positive decaying scale can be rebased just before a nonempty compact
test support at positive times, with the new initial value below twice the
largest scale on the support. -/
theorem exists_adjointTimeRebase_scale_lt_two_sSup {w : ScalarCoordinates n → E}
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hc : HasCompactSupport w)
    (hne : (tsupport w).Nonempty) (hpos : ∀ z ∈ tsupport w, 0 < z.1) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ (∀ z ∈ tsupport w, a₀ < z.1) ∧
      h * Real.exp (-δ * a₀) <
        2 * sSup ((fun z : ScalarCoordinates n ↦ carrierScale h δ z.1) '' tsupport w) := by
  obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn hne continuous_fst.continuousOn
  have hlog : 0 < Real.log 2 / δ := div_pos (Real.log_pos (by norm_num)) hδ
  obtain ⟨a₀, ha₀, ham⟩ := exists_between (max_lt (hpos m hm) (sub_lt_self m.1 hlog))
  refine ⟨a₀, (le_max_left _ _).trans ha₀.le, fun z hz ↦ ham.trans_le (hmin hz), ?_⟩
  have hgap : m.1 - Real.log 2 / δ < a₀ := (le_max_right _ _).trans_lt ha₀
  have hexp : -δ * a₀ < Real.log 2 + -δ * m.1 := by
    have := (lt_div_iff₀ hδ).mp (show m.1 - a₀ < Real.log 2 / δ by linarith only [hgap])
    linarith only [this]
  have hscale : h * Real.exp (-δ * a₀) < 2 * carrierScale h δ m.1 := by
    have he := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hh
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    simpa only [carrierScale, mul_left_comm h 2] using he
  have hcompact : IsCompact ((fun z : ScalarCoordinates n ↦ carrierScale h δ z.1) '' tsupport w) :=
    hc.image (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  have hle := le_csSup hcompact.bddAbove
    (mem_image_of_mem (fun z : ScalarCoordinates n ↦ carrierScale h δ z.1) hm)
  exact hscale.trans_le (mul_le_mul_of_nonneg_left hle (by norm_num))

end NLW
