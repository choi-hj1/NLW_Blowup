module

public import NLW.Scalar.ControlIntervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.ControlMix
import NLW.Scalar.TransportExclusion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Exclusion for two stationary control measures

Continuous linear coordinates carry each measure and its own control to the
same coordinate space. The mixed stationary measure there produces a complete
controlled trajectory, which can be pulled back with its original action.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace NLW

section Coordinates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem mem_controlInterval_preimage_prod
    (e : Y ≃L[ℝ] X) {S : Set (X × ℝ)} {y : Y} {v : ℝ} :
    v ∈ controlInterval ((fun p : Y × ℝ ↦ (e p.1, p.2)) ⁻¹' S) y ↔
      v ∈ controlInterval S (e y) := by
  rfl

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The weak velocity and rate pairing against a test in linear coordinates equals
the original pairing against the pullback test. -/
theorem integral_control_pairing_map_continuousLinearEquiv
    (e : X ≃L[ℝ] Y) (μ : Measure X) (Z : X → X) (q : X → ℝ)
    {f : Y → ℝ} (hf : Differentiable ℝ f) :
    (∫ y, fderiv ℝ f y (e (Z (e.symm y))) + q (e.symm y) * f y ∂μ.map e) =
      ∫ x, fderiv ℝ (f ∘ e) x (Z x) + q x * (f ∘ e) x ∂μ := by
  have he : MeasurableEmbedding (e : X → Y) := e.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  simp only [fderiv_comp x (hf (e x)) e.differentiableAt, e.fderiv,
    Function.comp_apply, e.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

end Coordinates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : Set X} {S : Set (X × ℝ)}
variable {A : X → ℝ →ᵃ[ℝ] (X × ℝ)} {B : X × (X × ℝ) → ℝ}
variable {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
variable {u₁ u₂ : X → ℝ}

section
variable (hK : IsCompact K) (hS : IsCompact S)
  (hA : Continuous (fun p : X × ℝ ↦ A p.1 p.2))
  (hB : ContinuousOn B (controlIntervalImageGraph S A))
  (hleft : ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v)
  (hu₁ : AEMeasurable u₁ μ₁) (hu₂ : AEMeasurable u₂ μ₂)
  (hμ₁ : ∀ᵐ x ∂μ₁, x ∈ K ∧ u₁ x ∈ controlInterval S x)
  (hμ₂ : ∀ᵐ x ∂μ₂, x ∈ K ∧ u₂ x ∈ controlInterval S x)
  (hweak : ∀ f : X → ℝ, ContDiff ℝ ∞ f →
    (∫ x, fderiv ℝ f x (A x (u₁ x)).1 + (A x (u₁ x)).2 * f x ∂μ₁) +
    (∫ x, fderiv ℝ f x (A x (u₂ x)).1 + (A x (u₂ x)).2 * f x ∂μ₂) = 0)

include hK hS hA hB hleft hu₁ hu₂ hμ₁ hμ₂ hweak

/-- Two finite measures with separate controls and summed ambient weak stationarity
generate an ambient controlled trajectory if their sum is nonzero. The state and action
are jointly Lipschitz and absolutely continuous on every bounded interval. Both oriented
upper action rates are nonpositive. -/
theorem exists_controlled_trajectory_of_summed_ambient_weak_stationarity
    (hne : μ₁ + μ₂ ≠ 0) :
    ∃ (L : ℝ≥0) (x : ℝ → X) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) ∧ MapsTo x univ K ∧ Measurable v ∧ I 0 = 0 ∧
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) ∧
      (∀ k : ℤ, I k ≤ Real.log (16 * (1 + |(k : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (x t) ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) ∧
      (∀ a b, IntervalIntegrable (fun s ↦ (A (x s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A (x s) (v s)).2) ∧
      limsup (fun t ↦ (∫ s in 0..t, (A (x s) (v s)).2) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (A (x s) (v s)).2) / t) atTop ≤ 0 := by
  let n := Module.finrank ℝ X
  let e : X ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ X).equivFunL
  clear_value e n
  let Y := Fin n → ℝ
  let E : (X × ℝ) ≃L[ℝ] (Y × ℝ) := e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let K' : Set Y := e.symm ⁻¹' K
  let S' : Set (Y × ℝ) := (fun p : Y × ℝ ↦ (e.symm p.1, p.2)) ⁻¹' S
  let A' (y : Y) : ℝ →ᵃ[ℝ] (Y × ℝ) :=
    E.toContinuousLinearMap.toLinearMap.toAffineMap.comp (A (e.symm y))
  let J (p : Y × (Y × ℝ)) : X × (X × ℝ) := (e.symm p.1, E.symm p.2)
  have hK' : IsCompact K' := e.symm.toHomeomorph.isCompact_preimage.mpr hK
  have hS' : IsCompact S' := E.symm.toHomeomorph.isCompact_preimage.mpr hS
  have hA' : Continuous (fun p : Y × ℝ ↦ A' p.1 p.2) :=
    E.continuous.comp (hA.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have hS'_fiber (y : Y) (v : ℝ) :
      v ∈ controlInterval S' y ↔ v ∈ controlInterval S (e.symm y) :=
    mem_controlInterval_preimage_prod e.symm
  have hJ : MapsTo J (controlIntervalImageGraph S' A') (controlIntervalImageGraph S A) := by
    rintro p ⟨⟨y, v⟩, hv, rfl⟩
    refine ⟨(e.symm y, v), (hS'_fiber y v).mp hv, ?_⟩
    change (e.symm y, A (e.symm y) v) = (e.symm y, E.symm (E (A (e.symm y) v)))
    rw [E.symm_apply_apply]
  have hB' : ContinuousOn (B ∘ J) (controlIntervalImageGraph S' A') :=
    hB.comp (((e.symm.continuous.comp continuous_fst).prodMk
      (E.symm.continuous.comp continuous_snd)).continuousOn) hJ
  have hleft' (y : Y) (v : ℝ) (hv : v ∈ controlInterval S' y) :
      (B ∘ J) (y, A' y v) = v := by
    change B (e.symm y, E.symm (E (A (e.symm y) v))) = v
    rw [E.symm_apply_apply]
    exact hleft _ _ ((hS'_fiber y v).mp hv)
  have he : MeasurableEmbedding (e : X → Y) := e.toHomeomorph.measurableEmbedding
  have hcontrol {μ : Measure X} {u : X → ℝ} (hu : AEMeasurable u μ)
      (hμ : ∀ᵐ x ∂μ, x ∈ K ∧ u x ∈ controlInterval S x) :
      AEMeasurable (u ∘ e.symm) (μ.map e) ∧
      (∀ᵐ y ∂(μ.map e), y ∈ K' ∧ (u ∘ e.symm) y ∈ controlInterval S' y) := by
    refine ⟨he.aemeasurable_map_iff.mpr ?_, he.ae_map_iff.mpr ?_⟩
    · change AEMeasurable (fun x ↦ u (e.symm (e x))) μ
      simpa only [e.symm_apply_apply] using hu
    · exact hμ.mono fun x hx ↦ by
        simpa only [K', mem_preimage, hS'_fiber, Function.comp_apply, e.symm_apply_apply] using hx
  have hpair (μ : Measure X) (u : X → ℝ) (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ y, fderiv ℝ f y (A' y ((u ∘ e.symm) y)).1 +
        (A' y ((u ∘ e.symm) y)).2 * f y ∂μ.map e) =
        ∫ x, fderiv ℝ (f ∘ e) x (A x (u x)).1 + (A x (u x)).2 * (f ∘ e) x ∂μ :=
    integral_control_pairing_map_continuousLinearEquiv e μ (fun x ↦ (A x (u x)).1)
      (fun x ↦ (A x (u x)).2) (hf.differentiable (by simp))
  obtain ⟨hu₁', hμ₁'⟩ := hcontrol hu₁ hμ₁
  obtain ⟨hu₂', hμ₂'⟩ := hcontrol hu₂ hμ₂
  have hweak' (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ y, fderiv ℝ f y (A' y ((u₁ ∘ e.symm) y)).1 +
        (A' y ((u₁ ∘ e.symm) y)).2 * f y ∂μ₁.map e) +
      (∫ y, fderiv ℝ f y (A' y ((u₂ ∘ e.symm) y)).1 +
        (A' y ((u₂ ∘ e.symm) y)).2 * f y ∂μ₂.map e) = 0 := by
    rw [hpair μ₁ u₁ f hf, hpair μ₂ u₂ f hf]
    exact hweak (f ∘ e) (hf.comp_continuousLinearMap (g := e.toContinuousLinearMap))
  obtain ⟨u, hu, hμ, hstationary⟩ :=
    exists_control_mix_of_ambient_weak_stationarity hS' hA' hu₁' hu₂' hμ₁' hμ₂' hweak'
  have hne' : μ₁.map e + μ₂.map e ≠ 0 := by
    rw [← Measure.map_add _ _ he.measurable]
    exact (Measure.map_ne_zero_iff he.measurable.aemeasurable).2 hne
  obtain ⟨L, y, I, v, hlip, hy, hv, hzero, hlog, hderiv, hint, hforward, hbackward⟩ :=
    exists_controlled_trajectory_of_ambient_weak_stationarity hne' hK' hS' hA' hB'
      hleft' hu.aemeasurable hμ hstationary
  have hlip' : LipschitzWith (‖E.symm.toContinuousLinearMap‖₊ * L)
      (fun t ↦ (e.symm (y t), I t)) :=
    E.symm.toContinuousLinearMap.lipschitzWith.comp hlip
  have hderiv' : ∀ᵐ t ∂volume, v t ∈ controlInterval S (e.symm (y t)) ∧
      HasDerivAt (e.symm ∘ y) (A (e.symm (y t)) (v t)).1 t ∧
      HasDerivAt I (A (e.symm (y t)) (v t)).2 t := by
    filter_upwards [hderiv] with t ht
    refine ⟨(hS'_fiber _ _).mp ht.1, ?_, ht.2.2⟩
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht.2.1
    change HasDerivAt (e.symm ∘ y) (e.symm (e (A (e.symm (y t)) (v t)).1)) t at hd
    simpa only [e.symm_apply_apply] using hd
  exact ⟨‖E.symm.toContinuousLinearMap‖₊ * L, e.symm ∘ y, I, v, hlip', hy, hv, hzero,
    fun _ _ ↦ hlip'.lipschitzOnWith.absolutelyContinuousOnInterval, hlog, hderiv',
    hint, hforward, hbackward⟩

/-- A positive upper linear action rate at one end of every complete admissible
trajectory forces both finite measures with summed ambient weak stationarity to vanish. -/
theorem measures_eq_zero_of_summed_ambient_weak_stationarity
    (hgrowth : ∀ (L : ℝ≥0) (x : ℝ → X) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) → MapsTo x univ K → Measurable v → I 0 = 0 →
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) →
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (x t) ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) →
      (∀ a b, IntervalIntegrable (fun s ↦ (A (x s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A (x s) (v s)).2) →
      0 < limsup (fun t ↦ (∫ s in 0..t, (A (x s) (v s)).2) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (A (x s) (v s)).2) / t) atTop) :
    μ₁ = 0 ∧ μ₂ = 0 := by
  have hzero : μ₁ + μ₂ = 0 := by
    by_contra hne
    obtain ⟨L, x, I, v, hlip, hx, hv, hI, hac, _, hderiv, hint, hforward, hbackward⟩ :=
      exists_controlled_trajectory_of_summed_ambient_weak_stationarity
        hK hS hA hB hleft hu₁ hu₂ hμ₁ hμ₂ hweak hne
    exact (hgrowth L x I v hlip hx hv hI hac hderiv hint).elim
      (not_lt_of_ge hforward) (not_lt_of_ge hbackward)
  refine ⟨le_antisymm ?_ μ₁.zero_le, le_antisymm ?_ μ₂.zero_le⟩
  · rw [← hzero]
    exact Measure.le_add_right le_rfl
  · rw [← hzero]
    exact Measure.le_add_left le_rfl

end

end NLW
