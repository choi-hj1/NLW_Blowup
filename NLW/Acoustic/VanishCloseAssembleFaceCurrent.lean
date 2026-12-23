module

public import NLW.Acoustic.VanishCloseAssembleFaceOperator
public import NLW.Acoustic.VanishCloseRowsEvolution

import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integrated derivative of the current

Lemmas 8.9 and 8.10: the derivative of the pairing `⟨Op(G) U, Y⟩` of the displacement `U = H⁻¹ ŵ`
with a second field `Y` is integrable in time and its integral vanishes, for fields with compact
support.

* `inner_assembleClm`: the pairings as inner products of `L²`-valued curves.
* `integrable_assemble_pairing`: integrability in time of the pairings.
* `integral_assemble_current`: the integral of the derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

variable {G : PS × Space → ℝ} {δ : ℝ} {Ω : ℝ × ℝ} {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient}

/-- The pairing of the operator of a test as an inner product. -/
theorem inner_assembleClm (hG : AssembleTest G) (h : ℝ) (ϑ : WeylPhaseAmbient) {u w : L²} {f g : Space → ℂ}
    (hu : u =ᵐ[volume] g) (hw : w =ᵐ[volume] f) :
    inner ℂ u (assembleClm G h ϑ w) = ∫ x, assembleOp G h ϑ f x * conj (g x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [assembleClm_ae hG h ϑ w, hu] with x h₁ h₂
  have h₃ : assembleOp G h ϑ w x = assembleOp G h ϑ f x := by
    refine integral_congr_ae ?_
    filter_upwards [((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae hw]
      with z hz
    rw [hz]
  rw [h₁, h₂, h₃]
  rfl

/-- The slice of the spatial Fourier transform of a test field. -/
@[expose] def assembleFieldSlice (u : CT → ℂ) (t : ℝ) : L² := rowsSlice (scalarSpatialFourier u) t

section Field

variable {u : CT → ℂ}

theorem assembleFieldSlice_ae (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (t : ℝ) :
    assembleFieldSlice u t =ᵐ[volume] fun x ↦ scalarSpatialFourier u (t, x) :=
  rowsSlice_ae ((memLp_scalarSpatialFourier_of_continuous hu.continuous hc).2.1 t)

private theorem isTest_timeDeriv (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ContDiff ℝ ∞ (scalarTimeDeriv u) ∧ HasCompactSupport (scalarTimeDeriv u) :=
  ⟨(hu.fderiv_right (by simp)).clm_apply contDiff_const, hc.fderiv_apply ℝ (1, 0)⟩

theorem hasDerivAt_assembleFieldSlice (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (t : ℝ) :
    HasDerivAt (assembleFieldSlice u) (assembleFieldSlice (scalarTimeDeriv u) t) t := by
  have hm : RowsMultiplier (fun _ _ ↦ 1) (fun _ _ ↦ 0) :=
    ⟨measurable_const, measurable_const, fun _ _ ↦ hasDerivAt_const _ _, fun _ ↦ ⟨1, fun _ _ x ↦ by
      have h := one_le_japaneseBracket x
      simpa using ⟨h, zero_le_one.trans h⟩⟩⟩
  have h := hasDerivAt_rowsSlice_weighted hm hu hc t
  have e₁ : rowsWeighted (fun _ _ ↦ 1) u = scalarSpatialFourier u := funext fun z ↦ one_smul ℝ _
  have e₂ : (fun z ↦ rowsWeighted (fun _ _ ↦ 0) u z + rowsWeighted (fun _ _ ↦ 1) (scalarTimeDeriv u) z) =
      scalarSpatialFourier (scalarTimeDeriv u) := funext fun z ↦ by
    simp only [rowsWeighted, zero_smul, one_smul, zero_add]
  rw [e₁, e₂] at h
  exact h

theorem continuous_assembleFieldSlice (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Continuous (assembleFieldSlice u) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_assembleFieldSlice hu hc t).continuousAt

/-- The transform vanishes at the times off the support. -/
theorem assemble_fourier_slice_zero {t : ℝ} (h : ∀ x ∈ tsupport u, x.1 ≠ t) (x : Space) :
    scalarSpatialFourier u (t, x) = 0 := by
  have h₀ : u ∘ scalarSliceMap t = fun _ ↦ 0 := funext fun y ↦
    image_eq_zero_of_notMem_tsupport (f := u) (x := scalarSliceMap t y) fun hy ↦
      h (scalarSliceMap t y) hy rfl
  unfold scalarSpatialFourier
  rw [h₀, Real.fourier_eq]
  simp

theorem hasCompactSupport_assembleFieldSlice (hc : HasCompactSupport u) :
    HasCompactSupport (assembleFieldSlice u) := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun t ht ↦ ?_
  exact rowsSlice_eq_zero fun x ↦ assemble_fourier_slice_zero (fun z hz h ↦ ht ⟨z, hz, h⟩) x

end Field

theorem AssembleFlow.continuous (hF : AssembleFlow δ Ω H θ) : Continuous H ∧ Continuous θ :=
  ⟨continuous_iff_continuousAt.mpr fun t ↦ (hF.scale t).continuousAt,
    continuous_iff_continuousAt.mpr fun t ↦ (hF.phase t).continuousAt⟩

theorem continuous_assembleClm (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) :
    Continuous fun t ↦ assembleClm G (H t) (θ t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_assembleClm hG hF t).continuousAt

variable {v w : CT → ℂ}

/-- The displacement as a curve in `L²`. -/
@[expose] def assembleDisplacementSlice (H : ℝ → ℝ) (v : CT → ℂ) (t : ℝ) : L² :=
  ((H t)⁻¹ : ℝ) • assembleFieldSlice v t

theorem assembleDisplacementSlice_ae (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (H : ℝ → ℝ) (t : ℝ) :
    assembleDisplacementSlice H v t =ᵐ[volume] fun x ↦ assembleDisplacement H v (t, x) := by
  filter_upwards [Lp.coeFn_smul ((H t)⁻¹ : ℝ) (assembleFieldSlice v t), assembleFieldSlice_ae hv hc t]
    with x h₁ h₂
  rw [assembleDisplacementSlice, h₁, Pi.smul_apply, h₂, Complex.real_smul]
  rfl

theorem continuous_assembleDisplacementSlice (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hF : AssembleFlow δ Ω H θ) (hH : ∀ t, 0 < H t) : Continuous (assembleDisplacementSlice H v) :=
  (hF.continuous.1.inv₀ fun t ↦ (hH t).ne').smul (continuous_assembleFieldSlice hv hc)

theorem hasCompactSupport_assembleDisplacementSlice (hc : HasCompactSupport v) (H : ℝ → ℝ) :
    HasCompactSupport (assembleDisplacementSlice H v) :=
  (hasCompactSupport_assembleFieldSlice hc).smul_left (f := fun t ↦ (H t)⁻¹)

/-- The pairings of the displacement with a test field and with itself are integrable in time. -/
theorem integrable_assemble_pairing (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) (hH : ∀ t, 0 < H t)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    Integrable (fun t ↦ ∫ x, assembleOp G (H t) (θ t) (fun x ↦ assembleDisplacement H v (t, x)) x *
        conj (scalarSpatialFourier w (t, x))) ∧
      Integrable fun t ↦ ∫ x, assembleOp G (H t) (θ t) (fun x ↦ assembleDisplacement H v (t, x)) x *
        conj (assembleDisplacement H v (t, x)) := by
  have hU := continuous_assembleDisplacementSlice hv hvc hF hH
  have hUc := hasCompactSupport_assembleDisplacementSlice hvc H
  have hA : Continuous fun t ↦ assembleClm G (H t) (θ t) (assembleDisplacementSlice H v t) :=
    (continuous_assembleClm hG hF).clm_apply hU
  have key {g : ℝ → L²} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable fun t ↦ inner ℂ (g t) (assembleClm G (H t) (θ t) (assembleDisplacementSlice H v t)) := by
    refine (hg.inner hA).integrable_of_hasCompactSupport (hgc.mono fun t ht h ↦ ht ?_)
    dsimp only
    rw [h, inner_zero_left]
  constructor
  · refine (key (continuous_assembleFieldSlice hw hwc) (hasCompactSupport_assembleFieldSlice hwc)).congr
      (.of_forall fun t ↦ ?_)
    exact inner_assembleClm hG _ _ (assembleFieldSlice_ae hw hwc t) (assembleDisplacementSlice_ae hv hvc H t)
  · refine (key hU hUc).congr (.of_forall fun t ↦ ?_)
    exact inner_assembleClm hG _ _ (assembleDisplacementSlice_ae hv hvc H t)
      (assembleDisplacementSlice_ae hv hvc H t)

/-- Lemmas 8.9 and 8.10: the derivative of the pairing `⟨Op(G) U, ŵ₂⟩` of the displacement `U = H⁻¹
v̂` with the transform of a second test field `w` is integrable in time, and its integral vanishes.
-/
theorem integral_assemble_current (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) (hH : ∀ t, 0 < H t)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let R (t : ℝ) : ℂ :=
      (∫ x, assembleOp G (H t) (θ t) (fun x ↦ assembleDisplacement H v (t, x)) x *
        conj (scalarSpatialFourier (scalarTimeDeriv w) (t, x))) +
      (∫ x, assembleOp (assembleTimeSymbol δ Ω G) (H t) (θ t) (fun x ↦ assembleDisplacement H v (t, x)) x *
        conj (scalarSpatialFourier w (t, x))) +
      ∫ x, assembleOp G (H t) (θ t) (fun x ↦ δ * assembleDisplacement H v (t, x) +
        ((H t : ℝ) : ℂ)⁻¹ * scalarSpatialFourier (scalarTimeDeriv v) (t, x)) x *
          conj (scalarSpatialFourier w (t, x))
    Integrable R ∧ ∫ t, R t = 0 := by
  intro R
  have hG' := hG.timeSymbol δ Ω
  obtain ⟨hv', hvc'⟩ := isTest_timeDeriv hv hvc
  obtain ⟨hw', hwc'⟩ := isTest_timeDeriv hw hwc
  let A (t : ℝ) := assembleClm G (H t) (θ t)
  let A' (t : ℝ) := assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t)
  let U := assembleDisplacementSlice H v
  let Y := assembleFieldSlice w
  let U' (t : ℝ) : L² := δ • U t + ((H t)⁻¹ : ℝ) • assembleFieldSlice (scalarTimeDeriv v) t
  have hU : ∀ t, HasDerivAt U (U' t) t := fun t ↦ by
    have h₁ : HasDerivAt (fun t ↦ (H t)⁻¹) (δ * (H t)⁻¹) t := by
      refine ((hF.scale t).fun_inv (hH t).ne').congr_deriv ?_
      have := (hH t).ne'
      field_simp
    refine (h₁.smul (hasDerivAt_assembleFieldSlice hv hvc t)).congr_deriv ?_
    simp only [U', U, assembleDisplacementSlice, smul_smul]
    exact add_comm _ _
  have hAU (t : ℝ) : HasDerivAt (fun s ↦ A s (U s)) (A' t (U t) + A t (U' t)) t := by
    have h₁ := (ContinuousLinearMap.restrictScalarsL ℂ L² L² ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_assembleClm hG hF t)
    exact h₁.clm_apply (hU t)
  let E (t : ℝ) : ℂ := inner ℂ (Y t) (A t (U t))
  let E' (t : ℝ) : ℂ := inner ℂ (Y t) (A' t (U t) + A t (U' t)) +
    inner ℂ (assembleFieldSlice (scalarTimeDeriv w) t) (A t (U t))
  have hE (t : ℝ) : HasDerivAt E (E' t) t :=
    (hasDerivAt_assembleFieldSlice hw hwc t).inner ℂ (hAU t)
  have cU : Continuous U := continuous_assembleDisplacementSlice hv hvc hF hH
  have cU' : Continuous U' := (cU.const_smul δ).add ((hF.continuous.1.inv₀ fun t ↦ (hH t).ne').smul
    (continuous_assembleFieldSlice hv' hvc'))
  have cA : Continuous A := continuous_assembleClm hG hF
  have cA' : Continuous A' := continuous_assembleClm hG' hF
  have cY : Continuous Y := continuous_assembleFieldSlice hw hwc
  have cE' : Continuous E' := (cY.inner ((cA'.clm_apply cU).add (cA.clm_apply cU'))).add
    ((continuous_assembleFieldSlice hw' hwc').inner (cA.clm_apply cU))
  have sE : HasCompactSupport E := (hasCompactSupport_assembleFieldSlice hwc).mono fun t ht h ↦ ht (by
    simp only [E, Y]
    rw [h, inner_zero_left])
  have sE' : HasCompactSupport E' := by
    have h := sE.deriv
    rwa [show deriv E = E' from funext fun t ↦ (hE t).deriv] at h
  have iE' : Integrable E' := cE'.integrable_of_hasCompactSupport sE'
  have iE : Integrable E := (continuous_iff_continuousAt.mpr fun t ↦
    (hE t).continuousAt).integrable_of_hasCompactSupport sE
  have h₀ : ∫ t, E' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hE iE' iE
  have hR (t : ℝ) : E' t = R t := by
    have aU := assembleDisplacementSlice_ae hv hvc H t
    have aY := assembleFieldSlice_ae hw hwc t
    have aU' : U' t =ᵐ[volume] fun x ↦ δ * assembleDisplacement H v (t, x) +
        ((H t : ℝ) : ℂ)⁻¹ * scalarSpatialFourier (scalarTimeDeriv v) (t, x) := by
      filter_upwards [Lp.coeFn_add (δ • U t) (((H t)⁻¹ : ℝ) • assembleFieldSlice (scalarTimeDeriv v) t),
        Lp.coeFn_smul δ (U t), Lp.coeFn_smul ((H t)⁻¹ : ℝ) (assembleFieldSlice (scalarTimeDeriv v) t), aU,
        assembleFieldSlice_ae hv' hvc' t] with x h₁ h₂ h₃ h₄ h₅
      rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, h₅, Complex.real_smul,
        Complex.real_smul, Complex.ofReal_inv]
    simp only [E', R]
    rw [inner_add_right, inner_assembleClm hG' _ _ aY aU, inner_assembleClm hG _ _ aY aU',
      inner_assembleClm hG _ _ (assembleFieldSlice_ae hw' hwc' t) aU]
    ring
  rw [show E' = R from funext hR] at iE' h₀
  exact ⟨iE', h₀⟩

end NLW
