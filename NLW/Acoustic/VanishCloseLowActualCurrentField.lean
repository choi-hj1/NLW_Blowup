module

public import NLW.Acoustic.VanishCloseLowActualData
public import NLW.Acoustic.VanishCloseLowActualTransport
public import NLW.Acoustic.VanishCloseLowPreRadian
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.VanishCloseLowActualResidual
import all NLW.Acoustic.VanishCloseLowActualTransport
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.PhysicalCarrierClosure
import NLW.Acoustic.VanishCloseLowActualTransform
import NLW.Scalar.AdjointWindowNorms
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut transport of a displacement

Section 8.5 and step 4 of the proof of Lemma 8.11. The current of a displacement `w` is the
imaginary part of the pairing of the cut transport `Π₁ D w` with the position component, where the
cutoff `Π₁` has its transition at `H ⟨ξ⟩ ≈ η` in the ordinary Fourier variable. In angular
frequencies the cutoff is `1` up to a symbol of order zero with support in `H ⟨ξ / 2π⟩ ≤ 2 η`.

* `vanishCloseLowActualCutTransport`: the cut transport, in angular frequencies.
* `vanishCloseLowTwoPi_cutTransport`: it is `vanishClosePositiveTransport` in the Fourier variable.
* `exists_lowActual_velocityCut_symbol`: the cutoff is a symbol.
* `vanishCloseLowActualCutTransport_le`: the sizes of the cut transport.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- The cutoff `P₁` with its transition at `H ⟨ξ⟩ ≈ η`, in angular frequencies. -/
@[expose] def vanishCloseLowActualVelocityCut (η : ℝ) (H : ℝ → ℝ) (t : ℝ) (ξ : Space) : ℝ :=
  Real.smoothTransition (H t / η * J ((2 * Real.pi)⁻¹ • ξ) - 1)

/-- The cut transport `P₁ D w` of a displacement, in angular frequencies. -/
@[expose] def vanishCloseLowActualCutTransport (η : ℝ) (H : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (w : CT → ℂ)
    (x : FT) : ℂ :=
  (vanishCloseLowActualVelocityCut η H x.1 x.2 : ℂ) * 𝓟 (scalarTransport B w) x

/-- In the ordinary Fourier variable the cut transport is the second field of the basic pair. -/
theorem vanishCloseLowTwoPi_cutTransport (η : ℝ) (H : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (w : CT → ℂ) :
    vanishCloseLowTwoPi (vanishCloseLowActualCutTransport η H B w) =
      vanishClosePositiveTransport η H B w := by
  funext x
  have h₁ : vanishCloseLowTwoPi (vanishCloseLowActualCutTransport η H B w) x =
      (vanishCloseLowActualVelocityCut η H x.1 (adjointAngularFrequency x.2) : ℂ) *
        vanishCloseLowTwoPi (𝓟 (scalarTransport B w)) x := (mul_smul_comm _ _ _).symm
  have h₂ : vanishCloseLowActualVelocityCut η H x.1 (adjointAngularFrequency x.2) =
      carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H x.1 / η) x.2 := by
    rw [vanishCloseLowActualVelocityCut, adjointAngularFrequency_apply,
      inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0), carrierP]
  rw [h₁, vanishCloseLowTwoPi_profile, h₂, vanishClosePositiveTransport, Complex.real_smul]

section Symbol

private theorem root_dilated (ξ : Space) : vanishCloseLowActualRoot
    (((2 * Real.pi)⁻¹ ^ 2) • ContinuousLinearMap.id ℝ Space) ξ = J ((2 * Real.pi)⁻¹ • ξ) := by
  have h₁ : ⟪ξ, (((2 * Real.pi)⁻¹ ^ 2) • ContinuousLinearMap.id ℝ Space) ξ⟫_ℝ =
      ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by
    change ⟪ξ, ((2 * Real.pi)⁻¹ ^ 2) • ξ⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  rw [vanishCloseLowActualRoot, h₁, japaneseBracket]

/-- The complement of the cutoff is a symbol of order zero, uniformly in the scale. -/
theorem exists_lowActual_velocityCut_symbol (K : Set Space) (y₀ : Space) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ}, (∀ t, 0 < H t) → Measurable H →
      VanishCloseLowActualSymbol K y₀ 0 C
        fun t _ ξ ↦ ((1 - vanishCloseLowActualVelocityCut η H t ξ : ℝ) : ℂ) := by
  let χ (a : ℝ) : ℝ := 1 - Real.smoothTransition (a / η - 1)
  have hχ : VanishCloseLowActualCutoffProfile η (2 * η) χ := by
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.div_const η).sub contDiff_const)), fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have h : a / η - 1 ≤ 0 := sub_nonpos.2 ((div_le_one hη).2 ha)
      simp only [χ, Real.smoothTransition.zero_of_nonpos h, sub_zero]
    · have h : 1 ≤ a / η - 1 := by
        have h₁ : 2 ≤ a / η := (le_div_iff₀ hη).2 ha
        linarith only [h₁]
      simp only [χ, Real.smoothTransition.one_of_one_le h, sub_self]
  obtain ⟨B, hB₀, hB⟩ := exists_jets_le hχ
  let F : Space →L[ℝ] Space := ((2 * Real.pi)⁻¹ ^ 2) • ContinuousLinearMap.id ℝ Space
  have hκ : 0 < (2 * Real.pi)⁻¹ ^ 2 := by positivity
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_profile_symbol K y₀ ‖F‖ (2 * η) B hκ hB₀
  refine ⟨C, hC₀, fun {H} hH hHm ↦ ?_⟩
  have hfield : VanishCloseLowActualField K y₀ ‖F‖ fun _ _ ↦ F := by
    refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hprof : VanishCloseLowActualProfile (2 * η) B fun _ a ↦ (χ a : ℂ) :=
    ⟨fun _ ↦ Complex.ofRealCLM.contDiff.comp hχ.smooth,
      (Complex.measurable_ofReal.comp hχ.smooth.continuous.measurable).comp measurable_snd,
      fun _ n hn a ↦ hB n hn a, fun _ a ha ↦ by rw [hχ.zero a ha.le, Complex.ofReal_zero]⟩
  have h₁ := hC hfield (fun _ _ v ↦ by
    change _ ≤ ⟪v, ((2 * Real.pi)⁻¹ ^ 2) • v⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]) hprof hH hHm
  refine (congrArg (VanishCloseLowActualSymbol K y₀ 0 C) (funext fun t ↦ funext fun _ ↦ funext fun ξ ↦
    congrArg Complex.ofReal ?_)).mp h₁
  change 1 - Real.smoothTransition (H t * vanishCloseLowActualRoot F ξ / η - 1) = _
  rw [root_dilated, vanishCloseLowActualVelocityCut, div_mul_eq_mul_div]

end Symbol

section Size

variable {η : ℝ} {H : ℝ → ℝ} {B : Fin 3 → CT → ℝ} {w : CT → ℂ}

theorem abs_vanishCloseLowActualVelocityCut_le (t : ℝ) (ξ : Space) :
    |vanishCloseLowActualVelocityCut η H t ξ| ≤ 1 := by
  rw [vanishCloseLowActualVelocityCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem bracket_dilated_le (ξ : Space) : J ((2 * Real.pi)⁻¹ • ξ) ≤ J ξ := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  rw [japaneseBracket, japaneseBracket, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ 2))
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hπ)

/-- Where the cutoff does not vanish the scaled frequency is at least `η`. -/
theorem le_of_vanishCloseLowActualVelocityCut_ne_zero (hη : 0 < η) (hH : ∀ t, 0 < H t) {t : ℝ}
    {ξ : Space} (h : vanishCloseLowActualVelocityCut η H t ξ ≠ 0) : η ≤ H t * J ξ := by
  by_contra hn
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have h₁ := (mul_le_mul_of_nonneg_left (bracket_dilated_le ξ) (hH t).le).trans (not_le.1 hn).le
  rw [div_mul_eq_mul_div]
  exact sub_nonpos.2 ((div_le_one hη).2 h₁)

theorem measurable_vanishCloseLowActualVelocityCut (hH : Measurable H) :
    Measurable fun x : FT ↦ vanishCloseLowActualVelocityCut η H x.1 x.2 := by
  have hJ : Continuous fun ξ : Space ↦ J ((2 * Real.pi)⁻¹ • ξ) := by
    unfold japaneseBracket
    fun_prop
  exact Real.smoothTransition.continuous.measurable.comp ((((hH.comp measurable_fst).div_const η).mul
    (hJ.measurable.comp measurable_snd)).sub_const 1)

/-- The cut transport of a displacement is bounded in `L²` by the saturated transport, and its norm of
order minus one is bounded by the norm of `H D w`. -/
theorem vanishCloseLowActualCutTransport_le (hη : 0 < η) (hη₁ : η ≤ 1) (hH : ∀ t, 0 < H t)
    (hHm : Measurable H) (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) {N ε : ℝ}
    (hsat : MemLp (vanishCloseLowActualSaturated H B w) 2 volume)
    (hN : lpNorm (vanishCloseLowActualSaturated H B w) 2 volume ≤ N)
    (hε : Le 0 (fun x : FT ↦ (H x.1 : ℂ) * 𝓟 (scalarTransport B w) x) ε) :
    VanishCloseLowActualBounded (vanishCloseLowActualCutTransport η H B w) ∧
      Le 0 (vanishCloseLowActualCutTransport η H B w) (√2 / η * N) ∧
      Le (-1) (vanishCloseLowActualCutTransport η H B w) (η⁻¹ * ε) := by
  let T := scalarTransport B w
  have hT : ContDiff ℝ ∞ T := carrier_transport_smooth hB hw
  have hTc : HasCompactSupport T := hc.of_isClosed_subset (isClosed_tsupport _)
    (carrier_transport_support w)
  have hd := physicalCarrierAngularProfile_decay hT hTc
  have hcm := measurable_vanishCloseLowActualVelocityCut (η := η) hHm
  have hm : Measurable (vanishCloseLowActualCutTransport η H B w) :=
    (Complex.measurable_ofReal.comp hcm).mul hd.measurable
  have hn (x : FT) : ‖vanishCloseLowActualCutTransport η H B w x‖ =
      |vanishCloseLowActualVelocityCut η H x.1 x.2| * ‖𝓟 T x‖ := by
    rw [vanishCloseLowActualCutTransport, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨⟨hm, fun t ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hd.bounded.bound t
    refine ⟨C, fun ξ ↦ ?_⟩
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_vanishCloseLowActualVelocityCut_le _ _)).trans
      (hC ξ)
  · -- the comparison with the saturated transport, in the Fourier variable
    obtain ⟨h₁, h₂⟩ := physicalCarrierAngularProfile_weight T (vanishCloseLowActualVelocityCut η H)
    have hle (x : FT) : ‖vanishCloseLowActualVelocityCut η H x.1 (adjointAngularFrequency x.2) •
        scalarSpatialFourier T x‖ ≤ √2 / η * ‖vanishCloseLowActualSaturated H B w x‖ := by
      have h₃ : vanishCloseLowActualSaturated H B w x =
          carrierR (H x.1) (adjointAngularFrequency x.2) • scalarSpatialFourier T x := by
        rw [vanishCloseLowActualSaturated, scalarSpatialFourier_time_smul, smul_smul, carrierR,
          mul_comm]
      obtain ⟨h₄, -⟩ := carrierR_compare (hH x.1).le (adjointAngularFrequency x.2)
      have hR : 0 ≤ carrierR (H x.1) (adjointAngularFrequency x.2) :=
        nonneg_of_mul_nonneg_right ((le_min zero_le_one (mul_nonneg (hH x.1).le
          (japaneseBracket_pos _).le)).trans h₄) (by positivity)
      rw [h₃, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hR, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h0 : vanishCloseLowActualVelocityCut η H x.1 (adjointAngularFrequency x.2) = 0
      · rw [h0, abs_zero]
        positivity
      · refine (abs_vanishCloseLowActualVelocityCut_le _ _).trans ?_
        have h₅ := (le_min hη₁ (le_of_vanishCloseLowActualVelocityCut_ne_zero hη hH h0)).trans h₄
        rwa [div_mul_eq_mul_div, one_le_div hη]
    have hmF : Measurable fun x : FT ↦ vanishCloseLowActualVelocityCut η H x.1
        (adjointAngularFrequency x.2) • scalarSpatialFourier T x :=
      (hcm.comp (measurable_fst.prodMk (adjointAngularFrequency.measurable.comp measurable_snd))).smul
        (measurable_scalarSpatialFourier hT.continuous)
    have h₆ := memLp_and_lpNorm_le_of_bound hmF.aestronglyMeasurable hsat
      (by positivity : 0 ≤ √2 / η) hle
    have he : (fun x : FT ↦ vanishCloseLowActualVelocityCut η H x.1 x.2 • 𝓟 T x) =
        vanishCloseLowActualCutTransport η H B w := funext fun x ↦ Complex.real_smul
    have hw₀ : spatialFourierWeight 0 (vanishCloseLowActualCutTransport η H B w) =
        vanishCloseLowActualCutTransport η H B w := by
      funext x
      simp only [spatialFourierWeight, Real.rpow_zero, one_smul]
    rw [he] at h₁ h₂
    refine ⟨hm, ?_, ?_⟩
    · rw [hw₀, ← Measure.volume_eq_prod]
      exact h₁.2 h₆.1
    · rw [hw₀, ← Measure.volume_eq_prod, h₂]
      exact h₆.2.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  · refine hε.of_norm_le hm (inv_nonneg.2 hη.le) fun x ↦ ?_
    rw [hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH x.1).le, Real.rpow_zero, one_mul,
      Real.rpow_neg_one, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hJ := japaneseBracket_pos x.2
    by_cases h0 : vanishCloseLowActualVelocityCut η H x.1 x.2 = 0
    · rw [h0, abs_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.2 hη.le) (hH x.1).le
    · refine (mul_le_of_le_one_right (inv_nonneg.2 hJ.le)
        (abs_vanishCloseLowActualVelocityCut_le _ _)).trans ?_
      have h₁ := le_of_vanishCloseLowActualVelocityCut_ne_zero hη hH h0
      rw [inv_mul_eq_div, le_div_iff₀ hη, inv_mul_le_iff₀ hJ, mul_comm]
      exact h₁

/-- The cut transport vanishes at the times where the displacement vanishes. -/
theorem vanishCloseLowActualCutTransport_eq_zero {t : ℝ} (h : ∀ y, ((t, y) : CT) ∉ tsupport w)
    (ξ : Space) : vanishCloseLowActualCutTransport η H B w (t, ξ) = 0 := by
  rw [vanishCloseLowActualCutTransport, physicalCarrierAngularProfile_eq_zero
    (fun y ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ h y (carrier_transport_support w hm)) ξ,
      mul_zero]

end Size

end NLW
