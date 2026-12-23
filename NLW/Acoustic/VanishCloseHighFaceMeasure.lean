module

public import NLW.Acoustic.VanishCloseHighFacePaths
import NLW.Scalar.BoundedCurrent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exclusion of a position measure with a signed current at high frequency

Proposition 8.6 on `k = ∞` and step 3 of the proof of Proposition 8.1. The states are phase,
position, compact magnitude `r = l / (1 + l)` with `l = k̂` and unit direction; `r = 1` is `l = ∞`.
The field is `dot r = r (1 - r) (δ + 𝔢) v` with the phase, position and direction velocities of
(7.2), which are homogeneous of degree zero.

* `vanishCloseHighTransport`: `(H_l - v 𝒯) f + (2 c + 𝔢) v f`.
* `vanishCloseHighLaw`: (8.13) on `k = ∞`, for smooth functions of `r` supported in `r > 0`.
* `vanishCloseHighSeparateLaw`: the identity of one copy, for tests supported in `l > 10`.
* `GraphJoinPlateauLimitSymbols.high_measure_eq_zero`: a position measure on `l ≥ l₀` with a current
  `ν = ν₊ - ν₋`, `|ν| ≤ μ`, and `μ = ν₊ + ν₋` for `l > 10`, is zero.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)

variable {R : ℝ}

/-- States with phase on the torus, position in the closed ball of radius `R`, compact magnitude in
`[r₀, 1]` and unit direction. -/
@[expose] def vanishCloseHighStates (R r₀ : ℝ) : Set RayR :=
  torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ (Icc r₀ 1 ×ˢ sphere (0 : Space) 1))

theorem isCompact_vanishCloseHighStates (R r₀ : ℝ) : IsCompact (vanishCloseHighStates R r₀) :=
  isCompact_torusPhaseSet.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_sphere _ _)))

/-- The controlled transport `(H_l - v 𝒯) f + (2 c + 𝔢) v f` in the compact magnitude. -/
@[expose] def vanishCloseHighTransport (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ)
    (f : RayR → ℝ) (x : RayR) (v : ℝ) : ℝ :=
  fderiv ℝ f x (highCompactRayVelocity L.k L.mom L.Ω δ x v) +
    (2 * c + resolvedRayError L.k L.mom L.Ω x) * v * f x

/-- (8.13) on `k = ∞`: `∫ {l, Q} dμ = ∫ (𝒯 Q - (2 c + 𝔢) Q) dν` with `ν = νP - νM`, for smooth tests
supported in `l ≥ η`, for any `η > 0`, and smooth in `1 / l` at infinity. The transport at control
`0` is `{l, Q}`, and its increment to control `1` is `-(𝒯 Q - (2 c + 𝔢) Q)`. -/
@[expose] def vanishCloseHighLaw (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ)
    (ν νP νM : Measure RayR) : Prop :=
  ∀ f : RayR → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ {x | 0 < Rad x} →
    (∫ x, vanishCloseHighTransport L δ c f x 0 ∂ν) +
      ((∫ x, (vanishCloseHighTransport L δ c f x 1 - vanishCloseHighTransport L δ c f x 0) ∂νP) -
        ∫ x, (vanishCloseHighTransport L δ c f x 1 - vanishCloseHighTransport L δ c f x 0) ∂νM) = 0

/-- Proposition 8.6, the identity of the copy with sign `σ = ±1`, `∫ (𝒯 Q - σ {l, Q} - (𝔢 + 2 c) Q)
dμ_σ = 0`, multiplied by `-σ`, for tests supported in `l > 10` including `l = ∞`. -/
@[expose] def vanishCloseHighSeparateLaw (L : GraphJoinPlateauLimitSymbols R) (δ c σ : ℝ)
    (ν : Measure RayR) : Prop :=
  ∀ f : RayR → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x} →
    ∫ x, vanishCloseHighTransport L δ c f x σ ∂ν = 0

section Field

variable (L : GraphJoinPlateauLimitSymbols R) {δ c : ℝ}

theorem GraphJoinPlateauLimitSymbols.contDiffAt_k_high {r₀ : ℝ} {q : RayR}
    (hq : q ∈ vanishCloseHighStates R r₀) : ContDiffAt ℝ 2 L.k (resolvedRayUnit q) :=
  contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    (L.metric_pos _ hq.1 _ hq.2.1 _ hq.2.2.2)

theorem GraphJoinPlateauLimitSymbols.contDiffAt_mom_high (q : RayR) :
    ContDiffAt ℝ 2 L.mom (resolvedRayUnit q) :=
  contDiffAt_graph_hamiltonianM
    (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id)).contDiffAt

theorem GraphJoinPlateauLimitSymbols.k_pos_high {r₀ : ℝ} {q : RayR}
    (hq : q ∈ vanishCloseHighStates R r₀) : 0 < L.k (resolvedRayUnit q) :=
  graph_hamiltonianK_pos (L.metric_pos _ hq.1 _ hq.2.1 _ hq.2.2.2)

/-- The transport of a smooth test is continuous on the states, up to `r = 1`. -/
theorem GraphJoinPlateauLimitSymbols.continuousOn_highTransport {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (r₀ v : ℝ) :
    ContinuousOn (fun x ↦ vanishCloseHighTransport L δ c f x v) (vanishCloseHighStates R r₀) := by
  intro q hq
  have hk := L.contDiffAt_k_high hq
  have hm := L.contDiffAt_mom_high q
  have hW : ContinuousAt (fun q ↦ resolvedRayVelocity L.k L.mom L.Ω δ q v) q := by
    have hi : ContDiffAt ℝ 1 (fun q : RayR ↦ (q, v)) q := contDiffAt_id.prodMk contDiffAt_const
    exact ((contDiffAt_resolved_rayVelocity (n := 1) (p := (q, v)) L.Ω (δ := δ)
      hk hm).comp q hi).continuousAt
  have he : ContinuousAt (resolvedRayError L.k L.mom L.Ω) q :=
    (contDiffAt_resolved_rayError (n := 1) L.Ω hk hm (L.k_pos_high hq)).continuousAt
  have hr : ContinuousAt Rad q := (highCompactRadius (E := Space)).continuous.continuousAt
  have hV : ContinuousAt (fun q ↦ highCompactRayVelocity L.k L.mom L.Ω δ q v) q :=
    hW.fst.prodMk (hW.snd.fst.prodMk
      (((hr.mul (continuousAt_const.sub hr)).mul (continuousAt_const.add he)).mul
        continuousAt_const |>.prodMk hW.snd.snd.snd))
  exact (((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hV).add
    (((continuousAt_const.add he).mul continuousAt_const).mul
      hf.continuous.continuousAt)).continuousWithinAt

/-- The transport of a smooth test is integrable for finite measures carried by the states. -/
theorem GraphJoinPlateauLimitSymbols.integrable_highTransport {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) {ν : Measure RayR} [IsFiniteMeasure ν] {r₀ : ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseHighStates R r₀) (v : ℝ) :
    Integrable (fun x ↦ vanishCloseHighTransport L δ c f x v) ν := by
  have h := (L.continuousOn_highTransport (δ := δ) (c := c) hf r₀ v).integrableOn_compact
    (μ := ν) (isCompact_vanishCloseHighStates R r₀)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at h

variable {L}

theorem vanishCloseHighTransport_eq_zero {f : RayR → ℝ} {x : RayR} (hx : x ∉ tsupport f) (v : ℝ) :
    vanishCloseHighTransport L δ c f x v = 0 := by
  rw [vanishCloseHighTransport, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx,
    mul_zero, add_zero]
  rfl

theorem vanishCloseHighTransport_zero (f : RayR → ℝ) (x : RayR) :
    vanishCloseHighTransport L δ c f x 0 =
      fderiv ℝ f x (highCompactRayVelocity L.k L.mom L.Ω δ x 0) := by
  rw [vanishCloseHighTransport, mul_zero, zero_mul, add_zero]

end Field

/-- Step 3 of the proof of Proposition 8.1, for a finite position measure `ν` carried by `l ≥ l₀`
and a current `νP - νM` bounded by it. For `l > 10` the position measure is the sum of the two
copies. The inputs are (8.13) on `k = ∞`, the separate identities of the two copies, class (i) of
Proposition 7.1 with threshold `M ≥ 10 / l₀` and controls bounded by one, and the null-line growth
(7.5). -/
theorem GraphJoinPlateauLimitSymbols.high_measure_eq_zero (L : GraphJoinPlateauLimitSymbols R)
    {δ c l₀ M C : ℝ} (hl₀ : 0 < l₀) (hM : 10 / l₀ ≤ M) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1)
    (hcoeff : 0 < 2 * c - δ) (hΩ : L.Ω.1 ≠ 0) {ν νP νM : Measure RayR} [IsFiniteMeasure ν]
    [IsFiniteMeasure νP] [IsFiniteMeasure νM]
    (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseHighStates R (l₀ / (1 + l₀)))
    (hP : ∀ᵐ x ∂νP, x ∈ vanishCloseHighStates R 0) (hN : ∀ᵐ x ∂νM, x ∈ vanishCloseHighStates R 0)
    (hdom : ∀ A, MeasurableSet A → A ⊆ {x | 0 < Rad x} → |νP.real A - νM.real A| ≤ ν.real A)
    (hsplit : ν.restrict {x | (10 : ℝ) / 11 < Rad x} =
      (νP + νM).restrict {x | (10 : ℝ) / 11 < Rad x})
    (hlaw : vanishCloseHighLaw L δ c ν νP νM) (hsepP : vanishCloseHighSeparateLaw L δ c 1 νP)
    (hsepM : vanishCloseHighSeparateLaw L δ c (-1) νM)
    (hpaths : vanishCloseClassOneGeometry L δ 1 M) (hlight : vanishCloseNullLineGrowth L δ C) :
    ν = 0 := by
  have hRad : Continuous Rad := (highCompactRadius (E := Space)).continuous
  let Pos : Set RayR := {x | 0 < Rad x}
  let Hi : Set RayR := {x | (10 : ℝ) / 11 < Rad x}
  have hPos : MeasurableSet Pos := (isOpen_lt continuous_const hRad).measurableSet
  have hHi : MeasurableSet Hi := (isOpen_lt continuous_const hRad).measurableSet
  have hHP : Hi ⊆ Pos := fun x hx ↦ (by norm_num : (0 : ℝ) < 10 / 11).trans hx
  -- the density of the current on `r > 0`
  obtain ⟨u, hu, hub, hcur⟩ := exists_bounded_current_density ν (νP.restrict Pos) (νM.restrict Pos)
    zero_le_one fun B hB ↦ by
      rw [measureReal_restrict_apply hB, measureReal_restrict_apply hB, one_mul]
      exact (hdom _ (hB.inter hPos) inter_subset_right).trans (measureReal_mono inter_subset_left)
  have hdens {g : RayR → ℝ} (hg₀ : ∀ x ∉ Pos, g x = 0) (hgν : Integrable g ν)
      (hgP : Integrable g νP) (hgM : Integrable g νM) :
      ∫ x, u x * g x ∂ν = (∫ x, g x ∂νP) - ∫ x, g x ∂νM := by
    rw [← hcur g hgν hgP.restrict hgM.restrict, setIntegral_eq_integral_of_forall_compl_eq_zero hg₀,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg₀]
  -- the two copies
  let w (s : Bool) (x : RayR) : ℝ≥0 := Real.toNNReal ((1 + (if s then 1 else -1) * u x) / 2)
  have hw (s : Bool) : Measurable (w s) :=
    ((measurable_const.add (measurable_const.mul hu)).div_const 2).real_toNNReal
  have hwe (s : Bool) (x : RayR) : (w s x : ℝ) = (1 + (if s then 1 else -1) * u x) / 2 := by
    refine Real.coe_toNNReal _ ?_
    have h := abs_le.mp (hub x)
    cases s
    · simp only [Bool.false_eq_true, ite_false]
      linarith only [h.2]
    · simp only [ite_true]
      linarith only [h.1]
  let μ (s : Bool) : Measure RayR := ν.withDensity fun x ↦ (w s x : ℝ≥0∞)
  have hsum : μ true + μ false = ν := by
    have h := (withDensity_add_left (μ := ν) (hw true).coe_nnreal_ennreal
      fun x ↦ (w false x : ℝ≥0∞)).symm
    refine h.trans ?_
    have h₁ : ((fun x ↦ (w true x : ℝ≥0∞)) + fun x ↦ (w false x : ℝ≥0∞)) = 1 := by
      funext x
      rw [Pi.add_apply, ← ENNReal.coe_add, Pi.one_apply, ENNReal.coe_eq_one]
      apply NNReal.coe_injective
      rw [NNReal.coe_add, hwe, hwe, NNReal.coe_one]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    rw [h₁, withDensity_one]
  have hfin (s : Bool) : IsFiniteMeasure (μ s) := by
    refine isFiniteMeasure_of_le ν ?_
    rw [← hsum]
    cases s
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl
  have hint (s : Bool) {g : RayR → ℝ} (hg : Integrable g ν) :
      ∫ x, g x ∂μ s = ((∫ x, g x ∂ν) + (if s then 1 else -1) * ∫ x, u x * g x ∂ν) / 2 := by
    have hug : Integrable (fun x ↦ u x * g x) ν :=
      hg.bdd_mul hu.aestronglyMeasurable (.of_forall hub)
    rw [integral_withDensity_eq_integral_smul (hw s), ← integral_const_mul,
      ← integral_add hg (hug.const_mul _), ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (w s x : ℝ) * g x = _
    rw [hwe]
    ring
  have hr₀ : 0 < l₀ / (1 + l₀) := div_pos hl₀ (add_pos one_pos hl₀)
  let K : Set RayR := vanishCloseHighStates R (l₀ / (1 + l₀))
  have hνi {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ) :=
    L.integrable_highTransport (δ := δ) (c := c) hf hν v
  have hPi {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ) :=
    L.integrable_highTransport (δ := δ) (c := c) hf hP v
  have hNi {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ) :=
    L.integrable_highTransport (δ := δ) (c := c) hf hN v
  rw [← hsum]
  refine vanishCloseHigh_measure_eq_zero_of_paths (k := L.k) (m := L.mom) (Ω := L.Ω) (δ := δ)
    (c := c) (K := K) (S := vanishCloseTorusRegion R) (l₀ := l₀) (M := M) (C := C)
    (isCompact_vanishCloseHighStates _ _)
    (fun s ↦ (withDensity_absolutelyContinuous ν _).ae_le hν) hl₀ (fun x hx ↦ hx.2.2.1)
    (fun x hx ↦ ⟨hx.1, hr₀.le.trans hx.2.2.1.1, mem_sphere_zero_iff_norm.mp hx.2.2.2⟩)
    (fun x hx ↦ L.contDiffAt_k_high hx) (fun x _ ↦ L.contDiffAt_mom_high x)
    (graph_hamiltonianK_pos_homogeneous _) (graph_hamiltonianM_pos_homogeneous _)
    (fun x hx ↦ L.k_pos_high hx) hΩ hδ hc hcoeff (fun q hq _ _ ↦ ⟨hq.1, hq.2.1⟩) hM
    hpaths.torusBandPathGeometry hlight ?_ ?_
  · intro f hf hfc hfs T
    let D (x : RayR) := vanishCloseHighTransport L δ c f x 1 - vanishCloseHighTransport L δ c f x 0
    have hTD (x : RayR) : T x = -D x := by
      simp only [T, D, vanishCloseHighTransport, map_sub]
      ring
    have hDν : Integrable D ν := (hνi hf 1).sub (hνi hf 0)
    have hTν : Integrable T ν := hDν.neg.congr (.of_forall fun x ↦ (hTD x).symm)
    have hD₀ : ∀ x ∉ Pos, D x = 0 := fun x hx ↦ by
      have h : x ∉ tsupport f := fun h ↦ hx (hfs h)
      simp only [D, vanishCloseHighTransport_eq_zero h, sub_zero]
    have h₁ := hlaw f hf hfc hfs
    have h₂ := hdens hD₀ hDν ((hPi hf 1).sub (hPi hf 0)) ((hNi hf 1).sub (hNi hf 0))
    have h₃ : ∫ x, u x * T x ∂ν = -∫ x, u x * D x ∂ν := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change u x * T x = -(u x * D x)
      rw [hTD]
      ring
    have h₄ : ∫ x, fderiv ℝ f x (highCompactRayVelocity L.k L.mom L.Ω δ x 0) ∂ν =
        ∫ x, vanishCloseHighTransport L δ c f x 0 ∂ν :=
      integral_congr_ae (.of_forall fun x ↦ (vanishCloseHighTransport_zero f x).symm)
    rw [hsum, hint true hTν, hint false hTν, h₃, h₄]
    change _ + ((∫ x, D x ∂νP) - ∫ x, D x ∂νM) = 0 at h₁
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linarith only [h₁, h₂]
  · intro s f hf hfc hfs σ
    let G (x : RayR) := vanishCloseHighTransport L δ c f x σ
    have hG₀ : ∀ x ∉ Hi, G x = 0 := fun x hx ↦
      vanishCloseHighTransport_eq_zero (fun h ↦ hx (hfs h)) σ
    have h₁ := hdens (fun x hx ↦ hG₀ x fun h ↦ hx (hHP h)) (hνi hf σ) (hPi hf σ) (hNi hf σ)
    have h₂ : ∫ x, G x ∂ν = (∫ x, G x ∂νP) + ∫ x, G x ∂νM := by
      rw [← integral_add_measure (hPi hf σ) (hNi hf σ),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Hi) (μ := ν) hG₀,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Hi) (μ := νP + νM) hG₀]
      exact congrArg (fun η : Measure RayR ↦ ∫ x, G x ∂η) hsplit
    have h₃ : ∫ x, fderiv ℝ f x (highCompactRayVelocity L.k L.mom L.Ω δ x σ) +
        (2 * c + resolvedRayError L.k L.mom L.Ω x) * σ * f x ∂μ s = ∫ x, G x ∂μ s := rfl
    rw [h₃, hint s (hνi hf σ)]
    change ((∫ x, G x ∂ν) + _ * ∫ x, u x * G x ∂ν) / 2 = 0
    rw [h₁, h₂]
    cases s
    · have h₄ : ∫ x, G x ∂νM = 0 := hsepM f hf hfc hfs
      simp only [Bool.false_eq_true, ite_false, h₄]
      ring
    · have h₄ : ∫ x, G x ∂νP = 0 := hsepP f hf hfc hfs
      simp only [ite_true, h₄]
      ring

end NLW
