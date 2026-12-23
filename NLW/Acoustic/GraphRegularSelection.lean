module

public import NLW.Acoustic.GraphJoinedSolution
public import NLW.Scalar.RealRegularSelection

import NLW.Scalar.WeakFieldScale
import NLW.Scalar.ThresholdMonotone
import Mathlib.Tactic.NormNum

/-! # Forward blowup from a regular terminal graph selection

The regular source contraction and the linear terminal join use the same
Fourier selection. The join is supplied on late tails for every real source.
After the contraction selects a source, the terminal iteration and graph
transfer give smooth compactly supported data for the forward problem.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace Topology

local notation "ST" => ℝ × Space
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "λ₀" => japaneseBracket
local notation "Decay" => (fun (H : ℝ → ℝ) n b u ↦ scalarTailDecay H λ₀ n b volume u)

section Data

variable (p : ℕ) (h δ C t₀ : ℝ)
  (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ)

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "f" => sourceFullExponent levels Δ f₀
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (f₀ a) C (H a) (λ₀ ξ) *
    thresholdD4 (H a) (λ₀ ξ))

/-- The phase graph, trial profile, and periodic leading value used in physical
coordinates. The bounds hold throughout the initial open cylinder. -/
structure RegularGraphTrial where
  r : ℝ
  ψ : ST → ℝ
  V : ST → ℝ
  B : ℝ
  ε : ℝ
  wMin : ℝ
  wMax : ℝ
  τ : ℝ
  CV : ℝ
  P : ℝ → ℝ
  radius_gt_one : 1 < r
  phase_smooth : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball 0 r)
  trial_smooth : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball 0 r)
  phase_bound : ∀ z ∈ Ioi t₀ ×ˢ ball 0 r, |ψ z| ≤ B
  gap_pos : 0 < ε
  min_slope_pos : 0 < wMin
  max_slope_pos : 0 < wMax
  spacelike_gap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 r,
    let g := gradient (fun y ↦ ψ (z.1, y)) z.2
    ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫
  slope_bounds : ∀ z ∈ Ioi t₀ ×ˢ ball 0 r,
    wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax
  period_pos : 0 < τ
  periodic : Periodic P τ
  leading_pos : 0 < P 0
  trial_error : ∀ a > t₀, |V (a, 0) - P (1 / (δ * H a))| ≤ CV * H a ^ 2

/-- The regular Fourier selection on each tail. The same representatives are
used for nonlinear products, the spatial Sobolev estimates, and the weak
time derivative. -/
structure GraphRegularSelection where
  q : ∀ t, E[t] → ℝ → Space → ℂ
  q' : ∀ t, E[t] → ℝ → Space → ℂ
  Q : ∀ t, E[t] →L[ℝ] E[t]
  P : ∀ t, E[t] → ℝ → FourierL2
  P' : ∀ t, E[t] → ℝ → FourierL2
  Dq : ℝ
  measurable_q : ∀ t ≥ t₀, ∀ F, Measurable (uncurry (q t F))
  measurable_q' : ∀ t ≥ t₀, ∀ F, Measurable (uncurry (q' t F))
  weighted_rep : ∀ t ≥ t₀, ∀ F, Q t F =ᵐ[sourceTailMeasure t]
    fun z ↦ Wout z.1 z.2 • q t F z.1 z.2
  conj_reflection : ∀ t ≥ t₀, ∀ F,
    jointConjReflection (μ[t]) (Q t F) = Q t (jointConjReflection (μ[t]) F)
  regular_bound : ∀ t ≥ t₀, ∀ F,
    let d := fun z : ST ↦
      (Wout z.1 z.2 * (λ₀ z.2 + (H z.1)⁻¹)⁻¹) • q' t F z.1 z.2
    MemLp d 2 (sourceTailMeasure t) ∧ ‖Q t F‖ + lpNorm d 2 (sourceTailMeasure t) ≤ Dq * ‖F‖
  locallyIntegrable_field : ∀ t ≥ t₀, ∀ F, LocallyIntegrableOn (P t F) (Ioi t)
  locallyIntegrable_derivative : ∀ t ≥ t₀, ∀ F, LocallyIntegrableOn (P' t F) (Ioi t)
  field_rep : ∀ t ≥ t₀, ∀ F, ∀ᵐ a ∂μ[t],
    P t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q t F a ξ
  derivative_rep : ∀ t ≥ t₀, ∀ F, ∀ᵐ a ∂μ[t],
    P' t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q' t F a ξ
  weak_derivative : ∀ t ≥ t₀, ∀ F, ∀ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
    (∫ a, deriv φ a • P t F a) = -(∫ a, φ a • P' t F a)

/-- Fourier data for the trial residual and polynomial coefficients. The ball
identities tie the Fourier extensions to the chosen graph and trial. -/
structure RegularGraphSourceData (graph : RegularGraphTrial h δ t₀) where
  c : ℕ → ℝ → Space → ℂ
  R : ST → ℂ
  residual : ℝ → Space → ℝ
  coeff : ℕ → ℝ → Space → ℝ
  D : ℝ
  DR : ℝ
  CR : ℕ → ℝ
  Cc : ℕ → ℕ → ℝ
  coeff_bound_nonneg : 0 ≤ D
  residual_bound_nonneg : 0 ≤ DR
  residual_moment_constants : ∀ j, 0 ≤ CR j
  coeff_moment_constants : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j
  measurable_residual : Measurable R
  measurable_coeff : ∀ l ∈ Finset.Icc 2 p, Measurable (uncurry (c l))
  residual_slice : ∀ᵐ a ∂μ[t₀],
    let u := fun ξ : Space ↦ (Wsrc (a, ξ) * d4 (H a) (λ₀ ξ)) • R (a, ξ)
    MemLp u 2 volume ∧ lpNorm u 2 volume ≤ DR * Real.exp (f₀ a) * H a ^ 180
  coeff_slice : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
    Integrable (c l a) ∧ MemLp (fun ξ ↦ (Wsrc (a, ξ) * d4 (H a) (λ₀ ξ)) • c l a ξ) 2 volume ∧
      lpNorm (c l a) 1 volume ≤ D ∧
      lpNorm (fun ξ ↦ (Wsrc (a, ξ) * d4 (H a) (λ₀ ξ)) • c l a ξ) 2 volume ≤ D * Real.exp (f₀ a)
  real_residual : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (residual z.1 x : ℂ)) z.2
  real_coeff : ∀ l ∈ Finset.Icc 2 p, uncurry (c l) =ᵐ[sourceTailMeasure t₀]
    fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2
  residual_on_ball : ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) graph.r,
    (𝓕⁻ (fun ξ ↦ R (a, ξ)) x).re = graphCorrectionTrialSource p graph.ψ h δ graph.V (a, x)
  coeff_on_ball : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) graph.r,
    (𝓕⁻ (c l a) x).re =
      (p.choose l : ℝ) * physicalGraphSigma p graph.ψ (a, x) ^ ((1 - (l : ℝ)) / 2) *
        graph.V (a, x) ^ (p - l)
  residual_moment : ∀ j : ℕ, ∀ᵐ a ∂μ[t₀],
    MemLp (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ∧
    lpNorm (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ≤ CR j * H a ^ (-2 - (j : ℝ) / 2)
  coeff_moment : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀],
    MemLp (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ∧
    lpNorm (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ≤ Cc l j * H a ^ (-2 - (j : ℝ) / 2)

/-- The linear join on one tail for one source, with the cutoff and potential
fixed on that tail. It records the corrected forcing, the two cutoff
representations, the backward regularity gain, and the weak linear graph
equation with the decoded input as forcing. -/
structure RegularGraphJoin (graph : RegularGraphTrial h δ t₀)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (γ : ℝ) (A stages : ℕ → ℝ) (b : ℝ) (F : E[b])
    (cutoff : TerminalGraphCutoff H b) (v : ℝ → Space → ℂ) where
  correctedSource : E[b]
  w : ST → ℂ
  dw : ST → ℂ
  z : ST → ℂ
  dz : ST → ℂ
  comm : ST → ℂ
  measurable_w : Measurable w
  measurable_dw : Measurable dw
  measurable_z : Measurable z
  measurable_dz : Measurable dz
  memLp_w : MemLp w 2 (sourceTailMeasure b)
  high_w : Decay H 0 b ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w)
  local_dw : ∀ J : Set ℝ, J ⊆ Ioi b → IsCompact J →
    MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume)
  weighted_z : MemLp (fun x ↦ (backwardWaveWeight h δ γ A stages 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x)
    2 (sourceTailMeasure b)
  weighted_dz : MemLp (fun x ↦ (backwardWaveWeight h δ γ A stages 0 x.1 *
    (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x) 2 (sourceTailMeasure b)
  commutator_decay : ∀ n : ℕ, 4 ≤ n → Decay H n b comm
  corrected_forcing : ∀ᵐ x ∂sourceTailMeasure b, sourceDecode H f Wsrc correctedSource x =
    sourceDecode H f Wsrc F x - comm x - complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2
  backward_gain : ∀ n : ℕ, 4 ≤ n →
    Decay H n b (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • sourceDecode H f Wsrc correctedSource x) →
    Decay H (n + 1) b z ∧ Decay H n b dz
  field_rep : ∀ᵐ x ∂sourceTailMeasure b, sel.q b F x.1 x.2 =
    scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
      scalarSpatialCutoffFourier cutoff.χ z x.1 x.2
  derivative_rep : ∀ᵐ x ∂sourceTailMeasure b, sel.q' b F x.1 x.2 =
    (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
      scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2
  weak_graph_equation : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioi b ×ˢ ball (0 : Space) graph.r →
    (∫ x, realSpatialJet (sel.q' b F) [] x * spacetimeBasisPartial 0 φ x) =
      -∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V (realSpatialJet (sel.q b F))
        (realSpatialJet (sel.q' b F)) x + (𝓕⁻ (fun ξ ↦ sourceDecode H f Wsrc F (x.1, ξ)) x.2).re) * φ x

end Data

section Assembly

variable {p : ℕ} {h δ C t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "f" => sourceFullExponent levels Δ f₀
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (f₀ a) C (H a) (λ₀ ξ) *
    thresholdD4 (H a) (λ₀ ξ))

namespace GraphRegularSelection

variable (sel : GraphRegularSelection h δ C t₀ levels K Δ) {b : ℝ} {F : E[b]}

/-- The real-linear selection carries Hermitian sources to Hermitian Fourier
fields because its output weight is even and strictly positive. -/
theorem joint_hermitian_ae (hb : t₀ ≤ b) (hF : F ∈ jointHermitianSubspace (μ[b])) :
    NLW.joint_hermitian_ae (sourceTailMeasure b) (uncurry (sel.q b F)) := by
  have hfixed := (jointConjReflection_eq_self_iff F).2
    ((mem_jointHermitianSubspace_iff F).1 hF)
  have hsym := (jointConjReflection_eq_self_iff (sel.Q b F)).1
    ((sel.conj_reflection b hb F).trans (congrArg (sel.Q b) hfixed))
  apply NLW.joint_hermitian_ae.of_smul_even (hsym.congr (sel.weighted_rep b hb F))
  · exact Eventually.of_forall fun z ↦ by simp only [japaneseBracket_neg]
  · exact Eventually.of_forall fun z ↦
      (thresholdWeightOut_mul_thresholdD4_pos (levels z.1) K (fun i ↦ Δ i z.1)
        (f₀ z.1) C (H z.1) (λ₀ z.2)).ne'

/-- Both weighted joint profiles of the regular field and its derivative are
square integrable on the tail. -/
theorem weighted_memLp (hb : t₀ ≤ b) (F : E[b]) :
    MemLp (fun z : ST ↦ Wout z.1 z.2 • sel.q b F z.1 z.2) 2 (sourceTailMeasure b) ∧
    MemLp (fun z : ST ↦ (Wout z.1 z.2 * (λ₀ z.2 + (H z.1)⁻¹)⁻¹) • sel.q' b F z.1 z.2)
      2 (sourceTailMeasure b) :=
  ⟨(Lp.memLp (sel.Q b F)).ae_eq (sel.weighted_rep b hb F), (sel.regular_bound b hb F).1⟩

/-- The scaled spatial representatives satisfy the weak product rule with the
product-rule coefficient `80 * δ`. -/
theorem scaled_weak_derivative (hb : t₀ ≤ b) (F : E[b]) :
    let U := fun a ↦ fieldTimeWeight h δ a • sel.P b F a
    let G := fun a ↦ fieldTimeWeight h δ a • (sel.P' b F a + (80 * δ) • sel.P b F a)
    (∀ᵐ a ∂μ[b], U a =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • sel.q b F a ξ) ∧
    (∀ᵐ a ∂μ[b], G a =ᵐ[volume] fun ξ ↦ (fieldTimeWeight h δ a * fourierSobolevWeight ξ) •
      (sel.q' b F a ξ + (80 * δ) • sel.q b F a ξ)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi b →
      (∫ a, deriv φ a • U a) = -(∫ a, φ a • G a) := by
  intro U G
  refine ⟨?_, ?_, (weak_time_deriv_fieldTimeWeight_Ioi (h := h) (δ := δ)
    (sel.locallyIntegrable_field b hb F) (sel.locallyIntegrable_derivative b hb F)
    (sel.weak_derivative b hb F)).2.2⟩
  · filter_upwards [sel.field_rep b hb F] with a ha
    filter_upwards [Lp.coeFn_smul (fieldTimeWeight h δ a) (sel.P b F a), ha] with ξ hξ hqξ
    simpa only [Pi.smul_apply, hqξ, smul_smul] using hξ
  · filter_upwards [sel.field_rep b hb F, sel.derivative_rep b hb F] with a ha ha'
    filter_upwards [Lp.coeFn_smul (fieldTimeWeight h δ a) (sel.P' b F a + (80 * δ) • sel.P b F a),
      Lp.coeFn_add (sel.P' b F a) ((80 * δ) • sel.P b F a),
      Lp.coeFn_smul (80 * δ) (sel.P b F a), ha, ha'] with ξ hξ hadd hsmul hqξ hq'ξ
    change (fieldTimeWeight h δ a • (sel.P' b F a + (80 * δ) • sel.P b F a)) ξ = _
    rw [hξ, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hqξ, hq'ξ,
      smul_comm (80 * δ) (fourierSobolevWeight ξ), ← smul_add, smul_smul]

end GraphRegularSelection

/-- The exponential scale gives both the frequency separation required for
the largest-input estimate and a uniform lower bound on the inverse-scale
logarithm on late tails. -/
theorem eventually_sourceScheduleScale_small_and_log_ge_one
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, (↑(p + 1) : ℝ) * H a ^ 2 ≤ 1 ∧ 1 ≤ Real.log (H a)⁻¹ := by
  have hH : Tendsto H atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  have hsmall : Tendsto (fun a ↦ (↑(p + 1) : ℝ) * H a ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hH.pow 2).const_mul (↑(p + 1) : ℝ)
  have hlog : Tendsto (fun a ↦ Real.log (H a)⁻¹) atTop atTop := by
    simp_rw [log_inv_sourceScheduleScale hh]
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hδ)
  exact (hsmall.eventually_le_const zero_lt_one).and (hlog.eventually_ge_atTop 1)

/-- A nonnegative base exponent and nonnegative active increments bound the
plus weight below by one. If the inverse-scale logarithm is at least one,
the full source time weight times the plus weight is also at least one. -/
theorem one_le_sourceTimeWeight_mul_sourcePlusWeight {a : ℝ} (ξ : Space)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hlog : 1 ≤ Real.log (H a)⁻¹)
    (hΔ : ∀ i ∈ levels a, 0 ≤ Δ i a) :
    1 ≤ sourceTimeWeight H a * Wsrc (a, ξ) := by
  have htime : 1 ≤ sourceTimeWeight H a := Real.one_le_rpow hlog (by norm_num)
  have hspace : 1 ≤ Wsrc (a, ξ) := by
    unfold sourcePlusWeight thresholdWeightPlus thresholdWeight
    apply Real.one_le_exp_iff.mpr
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ) ha)
      (Finset.sum_nonneg fun i hi ↦ hΔ i (mem_thresholdLevels.mp hi).1)
  exact one_le_mul_of_one_le_of_one_le htime hspace

/-- For fixed degree, a regular real selection with a linear terminal join on
every sufficiently late tail yields a smooth compactly supported forward
blowup solution. The contraction supplies the nonlinear source and the join
and weighted weak derivative concern that same source and Fourier field. -/
theorem exists_forward_blowup_of_regular_graph_selection
    (hp : 1 < p) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (graph : RegularGraphTrial h δ t₀)
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    {γ : ℝ} {A stages : ℕ → ℝ} (hstages : ∀ i, 0 < stages i) (hA : Tendsto A atTop atTop)
    {joinStart : ℝ}
    (hjoin : ∀ b ≥ joinStart, ∃ (cutoff : TerminalGraphCutoff H b) (v : ℝ → Space → ℂ),
      Measurable (uncurry v) ∧
      (∀ n : ℕ, ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ a ∂μ[b],
        Integrable (fun η ↦ λ₀ η ^ n * ‖v a η‖) ∧
        (∫ η, λ₀ η ^ n * ‖v a η‖) ≤ M * H a ^ (-L)) ∧
      ∀ F : E[b], F ∈ jointHermitianSubspace (μ[b]) →
        Nonempty (RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A stages b F cutoff v)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ L η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨T, hT₀, hfixed⟩ := exists_late_real_source_fixedPoint_of_regular_selection
    src.c src.R sel.q sel.q' sel.Q sel.P sel.P' hh hh₁ hδ ht₀ hC
    src.coeff_bound_nonneg src.residual_bound_nonneg hK hgap hactive hΔ hcap
    src.measurable_residual src.residual_slice src.measurable_coeff src.coeff_slice
    src.real_residual src.real_coeff sel.measurable_q sel.measurable_q' sel.weighted_rep
    sel.conj_reflection sel.regular_bound sel.locallyIntegrable_field sel.locallyIntegrable_derivative
    sel.field_rep sel.derivative_rep sel.weak_derivative
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_sourceScheduleScale_small_and_log_ge_one p hh hδ)
  let b := max (max T joinStart) S
  have hTb : T ≤ b := (le_max_left T joinStart).trans (le_max_left _ S)
  have hJb : joinStart ≤ b := (le_max_right T joinStart).trans (le_max_left _ S)
  have hSb : S ≤ b := le_max_right _ _
  have hb : t₀ ≤ b := hT₀.trans hTb
  obtain ⟨F, _, _, hFreal, hEq, _⟩ := hfixed b hTb
  obtain ⟨cutoff, v, hvMeas, hvMoment, hjoinAt⟩ := hjoin b hJb
  obtain ⟨join⟩ := hjoinAt F hFreal
  have hμ : μ[b] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi hb)
  have htail : sourceTailMeasure b ≤ sourceTailMeasure t₀ := Measure.prod_mono hμ le_rfl
  have htime : ∀ᵐ a ∂μ[b], a ∈ Ioi b := ae_restrict_mem measurableSet_Ioi
  have hΔb : ∀ᵐ a ∂μ[b], ∀ i ∈ levels a, 0 ≤ Δ i a :=
    ae_mono hμ (hΔ.mono fun _ ha i hi ↦ (ha i hi).1)
  have hweight : ∀ᵐ z ∂sourceTailMeasure b, 1 ≤ sourceTimeWeight H z.1 * Wsrc z := by
    have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure b) μ[b] :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae htime, hfst.ae hΔb] with z hz hinc
    have ha : b < z.1 := hz
    exact one_le_sourceTimeWeight_mul_sourcePlusWeight z.2 hδ.le
      ((ht₀.trans hb).trans ha.le) (hS z.1 (hSb.trans ha.le)).2 hinc
  obtain ⟨hUrep, hGrep, hweak⟩ := sel.scaled_weak_derivative hb F
  obtain ⟨hqWeighted, hvWeighted⟩ := sel.weighted_memLp hb F
  exact exists_forward_blowup_of_joined_sourceDecode_nonproduct_fixedPoint
    hp graph.radius_gt_one
    (graph.phase_smooth.mono (prod_mono (Ioi_subset_Ioi hb) Subset.rfl))
    (graph.trial_smooth.mono (prod_mono (Ioi_subset_Ioi hb) Subset.rfl))
    (fun z hz ↦ graph.phase_bound z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    graph.gap_pos graph.min_slope_pos graph.max_slope_pos
    (fun z hz ↦ graph.spacelike_gap z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    (fun z hz ↦ graph.slope_bounds z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    hh hh₁ hδ (ht₀.trans hb) graph.period_pos graph.periodic graph.leading_pos
    (fun a ha ↦ graph.trial_error a (hb.trans_lt ha))
    hactive hΔb hEq src.measurable_residual (ae_mono hμ src.residual_slice) src.measurable_coeff
    (ae_mono htail src.real_residual) (fun l hl ↦ ae_mono htail (src.real_coeff l hl))
    (sel.joint_hermitian_ae hb hFreal)
    (ae_mono hμ src.residual_on_ball) (fun l hl ↦ ae_mono hμ (src.coeff_on_ball l hl))
    join.weak_graph_equation (sel.measurable_q b hb F) (sel.measurable_q' b hb F)
    hUrep hGrep hweak hqWeighted hvWeighted hstages hA (hS b hSb).1 hweight
    src.residual_moment_constants src.coeff_moment_constants
    (fun j ↦ ae_mono hμ (src.residual_moment j))
    (fun l hl j ↦ ae_mono hμ (src.coeff_moment l hl j))
    cutoff join.measurable_w join.measurable_dw join.measurable_z join.measurable_dz hvMeas
    join.memLp_w join.high_w join.local_dw join.weighted_z join.weighted_dz hvMoment
    join.commutator_decay join.corrected_forcing join.backward_gain join.field_rep join.derivative_rep

end Assembly

end NLW
