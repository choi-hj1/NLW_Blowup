module

public import NLW.Acoustic.GraphCarrierProjectionTest
public import NLW.Acoustic.GraphTrialEvaluatedTest
import all NLW.Acoustic.GraphTrialReflectedCancellation
import all NLW.Acoustic.GraphTrialEvaluatedTest
import NLW.Acoustic.GraphTrialUniformMetric
import NLW.Acoustic.GraphTrialResidualGrowth
import NLW.Scalar.AdjointCarrierCycles
import Batteries.Tactic.OpenPrivate

/-! # Integrated moving-surface tests for the physical carrier -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm

/-- Real and imaginary first-order remainders give a localized (L^2) error
and hence an integrated carrier estimate on the full support of the adjoint test. -/
theorem norm_integral_graph_carrier_le_component_errors
    {t₀ r R h δ γ C : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (p : ℕ) {ψ V : ST → ℝ} (P g θ : ℝ → ℝ)
    {u : ST → ℂ} {w F : CT → ℂ} {J : CT → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < physicalGraphRadicand ψ z)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (ht : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let Z := u ∘ chart
    let A := graphBasicPhysicalOperator t₀ hr hrR p ψ V
      (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w
    let S := fun x : CT ↦ g (θ x.1) • F x
    let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u ∘ chart - S
    MemLp Z 2 volume → MemLp A 2 volume → MemLp S 2 volume → MemLp J 2 volume →
    AEStronglyMeasurable ((tsupport w).indicator e) volume →
    (∀ x ∈ tsupport w, ‖(e x).re‖ + ‖(e x).im‖ ≤ C * acousticScale h δ x.1 * ‖J x‖) →
    ‖∫ x, S x * conj (w x)‖ ≤
      lpNorm Z 2 volume * lpNorm A 2 volume +
        C * h * lpNorm J 2 volume * lpNorm w 2 volume := by
  intro Z A S e hZ hA hS hJ he hcomponents
  obtain ⟨heLp, heBound⟩ := memLp_indicator_graph_carrier_error_le ht hh.le hδ hC he hJ
    (fun x hx ↦ (Complex.norm_le_abs_re_add_abs_im (e x)).trans (hcomponents x hx))
  exact (norm_integral_graph_carrier_le_forward_error hr hrR hh p P g θ
    hψ hV hs hm hu hw hwc hws hZ hA hS heLp).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right heBound lpNorm_nonneg))

local notation "E₀" => WithLp 2 ST
local notation "L²₀" => Lp ℂ 2 (volume : Measure E₀)
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

/-- The compact Schwartz pairing bound extends to the physical carrier
pairing on the order-forty Fourier domain, with the same constant. -/
theorem norm_physical_carrier_pairing_le_of_compact_schwartz
    {w : CT → ℂ} {g θ : ℝ → ℝ} (W : L²₀) (G : L²₀ →L[ℂ] L²₀)
    (hW : (W : E₀ → ℂ) =ᵐ[volume] w ∘ cart)
    (hG : ∀ v : L²₀, (G v : E₀ → ℂ) =ᵐ[volume]
      fun x ↦ g (θ (WithLp.ofLp x).1) • v x)
    (D : ℝ)
    (hcompact : ∀ φ : SchwartzMap E₀ ℂ, HasCompactSupport (φ : E₀ → ℂ) →
      ‖∫ x : CT, (g (θ x.1) • φ (WithLp.toLp 2 (chart x))) * conj (w x)‖ ≤
        D * ‖carrierSchwartzWeightedFourier φ‖)
    (v : L²₀) (hv : MemLp (carrierWeightedFourier 40 v) 2 volume) :
    ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • v x)‖ ≤
      D * lpNorm (carrierWeightedFourier 40 v) 2 volume := by
  have hpair := (carrier_pairing_bound_iff_compact_schwartz W G D).2 (fun φ hφ ↦ by
    have hf : (φ.toLp 2 volume : E₀ → ℂ) =ᵐ[volume]
        (fun x : CT ↦ φ (WithLp.toLp 2 (chart x))) ∘ cart := by
      filter_upwards [SchwartzMap.coeFn_toLp φ two_ne_zero volume] with x hx
      simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
        WithLp.toLp_ofLp] using hx
    rw [inner_graph_carrier_eq_integral W _ G hW hf (hG _)]
    exact hcompact φ hφ) v hv
  refine le_trans (le_of_eq (congrArg norm ?_)) hpair
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hW, hG v] with x hwx hgx
  rw [hwx, hgx]
  rfl

local notation "Point" => ST × ℝ


open private reflected_acoustic_timeShift from NLW.Acoustic.GraphTrialReflectedCancellation
open private graphTrialMassSq_lift jetRadicand jetRadicand_eq_physical contDiff_jetRadicand
  from NLW.Acoustic.GraphTrialEvaluatedTest

private theorem centered_phase_linearization
    (α δ h : ℝ) {ψ v : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v)
    (hh : 0 < h) (a : ℝ) (y : Space)
    (hs : 0 < phaseGraphSlope 1 ψ (a, y)) (hm : 0 < physicalGraphRadicand ψ (a, y)) :
    graphTrialShiftedPhaseLinearization α δ δ
      (fun z : ST ↦ ψ (z.1 + a, z.2)) (fun z : ST ↦ v (z.1 + a, z.2)) (0, y) =
      graphTrialShiftedPhaseLinearization α δ δ ψ v (a, y) := by
  let e (z : ST) := z + (a, 0)
  let ψc := ψ ∘ e
  let vc := v ∘ e
  let H := acousticScale h δ a
  have he : ContDiff ℝ ∞ e := contDiff_id.add contDiff_const
  have hψc := hψ.comp he
  have hvc := hv.comp he
  have hj : fderiv ℝ ψc (0, y) = fderiv ℝ ψ (a, y) := by
    change fderiv ℝ (fun z : ST ↦ ψ (z + (a, 0))) (0, y) = _
    simpa only [Prod.mk_add_mk, zero_add, add_zero] using
      (fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (x := (0, y)) (a, 0))
  have hsc : 0 < phaseGraphSlope 1 ψc (0, y) := by
    unfold phaseGraphSlope at hs ⊢
    rwa [hj]
  have hmc : 0 < physicalGraphRadicand ψc (0, y) := by
    rw [← jetRadicand_eq_physical (hψc.differentiable (by simp) _), hj,
      jetRadicand_eq_physical (hψ.differentiable (by simp) (a, y))]
    exact hm
  let f (τ : ℝ) (z : ST) := ψ z + τ * (acousticScale h δ z.1 * v z)
  let B (z : ST) := acousticScale H δ z.1 * vc z
  have hB : ContDiff ℝ ∞ B := (contDiff_const.mul (contDiff_fst.const_smul (-δ)).exp).mul hvc
  have hf (τ : ℝ) : f τ ∘ e = ψc + τ • B := by
    funext z
    have hscale : acousticScale h δ (z.1 + a) = acousticScale H δ z.1 := by
      simp only [H, acousticScale, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [f, e, B, Function.comp_apply, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ψc, vc, hscale]
  have hfamily (τ : ℝ) : ContDiff ℝ ∞ (f τ ∘ e) := by
    rw [hf]
    exact hψc.add (hB.const_smul τ)
  have hjet : ContinuousAt (fun τ ↦ fderiv ℝ (f τ ∘ e) (0, y)) 0 := by
    have heq : (fun τ ↦ fderiv ℝ (f τ ∘ e) (0, y)) =
        fun τ ↦ fderiv ℝ ψc (0, y) + τ • fderiv ℝ B (0, y) := by
      funext τ
      rw [hf]
      change fderiv ℝ (ψc + (fun z ↦ τ • B z)) (0, y) = _
      rw [fderiv_add (hψc.differentiable (by simp) _) ((hB.const_smul τ).differentiable (by simp) _),
        fderiv_fun_const_smul (hB.differentiable (by simp) _) τ]
    rw [heq]
    fun_prop
  have hzero : f 0 ∘ e = ψc := by rw [hf, zero_smul, add_zero]
  have hsl : ContinuousAt (fun τ ↦ phaseGraphSlope 1 (f τ ∘ e) (0, y)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul (hjet.clm_apply
      (continuousAt_const (y := ((1, 0) : ST))))))
  have hra : ContinuousAt (fun τ ↦ physicalGraphRadicand (f τ ∘ e) (0, y)) 0 := by
    have heq : (fun τ ↦ physicalGraphRadicand (f τ ∘ e) (0, y)) =
        fun τ ↦ jetRadicand (y, fderiv ℝ (f τ ∘ e) (0, y)) :=
      funext fun τ ↦ (jetRadicand_eq_physical ((hfamily τ).differentiable (by simp) _)).symm
    rw [heq]
    exact contDiff_jetRadicand.continuous.continuousAt.comp (continuousAt_const.prodMk hjet)
  have hsl₀ : 0 < phaseGraphSlope 1 (f 0 ∘ e) (0, y) := by rwa [hzero]
  have hra₀ : 0 < physicalGraphRadicand (f 0 ∘ e) (0, y) := by rwa [hzero]
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ),
      0 < phaseGraphSlope 1 (f τ ∘ e) (0, y) ∧ 0 < physicalGraphRadicand (f τ ∘ e) (0, y) :=
    (hsl.eventually (lt_mem_nhds hsl₀)).and
      (hra.eventually (lt_mem_nhds hra₀))
  have htranslate : (fun τ ↦ graphTrialAcoustic α δ (fun q : Point ↦ f τ q.1) ((a, y), 1)) =ᶠ[𝓝 0]
      fun τ ↦ graphTrialAcoustic α δ (fun q : Point ↦ (ψc + τ • B) q.1) ((0, y), 1) := by
    filter_upwards [hnear] with τ ⟨hsτ, hmτ⟩
    have hmass : ∀ᶠ q : Point in 𝓝 ((0, y), (1 : ℝ)),
        0 < graphTrialMassSq δ (fun r : Point ↦ (f τ ∘ e) r.1) q := by
      filter_upwards [continuous_fst.continuousAt.eventually
        ((contDiffAt_physical_graph_slope (hfamily τ).contDiffAt).continuousAt.eventually
          (lt_mem_nhds hsτ)),
        continuous_fst.continuousAt.eventually
        ((contDiffAt_physicalGraphRadicand (hfamily τ).contDiffAt).continuousAt.eventually
          (lt_mem_nhds hmτ))] with q hsq hmq
      rw [graphTrialMassSq_lift (hfamily τ) hmq.le]
      exact pow_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hmq) hsq)) _
    have ht := reflected_acoustic_timeShift α a δ (fun q : Point ↦ f τ q.1)
      ((0, y), 1) hmass
    have heq : (fun q : Point ↦ f τ q.1) ∘ trialGraphTimeShift a =
        fun q : Point ↦ (f τ ∘ e) q.1 := by
      funext q
      rcases q with ⟨⟨t, x⟩, k⟩
      simp only [trialGraphTimeShift, e, Function.comp_apply, Prod.mk_add_mk, add_zero]
    rw [heq, hf τ] at ht
    simpa only [trialGraphTimeShift, Prod.mk_add_mk, zero_add, add_zero] using ht
  have hH : H ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hleft := hasDerivAt_graphTrialAcoustic_lift_moving_surface (α := α) (δ := δ) (h := h)
    hψ hv hs hm
  have hright := hasDerivAt_graphTrialAcoustic_lift_moving_surface (α := α) (δ := δ) (h := H)
    hψc hvc hsc hmc
  rw [show acousticScale H δ 0 = H by simp [acousticScale]] at hright
  have hd : H * graphTrialShiftedPhaseLinearization α δ δ ψ v (a, y) =
      H * graphTrialShiftedPhaseLinearization α δ δ ψc vc (0, y) :=
    (hleft.congr_of_eventuallyEq htranslate.symm).unique hright
  have hψe : ψc = fun z : ST ↦ ψ (z.1 + a, z.2) := by
    funext z
    rcases z with ⟨t, x⟩
    simp only [ψc, e, Function.comp_apply, Prod.mk_add_mk, add_zero]
  have hve : vc = fun z : ST ↦ v (z.1 + a, z.2) := by
    funext z
    rcases z with ⟨t, x⟩
    simp only [vc, e, Function.comp_apply, Prod.mk_add_mk, add_zero]
  rw [← hψe, ← hve]
  exact (mul_left_cancel₀ hH hd).symm

local notation "Clock" E => (E × ℝ × ℝ) × ST

section SmoothedTrial

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The evaluated moving-surface remainder on the original phase coordinates.
The test jets and the shifted acoustic operator are evaluated at the physical
graph point. -/
theorem exists_graph_trial_smoothed_moving_surface_remainder_uncentered
    {p : ℕ} (hp : 1 < p) (rate : E) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a > t₀, 0 ≤ a → ∀ y ∈ Metric.ball (0 : Space) R,
      acousticScale h δ a ≤ b →
      let H := acousticScale h δ a
      let ψ (z : ST) := Ψ ((z.1 • rate, acousticScale h δ z.1), z)
      ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ →
        ∀ u : ℝ → ℝ, u 0 = a →
        HasDerivAt u (-(H * φ (a, y)) / phaseGraphSlope 1 ψ (a, y)) 0 →
        let ψτ (τ : ℝ) (z : ST) := ψ z + τ * (acousticScale h δ z.1 * φ z)
        let F τ := graphTrialClockResidual p rate h δ (ψτ τ) V (graphTrialClock rate h δ (u τ, y))
        let M τ := (physicalGraphMass (ψτ τ) (u τ, y) / acousticScale h δ (u τ)) ^
          (2 + 2 / ((p : ℝ) - 1))
        let B := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ δ
          ψ φ (a, y)
        ‖deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * H ^ 2) -
          deriv P₀ (acousticFastPhase h δ a) * B‖ ≤
          C * H * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (a, y)‖ := by
  intro Ψ V Ω hs hr hcancel
  obtain ⟨C, hC, hbound⟩ := exists_graph_trial_smoothed_moving_surface_remainder
    hp rate hδ hR hb hw hm L Q hbase hbaseBd hcorr hcorrBd hP hPBd hP₀ hPchart hwave hwaveBd
    hs hr hcancel
  have hcoef (j : ℕ) (hj : j ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr j) ∧
        ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr j) y‖ ≤ B := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using And.intro hbase hbaseBd
      · have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hj₀] using And.intro (hcorr j hj) (hcorrBd j hj)
  obtain ⟨hSmooth, _⟩ := exists_graph_trial_uniform_joint_bounds rate δ L 3
    (fun j hj ↦ (hcoef j hj).1) (fun j hj ↦ (hcoef j hj).2)
  refine ⟨C, hC, ?_⟩
  intro h hh a ha ha₀ y hy hscale H ψ φ hφ u hu hu' ψτ F M B
  let φc (z : ST) := φ (z.1 + a, z.2)
  have hφc : ContDiff ℝ ∞ φc :=
    hφ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hval : φc (0, y) = φ (a, y) := by simp only [φc, zero_add]
  have hu'' : HasDerivAt u (-(H * φc (0, y)) / phaseGraphSlope 1 ψ (a, y)) 0 := by
    rwa [hval]
  have hest := hbound h hh a ha ha₀ y hy hscale φc hφc u hu hu''
  have hΩ : ((a • rate, H, acousticFastPhase h δ a), (a, y)) ∈ Ω :=
    ⟨ha, ⟨mul_pos hh (Real.exp_pos _), hscale⟩, hy⟩
  have hpos : 0 < phaseGraphSlope 1 ψ (a, y) ∧ 0 < physicalGraphRadicand ψ (a, y) := by
    have hs' := hw.trans_le (hs _ hΩ)
    have hr' := hm.trans_le (hr _ hΩ)
    rw [show ((a • rate, H, acousticFastPhase h δ a), (a, y)) = graphTrialClock rate h δ (a, y) from rfl,
      graphTrialAnchoredGraph_at_clock] at hs' hr'
    exact ⟨hs', hr'⟩
  have hac := centered_phase_linearization (2 / ((p : ℝ) - 1)) δ h
    (hSmooth h hh) hφ hh a y hpos.1 hpos.2
  have hperturb : (fun τ (z : ST) ↦ ψ z + τ * (acousticScale h δ z.1 * φc (z.1 - a, z.2))) =
      ψτ := by
    funext τ z
    simp only [φc, ψτ, sub_add_cancel]
  have hjets (k : ℕ) : iteratedFDeriv ℝ k φc (0, y) = iteratedFDeriv ℝ k φ (a, y) := by
    have he : φc = fun z : ST ↦ φ (z + (a, 0)) := by
      funext z
      rcases z with ⟨t, x⟩
      simp only [φc, Prod.mk_add_mk, add_zero]
    rw [he, iteratedFDeriv_comp_add_right]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
  let ψcτ (τ : ℝ) (z : ST) :=
    ψ z + τ * (acousticScale h δ z.1 * φc (z.1 - a, z.2))
  change ‖deriv (fun τ ↦
      (physicalGraphMass (ψcτ τ) (u τ, y) / acousticScale h δ (u τ)) ^
        (2 + 2 / ((p : ℝ) - 1)) *
      graphTrialClockResidual p rate h δ (ψcτ τ) V (graphTrialClock rate h δ (u τ, y))) 0 /
      ((physicalGraphMass (ψcτ 0) (u 0, y) / acousticScale h δ (u 0)) ^
        (2 + 2 / ((p : ℝ) - 1)) * H ^ 2) -
      deriv P₀ (acousticFastPhase h δ a) *
        graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ δ
          (fun z : ST ↦ ψ (z.1 + a, z.2)) φc (0, y)‖ ≤
      C * H * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φc (0, y)‖ at hest
  rw [show ψcτ = ψτ from hperturb, hac] at hest
  simp_rw [hjets] at hest
  exact hest

end SmoothedTrial

/-- The real moving-surface remainder survives the slow-density normalization
and exponential shift. The source is the full corrected acoustic derivative. -/
theorem norm_graph_carrier_forward_component_error_le
    {p : ℕ} (hp : 1 < p) {h δ γ : ℝ} (hh : 0 < h)
    {ψ V J φ : ST → ℝ} (g θ : ℝ → ℝ) {z : ST}
    (hψ : DifferentiableAt ℝ ψ z)
    (hg : ∀ᶠ q in 𝓝 z, 0 < phaseGraphSlope 1 ψ q ∧ 0 < physicalGraphRadicand ψ q)
    (hφ : ContDiffAt ℝ 2 φ z) {B : ℝ} :
    let A := graphTrialAmplitude p ψ h δ
    let s := fun q ↦ Real.sqrt (physicalGraphSigma p ψ q)
    let Z := fun q : ST ↦ Real.exp (γ * q.1) * s q * J q
    let α := 2 / ((p : ℝ) - 1)
    let L := (graphWaveOperator ψ (fun q ↦ A q * J q) z +
      (p : ℝ) * (A z * V z) ^ (p - 1) * (A z * J z)) /
        (physicalGraphMass ψ z ^ 2 * A z)
    ‖L - g (θ z.1) * graphTrialShiftedPhaseLinearization α δ δ ψ
        (fun q ↦ Real.exp (-γ * q.1) * φ q) z‖ ≤ B →
    ‖Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
        (fun q ↦ Real.exp (-(γ * q.1)) * Z q) z -
      g (θ z.1) * (s z * graphTrialShiftedPhaseLinearization α δ (δ + γ) ψ φ z)‖ ≤
      (Real.exp (γ * z.1) * s z) * B := by
  intro A s Z α L hB
  have hn := graph_trial_slow_conjugated_moving_variation (δ := δ) hp hh γ V J hψ hg
  have hs := graph_trial_shifted_density_weighted_carrier_source p δ γ ψ g θ hφ
  change (Real.exp (γ * z.1) * s z) *
      (g (θ z.1) * graphTrialShiftedPhaseLinearization α δ δ ψ
        (fun q ↦ Real.exp (-γ * q.1) * φ q) z) = _ at hs
  rw [hn, ← hs, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left hB (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))

/-- The normalized graph wave of the moving variation agrees with the
evaluated residual derivative on any local physical inverse chart. -/
theorem graph_wave_moving_variation_eq_evaluated_residual
    {p : ℕ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h)
    {ψ U : ℝ → ST → ℝ} {v : (Clock E) → ℝ} {J : ST → ℝ}
    {s : ST} (ht : s.1 < 0) {Ω : Set ST} (hΩ : IsOpen Ω)
    (hv : ∀ q ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q)) :
    let X τ := physicalGraphCoordinates (U τ)
    let z τ := X τ s
    let A τ := graphTrialAmplitude p (ψ τ) h δ
    let V := v ∘ graphTrialClock rate h δ
    let u (r : ℝ × ST) := A r.1 (X r.1 r.2) * V (X r.1 r.2)
    let d (q : ST) := fderiv ℝ u (0, q) (1, 0)
    let H := acousticScale h δ (z 0).1
    let M τ := (physicalGraphMass (ψ τ) (z τ) / acousticScale h δ (z τ).1) ^
      (2 + 2 / ((p : ℝ) - 1))
    let F τ := graphTrialClockResidual p rate h δ (ψ τ) v (graphTrialClock rate h δ (z τ))
    (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (U τ) s ∧
      ContDiffOn ℝ ∞ (ψ τ) Ω ∧ z τ ∈ Ω ∧
      (∀ q ∈ Ω, 0 < phaseGraphSlope 1 (ψ τ) q) ∧
      (∀ q ∈ Ω, 0 < physicalGraphRadicand (ψ τ) q) ∧
      (∀ᶠ q in 𝓝 s, U τ q + ψ τ (X τ q) = (physicalToSimilarity q).1)) →
    ContDiffAt ℝ 3 u (0, s) →
    ContDiffAt ℝ ∞ (fun q ↦ A 0 q * J q) (z 0) →
    (d =ᶠ[𝓝 s] fun q ↦ A 0 (X 0 q) * J (X 0 q)) →
    (graphWaveOperator (ψ 0) (fun q ↦ A 0 q * J q) (z 0) +
      (p : ℝ) * (A 0 (z 0) * V (z 0)) ^ (p - 1) * (A 0 (z 0) * J (z 0))) /
        (physicalGraphMass (ψ 0) (z 0) ^ 2 * A 0 (z 0)) =
      deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * H ^ 2) := by
  intro X z A V u d H M F hnear hu hAJ hd
  have hnorm := normalized_linearized_wave_eq_deriv_prefactored_graphTrialClockResidual
    (ψ := ψ) (A := U) hp rate hh ht hΩ hv hnear hu
  obtain ⟨hU, hψ, hz, hs, _, hgraph⟩ := hnear.self_of_nhds
  have hX : ContDiffAt ℝ ∞ (X 0) s := hU.prodMk
    ((contDiffAt_fst.neg.inv (neg_pos.mpr ht).ne').smul contDiffAt_snd)
  let k : ST → ℝ := (fun q ↦ A 0 q * J q) ∘ X 0
  have hk : ContDiffAt ℝ 2 k s := (hAJ.comp s hX).of_le (by simp)
  have he : d =ᶠ[𝓝 s] k := hd
  have hc : ContDiffAt ℝ 2 d s := hk.congr_of_eventuallyEq he
  have hwave : waveOperator (Function.curry d) s.1 s.2 =
      waveOperator (Function.curry k) s.1 s.2 := by
    have hdd (a : ST) : (fun q ↦ fderiv ℝ d q a) =ᶠ[𝓝 s] fun q ↦ fderiv ℝ k q a :=
      (he.fderiv (𝕜 := ℝ)).mono fun q hq ↦ congrArg (fun L : ST →L[ℝ] ℝ ↦ L a) hq
    rw [waveOperator_eq_directional_trace (u := Function.curry d) (t := s.1) (x := s.2) hc,
      waveOperator_eq_directional_trace (u := Function.curry k) (t := s.1) (x := s.2) hk]
    simp only [Function.uncurry_curry, (hdd _).fderiv_eq]
  have hpull := waveOperator_physicalGraphPullback_eq_of_local_inverse ht hU
    (hψ.contDiffAt (hΩ.mem_nhds hz)) hAJ (hs _ hz).ne' hgraph
  change (waveOperator (Function.curry d) s.1 s.2 +
      (p : ℝ) * u (0, s) ^ (p - 1) * d s) /
        (physicalGraphMass (ψ 0) (z 0) ^ 2 * A 0 (z 0)) =
      deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * H ^ 2) at hnorm
  rw [hwave, hpull, hd.eq_of_nhds] at hnorm
  exact hnorm

/-- The exponential shift costs a fixed factor on the first four graph
jets after multiplication by the reciprocal time weight. -/
theorem exists_exp_mul_sum_norm_iteratedFDeriv_carrier_test_le (γ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (φ : ST → ℝ), ContDiff ℝ ∞ φ → ∀ z : ST,
      Real.exp (γ * z.1) *
        (∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k
          (fun q : ST ↦ Real.exp (-γ * q.1) * φ q) z‖) ≤
        C * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ z‖ := by
  let L : ST →L[ℝ] ℝ := (-γ) • ContinuousLinearMap.fst ℝ ℝ Space
  let G (k : ℕ) := ‖iteratedFDeriv ℝ k Real.exp 0‖ * ‖L‖ ^ k
  let B (k : ℕ) := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * G j
  have hG (k : ℕ) : 0 ≤ G k := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hB (k : ℕ) : 0 ≤ B k :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hG j)
  refine ⟨∑ k ∈ Finset.range 4, B k, Finset.sum_nonneg fun k _ ↦ hB k, ?_⟩
  intro φ hφ z
  let f (q : ST) := Real.exp (L (q + -z))
  let F (q : ST) := Real.exp (-γ * q.1) * φ q
  let T := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ z‖
  have hf : ContDiff ℝ ∞ f := (Real.contDiff_exp.comp L.contDiff).comp (contDiff_id.add contDiff_const)
  have hF : ContDiff ℝ ∞ F := (contDiff_fst.const_smul (-γ)).exp.mul hφ
  have hsplit : (fun q ↦ f q * φ q) = Real.exp (γ * z.1) • F := by
    funext q
    change Real.exp (-γ * (q + -z).1) * φ q =
      Real.exp (γ * z.1) * (Real.exp (-γ * q.1) * φ q)
    rw [← mul_assoc, ← Real.exp_add, Prod.fst_add, Prod.fst_neg]
    congr 2
    ring
  have hfDeriv (k : ℕ) : ‖iteratedFDeriv ℝ k f z‖ ≤ G k := by
    rw [show f = fun q ↦ (Real.exp ∘ L) (q + -z) from rfl,
      iteratedFDeriv_comp_add_right, add_neg_cancel,
      L.iteratedFDeriv_comp_right (Real.contDiff_exp (n := ∞)) 0 (by simp), map_zero]
    exact ((iteratedFDeriv ℝ k Real.exp 0).norm_compContinuousLinearMap_le
      (fun _ ↦ L)).trans_eq
        (by simp only [G, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hnorm : ‖iteratedFDeriv ℝ k (fun q ↦ f q * φ q) z‖ =
      Real.exp (γ * z.1) * ‖iteratedFDeriv ℝ k F z‖ := by
    rw [hsplit, iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (γ * z.1) * ‖iteratedFDeriv ℝ k F z‖ ≤ B k * T
  rw [← hnorm]
  refine (norm_iteratedFDeriv_mul_le hf hφ z (by simp)).trans ?_
  unfold B
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : k - j ∈ Finset.range 4 :=
    Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp hk))
  have hφ' : ‖iteratedFDeriv ℝ (k - j) φ z‖ ≤ T :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (iteratedFDeriv ℝ i φ z)) hj'
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfDeriv j) (Nat.cast_nonneg _)) hφ'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hG j))

/-- Local inverse coordinates realizing a moving phase surface and its
normalized physical variation at a graph point. -/
structure GraphCarrierInverseVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (h δ : ℝ) (ψ φ : ST → ℝ) (v : (Clock E) → ℝ)
    (z : ST) (J : ST → ℝ) where
  /-- The fixed Cartesian point. -/
  point : ST
  /-- The inverse phases for the perturbed graphs. -/
  phase : ℝ → ST → ℝ
  /-- A common open domain for the graphs. -/
  domain : Set ST
  time_neg : point.1 < 0
  isOpen_domain : IsOpen domain
  point_eq : physicalGraphCoordinates (phase 0) point = z
  differentiable_phase : DifferentiableAt ℝ (fun τ ↦ phase τ point) 0
  inverse_graph :
    let ψτ (τ : ℝ) (q : ST) := ψ q + τ * (acousticScale h δ q.1 * φ q)
    let X τ := physicalGraphCoordinates (phase τ)
    ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (phase τ) point ∧
      ContDiffOn ℝ ∞ (ψτ τ) domain ∧ X τ point ∈ domain ∧
      (∀ q ∈ domain, 0 < phaseGraphSlope 1 (ψτ τ) q) ∧
      (∀ q ∈ domain, 0 < physicalGraphRadicand (ψτ τ) q) ∧
      (∀ᶠ q in 𝓝 point, phase τ q + ψτ τ (X τ q) = (physicalToSimilarity q).1)
  smooth_wave :
    let ψτ (τ : ℝ) (q : ST) := ψ q + τ * (acousticScale h δ q.1 * φ q)
    let X τ := physicalGraphCoordinates (phase τ)
    ContDiffAt ℝ 3 (fun r : ℝ × ST ↦
      graphTrialAmplitude p (ψτ r.1) h δ (X r.1 r.2) *
        v (graphTrialClock rate h δ (X r.1 r.2))) (0, point)
  smooth_variation : ContDiffAt ℝ ∞ (fun q ↦ graphTrialAmplitude p ψ h δ q * J q) z
  variation_eq :
    let ψτ (τ : ℝ) (q : ST) := ψ q + τ * (acousticScale h δ q.1 * φ q)
    let X τ := physicalGraphCoordinates (phase τ)
    let u (r : ℝ × ST) := graphTrialAmplitude p (ψτ r.1) h δ (X r.1 r.2) *
      v (graphTrialClock rate h δ (X r.1 r.2))
    (fun q ↦ fderiv ℝ u (0, q) (1, 0)) =ᶠ[𝓝 point]
      fun q ↦ graphTrialAmplitude p ψ h δ (X 0 q) * J (X 0 q)

/-- The local physical inverse supplies the clock velocity and identifies the
normalized variation with the derivative of the prefactored clock residual. -/
theorem GraphCarrierInverseVariation.clock_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 < p) {rate : E} {h δ : ℝ} (hh : 0 < h)
    {ψ φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : (Clock E) → ℝ}
    {a : ℝ} {y : Space} {J : ST → ℝ}
    (K : GraphCarrierInverseVariation p rate h δ ψ φ v (a, y) J)
    (hv : ∀ q ∈ K.domain, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q)) :
    let z : ST := (a, y)
    let u τ := K.phase τ K.point
    let ψτ (τ : ℝ) (q : ST) := ψ q + τ * (acousticScale h δ q.1 * φ q)
    let A := graphTrialAmplitude p ψ h δ
    let V := v ∘ graphTrialClock rate h δ
    let M τ := (physicalGraphMass (ψτ τ) (u τ, y) / acousticScale h δ (u τ)) ^
      (2 + 2 / ((p : ℝ) - 1))
    let F τ := graphTrialClockResidual p rate h δ (ψτ τ) v (graphTrialClock rate h δ (u τ, y))
    ContDiffAt ℝ ∞ ψ z ∧
    (∀ᶠ q in 𝓝 z, 0 < phaseGraphSlope 1 ψ q ∧ 0 < physicalGraphRadicand ψ q) ∧
    u 0 = a ∧ HasDerivAt u (-(acousticScale h δ a * φ z) / phaseGraphSlope 1 ψ z) 0 ∧
    (graphWaveOperator ψ (fun q ↦ A q * J q) z +
      (p : ℝ) * (A z * V z) ^ (p - 1) * (A z * J z)) /
      (physicalGraphMass ψ z ^ 2 * A z) =
        deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * acousticScale h δ a ^ 2) := by
  intro z u ψτ A V M F
  let qτ τ := physicalGraphCoordinates (K.phase τ) K.point
  have hq : qτ 0 = z := K.point_eq
  have hψ₀ : ψτ 0 = ψ := by funext q; simp only [ψτ, zero_mul, add_zero]
  obtain ⟨_, hψ, hmem, hpos, hrad, _⟩ := K.inverse_graph.self_of_nhds
  have hψz : ContDiffAt ℝ ∞ ψ z := by
    rw [← hq, ← hψ₀]
    exact hψ.contDiffAt (K.isOpen_domain.mem_nhds hmem)
  have hσ : ∀ᶠ q in 𝓝 z, 0 < phaseGraphSlope 1 ψ q ∧ 0 < physicalGraphRadicand ψ q := by
    filter_upwards [K.isOpen_domain.mem_nhds (hq ▸ hmem)] with q hq'
    rw [← hψ₀]
    exact ⟨hpos q hq', hrad q hq'⟩
  have hu₀ : u 0 = a := congrArg Prod.fst hq
  have hyτ (τ : ℝ) : qτ τ = (u τ, y) := by
    have hy₀ := congrArg Prod.snd hq
    change (-K.point.1)⁻¹ • K.point.2 = y at hy₀
    change (u τ, (-K.point.1)⁻¹ • K.point.2) = (u τ, y)
    rw [hy₀]
  have hu : HasDerivAt u (-(acousticScale h δ a * φ z) / phaseGraphSlope 1 ψ z) 0 := by
    have he : ∀ᶠ τ in 𝓝 0, u τ + ψ (u τ, y) +
        τ * (acousticScale h δ (u τ) * φ (u τ, y)) = (physicalToSimilarity K.point).1 := by
      filter_upwards [K.inverse_graph] with τ ⟨_, _, _, _, _, hinv⟩
      have hi := hinv.self_of_nhds
      change u τ + ψτ τ (qτ τ) = _ at hi
      rw [hyτ] at hi
      simpa only [ψτ, add_assoc] using hi
    have hdiff : DifferentiableAt ℝ (fun r ↦ φ (r, y)) (u 0) :=
      (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    have hψd : DifferentiableAt ℝ ψ (u 0, y) := by
      rw [hu₀]
      exact hψz.differentiableAt (by simp)
    have hne : phaseGraphSlope 1 ψ (u 0, y) ≠ 0 := by
      rw [hu₀]
      exact hσ.self_of_nhds.1.ne'
    have hmove := hasDerivAt_moving_phase_graph K.differentiable_phase hψd hne hdiff he
    change HasDerivAt u (-(acousticScale h δ (u 0) * φ (u 0, y)) /
      phaseGraphSlope 1 ψ (u 0, y)) 0 at hmove
    rwa [hu₀] at hmove
  refine ⟨hψz, hσ, hu₀, hu, ?_⟩
  have hAJ : ContDiffAt ℝ ∞ (fun q ↦ graphTrialAmplitude p (ψτ 0) h δ q * J q) (qτ 0) := by
    rw [hψ₀, hq]
    exact K.smooth_variation
  have hd := K.variation_eq
  have hiden := graph_wave_moving_variation_eq_evaluated_residual (ψ := ψτ) (U := K.phase)
    (J := J) hp rate hh K.time_neg K.isOpen_domain hv K.inverse_graph K.smooth_wave hAJ
      (by simpa only [hψ₀, ψτ, Function.comp_apply] using hd)
  change (graphWaveOperator (ψτ 0) (fun q ↦ graphTrialAmplitude p (ψτ 0) h δ q * J q) (qτ 0) +
    (p : ℝ) * (graphTrialAmplitude p (ψτ 0) h δ (qτ 0) * V (qτ 0)) ^ (p - 1) *
      (graphTrialAmplitude p (ψτ 0) h δ (qτ 0) * J (qτ 0))) /
    (physicalGraphMass (ψτ 0) (qτ 0) ^ 2 * graphTrialAmplitude p (ψτ 0) h δ (qτ 0)) =
    deriv (fun τ ↦ (physicalGraphMass (ψτ τ) (qτ τ) /
    acousticScale h δ (qτ τ).1) ^ (2 + 2 / ((p : ℝ) - 1)) *
    graphTrialClockResidual p rate h δ (ψτ τ) v (graphTrialClock rate h δ (qτ τ))) 0 /
      ((physicalGraphMass (ψτ 0) (qτ 0) / acousticScale h δ (qτ 0).1) ^
        (2 + 2 / ((p : ℝ) - 1)) * acousticScale h δ (qτ 0).1 ^ 2) at hiden
  simp_rw [hyτ] at hiden
  rw [hu₀, hψ₀] at hiden
  simpa only [M, F, hψ₀, hu₀] using hiden

section SmoothedForward

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The actual smoothed trial gives a shifted forward error of order H
for a real moving variation. Its constant is uniform in graph time and
the source uses the full shifted acoustic derivative. -/
theorem exists_graph_trial_smoothed_shifted_forward_remainder
    {p : ℕ} (hp : 1 < p) (rate : E) (γ : ℝ) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a > t₀, 0 ≤ a → ∀ y ∈ Metric.ball (0 : Space) R,
      acousticScale h δ a ≤ b →
      let z : ST := (a, y)
      let ψ (q : ST) := Ψ ((q.1 • rate, acousticScale h δ q.1), q)
      let Qv := V ∘ graphTrialClock rate h δ
      let θ := acousticFastPhase h δ
      let s (q : ST) := Real.sqrt (physicalGraphSigma p ψ q)
      ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → ∀ J : ST → ℝ,
      GraphCarrierInverseVariation p rate h δ ψ
        (fun q ↦ Real.exp (-γ * q.1) * φ q) V z J →
      let Z (q : ST) := Real.exp (γ * q.1) * s q * J q
      ‖Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ Qv h δ
          (fun q ↦ Real.exp (-(γ * q.1)) * Z q) z -
        deriv P₀ (θ z.1) * (s z * graphTrialShiftedPhaseLinearization
          (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ φ z)‖ ≤
        C * acousticScale h δ z.1 * (s z * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ z‖) := by
  intro Ψ V Ω hs hmarg hcancel
  obtain ⟨A, hA, hrem⟩ := exists_graph_trial_smoothed_moving_surface_remainder_uncentered
    hp rate hδ hR hb hw hm L Q hbase hbaseBd hcorr hcorrBd hP hPBd hP₀ hPchart hwave hwaveBd
    hs hmarg hcancel
  obtain ⟨B, hB, hjets⟩ := exists_exp_mul_sum_norm_iteratedFDeriv_carrier_test_le γ
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro h hh a ha ha₀ y hy hscale z ψ Qv θ s φ hφ J K Z
  let φw (q : ST) := Real.exp (-γ * q.1) * φ q
  have hφw : ContDiff ℝ ∞ φw := (contDiff_fst.const_smul (-γ)).exp.mul hφ
  have hV (q : ST) (_ : q ∈ K.domain) : ContDiffAt ℝ ∞ V (graphTrialClock rate h δ q) :=
    contDiffAt_graphTrialSmoothedProfile_of_pos Q hP (fun j hj ↦ (hwave j hj).continuous)
      (mul_pos hh (Real.exp_pos _))
  obtain ⟨hψ, hσ, hu₀, hu, he⟩ := K.clock_formula hp hh hφw hV
  have hraw := hrem h hh a ha ha₀ y hy hscale φw hφw _ hu₀ hu
  have hweight := hjets φ hφ z
  have hB' := norm_graph_carrier_forward_component_error_le (ψ := ψ) (V := Qv)
    (J := J) (γ := γ) (B := A * acousticScale h δ a *
      ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φw (a, y)‖)
    hp hh (deriv P₀) θ (hψ.differentiableAt (by simp)) hσ
    (hφ.contDiffAt.of_le (by simp)) (by rw [he]; exact hraw)
  refine hB'.trans ?_
  calc
    _ = (A * acousticScale h δ z.1 * s z) *
        (Real.exp (γ * z.1) * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φw z‖) := by ring
    _ ≤ (A * acousticScale h δ z.1 * s z) *
        (B * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ z‖) :=
      mul_le_mul_of_nonneg_left hweight
        (mul_nonneg (mul_nonneg hA (mul_pos hh (Real.exp_pos _)).le) (Real.sqrt_nonneg _))
    _ = _ := by ring

end SmoothedForward

/-- The real moving-surface estimates give the weighted Fourier carrier
bound once the shifted inverse furnishes the real and imaginary test fields.
The inverse source equation is required only on the support of the adjoint
test. The norms of the forward field and its jet majorant are measured in
Cartesian graph coordinates. -/
theorem norm_physical_carrier_pairing_le_of_shifted_inverse
    {t₀ r R h δ γ C D B : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (p : ℕ) {ψ V : ST → ℝ} (P g θ : ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < physicalGraphRadicand ψ z)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (ht : ∀ x ∈ tsupport w, 0 ≤ x.1)
    (hwB : lpNorm w 2 volume ≤ B)
    (W : L²₀) (G : L²₀ →L[ℂ] L²₀)
    (hW : (W : E₀ → ℂ) =ᵐ[volume] w ∘ cart)
    (hG : ∀ v : L²₀, (G v : E₀ → ℂ) =ᵐ[volume]
      fun x ↦ g (θ (WithLp.ofLp x).1) • v x) :
    let A := graphBasicPhysicalOperator t₀ hr hrR p ψ V
      (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w
    let s (z : ST) := Real.sqrt (physicalGraphSigma p ψ z)
    let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
    let forward (Z : ST → ℝ) (z : ST) := Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
      (fun q ↦ Real.exp (-(γ * q.1)) * Z q) z
    let jets (φ : ST → ℝ) (z : ST) := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ z‖
    MemLp A 2 volume →
    (∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
      let f (x : CT) := F (WithLp.toLp 2 (chart x))
      let S (x : CT) := g (θ x.1) • f x
      let N := ‖carrierSchwartzWeightedFourier F‖
      ∃ (φ₁ φ₂ Z₁ Z₂ : ST → ℝ),
        let Z (q : ST) : ℂ := ⟨Z₁ q, Z₂ q⟩
        let J := (tsupport w).indicator (fun x : CT ↦ s (chart x) * (jets φ₁ (chart x) + jets φ₂ (chart x)))
        ContDiff ℝ ∞ Z ∧ MemLp (Z ∘ chart) 2 volume ∧ MemLp J 2 volume ∧ MemLp S 2 volume ∧
        lpNorm (Z ∘ chart) 2 volume ≤ D * N ∧ lpNorm J 2 volume ≤ D * N ∧
        AEStronglyMeasurable ((tsupport w).indicator
          (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart - S)) volume ∧
        (∀ x ∈ tsupport w, s (chart x) * L φ₁ (chart x) = (f x).re ∧
          s (chart x) * L φ₂ (chart x) = (f x).im) ∧
        (∀ x ∈ tsupport w,
          ‖forward Z₁ (chart x) - g (θ x.1) * (s (chart x) * L φ₁ (chart x))‖ ≤
            C * acousticScale h δ x.1 * (s (chart x) * jets φ₁ (chart x)) ∧
          ‖forward Z₂ (chart x) - g (θ x.1) * (s (chart x) * L φ₂ (chart x))‖ ≤
            C * acousticScale h δ x.1 * (s (chart x) * jets φ₂ (chart x)))) →
    ∀ v : L²₀, MemLp (carrierWeightedFourier 40 v) 2 volume →
      ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • v x)‖ ≤
        (D * (1 + C * B) * (lpNorm A 2 volume + h)) *
          lpNorm (carrierWeightedFourier 40 v) 2 volume := by
  intro A s L forward jets hA htests
  apply norm_physical_carrier_pairing_le_of_compact_schwartz W G hW hG
  intro F hF
  obtain ⟨φ₁, φ₂, Z₁, Z₂, hZ, hZLp, hJLp, hSLp, hZn, hJn, hmeas, hinv, herror⟩ := htests F hF
  let Z (q : ST) : ℂ := ⟨Z₁ q, Z₂ q⟩
  let J := (tsupport w).indicator (fun x : CT ↦ s (chart x) * (jets φ₁ (chart x) + jets φ₂ (chart x)))
  let S (x : CT) : ℂ := g (θ x.1) • F (WithLp.toLp 2 (chart x))
  let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart - S
  let N := ‖carrierSchwartzWeightedFourier F‖
  have hcomp (x : CT) (hx : x ∈ tsupport w) :
      ‖(e x).re‖ + ‖(e x).im‖ ≤ C * acousticScale h δ x.1 * ‖J x‖ := by
    have he₁ : (e x).re = forward Z₁ (chart x) -
        g (θ x.1) * (s (chart x) * L φ₁ (chart x)) := by
      rw [(hinv x hx).1]
      simp only [e, S, forward, Function.comp_apply, Pi.sub_apply, Complex.sub_re,
        graphTrialComplexShiftedSlowConjugated, Z, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have he₂ : (e x).im = forward Z₂ (chart x) -
        g (θ x.1) * (s (chart x) * L φ₂ (chart x)) := by
      rw [(hinv x hx).2]
      simp only [e, S, forward, Function.comp_apply, Pi.sub_apply, Complex.sub_im,
        graphTrialComplexShiftedSlowConjugated, Z, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hJ₀ : 0 ≤ J x := by
      rw [show J x = _ from indicator_of_mem hx _]
      exact mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ norm_nonneg _))
    rw [he₁, he₂, Real.norm_of_nonneg hJ₀]
    refine (add_le_add (herror x hx).1 (herror x hx).2).trans_eq ?_
    rw [show J x = _ from indicator_of_mem hx _]
    ring
  have hint := norm_integral_graph_carrier_le_component_errors hr hrR hh hδ hC
    p P g θ hψ hV hs hm hZ hw hwc hws ht hZLp hA hSLp hJLp hmeas hcomp
  refine hint.trans ?_
  have hDN : 0 ≤ D * N := mul_nonneg hD (norm_nonneg _)
  calc
    _ ≤ (D * N) * lpNorm A 2 volume + C * h * (D * N) * B :=
      add_le_add (mul_le_mul_of_nonneg_right hZn lpNorm_nonneg)
        (mul_le_mul (mul_le_mul_of_nonneg_left hJn (mul_nonneg hC hh.le)) hwB
          lpNorm_nonneg (mul_nonneg (mul_nonneg hC hh.le) hDN))
    _ = D * N * (lpNorm A 2 volume + C * B * h) := by ring
    _ ≤ D * N * ((1 + C * B) * (lpNorm A 2 volume + h)) := by
      apply mul_le_mul_of_nonneg_left _ hDN
      nlinarith only [mul_nonneg (mul_nonneg hC hB) (lpNorm_nonneg (f := A) (p := 2) (μ := volume)),
        hh.le]
    _ = _ := by ring

section SmoothedPairing

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The evaluated trial supplies the projected carrier bound on the
order-forty Fourier domain. The compact inverse solves the shifted acoustic
equation and controls its full spacetime jet through order forty-one.
The moving wave is supplied by local physical inverse graphs. -/
theorem exists_norm_physical_carrier_pairing_le_of_smoothed_shifted_inverse
    {p : ℕ} (hp : 1 < p) (rate : E) (γ : ℝ) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C ≥ (0 : ℝ), ∀ {r h D B M : ℝ}, ∀ (hr : 0 < r) (hrR : r < R),
      0 < h → 0 ≤ D → 0 ≤ B → 0 ≤ M →
      let ψ (q : ST) := Ψ ((q.1 • rate, acousticScale h δ q.1), q)
      let Qv := V ∘ graphTrialClock rate h δ
      let θ := acousticFastPhase h δ
      let g := deriv P₀
      let s (q : ST) := Real.sqrt (physicalGraphSigma p ψ q)
      let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
      let Ωr := Ioi t₀ ×ˢ Metric.ball (0 : Space) r
      ContDiffOn ℝ ∞ ψ Ωr → ContDiffOn ℝ ∞ Qv Ωr →
      (∀ z ∈ Ωr, 0 < phaseGraphSlope 1 ψ z) →
      (∀ z ∈ Ωr, 0 < physicalGraphRadicand ψ z) →
      ∀ (w : CT → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ chart ⁻¹' Ωr →
      (∀ x ∈ tsupport w, 0 ≤ x.1 ∧ acousticScale h δ x.1 ≤ b ∧ s (chart x) ≤ M) →
      lpNorm w 2 volume ≤ B →
      ∀ (W : L²₀) (G : L²₀ →L[ℂ] L²₀),
      (W : E₀ → ℂ) =ᵐ[volume] w ∘ cart →
      (∀ v : L²₀, (G v : E₀ → ℂ) =ᵐ[volume]
        fun x ↦ g (θ (WithLp.ofLp x).1) • v x) →
      let A := graphBasicPhysicalOperator t₀ hr hrR p ψ Qv
        (acousticScale h δ) (P₀ ∘ θ) (graphTrialDensityRate p δ + γ) w
      MemLp A 2 volume →
      (∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
        let f (x : CT) := F (WithLp.toLp 2 (chart x))
        let S (x : CT) := g (θ x.1) • f x
        let N := ‖carrierSchwartzWeightedFourier F‖
        ∃ (φ₁ φ₂ J₁ J₂ : ST → ℝ),
          let Z (q : ST) : ℂ := ⟨Real.exp (γ * q.1) * s q * J₁ q,
            Real.exp (γ * q.1) * s q * J₂ q⟩
          let T (x : CT) := ∑ k ∈ Finset.range 42,
            (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
          ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧ ContDiff ℝ ∞ Z ∧
          MemLp T 2 volume ∧ lpNorm T 2 volume ≤ D * N ∧
          (∀ x, ‖Z (chart x)‖ ≤ M * T x) ∧ MemLp S 2 volume ∧
          AEStronglyMeasurable ((tsupport w).indicator
            (graphTrialComplexShiftedSlowConjugated p ψ Qv h δ γ Z ∘ chart - S)) volume ∧
          (∀ x ∈ tsupport w, s (chart x) * L φ₁ (chart x) = (f x).re ∧
            s (chart x) * L φ₂ (chart x) = (f x).im) ∧
          (∀ x ∈ tsupport w,
            Nonempty (GraphCarrierInverseVariation p rate h δ ψ
              (fun q ↦ Real.exp (-γ * q.1) * φ₁ q) V (chart x) J₁) ∧
            Nonempty (GraphCarrierInverseVariation p rate h δ ψ
              (fun q ↦ Real.exp (-γ * q.1) * φ₂ q) V (chart x) J₂))) →
      ∀ v : L²₀, MemLp (carrierWeightedFourier 40 v) 2 volume →
        ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • v x)‖ ≤
          ((1 + M) * D * (1 + C * B) * (scalarL2Norm A + h)) *
            lpNorm (carrierWeightedFourier 40 v) 2 volume := by
  intro Ψ V Ω hs hmarg hcancel
  obtain ⟨C, hC, hrem⟩ := exists_graph_trial_smoothed_shifted_forward_remainder
    hp rate γ hδ hR hb hw hm L Q hbase hbaseBd hcorr hcorrBd hP hPBd hP₀ hPchart hwave hwaveBd
    hs hmarg hcancel
  refine ⟨C, hC, ?_⟩
  intro r h D B M hr hrR hh hD hB hM ψ Qv θ g s AShift Ωr hψ hQv hslope hmass
    w hwsmooth hwcomp hsupport htime hwB W G hW hG A hA htests
  rw [scalarL2Norm_eq_lpNorm hA.aestronglyMeasurable]
  refine norm_physical_carrier_pairing_le_of_shifted_inverse hr hrR hh hδ hC
    (mul_nonneg (by positivity : 0 ≤ 1 + M) hD) hB p (P₀ ∘ θ) g θ hψ hQv hslope hmass
    hwsmooth hwcomp hsupport (fun x hx ↦ (htime x hx).1) hwB W G hW hG hA ?_
  intro F hF
  obtain ⟨φ₁, φ₂, J₁, J₂, hφ₁, hφ₂, hZ, hT, hTn, hZpoint, hSLp, hmeas, hinv, hgeom⟩ :=
    htests F hF
  let Z₁ (q : ST) := Real.exp (γ * q.1) * s q * J₁ q
  let Z₂ (q : ST) := Real.exp (γ * q.1) * s q * J₂ q
  let Z (q : ST) : ℂ := ⟨Z₁ q, Z₂ q⟩
  let T (x : CT) := ∑ k ∈ Finset.range 42,
    (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
  let jet (x : CT) := ∑ k ∈ Finset.range 4,
    (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
  let J := (tsupport w).indicator (fun x : CT ↦ s (chart x) * jet x)
  let N := ‖carrierSchwartzWeightedFourier F‖
  have hJm : AEStronglyMeasurable J volume := by
    apply (aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).2
    have hjs : ContinuousOn (fun x : CT ↦ s (chart x)) (tsupport w) := by
      intro x hx
      have hloc : chart x ∈ Ωr := hsupport hx
      have hopen : IsOpen Ωr := isOpen_Ioi.prod Metric.isOpen_ball
      have hψz := hψ.contDiffAt (hopen.mem_nhds hloc)
      have hc := (contDiffAt_physicalGraphMass_sigma p hψz (hmass _ hloc)
        (hslope _ hloc)).2.continuousAt.sqrt
      exact (hc.comp (chart).continuous.continuousAt).continuousWithinAt
    have hj : Continuous jet := by
      unfold jet
      exact continuous_finsetSum _ fun k _ ↦
        (((hφ₁.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm).add
          (((hφ₂.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm)
    exact (hjs.mul hj.continuousOn).aestronglyMeasurable isClosed_closure.measurableSet
  have hdom (x : CT) : ‖J x‖ ≤ M * T x := by
    have hT₀ : 0 ≤ T x := Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    by_cases hx : x ∈ tsupport w
    · have hj₀ : 0 ≤ jet x := Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [show J x = _ from indicator_of_mem hx _,
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hj₀)]
      exact mul_le_mul (htime x hx).2.2
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
          (fun k _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))) hj₀ hM
    · rw [show J x = _ from indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg hM hT₀
  have hMT : MemLp (fun x ↦ M * T x) 2 volume := hT.const_smul M
  have hJbound : lpNorm J 2 volume ≤ (1 + M) * D * N := by
    refine (lpNorm_mono_real hMT hdom).trans ?_
    change lpNorm (M • T) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM]
    exact (mul_le_mul_of_nonneg_left hTn hM).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD) (norm_nonneg _))
  have hZnorm : lpNorm (Z ∘ chart) 2 volume ≤ (1 + M) * D * N := by
    refine (lpNorm_mono_real hMT hZpoint).trans ?_
    change lpNorm (M • T) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM]
    exact (mul_le_mul_of_nonneg_left hTn hM).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD) (norm_nonneg _))
  refine ⟨φ₁, φ₂, Z₁, Z₂, hZ, hMT.mono' ((hZ.continuous.comp (chart).continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall hZpoint), ?_, hSLp, hZnorm, ?_, hmeas, hinv, ?_⟩
  · simpa only [J, jet, Finset.sum_add_distrib] using hMT.mono' hJm (Filter.Eventually.of_forall hdom)
  · simpa only [J, jet, Finset.sum_add_distrib] using hJbound
  · intro x hx
    obtain ⟨K₁, K₂⟩ := hgeom x hx
    have hloc := hsupport hx
    have hy : (chart x).2 ∈ Metric.ball (0 : Space) R :=
      Metric.ball_subset_ball hrR.le hloc.2
    exact ⟨hrem h hh (chart x).1 hloc.1 (htime x hx).1 (chart x).2 hy (htime x hx).2.1
        φ₁ hφ₁ J₁ K₁.some,
      hrem h hh (chart x).1 hloc.1 (htime x hx).1 (chart x).2 hy (htime x hx).2.1
        φ₂ hφ₂ J₂ K₂.some⟩

end SmoothedPairing

end

end NLW
