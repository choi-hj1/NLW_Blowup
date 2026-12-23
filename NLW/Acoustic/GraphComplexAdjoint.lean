module

public import NLW.Acoustic.GraphTrialAdjoint
import all NLW.Acoustic.GraphTrialAdjoint
import all NLW.Scalar.AdjointPair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Complex shifted pairing for the physical trial wave -/

public section

namespace NLW

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ContDiff Topology

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

private theorem direction_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set CT} (hU : IsOpen U) {f : CT → E} (hf : ContDiffOn ℝ ∞ f U) (d : CT) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x d) U := by
  intro x hx
  exact (((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem contDiffOn_sum_univ {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set CT} {f : ι → CT → E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (∑ i, f i) U := by
  rw [show (∑ i, f i) = (fun x ↦ ∑ i, f i x) from funext (fun x ↦ Finset.sum_apply x Finset.univ f)]
  exact ContDiffOn.sum fun i _ ↦ hf i

private theorem scalarTransport_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set CT} (hU : IsOpen U) {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    {f : CT → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (scalarTransport B f) U := by
  unfold scalarTransport scalarSkewDirection
  exact (direction_contDiffOn hU hf _).add
    (contDiffOn_sum_univ fun i ↦ ContDiffOn.const_smul (1 / 2 : ℝ)
      (((hB i).smul (direction_contDiffOn hU hf (scalarSpatialDirection i))).add
        (direction_contDiffOn hU ((hB i).smul hf) (scalarSpatialDirection i))))

private theorem scalarDivergence_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set CT} (hU : IsOpen U) {g : Fin 3 → Fin 3 → CT → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) {f : CT → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (scalarDivergenceOperator g f) U := by
  unfold scalarDivergenceOperator
  exact (contDiffOn_sum_univ fun i ↦ direction_contDiffOn hU
    (contDiffOn_sum_univ fun j ↦ (hg i j).smul (direction_contDiffOn hU hf
      (scalarSpatialDirection j))) (scalarSpatialDirection i)).neg

private theorem scalarShiftedOperator_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set CT} (hU : IsOpen U) {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ}
    {Q : CT → ℝ} (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) (hQ : ContDiffOn ℝ ∞ Q U) (c : ℝ)
    {f : CT → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (scalarShiftedOperator B g Q c f) U := by
  have hs {w : CT → E} (hw : ContDiffOn ℝ ∞ w U) :
      ContDiffOn ℝ ∞ (scalarTransport B w + c • w) U :=
    (scalarTransport_contDiffOn hU hB hw).add (hw.const_smul c)
  exact ((hs (hs hf)).add (scalarDivergence_contDiffOn hU hg hf)).add (hQ.smul hf)

section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : Set CT} (hU : IsOpen U) (L : E →L[ℝ] W)

include hU

private theorem map_direction {f : CT → E} {g : CT → W} {x : CT} (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (he : EqOn g (L ∘ f) U) (d : CT) :
    L (fderiv ℝ f x d) = fderiv ℝ g x d := by
  have he' : g =ᶠ[𝓝 x] L ∘ f := Filter.mem_of_superset (hU.mem_nhds hx) he
  rw [he'.fderiv_eq, L.fderiv_comp_left ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)), comp_apply]

private theorem map_transport_shift {B : Fin 3 → CT → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (c : ℝ)
    {f : CT → E} {g : CT → W} (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn g (L ∘ f) U) :
    EqOn (L ∘ (scalarTransport B f + c • f)) (scalarTransport B g + c • g) U := by
  intro x hx
  have hm (i : Fin 3) : EqOn (B i • g) (L ∘ (B i • f)) U := by
    intro y hy
    simp only [Function.comp_apply, Pi.smul_apply', map_smul]
    exact congrArg (fun v ↦ B i y • v) (he hy)
  simp only [Function.comp_apply, scalarTransport, scalarSkewDirection, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.smul_apply', map_add, map_sum, map_smul,
    map_direction hU L hx hf he, map_direction hU L hx ((hB _).smul hf) (hm _), he hx]

private theorem map_divergence {g : Fin 3 → Fin 3 → CT → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) {f : CT → E} (hf : ContDiffOn ℝ ∞ f U)
    {x : CT} (hx : x ∈ U) :
    L (scalarDivergenceOperator g f x) = scalarDivergenceOperator g (L ∘ f) x := by
  have he (i : Fin 3) :
      EqOn (∑ j, g i j • fun y ↦ fderiv ℝ (L ∘ f) y (scalarSpatialDirection j))
        (L ∘ (∑ j, g i j • fun y ↦ fderiv ℝ f y (scalarSpatialDirection j))) U := by
    intro y hy
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply', map_sum, map_smul,
      map_direction hU L hy hf (fun _ _ ↦ rfl)]
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact map_direction hU L hx (contDiffOn_sum_univ fun j ↦
    (hg i j).smul (direction_contDiffOn hU hf (scalarSpatialDirection j))) (he i) _

private theorem map_shifted_operator {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (Q : CT → ℝ) (c : ℝ) {f : CT → E} (hf : ContDiffOn ℝ ∞ f U) {x : CT} (hx : x ∈ U) :
    L (scalarShiftedOperator B g Q c f x) = scalarShiftedOperator B g Q c (L ∘ f) x := by
  have hs : ContDiffOn ℝ ∞ (scalarTransport B f + c • f) U :=
    (scalarTransport_contDiffOn hU hB hf).add (hf.const_smul c)
  have he := (map_transport_shift hU L hB c hf (fun _ _ ↦ rfl)).symm
  have hout := map_transport_shift hU L hB c hs he hx
  simp only [scalarShiftedOperator, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
    Function.comp_apply, map_add, map_smul, map_divergence hU L hg hf hx]
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul] at hout
  rw [hout]

end

/-- The graph adjoint on complex fields uses the scalar operator in the Lebesgue chart. -/
@[expose] noncomputable def graphTrialComplexAdjoint (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ)
    (c : ℝ) (u : ST → ℂ) (z : ST) : ℂ :=
  scalarShiftedOperator
    (fun i ↦ graphTrialDrift ψ i ∘ graphTrialProductChart.symm)
    (fun i j ↦ graphTrialSpatialMatrix ψ i j ∘ graphTrialProductChart.symm)
    (fun x ↦ graphTrialOscillatorPotential p H P (graphTrialProductChart.symm x) +
      graphTrialPotential p ψ V H P (graphTrialProductChart.symm x))
    c (u ∘ graphTrialProductChart.symm) (graphTrialProductChart z)

private theorem drift_contDiffOn {Ω : Set ST} (hΩ : IsOpen Ω) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) (i : Fin 3) :
    ContDiffOn ℝ ∞ (graphTrialDrift ψ i) Ω :=
  fun z hz ↦ (smooth_principal (hψ.contDiffAt (hΩ.mem_nhds hz))
    (hw z hz) (hr z hz) i.succ 0).contDiffWithinAt

local notation "F" => graphTrialProductChart.symm

private theorem chart_drift_contDiffOn {Ω : Set ST} (hΩ : IsOpen Ω) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) (i : Fin 3) :
    ContDiffOn ℝ ∞ (graphTrialDrift ψ i ∘ F) (F ⁻¹' Ω) :=
  (drift_contDiffOn hΩ hψ hw hr i).comp graphTrialProductChart.symm.contDiff.contDiffOn (fun _ h ↦ h)

private theorem chart_matrix_contDiffOn {Ω : Set ST} (hΩ : IsOpen Ω) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (graphTrialSpatialMatrix ψ i j ∘ F) (F ⁻¹' Ω) :=
  (show ContDiffOn ℝ ∞ (graphTrialSpatialMatrix ψ i j) Ω from
    fun z hz ↦ (smooth_spatial_matrix (hψ.contDiffAt (hΩ.mem_nhds hz))
      (hw z hz) (hr z hz) i j).contDiffWithinAt).comp graphTrialProductChart.symm.contDiff.contDiffOn (fun _ h ↦ h)

private theorem chart_potential_contDiffOn {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ V : ST → ℝ} {H : ℝ → ℝ} (P : ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω) (hH : ContDiff ℝ ∞ H)
    (hHne : ∀ z ∈ Ω, H z.1 ≠ 0)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) :
    ContDiffOn ℝ ∞ (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
      graphTrialPotential p ψ V H P (F x)) (F ⁻¹' Ω) := by
  have hFull : ContDiffOn ℝ ∞ (graphTrialFullConjugated p ψ V H (fun _ ↦ 1)) Ω := by
    intro z hz
    have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
    have hW := smooth_full_weight hψz (hw z hz) (hr z hz)
    have hm := (contDiffAt_physicalGraphMass_sigma p hψz (hr z hz) (hw z hz)).1
    have hden := (hm.pow 2).mul hW
    have hden' : graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mass_pos (hw z hz) (hr z hz)).ne')
        (full_weight_ne (hψz.differentiableAt (by simp)) (hw z hz) (hr z hz))
    have hpow := ((contDiffAt_const (c := (p : ℝ))).mul
      ((hV.contDiffAt (hΩ.mem_nhds hz)).pow (p - 1))).div
      ((hH.contDiffAt.comp z contDiffAt_fst).pow 2) (pow_ne_zero _ (hHne z hz))
    unfold graphTrialFullConjugated
    simpa only [graphCorrectionDenominator, mul_one, Pi.div_apply,
      Function.comp_apply] using
      ((((contDiffAt_graphWaveOperator hψz hW (hw z hz).ne').div hden hden').add
        hpow).contDiffWithinAt)
  let B := fun i ↦ graphTrialDrift ψ i ∘ F
  have hD {f : CT → ℝ} (hf : ContDiffOn ℝ ∞ f (F ⁻¹' Ω)) :
      ContDiffOn ℝ ∞ (scalarTransport B f) (F ⁻¹' Ω) :=
    scalarTransport_contDiffOn (hΩ.preimage graphTrialProductChart.symm.continuous)
      (chart_drift_contDiffOn hΩ hψ hw hr) hf
  have hDouble (x : CT) :
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) (F x) =
        scalarTransport B (scalarTransport B (fun _ ↦ 1)) x := by
    have he (f : ST → ℝ) : graphTrialTransport ψ f ∘ F = scalarTransport B (f ∘ F) := by
      funext y
      simp only [Function.comp_apply, graphTrialTransport, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hh := congrFun (he (graphTrialTransport ψ (fun _ ↦ 1))) x
    rw [he] at hh
    exact hh
  have hEq : (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
      graphTrialPotential p ψ V H P (F x)) =
      graphTrialFullConjugated p ψ V H (fun _ ↦ 1) ∘ F -
        scalarTransport B (scalarTransport B (fun _ ↦ 1)) := by
    funext x
    simp only [graphTrialPotential, hDouble, Pi.sub_apply, Function.comp_apply]
    abel
  rw [hEq]
  exact (hFull.comp graphTrialProductChart.symm.contDiff.contDiffOn (fun _ h ↦ h)).sub
    (hD (hD contDiff_const.contDiffOn))

/-- On the physical graph domain the complex adjoint acts on each real component
by the real graph adjoint with the same shift. -/
theorem graph_trial_complex_adjoint_eq {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ : ST → ℝ} (V : ST → ℝ) (H P : ℝ → ℝ) (c : ℝ)
    {u : ST → ℂ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) {z : ST} (hz : z ∈ Ω) :
    graphTrialComplexAdjoint p ψ V H P c u z =
      ⟨graphTrialAdjoint p ψ V H P c (Complex.re ∘ u) z,
        graphTrialAdjoint p ψ V H P c (Complex.im ∘ u) z⟩ := by
  let x := graphTrialProductChart z
  have hx : x ∈ F ⁻¹' Ω := by
    simpa only [mem_preimage, x, ContinuousLinearEquiv.symm_apply_apply] using hz
  have hu' : ContDiffOn ℝ ∞ (u ∘ F) (F ⁻¹' Ω) :=
    hu.comp graphTrialProductChart.symm.contDiff.contDiffOn (fun _ h ↦ h)
  have hmap (L : ℂ →L[ℝ] ℝ) :
      L (graphTrialComplexAdjoint p ψ V H P c u z) =
        graphTrialAdjoint p ψ V H P c (L ∘ u) z := by
    have h := map_shifted_operator (hΩ.preimage graphTrialProductChart.symm.continuous) L
      (chart_drift_contDiffOn hΩ hψ hw hr) (chart_matrix_contDiffOn hΩ hψ hw hr)
      (fun y ↦ graphTrialOscillatorPotential p H P (F y) +
        graphTrialPotential p ψ V H P (F y)) c hu' hx
    rw [show (L ∘ (u ∘ F)) = (L ∘ u) ∘ F from rfl,
      ← graph_trial_adjoint_product_chart p ψ V H P c (L ∘ u) x] at h
    simpa only [graphTrialComplexAdjoint, x, ContinuousLinearEquiv.symm_apply_apply] using h
  exact Complex.ext (hmap Complex.reCLM) (hmap Complex.imCLM)

/-- The physical forward differential expression with its slow-density
normalization and exponential time shift, extended componentwise to complex fields. -/
@[expose] noncomputable def graphTrialComplexShiftedSlowConjugated (p : ℕ) (ψ V : ST → ℝ)
    (h δ γ : ℝ) (u : ST → ℂ) (z : ST) : ℂ :=
  ⟨Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
    (fun r ↦ Real.exp (-(γ * r.1)) * (u r).re) z,
   Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
    (fun r ↦ Real.exp (-(γ * r.1)) * (u r).im) z⟩

/-- The complex forward expression agrees on the physical domain with the
scalar operator at the negative of the adjoint shift. -/
theorem graph_trial_complex_shifted_slow_conjugated_eq {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} {ψ : ST → ℝ} (V : ST → ℝ) (P : ℝ → ℝ) {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    {u : ST → ℂ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) {z : ST} (hz : z ∈ Ω) :
    graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u z =
      graphTrialComplexAdjoint p ψ V (acousticScale h δ) P
        (-(graphTrialDensityRate p δ + γ)) u z := by
  rw [graph_trial_complex_adjoint_eq hΩ p V _ P _ hψ hu hw hr hz,
    graphTrialComplexShiftedSlowConjugated]
  exact Complex.ext
    (graph_trial_shifted_slow_conjugated_eq hΩ V P hh γ hψ
      (hu.continuousLinearMap_comp Complex.reCLM) hw hr hz)
    (graph_trial_shifted_slow_conjugated_eq hΩ V P hh γ hψ
      (hu.continuousLinearMap_comp Complex.imCLM) hw hr hz)

private theorem tsupport_comp_re_im {f : ST → ℂ} {L : ℂ →L[ℝ] ℝ} :
    tsupport (L ∘ f) ⊆ tsupport f :=
  closure_mono fun x hx h ↦ hx (by simp only [Function.comp_apply, h, map_zero])

private theorem chart_tsupport_subset {E : Type*} [Zero E] {f : ST → E} :
    tsupport (f ∘ F) ⊆ F ⁻¹' tsupport f :=
  closure_minimal (fun _ hx ↦ subset_tsupport f hx) (isClosed_closure.preimage graphTrialProductChart.symm.continuous)

private theorem integrable_mul_test {U : Set CT} (hU : IsOpen U) {a b : CT → ℝ}
    (ha : ContinuousOn a U) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hbs : tsupport b ⊆ U) : Integrable (fun x ↦ a x * b x) := by
  have hcont : Continuous (fun x ↦ a x * b x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (ha.continuousAt (hU.mem_nhds hx)).mul hb.continuousAt
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hx (hbs hs))
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hz] with y hy
      exact (mul_eq_zero_of_right (a y) hy).symm
  exact hcont.integrable_of_hasCompactSupport
    (hbc.of_isClosed_subset isClosed_closure
      (tsupport_mul_subset_right (f := a) (g := b)))

open scoped ComplexConjugate in
private theorem integral_components_mul_conj {a b d e : CT → ℝ}
    (had : Integrable (fun x ↦ a x * d x)) (hbe : Integrable (fun x ↦ b x * e x))
    (hbd : Integrable (fun x ↦ b x * d x)) (hae : Integrable (fun x ↦ a x * e x)) :
    (∫ x, (⟨a x, b x⟩ : ℂ) * conj (⟨d x, e x⟩ : ℂ)) =
      ⟨(∫ x, a x * d x) + (∫ x, b x * e x),
        (∫ x, b x * d x) - (∫ x, a x * e x)⟩ := by
  let f := fun x ↦ (⟨a x, b x⟩ : ℂ) * conj (⟨d x, e x⟩ : ℂ)
  have hre (x : CT) : (f x).re = a x * d x + b x * e x := by
    simp only [f, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him (x : CT) : (f x).im = b x * d x - a x * e x := by
    simp only [f, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hfi : Integrable f := by
    apply Integrable.re_im_iff.mp
    constructor
    · simpa only [RCLike.re_eq_complex_re, hre, Pi.add_def] using had.add hbe
    · simpa only [RCLike.im_eq_complex_im, him, Pi.sub_def] using hbd.sub hae
  change (∫ x, f x) = _
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hfi]
    simp only [RCLike.re_eq_complex_re, hre, integral_add had hbe]
  · rw [← RCLike.im_eq_complex_im, ← integral_im hfi]
    simp only [RCLike.im_eq_complex_im, him, integral_sub hbd hae]

open scoped ComplexConjugate in
/-- Opposite scalar shifts give the complex formal adjoint on the physical graph
domain, for compactly supported smooth fields and the Lebesgue chart pairing. -/
theorem integral_graph_trial_complex_adjoint_pair {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ V : ST → ℝ} {H : ℝ → ℝ} (P : ℝ → ℝ) (c : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω) (hH : ContDiff ℝ ∞ H)
    (hHne : ∀ z ∈ Ω, H z.1 ≠ 0)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    {u v : ST → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hus : tsupport u ⊆ Ω) (hvs : tsupport v ⊆ Ω) :
    (∫ x : CT, graphTrialComplexAdjoint p ψ V H P (-c) u (F x) * conj (v (F x))) =
      ∫ x : CT, u (F x) * conj (graphTrialComplexAdjoint p ψ V H P c v (F x)) := by
  let U := F ⁻¹' Ω
  let A := fun d f x ↦ graphTrialAdjoint p ψ V H P d f (F x)
  have hU : IsOpen U := hΩ.preimage graphTrialProductChart.symm.continuous
  have hA (d : ℝ) {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) : ContinuousOn (A d f) U := by
    have h := scalarShiftedOperator_contDiffOn hU (chart_drift_contDiffOn hΩ hψ hw hr)
      (chart_matrix_contDiffOn hΩ hψ hw hr) (chart_potential_contDiffOn hΩ p P hψ hV hH hHne hw hr)
      d (hf.comp graphTrialProductChart.symm.contDiff).contDiffOn
    have he := funext (graph_trial_adjoint_product_chart p ψ V H P d f)
    change ContinuousOn (fun x ↦ graphTrialAdjoint p ψ V H P d f (F x)) U
    rw [he]
    exact h.continuousOn
  have htest (L : ℂ →L[ℝ] ℝ) {f : ST → ℂ}
      (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
      ContDiff ℝ ∞ (L ∘ f) ∧ HasCompactSupport (L ∘ f) ∧ tsupport (L ∘ f) ⊆ Ω :=
    ⟨L.contDiff.comp hf, hc.comp_left L.map_zero, tsupport_comp_re_im.trans hs⟩
  have hpair (L M : ℂ →L[ℝ] ℝ) :
      (∫ x, A (-c) (L ∘ u) x * M (v (F x))) =
        ∫ x, L (u (F x)) * A c (M ∘ v) x := by
    obtain ⟨hu', huc', hus'⟩ := htest L hu huc hus
    obtain ⟨hv', hvc', hvs'⟩ := htest M hv hvc hvs
    exact integral_graph_trial_adjoint_pair hΩ p P c hψ hV hH hHne hw hr
      hu' hv' huc' hvc' hus' hvs'
  have hI (d : ℝ) {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
      {g : ST → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (hgs : tsupport g ⊆ Ω) (L : ℂ →L[ℝ] ℝ) :
      Integrable (fun x ↦ A d f x * L (g (F x))) := by
    obtain ⟨hg', hgc', hgs'⟩ := htest L hg hgc hgs
    exact integrable_mul_test hU (hA d hf) (hg'.continuous.comp graphTrialProductChart.symm.continuous)
      (hgc'.comp_homeomorph graphTrialProductChart.symm.toHomeomorph) (chart_tsupport_subset.trans (preimage_mono hgs'))
  have hIl (L M : ℂ →L[ℝ] ℝ) :
      Integrable (fun x ↦ A (-c) (L ∘ u) x * M (v (F x))) :=
    hI (-c) (L.contDiff.comp hu) hv hvc hvs M
  have hIr (L M : ℂ →L[ℝ] ℝ) :
      Integrable (fun x ↦ L (u (F x)) * A c (M ∘ v) x) := by
    simpa only [mul_comm] using hI c (M.contDiff.comp hv) hu huc hus L
  let R := Complex.reCLM
  let I := Complex.imCLM
  have hl : (∫ x : CT, graphTrialComplexAdjoint p ψ V H P (-c) u (F x) * conj (v (F x))) =
      ∫ x, (⟨A (-c) (R ∘ u) x, A (-c) (I ∘ u) x⟩ : ℂ) *
        conj (⟨R (v (F x)), I (v (F x))⟩ : ℂ) := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = (⟨A (-c) (R ∘ u) x, A (-c) (I ∘ u) x⟩ : ℂ) * conj (v (F x))
    by_cases hx : F x ∈ Ω
    · rw [graph_trial_complex_adjoint_eq hΩ p V H P (-c) hψ hu.contDiffOn hw hr hx]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hvs hs)), map_zero, mul_zero, mul_zero]
  have hk : (∫ x : CT, u (F x) * conj (graphTrialComplexAdjoint p ψ V H P c v (F x))) =
      ∫ x, (⟨R (u (F x)), I (u (F x))⟩ : ℂ) *
        conj (⟨A c (R ∘ v) x, A c (I ∘ v) x⟩ : ℂ) := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = u (F x) * conj (⟨A c (R ∘ v) x, A c (I ∘ v) x⟩ : ℂ)
    by_cases hx : F x ∈ Ω
    · rw [graph_trial_complex_adjoint_eq hΩ p V H P c hψ hv.contDiffOn hw hr hx]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hus hs)), zero_mul, zero_mul]
  rw [hl, hk, integral_components_mul_conj (hIl R R) (hIl I I) (hIl I R) (hIl R I),
    integral_components_mul_conj (hIr R R) (hIr I I) (hIr I R) (hIr R I),
    hpair R R, hpair I I, hpair I R, hpair R I]

open scoped ComplexConjugate in
/-- The exact shifted pairing of the physical forward trial linearization
with the complex scalar adjoint. The pairing is linear in the forward field. -/
theorem integral_graph_trial_complex_shifted_slow_conjugated_eq_adjoint
    {Ω : Set ST} (hΩ : IsOpen Ω) {p : ℕ} {ψ V : ST → ℝ} (P : ℝ → ℝ)
    {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    {u v : ST → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hus : tsupport u ⊆ Ω) (hvs : tsupport v ⊆ Ω) :
    (∫ x : CT, graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (F x) * conj (v (F x))) =
      ∫ x : CT, u (F x) * conj (graphTrialComplexAdjoint p ψ V (acousticScale h δ) P
        (graphTrialDensityRate p δ + γ) v (F x)) := by
  have hH : ContDiff ℝ ∞ (acousticScale h δ) :=
    (contDiff_const (c := h)).mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  rw [← integral_graph_trial_complex_adjoint_pair hΩ p P (graphTrialDensityRate p δ + γ)
    hψ hV hH (fun z _ ↦ mul_ne_zero hh.ne' (Real.exp_ne_zero _)) hw hr hu hv huc hvc hus hvs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : F x ∈ Ω
  · rw [graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hu.contDiffOn hw hr hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hvs hs)), map_zero, mul_zero, mul_zero]

end NLW

end
