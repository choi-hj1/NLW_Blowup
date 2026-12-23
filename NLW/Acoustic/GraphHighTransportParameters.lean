module

public import NLW.Acoustic.GraphNarrowTransport
public import NLW.Scalar.HighGraphTransportLimit

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parameters of the physical high-frequency transport chart -/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- The strip-width normalization of the high-frequency band. -/
@[expose] def graphHighLevel (α H : ℝ) : ℝ :=
  Real.log H⁻¹ / α

/-- The physical normalization grows with derivative `δ / α`, while the
signed convolution radius has derivative `-δ * √H / 2`. -/
theorem graph_high_scale_derivatives {h δ α a : ℝ} (hh : 0 < h) :
    HasDerivAt (fun t ↦ graphHighLevel α (acousticScale h δ t)) (δ / α) a ∧
    HasDerivAt (fun t ↦ Real.sqrt (acousticScale h δ t))
      (-δ * Real.sqrt (acousticScale h δ a) / 2) a := by
  have hH : 0 < acousticScale h δ a := mul_pos hh (Real.exp_pos _)
  have hd : HasDerivAt (acousticScale h δ) (-δ * acousticScale h δ a) a := by
    convert (((Real.hasDerivAt_exp (-δ * a)).comp a
      ((hasDerivAt_id a).const_mul (-δ))).const_mul h) using 1
    · rfl
    · unfold acousticScale
      ring
  constructor
  · have he : (fun t ↦ graphHighLevel α (acousticScale h δ t)) =
        fun t ↦ (-Real.log (acousticScale h δ t)) / α := by
      funext t
      rw [graphHighLevel, Real.log_inv]
    rw [he]
    convert ((hd.log hH.ne').neg.div_const α) using 1
    rw [mul_div_cancel_right₀ _ hH.ne', neg_neg]
  · apply (hd.sqrt hH.ne').congr_deriv
    have hs := Real.sq_sqrt hH.le
    have hp := (Real.sqrt_pos.2 hH).ne'
    field_simp
    nlinarith only [congrArg (δ * ·) hs]

/-- The logarithmic level tends to infinity as the positive scale tends to zero. -/
theorem tendsto_graphHighLevel {α : ℝ} (hα : 0 < α) :
    Tendsto (graphHighLevel α) (𝓝[>] (0 : ℝ)) atTop := by
  exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hα

/-- The two physical rescaling errors tend to zero at the small-scale face. -/
theorem tendsto_graph_high_scale_errors {α δ : ℝ} (hα : 0 < α) :
    Tendsto (fun H ↦ H / graphHighLevel α H) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun H ↦ (δ / α) / graphHighLevel α H) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun H ↦ (graphHighLevel α H)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_graphHighLevel hα).inv_tendsto_atTop
  have hid : Tendsto (fun H : ℝ ↦ H) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact ⟨by simpa only [div_eq_mul_inv, mul_zero] using hid.mul h,
    by simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h⟩

section Radius

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The trial convolution in signed radius coordinates, with the same kernel
on both sides of the zero-scale face. -/
@[expose] def graphHighRadiusPhase (base : G → ℝ) (corr : ℕ → G → ℝ)
    (q : ℝ × G) : ℝ :=
  ∑ i ∈ insert 0 (Finset.Icc 2 199), (q.1 ^ 2) ^ i *
    trialSmooth volume (trialKernel volume) q.1 (trialGraphCoefficient base corr i) q.2

/-- On the physical scale the extension evaluates to the original smoothed graph. -/
theorem graph_high_radius_phase_eq_smoothed (base : G → ℝ) (corr : ℕ → G → ℝ)
    {H : ℝ} (hH : 0 < H) (x : G) :
    graphHighRadiusPhase base corr (Real.sqrt H, x) = trialSmoothedGraph base corr H x := by
  simp only [graphHighRadiusPhase, Real.sq_sqrt hH.le, trialSmoothedGraph, trialSmoothedSum,
    id_eq, trialRegularize, trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH)]

/-- At zero radius the parameterized phase is exactly the unsmoothed base. -/
theorem graph_high_radius_phase_zero (base : G → ℝ) (corr : ℕ → G → ℝ) (x : G) :
    graphHighRadiusPhase base corr (0, x) = base x := by
  rw [graphHighRadiusPhase, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 2 199)]
  have hrest : (∑ i ∈ Finset.Icc 2 199, ((0 : ℝ) ^ 2) ^ i *
      trialSmooth volume (trialKernel volume) 0 (trialGraphCoefficient base corr i) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hi).1)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_pow hn, zero_mul]
  rw [hrest]
  simp only [pow_zero, one_mul, add_zero, trialGraphCoefficient, ite_true, trialSmooth,
    zero_smul, sub_zero, smul_eq_mul]
  simp_rw [mul_comm _ (base x), integral_const_mul, (trialKernel_spec volume).2.2.2.1, mul_one]

private theorem contDiff_graph_high_radius_convolution {k : ℕ} {f : G → ℝ}
    (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun q : ℝ × G ↦ trialSmooth volume (trialKernel volume) q.1 f q.2) := by
  have hs := trialKernel_spec (volume : Measure G)
  let K := tsupport (trialKernel (volume : Measure G))
  let F (q : ℝ × G) (v : G) := trialKernel volume v • f (q.2 - q.1 • v)
  have hF : ContDiff ℝ (k : ℕ∞) (Function.uncurry F) :=
    (hs.1.of_le (by simp : (k : ℕ∞ω) ≤ ∞) |>.comp contDiff_snd).smul
      (hf.comp (contDiff_fst.snd.sub (contDiff_fst.fst.smul contDiff_snd)))
  have hi := ContDiff.parametric_integral (μ := volume) (s₀ := K) hs.2.1 (Subset.rfl)
    hs.2.1.measure_lt_top.ne hF
  convert hi using 1
  funext q
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
    rw [image_eq_zero_of_notMem_tsupport hv, zero_smul]).symm

/-- Finite regularity of the trial coefficient family gives joint regularity
in signed radius and the coefficient arguments, including at radius zero. -/
theorem contDiff_graphHighRadiusPhase {base : G → ℝ} {corr : ℕ → G → ℝ} {k : ℕ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ k (trialGraphCoefficient base corr i)) :
    ContDiff ℝ k (graphHighRadiusPhase base corr) := by
  apply ContDiff.sum
  intro i hi
  exact ((contDiff_fst.pow 2).pow i).mul (contDiff_graph_high_radius_convolution (hf i hi))

/-- The signed-radius phase agrees with the evaluated trial along the slow
orbit. At zero its coefficient argument is the same slow lift of the base phase. -/
theorem graph_high_radius_phase_evaluated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) (L : E × (ℝ × Space) →L[ℝ] G)
    (base : G → ℝ) (corr : ℕ → G → ℝ) {h δ : ℝ} (hh : 0 < h) (q : ℝ × Space) :
    graphHighRadiusPhase base corr (Real.sqrt (acousticScale h δ q.1), L (q.1 • rate, q)) =
        graphTrialIndependentSmoothedGraph L base corr
          ((q.1 • rate, acousticScale h δ q.1), q) ∧
    graphHighRadiusPhase base corr (0, L (q.1 • rate, q)) = base (L (q.1 • rate, q)) :=
  ⟨graph_high_radius_phase_eq_smoothed base corr (mul_pos hh (Real.exp_pos _)) _,
    graph_high_radius_phase_zero base corr _⟩

/-- The smoothed trial differs from the base by a quadratic scale gain.
This estimate retains all mixed logarithmic-scale and argument jets
through the specified trial budget. -/
theorem graph_high_radius_phase_perturbation {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ l ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ l ≤ 300, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ l (corr i) x‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ j m : ℕ, j ≤ 300 → m ≤ 300 → ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun y ↦ (trialLogDerivative^[j]
        (fun t ↦ graphHighRadiusPhase base corr (Real.sqrt t, y) -
          graphHighRadiusPhase base corr (0, y))) H) x‖ ≤ C * H ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_trialSmoothedGraph_perturbation_bound_300 base corr hb hbB hc hcB
  refine ⟨C, hC, fun j m hj hm H hH x ↦ ?_⟩
  have he (y : G) :
      (trialLogDerivative^[j] (fun t ↦ graphHighRadiusPhase base corr (Real.sqrt t, y) -
        graphHighRadiusPhase base corr (0, y))) H =
      (trialLogDerivative^[j] (fun t ↦ trialSmoothedGraph base corr t y - base y)) H := by
    have heq : Set.EqOn (fun t ↦ graphHighRadiusPhase base corr (Real.sqrt t, y) -
        graphHighRadiusPhase base corr (0, y))
        (fun t ↦ trialSmoothedGraph base corr t y - base y) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [graph_high_radius_phase_eq_smoothed base corr ht, graph_high_radius_phase_zero]
    have hall : ∀ n, Set.EqOn (trialLogDerivative^[n]
        (fun t ↦ graphHighRadiusPhase base corr (Real.sqrt t, y) -
          graphHighRadiusPhase base corr (0, y)))
        (trialLogDerivative^[n] (fun t ↦ trialSmoothedGraph base corr t y - base y)) (Ioi 0) := by
      intro n
      induction n with
      | zero => exact heq
      | succ n ih =>
        intro t ht
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change t * deriv _ t = t * deriv _ t
        congr 1
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih hs
    exact hall j hH.1
  simp_rw [he]
  exact h j m hj hm H hH x

end Radius


section Coefficients

local notation "ST" => ℝ × Space

/-- The Cartesian wave direction after removing the common time and graph
slope factors. Its dependence on the phase is entirely through the first jet. -/
@[expose] def graphHighJetVector (d : ST →L[ℝ] ℝ) (y : Space) (v : ST) : ST :=
  let u := v.2 + v.1 • y
  (v.1 - d (0, u), (1 + d (1, 0)) • u)

/-- The Cartesian principal block in the normalized graph directions. -/
@[expose] def graphHighJetPrincipal (d : ST →L[ℝ] ℝ) (y : Space) (i j : Fin 4) : ℝ :=
  graphCoordinateComponent i (graphHighJetVector d y (1, 0)) *
    graphCoordinateComponent j (graphHighJetVector d y (1, 0)) -
    ∑ k : Fin 3,
      graphCoordinateComponent i (graphHighJetVector d y (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) *
      graphCoordinateComponent j (graphHighJetVector d y (0, EuclideanSpace.basisFun (Fin 3) ℝ k))

/-- Each entry of the normalized principal block is jointly smooth in
the phase jet and the spatial point. -/
theorem contDiff_graphHighJetPrincipal (n : ℕ∞ω) (i j : Fin 4) :
    ContDiff ℝ n (fun q : (ST →L[ℝ] ℝ) × Space ↦ graphHighJetPrincipal q.1 q.2 i j) := by
  have h (v : ST) :
      ContDiff ℝ n (fun q : (ST →L[ℝ] ℝ) × Space ↦ graphHighJetVector q.1 q.2 v) := by
    have hu : ContDiff ℝ n (fun q : (ST →L[ℝ] ℝ) × Space ↦ v.2 + v.1 • q.2) :=
      contDiff_const.add (contDiff_snd.const_smul v.1)
    exact (contDiff_const.sub (contDiff_fst.clm_apply (contDiff_const.prodMk hu))).prodMk
      ((contDiff_const.add (contDiff_fst.clm_apply contDiff_const)).smul hu)
  have hentry (v : ST) :
      ContDiff ℝ n (fun q : (ST →L[ℝ] ℝ) × Space ↦
        graphCoordinateComponent i (graphHighJetVector q.1 q.2 v) *
          graphCoordinateComponent j (graphHighJetVector q.1 q.2 v)) :=
    ((graphCoordinateComponent i).contDiff.comp (h v)).mul
      ((graphCoordinateComponent j).contDiff.comp (h v))
  exact (hentry (1, 0)).sub (ContDiff.sum fun k _ ↦
    hentry (0, EuclideanSpace.basisFun (Fin 3) ℝ k))

/-- Removing the common factor from the graph directions multiplies
each principal entry by the square of that factor. -/
theorem graph_high_jet_principal_eq {ψ : ST → ℝ} {z : ST}
    (hw : phaseGraphSlope 1 ψ z ≠ 0) (i j : Fin 4) :
    graphPrincipalCoefficient ψ i j z =
      (Real.exp (-(z.1 + ψ z)) * phaseGraphSlope 1 ψ z)⁻¹ ^ 2 *
        graphHighJetPrincipal (fderiv ℝ ψ z) z.2 i j := by
  let T := Real.exp (-(z.1 + ψ z))
  let w := phaseGraphSlope 1 ψ z
  have h (v : ST) : graphPhysicalVector ψ v z =
      (T * w)⁻¹ • graphHighJetVector (fderiv ℝ ψ z) z.2 v := by
    apply Prod.ext
    · simp only [graphPhysicalVector, graphHighJetVector, Prod.smul_fst, smul_eq_mul]
      exact div_eq_inv_mul _ _
    · simp only [graphPhysicalVector, graphHighJetVector, Prod.smul_snd, smul_smul]
      congr 1
      change T⁻¹ = (T * w)⁻¹ * (1 + fderiv ℝ ψ z (1, 0))
      have hw' : 1 + fderiv ℝ ψ z (1, 0) = w := by simp only [w, phaseGraphSlope, one_mul]
      rw [hw', mul_inv_rev, mul_comm w⁻¹, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  simp only [graphPrincipalCoefficient, graphHighJetPrincipal, h, map_smul, smul_eq_mul]
  have hmul (x y : ℝ) : ((T * w)⁻¹ * x) * ((T * w)⁻¹ * y) =
      (T * w)⁻¹ ^ 2 * (x * y) := by ring
  simp only [hmul, ← Finset.mul_sum, ← mul_sub]
  rfl

/-- The normalized time-time entry is the physical graph radicand. -/
theorem graph_high_jet_time_time_eq_radicand {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0)
    (hr : 0 ≤ physicalGraphRadicand ψ z) :
    graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0 = physicalGraphRadicand ψ z := by
  let T := Real.exp (-(z.1 + ψ z))
  let w := phaseGraphSlope 1 ψ z
  have hT : T ≠ 0 := Real.exp_ne_zero _
  have h := graph_high_jet_principal_eq hw 0 0
  rw [graph_principal_coefficient_time_time_eq_mass_sq hψ hr] at h
  change physicalGraphMass ψ z ^ 2 =
    (T * w)⁻¹ ^ 2 * graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0 at h
  have hm : physicalGraphMass ψ z ^ 2 = (T * w)⁻¹ ^ 2 * physicalGraphRadicand ψ z := by
    simp only [physicalGraphMass, T, w, Real.exp_neg, mul_inv_rev, inv_inv, mul_pow,
      Real.sq_sqrt hr, div_eq_mul_inv]
    ring
  rw [hm] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hT hw))) h).symm

/-- The physical drift and spatial matrix are quotients of the normalized
principal entries. This identity uses the actual trial mass in both blocks. -/
theorem graph_high_jet_coefficients_eq {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0)
    (hr : 0 < physicalGraphRadicand ψ z) (i j : Fin 3) :
    let P := graphHighJetPrincipal (fderiv ℝ ψ z) z.2
    graphTrialDrift ψ i z = P i.succ 0 / P 0 0 ∧
    graphTrialSpatialMatrix ψ i j z =
      P i.succ 0 / P 0 0 * (P j.succ 0 / P 0 0) - P i.succ j.succ / P 0 0 := by
  intro P
  have hscale : (Real.exp (-(z.1 + ψ z)) * phaseGraphSlope 1 ψ z)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hw))
  have hentry (l k : Fin 4) :
      graphPrincipalCoefficient ψ l k z / physicalGraphMass ψ z ^ 2 = P l k / P 0 0 := by
    rw [← graph_principal_coefficient_time_time_eq_mass_sq hψ hr.le,
      graph_high_jet_principal_eq hw l k, graph_high_jet_principal_eq hw 0 0,
      mul_div_mul_left _ _ hscale]
  exact ⟨hentry _ _, by
    simp only [graphTrialSpatialMatrix, graphTrialDrift, graphScalarSpatial, hentry, sub_eq_add_neg]⟩

/-- The principal reciprocal is smoothly cut off below the positive margin. -/
@[expose] def graphHighPrincipalInv (margin x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / margin - 1) / x

/-- Above the positive margin the cutoff gives the ordinary reciprocal. -/
theorem graph_high_principal_inv_eq {margin x : ℝ} (hm : 0 < margin) (hx : margin ≤ x) :
    graphHighPrincipalInv margin x = x⁻¹ := by
  have h : 1 ≤ 2 * x / margin - 1 := by
    have h' : (2 : ℝ) ≤ 2 * x / margin := (le_div_iff₀ hm).2 (by gcongr)
    linarith only [h']
  rw [graphHighPrincipalInv, Real.smoothTransition.one_of_one_le h, one_div]

/-- Cutting off the reciprocal at the positive margin gives global smoothness. -/
theorem contDiff_graphHighPrincipalInv {margin : ℝ} (hm : 0 < margin)
    {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContDiff ℝ n (graphHighPrincipalInv margin) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < margin / 2 by positivity)] with u hu
    change u < margin / 2 at hu
    have hu' : 2 * u / margin - 1 ≤ 0 := by
      have h : 2 * u / margin ≤ 1 := (div_le_iff₀ hm).2 (by linarith only [hu])
      linarith only [h]
    simp only [graphHighPrincipalInv, Real.smoothTransition.zero_of_nonpos hu', zero_div]
  · have harg : ContDiff ℝ n (fun x : ℝ ↦ 2 * x / margin - 1) :=
      ((contDiff_const.mul contDiff_id).div_const margin).sub contDiff_const
    have hnum : ContDiff ℝ n (fun x : ℝ ↦ Real.smoothTransition (2 * x / margin - 1)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)) |>.of_le hn).comp harg
    exact hnum.contDiffAt.div contDiffAt_id hx

private def graphHighMatrixCLM : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Space →L[ℝ] Space) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearEquiv.toLinearMap

/-- The drift in graph jet variables with the spatial cutoff used by the
globally extended physical drift. -/
@[expose] def graphHighJetDrift (margin : ℝ) (χ : Space → ℝ)
    (d : ST →L[ℝ] ℝ) (y : Space) : Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm fun i ↦
    χ y * (graphHighJetPrincipal d y i.succ 0 * graphHighPrincipalInv margin
      (graphHighJetPrincipal d y 0 0))

/-- The spatial metric in graph jet variables with identity exterior value. -/
@[expose] def graphHighJetMetric (margin : ℝ) (χ : Space → ℝ)
    (d : ST →L[ℝ] ℝ) (y : Space) : Space →L[ℝ] Space :=
  let P := graphHighJetPrincipal d y
  let D := graphHighPrincipalInv margin (P 0 0)
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) <| Matrix.of fun i j ↦
    let I : ℝ := if i = j then 1 else 0
    I + χ y * ((P i.succ 0 * D) * (P j.succ 0 * D) - P i.succ j.succ * D - I)

/-- A jointly regular phase jet gives jointly regular extended drift and
metric, with the same order of regularity. -/
theorem contDiff_graph_high_jet_coefficients {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    {d : X → ST →L[ℝ] ℝ} {y : X → Space} {χ : Space → ℝ} {margin : ℝ}
    (hm : 0 < margin) (hn : n ≤ ∞) (hd : ContDiff ℝ n d) (hy : ContDiff ℝ n y) (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (fun q ↦ graphHighJetDrift margin χ (d q) (y q)) ∧
    ContDiff ℝ n (fun q ↦ graphHighJetMetric margin χ (d q) (y q)) := by
  have hP (i j : Fin 4) := (contDiff_graphHighJetPrincipal n i j).comp (hd.prodMk hy)
  have hD := (contDiff_graphHighPrincipalInv hm hn).comp (hP 0 0)
  have hU (i : Fin 3) := (hP i.succ 0).mul hD
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ (hχ.comp hy).mul (hU i)), ?_⟩
  apply graphHighMatrixCLM.contDiff.comp
  exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_const.add
    ((hχ.comp hy).mul ((((hU i).mul (hU j)).sub ((hP i.succ j.succ).mul hD)).sub contDiff_const))

/-- On the late tail the jet coefficients agree with the global physical
coefficients when the principal denominator lies above the cutoff margin. -/
theorem graph_high_jet_coefficients_eq_global
    {t₀ η r R margin : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {z : ST} (ha : t₀ + 2 * η ≤ z.1)
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0)
    (hD : 0 < physicalGraphRadicand ψ z) (hm : 0 < margin)
    (hmD : margin ≤ graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0) :
    graphHighJetDrift margin (graphSourceCutoff hr hrR) (fderiv ℝ ψ z) z.2 =
      graphGlobalDrift t₀ η hr hrR ψ z ∧
    graphHighJetMetric margin (graphSourceCutoff hr hrR) (fderiv ℝ ψ z) z.2 =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
        (Matrix.of fun i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j z) := by
  have hz : t₀ < z.1 := (lt_add_of_pos_right _ (mul_pos (by positivity) hη)).trans_le ha
  have h (i j : Fin 3) := graph_high_jet_coefficients_eq hψ hw hD i j
  constructor
  · ext i
    change graphHighJetDrift margin (graphSourceCutoff hr hrR) (fderiv ℝ ψ z) z.2 i =
      graphGlobalDrift t₀ η hr hrR ψ z i
    rw [graph_global_drift_apply, graph_coefficient_time_extend_eq hη _ ha]
    change graphSourceCutoff hr hrR z.2 * (_ * _) = _
    simp only [graphAdjointExtendedDrift, graphAdjointExtend, graphSourceExtend, ite_eq_left hz,
      zero_add, sub_zero, graph_high_principal_inv_eq hm hmD, ← div_eq_mul_inv]
    rw [(h i i).1]
  · unfold graphHighJetMetric
    refine congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) ?_
    ext i j
    simp only [Matrix.of_apply, graph_high_principal_inv_eq hm hmD, ← div_eq_mul_inv,
      graphGlobalMatrix, graph_coefficient_time_extend_eq hη _ ha, graphAdjointExtendedMatrix,
      graphAdjointExtend, graphSourceExtend, ite_eq_left hz]
    rw [(h i j).2]

local notation "PhaseChart" => ℝ × (TorusPhase × Space)

/-- Tangent lift of slow time and space into the radius and embedded torus
coordinates. Its radius component is the physical radius velocity. -/
@[expose] def graphHighPhaseTangent (δ : ℝ) (Ω : ℝ × ℝ) (q : PhaseChart) :
    ST →L[ℝ] PhaseChart :=
  (ContinuousLinearMap.fst ℝ ℝ Space).smulRight
      (-δ * q.1 / 2, torusAngularVelocity Ω q.2.1, 0) +
    ((ContinuousLinearMap.inr ℝ ℝ (TorusPhase × Space)).comp
      (ContinuousLinearMap.inr ℝ TorusPhase Space)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space)

/-- The physical spacetime first jet obtained from a phase in signed-radius
and torus coordinates. -/
@[expose] def graphHighPhaseJet (F : PhaseChart → ℝ) (δ : ℝ) (Ω : ℝ × ℝ)
    (q : PhaseChart) : ST →L[ℝ] ℝ :=
  (fderiv ℝ F q).comp (graphHighPhaseTangent δ Ω q)

/-- Joint regularity of the phase yields joint regularity of its lifted
spacetime first jet. -/
theorem contDiff_graphHighPhaseJet {F : PhaseChart → ℝ} {n : ℕ∞ω}
    (hF : ContDiff ℝ (n + 1) F) (δ : ℝ) (Ω : ℝ × ℝ) :
    ContDiff ℝ n (graphHighPhaseJet F δ Ω) := by
  have hω : ContDiff ℝ n (torusAngularVelocity Ω) := by
    unfold torusAngularVelocity
    exact ((contDiff_const.mul contDiff_fst.snd).prodMk
      (contDiff_const.mul contDiff_fst.fst)).prodMk
      ((contDiff_const.mul contDiff_snd.snd).prodMk (contDiff_const.mul contDiff_snd.fst))
  have hrad : ContDiff ℝ n (fun q : PhaseChart ↦ -δ * q.1 / 2) :=
    (contDiff_const.mul contDiff_fst).div_const _
  exact (hF.fderiv_right le_rfl).clm_comp
    ((contDiff_const.smulRight (hrad.prodMk ((hω.comp contDiff_snd.fst).prodMk
      contDiff_const))).add contDiff_const)

/-- Along a lifted physical orbit the phase jet is its actual spacetime
derivative. This also applies at radius zero with constant radius. -/
theorem hasFDerivAt_graph_high_phase_orbit {F : PhaseChart → ℝ}
    {ρ : ℝ → ℝ} {θ : ℝ → TorusPhase} {δ : ℝ} {Ω : ℝ × ℝ} {z : ST}
    (hρ : HasDerivAt ρ (-δ * ρ z.1 / 2) z.1)
    (hθ : HasDerivAt θ (torusAngularVelocity Ω (θ z.1)) z.1)
    (hF : DifferentiableAt ℝ F (ρ z.1, θ z.1, z.2)) :
    HasFDerivAt (fun u : ST ↦ F (ρ u.1, θ u.1, u.2))
      (graphHighPhaseJet F δ Ω (ρ z.1, θ z.1, z.2)) z := by
  let fst := ContinuousLinearMap.fst ℝ ℝ Space
  have h := hF.hasFDerivAt.comp z
    ((hρ.hasFDerivAt.comp z fst.hasFDerivAt).prodMk
      ((hθ.hasFDerivAt.comp z fst.hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt))
  have ht : graphHighPhaseTangent δ Ω (ρ z.1, θ z.1, z.2) =
      ((ContinuousLinearMap.toSpanSingleton ℝ (-δ * ρ z.1 / 2)).comp fst).prod
        (((ContinuousLinearMap.toSpanSingleton ℝ (torusAngularVelocity Ω (θ z.1))).comp fst).prod
          (ContinuousLinearMap.snd ℝ ℝ Space)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [graphHighPhaseTangent, fst]
  rw [graphHighPhaseJet, ht]
  exact h

end Coefficients

section Chart

local notation "ChartParam" => (ℝ × ℝ × ℝ) × ℝ × ℝ
local notation "Ray" => TorusRayPhase Space

/-- The physical chart parameters retain the reciprocal relative radius,
the inverse square of the original covector radius, the radius velocity,
and the logarithmic derivative of the level. -/
@[expose] def graphHighActualParameters (α δ H R : ℝ) : ChartParam :=
  ((Real.sqrt H, (H / graphHighLevel α H * R)⁻¹, R⁻¹ ^ 2),
    -δ * Real.sqrt H / 2, (δ / α) / graphHighLevel α H)

/-- The base phase keeps the same relative radius in the homogeneous chart. -/
@[expose] def graphHighBaseParameters (α H R : ℝ) : ChartParam :=
  ((0, (H / graphHighLevel α H * R)⁻¹, 0), 0, 0)

/-- Undoing the fixed covector dilation restores the physical reciprocal
scale and the unit inhomogeneous term under the dispersion square root. -/
theorem graph_high_actual_parameters_dilation {α δ H R : ℝ} (hR : 0 < R) :
    R * (graphHighActualParameters α δ H R).1.2.1 = graphHighLevel α H / H ∧
    R ^ 2 * (graphHighActualParameters α δ H R).1.2.2 = 1 := by
  change R * (H / graphHighLevel α H * R)⁻¹ = graphHighLevel α H / H ∧ R ^ 2 * R⁻¹ ^ 2 = 1
  constructor
  · rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, inv_div]
  · rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]

/-- On a positive high band, the physical parameters have explicit error
bounds of order `H^(1/2)`, `(H/N)^2`, and `|N'/N|`. -/
theorem graph_high_parameter_dist_le {α δ H R η M K : ℝ}
    (hH : 0 < H) (hN : 0 < graphHighLevel α H) (hR : 0 < R)
    (hη : 0 < η) (hK : K ≤ M) (hband : η ≤ H / graphHighLevel α H * R * K) :
    dist (graphHighActualParameters α δ H R) (graphHighBaseParameters α H R) ≤
      max (max (Real.sqrt H) ((H / graphHighLevel α H) ^ 2 * (M / η) ^ 2))
        (max (|δ| * Real.sqrt H / 2) (|(δ / α) / graphHighLevel α H|)) := by
  have he := (high_graph_inverse_scale_bounds hR (div_pos hH hN) hη hK hband).2
  simp only [graphHighActualParameters, graphHighBaseParameters, Prod.dist_eq, dist_self,
    dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg H),
    abs_of_nonneg (sq_nonneg R⁻¹), max_eq_right (sq_nonneg R⁻¹), abs_div, abs_mul, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by positivity)]
  exact max_le_max (max_le_max le_rfl he) le_rfl

/-- The errors of the physical parameter tuple tend to zero uniformly
on a positive relative band with bounded homogeneous length on the
normalized covectors. The frequency radius can vary without an upper bound. -/
theorem graph_high_parameters_eventually_close
    {α δ η M : ℝ} (hα : 0 < α) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ R K : ℝ, 0 < R → K ≤ M →
      η ≤ H / graphHighLevel α H * R * K →
      dist (graphHighActualParameters α δ H R) (graphHighBaseParameters α H R) < ε := by
  have hH : ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H := self_mem_nhdsWithin
  have hN : ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < graphHighLevel α H :=
    (tendsto_graphHighLevel hα).eventually_gt_atTop 0
  obtain ⟨hσ, hrate⟩ := tendsto_graph_high_scale_errors (δ := δ) hα
  have hr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he : Tendsto (fun H ↦ (H / graphHighLevel α H) ^ 2 * (M / η) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (hσ.pow 2).mul_const ((M / η) ^ 2)
  have hd : Tendsto (fun H ↦ |δ| * Real.sqrt H / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hr.const_mul |δ|).div_const 2
  have hv : Tendsto (fun H ↦ |(δ / α) / graphHighLevel α H|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by simpa only [abs_zero] using hrate.abs
  filter_upwards [hH, hN, hr (Iio_mem_nhds hε), he (Iio_mem_nhds hε), hd (Iio_mem_nhds hε),
    hv (Iio_mem_nhds hε)] with H hHp hNp hrp hep hdp hvp
  intro R K hRp hK hb
  exact (graph_high_parameter_dist_le hHp hNp hRp hη hK hb).trans_lt
    (max_lt (max_lt hrp hep) (max_lt hdp hvp))

/-- The physical high-band test jets converge on a compact family of
nonzero normalized covectors in a positive metric. Compactness of the
five parameter coordinates follows from the band and the scale estimates. -/
theorem graph_high_order_zero_transport_of_radius_family
    {b : ℝ × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : ℝ × (TorusPhase × Space) → Space} {Q : ResolvedRayPhase Space → ℝ}
    {Ω : ℝ × ℝ} {δ α η r : ℝ} (j : ℕ)
    (hb : ContDiff ℝ ((j : ℕ∞ω) + 1) b) (hB : ContDiff ℝ ((j : ℕ∞ω) + 1) B)
    (hQ : ContDiff ℝ ((j : ℕ∞ω) + 1) Q)
    (hα : 0 < α) (hη : 0 < η) (hr : 0 < r)
    {S : Set Ray} (hS : IsCompact S)
    (hξ : ∀ z ∈ S, z.2.2 ≠ 0)
    (hmetric : ∀ ρ ∈ Icc 0 r, ∀ z ∈ S,
      0 < ⟪b (ρ, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ z ∈ S, ∀ R > (0 : ℝ),
      η ≤ H / graphHighLevel α H * R * highGraphChartLength b (Real.sqrt H) 0 z →
      let D := fun (p : ChartParam) (u : Ray) ↦ highGraphChartTransport b B Q Ω δ
        (((p.1.1, R * p.1.2.1, R ^ 2 * p.1.2.2), p.2), torusRayFiberScale R u)
      ‖iteratedFDeriv ℝ j (D (graphHighActualParameters α δ H R)) z -
        iteratedFDeriv ℝ j (D (graphHighBaseParameters α H R)) z‖ < ε := by
  let K (s : ℝ × Ray) := highGraphChartLength b s.1 0 s.2
  have hK : Continuous K := by
    simp only [K, highGraphChartLength, zero_add]
    exact (((hb.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.fst))).clm_apply
      continuous_snd.snd.snd).inner continuous_snd.snd.snd).sqrt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS : IsCompact (Icc 0 r ×ˢ S)).bddAbove_image
    hK.continuousOn
  let T := max 0 (M / η)
  let C : Set (ChartParam × Ray) :=
    ((Icc 0 r ×ˢ Icc 0 T ×ˢ Icc 0 1) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ S
  have hC : IsCompact C :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)).prod hS
  have hpos : ∀ s ∈ C, s.2.2.2 ≠ 0 ∧ 0 ≤ s.1.1.2.1 ∧
      0 < s.1.1.2.2 + ⟪b (s.1.1.1, s.2.1, s.2.2.1) s.2.2.2, s.2.2.2⟫_ℝ :=
    fun s hs ↦ ⟨hξ _ hs.2, hs.1.1.2.1.1,
      add_pos_of_nonneg_of_pos hs.1.1.2.2.1 (hmetric _ hs.1.1.1 _ hs.2)⟩
  let A (H : ℝ) : Set (Ray × ℝ) := {u | u.1 ∈ S ∧ 0 < u.2 ∧
    η ≤ H / graphHighLevel α H * u.2 * K (Real.sqrt H, u.1)}
  have hsmall : ∀ᶠ H : ℝ in 𝓝[>] 0, Real.sqrt H ∈ Icc 0 r := by
    have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [hs (Iio_mem_nhds hr)] with H hH
    exact ⟨Real.sqrt_nonneg H, hH.le⟩
  have hbound (H : ℝ) (hH : Real.sqrt H ∈ Icc 0 r) (u : Ray × ℝ) (hu : u ∈ A H) :
      K (Real.sqrt H, u.1) ≤ M := hM ⟨_, ⟨hH, hu.1⟩, rfl⟩
  have hclose (d : ℝ) (hd : 0 < d) :
      ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ u ∈ A H,
        dist (graphHighActualParameters α δ H u.2) (graphHighBaseParameters α H u.2) < d := by
    filter_upwards [hsmall, graph_high_parameters_eventually_close
      (δ := δ) (M := M) hα hη hd] with H hH hnear
    exact fun u hu ↦ hnear u.2 _ hu.2.1 (hbound H hH u hu) hu.2.2
  have hmem : ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ u ∈ A H,
      (graphHighActualParameters α δ H u.2, u.1) ∈ C ∧
      (graphHighBaseParameters α H u.2, u.1) ∈ C := by
    have hp : ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H := self_mem_nhdsWithin
    filter_upwards [hsmall, hp, (tendsto_graphHighLevel hα).eventually_gt_atTop 0,
      hclose 1 zero_lt_one] with H hH hp hN hnear
    intro u hu
    have hσ := div_pos hp hN
    have hτ : (H / graphHighLevel α H * u.2)⁻¹ ∈ Icc 0 T :=
      ⟨inv_nonneg.mpr (mul_nonneg hσ.le hu.2.1.le),
        (high_graph_inverse_scale_bounds hu.2.1 hσ hη (hbound H hH u hu) hu.2.2).1.trans
          (le_max_right _ _)⟩
    have hc := hnear u hu
    simp only [graphHighActualParameters, graphHighBaseParameters, Prod.dist_eq, dist_self,
      dist_zero_right, Real.norm_eq_abs, max_lt_iff] at hc
    constructor
    · exact ⟨⟨⟨hH, hτ, ⟨sq_nonneg _, (le_abs_self _).trans hc.1.2.2.le⟩⟩,
        ⟨(abs_lt.mp hc.2.1).1.le, (abs_lt.mp hc.2.1).2.le⟩,
        ⟨(abs_lt.mp hc.2.2).1.le, (abs_lt.mp hc.2.2).2.le⟩⟩, hu.1⟩
    · exact ⟨⟨⟨⟨le_rfl, hr.le⟩, hτ, ⟨le_rfl, zero_le_one⟩⟩,
        ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩,
        ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩⟩, hu.1⟩
  have hj := high_graph_order_zero_transport_convergence b B Q Ω δ j hb hB hQ hC hpos
    (L := 𝓝[>] (0 : ℝ)) (A := A) (R := fun _ (u : Ray × ℝ) ↦ u.2) (p := fun H u ↦ graphHighActualParameters α δ H u.2)
    (p₀ := fun H u ↦ graphHighBaseParameters α H u.2) (x := fun _ u ↦ u.1)
    (Filter.Eventually.of_forall fun _ _ hu ↦ hu.2.1) hmem hclose hε
  filter_upwards [hj] with H hH
  exact fun z hz R hR hband ↦ hH (z, R) ⟨hz, hR, hband⟩

/-- Positivity of the base metric on a compact family of nonzero
covectors persists on a common interval of signed radii. -/
theorem exists_graph_high_positive_radius
    {b : ℝ × (TorusPhase × Space) → Space →L[ℝ] Space} (hb : Continuous b)
    {S : Set Ray} (hS : IsCompact S)
    (hbase : ∀ z ∈ S, 0 < ⟪b (0, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Icc 0 r, ∀ z ∈ S, 0 < ⟪b (ρ, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ := by
  let f (s : ℝ × Ray) := ⟪b (s.1, s.2.1, s.2.2.1) s.2.2.2, s.2.2.2⟫_ℝ
  have hf : Continuous f :=
    ((hb.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.fst))).clm_apply
      continuous_snd.snd.snd).inner continuous_snd.snd.snd
  have he : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ S, 0 < f (ρ, z) :=
    hS.eventually_forall_of_forall_eventually fun z hz ↦
      hf.continuousAt (Ioi_mem_nhds (hbase z hz))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d / 2, by positivity, fun ρ hρ ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
  exact hρ.2.trans_lt (by linarith only [hd])

/-- The smoothed trial phase with ambient coordinates for the embedded torus. -/
@[expose] def graphHighTorusPhase
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
    [Measure.IsAddHaarMeasure (volume : Measure G)]
    (A : TorusPhase × Space → G) (base : G → ℝ) (corr : ℕ → G → ℝ)
    (q : ℝ × (TorusPhase × Space)) : ℝ :=
  graphHighRadiusPhase base corr (q.1, A q.2)

/-- A local torus representation of the slow lift identifies the
parameterized metric and drift with the actual globally extended
physical trial coefficients on the late tail. The zero-radius lift has
the spacetime jet of the unsmoothed base there. -/
theorem graph_high_torus_phase_physical_coefficients
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
    [Measure.IsAddHaarMeasure (volume : Measure G)]
    (rate : E) (L : E × (ℝ × Space) →L[ℝ] G)
    (A : TorusPhase × Space → G) (base : G → ℝ) (corr : ℕ → G → ℝ)
    {θ : ℝ → TorusPhase} {Ω : ℝ × ℝ} {h δ t₀ η r R margin : ℝ} {z : ℝ × Space}
    (hh : 0 < h) (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (ha : t₀ + 2 * η ≤ z.1) (hm : 0 < margin)
    (hθ : HasDerivAt θ (torusAngularVelocity Ω (θ z.1)) z.1)
    (harg : (fun u : ℝ × Space ↦ A (θ u.1, u.2)) =ᶠ[𝓝 z]
      (fun u ↦ L (u.1 • rate, u)))
    (hA : ContDiff ℝ 1 A)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i)) :
    let ψ := fun q : ℝ × Space ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)
    let ψ₀ := fun q : ℝ × Space ↦ base (L (q.1 • rate, q))
    let F := graphHighTorusPhase A base corr
    let q := (Real.sqrt (acousticScale h δ z.1), θ z.1, z.2)
    let d := graphHighPhaseJet F δ Ω q
    phaseGraphSlope 1 ψ z ≠ 0 → margin ≤ physicalGraphRadicand ψ z →
    graphHighJetDrift margin (graphSourceCutoff hr hrR) d z.2 = graphGlobalDrift t₀ η hr hrR ψ z ∧
    graphHighJetMetric margin (graphSourceCutoff hr hrR) d z.2 =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
        (Matrix.of fun i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j z) ∧
    graphHighPhaseJet F δ Ω (0, θ z.1, z.2) = fderiv ℝ ψ₀ z := by
  intro ψ ψ₀ F q d hw hrad
  have hF : ContDiff ℝ 1 F :=
    (contDiff_graphHighRadiusPhase hf).comp (contDiff_fst.prodMk (hA.comp contDiff_snd))
  have hd := hasFDerivAt_graph_high_phase_orbit (graph_high_scale_derivatives (α := 1) hh).2
    hθ (hF.differentiable (by simp) q)
  have hd₀ := hasFDerivAt_graph_high_phase_orbit (ρ := fun _ ↦ 0) (δ := δ)
    (by simpa only [mul_zero, zero_div] using hasDerivAt_const z.1 (0 : ℝ))
    hθ (hF.differentiable (by simp) (0, θ z.1, z.2))
  have he : (fun u : ℝ × Space ↦ F (Real.sqrt (acousticScale h δ u.1), θ u.1, u.2)) =ᶠ[𝓝 z] ψ := by
    filter_upwards [harg] with u hu
    simp only [F, graphHighTorusPhase, hu]
    exact (graph_high_radius_phase_evaluated rate L base corr hh u).1
  have he₀ : (fun u : ℝ × Space ↦ F (0, θ u.1, u.2)) =ᶠ[𝓝 z] ψ₀ := by
    filter_upwards [harg] with u hu
    simp only [F, graphHighTorusPhase, hu, graph_high_radius_phase_zero, ψ₀]
  have hψ := hd.congr_of_eventuallyEq he.symm
  have hψ₀ := hd₀.congr_of_eventuallyEq he₀.symm
  have hpos := hm.trans_le hrad
  have hprincipal := graph_high_jet_time_time_eq_radicand hψ.differentiableAt hw hpos.le
  obtain ⟨hB, hb⟩ := graph_high_jet_coefficients_eq_global hη hr hrR ha
    hψ.differentiableAt hw hpos hm (hprincipal.symm ▸ hrad)
  have heq : fderiv ℝ ψ z = d := hψ.fderiv
  rw [← heq]
  exact ⟨hB, hb, hψ₀.fderiv.symm⟩

/-- For the smoothed physical trial family, finite regularity of its
coefficient arguments gives the needed joint transport regularity.
Only the base metric needs a positivity hypothesis on the compact family.
The physical inverse-square and logarithmic-radius corrections are
deduced from the high band and the fixed logarithmic normalization. -/
theorem graph_high_order_zero_transport_of_smoothed_trial
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
    [Measure.IsAddHaarMeasure (volume : Measure G)]
    {A : TorusPhase × Space → G} {base : G → ℝ} {corr : ℕ → G → ℝ}
    {Q : ResolvedRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ α η margin r R₀ : ℝ}
    (j : ℕ) (hA : ContDiff ℝ (j + 1 + 1 : ℕ) A)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (j + 1 + 1 : ℕ) (trialGraphCoefficient base corr i))
    (hQ : ContDiff ℝ ((j : ℕ∞ω) + 1) Q)
    (hα : 0 < α) (hη : 0 < η) (hm : 0 < margin) (hr : 0 < r) (hrR : r < R₀)
    {S : Set Ray} (hS : IsCompact S) (hξ : ∀ z ∈ S, z.2.2 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let F := graphHighTorusPhase A base corr
    let χ := graphSourceCutoff hr hrR
    let b := fun q : ℝ × (TorusPhase × Space) ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω q) q.2.2
    let B := fun q : ℝ × (TorusPhase × Space) ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω q) q.2.2
    (∀ z ∈ S, 0 < ⟪b (0, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ) →
    ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ z ∈ S, ∀ R > (0 : ℝ),
      η ≤ H / graphHighLevel α H * R * highGraphChartLength b (Real.sqrt H) 0 z →
      let D := fun (p : ChartParam) (u : Ray) ↦ highGraphChartTransport b B Q Ω δ
        (((p.1.1, R * p.1.2.1, R ^ 2 * p.1.2.2), p.2), torusRayFiberScale R u)
      ‖iteratedFDeriv ℝ j (D (graphHighActualParameters α δ H R)) z -
        iteratedFDeriv ℝ j (D (graphHighBaseParameters α H R)) z‖ < ε := by
  intro F χ b B hbase
  have hF : ContDiff ℝ (j + 1 + 1 : ℕ) F :=
    (contDiff_graphHighRadiusPhase hf).comp (contDiff_fst.prodMk (hA.comp contDiff_snd))
  have hd := contDiff_graphHighPhaseJet (n := (j : ℕ∞ω) + 1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hF) δ Ω
  have hχ : ContDiff ℝ ((j : ℕ∞ω) + 1) χ :=
    (graph_source_cutoff_spec hr hrR).1.of_le (by simp)
  have h := contDiff_graph_high_jet_coefficients hm (by simp) hd contDiff_snd.snd hχ
  have hb : ContDiff ℝ ((j : ℕ∞ω) + 1) b := h.2
  obtain ⟨s, hs, hmetric⟩ := exists_graph_high_positive_radius hb.continuous hS hbase
  exact graph_high_order_zero_transport_of_radius_family j hb h.1 hQ hα hη hs hS hξ
    hmetric hε

end Chart

end NLW
