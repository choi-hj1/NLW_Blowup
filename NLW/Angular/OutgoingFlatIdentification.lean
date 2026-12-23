module

public import NLW.Angular.OutgoingMixedResidual

import NLW.Angular.InwardTiltFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiation of the outgoing flat residual

The flat derivatives act at fixed radius before restriction to the moving
graph. The radial coordinate is measured in units of the outgoing scale.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

noncomputable section

/-- A directional derivative at fixed values of the complementary coordinates. -/
@[expose] def outgoingFlatD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : OutgoingJetPoint) (f : OutgoingJetPoint → F) (x : OutgoingJetPoint) : F :=
  fderiv ℝ f x v

/-- The unit direction of the scaled radius. -/
@[expose] def outgoingFlatRadial : OutgoingJetPoint := (1, 0, 0)

/-- The flat time direction for the common angular denominator. -/
@[expose] def outgoingFlatTime (P : ℕ) : OutgoingJetPoint :=
  (0, 0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))

/-- The two planar angular directions of the common lattice. -/
@[expose] def outgoingFlatAngular (P Λ : ℕ) (i : Fin 2) : OutgoingJetPoint :=
  (0, 0, if i = 0 then ((Λ : ℝ) / P, 0) else (0, (Λ : ℝ) / P))

/-- The two unit slow spatial directions. -/
@[expose] def outgoingFlatSlow (i : Fin 2) : OutgoingJetPoint :=
  (0, if i = 0 then (1, 0) else (0, 1), 0)

/-- The spatial direction in the flat equation, including slow differentiation. -/
@[expose] def outgoingFlatSpatial (P Λ : ℕ) (ε : ℝ) (i : Fin 2) : OutgoingJetPoint :=
  outgoingFlatAngular P Λ i + ε • outgoingFlatSlow i

/-- The actual two-adjustment potential in the scaled radial chart. -/
@[expose] def outgoingScaledPotential (N P Λ : ℕ)
    (lam mean : ℝ × ℝ → ℝ) (c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (ε κ : ℝ) (x : OutgoingJetPoint) : ℝ :=
  outgoingApproximatePotential N P Λ lam mean c₁ c₂ ε (κ + ε * x.1) x.2.1 x.2.2

/-- The flat equation on the scaled chart, with all derivatives taken prior to
any graph substitution. Its velocity is twice the physical radial derivative. -/
@[expose] def outgoingFlatPotentialResidual (P Λ : ℕ) (ε κ : ℝ)
    (L G : OutgoingJetPoint → ℝ) (x : OutgoingJetPoint) : ℝ :=
  let R := fun p => (2 / ε) * outgoingFlatD outgoingFlatRadial G p
  flatGraphResidual ε (κ + ε * x.1) (R x)
    (outgoingFlatD outgoingFlatRadial R x / ε) (L x)
    (outgoingFlatD (outgoingFlatTime P) R x)
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
      (outgoingFlatD (outgoingFlatSpatial P Λ ε i) G) x)

/-- The graph substitution in the chart whose radius is measured in units of ε. -/
@[expose] def outgoingScaledGraph {E : Type*} (ε κ : ℝ)
    (B : E → ℝ) (y θ : E → ℝ × ℝ) (x : E) : OutgoingJetPoint :=
  ((B x - κ) / ε, y x, θ x)

/-- The scaled graph gives the original physical radius. -/
theorem outgoing_scaled_graph_radius {E : Type*} {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ)
    (B : E → ℝ) (y θ : E → ℝ × ℝ) (x : E) :
    κ + ε * (outgoingScaledGraph ε κ B y θ x).1 = B x := by
  unfold outgoingScaledGraph
  field_simp
  ring

/-- Restricting the scaled potential to the graph evaluates the original
two-adjustment potential at its physical graph radius and its actual angles. -/
theorem outgoing_scaled_potential_graph {E : Type*} (N P Λ : ℕ)
    (lam mean : ℝ × ℝ → ℝ) (c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ)
    {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ) (B : E → ℝ) (y θ : E → ℝ × ℝ) (x : E) :
    outgoingScaledPotential N P Λ lam mean c₁ c₂ ε κ (outgoingScaledGraph ε κ B y θ x) =
      outgoingApproximatePotential N P Λ lam mean c₁ c₂ ε (B x) (y x) (θ x) := by
  unfold outgoingScaledPotential
  rw [outgoing_scaled_graph_radius hε]
  rfl

private theorem smoothD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set OutgoingJetPoint} (hU : IsOpen U) {f : OutgoingJetPoint → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : OutgoingJetPoint) :
    ContDiffOn ℝ ∞ (outgoingFlatD v f) U := by
  exact (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem normJetD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set OutgoingJetPoint} (hU : IsOpen U) {f : OutgoingJetPoint → F}
    (hf : ContDiffOn ℝ ∞ f U) {x : OutgoingJetPoint} (hx : x ∈ U)
    (v : OutgoingJetPoint) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (outgoingFlatD v f) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp))
    (by simp)

private theorem directional_tsum {ι : Type*}
    {U : Set OutgoingJetPoint} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ι → OutgoingJetPoint → ℂ} (hf : ∀ m, ContDiffOn ℝ ∞ (f m) U)
    {M : ℕ → ι → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m x, x ∈ U → ‖iteratedFDeriv ℝ j (f m) x‖ ≤ M j m)
    (v : OutgoingJetPoint) {x : OutgoingJetPoint} (hx : x ∈ U) :
    outgoingFlatD v (fun p => ∑' m, f m p) x = ∑' m, outgoingFlatD v (f m) x := by
  have h0 : Summable (fun m => f m x) :=
    ((hM 0).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      simpa only [norm_iteratedFDeriv_zero] using hb 0 m x hx)).of_norm
  have h1 (m p) (hp : p ∈ U) : ‖fderiv ℝ (f m) p‖ ≤ M 1 m := by
    simpa only [norm_iteratedFDeriv_one] using hb 1 m p hp
  have hd := hasFDerivAt_tsum_of_isPreconnected (hM 1) hU hconv.isPreconnected
    (fun m p hp => ((hf m).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt)
    h1 hx h0 hx
  unfold outgoingFlatD
  rw [hd.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℂ v).map_tsum
    (((hM 1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => h1 m x hx)).of_norm)

private theorem directional_two_tsum {ι : Type*}
    {U : Set OutgoingJetPoint} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ι → OutgoingJetPoint → ℂ} (hf : ∀ m, ContDiffOn ℝ ∞ (f m) U)
    {M : ℕ → ι → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m x, x ∈ U → ‖iteratedFDeriv ℝ j (f m) x‖ ≤ M j m)
    (v w : OutgoingJetPoint) {x : OutgoingJetPoint} (hx : x ∈ U) :
    outgoingFlatD v (outgoingFlatD w (fun p => ∑' m, f m p)) x =
      ∑' m, outgoingFlatD v (outgoingFlatD w (f m)) x := by
  have hEq : outgoingFlatD w (fun p => ∑' m, f m p) =ᶠ[nhds x]
      (fun p => ∑' m, outgoingFlatD w (f m) p) := by
    filter_upwards [hU.mem_nhds hx] with p hp
    exact directional_tsum hU hconv hf hM hb w hp
  change fderiv ℝ _ x v = _
  rw [hEq.fderiv.eq_of_nhds]
  exact directional_tsum hU hconv (fun m => smoothD hU (hf m) w)
    (fun j => (hM (j + 1)).mul_left ‖w‖)
    (fun j m p hp => (normJetD hU (hf m) hp w j).trans
      (mul_le_mul_of_nonneg_left (hb (j + 1) m p hp) (norm_nonneg _))) v hx

private theorem traceDomainConvex (ε κ : ℝ) : Convex ℝ (outgoingJetDomain ε κ) := by
  intro x hx y hy a b ha hb hab
  change κ + ε * x.1 < 1 at hx
  change κ + ε * y.1 < 1 at hy
  change κ + ε * (a * x.1 + b * y.1) < 1
  calc
    _ = a * (κ + ε * x.1) + b * (κ + ε * y.1) := by
      linear_combination -κ * hab
    _ < a + b := by
      by_cases h : 0 < a
      · simpa only [mul_one] using add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)
      · have h' : 0 < b := by linarith
        simpa only [mul_one] using add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hx.le ha) (mul_lt_mul_of_pos_left hy h')
    _ = 1 := hab

private noncomputable def traceMode (P Λ : ℕ) (ε κ : ℝ) (m : OutgoingLabel)
    (x : OutgoingJetPoint) : ℂ :=
  outgoingTraceMode P Λ m ε (κ + ε * x.1) x.2.2

private theorem traceMode_factor (P Λ : ℕ) (ε κ : ℝ) (m : OutgoingLabel)
    (x : OutgoingJetPoint) :
    traceMode P Λ ε κ m x =
      outgoingTraceMode P Λ m ε (κ + ε * x.1) 0 *
        Complex.exp ((angularPhase m.val 0 x.2.2 : ℂ) * Complex.I) := by
  unfold traceMode outgoingTraceMode angularPhase
  rw [← Complex.exp_add]
  push_cast
  simp only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  ring

private theorem continuousTraceRoot (P Λ : ℕ) (m : OutgoingLabel) :
  Continuous (outgoingTraceRoot P Λ m) := by
  unfold outgoingTraceRoot outgoingRoot outgoingDiscriminant
  by_cases h : quadValue m.val / (P : ℝ) = 0
  · simpa only [h, mul_zero, zero_mul, div_zero] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · exact continuous_const.div (by fun_prop) (fun _ =>
      mul_ne_zero (mul_ne_zero two_ne_zero h) (ne_of_gt (by positivity)))

private theorem traceIntegral_smooth {P : ℕ} (hP : 0 < P) (Λ : ℕ) (m : OutgoingLabel) :
    ContDiffOn ℝ ∞ (fun r => ∫ t in (1 : ℝ)..r, outgoingTraceRoot P Λ m t) (Iio 1) := by
  have hμ : ContDiffOn ℝ ∞ (outgoingTraceRoot P Λ m) (Iio 1) :=
    fun r hr => (contDiffAt_outgoing_root_lattice hP Λ m.property (le_of_lt hr)).contDiffWithinAt
  have hcont := continuousTraceRoot P Λ m
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mpr
  refine ⟨fun r _ => (hcont.integral_hasStrictDerivAt 1 r).hasDerivAt.differentiableAt.differentiableWithinAt, ?_⟩
  rw [show deriv (fun r => ∫ t in (1 : ℝ)..r, outgoingTraceRoot P Λ m t) =
    outgoingTraceRoot P Λ m from funext fun r => (hcont.integral_hasStrictDerivAt 1 r).hasDerivAt.deriv]
  exact hμ

private theorem traceMode_radial_smooth {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε : ℝ}
    (m : OutgoingLabel) :
    ContDiffOn ℝ ∞ (fun r : ℝ => outgoingTraceMode P Λ m ε r 0) (Iio 1) := by
  have hphase := traceIntegral_smooth hP Λ m
  unfold outgoingTraceMode
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.sub (hphase.div_const ε))).mul contDiffOn_const).cexp

private theorem traceMode_smooth {P : ℕ} (hP : 0 < P) (Λ : ℕ) (ε κ : ℝ) (m : OutgoingLabel) :
    ContDiffOn ℝ ∞ (traceMode P Λ ε κ m) (outgoingJetDomain ε κ) := by
  have he : traceMode P Λ ε κ m = fun x =>
      outgoingTraceMode P Λ m ε (κ + ε * x.1) 0 *
        Complex.exp ((angularPhase m.val 0 x.2.2 : ℂ) * Complex.I) :=
    funext (traceMode_factor P Λ ε κ m)
  rw [he]
  have hr : ContDiffOn ℝ ∞ (fun x : OutgoingJetPoint =>
      outgoingTraceMode P Λ m ε (κ + ε * x.1) 0) (outgoingJetDomain ε κ) :=
    (traceMode_radial_smooth hP Λ (ε := ε) m).comp
      (show ContDiffOn ℝ ∞ (fun x : OutgoingJetPoint => κ + ε * x.1) _ by fun_prop)
      (fun _ hx => hx)
  exact hr.mul
    (((Complex.ofRealCLM.contDiff.comp ((contDiff_angularPhase m.val 0).comp
      contDiff_snd.snd)).mul contDiff_const).cexp.contDiffOn)

/-- The trace series can be differentiated twice in any constant chart
directions. The differentiated series uses the original outgoing phases. -/
theorem outgoing_trace_series_directional_two_tsum
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {c : (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ m, ContDiff ℝ ∞ (fun y => c y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hb : ∀ j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c z m) y‖ ≤ M j d m)
    (v w : OutgoingJetPoint) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let f := fun m (p : OutgoingJetPoint) =>
      outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2 * c p.2.1 m
    Summable (fun m => outgoingFlatD v (outgoingFlatD w (f m)) x) ∧
      outgoingFlatD v (outgoingFlatD w (fun p =>
        outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c p.2.1))) x =
        ∑' m, outgoingFlatD v (outgoingFlatD w (f m)) x := by
  intro f
  let U := outgoingJetDomain ε κ
  have hU := isOpen_outgoingJetDomain ε κ
  let T := traceMode P Λ ε κ
  let Y := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  let b := fun m (p : OutgoingJetPoint) => c (Y p) m
  have hs m : ContDiff ℝ ∞ (b m) := (hc m).comp Y.contDiff
  have hY : ‖Y‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
        (ContinuousLinearMap.norm_fst_le ..))
  have hy (j : ℕ) (m : OutgoingLabel) (p : OutgoingJetPoint) :
      ‖iteratedFDeriv ℝ j (b m) p‖ ≤ ‖iteratedFDeriv ℝ j (fun y => c y m) (Y p)‖ := by
    rw [show b m = (fun y => c y m) ∘ Y from rfl, Y.iteratedFDeriv_comp_right (hc m) p (i := j) (by simp)]
    refine ((iteratedFDeriv ℝ j (fun y => c y m) (Y p)).norm_compContinuousLinearMap_le
      (fun _ => Y)).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ j (fun y => c y m) (Y p)))
        (pow_le_one₀ (norm_nonneg Y) hY (n := j)))
  choose A hA hT using exists_norm_iteratedFDeriv_outgoing_trace_mode_scaled_le hP Λ
  let d := fun n : ℕ => (4 * n + 3) * n
  let J := fun n m => ∑ i ∈ Finset.range (n + 1),
    ((n.choose i : ℝ) * A i) * M (n - i) (d i) m
  have hJ n : Summable (J n) := summable_sum (fun i _ => (hM (n - i) (d i)).mul_left _)
  have hfb (m : OutgoingLabel) : ContDiffOn ℝ ∞ (f m) U :=
    (traceMode_smooth hP Λ ε κ m).mul (hs m).contDiffOn
  have hmajor (n : ℕ) (m : OutgoingLabel) (p : OutgoingJetPoint) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ n (f m) p‖ ≤ J n m := by
    have ht := norm_iteratedFDerivWithin_mul_le (traceMode_smooth hP Λ ε κ m)
      (hs m).contDiffOn hU.uniqueDiffOn hp (n := n) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hU hp] at ht
    refine ht.trans (Finset.sum_le_sum fun i _ => ?_)
    let W := (1 + quadHeight m.val) ^ d i
    have hW : 0 ≤ W := by unfold W quadHeight; positivity
    calc
      _ ≤ (n.choose i : ℝ) * (A i * W) *
          ‖iteratedFDeriv ℝ (n - i) (fun y => c y m) (Y p)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hT i m ε κ p hε hε₁ hp) (Nat.cast_nonneg _))
          (hy _ _ _) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) hW))
      _ = ((n.choose i : ℝ) * A i) *
          (W * ‖iteratedFDeriv ℝ (n - i) (fun y => c y m) (Y p)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ _ _ _) (mul_nonneg (Nat.cast_nonneg _) (hA i))
  have hs' : Summable (fun m => (‖v‖ * ‖w‖) * J 2 m) := (hJ 2).mul_left _
  refine ⟨(hs'.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)).of_norm, ?_⟩
  · have hv := normJetD hU (smoothD hU (hfb m) w) hx v 0
    rw [norm_iteratedFDeriv_zero] at hv
    refine hv.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((normJetD hU (hfb m) hx w 1).trans (mul_le_mul_of_nonneg_left
        (hmajor 2 m x hx) (norm_nonneg _))) (norm_nonneg _)
  · exact directional_two_tsum hU (traceDomainConvex ε κ) hfb hJ hmajor v w hx


private noncomputable def traceRate (P Λ : ℕ) (ε κ : ℝ) (m : OutgoingLabel)
    (v x : OutgoingJetPoint) : ℝ :=
  (m.val.1 : ℝ) * v.2.2.1 + (m.val.2 : ℝ) * v.2.2.2 -
    v.1 * outgoingTraceRoot P Λ m (κ + ε * x.1)

private theorem traceMode_direction (P Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0)
    (m : OutgoingLabel) (v x : OutgoingJetPoint) :
    outgoingFlatD v (traceMode P Λ ε κ m) x =
      traceMode P Λ ε κ m x * ((traceRate P Λ ε κ m v x : ℂ) * Complex.I) := by
  let r := fun p : OutgoingJetPoint => κ + ε * p.1
  let R := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  have hr : HasFDerivAt r (ε • R) x := R.hasFDerivAt.const_mul ε |>.const_add κ
  let a := fun p : OutgoingJetPoint => (m.val.1 : ℝ) * p.2.2.1 + (m.val.2 : ℝ) * p.2.2.2
  let T := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  let S := (m.val.1 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp T +
    (m.val.2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp T
  have ha : HasFDerivAt a S x := S.hasFDerivAt
  have hi := ((continuousTraceRoot P Λ m).integral_hasStrictDerivAt 1 (r x)).hasDerivAt.div_const ε
  have hd := ha.sub (hi.comp_hasFDerivAt x hr)
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp x hd).mul_const Complex.I).cexp
  have h := congrArg (fun A : OutgoingJetPoint →L[ℝ] ℂ => A v) he.fderiv
  change outgoingFlatD v (traceMode P Λ ε κ m) x = _ at h
  rw [h]
  change traceMode P Λ ε κ m x *
    (Complex.I * ((a v - outgoingTraceRoot P Λ m (r x) / ε * (ε * v.1) : ℝ) : ℂ)) = _
  have hc : a v - outgoingTraceRoot P Λ m (r x) / ε * (ε * v.1) =
      traceRate P Λ ε κ m v x := by
    unfold a r traceRate
    field_simp
  rw [hc, mul_comm Complex.I]

private def radialScale (ε : ℝ) : OutgoingJetPoint →L[ℝ] OutgoingJetPoint :=
  (ε • ContinuousLinearMap.fst ℝ ℝ _).prod (ContinuousLinearMap.snd ℝ ℝ _)

/-- The affine map from the scaled chart to physical radius. -/
@[expose] def outgoingPhysicalPoint (ε κ : ℝ) (x : OutgoingJetPoint) : OutgoingJetPoint :=
  (κ + ε * x.1, x.2)

private theorem hasFDerivAt_physicalPoint (ε κ : ℝ) (x : OutgoingJetPoint) :
    HasFDerivAt (outgoingPhysicalPoint ε κ) (radialScale ε) x := by
  exact (((ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.const_mul ε).const_add κ).prodMk
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).hasFDerivAt

private theorem directional_physicalPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : OutgoingJetPoint → F} {ε κ : ℝ} {x : OutgoingJetPoint}
    (hf : DifferentiableAt ℝ f (outgoingPhysicalPoint ε κ x)) (v : OutgoingJetPoint) :
    outgoingFlatD v (f ∘ outgoingPhysicalPoint ε κ) x =
      outgoingFlatD (radialScale ε v) f (outgoingPhysicalPoint ε κ x) := by
  unfold outgoingFlatD
  rw [(hf.hasFDerivAt.comp x (hasFDerivAt_physicalPoint ε κ x)).fderiv]
  rfl

private theorem scale_radial (ε : ℝ) :
    radialScale ε outgoingFlatRadial = ε • outgoingFlatRadial := by
  simp [radialScale, outgoingFlatRadial]

private theorem scale_fixedRadius (ε : ℝ) (v : OutgoingJetPoint) (hv : v.1 = 0) :
    radialScale ε v = v := by
  exact Prod.ext (by simp [radialScale, hv]) rfl

/-- The flat residual computed by scaled derivatives equals the physical flat
residual. The time and spatial directions have zero radial component. -/
theorem outgoing_flat_potential_residual_eq_physical (P Λ : ℕ) {ε : ℝ}
    (hε : ε ≠ 0) (κ : ℝ) {G L : OutgoingJetPoint → ℝ}
    {U : Set OutgoingJetPoint} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {x : OutgoingJetPoint} (hx : outgoingPhysicalPoint ε κ x ∈ U) :
    let p := outgoingPhysicalPoint ε κ x
    let R := fun p => 2 * outgoingFlatD outgoingFlatRadial G p
    outgoingFlatPotentialResidual P Λ ε κ (L ∘ outgoingPhysicalPoint ε κ)
      (G ∘ outgoingPhysicalPoint ε κ) x =
      flatGraphResidual ε p.1 (R p) (outgoingFlatD outgoingFlatRadial R p) (L p)
        (outgoingFlatD (outgoingFlatTime P) R p)
        (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
          (outgoingFlatD (outgoingFlatSpatial P Λ ε i) G) p) := by
  intro p R
  let J := outgoingPhysicalPoint ε κ
  have hJ : Continuous J := by unfold J outgoingPhysicalPoint; fun_prop
  let V := J ⁻¹' U
  have hV : IsOpen V := hU.preimage hJ
  have hxV : x ∈ V := hx
  have hR : ContDiffOn ℝ ∞ R U := contDiffOn_const.mul (smoothD hU hG _)
  have hvel : (fun q => (2 / ε) * outgoingFlatD outgoingFlatRadial (G ∘ J) q) =ᶠ[nhds x]
      R ∘ J := by
    filter_upwards [hV.mem_nhds hxV] with q hq
    rw [directional_physicalPoint ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)),
      scale_radial]
    unfold outgoingFlatD R
    simp only [Function.comp_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
    field_simp
    rfl
  have hd (v : OutgoingJetPoint) :
      outgoingFlatD v (fun q => (2 / ε) * outgoingFlatD outgoingFlatRadial (G ∘ J) q) x =
        outgoingFlatD (radialScale ε v) R p := by
    calc
      _ = outgoingFlatD v (R ∘ J) x :=
        congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) hvel.fderiv.eq_of_nhds
      _ = _ := directional_physicalPoint ((hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) v
  have hd₂ (v : OutgoingJetPoint) (hv : v.1 = 0) :
      outgoingFlatD v (outgoingFlatD v (G ∘ J)) x = outgoingFlatD v (outgoingFlatD v G) p := by
    have hEq : outgoingFlatD v (G ∘ J) =ᶠ[nhds x] outgoingFlatD v G ∘ J := by
      filter_upwards [hV.mem_nhds hxV] with q hq
      rw [directional_physicalPoint ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)),
        scale_fixedRadius ε v hv]
      rfl
    calc
      _ = outgoingFlatD v (outgoingFlatD v G ∘ J) x :=
        congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) hEq.fderiv.eq_of_nhds
      _ = _ := by
        rw [directional_physicalPoint
          (((smoothD hU hG v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
          scale_fixedRadius ε v hv]
  have ht : (outgoingFlatTime P).1 = 0 := rfl
  have hs (i : Fin 2) : (outgoingFlatSpatial P Λ ε i).1 = 0 := by
    simp [outgoingFlatSpatial, outgoingFlatAngular, outgoingFlatSlow]
  have hrad : outgoingFlatD (radialScale ε outgoingFlatRadial) R p / ε =
      outgoingFlatD outgoingFlatRadial R p := by
    rw [scale_radial]
    simp only [outgoingFlatD, ContinuousLinearMap.map_smul, smul_eq_mul]
    field_simp
  let S := fun q => (2 / ε) * outgoingFlatD outgoingFlatRadial (G ∘ J) q
  change flatGraphResidual ε p.1 (S x) (outgoingFlatD outgoingFlatRadial S x / ε) (L p)
    (outgoingFlatD (outgoingFlatTime P) S x)
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
      (outgoingFlatD (outgoingFlatSpatial P Λ ε i) (G ∘ J)) x) = _
  have hS : S x = R p := hvel.eq_of_nhds
  rw [hS, show outgoingFlatD outgoingFlatRadial S x =
    outgoingFlatD (radialScale ε outgoingFlatRadial) R p from hd _, hrad,
    show outgoingFlatD (outgoingFlatTime P) S x =
      outgoingFlatD (radialScale ε (outgoingFlatTime P)) R p from hd _,
    scale_fixedRadius ε (outgoingFlatTime P) ht]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hd₂ _ (hs i)

/-- Equality on the open flat chart transfers to every differentiated residual
on a continuous moving graph. -/
theorem iteratedFDeriv_outgoing_residual_graph_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε κ : ℝ} {B : E → ℝ} {y θ : E → ℝ × ℝ} {x : E}
    (hε : ε ≠ 0) (hB : ContinuousAt B x) (hx : B x < 1)
    {f g : OutgoingJetPoint → ℝ}
    (hfg : Set.EqOn f g (outgoingJetDomain ε κ)) (n : ℕ) :
    iteratedFDeriv ℝ n (f ∘ outgoingScaledGraph ε κ B y θ) x =
      iteratedFDeriv ℝ n (g ∘ outgoingScaledGraph ε κ B y θ) x := by
  have hEq : f ∘ outgoingScaledGraph ε κ B y θ =ᶠ[nhds x]
      g ∘ outgoingScaledGraph ε κ B y θ := by
    filter_upwards [hB (Iio_mem_nhds hx)] with p hp
    apply hfg
    change κ + ε * (outgoingScaledGraph ε κ B y θ p).1 < 1
    rw [outgoing_scaled_graph_radius hε]
    exact hp
  exact (hEq.iteratedFDeriv ℝ n).eq_of_nhds

private theorem directional_mul {f g : OutgoingJetPoint → ℂ} {x : OutgoingJetPoint}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : OutgoingJetPoint) :
    outgoingFlatD v (fun p => f p * g p) x =
      outgoingFlatD v f x * g x + f x * outgoingFlatD v g x := by
  have h := congrArg (fun A : OutgoingJetPoint →L[ℝ] ℂ => A v)
    (fderiv_fun_mul hf hg)
  simpa [outgoingFlatD, smul_eq_mul, add_comm, mul_comm] using h

private theorem traceRate_second {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ}
    (m : OutgoingLabel) (w : OutgoingJetPoint) {x : OutgoingJetPoint}
    (hx : x ∈ outgoingJetDomain ε κ) :
    HasFDerivAt (fun p => (traceRate P Λ ε κ m w p : ℂ) * Complex.I)
      (Complex.I • Complex.ofRealCLM.comp
        ((-(w.1 * deriv (outgoingTraceRoot P Λ m) (κ + ε * x.1) * ε)) •
          ContinuousLinearMap.fst ℝ ℝ _)) x := by
  let r := fun p : OutgoingJetPoint => κ + ε * p.1
  let R := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  have hr : HasFDerivAt r (ε • R) x := R.hasFDerivAt.const_mul ε |>.const_add κ
  have hμ : DifferentiableAt ℝ (outgoingTraceRoot P Λ m) (r x) :=
    (contDiffAt_outgoing_root_lattice hP Λ m.property (le_of_lt hx) (j := 1)).differentiableAt one_ne_zero
  have h := ((hμ.hasDerivAt.comp_hasFDerivAt x hr).const_mul w.1).const_sub
    ((m.val.1 : ℝ) * w.2.2.1 + (m.val.2 : ℝ) * w.2.2.2)
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp x h).mul_const Complex.I
  change HasFDerivAt (fun p => (traceRate P Λ ε κ m w p : ℂ) * Complex.I) _ x at hd
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro p
  change Complex.I * (↑(-(w.1 * deriv (outgoingTraceRoot P Λ m) (r x) * ε) * p.1) : ℂ) =
    Complex.I * (↑(-(w.1 * (deriv (outgoingTraceRoot P Λ m) (r x) * (ε * p.1)))) : ℂ)
  congr 2
  ring

private theorem traceMode_second {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ}
    (hε : ε ≠ 0) (m : OutgoingLabel) (v w : OutgoingJetPoint) {x : OutgoingJetPoint}
    (hx : x ∈ outgoingJetDomain ε κ) :
    outgoingFlatD v (outgoingFlatD w (traceMode P Λ ε κ m)) x =
      traceMode P Λ ε κ m x *
        (-(traceRate P Λ ε κ m v x : ℂ) * (traceRate P Λ ε κ m w x : ℂ) -
          Complex.I * (ε : ℂ) * (v.1 : ℂ) * (w.1 : ℂ) *
            ((deriv (outgoingTraceRoot P Λ m) (κ + ε * x.1) : ℝ) : ℂ)) := by
  rw [funext (traceMode_direction P Λ hε m w)]
  have hT := ((traceMode_smooth hP Λ ε κ m).contDiffAt
    ((isOpen_outgoingJetDomain ε κ).mem_nhds hx)).differentiableAt (by simp)
  have hR := traceRate_second hP Λ m w hx
  rw [directional_mul hT hR.differentiableAt, traceMode_direction P Λ hε]
  have hD : outgoingFlatD v (fun p => (traceRate P Λ ε κ m w p : ℂ) * Complex.I) x =
      Complex.I * (↑(-(w.1 * deriv (outgoingTraceRoot P Λ m) (κ + ε * x.1) * ε) * v.1) : ℂ) :=
    congrArg (fun A : OutgoingJetPoint →L[ℝ] ℂ => A v) hR.fderiv
  rw [hD]
  push_cast
  linear_combination
    traceMode P Λ ε κ m x * (traceRate P Λ ε κ m v x : ℂ) *
      (traceRate P Λ ε κ m w x : ℂ) * Complex.I_sq

/-- The scaled fast part of the flat linear operator, before division by
`ε²`. The slow spatial derivatives are kept outside this operator. -/
@[expose] def outgoingFlatFastLinear (P Λ : ℕ) (ε κ : ℝ)
    (F : OutgoingJetPoint → ℂ) (p : OutgoingJetPoint) : ℂ :=
  2 * ((κ + ε * p.1 - 1 : ℝ) : ℂ) *
      outgoingFlatD outgoingFlatRadial (outgoingFlatD outgoingFlatRadial F) p +
    2 * outgoingFlatD (outgoingFlatTime P) (outgoingFlatD outgoingFlatRadial F) p +
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatAngular P Λ i)
      (outgoingFlatD (outgoingFlatAngular P Λ i) F) p) / 2

/-- For the actual free phase the scaled fast operator kills the quadratic
symbol and leaves exactly one radial derivative of its root. -/
theorem outgoing_flat_fast_linear_trace_mode
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0)
    (m : OutgoingLabel) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    outgoingFlatFastLinear P Λ ε κ (fun p =>
      outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2) x =
        -(2 * Complex.I * (ε : ℂ) * ((κ + ε * x.1 - 1 : ℝ) : ℂ)) *
          ((deriv (outgoingTraceRoot P Λ m) (κ + ε * x.1) : ℝ) : ℂ) *
          outgoingTraceMode P Λ m ε (κ + ε * x.1) x.2.2 := by
  let r := κ + ε * x.1
  let μ := outgoingTraceRoot P Λ m r
  let n := quadValue m.val / (P : ℝ)
  let k : ℝ × ℝ := ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
  have h0 : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
  have hn : n ≠ 0 := div_ne_zero
    (fun h => m.property (quad_value_injective (h.trans h0.symm))) (Nat.cast_ne_zero.mpr hP.ne')
  have hnull : (outgoingSymbol r n k μ : ℂ) = 0 := by
    exact_mod_cast outgoing_symbol_root_eq_zero k hn (le_of_lt hx)
  have hRad : traceRate P Λ ε κ m outgoingFlatRadial x = -μ := by
    simp [traceRate, outgoingFlatRadial, μ, r]
  have hTime : traceRate P Λ ε κ m (outgoingFlatTime P) x = n := by
    unfold traceRate outgoingFlatTime n quadValue
    dsimp
    ring
  have hAng₀ : traceRate P Λ ε κ m (outgoingFlatAngular P Λ 0) x = k.1 := by
    simp [traceRate, outgoingFlatAngular, k]
    ring
  have hAng₁ : traceRate P Λ ε κ m (outgoingFlatAngular P Λ 1) x = k.2 := by
    simp [traceRate, outgoingFlatAngular, k, show (1 : Fin 2) ≠ 0 by decide]
    ring
  let W := traceMode P Λ ε κ m x
  let dμ := deriv (outgoingTraceRoot P Λ m) r
  change outgoingFlatFastLinear P Λ ε κ (traceMode P Λ ε κ m) x =
    -(2 * Complex.I * (ε : ℂ) * ((r - 1 : ℝ) : ℂ)) * (dμ : ℂ) * W
  unfold outgoingFlatFastLinear
  rw [Fin.sum_univ_two]
  simp only [traceMode_second hP Λ hε m _ _ hx]
  rw [hRad, hTime, hAng₀, hAng₁]
  change 2 * ((r - 1 : ℝ) : ℂ) * (W * (-((-μ : ℝ) : ℂ) * ((-μ : ℝ) : ℂ) -
      Complex.I * (ε : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * (dμ : ℂ))) +
    2 * (W * (-(n : ℂ) * ((-μ : ℝ) : ℂ) -
      Complex.I * (ε : ℂ) * ((0 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * (dμ : ℂ))) +
    (W * (-(k.1 : ℂ) * (k.1 : ℂ) -
      Complex.I * (ε : ℂ) * ((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (dμ : ℂ)) +
     W * (-(k.2 : ℂ) * (k.2 : ℂ) -
      Complex.I * (ε : ℂ) * ((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (dμ : ℂ))) / 2 = _
  unfold outgoingSymbol planarNormSq at hnull
  push_cast at hnull ⊢
  linear_combination W * hnull

/-- A finite jet budget for a pair of flat derivatives after moving-graph
substitution. The two spare derivatives are taken on the flat chart. -/
theorem norm_iteratedFDeriv_outgoing_flatD2_graph_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {ε κ : ℝ} (hε : ε ≠ 0)
    {B : E → ℝ} {y θ : E → ℝ × ℝ} (hB : ∀ p ∈ V, B p < 1)
    {f : OutgoingJetPoint → F} (hf : ContDiffOn ℝ ∞ f (outgoingJetDomain ε κ))
    (v w : OutgoingJetPoint) (n : ℕ) {x : E} (hx : x ∈ V) {A D : ℝ} :
    let Z := outgoingScaledGraph ε κ B y θ
    ContDiffOn ℝ ∞ Z V →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ (i + 2) f (Z x)‖ ≤ A) →
    (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Z x‖ ≤ D ^ i) →
    ‖iteratedFDeriv ℝ n (outgoingFlatD v (outgoingFlatD w f) ∘ Z) x‖ ≤
      (n.factorial : ℝ) * (‖v‖ * (‖w‖ * A)) * D ^ n := by
  intro Z hZ hA hD
  let U := outgoingJetDomain ε κ
  have hU := isOpen_outgoingJetDomain ε κ
  have hmap : MapsTo Z V U := by
    intro p hp
    change κ + ε * (outgoingScaledGraph ε κ B y θ p).1 < 1
    rw [outgoing_scaled_graph_radius hε]
    exact hB p hp
  have hW := smoothD hU hf w
  have hVW := smoothD hU hW v
  have h := norm_iteratedFDerivWithin_comp_le hVW hZ (n := n) (by simp)
    hU.uniqueDiffOn hV.uniqueDiffOn hmap hx
    (C := ‖v‖ * (‖w‖ * A)) (D := D)
  rw [iteratedFDerivWithin_of_isOpen n hV hx] at h
  apply h
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hU (hmap hx)]
    refine (normJetD hU hW (hmap hx) v i).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (normJetD hU hf (hmap hx) w (i + 1)).trans
      (mul_le_mul_of_nonneg_left (hA i hi) (norm_nonneg _))
  · intro i hi hin
    rw [iteratedFDerivWithin_of_isOpen i hV hx]
    exact hD i hi hin

/-- The individually bounded mixed jets of each canonical adjustment trace
control all twice-differentiated normalized free traces on a moving graph.
The bound is uniform in the trace family and in the outgoing scale. -/
theorem exists_uniform_outgoing_canonical_trace_flatD2_graph_le
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ∀ a, ContDiff ℝ ∞ (F a))
    (hper₁ : ∀ a y t, Function.Periodic (fun s => F a (y, s, t)) (2 * Real.pi))
    (hper₂ : ∀ a y s, Function.Periodic (fun t => F a (y, s, t)) (2 * Real.pi))
    {J : ℕ → ℕ → ℝ} (hJ : ∀ j d, 0 ≤ J j d)
    (hb : ∀ a j d y, ∀ r ∈ ({0, d + 8} : Set ℕ), ∀ u ∈ ({0, d + 8} : Set ℕ),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ v : Fin j → ℝ × ℝ, ‖torusTiltAngularJet r u
        (fun α => iteratedFDeriv ℝ j (fun z => (F a (z, α) : ℂ)) y v) θ‖ ≤
          J j d * ∏ i, ‖v i‖)
    (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      ∀ {V : Set E}, IsOpen V → ∀ {B : E → ℝ} {y θ : E → ℝ × ℝ},
      (∀ p ∈ V, B p < 1) →
      let Z := outgoingScaledGraph ε κ B y θ
      let f := fun p : OutgoingJetPoint => outgoingTraceSeries P Λ ε
        (κ + ε * p.1) p.2.2 (outgoingPotentialTraceCoeff (fun α => F a (p.2.1, α)))
      ContDiffOn ℝ ∞ Z V →
      ∀ x ∈ V, (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Z x‖ ≤ D ^ i) →
        ∀ v w : OutgoingJetPoint,
          ‖iteratedFDeriv ℝ n (outgoingFlatD v (outgoingFlatD w f) ∘ Z) x‖ ≤
            C * ‖v‖ * ‖w‖ := by
  choose A hA htrace using
    exists_norm_iteratedFDeriv_outgoing_canonical_trace_scaled_le hP Λ hF hper₁ hper₂ hJ hb
  let K := ∑ i ∈ Finset.range (n + 1), A (i + 2)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hA (i + 2))
  refine ⟨(n.factorial : ℝ) * K * D ^ n, by positivity, ?_⟩
  intro a ε κ hε hε₁ V hV B y θ hB Z f hZ x hx hZj v w
  have hz : Z x ∈ outgoingJetDomain ε κ := by
    change κ + ε * (outgoingScaledGraph ε κ B y θ x).1 < 1
    rw [outgoing_scaled_graph_radius hε]
    exact hB x hx
  have h := norm_iteratedFDeriv_outgoing_flatD2_graph_le hV hε hB
    (htrace 0 a ε κ hε hε₁).1 v w n hx hZ (D := D)
    (A := K) (fun i hi => ((htrace (i + 2) a ε κ hε hε₁).2 (Z x) hz).trans
      (Finset.single_le_sum (fun j _ => hA (j + 2)) (Finset.mem_range_succ_iff.mpr hi))) hZj
  exact h.trans_eq (by ring)

private theorem directional_slowCoeff
    {c : (ℝ × ℝ) → ℂ} (hc : ContDiff ℝ ∞ c)
    (v : OutgoingJetPoint) (hv : v.2.1 = 0) (x : OutgoingJetPoint) :
    outgoingFlatD v (fun p : OutgoingJetPoint => c p.2.1) x = 0 := by
  let Y := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  have hd := ((hc.differentiable (by simp) (Y x)).hasFDerivAt.comp x Y.hasFDerivAt).fderiv
  change fderiv ℝ (c ∘ Y) x v = 0
  rw [hd]
  change fderiv ℝ c (Y x) v.2.1 = 0
  rw [hv, map_zero]

private theorem directional_two_mul_slow
    {U : Set OutgoingJetPoint} (hU : IsOpen U) {f : OutgoingJetPoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {c : (ℝ × ℝ) → ℂ} (hc : ContDiff ℝ ∞ c)
    {v w : OutgoingJetPoint} (hv : v.2.1 = 0) (hw : w.2.1 = 0)
    {x : OutgoingJetPoint} (hx : x ∈ U) :
    outgoingFlatD v (outgoingFlatD w (fun p => f p * c p.2.1)) x =
      outgoingFlatD v (outgoingFlatD w f) x * c x.2.1 := by
  have hc' : ContDiff ℝ ∞ (fun p : OutgoingJetPoint => c p.2.1) :=
    hc.comp contDiff_snd.fst
  have hEq : outgoingFlatD w (fun p => f p * c p.2.1) =ᶠ[nhds x]
      (fun p => outgoingFlatD w f p * c p.2.1) := by
    filter_upwards [hU.mem_nhds hx] with p hp
    rw [directional_mul ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
      (hc'.differentiable (by simp) p), directional_slowCoeff hc w hw p, mul_zero, add_zero]
  rw [show outgoingFlatD v (outgoingFlatD w (fun p => f p * c p.2.1)) x =
    outgoingFlatD v (fun p => outgoingFlatD w f p * c p.2.1) x from
      congrArg (fun A : OutgoingJetPoint →L[ℝ] ℂ => A v) hEq.fderiv.eq_of_nhds]
  rw [directional_mul (((smoothD hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (hc'.differentiable (by simp) x), directional_slowCoeff hc v hv x, mul_zero, add_zero]

/-- The fast flat operator applied to the actual outgoing series gives the
root-derivative series. The slow coefficients remain inside the summation. -/
theorem outgoing_flat_fast_linear_trace_series
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {c : (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ m, ContDiff ℝ ∞ (fun y => c y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hb : ∀ j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c z m) y‖ ≤ M j d m)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    outgoingFlatFastLinear P Λ ε κ (fun p =>
      outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c p.2.1)) x =
        -(2 * Complex.I * (ε : ℂ) * ((κ + ε * x.1 - 1 : ℝ) : ℂ)) *
          ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m)
            (κ + ε * x.1) : ℝ) : ℂ) *
              outgoingTraceMode P Λ m ε (κ + ε * x.1) x.2.2 * c x.2.1 m := by
  let R := outgoingFlatRadial
  let T := outgoingFlatTime P
  let A := outgoingFlatAngular P Λ
  let f := fun m (p : OutgoingJetPoint) => traceMode P Λ ε κ m p * c p.2.1 m
  let dd := fun v w m => outgoingFlatD v (outgoingFlatD w (f m)) x
  let α : ℂ := 2 * ((κ + ε * x.1 - 1 : ℝ) : ℂ)
  let β : ℂ := -(2 * Complex.I * (ε : ℂ) * ((κ + ε * x.1 - 1 : ℝ) : ℂ))
  have H v w := outgoing_trace_series_directional_two_tsum hP Λ hε hε₁ hc hM hb v w hx
  change _ = β * _
  unfold outgoingFlatFastLinear
  rw [Fin.sum_univ_two, (H R R).2, (H T R).2, (H (A 0) (A 0)).2, (H (A 1) (A 1)).2]
  change α * (∑' m, dd R R m) + 2 * (∑' m, dd T R m) +
    ((∑' m, dd (A 0) (A 0) m) + (∑' m, dd (A 1) (A 1) m)) / 2 = β * _
  have hs (v w : OutgoingJetPoint) : Summable (dd v w) := (H v w).1
  rw [← (hs (A 0) (A 0)).tsum_add (hs (A 1) (A 1))]
  simp only [div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right]
  rw [← ((hs R R).mul_left α).tsum_add ((hs T R).mul_left 2),
    ← (((hs R R).mul_left α).add ((hs T R).mul_left 2)).tsum_add
      (((hs (A 0) (A 0)).add (hs (A 1) (A 1))).mul_right (2 : ℂ)⁻¹)]
  apply tsum_congr
  intro m
  have hfast (v w : OutgoingJetPoint) (hv : v.2.1 = 0) (hw : w.2.1 = 0) :
      dd v w m = outgoingFlatD v (outgoingFlatD w (traceMode P Λ ε κ m)) x * c x.2.1 m :=
    directional_two_mul_slow (isOpen_outgoingJetDomain ε κ)
      (traceMode_smooth hP Λ ε κ m) (hc m) hv hw hx
  have hR : R.2.1 = 0 := rfl
  have hT : T.2.1 = 0 := rfl
  have hA (i : Fin 2) : (A i).2.1 = 0 := rfl
  simp only [hfast R R hR hR, hfast T R hT hR,
    hfast (A 0) (A 0) (hA 0) (hA 0), hfast (A 1) (A 1) (hA 1) (hA 1)]
  calc
    _ = outgoingFlatFastLinear P Λ ε κ (traceMode P Λ ε κ m) x * c x.2.1 m := by
      unfold outgoingFlatFastLinear
      rw [Fin.sum_univ_two]
      change _ = (α * _ + 2 * _ + (_ + _) / 2) * _
      ring
    _ = _ := by
      have hm : outgoingFlatFastLinear P Λ ε κ (traceMode P Λ ε κ m) x =
          β * ((deriv (outgoingTraceRoot P Λ m) (κ + ε * x.1) : ℝ) : ℂ) *
            traceMode P Λ ε κ m x :=
        outgoing_flat_fast_linear_trace_mode hP Λ hε m hx
      rw [hm]
      change β * _ * traceMode P Λ ε κ m x * _ = β * (_ * traceMode P Λ ε κ m x * _)
      ring

private theorem incidentPhase_smooth {N Λ : ℕ} (labels : IncidentLabels N Λ) (ε κ : ℝ)
    (i : AngularIndex N) :
    ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint =>
      outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2) (outgoingJetDomain ε κ) := by
  let m : OutgoingLabel := ⟨(labels.q i).1, labels.angular_ne_zero i⟩
  have he : (fun p : OutgoingJetPoint => outgoingAngularPhase N Λ ε i
      (κ + ε * p.1) p.2.2) = fun p => angularPhase m.val (angularOffset N i) p.2.2 -
        (∫ t in (1 : ℝ)..κ + ε * p.1, outgoingTraceRoot labels.P Λ m t) / ε :=
    funext fun p => labels.outgoing_angular_phase_eq ε i (κ + ε * p.1) p.2.2
  rw [he]
  have hi : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint =>
      ∫ t in (1 : ℝ)..κ + ε * p.1, outgoingTraceRoot labels.P Λ m t) (outgoingJetDomain ε κ) :=
    (traceIntegral_smooth labels.P_pos Λ m).comp
      (show ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => κ + ε * p.1) _ by fun_prop)
      (fun _ hp => hp)
  exact (((contDiff_angularPhase m.val (angularOffset N i)).comp contDiff_snd.snd).contDiffOn).sub
    (hi.div_const ε)

/-- The actual finite incident and particular terms are smooth on the strict
outgoing branch, at the transported phases. -/
theorem contDiffOn_outgoing_scaled_incident_and_pair
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1) (ε κ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint =>
      ∑ i : AngularIndex N, outgoingAngularPrimitive N Λ lam i
        (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2))
      (outgoingJetDomain ε κ) ∧
    ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint =>
      outgoingMixedPotential N Λ lam ε (κ + ε * p.1) p.2.1 p.2.2)
      (outgoingJetDomain ε κ) := by
  classical
  let U := outgoingJetDomain ε κ
  let r := fun p : OutgoingJetPoint => κ + ε * p.1
  let y := fun p : OutgoingJetPoint => p.2.1
  let a := fun i (p : OutgoingJetPoint) => outgoingAngularPhase N Λ ε i (r p) p.2.2
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ₀
  let labels := incidentLabels hN₀ hΛ
  have ha i : ContDiffOn ℝ ∞ (a i) U := incidentPhase_smooth labels ε κ i
  have hr : ContDiffOn ℝ ∞ r U := by unfold r; fun_prop
  have hy : ContDiffOn ℝ ∞ y U := contDiff_snd.fst.contDiffOn
  have hU := isOpen_outgoingJetDomain ε κ
  constructor
  · apply ContDiffOn.sum
    intro i _ p hp
    exact ((contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hp)).comp p
      (((hr.prodMk (hy.prodMk (ha i))).contDiffAt (hU.mem_nhds hp)))).contDiffWithinAt
  · let n := angularTemporal N
    let k := angularWaveVector N Λ
    let A := incidentAmplitude N Λ lam
    have hn (i : AngularIndex N) : 0 < n i :=
      zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
    have hk (i : AngularIndex N) : 0 < planarNormSq (k i) := by
      have hrad := (div_pos (pow_pos hΛR 2) (by norm_num : (0 : ℝ) < 32)).trans_le
        (angular_radial_bounds hN₀ (Λ : ℝ) i).1
      exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) (hn i))).mp hrad
    have hA : ContDiff ℝ ∞ A := (contDiff_const.mul hlam).div_const _
    have hdir {i j : AngularIndex N} (hij : i ≠ j) : n j • k i ≠ n i • k j := by
      simpa only [IncidentLabels.outgoingTemporal, IncidentLabels.outgoingWaveVector,
        labels.temporal_eq, labels.wave_vector_eq] using
          labels.outgoing_directions_nonproportional hN₀ hΛ₀ hij
    unfold outgoingMixedPotential
    apply ContDiffOn.div_const
    apply ContDiffOn.sum
    intro ij hij p hp
    have hp₁ := mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange ij.1 (le_of_lt hp)
      (y := y p) (θ := a ij.1 p)
    have hp₂ := mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange ij.2 (le_of_lt hp)
      (y := y p) (θ := a ij.2 p)
    have hbase := contDiffAt_outgoing_pair_correction (le_of_lt hp) (hn ij.1) (hn ij.2)
      (hk ij.1) (hk ij.2) (hdir (Finset.mem_offDiag.mp hij).2.2) hA hA hp₁ hp₂
    exact (hbase.comp p (((hr.prodMk (hy.prodMk ((ha ij.1).prodMk (ha ij.2)))).contDiffAt
      (hU.mem_nhds hp)))).contDiffWithinAt

/-- Both actual adjustments have an exact scaled fast defect on the moving
graph, at every derivative order. Here `j = 1` and `j = 2` correspond to the
cubic and quartic potential terms after the physical factor `ε⁻²`. -/
theorem iteratedFDeriv_outgoing_flat_fast_trace_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {c : (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ m, ContDiff ℝ ∞ (fun y => c y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hb : ∀ j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c z m) y‖ ≤ M j d m)
    {B : E → ℝ} {y θ : E → ℝ × ℝ} {x : E}
    (hB : ContinuousAt B x) (hx : B x < 1) (j n : ℕ) :
    let f := fun p : OutgoingJetPoint =>
      outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c p.2.1)
    let Z := outgoingScaledGraph ε κ B y θ
    iteratedFDeriv ℝ n (fun p => (((ε : ℂ) ^ j * outgoingFlatFastLinear P Λ ε κ f (Z p))).re) x =
      iteratedFDeriv ℝ n (fun p =>
        (((ε : ℂ) ^ (j + 1) * (-(2 * Complex.I * ((B p - 1 : ℝ) : ℂ)))) *
          ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m) (B p) : ℝ) : ℂ) *
            outgoingTraceMode P Λ m ε (B p) (θ p) * c (y p) m).re) x := by
  intro f Z
  have hEq : (fun p => ((ε : ℂ) ^ j * outgoingFlatFastLinear P Λ ε κ f (Z p)).re) =ᶠ[nhds x]
      (fun p => (((ε : ℂ) ^ (j + 1) * (-(2 * Complex.I * ((B p - 1 : ℝ) : ℂ)))) *
        ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m) (B p) : ℝ) : ℂ) *
          outgoingTraceMode P Λ m ε (B p) (θ p) * c (y p) m).re) := by
    filter_upwards [hB (Iio_mem_nhds hx)] with p hp
    have hz : κ + ε * (Z p).1 = B p := outgoing_scaled_graph_radius hε κ B y θ p
    have hmem : Z p ∈ outgoingJetDomain ε κ := by
      change κ + ε * (Z p).1 < 1
      rwa [hz]
    rw [outgoing_flat_fast_linear_trace_series hP Λ hε hε₁ hc hM hb hmem, hz, pow_succ]
    simp only [Z, outgoingScaledGraph]
    congr 1
    ring
  exact (hEq.iteratedFDeriv ℝ n).eq_of_nhds

/-- Smoothness of the full two-adjustment potential on the strict outgoing
branch follows from the individual incident, pair, mean, and trace data. -/
theorem contDiffOn_outgoing_scaled_potential
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1) (κ : ℝ) :
    ContDiffOn ℝ ∞ (outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ)
      (outgoingJetDomain ε κ) := by
  let U := outgoingJetDomain ε κ
  let F := fun a (p : OutgoingJetPoint) =>
    outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c a p.2.1)
  obtain ⟨_, _, htrace⟩ :=
    exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hP Λ hc hM hM₀ hb 0
  have hsF (a : Bool) : ContDiffOn ℝ ∞ (F a) U := (htrace a ε κ hε hε₁).1
  have hre (a : Bool) (j : ℕ) :
      ContDiffOn ℝ ∞ (fun p => (((ε : ℂ) ^ j) * F a p).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul (hsF a))
  obtain ⟨hi, hp⟩ := contDiffOn_outgoing_scaled_incident_and_pair hN hΛ hlam hrange ε κ
  have hr : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => (κ + ε * p.1 - 1) / 2) U := by
    fun_prop
  have hm : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => mean p.2.1) U :=
    (hmean.comp contDiff_snd.fst).contDiffOn
  exact (((((hr.add hm).add (contDiffOn_const.mul hi)).add
    (contDiffOn_const.mul hp)).add (hre false 3)).add (hre true 4))

/-- The scaled residual of the actual potential agrees in every graph jet
with the original flat equation applied to the original potential. -/
theorem iteratedFDeriv_outgoing_approximate_residual_eq_physical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1) (κ : ℝ)
    {B : E → ℝ} {y θ : E → ℝ × ℝ} {x : E}
    (hB : ContinuousAt B x) (hx : B x < 1) (L : OutgoingJetPoint → ℝ) (n : ℕ) :
    let Z := outgoingScaledGraph ε κ B y θ
    let G := fun p : OutgoingJetPoint =>
      outgoingApproximatePotential N P Λ lam mean (c false) (c true) ε p.1 p.2.1 p.2.2
    let R := fun p => 2 * outgoingFlatD outgoingFlatRadial G p
    iteratedFDeriv ℝ n (outgoingFlatPotentialResidual P Λ ε κ
      (L ∘ outgoingPhysicalPoint ε κ)
      (outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ) ∘ Z) x =
      iteratedFDeriv ℝ n (fun p =>
        let q : OutgoingJetPoint := (B p, y p, θ p)
        flatGraphResidual ε (B p) (R q) (outgoingFlatD outgoingFlatRadial R q) (L q)
          (outgoingFlatD (outgoingFlatTime P) R q)
          (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
            (outgoingFlatD (outgoingFlatSpatial P Λ ε i) G) q)) x := by
  intro Z G R
  let U : Set OutgoingJetPoint := {p | p.1 < 1}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
  let I := fun p : OutgoingJetPoint => ((p.1 - κ) / ε, p.2)
  have hI : ContDiff ℝ ∞ I := by unfold I; fun_prop
  have hi (p : OutgoingJetPoint) : κ + ε * (I p).1 = p.1 := by
    change κ + ε * ((p.1 - κ) / ε) = p.1
    field_simp
    ring
  have hmap : MapsTo I U (outgoingJetDomain ε κ) := by
    intro p hp
    change κ + ε * (I p).1 < 1
    rwa [hi]
  have hsG := contDiffOn_outgoing_scaled_potential hN hP hΛ hlam hrange hmean hc hM hM₀ hb hε hε₁ κ
  have hG : ContDiffOn ℝ ∞ G U := by
    have het : G = outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ ∘ I := by
      funext p
      simp only [Function.comp_apply, outgoingScaledPotential, hi]
      rfl
    rw [het]
    exact hsG.comp hI.contDiffOn hmap
  have hEq : (fun p : E => outgoingFlatPotentialResidual P Λ ε κ
      (L ∘ outgoingPhysicalPoint ε κ)
      (outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ) (Z p)) =ᶠ[nhds x]
      (fun p =>
        let q : OutgoingJetPoint := (B p, y p, θ p)
        flatGraphResidual ε (B p) (R q) (outgoingFlatD outgoingFlatRadial R q) (L q)
          (outgoingFlatD (outgoingFlatTime P) R q)
          (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
            (outgoingFlatD (outgoingFlatSpatial P Λ ε i) G) q)) := by
    filter_upwards [hB (Iio_mem_nhds hx)] with p hp
    have he : outgoingPhysicalPoint ε κ (Z p) = (B p, y p, θ p) :=
      Prod.ext (outgoing_scaled_graph_radius hε κ B y θ p) rfl
    have hm : outgoingPhysicalPoint ε κ (Z p) ∈ U := by rw [he]; exact hp
    have hid : outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ =
        G ∘ outgoingPhysicalPoint ε κ := rfl
    rw [hid, outgoing_flat_potential_residual_eq_physical P Λ hε κ hU hG hm, he]
  exact (hEq.iteratedFDeriv ℝ n).eq_of_nhds

private theorem directional_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : OutgoingJetPoint → F} {x : OutgoingJetPoint} (hf : DifferentiableAt ℝ f x)
    (v : OutgoingJetPoint) :
    outgoingFlatD v f x = deriv (fun t : ℝ => f (x + t • v)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : x + (0 : ℝ) • v = x := by simp
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht hx.symm).deriv.symm

private theorem flat_radial_profile_chain
    {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {ε κ : ℝ} (hε : ε ≠ 0) (i : AngularIndex N)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} :
    let r := κ + ε * x.1
    let a := outgoingAngularPhase N Λ ε i r x.2.2
    DifferentiableAt ℝ F (r, x.2.1, a) →
      outgoingFlatD outgoingFlatRadial (fun p =>
        F (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)) x =
        ε * deriv (fun t => F (t, x.2.1, a)) r -
          outgoingAngularRoot N Λ i r * deriv (fun t => F (r, x.2.1, t)) a := by
  intro r a hF
  let Q := ℝ × (ℝ × ℝ) × ℝ
  let q : Q := (r, x.2.1, a)
  let R : Q := (1, 0, 0)
  let A : Q := (0, 0, 1)
  let μ := outgoingAngularRoot N Λ i r
  let J := fun p : OutgoingJetPoint => (κ + ε * p.1, p.2.1,
    outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)
  have ha := incidentPhase_smooth (incidentLabels hN hΛ) ε κ i
  have hJ : DifferentiableAt ℝ J x := by
    have hs : ContDiffOn ℝ ∞ J (outgoingJetDomain ε κ) := by
      apply ContDiffOn.prodMk (by fun_prop)
      exact contDiff_snd.fst.contDiffOn.prodMk ha
    exact (hs.contDiffAt ((isOpen_outgoingJetDomain ε κ).mem_nhds hx)).differentiableAt (by simp)
  change outgoingFlatD outgoingFlatRadial (F ∘ J) x = _
  rw [directional_line (hF.comp x hJ)]
  have ht : HasDerivAt (fun t : ℝ => r + ε * t) ε 0 :=
    (hasDerivAt_const_mul ε).const_add r
  have ha' : HasDerivAt (fun t : ℝ => outgoingAngularPhase N Λ ε i (r + ε * t) x.2.2)
      (-μ) 0 := by
    have hh := (hasDerivAt_outgoingAngularPhase N Λ ε r i x.2.2).comp_of_eq 0 ht
      (by simp : r = r + ε * 0)
    have he : -(μ / ε) * ε = -μ := by field_simp
    change HasDerivAt (fun t : ℝ => outgoingAngularPhase N Λ ε i (r + ε * t) x.2.2)
      (-(μ / ε) * ε) 0 at hh
    rwa [he] at hh
  have hline : HasDerivAt (fun t : ℝ => J (x + t • outgoingFlatRadial))
      (ε • R - μ • A) 0 := by
    have h := HasDerivAt.prodMk ht (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.2.1) ha')
    have he : (fun t : ℝ => J (x + t • outgoingFlatRadial)) = fun t =>
        (r + ε * t, x.2.1, outgoingAngularPhase N Λ ε i (r + ε * t) x.2.2) := by
      funext t
      simp only [J, r, outgoingFlatRadial, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, mul_one, smul_zero, add_zero]
      rw [mul_add, ← add_assoc]
    rw [he]
    have hv : ε • R - μ • A = (ε, 0, -μ) := by
      apply Prod.ext
      · change ε * 1 - μ * 0 = ε
        ring
      · apply Prod.ext
        · change ε • (0 : ℝ × ℝ) - μ • (0 : ℝ × ℝ) = 0
          simp
        · change ε * 0 - μ * 1 = -μ
          ring
    rw [hv]
    exact h
  have hq : J (x + (0 : ℝ) • outgoingFlatRadial) = q := by simp; rfl
  have hder := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hq.symm).deriv
  change deriv (F ∘ fun t => J (x + t • outgoingFlatRadial)) 0 = _
  rw [hder]
  have hR : deriv (fun t => F (t, x.2.1, a)) r = fderiv ℝ F q R :=
    (hF.hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r (x.2.1, a)))).deriv
  have hA : deriv (fun t => F (r, x.2.1, t)) a = fderiv ℝ F q A :=
    (hF.hasFDerivAt.comp_hasDerivAt a
      (HasDerivAt.prodMk (hasDerivAt_const a r)
        (HasDerivAt.prodMk (hasDerivAt_const a x.2.1) (hasDerivAt_id a)))).deriv
  rw [hR, hA, map_sub, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  rfl

/-- The exact scaled radial velocity of one incident potential is its Burgers
wave plus ε times the derivative at fixed incident angle. -/
theorem outgoing_flat_radial_incident
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {ε κ : ℝ} (hε : ε ≠ 0) (i : AngularIndex N)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    let a := outgoingAngularPhase N Λ ε i r x.2.2
    let F := outgoingAngularPrimitive N Λ lam i
    2 * outgoingFlatD outgoingFlatRadial (fun p =>
      F (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)) x =
        outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) (r, x.2.1, a) +
        ε * (2 * deriv (fun t => F (t, x.2.1, a)) r) := by
  intro r a F
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hF : DifferentiableAt ℝ F (r, x.2.1, a) :=
    (contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx)).differentiableAt
      (by simp)
  rw [flat_radial_profile_chain hN₀ hΛ hε i hx hF,
    ← mul_deriv_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx)]
  change 2 * (ε * _ - outgoingAngularRoot N Λ i r * _) =
    (-2 * outgoingAngularRoot N Λ i r) * _ + ε * (2 * _)
  ring

/-- Expanding the square of a flat spatial derivative gives the angular
square, the two angular–slow terms, and the slow square. -/
theorem outgoing_flatD_spatial_square
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set OutgoingJetPoint} (hU : IsOpen U)
    {f : OutgoingJetPoint → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : OutgoingJetPoint} (hx : x ∈ U) (v w : OutgoingJetPoint) (ε : ℝ) :
    outgoingFlatD (v + ε • w) (outgoingFlatD (v + ε • w) f) x =
      outgoingFlatD v (outgoingFlatD v f) x +
        ε • (outgoingFlatD v (outgoingFlatD w f) x + outgoingFlatD w (outgoingFlatD v f) x) +
        ε ^ 2 • outgoingFlatD w (outgoingFlatD w f) x := by
  have hEq : outgoingFlatD (v + ε • w) f =
      (fun p => outgoingFlatD v f p + ε • outgoingFlatD w f p) := by
    funext p
    exact ((fderiv ℝ f p).map_add v (ε • w)).trans (by rw [ContinuousLinearMap.map_smul]; rfl)
  have hv := ((smoothD hU hf v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hw := ((smoothD hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  conv_lhs => rw [hEq]
  change (fderiv ℝ (fun p => outgoingFlatD v f p + (ε • outgoingFlatD w f) p) x)
    (v + ε • w) = _
  rw [fderiv_fun_add hv (hw.const_smul ε), fderiv_const_smul hw ε]
  have hEval :
      (fderiv ℝ (outgoingFlatD v f) x +
        ε • fderiv ℝ (outgoingFlatD w f) x) (v + ε • w) =
      fderiv ℝ (outgoingFlatD v f) x (v + ε • w) +
        ε • fderiv ℝ (outgoingFlatD w f) x (v + ε • w) := rfl
  rw [hEval, map_add, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  simp only [smul_add, smul_smul, pow_two, outgoingFlatD]
  abel

/-- The mixed and slow parts of the flat angular square, with one power of ε
already factored out. -/
@[expose] def outgoingFlatSlowCorrection (P Λ : ℕ) (ε : ℝ)
    (f : OutgoingJetPoint → ℂ) (p : OutgoingJetPoint) : ℂ :=
  (∑ i : Fin 2,
    let v := outgoingFlatAngular P Λ i
    let w := outgoingFlatSlow i
    outgoingFlatD v (outgoingFlatD w f) p + outgoingFlatD w (outgoingFlatD v f) p +
      (ε : ℂ) * outgoingFlatD w (outgoingFlatD w f) p) / 2

/-- The unscaled angular square in the flat equation has an exact slow
correction, expressed solely in derivatives of the given potential. -/
theorem outgoing_flat_spatial_sum_eq_fast_add_slow
    (P Λ : ℕ) (ε : ℝ) {U : Set OutgoingJetPoint} (hU : IsOpen U)
    {f : OutgoingJetPoint → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {x : OutgoingJetPoint} (hx : x ∈ U) :
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
      (outgoingFlatD (outgoingFlatSpatial P Λ ε i) f) x) / 2 =
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatAngular P Λ i)
      (outgoingFlatD (outgoingFlatAngular P Λ i) f) x) / 2 +
      (ε : ℂ) * outgoingFlatSlowCorrection P Λ ε f x := by
  unfold outgoingFlatSlowCorrection outgoingFlatSpatial
  simp only [outgoing_flatD_spatial_square hU hf hx, Fin.sum_univ_two, Complex.real_smul]
  push_cast
  ring

/-- The full linear flat equation on a normalized free trace splits into the
root defect and the slow correction, both with a common factor of ε in the
scaled operator. -/
theorem outgoing_flat_linear_trace_series
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {c : (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ m, ContDiff ℝ ∞ (fun y => c y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c z m) y‖ ≤ M j d m)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let f := fun p : OutgoingJetPoint =>
      outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c p.2.1)
    2 * ((κ + ε * x.1 - 1 : ℝ) : ℂ) *
      outgoingFlatD outgoingFlatRadial (outgoingFlatD outgoingFlatRadial f) x +
    2 * outgoingFlatD (outgoingFlatTime P) (outgoingFlatD outgoingFlatRadial f) x +
    (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
      (outgoingFlatD (outgoingFlatSpatial P Λ ε i) f) x) / 2 =
      (ε : ℂ) * (outgoingFlatSlowCorrection P Λ ε f x -
        2 * Complex.I * ((κ + ε * x.1 - 1 : ℝ) : ℂ) *
          ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m)
            (κ + ε * x.1) : ℝ) : ℂ) *
              outgoingTraceMode P Λ m ε (κ + ε * x.1) x.2.2 * c x.2.1 m) := by
  intro f
  let a := fun (_ : Unit) => c
  obtain ⟨_, _, hf⟩ := exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hP Λ
    (c := a) (fun _ => hc) hM hM₀ (fun _ => hb) 0
  rw [outgoing_flat_spatial_sum_eq_fast_add_slow P Λ ε
    (isOpen_outgoingJetDomain ε κ) (hf () ε κ hε hε₁).1 hx, ← add_assoc]
  change outgoingFlatFastLinear P Λ ε κ f x + _ = _
  rw [outgoing_flat_fast_linear_trace_series hP Λ hε hε₁ hc hM hb hx]
  ring

private theorem directional_add_real {f g : OutgoingJetPoint → ℝ} {x : OutgoingJetPoint}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : OutgoingJetPoint) :
    outgoingFlatD v (fun p => f p + g p) x = outgoingFlatD v f x + outgoingFlatD v g x :=
  congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) (fderiv_fun_add hf hg)

private theorem directional_const_mul_real {f : OutgoingJetPoint → ℝ} {x : OutgoingJetPoint}
    (hf : DifferentiableAt ℝ f x) (b : ℝ) (v : OutgoingJetPoint) :
    outgoingFlatD v (fun p => b * f p) x = b * outgoingFlatD v f x :=
  congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) (fderiv_const_smul hf b)

/-- The normalized correction to the leading outgoing velocity, obtained
from the fixed-angle incident radial derivatives, the particular potential,
and both free traces at their transported phases. -/
@[expose] def outgoingFlatVelocityCorrection (N P Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ) (ε κ : ℝ) (x : OutgoingJetPoint) : ℝ :=
  let r := κ + ε * x.1
  let a := fun i => outgoingAngularPhase N Λ ε i r x.2.2
  let T := fun c (p : OutgoingJetPoint) =>
    (outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c p.2.1)).re
  2 * ((∑ i : AngularIndex N,
      deriv (fun t => outgoingAngularPrimitive N Λ lam i (t, x.2.1, a i)) r) +
    outgoingFlatD outgoingFlatRadial (fun p => outgoingMixedPotential N Λ lam ε
      (κ + ε * p.1) p.2.1 p.2.2) x +
    outgoingFlatD outgoingFlatRadial (T c₁) x +
    ε * outgoingFlatD outgoingFlatRadial (T c₂) x)

/-- The velocity of the full two-adjustment potential has the exact
normalization used in the flat residual expansion. -/
theorem outgoing_scaled_potential_velocity
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    (2 / ε) * outgoingFlatD outgoingFlatRadial
      (outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ) x =
      1 + ε * qOut N Λ lam ε (κ + ε * x.1) x.2.1 x.2.2 +
        ε ^ 2 * outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε κ x := by
  let F := fun i (p : OutgoingJetPoint) => outgoingAngularPrimitive N Λ lam i
    (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)
  let G := fun p : OutgoingJetPoint => outgoingMixedPotential N Λ lam ε
    (κ + ε * p.1) p.2.1 p.2.2
  let T := fun a (p : OutgoingJetPoint) =>
    (outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c a p.2.1)).re
  let b := fun p : OutgoingJetPoint => (κ + ε * p.1 - 1) / 2
  let μ := fun p : OutgoingJetPoint => mean p.2.1
  let v := outgoingFlatRadial
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hU := (isOpen_outgoingJetDomain ε κ).mem_nhds hx
  have hF (i : AngularIndex N) : DifferentiableAt ℝ (F i) x := by
    let a := fun p : OutgoingJetPoint => outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2
    have ha := incidentPhase_smooth (incidentLabels hN₀ hΛ) ε κ i
    have hj : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => (κ + ε * p.1, p.2.1, a p))
        (outgoingJetDomain ε κ) :=
      ContDiffOn.prodMk (by fun_prop) (contDiff_snd.fst.contDiffOn.prodMk ha)
    exact ((contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx)).comp x
      (hj.contDiffAt hU)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G x :=
    (((contDiffOn_outgoing_scaled_incident_and_pair hN hΛ hlam hrange ε κ).2).contDiffAt hU)
      |>.differentiableAt (by simp)
  obtain ⟨_, _, htrace⟩ :=
    exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hP Λ hc hM hM₀ hb 0
  have hT (a : Bool) : DifferentiableAt ℝ (T a) x :=
    ((Complex.reCLM.contDiff.comp_contDiffOn ((htrace a ε κ hε hε₁).1)).contDiffAt hU)
      |>.differentiableAt (by simp)
  have hb' : DifferentiableAt ℝ b x := by unfold b; fun_prop
  have hm : DifferentiableAt ℝ μ x := (hmean.comp contDiff_snd.fst).differentiable (by simp) x
  have hDb : outgoingFlatD v b x = ε / 2 := by
    rw [directional_line hb' v]
    have he : (fun t : ℝ => b (x + t • v)) =
        fun t => ((κ + ε * x.1) + ε * t - 1) / 2 := by
      funext t
      change (κ + ε * (x.1 + t * 1) - 1) / 2 = _
      ring
    rw [he]
    exact ((((hasDerivAt_const_mul (x := (0 : ℝ)) ε).const_add
      (κ + ε * x.1)).sub_const 1).div_const 2).deriv
  have hDm : outgoingFlatD v μ x = 0 := by
    let Y := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
    have hd := ((hmean.differentiable (by simp) (Y x)).hasFDerivAt.comp x Y.hasFDerivAt).fderiv
    change (fderiv ℝ (mean ∘ Y) x) v = 0
    rw [hd]
    change fderiv ℝ mean (Y x) 0 = 0
    exact map_zero _
  have hFsum : outgoingFlatD v (fun p => ∑ i : AngularIndex N, F i p) x =
      ∑ i : AngularIndex N, outgoingFlatD v (F i) x := by
    classical
    change (fderiv ℝ (fun p => ∑ i : AngularIndex N, F i p) x) v = _
    rw [fderiv_fun_sum (fun i _ => hF i)]
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ v) _ _
  have hpot : outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ =
      fun p => b p + μ p + ε ^ 2 * (∑ i : AngularIndex N, F i p) +
        ε ^ 3 * G p + ε ^ 3 * T false p + ε ^ 4 * T true p := by
    funext p
    unfold outgoingScaledPotential outgoingApproximatePotential
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hpot]
  have hS : DifferentiableAt ℝ (fun p => ∑ i : AngularIndex N, F i p) x :=
    DifferentiableAt.fun_sum (fun i _ => hF i)
  have h₂ := (hb'.fun_add hm).fun_add (hS.const_mul (ε ^ 2))
  have h₃ := h₂.fun_add (hG.const_mul (ε ^ 3))
  have h₄ := h₃.fun_add ((hT false).const_mul (ε ^ 3))
  rw [directional_add_real h₄ ((hT true).const_mul (ε ^ 4)) v,
    directional_add_real h₃ ((hT false).const_mul (ε ^ 3)) v,
    directional_add_real h₂ (hG.const_mul (ε ^ 3)) v,
    directional_add_real (hb'.fun_add hm) (hS.const_mul (ε ^ 2)) v,
    directional_add_real hb' hm v,
    directional_const_mul_real hS, directional_const_mul_real hG,
    directional_const_mul_real (hT false), directional_const_mul_real (hT true),
    hDb, hDm, hFsum]
  let I := ∑ i : AngularIndex N, outgoingFlatD v (F i) x
  let J := ∑ i : AngularIndex N, deriv (fun t => outgoingAngularPrimitive N Λ lam i
    (t, x.2.1, outgoingAngularPhase N Λ ε i (κ + ε * x.1) x.2.2)) (κ + ε * x.1)
  let q := qOut N Λ lam ε (κ + ε * x.1) x.2.1 x.2.2
  have hsum' := Finset.sum_congr (s₁ := (Finset.univ : Finset (AngularIndex N))) rfl
    (fun i _ => outgoing_flat_radial_incident hN hΛ hlam hrange hε i hx)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum'
  have hsum : 2 * I = q + ε * (2 * J) := hsum'
  let gb := outgoingFlatD v G x
  let t₁ := outgoingFlatD v (T false) x
  let t₂ := outgoingFlatD v (T true) x
  change (2 / ε) * (ε / 2 + 0 + ε ^ 2 * I + ε ^ 3 * gb + ε ^ 3 * t₁ + ε ^ 4 * t₂) =
    1 + ε * q + ε ^ 2 * (2 * (J + gb + t₁ + ε * t₂))
  calc
    _ = 1 + ε * (2 * I) + ε ^ 2 * (2 * (gb + t₁ + ε * t₂)) := by
      field_simp
      ring
    _ = _ := by rw [hsum]; ring

/-- The normalized fast defect inherits uniform mixed jets from the individual
canonical potential trace jets. The bounds hold for both trace adjustments as
members of the same family. -/
theorem exists_norm_iteratedFDeriv_outgoing_canonical_root_defect_le
    {ι : Type*} {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ∀ a, ContDiff ℝ ∞ (F a))
    (hper₁ : ∀ a y t, Function.Periodic (fun s => F a (y, s, t)) (2 * Real.pi))
    (hper₂ : ∀ a y s, Function.Periodic (fun t => F a (y, s, t)) (2 * Real.pi))
    {B : ℕ → ℕ → ℝ} (hB : ∀ j d, 0 ≤ B j d)
    (hb : ∀ a j d y, ∀ r ∈ ({0, d + 8} : Set ℕ), ∀ u ∈ ({0, d + 8} : Set ℕ),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ v : Fin j → ℝ × ℝ, ‖torusTiltAngularJet r u
        (fun α => iteratedFDeriv ℝ j (fun z => (F a (z, α) : ℂ)) y v) θ‖ ≤
          B j d * ∏ i, ‖v i‖) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      let f := fun p : OutgoingJetPoint =>
        ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m)
          (κ + ε * p.1) : ℝ) : ℂ) * outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2 *
            outgoingPotentialTraceCoeff (fun θ => F a (p.2.1, θ)) m
      ContDiffOn ℝ ∞ f (outgoingJetDomain ε κ) ∧
        ∀ x ∈ outgoingJetDomain ε κ, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  let c := fun a y => outgoingPotentialTraceCoeff (fun θ => F a (y, θ))
  let M := fun j d (m : OutgoingLabel) =>
    ((2 : ℝ) ^ (3 * (d + 8)) * B j d) * (1 + quadHeight m.val)⁻¹ ^ 8
  have hc (a : ι) (m : OutgoingLabel) : ContDiff ℝ ∞ (fun y => c a y m) :=
    contDiff_torusTiltCoeff (Complex.ofRealCLM.contDiff.comp (hF a)) m.val
  have hM (j d : ℕ) : Summable (M j d) := by
    let J : OutgoingLabel → WaveLattice := fun m => (m.val, 0)
    have hJ : Function.Injective J := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    have hs := (summable_inv_lattice_weight_pow_eight.comp_injective hJ).mul_left
      ((2 : ℝ) ^ (3 * (d + 8)) * B j d)
    simpa only [M, Function.comp_def, J, latticeWeight, quad_height_zero, add_zero] using hs
  have hM₀ (j d : ℕ) (m : OutgoingLabel) : 0 ≤ M j d m := by
    exact mul_nonneg (mul_nonneg (by positivity) (hB j d))
      (pow_nonneg (inv_nonneg.mpr (by unfold quadHeight; positivity)) _)
  exact exists_norm_iteratedFDeriv_outgoing_trace_root_deriv_series_scaled_le hP Λ hc hM hM₀
    (fun a j d m y => (outgoing_potential_trace_coeff_jet_majorant (hF a)
      (hper₁ a) (hper₂ a) j d (hB j d) (hb a j d)).2 m y)

private theorem outgoing_wave_smooth
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ≤ 1) (i : AngularIndex N) (y : ℝ × ℝ) (a : ℝ) :
    ContDiffAt ℝ ∞ (outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)) (r, y, a) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := (contDiff_const.mul hlam).div_const _
  have hp := mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange i hr (y := y) (θ := a)
  exact contDiffAt_outgoingIncidentWave hn.ne' hA ((interior_subset hp).2 a)

/-- The leading radial derivative of the velocity consists of the evaluated
Burgers phase rates; its ε correction consists of fixed-angle radial rates. -/
theorem outgoing_flat_radial_wave_sum
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {ε κ : ℝ} (hε : ε ≠ 0) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    let a := fun i => outgoingAngularPhase N Λ ε i r x.2.2
    let q := fun (i : AngularIndex N) => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)
    outgoingFlatD outgoingFlatRadial (fun p => qOut N Λ lam ε (κ + ε * p.1) p.2.1 p.2.2) x =
      (∑ i : AngularIndex N, -(outgoingAngularRoot N Λ i r *
        deriv (fun t => q i (r, x.2.1, t)) (a i))) +
        ε * (∑ i : AngularIndex N, deriv (fun t => q i (t, x.2.1, a i)) r) := by
  intro r a q
  let F := fun i (p : OutgoingJetPoint) =>
    q i (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hU := (isOpen_outgoingJetDomain ε κ).mem_nhds hx
  have hq (i : AngularIndex N) : DifferentiableAt ℝ (q i) (r, x.2.1, a i) :=
    (outgoing_wave_smooth hN hΛ hlam hrange (le_of_lt hx) i x.2.1 (a i)).differentiableAt (by simp)
  have hF (i : AngularIndex N) : DifferentiableAt ℝ (F i) x := by
    have ha := incidentPhase_smooth (incidentLabels hN₀ hΛ) ε κ i
    have hj : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => (κ + ε * p.1, p.2.1,
        outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)) (outgoingJetDomain ε κ) :=
      ContDiffOn.prodMk (by fun_prop) (contDiff_snd.fst.contDiffOn.prodMk ha)
    exact (hq i).comp x ((hj.contDiffAt hU).differentiableAt (by simp))
  have hsum : outgoingFlatD outgoingFlatRadial (fun p => ∑ i : AngularIndex N, F i p) x =
      ∑ i : AngularIndex N, outgoingFlatD outgoingFlatRadial (F i) x := by
    classical
    change (fderiv ℝ (fun p => ∑ i : AngularIndex N, F i p) x) outgoingFlatRadial = _
    rw [fderiv_fun_sum (fun i _ => hF i)]
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ outgoingFlatRadial) _ _
  change outgoingFlatD outgoingFlatRadial (fun p => ∑ i : AngularIndex N, F i p) x = _
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := flat_radial_profile_chain hN₀ hΛ hε i hx (hq i)
  change outgoingFlatD outgoingFlatRadial (F i) x = _ at he
  rw [he]
  ring

/-- The physical acceleration of the outgoing approximate velocity has the
leading Burgers phase derivative and the exact normal correction. -/
theorem outgoing_scaled_potential_velocity_radial
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    let a := fun i => outgoingAngularPhase N Λ ε i r x.2.2
    let q := fun (i : AngularIndex N) => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)
    let u := outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε κ
    let R := fun p => (2 / ε) * outgoingFlatD outgoingFlatRadial
      (outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ) p
    outgoingFlatD outgoingFlatRadial R x / ε =
      (∑ i : AngularIndex N, -(outgoingAngularRoot N Λ i r *
        deriv (fun t => q i (r, x.2.1, t)) (a i))) +
        ε * ((∑ i : AngularIndex N, deriv (fun t => q i (t, x.2.1, a i)) r) +
          outgoingFlatD outgoingFlatRadial u x) := by
  intro r a q u R
  let Q := fun p : OutgoingJetPoint => qOut N Λ lam ε (κ + ε * p.1) p.2.1 p.2.2
  let v := outgoingFlatRadial
  have hU := isOpen_outgoingJetDomain ε κ
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hQ : ContDiffAt ℝ ∞ Q x := by
    unfold Q qOut
    apply ContDiffAt.sum
    intro i _
    have ha := incidentPhase_smooth (incidentLabels hN₀ hΛ) ε κ i
    have hj : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => (κ + ε * p.1, p.2.1,
        outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)) (outgoingJetDomain ε κ) :=
      ContDiffOn.prodMk (by fun_prop) (contDiff_snd.fst.contDiffOn.prodMk ha)
    exact (outgoing_wave_smooth hN hΛ hlam hrange (le_of_lt hx) i x.2.1 (a i)).comp x
      (hj.contDiffAt (hU.mem_nhds hx))
  have hR : ContDiffAt ℝ ∞ R x :=
    ((contDiffOn_const.mul (smoothD hU
      (contDiffOn_outgoing_scaled_potential hN hP hΛ hlam hrange hmean hc hM hM₀ hb hε hε₁ κ)
      outgoingFlatRadial)).contDiffAt (hU.mem_nhds hx))
  have hEq : R =ᶠ[nhds x] (fun p => 1 + ε * Q p + ε ^ 2 * u p) := by
    filter_upwards [hU.mem_nhds hx] with p hp
    exact outgoing_scaled_potential_velocity hN hP hΛ hlam hrange hmean hc hM hM₀ hb hε hε₁ hp
  have hu : DifferentiableAt ℝ u x := by
    have he : u =ᶠ[nhds x] (fun p => (R p - 1 - ε * Q p) / ε ^ 2) := by
      filter_upwards [hEq] with p hp
      rw [hp]
      field_simp
      ring
    have hs : ContDiffAt ℝ ∞ (fun p => (R p - 1 - ε * Q p) / ε ^ 2) x := by fun_prop
    exact (hs.differentiableAt (by simp)).congr_of_eventuallyEq he
  have hD : outgoingFlatD v R x = outgoingFlatD v (fun p => 1 + ε * Q p + ε ^ 2 * u p) x :=
    congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) hEq.fderiv.eq_of_nhds
  rw [hD, directional_add_real
    (((hQ.differentiableAt (by simp)).const_mul ε).const_add 1) (hu.const_mul (ε ^ 2))]
  have hD₀ : outgoingFlatD v (fun p => 1 + ε * Q p) x = ε * outgoingFlatD v Q x := by
    unfold outgoingFlatD
    rw [fderiv_const_add]
    exact directional_const_mul_real (hQ.differentiableAt (by simp)) ε v
  rw [hD₀, directional_const_mul_real hu]
  have hz := outgoing_flat_radial_wave_sum hN hΛ hlam hrange hε hx
  change outgoingFlatD v Q x = _ at hz
  rw [hz]
  field_simp
  dsimp only [r, q, a, v]
  ring

/-- Evaluation of an incident profile uses physical radius, slow position,
and the transported incident phase. -/
@[expose] def outgoingIncidentPoint (N Λ : ℕ) (ε κ : ℝ) (i : AngularIndex N)
    (p : OutgoingJetPoint) : ℝ × (ℝ × ℝ) × ℝ :=
  (κ + ε * p.1, p.2.1, outgoingAngularPhase N Λ ε i (κ + ε * p.1) p.2.2)

private noncomputable def incidentHorizontal (N : ℕ) (i : AngularIndex N)
    (v : OutgoingJetPoint) : ℝ × (ℝ × ℝ) × ℝ :=
  (0, v.2.1, ((angularLabel N i).1 : ℝ) * v.2.2.1 +
    ((angularLabel N i).2 : ℝ) * v.2.2.2)

private theorem incidentPoint_add_horizontal (N Λ : ℕ) (ε κ : ℝ) (i : AngularIndex N)
    (x v : OutgoingJetPoint) (hv : v.1 = 0) (t : ℝ) :
    outgoingIncidentPoint N Λ ε κ i (x + t • v) =
      outgoingIncidentPoint N Λ ε κ i x + t • incidentHorizontal N i v := by
  unfold outgoingIncidentPoint
  have hr : (x + t • v).1 = x.1 := by
    change x.1 + t * v.1 = x.1
    rw [hv, mul_zero, add_zero]
  rw [hr]
  apply Prod.ext
  · change κ + ε * x.1 = κ + ε * x.1 + t * 0
    rw [mul_zero, add_zero]
  · apply Prod.ext
    · rfl
    · unfold outgoingAngularPhase angularPhase incidentHorizontal
      change ((angularLabel N i).1 : ℝ) * (x.2.2.1 + t * v.2.2.1) +
          ((angularLabel N i).2 : ℝ) * (x.2.2.2 + t * v.2.2.2) + angularOffset N i - _ =
        (_ + _ + angularOffset N i - _) + t * (_ + _)
      ring

private theorem incidentPoint_smooth {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (ε κ : ℝ) (i : AngularIndex N) :
    ContDiffOn ℝ ∞ (outgoingIncidentPoint N Λ ε κ i) (outgoingJetDomain ε κ) := by
  unfold outgoingIncidentPoint
  exact ContDiffOn.prodMk (by fun_prop)
    (contDiff_snd.fst.contDiffOn.prodMk (incidentPhase_smooth (incidentLabels hN hΛ) ε κ i))

private theorem flat_incident_horizontal_chain
    {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {ε κ : ℝ} (i : AngularIndex N) {x v : OutgoingJetPoint}
    (hx : x ∈ outgoingJetDomain ε κ) (hv : v.1 = 0)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (outgoingIncidentPoint N Λ ε κ i x)) :
    outgoingFlatD v (F ∘ outgoingIncidentPoint N Λ ε κ i) x =
      fderiv ℝ F (outgoingIncidentPoint N Λ ε κ i x) (incidentHorizontal N i v) := by
  let p := outgoingIncidentPoint N Λ ε κ i x
  let w := incidentHorizontal N i v
  have hi := ((incidentPoint_smooth hN hΛ ε κ i).contDiffAt
    ((isOpen_outgoingJetDomain ε κ).mem_nhds hx)).differentiableAt (by simp)
  rw [directional_line (hF.comp x hi)]
  simp only [Function.comp_apply, incidentPoint_add_horizontal N Λ ε κ i x v hv]
  change deriv (F ∘ fun t : ℝ => p + t • w) 0 = _
  have ht : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (show p = p + (0 : ℝ) • w by simp)).deriv

private theorem flat_incident_horizontal_two_chain
    {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {ε κ : ℝ} (i : AngularIndex N) {x v w : OutgoingJetPoint}
    (hx : x ∈ outgoingJetDomain ε κ) (hv : v.1 = 0) (hw : w.1 = 0)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiffAt ℝ ∞ F (outgoingIncidentPoint N Λ ε κ i x)) :
    outgoingFlatD v (outgoingFlatD w (F ∘ outgoingIncidentPoint N Λ ε κ i)) x =
      fderiv ℝ (fun p => fderiv ℝ F p (incidentHorizontal N i w))
        (outgoingIncidentPoint N Λ ε κ i x) (incidentHorizontal N i v) := by
  let J := outgoingIncidentPoint N Λ ε κ i
  have hJ := (incidentPoint_smooth hN hΛ ε κ i).contDiffAt
    ((isOpen_outgoingJetDomain ε κ).mem_nhds hx)
  let H := fun p => fderiv ℝ F p (incidentHorizontal N i w)
  have hEq : outgoingFlatD w (F ∘ J) =ᶠ[nhds x] H ∘ J := by
    filter_upwards [(isOpen_outgoingJetDomain ε κ).mem_nhds hx,
      hJ.continuousAt.preimage_mem_nhds
        ((hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with p hp hFp
    change ContDiffAt ℝ 2 F (J p) at hFp
    exact flat_incident_horizontal_chain hN hΛ i hp hw (hFp.differentiableAt (by norm_num))
  have hH : ContDiffAt ℝ ∞ H (J x) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have he : outgoingFlatD v (outgoingFlatD w (F ∘ J)) x = outgoingFlatD v (H ∘ J) x :=
    congrArg (fun A : OutgoingJetPoint →L[ℝ] ℝ => A v) hEq.fderiv.eq_of_nhds
  rw [he]
  exact flat_incident_horizontal_chain hN hΛ i hx hv (hH.differentiableAt (by simp))

private theorem fderiv_incident_angle {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {r a : ℝ} {y : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (r, y, a)) :
    fderiv ℝ F (r, y, a) (0, 0, 1) = deriv (fun t => F (r, y, t)) a :=
  (hF.hasFDerivAt.comp_hasDerivAt a
    (HasDerivAt.prodMk (hasDerivAt_const a r)
      (HasDerivAt.prodMk (hasDerivAt_const a y) (hasDerivAt_id a)))).deriv.symm

private theorem fderiv_incident_angle_two {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    {r a : ℝ} {y : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ F (r, y, a)) :
    fderiv ℝ (fun p => fderiv ℝ F p (0, 0, 1)) (r, y, a) (0, 0, 1) =
      deriv (deriv (fun t => F (r, y, t))) a := by
  let H := fun p => fderiv ℝ F p (0, 0, 1)
  have hH : ContDiffAt ℝ ∞ H (r, y, a) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [fderiv_incident_angle (hH.differentiableAt (by simp))]
  have hS : ContinuousAt (fun t => (r, y, t)) a := by fun_prop
  have hEq : (fun t => H (r, y, t)) =ᶠ[nhds a] deriv (fun t => F (r, y, t)) := by
    have he := (hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hS.preimage_mem_nhds he] with t ht
    change ContDiffAt ℝ 2 F (r, y, t) at ht
    exact fderiv_incident_angle (ht.differentiableAt (by norm_num))
  exact hEq.deriv_eq

private theorem incidentHorizontal_time (N : ℕ) (i : AngularIndex N) :
    incidentHorizontal N i (outgoingFlatTime (10 * N)) =
      angularTemporal N i • ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by
  rw [angular_temporal_eq_quad_value_div]
  unfold incidentHorizontal outgoingFlatTime quadValue
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  apply Prod.ext
  · change (0 : ℝ) = _ * 0
    rw [mul_zero]
  · apply Prod.ext
    · change (0 : ℝ × ℝ) = _ • (0 : ℝ × ℝ)
      rw [smul_zero]
    · change _ = _ * (1 : ℝ)
      ring

private theorem incidentHorizontal_angular (N Λ : ℕ) (i : AngularIndex N) (j : Fin 2) :
    incidentHorizontal N i (outgoingFlatAngular (10 * N) Λ j) =
      (if j = 0 then (angularWaveVector N Λ i).1 else (angularWaveVector N Λ i).2) •
        ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by
  rw [angular_wave_vector_eq_label_div]
  fin_cases j <;>
    simp [incidentHorizontal, outgoingFlatAngular, Prod.smul_mk, smul_eq_mul,
      mul_comm, mul_div_assoc]

/-- The principal flat symbol applied to the actual finite incident field.
Here the velocity and acceleration contributions use the corresponding
Burgers waves at the true outgoing phases. -/
theorem outgoing_incident_principal_from_flat_derivatives
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (ε κ : ℝ) (i : AngularIndex N) {x : OutgoingJetPoint}
    (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    let a := outgoingAngularPhase N Λ ε i r x.2.2
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let μ := outgoingAngularRoot N Λ i r
    let q := outgoingIncidentWave n k (incidentAmplitude N Λ lam)
    let F := outgoingAngularPrimitive N Λ lam i
    let J := outgoingIncidentPoint N Λ ε κ i
    outgoingFlatD (outgoingFlatTime (10 * N)) (q ∘ J) x -
      (r - 1) * μ * deriv (fun t => q (r, x.2.1, t)) a +
      (∑ j : Fin 2, outgoingFlatD (outgoingFlatAngular (10 * N) Λ j)
        (outgoingFlatD (outgoingFlatAngular (10 * N) Λ j) (F ∘ J)) x) / 2 =
      2 * (((r - 1) * μ ^ 2 - n * μ + planarNormSq k / 4) *
        deriv (deriv (fun t => F (r, x.2.1, t))) a) := by
  intro r a n k μ q F J
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hq := outgoing_wave_smooth hN hΛ hlam hrange (le_of_lt hx) i x.2.1 a
  have hF := contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx)
    (y := x.2.1) (θ := a)
  let D := deriv (deriv (fun t => F (r, x.2.1, t))) a
  have hφ : deriv (fun t => q (r, x.2.1, t)) a = -(2 * μ) * D := by
    have he : (fun t => q (r, x.2.1, t)) =
        fun t => (-2 * μ) * deriv (fun s => F (r, x.2.1, s)) t := by
      funext t
      exact (mul_deriv_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx)).symm
    have hd : DifferentiableAt ℝ (deriv (fun t => F (r, x.2.1, t))) a := by
      have hslice : ContDiffAt ℝ ∞ (fun t => F (r, x.2.1, t)) a :=
        hF.comp a (by fun_prop)
      exact (hslice.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [he, deriv_const_mul _ hd]
    change (-2 * μ) * D = _
    ring
  have ht : outgoingFlatD (outgoingFlatTime (10 * N)) (q ∘ J) x =
      n * deriv (fun t => q (r, x.2.1, t)) a := by
    rw [show outgoingFlatD (outgoingFlatTime (10 * N)) (q ∘ J) x = _ from
      flat_incident_horizontal_chain hN₀ hΛ i hx rfl (hq.differentiableAt (by simp)),
      incidentHorizontal_time, ContinuousLinearMap.map_smul, smul_eq_mul]
    change n * fderiv ℝ q (r, x.2.1, a) (0, 0, 1) = _
    rw [fderiv_incident_angle (hq.differentiableAt (by simp))]
  have hs (j : Fin 2) : outgoingFlatD (outgoingFlatAngular (10 * N) Λ j)
      (outgoingFlatD (outgoingFlatAngular (10 * N) Λ j) (F ∘ J)) x =
      (if j = 0 then k.1 else k.2) ^ 2 * D := by
    let b : ℝ := if j = 0 then k.1 else k.2
    let A : ℝ × (ℝ × ℝ) × ℝ := (0, 0, 1)
    let H := fun p => fderiv ℝ F p A
    have hH : DifferentiableAt ℝ H (J x) :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [show outgoingFlatD _ (outgoingFlatD _ (F ∘ J)) x = _ from
      flat_incident_horizontal_two_chain hN₀ hΛ i hx rfl rfl hF]
    simp only [incidentHorizontal_angular, ContinuousLinearMap.map_smul]
    change b • fderiv ℝ (b • H) (J x) A = b ^ 2 * D
    rw [fderiv_const_smul hH]
    change b • (b • (fderiv ℝ H (J x)) A) = b ^ 2 * D
    rw [smul_smul, ← pow_two, smul_eq_mul]
    change b ^ 2 * fderiv ℝ H (r, x.2.1, a) A = _
    rw [fderiv_incident_angle_two hF]
  rw [ht, hφ, Fin.sum_univ_two, hs 0, hs 1]
  simp only [ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), planarNormSq]
  change n * (-(2 * μ) * D) - (r - 1) * μ * (-(2 * μ) * D) +
    (k.1 ^ 2 * D + k.2 ^ 2 * D) / 2 =
    2 * (((r - 1) * μ ^ 2 - n * μ + (k.1 ^ 2 + k.2 ^ 2) / 4) * D)
  ring

/-- The principal combination of actual incident derivatives cancels to every
order after substitution of the moving graph. The time and planar frequencies
use the common denominator of the incident lattice. -/
theorem iteratedFDeriv_outgoing_flat_incident_principal_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {ε κ : ℝ} (hε : ε ≠ 0)
    {B : E → ℝ} {y θ : E → ℝ × ℝ} {x : E} (hB : ContinuousAt B x) (hx : B x < 1)
    (n : ℕ) :
    let Z := outgoingScaledGraph ε κ B y θ
    let F := fun (i : AngularIndex N) => outgoingAngularPrimitive N Λ lam i ∘ outgoingIncidentPoint N Λ ε κ i
    let q := fun (i : AngularIndex N) => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)
    iteratedFDeriv ℝ n (fun p =>
      ∑ i : AngularIndex N, (
        outgoingFlatD (outgoingFlatTime (10 * N)) (q i ∘ outgoingIncidentPoint N Λ ε κ i) (Z p) -
        (B p - 1) * outgoingAngularRoot N Λ i (B p) *
          deriv (fun t => q i (B p, y p, t)) (outgoingAngularPhase N Λ ε i (B p) (θ p)) +
        (∑ j : Fin 2, outgoingFlatD (outgoingFlatAngular (10 * N) Λ j)
          (outgoingFlatD (outgoingFlatAngular (10 * N) Λ j) (F i)) (Z p)) / 2)) x = 0 := by
  intro Z F q
  let A := fun p =>
    ∑ i : AngularIndex N, (
      outgoingFlatD (outgoingFlatTime (10 * N)) (q i ∘ outgoingIncidentPoint N Λ ε κ i) (Z p) -
      (B p - 1) * outgoingAngularRoot N Λ i (B p) *
        deriv (fun t => q i (B p, y p, t)) (outgoingAngularPhase N Λ ε i (B p) (θ p)) +
      (∑ j : Fin 2, outgoingFlatD (outgoingFlatAngular (10 * N) Λ j)
        (outgoingFlatD (outgoingFlatAngular (10 * N) Λ j) (F i)) (Z p)) / 2)
  have hEq : A =ᶠ[nhds x]
      (fun p => outgoingPrincipalCoefficient N Λ lam ε (B p) (y p) (θ p)) := by
    filter_upwards [hB (Iio_mem_nhds hx)] with p hp
    have hr : κ + ε * (Z p).1 = B p := outgoing_scaled_graph_radius hε κ B y θ p
    have hmem : Z p ∈ outgoingJetDomain ε κ := by change κ + ε * (Z p).1 < 1; rwa [hr]
    unfold A outgoingPrincipalCoefficient
    apply Finset.sum_congr rfl
    intro i _
    have h := outgoing_incident_principal_from_flat_derivatives hN hΛ hlam hrange ε κ i hmem
    dsimp only at h
    rw [hr] at h
    exact h
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact iteratedFDeriv_outgoing_principal_coefficient_eq_zero hN
    ((by decide : 0 < (4 : ℕ)).trans_le hΛ) hrange y θ ε hB hx n

/-- The angular–slow term of the incident first-order coefficient is the
slow directional derivative of the primitive's angular derivative. -/
theorem outgoing_incident_order_one_linear_eq_primitive
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (i : AngularIndex N) {r : ℝ} (hr : r ≤ 1) (y : ℝ × ℝ) (a : ℝ) :
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let μ := outgoingAngularRoot N Λ i r
    let A := incidentAmplitude N Λ lam
    let q := outgoingIncidentWave n k A
    let F := outgoingAngularPrimitive N Λ lam i
    outgoingIncidentOrderOneLinear r n k A y a =
      (n - (r - 1) * μ) * deriv (fun z => 2 * deriv (fun t => F (t, y, z)) r) a +
        (r - 1) * deriv (fun t => q (t, y, a)) r +
        fderiv ℝ (fun p => fderiv ℝ F p (0, 0, 1)) (r, y, a) (0, k, 0) := by
  intro n k μ A q F
  let e : ℝ × (ℝ × ℝ) × ℝ := (0, 0, 1)
  let s : ℝ × (ℝ × ℝ) × ℝ := (0, k, 0)
  let H := fun p => fderiv ℝ F p e
  let J := fun z : ℝ × ℝ => (r, z, a)
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hn : 0 < n := zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
  have hk : 0 < planarNormSq k := by
    have hrad := (div_pos (pow_pos hΛR 2) (by norm_num : (0 : ℝ) < 32)).trans_le
      (angular_radial_bounds hN₀ (Λ : ℝ) i).1
    exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) hn)).mp hrad
  have hμ : μ ≠ 0 := (outgoingIncident_root_pos hn hk (t := r)).ne'
  have hq := outgoing_wave_smooth hN hΛ hlam hrange hr i y a
  have hF := contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i hr (y := y) (θ := a)
  have hH : DifferentiableAt ℝ H (J y) :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ) × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0)
  have hJ : HasFDerivAt J L y := by
    exact (hasFDerivAt_const r y).prodMk
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.prodMk (hasFDerivAt_const a y))
  have hEq : q ∘ J = fun z => (-2 * μ) * H (J z) := by
    funext z
    have hz := contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i hr (y := z) (θ := a)
    change q (r, z, a) = (-2 * μ) * fderiv ℝ F (r, z, a) (0, 0, 1)
    rw [fderiv_incident_angle (hz.differentiableAt (by simp))]
    exact (mul_deriv_outgoingAngularPrimitive hN hΛR hlam hrange i hr).symm
  have hcross : fderiv ℝ q (r, y, a) s = (-2 * μ) * fderiv ℝ H (r, y, a) s := by
    have hqJ := (hq.differentiableAt (by simp)).hasFDerivAt.comp y hJ
    have hHJ := (hH.hasFDerivAt.comp y hJ).const_mul (-2 * μ)
    change HasFDerivAt (fun z => (-2 * μ) * H (J z)) _ y at hHJ
    rw [← hEq] at hHJ
    have he := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D k) (hqJ.unique hHJ)
    exact he
  unfold outgoingIncidentOrderOneLinear
  change (n - (r - 1) * μ) * deriv (fun z => 2 * deriv (fun t => F (t, y, z)) r) a +
    (r - 1) * deriv (fun t => q (t, y, a)) r - fderiv ℝ q (r, y, a) s / (2 * μ) =
      (n - (r - 1) * μ) * deriv (fun z => 2 * deriv (fun t => F (t, y, z)) r) a +
        (r - 1) * deriv (fun t => q (t, y, a)) r + fderiv ℝ H (r, y, a) s
  rw [hcross]
  field_simp
  ring

private theorem flat_reciprocal_expansion (ε q u : ℝ)
    (hR : 1 + ε * q + ε ^ 2 * u ≠ 0) :
    1 - 1 / (1 + ε * q + ε ^ 2 * u) =
      ε * q + ε ^ 2 * (u - q * (q + ε * u)) / (1 + ε * q + ε ^ 2 * u) := by
  field_simp
  ring

/-- The reciprocal velocity contribution to the actual flat residual has the
first-order Burgers product and the explicit quadratic remainder of the
normalized flat equation. All terms use the velocity of the full potential. -/
theorem outgoing_scaled_potential_reciprocal_residual
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε κ : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    let a := fun i => outgoingAngularPhase N Λ ε i r x.2.2
    let w := fun i => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)
    let q := qOut N Λ lam ε r x.2.1 x.2.2
    let u := outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε κ
    let G := outgoingScaledPotential N P Λ lam mean (c false) (c true) ε κ
    let R := fun p => (2 / ε) * outgoingFlatD outgoingFlatRadial G p
    let z := ∑ i : AngularIndex N,
      -(outgoingAngularRoot N Λ i r * deriv (fun t => w i (r, x.2.1, t)) (a i))
    let v := (∑ i : AngularIndex N, deriv (fun t => w i (t, x.2.1, a i)) r) +
      outgoingFlatD outgoingFlatRadial u x
    ∀ (L : OutgoingJetPoint → ℝ), R x ≠ 0 →
      outgoingFlatPotentialResidual P Λ ε κ L G x =
        outgoingFlatD (outgoingFlatTime P) R x / ε +
        (r - 1) * (z + ε * v) + 2 * L x +
        (∑ i : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε i)
          (outgoingFlatD (outgoingFlatSpatial P Λ ε i) G) x) / (2 * ε ^ 2) +
        ε * (q * z) +
        ε ^ 2 * (q * v + (u x - q * (q + ε * u x)) * (z + ε * v) / R x) := by
  intro r a w q u G R z v L hR
  have hvel : R x = 1 + ε * q + ε ^ 2 * u x :=
    outgoing_scaled_potential_velocity hN hP hΛ hlam hrange hmean hc hM hM₀ hb hε hε₁ hx
  have hacc : outgoingFlatD outgoingFlatRadial R x / ε = z + ε * v :=
    outgoing_scaled_potential_velocity_radial hN hP hΛ hlam hrange hmean hc hM hM₀ hb hε hε₁ hx
  have hi : 1 - 1 / R x =
      ε * q + ε ^ 2 * (u x - q * (q + ε * u x)) / R x := by
    rw [hvel]
    exact flat_reciprocal_expansion ε q (u x) (hvel ▸ hR)
  unfold outgoingFlatPotentialResidual flatGraphResidual
  change outgoingFlatD (outgoingFlatTime P) R x / ε +
      (r - 1 / R x) * (outgoingFlatD outgoingFlatRadial R x / ε) + 2 * L x + _ = _
  rw [hacc, show r - 1 / R x = (r - 1) + (1 - 1 / R x) by ring, hi]
  ring

end

end NLW
