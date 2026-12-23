module

public import NLW.Angular.SymmetricCompact
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Positivity

/-! # Passing to the limit in Galerkin equations

The weighted paths from compactness are expressed in square-root-weighted coordinates.
A uniformly bounded, strongly continuous operator acts from the compactness norm to
the lower norm. Modewise convergence of the integral defects suffices to identify
the limit with a Banach-valued primitive in the lower norm.
-/

public section

namespace NLW

open Filter Set MeasureTheory
open scoped Topology Interval ENNReal

/-- Uniform convergence on a closed interval implies convergence of the corresponding
Bochner integrals. Integrability is required only on the interval of integration. -/
theorem tendsto_intervalIntegral_of_tendstoUniformlyOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a t : ℝ} {f : ℕ → ℝ → F} {g : ℝ → F}
    (hat : a ≤ t) (hf : ∀ n, IntervalIntegrable (f n) volume a t)
    (hg : IntervalIntegrable g volume a t)
    (hconv : TendstoUniformlyOn f g atTop (Icc a t)) :
    Tendsto (fun n => ∫ s in a..t, f n s) atTop (𝓝 (∫ s in a..t, g s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlen : 0 < |t - a| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv _ (div_pos hε hlen)] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hf n) hg]
  calc
    ‖∫ s in a..t, f n s - g s‖ ≤ (ε / (|t - a| + 1)) * |t - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      have hmem : s ∈ Icc a t := uIcc_of_le hat ▸ uIoc_subset_uIcc hs
      simpa only [dist_comm, dist_eq_norm] using (hn s hmem).le
    _ < (ε / (|t - a| + 1)) * (|t - a| + 1) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (div_pos hε hlen)
    _ = ε := div_mul_cancel₀ _ hlen.ne'

/-- A coefficient equation with an integrable differential residual gives an integral
defect. Uniform decay of the residual on the time interval makes that defect tend to
zero at every time. This also applies when each fixed mode is eventually exact. -/
theorem integral_defect_of_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (u g r : ℕ → ℝ → E)
    (hu : ∀ n, ContinuousOn (u n) (Icc a b))
    (hg : ∀ n, IntervalIntegrable (g n) volume a b)
    (hr : ∀ n, IntervalIntegrable (r n) volume a b)
    (hderiv : ∀ n s, s ∈ Ioo a b →
      HasDerivWithinAt (u n) (g n s + r n s) (Icc a b) s)
    (hres : TendstoUniformlyOn r (fun _ => 0) atTop (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∀ n, u n t = u n a + (∫ s in a..t, g n s) + ∫ s in a..t, r n s) ∧
      Tendsto (fun n => ∫ s in a..t, r n s) atTop (𝓝 0) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub' : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact hsub
  have hg' (n : ℕ) := (hg n).mono_set hsub'
  have hr' (n : ℕ) := (hr n).mono_set hsub'
  refine ⟨fun n => ?_, ?_⟩
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hu n).mono hsub) (fun s hs =>
        (hderiv n s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) ((hg' n).add (hr' n))
    rw [intervalIntegral.integral_add (hg' n) (hr' n)] at hFTC
    rw [add_assoc, hFTC, add_sub_cancel]
  · simpa only [intervalIntegral.integral_zero] using
      tendsto_intervalIntegral_of_tendstoUniformlyOn ht.1 hr'
        (continuous_const.intervalIntegrable a t) (hres.mono hsub)

private theorem continuous_apply_of_uniform_bound {T X Y : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : T → X →L[ℝ] Y} {C : ℝ} (hA : ∀ x, Continuous (fun t => A t x))
    (hbound : ∀ t, ‖A t‖ ≤ C) {u : T → X} (hu : Continuous u) :
    Continuous (fun t => A t (u t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hzero : Tendsto (fun s => A s (u s - u t)) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero_norm (fun s => (A s).le_of_opNorm_le (hbound s) _)
    have hc : ContinuousAt (fun s => C * ‖u s - u t‖) t :=
      continuousAt_const.mul ((hu.continuousAt (x := t)).sub continuousAt_const).norm
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto
  have hsum := hzero.add (hA (u t)).continuousAt
  change Tendsto (fun s => A s (u s)) (𝓝 t) (𝓝 (A t (u t)))
  simpa only [map_sub, sub_add_cancel, zero_add] using hsum

section Weights

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The square-root ratio of ordered nonnegative weights acts contractively
on each coefficient. -/
theorem norm_sqrt_div_smul_le_of_le {w z : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w)
    (x : E) : ‖Real.sqrt (z / w) • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (div_le_one_of_le₀ hzw (hz.trans hzw))

/-- The continuous linear inclusion from weight w into a pointwise smaller weight z,
expressed on the square-root-weighted coordinates returned by weightedL2. -/
@[expose] noncomputable def weightedL2Inclusion (w z : ι → ℝ) (hz : ∀ k, 0 ≤ z k)
    (hzw : ∀ k, z k ≤ w k) : lp (fun _ : ι => E) 2 →L[ℝ] lp (fun _ : ι => E) 2 :=
  let L : lp (fun _ : ι => E) 2 →ₗ[ℝ] lp (fun _ : ι => E) 2 :=
    { toFun := fun x => ⟨fun k => Real.sqrt (z k / w k) • x k,
        x.memℓp.mono' (fun k => norm_sqrt_div_smul_le_of_le (hz k) (hzw k) (x k))⟩
      map_add' := fun x y => by
        ext k
        exact smul_add _ _ _
      map_smul' := fun c x => by
        ext k
        exact smul_comm _ _ _ }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_mono (by simp) (fun k => norm_sqrt_div_smul_le_of_le (hz k) (hzw k) (x k))

/-- Each coordinate is rescaled by the square root of the weight ratio. -/
@[simp] theorem weightedL2Inclusion_apply (w z : ι → ℝ) (hz : ∀ k, 0 ≤ z k)
    (hzw : ∀ k, z k ≤ w k) (x : lp (fun _ : ι => E) 2) (k : ι) :
    weightedL2Inclusion w z hz hzw x k = Real.sqrt (z k / w k) • x k := rfl

/-- Rescaling recovers the lower weighted coordinate directly from the coefficient
identity in the compactness theorem. -/
theorem weightedL2Inclusion_apply_of_eq_sqrt_smul (w z : ι → ℝ)
    (hz : ∀ k, 0 ≤ z k) (hzw : ∀ k, z k ≤ w k) (x : lp (fun _ : ι => E) 2)
    (k : ι) (hw : 0 < w k) {c : E} (hx : x k = Real.sqrt (w k) • c) :
    weightedL2Inclusion w z hz hzw x k = Real.sqrt (z k) • c := by
  rw [weightedL2Inclusion_apply, hx, smul_smul, Real.sqrt_div (hz k),
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hw).ne']

/-- The inclusion sends the weighted realization at the larger weight to the
weighted realization of the same coefficients at the smaller weight. -/
theorem weightedL2Inclusion_weightedL2 (w z : ι → ℝ) (hw : ∀ k, 0 < w k)
    (hz : ∀ k, 0 ≤ z k) (hzw : ∀ k, z k ≤ w k) (x : ι → E)
    (hx : Summable (fun k => w k * ‖x k‖ ^ 2))
    (hx' : Summable (fun k => z k * ‖x k‖ ^ 2)) :
    weightedL2Inclusion w z hz hzw (weightedL2 w (fun k => (hw k).le) x hx) =
      weightedL2 z hz x hx' := by
  ext k
  rw [weightedL2_apply]
  exact weightedL2Inclusion_apply_of_eq_sqrt_smul w z hz hzw _ k (hw k)
    (weightedL2_apply _ _ _ _ _)

end Weights

section Limit

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Y" => lp (fun _ : ι => E) 2

/-- Pass from uniformly convergent Galerkin paths to the lower-norm integral equation
and a continuously differentiable solution on a closed interval. The map J embeds into
the lower weighted coordinates. The time-dependent operator is strongly continuous
with one uniform operator bound. The defect is measured in the integrated equation
at each fixed time and mode. The approximating paths may already have been reindexed
along the subsequence from exists_subseq_sobolev_tendstoUniformlyOn_Icc. -/
theorem exists_contDiff_galerkin_limit {a b : ℝ} (hab : a ≤ b)
    (J : X →L[ℝ] Y) (A : Icc a b → X →L[ℝ] Y) (f : Icc a b → Y)
    (U : ℕ → Icc a b → X) (V : Icc a b → X) (v₀ : Y)
    (d : ℕ → Icc a b → ι → E) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, Continuous (fun t => A t x)) (hbound : ∀ t, ‖A t‖ ≤ C)
    (hf : Continuous f) (hU : ∀ n, Continuous (U n))
    (hconv : TendstoUniformly U V atTop)
    (hinit : Tendsto (fun n => J (U n ⟨a, left_mem_Icc.mpr hab⟩)) atTop (𝓝 v₀))
    (hdefect : ∀ t k, Tendsto (fun n => d n t k) atTop (𝓝 0))
    (heq : ∀ n (t : Icc a b) k, J (U n t) k =
      J (U n ⟨a, left_mem_Icc.mpr hab⟩) k +
        (∫ s in a..(t : ℝ), (A (projIcc a b hab s) (U n (projIcc a b hab s)) +
          f (projIcc a b hab s)) k) + d n t k) :
    ∃ W : ℝ → Y, ContDiff ℝ 1 W ∧ W a = v₀ ∧
      (∀ t : Icc a b, W t = J (V t)) ∧
      (∀ t : Icc a b, HasDerivAt W (A t (V t) + f t) t) ∧
      (∀ t : Icc a b, W t = v₀ +
        ∫ s in a..(t : ℝ), A (projIcc a b hab s) (V (projIcc a b hab s)) +
          f (projIcc a b hab s)) ∧
      ∀ (t : Icc a b) k, J (V t) k = v₀ k +
        ∫ s in a..(t : ℝ), (A (projIcc a b hab s) (V (projIcc a b hab s)) +
          f (projIcc a b hab s)) k := by
  let p := projIcc a b hab
  let G (u : Icc a b → X) (s : ℝ) := A (p s) (u (p s)) + f (p s)
  have hV : Continuous V := hconv.continuous (Eventually.of_forall hU).frequently
  have hG (u : Icc a b → X) (hu : Continuous u) : Continuous (G u) :=
    ((continuous_apply_of_uniform_bound hA hbound hu).add hf).comp continuous_projIcc
  have hGunif (t : Icc a b) : TendstoUniformlyOn (fun n => G (U n)) (G V) atTop (Icc a t) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hden : 0 < C + 1 := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv _ (div_pos hε hden)] with n hn s _
    rw [dist_eq_norm]
    change ‖(A (p s) (V (p s)) + f (p s)) - (A (p s) (U n (p s)) + f (p s))‖ < ε
    rw [add_sub_add_right_eq_sub, ← map_sub]
    calc
      ‖A (p s) (V (p s) - U n (p s))‖ ≤ C * ‖V (p s) - U n (p s)‖ :=
        (A (p s)).le_of_opNorm_le (hbound _) _
      _ ≤ (C + 1) * ‖V (p s) - U n (p s)‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hn (p s)) hden
      _ = ε := mul_div_cancel₀ _ hden.ne'
  have hmode (t : Icc a b) (k : ι) :
      J (V t) k = v₀ k + ∫ s in a..(t : ℝ), G V s k := by
    let e := lp.evalCLM ℝ (fun _ : ι => E) 2 k
    have hleft := (e.comp J).continuous.continuousAt.tendsto.comp (hconv.tendsto_at t)
    have hstart := e.continuous.continuousAt.tendsto.comp hinit
    have hint := tendsto_intervalIntegral_of_tendstoUniformlyOn t.property.1
      (fun n => (hG _ (hU n)).intervalIntegrable a t) ((hG _ hV).intervalIntegrable a t)
      (hGunif t)
    have hright := (hstart.add (e.continuous.continuousAt.tendsto.comp hint)).add (hdefect t k)
    simp only [add_zero, Function.comp_apply] at hright
    simp_rw [← e.intervalIntegral_comp_comm ((hG _ (hU _)).intervalIntegrable a t)] at hright
    rw [← e.intervalIntegral_comp_comm ((hG _ hV).intervalIntegrable a t)] at hright
    exact tendsto_nhds_unique hleft (hright.congr (fun n => (heq n t k).symm))
  let W (t : ℝ) := v₀ + ∫ s in a..t, G V s
  have hd (t : ℝ) : HasDerivAt W (G V t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((hG _ hV).intervalIntegrable a t)
      (hG _ hV).aestronglyMeasurable.stronglyMeasurableAtFilter (hG _ hV).continuousAt).const_add _
  refine ⟨W, contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    by simp [W], ?_, ?_, fun _ => rfl, hmode⟩
  · have hderiv : deriv W = G V := funext fun t => (hd t).deriv
    rw [hderiv]
    exact hG _ hV
  · intro t
    ext k
    let e := lp.evalCLM ℝ (fun _ : ι => E) 2 k
    change v₀ k + e (∫ s in a..(t : ℝ), G V s) = J (V t) k
    rw [← e.intervalIntegral_comp_comm ((hG _ hV).intervalIntegrable a t)]
    exact (hmode t k).symm
  · intro t
    have hp : p t = t := projIcc_of_mem hab t.property
    simpa only [G, hp] using hd t

end Limit

end NLW
