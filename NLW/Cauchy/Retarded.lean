module

public import NLW.Statement
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bounded retarded Duhamel averaging -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace NLW

variable {K : Type*}

private noncomputable def retardedSample (W : K → Space) (z : ℝ × Space) (s : ℝ)
    (ω : K) : ℝ × Space :=
  (s * z.1, z.2 + ((1 - s) * z.1) • W ω)

private theorem continuous_retardedSample [TopologicalSpace K] (W : K → Space)
    (hW : Continuous W) :
    Continuous (fun q : ((ℝ × Space) × ℝ) × K => retardedSample W q.1.1 q.1.2 q.2) := by
  unfold retardedSample
  fun_prop

variable [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [IsProbabilityMeasure μ] (W : K → Space)

private noncomputable def angularMean (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) (s : ℝ) : ℝ :=
  ∫ ω, f (retardedSample W z s ω) ∂μ

private theorem continuous_angularMean (hW : Continuous W) (f : (ℝ × Space) →ᵇ ℝ) :
    Continuous (fun q : (ℝ × Space) × ℝ => angularMean μ W f q.1 q.2) := by
  have hcont : Continuous (fun q : ((ℝ × Space) × ℝ) × K =>
      f (retardedSample W q.1.1 q.1.2 q.2)) :=
    f.continuous.comp (continuous_retardedSample W hW)
  simpa only [angularMean, setIntegral_univ] using
    (continuous_parametric_integral_of_continuous
      (μ := μ) (f := fun (q : (ℝ × Space) × ℝ) ω => f (retardedSample W q.1 q.2 ω))
      hcont isCompact_univ)

omit [CompactSpace K] in
private theorem integrable_angularInput (hW : Continuous W) (f : (ℝ × Space) →ᵇ ℝ)
    (z : ℝ × Space) (s : ℝ) : Integrable (fun ω => f (retardedSample W z s ω)) μ := by
  have hc := (f.continuous.comp (continuous_retardedSample W hW)).comp
    (Continuous.prodMk_right (z, s))
  exact (integrable_const ‖f‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm (retardedSample W z s ω))

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
private theorem norm_angularMean_le (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) (s : ℝ) :
    ‖angularMean μ W f z s‖ ≤ ‖f‖ := by
  simpa only [angularMean, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm (retardedSample W z s ω)))

private noncomputable def weightedMean (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) (s : ℝ) : ℝ :=
  (1 - s) * angularMean μ W f z s

private theorem continuous_weightedMean (hW : Continuous W) (f : (ℝ × Space) →ᵇ ℝ) :
    Continuous (fun q : (ℝ × Space) × ℝ => weightedMean μ W f q.1 q.2) :=
  (continuous_const.sub continuous_snd).mul (continuous_angularMean μ W hW f)

private theorem integrableOn_weightedMean (hW : Continuous W) (f : (ℝ × Space) →ᵇ ℝ)
    (z : ℝ × Space) : IntegrableOn (weightedMean μ W f z) (Ioc (0 : ℝ) 1) := by
  have hc : Continuous (weightedMean μ W f z) :=
    (continuous_weightedMean μ W hW f).comp (Continuous.prodMk_right z)
  exact (hc.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private noncomputable def retardedValue (b : ℝ) (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) : ℝ :=
  let T := max 0 (min b z.1)
  T ^ 2 * ∫ s in Ioc (0 : ℝ) 1, weightedMean μ W f (T, z.2) s

private theorem continuous_retardedValue (hW : Continuous W) (b : ℝ)
    (f : (ℝ × Space) →ᵇ ℝ) : Continuous (retardedValue μ W b f) := by
  have htime : Continuous (fun z : ℝ × Space => max 0 (min b z.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have houter : Continuous (fun z : ℝ × Space =>
      ∫ s in Ioc (0 : ℝ) 1, weightedMean μ W f z s) := by
    simpa only [integral_Icc_eq_integral_Ioc] using
      (continuous_parametric_integral_of_continuous
        (μ := volume) (f := weightedMean μ W f) (continuous_weightedMean μ W hW f)
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  exact (htime.pow 2).mul (houter.comp (htime.prodMk continuous_snd))

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
private theorem norm_retardedValue_le {b : ℝ} (hb : 0 ≤ b)
    (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) : ‖retardedValue μ W b f z‖ ≤ b ^ 2 * ‖f‖ := by
  let T := max 0 (min b z.1)
  have hT : 0 ≤ T := le_max_left _ _
  have hTb : T ≤ b := max_le hb (min_le_left _ _)
  have houter : ‖∫ s in Ioc (0 : ℝ) 1, weightedMean μ W f (T, z.2) s‖ ≤ ‖f‖ := by
    have hlen : volume.real (Ioc (0 : ℝ) 1) = 1 := by
      simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    calc
      _ ≤ ‖f‖ * volume.real (Ioc (0 : ℝ) 1) := by
        refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs => ?_
        rw [weightedMean, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hs.1.le)).trans
          (norm_angularMean_le μ W f (T, z.2) s)
      _ = ‖f‖ := by rw [hlen, mul_one]
  change ‖T ^ 2 * _‖ ≤ b ^ 2 * ‖f‖
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg T)]
  exact mul_le_mul ((sq_le_sq₀ hT hb).mpr hTb) houter (norm_nonneg _) (sq_nonneg b)

private noncomputable def retardedLinear (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b) :
    ((ℝ × Space) →ᵇ ℝ) →ₗ[ℝ] ((ℝ × Space) →ᵇ ℝ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup
    (retardedValue μ W b f) (continuous_retardedValue μ W hW b f) (b ^ 2 * ‖f‖)
    (norm_retardedValue_le μ W hb f)
  map_add' f g := by
    ext z
    change retardedValue μ W b (f + g) z = retardedValue μ W b f z + retardedValue μ W b g z
    have hmean (q : ℝ × Space) : weightedMean μ W (f + g) q =
        fun s => weightedMean μ W f q s + weightedMean μ W g q s := by
      funext s
      rw [weightedMean, angularMean]
      simp only [add_apply]
      rw [integral_add (integrable_angularInput μ W hW f q s)
        (integrable_angularInput μ W hW g q s), mul_add]
      rfl
    dsimp only [retardedValue]
    rw [hmean, integral_add (integrableOn_weightedMean μ W hW f _)
      (integrableOn_weightedMean μ W hW g _), mul_add]
  map_smul' c f := by
    ext z
    change retardedValue μ W b (c • f) z = c * retardedValue μ W b f z
    have hmean (q : ℝ × Space) : weightedMean μ W (c • f) q =
        fun s => c * weightedMean μ W f q s := by
      funext s
      rw [weightedMean, angularMean]
      simp only [smul_apply, smul_eq_mul, integral_const_mul]
      rw [mul_left_comm]
      rfl
    dsimp only [retardedValue]
    rw [hmean, integral_const_mul, mul_left_comm]

private theorem norm_retardedLinear_le (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b)
    (f : (ℝ × Space) →ᵇ ℝ) : ‖retardedLinear μ W hW hb f‖ ≤ b ^ 2 * ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (sq_nonneg _) (norm_nonneg f)) (norm_retardedValue_le μ W hb f)

/-- The retarded Duhamel average on bounded continuous spacetime fields.
The sampling time is clamped to `[0, b]` to make the operator globally bounded. -/
noncomputable def retardedDuhamel (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b) :
    ((ℝ × Space) →ᵇ ℝ) →L[ℝ] ((ℝ × Space) →ᵇ ℝ) :=
  (retardedLinear μ W hW hb).mkContinuous (b ^ 2) (norm_retardedLinear_le μ W hW hb)

/-- The retarded Duhamel average has operator norm at most `b²`. -/
theorem norm_retardedDuhamel_le (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b) :
    ‖retardedDuhamel μ W hW hb‖ ≤ b ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (sq_nonneg _) (norm_retardedLinear_le μ W hW hb)

/-- Evaluation of the retarded Duhamel average at arbitrary times. -/
theorem retardedDuhamel_apply (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b)
    (f : (ℝ × Space) →ᵇ ℝ) (t : ℝ) (x : Space) :
    retardedDuhamel μ W hW hb f (t, x) =
      let T := max 0 (min b t)
      T ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ ω, f (s * T, x + ((1 - s) * T) • W ω) ∂μ := by
  rfl

/-- Within the time slab, evaluation uses the original time with no clamping. -/
theorem retardedDuhamel_apply_of_mem_Icc (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b)
    (f : (ℝ × Space) →ᵇ ℝ) {t : ℝ} (ht : t ∈ Icc 0 b) (x : Space) :
    retardedDuhamel μ W hW hb f (t, x) =
      t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ ω, f (s * t, x + ((1 - s) * t) • W ω) ∂μ := by
  rw [retardedDuhamel_apply]
  dsimp only
  rw [min_eq_right ht.2, max_eq_right ht.1]

end NLW
