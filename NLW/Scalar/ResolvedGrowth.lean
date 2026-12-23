module

public import NLW.Scalar.ClassTwoExclusion
public import NLW.Scalar.ResolvedRay
import NLW.Scalar.AxisCrossing
import NLW.Scalar.MagnitudeDichotomy
import NLW.Scalar.OrientedGrowth
import NLW.Scalar.RayLog
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Magnitude, orientation, and action of resolved class (ii) rays

The controlled equations act on the embedded time torus and the retained
covector direction, including on the face of zero magnitude.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

private theorem continuous_of_local_ac {E : Type*} [NormedAddCommGroup E] {x : ℝ → E}
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b) : Continuous x := by
  rw [continuous_iff_continuousAt]
  intro t
  have hl : t - 1 < t := sub_lt_self _ zero_lt_one
  have hr : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hab : t - 1 ≤ t + 1 := (hl.trans hr).le
  have hcont := (hx (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le hab] at hcont
  exact hcont.continuousAt (Icc_mem_nhds hl hr)

private theorem ac_comp_of_contDiffAt_on_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {f : E → ℝ} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hf : ∀ q ∈ x '' uIcc a b, ContDiffAt ℝ 1 f q) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
  have hloc : LocallyLipschitzOn (x '' uIcc a b) f := by
    intro q hq
    obtain ⟨L, W, hW, hL⟩ := (hf q hq).exists_lipschitzOnWith
    exact ⟨L, W, mem_nhdsWithin_of_mem_nhds hW, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

private theorem intervalIntegrable_of_measurable_abs_le
    {v : ℝ → ℝ} {M : ℝ} (hv : Measurable v) (hM : ∀ᵐ t, |v t| ≤ M)
    (a b : ℝ) : IntervalIntegrable v volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hv.aemeasurable.aestronglyMeasurable
    (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hM))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The original resolved field paired with its pressure-free action rate. -/
@[expose] noncomputable def resolvedRayActionField (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (q : ResolvedRayPhase E) :
    ℝ →ᵃ[ℝ] (ResolvedRayPhase E × ℝ) :=
  (resolvedRayVelocity k m Ω δ q).prod
    (((2 * c + resolvedRayError k m Ω q) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap)

/-- The state component is the resolved Hamiltonian velocity and the scalar
component is the original pressure-free rate. -/
@[simp] theorem resolvedRayActionField_apply (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (q : ResolvedRayPhase E) (w : ℝ) :
    resolvedRayActionField k m Ω δ c q w =
      (resolvedRayVelocity k m Ω δ q w, (2 * c + resolvedRayError k m Ω q) * w) :=
  rfl

/-- Substituting a copy speed in the controlled velocity incurs exactly an
affine error, with the same coefficient on the zero-radius face. -/
theorem resolved_rayVelocity_sub_of_control (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ) (q : ResolvedRayPhase E) (a w : ℝ) :
    resolvedRayVelocity k m Ω δ q a - resolvedRayVelocity k m Ω δ q w =
      (a - w) • (resolvedRayVelocity k m Ω δ q 1 - resolvedRayVelocity k m Ω δ q 0) := by
  let W := resolvedRayVelocity k m Ω δ q
  have hd (u v : ℝ) : W.linear (u - v) = W u - W v :=
    W.linear_apply_vsub u v
  change W a - W w = (a - w) • (W 1 - W 0)
  rw [← hd a w, ← hd 1 0, sub_zero, ← map_smul, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] in
/-- The ambient smooth magnitude agrees with the resolved magnitude on the
retained unit sphere. -/
theorem resolved_rayAmbientMagnitude_eq {k : TorusRayPhase E → ℝ} {q : ResolvedRayPhase E}
    (hq : q ∈ resolvedRayPhaseSet) :
    resolvedRayAmbientMagnitude k q = resolvedRayMagnitude k q :=
  (resolved_rayAmbientMagnitude_eventuallyEq k hq.2.2).eq_of_nhds

/-- The projection to the first circle of the resolved time torus. -/
@[expose] def resolvedRayTimeCircle : ResolvedRayPhase E →L[ℝ] ℝ × ℝ :=
  (torusRayTimeCircle (E := E)).comp resolvedRayUnit

omit [FiniteDimensional ℝ E] in
/-- The projection of a resolved state is its first time circle. -/
@[simp] theorem resolvedRayTimeCircle_apply (q : ResolvedRayPhase E) :
    resolvedRayTimeCircle q = q.1.1 := rfl

omit [FiniteDimensional ℝ E] in
/-- The first time circle has unit radius on the resolved phase set. -/
theorem resolved_ray_timeCircle_unit {q : ResolvedRayPhase E} (hq : q ∈ resolvedRayPhaseSet) :
    (resolvedRayTimeCircle q).1 ^ 2 + (resolvedRayTimeCircle q).2 ^ 2 = 1 :=
  hq.1.1

variable {S : Set (ResolvedRayPhase E)} {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ}
  {δ c M C w b : ℝ} {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ}

/-- A class (ii) ray on the resolved phase set has the actual first-circle
rotation equation almost everywhere. -/
theorem ae_hasDerivAt_resolved_ray_timeCircle
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v) :
    ∀ᵐ t, HasDerivAt (fun s ↦ (x s).1.1)
      (-Ω.1 * v t * (x t).1.1.2, Ω.1 * v t * (x t).1.1.1) t := by
  filter_upwards [hpath.2.2.2.2.2.1] with t ht
  have hd := (resolvedRayTimeCircle (E := E)).hasFDerivAt.comp_hasDerivAt t ht
  simpa only [Function.comp_def, resolvedRayTimeCircle_apply, resolvedRayActionField_apply,
    resolved_ray_timeCircle_velocity] using hd

/-- The resolved magnitude of a class (ii) path is locally absolutely continuous
and satisfies the multiplicative equation even on the zero-radius face. -/
theorem resolved_classTwo_magnitude_ac_and_ae_hasDerivAt
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 1 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, DifferentiableAt ℝ m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q)) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ resolvedRayMagnitude k (x t)) a b) ∧
    ∀ᵐ t, HasDerivAt (fun s ↦ resolvedRayMagnitude k (x s))
      (((δ + resolvedRayError k m Ω (x t)) * v t) * resolvedRayMagnitude k (x t)) t := by
  obtain ⟨hx, _, _, hac, _, hd, _⟩ := hpath
  constructor
  · intro a b
    apply ac_comp_of_contDiffAt_on_image (hac a b)
    rintro _ ⟨t, _, rfl⟩
    exact contDiffAt_resolved_rayMagnitude (hk _ (hx (mem_univ t)))
  · filter_upwards [hd] with t ht
    have hxt := hx (mem_univ t)
    exact hasDerivAt_resolved_rayMagnitude Ω hkh ((hk _ hxt).differentiableAt one_ne_zero)
      (hm _ hxt) (hp _ hxt) (by simpa only [resolvedRayActionField_apply] using ht)

/-- The exponential endpoint formula holds in either time direction and gives
the positive-magnitude or identically zero dichotomy. -/
theorem resolved_classTwo_magnitude_eq_mul_exp_and_pos_or_zero
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q)) :
    (∀ a b, resolvedRayMagnitude k (x b) = resolvedRayMagnitude k (x a) *
      Real.exp (∫ t in a..b, (δ + resolvedRayError k m Ω (x t)) * v t)) ∧
    ((∀ t, 0 < resolvedRayMagnitude k (x t)) ∨ (∀ t, resolvedRayMagnitude k (x t) = 0)) := by
  obtain ⟨hac, hd⟩ := resolved_classTwo_magnitude_ac_and_ae_hasDerivAt hpath
    (fun q hq ↦ (hk q hq).of_le (by norm_num))
    (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hkh hp
  have hx (t : ℝ) : x t ∈ S := hpath.1 (mem_univ t)
  have hxcont := continuous_of_local_ac hpath.2.2.2.1
  have he : Continuous (fun t ↦ resolvedRayError k m Ω (x t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs := contDiffAt_resolved_rayError (n := 1) Ω
      (hk _ (hx t)) (hm _ (hx t)) (hp _ (hx t))
    exact hs.continuousAt.comp hxcont.continuousAt
  have hexp (a b : ℝ) : resolvedRayMagnitude k (x b) = resolvedRayMagnitude k (x a) *
      Real.exp (∫ t in a..b, (δ + resolvedRayError k m Ω (x t)) * v t) := by
    have hv := intervalIntegrable_of_measurable_abs_le hpath.2.2.1 hpath.2.2.2.2.1 a b
    exact eq_mul_exp_intervalIntegral_of_ae_hasDerivAt_mul (hac a b)
      (hv.continuousOn_mul (continuous_const.add he).continuousOn) (hd.mono fun _ ht _ ↦ ht)
  refine ⟨hexp, ?_⟩
  have h0 := (hpath.2.1 0).1
  rw [resolved_rayAmbientMagnitude_eq (hS (hx 0))] at h0
  rcases h0.eq_or_lt with hzero | hpos
  · right
    intro t
    rw [hexp 0 t, ← hzero, zero_mul]
  · left
    intro t
    rw [hexp 0 t]
    exact mul_pos hpos (Real.exp_pos _)

/-- On the positive branch the integral of the multiplicative rate is the
logarithm of the endpoint ratio. -/
theorem resolved_classTwo_log_magnitude_ratio_eq_integral
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 1 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, DifferentiableAt ℝ m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q))
    {s t : ℝ} (hpositive : ∀ a ∈ uIcc s t, 0 < resolvedRayMagnitude k (x a)) :
    Real.log (resolvedRayMagnitude k (x t) / resolvedRayMagnitude k (x s)) =
      ∫ a in s..t, (δ + resolvedRayError k m Ω (x a)) * v a := by
  obtain ⟨hac, hd⟩ := resolved_classTwo_magnitude_ac_and_ae_hasDerivAt hpath hk hm hkh hp
  exact ray_log_ratio_eq_integral_of_absolutelyContinuousOnInterval
    (hac s t) hpositive (ae_restrict_of_ae hd)

/-- On the positive branch the logarithmic magnitude is locally absolutely
continuous and has the actual logarithmic rate almost everywhere. -/
theorem resolved_classTwo_log_magnitude_ac_and_ae_hasDerivAt
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 1 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, DifferentiableAt ℝ m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q))
    (hpositive : ∀ t, 0 < resolvedRayMagnitude k (x t)) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ Real.log (resolvedRayMagnitude k (x t))) a b) ∧
    ∀ᵐ t, HasDerivAt (fun s ↦ Real.log (resolvedRayMagnitude k (x s)))
      ((δ + resolvedRayError k m Ω (x t)) * v t) t := by
  refine ⟨?_, ?_⟩
  · intro a b
    apply ac_comp_of_contDiffAt_on_image (f := fun q ↦ Real.log (resolvedRayMagnitude k q))
      (hpath.2.2.2.1 a b)
    rintro _ ⟨t, _, rfl⟩
    exact (contDiffAt_resolved_rayMagnitude (hk _ (hpath.1 (mem_univ t)))).log (hpositive t).ne'
  · filter_upwards [(resolved_classTwo_magnitude_ac_and_ae_hasDerivAt hpath hk hm hkh hp).2]
      with t ht
    exact hasDerivAt_ray_log (k := fun s ↦ resolvedRayMagnitude k (x s))
      (e := fun s ↦ resolvedRayError k m Ω (x s)) (v := v) (δ := δ) (x := t) ht (hpositive t)

/-- On a connected low-magnitude interval, one signed control center governs
the whole interval. If the deviation radius is below the center speed, the
control has that center's strict sign almost everywhere. -/
theorem resolved_classTwo_control_sign_on_small_interval
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet) (hb : b < w)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hsmall : ∀ t ∈ I, resolvedRayMagnitude k (x t) < classTwoThreshold) :
    (∀ᵐ t ∂volume.restrict I, w - b ≤ v t ∧ 0 < v t) ∨
      (∀ᵐ t ∂volume.restrict I, v t ≤ -(w - b) ∧ v t < 0) := by
  obtain ⟨_, _, _, _, _, hsign⟩ := hpath.2.2.2.2.2.2
  have hmag (t : ℝ) := resolved_rayAmbientMagnitude_eq (k := k) (hS (hpath.1 (mem_univ t)))
  obtain ⟨a, ha, hv⟩ := hsign I hI fun t ht ↦ (hmag t).trans_lt (hsmall t ht)
  rcases ha with rfl | rfl
  · refine Or.inl (hv.mono fun t ht ↦ ?_)
    have hle := (abs_le.mp ht.1).1
    exact ⟨by linarith only [hle], by linarith only [hle, hb]⟩
  · refine Or.inr (hv.mono fun t ht ↦ ?_)
    have hle := (abs_le.mp ht.1).2
    exact ⟨by linarith only [hle], by linarith only [hle, hb]⟩

/-- An identically zero-magnitude ray stays on one control copy at almost
every time. -/
theorem resolved_classTwo_control_eq_of_zero_magnitude
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    (hzero : ∀ t, resolvedRayMagnitude k (x t) = 0) :
    (∀ᵐ t, v t = w) ∨ (∀ᵐ t, v t = -w) := by
  obtain ⟨_, _, _, _, _, hsign⟩ := hpath.2.2.2.2.2.2
  have hmag (t : ℝ) : resolvedRayAmbientMagnitude k (x t) = 0 :=
    (resolved_rayAmbientMagnitude_eq (hS (hpath.1 (mem_univ t)))).trans (hzero t)
  have hthreshold : 0 < classTwoThreshold := by norm_num [classTwoThreshold]
  obtain ⟨a, ha, hv⟩ := hsign univ isPreconnected_univ fun t _ ↦ (hmag t).trans_lt hthreshold
  have heq : ∀ᵐ t, v t = a := by
    rw [Measure.restrict_univ] at hv
    exact hv.mono fun t ht ↦ ht.2.2 (hmag t)
  exact ha.elim (fun h ↦ Or.inl (h ▸ heq)) (fun h ↦ Or.inr (h ▸ heq))

/-- At either zero-magnitude end a single branch governs the velocity on a
tail. It gives the exact control where the magnitude vanishes and convergence
to the copy center in the almost-everywhere tail sense. -/
theorem resolved_classTwo_copy_limits
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet) {d : Bool}
    (hl : Tendsto (fun t ↦ resolvedRayMagnitude k (x t)) (if d then atTop else atBot) (𝓝 0)) :
    ∃ a, (a = w ∨ a = -w) ∧
      (∃ T : ℝ, ∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T),
        |v t - a| ≤ b ∧ (resolvedRayMagnitude k (x t) = 0 → v t = a)) ∧
      ∀ ε > 0, ∃ T : ℝ, ∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T), |v t - a| ≤ ε := by
  let f := fun t ↦ resolvedRayAmbientMagnitude k (x t)
  have heq (t : ℝ) : f t = resolvedRayMagnitude k (x t) :=
    resolved_rayAmbientMagnitude_eq (hS (hpath.1 (mem_univ t)))
  have hf : Tendsto f (if d then atTop else atBot) (𝓝 0) := by
    rw [funext heq]
    exact hl
  obtain ⟨ρ, _, _, _, hρ, hsign⟩ := hpath.2.2.2.2.2.2
  have hsmall : 0 < classTwoThreshold := by norm_num [classTwoThreshold]
  have htail (r : ℝ) (hr : 0 < r) :
      ∃ T : ℝ, ∀ t ∈ (if d then Ici T else Iic T), f t < r := by
    have he := (tendsto_order.1 hf).2 r hr
    cases d
    · exact eventually_atBot.mp he
    · exact eventually_atTop.mp he
  obtain ⟨T, hT⟩ := htail _ hsmall
  have hconn : IsPreconnected (if d then Ici T else Iic T) := by
    cases d
    · exact isPreconnected_Iic
    · exact isPreconnected_Ici
  obtain ⟨a, ha, hdev⟩ := hsign _ hconn hT
  refine ⟨a, ha, ⟨T, hdev.mono fun t ht ↦ ⟨ht.1, fun hz ↦ ht.2.2 ((heq t).trans hz)⟩⟩, ?_⟩
  intro ε hε
  obtain ⟨r, hr, hmod⟩ := hρ ε hε
  obtain ⟨U, hU⟩ := htail r hr
  have hclose {V : ℝ} (hVT : (if d then Ici V else Iic V) ⊆ (if d then Ici T else Iic T))
      (hVU : (if d then Ici V else Iic V) ⊆ (if d then Ici U else Iic U))
      (hV : MeasurableSet (if d then Ici V else Iic V)) :
      ∀ᵐ t ∂volume.restrict (if d then Ici V else Iic V), |v t - a| ≤ ε := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVT hdev,
      ae_restrict_mem (μ := volume) hV] with t ht htV
    exact ht.2.1.trans (hmod _ ⟨(hpath.2.1 t).1, hU t (hVU htV)⟩)
  cases d
  · exact ⟨min T U, hclose (Iic_subset_Iic.mpr (min_le_left _ _))
      (Iic_subset_Iic.mpr (min_le_right _ _)) measurableSet_Iic⟩
  · exact ⟨max T U, hclose (Ici_subset_Ici.mpr (le_max_left _ _))
      (Ici_subset_Ici.mpr (le_max_right _ _)) measurableSet_Ici⟩

/-- The center times of a class (ii) path form a closed set. -/
theorem isClosed_resolved_classTwo_centers
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v) :
    IsClosed {t | (x t).2.1 = 0} :=
  isClosed_eq ((continuous_of_local_ac hpath.2.2.2.1).snd.fst) continuous_const

/-- The resolved path crosses the Cartesian center with opposite incoming
and outgoing cosine bounds. The cone estimate is evaluated on the actual
resolved position velocity, including at zero magnitude. -/
theorem resolved_classTwo_axis_crossing
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    {U : Set (ResolvedRayPhase E)} (hU : IsOpen U)
    {speed : ResolvedRayPhase E → ℝ → ℝ} {speedLower η n₀ : ℝ}
    (hmin : 0 < speedLower) (hn : 0 < n₀) (hcone : n₀ * (1 + η) < 1 - η)
    (hvel : ∀ q ∈ S ∩ U, ∀ a, |a| ≤ C →
      speedLower ≤ speed q a ∧
        ‖(resolvedRayVelocity k m Ω δ q a).2.1 - speed q a • q.2.2.2‖ ≤ η * speed q a)
    {z : ℝ} (hz : (x z).2.1 = 0) (hzU : x z ∈ U) :
    ∃ l < z, ∃ r > z,
      (∀ t ∈ Ioo l z, (x t).2.1 ≠ 0 ∧
        ⟪(x t).2.2.2, (x t).2.1⟫_ℝ / ‖(x t).2.1‖ ≤ -n₀) ∧
      (∀ t ∈ Ioo z r, (x t).2.1 ≠ 0 ∧
        n₀ ≤ ⟪(x t).2.2.2, (x t).2.1⟫_ℝ / ‖(x t).2.1‖) ∧
      ∀ t ∈ Icc l r, x t ∈ U := by
  obtain ⟨hx, _, _, hac, hv, hd, _⟩ := hpath
  have hcont := continuous_of_local_ac hac
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage hcont).mem_nhds hzU)
  let a := z - ε / 2
  let b := z + ε / 2
  have haz : a < z := sub_lt_self _ (half_pos hε)
  have hzb : z < b := lt_add_of_pos_right _ (half_pos hε)
  have haxis (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ U := by
    apply hball
    have h₁ : z - ε / 2 ≤ t := ht.1
    have h₂ : t ≤ z + ε / 2 := ht.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hε, h₁], by linarith only [hε, h₂]⟩
  let P : ResolvedRayPhase E →L[ℝ] E :=
    (fst ℝ E (ℝ × E)).comp (snd ℝ TorusPhase (E × ℝ × E))
  have hPos : AbsolutelyContinuousOnInterval (fun t ↦ (x t).2.1) a b :=
    P.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a b)
  have hVel : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun s ↦ (x s).2.1) (resolvedRayVelocity k m Ω δ (x t) (v t)).2.1 t ∧
        speedLower ≤ speed (x t) (v t) ∧
        ‖(resolvedRayVelocity k m Ω δ (x t) (v t)).2.1 -
          speed (x t) (v t) • (x t).2.2.2‖ ≤ η * speed (x t) (v t) := by
    filter_upwards [hd, hv] with t ht hvt htI
    exact ⟨P.hasFDerivAt.comp_hasDerivAt t ht, hvel _ ⟨hx (mem_univ t), haxis t htI⟩ _ hvt⟩
  obtain ⟨l, hl, r, hr, hleft, hright⟩ := ray_axis_crossing haz hzb hPos hz
    (hcont.snd.snd.snd.continuousAt.continuousWithinAt)
    (fun t _ ↦ (hS (hx (mem_univ t))).2.2) hmin hn hcone hVel
  exact ⟨max l a, max_lt hl haz, min r b, lt_min hr hzb,
    fun t ht ↦ hleft t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩,
    fun t ht ↦ hright t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    fun t ht ↦ haxis t ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩⟩

/-- On a positive-magnitude interval the action is the log-magnitude increment
plus the integral of the constant part of the controlled rate. -/
theorem resolved_classTwo_action_eq_log_ratio_add
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q))
    {s t : ℝ} (hpositive : ∀ a ∈ uIcc s t, 0 < resolvedRayMagnitude k (x a)) :
    (∫ a in s..t, (2 * c + resolvedRayError k m Ω (x a)) * v a) =
      Real.log (resolvedRayMagnitude k (x t) / resolvedRayMagnitude k (x s)) +
        (2 * c - δ) * ∫ a in s..t, v a := by
  have hlog := resolved_classTwo_log_magnitude_ratio_eq_integral hpath
    (fun q hq ↦ (hk q hq).of_le (by norm_num))
    (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hkh hp hpositive
  have hv := intervalIntegrable_of_measurable_abs_le hpath.2.2.1 hpath.2.2.2.2.1 s t
  have hxcont := continuous_of_local_ac hpath.2.2.2.1
  have he : Continuous (fun a ↦ resolvedRayError k m Ω (x a)) := by
    rw [continuous_iff_continuousAt]
    intro a
    have hxa := hpath.1 (mem_univ a)
    exact (contDiffAt_resolved_rayError (n := 1) Ω
      (hk _ hxa) (hm _ hxa) (hp _ hxa)).continuousAt.comp hxcont.continuousAt
  have hrate : IntervalIntegrable (fun a ↦ (δ + resolvedRayError k m Ω (x a)) * v a)
      volume s t := hv.continuousOn_mul (continuous_const.add he).continuousOn
  rw [hlog, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hrate (hv.const_mul (2 * c - δ))]
  congr 1
  funext a
  ring

/-- Pointwise data for the orientation and escape estimates in the resolved
phase space. The two escape primitives pertain to the two orientations. -/
structure ResolvedRayOrientation (S : Set (ResolvedRayPhase E))
    (W : ResolvedRayPhase E → ℝ →ᵃ[ℝ] ResolvedRayPhase E) (C : ℝ) where
  /-- Radial orientation cosine off the center. -/
  cosine : ResolvedRayPhase E → ℝ
  /-- Escape coordinate off the center. -/
  escape : ResolvedRayPhase E → ℝ
  /-- Bounded escape primitives indexed by orientation. -/
  primitive : Bool → ResolvedRayPhase E → ℝ
  /-- Cartesian neighborhood on which the center cone applies. -/
  axis : Set (ResolvedRayPhase E)
  /-- Reference speed along the retained direction. -/
  speed : ResolvedRayPhase E → ℝ → ℝ
  /-- Half-width of the orientation band. -/
  n₀ : ℝ
  /-- Slope lower bound in the orientation band. -/
  γ : ℝ
  /-- Escape threshold. -/
  c₄ : ℝ
  /-- Lower bound for the escape coordinate. -/
  escapeLower : ℝ
  /-- Absolute bounds for the escape primitives. -/
  primitiveBound : Bool → ℝ
  /-- Positive lower bound for the reference speed at the center. -/
  speedLower : ℝ
  /-- Relative velocity error in the center cone. -/
  coneError : ℝ
  n₀_pos : 0 < n₀
  γ_pos : 0 < γ
  speedLower_pos : 0 < speedLower
  cone_narrow : n₀ * (1 + coneError) < 1 - coneError
  axis_open : IsOpen axis
  axis_mem : ∀ q ∈ S, q.2.1 = 0 → q ∈ axis
  cosine_cartesian : ∀ q ∈ S ∩ axis, q.2.1 ≠ 0 →
    cosine q = ⟪q.2.2.2, q.2.1⟫_ℝ / ‖q.2.1‖
  velocity_cone : ∀ q ∈ S ∩ axis, ∀ a, |a| ≤ C →
    speedLower ≤ speed q a ∧ ‖(W q a).2.1 - speed q a • q.2.2.2‖ ≤ coneError * speed q a
  cosine_smooth : ∀ q ∈ S, q.2.1 ≠ 0 → ContDiffAt ℝ 1 cosine q
  escape_smooth : ∀ q ∈ S, q.2.1 ≠ 0 → ContDiffAt ℝ 1 escape q
  primitive_smooth : ∀ (d : Bool) q, q ∈ S → q.2.1 ≠ 0 → ContDiffAt ℝ 1 (primitive d) q
  escape_lower : ∀ q ∈ S, q.2.1 ≠ 0 → escapeLower ≤ escape q
  primitive_bound : ∀ (d : Bool) q, q ∈ S → q.2.1 ≠ 0 →
    n₀ ≤ (if d then cosine q else -cosine q) → c₄ ≤ escape q →
    |primitive d q| ≤ primitiveBound d
  cosine_slope : ∀ q ∈ S, q.2.1 ≠ 0 → ∀ a, |a| ≤ C → |cosine q| ≤ n₀ →
    γ ≤ fderiv ℝ cosine q (W q a)
  escape_slope : ∀ (d : Bool) q, q ∈ S → q.2.1 ≠ 0 → ∀ a, |a| ≤ C →
    n₀ ≤ (if d then cosine q else -cosine q) → escape q ≤ c₄ →
    n₀ / 2 ≤ (if d then fderiv ℝ escape q (W q a) else -fderiv ℝ escape q (W q a))
  primitive_slope : ∀ (d : Bool) q, q ∈ S → q.2.1 ≠ 0 → ∀ a, |a| ≤ C →
    n₀ ≤ (if d then cosine q else -cosine q) → c₄ < escape q →
    n₀ / 2 ≤ (if d then fderiv ℝ (primitive d) q (W q a) + a
      else -(fderiv ℝ (primitive d) q (W q a) + a))

private theorem resolved_classTwo_ac_of_contDiffAt_off_center
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    {f : ResolvedRayPhase E → ℝ}
    (hf : ∀ q ∈ S, q.2.1 ≠ 0 → ContDiffAt ℝ 1 f q) :
    ∀ a b, a ≤ b → Icc a b ⊆ {t | (x t).2.1 = 0}ᶜ →
      AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
  intro a b hab hoff
  apply ac_comp_of_contDiffAt_on_image (hpath.2.2.2.1 a b)
  rintro _ ⟨t, ht, rfl⟩
  rw [uIcc_of_le hab] at ht
  exact hf _ (hpath.1 (mem_univ t)) (hoff ht)

private theorem resolved_classTwo_ae_deriv_of_contDiffAt_off_center
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    {f : ResolvedRayPhase E → ℝ}
    (hf : ∀ q ∈ S, q.2.1 ≠ 0 → ContDiffAt ℝ 1 f q) :
    ∀ᵐ t, (x t).2.1 ≠ 0 →
      deriv (fun s ↦ f (x s)) t = fderiv ℝ f (x t) (resolvedRayVelocity k m Ω δ (x t) (v t)) := by
  filter_upwards [hpath.2.2.2.2.2.1] with t ht hoff
  have h := (hf _ (hpath.1 (mem_univ t)) hoff).differentiableAt one_ne_zero
  exact (h.hasFDerivAt.comp_hasDerivAt t ht).deriv

/-- The incoming and outgoing orientation bounds follow from the Cartesian
velocity cone, including for a zero-magnitude path. -/
theorem ResolvedRayOrientation.center_jumps
    (g : ResolvedRayOrientation S (resolvedRayVelocity k m Ω δ) C)
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet) {z : ℝ} (hz : (x z).2.1 = 0) :
    (∃ l < z, ∀ t ∈ Ioo l z, g.cosine (x t) ≤ -g.n₀) ∧
    (∃ r > z, ∀ t ∈ Ioo z r, g.n₀ ≤ g.cosine (x t)) := by
  have hx (t : ℝ) : x t ∈ S := hpath.1 (mem_univ t)
  obtain ⟨l, hl, r, hr, hleft, hright, haxis⟩ :=
    resolved_classTwo_axis_crossing hpath hS g.axis_open g.speedLower_pos g.n₀_pos g.cone_narrow
      g.velocity_cone hz (g.axis_mem _ (hx z) hz)
  refine ⟨⟨l, hl, ?_⟩, ⟨r, hr, ?_⟩⟩
  · intro t ht
    obtain ⟨hoff, hcos⟩ := hleft t ht
    rw [g.cosine_cartesian _ ⟨hx t, haxis t ⟨ht.1.le, (ht.2.trans hr).le⟩⟩ hoff]
    exact hcos
  · intro t ht
    obtain ⟨hoff, hcos⟩ := hright t ht
    rw [g.cosine_cartesian _ ⟨hx t, haxis t ⟨(hl.trans ht.1).le, ht.2.le⟩⟩ hoff]
    exact hcos

variable [MeasurableSpace E] [BorelSpace E]

/-- Pointwise core and outer estimates in the resolved phase space. The allowed
cost of departing from the signed copy speed is linear in the control deviation.
The drift is computed from the actual differential of the phase primitive. -/
structure ResolvedRayWeightedGeometry
    (g : ResolvedRayOrientation S (resolvedRayVelocity k m Ω δ) C) (w : ℝ) where
  /-- Outer radial coordinate. -/
  κ : ResolvedRayPhase E → ℝ
  /-- Oriented angular gaps. -/
  gap : Bool → ResolvedRayPhase E → ℝ
  /-- Outer radial coefficient. -/
  R : ResolvedRayPhase E → ℝ
  /-- Radial defect. -/
  P : ResolvedRayPhase E → ℝ
  /-- Bounded phase primitive, extended into the core. -/
  Z : ResolvedRayPhase E → ℝ
  /-- Phase part of the expansion. -/
  phase : ResolvedRayPhase E → ℝ
  /-- Derivative of the primitive along signed time. -/
  phaseA : ResolvedRayPhase E → ℝ
  /-- Radial part of the expansion. -/
  radial : ResolvedRayPhase E → ℝ
  /-- Upper radial threshold defining the outer region. -/
  K : ℝ
  /-- Lower bound for the outer coordinate. -/
  κMin : ℝ
  /-- Upper bound for the phase primitive. -/
  ZMax : ℝ
  /-- Upper bound for the sum of angular gap and absolute radial defect. -/
  G : ℝ
  /-- Absolute bound for the resolved expansion error. -/
  D : ℝ
  /-- Upper bound for the signed radial defect. -/
  ε : ℝ
  /-- Loss in the radial speed lower bound. -/
  radialError : ℝ
  /-- Coefficient of the angular and radial errors. -/
  A : ℝ
  /-- Constant error in the rate estimate. -/
  rateLoss : ℝ
  /-- Constant error in the drift estimate. -/
  motionLoss : ℝ
  /-- Lower-bound loss for expansion inside the core. -/
  coreLoss : ℝ
  /-- Error in comparing expansion with the phase derivative. -/
  phaseLoss : ℝ
  /-- Absolute upper bound for the radial expansion contribution. -/
  radialLoss : ℝ
  /-- Uniform coefficient of the vanishing control error. -/
  controlLoss : ℝ
  κ_smooth : ∀ q ∈ S, ContDiffAt ℝ 1 κ q
  Z_smooth : ∀ q ∈ S, ContDiffAt ℝ 1 Z q
  κ_measurable : Measurable κ
  gap_measurable : ∀ d, Measurable (gap d)
  R_measurable : Measurable R
  P_measurable : Measurable P
  κ_lower : ∀ q ∈ S, κMin ≤ κ q
  Z_upper : ∀ q ∈ S, Z q ≤ ZMax
  gap_bound : ∀ d q, q ∈ S → κ q ≤ K →
    0 ≤ gap d q / R q ∧ gap d q / R q + |P q| ≤ G
  error_bound : ∀ q ∈ S, |resolvedRayError k m Ω q| ≤ D
  G_nonneg : 0 ≤ G
  ε_nonneg : 0 ≤ ε
  radialError_nonneg : 0 ≤ radialError
  A_nonneg : 0 ≤ A
  rateLoss_nonneg : 0 ≤ rateLoss
  motionLoss_nonneg : 0 ≤ motionLoss
  coreLoss_nonneg : 0 ≤ coreLoss
  phaseLoss_nonneg : 0 ≤ phaseLoss
  radialLoss_nonneg : 0 ≤ radialLoss
  controlLoss_nonneg : 0 ≤ controlLoss
  budget : max C 1 *
      (2 * A * (4 * (2 * ε + radialError) + √(4 * (2 * ε + radialError))) +
        (rateLoss + motionLoss)) + C * max coreLoss (phaseLoss + radialLoss) < 1 / 2
  core : ∀ q ∈ S, K < κ q → ∀ a, |a| ≤ C →
    -coreLoss ≤ resolvedRayError k m Ω q ∧
      fderiv ℝ Z q (resolvedRayVelocity k m Ω δ q a) = 0
  outer : ∀ (d : Bool) q, q ∈ S → q.2.1 ≠ 0 →
    g.n₀ ≤ (if d then g.cosine q else -g.cosine q) →
    resolvedRayMagnitude k q < classTwoThreshold → κ q ≤ K → ∀ a, |a| ≤ C →
    let loss := controlLoss * |a - (if d then w else -w)|
    let W := resolvedRayVelocity k m Ω δ q a
    0 ≤ gap d q ∧ 0 < R q ∧ P q ≤ ε ∧
      (gap d q / R q) / 4 - P q - (radialError + loss) ≤
        (if d then fderiv ℝ κ q W else -fderiv ℝ κ q W) ∧
      phaseA q - phaseLoss ≤ phase q ∧ |radial q| ≤ radialLoss ∧
      |resolvedRayError k m Ω q - (phase q + radial q)| ≤
        A * (gap d q / R q + √(gap d q / R q)) + rateLoss + loss ∧
      |a * phaseA q + fderiv ℝ Z q W| ≤
        A * (gap d q / R q + |P q| + √(gap d q / R q)) + motionLoss + loss

private theorem exists_end_tail_of_eventually {d : Bool} {p : ℝ → Prop}
    (h : ∀ᶠ t in (if d then atTop else atBot), p t) :
    ∃ T : ℝ, ∀ t ∈ (if d then Ici T else Iic T), p t := by
  cases d
  · exact eventually_atBot.mp h
  · exact eventually_atTop.mp h

private theorem exists_common_end_tail (d : Bool) (T U : ℝ) :
    ∃ V : ℝ, (if d then Ici V else Iic V) ⊆ (if d then Ici T else Iic T) ∧
      (if d then Ici V else Iic V) ⊆ (if d then Ici U else Iic U) := by
  cases d
  · exact ⟨min T U, Iic_subset_Iic.mpr (min_le_left _ _), Iic_subset_Iic.mpr (min_le_right _ _)⟩
  · exact ⟨max T U, Ici_subset_Ici.mpr (le_max_left _ _), Ici_subset_Ici.mpr (le_max_right _ _)⟩

private theorem ae_copy_modulus_on_oriented_end {f v ρ : ℝ → ℝ} {w : ℝ} {d : Bool}
    (hw : 0 < w) (hf : ∀ t, 0 ≤ f t)
    (hlim : Tendsto f (if d then atTop else atBot) (𝓝 0))
    (hρ : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Ico 0 r, ρ y ≤ ε)
    (hbranch : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, f t < classTwoThreshold) →
      ∃ a, (a = w ∨ a = -w) ∧ ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ ρ (f t))
    (hclose : ∀ ε > 0, ∃ T : ℝ, ∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T),
      |v t - (if d then w else -w)| ≤ ε) :
    ∃ T : ℝ, (∀ t ∈ (if d then Ici T else Iic T), f t < classTwoThreshold) ∧
      ∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T),
        |v t - (if d then w else -w)| ≤ ρ (f t) := by
  obtain ⟨r, hr, hmod⟩ := hρ (w / 2) (half_pos hw)
  have hthreshold : 0 < classTwoThreshold := by norm_num [classTwoThreshold]
  obtain ⟨T, hT⟩ := exists_end_tail_of_eventually
    ((tendsto_order.1 hlim).2 _ (lt_min hthreshold hr))
  have hsmall t ht := (hT t ht).trans_le (min_le_left classTwoThreshold r)
  obtain ⟨a, ha, hdev⟩ := hbranch _ (by cases d; exact isPreconnected_Iic; exact isPreconnected_Ici)
    hsmall
  suffices heq : a = (if d then w else -w) by
    subst a
    exact ⟨T, hsmall, hdev⟩
  obtain ⟨U, hU⟩ := hclose (w / 2) (half_pos hw)
  obtain ⟨V, hVT, hVU⟩ := exists_common_end_tail d T U
  let I := if d then Ici V else Iic V
  have hI : MeasurableSet I := by cases d; exact measurableSet_Iic; exact measurableSet_Ici
  have hvI : volume I = ⊤ := by cases d; exact Real.volume_Iic; exact Real.volume_Ici
  have : (ae (volume.restrict I)).NeBot := ae_neBot.mpr fun hz ↦ by
    have he := congrArg (fun μ : Measure ℝ ↦ μ univ) hz
    rw [Measure.restrict_apply_univ, hvI, FunLike.coe_zero, Pi.zero_apply] at he
    exact ENNReal.top_ne_zero he
  have hae : ∀ᵐ t ∂volume.restrict I,
      |v t - a| ≤ w / 2 ∧ |v t - (if d then w else -w)| ≤ w / 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVT hdev,
      ae_restrict_of_ae_restrict_of_subset hVU hU, ae_restrict_mem (μ := volume) hI]
      with t ht htu htI
    exact ⟨ht.trans (hmod _ ⟨hf t, (hT t (hVT htI)).trans_le (min_le_right _ _)⟩), htu⟩
  obtain ⟨t, hta, htd⟩ := hae.exists
  cases d <;> rcases ha with ha | ha
  · rw [ha] at hta
    change |v t - -w| ≤ w / 2 at htd
    have h₁ := (abs_le.mp hta).1
    have h₂ := (abs_le.mp htd).2
    linarith only [h₁, h₂, hw]
  · exact ha
  · exact ha
  · rw [ha] at hta
    change |v t - w| ≤ w / 2 at htd
    have h₁ := (abs_le.mp htd).1
    have h₂ := (abs_le.mp hta).2
    linarith only [h₁, h₂, hw]

private theorem tendsto_modulus_zero_on_end {f ρ : ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ t, 0 ≤ f t) (hlim : Tendsto f l (𝓝 0))
    (hρ₀ : ∀ r, 0 ≤ ρ r) (hρ : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Ico 0 r, ρ y ≤ ε) :
    Tendsto (fun t ↦ ρ (f t)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr ↦ .of_forall fun t ↦ hr.trans_le (hρ₀ _), ?_⟩
  intro r hr
  obtain ⟨s, hs, hbound⟩ := hρ (r / 2) (half_pos hr)
  filter_upwards [(tendsto_order.1 hlim).2 s hs] with t ht
  exact (hbound _ ⟨hf t, ht⟩).trans_lt (half_lt_self hr)

omit [BorelSpace E] in
private theorem ResolvedRayWeightedGeometry.regional_on_end
    {g : ResolvedRayOrientation S (resolvedRayVelocity k m Ω δ) C}
    (h : ResolvedRayWeightedGeometry g w)
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    {ρ : ℝ → ℝ} {d : Bool}
    (hw : 0 < w) (hf : ∀ t, 0 ≤ resolvedRayMagnitude k (x t))
    (hρ₀ : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Ico 0 r, ρ y ≤ ε)
    (hbranch : ∀ I : Set ℝ, IsPreconnected I →
      (∀ t ∈ I, resolvedRayMagnitude k (x t) < classTwoThreshold) →
      ∃ a, (a = w ∨ a = -w) ∧
        ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ ρ (resolvedRayMagnitude k (x t)))
    (hOrient : ∃ T : ℝ, ∀ t ∈ (if d then Ici T else Iic T),
      (x t).2.1 ≠ 0 ∧ g.n₀ ≤ (if d then g.cosine (x t) else -g.cosine (x t)))
    (hlim : Tendsto (fun t ↦ resolvedRayMagnitude k (x t)) (if d then atTop else atBot) (𝓝 0))
    (hclose : ∀ ε > 0, ∃ T : ℝ, ∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T),
      |v t - (if d then w else -w)| ≤ ε) :
    let loss := fun t ↦ h.controlLoss * ρ (resolvedRayMagnitude k (x t))
    let κ := fun t ↦ h.κ (x t)
    let Z := fun t ↦ h.Z (x t)
    let drift := fun t ↦ v t * h.phaseA (x t) + deriv Z t
    Tendsto loss (if d then atTop else atBot) (𝓝 0) ∧
    ∃ T : ℝ,
      (∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T), h.K < κ t →
        -h.coreLoss ≤ resolvedRayError k m Ω (x t) ∧ deriv Z t = 0) ∧
      (∀ᵐ t ∂volume.restrict (if d then Ici T else Iic T), κ t ≤ h.K →
        let q := x t
        let gap := h.gap d q / h.R q
        (0 ≤ h.gap d q ∧ 0 < h.R q ∧ h.P q ≤ h.ε ∧
          gap / 4 - h.P q - (h.radialError + loss t) ≤ (if d then deriv κ t else -deriv κ t)) ∧
        (h.phaseA q - h.phaseLoss ≤ h.phase q ∧ |h.radial q| ≤ h.radialLoss ∧
          |resolvedRayError k m Ω q - (h.phase q + h.radial q)| ≤
            h.A * (gap + √gap) + h.rateLoss + |loss t| ∧
          v t * h.phaseA q = -deriv Z t + drift t ∧
          |drift t| ≤ h.A * (gap + |h.P q| + √gap) + h.motionLoss + |loss t|)) := by
  dsimp only
  have hlimρ := tendsto_modulus_zero_on_end hf hlim hρ₀ hρ
  have hconst : Tendsto (fun _ : ℝ ↦ h.controlLoss) (if d then atTop else atBot)
      (𝓝 h.controlLoss) := tendsto_const_nhds
  have hloss := hconst.mul hlimρ
  refine ⟨by simpa only [mul_zero] using hloss, ?_⟩
  obtain ⟨T, hT, ha⟩ := ae_copy_modulus_on_oriented_end hw hf hlim hρ hbranch hclose
  obtain ⟨L, hL⟩ := hOrient
  obtain ⟨U, hUT, hUL⟩ := exists_common_end_tail d T L
  have hmU : MeasurableSet (if d then Ici U else Iic U) := by
    cases d
    · exact measurableSet_Iic
    · exact measurableSet_Ici
  obtain ⟨hx, _, _, _, hv, hd, _⟩ := hpath
  have hderiv {f : ResolvedRayPhase E → ℝ} (hsmooth : ∀ q ∈ S, ContDiffAt ℝ 1 f q) :
      ∀ᵐ t, deriv (fun s ↦ f (x s)) t =
        fderiv ℝ f (x t) (resolvedRayVelocity k m Ω δ (x t) (v t)) := by
    filter_upwards [hd] with t ht
    exact (((hsmooth _ (hx (mem_univ t))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t ht).deriv
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hv, ae_restrict_of_ae (hderiv h.Z_smooth)]
      with t htV htZ htK
    rw [htZ]
    exact h.core _ (hx (mem_univ t)) htK _ htV
  · filter_upwards [ae_restrict_of_ae hv, ae_restrict_of_ae (hderiv h.κ_smooth),
      ae_restrict_of_ae (hderiv h.Z_smooth), ae_restrict_of_ae_restrict_of_subset hUT ha,
      ae_restrict_mem (μ := volume) hmU] with t htV htκ htZ htdev htU htK
    obtain ⟨hoff, hn⟩ := hL t (hUL htU)
    obtain ⟨hJ, hR, hP, hrad, hphase, hr, he, hdrift⟩ :=
      h.outer d _ (hx (mem_univ t)) hoff hn (hT t (hUT htU)) htK _ htV
    have hle := mul_le_mul_of_nonneg_left htdev h.controlLoss_nonneg
    have hnonneg := mul_nonneg h.controlLoss_nonneg (hρ₀ (resolvedRayMagnitude k (x t)))
    rw [htκ, htZ, abs_of_nonneg hnonneg]
    refine ⟨⟨hJ, hR, hP, ?_⟩, hphase, hr, ?_, ?_, ?_⟩
    · exact (sub_le_sub_left (add_le_add_right hle _) _).trans hrad
    · exact he.trans (add_le_add_right hle _)
    · ring
    · exact hdrift.trans (add_le_add_right hle _)

/-- Pointwise orientation and regional estimates imply the class (ii) growth
condition for the actual resolved action. The magnitude and copy hypotheses of
the scalar growth theorem are derived from the path. The control error on each
oriented zero-magnitude end is bounded by the path's modulus. -/
theorem ResolvedRayWeightedGeometry.oriented_weighted_growth
    {g : ResolvedRayOrientation S (resolvedRayVelocity k m Ω δ) C}
    (h : ResolvedRayWeightedGeometry g w)
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k)
    (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q))
    (hδ : δ < 1) (hw : 1 ≤ w) :
    ((g.n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop) ∧
      ∀ a ≥ 3 / 4, 0 < limsup (fun T ↦
        (∫ t in 0..T, (2 * a + resolvedRayError k m Ω (x t)) * v t) / T) atTop) ∨
    ((g.n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) ∧
      ∀ a ≥ 3 / 4, 0 < limsup (fun T ↦
        (∫ t in 0..(-T), (2 * a + resolvedRayError k m Ω (x t)) * v t) / T) atTop) := by
  let f := fun t ↦ resolvedRayMagnitude k (x t)
  let κ := fun t ↦ h.κ (x t)
  let Z := fun t ↦ h.Z (x t)
  let e := fun t ↦ resolvedRayError k m Ω (x t)
  let centers := {t | (x t).2.1 = 0}
  have hx (t : ℝ) : x t ∈ S := hpath.1 (mem_univ t)
  have hxcont := continuous_of_local_ac hpath.2.2.2.1
  have hmag (t : ℝ) : resolvedRayAmbientMagnitude k (x t) = f t :=
    resolved_rayAmbientMagnitude_eq (hS (hx t))
  have hrange (t : ℝ) : f t ∈ Icc 0 M := hmag t ▸ hpath.2.1 t
  obtain ⟨hfAC, hfD⟩ := resolved_classTwo_magnitude_ac_and_ae_hasDerivAt hpath
    (fun q hq ↦ (hk q hq).of_le (by norm_num))
    (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hkh hp
  have hecont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (contDiffAt_resolved_rayError (n := 1) Ω
      (hk _ (hx t)) (hm _ (hx t)) (hp _ (hx t))).continuousAt.comp hxcont.continuousAt
  obtain ⟨ρ, hρmono, hρ₀, _, hρ, hsign⟩ := hpath.2.2.2.2.2.2
  have hbranch (I : Set ℝ) (hI : IsPreconnected I) (hsmall : ∀ t ∈ I, f t < classTwoThreshold) :
      ∃ a, (a = w ∨ a = -w) ∧
        ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ ρ (f t) ∧ (f t = 0 → v t = a) := by
    obtain ⟨a, ha, ht⟩ := hsign I hI fun t ht ↦ (hmag t).trans_lt (hsmall t ht)
    refine ⟨a, ha, ht.mono fun t ht ↦ ?_⟩
    simpa only [hmag] using ht.2
  let err := fun t ↦ h.controlLoss * ρ (f t)
  have herrm : AEMeasurable err volume :=
    (measurable_const.mul (hρmono.measurable.comp (continuous_of_local_ac hfAC).measurable)).aemeasurable
  have herrBound : ∀ᵐ t, |err t| ≤ h.controlLoss * ρ M := .of_forall fun t ↦ by
    dsimp only [err]
    rw [abs_of_nonneg (mul_nonneg h.controlLoss_nonneg (hρ₀ _))]
    exact mul_le_mul_of_nonneg_left (hρmono (hrange t).2) h.controlLoss_nonneg
  have hAC {F : ResolvedRayPhase E → ℝ} (hF : ∀ q ∈ S, ContDiffAt ℝ 1 F q) (t : ℝ) :
      AbsolutelyContinuousOnInterval (fun s ↦ F (x s)) 0 t := by
    apply ac_comp_of_contDiffAt_on_image (hpath.2.2.2.1 0 t)
    rintro _ ⟨s, _, rfl⟩
    exact hF _ (hx s)
  have hD {F : ResolvedRayPhase E → ℝ}
      (hF : ∀ q ∈ S, q.2.1 ≠ 0 → ContDiffAt ℝ 1 F q) :=
    resolved_classTwo_ae_deriv_of_contDiffAt_off_center hpath hF
  have hbound := hpath.2.2.2.2.1
  have hdn : ∀ᵐ t, t ∉ centers → |g.cosine (x t)| ≤ g.n₀ →
      g.γ ≤ deriv (fun s ↦ g.cosine (x s)) t := by
    filter_upwards [hD g.cosine_smooth, hbound] with t ht htV hoff hn
    rw [ht hoff]
    exact g.cosine_slope _ (hx t) hoff _ htV hn
  have hdEscape (d : Bool) : ∀ᵐ t, t ∉ centers →
      g.n₀ ≤ (if d then g.cosine (x t) else -g.cosine (x t)) → g.escape (x t) ≤ g.c₄ →
      g.n₀ / 2 ≤ (if d then deriv (fun s ↦ g.escape (x s)) t
        else -deriv (fun s ↦ g.escape (x s)) t) := by
    filter_upwards [hD g.escape_smooth, hbound] with t ht htV hoff hn he
    rw [ht hoff]
    exact g.escape_slope d _ (hx t) hoff _ htV hn he
  have hdF (d : Bool) : ∀ᵐ t, t ∉ centers →
      g.n₀ ≤ (if d then g.cosine (x t) else -g.cosine (x t)) → g.c₄ < g.escape (x t) →
      g.n₀ / 2 ≤ (if d then deriv (fun s ↦ g.primitive d (x s)) t + v t
        else -(deriv (fun s ↦ g.primitive d (x s)) t + v t)) := by
    filter_upwards [hD (g.primitive_smooth d), hbound] with t ht htV hoff hn he
    rw [ht hoff]
    exact g.primitive_slope d _ (hx t) hoff _ htV hn he
  have hregional (d : Bool) := h.regional_on_end hpath (d := d) (zero_lt_one.trans_le hw)
    (fun t ↦ (hrange t).1) hρ₀ hρ
    (fun I hI hs ↦ by
      obtain ⟨a, ha, hdev⟩ := hbranch I hI hs
      exact ⟨a, ha, hdev.mono fun _ ht ↦ ht.1⟩)
  apply class_two_oriented_weighted_growth
    (centers := centers) (n := fun t ↦ g.cosine (x t)) (escape := fun t ↦ g.escape (x t))
    (Fplus := fun t ↦ g.primitive true (x t)) (Fminus := fun t ↦ g.primitive false (x t))
    (k := f) (e := e) (κ := κ) (Z := Z)
    (Jplus := fun t ↦ h.gap true (x t)) (Jminus := fun t ↦ h.gap false (x t))
    (R := fun t ↦ h.R (x t)) (P := fun t ↦ h.P (x t)) (errPlus := err) (errMinus := err)
    (phase := fun t ↦ h.phase (x t)) (phaseA := fun t ↦ h.phaseA (x t))
    (radial := fun t ↦ h.radial (x t)) (drift := fun t ↦ v t * h.phaseA (x t) + deriv Z t)
    g.n₀_pos g.γ_pos (isClosed_resolved_classTwo_centers hpath)
    (resolved_classTwo_ac_of_contDiffAt_off_center hpath g.cosine_smooth) hdn
    (fun _ hz ↦ (g.center_jumps hpath hS hz).1) (fun _ hz ↦ (g.center_jumps hpath hS hz).2)
    (resolved_classTwo_ac_of_contDiffAt_off_center hpath g.escape_smooth)
    (fun t ht ↦ g.escape_lower _ (hx t) ht)
    (hdEscape true)
    ((hdEscape false).mono fun _ ht hoff hn he ↦ le_neg.mp (ht hoff (le_neg.mpr hn) he))
    (resolved_classTwo_ac_of_contDiffAt_off_center hpath (g.primitive_smooth true))
    (resolved_classTwo_ac_of_contDiffAt_off_center hpath (g.primitive_smooth false))
    (fun t ht hn he ↦ g.primitive_bound true _ (hx t) ht hn he)
    (fun t ht hn he ↦ g.primitive_bound false _ (hx t) ht (le_neg.mpr hn) he)
    (hdF true)
    ((hdF false).mono fun _ ht hoff hn he ↦ le_neg.mp (ht hoff (le_neg.mpr hn) he))
    (fun t ↦ (hrange t).1) (fun t ↦ (hrange t).2) (hfAC 0) hfD
    hpath.2.2.1.aemeasurable hecont.measurable.aemeasurable hbound
    (.of_forall fun t ↦ h.error_bound _ (hx t))
    hδ (show 0 < classTwoThreshold by norm_num [classTwoThreshold]) hw hρ hbranch
    (hAC h.κ_smooth) (h.κ_measurable.comp hxcont.measurable) (fun t ↦ h.κ_lower _ (hx t))
    ((h.gap_measurable true).comp hxcont.measurable) ((h.gap_measurable false).comp hxcont.measurable)
    (h.R_measurable.comp hxcont.measurable) (h.P_measurable.comp hxcont.measurable)
    (.of_forall fun t ↦ h.gap_bound true _ (hx t)) (.of_forall fun t ↦ h.gap_bound false _ (hx t))
    h.G_nonneg herrm herrBound herrm herrBound (hAC h.Z_smooth) (fun t ↦ h.Z_upper _ (hx t))
    h.ε_nonneg h.radialError_nonneg h.A_nonneg h.rateLoss_nonneg h.motionLoss_nonneg
    h.coreLoss_nonneg h.phaseLoss_nonneg h.radialLoss_nonneg h.budget
  · exact hregional true
  · intro horient
    obtain ⟨T, hT⟩ := horient
    exact hregional false ⟨T, fun t ht ↦ ⟨(hT t ht).1, le_neg.mpr (hT t ht).2⟩⟩

/-- The pointwise geometry discharges the growth hypothesis for the pressure-free
action of each class (ii) path, in its original time parameter. -/
theorem ResolvedRayWeightedGeometry.classTwo_growth
    {g : ResolvedRayOrientation S (resolvedRayVelocity k m Ω δ) C}
    (h : ResolvedRayWeightedGeometry g w)
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w b
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    (hk : ∀ q ∈ S, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ S, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k)
    (hp : ∀ q ∈ S, 0 < k (resolvedRayUnit q))
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ c) :
    0 < limsup (fun T ↦ (∫ t in 0..T, (2 * c + resolvedRayError k m Ω (x t)) * v t) / T) atTop ∨
      0 < limsup (fun T ↦ (∫ t in 0..(-T), (2 * c + resolvedRayError k m Ω (x t)) * v t) / T) atTop :=
  (h.oriented_weighted_growth hpath hS hk hm hkh hp hδ hw).imp
    (fun hplus ↦ hplus.2 c hc) (fun hminus ↦ hminus.2 c hc)

end NLW
