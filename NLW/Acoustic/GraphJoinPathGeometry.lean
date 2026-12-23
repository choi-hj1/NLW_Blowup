module

public import NLW.Acoustic.GraphJoinRayGrowth
public import NLW.Acoustic.GraphPositiveRayEscape
public import NLW.Acoustic.GraphJoinBandGeometry
import NLW.Scalar.HighAction
import NLW.Scalar.HighMagnitude
import NLW.Scalar.OrientedGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Pathwise geometry for complete joined-graph rays

The packet exclusion is a property of complete class (i) paths. In particular,
the upper magnitude bound may depend on the path, but the null-arc comparison
and the threshold above which the sign is fixed do not. The geometric input
for the finite branch is stated on those paths, not on every state and control.

The first-jet endpoint margins by themselves cannot imply class (i) geometry.
For example, consider the smooth periodic phase correction
`f(a,x) = (‖x‖² - 1) sin(N a) / (2 N)` on `‖x‖ < 5/4`, with `N ≥ 10`.
Its phase slope is at least `1/2`, and `‖∇f‖ + ⟪∇f,x⟫ ≤ (‖x‖ + ‖x‖²)/N`,
so the timelike margin can be `1/2`. At angle zero the spatial jet vanishes,
and in the cutoff-one region the graph principal blocks are `1`, `w x`,
`w² (x xᵀ - I)` with `w = (1 + ‖x‖²)/2`; hence `k = w ‖ζ‖` there.
Under `v = 0` the angle stays fixed and the spatial Hamilton equations have
`x = (cos s, sin s, 0)`, `ζ = (-sin s, cos s, 0)` as a complete ray of
magnitude one. This example tests only the endpoint inequalities, not the
radial and packet construction. Thus proving geometry for the frozen base
needs the latter construction's higher-jet and separation estimates.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace ContDiff

namespace NLW

/-- The fixed-sign part of the condition of class (i) in Proposition 7.1. -/
@[expose] def rayFixedSignAbove (l v : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, M < l t) →
    (∀ᵐ t ∂volume.restrict I, v t = 1) ∨ (∀ᵐ t ∂volume.restrict I, v t = -1)

/-- Regional requirements on scalar coordinates along one complete ray. The
cosine implication is only almost everywhere on this ray: in the packets its
antecedent is to be ruled out by the excursion and tangency arguments. -/
@[expose] def rayPathRegionalEstimates (centers : Set ℝ)
    (n escape P v : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ) : Prop :=
  0 < n₀ ∧ 0 < γ ∧ IsClosed centers ∧
  (∀ a b, a ≤ b → Icc a b ⊆ centersᶜ →
    AbsolutelyContinuousOnInterval n a b ∧ AbsolutelyContinuousOnInterval escape a b ∧
      AbsolutelyContinuousOnInterval P a b) ∧
  (∀ z ∈ centers, (∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀) ∧
                  (∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t)) ∧
  (∀ t ∉ centers, Bescape ≤ escape t ∧ |P t| ≤ BP) ∧
  (∀ᵐ t ∂volume, t ∉ centers → |n t| ≤ n₀ → γ ≤ deriv n t) ∧
  (∀ᵐ t ∂volume, t ∉ centers → escape t ≤ c₄ →
    (n₀ ≤ n t → n₀ / 2 ≤ deriv escape t) ∧
    (n t ≤ -n₀ → deriv escape t ≤ -(n₀ / 2))) ∧
  (∀ᵐ t ∂volume, t ∉ centers → c₄ < escape t →
    (n₀ ≤ n t → n₀ / 2 ≤ deriv P t + v t) ∧
    (n t ≤ -n₀ → deriv P t + v t ≤ -(n₀ / 2)))

/-- The pathwise replacement for the pointwise band geometry, restricted to
class (i). Here `M` is the fixed-sign threshold, not the path's magnitude cap. -/
@[expose] def torusBandPathGeometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set (TorusRayPhase E)) (k : TorusRayPhase E → ℝ)
    (Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E) (M : ℝ) : Prop :=
  ∀ (Cp : ℝ) (y : ℝ → TorusRayPhase E) (v : ℝ → ℝ),
    single_band_admissible_path S k Cp 1 Z y v → rayFixedSignAbove (k ∘ y) v M →
    ∃ (n escape P : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ),
      rayPathRegionalEstimates {t | (y t).2.1 = 0} n escape P v n₀ γ c₄ Bescape BP

/-- Time-domain regional estimates give the signed average (7.3), including the correctly oriented
past. -/
theorem rayPathRegionalEstimates.positive_oriented_control_liminf
    {centers : Set ℝ} {n escape P v : ℝ → ℝ} {n₀ γ c₄ Bescape BP C : ℝ}
    (h : rayPathRegionalEstimates centers n escape P v n₀ γ c₄ Bescape BP)
    (hv : AEMeasurable v volume) (hvb : ∀ᵐ t ∂volume, |v t| ≤ C) :
    0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
    0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop := by
  obtain ⟨h₀, hγ, hc, hac, hj, hb, hn, he, hp⟩ := h
  rcases oriented_control_liminf_of_center_jumps h₀ hγ hc (fun a b hab h ↦ (hac a b hab h).1)
    hn (fun z hz ↦ (hj z hz).1) (fun z hz ↦ (hj z hz).2)
    (fun a b hab h ↦ (hac a b hab h).2.1) (fun t ht ↦ (hb t ht).1)
    (he.mono fun _ h ht hs hr ↦ (h ht hr).1 hs)
    (he.mono fun _ h ht hs hr ↦ (h ht hr).2 hs)
    (fun a b hab h ↦ (hac a b hab h).2.2) (fun a b hab h ↦ (hac a b hab h).2.2)
    (fun t ht _ _ ↦ (hb t ht).2) (fun t ht _ _ ↦ (hb t ht).2)
    (hp.mono fun _ h ht hs hr ↦ (h ht hr).1 hs)
    (hp.mono fun _ h ht hs hr ↦ (h ht hr).2 hs) hv hvb with h | h
  · exact Or.inl ((half_pos h₀).trans_le h.2)
  · exact Or.inr ((half_pos h₀).trans_le h.2)

/-- A trapped bounded ray with zero control is a direct obstruction to
class (i) path geometry, regardless of the choice of coordinates. -/
theorem not_torusBandPathGeometry_of_zero_control
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E} {M Cp : ℝ}
    {y : ℝ → TorusRayPhase E}
    (hpath : single_band_admissible_path S k Cp 1 Z y (fun _ ↦ 0))
    (hM : Cp ≤ M) : ¬ torusBandPathGeometry S k Z M := by
  intro h
  have hsign : rayFixedSignAbove (k ∘ y) (fun _ ↦ 0) M := by
    intro I _ hhigh
    have hI : I = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦
      ((hpath.2.1 t).2.trans hM).not_gt (hhigh t ht)
    rw [hI, Measure.restrict_empty]
    exact Or.inl (ae_zero.symm ▸ Filter.eventually_bot)
  obtain ⟨n, escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := h Cp y _ hpath hsign
  have hzero := hg.positive_oriented_control_liminf (C := 1)
    aemeasurable_const (.of_forall fun _ ↦ by simp)
  simp only [intervalIntegral.integral_zero, zero_div, liminf_const, lt_irrefl, or_self] at hzero

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}

local notation "R" => highCompactRadius (E := E)
local notation "W" => highCompactRayVelocity k m Ω δ
local notation "err" => resolvedRayError k m Ω
local notation "lift" => fun x l ↦ resolvedRayBlowDown (highRayWithMagnitude k x l)

/-- Lift the bounded finite high ray to class (i), retaining the sign law on
excursions above the rescaled join threshold. -/
theorem high_control_liminf_of_torus_band_path_geometry
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ} {l₀ M Cp : ℝ}
    (hxK : ∀ t, x t ∈ K)
    (hS : ∀ q ∈ K, ∀ l > 0, lift q l ∈ S)
    (geo : torusBandPathGeometry S k (torusRayVelocity k m Ω δ) M)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ∀ q ∈ K, ContDiffAt ℝ 1 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, DifferentiableAt ℝ m (resolvedRayUnit q))
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t ∂volume, HasDerivAt x (W (x t) (v t)) t)
    (hr : ∀ t, R (x t) < 1)
    (hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ R (x s))
      (R (x t) * (1 - R (x t)) * (δ + err (x t)) * v t) t)
    (hmag : ∀ t, (R (x t) / (1 - R (x t))) / l₀ ∈ Icc 1 Cp)
    (hsign : rayFixedSignAbove (fun t ↦ (R (x t) / (1 - R (x t))) / l₀) v M)
    (hv : Measurable v) (hvb : ∀ᵐ t ∂volume, |v t| ≤ 1) :
    0 < liminf (fun t ↦ (∫ u in 0..t, v u) / t) atTop ∨
      0 < liminf (fun t ↦ (∫ u in 0..(-t), v u) / t) atTop := by
  let l (t : ℝ) := (R (x t) / (1 - R (x t))) / l₀
  have hl (t : ℝ) : 0 < l t := zero_lt_one.trans_le (hmag t).1
  have hlac (a b : ℝ) : AbsolutelyContinuousOnInterval l a b := by
    simpa only [l, div_eq_inv_mul, Function.comp_apply] using
      (absolutelyContinuousOnInterval_uncompact_magnitude
        ((highCompactRadius (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval (hx a b))
        (fun t _ ↦ hr t)).const_mul l₀⁻¹
  have hld : ∀ᵐ t ∂volume, HasDerivAt l (((δ + err (x t)) * v t) * l t) t := by
    filter_upwards [hR] with t ht
    have h := hasDerivAt_uncompact_magnitude (f := (δ + err (x t)) * v t)
      (ht.congr_deriv (mul_assoc _ _ _)) (hr t)
    exact (h.div_const l₀).congr_deriv (mul_div_assoc _ _ _)
  obtain ⟨hac, hderiv⟩ := high_ray_blowDown_ac_and_ae_hasDerivAt hkh hmh
    (fun t ↦ hk _ (hxK t)) (fun t ↦ hm _ (hxK t)) (fun t ↦ hp _ (hxK t))
    hl hx hlac hd hld
  let y (t : ℝ) := lift (x t) (l t)
  have heq (t : ℝ) : k (y t) = l t := high_ray_withMagnitude_magnitude hkh (hp _ (hxK t)) (hl t)
  have hpath : single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) y v :=
    ⟨fun t _ ↦ hS _ (hxK t) _ (hl t), fun t ↦ heq t ▸ hmag t, hv, hac, hderiv, hvb⟩
  obtain ⟨n, escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := geo Cp y v hpath
    (fun I hI h ↦ hsign I hI (fun t ht ↦ by
      change M < l t
      rw [← heq t]
      exact h t ht))
  exact hg.positive_oriented_control_liminf hv.aemeasurable hvb

/-- Section 8.10, step 3 of the proof of Proposition 8.1: the bounded finite branch uses pathwise
class (i) geometry, while the infinite and escaping branches use signed physical null arcs. -/
theorem high_compact_ray_action_limsup_pos_of_path_geometry
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {x : ℝ → ResolvedRayPhase E} {v σ : ℝ → ℝ} {L : ℝ≥0} {l₀ c₀ C₀ : ℝ}
    (hK : IsCompact K) (hxK : ∀ t, x t ∈ K)
    (hl₀ : 0 < l₀) (hr : ∀ q ∈ K, R q ∈ Icc (l₀ / (1 + l₀)) 1)
    (hk : ∀ q ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hS : ∀ q ∈ K, ∀ l > 0, lift q l ∈ S)
    (geo : torusBandPathGeometry S k (torusRayVelocity k m Ω δ) (10 / l₀))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase E) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀))
    (hLip : LipschitzWith L x) (hv : Measurable v)
    (hd : ∀ᵐ t ∂volume, |v t| ≤ 1 ∧ HasDerivAt x (W (x t) (v t)) t)
    (hσc : Continuous σ) (hσ : ∀ t, (10 : ℝ) / 11 < R (x t) → σ t = 1 ∨ σ t = -1)
    (hvσ : ∀ᵐ t ∂volume, (10 : ℝ) / 11 < R (x t) → v t = σ t) :
    0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + err (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + err (x s)) * v s) / t) atTop := by
  have hxac (a b : ℝ) : AbsolutelyContinuousOnInterval x a b :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hrc (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ R (x t)) a b :=
    (highCompactRadius (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval (hxac a b)
  have hV : ∀ᵐ t ∂volume, |v t| ≤ 1 := hd.mono fun _ ht ↦ ht.1
  have hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ R (x s))
      (R (x t) * (1 - R (x t)) * (δ + err (x t)) * v t) t :=
    hd.mono fun t ht ↦ (highCompactRadius (E := E)).hasFDerivAt.comp_hasDerivAt t ht.2
  let e (t : ℝ) := err (x t)
  have heK : ContinuousOn err K := fun q hq ↦
    (contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq) (hp q hq)).continuousAt.continuousWithinAt
  have he : Measurable e := (heK.comp_continuous hLip.continuous hxK).measurable
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn heK
  have hE : ∀ᵐ t ∂volume, |e t| ≤ B :=
    .of_forall fun t ↦ by simpa only [e, Real.norm_eq_abs] using hB _ (hxK t)
  let f (t : ℝ) := (δ + e t) * v t
  have hfmeas : Measurable f := (measurable_const.add he).mul hv
  have hfb : ∀ᵐ t ∂volume, ‖f t‖ ≤ |δ| + B := by
    filter_upwards [hV, hE] with t ht he'
    change ‖(δ + e t) * v t‖ ≤ |δ| + B
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans
      ((abs_add_le _ _).trans (add_le_add_right he' _))
  have hloc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro U hU
    let this : IsFiniteMeasure (volume.restrict U) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact hU.measure_lt_top⟩
    exact Integrable.of_bound hfmeas.aestronglyMeasurable (|δ| + B) (ae_restrict_of_ae hfb)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let l (t : ℝ) := (1 : ℝ) * Real.exp (∫ u in 0..t, f u)
  obtain ⟨_, hl, hlac, hlog⟩ := reconstructed_magnitude_log_ratio (a := 0) zero_lt_one hint
  change ∀ s t, Real.log (l t / l s) = ∫ u in s..t, f u at hlog
  have hld : ∀ᵐ t ∂volume, HasDerivAt l (f t * l t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    simpa only [l, one_mul, mul_comm] using ((ht 0).exp.const_mul (1 : ℝ))
  let y (t : ℝ) := lift (x t) (l t)
  have hyK (t : ℝ) : y t ∈ S := hS _ (hxK t) _ (hl t)
  have hyL (t : ℝ) : k (y t) = l t :=
    high_ray_withMagnitude_magnitude hkh (hp _ (hxK t)) (hl t)
  obtain ⟨hyAC, hyD⟩ := high_ray_blowDown_ac_and_ae_hasDerivAt hkh hmh
    (fun t ↦ (hk _ (hxK t)).of_le (by norm_num))
    (fun t ↦ (hm _ (hxK t)).differentiableAt (by norm_num)) (fun t ↦ hp _ (hxK t))
    hl hxac hlac (hd.mono fun _ ht ↦ ht.2) hld
  have hcompare (s t σ : ℝ) (hsig : σ = 1 ∨ σ = -1)
      (hdir : σ * (t - s) = |t - s|)
      (hs : ∀ᵐ u ∂volume.restrict (uIcc s t), v u = σ) :
      (1 + δ) * |t - s| - 2 * Real.log (C₀ / c₀) ≤ ∫ u in s..t, f u := by
    by_cases hst : s = t
    · subst t
      have hn := Real.log_nonneg ((le_div_iff₀ hc₀).2 (by simpa only [one_mul] using hcC))
      rw [sub_self, abs_zero, mul_zero, intervalIntegral.integral_same]
      linarith only [hn]
    obtain ⟨p⟩ := hlight y s t σ hst hsig (fun u _ ↦ hyK u) (hyAC s t) (by
      filter_upwards [ae_restrict_of_ae hyD, hs] with u hu hσu
      rw [← hσu]
      exact hu)
    have hcont : ContinuousOn (fun u ↦ k (y u)) (uIcc s t) := by
      simpa only [hyL] using (hlac s t).continuousOn
    rw [← hlog s t, ← hyL s, ← hyL t]
    exact high_log_comparison_of_physical_arc hdir p.position_ac p.covector_ac
      p.timeCovector_ne p.covector_deriv p.covector_null p.position_deriv p.phase_ac
      p.phase_deriv p.timeDerivative_continuousOn p.gradient_continuousOn hcont
      p.magnitude_pairing hc₀ hcC p.timelike_lower p.timelike_upper p.phase_bound
  refine high_action_limsup_pos (l₀ := l₀) (M := 10 / l₀)
    hl₀ hδ hc hcoeff le_rfl hrc (fun t ↦ hr _ (hxK t)) he hv hE hV
    (hR.mono fun _ ht ↦ ht.deriv)
    (ae_fixed_sign_of_continuous_sign hσc hσ hvσ) hcompare ?_
  intro Cp hmag hsign
  exact high_control_liminf_of_torus_band_path_geometry hxK hS geo hkh hmh
    (fun q hq ↦ (hk q hq).of_le (by norm_num))
    (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hp hxac
    (hd.mono fun _ ht ↦ ht.2)
    (fun t ↦ lt_of_le_of_ne (hr _ (hxK t)).2 (fun ht ↦ by
      have hlo := (hmag t).1
      rw [ht, sub_self, div_zero, zero_div] at hlo
      exact one_pos.not_ge hlo))
    hR hmag hsign hv hV

end Growth

section FrozenBase

open Metric

local notation "Ray" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space

private theorem continuous_of_ray_ac {y : ℝ → Ray}
    (hy : ∀ a b, AbsolutelyContinuousOnInterval y a b) : Continuous y := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h₁ : t - 1 < t := sub_lt_self _ zero_lt_one
  have h₂ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have h := (hy (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (h₁.trans h₂).le] at h
  exact h.continuousAt (Icc_mem_nhds h₁ h₂)

/-- The frozen-base endpoint margins supply the center part of the pathwise geometry in Lemma 7.6.
On the axis neighborhood only the Cartesian formula for the cosine is needed, even when the control
is merely measurable. -/
theorem graph_frozen_base_axis_jumps
    {F : ℝ × (TorusPhase × Space) → ℝ} {base : Angles × Space → ℝ}
    {rate Ω : Angles} {δ η R : ℝ} {χ : Space → ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F) (hχ : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hη : 0 < η) (hχ₀ : χ 0 = 1)
    (hLift : ∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ST,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = graphTrialBallSlowSlice rate θ base z)
    (hgeom : ∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, x)) :
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let Z := torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ
    ∃ A : Set Ray, IsOpen A ∧ ∃ n₀ > (0 : ℝ),
      ∀ (y : ℝ → Ray) (v n : ℝ → ℝ),
        (∀ t, (y t).1 ∈ torusPhaseSet ∧ (y t).2.2 ≠ 0) →
        (∀ a b, AbsolutelyContinuousOnInterval y a b) →
        (∀ᵐ t ∂volume, |v t| ≤ 1 ∧ HasDerivAt y (Z (y t) (v t)) t) →
        (∀ t, y t ∈ A → (y t).2.1 ≠ 0 → n t = graphBandCartesianCosine (y t)) →
        IsClosed {t | (y t).2.1 = 0} ∧
        ∀ z, (y z).2.1 = 0 →
          (∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀) ∧
          (∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t) := by
  intro b B Z
  obtain ⟨A, s, e, n₀, hA, hs, hn₀, hcone, hcenter, hAcone⟩ :=
    graph_frozen_base_exists_axis_cone (δ := δ) hF hχ hR hη hχ₀ hLift hgeom
  refine ⟨A, hA, n₀, hn₀, ?_⟩
  intro y v n hy hyac hd hcos
  have hyc := continuous_of_ray_ac hyac
  let P : Ray →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))
  have haxis {t : ℝ} (ht : (y t).2.1 = 0) : y t ∈ A :=
    hcenter _ (hy t).1 ht (hy t).2
  exact graph_ray_axis_jumps (x := fun t ↦ (y t).2.1)
    (u := fun t ↦ graphBandAxisDirection (y t)) (U := y ⁻¹' A)
    (dx := fun t ↦ (Z (y t) (v t)).2.1) (speed := fun _ ↦ s)
    (fun a b ↦ P.lipschitzWith.comp_absolutelyContinuousOnInterval (hyac a b))
    hyc.snd.fst (hA.preimage hyc) (fun _ ht ↦ haxis ht)
    (fun _ ht ↦ (hAcone _ (haxis ht)).1.comp hyc.continuousAt)
    (fun _ ht ↦ (hAcone _ ht).2.1) hcos hs hn₀ hcone
    (hd.mono fun t ht htA ↦ ⟨P.hasFDerivAt.comp_hasDerivAt t ht.2, le_rfl,
      (hAcone _ htA).2.2 _ ht.1⟩)

end FrozenBase

section Patch

local notation "Ray" => TorusRayPhase Space

/-- Smooth radial weight for gluing a core coordinate to an outer coordinate. -/
@[expose] noncomputable def graphBandCoreWeight (a b : ℝ) (q : Ray) : ℝ :=
  Real.smoothTransition ((b - ‖q.2.1‖) / (b - a))

/-- A Cartesian patch of two regional scalar coordinates, core inside and
outer outside. Either branch may be extended arbitrarily beyond its chart. -/
@[expose] noncomputable def graphBandPatch (a b : ℝ) (inner outer : Ray → ℝ) (q : Ray) : ℝ :=
  outer q + graphBandCoreWeight a b q * (inner q - outer q)

theorem graph_band_patch_eq_inner {a b : ℝ} (hab : a < b)
    {inner outer : Ray → ℝ} {q : Ray} (hq : ‖q.2.1‖ ≤ a) :
    graphBandPatch a b inner outer q = inner q := by
  have h : 1 ≤ (b - ‖q.2.1‖) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
    exact sub_le_sub_left hq b
  simp only [graphBandPatch, graphBandCoreWeight, Real.smoothTransition.one_of_one_le h,
    one_mul, add_sub_cancel]

theorem graph_band_patch_eq_outer {a b : ℝ} (hab : a < b)
    {inner outer : Ray → ℝ} {q : Ray} (hq : b ≤ ‖q.2.1‖) :
    graphBandPatch a b inner outer q = outer q := by
  simp only [graphBandPatch, graphBandCoreWeight,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq) (sub_nonneg.mpr hab.le)), zero_mul, add_zero]

/-- Global regularity of the patch off the axis. The two chart hypotheses
include opposite endpoints of the overlap, so even at a plateau edge the
patch does not differentiate an undefined branch. -/
theorem contDiffAt_graph_band_patch {a b : ℝ} (hab : a < b)
    {inner outer : Ray → ℝ} {q : Ray} (hq : q.2.1 ≠ 0)
    (hi : ‖q.2.1‖ ≤ b → ContDiffAt ℝ 1 inner q)
    (ho : a ≤ ‖q.2.1‖ → ContDiffAt ℝ 1 outer q) :
    ContDiffAt ℝ 1 (graphBandPatch a b inner outer) q := by
  have hrad : Continuous (fun q : Ray ↦ ‖q.2.1‖) := continuous_snd.fst.norm
  rcases lt_or_ge ‖q.2.1‖ a with h | h
  · refine (hi (h.le.trans hab.le)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hrad continuous_const).mem_nhds h] with p hp
    exact graph_band_patch_eq_inner hab (le_of_lt hp)
  rcases lt_or_ge b ‖q.2.1‖ with h' | h'
  · refine (ho h).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hrad).mem_nhds h'] with p hp
    exact graph_band_patch_eq_outer hab (le_of_lt hp)
  have hw : ContDiffAt ℝ 1 (graphBandCoreWeight a b) q :=
    Real.smoothTransition.contDiffAt.comp q
      ((contDiffAt_const.sub (graph_band_radius_regular hq).1).div_const _)
  exact (ho h).add (hw.mul ((hi h').sub (ho h)))

/-- The hyperbolic radius in Cartesian similarity coordinates. This formula
is used only in the core, where the similarity radius is less than one. -/
@[expose] noncomputable def graphBandHyperbolicRadius (q : Ray) : ℝ :=
  Real.log ((1 + ‖q.2.1‖) / (1 - ‖q.2.1‖)) / 2

theorem contDiffAt_graph_band_hyperbolic_radius {q : Ray}
    (hq : q.2.1 ≠ 0) (hr : ‖q.2.1‖ < 1) :
    ContDiffAt ℝ 1 graphBandHyperbolicRadius q := by
  have hp : 0 < 1 + ‖q.2.1‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hm := sub_pos.mpr hr
  have hd := (graph_band_radius_regular hq).1
  exact (((contDiffAt_const.add hd).div (contDiffAt_const.sub hd) hm.ne').log
    (div_pos hp hm).ne').div_const _

/-- The patched core/outer primitive is globally `C¹` away from the axis. It is the function `F` in
Section 7.6. This is only the regularity part of the primitive construction; the overlap slope needs
quantitative matching at the chosen `x₀, F₀`. -/
theorem contDiffAt_graph_band_patched_primitive {f : TorusPhase × Space → ℝ}
    {vb : ℝ → ℝ} {a b c x₀ F₀ : ℝ} {q : Ray}
    (hf : ContDiff ℝ 1 f) (hvb : Continuous vb) (hc : 0 < c)
    (hab : a < b) (hb : b < 1) (hq : q.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (graphBandPatch a b
      (graphRayCorePrimitive vb c x₀ F₀ ∘ graphBandHyperbolicRadius)
      (graphBandOuterPrimitive f)) q :=
  contDiffAt_graph_band_patch hab hq (fun h ↦
    (contDiff_graph_ray_core_primitive hvb hc x₀ F₀).contDiffAt.comp q
      (contDiffAt_graph_band_hyperbolic_radius hq (h.trans_lt hb)))
    (fun _ ↦ (graph_band_outer_primitive_regular hf 0).1 q hq)

/-- The escape coordinate may be extended to a constant beyond the core, so
it is regular even on rays outside the hyperbolic chart. -/
theorem graph_band_patched_escape_regular {a b H : ℝ} (hab : a < b) (hb : b < 1) (hH : 0 ≤ H) :
    (∀ q : Ray, q.2.1 ≠ 0 → ContDiffAt ℝ 1
      (graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H)) q) ∧
    ∀ q : Ray, 0 ≤ graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) q := by
  refine ⟨fun q hq ↦ contDiffAt_graph_band_patch hab hq
    (fun h ↦ contDiffAt_graph_band_hyperbolic_radius hq (h.trans_lt hb))
    (fun _ ↦ contDiffAt_const), ?_⟩
  intro q
  by_cases h : b ≤ ‖q.2.1‖
  · rwa [graph_band_patch_eq_outer hab h]
  have hr : ‖q.2.1‖ < 1 := (lt_of_not_ge h).trans hb
  have hx : 0 ≤ graphBandHyperbolicRadius q := by
    apply div_nonneg (Real.log_nonneg _) zero_le_two
    rw [le_div_iff₀ (sub_pos.mpr hr), one_mul]
    linarith only [norm_nonneg q.2.1]
  unfold graphBandPatch
  have hχ := Real.smoothTransition.nonneg ((b - ‖q.2.1‖) / (b - a))
  have hχ' := Real.smoothTransition.le_one ((b - ‖q.2.1‖) / (b - a))
  have heq : H + graphBandCoreWeight a b q * (graphBandHyperbolicRadius q - H) =
      (1 - graphBandCoreWeight a b q) * H +
        graphBandCoreWeight a b q * graphBandHyperbolicRadius q := by ring
  change 0 ≤ H + graphBandCoreWeight a b q * (graphBandHyperbolicRadius q - H)
  rw [heq]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hχ') hH) (mul_nonneg hχ hx)

/-- A low value of the patched escape coordinate lies strictly inside the
core plateau, provided the cutoff begins above the escape threshold. -/
theorem norm_lt_of_graph_band_patched_escape_le {q : Ray} {a b H c₄ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hH : c₄ < H)
    (ha₄ : c₄ < Real.log ((1 + a) / (1 - a)) / 2)
    (hq : graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) q ≤ c₄) :
    ‖q.2.1‖ < a := by
  by_contra! hq'
  by_cases h : b ≤ ‖q.2.1‖
  · rw [graph_band_patch_eq_outer hab h] at hq
    exact (not_lt_of_ge hq) hH
  have hr : ‖q.2.1‖ < 1 := (lt_of_not_ge h).trans hb
  have hξ : c₄ < graphBandHyperbolicRadius q := by
    apply ha₄.trans_le
    apply div_le_div_of_nonneg_right _ zero_le_two
    have ha₁ : a < 1 := hab.trans hb
    have hnum : 0 < 1 + a := add_pos_of_pos_of_nonneg zero_lt_one ha
    exact Real.log_le_log (div_pos hnum (sub_pos.mpr ha₁))
      (div_le_div₀ (hnum.le.trans (add_le_add_right hq' 1)) (add_le_add_right hq' 1)
        (sub_pos.mpr hr) (sub_le_sub_left hq' _))
  let w := graphBandCoreWeight a b q
  have hw : w ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let d := min H (graphBandHyperbolicRadius q)
  have hd : c₄ < d := lt_min hH hξ
  have hbound : d ≤ H + w * (graphBandHyperbolicRadius q - H) := by
    calc
      d = (1 - w) * d + w * d := by ring
      _ ≤ (1 - w) * H + w * graphBandHyperbolicRadius q :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hw.2))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.1)
      _ = _ := by ring
  exact (hd.trans_le hbound).not_ge hq

/-- Transfer the core radial motion estimate to the global escape patch.
Only motion in the low-speed core is needed, not a global pointwise
inequality for all controls. -/
theorem ae_graph_band_patched_escape_slope {y : ℝ → Ray} {v n vb : ℝ → ℝ}
    {a b H c₄ c C n₀ E : ℝ}
    (hy : Continuous y) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hH : c₄ < H)
    (ha₄ : c₄ < Real.log ((1 + a) / (1 - a)) / 2)
    (hn₀ : 0 < n₀) (hbudget : C * c + E ≤ n₀ / 2)
    (hv : ∀ᵐ t ∂volume, |v t| ≤ C)
    (hmotion : ∀ᵐ t ∂volume, (y t).2.1 ≠ 0 → ‖(y t).2.1‖ < a →
      graphBandHyperbolicRadius (y t) ≤ c₄ →
      vb t ∈ Icc 0 c ∧ 0 < 1 - vb t ^ 2 ∧
      |(1 - vb t ^ 2) * deriv (graphBandHyperbolicRadius ∘ y) t - (n t - v t * vb t)| ≤ E) :
    let escape := graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) ∘ y
    ∀ᵐ t ∂volume, (y t).2.1 ≠ 0 → escape t ≤ c₄ →
      (n₀ ≤ n t → n₀ / 2 ≤ deriv escape t) ∧ (n t ≤ -n₀ → deriv escape t ≤ -(n₀ / 2)) := by
  intro escape
  filter_upwards [hv, hmotion] with t hv' hm hoff ht
  have hlt := norm_lt_of_graph_band_patched_escape_le ha hab hb hH ha₄ ht
  have heq : escape =ᶠ[𝓝 t] graphBandHyperbolicRadius ∘ y := by
    filter_upwards [(isOpen_lt hy.snd.fst.norm continuous_const).mem_nhds hlt] with s hs
    exact graph_band_patch_eq_inner hab (le_of_lt hs)
  rw [heq.deriv_eq]
  have hlow : graphBandHyperbolicRadius (y t) ≤ c₄ := by
    change (graphBandHyperbolicRadius ∘ y) t ≤ c₄
    rwa [← heq.eq_of_nhds]
  obtain ⟨hv₀, hW, hmo⟩ := hm hoff hlt hlow
  exact graph_ray_low_core_escape hv₀ hv' hW hmo hbudget hn₀

/-- The patched primitive is bounded on the entire spatial ball, with no
compactness assumption on the covectors. Both bounds are on base variables. -/
theorem exists_abs_graph_band_patched_primitive_le {f : TorusPhase × Space → ℝ}
    {vb : ℝ → ℝ} {a b c x₀ F₀ : ℝ} (hf : ContDiff ℝ 1 f) (hvb : Continuous vb)
    (hc : 0 < c) (hab : a < b) (hb : b < 1) (R : ℝ) :
    ∃ BP, ∀ q : Ray, q.1 ∈ torusPhaseSet → q.2.1 ∈ Metric.closedBall (0 : Space) R →
      |graphBandPatch a b (graphRayCorePrimitive vb c x₀ F₀ ∘ graphBandHyperbolicRadius)
        (graphBandOuterPrimitive f) q| ≤ BP := by
  obtain ⟨B₁, hB₁⟩ := (graph_band_outer_primitive_regular hf R).2
  let X := Real.log ((1 + b) / (1 - b)) / 2
  obtain ⟨B₂, hB₂⟩ := exists_abs_graph_ray_core_primitive_le_on_Icc hvb hc x₀ F₀ 0 X
  refine ⟨max B₁ B₂, fun q hp hx ↦ ?_⟩
  by_cases h : b ≤ ‖q.2.1‖
  · rw [graph_band_patch_eq_outer hab h]
    exact (hB₁ q hp hx).trans (le_max_left _ _)
  have hr : ‖q.2.1‖ ≤ b := (lt_of_not_ge h).le
  have hden : 0 < 1 - ‖q.2.1‖ := sub_pos.mpr (hr.trans_lt hb)
  have hnum : 0 < 1 + ‖q.2.1‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hrad : graphBandHyperbolicRadius q ∈ Icc 0 X := by
    constructor
    · apply div_nonneg (Real.log_nonneg _) zero_le_two
      rw [le_div_iff₀ hden, one_mul]
      linarith only [norm_nonneg q.2.1]
    · apply div_le_div_of_nonneg_right _ zero_le_two
      apply Real.log_le_log (div_pos hnum hden)
      exact div_le_div₀ (hnum.le.trans (add_le_add_right hr 1)) (add_le_add_right hr 1)
        (sub_pos.mpr hb) (sub_le_sub_left hr _)
  let inner := graphRayCorePrimitive vb c x₀ F₀ (graphBandHyperbolicRadius q)
  let outer := graphBandOuterPrimitive f q
  let w := graphBandCoreWeight a b q
  have hw : w ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  change |outer + w * (inner - outer)| ≤ max B₁ B₂
  have hsum : outer + w * (inner - outer) = (1 - w) * outer + w * inner := by ring
  rw [hsum]
  calc
    |(1 - w) * outer + w * inner| ≤ (1 - w) * |outer| + w * |inner| := by
      simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
        using abs_add_le ((1 - w) * outer) (w * inner)
    _ ≤ (1 - w) * max B₁ B₂ + w * max B₁ B₂ := add_le_add
      (mul_le_mul_of_nonneg_left ((hB₁ q hp hx).trans (le_max_left _ _)) (sub_nonneg.mpr hw.2))
      (mul_le_mul_of_nonneg_left ((hB₂ _ hrad).trans (le_max_right _ _)) hw.1)
    _ = max B₁ B₂ := by ring

/-- A global `C¹` patch off the center pulls back to an absolutely continuous
coordinate on every center-free compact interval of a complete ray. -/
theorem graph_band_coordinate_ac_off_axis {y : ℝ → Ray} {P : Ray → ℝ} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hoff : ∀ t ∈ uIcc a b, (y t).2.1 ≠ 0)
    (hP : ∀ q : Ray, q.2.1 ≠ 0 → ContDiffAt ℝ 1 P q) :
    AbsolutelyContinuousOnInterval (P ∘ y) a b := by
  have hloc : LocallyLipschitzOn (y '' uIcc a b) P := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, V, hV, hL⟩ := (hP (y t) (hoff t ht)).exists_lipschitzOnWith
    exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hy.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hy

/-- Convert regional radial motion estimates and a quantitative overlap match
into the signed primitive slope for the Cartesian patch. The core and outer
rate inequalities are written before patching; in particular no derivative of
the patched primitive is assumed. -/
theorem graph_band_patched_primitive_slope
    {y : ℝ → Ray} {f : TorusPhase × Space → ℝ} {vb : ℝ → ℝ} {nc no : Ray → ℝ}
    {t a b c x₀ F₀ v n₀ E Eouter α B Cχ Cm e₀ : ℝ}
    (hab : a < b) (hc : 0 < c) (hn₀ : 0 < n₀) (hvb : Continuous vb)
    (hE : E / c ≤ n₀ / 2) (hEouter : Eouter ≤ n₀ / 2)
    (hbudget : rayPrimitivePatchError Cχ Cm B α e₀ (E / c) Eouter ≤ n₀ / 2)
    (hy : ContinuousAt y t)
    (hcore : ‖(y t).2.1‖ ≤ b →
      let ξ := graphBandHyperbolicRadius ∘ y
      HasDerivAt ξ (deriv ξ t) t ∧ vb (ξ t) ∈ Icc c 1 ∧
        |(1 - vb (ξ t) ^ 2) * deriv ξ t - (nc (y t) - v * vb (ξ t))| ≤ E)
    (houter : a ≤ ‖(y t).2.1‖ →
      let r := graphBandOuterPrimitive f ∘ y
      DifferentiableAt ℝ r t ∧ |deriv r t + v - no (y t)| ≤ Eouter)
    (hmatch : ‖(y t).2.1‖ ∈ Icc a b →
      let ξ := graphBandHyperbolicRadius (y t)
      let w := graphBandCoreWeight a b ∘ y
      DifferentiableAt ℝ w t ∧ |deriv w t| ≤ Cχ / α ∧
      1 / 2 ≤ vb ξ ∧ |1 - vb ξ| ≤ B * α ∧ |nc (y t)| ≤ 1 ∧
      |graphRayCorePrimitive vb c x₀ F₀ ξ - graphBandOuterPrimitive f (y t)| ≤ Cm * (α ^ 2 + e₀)) :
    let N := graphBandPatch a b nc no (y t)
    let P := graphBandPatch a b (graphRayCorePrimitive vb c x₀ F₀ ∘ graphBandHyperbolicRadius)
      (graphBandOuterPrimitive f) ∘ y
    (n₀ ≤ N → n₀ / 2 ≤ deriv P t + v) ∧ (N ≤ -n₀ → deriv P t + v ≤ -(n₀ / 2)) := by
  intro N P
  let ξ := graphBandHyperbolicRadius ∘ y
  let F := graphRayCorePrimitive vb c x₀ F₀ ∘ ξ
  let r := graphBandOuterPrimitive f ∘ y
  have hinner (ht : ‖(y t).2.1‖ ≤ b) : DifferentiableAt ℝ F t ∧
      |deriv F t + v - nc (y t) / vb (ξ t)| ≤ E / c := by
    obtain ⟨hd, hs, hm⟩ := hcore ht
    exact ⟨((hasDerivAt_graph_ray_core_primitive hvb hc hs.1).comp t hd).differentiableAt,
      abs_deriv_graph_ray_core_primitive_add_control_sub_le hvb hc hs.1 hd hm⟩
  have hnR : ContinuousAt (fun s ↦ ‖(y s).2.1‖) t := hy.snd.fst.norm
  rcases lt_or_ge ‖(y t).2.1‖ a with hl | hl
  · have heq : P =ᶠ[𝓝 t] F := by
      filter_upwards [hnR.eventually (Iio_mem_nhds hl)] with s hs
      exact graph_band_patch_eq_inner hab (le_of_lt hs)
    change (n₀ ≤ N → n₀ / 2 ≤ deriv P t + v) ∧ (N ≤ -n₀ → deriv P t + v ≤ -(n₀ / 2))
    have hNeq : N = nc (y t) := graph_band_patch_eq_inner hab hl.le
    rw [heq.deriv_eq, hNeq]
    have hspeed : vb (ξ t) ∈ Icc c 1 := (hcore (hl.trans hab).le).2.1
    have hs := hc.trans_le hspeed.1
    obtain ⟨h₁, h₂⟩ := abs_le.mp ((hinner (hl.trans hab).le).2.trans hE)
    constructor
    · intro hn
      have hd : n₀ ≤ nc (y t) / vb (ξ t) :=
        (le_div_iff₀ hs).2 ((mul_le_of_le_one_right hn₀.le hspeed.2).trans hn)
      linarith only [hd, h₁]
    · intro hn
      have hd : nc (y t) / vb (ξ t) ≤ -n₀ := (div_le_iff₀ hs).2
        (hn.trans (by rw [neg_mul]; exact neg_le_neg (mul_le_of_le_one_right hn₀.le hspeed.2)))
      linarith only [hd, h₂]
  rcases lt_or_ge b ‖(y t).2.1‖ with hr | hr
  · have heq : P =ᶠ[𝓝 t] r := by
      filter_upwards [hnR.eventually (Ioi_mem_nhds hr)] with s hs
      exact graph_band_patch_eq_outer hab (le_of_lt hs)
    change (n₀ ≤ N → n₀ / 2 ≤ deriv P t + v) ∧ (N ≤ -n₀ → deriv P t + v ≤ -(n₀ / 2))
    have hNeq : N = no (y t) := graph_band_patch_eq_outer hab hr.le
    rw [heq.deriv_eq, hNeq]
    obtain ⟨h₁, h₂⟩ := abs_le.mp ((houter hl).2.trans hEouter)
    exact ⟨fun hn ↦ by linarith only [hn, h₁], fun hn ↦ by linarith only [hn, h₂]⟩
  obtain ⟨hwd, hw, hhalf, hclose, hn, hFr⟩ := hmatch ⟨hl, hr⟩
  have hrange : graphBandCoreWeight a b (y t) ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact graph_ray_primitive_patch_overlap_slope (vb := vb ∘ ξ)
    (χ := graphBandCoreWeight a b ∘ y) (F := F) (r := r) (nc := nc ∘ y) (n := no ∘ y) (v := v)
    hn₀ hbudget hwd (hinner hr).1 (houter hl).1 hrange hhalf hclose hn (hinner hr).2
    (houter hl).2 hw hFr

end Patch

/-- On a complete positive ray the packet region can be deleted from the
small-cosine slope test. A translated packet segment is needed only in
that region, and no pointwise sign for `C_r` there is used. -/
theorem ae_graph_outer_cosine_slope_of_packet_segments
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] {U : Set ℝ} {κ v k n : ℝ → ℝ} {α δ n₀ γ : ℝ}
    (hα : 0 < α) (hk : ∀ t, 1 ≤ k t)
    (hpacket : ∀ t ∈ U, κ t ≤ 2 →
      Nonempty (GraphPositiveRayPacketSegment (E := H) (ι := ι) α δ n₀
        (fun s ↦ κ (t + s)) (fun s ↦ v (t + s)) (fun s ↦ k (t + s)) (n t)))
    (hfar : ∀ᵐ t ∂volume, t ∈ U → 2 < κ t → |n t| ≤ n₀ → γ ≤ deriv n t) :
    ∀ᵐ t ∂volume, t ∈ U → |n t| ≤ n₀ → γ ≤ deriv n t := by
  filter_upwards [hfar] with t ht hu hn
  apply ht hu _ hn
  by_contra! hp
  obtain ⟨seg⟩ := hpacket t hu hp
  exact hn.not_gt (graph_positive_ray_packet_cosine_gt seg hα
    (by simpa only [add_zero] using hp) (fun s ↦ hk (t + s)))

/-- The radial part of the outer ray equations at a tangent covector with
zero control and vanishing angular drift. If the radial derivative `Cr`
of the angular coefficient is positive, the prescribed outer cosine has
*negative* slope. This is the pointwise obstruction to using a uniform
small-cosine slope in the packet region based only on first-jet margins. -/
theorem graph_outer_cosine_deriv_neg_at_radial_tangency
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b C τ : ℝ → ℝ} {ζ : ℝ → E} {s α db dC Cr : ℝ} {dζ : E}
    (hCpos : 0 < C s) (hbpos : b s < 2) (hζ : ζ s ≠ 0) (hτ : τ s = 0)
    (hCr : 0 < Cr) (hb : HasDerivAt b db s) (hC : HasDerivAt C dC s)
    (hζd : HasDerivAt ζ dζ s)
    (hτd : HasDerivAt τ
      (-(Cr * ‖ζ s‖ ^ 2) / (2 * rayFiberK α (b s) (C s) (0 : E) (τ s, ζ s))) s) :
    deriv (fun t ↦ rayFiberRho α (b t) (0 : E) (τ t, ζ t) /
      rayFiberK α (b t) (C t) (0 : E) (τ t, ζ t)) s < 0 := by
  let ρ (t : ℝ) := (2 - b t) * τ t
  let k (t : ℝ) := Real.sqrt (ρ t ^ 2 + C t * ‖ζ t‖ ^ 2)
  have hrEq (t : ℝ) : rayFiberRho α (b t) (0 : E) (τ t, ζ t) = ρ t := by
    simp only [rayFiberRho_apply, inner_zero_left, mul_zero, sub_zero, ρ]
  have hkEq (t : ℝ) : rayFiberK α (b t) (C t) (0 : E) (τ t, ζ t) = k t := by
    simp only [rayFiberK, hrEq, k]
  have hz : ρ s = 0 := by simp only [ρ, hτ, mul_zero]
  have hp : 0 < ρ s ^ 2 + C s * ‖ζ s‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hCpos (pow_pos (norm_pos_iff.mpr hζ) 2))
  have hk : 0 < k s := Real.sqrt_pos.mpr hp
  rw [hkEq] at hτd
  have hρ : HasDerivAt ρ ((2 - b s) * (-(Cr * ‖ζ s‖ ^ 2) / (2 * k s))) s := by
    have h := ((hasDerivAt_const s (2 : ℝ)).sub hb).mul hτd
    rw [show ((fun _ : ℝ ↦ (2 : ℝ)) - b) * τ = ρ from by
      funext t
      simp only [Pi.mul_apply, Pi.sub_apply, ρ]] at h
    simpa only [hτ, mul_zero, zero_add, Pi.sub_apply] using h
  have hζsq : HasDerivAt (fun t ↦ ‖ζ t‖ ^ 2) (⟪ζ s, dζ⟫_ℝ + ⟪dζ, ζ s⟫_ℝ) s := by
    simpa only [real_inner_self_eq_norm_sq] using hζd.inner ℝ hζd
  obtain ⟨dk, hkd⟩ : ∃ dk, HasDerivAt k dk s :=
    ⟨_, ((hρ.pow 2).add (hC.mul hζsq)).sqrt hp.ne'⟩
  simp only [hrEq, hkEq]
  change deriv (ρ / k) s < 0
  rw [(hρ.div hkd hk.ne').deriv, hz, zero_mul, sub_zero]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hbpos) (div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos hCr (pow_pos (norm_pos_iff.mpr hζ) 2))) (mul_pos zero_lt_two hk))) hk)
    (pow_pos hk _)

end NLW
