module

public import NLW.Acoustic.GraphJoinPathGeometry
import NLW.Scalar.HighAction
import NLW.Scalar.HighMagnitude
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exclusion of the high measures by complete paths of class (i)

Step 3 of the proof of Proposition 8.1. The measures live on phase, position, compact magnitude `r =
l / (1 + l)` with `l = k̂` and unit direction, with `l ≥ l₀`, including `l = ∞`. There is one
measure for each sign; the summed identity holds on `r > 0` and the separate identities on `l > 10`.

The library theorem `high_measure_eq_zero_of_geometric_bounds` asks for the regional band geometry
at single states and for all controls. Here the geometry is Proposition 7.1, class (i): an estimate
on complete paths which have a fixed sign above the numerical threshold `M`. The physical null line
of Section 7.2 enters only through the logarithmic growth (7.5).

* `vanishCloseHigh_measure_eq_zero_of_paths`: both measures vanish.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}

local notation "Rad" => highCompactRadius (E := E)
local notation "W" => highCompactRayVelocity k m Ω δ
local notation "err" => resolvedRayError k m Ω
local notation "lift" => fun x l ↦ resolvedRayBlowDown (highRayWithMagnitude k x l)

/-- Step 3 of the proof of Proposition 8.1: positive upper growth of `∫ (2 c + 𝔢) v` at one end of a
complete compact ray with `l ≥ l₀`, control bounded by one, and a fixed sign on every time interval
with `l > 10`. The inputs are class (i) of Proposition 7.1 with threshold `M ≥ 10 / l₀` and the
growth `(1 + δ) |t - s| - C` of the logarithm of the magnitude on fixed-sign arcs, (7.5). -/
theorem vanishCloseHigh_action_limsup_pos
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ} {l₀ M C : ℝ}
    (hK : IsCompact K) (hxK : ∀ t, x t ∈ K)
    (hl₀ : 0 < l₀) (hr : ∀ q ∈ K, Rad q ∈ Icc (l₀ / (1 + l₀)) 1)
    (hk : ∀ q ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hS : ∀ q ∈ K, ∀ l > 0, lift q l ∈ S) (hM : 10 / l₀ ≤ M)
    (geo : torusBandPathGeometry S k (torusRayVelocity k m Ω δ) M)
    (hlight : ∀ (y : ℝ → TorusRayPhase E) (s t σ : ℝ), (σ = 1 ∨ σ = -1) →
      σ * (t - s) = |t - s| → MapsTo y (uIcc s t) S → (∀ u ∈ uIcc s t, 0 < k (y u)) →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
      (1 + δ) * |t - s| - C ≤ Real.log (k (y t) / k (y s)))
    (hxac : ∀ a b, AbsolutelyContinuousOnInterval x a b) (hv : Measurable v)
    (hd : ∀ᵐ t ∂volume, |v t| ≤ 1 ∧ HasDerivAt x (W (x t) (v t)) t)
    (hsign : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, (10 : ℝ) / 11 < Rad (x t)) →
      (∀ᵐ t ∂volume.restrict J, v t = 1) ∨ (∀ᵐ t ∂volume.restrict J, v t = -1)) :
    0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + err (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + err (x s)) * v s) / t) atTop := by
  have hxcont : Continuous x := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h₁ : t - 1 < t := sub_lt_self _ zero_lt_one
    have h₂ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have h := (hxac (t - 1) (t + 1)).continuousOn
    rw [uIcc_of_le (h₁.trans h₂).le] at h
    exact h.continuousAt (Icc_mem_nhds h₁ h₂)
  have hrc (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ Rad (x t)) a b :=
    (highCompactRadius (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval (hxac a b)
  have hV : ∀ᵐ t ∂volume, |v t| ≤ 1 := hd.mono fun _ ht ↦ ht.1
  have hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ Rad (x s))
      (Rad (x t) * (1 - Rad (x t)) * (δ + err (x t)) * v t) t :=
    hd.mono fun t ht ↦ (highCompactRadius (E := E)).hasFDerivAt.comp_hasDerivAt t ht.2
  let e (t : ℝ) := err (x t)
  have heK : ContinuousOn err K := fun q hq ↦
    (contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq)
      (hp q hq)).continuousAt.continuousWithinAt
  have he : Measurable e := (heK.comp_continuous hxcont hxK).measurable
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
    intervalIntegrable_iff.mpr
      ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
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
  have hcompare (s t σ : ℝ) (hsig : σ = 1 ∨ σ = -1) (hdir : σ * (t - s) = |t - s|)
      (hs : ∀ᵐ u ∂volume.restrict (uIcc s t), v u = σ) :
      (1 + δ) * |t - s| - C ≤ ∫ u in s..t, f u := by
    rw [← hlog s t, ← hyL s, ← hyL t]
    refine hlight y s t σ hsig hdir (fun u _ ↦ hyK u) (fun u _ ↦ (hyL u).symm ▸ hl u)
      (hyAC s t) ?_
    filter_upwards [ae_restrict_of_ae hyD, hs] with u hu hσ
    rw [← hσ]
    exact hu
  refine high_action_limsup_pos (l₀ := l₀) (M := M) hl₀ hδ hc hcoeff hM hrc
    (fun t ↦ hr _ (hxK t)) he hv hE hV (hR.mono fun _ ht ↦ ht.deriv) hsign hcompare ?_
  intro Cp hmag hs
  exact high_control_liminf_of_torus_band_path_geometry hxK hS geo hkh hmh
    (fun q hq ↦ (hk q hq).of_le (by norm_num))
    (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hp hxac
    (hd.mono fun _ ht ↦ ht.2)
    (fun t ↦ lt_of_le_of_ne (hr _ (hxK t)).2 (fun ht ↦ by
      have hlo := (hmag t).1
      rw [ht, sub_self, div_zero, zero_div] at hlo
      exact one_pos.not_ge hlo))
    hR hmag hs hv hV

variable [MeasurableSpace E] [BorelSpace E]

/-- Step 3 of the proof of Proposition 8.1, on `l ≥ l₀`, with the argument of Lemma 7.7: the two
sign measures vanish if they satisfy the summed identity (8.13) for tests supported in `r > 0`, the
separate identities for tests supported in `l > 10`, and if class (i) of Proposition 7.1 with
threshold `M ≥ 10 / l₀` and the null-line growth (7.5) hold for the field. -/
theorem vanishCloseHigh_measure_eq_zero_of_paths
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {μ : Bool → Measure (ResolvedRayPhase E)} [∀ s, IsFiniteMeasure (μ s)] {l₀ M C : ℝ}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hl₀ : 0 < l₀) (hr : ∀ x ∈ K, Rad x ∈ Icc (l₀ / (1 + l₀)) 1)
    (hphase : K ⊆ resolvedRayPhaseSet)
    (hk : ∀ x ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit x))
    (hm : ∀ x ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit x))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hp : ∀ x ∈ K, 0 < k (resolvedRayUnit x)) (hΩ : Ω.1 ≠ 0)
    (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hS : ∀ q ∈ K, ∀ l > 0, lift q l ∈ S) (hM : 10 / l₀ ≤ M)
    (geo : torusBandPathGeometry S k (torusRayVelocity k m Ω δ) M)
    (hlight : ∀ (y : ℝ → TorusRayPhase E) (s t σ : ℝ), (σ = 1 ∨ σ = -1) →
      σ * (t - s) = |t - s| → MapsTo y (uIcc s t) S → (∀ u ∈ uIcc s t, 0 < k (y u)) →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
      (1 + δ) * |t - s| - C ≤ Real.log (k (y t) / k (y s)))
    (hglobal : ∀ f : ResolvedRayPhase E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 0 < Rad x} →
      let T x := fderiv ℝ f x (W x 0 - W x 1) - (2 * c + err x) * f x
      (∫ x, fderiv ℝ f x (W x 0) ∂(μ true + μ false)) =
        (∫ x, T x ∂μ true) - (∫ x, T x ∂μ false))
    (hsep : ∀ (s : Bool) (f : ResolvedRayPhase E → ℝ), ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x} →
      let σ : ℝ := if s then 1 else -1
      (∫ x, fderiv ℝ f x (W x σ) + (2 * c + err x) * σ * f x ∂μ s) = 0) :
    μ true + μ false = 0 := by
  by_contra hne
  obtain ⟨_, x, _, v, hLip, hxK, hv, _, _, hd, _, hsign, hf, hb⟩ :=
    exists_high_compact_ray_of_weak_identities hK hμ hl₀ hr hphase hk hm hp hΩ hglobal hsep hne
  have hxac (a b : ℝ) : AbsolutelyContinuousOnInterval x a b :=
    (LipschitzWith.prod_fst.comp hLip).lipschitzOnWith.absolutelyContinuousOnInterval
  rcases vanishCloseHigh_action_limsup_pos hK (fun t ↦ hxK (mem_univ t)) hl₀ hr hk hm hkh hmh hp
    hδ hc hcoeff hS hM geo hlight hxac hv
    (hd.mono fun _ ht ↦ ⟨abs_le.mpr ht.1, ht.2.1⟩) hsign with h | h
  · exact h.not_ge hf
  · exact h.not_ge hb

end NLW
