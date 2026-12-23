module

public import NLW.Scalar.HighRayContradiction
import NLW.Scalar.HighAction
import NLW.Scalar.HighMagnitude
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Action growth along admissible rays of the joined graph at `k = ∞`, `l ≥ l₀`

The carrier transport field of the joined graph (`graphJoinCarrierTransport`) is the
push-forward of the compact high ray field `highCompactRayVelocity`. This module proves
action growth along every admissible ray of that compact field on a region where the
compactified logarithmic magnitude stays above a positive lower bound `l₀ / (1 + l₀)`,
including the compactified face at reciprocal magnitude zero. This is the growth input
of a `GraphJoinRayTube` on that region.

The argument treats the cases of step 3 of the proof of Proposition 8.1 (Section 8.10): at infinity
or on an escaping ray the fixed-sign null-line comparison (`HighPhysicalNullArc`,
`high_log_comparison_of_physical_arc`; compare (7.5)) gives growth; a bounded finite ray uses class
(i) of Proposition 7.1 through `high_control_liminf_of_torus_band_geometry`.

The sign separation above the join is derived here from a continuous sign coordinate,
which is how ray tubes encode the two copies.

On the logarithmic face `l = 0` the compact magnitude velocity vanishes and the magnitude lower
bound fails, so this argument does not apply there; the paper treats `k = ∞, 0 ≤ l ≤ l₀` (where `l`
is its relative frequency `k̂`) by the image measure in (8.14), in step 2 of the proof of
Proposition 8.1, not by rays of the carrier measure.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace NLW

/-- A continuous sign coordinate equal to `±1` above the join, and equal to the control
there, forces one fixed sign of the control on every connected time set above the join. -/
theorem ae_fixed_sign_of_continuous_sign {r v σ : ℝ → ℝ} (hσc : Continuous σ)
    (hσ : ∀ t, (10 : ℝ) / 11 < r t → σ t = 1 ∨ σ t = -1)
    (hvσ : ∀ᵐ t ∂volume, (10 : ℝ) / 11 < r t → v t = σ t)
    (S : Set ℝ) (hS : IsPreconnected S) (hrS : ∀ t ∈ S, (10 : ℝ) / 11 < r t) :
    (∀ᵐ t ∂volume.restrict S, v t = 1) ∨ (∀ᵐ t ∂volume.restrict S, v t = -1) := by
  have hmeas : MeasurableSet S := (isPreconnected_iff_ordConnected.mp hS).measurableSet
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · left
    rw [Measure.restrict_empty]
    exact ae_zero.symm ▸ Filter.eventually_bot
  have hI := hS.image σ hσc.continuousOn
  have hconst : ∀ t ∈ S, σ t = σ t₀ := by
    intro t ht
    by_contra hne
    have h0 : (0 : ℝ) ∈ σ '' S := by
      rcases hσ t (hrS t ht) with h1 | h1 <;> rcases hσ t₀ (hrS t₀ ht₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact hI.Icc_subset ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩
          ⟨by rw [h2]; norm_num, by rw [h1]; norm_num⟩
      · exact hI.Icc_subset ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩
          ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨u, hu, hu0⟩ := h0
    rcases hσ u (hrS u hu) with h | h <;> rw [hu0] at h <;> norm_num at h
  have hae : ∀ᵐ t ∂volume.restrict S, v t = σ t₀ := by
    filter_upwards [ae_restrict_of_ae hvσ, ae_restrict_mem hmeas] with t h ht
    rw [h (hrS t ht), hconst t ht]
  rcases hσ t₀ (hrS t₀ ht₀) with h | h
  · left
    rwa [h] at hae
  · right
    rwa [h] at hae

section Recovery

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The Euclidean pairing on the value space `(Fin n → ℝ) × ℝ` of a ray tube. -/
@[expose] def rayTubeDot (a b : (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ i, a.1 i * b.1 i) + a.2 * b.2

theorem continuous_rayTubeDot :
    Continuous (fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ rayTubeDot p.1 p.2) := by
  unfold rayTubeDot
  refine (continuous_finsetSum _ fun i _ ↦ ?_).add
    (continuous_fst.snd.mul continuous_snd.snd)
  exact ((continuous_apply i).comp continuous_fst.fst).mul
    ((continuous_apply i).comp continuous_snd.fst)

theorem rayTubeDot_smul_left (v : ℝ) (a b : (Fin n → ℝ) × ℝ) :
    rayTubeDot (v • a) b = v * rayTubeDot a b := by
  simp only [rayTubeDot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, mul_assoc]

theorem rayTubeDot_self_pos {a : (Fin n → ℝ) × ℝ} (ha : a ≠ 0) : 0 < rayTubeDot a a := by
  have h1 : 0 ≤ ∑ i, a.1 i * a.1 i := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 := mul_self_nonneg a.2
  by_contra hle
  have hs : ∑ i, a.1 i * a.1 i = 0 := by
    unfold rayTubeDot at hle
    linarith only [hle, h1, h2]
  have h2' : a.2 * a.2 = 0 := by
    unfold rayTubeDot at hle
    linarith only [hle, h1, h2]
  apply ha
  refine Prod.ext (funext fun i ↦ ?_) (mul_self_eq_zero.mp h2')
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (a.1 j)).mp hs i
      (Finset.mem_univ i))

/-- Recovery of the control from the value of an affine controlled field, by
orthogonal projection onto the control direction `A x 1 - A x 0`. -/
@[expose] noncomputable def rayTubeControlRecovery (A : X → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ))
    (q : X × ((Fin n → ℝ) × ℝ)) : ℝ :=
  rayTubeDot (q.2 - A q.1 0) (A q.1 1 - A q.1 0) /
    rayTubeDot (A q.1 1 - A q.1 0) (A q.1 1 - A q.1 0)

omit [TopologicalSpace X] in
/-- The projection recovery inverts every affine controlled field whose control
direction never vanishes. -/
theorem rayTubeControlRecovery_apply (A : X → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ))
    (hinj : ∀ x, A x 1 ≠ A x 0) (x : X) (v : ℝ) :
    rayTubeControlRecovery A (x, A x v) = v := by
  have h1 : A x v - A x 0 = v • (A x 1 - A x 0) := by
    have ha := (A x).linear_apply_vsub v 0
    have hb := (A x).linear_apply_vsub 1 0
    simp only [vsub_eq_sub, sub_zero] at ha hb
    rw [← ha, ← hb, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  have hpos := rayTubeDot_self_pos (sub_ne_zero.mpr (hinj x))
  unfold rayTubeControlRecovery
  dsimp only
  rw [h1, rayTubeDot_smul_left, mul_div_cancel_right₀ _ hpos.ne']

/-- The projection recovery is continuous for a jointly continuous affine field whose
control direction never vanishes. -/
theorem continuous_rayTubeControlRecovery {A : X → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : X × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0) :
    Continuous (rayTubeControlRecovery A) := by
  have h0 : Continuous (fun q : X × ((Fin n → ℝ) × ℝ) ↦ A q.1 0) :=
    hA.comp (continuous_fst.prodMk continuous_const)
  have h1 : Continuous (fun q : X × ((Fin n → ℝ) × ℝ) ↦ A q.1 1) :=
    hA.comp (continuous_fst.prodMk continuous_const)
  have hd := h1.sub h0
  refine (continuous_rayTubeDot.comp ((continuous_snd.sub h0).prodMk hd)).div
    (continuous_rayTubeDot.comp (hd.prodMk hd)) fun q ↦ ?_
  exact (rayTubeDot_self_pos (sub_ne_zero.mpr (hinj q.1))).ne'

end Recovery

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}

local notation "R" => highCompactRadius (E := E)
local notation "W" => highCompactRayVelocity k m Ω δ
local notation "err" => resolvedRayError k m Ω
local notation "lift" => fun x l ↦ resolvedRayBlowDown (highRayWithMagnitude k x l)

/-- Action growth along admissible high rays (Section 8.10, step 3 of the proof of Proposition 8.1,
following `HighPhysicalNullArc.action_lower_bound` and
`high_control_liminf_of_torus_band_geometry`). A Lipschitz complete ray of the compact high field in
a compact region with compact magnitude at least `l₀ / (1 + l₀)` (the face at reciprocal magnitude
zero included), with control of modulus at most one equal to a continuous `±1` sign coordinate above
the join, has positive upper action growth `∫ (2c + 𝔢) v` at one end. The inputs are the regional
torus band geometry (class (i)) and physical null-arc coordinates for fixed-sign lifted rays. -/
theorem high_compact_ray_action_limsup_pos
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
    (geo : TorusBandGeometry S (torusRayVelocity k m Ω δ) 1)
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
  have hx (t : ℝ) : x t ∈ K := hxK t
  have hxcont : Continuous x := hLip.continuous
  have hxac (a b : ℝ) : AbsolutelyContinuousOnInterval x a b :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hrc (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ R (x t)) a b :=
    (highCompactRadius (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval (hxac a b)
  have hV : ∀ᵐ t ∂volume, |v t| ≤ 1 := hd.mono fun _ ht ↦ ht.1
  have hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ R (x s))
      (R (x t) * (1 - R (x t)) * (δ + err (x t)) * v t) t :=
    hd.mono fun t ht ↦ (highCompactRadius (E := E)).hasFDerivAt.comp_hasDerivAt t ht.2
  let e (t : ℝ) := err (x t)
  have heK : ContinuousOn err K := by
    intro q hq
    have h := contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq) (hp q hq)
    exact h.continuousAt.continuousWithinAt
  have he : Measurable e := (heK.comp_continuous hxcont hx).measurable
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn heK
  have hE : ∀ᵐ t ∂volume, |e t| ≤ B :=
    .of_forall fun t ↦ by simpa only [e, Real.norm_eq_abs] using hB _ (hx t)
  let f (t : ℝ) := (δ + e t) * v t
  have hfmeas : Measurable f := (measurable_const.add he).mul hv
  have hfb : ∀ᵐ t ∂volume, ‖f t‖ ≤ |δ| + B := by
    filter_upwards [hV, hE] with t ht he'
    change ‖(δ + e t) * v t‖ ≤ |δ| + B
    rw [Real.norm_eq_abs, abs_mul, ← mul_one (|δ| + B)]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add_right he' _)) ht
      (abs_nonneg _) ((abs_nonneg _).trans ((abs_add_le _ _).trans (add_le_add_right he' _)))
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
    have h := ((ht 0).exp.const_mul (1 : ℝ))
    simpa only [l, one_mul, mul_comm] using h
  let y (t : ℝ) := lift (x t) (l t)
  have hyK (t : ℝ) : y t ∈ S := hS _ (hx t) _ (hl t)
  have hyL (t : ℝ) : k (y t) = l t :=
    high_ray_withMagnitude_magnitude hkh (hp _ (hx t)) (hl t)
  obtain ⟨hyAC, hyD⟩ := high_ray_blowDown_ac_and_ae_hasDerivAt hkh hmh
    (fun t ↦ (hk _ (hx t)).of_le (by norm_num))
    (fun t ↦ (hm _ (hx t)).differentiableAt (by norm_num)) (fun t ↦ hp _ (hx t))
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
      filter_upwards [ae_restrict_of_ae hyD, hs] with u hu hσ
      rw [← hσ]
      exact hu)
    have hcont : ContinuousOn (fun u ↦ k (y u)) (uIcc s t) := by
      simpa only [hyL] using (hlac s t).continuousOn
    rw [← hlog s t, ← hyL s, ← hyL t]
    exact high_log_comparison_of_physical_arc hdir p.position_ac p.covector_ac
      p.timeCovector_ne p.covector_deriv p.covector_null p.position_deriv p.phase_ac
      p.phase_deriv p.timeDerivative_continuousOn p.gradient_continuousOn hcont
      p.magnitude_pairing hc₀ hcC p.timelike_lower p.timelike_upper p.phase_bound
  exact high_action_limsup_pos (l₀ := l₀) (M := 10 / l₀)
    hl₀ hδ hc hcoeff le_rfl hrc (fun t ↦ hr _ (hx t)) he hv hE hV
    (hR.mono fun _ ht ↦ ht.deriv)
    (ae_fixed_sign_of_continuous_sign hσc hσ hvσ) hcompare
    (fun M hmag _ ↦ high_control_liminf_of_torus_band_geometry hx hS geo hkh hmh
      (fun q hq ↦ (hk q hq).of_le (by norm_num))
      (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hp hxac
      (hd.mono fun _ ht ↦ ht.2)
      (fun t ↦ lt_of_le_of_ne (hr _ (hx t)).2 (fun ht ↦ by
        have hlo := (hmag t).1
        rw [ht, sub_self, div_zero, zero_div] at hlo
        exact one_pos.not_ge hlo))
      hR hmag hv hV)

end Growth

end NLW
