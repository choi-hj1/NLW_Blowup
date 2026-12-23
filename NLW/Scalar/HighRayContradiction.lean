module

public import NLW.Scalar.HighCompactTransport
public import NLW.Scalar.TorusBandGrowth
public import NLW.Scalar.LightArcTransfer
import NLW.Scalar.HighAction
import NLW.Scalar.HighMagnitude
import NLW.Scalar.HighLightTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometry and action of compactified high rays

The positive magnitude lift recovers the homogeneous Hamiltonian equation.
The physical null covector gives the comparison used on separated intervals.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace NLW

private theorem high_ac_comp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : ℝ → X} {f : X → Y} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 f (x t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
  have hloc : LocallyLipschitzOn (x '' uIcc a b) f := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, U, hU, hL⟩ := (hf t ht).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx


private theorem high_ac_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {u : ℝ → X} {w : ℝ → Y} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (u t, w t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hu hw ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hw (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun (n, I) hI hl ↦ ?_⟩
  have hU := h₁ (n, I) hI (hl.trans_le (min_le_left _ _))
  have hW := h₂ (n, I) hI (hl.trans_le (min_le_right _ _))
  calc
    _ ≤ (∑ i ∈ Finset.range n, dist (u (I i).1) (u (I i).2)) +
        (∑ i ∈ Finset.range n, dist (w (I i).1) (w (I i).2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ max_le_add_of_nonneg dist_nonneg dist_nonneg
    _ < ε := by linarith only [hU, hW]

section Lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}

/-- Restore a covector of metric magnitude `l` from the compact ray's direction. -/
@[expose] noncomputable def highRayWithMagnitude (k : TorusRayPhase E → ℝ)
    (q : ResolvedRayPhase E) (l : ℝ) : ResolvedRayPhase E :=
  (q.1, q.2.1, l / k (resolvedRayUnit q), q.2.2.2)

omit [FiniteDimensional ℝ E] in
/-- The restored covector has exactly the prescribed positive metric magnitude. -/
theorem high_ray_withMagnitude_magnitude {q : ResolvedRayPhase E} {l : ℝ}
    (hkh : torus_ray_pos_homogeneous k) (hk : 0 < k (resolvedRayUnit q)) (hl : 0 < l) :
    k (resolvedRayBlowDown (highRayWithMagnitude k q l)) = l := by
  change k (torusRayFiberScale (l / k (resolvedRayUnit q)) (resolvedRayUnit q)) = l
  rw [hkh _ (div_pos hl hk), div_mul_cancel₀ _ hk.ne']

/-- Restoring a positive magnitude with the logarithmic rate gives the original
homogeneous Hamiltonian velocity, including when the compact ray lies at infinity. -/
theorem hasDerivAt_high_ray_blowDown {x : ℝ → ResolvedRayPhase E} {l : ℝ → ℝ}
    {t v : ℝ}
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (x t)))
    (hm : DifferentiableAt ℝ m (resolvedRayUnit (x t)))
    (hp : 0 < k (resolvedRayUnit (x t))) (hl : 0 < l t)
    (hx : HasDerivAt x (highCompactRayVelocity k m Ω δ (x t) v) t)
    (hld : HasDerivAt l (((δ + resolvedRayError k m Ω (x t)) * v) * l t) t) :
    HasDerivAt (fun s ↦ resolvedRayBlowDown (highRayWithMagnitude k (x s) (l s)))
      (torusRayVelocity k m Ω δ (resolvedRayBlowDown (highRayWithMagnitude k (x t) (l t))) v) t := by
  let q := x t
  let w := torusRayVelocity k m Ω δ (resolvedRayUnit q) v
  let a := ⟪q.2.2.2, w.2.2⟫_ℝ
  let H := k (resolvedRayUnit q)
  let d := (δ + resolvedRayError k m Ω q) * v
  let p := highRayWithMagnitude k q (l t)
  have hkd := hk.hasFDerivAt.comp_hasDerivAt t
    ((resolvedRayUnit (E := E)).hasFDerivAt.comp_hasDerivAt t hx)
  change HasDerivAt (fun s ↦ k (resolvedRayUnit (x s)))
    (fderiv ℝ k (resolvedRayUnit q) (resolvedRayUnit
      (highCompactRayVelocity k m Ω δ q v))) t at hkd
  have htest : fderiv ℝ k (resolvedRayUnit q)
      (resolvedRayUnit (highCompactRayVelocity k m Ω δ q v)) = (d - a) * H := by
    let u : ResolvedRayPhase E := (q.1, q.2.1, 1, q.2.2.2)
    let R := highCompactRadius (E := E)
    have hF := (R.hasFDerivAt (x := u)).mul
      (hk.hasFDerivAt.comp u (resolvedRayUnit (E := E)).hasFDerivAt)
    change HasFDerivAt (resolvedRayMagnitude k) _ u at hF
    have h := fderiv_resolved_rayMagnitude_velocity (k := k) (m := m) Ω δ v u hkh hk hm hp
    rw [hF.fderiv] at h
    change R u * fderiv ℝ k (resolvedRayUnit q)
      (resolvedRayUnit (highCompactRayVelocity k m Ω δ q v)) +
        H * R (resolvedRayVelocity k m Ω δ u v) = d * (1 * H) at h
    have hR : R (resolvedRayVelocity k m Ω δ u v) = 1 * a := rfl
    rw [show R u = 1 from rfl, hR, one_mul, one_mul, one_mul] at h
    calc
      _ = d * H - H * a := eq_sub_of_add_eq h
      _ = _ := by ring
  rw [htest] at hkd
  have hrad := hld.fun_div hkd hp.ne'
  have hradEq : (d * l t * H - l t * ((d - a) * H)) / H ^ 2 = (l t / H) * a := by
    field_simp
    ring
  rw [hradEq] at hrad
  have hvel : HasDerivAt (fun s ↦ highRayWithMagnitude k (x s) (l s))
      (resolvedRayVelocity k m Ω δ p v) t := by
    have hphase := hx.hasFDerivAt.fst.hasDerivAt
    have hbase := hx.hasFDerivAt.snd.fst.hasDerivAt
    have hdir := hx.hasFDerivAt.snd.snd.snd.hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hphase hbase hdir
    change HasDerivAt (fun s ↦ (x s).1) w.1 t at hphase
    change HasDerivAt (fun s ↦ (x s).2.1) w.2.1 t at hbase
    change HasDerivAt (fun s ↦ (x s).2.2.2) (w.2.2 - a • q.2.2.2) t at hdir
    rw [resolved_rayVelocity_apply, resolved_raySplit_apply]
    exact hphase.prodMk (hbase.prodMk (hrad.prodMk hdir))
  have hc := (contDiff_resolved_rayBlowDown (E := E) (n := 1)).differentiable
    one_ne_zero p
  have h := hc.hasFDerivAt.comp_hasDerivAt t hvel
  rw [fderiv_resolved_rayBlowDown_velocity Ω δ v p (div_pos hl hp) hkh hmh hk hm] at h
  exact h

end Lift


section Lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}

/-- The positive magnitude lift preserves local absolute continuity and
transports the compact ray equation to the full covector equation. -/
theorem high_ray_blowDown_ac_and_ae_hasDerivAt
    {x : ℝ → ResolvedRayPhase E} {l v : ℝ → ℝ}
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ∀ t, ContDiffAt ℝ 1 k (resolvedRayUnit (x t)))
    (hm : ∀ t, DifferentiableAt ℝ m (resolvedRayUnit (x t)))
    (hp : ∀ t, 0 < k (resolvedRayUnit (x t))) (hl : ∀ t, 0 < l t)
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hlac : ∀ a b, AbsolutelyContinuousOnInterval l a b)
    (hd : ∀ᵐ t ∂volume, HasDerivAt x (highCompactRayVelocity k m Ω δ (x t) (v t)) t)
    (hld : ∀ᵐ t ∂volume,
      HasDerivAt l (((δ + resolvedRayError k m Ω (x t)) * v t) * l t) t) :
    let y := fun t ↦ resolvedRayBlowDown (highRayWithMagnitude k (x t) (l t))
    (∀ a b, AbsolutelyContinuousOnInterval y a b) ∧
      ∀ᵐ t ∂volume, HasDerivAt y (torusRayVelocity k m Ω δ (y t) (v t)) t := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro a b
    apply high_ac_comp (high_ac_prod (hx a b) (hlac a b))
      (f := fun p : ResolvedRayPhase E × ℝ ↦ resolvedRayBlowDown
        (highRayWithMagnitude k p.1 p.2))
    intro t _
    apply (contDiff_resolved_rayBlowDown (n := 1)).contDiffAt.comp
    have h := (hk t).comp (x t, l t) ((resolvedRayUnit (E := E)).contDiff.contDiffAt.comp
      (x t, l t) contDiffAt_fst)
    exact contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.fst.prodMk ((contDiffAt_snd.div h (hp t).ne').prodMk
        contDiffAt_fst.snd.snd.snd))
  · filter_upwards [hd, hld] with t ht hlt
    exact hasDerivAt_high_ray_blowDown hkh hmh ((hk t).differentiableAt one_ne_zero)
      (hm t) (hp t) (hl t) ht hlt

end Lift

open scoped InnerProductSpace in
/-- The physical null-arc equations and the uniform timelike and phase-graph
bounds give the same logarithmic error for both orientations. The pairing for the
magnitude can hold almost everywhere, since the magnitude is continuous. -/
theorem high_log_comparison_of_physical_arc
    {z π : ℝ → ℝ × Space} {phase T b l factor : ℝ → ℝ} {g : ℝ → Space}
    {s t σ δ c C : ℝ}
    (hdir : σ * (t - s) = |t - s|)
    (hz : AbsolutelyContinuousOnInterval z s t) (hπ : AbsolutelyContinuousOnInterval π s t)
    (hτ : (π s).1 ≠ 0)
    (hzero : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt π 0 u)
    (hnull : ∀ᵐ u ∂volume, u ∈ uIcc s t → (π u).1 ^ 2 = ‖(π u).2‖ ^ 2)
    (hvel : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt z (factor u • ((π u).1, -(π u).2)) u)
    (hphase : AbsolutelyContinuousOnInterval phase s t)
    (hphase' : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt phase (-σ) u)
    (hb : ContinuousOn b (uIcc s t)) (hg : ContinuousOn g (uIcc s t))
    (hl : ContinuousOn l (uIcc s t))
    (hpair : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      l u = Real.exp (-δ * phase u) *
        (|(π u).1 * b u - ⟪(π u).2, g u⟫_ℝ| / (b u ^ 2 - ‖g u‖ ^ 2)))
    (hc : 0 < c) (hcC : c ≤ C)
    (hminus : ∀ u ∈ uIcc s t, c ≤ T u * (b u - ‖g u‖))
    (hplus : ∀ u ∈ uIcc s t, T u * (b u + ‖g u‖) ≤ C)
    (hgraph : ∀ u ∈ uIcc s t, c ≤ T u * Real.exp (phase u) ∧
      T u * Real.exp (phase u) ≤ C) :
    (1 + δ) * |t - s| - 2 * Real.log (C / c) ≤ Real.log (l t / l s) := by
  by_cases hst : s = t
  · subst t
    have hn := Real.log_nonneg ((le_div_iff₀ hc).2 (by simpa only [one_mul] using hcC))
    by_cases he : l s = 0
    · simp only [he, zero_div, Real.log_zero, sub_self, abs_zero, mul_zero, zero_sub]
      linarith only [hn]
    · rw [div_self he, Real.log_one, sub_self, abs_zero, mul_zero]
      linarith only [hn]
  obtain ⟨e, he, hconst, _⟩ := physical_null_arc_eq_line hst hz hπ hτ hzero hnull hvel
  have htl (u : ℝ) (hu : u ∈ uIcc s t) : ‖g u‖ < b u := by
    have hT := pos_of_mul_pos_left (hc.trans_le (hgraph u hu).1) (Real.exp_pos _).le
    exact sub_pos.mp (pos_of_mul_pos_right (hc.trans_le (hminus u hu)) hT.le)
  have hmag := eqOn_highLightMagnitude_of_ae_physical_pairing hst hconst
    hphase.continuousOn hb hg hl htl hpair
  have hdrop : phase s - phase t = |t - s| := by
    rw [light_time_eq_affine hphase hphase' t right_mem_uIcc, sub_sub_cancel, hdir]
  have h := abs_log_ratio_sub_of_high_light_magnitude he hc (abs_pos.mpr hτ)
    hminus hplus hgraph hmag hdrop
  have hlo := (abs_le.mp h).1
  linarith only [hlo]


section Exclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [borelE : BorelSpace E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}

local notation "R" => highCompactRadius (E := E)
local notation "W" => highCompactRayVelocity k m Ω δ
local notation "err" => resolvedRayError k m Ω
local notation "lift" => fun x l ↦ resolvedRayBlowDown (highRayWithMagnitude k x l)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Regional speed, orientation, and primitive bounds give the required
control average on a bounded finite high ray. The magnitude in the lifted
torus equation is divided by the lower edge of the supported magnitudes. -/
theorem high_control_liminf_of_torus_band_geometry
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ} {l₀ M : ℝ}
    (hxK : ∀ t, x t ∈ K)
    (hS : ∀ q ∈ K, ∀ l > 0, lift q l ∈ S)
    (geo : TorusBandGeometry S (torusRayVelocity k m Ω δ) 1)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ∀ q ∈ K, ContDiffAt ℝ 1 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, DifferentiableAt ℝ m (resolvedRayUnit q))
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t ∂volume, HasDerivAt x (W (x t) (v t)) t)
    (hr : ∀ t, R (x t) < 1)
    (hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ R (x s))
      (R (x t) * (1 - R (x t)) * (δ + err (x t)) * v t) t)
    (hmag : ∀ t, (R (x t) / (1 - R (x t))) / l₀ ∈ Icc 1 M)
    (hv : Measurable v) (hvb : ∀ᵐ t ∂volume, |v t| ≤ 1) :
    0 < liminf (fun t ↦ (∫ u in 0..t, v u) / t) atTop ∨
      0 < liminf (fun t ↦ (∫ u in 0..(-t), v u) / t) atTop := by
  let l (t : ℝ) := (R (x t) / (1 - R (x t))) / l₀
  have hl (t : ℝ) : 0 < l t := zero_lt_one.trans_le (hmag t).1
  have hlac (a b : ℝ) : AbsolutelyContinuousOnInterval l a b :=
    by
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
  exact geo.positive_oriented_control_liminf
    (k := k) (M := M) (x := fun t ↦ lift (x t) (l t))
    ⟨fun t _ ↦ hS _ (hxK t) _ (hl t), fun t ↦ by
      rw [high_ray_withMagnitude_magnitude hkh (hp _ (hxK t)) (hl t)]
      exact hmag t, hv, hac, hderiv, hvb⟩


/-- Physical spacetime and covector coordinates for a signed ray on a closed interval.
The two constants bound the phase graph and the extremal null derivatives in units of
remaining time. The magnitude is the pairing with the timelike phase gradient. -/
structure HighPhysicalNullArc (l : ℝ → ℝ) (s t σ δ c₀ C₀ : ℝ) where
  position : ℝ → ℝ × Space
  covector : ℝ → ℝ × Space
  phase : ℝ → ℝ
  timeDerivative : ℝ → ℝ
  gradient : ℝ → Space
  factor : ℝ → ℝ
  position_ac : AbsolutelyContinuousOnInterval position s t
  covector_ac : AbsolutelyContinuousOnInterval covector s t
  timeCovector_ne : (covector s).1 ≠ 0
  covector_deriv : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt covector 0 u
  covector_null : ∀ᵐ u ∂volume, u ∈ uIcc s t →
    (covector u).1 ^ 2 = ‖(covector u).2‖ ^ 2
  position_deriv : ∀ᵐ u ∂volume, u ∈ uIcc s t →
    HasDerivAt position (factor u • ((covector u).1, -(covector u).2)) u
  phase_ac : AbsolutelyContinuousOnInterval phase s t
  phase_deriv : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt phase (-σ) u
  timeDerivative_continuousOn : ContinuousOn timeDerivative (uIcc s t)
  gradient_continuousOn : ContinuousOn gradient (uIcc s t)
  magnitude_pairing : ∀ᵐ u ∂volume, u ∈ uIcc s t →
    l u = Real.exp (-δ * phase u) *
      (|(covector u).1 * timeDerivative u - ⟪(covector u).2, gradient u⟫_ℝ| /
        (timeDerivative u ^ 2 - ‖gradient u‖ ^ 2))
  timelike_lower : ∀ u ∈ uIcc s t, c₀ ≤ -(position u).1 * (timeDerivative u - ‖gradient u‖)
  timelike_upper : ∀ u ∈ uIcc s t, -(position u).1 * (timeDerivative u + ‖gradient u‖) ≤ C₀
  phase_bound : ∀ u ∈ uIcc s t,
    c₀ ≤ -(position u).1 * Real.exp (phase u) ∧ -(position u).1 * Real.exp (phase u) ≤ C₀

/-- A fixed-sign physical arc gives an action increment with uniform slope
`2 * c + 1` and error `2 * log (C₀ / c₀)`, in either time orientation. -/
theorem HighPhysicalNullArc.action_lower_bound
    {l e v : ℝ → ℝ} {s t σ δ c c₀ C₀ : ℝ}
    (p : HighPhysicalNullArc l s t σ δ c₀ C₀)
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hdir : σ * (t - s) = |t - s|)
    (hv : IntervalIntegrable v volume s t)
    (hsign : ∀ᵐ u ∂volume.restrict (uIcc s t), v u = σ)
    (he : IntervalIntegrable (fun u ↦ (δ + e u) * v u) volume s t)
    (hlog : Real.log (l t / l s) = ∫ u in s..t, (δ + e u) * v u)
    (hl : ContinuousOn l (uIcc s t)) :
    (2 * c + 1) * |t - s| - 2 * Real.log (C₀ / c₀) ≤
      ∫ u in s..t, (2 * c + e u) * v u := by
  have h := high_log_comparison_of_physical_arc hdir p.position_ac p.covector_ac
    p.timeCovector_ne p.covector_deriv p.covector_null p.position_deriv p.phase_ac
    p.phase_deriv p.timeDerivative_continuousOn p.gradient_continuousOn hl
    p.magnitude_pairing hc₀ hcC p.timelike_lower p.timelike_upper p.phase_bound
  have hvσ : (∫ u in s..t, v u) = |t - s| := by
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hsign),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm, hdir]
  rw [intervalIntegral_ray_action_eq_log_ratio_add hv he hlog, hvσ]
  calc
    _ = (1 + δ) * |t - s| - 2 * Real.log (C₀ / c₀) + (2 * c - δ) * |t - s| := by ring
    _ ≤ _ := add_le_add_left h _

/-- A canonical Minkowski chart gives the physical null-arc equations by cotangent
transfer. The remaining inputs are the phase-gradient pairing and its geometric bounds. -/
theorem high_physical_null_arc_of_chart
    (Φ : OpenPartialHomeomorph (ℝ × Space) (ℝ × Space))
    (A : (ℝ × Space) → (ℝ × Space) →L[ℝ] (ℝ × Space))
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hA : ContDiffOn ℝ 1 A Φ.target)
    (hInv : ∀ q ∈ Φ.target, HasFDerivAt Φ.symm (A q) q)
    {x v : ℝ → ℝ × Space} {ξ p : ℝ → StrongDual ℝ (ℝ × Space)}
    {phase b l factor : ℝ → ℝ} {g : ℝ → Space} {s t σ δ c₀ C₀ : ℝ}
    (hst : s ≠ t) (hchart : MapsTo x (uIcc s t) Φ.source)
    (hAC : AbsolutelyContinuousOnInterval (fun u ↦ (x u, ξ u)) s t)
    (hHam : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt x (v u) u ∧ HasDerivAt ξ (p u) u ∧
      (∀ ζ : StrongDual ℝ (ℝ × Space), ζ (v u) = factor u *
        fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x u)) (ξ u) ζ) ∧
      (∀ w : ℝ × Space, p u w = -(factor u *
        fderiv ℝ (fun q ↦ lightPullbackSymbol Φ lightMinkowskiForm q (ξ u)) (x u) w)))
    (hξ : ξ s ≠ 0) (hnull : lightPullbackSymbol Φ lightMinkowskiForm (x s) (ξ s) = 0)
    (hphase : AbsolutelyContinuousOnInterval phase s t)
    (hphase' : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt phase (-σ) u)
    (hb : ContinuousOn b (uIcc s t)) (hg : ContinuousOn g (uIcc s t))
    (hpair : let π := fun u ↦ lightCovectorComponents (lightPhysicalCovector Φ (x u) (ξ u))
      ∀ᵐ u ∂volume, u ∈ uIcc s t →
        l u = Real.exp (-δ * phase u) *
          (|(π u).1 * b u - ⟪(π u).2, g u⟫_ℝ| / (b u ^ 2 - ‖g u‖ ^ 2)))
    (hminus : ∀ u ∈ uIcc s t, c₀ ≤ -(Φ (x u)).1 * (b u - ‖g u‖))
    (hplus : ∀ u ∈ uIcc s t, -(Φ (x u)).1 * (b u + ‖g u‖) ≤ C₀)
    (hgraph : ∀ u ∈ uIcc s t, c₀ ≤ -(Φ (x u)).1 * Real.exp (phase u) ∧
      -(Φ (x u)).1 * Real.exp (phase u) ≤ C₀) :
    Nonempty (HighPhysicalNullArc l s t σ δ c₀ C₀) := by
  let π (u : ℝ) := lightCovectorComponents (lightPhysicalCovector Φ (x u) (ξ u))
  obtain ⟨hz, hη, hvel⟩ := light_minkowski_arc_transfer Φ A hΦ hA hInv hchart hAC hHam
  obtain ⟨_, _, hτ, hconst, _, _⟩ :=
    light_minkowski_null_arc_eq_line Φ A hΦ hA hInv hst hchart hAC hHam hξ hnull
  have hn : (π s).1 ^ 2 = ‖(π s).2‖ ^ 2 := by
    rw [light_minkowski_pullback_symbol_eq, sub_eq_zero] at hnull
    exact hnull
  refine ⟨{
    position := fun u ↦ Φ (x u)
    covector := π
    phase := phase
    timeDerivative := b
    gradient := g
    factor := fun u ↦ 2 * factor u
    position_ac := hz
    covector_ac := lightCovectorComponents.lipschitzWith.comp_absolutelyContinuousOnInterval hη
    timeCovector_ne := hτ
    covector_deriv := ?_
    covector_null := ?_
    position_deriv := hvel.mono fun _ hu hmem ↦ (hu hmem).1
    phase_ac := hphase
    phase_deriv := hphase'
    timeDerivative_continuousOn := hb
    gradient_continuousOn := hg
    magnitude_pairing := hpair
    timelike_lower := hminus
    timelike_upper := hplus
    phase_bound := hgraph }⟩
  · filter_upwards [hvel] with u hu hmem
    have h := lightCovectorComponents.hasFDerivAt.comp_hasDerivAt u (hu hmem).2
    rwa [map_zero] at h
  · filter_upwards with u hu
    have h : π u = π s := congrArg lightCovectorComponents (hconst hu)
    rwa [h]

include borelE in
/-- The summed and separated high measures vanish given regional torus estimates and
physical null-arc coordinates for the fixed-sign covector equation. Positive magnitudes
can be lifted even at the compactified face, with the same phase and direction.
The finite lower-magnitude argument uses the geometric crossing and primitive estimates. -/
theorem high_measure_eq_zero_of_geometric_bounds
    {K : Set (ResolvedRayPhase E)} {S : Set (TorusRayPhase E)}
    {μ : Bool → Measure (ResolvedRayPhase E)} [∀ s, IsFiniteMeasure (μ s)]
    {l₀ c₀ C₀ : ℝ}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hl₀ : 0 < l₀) (hr : ∀ x ∈ K, R x ∈ Icc (l₀ / (1 + l₀)) 1)
    (hphase : K ⊆ resolvedRayPhaseSet)
    (hk : ∀ x ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit x))
    (hm : ∀ x ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit x))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hp : ∀ x ∈ K, 0 < k (resolvedRayUnit x)) (hΩ : Ω.1 ≠ 0)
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
    (hglobal : ∀ f : ResolvedRayPhase E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 0 < R x} →
      let T x := fderiv ℝ f x (W x 0 - W x 1) - (2 * c + err x) * f x
      (∫ x, fderiv ℝ f x (W x 0) ∂(μ true + μ false)) =
        (∫ x, T x ∂μ true) - (∫ x, T x ∂μ false))
    (hsep : ∀ (s : Bool) (f : ResolvedRayPhase E → ℝ), ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ {x | (10 : ℝ) / 11 < R x} →
      let σ : ℝ := if s then 1 else -1
      (∫ x, fderiv ℝ f x (W x σ) + (2 * c + err x) * σ * f x ∂μ s) = 0) :
    μ true + μ false = 0 := by
  by_contra hne
  obtain ⟨_, x, _, v, hLip, hxK, hv, _, _, hd, _, hsign, hf, hb⟩ :=
    exists_high_compact_ray_of_weak_identities hK hμ hl₀ hr hphase hk hm hp hΩ hglobal hsep hne
  have hx (t : ℝ) : x t ∈ K := hxK (mem_univ t)
  have hxLip := LipschitzWith.prod_fst.comp hLip
  have hxcont : Continuous x := hxLip.continuous
  have hxac (a b : ℝ) : AbsolutelyContinuousOnInterval x a b :=
    hxLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hrc (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ R (x t)) a b :=
    (highCompactRadius (E := E)).lipschitzWith.comp_absolutelyContinuousOnInterval (hxac a b)
  have hV : ∀ᵐ t ∂volume, |v t| ≤ 1 := hd.mono fun _ ht ↦ abs_le.mpr ht.1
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
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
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
    hl hxac hlac (hd.mono fun _ ht ↦ ht.2.1) hld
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
  have hG := high_action_limsup_pos (l₀ := l₀) (M := 10 / l₀)
    hl₀ hδ hc hcoeff le_rfl hrc (fun t ↦ hr _ (hx t)) he hv hE hV
    (hd.mono fun _ ht ↦ ht.2.2.1.deriv) hsign hcompare
    (fun M hmag _ ↦ high_control_liminf_of_torus_band_geometry hx hS geo hkh hmh
      (fun q hq ↦ (hk q hq).of_le (by norm_num))
      (fun q hq ↦ (hm q hq).differentiableAt (by norm_num)) hp hxac
      (hd.mono fun _ ht ↦ ht.2.1)
      (fun t ↦ lt_of_le_of_ne (hr _ (hx t)).2 (fun ht ↦ by
        have hlo := (hmag t).1
        rw [ht, sub_self, div_zero, zero_div] at hlo
        exact one_pos.not_ge hlo))
      (hd.mono fun _ ht ↦ ht.2.2.1) hmag hv hV)
  exact hG.elim (fun h ↦ h.not_ge hf) (fun h ↦ h.not_ge hb)

end Exclusion
end NLW
