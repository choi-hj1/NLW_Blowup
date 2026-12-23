module

public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Scalar.JoinedBandClosure
public import NLW.Scalar.ResolvedGrowth

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low window with separate sign copies

Lemma 8.11 and class (ii) of Corollary 7.2. Below the first instability band the current is not
controlled by the position measure through a single density: the two low copies `Y₊`, `Y₋` are
transported separately with controls `± 1 / β'(k)` (`β` is the exponent `ν` of Lemma A.7), and they
are joined to the high current at the threshold.

The limiting symbols have only two derivatives, so the magnitude of a covector is not a smooth
function. In the ray coordinates of `LogFaceRayCoordinates` the magnitude is a coordinate, and
the exclusion theorem for joined copies applies there. Its class (ii) paths are lifted to resolved
covectors, including at zero magnitude, where the weighted geometry gives the growth.

* `vanishCloseLowLift`: the lift of ray coordinates to resolved covectors of magnitude `Λ x₁₀`.
  The factor `Λ` converts the magnitude slot to the frozen frequency.
* `fderiv_vanishCloseLowLift`: the lift intertwines the two controlled fields at every magnitude.
* `is_classTwoPath_vanishCloseLowLift`: class (ii) paths lift to class (ii) paths.
* `GraphJoinPlateauLimitSymbols.lowWindow_measure_eq_zero`: the closed low window is null.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space

section Lift

/-- The resolved covector over a ray state whose frozen magnitude is `Λ` times the magnitude slot. -/
@[expose] def vanishCloseLowLift (k : TorusRayPhase Space → ℝ) (Λ : ℝ) (x : Ray) : RayR :=
  highRayWithMagnitude k (logFaceRayToResolved x) (Λ * x 10)

variable {k m : TorusRayPhase Space → ℝ} {Λ : ℝ} {x : Ray}

theorem resolvedRayUnit_vanishCloseLowLift :
    resolvedRayUnit (vanishCloseLowLift k Λ x) = resolvedRayUnit (logFaceRayToResolved x) := rfl

theorem resolvedRayMagnitude_vanishCloseLowLift
    (hp : k (resolvedRayUnit (logFaceRayToResolved x)) ≠ 0) :
    resolvedRayMagnitude k (vanishCloseLowLift k Λ x) = Λ * x 10 :=
  div_mul_cancel₀ _ hp

theorem contDiffAt_vanishCloseLowLift {n : ℕ∞ω}
    (hk : ContDiffAt ℝ n k (resolvedRayUnit (logFaceRayToResolved x)))
    (hp : k (resolvedRayUnit (logFaceRayToResolved x)) ≠ 0) :
    ContDiffAt ℝ n (vanishCloseLowLift k Λ) x := by
  have hq : ContDiffAt ℝ n logFaceRayToResolved x := logFaceRayToResolved.contDiff.contDiffAt
  have h10 : ContDiffAt ℝ n (fun y : Ray ↦ y 10) x :=
    (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10).contDiffAt
  have hu : ContDiffAt ℝ n (fun y : Ray ↦ resolvedRayUnit (logFaceRayToResolved y)) x :=
    ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved).contDiff.contDiffAt
  exact hq.fst.prodMk (hq.snd.fst.prodMk
    (((contDiffAt_const.mul h10).div (hk.comp x hu) hp).prodMk hq.snd.snd.snd))

/-- The magnitude symbol along the angular part of the resolved velocity: the radial component is
removed by homogeneity. -/
private theorem fderiv_unit_velocity (Ω : ℝ × ℝ) (δ v : ℝ) (q : RayR)
    (hkh : torus_ray_pos_homogeneous k) (hk : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hm : DifferentiableAt ℝ m (resolvedRayUnit q)) (hp : 0 < k (resolvedRayUnit q)) :
    fderiv ℝ k (resolvedRayUnit q) (resolvedRayUnit (resolvedRayVelocity k m Ω δ q v)) =
      k (resolvedRayUnit q) * ((δ + resolvedRayError k m Ω q) * v -
        ⟪q.2.2.2, (torusRayVelocity k m Ω δ (resolvedRayUnit q) v).2.2⟫_ℝ) := by
  let q₁ : RayR := (q.1, q.2.1, 1, q.2.2.2)
  have hu : resolvedRayUnit q₁ = resolvedRayUnit q := rfl
  have h := fderiv_resolved_rayMagnitude_velocity (k := k) (m := m) Ω δ v q₁ hkh hk hm hp
  let P : RayR →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    ((ContinuousLinearMap.snd ℝ Space (ℝ × Space)).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × ℝ × Space)))
  have hd : HasFDerivAt (resolvedRayMagnitude k) _ q₁ := P.hasFDerivAt.mul
    (hk.hasFDerivAt.comp q₁ (resolvedRayUnit (E := Space)).hasFDerivAt)
  rw [hd.fderiv] at h
  change 1 * fderiv ℝ k (resolvedRayUnit q) (resolvedRayUnit (resolvedRayVelocity k m Ω δ q v)) +
    k (resolvedRayUnit q) *
      (1 * ⟪q.2.2.2, (torusRayVelocity k m Ω δ (resolvedRayUnit q) v).2.2⟫_ℝ) =
    ((δ + resolvedRayError k m Ω q) * v) * (1 * k (resolvedRayUnit q)) at h
  linear_combination h

/-- The lift carries the ray field to the resolved field, also on the face of zero magnitude. -/
theorem fderiv_vanishCloseLowLift (Ω : ℝ × ℝ) (δ c v : ℝ)
    (hkh : torus_ray_pos_homogeneous k)
    (hk : ContDiffAt ℝ 1 k (resolvedRayUnit (logFaceRayToResolved x)))
    (hm : DifferentiableAt ℝ m (resolvedRayUnit (logFaceRayToResolved x)))
    (hp : 0 < k (resolvedRayUnit (logFaceRayToResolved x))) :
    fderiv ℝ (vanishCloseLowLift k Λ) x (logFaceRayField k m Ω δ c x v).1 =
      resolvedRayVelocity k m Ω δ (vanishCloseLowLift k Λ x) v := by
  let q := logFaceRayToResolved x
  let W := resolvedRayVelocity k m Ω δ q v
  let e := resolvedRayError k m Ω q
  let a := ⟪q.2.2.2, (torusRayVelocity k m Ω δ (resolvedRayUnit q) v).2.2⟫_ℝ
  let ξ : Ray := (logFaceRayField k m Ω δ c x v).1
  have hkd : DifferentiableAt ℝ k (resolvedRayUnit q) := hk.differentiableAt one_ne_zero
  have hξ : logFaceRayToResolved ξ = (W.1, W.2.1, ((δ + e) * v) * x 10, W.2.2.2) := by
    simp only [ξ, logFaceRayField_apply, logFaceRayToResolved_resolvedToRay]
    rfl
  have hξ₁₀ : ξ 10 = ((δ + e) * v) * x 10 := congrArg (fun r : RayR ↦ r.2.2.1) hξ
  have hq : HasFDerivAt (fun y : Ray ↦ logFaceRayToResolved y) logFaceRayToResolved x :=
    logFaceRayToResolved.hasFDerivAt
  have hκ : HasFDerivAt (fun y : Ray ↦ k (resolvedRayUnit (logFaceRayToResolved y)))
      ((fderiv ℝ k (resolvedRayUnit q)).comp
        ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved)) x :=
    hkd.hasFDerivAt.comp x
      ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved).hasFDerivAt
  have h10 : HasFDerivAt (fun y : Ray ↦ Λ * y 10)
      (Λ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 10) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) (10 : Fin 11) x).const_mul Λ
  have hr := h10.mul ((hasDerivAt_inv hp.ne').comp_hasFDerivAt x hκ)
  have hall := hq.fst.prodMk (hq.snd.fst.prodMk (hr.prodMk hq.snd.snd.snd))
  have hfun : HasFDerivAt (vanishCloseLowLift k Λ) _ x := hall
  rw [hfun.fderiv]
  have hunit : resolvedRayUnit (logFaceRayToResolved ξ) = resolvedRayUnit W := by
    rw [hξ]
    rfl
  have hκ' : fderiv ℝ k (resolvedRayUnit q) (resolvedRayUnit (logFaceRayToResolved ξ)) =
      k (resolvedRayUnit q) * ((δ + e) * v - a) := by
    rw [hunit]
    exact fderiv_unit_velocity Ω δ v q hkh hkd hm hp
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (logFaceRayToResolved ξ).1 = W.1
    rw [hξ]
  · change (logFaceRayToResolved ξ).2.1 = W.2.1
    rw [hξ]
  · change (Λ * x 10) * (-(k (resolvedRayUnit q) ^ 2)⁻¹ * fderiv ℝ k (resolvedRayUnit q)
        (resolvedRayUnit (logFaceRayToResolved ξ))) + (k (resolvedRayUnit q))⁻¹ * (Λ * ξ 10) =
      (Λ * x 10 / k (resolvedRayUnit q)) * a
    have hne : k (resolvedRayUnit q) ≠ 0 := hp.ne'
    rw [hκ', hξ₁₀]
    field_simp
    ring
  · change (logFaceRayToResolved ξ).2.2.2 = W.2.2.2
    rw [hξ]

end Lift

section Paths

private theorem continuous_of_ac {E : Type*} [NormedAddCommGroup E] {x : ℝ → E}
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b) : Continuous x := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have h := (hx (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (by linarith only)] at h
  exact h.continuousAt (Icc_mem_nhds (by linarith only) (by linarith only))

private theorem ac_comp_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E} {f : E → F} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hf : ∀ q ∈ x '' uIcc a b, ContDiffAt ℝ 1 f q) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
  have hloc : LocallyLipschitzOn (x '' uIcc a b) f := by
    intro q hq
    obtain ⟨C, W, hW, hC⟩ := (hf q hq).exists_lipschitzOnWith
    exact ⟨C, W, mem_nhdsWithin_of_mem_nhds hW, hC⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

variable {R : ℝ}

/-- The resolved states over the closed ball of radius `R` with frozen magnitude at most `n₀`,
including zero magnitude. -/
@[expose] def vanishCloseLowStates (L : GraphJoinPlateauLimitSymbols R) (n₀ : ℝ) : Set RayR :=
  {q | q ∈ resolvedRayPhaseSet ∧ q.2.1 ∈ closedBall (0 : Space) R ∧
    resolvedRayMagnitude L.k q ≤ n₀}

variable (L : GraphJoinPlateauLimitSymbols R)

theorem GraphJoinPlateauLimitSymbols.contDiffAt_magnitude_lowStates {n₀ : ℝ} {q : RayR}
    (hq : q ∈ vanishCloseLowStates L n₀) : ContDiffAt ℝ 2 L.k (resolvedRayUnit q) :=
  contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    (L.metric_pos _ hq.1.1 _ hq.2.1 _ (mem_sphere_zero_iff_norm.mpr hq.1.2.2))

theorem GraphJoinPlateauLimitSymbols.magnitude_lowStates_pos {n₀ : ℝ} {q : RayR}
    (hq : q ∈ vanishCloseLowStates L n₀) : 0 < L.k (resolvedRayUnit q) :=
  graph_hamiltonianK_pos
    (L.metric_pos _ hq.1.1 _ hq.2.1 _ (mem_sphere_zero_iff_norm.mpr hq.1.2.2))

theorem GraphJoinPlateauLimitSymbols.contDiff_momentum_two : ContDiff ℝ 2 L.mom :=
  contDiff_graph_hamiltonianM (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id))

theorem GraphJoinPlateauLimitSymbols.contDiffAt_magnitude_box {lo hi : ℝ} {x : Ray}
    (hx : x ∈ vanishCloseRayBox R lo hi) :
    ContDiffAt ℝ 2 L.k (resolvedRayUnit (logFaceRayToResolved x)) :=
  contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (L.metric_pos_box hx)

theorem GraphJoinPlateauLimitSymbols.magnitude_box_pos {lo hi : ℝ} {x : Ray}
    (hx : x ∈ vanishCloseRayBox R lo hi) :
    0 < L.k (resolvedRayUnit (logFaceRayToResolved x)) :=
  graph_hamiltonianK_pos (L.metric_pos_box hx)

theorem GraphJoinPlateauLimitSymbols.lowLift_mem {Λ n₀ N : ℝ} (hΛ : 0 ≤ Λ) {x : Ray}
    (hx : x ∈ vanishCloseRayBox R 0 N) (hn : Λ * x 10 ≤ n₀) :
    vanishCloseLowLift L.k Λ x ∈ vanishCloseLowStates L n₀ := by
  have h := mem_vanishCloseRayBox.mp hx
  have hp := L.magnitude_box_pos hx
  refine ⟨⟨h.1, div_nonneg (mul_nonneg hΛ (vanishCloseRayBox_magnitude hx).1) hp.le,
    mem_sphere_zero_iff_norm.mp h.2.2.2⟩, h.2.1, ?_⟩
  rw [resolvedRayMagnitude_vanishCloseLowLift hp.ne']
  exact hn

/-- A class (ii) path of a field which agrees with the actual ray field on a box lifts to a
class (ii) path of the resolved field, with the same control and the same magnitudes. -/
theorem is_classTwoPath_vanishCloseLowLift {Λ n₀ N C w b δ c : ℝ} (hΛ : 0 ≤ Λ)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : ∀ x ∈ vanishCloseRayBox R 0 N, ∀ v, A x v = L.field δ c x v)
    {x : ℝ → Ray} {v : ℝ → ℝ}
    (hpath : is_classTwoPath (vanishCloseRayBox R 0 N ∩ {y | Λ * y 10 ≤ n₀}) (fun y ↦ Λ * y 10)
      n₀ C w b A x v) :
    is_classTwoPath (vanishCloseLowStates L n₀) (resolvedRayAmbientMagnitude L.k) n₀ C w b
      (resolvedRayActionField L.k L.mom L.Ω δ c) (fun t ↦ vanishCloseLowLift L.k Λ (x t)) v := by
  obtain ⟨hx, hmag, hv, hac, hC, hd, ρ, hρ, hρ₀, hρz, hρs, hsign⟩ := hpath
  have hbox (t : ℝ) : x t ∈ vanishCloseRayBox R 0 N := (hx (mem_univ t)).1
  have hmem (t : ℝ) : vanishCloseLowLift L.k Λ (x t) ∈ vanishCloseLowStates L n₀ :=
    L.lowLift_mem hΛ (hbox t) (hx (mem_univ t)).2
  have heq (t : ℝ) : resolvedRayAmbientMagnitude L.k (vanishCloseLowLift L.k Λ (x t)) =
      Λ * x t 10 := by
    rw [resolved_rayAmbientMagnitude_eq (hmem t).1,
      resolvedRayMagnitude_vanishCloseLowLift (L.magnitude_box_pos (hbox t)).ne']
  have hlift (t : ℝ) : ContDiffAt ℝ 1 (vanishCloseLowLift L.k Λ) (x t) :=
    contDiffAt_vanishCloseLowLift
      ((L.contDiffAt_magnitude_box (hbox t)).of_le (by norm_num))
      (L.magnitude_box_pos (hbox t)).ne'
  refine ⟨fun t _ ↦ hmem t, fun t ↦ by rw [heq]; exact hmag t, hv, fun a b ↦ ?_, hC, ?_,
    ρ, hρ, hρ₀, hρz, hρs, fun I hI hlow ↦ ?_⟩
  · apply ac_comp_of_contDiffAt (hac a b)
    rintro _ ⟨t, _, rfl⟩
    exact hlift t
  · filter_upwards [hd] with t ht
    have h := ((hlift t).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht
    rw [hA _ (hbox t), fderiv_vanishCloseLowLift (k := L.k) (m := L.mom) L.Ω δ c (v t)
      (graph_hamiltonianK_pos_homogeneous _)
      ((L.contDiffAt_magnitude_box (hbox t)).of_le (by norm_num))
      (L.contDiff_momentum_two.contDiffAt.differentiableAt two_ne_zero)
      (L.magnitude_box_pos (hbox t))] at h
    exact h
  · simp only [heq] at hlow ⊢
    exact hsign I hI hlow

end Paths

section Exclusion

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)

/-- Lemma 8.11 and class (ii) of Corollary 7.2: the closed low window `0 ≤ k ≤ n₀` of the position
measure is null. The low copies `Y` satisfy separate transport equations with controls `± 1 / β'(k)`
below the threshold, the position measure is their reweighted sum there, and above the threshold the
current is dominated by a numerical multiple of the position measure. The two are coupled only by
the global identity `hjoined`. The frozen frequency is `Λ` times the magnitude slot. The geometry is
that of the resolved limiting rays over the closed ball; no continuity of the ray field outside the
box is used. -/
theorem GraphJoinPlateauLimitSymbols.lowWindow_measure_eq_zero
    {ν : Measure Ray} {Y J : Bool → Measure Ray} [IsFiniteMeasure ν]
    [∀ s, IsFiniteMeasure (Y s)] [∀ s, IsFiniteMeasure (J s)]
    {δ c Λ N n₀ w₀ C α D a u : ℝ} {β : ℝ → ℝ} (hΛ : 0 < Λ)
    (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseRayBox R 0 N)
    (hY : ∀ s, ∀ᵐ x ∂Y s, x ∈ vanishCloseRayBox R 0 N)
    (hJ : ∀ s, ∀ᵐ x ∂J s, x ∈ vanishCloseRayBox R 0 N)
    (ha : a < 0) (hu : classTwoThreshold < u) (hβ : ContDiffOn ℝ ∞ β (Ioo a u))
    (hβ₀ : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0)
    (hβ₁ : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (hβ₂ : ∀ r ∈ Icc 0 classTwoThreshold, |deriv β r - 1| ≤ D)
    (hC : (4 : ℝ) / 3 ≤ C)
    (hdom : ∀ B, MeasurableSet B → B ⊆ {x : Ray | classTwoThreshold ≤ Λ * x 10} →
      |(J true).real B - (J false).real B| ≤ C * ν.real B)
    (hmass : lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ Λ * x 10) Y true)
        (deriv β ∘ fun x : Ray ↦ Λ * x 10) +
      lowTransportMeasure (lowSheetDiagonal (fun x : Ray ↦ Λ * x 10) Y false)
        (deriv β ∘ fun x : Ray ↦ Λ * x 10) = ν.restrict {x | Λ * x 10 < classTwoThreshold})
    (hweak : ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | Λ * x 10 < classTwoThreshold} →
      (∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0 +
        lowSheetSign s * deriv β (Λ * x 10) * vanishCloseTransport (L.field δ c) f x 0)
          ∂lowSheetDiagonal (fun x : Ray ↦ Λ * x 10) Y s) = 0)
    (hjoined : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, vanishCloseTransport (L.field δ c) f x 0 ∂ν) +
        ((∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0)
            ∂lowSignJoinCurrent (fun x : Ray ↦ Λ * x 10) Y J true) -
          (∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
            vanishCloseTransport (L.field δ c) f x 0)
              ∂lowSignJoinCurrent (fun x : Ray ↦ Λ * x 10) Y J false)) = 0)
    (hw₀ : 0 < w₀) (hgap : ν {x | |Λ * x 10 - n₀| < w₀} = 0) (hΩ : L.Ω.1 ≠ 0)
    (hδ : δ < 1) (hα : 1 ≤ Real.sqrt (1 + 2 * α)) (hc : 3 / 4 ≤ c)
    {orientation : ResolvedRayOrientation (vanishCloseLowStates L n₀)
      (resolvedRayVelocity L.k L.mom L.Ω δ) C}
    (geometry : ResolvedRayWeightedGeometry orientation (Real.sqrt (1 + 2 * α))) :
    ν {x | Λ * x 10 ≤ n₀} = 0 := by
  let K := vanishCloseRayBox R 0 N
  let k : Ray → ℝ := fun x ↦ Λ * x 10
  have hK : IsCompact K := isCompact_vanishCloseRayBox R 0 N
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ L.field δ c x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
      (L.metric_pos_box hx)).continuousWithinAt
  obtain ⟨A', hA', hAK, -⟩ := exists_continuous_affine_control_extension hK.isClosed
    (hcont 0) (hcont 1) (fun x _ ↦ logFaceRayField_action_zero L.k L.mom L.Ω δ c x)
  have hA'v (v : ℝ) : Continuous fun x ↦ A' x v := hA'.comp (continuous_id.prodMk continuous_const)
  let H : Ray → Ray := fun x ↦ (A' x 0).1
  let T : Ray → Ray := fun x ↦ (A' x 0).1 - (A' x 1).1
  let e : Ray → ℝ := fun x ↦ (A' x 1).2 - 2 * c
  have hH : Continuous H := (hA'v 0).fst
  have hT : Continuous T := (hA'v 0).fst.sub (hA'v 1).fst
  have he : Continuous e := (hA'v 1).snd.sub continuous_const
  have haff (x : Ray) (v : ℝ) :
      L.field δ c x v = (1 - v) • L.field δ c x 0 + v • L.field δ c x 1 := by
    have h := (L.field δ c x).apply_lineMap (0 : ℝ) 1 v
    simpa only [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_module, mul_zero, zero_add,
      mul_one] using h
  have hz (x : Ray) : (L.field δ c x 0).2 = 0 :=
    logFaceRayField_action_zero L.k L.mom L.Ω δ c x
  have hfield (x : Ray) (hx : x ∈ K) (v : ℝ) : lowSignJoinField H T e c x v = L.field δ c x v := by
    rw [lowSignJoinField_apply, haff]
    simp only [H, T, e, hAK x hx]
    refine Prod.ext ?_ ?_
    · change (L.field δ c x 0).1 - v • ((L.field δ c x 0).1 - (L.field δ c x 1).1) =
        (1 - v) • (L.field δ c x 0).1 + v • (L.field δ c x 1).1
      module
    · change (2 * c + ((L.field δ c x 1).2 - 2 * c)) * v =
        (1 - v) * (L.field δ c x 0).2 + v * (L.field δ c x 1).2
      rw [hz]
      ring
  have hvel (x : Ray) (hx : x ∈ K) (v : ℝ) : H x - v • T x = (L.field δ c x v).1 := by
    rw [← hfield x hx v, lowSignJoinField_apply]
  have herr (x : Ray) (hx : x ∈ K) :
      e x = resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x) := by
    change (A' x 1).2 - 2 * c = _
    rw [hAK x hx, logFaceRayField_action]
    ring
  -- the two parts of the transport form in terms of the extended coefficients
  have hzero (f : Ray → ℝ) (x : Ray) (hx : x ∈ K) :
      vanishCloseTransport (L.field δ c) f x 0 = fderiv ℝ f x (H x) := by
    simp only [vanishCloseTransport, hz, zero_mul, add_zero, H, hAK x hx]
  have hinc (f : Ray → ℝ) (x : Ray) (hx : x ∈ K) :
      vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0 =
        -(fderiv ℝ f x (T x) - (2 * c + e x) * f x) := by
    simp only [vanishCloseTransport, hz, zero_mul, add_zero, T, e, hAK x hx, map_sub]
    ring
  have hYL (s : Bool) : ∀ᵐ x ∂lowSheetDiagonal k Y s, x ∈ K := ae_restrict_of_ae (hY s)
  have hcur (s : Bool) : ∀ᵐ x ∂lowSignJoinCurrent k Y J s, x ∈ K :=
    ae_add_measure_iff.mpr ⟨hYL s, ae_restrict_of_ae (hJ s)⟩
  have hkc : ContDiff ℝ ∞ k := contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10)
  have hkd (x y : Ray) : fderiv ℝ k x y = Λ * y 10 := by
    have h : HasFDerivAt k
        (Λ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 10) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) (10 : Fin 11) x).const_mul Λ
    rw [h.fderiv]
    rfl
  have hres := measure_restrict_firstBand_eq_zero_of_lowSignJoin
    (μ := ν) (Y := Y) (ν := J) (K := K) (k := k) (e := e) (H := H) (T := T) (β := β)
    (α := α) (c := c) (C := C) (D := D) (a := a) (u := u) (n₀ := n₀) (w₀ := w₀)
    (Ω := L.Ω.1) (δ := δ) (phase := fun x ↦ (x 1, x 0)) (velocity := fun x ↦ (x 1, x 0))
    hK hν hY hJ hkc
    (fun x hx ↦ mul_nonneg hΛ.le (vanishCloseRayBox_magnitude hx).1) hH hT he ha hu hβ hβ₀ hβ₁
    hβ₂ hC (fun _ B hB hsub ↦ hdom B hB fun x hx ↦ (hsub hx).1) hmass
    (fun s f hf hfc hfs ↦ by
      have h := hweak s f hf hfc hfs
      have h' : (∫ x, (fderiv ℝ f x (T x - (lowSheetSign s * deriv β (k x)) • H x) +
          (-e x - 2 * c) * f x) ∂lowSheetDiagonal k Y s) =
          -∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
            vanishCloseTransport (L.field δ c) f x 0 + lowSheetSign s * deriv β (Λ * x 10) *
              vanishCloseTransport (L.field δ c) f x 0) ∂lowSheetDiagonal k Y s := by
        rw [← integral_neg]
        refine integral_congr_ae ((hYL s).mono fun x hx ↦ ?_)
        beta_reduce
        rw [hinc f x hx, hzero f x hx]
        simp only [map_sub, map_smul, smul_eq_mul, k]
        ring
      rw [h', h, neg_zero])
    (fun f hf hfc ↦ by
      have h := hjoined f hf hfc
      have h₀ : ∫ x, vanishCloseTransport (L.field δ c) f x 0 ∂ν = ∫ x, fderiv ℝ f x (H x) ∂ν :=
        integral_congr_ae (hν.mono fun x hx ↦ hzero f x hx)
      have h₁ (s : Bool) : ∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
          vanishCloseTransport (L.field δ c) f x 0) ∂lowSignJoinCurrent k Y J s =
          -∫ x, (fderiv ℝ f x (T x) - (2 * c + e x) * f x) ∂lowSignJoinCurrent k Y J s := by
        rw [← integral_neg]
        exact integral_congr_ae ((hcur s).mono fun x hx ↦ hinc f x hx)
      rw [h₀, h₁ true, h₁ false] at h
      dsimp only
      linarith only [h])
    hw₀ hgap
    (fun x hx v _ ↦ by
      rw [hvel x hx.1, hkd, logFaceRayField_magnitude, herr x hx.1]
      ring)
    hΩ (by fun_prop) (by fun_prop)
    (fun x hx ↦ (mem_vanishCloseRayBox.mp hx.1).1.1)
    (fun x hx v _ ↦ by
      rw [hvel x hx.1, logFaceRayField_apply]
      exact resolved_ray_timeCircle_velocity L.k L.mom L.Ω δ v (logFaceRayToResolved x))
    (fun x v hpath ↦ by
      have hbox (t : ℝ) : x t ∈ K := (hpath.1 (mem_univ t)).1
      have hq := is_classTwoPath_vanishCloseLowLift L (δ := δ) (c := c) hΛ.le
        (fun y hy v ↦ hfield y hy v) hpath
      have hg := geometry.classTwo_growth hq (fun q hq ↦ hq.1)
        (fun q hq ↦ L.contDiffAt_magnitude_lowStates hq)
        (fun q _ ↦ L.contDiff_momentum_two.contDiffAt) (graph_hamiltonianK_pos_homogeneous _)
        (fun q hq ↦ L.magnitude_lowStates_pos hq) hδ hα hc
      have hee (t : ℝ) : e (x t) =
          resolvedRayError L.k L.mom L.Ω (vanishCloseLowLift L.k Λ (x t)) := herr _ (hbox t)
      simp only [hee]
      exact hg)
  exact Measure.restrict_eq_zero.mp hres.1

end Exclusion

end NLW
