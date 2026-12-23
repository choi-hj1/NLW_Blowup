module

public import NLW.Acoustic.VanishCloseOrderedLow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low window for paths confined by the tangency lemma

Proposition 7.1, class (ii), and Lemma 7.5. The slope of the radial cosine has a sign at single
states only for `κ ≥ 2`. In the packet region `κ ≤ 2` the paper excludes tangency for complete
paths, not for states. So the pointwise geometry of `ResolvedGrowth` is available on the states
which complete class (ii) paths visit, and not on every state over the closed ball.

* `vanishCloseLowConfined`: complete class (ii) paths over the closed ball, with control within `b`
  of one of `± w` below the threshold, stay in a set `S`. This is the conclusion of the lemma.
* `GraphJoinPlateauLimitSymbols.classTwo_growth_of_confined`: action growth for all these paths from
  the pointwise geometry on `S`.
* `GraphJoinPlateauLimitSymbols.lowWindow_measure_eq_zero_of_growth`: the closed low window is null
  if complete class (ii) paths have growing action. The control bound `4 D` is that of the phase
  derivative, so it is of order `α` for the phase of Lemma A.7.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)

/-- Proposition 7.1, class (ii): every complete path over the closed ball with magnitudes in `[0,
n₀]`, control at most `C`, and control within `b` of a fixed one of `± w` on each interval of
magnitudes below the threshold, stays in `S`. -/
@[expose] def vanishCloseLowConfined (n₀ δ c C w b : ℝ) (S : Set RayR) : Prop :=
  ∀ (x : ℝ → RayR) (v : ℝ → ℝ),
    is_classTwoPath (vanishCloseLowStates L n₀) (resolvedRayAmbientMagnitude L.k) n₀ C w b
      (resolvedRayActionField L.k L.mom L.Ω δ c) x v → ∀ t, x t ∈ S

variable {L}

/-- (7.4) for class (ii): pointwise geometry on a set of states which contains all complete class
(ii) paths gives the growth of the action along each of them. -/
theorem GraphJoinPlateauLimitSymbols.classTwo_growth_of_confined
    {n₀ δ c C w b : ℝ} {S : Set RayR} (hS : S ⊆ vanishCloseLowStates L n₀)
    (hconf : vanishCloseLowConfined L n₀ δ c C w b S)
    {orientation : ResolvedRayOrientation S (resolvedRayVelocity L.k L.mom L.Ω δ) C}
    (geometry : ResolvedRayWeightedGeometry orientation w)
    (hδ : δ < 1) (hw : 1 ≤ w) (hc : 3 / 4 ≤ c) {x : ℝ → RayR} {v : ℝ → ℝ}
    (hpath : is_classTwoPath (vanishCloseLowStates L n₀) (resolvedRayAmbientMagnitude L.k) n₀ C w b
      (resolvedRayActionField L.k L.mom L.Ω δ c) x v) :
    0 < limsup (fun T ↦ (∫ t in 0..T, (2 * c + resolvedRayError L.k L.mom L.Ω (x t)) * v t) / T)
      atTop ∨
    0 < limsup (fun T ↦ (∫ t in 0..(-T), (2 * c + resolvedRayError L.k L.mom L.Ω (x t)) * v t) / T)
      atTop :=
  geometry.classTwo_growth (S := S) ⟨fun t _ ↦ hconf x v hpath t, hpath.2⟩ (fun _ hq ↦ (hS hq).1)
    (fun _ hq ↦ L.contDiffAt_magnitude_lowStates (hS hq))
    (fun _ _ ↦ L.contDiff_momentum_two.contDiffAt) (graph_hamiltonianK_pos_homogeneous _)
    (fun _ hq ↦ L.magnitude_lowStates_pos (hS hq)) hδ hw hc

variable (L)

/-- Class (ii) of Corollary 7.2: the closed low window `0 ≤ k ≤ n₀` of the position measure is null
if the action grows along every complete class (ii) path over the closed ball. The control of these
paths is within `4 D` of `± √(1 + 2 α)` below the threshold, where `D` bounds `|β' - 1|`. No
continuity of the ray field outside the box is used. -/
theorem GraphJoinPlateauLimitSymbols.lowWindow_measure_eq_zero_of_growth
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
    (hgrowth : ∀ (x : ℝ → RayR) (v : ℝ → ℝ),
      is_classTwoPath (vanishCloseLowStates L n₀) (resolvedRayAmbientMagnitude L.k) n₀ C
        (Real.sqrt (1 + 2 * α)) (4 * D) (resolvedRayActionField L.k L.mom L.Ω δ c) x v →
      0 < limsup (fun T ↦ (∫ t in 0..T, (2 * c + resolvedRayError L.k L.mom L.Ω (x t)) * v t) / T)
        atTop ∨
      0 < limsup (fun T ↦
        (∫ t in 0..(-T), (2 * c + resolvedRayError L.k L.mom L.Ω (x t)) * v t) / T) atTop) :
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
      have hg := hgrowth _ _ (is_classTwoPath_vanishCloseLowLift L (δ := δ) (c := c) hΛ.le
        (fun y hy v ↦ hfield y hy v) hpath)
      have hee (t : ℝ) : e (x t) =
          resolvedRayError L.k L.mom L.Ω (vanishCloseLowLift L.k Λ (x t)) := herr _ (hbox t)
      simp only [hee]
      exact hg)
  exact Measure.restrict_eq_zero.mp hres.1

end NLW
