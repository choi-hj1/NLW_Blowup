module

public import NLW.Acoustic.VanishCloseLowCopyMass
public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Scalar.ResolvedRay

import NLW.Acoustic.VanishCloseActualField
import NLW.Scalar.CurrentDomination
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.TietzeExtension

/-! # The slow readouts of the evolution and their smooth approximation

(7.1) and step 3 of the proof of Lemma 8.11. For a test `f` of the low window the evolution of
`|Y_±|²` has a diagonal part, which does not depend on the fast angle, and a part with the error `e`
of the ray field. Both are continuous on the closed box where the limiting metric is elliptic and
they vanish outside the support of `f`. They are uniform limits on the box of smooth functions with
support in the low window.

* `lowRayDiagonal`, `lowRayRate`: the two readouts.
* `exists_lowRay_approx`: the approximation.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

variable {R : ℝ}

/-- The error `e` of the ray field at a ray state. -/
@[expose] def lowRayError (L : GraphJoinPlateauLimitSymbols R) (x : Ray) : ℝ :=
  resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x)

/-- The diagonal part of the evolution of `|Y_±|²`: the transport of the test at the control `om` of
the signed ray, with the factor of the current. -/
@[expose] def lowRayDiagonal (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) (om : ℝ → ℝ) (f : Ray → ℝ)
    (x : Ray) : ℝ :=
  fderiv ℝ f x ((L.field δ c x 0).1 - (L.field δ c x 1).1 -
    om (2 * Real.pi * x 10) • (L.field δ c x 0).1) - f x * (2 * c + lowRayError L x)

/-- The rate `-e` of the frequency along the slow flow, times the test. -/
@[expose] def lowRayRate (L : GraphJoinPlateauLimitSymbols R) (f : Ray → ℝ) (x : Ray) : ℝ :=
  -(lowRayError L x) * f x

variable {f : Ray → ℝ}

theorem lowRayDiagonal_eq_zero (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) (om : ℝ → ℝ) {x : Ray}
    (hx : x ∉ tsupport f) : lowRayDiagonal L δ c om f x = 0 := by
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h₂ : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  rw [lowRayDiagonal, h₁, h₂, zero_mul, sub_zero]
  rfl

theorem lowRayRate_eq_zero (L : GraphJoinPlateauLimitSymbols R) {x : Ray} (hx : x ∉ tsupport f) :
    lowRayRate L f x = 0 := by
  rw [lowRayRate, image_eq_zero_of_notMem_tsupport hx, mul_zero]

section Continuity

variable {L : GraphJoinPlateauLimitSymbols R} {r N : ℝ}

private theorem field_continuous
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) (δ c v : ℝ) :
    ContinuousOn (fun x ↦ L.field δ c x v) (vanishCloseRayBox r 0 N) := fun x hx ↦ by
  obtain ⟨h₁, h₂, -, h₃⟩ := mem_vanishCloseRayBox.1 hx
  exact (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
    (hpos _ h₁ _ h₂ _ h₃)).continuousWithinAt

theorem continuousOn_lowRayError
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) :
    ContinuousOn (lowRayError L) (vanishCloseRayBox r 0 N) := by
  refine (field_continuous (N := N) hpos 0 0 1).snd.congr fun x _ ↦ ?_
  have h₁ : (L.field 0 0 x 1).2 = (2 * 0 + lowRayError L x) * 1 :=
    logFaceRayField_action L.k L.mom L.Ω 0 0 x 1
  change _ = (L.field 0 0 x 1).2
  rw [h₁]
  ring

/-- The readouts are continuous on the closed box where the limiting metric is elliptic. -/
theorem continuousOn_lowRay (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) (δ c : ℝ) {om : ℝ → ℝ} (hom : Continuous om) :
    ContinuousOn (lowRayDiagonal L δ c om f) (vanishCloseRayBox r 0 N) ∧
      ContinuousOn (lowRayRate L f) (vanishCloseRayBox r 0 N) := by
  have he := continuousOn_lowRayError (N := N) hpos
  have h₀ := (field_continuous (N := N) hpos δ c 0).fst
  have h₁ := (field_continuous (N := N) hpos δ c 1).fst
  have hom' : ContinuousOn (fun x : Ray ↦ om (2 * Real.pi * x 10)) (vanishCloseRayBox r 0 N) :=
    (hom.comp (continuous_const.mul (continuous_apply (10 : Fin 11)))).continuousOn
  refine ⟨?_, he.neg.mul hf.continuous.continuousOn⟩
  exact ((hf.continuous_fderiv (by simp)).continuousOn.clm_apply ((h₀.sub h₁).sub (hom'.smul h₀))).sub
    (hf.continuous.continuousOn.mul (continuousOn_const.add he))

end Continuity

/-- A function which is continuous on a compact set and vanishes outside the support of the test is
there a uniform limit of smooth functions with support in the low window. -/
theorem exists_lowRay_approx (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {B : Set Ray} (hB : IsCompact B)
    {G : Ray → ℝ} (hG : ContinuousOn G B) (hG₀ : ∀ x ∉ tsupport f, G x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Ray → ℝ, ContDiff ℝ ∞ Q ∧
      tsupport Q ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} ∧ ∀ x ∈ B, |Q x - G x| ≤ ε := by
  have hVo : IsOpen {x : Ray | 2 * Real.pi * x 10 < classTwoThreshold} :=
    isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const
  obtain ⟨χ, hχs, -, hχV, hχ₀, hχ₁⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset hfc.isCompact hVo hfs
  obtain ⟨G', hG'⟩ := ContinuousMap.exists_restrict_eq hB.isClosed
    (⟨B.domRestrict G, hG.domRestrict⟩ : C(B, ℝ))
  have hGG {x : Ray} (hx : x ∈ B) : G' x = G x := DFunLike.congr_fun hG' ⟨x, hx⟩
  obtain ⟨q, hq, hqε, -⟩ := G'.continuous.exists_contDiff_approx ⊤ (ε := fun _ ↦ ε) continuous_const
    fun _ ↦ hε
  refine ⟨fun x ↦ χ x * q x, hχs.mul hq, (tsupport_mul_subset_left).trans hχV, fun x hx ↦ ?_⟩
  have h₁ : |q x - G x| < ε := by
    rw [← hGG hx, ← Real.dist_eq]
    exact hqε x
  by_cases hxf : x ∈ tsupport f
  · beta_reduce
    rw [hχ₁ hxf, Pi.one_apply, one_mul]
    exact h₁.le
  · have h₂ := hχ₀ x
    rw [hG₀ x hxf, sub_zero] at h₁
    beta_reduce
    rw [hG₀ x hxf, sub_zero, abs_mul, abs_of_nonneg h₂.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂.2).trans h₁.le

end NLW
