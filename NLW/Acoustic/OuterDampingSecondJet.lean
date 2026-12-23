module

public import NLW.Acoustic.GraphTrialOuterSections
public import NLW.Acoustic.FinitePhysicalCommutation
import NLW.Acoustic.FinitePhysicalProjection
import all NLW.Acoustic.GraphTrialOuterSections
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalCommutation
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The second jet of a graph read from the finite system

Section 6.2, before (6.3): replacing the derivatives at fixed height by derivatives on the graphs `κ
= h (t, Θ, ω)`. The covariant second derivative of a graph in the frame of a cap is the second jet
of the scaled equation, and for the pullback of a difference of two graphs to the moving section it
is the connection-corrected second derivative which enters the finite system. The graph has two
derivatives; nothing is assumed about an equation.

The results summarized here hold under the hypotheses of
`acousticCapComparisonSecond_eq_scaledAcousticGraphJet` and `fderiv_sectionVelocity_pullback`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space
local notation "Vec" => Fin 6 → ℝ

/-- The orbit chart through the angles `θ` in the order of the lifted section. -/
@[expose] def dampingOrbit (ε : ℝ) (Ω θ : Angles) (s : Chart) : P :=
  (s.2.1, s.1 • (ε⁻¹ • Ω) + θ, s.2.2)

private def dampingOrbitLinear (ε : ℝ) (Ω : Angles) : Chart →L[ℝ] P :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).prod
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))

private theorem hasFDerivAt_dampingOrbit (ε : ℝ) (Ω θ : Angles) (s : Chart) :
    HasFDerivAt (dampingOrbit ε Ω θ) (dampingOrbitLinear ε Ω) s :=
  hasFDerivAt_snd.fst.prodMk
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).hasFDerivAt.add_const θ
      |>.prodMk hasFDerivAt_snd.snd)

theorem contDiff_dampingOrbit (ε : ℝ) (Ω θ : Angles) {n : ℕ∞ω} :
    ContDiff ℝ n (dampingOrbit ε Ω θ) :=
  contDiff_snd.fst.prodMk (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk
    contDiff_snd.snd)

/-- The ten entries of a tensor are those of a jet if they agree one by one. -/
private theorem dampingEntries_eq {A : Matrix (Fin 4) (Fin 4) ℝ} {j : ScaledAcousticJet}
    (h : (2 * A 0 0 = (acousticOuterSecond j) 0 ∧ 2 * A 1 0 = (acousticOuterSecond j) 1 ∧
      A 1 1 = (acousticOuterSecond j) 2 ∧ A 0 2 = (acousticOuterSecond j) 3 ∧
      A 0 3 = (acousticOuterSecond j) 4) ∧ A 1 2 = (acousticOuterSecond j) 5 ∧
      A 1 3 = (acousticOuterSecond j) 6 ∧ A 2 2 = (acousticOuterSecond j) 7 ∧
      A 2 3 = (acousticOuterSecond j) 8 ∧ A 3 3 = (acousticOuterSecond j) 9) :
    acousticComparisonSecondEntries A = acousticOuterSecond j := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  funext k
  fin_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- The scaled second jet in the frame of a cap is the covariant second
derivative of the graph in the physical directions. -/
theorem acousticCapComparisonSecond_eq_scaledAcousticGraphJet {ε J R κ : ℝ} (hR : R = ε * J)
    (Ω θ : Angles) (y pole : UnitSphere) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) (U : P → ℝ)
    (hU : ContDiffAt ℝ 2 U (κ, θ, (y : Space))) :
    acousticCapComparisonSecond pole y (acousticPhysicalProfileHessian ε J Ω U (κ, θ, y)) =
      acousticOuterSecond (scaledAcousticGraphJet R (fun q ↦ U (dampingOrbit ε Ω θ q)) 0 κ y
        (acousticCapBasis pole y hcap)) := by
  let q : Chart := (0, κ, y)
  let T := dampingOrbitLinear ε Ω
  have hq : dampingOrbit ε Ω θ q = (κ, θ, (y : Space)) := by simp [dampingOrbit, q]
  have hUq : ContDiffAt ℝ 2 U (dampingOrbit ε Ω θ q) := by rw [hq]; exact hU
  have hd : ∀ᶠ s in 𝓝 q, fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) s =
      (fderiv ℝ U (dampingOrbit ε Ω θ s)).comp T := by
    have hev : ∀ᶠ x in 𝓝 (dampingOrbit ε Ω θ q), ContDiffAt ℝ 2 U x := hUq.eventually (by simp)
    filter_upwards [(hasFDerivAt_dampingOrbit ε Ω θ q).continuousAt.eventually hev] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp s
      (hasFDerivAt_dampingOrbit ε Ω θ s)).fderiv
  have hd1 : fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) q =
      (fderiv ℝ U (κ, θ, (y : Space))).comp T := by rw [hd.self_of_nhds, hq]
  have hd2 (u v : Chart) : fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q u v =
      fderiv ℝ (fderiv ℝ U) (κ, θ, (y : Space)) (T u) (T v) := by
    have hdd : DifferentiableAt ℝ (fderiv ℝ U) (dampingOrbit ε Ω θ q) :=
      (hUq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h₁ := (hdd.hasFDerivAt.comp q (hasFDerivAt_dampingOrbit ε Ω θ q)).clm_comp
      (hasFDerivAt_const T q)
    rw [Filter.EventuallyEq.fderiv_eq hd]
    have h₂ := h₁.fderiv
    simp only [Function.comp_def] at h₂
    rw [h₂, hq]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    rfl
  have h₁ (i : Fin 2) :
      acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y i.succ.succ) =
        R⁻¹ • T (0, 0, acousticCapBasis pole y hcap i.succ) := by
    rw [acousticCapPhysicalDirections_angular, acousticCapBasis_apply pole y hcap i.succ, hR]
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T,
      dampingOrbitLinear]
  have hr : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 0) =
      T (0, 1, 0) := by
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T,
      dampingOrbitLinear]
  have ht : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 1) =
      T (1, 0, 0) := by
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T,
      dampingOrbitLinear]
  have hn : T (0, 0, (y : Space)) = (0, (0, 0), (y : Space)) := by
    simp [T, dampingOrbitLinear]
    rfl
  have hin (i j : Fin 2) :
      ⟪(acousticCapPhysicalDirections pole y i.succ.succ).2,
        (acousticCapPhysicalDirections pole y j.succ.succ).2⟫_ℝ =
        ⟪acousticCapBasis pole y hcap i.succ, acousticCapBasis pole y hcap j.succ⟫_ℝ := by
    rw [acousticCapPhysicalDirections_angular, acousticCapPhysicalDirections_angular,
      acousticCapBasis_apply pole y hcap i.succ, acousticCapBasis_apply pole y hcap j.succ]
    rfl
  -- The entries of the covariant tensor.
  have hA (i j : Fin 4) : acousticPhysicalProfileHessian ε J Ω U (κ, θ, (y : Space))
      (acousticCapPhysicalDirections pole y i) (acousticCapPhysicalDirections pole y j) =
      fderiv ℝ (fderiv ℝ U) (κ, θ, (y : Space))
        (acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y i))
        (acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y j)) -
      (ε * J)⁻¹ ^ 2 * fderiv ℝ U (κ, θ, (y : Space)) (0, (0, 0), (y : Space)) *
        ⟪(acousticCapPhysicalDirections pole y i).2,
          (acousticCapPhysicalDirections pole y j).2⟫_ℝ := by
    simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    rfl
  have d2 : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 2) =
      R⁻¹ • T (0, 0, acousticCapBasis pole y hcap 1) := h₁ 0
  have d3 : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 3) =
      R⁻¹ • T (0, 0, acousticCapBasis pole y hcap 2) := h₁ 1
  have i22 : ⟪(acousticCapPhysicalDirections pole (y : Space) 2).2,
      (acousticCapPhysicalDirections pole (y : Space) 2).2⟫_ℝ =
      ⟪acousticCapBasis pole y hcap 1, acousticCapBasis pole y hcap 1⟫_ℝ := hin 0 0
  have i23 : ⟪(acousticCapPhysicalDirections pole (y : Space) 2).2,
      (acousticCapPhysicalDirections pole (y : Space) 3).2⟫_ℝ =
      ⟪acousticCapBasis pole y hcap 1, acousticCapBasis pole y hcap 2⟫_ℝ := hin 0 1
  have i33 : ⟪(acousticCapPhysicalDirections pole (y : Space) 3).2,
      (acousticCapPhysicalDirections pole (y : Space) 3).2⟫_ℝ =
      ⟪acousticCapBasis pole y hcap 2, acousticCapBasis pole y hcap 2⟫_ℝ := hin 1 1
  have hz0 : (acousticCapPhysicalDirections pole (y : Space) 0).2 = 0 := rfl
  have hz1 : (acousticCapPhysicalDirections pole (y : Space) 1).2 = 0 := rfl
  refine dampingEntries_eq ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 * acousticPhysicalProfileHessian ε J Ω U _ _ _ =
      2 * fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (0, 1, 0) (0, 1, 0)
    rw [hd2, hA, hr, hz0, inner_zero_left, mul_zero, sub_zero]
  · change 2 * acousticPhysicalProfileHessian ε J Ω U _ _ _ =
      2 * fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (1, 0, 0) (0, 1, 0)
    rw [hd2, hA, hr, ht, hz0, inner_zero_right, mul_zero, sub_zero]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ =
      fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (1, 0, 0) (1, 0, 0)
    rw [hd2, hA, ht, hz1, inner_zero_right, mul_zero, sub_zero]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ *
      fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (0, 1, 0)
        (0, 0, acousticCapBasis pole y hcap 1)
    rw [hd2, hA, hr, d2, hz0, inner_zero_left, mul_zero, sub_zero, map_smul, smul_eq_mul]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ *
      fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (0, 1, 0)
        (0, 0, acousticCapBasis pole y hcap 2)
    rw [hd2, hA, hr, d3, hz0, inner_zero_left, mul_zero, sub_zero, map_smul, smul_eq_mul]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ *
      fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (1, 0, 0)
        (0, 0, acousticCapBasis pole y hcap 1)
    rw [hd2, hA, ht, d2, hz1, inner_zero_left, mul_zero, sub_zero, map_smul, smul_eq_mul]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ *
      fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q (1, 0, 0)
        (0, 0, acousticCapBasis pole y hcap 2)
    rw [hd2, hA, ht, d3, hz1, inner_zero_left, mul_zero, sub_zero, map_smul, smul_eq_mul]
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ ^ 2 *
      (fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q
        (0, 0, acousticCapBasis pole y hcap 1) (0, 0, acousticCapBasis pole y hcap 1) -
        ⟪acousticCapBasis pole y hcap 1, acousticCapBasis pole y hcap 1⟫_ℝ *
          fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) q (0, 0, (y : Space)))
    rw [hd2, hd1, hA, d2, i22, ← hR, ContinuousLinearMap.comp_apply, hn, map_smul, smul_eq_mul,
      map_smul, smul_apply, smul_eq_mul]
    ring
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ ^ 2 *
      (fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q
        (0, 0, acousticCapBasis pole y hcap 1) (0, 0, acousticCapBasis pole y hcap 2) -
        ⟪acousticCapBasis pole y hcap 1, acousticCapBasis pole y hcap 2⟫_ℝ *
          fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) q (0, 0, (y : Space)))
    rw [hd2, hd1, hA, d2, d3, i23, ← hR, ContinuousLinearMap.comp_apply, hn, map_smul, smul_eq_mul,
      map_smul, smul_apply, smul_eq_mul]
    ring
  · change acousticPhysicalProfileHessian ε J Ω U _ _ _ = R⁻¹ ^ 2 *
      (fderiv ℝ (fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q))) q
        (0, 0, acousticCapBasis pole y hcap 2) (0, 0, acousticCapBasis pole y hcap 2) -
        ⟪acousticCapBasis pole y hcap 2, acousticCapBasis pole y hcap 2⟫_ℝ *
          fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) q (0, 0, (y : Space)))
    rw [hd2, hd1, hA, d3, i33, ← hR, ContinuousLinearMap.comp_apply, hn, map_smul, smul_eq_mul,
      map_smul, smul_apply, smul_eq_mul]
    ring

/-- Along the section velocity of a tangent direction the second derivative of
a pullback to the moving section is the covariant second derivative of the
field at fixed height. The angular part of the velocity is tangent only on the
unit sphere, and its derivative gives the normal term of the covariant
derivative. -/
theorem fderiv_sectionVelocity_pullback {ε J : ℝ} (hε : ε ≠ 0) (Ω : Angles) {height Q : P → ℝ}
    (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {x : P}
    (hx : ‖x.2.2‖ = 1) (hQ : ContDiffAt ℝ 2 Q (height x, x.2))
    {d e : AcousticPhysicalDirection} (hd : ⟪x.2.2, d.2⟫_ℝ = 0) (he : ⟪x.2.2, e.2⟫_ℝ = 0) :
    let V := acousticMovingFrameVelocity (acousticPhysicalHeightFrameZ J Ω)
      (acousticPhysicalHeightFrameW .outgoing ε J Ω height)
    fderiv ℝ (fun w ↦ fderiv ℝ (fun s : P ↦ Q (height s, s.2)) w (V e w)) x (V d x) =
      acousticPhysicalProfileHessian ε J Ω Q (height x, x.2) d e := by
  intro V
  let Ψ : P → P := fun s ↦ (height s, s.2)
  let D := acousticPhysicalProfileDirections ε J Ω
  have hΨ : ContDiff ℝ ∞ Ψ := hh.prodMk contDiff_snd
  have hV (a : AcousticPhysicalDirection) (w : P) : V a w =
      acousticPhysicalSectionVelocity .outgoing ε J Ω (acousticPhysicalHeightSpeed .outgoing ε
        height w) (acousticPhysicalSectionGradient J Ω height w) w.2.2 a :=
    (acousticPhysicalSectionVelocity_eq_movingFrameVelocity .outgoing ε J Ω height a w).symm
  -- The image of the section velocity at every nearby point.
  let Λ (a : AcousticPhysicalDirection) (w : P) : P :=
    (a.1.1, (ε⁻¹ * a.1.2) • Ω, (ε⁻¹ * J⁻¹) • (‖w.2.2‖ ^ 2 • a.2 - ⟪w.2.2, a.2⟫_ℝ • w.2.2))
  have hΛ (a : AcousticPhysicalDirection) (w : P) : fderiv ℝ Ψ w (V a w) = Λ a w := by
    rw [(((hh.differentiable (by simp) w).hasFDerivAt).prodMk hasFDerivAt_snd).fderiv, hV]
    apply Prod.ext
    · exact acousticPhysicalSectionVelocity_height .outgoing hε J Ω height (hnz w) a
    · change (acousticPhysicalSectionVelocity .outgoing ε J Ω _ _ _ a).2 = _
      rw [acousticPhysicalSectionVelocity_snd]
  have hΛx {a : AcousticPhysicalDirection} (ha : ⟪x.2.2, a.2⟫_ℝ = 0) : Λ a x = D a := by
    simp only [Λ, D, acousticPhysicalProfileDirections, hx, ha, one_pow, one_smul, zero_smul,
      sub_zero, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_smul, mul_inv]
    rw [mul_comm ε⁻¹ a.1.2]
    rfl
  have hev : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ 2 Q (Ψ w) :=
    hΨ.continuous.continuousAt.eventually (hQ.eventually (by simp))
  have hfirst : (fun w ↦ fderiv ℝ (fun s : P ↦ Q (height s, s.2)) w (V e w)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ Q (Ψ w) (Λ e w) := by
    filter_upwards [hev] with w hw
    have h := ((hw.differentiableAt (by simp)).hasFDerivAt.comp w
      (hΨ.differentiable (by simp) w).hasFDerivAt).fderiv
    change fderiv ℝ (Q ∘ Ψ) w (V e w) = _
    rw [h, ContinuousLinearMap.comp_apply, hΛ]
  rw [hfirst.fderiv_eq]
  have hdQ : DifferentiableAt ℝ (fderiv ℝ Q) (Ψ x) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  -- The derivative of the angular factor.
  have hy : HasFDerivAt (fun w : P ↦ w.2.2)
      ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))
      x := hasFDerivAt_snd.snd
  have h₁ := hy.norm_sq
  have h₂ := hy.inner ℝ (hasFDerivAt_const e.2 x)
  have h₃ := ((h₁.smul_const e.2).sub (h₂.smul hy)).const_smul (ε⁻¹ * J⁻¹)
  have h₄ : HasFDerivAt (Λ e) _ x :=
    (hasFDerivAt_const (e.1.1) x).prodMk ((hasFDerivAt_const ((ε⁻¹ * e.1.2) • Ω) x).prodMk h₃)
  have hΛd : HasFDerivAt (Λ e) (fderiv ℝ (Λ e) x) x := h₄.differentiableAt.hasFDerivAt
  have hVy : (V d x).2.2 = (ε⁻¹ * J⁻¹) • d.2 := by
    rw [hV, acousticPhysicalSectionVelocity_snd, hx, hd]
    simp
  have hΛval : fderiv ℝ (Λ e) x (V d x) =
      (0, (0, 0), -((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ) • x.2.2) := by
    rw [h₄.fderiv]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_snd', he, fderivInnerCLM_apply, zero_apply, inner_zero_right,
      zero_add, hVy, inner_smul_left, inner_smul_right, hd, conj_trivial, zero_smul]
    module
  have hprod := ((hdQ.hasFDerivAt.comp x (hΨ.differentiable (by simp) x).hasFDerivAt).clm_apply
    hΛd).fderiv
  change fderiv ℝ (fun w ↦ (fderiv ℝ Q ∘ Ψ) w (Λ e w)) x (V d x) = _
  rw [hprod]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, hΛval, hΛ, hΛx hd, hΛx he]
  simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  have hn : ((0 : ℝ), ((0, 0) : Angles), -((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ) • x.2.2) =
      (-((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ)) • ((0, (0, 0), x.2.2) : P) := by
    ext <;> simp
  rw [hn, map_smul, smul_eq_mul, add_comm, mul_inv]
  change _ = fderiv ℝ (fderiv ℝ Q) (Ψ x) (D d) (D e) -
    (ε⁻¹ * J⁻¹) ^ 2 * fderiv ℝ Q (Ψ x) (0, (0, 0), x.2.2) * ⟪d.2, e.2⟫_ℝ
  ring

end NLW
