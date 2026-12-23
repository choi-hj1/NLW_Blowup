module

public import NLW.Acoustic.OuterExactPullback
import NLW.Acoustic.FinitePhysicalArrayResidual
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterDampingSecondJet
import all NLW.Acoustic.GraphTrialOuterSections
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalCommutation
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearPatch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The jets of a graph read from its array, for both rows

Section 6.2, (6.3). The first jet of a graph with two derivatives in the frame of a cap is the jet
read from its array, and its second jet is the comparison jet plus the connection-corrected second
derivative of the pullback, in both normalizations. The proofs are those of `OuterDampingJetSystem`.

The results summarized here hold under the hypotheses of `finiteAcousticPointJet_outerExactState`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

variable {mode : FiniteGraphNormalization} {ε J : ℝ} {Ω : Angles} {height U f : P → ℝ}

private theorem outerExactWeight_ne_zero (hε : ε ≠ 0) (i : Fin 4) : finiteGraphWeight ε i ≠ 0 := by
  unfold finiteGraphWeight
  split_ifs
  · exact pow_ne_zero 2 hε
  · exact one_ne_zero

/-- The slots of a state, or of one of its derivatives, determine the entries of
the jet. -/
private theorem outerExactSlots (hε : ε ≠ 0) (h u : ℝ) (q : Fin 4 → ℝ) (η : ℝ) :
    let v : Vec := Fin.cases h (Fin.cases (u + η * q 0) (finiteGraphJ ε *ᵥ q))
    (∀ i : Fin 4, (finiteGraphWeight ε i)⁻¹ * v i.succ.succ = q i) ∧
      v 1 - η * ((finiteGraphWeight ε 0)⁻¹ * v (0 : Fin 4).succ.succ) = u := by
  intro v
  have h₁ (i : Fin 4) : (finiteGraphWeight ε i)⁻¹ * v i.succ.succ = q i := by
    change (finiteGraphWeight ε i)⁻¹ * (finiteGraphJ ε *ᵥ q) i = q i
    rw [finite_graph_j_mulVec, inv_mul_cancel_left₀ (outerExactWeight_ne_zero hε i)]
  refine ⟨h₁, ?_⟩
  rw [h₁ 0]
  change u + η * q 0 - η * q 0 = u
  ring

section Point

variable (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
  {t : ℝ} {θ : Angles} {y : UnitSphere} (pole : UnitSphere)
  (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
  (hf : ContDiffAt ℝ 2 f (height (t, θ, (y : Space)), θ, (y : Space)))

include hh hnz hU hf

/-- The first jet of the graph is the jet read from its array. -/
theorem finiteAcousticPointJet_outerExactState (hε : ε ≠ 0) {R : ℝ} (hR : R = ε * J) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) :
    finiteAcousticPointJet mode ε 0 (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height f (t, θ, y)),
        outerExactState mode ε J Ω height U f (t, θ, y)) =
      acousticOuterFirst (scaledAcousticGraphJet R (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, y)) y (acousticCapBasis pole y hcap)) := by
  let x : P := (t, θ, (y : Space))
  let j := outerExactJet mode ε J Ω height U f x
  obtain ⟨hs₁, hs₂⟩ := outerExactSlots hε j.h j.u j.q (mode.eta ε)
  have hz : outerExactState mode ε J Ω height U f x = j.state mode ε := outerExactState_eq_state x
  have hk := outerExactJet_kinematic (mode := mode) (J := J) (Ω := Ω) (x := x) hh hU hf hε
  refine finiteAcousticPointJet_eq_scaledAcousticGraphJet_of_pullback mode hε hR Ω θ t y pole
    hcap height f U _ (hh.differentiable (by simp) _) (hnz _) (hf.differentiableAt (by simp))
    (hU.differentiableAt (by simp)) ?_
  intro i
  change _ = finitePhysicalJetV _ (outerExactState mode ε J Ω height U f x 1 -
    mode.eta ε * ((finiteGraphWeight ε 0)⁻¹ *
      outerExactState mode ε J Ω height U f x (0 : Fin 4).succ.succ))
    (fun i ↦ (finiteGraphWeight ε i)⁻¹ * outerExactState mode ε J Ω height U f x i.succ.succ) i
  rw [hz]
  have e₁ : (fun i : Fin 4 ↦ (finiteGraphWeight ε i)⁻¹ * j.state mode ε i.succ.succ) = j.q := funext hs₁
  have e₂ : j.state mode ε 1 - mode.eta ε *
      ((finiteGraphWeight ε 0)⁻¹ * j.state mode ε (0 : Fin 4).succ.succ) = j.u := hs₂
  rw [e₁, e₂]
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · exact hk.1
  · rfl

/-- The connection-corrected second derivative of the pullback in the frame
of the cap. -/
private theorem outerExactCapHessian (hε : ε ≠ 0) (i k : Fin 4) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) :
    let x : P := (t, θ, (y : Space))
    let j := outerExactJet mode ε J Ω height U f x
    let B := acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height f x)
    let p : FiniteAcousticPoint := (B, outerExactState mode ε J Ω height U f x)
    let b := mode.b ε p.speed
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b j.u j.q
    let H := finitePhysicalJetH b p.weightTime p.weightGrad j.u j.ut j.Yu j.hess
    (S * H * Sᵀ + Matrix.of fun i k ↦ p.connection i k ⬝ᵥ v) i k =
      (mode.potentialVariationScale ε)⁻¹ *
        (acousticPhysicalProfileHessian ε J Ω U (height x, θ, (y : Space))
          (acousticCapPhysicalDirections pole y i) (acousticCapPhysicalDirections pole y k) -
        acousticPhysicalProfileHessian ε J Ω f (height x, θ, (y : Space))
          (acousticCapPhysicalDirections pole y i) (acousticCapPhysicalDirections pole y k)) := by
  intro x j B p b S v H
  let Z := acousticPhysicalHeightFrameZ J Ω
  let W := acousticPhysicalHeightFrameW mode ε J Ω height
  let d (i : Fin 4) := acousticCapPhysicalDirections pole (y : Space) i
  let pot := outerExactPotential mode ε height U f
  have hpot : ContDiffAt ℝ 2 pot x := contDiffAt_outerExactPotential hh hU hf
  have hk := outerExactJet_kinematic (mode := mode) (J := J) (Ω := Ω) (x := x) hh hU hf hε
  dsimp only at hk
  obtain ⟨hk₁, hk₂, hk₃, -, -⟩ := hk
  have hord := acousticMovingFrame_ordered_fderiv Z W x pot
    ((hpot.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) d
    (fun k ↦ (differentiable_acousticPhysicalHeightFrameZ J Ω k).differentiableAt)
    (fun k ↦ (differentiable_acousticPhysicalHeightFrameW mode hε J Ω height hh hnz
      k).differentiableAt) i k
  dsimp only at hord
  -- Identification of the matrices of the moving frame.
  have hS : (Matrix.of fun i k ↦ W k x (d i)) = S :=
    acousticPhysicalSignedColumns_cap mode ε _ _ pole (y : Space)
  have hv : (fun k ↦ fderiv ℝ pot x (Z k x)) = v := by
    funext k
    refine Fin.cases hk₁ (fun l ↦ rfl) k
  have hH : (Matrix.of fun k l ↦ fderiv ℝ (fun y ↦ fderiv ℝ pot y (Z l y)) x (Z k x)) = H := by
    ext k l
    refine Fin.cases ?_ (fun k ↦ ?_) k <;> refine Fin.cases ?_ (fun l ↦ ?_) l
    · exact hk₃
    · exact hk₂ l
    · have hc := outerExactMixed_comm (J := J) (Ω := Ω) hpot (a := (1, (0, 0), 0)) rfl k.succ
      exact hc.symm.trans (hk₂ k)
    · rfl
  have hΓ (k' : Fin 5) : fderiv ℝ (W k') x (acousticMovingFrameVelocity Z W (d i) x) (d k) =
      p.connection i k k' := by
    change _ = acousticPhysicalConnection mode ε J Ω _ _ x k' (d i) (d k)
    rw [← acousticPhysicalSectionVelocity_eq_movingFrameVelocity]
    rfl
  rw [hS, hv, hH, show (fun k' ↦ fderiv ℝ (W k') x
    (acousticMovingFrameVelocity Z W (d i) x) (d k)) = p.connection i k from funext hΓ] at hord
  refine Eq.trans (show _ = (S * H * Sᵀ) i k + p.connection i k ⬝ᵥ v from rfl) (hord.symm.trans ?_)
  -- The covariant derivative at fixed height.
  let σ := mode.potentialVariationScale ε
  let Q : P → ℝ := fun s ↦ σ⁻¹ * (U - f) s
  have hQ : ContDiffAt ℝ 2 Q (height x, x.2) := contDiffAt_const.mul (hU.sub hf)
  have hy : ‖x.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have htan (i : Fin 4) : ⟪x.2.2, (d i).2⟫_ℝ = 0 :=
    acousticCapPhysicalDirections_tangent pole y hcap i
  refine (outerExact_sectionVelocity_pullback mode (J := J) hε Ω hh hnz hy hQ (htan i) (htan k)).trans ?_
  -- Linearity of the covariant second derivative.
  let q₀ : P := (height x, x.2)
  have hUd : ∀ᶠ s in 𝓝 q₀, DifferentiableAt ℝ U s := (hU.eventually (by simp)).mono
    fun s hs ↦ hs.differentiableAt (by simp)
  have hfd : ∀ᶠ s in 𝓝 q₀, DifferentiableAt ℝ f s := (hf.eventually (by simp)).mono
    fun s hs ↦ hs.differentiableAt (by simp)
  have hdQ : fderiv ℝ Q =ᶠ[𝓝 q₀] fun s ↦ σ⁻¹ • (fderiv ℝ U s - fderiv ℝ f s) := by
    filter_upwards [hUd, hfd] with s h₁ h₂
    exact ((h₁.hasFDerivAt.sub h₂.hasFDerivAt).const_mul σ⁻¹).fderiv
  have hU₂ : DifferentiableAt ℝ (fderiv ℝ U) q₀ :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hf₂ : DifferentiableAt ℝ (fderiv ℝ f) q₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdQ₂ : fderiv ℝ (fderiv ℝ Q) q₀ =
      σ⁻¹ • (fderiv ℝ (fderiv ℝ U) q₀ - fderiv ℝ (fderiv ℝ f) q₀) := by
    rw [hdQ.fderiv_eq]
    exact ((hU₂.hasFDerivAt.sub hf₂.hasFDerivAt).const_smul σ⁻¹).fderiv
  change acousticPhysicalProfileHessian ε J Ω Q q₀ (d i) (d k) = σ⁻¹ *
    (acousticPhysicalProfileHessian ε J Ω U q₀ (d i) (d k) -
      acousticPhysicalProfileHessian ε J Ω f q₀ (d i) (d k))
  simp only [acousticPhysicalProfileHessian, hdQ₂, hdQ.self_of_nhds, sub_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  ring

/-- The second jet of the graph is the comparison jet plus the entries of the
connection-corrected second derivative of the pullback. -/
private theorem outerExactSecondJet_eq (hε : ε ≠ 0) {R : ℝ} (hR : R = ε * J) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) :
    let x : P := (t, θ, (y : Space))
    let j := outerExactJet mode ε J Ω height U f x
    let B := acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height f x)
    let p : FiniteAcousticPoint := (B, outerExactState mode ε J Ω height U f x)
    let b := mode.b ε p.speed
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b j.u j.q
    let H := finitePhysicalJetH b p.weightTime p.weightGrad j.u j.ut j.Yu j.hess
    let K := S * H * Sᵀ + Matrix.of fun i k ↦ p.connection i k ⬝ᵥ v
    K.IsSymm ∧ p.prevSecond + mode.potentialVariationScale ε •
      ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3] =
        acousticOuterSecond (scaledAcousticGraphJet R (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
          (height x) y (acousticCapBasis pole y hcap)) := by
  intro x j B p b S v H K
  have hK (i k : Fin 4) := outerExactCapHessian (mode := mode) (J := J) (Ω := Ω) hh hnz pole hU hf hε i k hcap
  let σ := mode.potentialVariationScale ε
  have hσ : σ ≠ 0 := outerExact_potentialScale_ne_zero mode hε
  let q₀ : P := (height x, θ, (y : Space))
  let D (g : P → ℝ) (i k : Fin 4) : ℝ := acousticPhysicalProfileHessian ε J Ω g q₀
    (acousticCapPhysicalDirections pole y i) (acousticCapPhysicalDirections pole y k)
  replace hK (i k : Fin 4) : K i k = σ⁻¹ * (D U i k - D f i k) := hK i k
  have hsymm {g : P → ℝ} (hg : ContDiffAt ℝ 2 g q₀) (i k : Fin 4) : D g i k = D g k i := by
    have h := hg.isSymmSndFDerivAt (by simp)
      (acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y i))
      (acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y k))
    simp only [D, acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    rw [h, real_inner_comm]
  constructor
  · ext i k
    rw [Matrix.transpose_apply, hK, hK, hsymm hU, hsymm hf]
  · rw [← acousticCapComparisonSecond_eq_scaledAcousticGraphJet hR Ω θ y pole hcap U hU]
    have hmul (i k : Fin 4) : σ * K i k = D U i k - D f i k := by
      rw [hK, mul_inv_cancel_left₀ hσ]
    have hprev : p.prevSecond = acousticComparisonSecondEntries (Matrix.of (D f)) := rfl
    change p.prevSecond + σ • _ = acousticComparisonSecondEntries (Matrix.of (D U))
    rw [hprev]
    have hA (A C : Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i k, σ * K i k = A i k - C i k) :
        acousticComparisonSecondEntries C + σ •
          ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3] =
            acousticComparisonSecondEntries A := by
      have hd (i k : Fin 4) : σ * (2 * K i k) = 2 * A i k - 2 * C i k := by
        rw [mul_left_comm, h]
        ring
      funext l
      fin_cases l <;>
        simp [acousticComparisonSecondEntries, h, hd]
    exact hA _ _ hmul

end Point

end NLW
