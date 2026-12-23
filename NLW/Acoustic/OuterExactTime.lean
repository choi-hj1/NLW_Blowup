module

public import NLW.Acoustic.OuterExactReadout
public import NLW.Acoustic.TiltedTimeRadii
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Positivity of the time matrix on the tilted graphs

Section 6.3. A lower bound of the time matrix of a supplied exact solution is a lower bound of its
velocity coefficient, so that `A' = 𝒜(R)` is positive where that bound is positive. In the
normalization `transition` the coefficient is `𝒜(R) / ε²`, so a margin `c` there gives `ε² c`. The
result is stated in the form `SeedTiltedTime` in which the bound is used for the linear problem on
the tilted graphs. The solutions and their margins are hypotheses here.
-/

public section

open Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- The first column of the moving frame in the two normalizations. -/
private theorem signedFrame_transition_zero {ε : ℝ} (d : ℝ) (YB : Fin 4 → ℝ)
    (X' : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 4) :
    acousticOuterSignedFrame .transition ε d YB X' i 0 =
      (ε ^ 2)⁻¹ * acousticOuterSignedFrame .outgoing ε d YB X' i 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (-ε ^ 2 * d)⁻¹ = (ε ^ 2)⁻¹ * (-d)⁻¹
    rw [← mul_inv]
    congr 1
    ring
  · change _ / (-ε ^ 2 * d) = (ε ^ 2)⁻¹ * (_ / (-d))
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv]
    congr 2
    ring

/-- Section 6.2: the velocity coefficient of the outgoing normalization is `ε²` times the one of the
transition normalization, at the same physical point. -/
theorem outerExact_signedPrincipal_outgoing_fst {ε : ℝ} (hε : ε ≠ 0)
    (d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ) (X' : Matrix (Fin 2) (Fin 3) ℝ) :
    (acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X').1 =
      ε ^ 2 * (acousticOuterPhysicalSignedPrincipal .transition ε d α L κ p YB X').1 := by
  let C := acousticOuterPhysicalTensor α L κ p
  let S := acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X')
  let S' := acousticOuterSignedFrame .transition ε d YB (ε⁻¹ • X')
  have hS (i : Fin 4) : S' i 0 = (ε ^ 2)⁻¹ * S i 0 := signedFrame_transition_zero d YB _ i
  have hq : (S'ᵀ * C * S') 0 0 = (ε ^ 2)⁻¹ ^ 2 * (Sᵀ * C * S) 0 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change d / (2 * ε) * (-(d * ε) * (Sᵀ * C * S) 0 0) =
    ε ^ 2 * (d / 2 * (-(d * ε ^ 2) * (S'ᵀ * C * S') 0 0))
  rw [hq]
  field_simp

/-- A lower bound of the time matrix is a lower bound of the velocity
coefficient. -/
theorem outerExact_le_velocityCoefficient_of_mass {mode : FiniteGraphNormalization} {ε α L δ γ μ : ℝ}
    (q : FiniteAcousticPoint) (y : UnitSphere)
    (h : ∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ γ q y).1 *ᵥ z)) :
    μ ≤ (acousticOuterPhysicalSignedPrincipal mode ε q.speed α L q.height
      (finiteAcousticPointJet mode ε γ q) q.shear (Matrix.of q.frame)).1 := by
  let P := acousticOuterPhysicalSignedPrincipal mode ε q.speed α L q.height
    (finiteAcousticPointJet mode ε γ q) q.shear (Matrix.of q.frame)
  let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε q.speed) P.2.1
    (finiteGraphComplete (shiftedRotationKernel (y : Space)) P.2.2)
  have h₁ := h (Pi.single 1 1)
  change _ ≤ (Pi.single 1 1 : Vec) ⬝ᵥ (finiteGraphPotentialMass P.1 N *ᵥ Pi.single 1 1) at h₁
  rw [finite_graph_potential_mass_quadratic] at h₁
  have hz (i : Fin 4) : (Pi.single 1 1 : Vec) i.succ.succ = 0 := by
    fin_cases i <;> rfl
  have h₀ : (Pi.single 1 1 : Vec) 0 = 0 := rfl
  simp only [hz, h₀, Pi.single_eq_same, one_pow, mul_one] at h₁
  have hsum : (∑ j, (Pi.single 1 1 : Vec) j ^ 2) = 1 := by
    simp [Pi.single_apply]
  have hv : (fun _ : Fin 4 ↦ (0 : ℝ)) ⬝ᵥ (N *ᵥ fun _ ↦ 0) = 0 := by simp [dotProduct]
  rw [hsum, hv] at h₁
  linarith only [h₁]

section Solution

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

/-- Section 6.3: the time coefficient of the exact solution, computed from its scalar profile `U`,
is at least the margin `μ > 0` of the time matrix, at every interior graph and in every cap frame,
at points where the height rate is nonzero and `U` is differentiable. -/
theorem OuterExactSolution.le_timeCoefficient
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference) {U : Phys → ℝ}
    (hU : OuterExactProfile mode ε height reference a b G U)
    {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y pole : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r)
    (hrate : fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) ≠ 0)
    (hUd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) :
    let x : Phys := (t, θ, (y : Space))
    μ ≤ (acousticOuterPhysicalSignedPrincipal mode ε (acousticPhysicalHeightSpeed mode ε height x)
      α L (height x) (acousticOuterFirst (scaledAcousticGraphJet (ε * J)
        (fun s : Chart ↦ U (s.2.1, s.1 • (ε⁻¹ • Ω) + θ, s.2.2)) 0 (height x) y
        (acousticCapBasis pole y hy))) (acousticPhysicalSectionGradient J Ω height x)
      (acousticCapRotationCoordinates pole y)).1 := by
  intro x
  have hm := (h.domain_and_mass href (Ioo_subset_Icc_self ht) θ pole y hy).2
  have h₁ := outerExact_le_velocityCoefficient_of_mass _ y hm
  rw [← h.firstJet_eq hε hJ hk hμ hh href hU ht θ y pole hy hrate hUd]
  exact h₁

end Solution

/-- The section height of the transition: the graphs `κ = B(ε² r)`, for the
height `B` in the parameter `s = ε² r`. -/
@[expose] def outerExactTransitionHeight (ε : ℝ) (height : Phys → ℝ) (x : Phys) : ℝ :=
  height (ε ^ 2 * x.1, x.2)

theorem contDiff_outerExactTransitionHeight (ε : ℝ) {height : Phys → ℝ}
    (hh : ContDiff ℝ ∞ height) : ContDiff ℝ ∞ (outerExactTransitionHeight ε height) :=
  hh.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

private theorem fderiv_outerExactTransitionHeight (ε : ℝ) {height : Phys → ℝ}
    (hh : ContDiff ℝ ∞ height) (x v : Phys) :
    fderiv ℝ (outerExactTransitionHeight ε height) x v =
      fderiv ℝ height (ε ^ 2 * x.1, x.2) (ε ^ 2 * v.1, v.2) := by
  have h₁ : HasFDerivAt (fun x : Phys ↦ ((ε ^ 2 * x.1, x.2) : Phys))
      ((ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) x :=
    (hasFDerivAt_fst.const_mul (ε ^ 2)).prodMk hasFDerivAt_snd
  have h₂ := ((hh.differentiable (by simp) (ε ^ 2 * x.1, x.2)).hasFDerivAt.comp x h₁).fderiv
  change fderiv ℝ (outerExactTransitionHeight ε height) x = _ at h₂
  rw [h₂]
  rfl

/-- The physical speed of the graphs does not depend on the parameter. -/
theorem outerExact_heightSpeed_transitionHeight {ε : ℝ} (hε : ε ≠ 0) {height : Phys → ℝ}
    (hh : ContDiff ℝ ∞ height) (x : Phys) :
    acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε height) x =
      acousticPhysicalHeightSpeed .outgoing ε height (ε ^ 2 * x.1, x.2) := by
  change -(fderiv ℝ (outerExactTransitionHeight ε height) x (1, (0, 0), 0)) / ε ^ 2 =
    -(fderiv ℝ height (ε ^ 2 * x.1, x.2) (1, (0, 0), 0))
  rw [fderiv_outerExactTransitionHeight ε hh]
  have hv : ((ε ^ 2 * (1 : ℝ), ((0, 0), 0)) : Phys) = ε ^ 2 • ((1, (0, 0), 0) : Phys) := by
    refine Prod.ext ?_ ?_
    · simp
    · change (((0 : ℝ), (0 : ℝ)), (0 : Space)) = ε ^ 2 • (((0 : ℝ), (0 : ℝ)), (0 : Space))
      exact (smul_zero (ε ^ 2)).symm
  dsimp only
  rw [hv, map_smul, smul_eq_mul]
  field_simp

/-- The tangential derivatives of the graphs do not depend on the parameter. -/
theorem outerExact_sectionGradient_transitionHeight (ε J : ℝ) (Ω : Angles) {height : Phys → ℝ}
    (hh : ContDiff ℝ ∞ height) (x : Phys) :
    acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε height) x =
      acousticPhysicalSectionGradient J Ω height (ε ^ 2 * x.1, x.2) := by
  funext i
  simp only [acousticPhysicalSectionGradient]
  rw [fderiv_outerExactTransitionHeight ε hh]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change fderiv ℝ height _ (ε ^ 2 * (0 : ℝ), _) = fderiv ℝ height _ ((0 : ℝ), _)
    rw [mul_zero]
    rfl
  · change fderiv ℝ height _ (ε ^ 2 * (0 : ℝ), _) = fderiv ℝ height _ ((0 : ℝ), _)
    rw [mul_zero]
    rfl

/-- Section 6.3: the data `SeedTiltedTime` from two supplied exact solutions. The transition
solution lives on `a < r < R₁` in the normalization `transition`, with time matrix at least `c₁ >
0`; the outgoing solution lives on `ε² R₀ < s < 3 / 2` in the normalization `outgoing`, with time
matrix at least `c₂ > 0`; `R₀ < R₁` and `ε² a < s₁`. The profile `G` is read by both. The height has
negative rate on `[s₁, 3 / 2]` and is below `-1 / 4` at `s = 3 / 2`, and `G` is differentiable at
the points with height above `-1 / 4`. Then `A' = 𝒜(R)` of `G` is at least `μ` there, for every `μ ≤
min (ε² c₁) c₂`. The size of the margins `c₁`, `c₂` is not estimated here. -/
theorem seedTiltedTime_of_outerExactSolutions {ε α L δ J : ℝ} {Ω : Angles}
    {height ref₁ ref₂ : Phys → ℝ} {a R₀ R₁ s₁ c₁ c₂ μ : ℝ} {k₁ k₂ : ℕ}
    {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)} {G : Cover → ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hR : nullSphereRadius (α * L) = ε * J)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hspeed : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ))
    (h₁ : OuterExactSolution .transition ε α L δ J Ω (outerExactTransitionHeight ε height) ref₁
      a R₁ c₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution .outgoing ε α L δ J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ k₂ G₂ V₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (href₁ : ContDiff ℝ ∞ ref₁) (href₂ : ContDiff ℝ ∞ ref₂)
    (hG₁ : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a R₁ G₁
      (fun x ↦ G (x.2.1, x.1, x.2.2)))
    (hG₂ : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂
      (fun x ↦ G (x.2.1, x.1, x.2.2)))
    (ha : ε ^ 2 * a < s₁) (hR₀ : R₀ < R₁) (hμ₁ : μ ≤ ε ^ 2 * c₁) (hμ₂ : μ ≤ c₂)
    (hGd : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      -(1 / 4 : ℝ) < height (t, θ, (y : Space)) →
      DifferentiableAt ℝ G (θ, height (t, θ, (y : Space)), (y : Space))) :
    SeedTiltedTime ε α L J s₁ μ Ω height G where
  height_smooth := hh
  height_periodic := hhp
  speed := hspeed
  stop := hstop
  time_lower t ht θ pole y hy := by
    intro x hx jet
    have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
    have hUd : DifferentiableAt ℝ (fun x : Phys ↦ G (x.2.1, x.1, x.2.2))
        (height x, θ, (y : Space)) := by
      have hc : DifferentiableAt ℝ (fun x : Phys ↦ ((x.2.1, x.1, x.2.2) : Cover))
          (height x, θ, (y : Space)) :=
        differentiableAt_snd.fst.prodMk (differentiableAt_fst.prodMk differentiableAt_snd.snd)
      exact (hGd t ht θ y hx).comp (height x, θ, (y : Space)) hc
    by_cases hlt : t < ε ^ 2 * R₁
    · have hr : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
      have hrI : t / ε ^ 2 ∈ Ioo a R₁ :=
        ⟨(lt_div_iff₀' hε₂).mpr (ha.trans_le ht.1), (div_lt_iff₀' hε₂).mpr hlt⟩
      let x' : Phys := (t / ε ^ 2, θ, (y : Space))
      have hxx : ((ε ^ 2 * x'.1, x'.2) : Phys) = x := by
        change ((ε ^ 2 * (t / ε ^ 2), _) : Phys) = _
        rw [hr]
      have hht : outerExactTransitionHeight ε height x' = height x := by
        rw [outerExactTransitionHeight, hxx]
      have hrate : fderiv ℝ (outerExactTransitionHeight ε height) x' (1, (0, 0), 0) ≠ 0 := by
        have hs := outerExact_heightSpeed_transitionHeight hε.ne' hh x'
        rw [hxx] at hs
        intro h₀
        change -(fderiv ℝ (outerExactTransitionHeight ε height) x' (1, (0, 0), 0)) / ε ^ 2 =
          -(fderiv ℝ height x (1, (0, 0), 0)) at hs
        rw [h₀, neg_zero, zero_div] at hs
        exact (hspeed t ht θ y).ne (neg_eq_zero.mp hs.symm)
      have h := h₁.le_timeCoefficient hε.ne' hJ.ne' hk₁ hc₁
        (contDiff_outerExactTransitionHeight ε hh) href₁ hG₁ hrI θ y pole hy hrate
        (by rw [show ((t / ε ^ 2, θ, (y : Space)) : Phys) = x' from rfl, hht]; exact hUd)
      dsimp only at h
      rw [show ((t / ε ^ 2, θ, (y : Space)) : Phys) = x' from rfl, hht,
        outerExact_heightSpeed_transitionHeight hε.ne' hh,
        outerExact_sectionGradient_transitionHeight ε J Ω hh, hxx, ← hR] at h
      rw [outerExact_signedPrincipal_outgoing_fst hε.ne']
      exact hμ₁.trans (mul_le_mul_of_nonneg_left h hε₂.le)
    · have ht₂ : t < 3 / 2 := by
        refine lt_of_le_of_ne ht.2 fun h₀ ↦ ?_
        have hs := hstop θ y
        rw [← h₀] at hs
        exact lt_asymm hs hx
      have htI : t ∈ Ioo (ε ^ 2 * R₀) (3 / 2) :=
        ⟨(mul_lt_mul_of_pos_left hR₀ hε₂).trans_le (not_lt.mp hlt), ht₂⟩
      have h := h₂.le_timeCoefficient hε.ne' hJ.ne' hk₂ hc₂ hh href₂ hG₂ htI θ y pole hy
        (hspeed t ht θ y).ne hUd
      dsimp only at h
      rw [← hR] at h
      exact hμ₂.trans h

end NLW
