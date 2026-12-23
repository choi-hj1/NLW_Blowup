module

public import NLW.Acoustic.TiltedTimeLevelSmooth
public import NLW.Acoustic.TiltedTimeOuterForm
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import NLW.Acoustic.BaseFamilyOuterGraphPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The time coefficient of the graphs as a contraction

Section 3.3, (3.18), and Proposition 6.3. In the outer chart the parameter of the graph `κ = B(s, θ,
ω)` through a point is a function of `(a, κ, ω)` on the orbit of the clock. Its differential, read
in the radial, the clock and the two tangent directions, is the normal column of the section frame.
The time coefficient `𝒜(R) = -𝒩_B(R)` in the outgoing normalization is therefore `-(d ^ 2 / 2)`
times the contraction of the principal tensor with the tensor square of this differential, where `d`
is the speed of the graph.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The normal column of the section frame in the outgoing normalization. -/
@[expose] def tiltedNormalColumn (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    Fin 4 → ℝ :=
  ![-(1 / d), ε⁻¹ * YB 0 / d, ε⁻¹ * (∑ j : Fin 3, X 0 j * YB j.succ) / d,
    ε⁻¹ * (∑ j : Fin 3, X 1 j * YB j.succ) / d]

/-- Proposition 6.3: the time coefficient is the contraction of the principal tensor with the normal
column of the section frame. -/
theorem acousticOuterPhysicalSignedPrincipal_outgoing_fst {ε d : ℝ} (hε : ε ≠ 0) (α L κ : ℝ)
    (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X).1 =
      -(d ^ 2 / 2 * finiteGraphContract (acousticOuterPhysicalTensor α L κ p)
        (Matrix.vecMulVec (tiltedNormalColumn ε d YB X) (tiltedNormalColumn ε d YB X))) := by
  set S := acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) with hS
  set C := acousticOuterPhysicalTensor α L κ p
  have hcol (i : Fin 4) : S i 0 = tiltedNormalColumn ε d YB X i := by
    rw [hS, acousticOuterSignedFrame_outgoing_eq]
    fin_cases i <;> rfl
  have h₀ : acousticOuterSectionTensor C S 0 0 =
      finiteGraphContract C (Matrix.vecMulVec (tiltedNormalColumn ε d YB X)
        (tiltedNormalColumn ε d YB X)) := by
    simp only [acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply, hcol,
      finiteGraphContract, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change d / (2 * ε) * (-(d * ε) * acousticOuterSectionTensor C S 0 0) = _
  rw [h₀]
  field_simp

variable {height : Phys → ℝ}

/-- Section 4.1, (4.8): the parameter of the graph through a point of the outer chart, on the orbit
of the clock through the angles `θ`. -/
theorem exists_tiltedSection {ε t₀ κ : ℝ} {Ω θ : Angles} {y : UnitSphere}
    (hsm : ContDiff ℝ ∞ height)
    (hd : fderiv ℝ height (t₀, θ, (y : Space)) (1, (0, 0), 0) ≠ 0)
    (hκ : height (t₀, θ, (y : Space)) = κ) :
    ∃ S : Chart → ℝ, S (0, κ, (y : Space)) = t₀ ∧ ContDiffAt ℝ ∞ S (0, κ, (y : Space)) ∧
      (∀ᶠ q in 𝓝 ((0, κ, (y : Space)) : Chart),
        height (S q, q.1 • (ε⁻¹ • Ω) + θ, q.2.2) = q.2.1) ∧
      ∀ (a k : ℝ) (v : Space), fderiv ℝ height (t₀, θ, (y : Space)) (1, (0, 0), 0) *
        fderiv ℝ S (0, κ, (y : Space)) (a, k, v) =
          k - fderiv ℝ height (t₀, θ, (y : Space)) (0, a • (ε⁻¹ • Ω), v) := by
  let P : ℝ × Chart → Phys := fun q ↦ (q.1, q.2.1 • (ε⁻¹ • Ω) + θ, q.2.2.2)
  let F : ℝ × Chart → ℝ := fun q ↦ height (P q) - q.2.2.1
  let A : ℝ × Chart →L[ℝ] Phys := (ContinuousLinearMap.fst ℝ ℝ Chart).prod
    ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).comp
      (ContinuousLinearMap.snd ℝ ℝ Chart)).smulRight (ε⁻¹ • Ω)).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.snd ℝ ℝ Chart))))
  let B : ℝ × Chart →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.snd ℝ ℝ Chart))
  have hPA : P = fun q ↦ A q + ((0, θ, 0) : Phys) := by
    funext q
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact (add_zero q.1).symm
    · exact (add_zero q.2.2.2).symm
  have hFsm : ContDiff ℝ ∞ F := by
    refine (hsm.comp (?_ : ContDiff ℝ ∞ P)).sub B.contDiff
    rw [hPA]
    exact A.contDiff.add contDiff_const
  set q₀ : Chart := (0, κ, (y : Space)) with hq₀
  have hP₀ : P (t₀, q₀) = (t₀, θ, (y : Space)) := by simp [P, hq₀]
  have hF' (w : ℝ × Chart) : fderiv ℝ F (t₀, q₀) w =
      fderiv ℝ height (t₀, θ, (y : Space)) (A w) - B w := by
    have hP : HasFDerivAt P A (t₀, q₀) := by
      rw [hPA]
      exact A.hasFDerivAt.add_const _
    have hh : HasFDerivAt height (fderiv ℝ height (t₀, θ, (y : Space))) (P (t₀, q₀)) := by
      rw [hP₀]
      exact (hsm.differentiable (by simp) _).hasFDerivAt
    have h : HasFDerivAt F _ (t₀, q₀) := (hh.comp (t₀, q₀) hP).sub B.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hF1 : fderiv ℝ F (t₀, q₀) (1, 0) =
      fderiv ℝ height (t₀, θ, (y : Space)) (1, (0, 0), 0) := by
    have hA1 : A (1, 0) = (1, (0, 0), 0) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change (0 : ℝ) • (ε⁻¹ • Ω) = _
      rw [zero_smul]
      rfl
    rw [hF', hA1, show B (1, 0) = 0 from rfl, sub_zero]
  have hF0 : F (t₀, q₀) = 0 := by
    change height (P (t₀, q₀)) - κ = 0
    rw [hP₀, hκ, sub_self]
  obtain ⟨S, hS₀, hS, hSe, hSd⟩ := exists_tilted_implicit hFsm.contDiffAt hF0
    (hF1.trans_ne hd)
  refine ⟨S, hS₀, hS, ?_, fun a k v ↦ ?_⟩
  · filter_upwards [hSe] with q hq
    exact sub_eq_zero.1 hq
  · have h := hSd (a, k, v)
    rw [hF1, hF'] at h
    rw [h, neg_sub]
    rfl

/-- The differential of the parameter in the frame of the outer chart is the
normal column of the section frame. -/
theorem tiltedOuterCovector_eq_normalColumn {ε J t₀ κ : ℝ} {Ω θ : Angles} {pole y : UnitSphere}
    {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r) {S : Chart → ℝ}
    (hd : fderiv ℝ height (t₀, θ, (y : Space)) (1, (0, 0), 0) ≠ 0)
    (hS : ∀ (a k : ℝ) (v : Space), fderiv ℝ height (t₀, θ, (y : Space)) (1, (0, 0), 0) *
      fderiv ℝ S (0, κ, (y : Space)) (a, k, v) =
        k - fderiv ℝ height (t₀, θ, (y : Space)) (0, a • (ε⁻¹ • Ω), v)) :
    let x : Phys := (t₀, θ, (y : Space))
    tiltedOuterCovector (ε * J) S 0 κ y (acousticCapBasis pole y hy) =
      tiltedNormalColumn ε (acousticPhysicalHeightSpeed .outgoing ε height x)
        (acousticPhysicalSectionGradient J Ω height x) (acousticCapRotationCoordinates pole y) := by
  intro x
  set D := fderiv ℝ height x with hD
  set c := D (1, (0, 0), 0) with hc
  have hspeed : acousticPhysicalHeightSpeed .outgoing ε height x = -c := rfl
  have hval (a k : ℝ) (v : Space) : fderiv ℝ S (0, κ, (y : Space)) (a, k, v) =
      (k - D (0, a • (ε⁻¹ • Ω), v)) / c := by
    rw [eq_div_iff hd, mul_comm]
    exact hS a k v
  have htan (i : Fin 2) : ε⁻¹ * ∑ j : Fin 3, acousticCapRotationCoordinates pole y i j *
      acousticPhysicalSectionGradient J Ω height x j.succ =
        (ε * J)⁻¹ * D (0, (0, 0), acousticCapFrame pole y i) := by
    have hlin (v : Space) (m : ℝ) : D (0, (0, 0), m • v) = m * D (0, (0, 0), v) := by
      rw [show ((0, (0, 0), m • v) : Phys) = m • (0, (0, 0), v) by simp, map_smul, smul_eq_mul]
    have hsum : D (0, (0, 0), ∑ j, acousticCapRotationCoordinates pole y i j •
        (J⁻¹ • acousticOuterRotationVector (y : Space) j)) =
          ∑ j, acousticCapRotationCoordinates pole y i j *
            D (0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) := by
      simp only [← hlin, ← map_sum]
      congr 1
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp [Prod.snd_sum]
    rw [acousticCapRotationCoordinates_resolve pole y hy J i, hlin] at hsum
    have hg (j : Fin 3) : acousticPhysicalSectionGradient J Ω height x j.succ =
        D (0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) := rfl
    simp only [hg, ← hsum, mul_inv]
    ring
  have h₀ : acousticPhysicalSectionGradient J Ω height x 0 = D (0, Ω, 0) := rfl
  have hz : D (0, (0 : ℝ) • (ε⁻¹ • Ω), (0 : Space)) = 0 := by
    rw [zero_smul]
    exact map_zero D
  have he (i : Fin 2) : acousticCapBasis pole y hy i.succ = acousticCapFrame pole y i :=
    acousticCapBasis_apply pole y hy i.succ
  unfold tiltedOuterCovector tiltedNormalColumn
  rw [htan, htan, h₀, hspeed]
  simp only [hval, hz]
  rw [show acousticCapBasis pole y hy 1 = acousticCapFrame pole y 0 from he 0,
    show acousticCapBasis pole y hy 2 = acousticCapFrame pole y 1 from he 1,
    show D (0, (1 : ℝ) • (ε⁻¹ • Ω), (0 : Space)) = ε⁻¹ * D (0, Ω, 0) by
      rw [one_smul, show ((0, ε⁻¹ • Ω, (0 : Space)) : Phys) = ε⁻¹ • (0, Ω, 0) by simp, map_smul,
        smul_eq_mul]]
  have hdc : c ≠ 0 := hd
  funext i
  fin_cases i
  · change (1 - 0) / c = -(1 / -c)
    field_simp
    ring
  · change (0 - ε⁻¹ * D (0, Ω, 0)) / c = ε⁻¹ * D (0, Ω, 0) / -c
    rw [div_neg, zero_sub, neg_div]
  · change (ε * J)⁻¹ * ((0 - D (0, (0 : ℝ) • (ε⁻¹ • Ω), acousticCapFrame pole y 0)) / c) =
      (ε * J)⁻¹ * D (0, (0, 0), acousticCapFrame pole y 0) / -c
    rw [zero_smul, div_neg, zero_sub, neg_div, mul_neg, mul_div_assoc]
    rfl
  · change (ε * J)⁻¹ * ((0 - D (0, (0 : ℝ) • (ε⁻¹ • Ω), acousticCapFrame pole y 1)) / c) =
      (ε * J)⁻¹ * D (0, (0, 0), acousticCapFrame pole y 1) / -c
    rw [zero_smul, div_neg, zero_sub, neg_div, mul_neg, mul_div_assoc]
    rfl

end NLW
