module

public import NLW.Acoustic.OuterPhaseAdd
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first two derivatives of a wave with a slow amplitude

Theorem 2 (Section 6.4). One term of the leading primitive is `ε² Φ(q, ϑ(q))`, where `Φ` depends
slowly on the point `q` and the phase `ϑ` has derivatives of size `ε⁻¹`. This file proves the chain
rule for its first two derivatives. The sizes of the terms beyond the wave with the entries `∂_ϑ Φ`,
`∂_ϑ² Φ` and `ε dϑ` are bounded in `OuterPhaseTerm`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The composition of a profile in the slow variables and the phase with the phase function. -/
@[expose] def outerPhaseProfile (Φ : Profile × ℝ → ℝ) (ϑ : Profile → ℝ) (q : Profile) : ℝ :=
  Φ (q, ϑ q)

variable {Φ : Profile × ℝ → ℝ} {ϑ : Profile → ℝ} {p : Profile}

/-- The chain rule for the first derivative. -/
theorem fderiv_outerPhaseProfile (hΦ : DifferentiableAt ℝ Φ (p, ϑ p)) (hϑ : DifferentiableAt ℝ ϑ p)
    (v : Profile) : fderiv ℝ (outerPhaseProfile Φ ϑ) p v =
      fderiv ℝ Φ (p, ϑ p) (v, 0) + fderiv ℝ Φ (p, ϑ p) (0, 1) * fderiv ℝ ϑ p v := by
  have h := hΦ.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hϑ.hasFDerivAt)
  have h₁ : fderiv ℝ (outerPhaseProfile Φ ϑ) p v = fderiv ℝ Φ (p, ϑ p) (v, fderiv ℝ ϑ p v) :=
    congrFun (congrArg DFunLike.coe h.fderiv) v
  have h₂ : ((v, fderiv ℝ ϑ p v) : Profile × ℝ) = (v, 0) + fderiv ℝ ϑ p v • ((0 : Profile), (1 : ℝ)) := by
    simp
  rw [h₁, h₂, map_add, map_smul, smul_eq_mul, mul_comm]

/-- The chain rule for the second derivative. -/
theorem outerPhaseSecond_profile (hΦ : ContDiffAt ℝ 2 Φ (p, ϑ p)) (hϑ : ContDiffAt ℝ 2 ϑ p)
    (v v' : Profile) :
    let H := fderiv ℝ (fderiv ℝ Φ) (p, ϑ p)
    outerPhaseSecond (outerPhaseProfile Φ ϑ) p v v' = H (0, 1) (0, 1) * (fderiv ℝ ϑ p v * fderiv ℝ ϑ p v') +
      (H (v, 0) (v', 0) + H (v, 0) (0, 1) * fderiv ℝ ϑ p v' + H (0, 1) (v', 0) * fderiv ℝ ϑ p v +
        fderiv ℝ Φ (p, ϑ p) (0, 1) * outerPhaseSecond ϑ p v v') := by
  intro H
  have hc : ContinuousAt (fun q ↦ (q, ϑ q)) p := continuousAt_id.prodMk hϑ.continuousAt
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Φ (q, ϑ q) ∧ DifferentiableAt ℝ ϑ q :=
    ((hc.eventually (hΦ.eventually (by simp))).mono fun q hq ↦ hq.differentiableAt (by simp)).and
      ((hϑ.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp))
  have hreg : ContDiffAt ℝ 2 (outerPhaseProfile Φ ϑ) p := hΦ.comp p (contDiffAt_id.prodMk hϑ)
  rw [← fderiv_outerPhase_first hreg]
  have he : (fun q ↦ fderiv ℝ (outerPhaseProfile Φ ϑ) q v') =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ Φ (q, ϑ q) (v', fderiv ℝ ϑ q v') := by
    filter_upwards [hev] with q hq
    rw [fderiv_outerPhaseProfile hq.1 hq.2]
    have h₂ : ((v', fderiv ℝ ϑ q v') : Profile × ℝ) =
        (v', 0) + fderiv ℝ ϑ q v' • ((0 : Profile), (1 : ℝ)) := by simp
    rw [h₂, map_add, map_smul, smul_eq_mul, mul_comm]
  have hd : HasFDerivAt (fderiv ℝ Φ) H (p, ϑ p) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hdϑ : HasFDerivAt (fderiv ℝ ϑ) (fderiv ℝ (fderiv ℝ ϑ) p) p :=
    ((hϑ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hϑ₁ := (hϑ.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp p ((hasFDerivAt_id p).prodMk hϑ₁)).clm_apply
    ((hasFDerivAt_const v' p).prodMk (hdϑ.clm_apply (hasFDerivAt_const v' p)))
  rw [he.fderiv_eq]
  refine (congrFun (congrArg DFunLike.coe h₁.fderiv) v).trans ?_
  have e₁ : ((v, fderiv ℝ ϑ p v) : Profile × ℝ) = (v, 0) + fderiv ℝ ϑ p v • ((0 : Profile), (1 : ℝ)) := by
    simp
  have e₂ : ((v', fderiv ℝ ϑ p v') : Profile × ℝ) =
      (v', 0) + fderiv ℝ ϑ p v' • ((0 : Profile), (1 : ℝ)) := by simp
  have e₃ : ((0, outerPhaseSecond ϑ p v v') : Profile × ℝ) =
      outerPhaseSecond ϑ p v v' • ((0 : Profile), (1 : ℝ)) := by simp
  have h₂ : fderiv ℝ Φ (p, ϑ p) (0, outerPhaseSecond ϑ p v v') + H (v, fderiv ℝ ϑ p v)
      (v', fderiv ℝ ϑ p v') = H (0, 1) (0, 1) * (fderiv ℝ ϑ p v * fderiv ℝ ϑ p v') +
      (H (v, 0) (v', 0) + H (v, 0) (0, 1) * fderiv ℝ ϑ p v' + H (0, 1) (v', 0) * fderiv ℝ ϑ p v +
        fderiv ℝ Φ (p, ϑ p) (0, 1) * outerPhaseSecond ϑ p v v') := by
    rw [e₁, e₂, e₃]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  refine Eq.trans ?_ h₂
  simp [outerPhaseSecond]

end NLW
