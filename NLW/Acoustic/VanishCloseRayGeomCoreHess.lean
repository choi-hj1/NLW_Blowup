module

public import NLW.Acoustic.VanishCloseSlopeGraph
public import Mathlib.LinearAlgebra.BilinearForm.Basic

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # The second jets of the interior graph of the seed

Section 7.7. The inverse hyperbolic metric and the covariant Hessian of a graph in the similarity
variable, as bilinear forms, and the second derivative of the interior graph along the orbit of the
time angles.

* `kleinForm`, `kleinHessForm`: the two forms.
* `abs_fderiv_slopeClock_le`: the second derivative in the time angles.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The inverse hyperbolic metric at `y` as a bilinear form. -/
@[expose] def kleinForm (y : Space) : LinearMap.BilinForm ℝ Space :=
  LinearMap.mk₂ ℝ (kleinPair y) (fun p p' q ↦ kleinPair_add_left y p p' q)
    (fun c p q ↦ kleinPair_smul_left y c p q)
    (fun p q q' ↦ by
      rw [kleinPair_comm, kleinPair_add_left, kleinPair_comm y q, kleinPair_comm y q'])
    (fun c p q ↦ by rw [kleinPair_comm, kleinPair_smul_left, kleinPair_comm y q]; rfl)

/-- The covariant Hessian as a bilinear form. -/
@[expose] def kleinHessForm (S : Space →L[ℝ] Space) (y a : Space) : LinearMap.BilinForm ℝ Space :=
  LinearMap.mk₂ ℝ (kleinHess S y a)
    (fun p p' q ↦ by
      simp only [kleinHess, kleinDual_add, map_add, inner_add_left, inner_add_right,
        kleinPair_comm y a, kleinPair_add_left]
      ring)
    (fun c p q ↦ by
      simp only [kleinHess, kleinDual_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        kleinPair_comm y a, kleinPair_smul_left, smul_eq_mul]
      ring)
    (fun p q q' ↦ by
      simp only [kleinHess, kleinDual_add, inner_add_right,
        kleinPair_comm y a, kleinPair_add_left]
      ring)
    (fun c p q ↦ by
      simp only [kleinHess, kleinDual_smul, real_inner_smul_right,
        kleinPair_comm y a, kleinPair_smul_left, smul_eq_mul]
      ring)

theorem kleinForm_apply (y p q : Space) : kleinForm y p q = kleinPair y p q := rfl

theorem kleinHessForm_apply (S : Space →L[ℝ] Space) (y a p q : Space) :
    kleinHessForm S y a p q = kleinHess S y a p q := rfl

section Time

/-- The second derivative along a line through the origin. -/
private theorem hasDerivAt_fderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : DifferentiableAt ℝ (fderiv ℝ F) 0) (v : E) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s • v) v) (fderiv ℝ (fderiv ℝ F) 0 v v) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    rwa [one_smul] at h
  have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF.hasFDerivAt hl (zero_smul ℝ v).symm
  have h' := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  exact h'

variable {f : Slow → ℝ} {r θ : Angles} {y : Space} {g : ℝ → ℝ} {t σ : ℝ}

/-- The second derivative of the interior graph along the orbit of the time angles is that of the
correction in the boosted chart. -/
theorem abs_fderiv_slopeClock_le (hg : ContDiff ℝ 2 g) (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) (ht : 0 ≤ t)
    (hf : ContDiffAt ℝ 2 f (θ, similarityToHyperboloid y))
    (h₂ : ‖fderiv ℝ (fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))) 0‖ ≤ σ) :
    |fderiv ℝ (slopeClock (slopeCoreGraph g t f r θ)) (0, y) (1, 0)| ≤ t * (σ * ‖r‖ ^ 2) := by
  let c := similarityToHyperboloid y
  let F := seedBallChart f θ c
  let G := slopeCoreGraph g t f r θ
  have hG : ContDiffAt ℝ 2 G (0, y) := contDiffAt_slopeCoreGraph hg hy₀ hy t hf
  have hline : HasDerivAt (fun s : ℝ ↦ ((s, y) : ST)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
  have h₀ := (hasFDerivAt_slopeClock hG).1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    ((contDiffAt_seedBallChart hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h₁ : HasDerivAt (fun s : ℝ ↦ 1 + t * fderiv ℝ F (s • ((r, 0) : Slow)) (r, 0))
      (t * fderiv ℝ (fderiv ℝ F) 0 (r, 0) (r, 0)) 0 :=
    ((hasDerivAt_fderiv_line hFd (r, 0)).const_mul t).const_add 1
  have hev : (fun s : ℝ ↦ slopeClock G (s, y)) =ᶠ[𝓝 0]
      fun s ↦ 1 + t * fderiv ℝ F (s • ((r, 0) : Slow)) (r, 0) := by
    have hc : Tendsto (fun s : ℝ ↦ ((s, y) : ST)) (𝓝 0) (𝓝 (0, y)) := hline.continuousAt
    have hor := contDiffAt_slopeOrbit (r := r) hy hf
    filter_upwards [hc.eventually (eventually_fderiv_slopeOrbit (r := r) hy hf),
      hc.eventually (hor.eventually (by simp))] with s hs hs₂
    have hd₁ : DifferentiableAt ℝ (slopeRadialGraph g) (s, y) :=
      ((hg.contDiffAt.comp y (contDiffAt_vanishCloseHyperbolic hy₀ hy)).comp ((s, y) : ST)
        contDiffAt_snd).differentiableAt (by norm_num)
    have hd₂ : DifferentiableAt ℝ (slopeOrbit f r θ) (s, y) := hs₂.differentiableAt (by norm_num)
    have e : fderiv ℝ G (s, y) (1, 0) = t * fderiv ℝ (slopeOrbit f r θ) (s, y) (1, 0) := by
      have h := hd₁.hasFDerivAt.add (hd₂.hasFDerivAt.const_mul t)
      have h' : fderiv ℝ G (s, y) = fderiv ℝ (slopeRadialGraph g) (s, y) +
        t • fderiv ℝ (slopeOrbit f r θ) (s, y) := h.fderiv
      rw [h']
      change fderiv ℝ (slopeRadialGraph g) (s, y) (1, 0) + t * _ = _
      rw [(slopeRadialGraph_first hg (z := (s, y)) hy₀ hy).2, zero_add]
      rfl
    have hch : slopeOrbitChart r c (s, y) = s • ((r, 0) : Slow) := by
      have := slopeBoostLinear_center hy
      change (s • r, slopeLorentz y • (slopeBoostLinear c y - c)) = (s • r, s • (0 : Space))
      rw [this, smul_zero, smul_zero]
    have hcd : slopeChartDeriv c y 0 = 0 := by
      simp [slopeChartDeriv]
    change 1 + fderiv ℝ G (s, y) (1, 0) = _
    rw [e, hs 1 0, hch, hcd, one_smul]
  have he : fderiv ℝ (slopeClock G) (0, y) (1, 0) =
      t * fderiv ℝ (fderiv ℝ F) 0 (r, 0) (r, 0) := h₀.unique (h₁.congr_of_eventuallyEq hev)
  change |fderiv ℝ (slopeClock G) (0, y) (1, 0)| ≤ _
  rw [he, abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have hn : ‖((r, 0) : Slow)‖ = ‖r‖ := by simp [Prod.norm_def]
  calc |fderiv ℝ (fderiv ℝ F) 0 (r, 0) (r, 0)| ≤ ‖fderiv ℝ (fderiv ℝ F) 0‖ * ‖r‖ * ‖r‖ := by
        have h := (fderiv ℝ (fderiv ℝ F) 0).le_opNorm₂ (r, 0) (r, 0)
        rwa [hn] at h
    _ ≤ σ * ‖r‖ * ‖r‖ := by gcongr
    _ = _ := by ring

end Time

end NLW
