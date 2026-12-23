module

public import NLW.Acoustic.GraphJoinActualPlateau
public import NLW.Scalar.BackwardProductTests

import Mathlib.Tactic.Linarith

/-! # Cutoff and shift compatibility for graph selection -/

public section

open scoped ContDiff SchwartzMap

namespace NLW

/-- Recover a real Schwartz cutoff from its real part with the compact-support
constructor used by the scheduled correction. -/
theorem realSchwartzCutoff_reconstruction (ψ : 𝓢(Space, ℂ))
    (hψ : ∀ x, (ψ x).im = 0) {χ : Space → ℝ}
    (hχ : ∀ x, χ x = (ψ x).re)
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    (hc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs) = ψ := by
  ext x
  exact Complex.ext (hχ x) (hψ x).symm

/-- The actual outer and input cutoffs of the graph are the same cutoffs
obtained by lifting their real parts in the scheduled correction. -/
theorem RegularGraphTrial.joinGeometry_cutoff_reconstruction
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) :
    let geom := graph.joinGeometry
    let outer := fun x : Space ↦ (geom.ψ x).re
    let input := fun x : Space ↦ (geom.χ₁ x).re
    ∀ (hOuter : ContDiff ℝ ∞ outer) (hOuterC : HasCompactSupport outer)
      (hInput : ContDiff ℝ ∞ input) (hInputC : HasCompactSupport input),
    (hOuterC.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hOuter) = geom.ψ ∧
    (hInputC.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hInput) = geom.χ₁ := by
  intro geom outer input hOuter hOuterC hInput hInputC
  exact ⟨realSchwartzCutoff_reconstruction geom.ψ geom.outer_real (fun _ ↦ rfl) hOuter hOuterC,
    realSchwartzCutoff_reconstruction geom.χ₁ geom.input_real (fun _ ↦ rfl) hInput hInputC⟩

/-- The value of the shifted half-divergence at any point determines its
constant shift. -/
theorem backwardHalfDivergenceShift_eq_iff
    (B : ℝ × Space → Space) (x : ℝ × Space) (b₁ b₂ : ℝ) :
    backwardHalfDivergenceShift B b₁ x = backwardHalfDivergenceShift B b₂ x ↔ b₁ = b₂ := by
  simp only [backwardHalfDivergenceShift, sub_right_inj]

/-- The two shifts agree at a point exactly at zero rate. The scheduled
correction and the finite-branch low adjoint use these opposite shifts
when the backward graph parameter is held fixed. -/
theorem backwardHalfDivergenceShift_eq_neg_iff
    (B : ℝ × Space → Space) (x : ℝ × Space) (b : ℝ) :
    backwardHalfDivergenceShift B b x = backwardHalfDivergenceShift B (-b) x ↔ b = 0 := by
  rw [backwardHalfDivergenceShift_eq_iff]
  constructor
  · intro he
    linarith only [he]
  · rintro rfl
    exact neg_zero.symm

/-- Express the spacetime definition of the half-divergence through the
spatial derivatives used by the temporal estimate. -/
theorem backwardHalfDivergenceShift_eq_spatial_apply
    {B : ℝ × Space → Space} (hB : Differentiable ℝ B)
    (s : ℝ) (x : Space) (b : ℝ) :
    backwardHalfDivergenceShift B b (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2
        - b := by
  have hsum : (∑ i : Fin 3, (fderiv ℝ B (s, x) (0, EuclideanSpace.single i 1)) i) =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hslice : HasFDerivAt (fun y : Space ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ Space) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hB (s, x)).hasFDerivAt.comp x hslice)).fderiv
    rw [EuclideanSpace.basisFun_apply]
    exact (congrArg (fun f : Space →L[ℝ] ℝ ↦ f (EuclideanSpace.single i 1)) hi).symm
  rw [backwardHalfDivergenceShift, hsum]

/-- With the backward rate fixed at `b`, the low coefficient required
by the finite-branch join satisfies the scheduled correction's
half-divergence premise at any point exactly at zero rate. -/
theorem graphJoin_low_shift_compatible_iff
    {B : ℝ × Space → Space} (hB : Differentiable ℝ B)
    (s : ℝ) (x : Space) (b : ℝ) :
    backwardHalfDivergenceShift B (-b) (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2
        - b ↔ b = 0 := by
  rw [← backwardHalfDivergenceShift_eq_spatial_apply hB, eq_comm]
  exact backwardHalfDivergenceShift_eq_neg_iff B (s, x) b

end NLW
