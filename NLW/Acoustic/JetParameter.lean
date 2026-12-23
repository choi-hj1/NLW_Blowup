module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import NLW.Acoustic.ModelEstimate

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Smooth dependence of the acoustic right-hand sides

The scalar jet and parameters are coordinates on a finite product of real normed spaces.
The existing acoustic formulas give jointly smooth maps where their denominators are nonzero.
-/

public section

open scoped ContDiff

namespace NLW

/-- Decode the scalar jet entries in the field order of `ScaledAcousticJet`. -/
@[expose] def ScaledAcousticJet.ofTuple (v : Fin 14 → ℝ) : ScaledAcousticJet where
  R := v 0
  Rκ := v 1
  Ra := v 2
  Ga := v 3
  Gaa := v 4
  G₁ := v 5
  G₂ := v 6
  Gκ₁ := v 7
  Gκ₂ := v 8
  Ga₁ := v 9
  Ga₂ := v 10
  G₁₁ := v 11
  G₁₂ := v 12
  G₂₂ := v 13

/-- Every scalar acoustic jet is represented by a coordinate tuple. -/
theorem ScaledAcousticJet.ofTuple_surjective : Function.Surjective ScaledAcousticJet.ofTuple := by
  intro j
  refine ⟨![j.R, j.Rκ, j.Ra, j.Ga, j.Gaa, j.G₁, j.G₂, j.Gκ₁, j.Gκ₂, j.Ga₁, j.Ga₂,
    j.G₁₁, j.G₁₂, j.G₂₂], ?_⟩
  cases j
  rfl

/-- The scalar jet coordinates followed by `L`, `κ`, `δ`, and `α`, in that order. -/
abbrev AcousticJetParameters := (Fin 14 → ℝ) × ℝ × ℝ × ℝ × ℝ

namespace AcousticJetParameters

/-- The actual scaled acoustic right-hand side evaluated on the parameter tuple. -/
@[expose] noncomputable def scaledRhs (p : AcousticJetParameters) : ℝ :=
  (ScaledAcousticJet.ofTuple p.1).scaledRhs p.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1

/-- The model acoustic right-hand side evaluated on the parameter tuple. -/
@[expose] noncomputable def modelRhs (p : AcousticJetParameters) : ℝ :=
  (ScaledAcousticJet.ofTuple p.1).modelRhs p.2.1 p.2.2.1 p.2.2.2.1

private noncomputable abbrev chart (p : AcousticJetParameters) : ℝ :=
  ScaledAcousticJet.chartDenom p.2.2.2.2 p.2.1 p.2.2.1

private noncomputable abbrev slope (p : AcousticJetParameters) : ℝ :=
  (ScaledAcousticJet.ofTuple p.1).slope p.2.2.2.2

private noncomputable abbrev numerator (p : AcousticJetParameters) : ℝ :=
  (ScaledAcousticJet.ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1

/-- The common nondegenerate domain of the scaled and model formulas. -/
@[expose] def nondegenerateDomain : Set AcousticJetParameters :=
  {p | p.1 0 ≠ 0 ∧
    ScaledAcousticJet.chartDenom p.2.2.2.2 p.2.1 p.2.2.1 ≠ 0 ∧
    (ScaledAcousticJet.ofTuple p.1).slope p.2.2.2.2 ≠ 0 ∧
    (ScaledAcousticJet.ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1 ≠ 0}

private theorem contDiff_chart : ContDiff ℝ ∞ chart := by
  unfold chart ScaledAcousticJet.chartDenom
  fun_prop

private theorem contDiff_slope : ContDiff ℝ ∞ slope := by
  unfold slope ScaledAcousticJet.slope ScaledAcousticJet.ofTuple
  dsimp only
  fun_prop

private theorem contDiffAt_numerator {p : AcousticJetParameters} (hd : chart p ≠ 0) :
    ContDiffAt ℝ ∞ numerator p := by
  have hd' := contDiff_chart.contDiffAt (x := p)
  have hAngular : ContDiffAt ℝ ∞
      (fun q : AcousticJetParameters =>
        ScaledAcousticJet.angularCoeff q.2.2.2.2 q.2.1 q.2.2.1) p := by
    unfold ScaledAcousticJet.angularCoeff
    exact (ContDiffAt.div (by fun_prop) hd' hd).pow 2
  unfold numerator ScaledAcousticJet.numerator ScaledAcousticJet.gradSq ScaledAcousticJet.ofTuple
  dsimp only
  fun_prop

/-- The common nondegenerate domain is open in the product of the scalar coordinates. -/
theorem isOpen_nondegenerateDomain : IsOpen nondegenerateDomain := by
  let U : Set AcousticJetParameters :=
    {p | p.1 0 ≠ 0} ∩ {p | chart p ≠ 0} ∩ {p | slope p ≠ 0}
  have hU : IsOpen U :=
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun contDiff_chart.continuous continuous_const)).inter
      (isOpen_ne_fun contDiff_slope.continuous continuous_const)
  have hN : ContinuousOn numerator U := fun p hp =>
    (contDiffAt_numerator hp.1.2).continuousAt.continuousWithinAt
  have hOpen := hN.isOpen_inter_preimage hU (t := ({0} : Set ℝ)ᶜ) isClosed_singleton.isOpen_compl
  convert hOpen using 1
  ext p
  change (p.1 0 ≠ 0 ∧ chart p ≠ 0 ∧ slope p ≠ 0 ∧ numerator p ≠ 0) ↔
    ((p.1 0 ≠ 0 ∧ chart p ≠ 0) ∧ slope p ≠ 0) ∧ p ∈ numerator ⁻¹' ({0} : Set ℝ)ᶜ
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, and_assoc]

/-- The actual scaled acoustic right-hand side is jointly smooth on the nondegenerate domain. -/
theorem contDiffOn_scaledRhs : ContDiffOn ℝ ∞ scaledRhs nondegenerateDomain := by
  intro p hp
  change p.1 0 ≠ 0 ∧ chart p ≠ 0 ∧ slope p ≠ 0 ∧ numerator p ≠ 0 at hp
  obtain ⟨_, hd, hw, hH⟩ := hp
  have hd' := contDiff_chart.contDiffAt (x := p)
  have hw' := contDiff_slope.contDiffAt (x := p)
  have hH' := contDiffAt_numerator hd
  have h2H : 2 * numerator p ≠ 0 := mul_ne_zero (by norm_num) hH
  have hwSq : slope p ^ 2 ≠ 0 := pow_ne_zero 2 hw
  apply ContDiffAt.contDiffWithinAt
  unfold scaledRhs ScaledAcousticJet.scaledRhs ScaledAcousticJet.numeratorκ
    ScaledAcousticJet.numeratorA ScaledAcousticJet.gradGNumerator ScaledAcousticJet.angularCoeffκ
    ScaledAcousticJet.angularCoeff ScaledAcousticJet.gradSq ScaledAcousticJet.gradGκ
    ScaledAcousticJet.gradGa ScaledAcousticJet.hessGG ScaledAcousticJet.lapG
  dsimp only [ScaledAcousticJet.ofTuple]
  fun_prop (disch := first | assumption | norm_num)

/-- The model right-hand side is jointly smooth on the common nondegenerate domain. -/
theorem contDiffOn_modelRhs : ContDiffOn ℝ ∞ modelRhs nondegenerateDomain := by
  intro p hp
  change p.1 0 ≠ 0 ∧ chart p ≠ 0 ∧ slope p ≠ 0 ∧ numerator p ≠ 0 at hp
  have hR := hp.1
  apply ContDiffAt.contDiffWithinAt
  unfold modelRhs ScaledAcousticJet.modelRhs ScaledAcousticJet.lapG
  dsimp only [ScaledAcousticJet.ofTuple]
  fun_prop (disch := assumption)

/-- At zero scaling parameter any jet with nonzero `R` belongs to the common domain. -/
theorem mem_nondegenerateDomain_zero {v : Fin 14 → ℝ} {L κ δ : ℝ} (hR : v 0 ≠ 0) :
    (v, L, κ, δ, 0) ∈ nondegenerateDomain := by
  refine ⟨hR, ?_, ?_, ?_⟩
  · simpa only [ScaledAcousticJet.chartDenom, zero_mul, sub_zero] using
      (one_ne_zero : (1 : ℝ) ≠ 0)
  · simpa only [ScaledAcousticJet.slope, zero_mul, add_zero] using
      (one_ne_zero : (1 : ℝ) ≠ 0)
  · simpa only [ScaledAcousticJet.numerator, ScaledAcousticJet.ofTuple, zero_mul, sub_zero] using
      mul_ne_zero (two_ne_zero (α := ℝ)) hR

/-- The actual scaled and model formulas agree at zero scaling parameter whenever `R` is nonzero. -/
theorem scaledRhs_zero (v : Fin 14 → ℝ) (L κ δ : ℝ) (hR : v 0 ≠ 0) :
    scaledRhs (v, L, κ, δ, 0) = modelRhs (v, L, κ, δ, 0) :=
  (ScaledAcousticJet.ofTuple v).scaledRhs_zero L κ δ hR

end AcousticJetParameters

end NLW
