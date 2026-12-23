module

public import NLW.Acoustic.SeedChirpEstimate
import NLW.Acoustic.ShiftedInteriorEndpointBudget
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The first variation of the scaled residual

Proof of Lemma 6.2 on the outer interval: the expression is affine in the second derivatives of `G`
with rational coefficients in the first ones. The derivative in the first jet, with the second jet
fixed, is averaged on the trial segment. This module contains the explicit formula of the
derivative, and the formula of the scaled residual with its denominators
(`acousticOuterResidual_eq`). The principal part is in `SeedTrialOpOuter`.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

open ScaledAcousticJet

/-- The variation of the Lorentz numerator `ℋ` in the first jet. -/
@[expose] noncomputable def seedTrialOpNumeratorVar (α L κ : ℝ)
    (p q : AcousticOuterFirstJet) : ℝ :=
  2 * q.1 - α * (2 * κ * (p.1 * q.1)) -
    α * (angularCoeff α L κ * (2 * (p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2)))

/-- The variation of the radial derivative of the numerator, second jet fixed. -/
@[expose] noncomputable def seedTrialOpNumeratorRadialVar (α L κ : ℝ)
    (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : ℝ :=
  -(α * (2 * (p.1 * q.1) + 2 * κ * (q.1 * H 0) +
    angularCoeffκ α L κ * (2 * (p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2)) +
      2 * angularCoeff α L κ * (q.2.2.1 * H 3 + q.2.2.2 * H 4)))

/-- The variation of the time derivative of the numerator, second jet fixed. -/
@[expose] noncomputable def seedTrialOpNumeratorTimeVar (α L κ : ℝ)
    (q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : ℝ :=
  -(α * (2 * κ * (q.1 * H 1) +
    2 * angularCoeff α L κ * (q.2.2.1 * H 5 + q.2.2.2 * H 6)))

/-- The variation of the angular contraction of the gradients of `G` and of the
numerator, second jet fixed. -/
@[expose] noncomputable def seedTrialOpGradNumeratorVar (α L κ : ℝ)
    (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : ℝ :=
  4 * (q.2.2.1 * H 3 + q.2.2.2 * H 4) -
    α * (4 * κ * (q.1 * (p.2.2.1 * H 3 + p.2.2.2 * H 4) +
        p.1 * (q.2.2.1 * H 3 + q.2.2.2 * H 4)) +
      2 * angularCoeff α L κ * (q.2.2.1 * (H 7 * p.2.2.1 + H 8 * p.2.2.2) +
        p.2.2.1 * (H 7 * q.2.2.1 + H 8 * q.2.2.2) +
        q.2.2.2 * (H 8 * p.2.2.1 + H 9 * p.2.2.2) +
        p.2.2.2 * (H 8 * q.2.2.1 + H 9 * q.2.2.2)))

/-- The first variation of the scaled residual in the first jet, with the second
jet `H` fixed. -/
@[expose] noncomputable def seedTrialOpOuterVar (α L κ δ : ℝ)
    (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : ℝ :=
  let j := acousticOuterJet p H
  let N := acousticOuterNumerator α L κ p
  let w := acousticOuterSlope α p
  let dN := seedTrialOpNumeratorVar α L κ p q
  (α - 2 * α * L * κ / chartDenom α L κ) * q.1 +
    α * κ * q.1 * (j.numeratorκ α L κ / N) -
    (1 - α * κ * p.1) * ((seedTrialOpNumeratorRadialVar α L κ p q H * N -
      j.numeratorκ α L κ * dN) / N ^ 2) +
    α * angularCoeff α L κ / 2 * ((seedTrialOpGradNumeratorVar α L κ p q H * N -
      j.gradGNumerator α L κ * dN) / N ^ 2) +
    (1 + 2 * α) / 2 * ((seedTrialOpNumeratorTimeVar α L κ q H * w -
        j.numeratorA α L κ * (α * q.2.1)) / w ^ 2 -
      α * H 2 * ((dN * w ^ 2 - N * (2 * w * (α * q.2.1))) / (w ^ 2) ^ 2) +
      δ * ((dN * w - N * (α * q.2.1)) / w ^ 2))

/-- The scaled residual with its denominators written through the first jet. -/
theorem acousticOuterResidual_eq (α L κ δ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    acousticOuterResidual α L κ δ p H =
      κ * H 0 + angularCoeff α L κ / 2 * (H 7 + H 9) + 2 * L / chartDenom α L κ +
        (α - 2 * α * L * κ / chartDenom α L κ) * p.1 -
        (1 - α * κ * p.1) *
          ((acousticOuterJet p H).numeratorκ α L κ / acousticOuterNumerator α L κ p) +
        α * angularCoeff α L κ / 2 *
          ((acousticOuterJet p H).gradGNumerator α L κ / acousticOuterNumerator α L κ p) +
        (1 + 2 * α) / 2 *
          ((acousticOuterJet p H).numeratorA α L κ / acousticOuterSlope α p -
            α * H 2 * (acousticOuterNumerator α L κ p / acousticOuterSlope α p ^ 2) +
            δ * (acousticOuterNumerator α L κ p / acousticOuterSlope α p)) := by
  have hN : (acousticOuterJet p H).numerator α L κ = acousticOuterNumerator α L κ p := rfl
  have hw : (acousticOuterJet p H).slope α = acousticOuterSlope α p := rfl
  simp only [acousticOuterResidual, scaledRhs, lapG, hN, hw, div_eq_mul_inv, mul_inv]
  simp only [acousticOuterJet]
  ring

private theorem hasDerivAt_line (a b t : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a

section

variable {α L κ : ℝ} (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)

private theorem hasDerivAt_numerator :
    HasDerivAt (fun s : ℝ => acousticOuterNumerator α L κ (p + s • q))
      (seedTrialOpNumeratorVar α L κ p q) 0 := by
  have hR := hasDerivAt_line p.1 q.1 0
  have h1 := hasDerivAt_line p.2.2.1 q.2.2.1 0
  have h2 := hasDerivAt_line p.2.2.2 q.2.2.2 0
  have h := ((hR.const_mul 2).fun_sub ((hR.fun_mul hR).const_mul (α * κ))).fun_sub
    (((h1.fun_mul h1).fun_add (h2.fun_mul h2)).const_mul (α * angularCoeff α L κ))
  convert h using 1
  · funext s
    simp only [acousticOuterNumerator, numerator, gradSq, acousticOuterJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [seedTrialOpNumeratorVar]
    ring

private theorem hasDerivAt_slope :
    HasDerivAt (fun s : ℝ => acousticOuterSlope α (p + s • q)) (α * q.2.1) 0 :=
  ((hasDerivAt_line p.2.1 q.2.1 0).const_mul α).const_add 1

private theorem hasDerivAt_numeratorRadial :
    HasDerivAt (fun s : ℝ => (acousticOuterJet (p + s • q) H).numeratorκ α L κ)
      (seedTrialOpNumeratorRadialVar α L κ p q H) 0 := by
  have hR := hasDerivAt_line p.1 q.1 0
  have h1 := hasDerivAt_line p.2.2.1 q.2.2.1 0
  have h2 := hasDerivAt_line p.2.2.2 q.2.2.2 0
  have h := ((((hR.fun_mul hR).fun_add (hR.mul_const (2 * κ * H 0))).fun_add
    (((h1.fun_mul h1).fun_add (h2.fun_mul h2)).const_mul (angularCoeffκ α L κ))).fun_add
    (((h1.mul_const (H 3)).fun_add (h2.mul_const (H 4))).const_mul
      (2 * angularCoeff α L κ))).const_mul α |>.const_sub (2 * H 0)
  convert h using 1
  · funext s
    simp only [numeratorκ, gradSq, gradGκ, acousticOuterJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [seedTrialOpNumeratorRadialVar]
    ring

private theorem hasDerivAt_numeratorTime :
    HasDerivAt (fun s : ℝ => (acousticOuterJet (p + s • q) H).numeratorA α L κ)
      (seedTrialOpNumeratorTimeVar α L κ q H) 0 := by
  have hR := hasDerivAt_line p.1 q.1 0
  have h1 := hasDerivAt_line p.2.2.1 q.2.2.1 0
  have h2 := hasDerivAt_line p.2.2.2 q.2.2.2 0
  have h := ((hR.mul_const (2 * κ * H 1)).fun_add
    (((h1.mul_const (H 5)).fun_add (h2.mul_const (H 6))).const_mul
      (2 * angularCoeff α L κ))).const_mul α |>.const_sub (2 * H 1)
  convert h using 1
  · funext s
    simp only [numeratorA, gradGa, acousticOuterJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [seedTrialOpNumeratorTimeVar]
    ring

private theorem hasDerivAt_gradNumerator :
    HasDerivAt (fun s : ℝ => (acousticOuterJet (p + s • q) H).gradGNumerator α L κ)
      (seedTrialOpGradNumeratorVar α L κ p q H) 0 := by
  have hR := hasDerivAt_line p.1 q.1 0
  have h1 := hasDerivAt_line p.2.2.1 q.2.2.1 0
  have h2 := hasDerivAt_line p.2.2.2 q.2.2.2 0
  have hg := (h1.mul_const (H 3)).fun_add (h2.mul_const (H 4))
  have hh := (h1.fun_mul ((h1.const_mul (H 7)).fun_add (h2.const_mul (H 8)))).fun_add
    (h2.fun_mul ((h1.const_mul (H 8)).fun_add (h2.const_mul (H 9))))
  have h := (hg.const_mul 4).fun_sub
    ((((hR.fun_mul hg).const_mul (4 * κ)).fun_add
      (hh.const_mul (2 * angularCoeff α L κ))).const_mul α)
  convert h using 1
  · funext s
    simp only [gradGNumerator, gradGκ, hessGG, acousticOuterJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [seedTrialOpGradNumeratorVar]
    ring

/-- The scaled residual along a line of first jets. -/
theorem hasDerivAt_acousticOuterResidual_line (δ : ℝ)
    (hN : acousticOuterNumerator α L κ p ≠ 0) (hw : acousticOuterSlope α p ≠ 0) :
    HasDerivAt (fun s : ℝ => acousticOuterResidual α L κ δ (p + s • q) H)
      (seedTrialOpOuterVar α L κ δ p q H) 0 := by
  have h0 : p + (0 : ℝ) • q = p := by rw [zero_smul, add_zero]
  have hR := hasDerivAt_line p.1 q.1 0
  have dN := hasDerivAt_numerator (α := α) (L := L) (κ := κ) p q
  have dw := hasDerivAt_slope (α := α) p q
  have hN' : acousticOuterNumerator α L κ (p + (0 : ℝ) • q) ≠ 0 := h0.symm ▸ hN
  have hw' : acousticOuterSlope α (p + (0 : ℝ) • q) ≠ 0 := h0.symm ▸ hw
  have hw2 : acousticOuterSlope α (p + (0 : ℝ) • q) ^ 2 ≠ 0 := pow_ne_zero 2 hw'
  have e1 := (hasDerivAt_numeratorRadial (α := α) (L := L) (κ := κ) p q H).fun_div dN hN'
  have e2 := (hasDerivAt_gradNumerator (α := α) (L := L) (κ := κ) p q H).fun_div dN hN'
  have e3 := (hasDerivAt_numeratorTime (α := α) (L := L) (κ := κ) p q H).fun_div dw hw'
  have e4 := dN.fun_div (dw.fun_pow 2) hw2
  have e5 := dN.fun_div dw hw'
  have h := (((((hR.const_mul (α - 2 * α * L * κ / chartDenom α L κ)).const_add
    (κ * H 0 + angularCoeff α L κ / 2 * (H 7 + H 9) + 2 * L / chartDenom α L κ)).fun_sub
    (((hR.const_mul (α * κ)).const_sub 1).fun_mul e1)).fun_add
    (e2.const_mul (α * angularCoeff α L κ / 2)))).fun_add
    (((e3.fun_sub (e4.const_mul (α * H 2))).fun_add (e5.const_mul δ)).const_mul
      ((1 + 2 * α) / 2))
  convert h using 1
  · funext s
    rw [acousticOuterResidual_eq]
    rfl
  · simp only [seedTrialOpOuterVar, h0, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

end

/-- The derivative averaged in the outer trial operator is the explicit first
variation. -/
theorem fderiv_acousticOuterResidual_eq_seedTrialOpOuterVar {α L κ : ℝ}
    (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (hz : (κ, p) ∈ outerSeedChirpDomain α L) :
    fderiv ℝ (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H)
      (κ, p) (0, q) = seedTrialOpOuterVar α L κ 0 p q H := by
  have hd : DifferentiableAt ℝ
      (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H) (κ, p) := by
    have h : ContDiffOn ℝ ∞
        (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H)
        (outerSeedChirpDomain α L) :=
      (contDiffOn_acoustic_outer_seed_residual α L).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, trivial⟩
    exact (h.contDiffAt ((isOpen_outerSeedChirpDomain α L).mem_nhds hz)).differentiableAt (by simp)
  have h0 : ((κ, p) : ℝ × AcousticOuterFirstJet) + (0 : ℝ) • (0, q) = (κ, p) := by
    rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ => ((κ, p) : ℝ × AcousticOuterFirstJet) + s • (0, q))
      (0, q) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((0, q) : ℝ × AcousticOuterFirstJet)).const_add (κ, p)
  have hd' := (h0.symm ▸ hd : DifferentiableAt ℝ
    (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H)
    ((κ, p) + (0 : ℝ) • (0, q)))
  have h := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  rw [h0] at h
  refine h.unique ?_
  have he := hasDerivAt_acousticOuterResidual_line p q H 0 hz.2.1 hz.2.2
  convert he using 1
  funext s
  simp

end NLW
