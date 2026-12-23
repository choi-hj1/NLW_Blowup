module

public import NLW.Acoustic.VanishCloseBandSumGarding
public import NLW.Acoustic.VanishCloseBandSumNarrow

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseTransportBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols on the narrow gaps have vanishing current

Section 8.9, (8.32): the transition terms are bounded by the simultaneous test on the gaps. A real
symbol which is at most a multiple of `∑ ϑ_j² w_j⁻⁴ χ_j²` pairs with the current of the state to a
quantity which tends to zero. The estimate (8.31) is used in this form, without a rate: the symbol
`G_*` in the proof of Lemma 8.14 is at least a multiple of the same sum as a form, and the lower
bound in Lemma B.8(i) applies to `C G_*` plus and minus the current with the symbol.

* `vanishCloseBandSum_posSemidef`: the pointwise positivity.
* `vanishCloseBandSumPairing_combination`: complex combinations of real symbols.

The limit itself is in `VanishCloseBandSumCurrent`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- A real symmetric matrix together with a multiple of the current. -/
@[expose] def vanishCloseCurrentMatrix (a b d e : ℝ) : MatC :=
  !![(a : ℂ), (d : ℂ) - (e / 2 : ℝ) * Complex.I; (d : ℂ) + (e / 2 : ℝ) * Complex.I, (b : ℂ)]

/-- If the real form is at least `s |x|²` with `|e| ≤ 2 s`, the complex matrix is positive semidefinite. -/
theorem vanishCloseBandSum_posSemidef {a b d e s : ℝ}
    (h : ∀ x y : ℝ, s * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * (d * (x * y)) + b * y ^ 2)
    (he : |e| ≤ 2 * s) : (vanishCloseCurrentMatrix a b d e).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vanishCloseCurrentMatrix, Matrix.conjTranspose_apply, sub_eq_add_neg]
  · intro z
    have h₁ := h (z 0).re (z 1).re
    have h₂ := h (z 0).im (z 1).im
    have hq : |(z 0).re * (z 1).im - (z 0).im * (z 1).re| ≤
        ((z 0).re ^ 2 + (z 1).re ^ 2 + ((z 0).im ^ 2 + (z 1).im ^ 2)) / 2 := by
      rw [abs_le]
      constructor
      · nlinarith only [sq_nonneg ((z 0).re + (z 1).im), sq_nonneg ((z 0).im - (z 1).re)]
      · nlinarith only [sq_nonneg ((z 0).re - (z 1).im), sq_nonneg ((z 0).im + (z 1).re)]
    have h₃ : |e * ((z 0).re * (z 1).im - (z 0).im * (z 1).re)| ≤
        s * ((z 0).re ^ 2 + (z 1).re ^ 2 + ((z 0).im ^ 2 + (z 1).im ^ 2)) := by
      rw [abs_mul]
      refine (mul_le_mul he hq (abs_nonneg _) ((abs_nonneg e).trans he)).trans_eq ?_
      ring
    have h₄ := (abs_le.mp h₃)
    rw [Complex.nonneg_iff]
    simp only [vanishCloseCurrentMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor
    · nlinarith only [h₁, h₂, h₄.1, h₄.2]
    · ring

/-- Complex constants come out of the amplitudes. -/
private theorem amplitude_const_mul (c : ℂ) (g : Space → Space → ℂ) (z ξ : Space) :
    highSignedShiftAmplitude 0 (fun y ξ ↦ c * g y ξ) z ξ = c * highSignedShiftAmplitude 0 g z ξ := by
  have hw : windowSpatialFourier (fun y ξ ↦ c * g y ξ) ((2 * Real.pi : ℝ)⁻¹ • z) ξ =
      c * windowSpatialFourier g ((2 * Real.pi : ℝ)⁻¹ • z) ξ := by
    unfold windowSpatialFourier
    simp only [Real.fourier_eq', smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, hw, Pi.zero_apply, Complex.real_smul]
  split_ifs <;> ring

/-- Complex combinations of real symbols in the pairings. -/
theorem vanishCloseBandSumPairing_combination {f g : PT → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (a b : ℂ)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT)
    (hv : MemLp v 2 MFT) :
    let q := fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ a * (f (t, y, ξ) : ℂ) + b * (g (t, y, ξ) : ℂ))
    Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod νs MFT) ∧
      graphJoinMidpointPairing νs q u v = a * Pair f u v + b * Pair g u v := by
  intro q
  have hF : ContDiff ℝ ∞ (fun p ↦ a * (f p : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)
  have hG : ContDiff ℝ ∞ (fun p ↦ b * (g p : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg)
  have hFc : HasCompactSupport (fun p ↦ a * (f p : ℂ)) :=
    (hfc.comp_left (g := fun x : ℝ ↦ a * (x : ℂ)) (by simp))
  have hGc : HasCompactSupport (fun p ↦ b * (g p : ℂ)) :=
    (hgc.comp_left (g := fun x : ℝ ↦ b * (x : ℂ)) (by simp))
  have hq : q = fun t z ξ ↦ a * Amp f t z ξ + b * Amp g t z ξ := by
    have h := GraphJoinFailureSequence.symbolAmplitude_add hF hFc hG hGc
    funext t z ξ
    have h' := congrFun (congrFun (congrFun h t) z) ξ
    refine h'.trans ?_
    exact congrArg₂ (· + ·) (amplitude_const_mul a (fun y ξ ↦ (f (t, y, ξ) : ℂ)) z ξ)
      (amplitude_const_mul b (fun y ξ ↦ (g (t, y, ξ) : ℂ)) z ξ)
  have hi₁ := integrable_vanishCloseBandSum hf hfc hum hvm hu hv
  have hi₂ := integrable_vanishCloseBandSum hg hgc hum hvm hu hv
  have hk : highPhysicalMidpointKernel id q u v = fun p ↦
      a * highPhysicalMidpointKernel id (Amp f) u v p +
        b * highPhysicalMidpointKernel id (Amp g) u v p := by
    funext p
    simp only [hq, highPhysicalMidpointKernel]
    ring
  refine ⟨hk ▸ (hi₁.const_mul a).add (hi₂.const_mul b), ?_⟩
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  rw [hk, integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul, integral_const_mul]

/-- The jets of a complex combination of raw symbols as a function of the position and the
covector in the Euclidean norm. -/
private theorem combination_jets {f g : Raw → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B : ℝ} (hA : ∀ i ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ B) (a b : ℂ) :
    ContDiff ℝ 10 (fun w : Space × Space ↦ a * (f (w.1, WithLp.ofLp w.2) : ℂ) +
        b * (g (w.1, WithLp.ofLp w.2) : ℂ)) ∧
      ∀ i ≤ 10, ∀ w, ‖iteratedFDeriv ℝ i (fun w : Space × Space ↦
        a * (f (w.1, WithLp.ofLp w.2) : ℂ) + b * (g (w.1, WithLp.ofLp w.2) : ℂ)) w‖ ≤
          ‖a‖ * A + ‖b‖ * B := by
  let L : Space × Space →L[ℝ] Raw := (ContinuousLinearMap.fst ℝ Space Space).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ Space Space))
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun w ↦ by
    have hz : ‖WithLp.ofLp w.2‖ ≤ ‖w.2‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le w.2 i
    rw [one_mul]
    exact max_le (norm_fst_le w) (hz.trans (norm_snd_le w))
  let M (c : ℂ) : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ c)
  have hM (c : ℂ) : ‖M c‖ ≤ ‖c‖ := (ContinuousLinearMap.norm_toSpanSingleton c).le
  have one {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ}
      (hA : ∀ i ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (c : ℂ) :
      ContDiff ℝ ∞ (fun w : Space × Space ↦ c * (f (w.1, WithLp.ofLp w.2) : ℂ)) ∧
        ∀ i ≤ 10, ∀ w, ‖iteratedFDeriv ℝ i (fun w : Space × Space ↦
          c * (f (w.1, WithLp.ofLp w.2) : ℂ)) w‖ ≤ ‖c‖ * A := by
    have he : (fun w : Space × Space ↦ c * (f (w.1, WithLp.ofLp w.2) : ℂ)) = M c ∘ (f ∘ L) := by
      funext w
      change _ = (f (w.1, WithLp.ofLp w.2)) • c
      rw [Complex.real_smul, mul_comm]
    have hfL : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
    rw [he]
    refine ⟨(M c).contDiff.comp hfL, fun i hi w ↦ ?_⟩
    have h₁ := (M c).norm_iteratedFDeriv_comp_left (f := f ∘ L) (x := w) (n := i) hfL.contDiffAt
      (by simp : (i : ℕ∞ω) ≤ ∞)
    have h₂ : ‖iteratedFDeriv ℝ i (f ∘ L) w‖ ≤ A := by
      rw [L.iteratedFDeriv_comp_right (n := ∞) hf w (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
        (hA i hi _)
    exact h₁.trans (mul_le_mul (hM c) h₂ (norm_nonneg _) (norm_nonneg _))
  obtain ⟨f₁, f₂⟩ := one hf hA a
  obtain ⟨g₁, g₂⟩ := one hg hB b
  refine ⟨(f₁.add g₁).of_le (by simp), fun i hi w ↦ ?_⟩
  have h₁ := f₁.contDiffAt (x := w) |>.of_le (by simp : (i : ℕ∞ω) ≤ ∞)
  have h₂ := g₁.contDiffAt (x := w) |>.of_le (by simp : (i : ℕ∞ω) ≤ ∞)
  rw [fun_iteratedFDeriv_add_apply h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add (f₂ i hi w) (g₂ i hi w))

end NLW
