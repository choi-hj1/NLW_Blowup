module

public import NLW.Acoustic.VanishCloseLowActualForm
public import NLW.Acoustic.VanishCloseLowActualPosition
public import NLW.Acoustic.VanishCloseLowActualSequence

import all NLW.Acoustic.VanishCloseLowActualAssembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reconstruction of the position component along the sequence

Step 2 of the proof of Lemma 8.11: the measure of the position component is recovered from the two
signed fields by the row `(g, k ℓ) Ψ₀`. This file gives the weights and the test functions of the
four polarizations. The statement for the members of the sequence is
`vanishCloseLowPrelimit_gram_of_data` in `VanishCloseLowActualGramPrelimit`.

* `vanishCloseLowGramWeight`, `vanishCloseLowGramFunction`: the weights and the test functions.
* `VanishCloseLowActualRowCutoff.gramFunction_eq`: on the low window they are the readout of the row.
* `vanishCloseLowAngleSymbol_gram`: the symbol of the test of a polarization.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

/-- The weight of a polarization in the square of the row `ρ` applied to the signed fields. -/
@[expose] def vanishCloseLowGramWeight (ρ : Bool → ℝ × ℝ → ℂ) (j : Fin 4) (x : ℝ × ℝ) : ℝ :=
  (if j = 0 then ‖ρ true x‖ ^ 2 else if j = 1 then ‖ρ false x‖ ^ 2 else 0) +
    2 * (vanishCloseLowCross j * (ρ true x * conj (ρ false x))).re

/-- The function of the fast angle and of the ray state in the test of a polarization. -/
@[expose] def vanishCloseLowGramFunction (ρ : Bool → ℝ × ℝ → ℂ) (f : Ray → ℝ) (j : Fin 4)
    (x : ℝ × Ray) : ℝ :=
  f x.2 * vanishCloseLowGramWeight ρ j (x.1, 2 * Real.pi * x.2 10)

section Function

variable {p : ℕ} {P g χ σ : ℝ → ℝ} {hP : Continuous P} {hg : Continuous g} {ρ : Bool → ℝ × ℝ → ℂ}
  {f : Ray → ℝ}

theorem vanishCloseLowAngleFunction_const (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2 where
  smooth := hf.comp contDiff_snd
  periodic _ _ := rfl
  support _ r hr := image_eq_zero_of_notMem_tsupport fun h ↦
    absurd (hfs h) (not_lt.2 (by simpa only [classTwoThreshold] using hr))

theorem VanishCloseLowActualRowCutoff.angleFunction
    (hR : VanishCloseLowActualRowCutoff p hP hg χ σ ρ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (j : Fin 4) :
    VanishCloseLowAngleFunction (vanishCloseLowGramFunction ρ f j) where
  smooth := by
    have hx : ContDiff ℝ ∞ fun x : ℝ × Ray ↦ (x.1, 2 * Real.pi * x.2 10) := by fun_prop
    have hr (i : Bool) : ContDiff ℝ ∞ (ρ i) := hR.smooth i
    have hw : ContDiff ℝ ∞ (vanishCloseLowGramWeight ρ j) := by
      refine ContDiff.add ?_ (contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul
        ((hr true).mul (Complex.conjCLE.contDiff.comp (hr false))))))
      split_ifs
      · exact (hr true).norm_sq ℝ
      · exact (hr false).norm_sq ℝ
      · exact contDiff_const
    exact (hf.comp contDiff_snd).mul (hw.comp hx)
  periodic a r := by
    simp only [vanishCloseLowGramFunction, vanishCloseLowGramWeight, hR.periodic]
  support a r hr := by
    rw [vanishCloseLowGramFunction, (vanishCloseLowAngleFunction_const hf hfs).support a r hr,
      zero_mul]

/-- On the low window the function is the readout of the row `(g, k ℓ) R₀`. -/
theorem VanishCloseLowActualRowCutoff.gramFunction_eq
    (hR : VanishCloseLowActualRowCutoff p hP hg χ σ ρ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (j : Fin 4)
    (x : Ray × AddCircle (2 * Real.pi)) (hx : 0 ≤ x.1 10) :
    vanishCloseLowGramFunction ρ f j (vanishCloseLowAngle x.2, x.1) =
      vanishCloseLowGramReadout p hP hg f j x := by
  have hzero := (vanishCloseLowAngleFunction_const hf hfs).support 0 x.1
  rcases le_or_gt (1 / 8) (2 * Real.pi * x.1 10) with h | h
  · simp only [vanishCloseLowGramFunction, vanishCloseLowGramReadout, hzero h, zero_mul,
      Complex.ofReal_zero, mul_zero, Complex.zero_re, add_zero, ite_self]
  · have hκ : 2 * Real.pi * x.1 10 ∈ Icc (0 : ℝ) (1 / 8) :=
      ⟨mul_nonneg Real.two_pi_pos.le hx, h.le⟩
    have h₁ := hR.row true (vanishCloseLowAngle x.2) _ hκ
    have h₂ := hR.row false (vanishCloseLowAngle x.2) _ hκ
    simp only [vanishCloseLowActualIndex, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
    have hre (a z : ℂ) (r : ℝ) : (a * ((r : ℂ) * z)).re = r * (a * z).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    simp only [vanishCloseLowGramFunction, vanishCloseLowGramReadout, vanishCloseLowGramWeight, h₁,
      h₂, hre]
    split_ifs <;> ring

/-- The symbol of the test of a polarization, in terms of the matrix `a ρ_i ρ̄_j`. -/
theorem vanishCloseLowAngleSymbol_gram {outer : ℝ} (ho : 0 < outer) (ρ : Bool → ℝ × ℝ → ℂ)
    (f : Ray → ℝ) (phase : ℝ → WeylPhaseAmbient) (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) (j : Fin 4)
    (t : ℝ) (y η : Space) :
    let a := vanishCloseLowAngleSymbol ho (fun x : ℝ × Ray ↦ f x.2) phase A H Θ
    let s : Bool → Bool → Sym := fun i i' t y ξ ↦ a t y ξ *
      ρ i (Θ t, H t * vanishCloseLowActualRoot (A t y) ξ) *
        conj (ρ i' (Θ t, H t * vanishCloseLowActualRoot (A t y) ξ))
    vanishCloseLowAngleSymbol ho (vanishCloseLowGramFunction ρ f j) phase A H Θ t y η =
      (if j = 0 then 1 else 0) * s true true t y η + (if j = 1 then 1 else 0) * s false false t y η +
        vanishCloseLowCross j * s true false t y η +
          conj (vanishCloseLowCross j) * s false true t y η := by
  intro a s
  let κ := H t * vanishCloseLowActualRoot (A t y) η
  have hκ : 2 * Real.pi * ((2 * Real.pi)⁻¹ * κ) = κ := mul_inv_cancel_left₀ Real.two_pi_pos.ne' κ
  have h₁ : vanishCloseLowAngleSymbol ho (vanishCloseLowGramFunction ρ f j) phase A H Θ t y η =
      a t y η * (vanishCloseLowGramWeight ρ j (Θ t, κ) : ℂ) := by
    simp only [a, vanishCloseLowAngleSymbol, vanishCloseLowAngleProfile, vanishCloseLowGramFunction]
    rw [← Complex.ofReal_mul, ← mul_assoc]
    change ((_ * vanishCloseLowGramWeight ρ j (Θ t, 2 * Real.pi * ((2 * Real.pi)⁻¹ * κ)) : ℝ) : ℂ) = _
    rw [hκ]
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + conj z := by
    rw [Complex.add_conj]
  have h₂ : (vanishCloseLowGramWeight ρ j (Θ t, κ) : ℂ) =
      (if j = 0 then 1 else 0) * (ρ true (Θ t, κ) * conj (ρ true (Θ t, κ))) +
      (if j = 1 then 1 else 0) * (ρ false (Θ t, κ) * conj (ρ false (Θ t, κ))) +
      (vanishCloseLowCross j * (ρ true (Θ t, κ) * conj (ρ false (Θ t, κ))) +
        conj (vanishCloseLowCross j * (ρ true (Θ t, κ) * conj (ρ false (Θ t, κ))))) := by
    rw [vanishCloseLowGramWeight, Complex.ofReal_add, hre, ← hsq, ← hsq]
    congr 1
    fin_cases j <;> simp
  rw [h₁, h₂]
  simp only [s, map_mul, Complex.conj_conj]
  change _ = _ * (a t y η * ρ true (Θ t, κ) * conj (ρ true (Θ t, κ))) +
    _ * (a t y η * ρ false (Θ t, κ) * conj (ρ false (Θ t, κ))) +
    _ * (a t y η * ρ true (Θ t, κ) * conj (ρ false (Θ t, κ))) +
    _ * (a t y η * ρ false (Θ t, κ) * conj (ρ true (Θ t, κ)))
  ring

end Function

end NLW
