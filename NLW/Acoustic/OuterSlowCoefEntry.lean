module

public import NLW.Acoustic.OuterSlowCoefDiff
public import NLW.Acoustic.OuterSlowFlatWords
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient words of the flat geometry

(6.9) (Section 6.3) on the slow disks. For the flat geometry and `α = 0` the words of the outgoing
coefficients at a point are the words of the numbers `A = 1 / R - κ`, `c = R_κ / R²` and of the
residual of the model equation, times fixed matrices, plus constant matrices for the empty word. The
rotation frame is assumed orthonormal.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "L'" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "Coef" => Mat × (L' → Mat) × Mat × Vec
local notation "ω" => mixedWordWeight

/-- The time coefficient `1 / R - κ` read from a background. -/
@[expose] noncomputable def outerSlowTimeEntry (b : Bg) : ℝ := 1 / b.2.1.1.1 - b.1.1.1.2

/-- The reaction coefficient `R_κ / R²` read from a background. -/
@[expose] noncomputable def outerSlowReactionEntry (b : Bg) : ℝ := b.2.1.2 0 / b.2.1.1.1 ^ 2

/-- The residual of the model equation read from a background. -/
@[expose] noncomputable def outerSlowModelEntry (L : ℝ) (b : Bg) : ℝ :=
  b.2.1.2 1 - outerSlowTimeEntry b * b.2.1.2 0 + (b.2.1.2 7 + b.2.1.2 9) / 2 + 2 * L

/-- The orthonormality of the two tangent rows and the unit kernel row of a background. -/
@[expose] def OuterSlowFrame (b : Bg) : Prop :=
  (Matrix.of b.1.1.2.2).transpose * Matrix.of b.1.1.2.2 +
    Matrix.vecMulVec (shiftedRotationKernel b.1.2.2.2) (shiftedRotationKernel b.1.2.2.2) = 1

/-- The fluxes along the five generators are affine in `A`. -/
theorem outerSlowGeneratorFlux_eq (Ω : ℝ × ℝ) (ε A : ℝ) :
    finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε A) =
      finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε 0) +
        A • finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) := by
  funext j
  change _ = finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε 0) j +
    A • finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) j
  rcases j with j | j
  · refine Fin.cases ?_ (fun j => ?_) j
    · change Ω.1 • outerSlowFluxMatrix ε A 0 = Ω.1 • outerSlowFluxMatrix ε 0 0 +
        A • Ω.1 • outerSlowFluxSlope ε 0
      rw [outerSlowFluxMatrix_eq, smul_add, smul_comm Ω.1 A]
    · change Ω.2 • outerSlowFluxMatrix ε A 0 = Ω.2 • outerSlowFluxMatrix ε 0 0 +
        A • Ω.2 • outerSlowFluxSlope ε 0
      rw [outerSlowFluxMatrix_eq, smul_add, smul_comm Ω.2 A]
  · exact outerSlowFluxMatrix_eq ε A j.succ

theorem norm_outerSlowGeneratorSlope_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (Ω : ℝ × ℝ) (j : L') :
    ‖finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) j‖ ≤ (1 + ‖Ω‖) * ε ^ 3 := by
  have h₀ : 0 ≤ ε ^ 3 := pow_nonneg hε 3
  have hΩ := norm_nonneg Ω
  have h (r : ℝ) (hr : |r| ≤ ‖Ω‖) : ‖r • outerSlowFluxSlope ε 0‖ ≤ (1 + ‖Ω‖) * ε ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hr.trans (by linarith only)) (norm_outerSlowFluxSlope_le hε hε₁ 0)
      (norm_nonneg _) (by positivity)
  rcases j with j | j
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact h Ω.1 (norm_fst_le Ω)
    · exact h Ω.2 (norm_snd_le Ω)
  · refine (norm_outerSlowFluxSlope_le hε hε₁ j.succ).trans ?_
    exact le_mul_of_one_le_left h₀ (by linarith only [hΩ])

/-- The rotation fluxes over the flat graph are at most `(2 ε)⁻¹`, for every `A`. -/
theorem norm_outerSlowRotationFlux_le {ε : ℝ} (hε : 0 < ε) (A : ℝ) {Ω : ℝ × ℝ} (j : Fin 3) :
    ‖finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε A) (.inr j)‖ ≤ (2 * ε)⁻¹ := by
  have h₀ : 0 ≤ (2 * ε)⁻¹ := by positivity
  have h₁ : |-(2 * ε)⁻¹| ≤ (2 * ε)⁻¹ := by rw [abs_neg, abs_of_nonneg h₀]
  have h₂ : |(0 : ℝ)| ≤ (2 * ε)⁻¹ := by rwa [abs_zero]
  change ‖outerSlowFluxMatrix ε A j.succ‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i => (pi_norm_le_iff_of_nonneg h₀).mpr fun k => ?_
  fin_cases j <;> fin_cases i <;> fin_cases k <;> first | exact h₁ | exact h₂

/-- The coefficients for the flat geometry and `α = 0` are affine in the three entries. -/
private theorem flat_affine {ε : ℝ} (hε : ε ≠ 0) (L : ℝ) (Ω : ℝ × ℝ) {b : Bg}
    (hX : OuterSlowFrame b) (hR : b.2.1.1.1 ≠ 0) :
    outerExactCoefficients .outgoing ε 0 L 0 0 Ω (outerSlowFlatten b, 0) =
      ((outerSlowMassMatrix ε 0, finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε 0),
          outerSlowReactionMatrix ε 0, (0 : Vec)) : Coef) +
        outerSlowTimeEntry b • ((outerSlowMassSlope ε,
          finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε), 0, 0) : Coef) +
        (0 + outerSlowReactionEntry b • ((0, 0, outerSlowReactionSlope ε, 0) : Coef)) +
        (0 + outerSlowModelEntry L b • ((0, 0, 0, Pi.single 1 (-1)) : Coef)) := by
  have hR' : (outerSlowFlatten b).2.1.1.1 ≠ 0 := by
    rw [outerSlowFlatten_snd]
    exact hR
  obtain ⟨h₁, h₂, h₃, h₄⟩ := outerSlow_coefficients_flat hε L Ω (outerSlowFlatGeometry_flatten hX) hR'
  simp only [outerSlowFlatten_snd, outerSlowFlatten_height] at h₁ h₂ h₃ h₄
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · refine h₁.trans ((outerSlowMassMatrix_eq _ _).trans ?_)
    simp [outerSlowTimeEntry]
  · refine h₂.trans ((outerSlowGeneratorFlux_eq _ _ _).trans ?_)
    simp [outerSlowTimeEntry]
  · refine h₃.trans ((outerSlowReactionMatrix_eq _ _).trans ?_)
    simp [outerSlowReactionEntry]
  · refine h₄.trans ?_
    funext i
    by_cases hi : i = 1
    · subst hi
      simp [outerSlowModelEntry, outerSlowTimeEntry]
    · simp [Pi.single_eq_of_ne hi]

/-- The coefficient words for the flat geometry and `α = 0`, from the words of the three
entries. -/
theorem outerSlow_flat_words {ε : ℝ} (hε : ε ≠ 0) (L J : ℝ) (Ω : ℝ × ℝ) {F : ℝ × E → Bg}
    (hF : ContDiff ℝ ∞ F) (hX : ∀ z, OuterSlowFrame (F z)) {e : ℝ × E}
    (hR : (F e).2.1.1.1 ≠ 0)
    (hΦ : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε 0 L 0 0 Ω)
      (outerSlowFlatten (F z), 0)) (w : List MixedLetter) :
    let V := outerExactPointWord .outgoing ε 0 L Ω
      (outerSlowFlatWord fun p ↦ dampingAmbientWord J F p e) w
    let A := dampingAmbientWord J (fun z ↦ outerSlowTimeEntry (F z)) w e
    let c := dampingAmbientWord J (fun z ↦ outerSlowReactionEntry (F z)) w e
    let r := dampingAmbientWord J (fun z ↦ outerSlowModelEntry L (F z)) w e
    V.1 = (if w = [] then outerSlowMassMatrix ε 0 else 0) + A • outerSlowMassSlope ε ∧
      V.2.1 = (if w = [] then finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε 0) else 0) +
        A • finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) ∧
      V.2.2.1 = (if w = [] then outerSlowReactionMatrix ε 0 else 0) +
        c • outerSlowReactionSlope ε ∧
      V.2.2.2 = r • Pi.single 1 (-1) := by
  intro V A c r
  suffices h : V = (if w = [] then ((outerSlowMassMatrix ε 0,
      finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε 0),
      outerSlowReactionMatrix ε 0, (0 : Vec)) : Coef) else 0) +
      A • ((outerSlowMassSlope ε, finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε), 0, 0) : Coef) +
      c • ((0, 0, outerSlowReactionSlope ε, 0) : Coef) +
      r • ((0, 0, 0, Pi.single 1 (-1)) : Coef) by
    rw [h]
    by_cases hw : w = [] <;> simp [hw]
  have hR₀ : ContDiff ℝ ∞ (fun z ↦ (F z).2.1.1.1) := hF.snd.fst.fst.fst
  have hH (i : Fin 10) : ContDiff ℝ ∞ (fun z ↦ (F z).2.1.2 i) := contDiff_pi.mp hF.snd.fst.snd i
  have hκ : ContDiff ℝ ∞ (fun z ↦ (F z).1.1.1.2) := hF.fst.fst.fst.snd
  have hne : ∀ᶠ z in 𝓝 e, (F z).2.1.1.1 ≠ 0 := hR₀.continuous.continuousAt.eventually_ne hR
  have hA {z : ℝ × E} (hz : (F z).2.1.1.1 ≠ 0) :
      ContDiffAt ℝ ∞ (fun z ↦ outerSlowTimeEntry (F z)) z :=
    (contDiffAt_const.div hR₀.contDiffAt hz).sub hκ.contDiffAt
  have hc {z : ℝ × E} (hz : (F z).2.1.1.1 ≠ 0) :
      ContDiffAt ℝ ∞ (fun z ↦ outerSlowReactionEntry (F z)) z :=
    (hH 0).contDiffAt.div (hR₀.contDiffAt.pow 2) (pow_ne_zero 2 hz)
  have hr {z : ℝ × E} (hz : (F z).2.1.1.1 ≠ 0) :
      ContDiffAt ℝ ∞ (fun z ↦ outerSlowModelEntry L (F z)) z :=
    (((hH 1).contDiffAt.sub ((hA hz).mul (hH 0).contDiffAt)).add
      (((hH 7).contDiffAt.add (hH 9).contDiffAt).div_const 2)).add contDiffAt_const
  dsimp only [A, c, r]
  rw [← outerSlowWord_affine₃ (hne.mono fun z hz ↦ hA hz) (hne.mono fun z hz ↦ hc hz)
    (hne.mono fun z hz ↦ hr hz)]
  have hflat : ContDiff ℝ ∞ (fun z ↦ outerSlowFlatten (F z)) :=
    contDiff_outerSlowFlatten.comp hF
  let ι : Bg →L[ℝ] FiniteAcousticPoint := ContinuousLinearMap.inl ℝ Bg Vec
  have hin : ContDiff ℝ ∞ (fun z ↦ ((outerSlowFlatten (F z), (0 : Vec)) : FiniteAcousticPoint)) :=
    hflat.prodMk contDiff_const
  have h₁ := outerSlowWord_comp (J := J) (f := outerExactCoefficients .outgoing ε 0 L 0 0 Ω)
    (F := fun z ↦ (outerSlowFlatten (F z), (0 : Vec))) (q := e)
    (hΦ.mono fun z hz ↦ ⟨hin.contDiffAt, hz⟩) w
  have h₂ (p : List MixedLetter) : dampingAmbientWord J
      (fun z ↦ ((outerSlowFlatten (F z), (0 : Vec)) : FiniteAcousticPoint)) p e =
        (outerSlowFlatWord (fun p ↦ dampingAmbientWord J F p e) p, 0) := by
    refine (congrFun (outerExactWord_clm (J := J) ι hflat p) e).trans ?_
    rw [outerSlowWord_flatten hF]
    rfl
  simp only [h₂] at h₁
  refine h₁.symm.trans (outerExactWord_congr ?_ w).eq_of_nhds
  filter_upwards [hne] with z hz using flat_affine hε L Ω (hX z) hz

end NLW
