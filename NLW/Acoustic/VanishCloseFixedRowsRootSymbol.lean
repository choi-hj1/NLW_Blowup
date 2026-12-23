module

public import NLW.Acoustic.VanishCloseFixedRowsTwist
public import NLW.Acoustic.VanishCloseFixedRowsRootProduct

import NLW.Acoustic.VanishCloseFixedRowsFrequency
import NLW.Acoustic.VanishCloseFixedRowsOperators
import NLW.Acoustic.VanishCloseSlotCovProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product symbol with the metric root

Appendix B.4. The product of the symbol `φ Θ(s)` with the root of a close metric in the direction of
the bracket is the symbol `φ Θ(s) s`, up to a remainder given here. Its smallness with the distance
of the metrics and with the scale is proved in `VanishCloseFixedRowsTwist`.

* `fixedRowsRootDefect`: the Fourier coefficients of the difference.
* `fixedRows_product_root`: the double shift integral of the product rule in terms of these symbols.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

variable {outer κ β C : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {Θ : ℝ → ℝ} {A : Space → Space →L[ℝ] Space} {p : WeylPhaseAmbient} {H : ℝ}

/-- The evaluated symbols are jointly measurable in the frequency and the position. -/
theorem measurable_fixedRowsTest (ho : 0 < outer) (hB : Continuous B) {F : WeylTestAmbient → ℝ}
    (hF : Continuous F) (p : WeylPhaseAmbient) (H : ℝ) :
    Measurable (uncurry (fixedRowsTest ho B F p H)) := by
  have hBξ : Measurable fun w : Space × Space ↦ H * Real.sqrt (1 + ⟪w.1, B (p, w.2) w.1⟫_ℝ) := by
    have h : Continuous fun w : Space × Space ↦ B (p, w.2) w.1 :=
      (hB.comp (continuous_const.prodMk continuous_snd)).clm_apply continuous_fst
    exact (continuous_const.mul ((continuous_const.add (continuous_fst.inner h)).sqrt)).measurable
  have hpt : Measurable fun w : Space × Space ↦ fixedRowsPoint B p H w.1 w.2 :=
    measurable_const.prodMk (measurable_snd.prodMk
      ((measurable_fst.norm.inv.smul measurable_fst).prodMk ((hBξ.div (hBξ.const_add 1)).prodMk
        ((hBξ.div_const _).div ((hBξ.div_const _).const_add 1)))))
  have hlow : Continuous fixedRowsLow :=
    continuous_const.sub (graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).1.continuous
  have hcut : Continuous (graphSourceCutoff ho (lt_add_one outer)) :=
    (graph_source_cutoff_spec ho (lt_add_one outer)).1.continuous
  have e : uncurry (fixedRowsTest ho B F p H) = fun w : Space × Space ↦
      ((fixedRowsLow w.1 ^ 2 * (graphSourceCutoff ho (lt_add_one outer) w.2 *
        F (fixedRowsPoint B p H w.1 w.2)) : ℝ) : ℂ) :=
    funext fun w ↦ fixedRowsTest_apply ho B F p H w.1 w.2
  rw [e]
  exact Complex.measurable_ofReal.comp (((hlow.measurable.comp measurable_fst).pow_const 2).mul
    ((hcut.measurable.comp measurable_snd).mul (hF.measurable.comp hpt)))

/-- Partial Fourier transforms of jointly measurable functions are measurable. -/
theorem measurable_fixedRows_fourier {G : Space → Space → ℂ} (hG : Measurable (uncurry G)) :
    Measurable (uncurry fun z ξ ↦ 𝓕 (G ξ) z) := by
  have he : Measurable fun w : (Space × Space) × Space ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪w.2, w.1.1⟫_ℝ) : ℂ) * Complex.I) := by
    have hc : Continuous fun w : (Space × Space) × Space ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪w.2, w.1.1⟫_ℝ) : ℂ) * Complex.I) := by fun_prop
    exact hc.measurable
  have h := ((he.smul (hG.comp ((measurable_fst.snd).prodMk measurable_snd))).stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure Space))).measurable
  have e : (uncurry fun z ξ ↦ 𝓕 (G ξ) z) = fun w : Space × Space ↦ ∫ y,
      Complex.exp ((↑(-2 * Real.pi * ⟪y, w.1⟫_ℝ) : ℂ) * Complex.I) • G w.2 y :=
    funext fun w ↦ Real.fourier_eq' _ _
  rw [e]
  exact h

/-- The root in a measurable direction is jointly measurable. -/
theorem measurable_fixedRowsRoot (hA : Continuous A) {d : Space → Space} (hd : Measurable d) :
    Measurable (uncurry fun ξ y ↦ fixedRowsRoot κ A (d ξ) y) := by
  have h₁ : Continuous fun w : Space × Space ↦ A w.2 w.1 :=
    (hA.comp continuous_snd).clm_apply continuous_fst
  have h₂ : Continuous fun w : Space × Space ↦ vanishCloseQuad (A w.2) w.1 :=
    (h₁.inner continuous_fst).add (continuous_const.sub (continuous_fst.norm.pow 2))
  have h₃ : Measurable fun w : Space × Space ↦ vanishCloseQuad (A w.2) (d w.1) :=
    h₂.measurable.comp ((hd.comp measurable_fst).prodMk measurable_snd)
  exact ((contDiff_fixedRowsFloor κ).continuous.measurable.comp h₃).sqrt

/-- The Fourier coefficients of the change of the symbol when the ratio is replaced by the root of the
metric `A` in the direction of the bracket. -/
@[expose] def fixedRowsRootDefect (ho : 0 < outer) (κ : ℝ)
    (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ) (Θ : ℝ → ℝ)
    (A : Space → Space →L[ℝ] Space) (p : WeylPhaseAmbient) (H : ℝ) (z ξ : Space) : ℂ :=
  𝓕 (fun y ↦ fixedRowsTest ho B (fixedRowsTwist κ b φ Θ) p H ξ y *
    ((fixedRowsRoot κ A (fixedRowsDirection ξ) y -
      fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y : ℝ) : ℂ)) z

theorem measurable_fixedRowsRootDefect (ho : 0 < outer) (hκ : 0 < κ) (hB : Continuous B)
    (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ) (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t)
    (hA : Continuous A) (p : WeylPhaseAmbient) (H : ℝ) :
    Measurable (uncurry (fixedRowsRootDefect ho κ B b φ Θ A p H)) := by
  have h₁ := measurable_fixedRowsRoot (κ := κ) hA continuous_fixedRowsDirection.measurable
  have h₂ := measurable_fixedRowsRoot (κ := κ) (A := fun y ↦ b (p, y))
    (hb.continuous.comp (continuous_const.prodMk continuous_id))
    (d := fun ξ ↦ ‖ξ‖⁻¹ • ξ) (measurable_norm.inv.smul measurable_id)
  exact measurable_fixedRows_fourier ((measurable_fixedRowsTest ho hB
    (contDiff_fixedRowsTwist hκ hb hφ hΘ).continuous p H).mul
      (Complex.measurable_ofReal.comp (h₁.sub h₂)))

section Product

variable (hB : FixedRowsFrame outer κ β B) (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
  (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) (hp : p ∈ weylPhaseTorus) (hH : 0 ≤ H)
  (hA : ContDiff ℝ ∞ A)
include hB hb hφ hΘ hp hH hA

/-- The relation between the symbols on the Fourier side. -/
theorem fixedRowsRootDefect_eq (z ξ : Space) :
    𝓕 (fun y ↦ fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
        ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ)) z =
      fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ fun t ↦ Θ t * t) p H z ξ +
        fixedRowsRootDefect hB.outer_pos κ B b φ Θ A p H z ξ -
          fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H z ξ := by
  have hκ := hB.pos
  have hT := slotCovTest_fixedRowsTest hB.outer_pos hκ hB.smooth (hB.lower p hp)
    (contDiff_fixedRowsTwist hκ hb hφ hΘ) hH
  have hT' := slotCovTest_fixedRowsTest hB.outer_pos hκ hB.smooth (hB.lower p hp)
    (contDiff_fixedRowsTwist (Θ := fun t ↦ Θ t * t) hκ hb hφ
      fun t ht ↦ (hΘ t ht).mul contDiffAt_id) hH
  have hR := contDiff_fixedRowsRoot (n := ⊤) hκ hA (fixedRowsDirection ξ)
  have hbp : ContDiff ℝ ∞ fun y ↦ b (p, y) := hb.comp (contDiff_const.prodMk contDiff_id)
  have hρ := contDiff_fixedRowsRoot (n := ⊤) hκ hbp (‖ξ‖⁻¹ • ξ)
  have hi {G : Space → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) :=
    (Real.fourierIntegral_convergent_iff z).2 (hG.integrable_of_hasCompactSupport hc (μ := volume))
  have h₁ := hi (hT.contDiff ξ).continuous (hT.hasCompactSupport ξ)
  have h₂ := hi (hT'.contDiff ξ).continuous (hT'.hasCompactSupport ξ)
  have h₃ := hi (G := fun y ↦ fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
      ((fixedRowsRoot κ A (fixedRowsDirection ξ) y -
        fixedRowsRoot κ (fun y ↦ b (p, y)) (‖ξ‖⁻¹ • ξ) y : ℝ) : ℂ))
    ((hT.contDiff ξ).continuous.mul (Complex.continuous_ofReal.comp
      (hR.continuous.sub hρ.continuous))) ((hT.hasCompactSupport ξ).mul_right)
  rw [fixedRowsAmplitude, fixedRowsAmplitude, fixedRowsRootDefect, Real.fourier_eq, Real.fourier_eq,
    Real.fourier_eq, Real.fourier_eq, ← integral_add h₂ h₃]
  refine Eq.trans ?_ (integral_sub (h₂.add h₃) h₁)
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, fixedRowsTest_twist]
  push_cast
  ring

/-- Appendix B.4, (B.19): the double shift integral of the product rule is the action of the product
symbol. -/
theorem fixedRows_product_root (hκ₁ : κ ≤ 1) {r : ℝ}
    (hAr : ∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) {C₁ C₂ : ℝ}
    (hq : FixedRowsAmp C₁ (fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H))
    (hs : FixedRowsAmp C₂ (fixedRowsRootShift κ A)) {f : Space → ℂ} (hf : Measurable f) {D : ℝ}
    (hD : ∀ x, ‖f x‖ ≤ D) (x : Space) :
    weylPairIntegral volume volume (fun w ξ ↦
        fixedRowsAmplitude hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H w.1 ξ *
          fixedRowsRootShift κ A w.2 ξ) f x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦
        fixedRowsTest hB.outer_pos B (fixedRowsTwist κ b φ Θ) p H ξ y *
          ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ)) z) f x := by
  have hκ := hB.pos
  have hT := slotCovTest_fixedRowsTest hB.outer_pos hκ hB.smooth (hB.lower p hp)
    (contDiff_fixedRowsTwist hκ hb hφ hΘ) hH
  exact weylPairIntegral_fourier_eq_weylFourierOp_mul
    (b := fun ξ y ↦ ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ))
    hT.contDiff hT.hasCompactSupport
    (fun ξ ↦ Complex.ofRealCLM.contDiff.comp
      ((contDiff_fixedRowsRoot (n := ⊤) hκ hA (fixedRowsDirection ξ)).sub contDiff_const))
    (fun ξ ↦ hasCompactSupport_fixedRows (r := r) fun y hy ↦ by
      rw [fixedRowsRoot_eq_one hκ hκ₁ _ (hAr y hy), sub_self, Complex.ofReal_zero])
    hq.measurable hs.measurable (integrable_fixedRows_decay.const_mul C₁)
    (integrable_fixedRows_decay.const_mul C₂) hq.norm_le hs.norm_le hf hD x

end Product

end NLW
