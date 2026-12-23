module

public import NLW.Acoustic.VanishCloseLowActualProduct

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseLowActualCompose
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols of the low rows with uniform jets

Lemma 8.7. The symbols of the low rows are smooth in the position and the frequency, do not depend
on the position outside a compact set, and have fourteen joint jets bounded by `⟨ξ⟩ ^ j` after the
frequency is scaled by `⟨ξ⟩`. Their amplitudes over the common shift measure are of order `j`.

* `VanishCloseLowActualSymbol`: the class of symbols.
* `vanishCloseLowActualAmp`: the amplitude, with the value at a fixed exterior point as the atom.
* `exists_lowActual_family`: uniform bounds of the amplitudes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

/-- A family of smooth symbols, constant in the position outside `K`, whose jets in the position and
the scaled frequency are bounded by `C ⟨ξ⟩ ^ j` through order fourteen. -/
structure VanishCloseLowActualSymbol (K : Set Space) (y₀ : Space) (j C : ℝ)
    (s : ℝ → Space → Space → ℂ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (uncurry (s t))
  measurable : Measurable fun p : ℝ × Space × Space ↦ s p.1 p.2.1 p.2.2
  exterior : ∀ t, ∀ y ∉ K, s t y = s t y₀
  jets : ∀ t, ∀ n ≤ 14, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s t x.1 (J ξ • x.2))
    (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ j

/-- The amplitude of a symbol over the common shift measure. The value at the exterior point `y₀` is
carried by the zero shift. -/
@[expose] def vanishCloseLowActualAmp (y₀ : Space) (s : Space → Space → ℂ) : Space → Space → ℂ :=
  highSignedShiftAmplitude (s y₀) fun y ξ ↦ s y ξ - s y₀ ξ

namespace VanishCloseLowActualSymbol

variable {K : Set Space} {y₀ : Space} {j j' C C' : ℝ} {s s' : ℝ → Space → Space → ℂ}

theorem nonneg (h : VanishCloseLowActualSymbol K y₀ j C s) : 0 ≤ C :=
  nonneg_of_le_bracket (h.jets 0 0 (Nat.zero_le _) 0 0) (norm_nonneg _)

theorem mono (h : VanishCloseLowActualSymbol K y₀ j C s) (hC : C ≤ C') :
    VanishCloseLowActualSymbol K y₀ j C' s :=
  ⟨h.smooth, h.measurable, h.exterior, fun t n hn y ξ ↦ (h.jets t n hn y ξ).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))⟩

/-- A symbol of order `j` is of any larger order. -/
theorem of_le (h : VanishCloseLowActualSymbol K y₀ j C s) (hj : j ≤ j') :
    VanishCloseLowActualSymbol K y₀ j' C s :=
  ⟨h.smooth, h.measurable, h.exterior, fun t n hn y ξ ↦ (h.jets t n hn y ξ).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hj) h.nonneg)⟩

private theorem scaled_smooth (h : VanishCloseLowActualSymbol K y₀ j C s) (t : ℝ) (ξ : Space) :
    ContDiff ℝ ∞ fun x : Space × Space ↦ s t x.1 (J ξ • x.2) :=
  (h.smooth t).comp (g := uncurry (s t)) (f := fun x : Space × Space ↦ (x.1, J ξ • x.2))
    (contDiff_fst.prodMk (contDiff_snd.const_smul (J ξ)))

theorem add (h : VanishCloseLowActualSymbol K y₀ j C s)
    (h' : VanishCloseLowActualSymbol K y₀ j C' s') :
    VanishCloseLowActualSymbol K y₀ j (C + C') fun t y ξ ↦ s t y ξ + s' t y ξ := by
  refine ⟨fun t ↦ (h.smooth t).add (h'.smooth t), h.measurable.add h'.measurable,
    fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · funext ξ
    rw [h.exterior t y hy, h'.exterior t y hy]
  · have he : iteratedFDeriv ℝ n (fun x : Space × Space ↦ s t x.1 (J ξ • x.2) +
        s' t x.1 (J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) = _ :=
      iteratedFDeriv_add_apply ((h.scaled_smooth t ξ).of_le (by simp)).contDiffAt
        ((h'.scaled_smooth t ξ).of_le (by simp)).contDiffAt
    rw [he, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.jets t n hn y ξ) (h'.jets t n hn y ξ))

/-- The product of symbols of orders `j` and `j'`. -/
theorem mul (h : VanishCloseLowActualSymbol K y₀ j C s)
    (h' : VanishCloseLowActualSymbol K y₀ j' C' s') :
    VanishCloseLowActualSymbol K y₀ (j + j') (2 ^ 14 * (C * C'))
      fun t y ξ ↦ s t y ξ * s' t y ξ := by
  refine ⟨fun t ↦ (h.smooth t).mul (h'.smooth t), h.measurable.mul h'.measurable,
    fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · funext ξ
    rw [h.exterior t y hy, h'.exterior t y hy]
  · have hJ := japaneseBracket_pos ξ
    have hCC := mul_nonneg h.nonneg h'.nonneg
    refine (norm_iteratedFDeriv_mul_le (h.scaled_smooth t ξ) (h'.scaled_smooth t ξ) _
      (by simp)).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * C' * J ξ ^ (j + j')) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (mul_le_mul (h.jets t i (hi'.trans hn) y ξ)
            (h'.jets t (n - i) ((Nat.sub_le _ _).trans hn) y ξ) (norm_nonneg _)
              (mul_nonneg h.nonneg (Real.rpow_nonneg hJ.le _))).trans_eq ?_
          rw [Real.rpow_add hJ]
          ring
      _ = 2 ^ n * (C * C' * J ξ ^ (j + j')) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose n
      _ ≤ 2 ^ 14 * (C * C' * J ξ ^ (j + j')) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn)
            (mul_nonneg hCC (Real.rpow_nonneg hJ.le _))
      _ = _ := by ring

/-- A bounded factor depending on the time. -/
theorem const_mul (h : VanishCloseLowActualSymbol K y₀ j C s) {c : ℝ → ℂ} (hc : Measurable c) {D : ℝ}
    (hD : ∀ t, ‖c t‖ ≤ D) : VanishCloseLowActualSymbol K y₀ j (D * C) fun t y ξ ↦ c t * s t y ξ := by
  refine ⟨fun t ↦ contDiff_const.mul (h.smooth t), (hc.comp measurable_fst).mul h.measurable,
    fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · funext ξ
    rw [h.exterior t y hy]
  · have he : iteratedFDeriv ℝ n (fun x : Space × Space ↦ c t * s t x.1 (J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ) = c t • _ :=
      iteratedFDeriv_const_smul_apply (a := c t) ((h.scaled_smooth t ξ).of_le (by simp)).contDiffAt
    rw [he, norm_smul, mul_assoc]
    exact mul_le_mul (hD t) (h.jets t n hn y ξ) (norm_nonneg _) ((norm_nonneg _).trans (hD t))

private theorem tsupport_sub (h : VanishCloseLowActualSymbol K y₀ j C s) (hK : IsCompact K) (t : ℝ)
    (ξ : Space) : tsupport (fun y ↦ s t y ξ - s t y₀ ξ) ⊆ K := by
  refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
  by_contra hn
  exact hy (show s t y ξ - s t y₀ ξ = 0 by rw [h.exterior t y hn, sub_self])

private theorem smooth_sub (h : VanishCloseLowActualSymbol K y₀ j C s) (t : ℝ) (ξ : Space) :
    ContDiff ℝ ∞ fun y ↦ s t y ξ - s t y₀ ξ :=
  ((h.smooth t).comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const

/-- The symbol of the amplitude. -/
theorem symbol (h : VanishCloseLowActualSymbol K y₀ j C s) (hK : IsCompact K) (t : ℝ) (y ξ : Space) :
    weylShiftSymbol ν₀ (vanishCloseLowActualAmp y₀ (s t)) y ξ = s t y ξ := by
  refine (weylShiftSymbol_highSignedShiftAmplitude (a := fun y ξ ↦ s t y ξ - s t y₀ ξ) (s t y₀) y ξ
    ((h.smooth_sub t ξ).of_le (by simp)) (hK.of_isClosed_subset (isClosed_tsupport _)
      (h.tsupport_sub hK t ξ))).2.trans ?_
  ring

/-- The amplitudes are jointly measurable. -/
theorem measurable_amp (h : VanishCloseLowActualSymbol K y₀ j C s) :
    Measurable fun p : ℝ × Space × Space ↦ vanishCloseLowActualAmp y₀ (s p.1) p.2.1 p.2.2 := by
  have hp : Measurable fun p : ℝ × Space × Space ↦ s p.1 y₀ p.2.2 :=
    h.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  have hm := measurable_signedCompactAmplitude_family
    (a := fun t y ξ ↦ s t y ξ - s t y₀ ξ) (h.measurable.sub hp)
  have hJ : Measurable fun p : ℝ × Space × Space ↦ J p.2.1 ^ (12 : ℕ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd.fst
      |>.pow_const 12
  exact hJ.smul (Measurable.ite (measurable_snd.fst (measurableSet_singleton _)) hp hm)

end VanishCloseLowActualSymbol

/-- The amplitudes of the symbols of order `j` with a given bound are uniformly of order `j`. -/
theorem exists_lowActual_family {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {j C : ℝ} (hC : 0 ≤ C) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s, VanishCloseLowActualSymbol K y₀ j C s →
      VanishCloseLowActualFamily (fun t ↦ vanishCloseLowActualAmp y₀ (s t)) j D := by
  let I := {s : ℝ → Space → Space → ℂ // VanishCloseLowActualSymbol K y₀ j C s} × ℝ
  obtain ⟨D, hD, hb⟩ := exists_graph_join_signed_symbol_from_normalized_jets (I := I) hK
    (fun i ↦ i.1.1 i.2) (fun i ↦ i.1.1 i.2 y₀) (j := j) hC (fun i ↦ i.1.2.smooth i.2)
    (fun i y hy ↦ i.1.2.exterior i.2 y hy) hy₀ fun i ↦ i.1.2.jets i.2
  refine ⟨D, hD, fun s hs ↦ ⟨hs.measurable_amp, fun t ↦ ?_⟩⟩
  obtain ⟨W, h₀, h₁, h₂⟩ := hb (⟨s, hs⟩, t)
  exact ⟨W, h₀.le, h₁.le, h₂.le⟩

end NLW
