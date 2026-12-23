module

public import NLW.Acoustic.GraphSourceCutoffs
public import NLW.Acoustic.VanishCloseReadoutBand

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth tests near a limit function on `k = ∞`

Section 8.7, for (8.13) on the face `k = ∞`: the limits of the symbols are continuous functions on
the carrier. They involve the coefficients of the graph and are not smooth. They are zero for small
relative magnitudes and where the spatial cutoff of the extraction is zero, so they are uniformly
close to products of that cutoff with smooth tests.

* `highUnitCarrier`: the carrier points with unit direction.
* `exists_high_test_approx`: the smooth tests.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

/-- The carrier points with unit direction, as a subset of the ambient space. -/
@[expose] def highUnitCarrier (R : ℝ) : Set WeylTestAmbient :=
  weylPolynomialTestSet R (sphere (0 : Space) 1)

theorem isCompact_highUnitCarrier (R : ℝ) : IsCompact (highUnitCarrier R) :=
  isCompact_weylPolynomialTestSet R (isCompact_sphere _ _)

/-- A continuous function on the unit carrier which is zero for `l ≤ l₀` and where `χ` is zero, and does
not depend on the slot of `k`, is uniformly close to `χ Q` for smooth `Q` which are zero for `l ≤ l₀ / 2`
and do not depend on the slot of `k`. -/
theorem exists_high_test_approx {R : ℝ} {G : WeylTestAmbient → ℝ}
    (hG : ContinuousOn G (highUnitCarrier R))
    (hG₁ : ∀ p y d u l, G (p, y, d, (u, l)) = G (p, y, d, (1, l))) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hG₀ : ∀ x ∈ highUnitCarrier R, x.2.2.2.2 ≤ l₀ → G x = 0) {χ : Space → ℝ} (hχ : Continuous χ)
    (hχ₀ : ∀ y, 0 ≤ χ y) (hχ₁ : ∀ y, χ y ≤ 1) (hχG : ∀ x ∈ highUnitCarrier R, χ x.2.1 = 0 → G x = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ p y d u l, Q (p, y, d, (u, l)) = Q (p, y, d, (1, l))) ∧
      (∀ x : WeylTestAmbient, x.2.2.2.2 ≤ l₀ / 2 → Q x = 0) ∧
      ∀ x ∈ highUnitCarrier R, |χ x.2.1 * Q x - G x| ≤ 2 * ε ∧
        (χ x.2.1 = 1 → |Q x - G x| ≤ 2 * ε) := by
  have hC := isCompact_highUnitCarrier R
  have hχc : Continuous fun x : WeylTestAmbient ↦ χ x.2.1 := hχ.comp continuous_snd.fst
  obtain ⟨M, hM⟩ := (hC.image_of_continuousOn hG).isBounded.exists_norm_le
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hGM (x) (hx : x ∈ highUnitCarrier R) : |G x| ≤ M' :=
    (hM _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  -- away from the zero set of the cutoff
  obtain ⟨ρ, hρ, hρG⟩ : ∃ ρ > (0 : ℝ), ∀ x ∈ highUnitCarrier R, ε < |G x| → ρ ≤ χ x.2.1 := by
    let D := {x | x ∈ highUnitCarrier R ∧ ε ≤ |G x|}
    have hD : IsCompact D := by
      obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.mp hG.abs (Ici ε) isClosed_Ici
      have h : D = u ∩ highUnitCarrier R := by
        rw [← he]
        ext x
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
      rw [h]
      exact hC.inter_left hu
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx hxG ↦ absurd (show x ∈ D from ⟨hx, hxG.le⟩)
        (h ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hD.exists_isMinOn h hχc.continuousOn
      refine ⟨χ x₀.2.1, (hχ₀ _).lt_of_ne fun h ↦ ?_, fun x hx hxG ↦ hmin ⟨hx, hxG.le⟩⟩
      have h₁ := hx₀.2
      rw [hχG x₀ hx₀.1 h.symm, abs_zero] at h₁
      exact absurd h₁ (not_le.mpr hε)
  let η := min (ε * ρ ^ 2 / (M' + 1)) (ε / (M' + 1))
  have hη : 0 < η := by positivity
  let Q₀ (x : WeylTestAmbient) : ℝ := G x * χ x.2.1 / (χ x.2.1 ^ 2 + η)
  have hd (x : WeylTestAmbient) : 0 < χ x.2.1 ^ 2 + η := by positivity
  have hQ₀ : ContinuousOn Q₀ (highUnitCarrier R) :=
    (hG.mul hχc.continuousOn).div ((hχc.pow 2).add continuous_const).continuousOn
      fun x _ ↦ (hd x).ne'
  have hclose (x) (hx : x ∈ highUnitCarrier R) : |χ x.2.1 * Q₀ x - G x| ≤ ε := by
    have he : χ x.2.1 * Q₀ x - G x = -(G x * (η / (χ x.2.1 ^ 2 + η))) := by
      have := (hd x).ne'
      simp only [Q₀]
      field_simp
      ring
    rw [he, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hη.le (hd x).le)]
    have h₁ : η / (χ x.2.1 ^ 2 + η) ≤ 1 :=
      (div_le_one (hd x)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    rcases le_or_gt |G x| ε with h | h
    · exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans h
    · have h₂ := pow_le_pow_left₀ hρ.le (hρG x hx h) 2
      have h₃ : η / (χ x.2.1 ^ 2 + η) ≤ η / ρ ^ 2 :=
        div_le_div_of_nonneg_left hη.le (pow_pos hρ 2) (h₂.trans (le_add_of_nonneg_right hη.le))
      calc _ ≤ M' * (η / ρ ^ 2) := mul_le_mul (hGM x hx) h₃ (by positivity) hM'
        _ ≤ M' * (ε * ρ ^ 2 / (M' + 1) / ρ ^ 2) := by
          gcongr
          exact min_le_left _ _
        _ = M' / (M' + 1) * ε := by field_simp
        _ ≤ ε := mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (by
          linarith only []))
  have hclose₁ (x) (hx : x ∈ highUnitCarrier R) (h : χ x.2.1 = 1) : |Q₀ x - G x| ≤ ε := by
    have h' := hclose x hx
    rwa [h, one_mul] at h'
  obtain ⟨Q₁, hQ₁, -, hQ₁K⟩ := exists_contDiff_norm_sub_le_of_continuousOn hC hQ₀ hε
  let ζ (l : ℝ) : ℝ := Real.smoothTransition ((2 * l - l₀) / l₀)
  have hζ : ContDiff ℝ ∞ ζ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  let T (x : WeylTestAmbient) : WeylTestAmbient := (x.1, x.2.1, x.2.2.1, (1, x.2.2.2.2))
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd.snd.snd)))
  have hTC (x) (hx : x ∈ highUnitCarrier R) : T x ∈ highUnitCarrier R :=
    ⟨hx.1, hx.2.1, hx.2.2.1, ⟨zero_le_one, le_rfl⟩, hx.2.2.2.2⟩
  have hQ₀T (x : WeylTestAmbient) : Q₀ (T x) = Q₀ x := by
    simp only [Q₀, T]
    rw [← hG₁ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2]
  let Q (x : WeylTestAmbient) : ℝ := ζ x.2.2.2.2 * Q₁ (T x)
  have hQQ₀ (x) (hx : x ∈ highUnitCarrier R) : |Q x - Q₀ x| ≤ ε := by
    have h := hQ₁K (T x) (hTC x hx)
    rw [hQ₀T, Real.norm_eq_abs] at h
    rcases le_total l₀ x.2.2.2.2 with hl | hl
    · have hz : ζ x.2.2.2.2 = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hl₀).mpr (by linarith only [hl]))
      simp only [Q, hz, one_mul]
      exact h
    · have hz : Q₀ x = 0 := by simp only [Q₀, hG₀ x hx hl, zero_mul, zero_div]
      rw [hz, sub_zero] at h ⊢
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h
  refine ⟨Q, (hζ.comp contDiff_snd.snd.snd.snd).mul (hQ₁.comp hT), fun p y d u l ↦ rfl,
    fun x hx ↦ ?_, fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · have hz : ζ x.2.2.2.2 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) hl₀.le)
    simp only [Q, hz, zero_mul]
  · have h₁ : |χ x.2.1 * (Q x - Q₀ x)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (hχ₀ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ _)).trans (hQQ₀ x hx)
    have h₂ := abs_le.mp (hclose x hx)
    have h₃ := abs_le.mp h₁
    rw [mul_sub] at h₃
    exact abs_le.mpr ⟨by linarith only [h₃.1, h₂.1], by linarith only [h₃.2, h₂.2]⟩
  · have h₁ := abs_le.mp (hQQ₀ x hx)
    have h₂ := abs_le.mp (hclose₁ x hx h)
    exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩

end NLW
