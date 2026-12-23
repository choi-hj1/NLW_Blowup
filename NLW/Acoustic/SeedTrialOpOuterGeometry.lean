module

public import NLW.Acoustic.SeedTrialOpPair
public import NLW.Acoustic.SeedTrialOpOuterVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The denominators of the scaled equation in fixed derivatives

Proof of Lemma 6.2 on the outer interval. The scaled equation is affine in the second derivatives
with rational coefficients in the first ones. Its denominators are the chart factor, the numerator
`ℋ` and the slope `w`. `SeedTrialOpOuterGap` assumes that the numerator is at least a negative power
of the polynomial size `Λ`. Two systems are compared, whose first jets, second jets and parameters
`α` differ by at most `η`. The comparison with the parameter `α = 0` gives the leading equation, and
the comparison of two trial fields the Lipschitz estimate.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped Topology

namespace NLW

open ScaledAcousticJet

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The numerical conditions for a comparison of two scaled systems. -/
structure SeedTrialOpOuterScale (m : ℕ) (Λ η α α' L : ℝ) : Prop where
  threshold : seedTrialOpThreshold m ≤ Λ
  eta : 0 ≤ η
  alpha : |α| ≤ 1
  alpha' : |α'| ≤ 1
  alpha_sub : |α - α'| ≤ η
  scale : |L| ≤ 1

namespace SeedTrialOpOuterScale

variable {m : ℕ} {Λ η α α' L : ℝ}

theorem two_le (h : SeedTrialOpOuterScale m Λ η α α' L) : 2 ≤ Λ :=
  (two_le_seedTrialOpThreshold m).trans h.threshold

theorem nonneg (h : SeedTrialOpOuterScale m Λ η α α' L) : 0 ≤ Λ := zero_le_two.trans h.two_le

theorem abs_le_sq (h : SeedTrialOpOuterScale m Λ η α α' L) {c : ℝ} (hc : |c| ≤ 4) :
    |c| ≤ Λ ^ 2 := by
  have := mul_le_mul h.two_le h.two_le zero_le_two h.nonneg
  rw [pow_two]
  linarith

theorem abs_le_one (_ : SeedTrialOpOuterScale m Λ η α α' L) {c : ℝ} (hc : |c| ≤ 1) :
    |c| ≤ Λ ^ 0 := by rwa [pow_zero]

theorem alpha_pair [SeedTrialOpWeight] (h : SeedTrialOpOuterScale m Λ η α α' L) (x : D) :
    SeedTrialOpPair m Λ η 0 (fun _ : D => α) (fun _ => α') x :=
  SeedTrialOpPair.const₂ (by simpa using h.alpha) (by simpa using h.alpha')
    (by simpa using h.alpha_sub)

theorem const_pair [SeedTrialOpWeight] (h : SeedTrialOpOuterScale m Λ η α α' L) {c : ℝ} (hc : |c| ≤ 4) (x : D) :
    SeedTrialOpPair m Λ η 2 (fun _ : D => c) (fun _ => c) x :=
  SeedTrialOpPair.const (h.abs_le_sq hc) h.nonneg h.eta

theorem scale_pair [SeedTrialOpWeight] (h : SeedTrialOpOuterScale m Λ η α α' L) (x : D) :
    SeedTrialOpPair m Λ η 0 (fun _ : D => L) (fun _ => L) x :=
  SeedTrialOpPair.const (by simpa using h.scale) h.nonneg h.eta

end SeedTrialOpOuterScale

/-- Two families of first jets `(R, G_a, G_1, G_2)` with bounds of the jets and
of their difference. -/
structure SeedTrialOpOuterFirst [SeedTrialOpWeight] (m : ℕ) (Λ η : ℝ) (k : ℕ) (X X' : D → AcousticOuterFirstJet)
    (x : D) : Prop where
  radial : SeedTrialOpPair m Λ η k (fun y => (X y).1) (fun y => (X' y).1) x
  time : SeedTrialOpPair m Λ η k (fun y => (X y).2.1) (fun y => (X' y).2.1) x
  angular₁ : SeedTrialOpPair m Λ η k (fun y => (X y).2.2.1) (fun y => (X' y).2.2.1) x
  angular₂ : SeedTrialOpPair m Λ η k (fun y => (X y).2.2.2) (fun y => (X' y).2.2.2) x

/-- The lower bounds of the three denominators at one point. The numerator may
be as small as a negative power of `Λ`. -/
structure SeedTrialOpOuterGap (j : ℕ) (Λ α L κ : ℝ) (X : AcousticOuterFirstJet) : Prop where
  chart : 1 / 2 ≤ |chartDenom α L κ|
  numerator : 1 / 2 ≤ Λ ^ j * |acousticOuterNumerator α L κ X|
  slope : 1 / 2 ≤ |acousticOuterSlope α X|

theorem SeedTrialOpOuterGap.mem {j : ℕ} {Λ α L κ : ℝ} {X : AcousticOuterFirstJet}
    (h : SeedTrialOpOuterGap j Λ α L κ X) : (κ, X) ∈ outerSeedChirpDomain α L := by
  have key {a : ℝ} (ha : a = 0) : ¬ (1 / 2 : ℝ) ≤ |a| := by
    rw [ha, abs_zero]
    norm_num
  refine ⟨fun h0 => key h0 h.chart, fun h0 => ?_, fun h0 => key h0 h.slope⟩
  have := h.numerator
  rw [show acousticOuterNumerator α L κ X = 0 from h0, abs_zero, mul_zero] at this
  norm_num at this

variable {m k : ℕ}

/-- The chart factor, its reciprocal and the angular coefficients. -/
theorem exists_seedTrialOp_chart_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ}
    {x : D}, SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    1 / 2 ≤ |chartDenom α L (κ x)| → 1 / 2 ≤ |chartDenom α' L (κ x)| →
    SeedTrialOpPair m Λ η N (fun y => (chartDenom α L (κ y))⁻¹)
      (fun y => (chartDenom α' L (κ y))⁻¹) x := by
  apply Exists.intro
  intro _ Λ η α α' L κ x hs hκ hd hd'
  have h := (hs.const_pair (c := 1) (by norm_num) x).sub
    (((hs.alpha_pair x).mul (hs.scale_pair x) hs.threshold hs.eta).mul
      (SeedTrialOpPair.same hκ hs.nonneg hs.eta) hs.threshold hs.eta) hs.two_le hs.eta
  exact h.inv hs.threshold hs.eta hd hd'

/-- The angular coefficient `b_J`. -/
theorem exists_seedTrialOp_angular_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ}
    {x : D}, SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    1 / 2 ≤ |chartDenom α L (κ x)| → 1 / 2 ≤ |chartDenom α' L (κ x)| →
    SeedTrialOpPair m Λ η N (fun y => angularCoeff α L (κ y))
      (fun y => angularCoeff α' L (κ y)) x := by
  obtain ⟨M, hM⟩ := exists_seedTrialOp_chart_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ x hs hκ hd hd'
  have h := ((hs.const_pair (c := 1) (by norm_num) x).sub
    ((hs.alpha_pair x).mul (hs.scale_pair x) hs.threshold hs.eta) hs.two_le hs.eta).mul
      (hM hs hκ hd hd') hs.threshold hs.eta
  refine (h.mul h hs.threshold hs.eta).congr (Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  all_goals
    simp only [angularCoeff, div_eq_mul_inv]
    ring

/-- The radial derivative of the angular coefficient. -/
theorem exists_seedTrialOp_angularRadial_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ}
    {κ : D → ℝ} {x : D}, SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    1 / 2 ≤ |chartDenom α L (κ x)| → 1 / 2 ≤ |chartDenom α' L (κ x)| →
    SeedTrialOpPair m Λ η N (fun y => angularCoeffκ α L (κ y))
      (fun y => angularCoeffκ α' L (κ y)) x := by
  obtain ⟨M, hM⟩ := exists_seedTrialOp_chart_pair (D := D) m k
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ x hs hκ hd hd'
  exact ((hs.const_pair (c := 2) (by norm_num [abs_of_pos]) x).mul
    ((hs.alpha_pair x).mul (hs.scale_pair x) hs.threshold hs.eta) hs.threshold hs.eta).mul
      ((hN hs hκ hd hd').mul (hM hs hκ hd hd') hs.threshold hs.eta) hs.threshold hs.eta

/-- The numerator `ℋ`. -/
theorem exists_seedTrialOp_numerator_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {j : ℕ} {Λ η α α' L : ℝ}
    {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet} {x : D},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    SeedTrialOpOuterFirst m Λ η k X X' x →
    SeedTrialOpOuterGap j Λ α L (κ x) (X x) → SeedTrialOpOuterGap j Λ α' L (κ x) (X' x) →
    SeedTrialOpPair m Λ η N (fun y => acousticOuterNumerator α L (κ y) (X y))
      (fun y => acousticOuterNumerator α' L (κ y) (X' y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ j Λ η α α' L κ X X' x hs hκ hX hg hg'
  have hA := hs.alpha_pair x
  have hK := SeedTrialOpPair.same hκ hs.nonneg hs.eta
  have h := (((hs.const_pair (c := 2) (by norm_num [abs_of_pos]) x).mul hX.radial
      hs.threshold hs.eta).sub
    ((hA.mul hK hs.threshold hs.eta).mul (hX.radial.mul hX.radial hs.threshold hs.eta)
      hs.threshold hs.eta) hs.two_le hs.eta).sub
    ((hA.mul (hN hs hκ hg.chart hg'.chart) hs.threshold hs.eta).mul
      ((hX.angular₁.mul hX.angular₁ hs.threshold hs.eta).add
        (hX.angular₂.mul hX.angular₂ hs.threshold hs.eta) hs.two_le hs.eta)
      hs.threshold hs.eta) hs.two_le hs.eta
  refine h.congr (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  all_goals
    simp only [acousticOuterNumerator, ScaledAcousticJet.numerator, gradSq, acousticOuterJet]
    ring

/-- The reciprocal of the numerator, with the polynomial cost of its lower bound. -/
theorem exists_seedTrialOp_numeratorInv_pair (m k j : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ}
    {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet} {x : D},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    SeedTrialOpOuterFirst m Λ η k X X' x →
    SeedTrialOpOuterGap j Λ α L (κ x) (X x) → SeedTrialOpOuterGap j Λ α' L (κ x) (X' x) →
    SeedTrialOpPair m Λ η N (fun y => (acousticOuterNumerator α L (κ y) (X y))⁻¹)
      (fun y => (acousticOuterNumerator α' L (κ y) (X' y))⁻¹) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_numerator_pair (D := D) m k
  exact ⟨_, fun hs hκ hX hg hg' => (hN hs hκ hX hg hg').inv_of_le hs.threshold hs.eta
    hg.numerator hg'.numerator⟩

/-- The slope `w`. -/
theorem seedTrialOp_slope_pair [SeedTrialOpWeight] {Λ η α α' L : ℝ} {X X' : D → AcousticOuterFirstJet} {x : D}
    (hs : SeedTrialOpOuterScale m Λ η α α' L) (hX : SeedTrialOpOuterFirst m Λ η k X X' x) :
    SeedTrialOpPair m Λ η (2 + (0 + k + 1) + 1) (fun y => acousticOuterSlope α (X y))
      (fun y => acousticOuterSlope α' (X' y)) x :=
  (hs.const_pair (c := 1) (by norm_num) x).add
    ((hs.alpha_pair x).mul hX.time hs.threshold hs.eta) hs.two_le hs.eta

/-- The reciprocal of the slope `w`. -/
theorem exists_seedTrialOp_slopeInv_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ}
    {X X' : D → AcousticOuterFirstJet} {x : D},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpOuterFirst m Λ η k X X' x →
    1 / 2 ≤ |acousticOuterSlope α (X x)| → 1 / 2 ≤ |acousticOuterSlope α' (X' x)| →
    SeedTrialOpPair m Λ η N (fun y => (acousticOuterSlope α (X y))⁻¹)
      (fun y => (acousticOuterSlope α' (X' y))⁻¹) x :=
  ⟨_, fun hs hX hw hw' => (seedTrialOp_slope_pair hs hX).inv hs.threshold hs.eta hw hw'⟩

end NLW
