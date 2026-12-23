module

public import NLW.Acoustic.VanishCloseAssembleFaceCore
public import NLW.Acoustic.VanishCloseAssembleFaceSigns
public import NLW.Acoustic.VanishCloseHighFaceProducer

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The face data of the failure sequence

Corollary 7.2 and the proof of Proposition 8.1, for the failure sequence of Section 8.11. The
position measure is the first diagonal limit measure, and the current consists of the two sign
measures. The covariance at positive slots gives the windows, the bound of the current for `k ≥
k_-`, and the absolute continuity of the sign measures.

* `exists_assembleFace_failure`: the face data, from the path geometry, the finite-scale identities
  on `k = ∞`, the low limits, and (8.13) at positive magnitudes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- The density one. -/
theorem assembleFaceWeighted_one (μ : Measure (Carrier outer)) {r : (Carrier outer) → ℝ}
    (hr : ∀ x, r x = 1) : assembleFaceWeighted μ r = μ := by
  unfold assembleFaceWeighted
  simp only [hr, ENNReal.ofReal_one]
  exact withDensity_one

/-- The limit identity (8.13) for magnitudes above every `b > 0`, for a position measure and a
current in the comparison metric. -/
@[expose] def VanishCloseAssembleTransport (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (δ c : ℝ)
    (position : Measure (Carrier outer)) (current : Bool → Measure (Carrier outer)) : Prop :=
  ∀ b > (0 : ℝ), vanishCloseWindowSignedLawAbove b (L.field δ c)
    (vanishCloseFiniteMeasure outer (position.map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
    (vanishCloseFiniteMeasure outer ((current true).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
    (vanishCloseFiniteMeasure outer ((current false).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)

/-- The two sign measures of the failure sequence as a current. -/
@[expose] def GraphJoinFailureSequence.assembleCurrent {δ h₀ c₀ c₁ a : ℝ} {ho : 0 < outer}
    {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g) (s : Bool) :
    Measure (Carrier outer) := if s then S.μPlus else S.μMinus

/-- Corollary 7.2 and the proof of Proposition 8.1, for a failure sequence with uniform energy and
metric bounds. With numerical bounds `M₁` and `C₁`, for large odd exponents, the face data hold for
every `M ≥ M₁` and `C₀ ≥ C₁`. The main hypotheses are:

* `hcov`: the finite-scale covariance (Lemma 8.9 with `n = -1`) at all positive slots;
* `hgeo`: the geometry of the controlled paths;
* `hinf`: the finite-scale identities on the face `k = ∞`;
* `hlow`: the low limits, for every top magnitude, with the overlap above some `b`;
* `hlaw`: the identity (8.13) at positive magnitudes. -/
theorem exists_assembleFace_failure :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {q : ℕ} {P v : ℝ → ℝ}, Odd q → p₀ ≤ q → (hP : ∀ θ, HasDerivAt P (v θ) θ) →
        (hv : ∀ θ, HasDerivAt v (-(P θ ^ q)) θ) → 0 < P 0 → v 0 = 0 → Function.Even P →
        Function.Antiperiodic P Real.pi → IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (q : ℝ) * P t ^ (q - 1),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩
        ∀ {M C₀ : ℝ} (Cβ : ℝ), M₁ ≤ M → C₁ ≤ C₀ →
        ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
          {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}, 0 < κ → ContDiff ℝ ∞ Bcomp →
          (∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) →
        ∀ {δ h₀ c₀ c₁ a : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
          {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
          (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g), 0 < δ → 3 / 4 ≤ c₀ →
        ∀ {J : ℝ}, (∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) →
        ∀ {K : Set Space}, IsCompact K → ∀ {y₀ : Space}, y₀ ∉ K → ∀ {B₀ κ₀ : ℝ}, 0 < B₀ → 0 < κ₀ →
          (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
            (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
            (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
            (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
            (∀ a i j y, g h s a i j y = g h s a j i y) ∧
            (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
            (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))) →
        (∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance V ho Bcomp
          (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
          (fun n ↦ carrierScale (S.k (S.σ n)) δ) (fun n ↦ vanishCloseGapAngle δ (S.k (S.σ n)))
          (fun n ↦ (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n))) (F (S.h (S.σ n))) δ
            (S.k (S.σ n)) (S.v (S.σ n))).1)
          (fun n ↦ (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).2)
          (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s) →
        VanishCloseAssembleGeometry M C₀ Cβ q L δ →
        (∃ τ > 0, S.VanishCloseInfiniteBalances L τ δ S.cStar) →
        (∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
          VanishCloseAssembleLow L q (continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt)
            (continuous_iff_continuousAt.mpr fun θ ↦ (hv θ).continuousAt) δ S.cStar N b
            ((S.μ 0).map (vanishCloseRescale L Bcomp))
            (fun s ↦ (S.assembleCurrent s).map (vanishCloseRescale L Bcomp))) →
        VanishCloseAssembleTransport L Bcomp δ S.cStar (S.μ 0) S.assembleCurrent →
        GraphJoinPlateauHighFace M C₀ Cβ q Bcomp outer δ S.cStar S.μPlus S.μMinus := by
  obtain ⟨M₁, hM₁, C₁, hC₁, p₁, hp₁, hpos⟩ := exists_assembleFace_positive
  obtain ⟨p₂, hcore⟩ := exists_assembleFace_core
  refine ⟨M₁, hM₁, max C₁ 1, le_max_right _ _, max p₁ p₂, hp₁.trans (le_max_left _ _), ?_⟩
  intro q P v hodd hq hP hv hP₀ hv₀ heven hanti hleast hVc V M C₀ Cβ hM hC₀ outer ho L Bcomp κ hκ hB hEll
    δ h₀ c₀ c₁ a rate L₁ L₂ F g S hδ hc₀ J hF K hK y₀ hy₀ B₀ κ₀ hB₀ hκ₀ hmet hcov hgeo ⟨τ, hτ, hbal⟩
    ⟨b, hb, hb₁, hlow⟩ hlaw hfp hfm hfaces hdir hball
  have hc₀' : 0 ≤ c₀ := by linarith only [hc₀]
  have hC₁' : C₁ ≤ C₀ := (le_max_left _ _).trans hC₀
  have hC₀' : 1 ≤ C₀ := (le_max_right _ _).trans hC₀
  have hμ := S.isFiniteMeasure
  obtain ⟨n, w, hw, hthr, hn₀, hmono, hunb, hratio, hslot⟩ := hpos hodd ((le_max_left _ _).trans hq) hP hv
    hP₀ hv₀ hleast hVc
  obtain ⟨a₀, ha₀, hslot⟩ := hslot (ho := ho) L hB.continuous hκ hEll
  obtain ⟨E⟩ := S.nonempty_fastExtraction hδ hc₀' hκ hB hEll hF hK hy₀ hB₀ hκ₀ hmet
  let r : C(Carrier outer, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
  obtain ⟨hgap, hdom⟩ := hslot E r (.inl fun _ ↦ rfl) (hcov a₀ ha₀) (p' := S.μPlus) (m' := S.μMinus)
    (vanishClosePairing_sign_relation S.sign_difference)
  have hV : Periodic V (2 * Real.pi) := fun t ↦ by
    change (q : ℝ) * P (t + 2 * Real.pi) ^ (q - 1) = (q : ℝ) * P t ^ (q - 1)
    rw [hleast.1.2 t]
  have hdiag := S.diagonal_measures_eq_on_infiniteFace hbal.diagonal
  have hsum := S.position_eq_sum_on_infiniteFace hdiag
  have hcurf (s : Bool) : IsFiniteMeasure (S.assembleCurrent s) := by
    cases s
    · exact hfm
    · exact hfp
  have hT := measurable_vanishCloseRescale L hB.continuous
  have hsm : S.μPlus + S.μMinus ≪ S.μ 0 + S.μ 1 := by
    rw [S.plus_add_minus]
    exact Measure.smul_absolutelyContinuous
  have hms : S.μ 0 ≪ S.μPlus + S.μMinus := by
    rw [S.plus_add_minus]
    refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
    rw [smul_apply, add_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hA
    exact (add_eq_zero.mp (hA.resolve_left (by norm_num))).1
  obtain ⟨hI⟩ := S.nonempty_infiniteFaceLaws hτ hB.continuous hbal
  have hthr₀ : classTwoThreshold ≤ 2 * Real.pi * n 0 := (hthr 0).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hw 0]) Real.two_pi_pos.le)
  refine hcore ((le_max_right _ _).trans hq) hodd hP hv hP₀ heven hanti L hB.continuous
    (hc₀.trans S.cStar_mem.1) hgeo (position := S.μ 0) (current := S.assembleCurrent) hfaces hdir hball
    hms (fun s ↦ ?_) (S.assembleFace_signs_ac hδ hc₀' hκ hB hEll hF L hV E hcov hdiag)
    (fun A hA hAs ↦ ?_) (fun A hA hAs ↦ ?_) hI hw hthr hn₀ hmono hunb (fun j ↦ (hratio j).trans ?_)
    (fun j ↦ (hgap j).filter_mono (hsm.map hT).ae_le) hb₁ (hlow (n 0) hthr₀) (hlaw b hb)
  · cases s
    · exact Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    · exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  · have h := (hdom A hA hAs).1
    rw [assembleFaceWeighted_one (r := r) S.μPlus fun _ ↦ rfl,
      assembleFaceWeighted_one (r := r) S.μMinus fun _ ↦ rfl,
      assembleFaceWeighted_one (r := fun x ↦ r x ^ 2) (S.μ 0) fun _ ↦ one_pow 2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₁' measureReal_nonneg)
  · have h₁ : (S.μ 0).real A = S.μPlus.real A + S.μMinus.real A := by
      have h := congrArg (fun μ : Measure (Carrier outer) ↦ μ.real A) hsum
      simp only [measureReal_restrict_apply hA, inter_eq_left.mpr hAs] at h
      rw [h, measureReal_add_apply]
    change |S.μPlus.real A - S.μMinus.real A| ≤ C₀ * (S.μ 0).real A
    have hp : 0 ≤ S.μPlus.real A := measureReal_nonneg
    have hm : 0 ≤ S.μMinus.real A := measureReal_nonneg
    have h₂ := mul_le_mul_of_nonneg_right hC₀' (add_nonneg hp hm)
    rw [h₁, abs_le]
    constructor <;> linarith only [h₂, hp, hm]
  · refine mul_le_mul_of_nonneg_right hM ?_
    have h : 0 < 2 * Real.pi * (n j - w j) := lt_of_lt_of_le (by norm_num [classTwoThreshold]) (hthr j)
    exact ((mul_pos_iff_of_pos_left Real.two_pi_pos).mp h).le

end NLW
