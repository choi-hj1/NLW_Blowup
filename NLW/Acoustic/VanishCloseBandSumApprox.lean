module

public import NLW.Acoustic.VanishCloseBandSumReadout
public import NLW.Acoustic.VanishCloseHighFaceApprox

import all NLW.Acoustic.LogFaceActualBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation on the carrier and small symbols

Section 8.9, (8.34). A continuous function on the unit carrier which is zero where the spatial
cutoff `χ` of the extraction is zero is approximated uniformly by products `χ Q` with a smooth
function `Q`; where `χ` is one, `Q` itself is close to it. Then the integrals over the limit
measures change by a small amount. Symbols which are eventually small have small pairings.

* `exists_carrier_approx`: the approximation by `χ Q`.
* `abs_integral_sub_le_of_carrier`: the integrals.
* `VanishCloseBandSumCoefficients.eventually_pairing_le_of_sup`: small symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A continuous function on the unit carrier which is zero where `χ` is zero is uniformly close to `χ Q`
for a smooth `Q`, and to `Q` where `χ` is one. -/
theorem exists_carrier_approx {R : ℝ} {G : WeylTestAmbient → ℝ} (hG : ContinuousOn G (highUnitCarrier R))
    {χ : Space → ℝ} (hχ : Continuous χ) (hχ₀ : ∀ y, 0 ≤ χ y) (hχ₁ : ∀ y, χ y ≤ 1)
    (hχG : ∀ x ∈ highUnitCarrier R, χ x.2.1 = 0 → G x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ Q ∧ ∀ x ∈ highUnitCarrier R,
      |χ x.2.1 * Q x - G x| ≤ 2 * ε ∧ (χ x.2.1 = 1 → |Q x - G x| ≤ 2 * ε) := by
  have hC := isCompact_highUnitCarrier R
  have hχc : Continuous fun x : WeylTestAmbient ↦ χ x.2.1 := hχ.comp continuous_snd.fst
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hG
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hGM (x) (hx : x ∈ highUnitCarrier R) : |G x| ≤ M' := (hM x hx).trans (le_max_left _ _)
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
  let η := ε * ρ ^ 2 / (M' + 1)
  have hη : 0 < η := by positivity
  have hd (x : WeylTestAmbient) : 0 < χ x.2.1 ^ 2 + η := by positivity
  let Q₀ (x : WeylTestAmbient) : ℝ := G x * χ x.2.1 / (χ x.2.1 ^ 2 + η)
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
        _ = M' / (M' + 1) * ε := by simp only [η]; field_simp
        _ ≤ ε := mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (by
          linarith only []))
  obtain ⟨Q, hQ, -, hQK⟩ := exists_contDiff_norm_sub_le_of_continuousOn hC hQ₀ hε
  refine ⟨Q, hQ, fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · have h₁ : |χ x.2.1 * Q x - χ x.2.1 * Q₀ x| ≤ ε := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hχ₀ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ _)).trans (hQK x hx)
    have h₂ := abs_sub_le (χ x.2.1 * Q x) (χ x.2.1 * Q₀ x) (G x)
    linarith only [h₁, h₂, hclose x hx]
  · have h₁ := hclose x hx
    rw [h, one_mul] at h₁
    have h₂ := abs_sub_le (Q x) (Q₀ x) (G x)
    have h₃ : |Q x - Q₀ x| ≤ ε := hQK x hx
    linarith only [h₁, h₂, h₃]

/-- Functions which are continuous on the unit carrier are integrable for finite measures carried by the
unit directions, and uniformly close functions have close integrals. -/
theorem abs_integral_sub_le_of_carrier {outer : ℝ} {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) {v w : WeylTestAmbient → ℝ} (hv : Continuous v)
    (hw : ContinuousOn w (highUnitCarrier (outer + 1))) {ε : ℝ}
    (h : ∀ᵐ x ∂μ, |v x.val - w x.val| ≤ ε) :
    Integrable (fun x : Carrier outer ↦ w x) μ ∧
      |(∫ x : Carrier outer, v x ∂μ) - ∫ x : Carrier outer, w x ∂μ| ≤ ε * μ.real univ := by
  have hmem (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  have hvi : Integrable (fun x : Carrier outer ↦ v x) μ :=
    (hv.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
    ((isCompact_highUnitCarrier _).isClosed.preimage continuous_subtypeVal).measurableSet
  have hwm : AEStronglyMeasurable (fun x : Carrier outer ↦ w x) μ := by
    have h' : ContinuousOn (fun x : Carrier outer ↦ w x)
        {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
      hw.comp continuous_subtypeVal.continuousOn fun x hx ↦ hx
    have h₂ := h'.aestronglyMeasurable (μ := μ) hS
    rwa [Measure.restrict_eq_self_of_ae_mem (hd.mono fun x hx ↦ hmem x hx)] at h₂
  have hdi : Integrable (fun x : Carrier outer ↦ v x - w x) μ :=
    Integrable.of_bound (hvi.aestronglyMeasurable.sub hwm) _ h
  have hwi : Integrable (fun x : Carrier outer ↦ w x) μ :=
    (hvi.sub hdi).congr (.of_forall fun x ↦ sub_sub_cancel (v x) (w x))
  have h' : ∀ᵐ x ∂μ, ‖v x.val - w x.val‖ ≤ ε := h
  refine ⟨hwi, ?_⟩
  rw [← integral_sub hvi hwi]
  exact norm_integral_le_of_norm_le_const h'

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

/-- A truncated test is bounded by the test at the times of the cutoff. -/
theorem abs_cut_le_of_tsupport (hδ : 0 < δ) {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) {G : ℕ → PT → ℝ} {m : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p : PT, p.1 ∈ tsupport (χ m) → |G m p| ≤ A) (p : PT) :
    |S.bandSumCut χ ζ ρ G m p| ≤ A := by
  classical
  let G' (m : ℕ) (p : PT) : ℝ := if p.1 ∈ tsupport (χ m) then G m p else 0
  have he : S.bandSumCut χ ζ ρ G m p = S.bandSumCut χ ζ ρ G' m p := by
    by_cases ht : p.1 ∈ tsupport (χ m)
    · simp only [bandSumCut, G', ht, ite_true]
    · simp only [bandSumCut, image_eq_zero_of_notMem_tsupport ht, zero_mul]
  rw [he]
  refine abs_cut_le hδ hχ hA (fun t _ _ x ↦ ?_) p
  by_cases ht : t ∈ tsupport (χ m)
  · simp only [G', ht, ite_true]
    exact h (t, x) ht
  · simp only [G', ht, ite_false, abs_zero]
    exact hA

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Symbols of small order which are eventually at most `A` in absolute value have pairings with the
state which are eventually at most `2 A B² + ε`, where `B` bounds the state. -/
theorem eventually_pairing_le_of_sup {f : ℕ → PT → ℝ} {s : ℝ} (hf : VanishCloseBandSumSymbol K s f)
    (hs : 0 ≤ s) (hs₁ : 28 * s < 1) {A : ℝ} (hA : 0 < A) (hfA : ∀ᶠ m in atTop, ∀ p, |f m p| ≤ A)
    {B : ℝ} (hB : 0 < B) (hBb : ∀ i m, lpNorm (S.bandSumState m i) 2
      (Measure.prod (volume : Measure ℝ) (volume : Measure Space)) ≤ B) {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) :
    ∀ᶠ m in atTop, ‖Pair (f m) (S.bandSumState m i) (S.bandSumState m j)‖ ≤ 2 * A * B ^ 2 + ε := by
  classical
  let P (m : ℕ) : Prop := ∀ p, |f m p| ≤ A
  let f' (m : ℕ) : PT → ℝ := if P m then f m else fun _ ↦ 0
  have hcase (m : ℕ) : f' m = f m ∨ f' m = fun _ ↦ 0 := by
    by_cases h : P m
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hf' : VanishCloseBandSumSymbol K s f' := by
    refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m t y ξ hy ↦ ?_, C, hC, fun m t r hr y ξ ↦ ?_⟩ <;>
      rcases hcase m with h | h <;> rw [h]
    · exact hf.smooth m
    · exact contDiff_const
    · exact hf.compact m
    · exact HasCompactSupport.zero
    · exact hf.exterior m t y ξ hy
    · exact hj m t r hr y ξ
    · have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by simp
      rw [hz, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  have hfA' (m : ℕ) (p : PT) : |f' m p| ≤ A := by
    by_cases h : P m
    · rw [show f' m = f m from ite_eq_left h]
      exact h p
    · rw [show f' m = fun _ ↦ 0 from ite_eq_right h, abs_zero]
      exact hA.le
  have hi := hS.state_free i
  have hj' := hS.state_free j
  filter_upwards [eventually_norm_bandSumPairing_le hS.isCompact hf' hs hs₁ hi.1 hi.2 hj'.1 hj'.2.1 hA
    hfA' hB (hBb i) (hBb j) hε, hfA] with m h₁ h₂
  rwa [show f' m = f m from ite_eq_left h₂] at h₁

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
