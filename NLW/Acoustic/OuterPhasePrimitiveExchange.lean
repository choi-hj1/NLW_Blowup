module

public import NLW.Acoustic.OuterPhasePrimitiveOutSide
import all NLW.Acoustic.OuterPhasePrimitiveInward
import all NLW.Acoustic.OuterPhaseExpandOutgoingTerm
import all NLW.Acoustic.OuterPhasePrimitiveNearOne
import NLW.Acoustic.OuterPhasePrimitiveSwap
import NLW.Acoustic.OuterPhasePrimitiveCut
import NLW.Angular.OutgoingRoot
import NLW.Angular.OutgoingIncident
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exchange of the inward for the outgoing waves near `κ = 1`

Theorem 2: the inward and the outgoing waves agree at `κ = 1`. For `1 - ε ≤ κ ≤ 1` the sum of the
leading inward terms of a history and the sum of its outgoing terms differ by a profile which has a
description without waves and an error `C ε`.
-/

public section

noncomputable section

open Filter Function Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

variable {N Λ : ℕ}

/-- The radial frequencies and the phases of an inward and of an outgoing wave near `κ = 1`. -/
private theorem root_bend_le (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (i : AngularIndex N) {κ ε : ℝ} (hκ : κ ≤ 1)
    (hε : 0 < ε) : |outgoingAngularRoot N Λ i κ - angularRadial N Λ i| ≤ 25 * (Λ : ℝ) ^ 4 * (1 - κ) ∧
      |outerPhaseExpandBend N Λ ε i κ| ≤ 25 * (Λ : ℝ) ^ 4 * (1 - κ) / ε * (1 - κ) := by
  have hn : angularTemporal N i ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
  have hD (t : ℝ) (ht : t ≤ 1) : 0 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) t := by
    refine zero_lt_one.trans_le (one_le_outgoing_discriminant ?_ ht)
    unfold planarNormSq
    positivity
  have hone : outgoingAngularRoot N Λ i 1 = angularRadial N Λ i := outgoing_root_one _ _
  have hroot (t : ℝ) (ht : t ≤ 1) :
      |outgoingAngularRoot N Λ i t - angularRadial N Λ i| ≤ 25 * (Λ : ℝ) ^ 4 * (1 - t) := by
    have hd : ∀ x ∈ Icc t 1, DifferentiableAt ℝ (outgoingAngularRoot N Λ i) x := fun x hx ↦
      (hasDerivAt_outgoing_root hn (hD x hx.2)).differentiableAt
    have hb : ∀ x ∈ Icc t 1, ‖deriv (outgoingAngularRoot N Λ i) x‖ ≤ 25 * (Λ : ℝ) ^ 4 := by
      intro x hx
      have h₁ : deriv (outgoingAngularRoot N Λ i) x = outgoingAngularRoot N Λ i x ^ 2 /
          (angularTemporal N i - 2 * (x - 1) * outgoingAngularRoot N Λ i x) :=
        (hasDerivAt_outgoing_root hn (hD x hx.2)).deriv
      rw [h₁, Real.norm_eq_abs]
      exact (root_le hN hΛ hx.2).2.2
    have h := (convex_Icc t 1).norm_image_sub_le_of_norm_deriv_le hd hb (right_mem_Icc.mpr ht)
      (left_mem_Icc.mpr ht)
    rwa [hone, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.mpr ht)] at h
  refine ⟨hroot κ hκ, ?_⟩
  have hd : ∀ x ∈ Icc κ 1, DifferentiableAt ℝ (outerPhaseExpandBend N Λ ε i) x := fun x hx ↦
    (bend_deriv (Λ := Λ) (ε := ε) (i := i) hN hx.2).1.differentiableAt (by simp)
  have hb : ∀ x ∈ Icc κ 1, ‖deriv (outerPhaseExpandBend N Λ ε i) x‖ ≤ 25 * (Λ : ℝ) ^ 4 * (1 - κ) / ε := by
    intro x hx
    rw [(bend_deriv (Λ := Λ) (ε := ε) (i := i) hN hx.2).2.1, Real.norm_eq_abs, abs_div, abs_of_pos hε,
      abs_sub_comm]
    refine div_le_div_of_nonneg_right ((hroot x hx.2).trans ?_) hε.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hx.1]) (by positivity)
  have h := (convex_Icc κ 1).norm_image_sub_le_of_norm_deriv_le hd hb (right_mem_Icc.mpr hκ)
    (left_mem_Icc.mpr hκ)
  have h₁ : outerPhaseExpandBend N Λ ε i 1 = 0 := by
    rw [outerPhaseExpandBend, sub_self, mul_zero, intervalIntegral.integral_same, sub_zero, zero_div]
  rwa [h₁, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm κ 1,
    abs_of_nonneg (sub_nonneg.mpr hκ)] at h

/-- The regularity of a profile from that of its term. -/
private theorem contDiffAt_of_term {J : ℝ} (hJ : J ≠ 0) {F : ℝ × Space × ℝ → ℝ} {q : Profile} {z : ℝ}
    (h : ContDiffAt ℝ 2 (outerPhaseExpandTerm J F) (q, z)) : ContDiffAt ℝ 2 F (q.2.1, J • q.2.2, z) := by
  let P := ℝ × Space × ℝ
  let L : P → Profile × ℝ := fun x ↦ ((q.1, x.1, J⁻¹ • x.2.1), x.2.2)
  have hL : ContDiff ℝ 2 L := (contDiff_const.prodMk (contDiff_fst.prodMk
    (contDiff_snd.fst.const_smul J⁻¹))).prodMk contDiff_snd.snd
  have hq : L (q.2.1, J • q.2.2, z) = (q, z) := by
    change ((q.1, q.2.1, J⁻¹ • (J • q.2.2)), z) = (q, z)
    rw [inv_smul_smul₀ hJ]
  have h₂ : ContDiffAt ℝ 2 (outerPhaseExpandTerm J F ∘ L) (q.2.1, J • q.2.2, z) :=
    ContDiffAt.comp (q.2.1, J • q.2.2, z) (by rw [hq]; exact h) hL.contDiffAt
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  change F x = F (x.1, J • (J⁻¹ • x.2.1), x.2.2)
  rw [smul_inv_smul₀ hJ]

/-- Two amplitudes which are close to the same trigonometric model at close phases. -/
private theorem amplitude_sub_le {d d' T C h b e χ : ℝ} {φ : ℝ → ℝ} {z z' : ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ |x - y|) (h₁ : |d + T * φ z| ≤ C * h) (h₂ : |d' + T * φ z'| ≤ C * h)
    (hT : |T| ≤ b) (hz : |z - z'| ≤ e * h) (hχ : |χ| ≤ 1) :
    |χ * d - χ * d'| ≤ (2 * C + b * e) * h := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hT
  have h₃ : d - d' = (d + T * φ z) - (d' + T * φ z') - T * (φ z - φ z') := by ring
  have h₄ : |T * (φ z - φ z')| ≤ b * (e * h) := by
    rw [abs_mul]
    exact mul_le_mul hT ((hφ z z').trans hz) (abs_nonneg _) hb
  rw [← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hχ).trans ?_
  rw [h₃]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith only [h₁, h₂, h₄]

namespace SeedTaperHistory

variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The amplitudes of an inward and of an outgoing wave for `1 - ε ≤ κ ≤ 1` differ by `O(ε)`. -/
private theorem exists_amplitudes_close (hN' : 2457600 ≤ N) : ∃ C ≥ (0 : ℝ), ∀ u : H.Index,
    4 ≤ radialCut u.eps → ∀ (x : H.OuterPhaseInwardIndex u) (θ : Angles),
      ∀ κ ∈ Icc (1 - u.eps) 1, u.start < κ → ∀ n : UnitSphere,
        let p : Profile := (0, κ, (n : Space))
        let ϑ := rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)
        let ϑ' := rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)
        let Φ := outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x)
        let Φ' := outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x)
        ContDiffAt ℝ 2 Φ (p, ϑ p) → ContDiffAt ℝ 2 Φ' (p, ϑ' p) →
          let w := outerPhaseWaveAt u.radius u.eps Φ ϑ p
          let w' := outerPhaseWaveAt u.radius u.eps Φ' ϑ' p
          |w.first - w'.first| ≤ C * u.eps ∧ |w.second - w'.second| ≤ C * u.eps := by
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  have hΛ₂ : 0 < Λ := hΛ₁
  obtain ⟨B, -, hB⟩ := H.envelope_bound
  obtain ⟨b, hb, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨C, hC, hnear⟩ := exists_outerPhase_potentials_near_one hN' hΛ₂ (le_max_right (B 1) 0)
  set C' : ℝ := 2 * C + 245760 * 16 * (25 * (Λ : ℝ) ^ 4) with hC'
  have hC₀ : 0 ≤ C' := by positivity
  refine ⟨C', hC₀, ?_⟩
  intro u hK x θ κ hκ hstart n p ϑ ϑ' Φ Φ' hΦ hΦ' w w'
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  have hκ₀ : 0 ≤ κ := by linarith only [hκ.1, he₁]
  set h := 1 - κ with hh
  have hh₀ : 0 ≤ h := sub_nonneg.mpr hκ.2
  have hhε : h ≤ u.eps := by linarith only [hh, hκ.1]
  set lam := (H.packet u).envelope x.1
  set Y : Space := u.radius • (n : Space) with hY
  set y := frameProjection ((H.packet u).centers x.1) Y
  have hlam : ContDiff ℝ ∞ lam := (H.packet u).envelope_smooth x.1
  have hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1 := (H.packet u).envelope_range x.1
  have hB₁ : ∀ x, ‖iteratedFDeriv ℝ 1 lam x‖ ≤ max (B 1) 0 := fun y ↦ (hB u x.1 1 y).trans (le_max_left _ _)
  obtain ⟨hin, hout⟩ := hnear lam hlam hr hB₁ x.2 κ ⟨hκ₀, hκ.2⟩ y
  have hshift : |outerPhaseExpandShift N Λ lam x.2 κ y| ≤ 1 / 4 :=
    OuterPhaseExpandQuarter.shift (H.quarter u x.1) x.2 hstart.le _
  set χ := H.outerPhaseExpandCut u x.1 Y
  have hχ : |χ| ≤ 1 := (hspace N Λ hN hΛ aStar d r H u x.1 Y).1
  -- The phases.
  have hbend : |ϑ p - ϑ' p| ≤ 25 * (Λ : ℝ) ^ 4 * h := by
    have h₁ : ϑ' p = ϑ p + outerPhaseExpandBend N Λ u.eps x.2 κ := rfl
    rw [h₁, sub_add_cancel_left, abs_neg]
    refine (root_bend_le hN₁ hΛ₁ x.2 hκ.2 he).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hh₀
    rw [div_le_iff₀ he]
    exact mul_le_mul_of_nonneg_left hhε (by positivity)
  -- The model.
  set T := incidentAmplitude N Λ lam y / (2 * angularRadial N Λ x.2) with hT
  have hT₁ : |T| ≤ 245760 * 16 := by
    have h₁ := (amplitude_bounds hN₁ hΛ₂ (le_max_right (B 1) 0) hlam hr hB₁).1 y
    have hΛR : (1 : ℝ) ≤ (Λ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hΛ₁)
    have h₂ := (angular_radial_bounds hN₁ (Λ : ℝ) x.2).1
    have h₃ : 1 / 16 ≤ 2 * angularRadial N Λ x.2 := by linarith only [h₂, hΛR]
    have h₄ : 0 < 2 * angularRadial N Λ x.2 := by linarith only [h₃]
    rw [hT, abs_div, abs_of_pos h₄, div_le_iff₀ h₄]
    linarith only [h₁, h₃]
  -- The amplitudes.
  have hcut : inwardRadialCutoff (κ / radialCut u.eps) = 1 := by
    refine inwardRadialCutoff_eq_one ?_
    rw [div_le_iff₀ (by linarith only [hK])]
    linarith only [hK, hκ.2]
  have hfin : (fun z ↦ H.outerPhaseInwardProfile u x (κ, Y, z)) =
      fun z ↦ χ * outerPhaseExpandPotential N Λ lam x.2 (κ, y, z) := by
    funext z
    change inwardRadialCutoff (κ / radialCut u.eps) * χ * _ = _
    rw [hcut, one_mul]
  have hfout : (fun z ↦ H.outerPhaseOutgoingProfile u x (κ, Y, z)) =
      fun z ↦ χ * outgoingAngularPrimitive N Λ lam x.2 (κ, y, z) := rfl
  obtain ⟨a₁, a₂⟩ := outerPhaseWaveAt_amplitudes (J := u.radius) (ε := u.eps) (p := p) (ϑ := ϑ)
    (F := H.outerPhaseInwardProfile u x) (contDiffAt_of_term hJ hΦ)
  obtain ⟨b₁, b₂⟩ := outerPhaseWaveAt_amplitudes (J := u.radius) (ε := u.eps) (p := p) (ϑ := ϑ')
    (F := H.outerPhaseOutgoingProfile u x) (contDiffAt_of_term hJ hΦ')
  change w.first = deriv (fun z ↦ H.outerPhaseInwardProfile u x (κ, Y, z)) (ϑ p) at a₁
  change w.second = deriv (deriv fun z ↦ H.outerPhaseInwardProfile u x (κ, Y, z)) (ϑ p) at a₂
  change w'.first = deriv (fun z ↦ H.outerPhaseOutgoingProfile u x (κ, Y, z)) (ϑ' p) at b₁
  change w'.second = deriv (deriv fun z ↦ H.outerPhaseOutgoingProfile u x (κ, Y, z)) (ϑ' p) at b₂
  rw [hfin, deriv_const_mul_field'] at a₁ a₂
  rw [hfout, deriv_const_mul_field'] at b₁ b₂
  rw [deriv_const_mul_field] at a₂ b₂
  have hfinal : C' * h ≤ C' * u.eps := mul_le_mul_of_nonneg_left hhε hC₀
  obtain ⟨c₁, c₂⟩ := hin (ϑ p) hshift
  obtain ⟨d₁, d₂⟩ := hout (ϑ' p)
  constructor
  · rw [a₁, b₁]
    refine (amplitude_sub_le (φ := Real.cos) Real.abs_cos_sub_cos_le (T := T) ?_ ?_ hT₁ hbend hχ).trans
      hfinal
    · rwa [hT, div_mul_eq_mul_div]
    · rwa [hT, div_mul_eq_mul_div]
  · rw [a₂, b₂]
    refine (amplitude_sub_le (φ := Real.sin) Real.abs_sin_sub_sin_le (T := -T) ?_ ?_
      (by rwa [abs_neg]) hbend hχ).trans hfinal
    · rwa [neg_mul, ← sub_eq_add_neg, hT, div_mul_eq_mul_div]
    · rwa [neg_mul, ← sub_eq_add_neg, hT, div_mul_eq_mul_div]

/-- The exchange of the waves. There is a constant `C`, depending on the history with `N ≥ 2457600`,
such that for `1 - ε ≤ κ ≤ 1`, `κ > 1 - ε^(1/8)`, `K ≥ 4` and all angles and points of the sphere
the difference of the leading inward terms and of the outgoing terms, over the waves of
`outerPhaseActiveSet`, has the description without waves with the error `C ε`. -/
theorem exists_outerPhase_exchange (hN' : 2457600 ≤ N) : ∃ C ≥ (0 : ℝ), ∀ u : H.Index,
    4 ≤ radialCut u.eps → ∀ θ : Angles, ∀ κ ∈ Icc (1 - u.eps) 1, u.start < κ → ∀ (n : UnitSphere)
      (w : ℕ → OuterPhaseWave), OuterPhaseLeading u.radius u.eps (C * u.eps) 0 0 ∅ w (fun q ↦
        ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
          (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)) q -
        ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
          (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q) κ n := by
  classical
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ₁
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  obtain ⟨K₁, hK₁, hin⟩ := H.exists_outerPhaseInward_active
  obtain ⟨K₂, hK₂, hout⟩ := H.exists_outerPhaseOutgoing_active hN'
  obtain ⟨C, hC, hamp⟩ := H.exists_amplitudes_close hN'
  have hc := one_le_outerPhaseExpandConst
  let K := outerPhaseExpandConst + (K₁ + K₂)
  have hK : 1 ≤ K := by
    simp only [K]
    linarith only [hc, hK₁, hK₂]
  have hK₁' : K₁ ≤ K := by
    simp only [K]
    linarith only [hc, hK₂]
  have hK₂' : K₂ ≤ K := by
    simp only [K]
    linarith only [hc, hK₁]
  let τ := C + 25 * (Λ : ℝ) ^ 4
  have hτ : 0 ≤ τ := by positivity
  refine ⟨4 * N * (4 * (K₁ + K₁ ^ 2)) + 4 * N * (4 * (K₂ + K₂ ^ 2)) + 4 * N * (3 * K ^ 2 * τ),
    by positivity, fun u hcutK θ κ hκ hstart n w ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hJ₀ : u.radius ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hterms := (hin u θ κ hstart n).1
  have hactive := hout u θ κ ⟨by linarith only [hκ.1, he₁], hκ.2⟩ n
  set s := H.outerPhaseActiveSet u n
  have hcard : (s.card : ℝ) ≤ 4 * N := H.card_outerPhaseActiveSet_le u n
  let V : H.OuterPhaseInwardIndex u → OuterPhaseWave := fun x ↦ outerPhaseWaveAt u.radius u.eps
    (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)) (0, κ, (n : Space))
  let V' : H.OuterPhaseInwardIndex u → OuterPhaseWave := fun x ↦ outerPhaseWaveAt u.radius u.eps
    (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) (0, κ, (n : Space))
  have h₁ := outerPhaseLeading_sum (w := V) s fun x hx ↦ (hterms x hx).leading hJ he he₁ hK₁ x rfl
  have h₂ := outerPhaseLeading_sum (w := V') s fun x hx ↦ (hactive.bound x hx).leading hJ he he₁ hK₂ x rfl
  have hclose : ∀ x ∈ s, OuterPhaseWaveClose K (τ * u.eps) (V x) (V' x) := by
    intro x hx
    obtain ⟨e₁, e₂⟩ := hamp u hcutK x θ κ hκ hstart n (hterms x hx).profile (hactive.bound x hx).profile
    have hle : C * u.eps ≤ τ * u.eps := by
      refine mul_le_mul_of_nonneg_right ?_ he.le
      simp only [τ]
      linarith only [show (0 : ℝ) ≤ 25 * (Λ : ℝ) ^ 4 by positivity]
    refine ⟨fun t r v ↦ ?_, fun t r v ↦ ?_, ⟨outgoingAngularRoot N Λ x.2 κ - angularRadial N Λ x.2, ?_,
      fun t r v ↦ ?_⟩, ?_, e₁.trans hle, e₂.trans hle⟩
    · rw [show (V x).phase t r v = _ from outerPhaseWaveAt_phase _ _ _ _ _ t r v]
      exact ((hterms x hx).phase_first t r v).trans (mul_le_mul_of_nonneg_right hK₁' (by positivity))
    · rw [show (V' x).phase t r v = _ from outerPhaseWaveAt_phase _ _ _ _ _ t r v]
      exact ((hactive.bound x hx).phase_first t r v).trans
        (mul_le_mul_of_nonneg_right hK₂' (by positivity))
    · refine (root_bend_le hN₁ hΛ₁ x.2 hκ.2 he).1.trans ?_
      have h₃ : 25 * (Λ : ℝ) ^ 4 * (1 - κ) ≤ 25 * (Λ : ℝ) ^ 4 * u.eps :=
        mul_le_mul_of_nonneg_left (by linarith only [hκ.1]) (by positivity)
      refine h₃.trans (mul_le_mul_of_nonneg_right ?_ he.le)
      simp only [τ]
      linarith only [hC]
    · rw [show (V x).phase t r v = _ from outerPhaseWaveAt_phase _ _ _ _ _ t r v,
        show (V' x).phase t r v = _ from outerPhaseWaveAt_phase _ _ _ _ _ t r v,
        H.outerPhaseInwardPhase_slice hN₁ u x θ, H.outerPhaseOutgoingPhase_slice hN₁ u x θ,
        (outerPhaseExpandOutPhase_deriv (N := N) (Λ := Λ) (J := u.radius) (ε := u.eps)
          (c := (H.packet u).centers x.1) (i := x.2) hN₁ hΛ₁ he.ne' hJ₀ hκ.2 θ (n : Space)).2.1 t r v]
      have h₃ : fderiv ℝ (fun q ↦ outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2 q +
          outerPhaseExpandConstant N Λ u.eps θ x.2) (0, κ, (n : Space)) =
            outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2 :=
        ((outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2).hasFDerivAt.add_const
          _).fderiv
      rw [h₃, outerPhaseExpandLinear_scaled he.ne' hJ₀]
      ring
    · refine (le_max_right _ _).trans ((hactive.waves.amplitude x hx).trans ?_)
      rw [mul_one]
      have hden : 1 ≤ (Λ : ℝ) ^ (7 / 2 : ℝ) * N :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΛR (by norm_num)) hNR
      refine (div_le_self (zero_le_one.trans hc) hden).trans ?_
      simp only [K]
      linarith only [hK₁, hK₂]
  have h₃ := h₁.sub_close h₂ he.le hK (mul_nonneg hτ he.le) hclose w
  rw [sub_zero] at h₃
  refine h₃.mono he.le ?_
  have k₁ := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * u.eps * (K₁ + K₁ ^ 2) by positivity)
  have k₂ := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * u.eps * (K₂ + K₂ ^ 2) by positivity)
  have k₃ := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 3 * K ^ 2 * (τ * u.eps) by positivity)
  linarith only [k₁, k₂, k₃]

end SeedTaperHistory

end NLW
