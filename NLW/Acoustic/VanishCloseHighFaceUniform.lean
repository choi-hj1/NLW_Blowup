module

public import NLW.Acoustic.VanishCloseHighFaceClose

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceClose
import all NLW.Acoustic.VanishCloseHighFaceFamily
import all NLW.Acoustic.VanishCloseHighFaceSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform convergence of the symbols on the support of the test

Section 8.7, for (8.13) on the face `k = ∞`: the symbols of the members, below the cutoff frequency,
converge uniformly to their limits on the carrier, up to `l = ∞` (`l` is the relative frequency `k̂`
of the paper), under the hypotheses of `eventually_highLimit_close`.

* `nonempty_highLimitData`: the numerical data of the limit exist.
* `continuousOn_highCarrierLimit`, `highCarrierLimit_zero`: the limit function is continuous on the
  unit carrier and zero for `l ≤ l₀`.
* `eventually_highLimit_close`: the uniform convergence.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- The numerical data of the limit: a common bound `M'` and ellipticity `κ'` of the parameters, a lower
bound `κ₂ ≤ 1` of the comparison length, and the threshold `l₀` below which the test is zero. -/
structure HighLimitData {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ : ℝ)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (M κ c r₀ : ℝ) where
  M' : ℝ
  κ' : ℝ
  κ₂ : ℝ
  l₀ : ℝ
  M_le : M ≤ M'
  M_nonneg : 0 ≤ M'
  κ_pos : 0 < κ'
  κ_le : κ' ≤ κ
  κ₂_pos : 0 < κ₂
  κ₂_le : κ₂ ≤ 1
  l₀_pos : 0 < l₀
  l₀_le : l₀ ≤ 1 / 4
  small : 2 * l₀ / κ₂ * (c * √(1 + 3 * M')) < r₀
  length : ∀ w ∈ highUnitCarrier (outer + 1), κ₂ ≤ highCompareLength B w
  continuousOn : ContinuousOn (highCarrierChart L δ B) (highUnitCarrier (outer + 1))
  mem : ∀ w ∈ highUnitCarrier (outer + 1), highCarrierChart L δ B w ∈
    highParameters (outer + 1) M' κ'

theorem nonempty_highLimitData {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hp₀ : L.p₀ = 0) (δ : ℝ) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B)
    {κc : ℝ} (hκc : 0 < κc) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {M κ c r₀ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hr₀ : 0 < r₀) :
    Nonempty (HighLimitData L δ B M κ c r₀) := by
  obtain ⟨hcont, M₁, hM₁, κ₁, hκ₁, hmem⟩ := exists_highCarrier_bounds L hp₀ δ hB hκc hell
  let M' := max M M₁
  have hM' : 0 ≤ M' := hM₁.trans (le_max_right _ _)
  let κ₂ := min 1 ((2 * Real.pi)⁻¹ * √κc)
  have hκ₂ : 0 < κ₂ := lt_min one_pos
    (mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.sqrt_pos.mpr hκc))
  have hs : 0 < √(1 + 3 * M') := Real.sqrt_pos.mpr (by positivity)
  let l₀ := min (1 / 4) (r₀ * κ₂ / (4 * (c * √(1 + 3 * M'))))
  refine ⟨⟨M', min κ κ₁, κ₂, l₀, le_max_left _ _, hM', lt_min hκ hκ₁, min_le_left _ _, hκ₂,
    min_le_left _ _, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, fun w hw ↦
      (min_le_right _ _).trans (highCompareLength_ge hκc hell hw), hcont, fun w hw ↦
        highParameters_mono (le_max_right _ _) (min_le_right _ _) (hmem w hw)⟩⟩
  have h : l₀ ≤ r₀ * κ₂ / (4 * (c * √(1 + 3 * M'))) := min_le_right _ _
  have h' : 2 * l₀ / κ₂ * (c * √(1 + 3 * M')) ≤
      2 * (r₀ * κ₂ / (4 * (c * √(1 + 3 * M')))) / κ₂ * (c * √(1 + 3 * M')) := by gcongr
  refine h'.trans_lt ?_
  have he : 2 * (r₀ * κ₂ / (4 * (c * √(1 + 3 * M')))) / κ₂ * (c * √(1 + 3 * M')) = r₀ / 2 := by
    field_simp
    norm_num
  rw [he]
  exact half_lt_self hr₀

section Limit

variable {outer : ℝ} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {δ : ℝ}
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {M κ c r₀ : ℝ}
  (D : HighLimitData L δ B M κ c r₀) {Ψ : HighChart → ℝ}
  (hΨ : ∀ x ∈ highChartRegular c, ContinuousAt Ψ x) (hΨ₀ : ∀ x, x.radius c < r₀ → Ψ x = 0)

include hΨ₀ in
/-- On the unit carrier the limit is the value at the chart point. -/
theorem highCarrierLimit_eq (hc : 0 < c) {w : WeylTestAmbient} (hw : w ∈ highUnitCarrier (outer + 1)) :
    highCarrierLimit L δ B Ψ D.l₀ w = Ψ (highCarrierChart L δ B w) := by
  classical
  unfold highCarrierLimit
  split_ifs with hl
  · obtain ⟨hs, ha⟩ := scaleMul_small hw.2.2.2.2 hl D.l₀_le D.κ₂_pos (D.length w hw)
    exact (hΨ₀ _ ((HighChart.radius_le hc.le hs (HighChart.length_le (D.mem w hw)) ha).trans_lt
      D.small)).symm
  · rfl

include hΨ hΨ₀ in
/-- The limit is continuous on the unit carrier. -/
theorem continuousOn_highCarrierLimit (hc : 0 < c) :
    ContinuousOn (highCarrierLimit L δ B Ψ D.l₀) (highUnitCarrier (outer + 1)) := by
  have h : ContinuousOn Ψ (highParameters (outer + 1) D.M' D.κ') := fun x hx ↦
    (hΨ x (highParameters_subset D.κ_pos hc hx)).continuousWithinAt
  exact (h.comp D.continuousOn D.mem).congr fun w hw ↦ highCarrierLimit_eq D hΨ₀ hc hw

theorem highCarrierLimit_zero (Ψ : HighChart → ℝ) {w : WeylTestAmbient} (hl : w.2.2.2.2 ≤ D.l₀) :
    highCarrierLimit L δ B Ψ D.l₀ w = 0 := by
  classical
  unfold highCarrierLimit
  rw [ite_eq_left hl]

end Limit

/-- A continuous function of the slow parameter, the phases and the position is uniformly close to its
value at the slow parameter zero. -/
private theorem exists_slow_close {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {φ : ℝ × (TorusPhase × Space) → X} (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ρ₁ > (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, p < ρ₁ → ∀ θ ∈ torusPhaseSet,
      ∀ y ∈ closedBall (0 : Space) R, dist (φ (p, (θ, y))) (φ (0, (θ, y))) < ρ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (torusPhaseSet ×ˢ closedBall (0 : Space) R)) :=
    isCompact_Icc.prod (isCompact_torusPhaseSet.prod (isCompact_closedBall _ _))
  have hu := hK.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨ρ₁, hρ₁, h⟩ := Metric.uniformContinuousOn_iff.mp hu ρ hρ
  refine ⟨ρ₁, hρ₁, ?_⟩
  intro p hp hp₁ θ hθ y hy
  have m₁ : (p, (θ, y)) ∈ Icc (0 : ℝ) 1 ×ˢ (torusPhaseSet ×ˢ closedBall (0 : Space) R) :=
    mk_mem_prod hp (mk_mem_prod hθ hy)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have m₂ : ((0 : ℝ), (θ, y)) ∈ Icc (0 : ℝ) 1 ×ˢ (torusPhaseSet ×ˢ closedBall (0 : Space) R) :=
    mk_mem_prod h₀ (mk_mem_prod hθ hy)
  have hd : dist (p, (θ, y)) ((0 : ℝ), (θ, y)) < ρ₁ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
    exact hp₁
  exact h _ m₁ _ m₂ hd

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ c r₀ : ℝ}

/-- At slots `l ≤ l₀` the chart function is zero at the chart point of the member. -/
private theorem chart_zero (hL : S.VanishCloseHighCoefficients L M κ)
    (D : HighLimitData L δ Bcomp M κ c r₀) (hc : 0 < c) {Ψ : HighChart → ℝ}
    (hΨ₀ : ∀ x, x.radius c < r₀ → Ψ x = 0) (N : ℕ → ℝ) (m : ℕ) {p : PT} (ht : 0 < p.1)
    (hy : p.2.1 ∈ closedBall (0 : Space) (outer + 1)) (hξ : p.2.2 ≠ 0)
    (hl : S.highSlot m p ≤ D.l₀) :
    Ψ (S.highChartPoint N m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2)) = 0 := by
  have hJ := japaneseBracket_pos p.2.2
  have hh := S.highScale_pos m p.1
  have hk := D.length _ (S.highSlotPoint_mem m hy hξ)
  obtain ⟨hK, hKsq⟩ := S.slotLength_sq m p hξ (D.κ₂_pos.trans_le hk)
  set K := √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) with hKdef
  have hslot : S.highSlot m p = S.highScale m p.1 * K / (1 + S.highScale m p.1 * K) := rfl
  have ha : 0 < S.highScale m p.1 * K := mul_pos hh hK
  have hJsq : J p.2.2 ^ 2 = 1 + ‖p.2.2‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  have hKJ : D.κ₂ * J p.2.2 ≤ K := by
    refine le_of_sq_le_sq ?_ hK.le
    rw [mul_pow, hJsq, hKsq]
    have h₁ : D.κ₂ ^ 2 ≤ 1 := pow_le_one₀ D.κ₂_pos.le D.κ₂_le
    have h₂ := pow_le_pow_left₀ D.κ₂_pos.le hk 2
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖p.2.2‖)]
  have h₁ : S.highScale m p.1 * K ≤ 2 * D.l₀ := by
    rw [hslot, div_le_iff₀ (by positivity)] at hl
    nlinarith only [hl, D.l₀_le, ha]
  have hs : S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2) ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ one_pos)⟩
  refine hΨ₀ _ (lt_of_le_of_lt (HighChart.radius_le hc.le hs ?_ ?_) D.small)
  · have h := hL.root_le m ht p.2
    have he := highRootAt_eq (b := S.metric (S.σ m)) (B := S.drift (S.σ m)) (t := p.1)
      (θ := S.highPhase m p.1) (h := S.highScale m p.1) (R := N m) (ν := S.highRate m p.1) hJ
        (p.2.1, (J p.2.2)⁻¹ • p.2.2)
    simp only [smul_inv_smul₀ hJ.ne'] at he
    rw [Prod.mk.eta, mul_comm] at he
    rw [he] at h
    refine (le_of_mul_le_mul_right h hJ).trans (Real.sqrt_le_sqrt ?_)
    linarith only [D.M_le]
  · change S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2) /
      (1 - S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2)) ≤ 2 * D.l₀ / D.κ₂
    have he : S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2) /
        (1 - S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2)) =
          S.highScale m p.1 * J p.2.2 := by
      have hd : 0 < 1 + S.highScale m p.1 * J p.2.2 := by positivity
      have h2 : 1 - S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2) =
          1 / (1 + S.highScale m p.1 * J p.2.2) := by
        rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
        ring
      rw [h2, div_div_div_cancel_right₀ hd.ne', div_one]
    rw [he, le_div_iff₀ D.κ₂_pos]
    calc _ = S.highScale m p.1 * (D.κ₂ * J p.2.2) := by ring
      _ ≤ S.highScale m p.1 * K := mul_le_mul_of_nonneg_left hKJ hh.le
      _ ≤ _ := h₁

/-- At slots `l > l₀` the covector is large. -/
private theorem exists_bracket_large (hB : Continuous Bcomp) (hδ : 0 ≤ δ) {l₀ : ℝ} (hl₀ : 0 < l₀) :
    ∃ K₁ > (0 : ℝ), ∀ (m : ℕ) (p : PT), 0 < p.1 → p.2.1 ∈ closedBall (0 : Space) (outer + 1) →
      l₀ < S.highSlot m p → (J p.2.2)⁻¹ ≤ K₁ * S.k (S.σ m) := by
  obtain ⟨MB, hMB⟩ := ((isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) (outer + 1))).image hB).isBounded.exists_norm_le
  let M₂ := max MB 0
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  have hs : 0 < √(1 + M₂) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨√(1 + M₂) / l₀, by positivity, fun m p ht hy hl ↦ ?_⟩
  have hJ := japaneseBracket_pos p.2.2
  have hh := S.highScale_pos m p.1
  let η := (2 * Real.pi)⁻¹ • p.2.2
  let T := Bcomp ((S.bandPhase m p.1).1, p.2.1)
  have hT : ‖T‖ ≤ M₂ := (hMB _ ⟨((S.bandPhase m p.1).1, p.2.1),
    ⟨graph_join_large_rebased_phase_mem rate L₁ L₂ _ p.1, hy⟩, rfl⟩).trans (le_max_left _ _)
  have hη : ‖η‖ ≤ ‖p.2.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  have hK : √(1 + ⟪η, T η⟫_ℝ) ≤ √(1 + M₂) * J p.2.2 := by
    rw [japaneseBracket, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h₁ : ⟪η, T η⟫_ℝ ≤ M₂ * ‖p.2.2‖ ^ 2 := by
      calc _ ≤ ‖η‖ * (‖T‖ * ‖η‖) := (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm η) (norm_nonneg _))
        _ = ‖T‖ * ‖η‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul hT (pow_le_pow_left₀ (norm_nonneg _) hη 2) (sq_nonneg _) hM₂
    nlinarith only [h₁, hM₂, sq_nonneg ‖p.2.2‖]
  have ha : 0 ≤ S.highScale m p.1 * √(1 + ⟪η, T η⟫_ℝ) := mul_nonneg hh.le (Real.sqrt_nonneg _)
  have h₂ : l₀ < S.highScale m p.1 * √(1 + ⟪η, T η⟫_ℝ) :=
    lt_of_lt_of_le hl (div_le_self ha (le_add_of_nonneg_right ha))
  have h₃ : l₀ ≤ S.k (S.σ m) * (√(1 + M₂) * J p.2.2) :=
    h₂.le.trans (mul_le_mul (S.highScale_le hδ m ht.le) hK (Real.sqrt_nonneg _) (S.k_pos _).le)
  rw [inv_le_iff_one_le_mul₀ hJ, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hl₀]
  linarith only [h₃]

/-- The ratio of the scales and the one recovered from the slot are close at large covectors. -/
private theorem slot_dist (m : ℕ) {p : PT} (hξ : p.2.2 ≠ 0) (hn : 1 ≤ ‖p.2.2‖) {κ₂ : ℝ}
    (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ 1) (hk : κ₂ ≤ highCompareLength Bcomp (S.highSlotPoint m p)) :
    dist (S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2))
      (compactScaleMul (S.highSlot m p) (highCompareLength Bcomp (S.highSlotPoint m p))⁻¹) ≤
        ((κ₂ ^ 2)⁻¹ + 2) * (J p.2.2)⁻¹ ^ 2 := by
  obtain ⟨hK, hKsq⟩ := S.slotLength_sq m p hξ (hκ₂.trans_le hk)
  have he := ratio_scaleMul (k := highCompareLength Bcomp (S.highSlotPoint m p))
    (mul_pos (S.highScale_pos m p.1) hK)
  have hs : compactScaleMul (S.highSlot m p) (highCompareLength Bcomp (S.highSlotPoint m p))⁻¹ = _ := he
  rw [hs, Real.dist_eq]
  exact highRatio_close (S.highScale_pos m p.1) (japaneseBracket_pos _) hn (by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]) hK hKsq hκ₂ hκ₂' hk

/-- The one-jet of the coefficients is close to the frozen one at small scales. -/
private theorem coeff_dist (hL : S.VanishCloseHighSymbols L) (hδ : 0 ≤ δ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k₁ > (0 : ℝ), ∀ m, S.k (S.σ m) < k₁ → ∀ t ∈ S.highTimes m, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      dist (highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (t, y))
        (highSymbolJet L δ (0, (S.highPhase m t, y))) < ρ := by
  obtain ⟨ρ₁, hρ₁, hjet⟩ := exists_slow_close (R := outer + 1) (continuous_highSymbolJet L δ) hρ
  refine ⟨min 1 (ρ₁ ^ 2), lt_min one_pos (pow_pos hρ₁ 2), fun m hm t ht y hy ↦ ?_⟩
  have hH : S.bandScale m t ≤ S.k (S.σ m) := (carrierScale_mem_Icc (S.k_pos _).le hδ ht.1.le).2
  have hslow₁ : S.highSlow m t ≤ 1 :=
    Real.sqrt_le_one.mpr (hH.trans (hm.le.trans (min_le_left _ _)))
  have hslow₂ : S.highSlow m t < ρ₁ :=
    (Real.sqrt_lt' hρ₁).mpr (hH.trans_lt (hm.trans_le (min_le_right _ _)))
  have h := hjet (S.highSlow m t) ⟨Real.sqrt_nonneg _, hslow₁⟩ hslow₂ _ (S.highPhase_mem m t) y hy
  exact (congrArg (fun X ↦ dist X (highSymbolJet L δ (0, (S.highPhase m t, y))))
    (hL.coeff_eq m ht y)).trans_lt h

/-- The distance of the chart point of the member, without the cutoff, from that of the carrier. -/
private theorem chart_dist (N : ℕ → ℝ) (m : ℕ) (p : PT) {ρ : ℝ} (hρ : 0 < ρ)
    (d₁ : dist (highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (p.1, p.2.1))
      (highSymbolJet L δ (0, (S.highPhase m p.1, p.2.1))) < ρ)
    (d₂ : dist (S.highScale m p.1 * J p.2.2 / (1 + S.highScale m p.1 * J p.2.2))
      (compactScaleMul (S.highSlot m p) (highCompareLength Bcomp (S.highSlotPoint m p))⁻¹) < ρ)
    (d₃ : dist (S.highRate m p.1) 0 < ρ)
    (d₄ : dist ((J p.2.2)⁻¹ • p.2.2) (‖p.2.2‖⁻¹ • p.2.2) < ρ) (d₅ : dist (J p.2.2)⁻¹ 0 < ρ) :
    dist (S.highChartPoint N m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2)).flat
      (highCarrierChart L δ Bcomp (S.highSlotPoint m p)) < ρ := by
  have dθ : dist (S.highPhase m p.1) (S.highPhase m p.1) < ρ := by rwa [dist_self]
  have dy : dist p.2.1 p.2.1 < ρ := by rwa [dist_self]
  have dz : dist (0 : ℝ) 0 < ρ := by rwa [dist_self]
  exact max_lt d₁ (max_lt (max_lt dθ (max_lt dy (max_lt d₂ (max_lt dz d₃)))) (max_lt d₄ d₅))

/-- Section 8.7, for (8.13) on the face `k = ∞`: below the cutoff frequency the symbols of the
members converge uniformly to their limits on the carrier, up to `l = ∞`. The symbol `Q` is a fixed
continuous function `Ψ` of the chart point, which does not see the cutoff where it is one, is zero
for compact radius below `r₀`, and `Q` is zero at the zero covector. -/
theorem eventually_highLimit_close (hL : S.VanishCloseHighCoefficients L M κ)
    (D : HighLimitData L δ Bcomp M κ c r₀) (hδ : 0 < δ) (hc : 0 < c)
    (hB : Continuous Bcomp) {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m)
    {Ψ : HighChart → ℝ} (hΨ : ∀ x ∈ highChartRegular c, ContinuousAt Ψ x)
    (hΨ₀ : ∀ x, x.radius c < r₀ → Ψ x = 0)
    (hflat : ∀ x : HighChart, 1 < 4 * ((1 - x.2.1.2.2.2.1) ^ 2 / x.cutoffDen) - 1 → Ψ x = Ψ x.flat)
    {Q : ℕ → PT → ℝ} (hc₀ : 0 < highSmall δ c r₀ M)
    (hQ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ t, 0 < t → ∀ r, 0 < r → ∀ w : Space × Space,
      w.2 ≠ 0 → Q m (t, w.1, r • w.2) = Ψ (S.highChartPoint N m t r w))
    (hQ₀ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ p : PT, 0 < p.1 → p.2.2 = 0 → Q m p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ S.highTimes m → p.2.1 ∈ closedBall (0 : Space) (outer + 1) →
      J p.2.2 < N m → |Q m p - highCarrierLimit L δ Bcomp Ψ D.l₀ (S.highSlotPoint m p)| ≤ ε := by
  let P := highParameters (outer + 1) D.M' D.κ'
  have hΨP : ContinuousOn Ψ P := fun x hx ↦
    (hΨ x (highParameters_subset D.κ_pos hc hx)).continuousWithinAt
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_highParameters _ _ _).uniformContinuousOn_of_continuous hΨP) ε hε
  obtain ⟨k₁, hk₁₀, hjet⟩ := S.coeff_dist hL.symbols hδ.le hρ
  obtain ⟨K₁, hK₁, hlarge⟩ := S.exists_bracket_large hB hδ.le D.l₀_pos
  let C₂ := (D.κ₂ ^ 2)⁻¹ + 2
  have hC₂ : 0 < C₂ := by
    have := D.κ₂_pos
    positivity
  let η := min (1 / 3) (min (ρ / 2) (ρ / (2 * C₂)))
  have hη : 0 < η := by positivity
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have h₁ : ∀ᶠ m in atTop, S.k (S.σ m) < min (highSmall δ c r₀ M) (min k₁ (η / K₁)) :=
    hk.eventually (gt_mem_nhds (by positivity))
  have h₂ : ∀ᶠ m in atTop, δ / (ρ / 2) < Real.log (1 / S.k (S.σ m)) :=
    ((S.tendsto_bandLog one_pos).congr fun m ↦ div_one _).eventually_gt_atTop _
  filter_upwards [h₁, h₂] with m hm hm₂ p ht' hy hJN
  have ht : 0 < p.1 := ht'.1
  have hm₁ : S.k (S.σ m) ≤ highSmall δ c r₀ M := hm.le.trans (min_le_left _ _)
  have hk₂ : S.k (S.σ m) < k₁ := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hk₃ : S.k (S.σ m) < η / K₁ := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hJ := japaneseBracket_pos p.2.2
  by_cases hξ : p.2.2 = 0
  · -- the zero covector has a small slot
    have hsl : S.highSlot m p ≤ D.l₀ := by
      by_contra! hl
      have h := hlarge m p ht hy hl
      rw [hξ, japaneseBracket, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one,
        inv_one] at h
      have h' := (lt_div_iff₀ hK₁).mp hk₃
      have h'' : η ≤ 1 / 3 := min_le_left _ _
      linarith only [h, h', h'']
    rw [hQ₀ m hm₁ p ht hξ, highCarrierLimit_zero D Ψ (show (S.highSlotPoint m p).2.2.2.2 ≤ D.l₀
      from hsl), sub_zero, abs_zero]
    exact hε.le
  have hx : (J p.2.2)⁻¹ • p.2.2 ≠ 0 := smul_ne_zero (inv_ne_zero hJ.ne') hξ
  have hchart := hQ m hm₁ p.1 ht (J p.2.2) hJ (p.2.1, (J p.2.2)⁻¹ • p.2.2) hx
  simp only [smul_inv_smul₀ hJ.ne', Prod.mk.eta] at hchart
  rcases le_or_gt (S.highSlot m p) D.l₀ with hl | hl
  · rw [hchart, S.chart_zero hL D hc hΨ₀ N m ht hy hξ hl, highCarrierLimit_zero D Ψ
      (show (S.highSlotPoint m p).2.2.2.2 ≤ D.l₀ from hl), sub_zero, abs_zero]
    exact hε.le
  -- large covectors
  have hw := S.highSlotPoint_mem m hy hξ
  have hinv : (J p.2.2)⁻¹ < η := (hlarge m p ht hy hl).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hK₁).mp hk₃))
  have hη₁ : η ≤ 1 / 3 := min_le_left _ _
  have hη₂ : η ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ ρ / (2 * C₂) := (min_le_right _ _).trans (min_le_right _ _)
  have hinv₀ : 0 < (J p.2.2)⁻¹ := inv_pos.mpr hJ
  have hn : 1 ≤ ‖p.2.2‖ := by
    have h3 : 3 ≤ J p.2.2 := by
      have h := (hinv.trans_le hη₁).le
      rw [one_div] at h
      exact (inv_le_inv₀ hJ (by norm_num)).mp h
    linarith only [h3, japaneseBracket_le_one_add_norm p.2.2]
  have hfl := hflat (S.highChartPoint N m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2))
    (HighChart.lt_of_frequency (one_pos.trans_le (hN m)) hJ (by
      simp only [smul_inv_smul₀ hJ.ne']
      exact (norm_le_japaneseBracket _).trans_lt hJN))
  rw [hchart, hfl, highCarrierLimit_eq D hΨ₀ hc hw, ← Real.dist_eq]
  have hmem₁ : S.highChartPoint N m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2) ∈
      highParameters (outer + 1) M κ :=
    highChartAt_mem (S.highScale_pos m p.1) (hN m) (highRate_mem hδ m hm₁ ht.le)
      (S.highPhase_mem m p.1) hy hn (hL.norm_coeff_le m ht p.2.1) (hL.elliptic m (p.1, p.2.1))
  refine (hunif _ (highParameters_flat (highParameters_mono D.M_le D.κ_le hmem₁)) _ (D.mem _ hw)
    ?_).le
  -- the distance of the chart points
  have d₁ := hjet m hk₂ p.1 ht' p.2.1 hy
  have d₂ := (S.slot_dist m hξ hn D.κ₂_pos D.κ₂_le (D.length _ hw)).trans_lt
    (show C₂ * (J p.2.2)⁻¹ ^ 2 < ρ from by
      have h₃ : (J p.2.2)⁻¹ ^ 2 ≤ (J p.2.2)⁻¹ := by
        rw [pow_two]
        exact mul_le_of_le_one_right hinv₀.le ((hinv.trans_le hη₁).le.trans (by norm_num))
      calc C₂ * (J p.2.2)⁻¹ ^ 2 ≤ C₂ * (ρ / (2 * C₂)) :=
            mul_le_mul_of_nonneg_left (h₃.trans (hinv.le.trans hη₃)) hC₂.le
        _ = ρ / 2 := by field_simp
        _ < ρ := half_lt_self hρ)
  have hν := highRate_mem hδ m hm₁ ht.le
  have d₃ : dist (S.highRate m p.1) 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hν.1]
    have hl₀ : 0 < Real.log (1 / S.k (S.σ m)) := (by positivity : 0 < δ / (ρ / 2)).trans hm₂
    have h : S.highRate m p.1 ≤ δ / Real.log (1 / S.k (S.σ m)) :=
      div_le_div_of_nonneg_left hδ.le hl₀ (le_add_of_nonneg_right (by positivity))
    refine h.trans_lt (((div_lt_iff₀ hl₀).mpr ?_).trans (half_lt_self hρ))
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hm₂
  have d₄ : dist ((J p.2.2)⁻¹ • p.2.2) (‖p.2.2‖⁻¹ • p.2.2) < ρ :=
    (highDirection_close hξ).trans_lt ((hinv.trans_le hη₂).trans (half_lt_self hρ))
  have d₅ : dist (J p.2.2)⁻¹ 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hinv₀]
    exact (hinv.trans_le hη₂).trans (half_lt_self hρ)
  exact S.chart_dist N m p hρ d₁ d₂ d₃ d₄ d₅

end GraphJoinFailureSequence

end NLW
