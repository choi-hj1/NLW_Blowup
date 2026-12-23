module

public import NLW.Acoustic.VanishCloseHighFaceApprox
public import NLW.Acoustic.VanishCloseHighFaceCutoff
public import NLW.Acoustic.VanishCloseHighFaceSup
public import NLW.Acoustic.VanishCloseHighFaceSymbol

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseHighFaceSymbol
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits of the pairings of symbols with a limit on `k = ∞`

Section 8.7, for (8.13) on the face `k = ∞`: symbols of order zero which converge uniformly to a
continuous function on the carrier, zero for small relative magnitudes `l` (the relative frequency
`k̂` of the paper) and where the spatial cutoff vanishes, have pairings with the signed modes
converging to the integrals of that function against the sign measures, under the hypotheses of
`tendsto_highSymbol_pairing`. The uniform convergence of the symbols is needed only below
frequencies `2 T m`, where the `T m` satisfy an assumed tail condition. It includes `l = ∞`.

* `GraphJoinFailureSequence.highSlotPoint`: the carrier point of a radian covector.
* `GraphJoinFailureSequence.tendsto_highSymbol_pairing`: the limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace VanishCloseHighSlices

variable {K : Set Space} {f g : ℕ → PT → ℝ}

/-- Differences keep the uniform jets. -/
theorem sub (hf : VanishCloseHighSlices K f) (hg : VanishCloseHighSlices K g) :
    VanishCloseHighSlices K fun n p ↦ f n p - g n p := by
  obtain ⟨C, hC, hj⟩ := hf.jets
  obtain ⟨D, hD, hc⟩ := hg.jets
  refine ⟨fun n ↦ (hf.measurable n).sub (hg.measurable n),
    fun n t ↦ (hf.smooth n t).sub (hg.smooth n t), fun n t y ξ hy ↦ ?_, C + D, add_nonneg hC hD,
    fun n t m hm y ξ ↦ ?_⟩
  · simp only [hf.exterior n t y ξ hy, hg.exterior n t y ξ hy, sub_zero]
  · have hd {f : ℕ → PT → ℝ} (hf : VanishCloseHighSlices K f) :
        ContDiffAt ℝ m (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) :=
      ((hf.smooth n t).comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).contDiffAt.of_le
        (by simp)
    have he := iteratedFDeriv_sub_apply (hd hf) (hd hg)
    change ‖iteratedFDeriv ℝ m ((fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) -
      fun x : Space × Space ↦ g n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C + D
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hj n t m hm y ξ) (hc n t m hm y ξ))

/-- The pairing of a difference. -/
theorem pairing_sub (hK : IsCompact K) (hf : VanishCloseHighSlices K f)
    (hg : VanishCloseHighSlices K g) (n : ℕ) {u v : FT → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    graphJoinMidpointPairing νs (vanishCloseHighAmp (fun p ↦ f n p - g n p)) u v =
      graphJoinMidpointPairing νs (vanishCloseHighAmp (f n)) u v -
        graphJoinMidpointPairing νs (vanishCloseHighAmp (g n)) u v := by
  have h := (hf.sub hg).pairing_add hK hg n hum hvm hu hv
  simp only [sub_add_cancel] at h
  rw [show (fun p ↦ f n p) = f n from rfl] at h
  rw [h, add_sub_cancel_right]

end VanishCloseHighSlices

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The carrier point of a radian covector on the face `k = ∞`. -/
@[expose] def highSlotPoint (m : ℕ) (p : PT) : WeylTestAmbient :=
  ((S.bandPhase m p.1).1, p.2.1, ‖p.2.2‖⁻¹ • p.2.2, (1, S.highSlot m p))

/-- Slot points of nonzero covectors, with position in the ball of radius `outer + 1`, lie in the
unit carrier. -/
theorem highSlotPoint_mem (m : ℕ) {p : PT} (hy : p.2.1 ∈ closedBall (0 : Space) (outer + 1))
    (hξ : p.2.2 ≠ 0) : S.highSlotPoint m p ∈ highUnitCarrier (outer + 1) := by
  have hs : 0 ≤ S.highScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) :=
    mul_nonneg (S.highScale_pos m p.1).le (Real.sqrt_nonneg _)
  refine ⟨graph_join_large_rebased_phase_mem rate L₁ L₂ _ p.1, hy, ?_, ⟨zero_le_one, le_rfl⟩,
    div_nonneg hs (by positivity), (div_le_one (by positivity)).mpr (by linarith only [])⟩
  exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hξ)

/-- The compactified symbol at the slot point. -/
private theorem highCompactTest_eq_point {Q : WeylTestAmbient → ℝ}
    (hQ₁ : ∀ p y d u l, Q (p, y, d, (u, l)) = Q (p, y, d, (1, l))) (m : ℕ) {p : PT}
    (hp : 3 ≤ ‖(2 * Real.pi)⁻¹ • p.2.2‖ ∨ Q (S.highSlotPoint m p) = 0) :
    S.highCompactTest Q m p = graphSourceCutoff ho (lt_add_one outer) p.2.1 *
      Q (S.highSlotPoint m p) := by
  rw [S.highCompactTest_eq_slot hQ₁]
  change _ * (_ * Q (S.highSlotPoint m p)) = _
  rcases hp with hp | hp
  · have hc : graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
      have h' := mem_ball_zero_iff.mp
        ((graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).2.2.1 h)
      linarith only [h', hp]
    rw [hc, sub_zero, one_pow, one_mul]
  · rw [hp, mul_zero]

/-- The integral of a smooth test near `G` over a measure carried by unit directions and by the ball where
the spatial cutoff is one. -/
private theorem abs_integral_test_sub_le {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer)
    {G Q : WeylTestAmbient → ℝ} (hG : ContinuousOn G (highUnitCarrier (outer + 1)))
    (hQ : Continuous Q) {ε : ℝ}
    (h : ∀ x ∈ highUnitCarrier (outer + 1), graphSourceCutoff ho (lt_add_one outer) x.2.1 = 1 →
      |Q x - G x| ≤ ε) :
    |(∫ x : Carrier outer, Q x ∂μ) - ∫ x : Carrier outer, G x ∂μ| ≤ ε * μ.real univ := by
  have hmem : ∀ᵐ x ∂μ, x.val ∈ highUnitCarrier (outer + 1) := hdir.mono fun x hx ↦
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  have hd : ∀ᵐ x ∂μ, ‖Q x.val - G x.val‖ ≤ ε := by
    filter_upwards [hmem, hball] with x hx hb
    exact h _ hx ((graph_source_cutoff_spec ho (lt_add_one outer)).2.2.2.2 _
      (mem_closedBall_zero_iff.mpr hb))
  have hQi : Integrable (fun x : Carrier outer ↦ Q x) μ :=
    (hQ.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
    ((isCompact_highUnitCarrier _).isClosed.preimage continuous_subtypeVal).measurableSet
  have hGm : AEStronglyMeasurable (fun x : Carrier outer ↦ G x) μ := by
    have h' : ContinuousOn (fun x : Carrier outer ↦ G x)
        {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
      hG.comp continuous_subtypeVal.continuousOn fun x hx ↦ hx
    have h₂ := h'.aestronglyMeasurable (μ := μ) hS
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h₂
  have hdi : Integrable (fun x : Carrier outer ↦ Q x - G x) μ :=
    Integrable.of_bound (hQi.aestronglyMeasurable.sub hGm) ε hd
  have hGi : Integrable (fun x : Carrier outer ↦ G x) μ :=
    (hQi.sub hdi).congr (.of_forall fun x ↦ sub_sub_cancel (Q x) (G x))
  rw [← integral_sub hQi hGi]
  exact norm_integral_le_of_norm_le_const hd

/-- Section 8.7, for (8.13) on the face `k = ∞`: symbols of order zero with a limit `G` on the
carrier have pairings with a signed mode converging to the integral of `G` against the sign measure.
The function `G` is continuous on the unit directions, zero for `l ≤ l₀` and where the spatial
cutoff is zero, and does not depend on the slot of `k`. The convergence is assumed uniform below the
frequencies `2 T m`, where `T` satisfies the tail hypothesis `hT` (compare `exists_frequency_tail`).
The sign measure is assumed to be carried by unit directions and by the ball of radius `outer`. -/
theorem tendsto_highSymbol_pairing (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hZ : ∀ m, let l := S.σ m
      let X := (graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)).1
      let Y := (graphJoinSignedBracketPair (F (S.h l)) δ (S.k l) (S.v l)).2
      (Measurable X ∧ MemLp X 2 MFT) ∧ (Measurable Y ∧ MemLp Y 2 MFT))
    (plus : Bool) (hZm : ∀ m, Measurable (S.bandMode m plus))
    (hu : free_of_bounded_frequencies MFT fun m ↦ S.bandMode m plus)
    {χ : ℕ → ℝ → ℝ} (hχs : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
    (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
    (hχ₂ : ∀ᶠ m in atTop, ∀ t ∈ S.bandTimeSupport m, χ m t = 1)
    {T : ℕ → ℝ} (hT₁ : ∀ m, 1 ≤ T m) (hT : ∀ (q : ℕ → Slice) (A : ℝ),
      (∀ n t z ξ, ‖q n t z ξ‖ ≤ A) → (∀ n t z ξ, J ξ < T n → q n t z ξ = 0) →
        Tendsto (fun n ↦ graphJoinMidpointPairing νs (q n) (S.bandMode n plus) (S.bandMode n plus))
          atTop (𝓝 0))
    {s : ℕ → PT → ℝ} (hs : VanishCloseHighSlices (closedBall (0 : Space) (outer + 1)) s)
    (hss : ∀ m, ContDiff ℝ ∞ (s m)) {G : WeylTestAmbient → ℝ}
    (hG : ContinuousOn G (highUnitCarrier (outer + 1)))
    (hG₁ : ∀ p y d u l, G (p, y, d, (u, l)) = G (p, y, d, (1, l))) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hG₀ : ∀ x : WeylTestAmbient, x.2.2.2.2 ≤ l₀ → G x = 0)
    (hχG : ∀ x ∈ highUnitCarrier (outer + 1),
      graphSourceCutoff ho (lt_add_one outer) x.2.1 = 0 → G x = 0)
    (hst : ∀ m p, p.1 ∉ tsupport (χ m) → s m p = 0)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ tsupport (χ m) →
      p.2.1 ∈ closedBall (0 : Space) (outer + 1) → J p.2.2 < 2 * T m →
        |s m p - χ m p.1 * G (S.highSlotPoint m p)| ≤ ε)
    (hdir : ∀ᵐ x ∂(if plus then S.μPlus else S.μMinus), ‖x.val.2.2.1‖ = 1)
    (hball : ∀ᵐ x ∂(if plus then S.μPlus else S.μMinus), ‖x.val.2.1‖ ≤ outer) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs (vanishCloseHighAmp (s m)) (S.bandMode m plus)
      (S.bandMode m plus)).re) atTop
      (𝓝 (∫ x : Carrier outer, G x ∂(if plus then S.μPlus else S.μMinus))) := by
  classical
  let μ := if plus then S.μPlus else S.μMinus
  have hμ : IsFiniteMeasure μ := by
    cases plus
    · exact S.isFiniteMeasure_minus
    · exact S.isFiniteMeasure_plus
  let K := closedBall (0 : Space) (outer + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  obtain ⟨hχo, hχoc, -, hχo₁, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨B, hBu⟩ := hu.2.1
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hBu 0)
  let M₀ := μ.real univ
  have hM₀ : 0 ≤ M₀ := measureReal_nonneg
  let Cs := (1 + 6 * B) * B + 2 * M₀ + 3
  have hCs : 0 < Cs := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let e := ε / (2 * Cs)
  have he : 0 < e := by positivity
  obtain ⟨Q, hQ, hQ₁, hQ₀, hQG⟩ := exists_high_test_approx hG hG₁ hl₀ (fun x _ ↦ hG₀ x)
    hχo.continuous (fun y ↦ (hχo₁ y).1) (fun y ↦ (hχo₁ y).2) hχG he
  obtain ⟨k₀, hk₀, hW, hWs⟩ := S.exists_highCutCompact hQ₁ hκ hB hell hQ hQ₀ hδ (half_pos hl₀)
    hχs hχ hχ₁
  obtain ⟨k₁, hk₁, hlow⟩ := exists_highCompactLow hB.continuous (outer + 1) (half_pos hl₀)
  let W := S.highCutCompact Q χ k₀
  have hr : VanishCloseHighSlices K fun m p ↦ s m p - W m p := hs.sub hW
  have hκr := hr.mul_cutoff hT₁
  have hd := hr.sub hκr
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hsmall : ∀ᶠ m in atTop, S.k (S.σ m) ≤ min k₀ k₁ :=
    (hk.eventually (gt_mem_nhds (lt_min hk₀ hk₁))).mono fun _ h ↦ h.le
  -- the values of the difference below the cutoff frequency
  have hsup : ∀ᶠ m in atTop, ∀ p : PT,
      |vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p)| ≤ 3 * e := by
    filter_upwards [hclose e he, hsmall] with m hm hkm p
    have hT₀ : 0 < T m := zero_lt_one.trans_le (hT₁ m)
    have hc := vanishCloseFrequencyCutoff_mem (T m) p.2.2
    have h3 : 0 ≤ 3 * e := by positivity
    by_cases hξ : 3 * T m ^ 2 ≤ ‖p.2.2‖ ^ 2
    · rw [vanishCloseFrequencyCutoff_zero hT₀ hξ, zero_mul, abs_zero]
      exact h3
    rw [abs_mul, abs_of_nonneg hc.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ?_
    have hWp : W m p = χ m p.1 * S.highCompactTest Q m p := by
      simp only [W, highCutCompact, hkm.trans (min_le_left _ _), ite_true]
    by_cases ht : p.1 ∈ tsupport (χ m)
    swap
    · rw [hst m p ht, hWp, image_eq_zero_of_notMem_tsupport ht, zero_mul, sub_zero, abs_zero]
      exact h3
    by_cases hy : p.2.1 ∈ K
    swap
    · rw [show s m p = 0 from hs.exterior m p.1 p.2.1 p.2.2 hy,
        show W m p = 0 from hW.exterior m p.1 p.2.1 p.2.2 hy, sub_zero, abs_zero]
      exact h3
    have hJ : J p.2.2 < 2 * T m := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      have h1 := pow_le_pow_left₀ zero_le_one (hT₁ m) 2
      have h2 := not_le.mp hξ
      linarith only [h1, h2]
    have ht₀ : 0 < p.1 := hχ m ht
    have h₁ := hm p ht hy hJ
    have h₂ : |χ m p.1 * G (S.highSlotPoint m p) - W m p| ≤ 2 * e := by
      by_cases h : 3 ≤ ‖(2 * Real.pi)⁻¹ • p.2.2‖
      · rw [hWp, S.highCompactTest_eq_point hQ₁ m (.inl h), ← mul_sub, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ m p.1)).trans ?_
        have hne : p.2.2 ≠ 0 := fun h0 ↦ by
          rw [h0, smul_zero, norm_zero] at h
          linarith only [h]
        rw [abs_sub_comm]
        exact (hQG _ (S.highSlotPoint_mem m hy hne)).1
      · have hl : S.highSlot m p < l₀ / 2 := by
          by_contra! hl
          exact h (hlow _ ⟨S.highScale_pos m p.1, (S.highScale_le hδ.le m ht₀.le).trans
            (hkm.trans (min_le_right _ _))⟩ _ (graph_join_large_rebased_phase_mem rate L₁ L₂ _ p.1)
              _ hy _ hl)
        have hQz : Q (S.highSlotPoint m p) = 0 := hQ₀ _ hl.le
        have hGz : G (S.highSlotPoint m p) = 0 := hG₀ _ (hl.le.trans (half_le_self hl₀.le))
        rw [hWp, S.highCompactTest_eq_point hQ₁ m (.inr hQz), hQz, hGz, mul_zero, mul_zero,
          mul_zero, sub_zero, abs_zero]
        positivity
    have h₃ := abs_le.mp h₁
    have h₄ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith only [h₃.1, h₄.1], by linarith only [h₃.2, h₄.2]⟩
  have hf : ∀ m, ContDiff ℝ ∞ fun p : PT ↦
      vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p) := fun m ↦
    ((contDiff_vanishCloseFrequencyCutoff (zero_lt_one.trans_le (hT₁ m))).comp
      contDiff_snd.snd).mul ((hss m).sub (hWs m))
  have hfc : ∀ m, HasCompactSupport fun p : PT ↦
      vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p) := fun m ↦ by
    have hT₀ : 0 < T m := zero_lt_one.trans_le (hT₁ m)
    refine HasCompactSupport.intro ((hχc m).isCompact.prod
      (hK.prod (isCompact_closedBall (0 : Space) (2 * T m)))) fun p hp ↦ ?_
    by_cases hξ : p.2.2 ∈ closedBall (0 : Space) (2 * T m)
    · have hz : s m p - W m p = 0 := by
        by_cases ht : p.1 ∈ tsupport (χ m)
        · have hy : p.2.1 ∉ K := fun hy ↦ hp ⟨ht, hy, hξ⟩
          rw [show s m p = 0 from hs.exterior m p.1 p.2.1 p.2.2 hy,
            show W m p = 0 from hW.exterior m p.1 p.2.1 p.2.2 hy, sub_zero]
        · rw [hst m p ht, zero_sub, neg_eq_zero]
          simp only [W, highCutCompact, image_eq_zero_of_notMem_tsupport ht, zero_mul, ite_self]
      rw [hz, mul_zero]
    · have h := not_le.mp (mt mem_closedBall_zero_iff.mpr hξ)
      have h' := pow_le_pow_left₀ (by positivity) h.le 2
      rw [vanishCloseFrequencyCutoff_zero hT₀ (by nlinarith only [h', sq_nonneg (T m)]), zero_mul]
  obtain ⟨C, hC, hj⟩ := hκr.jets
  have hop := eventually_lpNorm_symbol_apply_le hK hy₀ hf hfc hκr.exterior hC hj hZm hu hBu
    (by positivity : 0 < 3 * e) hsup (pow_pos he 2)
  have htail := (Complex.continuous_re.tendsto 0).comp (hd.tendsto_pairing_of_tail hK hT
    fun n t y ξ hξ ↦ by
      rw [vanishCloseFrequencyCutoff_one (zero_lt_one.trans_le (hT₁ n))
        ((norm_le_japaneseBracket ξ).trans hξ.le), one_mul, sub_self])
  have hlim := S.tendsto_bandMode_compactTest hκ hB hell hZ plus (fun m ↦ ⟨hZm m, hu.1 m⟩) hQ hK hW
    ((hsmall.and hχ₂).mono fun m hm t ht y ξ ↦ by
      simp only [highCutCompact, hm.1.trans (min_le_left _ _), ite_true, hm.2 t ht, one_mul])
  have hint := abs_integral_test_sub_le (ho := ho) hdir hball hG hQ.continuous
    fun x hx h ↦ (hQG x hx).2 h
  filter_upwards [hop, (Metric.tendsto_nhds.mp htail) e he, (Metric.tendsto_nhds.mp hlim) e he]
    with m h₁ h₂ h₃
  let Z := S.bandMode m plus
  have hZ₂ : MemLp Z 2 MFT := hu.1 m
  let P (f : PT → ℝ) : ℂ := graphJoinMidpointPairing νs (vanishCloseHighAmp f) Z Z
  have e₁ : P (fun p ↦ s m p - W m p) = P (s m) - P (W m) :=
    hs.pairing_sub hK hW m (hZm m) (hZm m) hZ₂ hZ₂
  have e₂ := hr.pairing_sub hK hκr m (hZm m) (hZm m) hZ₂ hZ₂
  change P (fun p ↦ s m p - W m p - vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p)) =
    P (fun p ↦ s m p - W m p) - P (fun p ↦ vanishCloseFrequencyCutoff (T m) p.2.2 *
      (s m p - W m p)) at e₂
  have hcut : |(P fun p ↦ vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p)).re| ≤
      (1 + 6 * B) * e * B := by
    obtain ⟨-, hT₂, hI⟩ := compact_symbol_apply_memLp (hf m) (hfc m) (hZm m) hZ₂
    have hpair := midpoint_pairing_eq_apply (hI Z (hZm m) hZ₂).1
    change |(graphJoinMidpointPairing νs _ Z Z).re| ≤ _
    rw [show graphJoinMidpointPairing νs (vanishCloseHighAmp fun p ↦
      vanishCloseFrequencyCutoff (T m) p.2.2 * (s m p - W m p)) Z Z = _ from hpair]
    refine (abs_re_integral_mul_conj_le hT₂ hZ₂).trans (mul_le_mul (h₁.trans ?_) (hBu m)
      lpNorm_nonneg (by positivity))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h : 0 ≤ 12 * B * e ^ 2 := by positivity
    have h' : ((1 + 6 * B) * e) ^ 2 = e ^ 2 + (2 * (3 * e) * B) ^ 2 + 12 * B * e ^ 2 := by ring
    rw [h']
    exact le_add_of_nonneg_right h
  change |(P fun p ↦ s m p - W m p - vanishCloseFrequencyCutoff (T m) p.2.2 *
    (s m p - W m p)).re - (0 : ℂ).re| < e at h₂
  change |(P (W m)).re - ∫ x : Carrier outer, Q x ∂μ| < e at h₃
  change |(∫ x : Carrier outer, Q x ∂μ) - ∫ x : Carrier outer, G x ∂μ| ≤ 2 * e * M₀ at hint
  change |(P (s m)).re - ∫ x : Carrier outer, G x ∂μ| < ε
  rw [e₂, Complex.sub_re, Complex.zero_re, sub_zero, e₁, Complex.sub_re] at h₂
  have hee : Cs * e = ε / 2 := by
    simp only [e]
    field_simp
  have hee' : ((1 + 6 * B) * B + 2 * M₀ + 3) * e = ε / 2 := hee
  have a₁ := abs_le.mp hcut
  have a₂ := abs_lt.mp h₂
  have a₃ := abs_lt.mp h₃
  have a₄ := abs_le.mp hint
  have hx : (1 + 6 * B) * e * B + 2 * e * M₀ + 3 * e = ε / 2 := by linear_combination hee'
  exact abs_lt.mpr ⟨by linarith only [a₁.1, a₂.1, a₃.1, a₄.1, hx, he, hε],
    by linarith only [a₁.2, a₂.2, a₃.2, a₄.2, hx, he, hε]⟩

end GraphJoinFailureSequence

end NLW
