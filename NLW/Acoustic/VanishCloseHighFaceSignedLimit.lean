module

public import NLW.Acoustic.VanishCloseHighFaceTransport
public import NLW.Acoustic.VanishCloseHighFaceWindow

import all NLW.Acoustic.GraphJoinPlateauVanishing
import all NLW.Acoustic.LogFaceActualBalance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport equation (8.13) for the sign measures of the failure sequence

Section 8.7, (8.13) on the face `k = ∞`: the finite-scale signed equation passes to the sign
measures, for tests of the states up to `k̂ = ∞`, under the hypotheses of `highCarrier_identity`.

* `exists_highCutoffs`: the cutoffs in time and in the frequency.
* `highCarrier_identity`: the identity for the two limiting symbols on the carrier.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

/-- The times of a member are of the kind `highTimes`, and they form a compact set. -/
theorem bandTimeSupport_subset (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (m : ℕ) : IsCompact (S.bandTimeSupport m) ∧ S.bandTimeSupport m ⊆ S.highTimes m := by
  refine ⟨(S.v_isAdjointTest (S.σ m)).2.1.image continuous_fst, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨((S.v_isAdjointTest (S.σ m)).2.2 z hz).1, ?_⟩
  let u := S.u (S.σ m)
  have hu : tsupport (u : FT → ℝ) ⊆ Ioi a₀ ×ˢ ball (0 : Space) outer := u.property.2.2
  have h : tsupport (S.v (S.σ m)) ⊆ (fun z ↦ levelPhysicalCoordinates
      (adjointTimeRebase (S.s (S.σ m)) z)) ⁻¹' tsupport (u : FT → ℝ) := by
    refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h ↦ hx ?_)
      ((isClosed_tsupport _).preimage (levelPhysicalCoordinates.continuous.comp
        (adjointTimeRebase (S.s (S.σ m))).continuous))
    change ((u : FT → ℝ) (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ m)) x)) : ℂ) = 0
    rw [h, Complex.ofReal_zero]
  exact (hu (h hz)).1

/-- A smooth function which is one near a compact set of `highTimes` and supported there. -/
private theorem exists_time_cutoff (m : ℕ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ S.highTimes m ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ S.bandTimeSupport m, ψ =ᶠ[𝓝 t] fun _ ↦ 1 := by
  obtain ⟨hc, hs⟩ := S.bandTimeSupport_subset m
  let b := max 0 (a₀ - S.s (S.σ m))
  have hmem {t : ℝ} : t ∈ S.highTimes m ↔ b < t := by
    rw [max_lt_iff, sub_lt_iff_lt_add]
    rfl
  obtain ⟨t₁, ht₁, hmin⟩ : ∃ t₁, b < t₁ ∧ ∀ t ∈ S.bandTimeSupport m, t₁ ≤ t := by
    rcases (S.bandTimeSupport m).eq_empty_or_nonempty with h | h
    · exact ⟨b + 1, lt_add_one b, fun t ht ↦ absurd ht (h ▸ notMem_empty t)⟩
    · obtain ⟨t₁, ht₁, hle⟩ := hc.exists_isLeast h
      exact ⟨t₁, hmem.mp (hs ht₁), fun t ht ↦ hle ht⟩
  let d := (t₁ - b) / 3
  have hd : 0 < d := by
    have := sub_pos.mpr ht₁
    positivity
  have hb₁ : b + 3 * d = t₁ := by
    simp only [d]
    ring
  let ψ (t : ℝ) : ℝ := Real.smoothTransition ((t - (b + d)) / d)
  refine ⟨ψ, Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _), ?_,
    fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht ↦ ?_⟩
  · have hsub : tsupport ψ ⊆ Ici (b + d) := closure_minimal (fun t ht ↦ by
      by_contra h
      exact ht (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (not_le.mp h).le) hd.le))) isClosed_Ici
    exact fun t ht ↦ hmem.mpr ((lt_add_of_pos_right b hd).trans_le (hsub ht))
  · have h : b + 2 * d < t := by linarith only [hmin t ht, hb₁, hd]
    filter_upwards [lt_mem_nhds h] with r hr
    exact Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith only [hr]))

/-- Given `VanishCloseHighModes`, the cutoffs exist for every threshold `k₀ > 0` of the scale, and
can be taken zero at the members whose logarithm is below any given `ℓ₀`. -/
theorem exists_highCutoffs (hS : S.VanishCloseHighModes κc) {k₀ : ℝ} (hk₀ : 0 < k₀) (ℓ₀ : ℝ) :
    ∃ (χ : ℕ → ℝ → ℝ) (T : ℕ → ℝ), S.VanishCloseHighCutoffs k₀ χ T ∧
      ∀ m, Real.log (1 / S.k (S.σ m)) < ℓ₀ → χ m = 0 := by
  classical
  obtain ⟨χ₀, hχ, -⟩ := S.exists_common_band_slab_cutoffs (n := fun j ↦ (j : ℝ))
    tendsto_natCast_atTop_atTop zero_lt_one (fun _ ↦ 0)
  obtain ⟨T, -, hT₁, hT⟩ := exists_frequency_tail (u := fun plus m ↦ S.bandMode m plus)
    (fun plus m ↦ hS.measurable plus m) (fun plus m ↦ (hS.free plus).1 m)
  choose ψ hψs hψt hψb hψ₁ using fun m ↦ exists_time_cutoff (S := S) m
  let Good (m : ℕ) : Prop := S.k (S.σ m) ≤ k₀ ∧ ℓ₀ ≤ Real.log (1 / S.k (S.σ m))
  let χ (m : ℕ) : ℝ → ℝ := if Good m then fun t ↦ χ₀ m t * ψ m t else 0
  have hz (m : ℕ) (h : ¬Good m) : χ m = 0 := ite_eq_right h
  have hg (m : ℕ) (h : Good m) : χ m = fun t ↦ χ₀ m t * ψ m t := ite_eq_left h
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hgood : ∀ᶠ m in atTop, Good m := ((hk.eventually (gt_mem_nhds hk₀)).mono fun _ h ↦ h.le).and
    (((S.tendsto_bandLog one_pos).congr fun m ↦ div_one _).eventually_ge_atTop ℓ₀)
  refine ⟨χ, T, ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m t ↦ ?_, ?_, fun m hm ↦ ?_, hT₁,
    fun plus q A ↦ hT plus q A⟩, fun m hm ↦ hz m fun h ↦ (not_le.mpr hm) h.2⟩
  · by_cases h : Good m
    · rw [hg m h]
      exact (hχ m).1.mul (hψs m)
    · rw [hz m h]
      exact contDiff_const
  · by_cases h : Good m
    · rw [hg m h]
      exact (hχ m).2.1.mul_right
    · rw [hz m h]
      exact HasCompactSupport.zero
  · by_cases h : Good m
    · rw [hg m h]
      exact (tsupport_mul_subset_right (f := χ₀ m) (g := ψ m)).trans (hψt m)
    · rw [hz m h, tsupport_zero]
      exact empty_subset _
  · by_cases h : Good m
    · rw [hg m h]
      have h' := (hχ m).2.2.2.1 ⟨t, rfl⟩
      rw [abs_of_nonneg (mul_nonneg h'.1 (hψb m t).1)]
      exact (mul_le_of_le_one_right h'.1 (hψb m t).2).trans h'.2
    · rw [hz m h, Pi.zero_apply, abs_zero]
      exact zero_le_one
  · filter_upwards [hgood] with m hm t ht
    rw [hg m hm]
    filter_upwards [(hχ m).2.2.2.2 t ht, hψ₁ m t ht] with r h₁ h₂
    rw [h₁, h₂, Pi.one_apply, one_mul]
  · exact hz m fun h ↦ (not_le.mpr hm) h.1

/-- Section 8.7, (8.13) on the face `k = ∞`: the identity of the two limiting symbols for the sign
measures of the failure sequence. -/
theorem highCarrier_identity (hL : S.VanishCloseHighCoefficients L M κ)
    (hS : S.VanishCloseHighModes κc) {K : Set Space} (hG : S.VanishCloseHighBackground K)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hκ : 0 < κ) (hM : 0 ≤ M) {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f) (D : HighLimitData L δ Bcomp M κ c r₀) :
    let Gs := highCarrierLimit L δ Bcomp (highChartSlow c L.Ω δ S.cStar f) D.l₀
    let Gr := highCarrierLimit L δ Bcomp (highChartRoot c f) D.l₀
    ((∫ x : Carrier outer, Gs x ∂S.μPlus) - ∫ x : Carrier outer, Gs x ∂S.μMinus) -
      ((∫ x : Carrier outer, Gr x ∂S.μPlus) + ∫ x : Carrier outer, Gr x ∂S.μMinus) = 0 := by
  intro Gs Gr
  obtain ⟨χ, T, hT, hlog⟩ := exists_highCutoffs hS (highSmall_pos (δ := δ) (M := M) hc hr₀ hM)
    (3 * c * √(1 + 3 * M) / r₀)
  have hbal := tendsto_highTest_balance hL hS hG hδ hc₀ hκ hc hr₀ hf hT hlog
  have hs (plus : Bool) := tendsto_highSlow_pairing hL hS hδ hκ hM hc hr₀ hf hT D S.cStar plus
  have hr (plus : Bool) := tendsto_highRoot_pairing hL hS hδ hκ hM hc hr₀ hf hT D plus
  exact tendsto_nhds_unique (((hs true).sub (hs false)).sub ((hr true).add (hr false))) hbal

end GraphJoinFailureSequence

end NLW
