module

public import NLW.Acoustic.LogFaceAmplitudeSplit
public import NLW.Acoustic.LogFaceComparisonPairing
public import NLW.Scalar.LogBandExtractionComparison

import NLW.Acoustic.GraphJoinFaceAssembly
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Comparison estimates for the logarithmic band law

Section 8.9. The real angular pairing has an outer gap error and an inner scale, metric, and
localization error. The signed balance pairing splits into plateau and collar pairings. The collar
mask factors through the simultaneous narrow weight.
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- (8.34). The real angular band pairing and its fixed polarized comparison satisfy the two-error
budget for the band law. The metric discrepancy in the direction argument contributes to the inner
error, along with the scale and spatial localization errors. -/
theorem exists_logBandAngular_comparison_budget
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {L₀ L₁ L₂ Lχ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLχ : 0 ≤ Lχ)
    {n w d : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A Pφ D c M E : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hd : ∀ J, 0 ≤ d J) (hd' : ∀ J, d J ≤ 1 / 2)
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (hdlim : Tendsto d atTop (𝓝 0))
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|) (hPφ : 0 ≤ Pφ)
    (B Blim : P × Space → Space →L[ℝ] Space) (hc : 0 < c)
    (p : ℕ → T → P) (H : ℕ → T → ℝ) (Z : ℕ → T → PairL²)
    (hEll : ∀ m t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hEllim : ∀ m t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim (p m t, y) v⟫_ℝ)
    (hM : 0 ≤ M) (hupper : ∀ m t y ξ,
      ⟪ξ, (((2 * Real.pi) ^ 2) • B (p m t, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (Q : P × Space × Space → Mat₂)
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ m, 0 ≤ h m) (hh₁ : ∀ m, h m < 1)
    (hε : ∀ m, 0 ≤ ε m) (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (χ : Space → ℝ) (hχ₀ : χ y₀ = 0)
    (Pχ : PairL² →L[ℂ] PairL²)
    (hPχ : ∀ u v, ⟪v, Pχ u⟫_ℂ =
      narrowWindowWeylPairing y₀ 1 (fun y _ ↦ χ y • (1 : Mat₂)) u v)
    (hχjet : ∀ m t, LogBandAngularJetBound K y₀ (H m t) Lχ (fun y _ ↦ χ y • (1 : Mat₂)))
    (hZ : ∀ m, MemLp (Z m) 2 τ) (hZE : ∀ m, lpNorm (Z m) 2 τ ≤ E)
    (htight : Tendsto (fun m ↦ lpNorm (fun t ↦ Z m t - Pχ (Z m t)) 2 τ) atTop (𝓝 0)) :
    let q₀ J m t y z := logBandMatrixSymbol hn ha J F φ w (H m t)
      (logBandAngularFrequency B (H m t) (p m t, y) z) (p m t, y) z
      (fun u ↦ Q (u.1.1, u.1.2, u.2))
    let q₁ J m t y z := logBandAngularFixedSymbol B F φ a (n J) (w J) (H m t)
      (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₂ J m t y z := logBandAngularNormalizedSymbol B Blim F φ a (n J) (w J) (H m t)
      (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₃ J m t := logBandAngularCompactSymbol B Blim χ F φ a (n J) (w J) Q (p m t) (H m t)
    let I m (q : T → Space → Space → Mat₂) t :=
      narrowWindowWeylPairing y₀ (H m t) (q t) (Z m t) (Z m t)
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₀ (q₀ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₁ (q₁ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₂ (q₂ J m t)) →
    (∀ J m, Integrable (I m (q₀ J m)) τ ∧ Integrable (I m (q₁ J m)) τ ∧
      Integrable (I m (q₂ J m)) τ ∧ Integrable (I m (q₃ J m)) τ) →
    (∀ J m, logBandAngularKernelsIntegrable (τ := τ) B Blim χ logBandFrequencyPlateau F φ
      (a := a) (c := c ^ 2) (n := n J) (w := w J) Q (p m) (H m) (Z m)) →
    let U j m := logBandFourierPolarization
      (fun x : T × Space ↦ (𝓕 (Z m x.1 0) : Lp ℂ 2 volume) x.2)
      (fun x : T × Space ↦ (𝓕 (Z m x.1 1) : Lp ℂ 2 volume) x.2) j
    ∃ (e : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ),
      Tendsto e atTop (𝓝 0) ∧ (∀ J, Tendsto (ρ J) atTop (𝓝 0)) ∧
      ∀ J, ∀ᶠ m in atTop,
        |(∫ t, I m (q₀ J m) t ∂τ).re -
          logBandComparisonPairing τ (fun x ↦ ((2 * Real.pi) ^ 2) • B x) Blim
            χ logBandFrequencyPlateau (c ^ 2) F φ n w (fun x ↦ (Q x).transpose)
            p H (fun m t ↦ Real.log (1 / H m t) / a) U J m| ≤ e J + ρ J m := by
  intro q₀ q₁ q₂ q₃ I hj₀ hj₁ hj₂ hi hki U
  obtain ⟨C, _, r, hr, hcmp⟩ := exists_logBandAngular_extraction_comparison hK y₀ hL₀ hL₁ hL₂ hLχ
    hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho hd hd' hg hb hb' hφr hφ₁ hφLip hPφ
    B Blim hc p H Z hEll hEllim hM hupper Q hQ hA hQLip hD hh hh₀ hh₁ hε hH hHh hbε
    χ hχ₀ Pχ hPχ hχjet hZ hZE htight hj₀ hj₁ hj₂ hi hki
  let e J := C * E ^ 2 * d J
  let ρ J m := C * E ^ 2 * (h m ^ (1 - 1 / 100 : ℝ) + h m ^ 2 / (n J) ^ 2 + ε m) + r J m
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using hdlim.const_mul (C * E ^ 2)
  have hρ (J : ℕ) : Tendsto (ρ J) atTop (𝓝 0) := by
    have hpw := hh.rpow_const_nhds_zero (by norm_num : 0 < (1 - 1 / 100 : ℝ))
    have hsq : Tendsto (fun m ↦ h m ^ 2 / (n J) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
        (hh.pow 2).div_const ((n J) ^ 2)
    simpa only [ρ, add_zero, mul_zero] using
      (((hpw.add hsq).add hεlim).const_mul (C * E ^ 2)).add (hr J)
  refine ⟨e, ρ, he, hρ, fun J ↦ ?_⟩
  filter_upwards [hcmp J] with m hm
  unfold logBandComparisonPairing
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hm.trans_eq ?_)
  dsimp only [e, ρ]
  ring

/-- Lemma 8.14. A collar mask on active gaps where the narrow top cutoff is one factors through the
narrow symbol. The quotient is a finite sum with squared-width factors and is bounded by one. -/
theorem bandTransitionMask_eq_mul_narrowGapQ
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J₀ : ℕ) {H k : ℝ} {χ ψ : ℝ → ℝ} {s : Finset ℕ}
    (hs : s ⊆ scaledNarrowWindowActive n hn ha J₀ H)
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hχ₀ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hψ : ∀ j ∈ s, ψ (n j / (Real.log (1 / H) / a)) = 1)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 3 * w i) (n i + 3 * w i))
        (Icc (n j - 3 * w j) (n j + 3 * w j))) :
    let q := ∑ j ∈ s, w j ^ 2 * bandTransitionBump ((k - n j) / w j)
    bandTransitionMask n w s k = q * narrowGapQ hn ha J₀ w χ ψ H k ∧ q ∈ Icc (0 : ℝ) 1 := by
  intro q
  have hsub (j : ℕ) : Icc (n j - 2 * w j) (n j + 2 * w j) ⊆
      Icc (n j - 3 * w j) (n j + 3 * w j) :=
    Icc_subset_Icc (by linarith only [(hw j).1]) (by linarith only [(hw j).1])
  have hmask : bandTransitionMask n w s k ∈ Icc (0 : ℝ) 1 := by
    refine bandTransitionMask_mem_Icc (s := s) (fun j _ ↦ (hw j).1) ?_ k
    intro i _ j _ hij
    exact (hdisj hij).mono (hsub i) (hsub j)
  have hq₀ : 0 ≤ q := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (bandTransitionBump_mem_Icc _).1
  have hq₁ : q ≤ bandTransitionMask n w s k := Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (bandTransitionBump_mem_Icc _).1 (pow_le_one₀ (hw j).1.le (hw j).2)
  refine ⟨?_, ⟨hq₀, hq₁.trans hmask.2⟩⟩
  dsimp only [q]
  rw [bandTransitionMask, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : bandTransitionBump ((k - n j) / w j) = 0
  · simp only [hz, mul_zero, zero_mul]
  · have hnear : |(k - n j) / w j| < 2 :=
      lt_of_not_ge fun h ↦ hz (bandTransitionBump_eq_zero h)
    have hjk : k ∈ Icc (n j - 3 * w j) (n j + 3 * w j) := by
      have h := (div_lt_iff₀ (hw j).1).mp
        (show |k - n j| / w j < 2 by simpa only [abs_div, abs_of_pos (hw j).1] using hnear)
      obtain ⟨hl, hr⟩ := abs_lt.mp h
      exact ⟨by linarith only [hl, (hw j).1], by linarith only [hr, (hw j).1]⟩
    have hoff (i : ℕ) (hij : i ≠ j) : χ ((k - n i) / w i) = 0 := by
      apply hχ₀
      by_contra! hlt
      have h := (div_lt_iff₀ (hw i).1).mp
        (show |k - n i| / w i < 3 by simpa only [abs_div, abs_of_pos (hw i).1] using hlt)
      obtain ⟨hl, hr⟩ := abs_lt.mp h
      exact Set.disjoint_left.mp (hdisj hij)
        ⟨by linarith only [hl], by linarith only [hr]⟩ hjk
    have hQ : narrowGapQ hn ha J₀ w χ ψ H k = 1 / w j ^ 2 := by
      unfold narrowGapQ
      rw [Finset.sum_eq_single_of_mem j (hs hj)]
      · simp only [narrowGapScalarWeight, hψ j hj, hχ₁ _ hnear.le, mul_one]
      · intro i _ hij
        simp only [narrowGapScalarWeight, hoff i hij, mul_zero]
    rw [hQ, one_div, mul_comm (w j ^ 2), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (hw j).1.ne'), mul_one]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (m : ℕ)

private theorem bandPair_bandSumPair_split {Q : WeylTestAmbient → ℝ} (s : Finset ℕ)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hleft : Monotone fun j ↦ n j - w j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j))
    {A : ℝ} (hA : 0 < A)
    (hfreq : ∀ t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * japaneseBracket ξ))
    (hu : ∀ plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT) :
    let qp := S.bandPlateauAmplitude hn hα J w Q m s χ
    let qt := S.bandTransitionAmplitude hn hα J w Q m s χ
    S.bandPair m (S.bandAmplitude hn hα J w Q m χ) = S.bandPair m qp + S.bandPair m qt ∧
    S.bandSumPair m (S.bandAmplitude hn hα J w Q m χ) =
      S.bandSumPair m qp + S.bandSumPair m qt := by
  intro qp qt
  have hs : S.bandAmplitude hn hα J w Q m χ = qp + qt :=
    (S.bandAmplitude_split_data hn hα J w Q m s hQ hQc hχ hχc hH₁ hw hleft hb hκ hell hA hfreq).1
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ))
  have hp (plus : Bool) : Integrable
      (highPhysicalMidpointKernel id qp (S.bandMode m plus) (S.bandMode m plus))
      (highSignedShiftMeasure.prod MFT) :=
    integrable_midpoint_of_compact_symbol
      (S.contDiff_localizedBandPlateauTest hn hα J w Q m s hQ hχ hH₁ hb he)
      (S.hasCompactSupport_localizedBandPlateauTest hn hα J w Q m s hQc hχc hH₁ hw hw₁ hgap hκ hell)
      (hu plus).1 (hu plus).1 (hu plus).2 (hu plus).2
  have ht (plus : Bool) : Integrable
      (highPhysicalMidpointKernel id qt (S.bandMode m plus) (S.bandMode m plus))
      (highSignedShiftMeasure.prod MFT) :=
    integrable_midpoint_of_compact_symbol
      (S.contDiff_localizedBandTransitionTest hn hα J w Q m s hQ hχ hH₁ hb he)
      (S.hasCompactSupport_localizedBandTransitionTest hn hα J w Q m s hQc hχc hH₁ hw hw₁ hgap hκ hell)
      (hu plus).1 (hu plus).1 (hu plus).2 (hu plus).2
  constructor
  · rw [hs]
    exact S.bandPair_add_of_integrable m hp ht
  · rw [hs]
    unfold bandSumPair
    rw [midpointPairing_add_of_integrable (hp true) (ht true),
      midpointPairing_add_of_integrable (hp false) (ht false)]
    simp only [Complex.add_re]
    abel

/-- (8.34) and (8.35). The original principal comparison row splits into two pairings on the
extracted member. Both the signed slow term and the unsigned free term use the same partition. -/
theorem bandComparisonPrincipal_eq_plateau_add_transition
    (s : Finset ℕ) {free slow : WeylTestAmbient → ℝ}
    (hfree : ContDiff ℝ ∞ free) (hfreec : HasCompactSupport free)
    (hslow : ContDiff ℝ ∞ slow) (hslowc : HasCompactSupport slow)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hleft : Monotone fun j ↦ n j - w j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j))
    {A : ℝ} (hA : 0 < A)
    (hfreq : ∀ t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * japaneseBracket ξ))
    (hu : ∀ plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT) :
    S.bandComparisonPrincipal hn hα J w m χ free slow =
      (S.bandPair m (S.bandPlateauAmplitude hn hα J w slow m s χ) -
        S.bandSumPair m (S.bandPlateauAmplitude hn hα J w free m s χ)) +
      (S.bandPair m (S.bandTransitionAmplitude hn hα J w slow m s χ) -
        S.bandSumPair m (S.bandTransitionAmplitude hn hα J w free m s χ)) := by
  have hs := S.bandPair_bandSumPair_split hn hα J w m s hslow hslowc hχ hχc hH₁
    hw hw₁ hgap hleft hb hκ hell hA hfreq hu
  have hf := S.bandPair_bandSumPair_split hn hα J w m s hfree hfreec hχ hχc hH₁
    hw hw₁ hgap hleft hb hκ hell hA hfreq hu
  unfold bandComparisonPrincipal
  rw [hs.1, hf.2]
  abel

end GraphJoinFailureSequence
end NLW
