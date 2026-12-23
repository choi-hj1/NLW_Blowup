module

public import NLW.Acoustic.GraphJoinLocalizedBalance
public import NLW.Acoustic.LogBandCombinedEstimate

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! # The moving top cutoff and separated remainders on the logarithmic face

The top cutoff is estimated on the actual spatial Weyl pairing, with a single
constant for all lower band indices and scales. The reciprocal and discarded
drift estimate gives an inner limit on families with a diverging lower
frequency threshold.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

private theorem abs_re_integral_top_pairing_le
    {s : Set ℝ} (hs : MeasurableSet s) {Z : ℝ → PairL²} {T : ℝ → Op} {B E : ℝ}
    (hZ : MemLp Z 2 (volume.restrict s))
    (hT : AEStronglyMeasurable (fun t ↦ T t (Z t)) (volume.restrict s))
    (hE : (∫ t in s, ‖Z t‖ ^ 2) ≤ E) (hB : 0 ≤ B)
    (hbound : ∀ t ∈ s, ‖T t‖ ≤ B) :
    |(∫ t in s, ⟪Z t, T t (Z t)⟫_ℂ).re| ≤ B * E := by
  let p (t : ℝ) : ℂ := ⟪Z t, T t (Z t)⟫_ℂ
  have hmajor : Integrable (fun t ↦ B * ‖Z t‖ ^ 2) (volume.restrict s) :=
    hZ.norm.integrable_sq.const_mul _
  have hdom : ∀ᵐ t ∂volume.restrict s, ‖p t‖ ≤ B * ‖Z t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hs] with t ht
    calc
      ‖p t‖ ≤ ‖Z t‖ * ‖T t (Z t)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Z t‖ * (B * ‖Z t‖) := mul_le_mul_of_nonneg_left
        (((T t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  have hp : Integrable p (volume.restrict s) := hmajor.mono'
    (continuous_inner.comp_aestronglyMeasurable (hZ.aestronglyMeasurable.prodMk hT)) hdom
  change |(∫ t in s, p t).re| ≤ B * E
  calc
    _ ≤ ‖∫ t in s, p t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in s, ‖p t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, B * ‖Z t‖ ^ 2 := integral_mono_ae hp.norm hmajor hdom
    _ ≤ B * E := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hE hB

/-- In Section 8.9, the differentiated top cutoff of the rescaled band test contributes at most `D /
N m` to the integrated balance. The active set is frozen at half the slice scale when taking the
derivative. The reference logarithm also supplies the divergence hypothesis of
`eq_zero_of_logBand_balance`. -/
theorem exists_graph_join_logBand_top_pairing_bound
    {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hn₀ : ∀ j, 0 ≤ n j)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    {F φ : ℝ → ℝ} {a δ b Dφ M E : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hDφ : 0 ≤ Dφ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hφ : ∀ u ≥ b, φ u = 0) (hdφ : ∀ u, |deriv φ u| ≤ Dφ)
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    {h l r : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ m, 0 < h m)
    (hl₀ : ∀ m, 0 ≤ l m)
    {metric : ℕ → ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ℕ → ℝ → Space → Space → ℝ} (hQ : ∀ m t y z, |Q m t y z| ≤ M)
    {y₀ : Space} {Z : ℕ → ℝ → PairL²} {T : ℕ → ℕ → ℝ → Op}
    (hZ : ∀ m, MemLp (Z m) 2 (volume.restrict (Ioc (l m) (r m))))
    (hTm : ∀ J m, AEStronglyMeasurable (fun t ↦ T J m t (Z m t))
      (volume.restrict (Ioc (l m) (r m))))
    (hZE : ∀ m, (∫ t in Ioc (l m) (r m), ‖Z m t‖ ^ 2) ≤ E) :
    let H (m : ℕ) (t : ℝ) := carrierScale (h m) δ t
    let q (J m : ℕ) (t : ℝ) :=
      graphJoinLogBandTop (scaledNarrowWindowActive n hn ha J (H m t / 2)) F φ n w
        a (H m t) δ (fun y z ↦ narrowGapFrequency (metric m t) (H m t) y (WithLp.ofLp z))
        (Q m t)
    (∀ J, ∀ᶠ m in atTop, ∀ t ∈ Ioc (l m) (r m),
      NarrowWindowSymbolJets K y₀ (L * H m t ^ (-(1 / 100 : ℝ))) (q J m t) ∧
      RepresentsNarrowWindowWeyl y₀ (H m t) (q J m t) (T J m t)) →
    let N (m : ℕ) := Real.log (1 / h m) / a
    let top (J m : ℕ) := (∫ t in Ioc (l m) (r m), ⟪Z m t, T J m t (Z m t)⟫_ℂ).re
    Tendsto N atTop atTop ∧ ∃ D ≥ (0 : ℝ), ∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / N m := by
  intro H q hT N top
  have hh' : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall hh₀⟩
  have hN : Tendsto N atTop atTop := by
    simpa only [N, one_div, Real.log_inv, Function.comp_apply] using
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh')).atTop_div_const ha
  let e : ℝ := 1 - 1 / 100
  have he : 0 < e := by norm_num [e]
  have hprod : Tendsto (fun m ↦ N m * h m ^ e) atTop (𝓝 0) := by
    have hlim := (tendsto_log_mul_rpow_nhdsGT_zero he).comp hh'
    have heq (m : ℕ) : N m * h m ^ e = -(Real.log (h m) * h m ^ e) / a := by
      dsimp only [N]
      rw [one_div, Real.log_inv, div_mul_eq_mul_div, neg_mul]
    simpa only [heq, Function.comp_apply, neg_zero, zero_div] using hlim.neg.div_const a
  obtain ⟨C, hC, hquant⟩ := exists_graph_join_logBand_top_operator_bound hK hL
  let A := 2 * (Dφ * (b * |δ / a|) * M)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  refine ⟨hN, (A + C) * E, mul_nonneg (add_nonneg hA hC) hE, fun J ↦ ?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)),
    hprod.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)), hT J] with m hm hs hj
  have hNm : 0 < N m :=
    div_pos (Real.log_pos ((lt_div_iff₀ (hh₀ m)).2 (by simpa using hm))) ha
  have herr : h m ^ e ≤ 1 / N m := (le_div_iff₀ hNm).2 (by simpa only [mul_comm] using hs.le)
  have hslice (t : ℝ) (ht : t ∈ Ioc (l m) (r m)) : ‖T J m t‖ ≤ (A + C) / N m := by
    have ht₀ : 0 < H m t := mul_pos (hh₀ m) (Real.exp_pos _)
    have hth : H m t ≤ h m :=
      (carrierScale_mem_Icc (hh₀ m).le hδ ((hl₀ m).trans ht.1.le)).2
    have hlog : N m ≤ Real.log (1 / H m t) / a :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (one_div_pos.mpr (hh₀ m)) (one_div_le_one_div_of_le ht₀ hth)) ha.le
    have hraw :
        ‖T J m t‖ ≤ 2 * (Dφ * (b * |δ / a|) / (Real.log (1 / H m t) / a) * M) +
          C * H m t ^ e :=
      hquant (scaledNarrowWindowActive n hn ha J (H m t / 2)) (δ := δ)
        ha ht₀ (hth.trans_lt hm) (fun j _ ↦ hn₀ j) hb hDφ hM (hQ m t) hφ hdφ
        hF₀ hF₁ hl hr hw horder (hj t ht).1 (hj t ht).2
    calc
      _ ≤ A / (Real.log (1 / H m t) / a) + C * H m t ^ e := by
        refine hraw.trans_eq ?_
        dsimp only [A]
        ring
      _ ≤ A / N m + C * (1 / N m) := add_le_add
        (div_le_div_of_nonneg_left hA hNm hlog)
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow ht₀.le hth he.le).trans herr) hC)
      _ = (A + C) / N m := by ring
  exact (abs_re_integral_top_pairing_le measurableSet_Ioc (hZ m) (hTm J m) (hZE m)
    (div_nonneg (add_nonneg hA hC) hNm.le) hslice).trans_eq (by ring)

/-- In Section 8.9, the reciprocal pairing and the divided discarded-drift pairing in
`LogBandCombinedEstimate` converge to zero for each fixed band index on families with a diverging
separated frequency threshold. This gives the shape of the `hrem` hypothesis of
`eq_zero_of_logBand_balance` for this contribution. -/
theorem tendsto_graph_join_logBand_separated_remainder
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A M K S E : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν)
    {b : ℕ → Fin 3 → Fin 3 → FT → ℝ} {B : ℕ → FT → Space}
    {w : ℕ → ScalarCoordinates 3 → ℂ} {h : ℕ → ℝ} (hh : ∀ m, 0 < h m)
    (δ : ℝ) {V : ℕ → ℝ → ℝ} (plus : Bool)
    (hw : ∀ m, ContDiff ℝ ∞ (w m)) (hwc : ∀ m, HasCompactSupport (w m))
    (hV : ∀ m, Measurable (V m)) (hB : ∀ m, ContDiff ℝ ∞ (B m))
    (hb : ∀ m i j, Measurable (b m i j))
    (hbM : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b m i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ)
    {s : ℕ → ℕ → Set ℝ} {N D : ℕ → ℕ → ℝ}
    (hs : ∀ J m, MeasurableSet (s J m)) (hN₁ : ∀ J m, 1 ≤ N J m)
    (hN : ∀ J, Tendsto (N J) atTop atTop) (hD : ∀ J m, 0 ≤ D J m)
    {q qd d : ℕ → ℕ → ℝ → Space → Space → ℂ}
    {χ : ℕ → ℕ → ℝ → Space → ℝ} {U : ℕ → ℕ → ℝ → Set Space} :
    let H (m : ℕ) := carrierScale (h m) δ
    (∀ J m t, t ∈ s J m → (H m t ^ 2)⁻¹ ≤ D J m) →
    (∀ J m t, t ∉ s J m → q J m t = 0) →
    (∀ J m t z ξ, H m t * japaneseBracket ξ < N J m → q J m t z ξ = 0) →
    (∀ J m t z ξ, star (q J m t (-z) ξ) = q J m t z ξ) →
    (∀ J m (f : ℝ → Space → Space → ℂ), f ∈ ({q J m, qd J m, d J m} : Set _) →
      Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) →
    (∀ J m, Measurable (fun z : FT ↦ χ J m z.1 z.2)) →
    ∀ (hq : ∀ J m t, WeylAmplitudeBounds (q J m t) 0),
    (∀ J m t, (hq J m t).C₀ ≤ K ∧ (hq J m t).C₁ ≤ K) →
    let p (m : ℕ) (t : ℝ) (z ξ : Space) := ((V m t / 2 : ℝ) : ℂ) *
      graphJoinMetricSignedAmplitude (fun i j x ↦ b m i j (t, x)) true z ξ
    ∀ (hp : ∀ m t, WeylAmplitudeBounds (p m t) (-1)),
    (∀ m t, (hp m t).C₀ ≤ S ∧ (hp m t).C₁ ≤ S) →
    (∀ J m, ∀ᵐ t ∂volume.restrict (s J m),
      0 < H m t ∧ H m t ≤ 1 ∧ N J m ≤ Real.log (1 / H m t) ∧
      (∀ z, χ J m t z ∈ Icc (0 : ℝ) 1) ∧
      (∀ l x, ‖qd J m t l x‖ ≤ Q * H m t ^ (-(1 / 100 : ℝ))) ∧
      (∀ l x, ‖d J m t l x‖ ≤ A * (1 + ‖H m t • x‖)) ∧
      (∀ l x, qd J m t l x ≠ 0 → H m t • x ∈ U J m t) ∧
      (∀ z ∈ U J m t, ‖z‖ ≤ R * (1 + Real.log (1 / H m t) / a)) ∧
      (∀ z ∈ U J m t, ∀ v, χ J m t v ≠ 1 → c ≤ ‖z - v‖)) →
    let v (m : ℕ) := scalarTransport (fun i p ↦ B m (levelPhysicalCoordinates p) i) (w m)
    (∀ m, adjointBracketNorm (w m) ^ 2 + scalarL2Norm (v m) ^ 2 ≤ E) →
    let u (m : ℕ) := graphJoinPhysicalMixedMode (b m) (B m) (w m) (h m) δ plus
    let Z (m : ℕ) := graphJoinPhysicalMixedMode (b m) (B m) (w m) (h m) δ true +
      graphJoinPhysicalMixedMode (b m) (B m) (w m) (h m) δ false
    let P (m : ℕ) (x : FT) := weylFourierOp highSignedShiftMeasure
      (graphJoinRapidReciprocalAmplitude (fun i j y ↦ b m i j (x.1, y)) (H m x.1) (V m x.1))
      (fun ξ ↦ Z m (x.1, ξ)) x.2
    let e (J m : ℕ) (t : ℝ) := weylPairIntegral μ ν
      (fun p y ↦ weylComposeAmplitude (qd J m t)
        (fun l x ↦ ((1 - χ J m t (H m t • x) : ℝ) : ℂ) * d J m t l x) p.1 p.2 y)
      (fun x ↦ u m (t, x))
    let f (J m : ℕ) (t : ℝ) := (2 * (H m t)⁻¹) * (∫ x, ⟪u m (t, x), e J m t x⟫_ℂ).re
    let rem (J m : ℕ) :=
      2 * (graphJoinMidpointPairing highSignedShiftMeasure (q J m) (P m) (Z m)).im +
        ∫ t in s J m, f J m t
    ∀ J, Tendsto (rem J) atTop (𝓝 0) := by
  intro H hHD hqs hband hqr hm hχ hq hqK p hp hpS hdata v henergy u Z P e f rem J
  obtain ⟨C, hC, hestimate⟩ :=
    exists_graph_join_logBand_rapid_add_divided_drift_tail_le ha hc hR hQ hA hM hK hS hμ hν
  have hdiv : Tendsto (fun m ↦ C / N J m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN J)
  have hlim : Tendsto (fun m ↦ C / N J m * E) atTop (𝓝 0) := by
    simpa only [zero_mul] using hdiv.mul_const E
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
  have hpair := hestimate (b m) (B m) (w m) (hh m) δ (V m) plus
    (hw m) (hwc m) (hV m) (hB m) (hb m) (hbM m)
    (s := s J m) (N := N J m) (D := D J m) (hs J m) (hN₁ J m) (hD J m) (hHD J m)
    (q := q J m) (qd := qd J m) (d := d J m) (χ := χ J m) (U := U J m)
    (hqs J m) (hband J m) (hqr J m) (hm J m) (hχ J m) (hq J m) (hqK J m)
    (hp m) (hpS m) (hdata J m)
  change |rem J m| ≤ C / N J m *
    (adjointBracketNorm (w m) ^ 2 + scalarL2Norm (v m) ^ 2) at hpair
  rw [Real.norm_eq_abs]
  exact hpair.trans (mul_le_mul_of_nonneg_left (henergy m)
    (div_nonneg hC (zero_le_one.trans (hN₁ J m))))

end NLW
