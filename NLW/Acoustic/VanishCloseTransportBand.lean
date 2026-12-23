module

public import NLW.Acoustic.VanishCloseTransportBracket
public import NLW.Acoustic.VanishCloseTransportJets
public import NLW.Acoustic.VanishCloseTransportRows
public import NLW.Scalar.LogBandPairingLimit

import all NLW.Acoustic.LogFacePlateauBandLaw
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseTransportBracket
import all NLW.Acoustic.VanishCloseTransportCommutator
import Mathlib.Tactic.Linarith

/-! # The ordered products in the remainder of the band balance

Section 8.9, (8.14): for the actual test functions (8.33) the drift and the root rows of the
finite-scale identity equal the pairings with the brackets of the carrier readouts and with the
material edge, up to an error tending to zero for each fixed band index.

* `GraphJoinFailureSequence.tendsto_bandDriftDefect`, `GraphJoinFailureSequence.tendsto_bandRootDefect`:
  the first two groups of `bandRemainderRow`.
* `GraphJoinFailureSequence.tendsto_bandRemainderRow_iff`: the remainder tends to zero exactly when
  the lower row minus the damping pairing does.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NLW
namespace GraphJoinFailureSequence

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Jb" => japaneseBracket
local notation "Slice" => ℝ → Space → Space → ℂ

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The synthesis of a phase-space symbol. -/
private def symbolAmplitude (f : PT → ℂ) : Slice :=
  fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ))

private theorem integrable_symbol_slice {f : PT → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (t : ℝ) (ξ : Space) : Integrable (fun y ↦ f (t, y, ξ)) := by
  have hcont : Continuous (fun y ↦ f (t, y, ξ)) :=
    hf.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (hc.image (continuous_fst.comp continuous_snd)) fun y hy ↦ ⟨(t, y, ξ), subset_tsupport f hy, rfl⟩)

private theorem symbolAmplitude_add {f₁ f₂ : PT → ℂ} (h₁ : ContDiff ℝ ∞ f₁)
    (hc₁ : HasCompactSupport f₁) (h₂ : ContDiff ℝ ∞ f₂) (hc₂ : HasCompactSupport f₂) :
    symbolAmplitude (f₁ + f₂) = symbolAmplitude f₁ + symbolAmplitude f₂ :=
  amplitude_add (f := fun t y ξ ↦ f₁ (t, y, ξ)) (g := fun t y ξ ↦ f₂ (t, y, ξ))
    (integrable_symbol_slice h₁ hc₁) (integrable_symbol_slice h₂ hc₂)

/-- The signed pairing is additive on smooth compactly supported symbols. -/
private theorem bandPair_symbol_add {m : ℕ}
    (hZ : ∀ plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    {f₁ f₂ : PT → ℂ} (h₁ : ContDiff ℝ ∞ f₁) (hc₁ : HasCompactSupport f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (hc₂ : HasCompactSupport f₂) :
    S.bandPair m (symbolAmplitude (f₁ + f₂)) =
      S.bandPair m (symbolAmplitude f₁) + S.bandPair m (symbolAmplitude f₂) := by
  have hI {f : PT → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (plus : Bool) :
      Integrable (highPhysicalMidpointKernel id (symbolAmplitude f) (S.bandMode m plus)
        (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT) := by
    obtain ⟨hm, M, hM, hMb⟩ := exists_envelope_of_compact_symbol hf hc
    exact S.integrable_bandMode_midpoint m hm hM hMb plus (hZ plus).1 (hZ plus).2
  rw [symbolAmplitude_add h₁ hc₁ h₂ hc₂]
  exact S.bandPair_add m (hI h₁ hc₁) (hI h₂ hc₂)

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (j₀ : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ)

/-- The localized edge symbol with a smooth logarithmic rate is smooth with compact support. -/
private theorem edge_symbol_smooth (m : ℕ) {χ : ℝ → ℝ} {r : ℝ → Space → Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) (hnn : ∀ j ≥ j₀, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hr : ContDiff ℝ ∞ (fun p : PT ↦ r p.1 p.2.1 p.2.2)) :
    let f := fun p : PT ↦
      ((χ p.1 * S.bandEdge hn hα j₀ w Q m (r p.1 p.2.1 p.2.2) p.1 p.2.1 p.2.2 : ℝ) : ℂ)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  let K := (fun p : WeylTestAmbient ↦ (p.2.1, p.2.2.1)) '' tsupport Q
  have hK : IsCompact K := hQc.image ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  let k (p : PT) := S.bandFrequency m p.1 p.2.1 p.2.2
  let d (j : ℕ) (p : PT) := deriv graphJoinBandStep ((k p - n j) / w j) *
    (k p * r p.1 p.2.1 p.2.2 / w j)
  let G (j : ℕ) (p : PT) := (d j p - d (j + 1) p) * graphJoinCarrierProbe Q
    (S.bandPhase m p.1) (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2))
  have hk : ContDiff ℝ ∞ k := S.contDiff_bandFrequency_joint m hb he
  have hd (j : ℕ) : ContDiff ℝ ∞ (d j) :=
    (graph_join_band_step_spec.1.deriv'.comp ((hk.sub contDiff_const).div_const _)).mul
      ((hk.mul hr).div_const _)
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) :=
    ((hd j).sub (hd (j + 1))).mul ((contDiff_carrierProbe Q hQ).comp
      (S.contDiff_bandProbeMap (n := n) m j))
  have hz (j : ℕ) (p : PT)
      (hp : (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) ∉ K) : G j p = 0 := by
    have hzero : graphJoinCarrierProbe Q (S.bandPhase m p.1)
        (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hp ⟨_, h, rfl⟩
    simp only [G, hzero, mul_zero]
  exact S.compact_fixed_band_sum hn hα j₀ m hχ hχc hH₁
    graph_join_log_band_cutoff_spec.1 bandCutoff_zero (fun j p _ ↦ (hG j).contDiffAt) hK hnn hz

private theorem bandMetric_elliptic {κ : ℝ} (hκ : 0 < κ) {m : ℕ}
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (t : ℝ) (y : Space) (z : Fin 3 → ℝ) :
    κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j) := by
  have hz : ‖z‖ ≤ ‖(WithLp.toLp 2 z : Space)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      PiLp.norm_apply_le (WithLp.toLp 2 z : Space) i
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hκ.le).trans
    (hell (t, y) (WithLp.toLp 2 z))

/-- The band test of a late member, and zero for the finitely many others. -/
private def cutBandTest (χ : ℕ → ℝ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  if S.k (S.σ m) < 1 then S.bandRealTest hn hα j₀ w Q m (χ m) p else 0

section Band

variable {K : Set Space} (hK : IsCompact K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
  {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
  (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  {c cs : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hn₁ : ∀ j, 1 ≤ n j)
  (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j) (hw₁ : ∀ j ≥ j₀, w j ≤ 1)
  (hhigh : ∀ j ≥ j₀, 1 ≤ n j - 3 * w j) (hgap : ∀ j ≥ j₀, n (j + 1) ≤ 2 * n j)
  (hsep : ∀ j ≥ j₀, cs ≤ n (j + 1) - n j)

include hδ hχ₀ in
private theorem bandScale_lt_one {m : ℕ} (hk : S.k (S.σ m) < 1) (t : ℝ) (ht : t ∈ tsupport (χ m)) :
    S.bandScale m t < 1 :=
  (carrierScale_mem_Icc (S.k_pos (S.σ m)).le hδ.le (hχ₀ m ht)).2.trans_lt hk

include hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap in
private theorem cutBandTest_smooth (m : ℕ) : ContDiff ℝ ∞ (S.cutBandTest hn hα j₀ w Q χ m) ∧
    HasCompactSupport (S.cutBandTest hn hα j₀ w Q χ m) := by
  by_cases hk : S.k (S.σ m) < 1
  · have he : S.cutBandTest hn hα j₀ w Q χ m = S.bandRealTest hn hα j₀ w Q m (χ m) :=
      funext fun p ↦ ite_eq_left hk
    have hH := S.bandScale_lt_one hδ hχ₀ hk
    have h₁ := S.contDiff_localizedBandTest hn hα j₀ w Q m hQ (hχ m) hH (hb m)
      (fun p ξ ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell m p ξ))
    have h₂ := S.hasCompactSupport_localizedBandTest hn hα j₀ w Q m hQc (hχc m) hH
      (fun j ↦ (mul_pos hc (Real.exp_pos _)).trans_le (hw j)) hw₁ hgap hκ
      (S.bandMetric_elliptic hκ (hell m))
    rw [he]
    exact ⟨Complex.reCLM.contDiff.comp h₁, h₂.comp_left (g := Complex.re) Complex.zero_re⟩
  · have he : S.cutBandTest hn hα j₀ w Q χ m = 0 := funext fun p ↦ ite_eq_right hk
    rw [he]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

private theorem cutBandTest_eq_zero (m : ℕ) (t : ℝ) (y ξ : Space)
    (hy : y ∉ (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q) :
    S.cutBandTest hn hα j₀ w Q χ m (t, y, ξ) = 0 := by
  have hz : S.bandTest hn hα j₀ w Q m t y ξ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : graphJoinCarrierProbe Q (S.bandPhase m t)
        (y, (n j)⁻¹ • (S.bandScale m t • ξ)) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hy ⟨_, h, rfl⟩
    rw [hzero, mul_zero, mul_zero]
  simp only [cutBandTest, bandRealTest, hz, mul_zero, ite_self]

include hδ hb hM hκ hbj hell hQ hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep in
/-- The actual band tests are uniformly of order `1 / 50` in the radian covector. -/
private theorem exists_cutBandTest_jets : ∃ C ≥ (0 : ℝ), ∀ m t r, r ≤ 14 → ∀ y ξ : Space,
    ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦
      S.cutBandTest hn hα j₀ w Q χ m (t, x.1, Jb ξ • x.2)) (y, (Jb ξ)⁻¹ • ξ)‖ ≤
        C * Jb ξ ^ (1 / 50 : ℝ) := by
  obtain ⟨U₀, hU₀, hprobe⟩ := exists_graph_join_carrier_probe_jet_bound hQ hQc hn₁
  obtain ⟨hFs, -, hl, hr, A, hA, hFA⟩ := graph_join_band_step_spec
  obtain ⟨-, -, hφI, -, -, hφ, -, -⟩ := graph_join_log_band_cutoff_spec
  have hBw : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  obtain ⟨C, hC, hjet⟩ := exists_logBand_dilated_jet_le (ι := ℕ × ℝ)
    (b := fun τ ↦ S.bandMetric τ.1 τ.2) hM hκ
    (fun τ i j ↦ (hb τ.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun τ i j r hr y ↦ hbj τ.1 τ.2 i j r hr y) (fun τ y ξ ↦ hell τ.1 (τ.2, y) ξ)
    hn hα hc j₀ hw hw₁ hhigh hgap hA hU₀
    (show 0 ≤ 2 + narrowWindowB / cs by positivity) (hFs.of_le (by simp)) hFA hl hr
    (div_nonneg hBw (by norm_num : (0 : ℝ) ≤ 5)) (by linarith only [hBw]) hφ
    (fun u ↦ by rw [abs_of_nonneg (hφI u).1]; exact (hφI u).2)
    (fun H hH hH₁ ↦ card_scaledNarrowWindowActive_le_of_separated hn hα hcs
      (zero_le_one.trans (hn₁ j₀)) hsep hH hH₁.le)
    (fun τ ↦ graphJoinCarrierProbe Q (S.bandPhase τ.1 τ.2))
    (fun τ j ↦ (hprobe _ j).1) (fun τ j r hr x ↦ (hprobe _ j).2 r hr x)
  refine ⟨C, hC, fun m t r hr y ξ ↦ ?_⟩
  have hξ := japaneseBracket_pos ξ
  have hpos : 0 ≤ C * Jb ξ ^ (1 / 50 : ℝ) := by positivity
  by_cases h : S.k (S.σ m) < 1 ∧ χ m t ≠ 0
  · obtain ⟨hk, ht⟩ := h
    have hH : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hH₁ := S.bandScale_lt_one hδ hχ₀ hk t (subset_tsupport _ ht)
    let G (x : Space × Space) := S.bandTest hn hα j₀ w Q m t x.1 (Jb ξ • x.2)
    have he : (fun x : Space × Space ↦ S.cutBandTest hn hα j₀ w Q χ m (t, x.1, Jb ξ • x.2)) =
        χ m t • G := funext fun x ↦ ite_eq_left hk
    have hs : ContDiff ℝ ∞ (χ m t • G) := by
      rw [← he]
      exact (S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
        m).1.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd)))
    have hG : ContDiff ℝ ∞ G := by
      have h : ContDiff ℝ ∞ ((χ m t)⁻¹ • (χ m t • G)) := hs.const_smul (χ m t)⁻¹
      rwa [inv_smul_smul₀ ht] at h
    rw [he, iteratedFDeriv_const_smul_apply (hG.contDiffAt.of_le (by simp)), norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ m t)).trans
      (hjet (m, t) (S.bandScale m t) hH hH₁ r hr y ξ)
  · have he : (fun x : Space × Space ↦ S.cutBandTest hn hα j₀ w Q χ m (t, x.1, Jb ξ • x.2)) =
        fun _ ↦ 0 := by
      funext x
      by_cases hk : S.k (S.σ m) < 1
      · have ht : χ m t = 0 := by
          by_contra ht
          exact h ⟨hk, ht⟩
        simp only [cutBandTest, bandRealTest, ht, zero_mul, ite_self]
      · exact ite_eq_right hk
    have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (Jb ξ)⁻¹ • ξ) = 0 := by simp
    rw [he, hz, norm_zero]
    exact hpos

private theorem eventually_small : ∀ᶠ m in atTop, S.k (S.σ m) < 1 :=
  (S.tendsto_k.comp S.strictMono.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one)

/-- A compact set containing the supports of the coefficients and of the readout, and a point
outside it. -/
private theorem exists_band_exterior {K : Set Space} (hK : IsCompact K) (hQc : HasCompactSupport Q) :
    ∃ K' : Set Space, IsCompact K' ∧ K ⊆ K' ∧
      (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q ⊆ K' ∧ ∃ y₀, y₀ ∉ K' := by
  have hY := hQc.isCompact.image
    (show Continuous (fun p : WeylTestAmbient ↦ p.2.1) from continuous_fst.comp continuous_snd)
  refine ⟨_, hK.union hY, subset_union_left, subset_union_right, ?_⟩
  by_contra h
  push Not at h
  exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK.union hY)

include hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep

/-- Section 8.9, (8.14): the root row of the actual band test is minus the unsigned pairing with the
free bracket of the carrier readouts, up to an error tending to zero. This is the second group of
`bandRemainderRow`. -/
theorem tendsto_bandRootDefect :
    Tendsto (fun m ↦
      graphJoinPhysicalRootRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.k (S.σ m)) δ
        (S.bandAmplitude hn hα j₀ w Q m (χ m)) +
      S.bandSumPair m (S.bandBracketAmplitude hn hα j₀ w Q m (χ m) (S.bandRootHamiltonian m)))
      atTop (𝓝 0) := by
  obtain ⟨K', hK', hKK, hQK, y₀, hy₀⟩ := exists_band_exterior Q hK hQc
  obtain ⟨C, hC, hj⟩ := S.exists_cutBandTest_jets hn hα j₀ w Q hδ hb hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have hs := S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
  have hlim := S.tendsto_rootRow hK' hy₀ hδ hc₀ hF hb (fun m i j p hp ↦ hbE m i j p fun h ↦ hp (hKK h))
    hM hκ hbj hell (fun m ↦ (hs m).1) (fun m ↦ (hs m).2)
    (fun m t y ξ hy ↦ S.cutBandTest_eq_zero hn hα j₀ w Q m t y ξ fun h ↦ hy (hQK h))
    (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num) hC hj
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small] with m hk
  have he : S.cutBandTest hn hα j₀ w Q χ m = S.bandRealTest hn hα j₀ w Q m (χ m) :=
    funext fun p ↦ ite_eq_left hk
  have hH := S.bandScale_lt_one hδ hχ₀ hk
  have hT : (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m)))
        (S.bandRealTest hn hα j₀ w Q m (χ m)) (t, y, ξ))) =
      S.bandBracketAmplitude hn hα j₀ w Q m (χ m) (S.bandRootHamiltonian m) := by
    rw [S.bandBracketAmplitude_eq hn hα j₀ w Q m]
    funext t
    congr 1
    funext y ξ
    exact S.bracket_root_bandTest hn hα j₀ w Q m (hb m)
      (fun p ξ ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell m p ξ)) hQ (χ m) t
      (fun ht ↦ hH t (subset_tsupport _ ht)) y ξ
  rw [he, hT]
  rfl

/-- Section 8.9, (8.14): the drift row of the actual band test, together with the partial edge from
the time derivative, is the material edge plus the bracket of the drift with the carrier readouts,
up to an error tending to zero. This is the first group of `bandRemainderRow`. -/
theorem tendsto_bandDriftDefect
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p) :
    Tendsto (fun m ↦
      graphJoinPhysicalDriftRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.k (S.σ m)) δ
        (S.bandAmplitude hn hα j₀ w Q m (χ m)) +
      S.bandPair m (S.bandEdgeAmplitude hn hα j₀ w Q m (χ m) (S.bandPartialRate m)) -
      S.bandTransitionRow hn hα j₀ w Q m (χ m) -
      S.bandPair m (S.bandBracketAmplitude hn hα j₀ w Q m (χ m) (S.bandDriftHamiltonian m)))
      atTop (𝓝 0) := by
  obtain ⟨K', hK', hKK, hQK, y₀, hy₀⟩ := exists_band_exterior Q hK hQc
  obtain ⟨C, hC, hj⟩ := S.exists_cutBandTest_jets hn hα j₀ w Q hδ hb hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have hs := S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
  have hbE' : ∀ m i j p, p.2 ∉ K' → S.metric (S.σ m) i j p = if i = j then 1 else 0 :=
    fun m i j p hp ↦ hbE m i j p fun h ↦ hp (hKK h)
  have hlim := S.tendsto_driftRow hK' hy₀ hδ hc₀ hF hb hbE'
    hM hκ hbj hell (fun m ↦ (hs m).1) (fun m ↦ (hs m).2)
    (fun m t y ξ hy ↦ S.cutBandTest_eq_zero hn hα j₀ w Q m t y ξ fun h ↦ hy (hQK h))
    (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num) hC hj hB
    (fun m p hp ↦ hBE m p fun h ↦ hp (hKK h)) hM₁ hBj
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK' hy₀ hδ hc₀ hF hb hbE' hM hκ hbj hell plus
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small] with m hk
  have he : S.cutBandTest hn hα j₀ w Q χ m = S.bandRealTest hn hα j₀ w Q m (χ m) :=
    funext fun p ↦ ite_eq_left hk
  have hH := S.bandScale_lt_one hδ hχ₀ hk
  have hnonneg (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell m p ξ)
  have hnn (j : ℕ) (_ : j ≥ j₀) : n j ≠ 0 := (zero_lt_one.trans_le (hn₁ j)).ne'
  let T := vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m)))
    (S.bandRealTest hn hα j₀ w Q m (χ m))
  let E (r : ℝ → Space → Space → ℝ) (p : PT) : ℂ :=
    ((χ m p.1 * S.bandEdge hn hα j₀ w Q m (r p.1 p.2.1 p.2.2) p.1 p.2.1 p.2.2 : ℝ) : ℂ)
  let R (p : PT) : ℂ :=
    (S.bandBracketSymbol hn hα j₀ w Q m (χ m) (S.bandDriftHamiltonian m) p.1 p.2.1 p.2.2 : ℂ)
  obtain ⟨hEp, hEpc⟩ := S.edge_symbol_smooth hn hα j₀ w Q m (hχ m) (hχc m) hH hQ hQc hnn (hb m)
    hnonneg (S.contDiff_bandPartialRate_joint m (hb m) hnonneg)
  obtain ⟨hEm, hEmc⟩ := S.edge_symbol_smooth hn hα j₀ w Q m (hχ m) (hχc m) hH hQ hQc hnn (hb m)
    hnonneg (S.contDiff_bandMaterialRate_joint m (hb m) (hB m) hnonneg)
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  have hd : ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) :=
    ContDiff.sum fun i _ ↦ ((hproj i).comp ((hB m).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).mul
        ((hproj i).comp (contDiff_snd.comp contDiff_snd))
  have hsm := hs m
  rw [he] at hsm
  have hTs : ContDiff ℝ ∞ T := contDiff_transportBracket hd hsm.1
  have hTc : HasCompactSupport T := hasCompactSupport_transportBracket hsm.1 hsm.2
  have hsplit : T + E (S.bandPartialRate m) = R + E (S.bandMaterialRate m) := by
    funext p
    exact S.bracket_drift_bandTest hn hα j₀ w Q m (hb m) hnonneg hQ (hB m) (hsym m) (χ m) p.1
      (fun ht ↦ hH p.1 (subset_tsupport _ ht)) p.2.1 p.2.2
  have hR : R = T + E (S.bandPartialRate m) - E (S.bandMaterialRate m) := eq_sub_of_add_eq hsplit.symm
  have hRs : ContDiff ℝ ∞ R := by
    rw [hR]
    exact (hTs.add hEp).sub hEm
  have hRc : HasCompactSupport R := by
    rw [hR]
    exact (hTc.add hEpc).sub hEmc
  have hZ (plus : Bool) : Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT :=
    ⟨(hmode plus).1 m, (hmode plus).2.1 m⟩
  have h₁ := S.bandPair_symbol_add hZ hTs hTc hEp hEpc
  have h₂ := S.bandPair_symbol_add hZ hRs hRc hEm hEmc
  have hpair : S.bandPair m (symbolAmplitude T) + S.bandPair m (symbolAmplitude (E (S.bandPartialRate m))) =
      S.bandPair m (symbolAmplitude R) + S.bandPair m (symbolAmplitude (E (S.bandMaterialRate m))) := by
    rw [← h₂, ← hsplit]
    exact h₁.symm
  rw [he]
  change _ - S.bandPair m (symbolAmplitude T) =
    _ + S.bandPair m (symbolAmplitude (E (S.bandPartialRate m))) -
      S.bandPair m (symbolAmplitude (E (S.bandMaterialRate m))) - S.bandPair m (symbolAmplitude R)
  have hx : graphJoinPhysicalDriftRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
      (S.k (S.σ m)) δ (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ (S.bandRealTest hn hα j₀ w Q m (χ m) (t, y, ξ) : ℂ))) =
      graphJoinPhysicalDriftRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.k (S.σ m)) δ (S.bandAmplitude hn hα j₀ w Q m (χ m)) := rfl
  rw [hx]
  linarith only [hpair]

/-- Section 8.9, (8.14): when the slab cutoff has zero derivative pairing, as in
`exists_bandSlabCutoff`, the remainder of the band balance tends to zero exactly when the lower row
minus the damping pairing does. -/
theorem tendsto_bandRemainderRow_iff
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hslab : ∀ m, S.bandPair m (S.bandSlabAmplitude hn hα j₀ w Q m (χ m)) = 0)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) :
    Tendsto (fun m ↦ S.bandRemainderRow hn hα j₀ w Q m (χ m) (b₁ m)) atTop (𝓝 0) ↔
      Tendsto (fun m ↦
        graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
          (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m)
          (S.bandAmplitude hn hα j₀ w Q m (χ m)) -
        S.bandPair m (S.bandDampingAmplitude hn hα j₀ w Q m (χ m))) atTop (𝓝 0) := by
  have h₁ := S.tendsto_bandDriftDefect hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj hsym
  have h₂ := S.tendsto_bandRootDefect hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have h₁₂ := h₁.add h₂
  rw [add_zero] at h₁₂
  constructor <;> intro h
  · have h' := h.sub h₁₂
    rw [sub_zero] at h'
    refine h'.congr fun m ↦ ?_
    simp only [bandRemainderRow, hslab m]
    ring
  · have h' := h₁₂.add h
    rw [add_zero] at h'
    refine h'.congr fun m ↦ ?_
    simp only [bandRemainderRow, hslab m]
    ring

end Band

end GraphJoinFailureSequence
end NLW
