module

public import NLW.Acoustic.LogFacePlateauBandLaw
import all NLW.Acoustic.LogFacePlateauBandLaw
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Acoustic.GraphJoinSignedMixedRows

/-! # Finite-scale midpoint envelopes for the logarithmic plateau rows

A single active prefix works on the compact time support. Compactness in the
covector follows from the carrier test, so the resulting envelopes may depend
on the member of the sequence. -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW
namespace GraphJoinFailureSequence

local notation "FT" => ℝ × Space
local notation "P" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

private theorem exists_envelope_of_compact_symbol {f : P → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let q := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ))
    Measurable (fun p : P ↦ q p.1 p.2.1 p.2.2) ∧
      ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖q t z ξ‖ ≤ M z := by
  intro q
  let K := (fun p : P ↦ p.2.1) '' tsupport f
  have hK : IsCompact K := hc.image (continuous_fst.comp continuous_snd)
  have hz (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y, ξ), h, rfl⟩
  obtain ⟨_, _, _, _, _, _, C, hC, hbound⟩ := exists_graph_join_compact_symbol_test_quantization
    hf hK hz (s := univ) isClosed_univ (fun _ _ _ ht ↦ (ht (mem_univ _)).elim)
    (exists_bandTest_quantization_jet hf hc)
  exact ⟨measurable_band_synthesis (f := fun t y ξ ↦ f (t, y, ξ)) hf.continuous.measurable,
    fun _ ↦ C, integrable_const C, fun t z ξ ↦ (hbound t z ξ).1.trans
      (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)))⟩

private theorem compact_fixed_band_sum {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbz : ∀ x ≥ narrowWindowB, b x = 0)
    {G : ℕ → P → ℝ} (hG : ∀ j p, p.1 ∈ tsupport χ → ContDiffAt ℝ ∞ (G j) p)
    {K : Set (Space × Space)} (hK : IsCompact K)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hGz : ∀ j (p : P), (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) ∉ K → G j p = 0) :
    let f := fun p : P ↦ ((χ p.1 * ∑ j ∈ S.bandPrefix hn hα J m p.1,
      b (n j / (Real.log (1 / S.bandScale m p.1) / α)) * G j p : ℝ) : ℂ)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  let H := S.bandScale m
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hp (t : ℝ) : 0 < H t := mul_pos (S.k_pos _) (Real.exp_pos _)
  let T := insert 0 (tsupport χ)
  obtain ⟨t₀, _, hmin⟩ := (hχc.insert 0).exists_isMinOn
    (show T.Nonempty from ⟨0, mem_insert _ _⟩) hH.continuous.continuousOn
  let h := H t₀ / 2
  let s := scaledNarrowWindowActive n hn hα J h
  let N (t : ℝ) := Real.log (1 / H t) / α
  let f' := fun p : P ↦ ((χ p.1 * ∑ j ∈ s, b (n j / N p.1) * G j p : ℝ) : ℂ)
  have heq : f = f' := by
    funext p
    by_cases ht : p.1 ∈ tsupport χ
    · exact congrArg (fun x : ℝ ↦ ((χ p.1 * x : ℝ) : ℂ))
        (S.sum_bandPrefix_eq_sum_fixed hn hα J m (half_pos (hp t₀))
          (div_le_div_of_nonneg_right (hmin (mem_insert_of_mem _ ht)) zero_le_two)
          (hH₁ _ ht) hbz (fun j ↦ G j p))
    · have hz := image_eq_zero_of_notMem_tsupport ht
      simp only [f, f', hz, zero_mul]
  rw [heq]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases ht : p.1 ∈ tsupport χ
    · have hNpos : 0 < N p.1 := div_pos (Real.log_pos ((lt_div_iff₀ (hp _)).2
          (by simpa using hH₁ _ ht))) hα
      have hl := (Real.contDiffAt_log.mpr (one_div_ne_zero (hp p.1).ne')).comp p.1
        (contDiffAt_const.div hH.contDiffAt (hp p.1).ne')
      have hN : ContDiffAt ℝ ∞ N p.1 := hl.div_const α
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((hχ.contDiffAt.comp p contDiffAt_fst).mul (ContDiffAt.sum fun j _ ↦
          (hb.contDiffAt.comp p (contDiffAt_const.div (hN.comp p contDiffAt_fst) hNpos.ne')).mul
            (hG j p ht)))
    · have hz := (continuous_fst.continuousAt (x := p)).eventually
          ((isClosed_tsupport χ).isOpen_compl.eventually_mem ht)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with q hq
      simp only [f', image_eq_zero_of_notMem_tsupport hq, zero_mul, Complex.ofReal_zero]
  · let A (j : ℕ) (p : ℝ × (Space × Space)) : P :=
      (p.1, p.2.1, (n j * (H p.1)⁻¹) • p.2.2)
    have hA (j : ℕ) : Continuous (A j) := continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.mul ((hH.continuous.comp continuous_fst).inv₀
          (fun p ↦ (hp p.1).ne'))).smul (continuous_snd.comp continuous_snd)))
    apply HasCompactSupport.of_support_subset_isCompact
      (K := ⋃ j ∈ s, A j '' (tsupport χ ×ˢ K))
      (s.isCompact_biUnion fun j _ ↦ (hχc.prod hK).image (hA j))
    intro p hp'
    by_contra hz
    apply hp'
    by_cases ht : p.1 ∈ tsupport χ
    · have hsum : (∑ j ∈ s, b (n j / N p.1) * G j p) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hGz j p ?_, mul_zero]
        intro hmem
        apply hz
        have hn0 := hnn j (mem_scaledNarrowWindowActive.mp hj).1
        refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, ⟨(p.1, p.2.1,
          (n j)⁻¹ • (H p.1 • p.2.2)), ⟨ht, hmem⟩, ?_⟩⟩⟩
        have hc : (n j * (H p.1)⁻¹) * ((n j)⁻¹ * H p.1) = 1 := by
          field_simp [(hp p.1).ne', hn0]
        simp only [A, smul_smul, hc, one_smul]
      simp only [f', hsum, mul_zero, Complex.ofReal_zero]
    · simp only [f', image_eq_zero_of_notMem_tsupport ht, zero_mul, Complex.ofReal_zero]

private theorem contDiff_bandProbeMap (j : ℕ) :
    ContDiff ℝ ∞ (fun p : P ↦ ((S.bandPhase m p.1, p.2.1),
      (n j)⁻¹ • (S.bandScale m p.1 • p.2.2))) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact (((S.contDiff_bandPhase m).comp contDiff_fst).prodMk
    (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_const.fun_smul
    ((hH.comp contDiff_fst).fun_smul (contDiff_snd.comp contDiff_snd)))

private theorem contDiff_carrierProbe (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
      graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)) :=
  hQ.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))

private theorem contDiff_bandWeight {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (j : ℕ) :
    ContDiff ℝ ∞ (fun p ↦ logBandWeight graphJoinBandStep n w j (k p)) :=
  (graph_join_band_step_spec.1.comp ((hk.sub contDiff_const).div_const _)).sub
    (graph_join_band_step_spec.1.comp ((hk.sub contDiff_const).div_const _))

private theorem bandCutoff_zero (x : ℝ) (hx : narrowWindowB ≤ x) : graphJoinBandTopCutoff x = 0 :=
  graph_join_log_band_cutoff_spec.2.2.2.2.2.1 x
    ((by norm_num [narrowWindowB] : narrowWindowB / 5 ≤ narrowWindowB).trans hx)

/-- Section 8.9: the localized moving top row has a measurable amplitude and an integrable shift
envelope at each fixed member, without uniform estimates on the transition jets. -/
theorem exists_bandTopAmplitude_envelope {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    let q := S.bandTopAmplitude hn hα J w Q m χ
    Measurable (fun p : P ↦ q p.1 p.2.1 p.2.2) ∧
      ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖q t z ξ‖ ≤ M z := by
  let K := (fun p : WeylTestAmbient ↦ (p.2.1, p.2.2.1)) '' tsupport Q
  have hK : IsCompact K := hQc.image ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  let H := S.bandScale m
  let N (t : ℝ) := Real.log (1 / H t) / α
  let G (j : ℕ) (p : P) := (-(n j * (δ / α)) / N p.1 ^ 2) *
    (logBandWeight graphJoinBandStep n w j (S.bandFrequency m p.1 p.2.1 p.2.2) *
      graphJoinCarrierProbe Q (S.bandPhase m p.1) (p.2.1, (n j)⁻¹ • (H p.1 • p.2.2)))
  have hG (j : ℕ) (p : P) (ht : p.1 ∈ tsupport χ) : ContDiffAt ℝ ∞ (G j) p := by
    have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hp : 0 < H p.1 := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hNpos : 0 < N p.1 := div_pos (Real.log_pos ((lt_div_iff₀ hp).2
      (by simpa using hH₁ _ ht))) hα
    have hl := (Real.contDiffAt_log.mpr (one_div_ne_zero hp.ne')).comp p.1
      (contDiffAt_const.div hH.contDiffAt hp.ne')
    have hN : ContDiffAt ℝ ∞ N p.1 := hl.div_const α
    exact (contDiffAt_const.div ((hN.comp p contDiffAt_fst).pow 2) (pow_ne_zero _ hNpos.ne')).mul
      ((contDiff_bandWeight w (S.contDiff_bandFrequency_joint m hb he) j).contDiffAt.mul
        (((contDiff_carrierProbe Q hQ).comp (S.contDiff_bandProbeMap (n := n) m j)).contDiffAt))
  have hz (j : ℕ) (p : P) (hp : (p.2.1, (n j)⁻¹ • (H p.1 • p.2.2)) ∉ K) : G j p = 0 := by
    have hzero : graphJoinCarrierProbe Q (S.bandPhase m p.1)
        (p.2.1, (n j)⁻¹ • (H p.1 • p.2.2)) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hp ⟨_, h, rfl⟩
    simp only [G, hzero, mul_zero]
  have hdz (x : ℝ) (hx : narrowWindowB ≤ x) : deriv graphJoinBandTopCutoff x = 0 := by
    have hlt : narrowWindowB / 5 < x :=
      (by norm_num [narrowWindowB] : narrowWindowB / 5 < narrowWindowB).trans_le hx
    have hx' : ∀ᶠ z in 𝓝 x, narrowWindowB / 5 < z := Ioi_mem_nhds hlt
    have hh : graphJoinBandTopCutoff =ᶠ[𝓝 x] 0 :=
      hx'.mono fun z hz ↦ graph_join_log_band_cutoff_spec.2.2.2.2.2.1 z hz.le
    exact hh.deriv_eq.trans (deriv_const x 0)
  obtain ⟨hs, hc⟩ := S.compact_fixed_band_sum hn hα J m hχ hχc hH₁
    graph_join_log_band_cutoff_spec.1.deriv' hdz hG hK hnn hz
  have hEq : (fun p : P ↦ ((χ p.1 * S.bandTop hn hα J w Q m p.1 p.2.1 p.2.2 : ℝ) : ℂ)) =
      fun p : P ↦ ((χ p.1 * ∑ j ∈ S.bandPrefix hn hα J m p.1,
        deriv graphJoinBandTopCutoff (n j / N p.1) * G j p : ℝ) : ℂ) := by
    funext p
    simp only [bandTop, G, H, N, mul_assoc]
  exact exists_envelope_of_compact_symbol (hEq ▸ hs) (hEq ▸ hc)

/-- (8.35): the localized edge row has a measurable amplitude with an integrable shift envelope for
a smooth logarithmic rate. This finite-scale estimate does not use the narrow-window energy. -/
theorem exists_bandEdgeAmplitude_envelope {χ : ℝ → ℝ} {r : ℝ → Space → Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hr : ContDiff ℝ ∞ (fun p : P ↦ r p.1 p.2.1 p.2.2)) :
    let q := S.bandEdgeAmplitude hn hα J w Q m χ r
    Measurable (fun p : P ↦ q p.1 p.2.1 p.2.2) ∧
      ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖q t z ξ‖ ≤ M z := by
  let K := (fun p : WeylTestAmbient ↦ (p.2.1, p.2.2.1)) '' tsupport Q
  have hK : IsCompact K := hQc.image ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  let k (p : P) := S.bandFrequency m p.1 p.2.1 p.2.2
  let d (j : ℕ) (p : P) := deriv graphJoinBandStep ((k p - n j) / w j) *
    (k p * r p.1 p.2.1 p.2.2 / w j)
  let G (j : ℕ) (p : P) := (d j p - d (j + 1) p) * graphJoinCarrierProbe Q
    (S.bandPhase m p.1) (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2))
  have hk : ContDiff ℝ ∞ k := S.contDiff_bandFrequency_joint m hb he
  have hd (j : ℕ) : ContDiff ℝ ∞ (d j) :=
    (graph_join_band_step_spec.1.deriv'.comp ((hk.sub contDiff_const).div_const _)).mul
      ((hk.mul hr).div_const _)
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) :=
    ((hd j).sub (hd (j + 1))).mul ((contDiff_carrierProbe Q hQ).comp
      (S.contDiff_bandProbeMap (n := n) m j))
  have hz (j : ℕ) (p : P) (hp : (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) ∉ K) : G j p = 0 := by
    have hzero : graphJoinCarrierProbe Q (S.bandPhase m p.1)
        (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hp ⟨_, h, rfl⟩
    simp only [G, hzero, mul_zero]
  obtain ⟨hs, hc⟩ := S.compact_fixed_band_sum hn hα J m hχ hχc hH₁
    graph_join_log_band_cutoff_spec.1 bandCutoff_zero (fun j p _ ↦ (hG j).contDiffAt) hK hnn hz
  exact exists_envelope_of_compact_symbol hs hc

/-- The fixed-radian-covector logarithmic rate in the exact time row is smooth. -/
theorem contDiff_bandPartialRate_joint
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : P ↦ S.bandPartialRate m p.1 p.2.1 p.2.2) := by
  let k (p : P) := S.bandFrequency m p.1 p.2.1 p.2.2
  have hk : ContDiff ℝ ∞ k := S.contDiff_bandFrequency_joint m hb he
  have hd (p : P) : deriv (fun t ↦ S.bandFrequency m t p.2.1 p.2.2) p.1 =
      fderiv ℝ k p (1, 0, 0) :=
    (((hk.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  unfold bandPartialRate
  simp_rw [hd]
  exact ((hk.fderiv_right (by simp)).clm_apply contDiff_const).div hk
    (fun p ↦ (S.bandFrequency_pos m he p.1 p.2.1 p.2.2).ne')

/-- (8.35): differentiating the readout with the weights held fixed preserves the per-member shift
envelope. The derivative vanishes off the support of the original carrier test. -/
theorem exists_bandReadoutAmplitude_envelope {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    let q := S.bandReadoutAmplitude hn hα J w Q m χ
    Measurable (fun p : P ↦ q p.1 p.2.1 p.2.2) ∧
      ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖q t z ξ‖ ≤ M z := by
  let K := (fun p : WeylTestAmbient ↦ (p.2.1, p.2.2.1)) '' tsupport Q
  have hK : IsCompact K := hQc.image ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  let X := ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space
  let A (p : X) := graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)
  let H := S.bandScale m
  let D (j : ℕ) (p : P) : X := ((deriv (S.bandPhase m) p.1, 0),
    (n j)⁻¹ • ((-δ * H p.1) • p.2.2))
  let G (j : ℕ) (p : P) :=
    logBandWeight graphJoinBandStep n w j (S.bandFrequency m p.1 p.2.1 p.2.2) *
      fderiv ℝ A ((S.bandPhase m p.1, p.2.1), (n j)⁻¹ • (H p.1 • p.2.2)) (D j p)
  have hA : ContDiff ℝ ∞ A := contDiff_carrierProbe Q hQ
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hD (j : ℕ) : ContDiff ℝ ∞ (D j) :=
    (((S.contDiff_bandPhase m).deriv'.comp contDiff_fst).prodMk contDiff_const).prodMk
      (contDiff_const.fun_smul ((contDiff_const.mul (hH.comp contDiff_fst)).fun_smul
        (contDiff_snd.comp contDiff_snd)))
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) :=
    (contDiff_bandWeight w (S.contDiff_bandFrequency_joint m hb he) j).mul
      (((hA.fderiv_right (by simp)).comp (S.contDiff_bandProbeMap (n := n) m j)).clm_apply (hD j))
  have hz (j : ℕ) (p : P) (hp : (p.2.1, (n j)⁻¹ • (H p.1 • p.2.2)) ∉ K) : G j p = 0 := by
    have hx : ((S.bandPhase m p.1, p.2.1), (n j)⁻¹ • (H p.1 • p.2.2)) ∉ tsupport A := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      have hc : Continuous (fun z : X ↦ (z.1.2, z.2)) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_snd
      have ho := (hc.continuousAt (x := ((S.bandPhase m p.1, p.2.1), (n j)⁻¹ •
        (H p.1 • p.2.2)))).eventually (hK.isClosed.isOpen_compl.eventually_mem hp)
      filter_upwards [ho] with z hz
      exact image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hz ⟨_, h, rfl⟩
    dsimp only [G]
    rw [fderiv_of_notMem_tsupport ℝ hx]
    exact mul_zero _
  obtain ⟨hs, hc⟩ := S.compact_fixed_band_sum hn hα J m hχ hχc hH₁
    graph_join_log_band_cutoff_spec.1 bandCutoff_zero (fun j p _ ↦ (hG j).contDiffAt) hK hnn hz
  exact exists_envelope_of_compact_symbol hs hc

/-- Section 8.8, large relative frequencies: finite-scale smooth realized coefficients and an
order-one root bound give measurable, square-integrable signed modes. -/
theorem measurable_memLp_bandMode
    (hb : ∀ i j, Measurable (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    {A : ℝ} (hA : 0 ≤ A)
    (hbA : ∀ t z ξ, ‖graphJoinMetricSignedAmplitude
      (fun i j x ↦ S.metric (S.σ m) i j (t, x)) false z ξ‖ ≤ A * japaneseBracket ξ)
    (plus : Bool) : Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT := by
  let l := S.σ m
  let B := S.drift l
  let u := S.v l
  have hu := S.v_isAdjointTest l
  have hv := isTest_transport (u := u) (B := fun i p ↦ B (levelPhysicalCoordinates p) i)
    (fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp levelPhysicalCoordinates.contDiff)) ⟨hu.1, hu.2.1⟩
  have hH : Measurable (S.bandScale m) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  let χ := fun r : ℝ ↦ Real.smoothTransition (r - 1)
  have hχm : Measurable (fun p : FT ↦ carrierP χ (S.bandScale m p.1) p.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hH.comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)).sub_const _)
  have hU {f : ScalarCoordinates 3 → ℂ} (hf : Continuous f) :
      Measurable (fun p : FT ↦ carrierP χ (S.bandScale m p.1) p.2 • physicalCarrierAngularProfile f p) :=
    hχm.smul (((measurable_scalarSpatialFourier hf).comp adjointAngularCoordinates.symm.measurable).const_smul _)
  have hq := measurable_graph_join_metric_signed_amplitude_family
    (fun t i j x ↦ S.metric l i j (t, x)) hb false
  have hX := measurable_timeWeylShiftIntegral (ν := highSignedShiftMeasure) hq (hU hu.1.continuous)
  have hY := hU hv.1.continuous
  have hm : Measurable (S.bandMode m plus) := by
    cases plus
    · exact (hX.add (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    · exact (hX.sub (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  refine ⟨hm, ?_⟩
  have hw := memLp_graph_join_physical_mixed_mode_bracket (S.metric l) B hb hB
    hu.1 hu.2.1 (S.k l) δ plus hA hbA
  refine hw.norm.mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  change ‖S.bandMode m plus p‖ ≤ ‖japaneseBracket p.2 • S.bandMode m plus p‖
  rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket _)

/-- For (8.30): all four summands of the exact time derivative have integrable midpoint kernels, the
summand-integrability premise of `eventually_bandActualBalance`. -/
theorem integrable_bandDerivative_midpoint {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j))
    (plus : Bool) (hm : Measurable (S.bandMode m plus)) (h₂ : MemLp (S.bandMode m plus) 2 MFT) :
    ∀ f ∈ ({S.bandSlabAmplitude hn hα J w Q m χ, S.bandTopAmplitude hn hα J w Q m χ,
      S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m),
      S.bandReadoutAmplitude hn hα J w Q m χ} : Set (ℝ → Space → Space → ℂ)),
      Integrable (highPhysicalMidpointKernel id f (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT) := by
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ))
  have hI {f : ℝ → Space → Space → ℂ}
      (hf : Measurable (fun p : P ↦ f p.1 p.2.1 p.2.2) ∧
        ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖f t z ξ‖ ≤ M z) :
      Integrable (highPhysicalMidpointKernel id f (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT) := by
    obtain ⟨hf, _, hMi, hMb⟩ := hf
    exact S.integrable_bandMode_midpoint m hf hMi hMb plus hm h₂
  intro f hf
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact S.integrable_bandSlabAmplitude_midpoint hn hα J w Q m χ hQ hQc hχ hχc hH₁
      hw hw₁ hgap hb hκ hell plus hm h₂
  · exact hI (S.exists_bandTopAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he)
  · exact hI (S.exists_bandEdgeAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he
      (S.contDiff_bandPartialRate_joint m hb he))
  · exact hI (S.exists_bandReadoutAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he)

end GraphJoinFailureSequence

open scoped ComplexConjugate FourierTransform InnerProductSpace NNReal

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- For (8.30): Fubini writes the joint midpoint pairing as an integral of spatial Fourier-side
pairings at fixed time. This also gives the integrability of the spatial pairing as a function of
time. -/
theorem graphJoinMidpointPairing_eq_time_integral {ν : Measure Space} [SFinite ν]
    {q : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (hi : Integrable (highPhysicalMidpointKernel id q u v) (ν.prod MFT)) :
    let a (t : ℝ) := ∫ ξ : Space, weylFourierOp ν (q t) (fun x ↦ u (t, x)) ξ * conj (v (t, ξ))
    Integrable a ∧ graphJoinMidpointPairing ν q u v = ∫ t, a t := by
  intro a
  let f := highPhysicalMidpointKernel id q u v
  have he (p : FT) : (∫ z, f (z, p) ∂ν) =
      weylFourierOp ν (q p.1) (fun x ↦ u (p.1, x)) p.2 * conj (v p) := by
    rw [weylFourierOp, ← integral_mul_const]
    rfl
  refine ⟨hi.swap.integral_prod_left.integral_prod_left.congr (.of_forall fun t ↦ ?_), ?_⟩
  · exact integral_congr_ae (.of_forall fun ξ ↦ he (t, ξ))
  · rw [graphJoinMidpointPairing, integral_prod_symm _ hi]
    change (∫ p : FT, ∫ z, f (z, p) ∂ν ∂MFT) = _
    exact (integral_prod _ (show Integrable (fun p : FT ↦ ∫ z, f (z, p) ∂ν) MFT from
      hi.swap.integral_prod_left)).trans (integral_congr_ae (.of_forall fun t ↦
        integral_congr_ae (.of_forall fun ξ ↦ he (t, ξ))))

private theorem integral_highSigned_compact_kernel {a : Space → Space → ℂ}
    (u : Space → ℂ) (x : Space) (c : ℂ)
    (hi : Integrable (fun z ↦ highSignedShiftAmplitude 0 a z (x - (1 / 2 : ℝ) • z) *
      u (x - z) * c) highSignedShiftMeasure) :
    (∫ z, highSignedShiftAmplitude 0 a z (x - (1 / 2 : ℝ) • z) *
      u (x - z) * c ∂highSignedShiftMeasure) =
    ∫ l : Space, windowSpatialFourier a l (x - (1 / 2 : ℝ) • ((2 * Real.pi) • l)) *
      u (x - (2 * Real.pi) • l) * c := by
  let f (z : Space) := highSignedShiftAmplitude 0 a z (x - (1 / 2 : ℝ) • z) * u (x - z) * c
  have h0 : f 0 = 0 := by simp [f, highSignedShiftAmplitude, signedAtomShiftAmplitude]
  rw [highSignedShiftMeasure, integrable_add_measure] at hi
  change (∫ z, f z ∂highSignedShiftMeasure) = _
  have hdir : Integrable f (Measure.dirac 0) := hi.1
  have hcont : Integrable f (radianShiftMeasure.withDensity fun z ↦ signedShiftWeight z) := hi.2
  rw [highSignedShiftMeasure, integral_add_measure hdir hcont, integral_dirac, h0, zero_add,
    integral_withDensity_eq_integral_smul measurable_signedShiftWeight]
  have ha : ∀ᵐ z ∂radianShiftMeasure, (signedShiftWeight z : ℝ≥0) • f z =
      windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) (x - (1 / 2 : ℝ) • z) * u (x - z) * c := by
    filter_upwards [signed_radian_ne_zero_ae] with z hz
    let d := windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) (x - (1 / 2 : ℝ) • z)
    have hd : signedShiftWeight z • ((japaneseBracket z ^ (12 : ℕ)) • d) = d := by
      change (japaneseBracket z ^ (12 : ℕ))⁻¹ • ((japaneseBracket z ^ (12 : ℕ)) • d) = d
      exact inv_smul_smul₀ (pow_ne_zero _ (japaneseBracket_pos z).ne') _
    simp only [f, highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_eq_right hz,
      ← smul_mul_assoc]
    exact congrArg (fun v : ℂ ↦ v * u (x - z) * c) hd
  rw [integral_congr_ae ha, radianShiftMeasure, measurableEmbedding_radianShift.integral_map]
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero), one_smul]

/-- Section 8.9: the compact signed shift pairing in radian coordinates is a time integral of the
ordinary Fourier midpoint pairing. The outer frequency Jacobian is explicit; no Jacobian remains in
the shift variable. -/
theorem graphJoinMidpointPairing_eq_angular_time_integral
    {a : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (hi : Integrable (highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0 (a t)) u v)
      (highSignedShiftMeasure.prod MFT)) :
    let c := 2 * Real.pi
    let b (t : ℝ) (x : Space) :=
      (∫ l : Space, windowSpatialFourier (a t) l (c • (x - (1 / 2 : ℝ) • l)) *
        u (t, c • (x - l))) * conj (v (t, c • x))
    (∀ᵐ t ∂(volume : Measure ℝ), Integrable (b t)) ∧ Integrable (fun t ↦ ∫ x, b t x) ∧
      graphJoinMidpointPairing highSignedShiftMeasure
        (fun t ↦ highSignedShiftAmplitude 0 (a t)) u v = c ^ (3 : ℕ) • ∫ t, ∫ x, b t x := by
  intro c b
  let f := highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0 (a t)) u v
  let B (p : FT) : ℂ := ∫ z, f (z, p) ∂highSignedShiftMeasure
  have hB : Integrable B MFT := hi.swap.integral_prod_left
  have he : ∀ᵐ p ∂MFT, B p =
      (∫ l : Space, windowSpatialFourier (a p.1) l (p.2 - (1 / 2 : ℝ) • (c • l)) *
        u (p.1, p.2 - c • l)) * conj (v p) := by
    have hf : Integrable f (highSignedShiftMeasure.prod MFT) := hi
    filter_upwards [hf.swap.prod_right_ae] with p hp
    rw [← integral_mul_const]
    change (∫ z, f (z, p) ∂highSignedShiftMeasure) = _
    change Integrable (fun z ↦ f (z, p)) highSignedShiftMeasure at hp
    exact integral_highSigned_compact_kernel (a := a p.1) (fun x ↦ u (p.1, x)) p.2 (conj (v p)) hp
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  have hscale (t : ℝ) : (∫ x : Space, B (t, x)) = c ^ (3 : ℕ) • ∫ x : Space, B (t, c • x) := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun x : Space ↦ B (t, x)) c (hR := hc.le)
    rw [finrank_euclideanSpace_fin] at h
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_smul]
  have hslice : ∀ᵐ t ∂(volume : Measure ℝ), (fun x : Space ↦ B (t, c • x)) =ᵐ[volume] b t := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
    have ht' : ∀ᵐ x : Space, B (t, c • x) =
        (∫ l : Space, windowSpatialFourier (a t) l (c • x - (1 / 2 : ℝ) • (c • l)) *
          u (t, c • x - c • l)) * conj (v (t, c • x)) := by
      exact (Measure.quasiMeasurePreserving_smul volume hc.ne').tendsto_ae.eventually ht
    exact ht'.mono fun x hx ↦ by
      dsimp only
      simpa only [b, smul_sub, smul_comm c (1 / 2 : ℝ)] using hx
  have hcoe : ∀ᵐ t ∂(volume : Measure ℝ), (∫ x : Space, B (t, x)) = c ^ (3 : ℕ) • ∫ x, b t x :=
    hslice.mono fun t ht ↦ (hscale t).trans (congrArg (fun v : ℂ ↦ c ^ (3 : ℕ) • v) (integral_congr_ae ht))
  have hb : Integrable (fun t ↦ ∫ x, b t x) := by
    have h : Integrable (fun t ↦ c ^ (3 : ℕ) • ∫ x, b t x) := hB.integral_prod_left.congr hcoe
    exact (h.smul ((c ^ (3 : ℕ))⁻¹)).congr (.of_forall fun t ↦ inv_smul_smul₀ (pow_ne_zero _ hc.ne') _)
  refine ⟨?_, hb, ?_⟩
  · filter_upwards [hslice, hB.prod_right_ae] with t ht hi'
    exact ((integrable_comp_smul_iff volume _ hc.ne').mpr hi').congr ht
  rw [graphJoinMidpointPairing]
  change (∫ p, f p ∂(highSignedShiftMeasure.prod MFT)) = _
  rw [integral_prod_symm _ hi]
  change (∫ p, B p ∂MFT) = _
  rw [integral_prod _ hB, integral_congr_ae hcoe, integral_smul]

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

/-- Section 8.9: a compact matrix symbol with zero exterior value has the same time-integrated Weyl
pairing in the signed shift and physical operator conventions, provided the Fourier representatives
are related by dilation. The states here use the unnormalized dilation, hence the outer Jacobian. -/
theorem sum_graphJoinMidpointPairing_eq_integral_narrowWindow
    {H : ℝ → ℝ} {y₀ : Space} {q : ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ}
    {u : Fin 2 → FT → ℂ} {Z : ℝ → PairL²} {T : ℝ → Op}
    (hzero : ∀ t z, q t y₀ z = 0)
    (hrep : ∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (H t) (q t) (T t))
    (hZ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x))
      =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume))
    (hi : ∀ i j, Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q t y (H t • ξ) i j)) (u j) (u i))
      (highSignedShiftMeasure.prod MFT)) :
    let p (t : ℝ) : ℂ := ⟪Z t, T t (Z t)⟫_ℂ
    Integrable p ∧ (∑ i : Fin 2, ∑ j : Fin 2, graphJoinMidpointPairing highSignedShiftMeasure
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q t y (H t • ξ) i j)) (u j) (u i)) =
      (2 * Real.pi) ^ (3 : ℕ) • ∫ t, p t := by
  intro p
  let c : ℝ := 2 * Real.pi
  let a (i j : Fin 2) (t : ℝ) (y ξ : Space) := q t y (H t • ξ) i j
  let b (i j : Fin 2) (t : ℝ) (x : Space) :=
    (∫ l : Space, windowSpatialFourier (a i j t) l (c • (x - (1 / 2 : ℝ) • l)) *
      u j (t, c • (x - l))) * conj (u i (t, c • x))
  have h (i j : Fin 2) := graphJoinMidpointPairing_eq_angular_time_integral (hi i j)
  have hbi : ∀ i j, ∀ᵐ t ∂(volume : Measure ℝ), Integrable (b i j t) := fun i j ↦ (h i j).1
  have hbt : ∀ i j, Integrable (fun t ↦ ∫ x, b i j t x) := fun i j ↦ (h i j).2.1
  have hba : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i j, Integrable (b i j t) := by
    simp only [ae_all_iff]
    exact hbi
  have heq : ∀ᵐ t ∂(volume : Measure ℝ), p t = ∑ i : Fin 2, ∑ j : Fin 2, ∫ x, b i j t x := by
    filter_upwards [hrep, hZ, hba] with t ht hzt hbi'
    let A := fun i j l z ↦ windowMatrixSpatialFourier (q t) z i j l
    have hz : q t y₀ = 0 := funext (hzero t)
    have hrow (i : Fin 2) :
        (fun x : Space ↦ conj ((𝓕 (Z t i) : Lp ℂ 2 volume) x) *
          windowMatrixWeylFourierRow A (q t y₀) (c * H t) (Z t) i x) =ᵐ[volume]
          fun x ↦ ∑ j, b i j t x := by
      filter_upwards [hzt i] with x hx
      have hin (j : Fin 2) :
          weylFourierOp volume (scaledWeylAmplitude (A i j) (c * H t))
            (𝓕 (Z t j) : Lp ℂ 2 volume) x =
          ∫ l : Space, windowSpatialFourier (a i j t) l (c • (x - (1 / 2 : ℝ) • l)) *
            u j (t, c • (x - l)) := by
        unfold weylFourierOp
        apply integral_congr_ae
        filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae.eventually
          (hzt j)] with l hl
        rw [← hl]
        simp only [scaledWeylAmplitude, A, windowMatrixSpatialFourier, a]
        congr 1
        unfold windowSpatialFourier
        simp only [smul_smul, mul_comm (H t) c]
      simp only [windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply, hz,
        weylFourierOp_scaled_dirac_zero, Pi.zero_apply, Matrix.zero_apply, zero_mul, add_zero,
        ← hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hin]; exact mul_comm _ _
    change ⟪Z t, T t (Z t)⟫_ℂ = _
    rw [ht, narrowWindowWeylPairing]
    simp only [hzero, sub_zero]
    unfold windowMatrixWeylPairing
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_congr_ae (hrow i)).trans (integral_finsetSum _ fun j _ ↦ hbi' i j)
  have hsum : Integrable (fun t ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∫ x, b i j t x) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbt i j
  refine ⟨hsum.congr (Filter.EventuallyEq.symm heq), ?_⟩
  have hp (i j : Fin 2) : graphJoinMidpointPairing highSignedShiftMeasure
      (fun t ↦ highSignedShiftAmplitude 0 (a i j t)) (u j) (u i) = c ^ (3 : ℕ) • ∫ t, ∫ x, b i j t x :=
    (h i j).2.2
  change (∑ i : Fin 2, ∑ j : Fin 2, graphJoinMidpointPairing highSignedShiftMeasure
    (fun t ↦ highSignedShiftAmplitude 0 (a i j t)) (u j) (u i)) = c ^ (3 : ℕ) • ∫ t, p t
  simp_rw [hp, ← Finset.smul_sum]
  congr 1
  rw [integral_congr_ae heq, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbt i j)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hbt _ j)]

/-- The Fourier slice identification in the matrix conversion can be
realized by inverse Plancherel on almost every time slice. -/
theorem exists_fourier_slices_of_memLp {u : Fin 2 → FT → ℂ}
    (hu : ∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) :
    ∃ Z : ℝ → PairL², ∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume) := by
  classical
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let U (t : ℝ) (j : Fin 2) (x : Space) := u j (t, c • x)
  have hU (j : Fin 2) : ∀ᵐ t ∂(volume : Measure ℝ), MemLp (U t j) 2 volume := by
    filter_upwards [((memLp_two_prod_iff_slice (hu j).1).mp (hu j).2).1] with t ht
    have hi : Integrable (fun x : Space ↦ ‖U t j x‖ ^ (2 : ℕ)) :=
      (integrable_comp_smul_iff volume (fun x : Space ↦ ‖u j (t, x)‖ ^ (2 : ℕ)) hc).mpr
        ht.norm.integrable_sq
    exact (memLp_two_iff_integrable_sq_norm
      (((hu j).1.comp (measurable_const.prodMk (continuous_const_smul c).measurable)).aestronglyMeasurable)).mpr hi
  let Z (t : ℝ) : PairL² := WithLp.toLp 2 fun j ↦
    if h : MemLp (U t j) 2 volume then 𝓕⁻ (h.toLp (U t j)) else 0
  refine ⟨Z, ?_⟩
  have hs : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, MemLp (U t j) 2 volume := by
    simpa only [ae_all_iff] using hU
  filter_upwards [hs] with t ht
  intro j
  simpa only [Z, PiLp.toLp_apply, dite_eq_left (ht j), FourierTransform.fourier_fourierInv_eq] using
    (ht j).coeFn_toLp.symm

private theorem highSignedShiftAmplitude_mul_left (a : Space → Space → ℂ) (c : ℂ) (z ξ : Space) :
    highSignedShiftAmplitude 0 (fun y x ↦ c * a y x) z ξ = c * highSignedShiftAmplitude 0 a z ξ := by
  unfold highSignedShiftAmplitude signedAtomShiftAmplitude
  split_ifs
  · simp
  · unfold windowSpatialFourier
    change _ • 𝓕 (c • (fun y ↦ a y ξ)) _ = _
    simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      integral_const_mul, Complex.real_smul]

namespace GraphJoinFailureSequence

local notation "P" => ℝ × Space × Space

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) (m : ℕ)

/-- For (8.35): a compactly localized scalar row times the Hill current has the same time-integrated
narrow-window operator pairing on the two extracted state components. -/
theorem bandPair_eq_integral_narrowWindow
    {f : ℝ → Space → Space → ℂ} {q : ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ}
    {T : ℝ → Op} {y₀ : Space}
    (hsym : ∀ t y ξ, q t y (S.bandScale m t • ξ) = f t y ξ • hillCurrentMatrix)
    (hzero : ∀ t z, q t y₀ z = 0)
    (hrep : ∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q t) (T t)) :
    let A := fun t ↦ highSignedShiftAmplitude 0 (f t)
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    Measurable (fun p : P ↦ A p.1 p.2.1 p.2.2) →
    (∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ, ‖A t z ξ‖ ≤ M z) →
    (∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) →
    ∃ Z : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) ∧
      S.bandPair m A = ((2 * Real.pi) ^ (3 : ℕ) • ∫ t, ⟪Z t, T t (Z t)⟫_ℂ).re := by
  intro A l U u hAm hM hu
  obtain ⟨M, hMi, hMb⟩ := hM
  obtain ⟨Z, hZ⟩ := exists_fourier_slices_of_memLp hu
  have hA (i j : Fin 2) : (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ q t y (S.bandScale m t • ξ) i j)) = fun t z ξ ↦ hillCurrentMatrix i j * A t z ξ := by
    funext t z ξ
    simp_rw [hsym, Matrix.smul_apply, smul_eq_mul, mul_comm _ (hillCurrentMatrix i j)]
    exact highSignedShiftAmplitude_mul_left (f t) _ z ξ
  have he (i j : Fin 2) : highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q t y (S.bandScale m t • ξ) i j)) (u j) (u i) =
      fun p ↦ hillCurrentMatrix i j * highPhysicalMidpointKernel id A (u j) (u i) p := by
    rw [hA]
    funext p
    simp only [highPhysicalMidpointKernel, mul_assoc]
  have hi (i j : Fin 2) : Integrable (highPhysicalMidpointKernel id A (u j) (u i))
      (highSignedShiftMeasure.prod MFT) :=
    integrable_high_separated_shift_kernel measurable_id hAm hMi hMb
      (hu j).1 (hu i).1 (hu j).2 (hu i).2
  have hI (i j : Fin 2) : Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q t y (S.bandScale m t • ξ) i j)) (u j) (u i))
      (highSignedShiftMeasure.prod MFT) := he i j ▸ (hi i j).const_mul _
  obtain ⟨hTi, hTe⟩ := sum_graphJoinMidpointPairing_eq_integral_narrowWindow hzero hrep hZ hI
  refine ⟨Z, hZ, hTi, ?_⟩
  have hE (i j : Fin 2) : graphJoinMidpointPairing highSignedShiftMeasure
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q t y (S.bandScale m t • ξ) i j)) (u j) (u i) =
      hillCurrentMatrix i j * graphJoinMidpointPairing highSignedShiftMeasure A (u j) (u i) := by
    simp only [graphJoinMidpointPairing, he, integral_const_mul]
  simp_rw [hE] at hTe
  exact (S.bandPair_eq_matrix_midpoint m A hAm hMi hMb hu).trans (congrArg Complex.re hTe)

/-- Proof of (8.14), the factor which depends only on time: the actual top row is the
time-integrated operator pairing of the localized differentiated logarithmic cutoff from
`LogFaceTopRemainder`. -/
theorem bandTopRow_eq_integral_narrowWindow
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {y₀ : Space} (hy₀ : ∀ φ z v, Q (φ, y₀, z, v) = 0) {T : ℝ → Op} :
    let q t := fun y z ↦ (χ t : ℂ) • graphJoinLogBandTop (S.bandPrefix hn hα J m t)
      graphJoinBandStep graphJoinBandTopCutoff n w α (S.bandScale m t) δ
      (fun x z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x (WithLp.ofLp z))
      (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z)) y z
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    (∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) →
    (∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q t) (T t)) →
    ∃ Z : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) ∧
      S.bandTopRow hn hα J w Q m χ = ((2 * Real.pi) ^ (3 : ℕ) • ∫ t, ⟪Z t, T t (Z t)⟫_ℂ).re := by
  intro q l U u hu hrep
  obtain ⟨hm, hM⟩ := S.exists_bandTopAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he
  apply S.bandPair_eq_integral_narrowWindow m
    (f := fun t y ξ ↦ ((χ t * S.bandTop hn hα J w Q m t y ξ : ℝ) : ℂ)) (q := q)
    (fun t y ξ ↦ (S.localized_bandTop_smul_current hn hα J w Q m χ t y ξ).symm) _ hrep hm hM hu
  intro t z
  simp only [q, graphJoinLogBandTop, graphJoinCarrierProbe, hy₀,
    mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_smul, smul_zero]

/-- The two signs determine both extracted state components, so their
measurability and square integrability suffice for the matrix conversion. -/
theorem measurable_memLp_bandState_of_bandMode
    (hm : ∀ plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT) :
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    ∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT := by
  intro l U u j
  have h₀ : S.bandMode m true + S.bandMode m false = u 0 := by
    funext p
    simp only [Pi.add_apply, S.bandMode_eq_radianState m, Bool.false_eq_true, ite_false, ite_true]
    change highSignPlus (U.1 p) (U.2 p) + highSignMinus (U.1 p) (U.2 p) = U.1 p
    simp only [highSignPlus, highSignMinus, smul_eq_mul]
    ring
  have h₁ : Complex.I • (S.bandMode m true - S.bandMode m false) = u 1 := by
    funext p
    simp only [Pi.smul_apply, Pi.sub_apply, S.bandMode_eq_radianState m, Bool.false_eq_true, ite_false, ite_true]
    change Complex.I * (highSignPlus (U.1 p) (U.2 p) - highSignMinus (U.1 p) (U.2 p)) = U.2 p
    simp only [highSignPlus, highSignMinus, smul_eq_mul]
    calc
      _ = -(Complex.I ^ 2) * U.2 p := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
  fin_cases j
  · change Measurable (u 0) ∧ MemLp (u 0) 2 MFT
    rw [← h₀]
    exact ⟨(hm true).1.add (hm false).1, (hm true).2.add (hm false).2⟩
  · change Measurable (u 1) ∧ MemLp (u 1) 2 MFT
    rw [← h₁]
    exact ⟨((hm true).1.sub (hm false).1).const_smul _, ((hm true).2.sub (hm false).2).const_smul _⟩

private theorem contDiff_materialMatrix_entry {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space}
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B) (i j : Fin 3) :
    ContDiff ℝ ∞ (graphJoinMaterialMatrix b B i j) := by
  have hDb : ContDiff ℝ ∞ (fun p : FT ↦ fderiv ℝ (b i j) p (1, B p)) :=
    (hb i j).fderiv_right (by simp) |>.clm_apply (contDiff_const.prodMk hB)
  have hDB (k : Fin 3) : ContDiff ℝ ∞ (fun p : FT ↦
      (fderiv ℝ B p (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j) := by
    have hD : ContDiff ℝ ∞ (fun p : FT ↦ fderiv ℝ B p (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
      (hB.fderiv_right (by simp)).clm_apply contDiff_const
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp hD
  unfold graphJoinMaterialMatrix
  exact (contDiff_const.mul hDb).sub (ContDiff.sum fun k _ ↦ (hb k i).mul (hDB k))

private theorem contDiff_materialRate_joint {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space}
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : P ↦ graphJoinMaterialRate (fun i j x ↦ b i j (p.1, x))
      (fun i j x ↦ graphJoinMaterialMatrix b B i j (p.1, x)) p.2.1 p.2.2) := by
  let G := graphJoinMaterialMatrix b B
  have hj (j : Fin 3) : ContDiff ℝ ∞ (fun ξ : Space ↦ ξ j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff
  have hG : ∀ i j, ContDiff ℝ ∞ (G i j) := contDiff_materialMatrix_entry hb hB
  have hp : ContDiff ℝ ∞ (fun p : P ↦ (p.1, p.2.1)) := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let R (p : P) := graphMetricRoot (fun i j y ↦ b i j (p.1, y)) p.2.1 ((2 * Real.pi : ℝ)⁻¹ • p.2.2)
  have hR : ContDiff ℝ ∞ R := (graph_join_radian_root_joint_contDiff b hb he).comp
    (hp.prodMk (contDiff_snd.comp contDiff_snd))
  have hr (p : P) : 0 < R p := by
    unfold R graphMetricRoot graphMetricQuadratic
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg (2 * Real.pi)) (he (p.1, p.2.1) ((2 * Real.pi : ℝ)⁻¹ • p.2.2))))
  have hV (j : Fin 3) : ContDiff ℝ ∞ (fun p : P ↦ p.2.2 j) := (hj j).comp (contDiff_snd.comp contDiff_snd)
  have hnum : ContDiff ℝ ∞ (fun p : P ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      G i j (p.1, p.2.1) * (p.2.2 i * p.2.2 j)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((hG i j).comp hp).mul ((hV i).mul (hV j))
  change ContDiff ℝ ∞ (fun p : P ↦ (∑ i : Fin 3, ∑ j : Fin 3,
    G i j (p.1, p.2.1) * (p.2.2 i * p.2.2 j)) / R p ^ 2)
  exact hnum.div (hR.pow 2) (fun p ↦ pow_ne_zero _ (hr p).ne')

/-- Smoothness of the realized material logarithmic rate in the edge row. -/
theorem contDiff_bandMaterialRate_joint
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : P ↦ S.bandMaterialRate m p.1 p.2.1 p.2.2) :=
  (contDiff_materialRate_joint hb hB he).sub contDiff_const

/-- Proof of (8.14), the factor `ω_j(k)`: the material edge row pairs with the localized
fixed-prefix narrow edge symbol, in the physical operator convention of `LogBandNarrowTransition`.
This identity is prior to the narrow energy estimate. -/
theorem bandTransitionRow_eq_integral_narrowWindow
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {hmin : ℝ} (hmin₀ : 0 < hmin) (hminH : ∀ t ∈ tsupport χ, hmin ≤ S.bandScale m t / 2)
    {y₀ : Space} (hy₀ : ∀ φ z v, Q (φ, y₀, z, v) = 0) {T : ℝ → Op} :
    let H := S.bandScale m
    let q (t : ℝ) (y z : Space) :=
      let k := narrowGapFrequency (S.bandMetric m t) (H t) y (WithLp.ofLp z)
      let r := S.bandMaterialRate m t y ((H t)⁻¹ • z)
      let d j := deriv graphJoinBandStep ((k - n j) / w j) * (k * r / w j)
      ((χ t * ∑ j ∈ scaledNarrowWindowActive n hn hα J hmin,
        graphJoinBandTopCutoff (n j / (Real.log (1 / H t) / α)) * ((d j - d (j + 1)) *
          graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • z)) : ℝ) : ℂ) • hillCurrentMatrix
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    (∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) →
    (∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (H t) (q t) (T t)) →
    ∃ Z : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) ∧
      S.bandTransitionRow hn hα J w Q m χ = ((2 * Real.pi) ^ (3 : ℕ) • ∫ t, ⟪Z t, T t (Z t)⟫_ℂ).re := by
  intro H q l U u hu hrep
  let r := S.bandMaterialRate m
  obtain ⟨hm, hM⟩ := S.exists_bandEdgeAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he
    (S.contDiff_bandMaterialRate_joint m hb hB he)
  have hsym (t : ℝ) (y ξ : Space) : q t y (H t • ξ) =
      ((χ t * S.bandEdge hn hα J w Q m (r t y ξ) t y ξ : ℝ) : ℂ) • hillCurrentMatrix := by
    by_cases ht : t ∈ tsupport χ
    · have hp : 0 < H t := mul_pos (S.k_pos _) (Real.exp_pos _)
      have hx := S.bandEdge_eq_sum_fixed_prefix hn hα J w Q m hmin₀
        (hminH t ht) (hH₁ t ht) (r t y ξ) y ξ
      dsimp only [q]
      rw [inv_smul_smul₀ hp.ne', hx]
      rfl
    · have hz := image_eq_zero_of_notMem_tsupport ht
      simp only [q, hz, zero_mul, Complex.ofReal_zero, zero_smul]
  apply S.bandPair_eq_integral_narrowWindow m hsym _ hrep hm hM hu
  intro t z
  simp only [q, graphJoinCarrierProbe, hy₀,
    mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_smul]

/-- Proof of (8.14), the factor `φ(Θ, y, ζ / k_j)`: the time readout row also has the physical
matrix pairing with the band weights held fixed in the differentiation. -/
theorem bandReadoutPair_eq_integral_narrowWindow
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {y₀ : Space} (hy₀ : y₀ ∉ (fun x : WeylTestAmbient ↦ x.2.1) '' tsupport Q) {T : ℝ → Op} :
    let R t y ξ := ((χ t * S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ : ℝ) : ℂ)
    let q (t : ℝ) (y z : Space) := R t y ((S.bandScale m t)⁻¹ • z) • hillCurrentMatrix
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    (∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) →
    (∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q t) (T t)) →
    ∃ Z : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) ∧
      S.bandPair m (S.bandReadoutAmplitude hn hα J w Q m χ) =
        ((2 * Real.pi) ^ (3 : ℕ) • ∫ t, ⟪Z t, T t (Z t)⟫_ℂ).re := by
  intro R q l U u hu hrep
  obtain ⟨hm, hM⟩ := S.exists_bandReadoutAmplitude_envelope hn hα J w Q m hχ hχc hH₁ hQ hQc hnn hb he
  have hsym (t : ℝ) (y ξ : Space) : q t y (S.bandScale m t • ξ) = R t y ξ • hillCurrentMatrix := by
    have hp : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    dsimp only [q]
    rw [inv_smul_smul₀ hp.ne']
  apply S.bandPair_eq_integral_narrowWindow m hsym _ hrep hm hM hu
  let Y := (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q
  have hY : IsClosed Y := (hQc.image (continuous_fst.comp continuous_snd)).isClosed
  let X := ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space
  let A (p : X) := graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)
  have hz (τ : WeylPhaseAmbient × (ℝ × ℝ)) (z : Space) : fderiv ℝ A ((τ, y₀), z) = 0 := by
    apply fderiv_of_notMem_tsupport ℝ
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hc : Continuous (fun p : X ↦ p.1.2) := continuous_snd.comp continuous_fst
    have hn := (hc.continuousAt (x := ((τ, y₀), z))).eventually (hY.isOpen_compl.eventually_mem hy₀)
    filter_upwards [hn] with p hp
    exact image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hp ⟨_, h, rfl⟩
  dsimp only [A] at hz
  intro t z
  have hv (ξ : Space) : S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y₀ ξ = 0 := by
    unfold bandReadoutTime
    apply Finset.sum_eq_zero
    intro j _
    rw [hz]
    change _ * (_ * (0 : ℝ)) = 0
    simp only [mul_zero]
  simp only [q, R, hv, mul_zero, Complex.ofReal_zero, zero_smul]

end GraphJoinFailureSequence
end NLW
