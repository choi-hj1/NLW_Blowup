module

public import NLW.Acoustic.LogFacePlateauRows
public import NLW.Acoustic.LogFaceTopRemainder
public import NLW.Acoustic.LogBandNarrowTransition
public import NLW.Acoustic.LogBandQuotientJets

import all NLW.Scalar.NarrowActualWeyl

/-! # Limits of the logarithmic band rows

The midpoint identities identify the extracted rows with Weyl pairings on
the time slabs. The radian normalization contributes the same fixed factor
to both rows.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²
local notation "Symbol" => Space → Space → Matrix (Fin 2) (Fin 2) ℂ
local notation "μ[" l "," r "]" => volume.restrict (Ioc l r)
local notation "rad" => ((2 * Real.pi) ^ (3 : ℕ))

private theorem row_eq_scaled_setIntegral
    {u : Fin 2 → FT → ℂ} {Z : ℝ → PairL²} {T : ℝ → Op} {s : Set ℝ} {row : ℝ}
    (hZ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume]
        (𝓕 (Z t j) : Lp ℂ 2 volume))
    (hzero : ∀ t ∉ s, T t = 0)
    (hrow : ∃ W : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume]
        (𝓕 (W t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪W t, T t (W t)⟫_ℂ) ∧
      row = (rad • ∫ t, ⟪W t, T t (W t)⟫_ℂ).re) :
    Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) (volume.restrict s) ∧
      row = rad * (∫ t in s, ⟪Z t, T t (Z t)⟫_ℂ).re := by
  obtain ⟨W, hW, hi, he⟩ := hrow
  have hWZ : W =ᵐ[(volume : Measure ℝ)] Z := by
    filter_upwards [hW, hZ] with t hw hz
    apply PiLp.ext
    intro j
    have hj : (𝓕 (W t j) : Lp ℂ 2 volume) = 𝓕 (Z t j) :=
      Lp.ext ((hw j).symm.trans (hz j))
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun f : Lp ℂ 2 (volume : Measure Space) ↦ 𝓕⁻ f) hj
  have hp : (fun t ↦ ⟪W t, T t (W t)⟫_ℂ) =ᵐ[(volume : Measure ℝ)]
      fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ := by
    filter_upwards [hWZ] with t ht
    change ⟪W t, T t (W t)⟫_ℂ = ⟪Z t, T t (Z t)⟫_ℂ
    rw [ht]
  have hs : (∫ t in s, ⟪Z t, T t (Z t)⟫_ℂ) = ∫ t, ⟪Z t, T t (Z t)⟫_ℂ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [hzero t ht]
  exact ⟨(hi.congr hp).restrict, by
    rw [he, Complex.smul_re, smul_eq_mul, integral_congr_ae hp, hs]⟩

/-- In the proof of Lemma 8.14, the lower bound of Lemma B.8(i) for the quantized positive deficit
is uniform over time slices. -/
theorem exists_logBand_garding_constant
    {K : Set Space} (hK : IsCompact K) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C ≥ (0 : ℝ), ∀ {y₀ : Space} {H : ℝ} {d : Symbol} {D : Op},
      0 < H →
      NarrowWindowSymbolJets K y₀ (Λ * H ^ (-(1 / 100 : ℝ))) d →
      RepresentsNarrowWindowWeyl y₀ H d D →
      (∀ y z, (d y z).PosSemidef) →
      ∀ u, -(C * H ^ (1 - 1 / 100 : ℝ) * ‖u‖ ^ 2) ≤ (⟪u, D u⟫_ℂ).re := by
  obtain ⟨C, hC, hweyl⟩ := NarrowWindowSymbolJets.exists_weyl hK hΛ
  refine ⟨C, hC, ?_⟩
  intro y₀ H d D hH hj hr hp u
  obtain ⟨D', hr', _, hlow⟩ := hweyl hH hj
  rw [hr.unique hr']
  simpa only [neg_mul] using hlow hp u

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The two extracted radian components used in the band-row pairings. -/
@[expose] def logFaceRowState (m : ℕ) : Fin 2 → FT → ℂ :=
  let l := S.σ m
  let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
  ![U.1, U.2]

private theorem bandScale_pos_le_on_slab (hδ : 0 ≤ δ) {l r : ℝ} (hl : 0 ≤ l)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioc l r) :
    0 < S.bandScale m t ∧ S.bandScale m t ≤ S.k (S.σ m) := by
  have hp := S.k_pos (S.σ m)
  exact ⟨mul_pos hp (Real.exp_pos _),
    (carrierScale_mem_Icc hp.le hδ (hl.trans ht.1.le)).2⟩

/-- In the proof of (8.14) (Section 8.9), the derivative of the top cutoff, the factor `χ₀` in
(8.33) which depends only on time, has the uniform inverse-logarithmic budget. -/
theorem exists_bandTopRow_bound_of_symbol_jets
    {K : Set Space} (hK : IsCompact K) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hn₁ : ∀ j, 0 < n j)
    (hw : ∀ j, 0 < w j) (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    {α : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {Q : WeylTestAmbient → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    {y₀ : Space} (hy₀ : ∀ φ z v, Q (φ, y₀, z, v) = 0)
    {χ : ℕ → ℝ → ℝ} {l r : ℕ → ℝ}
    (hχ : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
    (hχs : ∀ m, tsupport (χ m) ⊆ Ioc (l m) (r m)) (hl : ∀ m, 0 ≤ l m)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ m p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {Z : ℕ → ℝ → PairL²} {T : ℕ → ℕ → ℝ → Op} {M E : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hu : ∀ m j, Measurable (S.logFaceRowState m j) ∧ MemLp (S.logFaceRowState m j) 2 MFT)
    (hZu : ∀ m, ∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ S.logFaceRowState m j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume]
        (𝓕 (Z m t j) : Lp ℂ 2 volume))
    (hZ : ∀ m, MemLp (Z m) 2 μ[l m,r m])
    (hTm : ∀ J m, AEStronglyMeasurable (fun t ↦ T J m t (Z m t)) μ[l m,r m])
    (hZE : ∀ m, (∫ t in Ioc (l m) (r m), ‖Z m t‖ ^ 2) ≤ E) :
    let P m t y z := χ m t * graphJoinCarrierProbe Q (S.bandPhase m t) (y, z)
    let q J m t := graphJoinLogBandTop (S.bandPrefix hn hα J m t)
      graphJoinBandStep graphJoinBandTopCutoff n w α (S.bandScale m t) δ
      (fun y z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) y (WithLp.ofLp z))
      (P m t)
    (∀ m t y z, |P m t y z| ≤ M) →
    (∀ J, ∀ᶠ m in atTop, ∀ t ∈ Ioc (l m) (r m),
      NarrowWindowSymbolJets K y₀ (Λ * S.bandScale m t ^ (-(1 / 100 : ℝ))) (q J m t)) →
    (∀ J m t, RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q J m t) (T J m t)) →
    Tendsto (S.bandLog α) atTop atTop ∧
      ∃ D ≥ (0 : ℝ), ∀ J, ∀ᶠ m in atTop,
        |S.bandTopRow hn hα J w Q m (χ m)| ≤ D / S.bandLog α m := by
  intro P q hP hj hrep
  have hh : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) :=
    S.tendsto_k.comp S.strictMono.tendsto_atTop
  obtain ⟨D, hD, hDj⟩ := exists_graph_join_log_band_top_jet_bound 1
  have hderiv (u : ℝ) : |deriv graphJoinBandTopCutoff u| ≤ D := by
    simpa only [iteratedDeriv_one, Real.norm_eq_abs] using (hDj 1 le_rfl u).1
  obtain ⟨_, hstep, hleft, hright, _⟩ := graph_join_band_step_spec
  obtain ⟨_, _, _, _, _, hcut, _, _⟩ := graph_join_log_band_cutoff_spec
  have hb₀ : 0 ≤ narrowWindowB / 5 := by norm_num [narrowWindowB]
  obtain ⟨hN, C, hC, hc⟩ :=
    exists_graph_join_logBand_top_pairing_bound hK hΛ hn (fun j ↦ (hn₁ j).le) hw ho
      hα hδ hb₀ hD.le hM hE hcut hderiv (fun u ↦ (hstep u).1)
      (fun u ↦ (hstep u).2) hleft hright hh (fun m ↦ S.k_pos (S.σ m)) hl
      (metric := S.bandMetric) (Q := P) hP hZ hTm hZE
      (fun J ↦ (hj J).mono fun m hm t ht ↦ ⟨hm t ht, hrep J m t⟩)
  refine ⟨hN, rad * C, mul_nonneg (by positivity) hC, fun J ↦ ?_⟩
  filter_upwards [hc J, hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
    with m hm hsmall
  have hH (t : ℝ) (ht : t ∈ tsupport (χ m)) : S.bandScale m t < 1 :=
    (S.bandScale_pos_le_on_slab hδ (hl m) m (hχs m ht)).2.trans_lt hsmall
  have hr (t : ℝ) : RepresentsNarrowWindowWeyl y₀ (S.bandScale m t)
      (fun y z ↦ (χ m t : ℂ) • graphJoinLogBandTop (S.bandPrefix hn hα J m t)
        graphJoinBandStep graphJoinBandTopCutoff n w α (S.bandScale m t) δ
        (fun x z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x (WithLp.ofLp z))
        (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z)) y z) (T J m t) := by
    convert hrep J m t using 1
    funext y z
    simp only [q, P, graphJoinLogBandTop, smul_smul, ← Complex.ofReal_mul,
      Finset.mul_sum, mul_left_comm (χ m t)]
  have hz (t : ℝ) (ht : t ∉ Ioc (l m) (r m)) : T J m t = 0 := by
    have htχ : χ m t = 0 := image_eq_zero_of_notMem_tsupport fun ht' ↦ ht (hχs m ht')
    have hp : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hr' : RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (0 : Symbol) (T J m t) := by
      change RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (fun _ _ ↦ 0) (T J m t)
      simpa only [htχ, Complex.ofReal_zero, zero_smul] using hr t
    exact hr'.unique (RepresentsNarrowWindowWeyl.zero hK y₀ hp)
  have hrow := S.bandTopRow_eq_integral_narrowWindow m hn hα J w Q
    (hχ m) (hχc m) hH hQ hQc (fun j _ ↦ (hn₁ j).ne') (hb m) (he m) hy₀
    (hu m) (.of_forall hr)
  rw [(row_eq_scaled_setIntegral (hZu m) hz hrow).2, abs_mul,
    abs_of_nonneg (show 0 ≤ rad by positivity)]
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ rad by positivity)).trans_eq
    (mul_div_assoc _ _ _).symm

/-- In the proof of (8.14) (Section 8.9), the material edge, the sum of the transition terms (8.32),
vanishes for a fixed band index. The quadratic energy uses the same Fourier state and simultaneous
narrow cutoff as the edge. -/
theorem tendsto_bandTransitionRow_of_quotient_jets
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hyK : y₀ ∉ K)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {α : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {J₀ J : ℕ} (hJ : J₀ ≤ J) {C cwidth : ℝ} (hC : 0 ≤ C) (hcwidth : 0 < cwidth)
    (hw : ∀ j, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hwidth : ∀ j, cwidth * Real.exp (-(2 * α * n j)) ≤ w j)
    (hhigh : ∀ j ≥ J₀, 1 ≤ n j - 3 * w j)
    (hratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {Q : WeylTestAmbient → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hy₀ : ∀ φ z v, Q (φ, y₀, z, v) = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₀ : ∀ u, 3 ≤ |u| → ψ u = 0) (hψ₁ : ∀ u, |u| ≤ 2 → ψ u = 1)
    {η : ℕ → ℝ → ℝ} {l r Hmin : ℕ → ℝ} {L : ℕ → ℕ}
    (hη : ∀ m, ContDiff ℝ ∞ (η m)) (hηc : ∀ m, HasCompactSupport (η m))
    (hηs : ∀ m, tsupport (η m) ⊆ Ioc (l m) (r m))
    (hl : ∀ m, 0 ≤ l m) (hlr : ∀ m, l m ≤ r m)
    (hmin : ∀ m, 0 < Hmin m)
    (hminH : ∀ m t, t ∈ Ioc (l m) (r m) → Hmin m ≤ S.bandScale m t / 2)
    (hL : ∀ m, scaledNarrowWindowActive n hn hα J₀ (Hmin m) ⊆ Finset.range (L m))
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m)))
    (he : ∀ m p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {B κ U V : ℝ} (hB₀ : 0 < B) (hκ : 0 < κ) (hU : 0 < U) (hV : 0 < V)
    (hbd : ∀ (p : ℕ × ℝ) i j, ContDiff ℝ 30 (fun y ↦ S.bandMetric p.1 p.2 y i j))
    (hbj : ∀ (p : ℕ × ℝ) i j k, k ≤ 30 → ∀ y,
      ‖iteratedFDeriv ℝ k (fun z ↦ S.bandMetric p.1 p.2 z i j) y‖ ≤ B)
    (hell : ∀ (p : ℕ × ℝ) y (z : Fin 3 → ℝ),
      κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric p.1 p.2 y i j * z i * z j)
    (hext : ∀ (p : ℕ × ℝ) y, y ∉ K → S.bandMetric p.1 p.2 y = S.bandMetric p.1 p.2 y₀)
    {Z : ℕ → ℝ → PairL²} {G Cut Cut₂ T : ℕ → ℝ → Op} {c A M Cg : ℝ}
    (hc : 0 < c) (hCg : 0 ≤ Cg)
    (hu : ∀ m j, Measurable (S.logFaceRowState m j) ∧ MemLp (S.logFaceRowState m j) 2 MFT)
    (hZu : ∀ m, ∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ S.logFaceRowState m j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume]
        (𝓕 (Z m t j) : Lp ℂ 2 volume))
    (hZ : ∀ m, MemLp (Z m) 2 μ[l m,r m])
    (hM : ∀ m, lpNorm (Z m) 2 μ[l m,r m] ≤ M)
    (hG : ∀ m, MemLp (fun t ↦ G m t (Z m t)) 2 μ[l m,r m])
    (hCm : ∀ m, AEStronglyMeasurable (fun t ↦ Cut m t (Z m t)) μ[l m,r m])
    (hTm : ∀ m, AEStronglyMeasurable (fun t ↦ T m t (Z m t)) μ[l m,r m])
    (henergy : ∀ m, ‖∫ t in l m..r m, ⟪Z m t, G m t (Z m t)⟫_ℂ‖ ≤
      A * S.k (S.σ m) ^ (1 / 2 : ℝ))
    (hgard : ∀ m t, t ∈ Ioc (l m) (r m) →
      -(Cg * S.bandScale m t ^ (1 - 1 / 100 : ℝ) * ‖Z m t‖ ^ 2) ≤
        (⟪Z m t, (G m t - c • Cut₂ m t) (Z m t)⟫_ℂ).re)
    {R : (ℕ × ℝ) → ℝ → Raw → ℝ}
    (hRd : ∀ p H, 0 < H → H < 1 → ContDiff ℝ 30 (R p H))
    (hRj : ∀ p H, 0 < H → H < 1 → ∀ x : Raw,
      1 ≤ narrowGapFrequency (S.bandMetric p.1 p.2) H x.1 x.2 →
      ∀ i ≤ 30, ‖iteratedFDeriv ℝ i (R p H) x‖ ≤ V) :
    let H := S.bandScale
    let s m := scaledNarrowWindowActive n hn hα J (Hmin m)
    let P (p : ℕ × ℝ) (y z : Space) :=
      η p.1 p.2 * graphJoinCarrierProbe Q (S.bandPhase p.1 p.2) (y, z)
    let v m t (y z : Space) := S.bandMaterialRate m t y ((H m t)⁻¹ • z)
    let k m t (y z : Space) := narrowGapFrequency (S.bandMetric m t) (H m t) y (WithLp.ofLp z)
    let W m t := narrowGapQ hn hα J₀ w ψ graphJoinNarrowTopCutoff (H m t)
    (∀ p j, ContDiff ℝ 30 (fun x : Raw ↦ P p x.1 ((n j)⁻¹ • WithLp.toLp 2 x.2))) →
    (∀ p j i, i ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ i
      (fun y : Raw ↦ P p y.1 ((n j)⁻¹ • WithLp.toLp 2 y.2)) x‖ ≤ U) →
    (∀ p y, y ∉ K → ∀ z, P p y z = 0) →
    (∀ m t y z, |P (m, t) y z| ≤ U) →
    (∀ m t y z, |v m t y z| ≤ V) →
    (∀ m t, t ∈ Ioc (l m) (r m) → ∀ y z,
      R (m, t) (H m t) (y, WithLp.ofLp z) = v m t y z) →
    (∀ m t, t ∈ Ioc (l m) (r m) → RepresentsNarrowWindowWeyl y₀ (H m t)
      (narrowWindowMetricScalar (S.bandMetric m t) (H m t) (W m t)) (Cut m t)) →
    (∀ m t, t ∈ Ioc (l m) (r m) → RepresentsNarrowWindowWeyl y₀ (H m t)
      (narrowWindowMetricScalar (S.bandMetric m t) (H m t) (fun x ↦ W m t x ^ 2)) (Cut₂ m t)) →
    (∀ m t, RepresentsNarrowWindowWeyl y₀ (H m t)
      (fun y z ↦ (logBandNarrowEdge (s m) graphJoinBandStep n w α (H m t) (k m t y z)
        (v m t y z) (P (m, t)) y z : ℂ) • hillCurrentMatrix) (T m t)) →
    Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (η m)) atTop (𝓝 0) := by
  intro H s P v k W hPd hPj hP₀ hPU hvV hRv hCut hCut₂ hT
  obtain ⟨Λ₁, hΛ₁, hq⟩ := exists_logBand_narrow_cutoff_symbol_jets hB₀ hκ hbd hbj
    hell hext hn hα hcwidth J₀ hwidth (fun j _ ↦ (hw j).2.2.1) hhigh hdisj hψ hψ₀
  obtain ⟨Λ₂, hΛ₂, hρ⟩ := exists_logBand_narrow_edge_symbol_jets hB₀ hκ hU hV
    hbd hbj hell hn hα hcwidth J₀ hwidth (fun j _ ↦ (hw j).2.2.1) hhigh hratio hdisj
    (fun p : ℕ × ℝ ↦ s p.1) (fun p : ℕ × ℝ ↦ L p.1)
    (fun _ _ hj ↦ hJ.trans (mem_scaledNarrowWindowActive.mp hj).1)
    P R hPd hPj hP₀ hRd hRj
  let Λ := max Λ₁ Λ₂
  have hΛ : 0 ≤ Λ := hΛ₁.le.trans (le_max_left _ _)
  have widen {D H' : ℝ} {q' : Symbol} (hH : 0 < H') (hD : D ≤ Λ)
      (hj : NarrowWindowSymbolJets K y₀ (D * H' ^ (-(1 / 100 : ℝ))) q') :
      NarrowWindowSymbolJets K y₀ (Λ * H' ^ (-(1 / 100 : ℝ))) q' :=
    ⟨hj.contDiff, fun i hi x j k ↦ (hj.norm_iteratedFDeriv_le i hi x j k).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hH.le _)), hj.eq_exterior⟩
  obtain ⟨_, _, hleft, hright, D, hD, hDj⟩ := graph_join_band_step_spec
  have hderiv (u : ℝ) : |deriv graphJoinBandStep u| ≤ D := by
    simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hDj 1 (by decide) u
  have hh : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) :=
    S.tendsto_k.comp S.strictMono.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)))
  let ix (i : ℕ) := i + N
  have hsmall (i : ℕ) : S.k (S.σ (ix i)) < 1 := hN _ (Nat.le_add_left ..)
  have hh' : Tendsto (fun i ↦ S.k (S.σ (ix i))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).mpr hh
  have hscl (m : ℕ) (t : ℝ) (ht : t ∈ Ioc (l m) (r m)) :
      0 < H m t ∧ H m t ≤ S.k (S.σ m) :=
    S.bandScale_pos_le_on_slab hδ (hl m) m ht
  have hquotient (m : ℕ) (t : ℝ) (ht : t ∈ Ioc (l m) (r m)) (ht₁ : H m t < 1) :
      NarrowWindowSymbolJets K y₀ (Λ * H m t ^ (-(1 / 100 : ℝ)))
        (fun y z ↦ (logBandNarrowQuotient (s m) (L m) graphJoinBandStep n w α (H m t)
          (k m t y z) (v m t y z) (P (m, t)) y z : ℂ) • hillCurrentMatrix) := by
    apply widen (hscl m t ht).1 (le_max_right Λ₁ Λ₂)
    simpa only [k, LogBandQuotientJets.edgeSum, Bool.true_eq, ite_true,
      logBandNarrowQuotient, hRv m t ht] using
      hρ true (m, t) (H m t) y₀ (hscl m t ht).1 ht₁ hyK
  have hlim := tendsto_integral_logBandNarrowEdge hK (y₀ := y₀) hn hα hJ hC hU.le hD hV.le hΛ
    hψ₀ hψ₁ hleft hright hderiv hratio hw hdisj
    (a := l ∘ ix) (b := r ∘ ix) (h := fun i ↦ S.k (S.σ (ix i)))
    (H := H ∘ ix) (Hmin := Hmin ∘ ix) (L := L ∘ ix)
    (fun i ↦ hlr (ix i)) (fun i ↦ (S.k_pos (S.σ (ix i))).le)
    hsmall hh' (fun i ↦ hmin (ix i))
    (fun i t ht ↦ ⟨(hminH (ix i) t ht).trans (half_le_self (hscl (ix i) t ht).1.le),
      (hscl (ix i) t ht).2⟩)
    (fun i ↦ hL (ix i)) (g := S.bandMetric ∘ ix) (fun i t _ ↦ hext (ix i, t))
    (r := v ∘ ix) (P := fun i t ↦ P (ix i, t)) (fun i ↦ hvV (ix i)) (fun i ↦ hPU (ix i))
    (Z := Z ∘ ix) (G := G ∘ ix) (Q := Cut ∘ ix) (Q₂ := Cut₂ ∘ ix) (T := T ∘ ix)
    hc hCg (fun i ↦ hZ (ix i)) (fun i ↦ hM (ix i)) (fun i ↦ hG (ix i))
    (fun i ↦ hCm (ix i)) (fun i ↦ hTm (ix i)) (fun i ↦ henergy (ix i)) (fun i ↦ hgard (ix i))
    (fun i t ht ↦ widen (hscl (ix i) t ht).1 (le_max_left _ _)
      (hq (ix i, t) (H (ix i) t) (hscl (ix i) t ht).1
        ((hscl (ix i) t ht).2.trans (hsmall i).le)))
    (fun i t ht ↦ hquotient (ix i) t ht ((hscl (ix i) t ht).2.trans_lt (hsmall i)))
    (fun i ↦ hCut (ix i)) (fun i ↦ hCut₂ (ix i)) (fun i t _ ↦ hT (ix i) t)
  have hrow (m : ℕ) (hm : S.k (S.σ m) < 1) :
      S.bandTransitionRow hn hα J w Q m (η m) =
        rad * ∫ t in l m..r m, (⟪Z m t, T m t (Z m t)⟫_ℂ).re := by
    have hr (t : ℝ) : RepresentsNarrowWindowWeyl y₀ (H m t)
        (fun y z ↦
          let d j := deriv graphJoinBandStep ((k m t y z - n j) / w j) * (k m t y z * v m t y z / w j)
          ((η m t * ∑ j ∈ s m, graphJoinBandTopCutoff (n j / (Real.log (1 / H m t) / α)) *
            ((d j - d (j + 1)) *
              graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • z)) : ℝ) : ℂ) •
            hillCurrentMatrix) (T m t) := by
      convert hT m t using 1
      funext y z
      simp only [P, logBandNarrowEdge, Finset.mul_sum, mul_left_comm (η m t)]
    have hz (t : ℝ) (ht : t ∉ Ioc (l m) (r m)) : T m t = 0 := by
      have htη : η m t = 0 := image_eq_zero_of_notMem_tsupport fun ht' ↦ ht (hηs m ht')
      have hp : 0 < H m t := mul_pos (S.k_pos _) (Real.exp_pos _)
      have hr' : RepresentsNarrowWindowWeyl y₀ (H m t) (0 : Symbol) (T m t) := by
        change RepresentsNarrowWindowWeyl y₀ (H m t) (fun _ _ ↦ 0) (T m t)
        simpa only [htη, zero_mul, Complex.ofReal_zero, zero_smul] using hr t
      exact hr'.unique (RepresentsNarrowWindowWeyl.zero hK y₀ hp)
    have hrow' := S.bandTransitionRow_eq_integral_narrowWindow m hn hα J w Q
      (hη m) (hηc m) (fun t ht ↦ (hscl m t (hηs m ht)).2.trans_lt hm)
      hQ hQc (fun j _ ↦ (hw j).1.ne') (hb m) (hB m) (he m)
      (hmin m) (fun t ht ↦ hminH m t (hηs m ht)) hy₀ (hu m) (.of_forall hr)
    obtain ⟨hi, hEq⟩ := row_eq_scaled_setIntegral (hZu m) hz hrow'
    rw [hEq, intervalIntegral.integral_of_le (hlr m)]
    simpa only [RCLike.re_eq_complex_re] using congrArg (rad * ·) (integral_re hi).symm
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [mul_zero] using (hlim.const_mul rad).congr
    (fun i ↦ (hrow (ix i) (hsmall i)).symm)

end GraphJoinFailureSequence
end NLW
