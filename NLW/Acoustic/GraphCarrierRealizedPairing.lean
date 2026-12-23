module

public import NLW.Acoustic.GraphCarrierDilationApproximation
public import NLW.Acoustic.GraphCarrierPlateauExtension
public import NLW.Acoustic.GraphCarrierRealizedSobolev
import all NLW.Acoustic.GraphCarrierSobolevPassage
import all NLW.Acoustic.TimeLineTransference
import all NLW.Acoustic.GraphCarrierDensityBridge
import all NLW.Acoustic.GraphCarrierPairingAssembly
import all NLW.Acoustic.GraphCarrierInverseBridge
import all NLW.Acoustic.GraphTrialClockPullback
import all NLW.Acoustic.GraphRebasedTestCoercivity
import all NLW.Scalar.LevelPhysicalTests

/-! # Realizing the carrier pairing from the time-line inverse

Weak solutions on the cylinder are extended before forming Fourier Sobolev
jets. Localization is performed on the equation, not on the solution.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform LineDeriv Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "Q" => TubeJetIndex (Fin 4)
local notation "RJ" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "CJ" j => ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₀) ℂ
local notation "d" => spacetimeBasisDirection
local notation "e" => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space)
local notation "liftST" => (ContinuousLinearEquiv.symm e)
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

open private shiftedTrialJetParts shiftedTrialJetZero shiftedTrialJetOne shiftedTrialJetTwo
  carrierJetEval from NLW.Acoustic.GraphCarrierSobolevPassage

private def orderedEval (T : (j : Fin 3) → CJ j.val) : Q → ℂ
  | none => T 0 Fin.elim0
  | some (.inl i) => T 1 (fun _ ↦ liftST (d i))
  | some (.inr (i, j)) => T 2 ![liftST (d i), liftST (d j)]

private theorem shiftedTrialJetParts_sum (γ : ℝ) (P : ℂ →L[ℝ] ℝ)
    (T : (j : Fin 3) → CJ j.val) :
    (∑ j, shiftedTrialJetParts γ P j (T j)) =
      ∑ q, P (orderedEval T q) • shiftedAcousticTubeJetBasis γ q := by
  classical
  rw [Fin.sum_univ_three, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change shiftedTrialJetZero γ P (T 0) + shiftedTrialJetOne γ P (T 1) +
    shiftedTrialJetTwo P (T 2) = _
  have hz : (fun k : Fin 0 ↦ WithLp.toLp 2 (Fin.elim0 k : ST)) = (Fin.elim0 : Fin 0 → E₀) :=
    funext fun i ↦ i.elim0
  have hvec (i j : Fin 4) : (fun k ↦ WithLp.toLp 2 (![d i, d j] k)) =
      ![WithLp.toLp 2 (d i), WithLp.toLp 2 (d j)] := by
    funext k
    fin_cases k <;> rfl
  apply Prod.ext
  · simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, carrierJetEval,
      shiftedAcousticTubeJetBasis, orderedEval, Prod.fst_sum, hz]
  · apply Prod.ext
    · funext i
      simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, carrierJetEval,
        shiftedAcousticTubeJetBasis, orderedEval, Prod.snd_sum, Prod.fst_sum,
        Finset.sum_apply, Pi.single_apply, mul_ite, hz]
    · funext i j
      simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, carrierJetEval,
        shiftedAcousticTubeJetBasis, orderedEval, Prod.snd_sum, Finset.sum_apply,
        Pi.single_apply, mul_sub, mul_ite, Finset.sum_sub_distrib, hz, hvec]
      ring

private theorem graphCarrierShiftedJetCoefficient_sum (p : ℕ) (δ γ : ℝ) (ψ : ST → ℝ)
    (x : E₀) (T : (j : Fin 3) → CJ j.val) :
    (∑ j, graphCarrierShiftedJetCoefficient p δ γ ψ j x (T j)) =
      (Real.sqrt (physicalGraphSigma p ψ (e x)) : ℂ) *
        ∑ q, (graphTrialTimeLineCoefficient (2 / ((p : ℝ) - 1)) δ γ ψ q (e x) : ℂ) *
          orderedEval T q := by
  let B := graphCarrierWeightedFrozenJet p δ ψ (e x)
  let I := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  change (∑ j, (Complex.ofRealCLM (B (shiftedTrialJetParts γ Complex.reCLM j (T j))) +
    I (B (shiftedTrialJetParts γ Complex.imCLM j (T j))))) = _
  simp only [Finset.sum_add_distrib, ← map_sum]
  rw [shiftedTrialJetParts_sum, shiftedTrialJetParts_sum]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Complex.ext <;>
    simp [I, B, graphCarrierWeightedFrozenJet, graphTrialTimeLineCoefficient,
      Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

private theorem carrierWeightedFourier_add_I_ae (k : ℕ) (u v : L²) :
    carrierWeightedFourier k (u + Complex.I • v) =ᵐ[volume]
      carrierWeightedFourier k u + Complex.I • carrierWeightedFourier k v := by
  have he : 𝓕 (u + Complex.I • v) = 𝓕 u + Complex.I • 𝓕 v := by rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
  unfold carrierWeightedFourier
  rw [he]
  filter_upwards [Lp.coeFn_add (𝓕 u) (Complex.I • 𝓕 v), Lp.coeFn_smul Complex.I (𝓕 v)] with x ha hs
  simp only [ha, hs, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem norm_toLp_carrierWeightedFourier_add_I {k : ℕ} {u v : L²}
    (hu : MemLp (carrierWeightedFourier k u) 2 volume)
    (hv : MemLp (carrierWeightedFourier k v) 2 volume) :
    ∃ h : MemLp (carrierWeightedFourier k (u + Complex.I • v)) 2 volume,
      ‖h.toLp _‖ ≤ ‖hu.toLp _‖ + ‖hv.toLp _‖ := by
  have hae := carrierWeightedFourier_add_I_ae k u v
  let h := (hu.add (hv.const_smul Complex.I)).ae_eq hae.symm
  refine ⟨h, ?_⟩
  have he : h.toLp _ = hu.toLp _ + Complex.I • hv.toLp _ := by
    apply Lp.ext
    filter_upwards [h.coeFn_toLp, hu.coeFn_toLp, hv.coeFn_toLp, hae,
      Lp.coeFn_add (hu.toLp _) (Complex.I • hv.toLp _), Lp.coeFn_smul Complex.I (hv.toLp _)]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply, Pi.smul_apply]
  rw [he]
  simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le (hu.toLp _) (Complex.I • hv.toLp _)

private theorem orderedEval_carrierSobolevJet_ae {k : ℕ} (hk : 2 ≤ k)
    (u : L²) (hu : MemLp (carrierWeightedFourier k u) 2 volume) (q : Q) :
    (fun x ↦ orderedEval (fun j ↦ carrierSobolevJet
      ((Nat.le_of_lt_succ j.isLt).trans hk) u hu x) q) =ᵐ[volume]
        carrierOrderedSobolevEntry hk u hu q := by
  unfold carrierOrderedSobolevEntry
  let w := acousticTubeWord q
  let hw : w.length ≤ k := by rcases q with (_ | i | ⟨i,j⟩) <;> simp [w, acousticTubeWord] <;> omega
  let L := ContinuousMultilinearMap.apply ℝ _ ℂ (fun n : Fin w.length ↦ liftST (d (w.get n)))
  change _ =ᵐ[volume] L.compLp (carrierSobolevJet hw u hu)
  refine EventuallyEq.trans ?_ (EventuallyEq.symm (L.coeFn_compLp (carrierSobolevJet hw u hu)))
  apply Eventually.of_forall
  intro x
  rcases q with (_ | i | ⟨i, j⟩)
  · change (carrierSobolevJet (Nat.zero_le k) u hu x) Fin.elim0 =
      (carrierSobolevJet (Nat.zero_le k) u hu x) _
    congr 1
    exact funext fun n ↦ n.elim0
  · change (carrierSobolevJet (by omega : 1 ≤ k) u hu x) (fun _ ↦ liftST (d i)) =
      (carrierSobolevJet (by omega : 1 ≤ k) u hu x) (fun n : Fin 1 ↦ liftST (d ([i].get n)))
    congr 1
    funext n
    fin_cases n
    rfl
  · change (carrierSobolevJet hk u hu x) ![liftST (d i), liftST (d j)] =
      (carrierSobolevJet hk u hu x) (fun n : Fin 2 ↦ liftST (d ([i,j].get n)))
    congr 1
    funext n
    fin_cases n <;> rfl

private theorem exists_carrier_complex_solution (k : ℕ) (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R) :
    let B := Metric.ball (0 : Space) R
    let Ω := (univ : Set ℝ) ×ˢ B
    ∃ C ≥ (0 : ℝ), ∀ (W₁ W₂ : AcousticSegmentJet k univ B),
      (∀ a b i, AcousticMultiIndex.IsSuccessor a b i → AcousticSegmentIBP Ω i (W₁ a) (W₁ b)) →
      (∀ a b i, AcousticMultiIndex.IsSuccessor a b i → AcousticSegmentIBP Ω i (W₂ a) (W₂ b)) →
      ∃ (u : L²) (hu : MemLp (carrierWeightedFourier k u) 2 volume),
        ‖hu.toLp _‖ ≤ C * (‖W₁‖ + ‖W₂‖) ∧
        ∀ᵐ z ∂volume.restrict Ω, ∀ q : Q,
          carrierOrderedSobolevEntry hk u hu q (liftST z) =
            (W₁ (acousticTubeJetMultiIndex hk q) z : ℂ) +
              Complex.I * (W₂ (acousticTubeJetMultiIndex hk q) z : ℂ) := by
  intro B Ω
  obtain ⟨A, hA, hext⟩ := exists_ambient_acousticJet_of_ball k hR
  let J : ℝ := 2 ^ (k - 1) * (1 + 4 ^ k * ((2 * Real.pi)⁻¹ ^ k * 4))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J * A, mul_nonneg hJ hA, fun W₁ W₂ hW₁ hW₂ ↦ ?_⟩
  obtain ⟨U₁, hU₁, h₁, hb₁⟩ := hext W₁ hW₁
  obtain ⟨U₂, hU₂, h₂, hb₂⟩ := hext W₂ hW₂
  have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
  have hm₁ := ae_eq_acousticJet_of_ae_eq_zero_entry hΩ W₁ U₁ hW₁ hU₁ h₁
  have hm₂ := ae_eq_acousticJet_of_ae_eq_zero_entry hΩ W₂ U₂ hW₂ hU₂ h₂
  obtain ⟨V₁, hV₁, hr₁, hv₁, hn₁⟩ := exists_complex_carrier_jet_of_ambient_acousticJet k U₁ hU₁
  obtain ⟨V₂, hV₂, hr₂, hv₂, hn₂⟩ := exists_complex_carrier_jet_of_ambient_acousticJet k U₂ hU₂
  let V (a : AcousticMultiIndex k) := V₁ a + Complex.I • V₂ a
  let o := AcousticMultiIndex.zero k
  obtain ⟨hu, hb⟩ := norm_toLp_carrierWeightedFourier_add_I hv₁ hv₂
  refine ⟨V o, hu, hb.trans ?_, ?_⟩
  · rw [mul_add, Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]
    rw [mul_assoc J A, mul_assoc J A]
    exact add_le_add (hn₁.trans (mul_le_mul_of_nonneg_left hb₁ hJ))
      (hn₂.trans (mul_le_mul_of_nonneg_left hb₂ hJ))
  · have hr (a b i) (h : AcousticMultiIndex.IsSuccessor a b i) :
        ∂_{liftST (d i)} (Lp.toTemperedDistribution (V a)) = Lp.toTemperedDistribution (V b) := by
      let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure E₀) 2
      change ∂_{liftST (d i)} (D (V a)) = D (V b)
      simp only [V, map_add, map_smul]
      rw [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul]
      exact congrArg₂ (fun s t ↦ s + Complex.I • t) (hr₁ a b i h) (hr₂ a b i h)
    have ha (a : AcousticMultiIndex k) : ∀ᵐ x ∂volume,
        V a x = (U₁ a (e x) : ℂ) + Complex.I * (U₂ a (e x) : ℂ) := by
      filter_upwards [Lp.coeFn_add (V₁ a) (Complex.I • V₂ a), Lp.coeFn_smul Complex.I (V₂ a),
        hV₁ a, hV₂ a] with x h₁ h₂ h₃ h₄
      simp only [V, h₁, h₂, h₃, h₄, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply ae_all_iff.mpr
    intro q
    rw [show carrierOrderedSobolevEntry hk (V o) hu q = V (acousticTubeJetMultiIndex hk q) from
      carrierSobolevJet_eval_eq_acousticTubeEntry hk V hr hu q]
    let a := acousticTubeJetMultiIndex hk q
    have hp := ((WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae (ha a)).filter_mono
      (ae_mono (Measure.restrict_le_self (s := Ω)))
    filter_upwards [hp, hm₁ a, hm₂ a] with z hz hz₁ hz₂
    change V a (liftST z) = (U₁ a (e (liftST z)) : ℂ) + Complex.I * (U₂ a (e (liftST z)) : ℂ) at hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply, hz₁, hz₂] using hz

private theorem graphCarrierWeightedFrozenJet_congr {p : ℕ} {δ : ℝ} {ψ Ψ : ST → ℝ}
    {z : ST} (he : ψ =ᶠ[𝓝 z] Ψ) :
    graphCarrierWeightedFrozenJet p δ ψ z = graphCarrierWeightedFrozenJet p δ Ψ z := by
  have hs : phaseGraphSlope 1 ψ z = phaseGraphSlope 1 Ψ z := by
    rw [phaseGraphSlope, phaseGraphSlope, he.fderiv_eq]
  have hg : gradient (fun y ↦ ψ (z.1, y)) z.2 = gradient (fun y ↦ Ψ (z.1, y)) z.2 := by
    have hy : (fun y ↦ ψ (z.1, y)) =ᶠ[𝓝 z.2] (fun y ↦ Ψ (z.1, y)) :=
      (continuousAt_const.prodMk continuousAt_id).eventually he
    rw [gradient, gradient, hy.fderiv_eq]
  have hm : physicalGraphRadicand ψ z = physicalGraphRadicand Ψ z := by
    rw [physicalGraphRadicand, physicalGraphRadicand, hg]
  have hσ : physicalGraphSigma p ψ z = physicalGraphSigma p Ψ z := by
    rw [physicalGraphSigma, physicalGraphSigma, he.eq_of_nhds, hm, hs]
  unfold graphCarrierWeightedFrozenJet
  rw [hσ, trialDegreeJet_congr_of_eventuallyEq _ _ _ _ he]

/-- Theorem 3(ii) and Lemma 8.3: an admissible time-line graph supplies the localized,
density-weighted Fourier Sobolev equation for every Schwartz source. The bound is uniform in the
localization and the graph, for fixed geometric margins and a fixed bound on its derivatives. -/
theorem exists_graph_carrier_localized_sobolev_solution_of_timeLineRightInverse
    {p : ℕ} {R : ℝ} {profile : ℝ → ST → ℝ} (hR : 0 < R)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) R profile) :
    let Ω := (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) R
    ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (M : ℝ) {s m : ℝ}, 0 < s → 0 < m → ∃ D ≥ (0 : ℝ),
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ Ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) Ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (Ψ - profile δ) Ω z‖ ≤ ε) →
      (∀ j ≤ 41, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j Ψ Ω z‖ ≤ M) →
      (∀ z ∈ Ω, s ≤ phaseGraphSlope 1 Ψ z ∧ m ≤ physicalGraphRadicand Ψ z) →
      ∀ (ψ : ST → ℝ) {K : Set (ScalarCoordinates 3)} (hK : IsCompact K),
      (∀ x ∈ cart ⁻¹' K, e x ∈ Ω ∧ ψ =ᶠ[𝓝 (e x)] Ψ) →
      ∀ (hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ ψ ∘ (@WithLp.ofLp 2 ST)) (cart ⁻¹' K))
        (F : SchwartzMap E₀ ℂ) (hF : MemLp ((cart ⁻¹' K).indicator F) 2 volume),
      ∃ (u : L²) (hu : MemLp (carrierWeightedFourier 41 u) 2 volume),
        ‖hu.toLp _‖ ≤ D * ‖carrierSchwartzWeightedFourier F‖ ∧
        (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hK)
          (continuousOn_graphCarrierShiftedJetCoefficient p δ γ ψ hB j)
          (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide)) u hu)) =
            hF.toLp _ := by
  intro Ω
  obtain ⟨δmax, hδmax, γmax, hγmax, ε, hε, C, hC, hinv⟩ := hinv
  refine ⟨δmax, hδmax, γmax, hγmax, ε, hε, fun M s m hs hm ↦ ?_⟩
  obtain ⟨B₁, hB₁, hsrc₁⟩ := exists_graph_carrier_normalized_source_jet p R M hs hm Complex.reCLM
  obtain ⟨B₂, hB₂, hsrc₂⟩ := exists_graph_carrier_normalized_source_jet p R M hs hm Complex.imCLM
  obtain ⟨A, hA, hcomplex⟩ := exists_carrier_complex_solution 41 (by decide) hR
  refine ⟨A * C * (B₁ + B₂), by positivity, ?_⟩
  intro δ hδ γ hγ Ψ hΨ hnear hM hgeo ψ K hK hloc hB F hF
  have hΨ₄₁ := hΨ.of_le (show (41 : ℕ∞ω) ≤ 48 by norm_num)
  obtain ⟨F₁, hF₁, he₁, hb₁⟩ := hsrc₁ hΨ₄₁ hM hgeo F
  obtain ⟨F₂, hF₂, he₂, hb₂⟩ := hsrc₂ hΨ₄₁ hM hgeo F
  obtain ⟨W₁, hW₁, hEq₁, hn₁⟩ := hinv δ hδ γ hγ Ψ hΨ hnear F₁ hF₁
  obtain ⟨W₂, hW₂, hEq₂, hn₂⟩ := hinv δ hδ γ hγ Ψ hΨ hnear F₂ hF₂
  obtain ⟨u, hu, hb, hentry⟩ := hcomplex W₁ W₂ hW₁ hW₂
  refine ⟨u, hu, hb.trans ?_, ?_⟩
  · calc
      _ ≤ A * (C * (B₁ * ‖carrierSchwartzWeightedFourier F‖) +
          C * (B₂ * ‖carrierSchwartzWeightedFourier F‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (hn₁.trans (mul_le_mul_of_nonneg_left hb₁ hC))
          (hn₂.trans (mul_le_mul_of_nonneg_left hb₂ hC))) hA
      _ = _ := by ring
  · let T (x : E₀) (j : Fin 3) : CJ j.val := carrierSobolevJet
        ((Nat.le_of_lt_succ j.isLt).trans (show 2 ≤ 41 by decide)) u hu x
    let A' (j : Fin 3) := graphCarrierShiftedJetCoefficient p δ γ ψ j
    have heq : ∀ᵐ z ∂volume.restrict Ω,
        (Real.sqrt (physicalGraphSigma p Ψ z) : ℂ) *
          (∑ q, (graphTrialTimeLineCoefficient (2 / ((p : ℝ) - 1)) δ γ Ψ q z : ℂ) *
            carrierOrderedSobolevEntry (by decide : 2 ≤ 41) u hu q (liftST z)) = F (liftST z) := by
      have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
      filter_upwards [hentry, hEq₁, hEq₂, he₁, he₂, ae_restrict_mem hΩ.measurableSet]
        with z hz ha hb ha' hb' hzΩ
      have hg := hgeo z hzΩ
      have hσ : 0 < physicalGraphSigma p Ψ z := by
        unfold physicalGraphSigma trialDensitySigma
        have hS := hs.trans_le hg.1
        have hD := hm.trans_le hg.2
        exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
          (div_pos (Real.sqrt_pos.2 hD) hS) _)) hS
      simp only [hz, mul_add, Finset.sum_add_distrib]
      simp_rw [mul_left_comm _ Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        ← Finset.mul_sum, ← Complex.ofReal_sum, ha, hb, ha', hb']
      have he : (Real.sqrt (physicalGraphSigma p Ψ z) : ℂ) *
          ((Real.sqrt (physicalGraphSigma p Ψ z))⁻¹ : ℝ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne'
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      calc
        _ = ((F (liftST z)).re : ℂ) + Complex.I * ((F (liftST z)).im : ℂ) := by
          simp only [Complex.reCLM_apply, Complex.imCLM_apply]
          have hcancel (a : ℂ) : (Real.sqrt (physicalGraphSigma p Ψ z) : ℂ) *
              (((Real.sqrt (physicalGraphSigma p Ψ z))⁻¹ : ℝ) * a) = a := by
            rw [← mul_assoc, he, one_mul]
          rw [hcancel, mul_left_comm _ Complex.I, hcancel]
        _ = _ := by rw [mul_comm Complex.I, Complex.re_add_im]
    have hΩ : MeasurableSet Ω := (isOpen_univ.prod Metric.isOpen_ball).measurableSet
    have htransport := (WithLp.volume_preserving_ofLp ℝ Space).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ).mp heq)
    have hv := ae_all_iff.mpr (orderedEval_carrierSobolevJet_ae (by decide : 2 ≤ 41) u hu)
    have hl j := carrierLocalizedApply_ae volume (isCompact_carrier_fourier_support hK)
        (continuousOn_graphCarrierShiftedJetCoefficient p δ γ ψ hB j)
        (carrierSobolevJet ((Nat.le_of_lt_succ j.isLt).trans (show 2 ≤ 41 by decide)) u hu)
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun j : Fin 3 ↦
      carrierLocalizedApply volume (isCompact_carrier_fourier_support hK)
        (continuousOn_graphCarrierShiftedJetCoefficient p δ γ ψ hB j)
        (carrierSobolevJet ((Nat.le_of_lt_succ j.isLt).trans (show 2 ≤ 41 by decide)) u hu)),
      ae_all_iff.mpr hl, hF.coeFn_toLp, hv, htransport] with x hx hl hFx hv htx
    rw [hx, hFx]
    simp only [Finset.sum_apply, hl]
    by_cases hmem : x ∈ cart ⁻¹' K
    · rw [indicator_of_mem hmem]
      simp_rw [indicator_of_mem hmem]
      obtain ⟨hxΩ, hg⟩ := hloc x hmem
      have hc (j : Fin 3) : A' j x = graphCarrierShiftedJetCoefficient p δ γ Ψ j x := by
        unfold A' graphCarrierShiftedJetCoefficient
        dsimp only
        rw [graphCarrierWeightedFrozenJet_congr (p := p) (δ := δ) (z := WithLp.ofLp x) hg]
      simp_rw [show ∀ j, graphCarrierShiftedJetCoefficient p δ γ ψ j x = _ from hc]
      rw [graphCarrierShiftedJetCoefficient_sum]
      change (Real.sqrt (physicalGraphSigma p Ψ (e x)) : ℂ) *
        (∑ q, (graphTrialTimeLineCoefficient (2 / ((p : ℝ) - 1)) δ γ Ψ q (e x) : ℂ) *
          orderedEval (T x) q) = F x
      simp_rw [show ∀ q, orderedEval (T x) q = _ from hv]
      have hh := htx hxΩ
      have hlift : liftST (WithLp.ofLp x) = x := ContinuousLinearEquiv.symm_apply_apply e x
      change (Real.sqrt (physicalGraphSigma p Ψ x.ofLp) : ℂ) *
        (∑ q, (graphTrialTimeLineCoefficient (2 / ((p : ℝ) - 1)) δ γ Ψ q x.ofLp : ℂ) *
          carrierOrderedSobolevEntry (by decide : 2 ≤ 41) u hu q x) = F x
      simpa only [hlift] using hh
    · simp [indicator_of_notMem hmem]

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm

open scoped RealInnerProductSpace
open private carrierBridge_affine_bound from NLW.Acoustic.GraphCarrierInverseBridge
open private graph_firstJet_margins from NLW.Acoustic.GraphTrialClockPullback

private theorem exists_realized_carrier_extension
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ τ : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w) (hτ : 0 < τ)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ) :
    let Ω := (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) r
    let ref (z : ST) := base (z.1 • rate, z.2)
    ∃ N : ℝ, ∃ cap > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) cap, ∃ Ψ : ST → ℝ,
      ContDiff ℝ (48 : ℕ) Ψ ∧
      EqOn Ψ (fun z : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (trialBallCoefficientExtension eG 2060 R base)
        (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
        ((z.1 • rate, acousticScale h δ z.1), z)) (Ici (0 : ℝ) ×ˢ univ) ∧
      (∀ j ≤ 48, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (Ψ - ref) Ω z‖ ≤ τ) ∧
      (∀ j ≤ 41, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j Ψ Ω z‖ ≤ N) ∧
      (∀ z ∈ Ω, w / 2 ≤ phaseGraphSlope 1 Ψ z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand Ψ z) := by
  intro Ω ref
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, he, _, _, _, _, hreg, hbd, _⟩
  let B := trialBallCoefficientExtension eG 2060 R base
  let L := (graphTrialBallGraphChart eG).comp (graphTrialSlowArgument rate)
  let P' (z : ST) : ℝ := B (L z)
  have hb : ContDiff ℝ (1101 : ℕ) B := by
    simpa only [trialGraphCoefficient, ite_true] using hreg 0 (Finset.mem_insert_self ..)
  have hbB (j : ℕ) (hj : j ≤ 41) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j B x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hbd 0 (Finset.mem_insert_self ..) j (by omega)
  choose C hC using hbB
  let N := ∑ j : Fin 42, max 0 (C j (Nat.le_of_lt_succ j.isLt) * ‖L‖ ^ j.val)
  have hP' : ContDiff ℝ (48 : ℕ) P' := (hb.of_le (by norm_num)).comp L.contDiff
  have H (j : ℕ) (hj : j ≤ 41) (z : ST) : ‖iteratedFDeriv ℝ j P' z‖ ≤ N := by
    let k : Fin 42 := ⟨j, by omega⟩
    calc
      _ ≤ ‖iteratedFDeriv ℝ j B (L z)‖ * ‖L‖ ^ j := by
        simpa only [P', Function.comp_apply, zero_add] using carrierBridge_affine_bound (hb.of_le (by exact_mod_cast (show j ≤ 1101 by omega))) L 0 z
      _ ≤ C j hj * ‖L‖ ^ j := mul_le_mul_of_nonneg_right (hC j hj _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ _ := (le_max_right 0 _).trans (Finset.single_le_sum (f := fun j : Fin 42 ↦
          max 0 (C j (Nat.le_of_lt_succ j.isLt) * ‖L‖ ^ j.val))
          (fun j _ ↦ le_max_left 0 _) (Finset.mem_univ k))
  have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
  have heq : EqOn P' ref Ω := by
    intro z hz
    exact he ⟨mem_univ _, Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrR) hz.2)⟩
  let v := min τ (min (w / 2) (ε / (2 * (1 + r))))
  have hv : 0 < v := lt_min hτ (lt_min (half_pos hw) (div_pos hε (by positivity)))
  obtain ⟨cap, hcap, hExt⟩ := exists_graph_carrier_ball_early_time_extension rate eG hδ hrR
    hv base corr he hreg hbd
  refine ⟨v + N, cap, hcap, fun h hh ↦ ?_⟩
  obtain ⟨Ψ, hΨ, ha, hn⟩ := hExt h hh
  have hnear (j : ℕ) (hj : j ≤ 48) (z : ST) (hz : z ∈ Ω) :
      ‖iteratedFDeriv ℝ j (Ψ - P') z‖ ≤ v := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (f := Ψ - P') hΩ.uniqueDiffOn
      (((hΨ.sub hP').of_le (Nat.cast_le.mpr hj)).contDiffAt) hz,
      iteratedFDerivWithin_congr (show EqOn (Ψ - P') (Ψ - ref) Ω from fun x hx ↦
        congrArg (Ψ x - ·) (heq hx)) hz]
    exact hn j hj z hz
  refine ⟨Ψ, hΨ, ha, fun j hj z hz ↦ (hn j hj z hz).trans (min_le_left ..), ?_, ?_⟩
  · intro j hj z hz
    have hj' : (j : ℕ∞ω) ≤ (48 : ℕ) := Nat.cast_le.mpr (hj.trans (by decide))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn ((hΨ.of_le hj').contDiffAt) hz]
    have heADD := iteratedFDeriv_add_apply (f := Ψ - P') (g := P')
      ((hΨ.sub hP').of_le hj').contDiffAt (hP'.of_le hj').contDiffAt (x := z)
    rw [sub_add_cancel] at heADD
    rw [heADD]
    exact (norm_add_le _ _).trans (add_le_add (hnear j (hj.trans (by decide)) z hz) (H j hj z))
  · intro z hz
    let f (q : ST) := base (z.1 • rate + (q.1 - z.1) • rate, q.2)
    have hEf : P' =ᶠ[𝓝 z] f := by
      filter_upwards [hΩ.mem_nhds hz] with q hq
      rw [heq hq]
      simp only [ref, f, ← add_smul, add_sub_cancel]
    have hg' : gradient (fun y ↦ P' (z.1, y)) z.2 = gradient (fun y ↦ base (z.1 • rate, y)) z.2 := by
      have hy : (fun y ↦ P' (z.1, y)) =ᶠ[𝓝 z.2] (fun y ↦ f (z.1, y)) :=
        (continuousAt_const.prodMk continuousAt_id).eventually hEf
      rw [gradient, gradient, hy.fderiv_eq]
      simp [f]
    have ht' : phaseGraphSlope 1 P' z = phaseGraphSlope 1 f z := by
      rw [phaseGraphSlope, phaseGraphSlope, hEf.fderiv_eq]
    have hgeom := hbase (z.1 • rate) (a₀ + 1, z.2) ⟨by simp, hz.2⟩
    have hmatch : (fun q : ST ↦ base (z.1 • rate + (q.1 - (a₀ + 1)) • rate, q.2)) =
        f ∘ (fun q : ST ↦ q + (z.1 - (a₀ + 1), 0)) := by
      funext q
      simp only [Function.comp_apply, f, Prod.fst_add, Prod.snd_add, add_zero]
      rw [show q.1 + (z.1 - (a₀ + 1)) - z.1 = q.1 - (a₀ + 1) by ring]
    have htrans : phaseGraphSlope 1 (f ∘ (fun q : ST ↦ q + (z.1 - (a₀ + 1), 0)))
        (a₀ + 1, z.2) = phaseGraphSlope 1 f z := by
      rw [phaseGraphSlope, phaseGraphSlope, show f ∘ (fun q : ST ↦ q + (z.1 - (a₀ + 1), 0)) =
        (fun q : ST ↦ f (q + (z.1 - (a₀ + 1), 0))) from rfl, fderiv_comp_add_right]
      rw [show (a₀ + 1, z.2) + (z.1 - (a₀ + 1), 0) = z from
        Prod.ext (by dsimp; ring) (add_zero _)]
    rw [hmatch, htrans] at hgeom
    have hd := hnear 1 (by decide) z hz
    rw [norm_iteratedFDeriv_one] at hd
    apply graph_firstJet_margins (hΨ.differentiable (by norm_num) z) (hP'.differentiable (by norm_num) z)
      (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz.2)) hε
      (by rw [hg']; exact hgeom.1) (ht'.symm ▸ hgeom.2.1) hd
      ((min_le_right ..).trans (min_le_left ..))
    have hv' : v ≤ ε / (2 * (1 + r)) := (min_le_right ..).trans (min_le_right ..)
    calc
      v * (1 + r) ≤ (ε / (2 * (1 + r))) * (1 + r) := mul_le_mul_of_nonneg_right hv' (by positivity)
      _ = ε / 2 := by field_simp

private theorem carrier_frozen_continuousOn {p : ℕ} {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) {K : Set CT}
    (hK : K ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r)) :
    ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST)) (cart ⁻¹' K) := by
  intro x hx
  have hz : e x ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r := by
    have hk := hK hx
    change chart (graphTrialProductChart (x.ofLp)) ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r at hk
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hk
  have hs := graph.slope_pos hz
  have hm := (pow_pos graph.gap_pos 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap
    graph.gap_pos.le (graph.spacelike_gap _ hz))
  have hreg := graph.phase_smooth.contDiffAt ((isOpen_Ioi.prod Metric.isOpen_ball).mem_nhds hz)
  exact ((continuousAt_graphCarrierWeightedFrozenJet p δ hreg hs hm
    (trialAcousticMassSq_zero_degree_ne_zero δ (hreg.differentiableAt (by simp)) hs hm)).comp
      (ContinuousLinearEquiv.continuous e).continuousAt).continuousWithinAt

/-- Lemma 8.3: the right inverse on the time line (Theorem 3(ii)) supplies the compact-source
pairing on every normalized, kernel-enlarged endpoint test, with the enlarged drift, metric, and
potential. The positive `δ` cap is chosen before the trial data, and covers the total shift `101 δ`.
-/
theorem exists_graph_join_realized_enlarged_pairing_of_timeLineRightInverse
    {p : ℕ} (hp : 1 < p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {a₀ r R ε w M : ℝ}
    (hr : 1 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun _ z ↦ base (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {L₁ L₂ t₀ h₀ b μ : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ →
      ∃ cap > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) cap,
        ∃ graph : RegularGraphTrial h δ t₀, graph.r = r ∧ graph.P = P ∧
          graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
            (trialBallCoefficientExtension eG 2060 R base)
            (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
            ((z.1 • rate, acousticScale h δ z.1), z)) ∧
          graph.V = graphTrialSmoothedProfile (graphTrialBallWaveChart eW) (P ∘ graphTrialBallFastAngle eW)
            (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
              graphTrialClock rate h δ ∧
          ∀ {η a : ℝ}, 0 < η → t₀ + 2 * η ≤ a →
            ∀ v : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space)
              (graph.joinCoefficientRadius + graph.joinGeometry.r)),
            adjointBracketNorm (levelCoordinateTest v) = 1 →
            ∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
              ‖∫ x : E₀, inner ℂ (levelCoordinateTest v (cart x))
                  (g (acousticFastPhase h δ (WithLp.ofLp x).1) • F x)‖ ≤
                C * (scalarL2Norm (levelCoordinateTest (physicalLevelOperator
                  (fun i z ↦ graph.joinEnlargedDrift η z i) (graph.joinEnlargedMatrix η)
                  (graph.joinEnlargedPotential p η) (graphTrialDensityRate p δ + 100 * δ) v)) + h) *
                  ‖carrierSchwartzWeightedFourier F‖ := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨δmax, hδmax, γmax, hγmax, τ, hτ, hsolve⟩ :=
    exists_graph_carrier_localized_sobolev_solution_of_timeLineRightInverse hr₀ hinv
  obtain ⟨δcap, hd, hsmall⟩ := exists_graph_carrier_timeLine_shift_cap hδmax hγmax
  refine ⟨δcap, hd, fun {δ} hδ {L₁ L₂ t₀ h₀ b μ P g corr wave} hData ↦ ?_⟩
  obtain ⟨N, cap₁, hcap₁, hExt⟩ :=
    exists_realized_carrier_extension rate eG eW hδ.1.le hr₀ hrR hε hw hτ hbase hData
  obtain ⟨D, hD, hSolve⟩ := hsolve N (half_pos hw) (pow_pos (half_pos hε) 2)
  obtain ⟨cap₂, hcap₂, C, hC, hPair⟩ :=
    exists_graph_join_realized_level_plateau_pairing_of_sobolev_solution hp rate eG eW
      hδ.1 hr hrR hε hw hD hbase hData
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, C, hC, fun h hh ↦ ?_⟩
  obtain ⟨graph, hgr, hgp, hψ, hV, hpair⟩ := hPair h ⟨hh.1, hh.2.trans_le (min_le_right ..)⟩
  obtain ⟨Ψ, hΨ, hLate, hnear, hnorm, hgeo⟩ := hExt h ⟨hh.1, hh.2.trans_le (min_le_left ..)⟩
  refine ⟨graph, hgr, hgp, hψ, hV, fun {η a} hη ha v hv F hFc ↦ ?_⟩
  let f := levelCoordinateTest v
  have hf := levelCoordinateTest_regular_of_compactTest v
  have htime : t₀ < a := by linarith only [hη, ha]
  have hK : tsupport f ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :=
    hf.2.2.trans (preimage_mono (prod_mono (Ioi_subset_Ioi htime.le)
      (Metric.closedBall_subset_ball (graph.join_enlarged_radii.1.trans
        (graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2)))))
  have hloc (x : E₀) (hx : x ∈ cart ⁻¹' tsupport f) :
      e x ∈ univ ×ˢ Metric.ball (0 : Space) r ∧ graph.ψ =ᶠ[𝓝 (e x)] Ψ := by
    have h := hK hx
    change chart (graphTrialProductChart (x.ofLp)) ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r at h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    refine ⟨⟨mem_univ _, by rw [← hgr]; exact h.2⟩, ?_⟩
    have ht : x.ofLp.1 ∈ Ioi (0 : ℝ) := ht₀.trans_lt h.1
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds (show e x ∈ Ioi (0 : ℝ) ×ˢ univ from
      ⟨ht, mem_univ _⟩)] with z hz
    rw [hψ]
    exact (hLate ⟨hz.1.le, hz.2⟩).symm
  have hB := carrier_frozen_continuousOn (p := p) graph hK
  let hF := memLp_graph_carrier_localized_source F hf.2.1
  have hFe : (fun x : CT ↦ F (liftST (chart x))) ∘ cart = ⇑F := by
    funext x
    change F (liftST (chart (graphTrialProductChart x.ofLp))) = F x
    rw [ContinuousLinearEquiv.symm_apply_apply, show liftST x.ofLp = x from
      ContinuousLinearEquiv.symm_apply_apply e x]
  have hF' : MemLp ((cart ⁻¹' tsupport f).indicator F) 2 volume := by
    simpa only [hFe] using hF
  have hδ' := hsmall δ ⟨hδ.1.le, hδ.2⟩
  obtain ⟨u, hu, hbu, hEq⟩ := hSolve δ hδ'.1 (δ + 100 * δ) hδ'.2 Ψ hΨ.contDiffOn hnear
    hnorm hgeo graph.ψ hf.2.1 hloc hB F hF'
  obtain ⟨hB', hpair'⟩ := hpair true hη ha v F hFc u hu hbu
  have heq : (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hf.2.1)
      (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + 100 * δ) graph.ψ hB' j)
      (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide)) u hu)) =
      hF.toLp _ := by
    convert hEq using 1
    apply Lp.ext
    filter_upwards [hF.coeFn_toLp, hF'.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂, hFe]
  have hpot : graph.joinEnlargedPotential p η = graphJoinPhysicalPotential h δ
      (graph.joinEnlargedRemainder p η) (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1)) := by
    funext z
    rw [RegularGraphTrial.joinEnlargedPotential, graphJoinPhysicalPotential, zpow_neg, zpow_ofNat,
      inv_pow, add_comm]
    rfl
  simpa only [hv, mul_one, ← hgp, hpot, RegularGraphTrial.joinEnlargedRemainder,
    RegularGraphTrial.joinEnlargedDrift, RegularGraphTrial.joinEnlargedMatrix] using hpair' heq

private theorem carrier_pairing_congr_radii {F : Type*} (T : ∀ {s t : ℝ}, 0 < s → s < t → F)
    {s t s' t' : ℝ} (hs : 0 < s) (hst : s < t) (hs' : 0 < s') (hst' : s' < t')
    (he : s = s') (he' : t = t') : T hs hst = T hs' hst' := by
  subst s'; subst t'; rfl

/-- Corollary 8.4(i): the displacement limit for the enlarged plateau, with the compact-source
hypothesis discharged by the inverse on the time line, Theorem 3(ii). The residual here is the
physical level residual. -/
theorem exists_graph_join_realized_enlarged_displacement_of_timeLineRightInverse
    {p : ℕ} (hp : 1 < p) (ho : Odd p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {a₀ r R ε w M : ℝ}
    (hr : 1 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun _ z ↦ base (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {L₁ L₂ t₀ h₀ b μ : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ →
      ∃ cap > (0 : ℝ), ∀ (h : ℕ → ℝ), (∀ n, h n ∈ Ioo (0 : ℝ) (min h₀ cap)) →
        Tendsto h atTop (𝓝 0) →
        let ψ (k : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
          (trialBallCoefficientExtension eG 2060 R base)
          (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
          ((z.1 • rate, acousticScale k δ z.1), z)
        let V (k : ℝ) := graphTrialSmoothedProfile (graphTrialBallWaveChart eW) (P ∘ graphTrialBallFastAngle eW)
          (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
            graphTrialClock rate k δ
        let ρ := r - (r - 1) / 8 + (r - 1) / 160
        let q := 1 + 15 * (r - 1) / 16
        let hq : 0 < q := by dsimp only [q]; linarith only [hr]
        let hqr : q < r := by dsimp only [q]; linarith only [hr]
        ∀ {η : ℝ}, 0 < η →
          ∀ v : ℕ → weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ Metric.closedBall (0 : Space) ρ),
          (∀ n, adjointBracketNorm (levelCoordinateTest (v n)) = 1) →
          let B k i z := graphGlobalDrift t₀ η hq hqr (ψ k) z i
          let d' k := graphGlobalMatrix t₀ η hq hqr (ψ k)
          let W k := graphGlobalPotential t₀ η hq hqr p (ψ k) (V k) (sourceScheduleScale k δ)
            (fun s ↦ P (1 / (δ * sourceScheduleScale k δ s)))
          let U k := graphJoinPhysicalPotential k δ (W k) (fun θ ↦ (p : ℝ) * P θ ^ (p - 1))
          let c := graphTrialDensityRate p δ + 100 * δ
          Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator
            (B (h n)) (d' (h n)) (U (h n)) c (v n)))) atTop (𝓝 0) →
          Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (v n))) atTop (𝓝 0) := by
  obtain ⟨δcap, hd, hmain⟩ := exists_graph_join_realized_enlarged_pairing_of_timeLineRightInverse
    hp rate eG eW hr hrR hε hw hbase hinv
  refine ⟨δcap, hd, fun {δ} hδ {L₁ L₂ t₀ h₀ b μ P g corr wave} hData ↦ ?_⟩
  obtain ⟨cap, hcap, C, hC, hpair⟩ := hmain hδ hData
  refine ⟨cap, hcap, ?_⟩
  intro h hh ht ψ V ρ q hq hqr η hη v hb B d' W U c hres
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  let outer := 1 + 9 * (r - 1) / 10
  have ho₀ : 0 < outer := by dsimp [outer]; linarith only [hr]
  have hor : outer < r := by dsimp [outer]; linarith only [hr]
  have hρo : ρ < outer := by dsimp [ρ, outer]; linarith only [hr]
  let f (n : ℕ) := levelCoordinateTest (v n)
  have hsup (n : ℕ) (x : CT) (hx : x ∈ tsupport (f n)) : t₀ + 2 * η < x.1 :=
    ((v n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (v n) hx)).1
  have htest (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (f n) := by
    have hf := levelCoordinateTest_regular_of_compactTest (v n)
    refine ⟨hf.1, hf.2.1, fun x hx ↦ ⟨(add_nonneg ht₀ (by positivity)).trans_lt (hsup n x hx), ?_⟩⟩
    change (levelPhysicalCoordinates x).2 ∈ Metric.ball (0 : Space) outer
    exact Metric.closedBall_subset_ball hρo
      ((v n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (v n) hx)).2
  have hresult (n : ℕ) :
      let A := graphBasicPhysicalOperator t₀ ho₀ hor p (ψ (h n)) (V (h n)) (carrierScale (h n) δ)
        (P ∘ acousticFastPhase (h n) δ) c (f n)
      A = levelCoordinateTest (physicalLevelOperator (B (h n)) (d' (h n)) (U (h n)) c (v n)) ∧
      ∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
        ‖∫ x : E₀, inner ℂ (f n (cart x)) (g (acousticFastPhase (h n) δ x.ofLp.1) • F x)‖ ≤
          C * (scalarL2Norm A + h n) * ‖carrierSchwartzWeightedFourier F‖ := by
    intro A
    obtain ⟨graph, hgr, hgp, hψ, hV, hpair⟩ :=
      hpair (h n) ⟨(hh n).1, (hh n).2.trans_le (min_le_right ..)⟩
    have hrad : graph.joinCoefficientRadius + graph.joinGeometry.r = ρ := by
      rw [graph.joinGeometry_radii.2.2.1, RegularGraphTrial.joinCoefficientRadius, hgr]
    let v' : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ Metric.closedBall (0 : Space)
        (graph.joinCoefficientRadius + graph.joinGeometry.r)) :=
      ⟨v n, (v n).property.1, (v n).property.2.1, by rw [hrad]; exact (v n).property.2.2⟩
    let A' := levelCoordinateTest (physicalLevelOperator (fun i z ↦ graph.joinEnlargedDrift η z i)
      (graph.joinEnlargedMatrix η) (graph.joinEnlargedPotential p η) c v')
    have ha := graph.join_enlarged_level_operator_eq_carrier p hη le_rfl hδ.1.ne' c v'
    have hcoeff : (fun i z ↦ graph.joinEnlargedDrift η z i) = B (h n) ∧
        graph.joinEnlargedMatrix η = d' (h n) ∧ graph.joinEnlargedPotential p η = U (h n) := by
      have hqeq : graph.joinAgreementRadius = q := by rw [RegularGraphTrial.joinAgreementRadius, hgr]
      have hpot : graph.joinEnlargedPotential p η = graphJoinPhysicalPotential (h n) δ
          (graph.joinEnlargedRemainder p η) (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1)) := by
        funext z
        rw [RegularGraphTrial.joinEnlargedPotential, graphJoinPhysicalPotential, zpow_neg, zpow_ofNat,
          inv_pow, add_comm]
        rfl
      have congrRad {F : Type} (T : ∀ {q r : ℝ}, 0 < q → q < r → F) :
          T graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2 = T hq hqr :=
        carrier_pairing_congr_radii T _ _ _ _ hqeq hgr
      refine ⟨?_, ?_, ?_⟩
      · unfold RegularGraphTrial.joinEnlargedDrift B
        have hD := congrRad (F := ST → Space) (fun hs hsr ↦ graphGlobalDrift t₀ η hs hsr graph.ψ)
        rw [hD, hψ]
      · unfold RegularGraphTrial.joinEnlargedMatrix d'
        have hD := congrRad (F := Fin 3 → Fin 3 → ST → ℝ)
          (fun hs hsr ↦ graphGlobalMatrix t₀ η hs hsr graph.ψ)
        rw [hD, hψ]
      · have hW := congrRad (F := ST → ℝ) (fun hs hsr ↦
          graphGlobalPotential t₀ η hs hsr p graph.ψ graph.V (sourceScheduleScale (h n) δ)
            (fun a ↦ graph.P (1 / (δ * sourceScheduleScale (h n) δ a))))
        rw [hpot, RegularGraphTrial.joinEnlargedRemainder, hW, hψ, hV, hgp]
    have himage : A = A' := by
      have hs := (graph.join_level_test_domains true (t₀ + 2 * η)).1
      have hsr := graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2
      have houter : graph.joinCoercivityRadius = outer := by rw [RegularGraphTrial.joinCoercivityRadius, hgr]
      have hop : graphBasicPhysicalOperator t₀ hs hsr = graphBasicPhysicalOperator t₀ ho₀ hor :=
        carrier_pairing_congr_radii (fun hs hsr ↦ graphBasicPhysicalOperator t₀ hs hsr)
          hs hsr ho₀ hor houter hgr
      dsimp only at ha
      rw [hop, hψ, hV, hgp] at ha
      exact ha
    refine ⟨himage.trans ?_, fun F hFc ↦ ?_⟩
    · dsimp only [A']
      rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2]
    · rw [himage]
      exact hpair hη le_rfl v' (hb n) F hFc
  refine tendsto_graph_join_realized_basic_displacement (c := c) hp ho rate eG eW base hData
    hδ.1 hη ho₀ hor hw hε (fun n ↦ ⟨(hh n).1, (hh n).2.trans_le (min_le_left ..)⟩) ht
    htest hb hsup hC ?_ (fun n ↦ (hresult n).2)
  exact hres.congr (fun n ↦ (congrArg scalarL2Norm (hresult n).1).symm)

end Realized

end

end NLW
