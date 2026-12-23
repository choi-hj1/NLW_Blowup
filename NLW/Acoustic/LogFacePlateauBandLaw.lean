module

public import NLW.Acoustic.LogFaceActualBalance
public import NLW.Acoustic.GraphJoinLocalizedBalance
import all NLW.Acoustic.GraphJoinLocalizedBalance
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import NLW.Scalar.LogBandVirial

/-! # Slice tests for the logarithmic plateau band

The differentiated top and edge symbols use the same rescaled covectors as the
narrow-window tests. Spatial integrability is verified before Fourier synthesis.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW
namespace GraphJoinFailureSequence

local notation "Slice" => ℝ → Space → Space → ℂ
local notation "FT" => ℝ × Space
local notation "continuous_finset_sum" => continuous_finsetSum
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

/-- Section 8.9: the actual localized top cutoff is the scalar coefficient of the narrow-window
current symbol, evaluated at the rescaled covector. -/
theorem localized_bandTop_smul_current (χ : ℝ → ℝ) (t : ℝ) (y ξ : Space) :
    ((χ t * S.bandTop hn hα J w Q m t y ξ : ℝ) : ℂ) • hillCurrentMatrix =
      (χ t : ℂ) • graphJoinLogBandTop (S.bandPrefix hn hα J m t) graphJoinBandStep
        graphJoinBandTopCutoff n w α (S.bandScale m t) δ
        (fun x z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x (WithLp.ofLp z))
        (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z))
        y (S.bandScale m t • ξ) := by
  rw [graphJoinLogBandTop, smul_smul, ← Complex.ofReal_mul]
  rfl

/-- An integrable shift envelope for a derivative slice gives the midpoint
integrability needed for time-derivative row splitting. -/
theorem integrable_bandMode_midpoint {q : Slice} {M : Space → ℝ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hM : Integrable M highSignedShiftMeasure) (hb : ∀ t z ξ, ‖q t z ξ‖ ≤ M z)
    (plus : Bool) (hm : Measurable (S.bandMode m plus))
    (h₂ : MemLp (S.bandMode m plus) 2 MFT) :
    Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus))
      (highSignedShiftMeasure.prod MFT) :=
  integrable_high_separated_shift_kernel measurable_id hq hM hb hm hm h₂ h₂

/-- A smooth compactly supported spacetime symbol gives an absolutely
integrable signed midpoint kernel per member. The estimate is not uniform in
the scale, since it uses the full spatial jet bound. -/
theorem integrable_bandMode_compact_midpoint {f : ℝ × Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (plus : Bool) (hm : Measurable (S.bandMode m plus))
    (h₂ : MemLp (S.bandMode m plus) 2 MFT) :
    Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ)))
      (S.bandMode m plus) (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT) := by
  let K := (fun p : ℝ × Space × Space ↦ p.2.1) '' tsupport f
  have hK : IsCompact K := hfc.image (continuous_fst.comp continuous_snd)
  have hKs (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y, ξ), h, rfl⟩
  obtain ⟨_, _, _, _, _, _, C, hC, hbound⟩ := exists_graph_join_compact_symbol_test_quantization
    hf hK hKs (s := univ) isClosed_univ (fun _ _ _ ht ↦ (ht (mem_univ _)).elim)
    (exists_bandTest_quantization_jet hf hfc)
  exact S.integrable_bandMode_midpoint m (measurable_band_synthesis (f := fun t y ξ ↦ f (t, y, ξ)) hf.continuous.measurable)
    (integrable_const C) (fun t z ξ ↦ (hbound t z ξ).1.trans
      (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)))) plus hm h₂

private theorem spatialIntegrable_of_continuous_zero_off_compact {f : Space → ℂ}
    {K : Set Space} (hK : IsCompact K) (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun y hy ↦ by by_contra hn; exact hy (h y hn)) hK.isClosed)

private theorem bandProbe_spatialData (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
    ∃ K : Set Space, IsCompact K ∧
      let G := fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
        graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)
      ContDiff ℝ ∞ G ∧ (∀ τ y z, y ∉ K → G ((τ, y), z) = 0) ∧
        (∀ τ y z, y ∉ K → fderiv ℝ G ((τ, y), z) = 0) := by
  let K := (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q
  have hK : IsCompact K := hQc.image (continuous_fst.comp continuous_snd)
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · exact hQ.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
  · intro τ y z hy
    exact image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hy ⟨(τ.1, y, z, τ.2), h, rfl⟩
  · intro τ y z hy
    apply fderiv_of_notMem_tsupport ℝ
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hy' : ∀ᶠ x in 𝓝 y, x ∉ K := hK.isClosed.isOpen_compl.eventually_mem hy
    have hc : Continuous (fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦ p.1.2) :=
      continuous_snd.comp continuous_fst
    have ht := hc.continuousAt (x := ((τ, y), z))
    have h : ∀ᶠ p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space in 𝓝 ((τ, y), z),
        p.1.2 ∉ K := ht.eventually hy'
    filter_upwards [h] with p hp
    exact image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hp ⟨(p.1.1.1, p.1.2, p.2, p.1.1.2), h, rfl⟩

/-- (8.35): all four differentiated band symbols are integrable in space at fixed time and covector.
Compact support is needed only in the spatial projection of the carrier test. The edge rate may be
any continuous spatial section. -/
theorem integrable_bandDerivative_symbols (χ : ℝ → ℝ) (r : ℝ → Space → Space → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hr : ∀ t ξ, Continuous (fun y ↦ r t y ξ)) (t : ℝ) (ξ : Space) :
    Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv χ) t y ξ) ∧
    Integrable (fun y ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
    Integrable (fun y ↦ (χ t * S.bandEdge hn hα J w Q m (r t y ξ) t y ξ : ℂ)) ∧
    Integrable (fun y ↦ (χ t * S.bandReadoutTime hn hα J w Q m
      (deriv (S.bandPhase m) t) t y ξ : ℂ)) := by
  obtain ⟨K, hK, hG, hz, hd⟩ := bandProbe_spatialData Q hQ hQc
  let H := S.bandScale m t
  let k (y : Space) := S.bandFrequency m t y ξ
  let P (j : ℕ) (y : Space) := graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (H • ξ))
  have hk : Continuous k := (S.contDiff_bandFrequency_joint m hb he).continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hP (j : ℕ) : Continuous (P j) := hG.continuous.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hW (j : ℕ) : Continuous (fun y ↦ logBandWeight graphJoinBandStep n w j (k y)) :=
    (graph_join_band_step_spec.1.continuous.comp ((hk.sub continuous_const).div_const _)).sub
      (graph_join_band_step_spec.1.continuous.comp ((hk.sub continuous_const).div_const _))
  have hE (j : ℕ) : Continuous (fun y ↦ deriv graphJoinBandStep ((k y - n j) / w j) *
      (k y * r t y ξ / w j)) :=
    ((graph_join_band_step_spec.1.continuous_deriv (by simp)).comp
      ((hk.sub continuous_const).div_const _)).mul ((hk.mul (hr t ξ)).div_const _)
  have hR (j : ℕ) : Continuous (fun y ↦ fderiv ℝ
      (fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
        graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)) ((S.bandPhase m t, y), (n j)⁻¹ • (H • ξ))
      ((deriv (S.bandPhase m) t, 0), (n j)⁻¹ • ((-δ * H) • ξ))) :=
    ((hG.continuous_fderiv (by simp)).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).clm_apply continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply spatialIntegrable_of_continuous_zero_off_compact hK
    · unfold localizedBandTest bandTest logBandSymbol
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finset_sum _
        fun j _ ↦ continuous_const.mul ((hW j).mul (hP j))))
    · intro y hy
      simp [localizedBandTest, bandTest, logBandSymbol, hz _ _ _ hy]
  · apply spatialIntegrable_of_continuous_zero_off_compact hK
    · unfold bandTop
      exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finset_sum _
        fun j _ ↦ continuous_const.mul ((hW j).mul (hP j))))
    · intro y hy
      simp [bandTop, hz _ _ _ hy]
  · apply spatialIntegrable_of_continuous_zero_off_compact hK
    · unfold bandEdge
      exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finset_sum _
        fun j _ ↦ continuous_const.mul (((hE j).sub (hE (j + 1))).mul (hP j))))
    · intro y hy
      simp [bandEdge, hz _ _ _ hy]
  · apply spatialIntegrable_of_continuous_zero_off_compact hK
    · unfold bandReadoutTime
      exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finset_sum _
        fun j _ ↦ continuous_const.mul ((hW j).mul (hR j))))
    · intro y hy
      simp [bandReadoutTime, hd _ _ _ hy]

/-- For (8.35): the actual partial logarithmic frequency rate has continuous spatial sections, so
the spatial integrabilities in the exact finite balance apply without a separate edge-rate
assumption. -/
theorem integrable_bandActualDerivative_symbols (χ : ℝ → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (t : ℝ) (ξ : Space) :
    Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv χ) t y ξ) ∧
    Integrable (fun y ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
    Integrable (fun y ↦ (χ t * S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
    Integrable (fun y ↦ (χ t * S.bandReadoutTime hn hα J w Q m
      (deriv (S.bandPhase m) t) t y ξ : ℂ)) := by
  apply S.integrable_bandDerivative_symbols hn hα J w Q m χ (S.bandPartialRate m) hQ hQc hb he
  intro s η
  let f (p : ℝ × Space × Space) := S.bandFrequency m p.1 p.2.1 p.2.2
  have hf : ContDiff ℝ ∞ f := S.contDiff_bandFrequency_joint m hb he
  let P (y : Space) : ℝ × Space × Space := (s, y, η)
  have hP : Continuous P := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hf' (y : Space) : deriv (fun u ↦ S.bandFrequency m u y η) s =
      fderiv ℝ f (P y) (1, 0, 0) :=
    (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (y, η)))).deriv
  unfold bandPartialRate
  simp_rw [hf']
  exact (((hf.continuous_fderiv (by simp)).comp hP).clm_apply continuous_const).div
    (hf.continuous.comp hP) (fun y ↦ (S.bandFrequency_pos m he s y η).ne')

/-- The slab derivative has an integrable midpoint kernel on the actual
signed modes, using the same compactness conditions as the band quantization. -/
theorem integrable_bandSlabAmplitude_midpoint (χ : ℝ → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j))
    (plus : Bool) (hm : Measurable (S.bandMode m plus))
    (h₂ : MemLp (S.bandMode m plus) 2 MFT) :
    Integrable (highPhysicalMidpointKernel id (S.bandSlabAmplitude hn hα J w Q m χ)
      (S.bandMode m plus) (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT) := by
  have hs : tsupport (deriv χ) ⊆ tsupport χ := closure_minimal (fun t ht ↦ by
    by_contra hn
    exact ht (deriv_of_notMem_tsupport hn)) (isClosed_tsupport χ)
  have hχ' : ContDiff ℝ ∞ (deriv χ) := hχ.deriv'
  have hχc' : HasCompactSupport (deriv χ) := hχc.of_isClosed_subset (isClosed_tsupport _) hs
  have hH' (t : ℝ) (ht : t ∈ tsupport (deriv χ)) := hH t (hs ht)
  exact S.integrable_bandMode_compact_midpoint m
    (S.contDiff_localizedBandTest hn hα J w Q m hQ hχ' hH' hb
      (fun p ξ ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ))))
    (S.hasCompactSupport_localizedBandTest hn hα J w Q m hQc hχc' hH' hw hw₁ hgap hκ hell)
    plus hm h₂

/-- The actual band test has a uniform bound on its symbol value, independent
of the lower band index and scale. This does not estimate its derivatives. -/
theorem abs_bandTest_le {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (t : ℝ) (y ξ : Space) : |S.bandTest hn hα J w Q m t y ξ| ≤ M := by
  obtain ⟨_, hF, hl, hr, _⟩ := graph_join_band_step_spec
  exact abs_logBandSymbol_le hn hα J hM (fun p ↦ hQ _) (fun u ↦
    abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans
      (graph_join_log_band_cutoff_spec.2.2.1 u).1,
      (graph_join_log_band_cutoff_spec.2.2.1 u).2⟩)
    (fun u ↦ (hF u).1) (fun u ↦ (hF u).2) hl hr hw horder

private theorem sum_bandPrefix_eq_sum_fixed
    {t hmin : ℝ} (hmin₀ : 0 < hmin) (hle : hmin ≤ S.bandScale m t / 2)
    (hH : S.bandScale m t < 1) {ψ : ℝ → ℝ}
    (hψ : ∀ x ≥ narrowWindowB, ψ x = 0) (f : ℕ → ℝ) :
    (∑ j ∈ S.bandPrefix hn hα J m t,
      ψ (n j / (Real.log (1 / S.bandScale m t) / α)) * f j) =
    ∑ j ∈ scaledNarrowWindowActive n hn hα J hmin,
      ψ (n j / (Real.log (1 / S.bandScale m t) / α)) * f j := by
  let H := S.bandScale m t
  have hp : 0 < H := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hN : 0 < Real.log (1 / H) / α :=
    div_pos (Real.log_pos ((lt_div_iff₀ hp).2 (by simpa using hH))) hα
  have hsub : scaledNarrowWindowActive n hn hα J H ⊆ S.bandPrefix hn hα J m t :=
    scaledNarrowWindowActive_subset_of_le (half_pos hp) (half_le_self hp.le)
  apply Finset.sum_subset (scaledNarrowWindowActive_subset_of_le hmin₀ hle)
  intro j hj hj'
  have hjJ := (mem_scaledNarrowWindowActive.mp hj).1
  have hjN : narrowWindowB * (Real.log (1 / H) / α) < n j := by
    by_contra! h
    exact hj' (hsub (mem_scaledNarrowWindowActive.mpr ⟨hjJ, h⟩))
  rw [hψ _ ((le_div_iff₀ hN).mpr hjN.le), zero_mul]

/-- Proof of (8.14), the factor `ω_j(k)`: the material edge in the finite balance can use a single
active set on a whole time slab. The top cutoff kills the extra indices. -/
theorem bandEdge_eq_sum_fixed_prefix {t hmin : ℝ} (hmin₀ : 0 < hmin)
    (hle : hmin ≤ S.bandScale m t / 2) (hH : S.bandScale m t < 1) (r : ℝ) (y ξ : Space) :
    let H := S.bandScale m t
    let k := S.bandFrequency m t y ξ
    let d (j : ℕ) := deriv graphJoinBandStep ((k - n j) / w j) * (k * r / w j)
    S.bandEdge hn hα J w Q m r t y ξ =
      ∑ j ∈ scaledNarrowWindowActive n hn hα J hmin,
        graphJoinBandTopCutoff (n j / (Real.log (1 / H) / α)) *
          ((d j - d (j + 1)) * graphJoinCarrierProbe Q (S.bandPhase m t)
            (y, (n j)⁻¹ • (H • ξ))) := by
  intro H k d
  exact S.sum_bandPrefix_eq_sum_fixed hn hα J m hmin₀ hle hH
    (fun u hu ↦ graph_join_log_band_cutoff_spec.2.2.2.2.2.1 u
      ((by norm_num [narrowWindowB] : narrowWindowB / 5 ≤ narrowWindowB).trans hu)) _

open scoped Matrix InnerProductSpace

/-- (B.22), for the symbols (8.33): the band test has a uniform matrix Weyl operator bound up to the
positive-power jet error. This uses the symbol-value bound rather than uniform order-zero frequency
derivatives. -/
theorem exists_bandTest_current_operator_bound {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (y₀ : Space),
      let H := S.bandScale m t
      let q := graphJoinActualBandSymbol hn hα J graphJoinBandStep graphJoinBandTopCutoff
        w Q (S.bandPhase m t) (S.bandMetric m t) H
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      ∃ T, RepresentsNarrowWindowWeyl y₀ H q T ∧ ‖T‖ ≤ 2 * M + C * H ^ (1 - 1 / 100 : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK hL
  refine ⟨C, hC, ?_⟩
  intro t y₀ H q hj
  have hH : 0 < H := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hnorm (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ 2 * M := by
    let ξ : Space := H⁻¹ • z
    have hz : H • ξ = z := smul_inv_smul₀ hH.ne' z
    have heq := S.bandTest_smul_current hn hα J w Q m t y ξ
    change _ = q y (H • ξ) at heq
    rw [hz] at heq
    rw [← heq]
    apply norm_matrix_action_le_of_entry_le hM
    intro i j
    change ‖(S.bandTest hn hα J w Q m t y ξ : ℂ) * hillCurrentMatrix i j‖ ≤ M
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_hillCurrentMatrix_entry_le_one i j)).trans
      (S.abs_bandTest_le hn hα J w Q m hM hQ hw horder t y ξ)
  obtain ⟨T, hT, hB, _⟩ := hW hH hj.contDiff hj.norm_iteratedFDeriv_le hj.eq_exterior hnorm
  exact ⟨T, hT, hB⟩

/-- Section 8.8, large relative frequencies: the matrix current and the difference of the two signed
products agree before integration, also when the two covectors differ. -/
theorem band_signed_product_sub_eq_hillCurrent (x y : Fin 2 → ℂ) :
    highSignPlus (x 0) (x 1) * conj (highSignPlus (y 0) (y 1)) -
      highSignMinus (x 0) (x 1) * conj (highSignMinus (y 0) (y 1)) =
    ∑ i : Fin 2, ∑ j : Fin 2, hillCurrentMatrix i j * x j * conj (y i) := by
  simp only [highSignPlus, highSignMinus, smul_eq_mul, map_mul, map_sub, map_add,
    map_div₀, map_one, Complex.conj_ofNat, Complex.conj_I, Fin.sum_univ_two,
    hillCurrentMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
  have hi : (1 : ℂ) / (2 * Complex.I) = -(1 / 2) * Complex.I := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).2
    calc
      1 = -Complex.I ^ 2 := by rw [Complex.I_sq, neg_neg]
      _ = _ := by ring
  rw [hi]
  ring

/-- The signed row on the extracted state is the entrywise matrix midpoint pairing with the Hill
current. This is the signed-to-matrix conversion in Section 8.8 (large relative frequencies); no
choice of an operator representative is used here. -/
theorem bandPair_eq_matrix_midpoint
    (q : Slice) {M : Space → ℝ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hM : Integrable M highSignedShiftMeasure) (hqb : ∀ t z ξ, ‖q t z ξ‖ ≤ M z) :
    let l := S.σ m
    let Z := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![Z.1, Z.2]
    (∀ i, Measurable (u i) ∧ MemLp (u i) 2 MFT) →
    S.bandPair m q = (∑ i : Fin 2, ∑ j : Fin 2, hillCurrentMatrix i j *
      graphJoinMidpointPairing highSignedShiftMeasure q (u j) (u i)).re := by
  intro l Z u hu
  let K := fun v w ↦ highPhysicalMidpointKernel id q v w
  have hi (v w : FT → ℂ) (hv : Measurable v) (hv₂ : MemLp v 2 MFT)
      (hw : Measurable w) (hw₂ : MemLp w 2 MFT) :
      Integrable (K v w) (highSignedShiftMeasure.prod MFT) :=
    integrable_high_separated_shift_kernel measurable_id hq hM hqb hv hw hv₂ hw₂
  have hu₀ : u 0 = Z.1 := rfl
  have hu₁ : u 1 = Z.2 := rfl
  have hs (b : Bool) : S.bandMode m b = fun p ↦
      (if b then highSignPlus else highSignMinus) (u 0 p) (u 1 p) := by
    funext p
    rw [hu₀, hu₁]
    exact S.bandMode_eq_radianState m b p
  have hsm (b : Bool) : Measurable (S.bandMode m b) := by
    cases b <;> rw [hs] <;> simp only [Bool.false_eq_true, ite_false, ite_true, highSignPlus,
      highSignMinus] <;> exact (by first
        | exact ((hu 0).1.add ((hu 1).1.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
        | exact ((hu 0).1.sub ((hu 1).1.const_smul Complex.I)).const_smul (1 / 2 : ℂ))
  have hs₂ (b : Bool) : MemLp (S.bandMode m b) 2 MFT := by
    cases b <;> rw [hs] <;> simp only [Bool.false_eq_true, ite_false, ite_true, highSignPlus,
      highSignMinus] <;> exact (by first
        | exact ((hu 0).2.add ((hu 1).2.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
        | exact ((hu 0).2.sub ((hu 1).2.const_smul Complex.I)).const_smul (1 / 2 : ℂ))
  have hI (i j : Fin 2) : Integrable (fun p ↦ hillCurrentMatrix i j * K (u j) (u i) p)
      (highSignedShiftMeasure.prod MFT) :=
    (hi _ _ (hu j).1 (hu j).2 (hu i).1 (hu i).2).const_mul _
  change _ = (∑ i : Fin 2, ∑ j : Fin 2, hillCurrentMatrix i j *
    ∫ p, K (u j) (u i) p ∂(highSignedShiftMeasure.prod MFT)).re
  simp only [← integral_const_mul]
  simp_rw [← integral_finsetSum _ (fun j _ ↦ hI _ j)]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  change (∫ p, K (S.bandMode m true) (S.bandMode m true) p ∂(highSignedShiftMeasure.prod MFT)).re -
    (∫ p, K (S.bandMode m false) (S.bandMode m false) p ∂(highSignedShiftMeasure.prod MFT)).re = _
  rw [← Complex.sub_re, ← integral_sub (hi _ _ (hsm true) (hs₂ true) (hsm true) (hs₂ true))
    (hi _ _ (hsm false) (hs₂ false) (hsm false) (hs₂ false))]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  let x := fun j ↦ u j (p.2.1, p.2.2 - p.1)
  let y := fun j ↦ u j p.2
  let A := q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • p.1)
  simp only [K, highPhysicalMidpointKernel, id_eq, hs, ite_true,
    Bool.false_eq_true, ite_false]
  change A * highSignPlus (x 0) (x 1) * conj (highSignPlus (y 0) (y 1)) -
    A * highSignMinus (x 0) (x 1) * conj (highSignMinus (y 0) (y 1)) = _
  rw [mul_assoc, mul_assoc, ← mul_sub, band_signed_product_sub_eq_hillCurrent]
  simp only [Finset.mul_sum, x, y, A, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end GraphJoinFailureSequence
end NLW
