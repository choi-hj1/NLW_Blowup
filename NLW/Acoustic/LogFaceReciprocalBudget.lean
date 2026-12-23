module

public import NLW.Acoustic.LogFaceActualBalance
public import NLW.Acoustic.LogBandCommutatorRemainder
public import NLW.Acoustic.LogFaceBandSum
import NLW.Scalar.LogBandVirial

/-! # Reciprocal budgets for the actual logarithmic band balance

The quantization is per member. In contrast, the rapid-row estimate needs
uniform symbol control; its frequency threshold grows in the band index,
not in the scale index.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW
namespace GraphJoinFailureSequence

local notation "FT" => ℝ × Space
local notation "Op" => Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) {Q : WeylTestAmbient → ℝ}

/-- (8.33): the smooth, compactly localized actual band symbol supplies the four operator
quantization premises of the exact balance. The containing time slab can be open: the operators are
supported in the closed support of the auxiliary cutoff. -/
theorem bandActualBalance_quantization (m : ℕ) {χ : ℝ → ℝ} {s : Set ℝ}
    (hχs : tsupport χ ⊆ s) (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    let q := S.bandAmplitude hn hα J w Q m χ
    let qt := S.bandDerivativeAmplitude hn hα J w Q m χ
    (∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ s ∧
      (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u) ∧
      (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u) ∧
      (∀ t ∉ s, q t = 0 ∧ qt t = 0)) ∧
    (Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2)) ∧
    (∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧
      ∀ t z ξ, ‖q t z ξ‖ ≤ M z ∧ ‖qt t z ξ‖ ≤ M z) ∧
    (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) := by
  intro q qt
  let f (p : ℝ × Space × Space) := S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2
  have hf : ContDiff ℝ ∞ f := S.contDiff_localizedBandTest hn hα J w Q m hQ hχ hH hb
    (fun p ξ ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ)))
  have hfc : HasCompactSupport f :=
    S.hasCompactSupport_localizedBandTest hn hα J w Q m hQc hχc hH hw hw₁ hgap hκ hell
  let K := (fun p : ℝ × Space × Space ↦ p.2.1) '' tsupport f
  have hK : IsCompact K := hfc.image (continuous_fst.comp continuous_snd)
  have hfK (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = 0 := by
    by_contra hh
    exact hy ⟨(t, y, ξ), subset_tsupport f hh, rfl⟩
  have hfs (t : ℝ) (y ξ : Space) (ht : t ∉ tsupport χ) : f (t, y, ξ) = 0 := by
    simp only [f, localizedBandTest, image_eq_zero_of_notMem_tsupport ht, zero_mul, Complex.ofReal_zero]
  obtain ⟨⟨A, hA, hAs, hAq, hAqt, hAz⟩, hqm, hM, hqr⟩ :=
    S.exists_bandTest_quantization hn hα J w Q m χ hK (isClosed_tsupport χ) hf hfK hfs
      (exists_bandTest_quantization_jet hf hfc)
  exact ⟨⟨A, hA, hAs.trans hχs, hAq, hAqt, fun t ht ↦ hAz t (fun ht' ↦ ht (hχs ht'))⟩,
    hqm, hM, hqr⟩

private theorem bandAmplitude_eq_zero_of_symbol (m : ℕ) (χ : ℝ → ℝ) (t : ℝ) (z ξ : Space)
    (hz : ∀ y, S.localizedBandTest hn hα J w Q m χ t y ξ = 0) :
    S.bandAmplitude hn hα J w Q m χ t z ξ = 0 := by
  simp [bandAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier,
    hz, Real.fourier_eq']

/-- Choose the actual cutoffs with the small-scale premise of quantization
at every index. The finitely many large scales may use the zero cutoff;
there is no loss in the eventually valid band balance. -/
theorem exists_bandSlabCutoff_quantization_ready (hδ : 0 ≤ δ) :
    ∃ χ : ℕ → ℝ → ℝ,
      (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧ tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧
        (∀ t ∈ tsupport (χ m), S.bandScale m t < 1) ∧
        S.bandPair m (S.bandSlabAmplitude hn hα J w Q m (χ m)) = 0) ∧
      ∀ᶠ m in atTop, ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1 := by
  classical
  let k (m : ℕ) := S.k (S.σ m)
  have hk : Tendsto k atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  choose ψ hψ hψc hψs _ hψone hψzero using fun m ↦
    S.exists_bandSlabCutoff hn hα J w Q m
  let χ (m : ℕ) : ℝ → ℝ := if k m < 1 then ψ m else 0
  refine ⟨χ, fun m ↦ ?_, ?_⟩
  · by_cases hm : k m < 1
    · rw [show χ m = ψ m from ite_eq_left hm]
      refine ⟨hψ m, hψc m, hψs m, fun t ht ↦ ?_, hψzero m⟩
      exact ((carrierScale_mem_Icc (S.k_pos _).le hδ (hψs m ht).le).2).trans_lt hm
    · rw [show χ m = 0 from ite_eq_right hm]
      refine ⟨contDiff_const, HasCompactSupport.zero, by simp, by simp, ?_⟩
      have hz : S.bandSlabAmplitude hn hα J w Q m (0 : ℝ → ℝ) = 0 := by
        funext t z ξ
        unfold bandSlabAmplitude
        apply S.bandAmplitude_eq_zero_of_symbol hn hα J m (deriv (0 : ℝ → ℝ)) t z ξ
        intro y
        simp [localizedBandTest]
      rw [hz]
      unfold bandPair graphJoinPhysicalPrincipalRow
      simp [graphJoinMidpointPairing, highPhysicalMidpointKernel]
  · filter_upwards [hk.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with m hm
    simpa only [χ, ite_eq_left hm] using hψone m

/-- A uniform upper bound on the actual metric quadratic form converts the
band frequency to the radian bracket used by the signed rapid estimate. -/
theorem bandFrequency_le_radian_bracket {B : ℝ}
    (hb : ∀ m t y (ξ : Space),
      (∑ i, ∑ j, S.bandMetric m t y i j * (ξ i * ξ j)) ≤ B * ‖ξ‖ ^ 2)
    (m : ℕ) (t : ℝ) (y ξ : Space) :
    S.bandFrequency m t y ξ ≤ Real.sqrt (max 1 B) * (S.bandScale m t * japaneseBracket ξ) := by
  have hH : 0 ≤ S.bandScale m t := (mul_pos (S.k_pos _) (Real.exp_pos _)).le
  rw [bandFrequency, narrowGapFrequency_radian_eq_graphMetricRoot _ hH, ← mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hH
  let η : Space := (2 * Real.pi : ℝ)⁻¹ • ξ
  change graphMetricRoot (fun i j x ↦ S.metric (S.σ m) i j (t, x)) y η ≤ _
  have hπ : 0 < (2 * Real.pi : ℝ) := mul_pos (by norm_num) Real.pi_pos
  have hnorm : (2 * Real.pi) ^ 2 * (B * ‖η‖ ^ 2) = B * ‖ξ‖ ^ 2 := by
    rw [show ‖η‖ = (2 * Real.pi)⁻¹ * ‖ξ‖ from
      (norm_smul _ _).trans (congrArg (· * ‖ξ‖) (Real.norm_of_nonneg (inv_nonneg.mpr hπ.le)))]
    field_simp
  rw [graphMetricRoot, japaneseBracket, ← Real.sqrt_mul (zero_le_one.trans (le_max_left _ _))]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ 1 + (2 * Real.pi) ^ 2 * (B * ‖η‖ ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hb m t y η) (sq_nonneg _)) _
    _ = 1 + B * ‖ξ‖ ^ 2 := by rw [hnorm]
    _ ≤ max 1 B + max 1 B * ‖ξ‖ ^ 2 :=
      add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ = max 1 B * (1 + ‖ξ‖ ^ 2) := by rw [mul_add, mul_one]

/-- The signed-shift synthesis preserves the lower frequency support of the
actual band symbol. The threshold uses the first left edge, not the reference
logarithm of the scale. -/
theorem bandAmplitude_eq_zero_below_left (m : ℕ) (χ : ℝ → ℝ)
    (hw : ∀ j, 0 < w j) (hleft : Monotone fun j ↦ n j - w j)
    {A : ℝ} (hA : 0 < A)
    (hfreq : ∀ t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * japaneseBracket ξ))
    (t : ℝ) (z ξ : Space) (h : S.bandScale m t * japaneseBracket ξ < (n J - w J) / A) :
    S.bandAmplitude hn hα J w Q m χ t z ξ = 0 := by
  apply S.bandAmplitude_eq_zero_of_symbol hn hα J m χ t z ξ
  intro y
  have hk : S.bandFrequency m t y ξ ≤ n J - w J :=
    (hfreq t y ξ).trans (by rw [mul_comm]; exact ((lt_div_iff₀ hA).mp h).le)
  have hz : S.bandTest hn hα J w Q m t y ξ = 0 :=
    logBandSymbol_eq_zero_of_le_left hn hα J hw graph_join_band_step_spec.2.2.1 hleft hk
  simp only [localizedBandTest, hz, mul_zero, Complex.ofReal_zero]

private theorem adjointBracketNorm_extracted_le_one (m : ℕ) :
    adjointBracketNorm (S.v (S.σ m)) ≤ 1 := by
  let v := S.v (S.σ m)
  have h : adjointBracketNorm v + scalarL2Norm (scalarTimeDeriv v) +
      adjointInverseScaleNorm (S.bandScale m) v = 1 := (S.mem (S.σ m)).2.2.2
  calc
    _ ≤ adjointBracketNorm v + scalarL2Norm (scalarTimeDeriv v) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    _ ≤ adjointBracketNorm v + scalarL2Norm (scalarTimeDeriv v) +
        adjointInverseScaleNorm (S.bandScale m) v := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    _ = 1 := h

/-- (8.34): under uniform signed-amplitude bounds the actual reciprocal row is charged at a fixed
threshold for each `J`. Its bound tends to zero in `J`, without asserting scale convergence at fixed
`J`. -/
theorem exists_bandRapidRow_budget {χ : ℕ → ℕ → ℝ → ℝ}
    (hχc : ∀ J m, HasCompactSupport (χ J m))
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hleft : Monotone fun j ↦ n j - w j)
    {A M K R : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hfreq : ∀ m t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * japaneseBracket ξ))
    (hN : ∀ J, 1 ≤ (n J - w J) / A)
    (hb : ∀ m i j, Measurable (S.metric (S.σ m) i j))
    (hV : ∀ m, Measurable (S.rapidPotential (S.σ m)))
    (hbM : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ) :
    let q J m := S.bandAmplitude hn hα J w Q m (χ J m)
    let p (m : ℕ) (t : ℝ) (z ξ : Space) := ((S.rapidPotential (S.σ m) t / 2 : ℝ) : ℂ) *
      graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) true z ξ
    (∀ J, ∀ᶠ m in atTop, Measurable (fun x : ℝ × Space × Space ↦ q J m x.1 x.2.1 x.2.2) ∧
      (∀ t z ξ, conj (q J m t (-z) ξ) = q J m t z ξ) ∧
      ∃ hq : ∀ t, WeylAmplitudeBounds (q J m t) 0,
        ∀ t, (hq t).C₀ ≤ K ∧ (hq t).C₁ ≤ K) →
    (∀ m, ∃ hp : ∀ t, WeylAmplitudeBounds (p m t) (-1),
      ∀ t, (hp t).C₀ ≤ R ∧ (hp t).C₁ ≤ R) →
    ∃ C ≥ (0 : ℝ), Tendsto (fun J ↦ C / ((n J - w J) / A)) atTop (𝓝 0) ∧
      ∀ J, ∀ᶠ m in atTop,
        |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ C / ((n J - w J) / A) := by
  intro q p hq hp
  obtain ⟨C, hC, hest⟩ := exists_abs_graph_join_physical_logBand_rapid_le hM hK hR
  have hn' : Tendsto (fun J ↦ n J - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hn
  have hdiv : Tendsto (fun J ↦ (n J - w J) / A) atTop atTop :=
    (tendsto_atTop_mono (fun J ↦ sub_le_sub_left (hw₁ J) (n J)) hn').atTop_div_const hA
  refine ⟨C, hC, tendsto_const_nhds.div_atTop hdiv, fun J ↦ ?_⟩
  filter_upwards [hq J] with m hm
  obtain ⟨hqm, hqr, hq', hqK⟩ := hm
  obtain ⟨hp', hpR⟩ := hp m
  let s := tsupport (χ J m)
  have hc : Continuous (fun t ↦ (S.bandScale m t ^ 2)⁻¹) := by
    have hH : Continuous (S.bandScale m) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hH.pow 2).inv₀ fun t ↦ pow_ne_zero _ (mul_pos (S.k_pos _) (Real.exp_pos _)).ne'
  obtain ⟨D, hD⟩ := (hχc J m).bddAbove_image hc.continuousOn
  have hHD (t : ℝ) (ht : t ∈ s) : (S.bandScale m t ^ 2)⁻¹ ≤ max D 0 :=
    (hD (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hqs (t : ℝ) (ht : t ∉ s) : q J m t = 0 := by
    funext z ξ
    apply S.bandAmplitude_eq_zero_of_symbol hn hα J m (χ J m) t z ξ
    intro y
    simp only [localizedBandTest, image_eq_zero_of_notMem_tsupport ht, zero_mul, Complex.ofReal_zero]
  have hband := S.bandAmplitude_eq_zero_below_left hn hα J (Q := Q) m (χ J m) hw hleft hA (hfreq m)
  have htest := S.v_isAdjointTest (S.σ m)
  have h := hest (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k_pos (S.σ m)) δ (S.rapidPotential (S.σ m)) htest.1 htest.2.1 (hV m) (hb m) (hbM m)
    (isClosed_tsupport _).measurableSet (hN J) (le_max_right D 0) hHD hqs hband hqm hqr hq' hqK hp' hpR
  have hbr₀ : 0 ≤ adjointBracketNorm (S.v (S.σ m)) := Real.sqrt_nonneg _
  have hbr : adjointBracketNorm (S.v (S.σ m)) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hbr₀
      (S.adjointBracketNorm_extracted_le_one m) 2
  unfold bandRapidRow graphJoinPhysicalRapidRow
  rw [abs_neg]
  exact h.trans ((mul_le_mul_of_nonneg_left hbr (div_nonneg hC (zero_le_one.trans (hN J)))).trans_eq (mul_one _))

/-- The replacement row in the exact balance is the physical principal
replacement plus the rapid row. Add their budgets before taking the two
limits in `eq_zero_of_logBand_balance`. -/
theorem eventually_abs_bandReplacementRow_le
    {χ : ℕ → ℕ → ℝ → ℝ} {V r : ℕ → ℕ → ℝ} {c d : ℕ → ℝ}
    (hprincipal : ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m| ≤ c J + r J m)
    (hrapid : ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ d J) :
    ∀ J, ∀ᶠ m in atTop,
      |S.bandReplacementRow hn hα J w Q m (χ J m) (V J m)| ≤ (c J + d J) + r J m := by
  intro J
  filter_upwards [hprincipal J, hrapid J] with m hm hd
  exact (abs_add_le _ _).trans ((add_le_add hm hd).trans_eq (add_right_comm _ _ _))

/-- (8.35): the two-limit balance with the actual reciprocal row charged to `hrepl`, leaving only
the other defects in `hrem`. -/
theorem eq_zero_of_bandActualBalance_of_rapid_budget
    {χ : ℕ → ℕ → ℝ → ℝ} {V rem r : ℕ → ℕ → ℝ} {v c d N : ℕ → ℝ} {D L : ℝ}
    (hV : ∀ J, Tendsto (V J) atTop (𝓝 (v J))) (hv : Tendsto v atTop (𝓝 L))
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + S.bandTransitionRow hn hα J w Q m (χ J m) +
        S.bandTopRow hn hα J w Q m (χ J m) +
        S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) + rem J m = 0)
    (htrans : ∀ J, Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (χ J m)) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |S.bandTopRow hn hα J w Q m (χ J m)| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m| ≤ c J + r J m)
    (hrapid : ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ d J)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) : L = 0 :=
  eq_zero_of_logBand_balance hV hv hbal htrans hN htop
    (by simpa only [add_zero] using hc.add hd) hr
    (S.eventually_abs_bandReplacementRow_le hn hα hprincipal hrapid) hrem

end GraphJoinFailureSequence
end NLW
