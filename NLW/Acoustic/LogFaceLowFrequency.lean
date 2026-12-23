module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.LogBandCombinedEstimate
public import NLW.Scalar.WeylGradientMeasure

import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Acoustic.LogBandCommutatorRemainder
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.PhysicalCarrierClosure
import Mathlib.Tactic.Ring

/-! # Frequency cutoffs in the logarithmic-band remainder

The actual displacement escapes fixed sets of radian frequencies. After
cancellation of the common midpoint product, the part of the rapid row with
either slot in such a set tends to zero. The same estimate applies to moving
cutoffs given convergence of the projected displacement in joint `L²`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "νs" => highSignedShiftMeasure
local notation "νpair" => (Measure.prod highSignedShiftMeasure highSignedShiftMeasure)

/-- The part of an ordered rapid error with at least one slot in the cutoff
converges to zero if the projected field converges strongly to zero. The
two terms count the region where both slots are in the cutoff once. -/
theorem tendsto_logBand_rapid_cutoff
    {q p : ℕ → ℝ → Space → Space → ℂ} {H : ℕ → ℝ → ℝ}
    (hH : ∀ m t, 0 < H m t) (hHm : ∀ m, Measurable (H m))
    (hq : ∀ m t, WeylAmplitudeBounds (q m t) 0)
    (hp : ∀ m t, WeylAmplitudeBounds (p m t) (-1))
    {A B N U : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 < N)
    (hqB : ∀ m t, (hq m t).C₀ ≤ A ∧ (hq m t).C₁ ≤ A)
    (hpB : ∀ m t, (hp m t).C₀ ≤ B ∧ (hp m t).C₁ ≤ B)
    (hband : ∀ m t z ξ, H m t * japaneseBracket ξ < N → q m t z ξ = 0)
    (hqm : ∀ m, Measurable (fun x : ℝ × Space × Space ↦ q m x.1 x.2.1 x.2.2))
    (hpm : ∀ m, Measurable (fun x : ℝ × Space × Space ↦ p m x.1 x.2.1 x.2.2))
    {u : ℕ → FT → ℂ} (hum : ∀ m, Measurable (u m))
    (hu : ∀ m, MemLp (u m) 2 MFT) (hU : ∀ m, lpNorm (u m) 2 MFT ≤ U)
    {D : ℕ → Set FT} (hDm : ∀ m, MeasurableSet (D m))
    (hD : Tendsto (fun m ↦ lpNorm ((D m).indicator (u m)) 2 MFT) atTop (𝓝 0))
    (reverse : Bool) :
    let low m := (D m).indicator (u m)
    let high m := (D m)ᶜ.indicator (u m)
    let e m t z ξ := (H m t ^ 2)⁻¹ • highCrossCompositionError reverse (q m t) (p m t) z ξ
    let shift := fun z : Space × Space ↦ z.1 + z.2
    Tendsto (fun m ↦
      (∫ x, highPhysicalMidpointKernel shift (e m) (u m) (low m) x
        ∂(Measure.prod νpair MFT)) +
      (∫ x, highPhysicalMidpointKernel shift (e m) (low m) (high m) x
        ∂(Measure.prod νpair MFT))) atTop (𝓝 0) := by
  intro low high e shift
  let W (z : Space × Space) :=
    (N ^ 2)⁻¹ * (2 * A * B * (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ))
  let C := ∫ z, W z ∂νpair
  have hW : Integrable W νpair := by
    simpa only [W, mul_assoc] using
      rapidMoment_integrable.const_mul ((N ^ 2)⁻¹ * (2 * A * B))
  have he (m : ℕ) : Measurable (fun x : ℝ × (Space × Space) × Space ↦
      e m x.1 x.2.1 x.2.2) :=
    ((((hHm m).pow_const 2).inv).comp measurable_fst).smul
      (high_cross_comp_error_measurable reverse (hqm m) (hpm m))
  have hb (m t z ξ) : ‖e m t z ξ‖ ≤ W z :=
    norm_graph_join_diagonal_rapid_ordered_error (hq m t) (hp m t) (hH m t)
      hN hA hB (hqB m t) (hpB m t) (hband m t) reverse z ξ
  have hC : 0 ≤ C := integral_nonneg fun z ↦ (norm_nonneg _).trans (hb 0 0 z 0)
  have hlowm (m : ℕ) : Measurable (low m) := (hum m).indicator (hDm m)
  have hhighm (m : ℕ) : Measurable (high m) := (hum m).indicator (hDm m).compl
  have hlow (m : ℕ) : MemLp (low m) 2 MFT :=
    (hu m).indicator (hDm m).nullMeasurableSet
  have hhigh (m : ℕ) : MemLp (high m) 2 MFT ∧ lpNorm (high m) 2 MFT ≤ U := by
    have hh := memLp_and_lpNorm_le_of_bound (C := 1) (hhighm m).aestronglyMeasurable
      (hu m) zero_le_one (fun x ↦ by
        by_cases hx : x ∈ (D m)ᶜ
        · simp only [high, indicator_of_mem hx, one_mul, le_refl]
        · simp only [high, indicator_of_notMem hx, norm_zero, one_mul, norm_nonneg])
    exact ⟨hh.1, (by simpa only [one_mul] using hh.2 :
      lpNorm (high m) 2 MFT ≤ lpNorm (u m) 2 MFT).trans (hU m)⟩
  have hshift : Measurable shift := measurable_fst.add measurable_snd
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun m ↦ C * U * lpNorm (low m) 2 MFT + C * lpNorm (low m) 2 MFT * U)
    (fun m ↦ ?_) ?_
  · have h₁ := norm_integral_high_physical_midpoint_le hshift
      (he m) hW (hb m) (hum m) (hlowm m) (hu m) (hlow m)
    have h₂ := norm_integral_high_physical_midpoint_le hshift
      (he m) hW (hb m) (hlowm m) (hhighm m) (hlow m) (hhigh m).1
    exact (norm_add_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU m) hC) lpNorm_nonneg))
      (h₂.trans (mul_le_mul_of_nonneg_left (hhigh m).2
        (mul_nonneg hC lpNorm_nonneg))))
  · simpa only [low, mul_zero, zero_mul, add_zero] using
      (hD.const_mul (C * U)).add ((hD.const_mul C).mul_const U)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The displacement used in `graphJoinPhysicalRapidRow`, evaluated on the
extracted failure sequence. -/
@[expose] def bandDisplacement (m : ℕ) : FT → ℂ :=
  let l := S.σ m
  let Z := graphJoinPhysicalMixedMode (S.metric l) (S.drift l) (S.v l) (S.k l) δ
  Z true + Z false

/-- In Section 8.9, the displacement in the actual rapid row escapes every fixed set of unscaled
radian frequencies. -/
theorem bandDisplacement_measurable_and_free_of_bounded_frequencies
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ m i j, Measurable (S.metric (S.σ m) i j))
    (hbA : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        A * japaneseBracket ξ) :
    (∀ m, Measurable (S.bandDisplacement m)) ∧
      free_of_bounded_frequencies MFT S.bandDisplacement := by
  let w (m : ℕ) := S.v (S.σ m)
  let H (m : ℕ) := carrierScale (S.k (S.σ m)) δ
  let G (m : ℕ) := physicalCarrierAngularProfile (w m)
  let P (m : ℕ) (x : FT) := carrierP (fun r ↦ Real.smoothTransition (r - 1))
    (H m x.1) x.2
  let u (m : ℕ) (x : FT) := P m x • G m x
  let q (m : ℕ) (x : ℝ × Space × Space) :=
    graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (x.1, y))
      false x.2.1 x.2.2
  have hw (m : ℕ) := S.v_isAdjointTest (S.σ m)
  have hm (m : ℕ) : Measurable (H m) := by
    change Measurable (fun t : ℝ ↦ S.k (S.σ m) * Real.exp (-δ * t))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hvol : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hGm (m : ℕ) : Measurable (G m) :=
    ((measurable_scalarSpatialFourier (hw m).1.continuous).comp
      adjointAngularCoordinates.symm.measurable).const_smul _
  have hPm (m : ℕ) : Measurable (P m) :=
    Real.smoothTransition.continuous.measurable.comp
      ((((hm m).comp measurable_fst).mul
        ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)).sub_const 1)
  have hum (m : ℕ) : Measurable (u m) := (hPm m).smul (hGm m)
  have hqm (m : ℕ) : Measurable (q m) :=
    measurable_graph_join_metric_signed_amplitude_family
      (fun t i j y ↦ S.metric (S.σ m) i j (t, y)) (hb m) false
  have hbr (m : ℕ) : adjointBracketNorm (w m) ≤ 1 := by
    have hn : adjointBracketNorm (w m) + scalarL2Norm (scalarTimeDeriv (w m)) +
        adjointInverseScaleNorm (H m) (w m) = 1 := (S.mem (S.σ m)).2.2.2
    calc
      _ ≤ adjointBracketNorm (w m) + scalarL2Norm (scalarTimeDeriv (w m)) :=
        le_add_of_nonneg_right (scalarL2Norm_nonneg _)
      _ ≤ adjointBracketNorm (w m) + scalarL2Norm (scalarTimeDeriv (w m)) +
          adjointInverseScaleNorm (H m) (w m) :=
        le_add_of_nonneg_right (scalarL2Norm_nonneg _)
      _ = 1 := hn
  have hG₀ (m : ℕ) : MemLp (G m) 2 MFT ∧ lpNorm (G m) 2 MFT = scalarL2Norm (w m) := by
    have he := physicalCarrierAngularProfile_weight (w m) (fun _ _ ↦ 1)
    simp only [one_smul, hvol] at he
    exact ⟨he.1.mpr (hvol ▸ memLp_scalarSpatialFourier_test (hw m).1 (hw m).2.1),
      he.2.trans (hvol ▸ carrier_plancherel_lpNorm (hw m).1 (hw m).2.1)⟩
  have hG₁ (m : ℕ) : MemLp (spatialFourierWeight 1 (G m)) 2 MFT ∧
      lpNorm (spatialFourierWeight 1 (G m)) 2 MFT ≤ 1 := by
    have he := physicalCarrierAngularProfile_weight (w m) (fun _ x ↦ japaneseBracket x)
    simp only [japaneseBracket_adjointAngularFrequency, hvol] at he
    have hp := (scalarBracketFrequency_plancherel (hw m).1 (hw m).2.1).1
    have hn : lpNorm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w m) x)
        2 MFT = adjointBracketNorm (w m) := by
      rw [← hvol, ← scalarL2Norm_eq_lpNorm hp.aestronglyMeasurable]
      rfl
    have hweight : spatialFourierWeight 1 (G m) = fun x : FT ↦
        japaneseBracket x.2 • physicalCarrierAngularProfile (w m) x := by
      funext x
      rw [spatialFourierWeight, Real.rpow_one]
    rw [hweight]
    exact ⟨he.1.mpr (hvol ▸ hp), he.2.trans_le (hn.trans_le (hbr m))⟩
  have hc (m : ℕ) (x : FT) (v : ℂ) : ‖P m x • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    change ‖Real.smoothTransition _‖ * ‖v‖ ≤ ‖v‖
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hu₀ (m : ℕ) : MemLp (u m) 2 MFT ∧ lpNorm (u m) 2 MFT ≤ scalarL2Norm (w m) := by
    have ht := memLp_and_lpNorm_le_of_bound (C := 1) (hum m).aestronglyMeasurable
      (hG₀ m).1 zero_le_one (fun x ↦ by simpa only [u, one_mul] using hc m x (G m x))
    exact ⟨ht.1, (by simpa only [one_mul] using ht.2 :
      lpNorm (u m) 2 MFT ≤ lpNorm (G m) 2 MFT).trans_eq (hG₀ m).2⟩
  have hu₁ (m : ℕ) : MemLp (spatialFourierWeight 1 (u m)) 2 MFT ∧
      lpNorm (spatialFourierWeight 1 (u m)) 2 MFT ≤ 1 := by
    have hmeas : Measurable (spatialFourierWeight 1 (u m)) :=
      ((continuous_japaneseBracket_rpow 1).measurable.comp measurable_snd).smul (hum m)
    have ht := memLp_and_lpNorm_le_of_bound (C := 1) hmeas.aestronglyMeasurable
      (hG₁ m).1 zero_le_one (fun x ↦ by
        simp only [spatialFourierWeight, u, one_mul]
        rw [smul_comm (japaneseBracket x.2 ^ (1 : ℝ))]
        exact hc m x _)
    exact ⟨ht.1, (by simpa only [one_mul] using ht.2 :
      lpNorm (spatialFourierWeight 1 (u m)) 2 MFT ≤
        lpNorm (spatialFourierWeight 1 (G m)) 2 MFT).trans (hG₁ m).2⟩
  have hzero : Tendsto (fun m ↦ lpNorm (u m) 2 MFT) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun m ↦ (hu₀ m).2)
      (S.tendsto_l2.comp S.strictMono.tendsto_atTop)
  let W (z : Space) := A * (2 * japaneseBracket z)
  let C := ∫ z, W z ∂νs
  have hW : Integrable W νs := by
    convert (forcing_shift_moment (k := 1) (by decide)).const_mul (2 * A) using 1
    funext z
    simp only [W, pow_one]
    ring
  have hC : 0 ≤ C := integral_nonneg fun z ↦
    mul_nonneg hA (mul_nonneg zero_le_two (japaneseBracket_pos z).le)
  have he : S.bandDisplacement = fun m ↦ timeWeylShiftIntegral νs (q m) (u m) := by
    funext m x
    change _ = weylFourierOp νs (fun z ξ ↦ q m (x.1, z, ξ)) (fun ξ ↦ u m (x.1, ξ)) x.2
    simp only [bandDisplacement, Pi.add_apply, graphJoinPhysicalMixedMode,
      ite_true, Bool.false_eq_true, ite_false, highSignPlus, highSignMinus,
      positiveFrequencyState, smul_eq_mul, q, u, P, G, w, H]
    ring
  rw [he]
  exact ⟨fun m ↦ measurable_timeWeylShiftIntegral (hqm m) (hum m),
    free_of_bounded_frequencies_timeWeylShiftIntegral_order_one hqm hum
      (fun m ↦ .of_forall fun t ↦ .of_forall fun z ξ ↦ hbA m t z ξ)
      (fun _ ↦ hW) hC (fun _ ↦ le_rfl) (fun m ↦ (hu₀ m).1)
      (fun m ↦ (hu₁ m).1) (fun m ↦ (hu₁ m).2) hzero⟩

end GraphJoinFailureSequence

/-- In Section 8.9, the divided discarded drift term vanishes for each fixed band. The available
length in the spatial tail estimate is the reference logarithm, independently of the lower frequency
bound of the band test. -/
theorem tendsto_logBand_divided_drift_at_fixed_band
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A B δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hμ : Integrable (fun z : Space ↦ japaneseBracket z ^ (6 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ japaneseBracket z ^ (6 : ℕ)) ν)
    {h : ℕ → ℝ} (hh : ∀ m, 0 < h m) (hh₀ : Tendsto h atTop (𝓝 0))
    {s : ℕ → Set ℝ} (hs : ∀ m, MeasurableSet (s m)) (hs₀ : ∀ m, s m ⊆ Ici 0)
    {χ : ℕ → ℝ → Space → ℝ} {q d : ℕ → ℝ → Space → Space → ℂ}
    {U : ℕ → ℝ → Set Space} {u : ℕ → FT → ℂ}
    (hχ : ∀ m, Measurable (fun x : FT ↦ χ m x.1 x.2))
    (hq : ∀ m, Measurable (fun x : ℝ × Space × Space ↦ q m x.1 x.2.1 x.2.2))
    (hd : ∀ m, Measurable (fun x : ℝ × Space × Space ↦ d m x.1 x.2.1 x.2.2))
    (hum : ∀ m, Measurable (u m))
    (hu : ∀ m, MemLp (u m) 2 (((volume : Measure ℝ).restrict (s m)).prod volume))
    (hB : ∀ m, lpNorm (u m) 2 (((volume : Measure ℝ).restrict (s m)).prod volume) ≤ B) :
    let H m := carrierScale (h m) δ
    (∀ m, ∀ᵐ t ∂volume.restrict (s m),
      (∀ z, χ m t z ∈ Icc (0 : ℝ) 1) ∧
      (∀ l x, ‖q m t l x‖ ≤ Q * H m t ^ (-(1 / 100 : ℝ))) ∧
      (∀ l x, ‖d m t l x‖ ≤ A * (1 + ‖H m t • x‖)) ∧
      (∀ l x, q m t l x ≠ 0 → H m t • x ∈ U m t) ∧
      (∀ z ∈ U m t, ‖z‖ ≤ R * (1 + Real.log (1 / H m t) / a)) ∧
      (∀ z ∈ U m t, ∀ v, χ m t v ≠ 1 → c ≤ ‖z - v‖)) →
    let e m t := weylPairIntegral μ ν
      (fun p y ↦ weylComposeAmplitude (q m t)
        (fun l x ↦ ((1 - χ m t (H m t • x) : ℝ) : ℂ) * d m t l x) p.1 p.2 y)
      (fun x ↦ u m (t, x))
    Tendsto (fun m ↦ ∫ t in s m,
      (2 * (H m t)⁻¹) * (∫ x, inner ℂ (u m (t, x)) (e m t x)).re) atTop (𝓝 0) := by
  intro H hdata e
  let N m := Real.log (1 / h m)
  have hh' : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh₀, .of_forall hh⟩
  have hN : Tendsto N atTop atTop := by
    refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh')).congr ?_
    intro m
    change -Real.log (h m) = Real.log (1 / h m)
    rw [one_div, Real.log_inv]
  have hm (m : ℕ) : Measurable (H m) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  obtain ⟨C, hC, hest⟩ := exists_logBand_integrated_divided_drift_tail_le ha hc hR hQ hA hμ hν
  have hlim : Tendsto (fun m ↦ C / N m * B ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x := C)).div_atTop hN).mul_const (B ^ 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)),
    hh₀.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with m hmN hsmall
  have ht : ∀ᵐ t ∂volume.restrict (s m), 0 < H m t ∧ H m t ≤ 1 ∧
      N m ≤ Real.log (1 / H m t) ∧
      (∀ z, χ m t z ∈ Icc (0 : ℝ) 1) ∧
      (∀ l x, ‖q m t l x‖ ≤ Q * H m t ^ (-(1 / 100 : ℝ))) ∧
      (∀ l x, ‖d m t l x‖ ≤ A * (1 + ‖H m t • x‖)) ∧
      (∀ l x, q m t l x ≠ 0 → H m t • x ∈ U m t) ∧
      (∀ z ∈ U m t, ‖z‖ ≤ R * (1 + Real.log (1 / H m t) / a)) ∧
      (∀ z ∈ U m t, ∀ v, χ m t v ≠ 1 → c ≤ ‖z - v‖) := by
    filter_upwards [ae_restrict_mem (hs m), hdata m] with t ht hd
    have hpos : 0 < H m t := mul_pos (hh m) (Real.exp_pos _)
    have hle : H m t ≤ h m := (carrierScale_mem_Icc (hh m).le hδ (hs₀ m ht)).2
    exact ⟨hpos, hle.trans hsmall.le,
      Real.log_le_log (one_div_pos.mpr (hh m)) (one_div_le_one_div_of_le hpos hle), hd⟩
  have he := (hest (τ := (volume : Measure ℝ).restrict (s m)) hmN (hm m)
    (hχ m) (hq m) (hd m) (hum m) (hu m) ht).2.2
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpNorm_nonneg (hB m) 2) (div_nonneg hC hmN.le))

end NLW
