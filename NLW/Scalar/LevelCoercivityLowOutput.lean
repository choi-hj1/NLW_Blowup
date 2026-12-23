module

public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.LevelPhysicalCutoff
public import NLW.Scalar.LevelGlobal

import all NLW.Scalar.LevelPhysicalCutoff
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.Positivity

/-! # Low frequencies of the conjugated level tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" => fun (u : Space → ℂ) ↦ lpNorm u 2 volume

private theorem norm₂_indicator_le {v : Space → ℂ} (hv : MemLp v 2 volume)
    (E : Set Space) : norm₂ (E.indicator v) ≤ norm₂ v := by
  refine (lpNorm_mono_real hv.norm fun x ↦ ?_).trans_eq (lpNorm_norm hv.aestronglyMeasurable 2)
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

/-- The low Fourier output of one activated, properly supported high cutoff.
The symbol seminorms are for the unactivated symbol. The constant is uniform
in the ramp center and in the exponent used for conjugation. -/
theorem physical_level_activated_low_output_bound
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {r K₀ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K₀) (hC : 2 ≤ C₀)
    (hgap : 2 < K₀ / C₀) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      ∀ {K Δ : ℕ → ℝ}, (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p : KS → ℝ} {w : ST → ℝ} {a A : ℝ} {ext uDot U : Space → ℂ},
      ContDiff ℝ ∞ p →
      (∀ a, ∃ E : Set Space, IsCompact E ∧
        ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ E → p ((b, x), ξ) = 0) →
      (∀ z, Function.Even (fun ξ ↦ p (z, ξ))) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) →
      LevelWeylSymbolBounds S H K₀ C₀ B (n + 11) (fun ξ ↦ 1 - ext ξ)
        (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) →
      LevelScaledFrequencyBounds Sξ H B a (n + 11) p →
      let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
      let J := Finset.Icc 1 n
      MemLp (fun ξ ↦ annularTailPlus J K Δ F₀ C H ξ • (japaneseBracket ξ • u ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity J K Δ F₀ C H ξ • uDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus J K Δ F₀ C H ξ • U ξ) 2 volume →
      let v := physicalLevelLocalizedTest A (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w
      let low := (Real.exp (-F) * H⁻¹) •
        {ξ : Space | H * japaneseBracket ξ ≤ 2}.indicator
          (fun ξ ↦ weightedLevelTestFourier v (a, ξ))
      MemLp low 2 volume ∧ norm₂ low ≤ D * B * H ^ 3 *
        (annularTailX J K Δ F₀ C H u uDot + annularTailY J K Δ F₀ C H U) := by
  obtain ⟨D, hD, hweyl⟩ := physical_level_low_output_bound hS hK hC hgap n
  let E := compactFourierDecayConstant (n + 11) Sξ *
    (min (r / 2) 1)⁻¹ ^ (n + 6 + 3) * weylMomentConstant
  have hE : 0 ≤ E := by
    have hm : 0 ≤ weylMomentConstant :=
      integral_nonneg fun x ↦ zpow_nonneg (japaneseBracket_pos x).le _
    unfold E compactFourierDecayConstant
    positivity
  refine ⟨D + 2 * E, by positivity, ?_⟩
  intro H B F₀ F C hH hsmall hB hF K Δ hcap p w a A ext uDot U hp hs heven hw hwc
    hdata hb hjet u J hu hvel hsrc v low
  let W := fun x : Space ↦ (w (a, x) : ℂ)
  have hWs : ContDiff ℝ ∞ W := smooth_complexification hw |>.comp
    (contDiff_const.prodMk contDiff_id)
  have hWc : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro x hx
    exact ⟨(a, x), subset_tsupport w (fun hz ↦ hx (by simp [W, hz])), rfl⟩
  have hW₁ : Integrable W := hWs.continuous.integrable_of_hasCompactSupport hWc
  let sw := hWc.toSchwartzMap hWs
  have hW₂ : MemLp W 2 volume := by
    change MemLp (sw : Space → ℂ) 2 volume
    exact sw.memLp 2 (by norm_num) volume
  have hu₁ : Integrable u := by
    change Integrable (𝓕 W)
    rw [show W = (sw : Space → ℂ) from rfl, ← SchwartzMap.fourier_coe]
    exact (𝓕 sw).integrable
  have huM : Measurable u := (measurable_weightedLevelTestFourier hw hwc).comp measurable_prodMk_left
  have hH₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hp₁ := integrable_physicalLevelWeyl_slice hp.continuous hs
  let e := physicalLevelTruncationError r p a W
  obtain ⟨he, he₂, heN⟩ := physical_level_fourier_truncation_bound hSξ hr hH hH₁ hB
    hp.continuous.measurable hp₁ heven (m := n + 6) (by omega) a
    hWs.continuous.measurable hW₁ hW₂
    (fun z ↦ (Complex.ofRealCLM.contDiff.comp
      (hp.comp (contDiff_const.prodMk (contDiff_id.const_smul H⁻¹)))).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 * (n + 11) : ℕ) : WithTop ℕ) ≤ ⊤)))
    hjet.support hjet.jet
  let k := physicalLevelWeylKernel (levelMidpointDiagonal r) p
  let k₀ := physicalLevelWeylKernel (fun _ ↦ 1) p
  have hk : Continuous k :=
    (contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hs).continuous
  have hk₀ : Continuous k₀ := (contDiff_physicalLevelWeylKernel contDiff_const hp hs).continuous
  let action (k : KS → ℝ) (x : Space) := ∫ y, (k ((a, x), y) : ℂ) * W y
  have hact (k : KS → ℝ) (x : Space) : action k x = (physicalLevelKernelTest k w (a, x) : ℂ) := by
    simp only [action, physicalLevelKernelTest, W, ← Complex.ofReal_mul, integral_complex_ofReal]
  have hi (k : KS → ℝ) (hk : Continuous k) (x : Space) :
      Integrable (fun y ↦ (k ((a, x), y) : ℂ) * W y) := by
    simp only [W, ← Complex.ofReal_mul]
    exact (levelKernel_slice_integrable hk hw.continuous hwc a x).ofReal
  obtain ⟨hfree, hfreeF⟩ := physicalLevel_untruncated_kernelTest_fourier hk₀ hp₁ heven
    hw.continuous hwc hdata hu₁
  have hfree' : Integrable (action k₀) := hfree.congr (.of_forall fun x ↦ (hact k₀ x).symm)
  have hproper : Integrable (action k) := by
    refine (he.add hfree').congr (.of_forall fun x ↦ ?_)
    change e x + action k₀ x = action k x
    rw [show e x = action k x - action k₀ x by
      simp only [e, physicalLevelTruncationError, sub_mul]
      exact integral_sub (hi k hk x) (hi k₀ hk₀ x), sub_add_cancel]
  let θ := Real.smoothTransition ((a - (A - Real.sqrt A)) / Real.sqrt A)
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
  let q := levelWeylCutoff (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -b x ξ) u
  have hsplit (ξ : Space) : weightedLevelTestFourier v (a, ξ) = θ • (q ξ - 𝓕 e ξ) := by
    change 𝓕 (fun x ↦ (v (a, x) : ℂ)) ξ = _
    rw [show (fun x ↦ (v (a, x) : ℂ)) = θ • (W - action k) by
      funext x
      simp only [v, physicalLevelLocalizedTest, Complex.ofReal_mul, Complex.ofReal_sub,
        Pi.smul_apply, Pi.sub_apply, Complex.real_smul, hact, θ, W, k]]
    rw [fourier_real_smul]
    congr 1
    rw [show W - action k = (fun x ↦ W x - action k x) from rfl,
      fourier_physicalLevel_high_eq_untruncated_sub hW₁ hproper he (hi k hk) (hi k₀ hk₀)]
    congr 1
    rw [fourier_sub_integrable hW₁ hfree']
    change u ξ - 𝓕 (action k₀) ξ = _
    rw [show action k₀ = (fun x ↦ (physicalLevelKernelTest k₀ w (a, x) : ℂ)) from funext (hact k₀)]
    change u ξ - weightedLevelTestFourier (physicalLevelKernelTest k₀ w) (a, ξ) = _
    rw [hfreeF]
    change u ξ - (ext ξ * u ξ + weylFourierOp volume (windowSpatialFourier b) u ξ) = _
    have hneg : (fun x ξ ↦ -b x ξ) = (fun x ↦ (-1 : ℝ) • b x) := by
      funext x η
      exact (neg_one_smul ℝ (b x η)).symm
    unfold q levelWeylCutoff
    rw [hneg, weyl_window_real_smul, neg_one_smul]
    ring
  obtain ⟨hq, hqN⟩ := hweyl hH hsmall hB hF hcap hb huM hu hvel hsrc
  let L : Set Space := {ξ | H * japaneseBracket ξ ≤ 2}
  let α := Real.exp (-F) * H⁻¹
  have hα : 0 ≤ α := by positivity
  have hL : MeasurableSet L := measurableSet_le
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const
  have heL := he₂.indicator hL.nullMeasurableSet
  have hlow : low = (α * θ) • (L.indicator q - L.indicator (𝓕 e)) := by
    funext ξ
    by_cases hξ : ξ ∈ L
    · simp only [low, Pi.smul_apply, indicator_of_mem hξ, hsplit, Pi.sub_apply, mul_smul, L, α]
    · simp only [low, Pi.smul_apply, indicator_of_notMem hξ, Pi.sub_apply, sub_zero, smul_zero, L, α]
  obtain ⟨huJ, _, _, hweight⟩ := annular_tail_reweight 3 hH hsmall hF hcap hu hvel hsrc
  have hmass : norm₂ W ≤ annularTailMass u uDot U := by
    change lpNorm W 2 volume ≤ _
    have hN : lpNorm u 2 volume = lpNorm W 2 volume :=
      (memLp_fourier_and_lpNorm_eq hW₁ hW₂).2
    rw [← hN]
    have hm := lpNorm_mono_real huJ.norm (fun ξ ↦ show ‖u ξ‖ ≤ ‖japaneseBracket ξ • u ξ‖ by
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ))
    rw [lpNorm_norm huJ.aestronglyMeasurable] at hm
    exact hm.trans ((le_add_of_nonneg_right lpNorm_nonneg).trans
      (le_add_of_nonneg_right lpNorm_nonneg))
  have hcard : J.card = n := by simp [J, Nat.card_Icc]
  rw [hcard, show n + 2 + 3 = n + 5 by omega] at hweight
  have heLN : α * norm₂ (L.indicator (𝓕 e)) ≤
      (2 * E * B) * H ^ 3 * (annularTailX J K Δ F₀ C H u uDot + annularTailY J K Δ F₀ C H U) := by
    have heN' : norm₂ (𝓕 e) ≤ E * B * H ^ (n + 6) * norm₂ W :=
      heN.trans_eq (by dsimp only [E]; ring)
    calc
      _ ≤ α * (E * B * H ^ (n + 6) * annularTailMass u uDot U) :=
        mul_le_mul_of_nonneg_left ((norm₂_indicator_le he₂ L).trans
          (heN'.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))) hα
      _ = (E * B) * (Real.exp (-F) * H ^ (n + 5) * annularTailMass u uDot U) := by
        dsimp only [α]
        rw [show n + 6 = (n + 5) + 1 by omega, pow_succ]
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hweight (mul_nonneg hE hB)).trans_eq (by ring)
  rw [hlow]
  refine ⟨(hq.sub heL).const_smul _, ?_⟩
  change lpNorm ((α * θ) • (L.indicator q - L.indicator (𝓕 e))) 2 volume ≤ _
  rw [lpNorm_const_smul]
  change ‖α * θ‖ * norm₂ (L.indicator q - L.indicator (𝓕 e)) ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hα hθ.1)]
  calc
    _ ≤ α * (norm₂ (L.indicator q) + norm₂ (L.indicator (𝓕 e))) :=
      mul_le_mul (mul_le_of_le_one_right hα hθ.2) (lpNorm_sub_le hq (by norm_num))
        lpNorm_nonneg hα
    _ ≤ _ := by
      rw [mul_add]
      exact (add_le_add hqN heLN).trans_eq (by ring)


private theorem lpNorm_two_sq_eq_integral_low {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {v : X → V} (hv : AEStronglyMeasurable v μ) :
    lpNorm v 2 μ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- A real integrable density bounding the squared spatial slices controls
the joint squared norm on the restricted time tail. -/
theorem low_output_sq_norm_le_integral {a₀ : ℝ} {G : ST → ℂ} {e : ℝ → ℝ}
    (hG : Measurable G)
    (he : Integrable e (volume.restrict (Ioi a₀)))
    (hs : ∀ᵐ a ∂volume.restrict (Ioi a₀),
      MemLp (fun ξ ↦ G (a, ξ)) 2 volume ∧ norm₂ (fun ξ ↦ G (a, ξ)) ^ 2 ≤ e a) :
    MemLp G 2 (sourceTailMeasure a₀) ∧
      lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤ ∫ a in Ioi a₀, e a := by
  let μ := (volume : Measure ℝ).restrict (Ioi a₀)
  let f := fun a ↦ norm₂ (fun ξ ↦ G (a, ξ))
  have hf : Measurable f := measurable_lpNorm_slice (f := fun a ξ ↦ G (a, ξ)) hG 2
  have hsq : Integrable (fun a ↦ f a ^ 2) μ :=
    he.mono' (hf.pow_const 2).aestronglyMeasurable
      (hs.mono fun a ha ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ha.2)
  have ht : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq
  obtain ⟨hm, hn⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hG (hs.mono fun _ ha ↦ ha.1) ht
  refine ⟨hm, ?_⟩
  change lpNorm G 2 (μ.prod volume) ^ 2 ≤ _
  rw [hn, lpNorm_two_sq_eq_integral_low hf.aestronglyMeasurable]
  simp_rw [Real.norm_of_nonneg (show 0 ≤ f _ from lpNorm_nonneg)]
  exact integral_mono_ae hsq he (hs.mono fun _ ha ↦ ha.2)

private theorem scalarBracketFrequency_ge_japaneseBracket (ξ : Space) :
    japaneseBracket ξ ≤ scalarBracketFrequency ξ := by
  unfold japaneseBracket scalarBracketFrequency
  apply Real.sqrt_le_sqrt
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg ‖ξ‖)
    (one_le_pow₀ hp)) _

private theorem scalarSpatialFourier_levelCoordinateTest (v : ST → ℝ) (z : ST) :
    scalarSpatialFourier (levelCoordinateTest v) z = weightedLevelTestFourier v z := by
  rfl


/-- The low-frequency term for the actual conjugated midpoint test at any
positive level. The coefficient of the time density is fixed by the cutoff
seminorm bounds before the starting times are chosen. -/
theorem physical_level_transition_adjointLowNorm_sq_le
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {d C₀ C : ℝ} (hd : 0 < d) (hC₀ : 2 ≤ C₀)
    {K width B : ℕ → ℝ} (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / C₀) (hB : ∀ n, 0 ≤ B n) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ {h δ γ a₀ c R : ℝ} {A t : ℕ → ℝ} {T : Set ℝ} {x₀ : Space}
        {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ} {U : ST → ℂ},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ δ → 0 ≤ a₀ →
      (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      ∀ hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      IsCompact T → T ⊆ Ioi a₀ →
      (∀ i k, ContDiff ℝ ∞ (g i k)) → 0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      ∀ j > 0,
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hstart
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let V := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) C (H a) (W a) (V a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) C (H a) (fun ξ ↦ U (a, ξ))
      let E := {a | j ≤ N a}
      let lo := levelTransitionLo K width
      let hi := levelTransitionHi K width
      let f := smoothLevel γ (δ / 32) A t j
      let v := physicalLevelCutoffDifference d H g lo hi A j w
      let u := levelCoordinateTest (physicalLevelWeightedTest f v)
      (∀ a ∈ Ioi a₀, j ≤ N a → ∀ i < N a, ∃ ext : Space → ℂ,
        let p := physicalLevelMetricComplement H g (lo i) (hi i)
        LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) ∧
        LevelWeylSymbolBounds S (H a) (K i) C₀ (B (N a)) (N a + 11)
          (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) ∧
        LevelScaledFrequencyBounds Sξ (H a) (B (N a)) a (N a + 11) p) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), j ≤ N a →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) C (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) C (H a) ξ • V a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) C (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) →
      MemLp Y 2 (volume.restrict (Ioi a₀)) →
      (∀ a ∉ T, ∀ ξ, U (a, ξ) = 0) →
      adjointLowNorm H u ^ 2 ≤
        ∫ a in E, D (N a) * H a ^ 6 * (X a ^ 2 + Y a ^ 2) ∂volume.restrict (Ioi a₀) := by
  choose M hM hcut using fun (n i : ℕ) ↦
    physical_level_activated_low_output_bound hS hSξ hd (hK i) hC₀ (hsep i) n
  let L := fun n ↦ 2 * (∑ i ∈ Finset.range n, M n i) * B n
  let D := fun n ↦ 2 * L n ^ 2
  refine ⟨D, fun n ↦ by dsimp only [D]; positivity, ?_⟩
  intro h δ γ a₀ c R A t T x₀ g w U hh hh₁ hδ ha₀ hA ht hgap hstart
    hT hTime hg hc hEll hw hwc hws j hj H N J K' Δ W V X Y E lo hi f v u
    hdata hweights hX hY hUtime
  let μ := (volume : Measure ℝ).restrict (Ioi a₀)
  let G := fun z : ST ↦
    (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      scalarSpatialFourier u z
  let density := fun a ↦ D (N a) * H a ^ 6 * (X a ^ 2 + Y a ^ 2)
  have hEm : MeasurableSet E :=
    measurableSet_le measurable_const (monotone_delayedLevelCount hstart).measurable
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hscale (a : ℝ) (ha : a ∈ Ioi a₀) : H a ≤ Real.exp (-1) := by
    have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
    change h * Real.exp (-δ * a) ≤ _
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ ha')))).trans hh₁
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    (levelTransition_bounds (hK i) (hwid i)).2.1.trans (levelTransition_bounds (hK i) (hwid i)).2.2.1
  obtain ⟨hs, hsc, hsup⟩ := physicalLevelWeightedTest_cutoffDifference_test hd hT hHs hHp hg hc
    hEll hlo hhi (contDiff_smoothLevel γ (δ / 32) A t j) hw hwc hws j
  let test := physicalLevelWeightedTest f v
  have hFm : Measurable (weightedLevelTestFourier test) := measurable_weightedLevelTestFourier hs hsc
  have hbr : Continuous (scalarBracketFrequency (n := 3)) := by
    unfold scalarBracketFrequency
    exact (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hG : Measurable G := by
    simp only [G, u, scalarSpatialFourier_levelCoordinateTest]
    exact (Measurable.ite (measurableSet_le ((hHs.continuous.measurable.comp measurable_fst).mul
      (hbr.measurable.comp measurable_snd)) measurable_const)
      (hHs.continuous.measurable.comp measurable_fst).inv measurable_const).smul hFm
  have hzero (a : ℝ) (ha : a ∉ Ioi a₀) (ξ : Space) : G (a, ξ) = 0 := by
    have hwz (x : Space) : test (a, x) = 0 := by
      by_contra hx
      exact ha (hTime (hsup (subset_tsupport _ hx)).1)
    change (if _ then _ else _) • scalarSpatialFourier u (a, ξ) = 0
    rw [show scalarSpatialFourier u (a, ξ) = 0 by
      rw [scalarSpatialFourier_levelCoordinateTest]
      change 𝓕 (fun x ↦ (test (a, x) : ℂ)) ξ = 0
      rw [show (fun x ↦ (test (a, x) : ℂ)) = 0 from
        funext fun x ↦ Complex.ofReal_eq_zero.mpr (hwz x)]
      simp [Real.fourier_eq]]
    exact smul_zero _
  have hbefore (a : ℝ) (i : ℕ) (hi : N a ≤ i) : a < A i - Real.sqrt (A i) := by
    apply lt_of_not_ge
    intro ha
    have hm := (mem_sourceActiveLevels (hB := hstart) (i := i)).mpr ha
    rw [sourceActiveLevels_eq_range hstart (monotone_smoothStageStart ht hgap),
      Finset.mem_range] at hm
    exact (not_lt_of_ge hi) hm
  let vi := fun i ↦ physicalLevelLocalizedTest (A i) (levelPhysicalCutoffKernels d H g lo hi i) w
  have hvzero (a : ℝ) (i : ℕ) (hi : N a ≤ i) (x : Space) : vi i (a, x) = 0 := by
    have hp : 0 < Real.sqrt (A i) := Real.sqrt_pos.mpr (by linarith [hA i])
    simp only [vi, physicalLevelLocalizedTest, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbefore a i hi).le) hp.le), zero_mul]
  have hvdef : v = vi (j - 1) - vi j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rfl
  have hpre (a : ℝ) (ha : ¬ j ≤ N a) (ξ : Space) : G (a, ξ) = 0 := by
    have htest (x : Space) : test (a, x) = 0 := by
      simp only [test, physicalLevelWeightedTest, hvdef, Pi.sub_apply,
        hvzero a (j - 1) (by omega) x, hvzero a j (by omega) x, sub_self, mul_zero]
    change (if _ then _ else _) • scalarSpatialFourier u (a, ξ) = 0
    rw [show scalarSpatialFourier u (a, ξ) = 0 by
      rw [scalarSpatialFourier_levelCoordinateTest]
      change 𝓕 (fun x ↦ (test (a, x) : ℂ)) ξ = 0
      rw [show (fun x ↦ (test (a, x) : ℂ)) = 0 from
        funext fun x ↦ Complex.ofReal_eq_zero.mpr (htest x)]
      simp [Real.fourier_eq]]
    exact smul_zero _
  have hpair := (physicalLevelTransition_conjugation_testPairs (B := fun _ _ ↦ 0)
    (V := fun _ ↦ 0) (b := 0) (γ := γ) (δ := δ) (a₀ := a₀) (A := A) (t := t)
    hd hT hHs hHp (fun _ ↦ contDiff_const) hg hc hEll hK hwid hδ hw hwc hws j).2.1
  have hfield (a : ℝ) (ξ : Space) : weightedLevelTestFourier test (a, ξ) =
      Real.exp (-f a) •
        (weightedLevelTestFourier (vi (j - 1)) (a, ξ) - weightedLevelTestFourier (vi j) (a, ξ)) := by
    have he := congrArg WithLp.fst (hpair (a, ξ))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change Real.exp (-f a) • (japaneseBracket ξ • weightedLevelTestFourier (vi k) (a, ξ) -
      japaneseBracket ξ • weightedLevelTestFourier (vi (k + 1)) (a, ξ)) =
      japaneseBracket ξ • weightedLevelTestFourier test (a, ξ) at he
    rw [← smul_sub, smul_comm (Real.exp (-f a))] at he
    exact ((smul_right_injective ℂ (japaneseBracket_pos ξ).ne') he).symm
  have hslice : ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ G (a, ξ)) 2 volume ∧
        norm₂ (fun ξ ↦ G (a, ξ)) ^ 2 ≤ E.indicator density a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hweights]
      with a ha hwa
    by_cases hjN : j ≤ N a
    · obtain ⟨hWa, hVa, hUa⟩ := hwa hjN
      have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
      have hsmall := hscale a ha
      have hbase : γ * a ≤ f a := by
        unfold f smoothLevel
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ (by norm_num))
          (Finset.sum_nonneg fun i _ ↦ levelActivation_nonneg (ht i) _))
      have hcap (l : ℕ) : Δ a l ≤ Real.log (H a)⁻¹ / 32 :=
        (smoothStageIncrement_bounds (ht (l - 1)) (by linarith [hA (l - 1)]) hh
          (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))) hδ ha').2.2
      let I : Set Space := {ξ | H a * japaneseBracket ξ ≤ 2}
      let Q : Set Space := {ξ | H a * scalarBracketFrequency ξ ≤ 2}
      let Z := fun i ↦ (Real.exp (-f a) * (H a)⁻¹) •
        I.indicator (fun ξ ↦ weightedLevelTestFourier (vi i) (a, ξ))
      let Msum := ∑ i ∈ Finset.range (N a), M (N a) i
      have hMsum : 0 ≤ Msum := Finset.sum_nonneg fun i _ ↦ hM _ i
      have hXY : 0 ≤ X a + Y a := add_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
      have hZ (i : ℕ) : MemLp (Z i) 2 volume ∧
          norm₂ (Z i) ≤ Msum * B (N a) * H a ^ 3 * (X a + Y a) := by
        by_cases hiN : i < N a
        · obtain ⟨ext, hfData, hsData, hjet⟩ := hdata a ha hjN i hiN
          obtain ⟨hm, hn⟩ := hcut (N a) i (hHp a) hsmall (hB _) hbase (fun l _ ↦ hcap l)
            (contDiff_physicalLevelMetricComplement hHs hg (lo i) (hi i))
            (physicalLevelMetricComplement_local_support hHs.continuous hHp hc hEll (hlo i) (hhi i))
            (physicalLevelMetricComplement_even H g (lo i) (hi i)) hw hwc hfData hsData hjet
            hWa hVa hUa
          have hiSum : M (N a) i ≤ Msum :=
            Finset.single_le_sum (f := M (N a)) (fun l _ ↦ hM _ l) (Finset.mem_range.mpr hiN)
          refine ⟨hm, hn.trans ?_⟩
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiSum (hB _))
              (pow_nonneg (hHp a).le _)) hXY
        · have hz (ξ : Space) : weightedLevelTestFourier (vi i) (a, ξ) = 0 := by
            change 𝓕 (fun x ↦ (vi i (a, x) : ℂ)) ξ = 0
            rw [show (fun x ↦ (vi i (a, x) : ℂ)) = 0 from
              funext fun x ↦ Complex.ofReal_eq_zero.mpr (hvzero a i (not_lt.mp hiN) x)]
            simp [Real.fourier_eq]
          have hZzero : Z i = 0 := by
            simp only [Z, hz, indicator_zero]
            exact smul_zero _
          rw [hZzero]
          exact ⟨MemLp.zero, (lpNorm_zero _ _).trans_le
            (mul_nonneg (mul_nonneg (mul_nonneg hMsum (hB _)) (pow_nonneg (hHp a).le _)) hXY)⟩
      obtain ⟨h₁, hn₁⟩ := hZ (j - 1)
      obtain ⟨h₂, hn₂⟩ := hZ j
      have hQ : MeasurableSet Q :=
        measurableSet_le (measurable_const.mul hbr.measurable) measurable_const
      have hQI : Q ⊆ I := fun ξ hξ ↦
        (mul_le_mul_of_nonneg_left (scalarBracketFrequency_ge_japaneseBracket ξ) (hHp a).le).trans hξ
      have hGQ : (fun ξ ↦ G (a, ξ)) = Q.indicator (Z (j - 1) - Z j) := by
        funext ξ
        by_cases hξ : ξ ∈ Q
        · have hI := hQI hξ
          simp only [G, u, scalarSpatialFourier_levelCoordinateTest, show H a *
            scalarBracketFrequency ξ ≤ 2 from hξ, ite_eq_left, indicator_of_mem hξ,
            Pi.sub_apply, Z, Pi.smul_apply, indicator_of_mem hI, hfield, test,
            ← smul_sub, smul_smul, mul_comm (H a)⁻¹]
        · simp only [G, show ¬ H a * scalarBracketFrequency ξ ≤ 2 from hξ,
            ite_false, zero_smul, indicator_of_notMem hξ]
      rw [hGQ, indicator_of_mem (show a ∈ E from hjN)]
      refine ⟨(h₁.sub h₂).indicator hQ.nullMeasurableSet, ?_⟩
      have hn : norm₂ (Q.indicator (Z (j - 1) - Z j)) ≤ L (N a) * H a ^ 3 * (X a + Y a) := by
        calc
          _ ≤ norm₂ (Z (j - 1)) + norm₂ (Z j) :=
            (norm₂_indicator_le (h₁.sub h₂) Q).trans (lpNorm_sub_le h₁ (by norm_num))
          _ ≤ _ := (add_le_add hn₁ hn₂).trans_eq (by dsimp only [Msum, L]; ring)
      calc
        _ ≤ (L (N a) * H a ^ 3 * (X a + Y a)) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg hn 2
        _ ≤ density a := by
          have hxy : (X a + Y a) ^ 2 ≤ 2 * (X a ^ 2 + Y a ^ 2) := by
            nlinarith only [sq_nonneg (X a - Y a)]
          calc
            _ = (L (N a) * H a ^ 3) ^ 2 * (X a + Y a) ^ 2 := by ring
            _ ≤ (L (N a) * H a ^ 3) ^ 2 * (2 * (X a ^ 2 + Y a ^ 2)) :=
              mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
            _ = density a := by dsimp only [density, D]; ring
    · have heq : (fun ξ ↦ G (a, ξ)) = 0 := funext (hpre a hjN)
      rw [heq, indicator_of_notMem (show a ∉ E from hjN)]
      simp
  have hXzero (a : ℝ) (ha : a ∉ T) : X a = 0 := by
    have hwa : a ∉ Prod.fst '' tsupport w := by
      rintro ⟨z, hz, rfl⟩
      exact ha (hws hz).1
    have hva : a ∉ Prod.fst '' tsupport (physicalLevelTimeDerivative w) :=
      fun hx ↦ hwa (image_mono (physicalLevelTimeDerivative_test hw).2 hx)
    have hw' (ξ : Space) : W a ξ = 0 := weightedLevelTestFourier_eq_zero_of_time hwa
    have hv' (ξ : Space) : V a ξ = 0 := weightedLevelTestFourier_eq_zero_of_time hva
    simp only [X, annularTailX, hw', hv', smul_zero, lpNorm_fun_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, Real.sqrt_zero]
  have hYzero (a : ℝ) (ha : a ∉ T) : Y a = 0 := by
    simp only [Y, annularTailY, hUtime a ha, smul_zero, lpNorm_fun_zero]
  obtain ⟨b, hb⟩ := hT.bddAbove
  let Bmax := ∑ i ∈ Finset.range (N b + 1), D i
  have hD₀ (n : ℕ) : 0 ≤ D n := by dsimp only [D]; positivity
  have hDmax (a : ℝ) (ha : a ∈ T) : D (N a) ≤ Bmax := by
    have hn := monotone_delayedLevelCount hstart (hb ha)
    exact Finset.single_le_sum (f := D) (fun i _ ↦ hD₀ i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun i _ ↦ hD₀ i
  have hsquares : Integrable (fun a ↦ X a ^ 2 + Y a ^ 2) μ :=
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX).add
      ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).1 hY)
  have hcoeff : Measurable (fun a ↦ D (N a) * H a ^ 6) :=
    ((measurable_of_countable D).comp (monotone_delayedLevelCount hstart).measurable).mul
      (hHs.continuous.measurable.pow_const 6)
  have hdensity : Integrable density μ := by
    refine (hsquares.const_mul Bmax).mono'
      (hcoeff.aestronglyMeasurable.mul hsquares.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
    have hsum : 0 ≤ X a ^ 2 + Y a ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    change ‖density a‖ ≤ Bmax * (X a ^ 2 + Y a ^ 2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hD₀ _) (pow_nonneg (hHp a).le _)) hsum)]
    by_cases haT : a ∈ T
    · have hs : H a ≤ 1 := (hscale a ha).trans (Real.exp_le_one_iff.mpr (by norm_num))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hD₀ _) (pow_le_one₀ (hHp a).le hs)).trans (hDmax a haT)) hsum
    · simp only [hXzero a haT, hYzero a haT, zero_pow (by decide : 2 ≠ 0),
        add_zero, mul_zero, le_refl]
  have hden : Integrable (E.indicator density) μ := hdensity.indicator hEm
  obtain ⟨hmem, hnorm⟩ := low_output_sq_norm_le_integral hG hden hslice
  have hmeasure : sourceTailMeasure a₀ = (volume : Measure ST).restrict (Ioi a₀ ×ˢ univ) := by
    rw [sourceTailMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hfull : adjointLowNorm H u ^ 2 = lpNorm G 2 (sourceTailMeasure a₀) ^ 2 := by
    rw [lpNorm_two_sq_eq_integral_low hmem.aestronglyMeasurable, hmeasure]
    change Real.sqrt (∫ z, ‖G z‖ ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hzero z.1 (fun h ↦ hz ⟨h, mem_univ _⟩) z.2, norm_zero, zero_pow (by decide)]
  rw [hfull]
  exact hnorm.trans_eq (integral_indicator hEm)

end NLW
