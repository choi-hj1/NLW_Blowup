module

public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.LevelCutoffSymbol
public import Mathlib.Analysis.CStarAlgebra.Matrix

import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.FourierField
import NLW.Scalar.ThresholdMonotone
import NLW.Scalar.WindowFourierDecay
import Mathlib.Tactic.Ring

/-! # Scheduled bad output of the physical midpoint tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" => fun {E : Type} [NormedAddCommGroup E] (f : Space → E) ↦
  lpNorm f 2 volume

private theorem compact_fourier_bound {S : Set Space} (hS : IsCompact S)
    {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ S)
    {L : ℝ} (hL : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ L) (ξ : Space) :
    ‖𝓕 f ξ‖ ≤ compactFourierDecayConstant 2 S * L * japaneseBracket ξ ^ (-4 : ℤ) := by
  simpa only [Nat.reduceMul, Nat.cast_ofNat] using
    norm_fourier_le_compact_derivative_bound (n := 2) hS (hf.of_le (by simp)) hs hL ξ

private theorem compact_fourier_integrable {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (𝓕 f) := by
  have hcont := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).continuous₂
    (hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
  choose B hB using fun k : ℕ ↦ (hs.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by simp : (k : ℕ∞ω) ≤ ∞))
  let L := ∑ k ∈ Finset.range 5, max 0 (B k)
  have hL (k : ℕ) (hk : k ≤ 4) (x : Space) : ‖iteratedFDeriv ℝ k f x‖ ≤ L :=
    ((hB k x).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_left (0 : ℝ) (B i))
        (Finset.mem_range.mpr (by omega)))
  exact (integrable_japaneseBracket_neg_four.const_mul (compactFourierDecayConstant 2
    (tsupport f) * L)).mono' hcont.aestronglyMeasurable
      (.of_forall (compact_fourier_bound hs hf Subset.rfl hL))

private theorem slice_smooth_compact {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : Space ↦ (w (a, x) : ℂ)) ∧
      HasCompactSupport (fun x : Space ↦ (w (a, x) : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (hw.comp (contDiff_const.prodMk contDiff_id)), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
  intro x hx
  exact ⟨(a, x), subset_tsupport w (fun h ↦ hx (by simp only [h, Complex.ofReal_zero])), rfl⟩

private theorem norm_multilinear_le_of_unit {k : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Space) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖f v‖ ≤ B) :
    ‖f‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    rw [f.map_coord_zero i hi, norm_zero]
    positivity
  push Not at hv
  let u := fun i ↦ ‖v i‖⁻¹ • v i
  have huv (i : Fin k) : ‖v i‖ • u i = v i := by
    simp [u, smul_smul, norm_ne_zero_iff.mpr (hv i)]
  have hu (i : Fin k) : ‖u i‖ ≤ 1 := by
    simp [u, norm_smul, norm_ne_zero_iff.mpr (hv i)]
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    ‖f v‖ = ‖f (fun i ↦ ‖v i‖ • u i)‖ := by rw [show (fun i ↦ ‖v i‖ • u i) = v from funext huv]
    _ = (∏ i, ‖v i‖) * ‖f u‖ := by
      change ‖f.toMultilinearMap (fun i ↦ ‖v i‖ • u i)‖ = _
      rw [f.toMultilinearMap.map_smul_univ (fun i ↦ ‖v i‖) u]
      simp only [RingHom.id_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hprod]
      rfl
    _ ≤ B * ∏ i, ‖v i‖ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (h u hu) hprod

private theorem spatial_slice_jet {f : Space × Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x ξ : Space) (v : Fin k → Space) :
    iteratedFDeriv ℝ k (fun y ↦ f (y, ξ)) x v =
      levelSymbolMixedJet f k x ξ (fun _ ↦ true) v := by
  let L : Space →L[ℝ] Space × Space := (ContinuousLinearMap.id ℝ Space).prod 0
  let F := fun q : Space × Space ↦ f ((0, ξ) + q)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y ↦ f (y, ξ)) = F ∘ L := by
    funext y
    simp [F, L]
  rw [he, L.iteratedFDeriv_comp_right hF x (by simp)]
  dsimp only [F]
  rw [iteratedFDeriv_comp_add_left]
  simp [L, levelSymbolMixedJet]

private theorem frequency_slice_jet {f : Space × Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x ξ : Space) (v : Fin k → Space) :
    iteratedFDeriv ℝ k (fun η ↦ f (x, η)) ξ v =
      levelSymbolMixedJet f k x ξ (fun _ ↦ false) v := by
  let L : Space →L[ℝ] Space × Space := (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
  let F := fun q : Space × Space ↦ f ((x, 0) + q)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun η ↦ f (x, η)) = F ∘ L := by
    funext η
    simp [F, L]
  rw [he, L.iteratedFDeriv_comp_right hF ξ (by simp)]
  dsimp only [F]
  rw [iteratedFDeriv_comp_add_left]
  simp [L, levelSymbolMixedJet]

/-- The Euclidean endomorphism of the physical metric in the cutoff. -/
@[expose] def levelScheduleMetric (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (x : Space) :
    LevelMetric :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of fun i j ↦ g i j (a, x))

/-- The cutoff endomorphism has the same quadratic form as the coordinate metric. -/
theorem levelScheduleMetric_sq (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (x ξ : Space) :
    levelMetricSq (levelScheduleMetric g a x) ξ = ∑ i, ∑ j, g i j (a, x) * ξ i * ξ j := by
  rw [levelMetricSq, levelScheduleMetric, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem physicalLevelMetricComplement_eq_levelLowPhysicalSymbol
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi h δ a : ℝ) (x ξ : Space) :
    physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi ((a, x), ξ) =
      levelLowPhysicalSymbol (lo ^ 2) (hi ^ 2) h δ (levelScheduleMetric g) a x ξ := by
  simp only [physicalLevelMetricComplement, levelLowPhysicalSymbol, levelLowCutoffSymbol,
    levelLowProfile, levelScheduleMetric_sq, PiLp.smul_apply, smul_eq_mul]
  congr 4
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold levelSymbolScale sourceScheduleScale
  ring

/-- A cutoff symbol or its time derivative at fixed physical covector. -/
@[expose] def scheduleSymbolJet (p : KS → ℝ) (velocity : Bool) : KS → ℝ :=
  if velocity then levelMidpointTimeDerivative p else p

private theorem smooth_scheduleSymbolJet {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (v : Bool) : ContDiff ℝ ∞ (scheduleSymbolJet p v) := by
  cases v
  · exact hp
  · exact contDiff_levelMidpointTimeDerivative hp

private theorem schedule_symbol_jet_eq
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi h δ a : ℝ) (x ξ : Space) (v : Bool) :
    scheduleSymbolJet (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi) v
        ((a, x), ξ) =
      iteratedDeriv ((if v then 1 else 0 : Fin 3) : ℕ)
        (fun t ↦ levelLowPhysicalSymbol (lo ^ 2) (hi ^ 2) h δ (levelScheduleMetric g) t x ξ) a := by
  cases v
  · exact physicalLevelMetricComplement_eq_levelLowPhysicalSymbol g lo hi h δ a x ξ
  · simp only [scheduleSymbolJet, ite_true, Fin.val_one, iteratedDeriv_one,
      levelMidpointTimeDerivative]
    congr 1
    exact funext fun t ↦ physicalLevelMetricComplement_eq_levelLowPhysicalSymbol g lo hi h δ t x ξ

private theorem schedule_scale_smooth (h δ : ℝ) : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem sqrt_pow_le_inv_zpow {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    {k d : ℕ} (hk : k ≤ 2 * d) :
    1 / Real.sqrt H ^ k ≤ H ^ (-(d : ℤ)) := by
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hs₁ : Real.sqrt H ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH₁⟩
  rw [zpow_neg, zpow_natCast, one_div]
  apply inv_anti₀ (pow_pos hH _)
  calc
    H ^ d = Real.sqrt H ^ (2 * d) := by rw [pow_mul, Real.sq_sqrt hH.le]
    _ ≤ Real.sqrt H ^ k := pow_le_pow_of_le_one hs.le hs₁ hk

/-- For a fixed cutoff and derivative order, the raw symbol and its fixed-frequency time
derivative have uniform spatial and scaled covector derivative bounds. -/
theorem exists_physical_level_schedule_jet_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hRad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D) (δ : ℝ) (d : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (h a : ℝ) (_hh : 0 < h) (_hsmall : sourceScheduleScale h δ a ≤ 1),
      let B := levelScheduleMetric g
      let H := sourceScheduleScale h δ a
      let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
      (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B a x) ξ) →
      ContDiff ℝ ∞ b →
      (∀ k ≤ 2 * d, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ D ^ k * D / Real.sqrt H ^ k) →
      ∀ v : Bool,
        let p := scheduleSymbolJet
          (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi) v
        LevelScaledFrequencyBounds (Metric.closedBall 0 R) H E a d p ∧
          ∀ k ≤ 2 * d, ∀ x ξ,
            ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤ E * H ^ (-(d : ℤ)) := by
  have hlu : lo ^ 2 < hi ^ 2 := pow_lt_pow_left₀ hhi hlo (by decide)
  choose M hM hjet using fun (k : ℕ) (v : Bool) ↦
    exists_norm_mixed_levelLowPhysicalSymbol_le hlu hc hR hRad hD δ k
      (if v then 1 else 0)
  let E := ∑ k ∈ Finset.range (2 * d + 1), (M k false + M k true)
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ ↦ add_nonneg (hM k _) (hM k _)
  have hME (k : ℕ) (hk : k ≤ 2 * d) (v : Bool) : M k v ≤ E := by
    apply le_trans _ (Finset.single_le_sum (fun j _ ↦ add_nonneg (hM j _) (hM j _))
      (Finset.mem_range.mpr (by omega : k < 2 * d + 1)))
    cases v
    · exact le_add_of_nonneg_right (hM k true)
    · exact le_add_of_nonneg_left (hM k false)
  refine ⟨E, hE, ?_⟩
  intro g hg h a hh hsmall B H b htime hell hb hbounds v p
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hp := smooth_scheduleSymbolJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) v
  let f := fun q : Space × Space ↦ p ((a, q.1), H⁻¹ • q.2)
  have hf : ContDiff ℝ ∞ f :=
    hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  have hm (k : ℕ) (hk : k ≤ 2 * d) (x ξ : Space) (s : Fin k → Bool) (w : Fin k → Space)
      (hw : ∀ j, ‖w j‖ ≤ 1) :
      ‖levelSymbolMixedJet f k x ξ s w‖ ≤
        M k v / Real.sqrt H ^ (Finset.univ.filter (fun i ↦ s i = true)).card := by
    have he : f = fun q ↦ iteratedDeriv ((if v then 1 else 0 : Fin 3) : ℕ)
        (fun t ↦ levelLowPhysicalSymbol (lo ^ 2) (hi ^ 2) h δ B t q.1 (H⁻¹ • q.2)) a :=
      funext fun q ↦ schedule_symbol_jet_eq g lo hi h δ a q.1 (H⁻¹ • q.2) v
    rw [he]
    exact hjet k v B h a hh htime hell hb (fun j hj ↦ hbounds j (hj.trans hk)) x ξ s w hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    have he : p ((a, x), H⁻¹ • ξ) =
        levelLowSymbolTimeJet (lo ^ 2) (hi ^ 2)
          (fun j : Fin 3 ↦ levelMetricTimeJet δ (fun t ↦ B t x) j a)
          (if v then 1 else 0) ξ := by
      rw [show p = scheduleSymbolJet _ v from rfl, schedule_symbol_jet_eq, iteratedDeriv_levelLowPhysicalSymbol _ _ _ _ _ _ _ (htime x)]
      change levelLowSymbolTimeJet _ _ _ _ (H • (H⁻¹ • ξ)) = _
      rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    have hj := tsupport_levelLowSymbolTimeJet_subset hlu hc hR hRad (fun j ↦ levelMetricTimeJet δ (fun t ↦ B t x) j a)
      (fun z ↦ by simpa only [levelMetricTimeJet, ite_true] using hell x z) (if v then 1 else 0)
    apply hj
    apply subset_tsupport
    exact fun hz ↦ hξ (by simp only [he, hz, Complex.ofReal_zero])
  · intro k hk x ξ
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ fun η ↦ f (x, η)) ξ‖ ≤ E
    have hfs : ContDiff ℝ ∞ (fun η ↦ f (x, η)) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hfs.contDiffAt (by simp)]
    apply (norm_multilinear_le_of_unit _ (hM k v) ?_).trans (hME k hk v)
    intro w hw
    rw [frequency_slice_jet hf]
    simpa using hm k hk x ξ (fun _ ↦ false) w hw
  · intro k hk x ξ
    have he : (fun y ↦ p ((a, y), ξ)) = fun y ↦ f (y, H • ξ) := by
      funext y
      simp only [f, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ fun y ↦ p ((a, y), ξ)) x‖ ≤ _
    have hfs : ContDiff ℝ ∞ (fun y ↦ f (y, H • ξ)) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    rw [he, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hfs.contDiffAt (by simp)]
    apply (norm_multilinear_le_of_unit _ (div_nonneg (hM k v) (pow_nonneg (Real.sqrt_nonneg H) k)) ?_).trans
    · calc
        _ ≤ M k v * H ^ (-(d : ℤ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (sqrt_pow_le_inv_zpow hH hsmall hk) (hM k v)
        _ ≤ E * H ^ (-(d : ℤ)) := mul_le_mul_of_nonneg_right (hME k hk v) (zpow_nonneg hH.le _)
    · intro w hw
      rw [spatial_slice_jet hf]
      simpa using hm k hk x (H • ξ) (fun _ ↦ true) w hw

private theorem continuous_fourier_of_integrable {f : Space → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).continuous₂ hf

/-- Compact frequency decay yields the integrability of the inverse kernel of the
spatial remainder and the Fourier inversion data of the exterior slice. -/
theorem levelMidpointFourierData_of_compact_symbols {S F : Set Space}
    (hS : IsCompact S) (hF : IsCompact F)
    {ext : Space → ℂ} {b : Space → Space → ℂ}
    (he : ContDiff ℝ ∞ ext) (heF : tsupport ext ⊆ F)
    (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hbF : ∀ x, tsupport (b x) ⊆ F)
    (hbS : ∀ x ∉ S, ∀ ξ, b x ξ = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hjet : ∀ k ≤ 4, ∀ x ξ, ‖iteratedFDeriv ℝ k (b x) ξ‖ ≤ L) :
    LevelMidpointFourierData ext b := by
  have hec := hF.of_isClosed_subset (isClosed_tsupport ext) heF
  have hbc (x : Space) : ContDiff ℝ ∞ (b x) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hk : Measurable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2) := by
    simp_rw [Real.fourierInv_eq']
    have hc : Continuous (fun p : Space × Space ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I)) := by fun_prop
    have hphase : Measurable (fun p : (Space × Space) × Space ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1.2) * Complex.I)) :=
      hc.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
    have hd : Measurable (fun p : (Space × Space) × Space ↦ b p.1.1 p.2) :=
      hb.continuous.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (hphase.smul hd).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨he.continuous, he.continuous.integrable_of_hasCompactSupport hec,
    compact_fourier_integrable he hec, fun x ↦ (hbc x).continuous,
    fun x ↦ compact_fourier_integrable (hbc x)
      (hF.of_isClosed_subset (isClosed_tsupport _) (hbF x)), hk, ?_⟩
  let D := compactFourierDecayConstant 2 F * L
  have hD : 0 ≤ D := by unfold D compactFourierDecayConstant; positivity
  let G := fun ξ : Space ↦ D * japaneseBracket ξ ^ (-4 : ℤ)
  have hG : Integrable G := integrable_japaneseBracket_neg_four.const_mul D
  have hI : Integrable (S.indicator (fun _ : Space ↦ (1 : ℝ))) :=
    (integrable_indicator_iff hS.measurableSet).2
      (integrableOn_const hS.measure_ne_top)
  refine (hI.mul_prod hG).mono' hk.aestronglyMeasurable (.of_forall ?_)
  intro q
  by_cases hq : q.1 ∈ S
  · rw [indicator_of_mem hq, one_mul, Real.fourierInv_eq_fourier_neg]
    simpa only [G, D, japaneseBracket, norm_neg] using
      compact_fourier_bound hF (hbc q.1) (hbF q.1) (fun k hk ↦ hjet k hk q.1) (-q.2)
  · rw [indicator_of_notMem hq, zero_mul, show b q.1 = 0 from funext (hbS q.1 hq)]
    simp [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]

private theorem weyl_input_integrable {S : Set Space} (hS : IsCompact S)
    {b : Space → Space → ℂ} (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hs : ∀ η, tsupport (fun x ↦ b x η) ⊆ S)
    {L : ℝ} (hL : 0 ≤ L)
    (hjet : ∀ k ≤ 4, ∀ x η, ‖iteratedFDeriv ℝ k (fun y ↦ b y η) x‖ ≤ L)
    {f : Space → ℂ} (hf : Integrable f) (ξ : Space) :
    Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * (𝓕 f) (ξ - z)) := by
  have hz : Measurable (fun z : Space ↦ ξ - (1 / 2 : ℝ) • z) :=
    (continuous_const.sub (continuous_const_smul _)).measurable
  have hm := (measurable_window_spatial_fourier hb.continuous.measurable).comp
    (measurable_id.prodMk hz)
  have hu : Measurable (fun z : Space ↦ (𝓕 f) (ξ - z)) :=
    (continuous_fourier_of_integrable hf).measurable.comp
    (measurable_const.sub measurable_id)
  let D := compactFourierDecayConstant 2 S * L
  have hD : 0 ≤ D := by unfold D compactFourierDecayConstant; positivity
  let V := ∫ x, ‖f x‖
  refine (integrable_japaneseBracket_neg_four.const_mul (D * V)).mono'
    (hm.mul hu).aestronglyMeasurable (.of_forall ?_)
  intro z
  let η := ξ - (1 / 2 : ℝ) • z
  have h := compact_fourier_bound hS (hb.comp (contDiff_id.prodMk contDiff_const))
    (hs η) (fun k hk x ↦ hjet k hk x η) z
  change ‖𝓕 (fun x ↦ b x η) z * (𝓕 f) (ξ - z)‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul h (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
    (mul_nonneg hD (zpow_nonneg (japaneseBracket_pos _).le _))).trans_eq (by dsimp [V, D]; ring)

private theorem cutoff_transition_geometry {K width : ℕ → ℝ} {i : ℕ} {C M k l : ℝ}
    (hK : 1 ≤ K i) (hw : 0 < width i) (hM : 1 ≤ M) (hC : 100 * M ≤ C)
    (hkl : k ≤ M * l) (hlk : l ≤ 1 + M * k) :
    (l < K i / (C / 2) → k < levelTransitionLo K width i) ∧
    ((C / 2) * K i < l → levelTransitionHi K width i < k) := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hK₀ : 0 < K i := zero_lt_one.trans_le hK
  have hC₀ : 0 < C := (by positivity : 0 < 100 * M).trans_le hC
  have hC₂ : 0 < C / 2 := half_pos hC₀
  obtain ⟨_, hlo, hhi, _, _⟩ := levelTransition_bounds hK₀ hw
  have hlow : K i / (C / 2) ≤ K i / M := by
    rw [div_le_div_iff₀ hC₂ hM₀]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hK₀.le, mul_nonneg hK₀.le hM₀.le]
  have hhigh : 1 + M * (2 * K i) < C * K i / 10 := by
    have hMK : 1 ≤ M * K i := one_le_mul_of_one_le_of_one_le hM hK
    have hcK := mul_nonneg (sub_nonneg.mpr hC) hK₀.le
    nlinarith only [hMK, hcK]
  have hupper : C * K i / 10 ≤ C / 2 * K i := by
    nlinarith only [mul_nonneg hC₀.le hK₀.le]
  have hAnn (hk : k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
      l ∈ Icc (K i / (C / 2)) ((C / 2) * K i) := by
    have hcompare (ha : K i / 2 < k) (hb : k < 2 * K i) :
        10 * K i / C < l ∧ l < C * K i / 10 := by
      constructor
      · apply (div_lt_iff₀ hC₀).mpr
        have h := mul_lt_mul_of_pos_left (ha.trans_le hkl) (show 0 < (20 : ℝ) by norm_num)
        have hp := mul_nonneg (show 0 ≤ C - 20 * M by linarith only [hC, hM]) (show 0 ≤ l by
          have := (half_pos hK₀).trans (ha.trans_le hkl)
          exact (pos_of_mul_pos_right this hM₀.le).le)
        nlinarith only [h, hp]
      · exact hlk.trans_lt ((add_lt_add_right (mul_lt_mul_of_pos_left hb hM₀) 1).trans hhigh)
    have hm := (levelTransition_mem_annulus hK hw hcompare hk).2
    have hleft : K i / (C / 2) ≤ 10 * K i / C := by
      rw [div_le_div_iff₀ hC₂ hC₀]
      nlinarith only [mul_nonneg hK₀.le hC₀.le]
    exact ⟨hleft.trans hm.1.le, hm.2.le.trans hupper⟩
  constructor
  · intro hl
    have hh := (lt_div_iff₀ hM₀).mp (hl.trans_le hlow)
    have hki : k < K i := hkl.trans_lt (by simpa only [mul_comm l M] using hh)
    by_contra! hk
    exact (not_lt_of_ge (hAnn ⟨hk, (hki.trans hhi).le⟩).1) hl
  · intro hl
    have hki : K i < k := by
      by_contra! hk
      have hk' : k ≤ 2 * K i := hk.trans (by linarith only [hK])
      have hh := hlk.trans (add_le_add_right (mul_le_mul_of_nonneg_left hk' hM₀.le) 1)
      exact (not_lt_of_ge (hh.trans (hhigh.le.trans hupper))) hl
    by_contra! hk
    exact (not_lt_of_ge (hAnn ⟨(hlo.trans hki).le, hk⟩).2) hl

private theorem scheduleSymbolJet_plateau
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ} {x ξ : Space}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j))
    (hlo : 0 ≤ lo) (hhi : lo < hi) (velocity : Bool) :
    let p := physicalLevelMetricComplement H g lo hi
    let q := H a ^ 2 * ∑ i, ∑ j, g i j (a, x) * ξ i * ξ j
    (q < lo ^ 2 → scheduleSymbolJet p velocity ((a, x), ξ) = if velocity then 0 else 1) ∧
    (hi ^ 2 < q → scheduleSymbolJet p velocity ((a, x), ξ) = 0) := by
  intro p q
  let Q := fun t ↦ H t ^ 2 * ∑ i, ∑ j, g i j (t, x) * ξ i * ξ j
  have hQ : Continuous Q :=
    (hH.pow _).mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        (((hg i j).comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
          continuous_const)
  constructor
  · intro hq
    have hflat : (fun t ↦ p ((t, x), ξ)) =ᶠ[𝓝 a] (fun _ ↦ 1) :=
      ((hQ.tendsto a).eventually (gt_mem_nhds hq)).mono fun t ht ↦
        physicalLevelMetricComplement_eq_one (z := (t, x)) (H := H) (g := g) hlo hhi ht.le
    cases velocity
    · exact hflat.eq_of_nhds
    · exact hflat.deriv_eq.trans (deriv_const a 1)
  · intro hq
    have hflat : (fun t ↦ p ((t, x), ξ)) =ᶠ[𝓝 a] (fun _ ↦ 0) :=
      ((hQ.tendsto a).eventually (lt_mem_nhds hq)).mono fun t ht ↦
        physicalLevelMetricComplement_eq_zero (z := (t, x)) (H := H) (g := g) hlo hhi ht.le
    cases velocity
    · exact hflat.eq_of_nhds
    · exact hflat.deriv_eq.trans (deriv_const a 0)

private theorem schedule_symbol_outside_annular
    {K width : ℕ → ℝ} {i : ℕ} {C M a : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hK : 1 ≤ K i) (hw : 0 < width i) (hM : 1 ≤ M) (hC : 100 * M ≤ C)
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j))
    (hcompare : ∀ x ξ : Space,
      let q := H a ^ 2 * ∑ i, ∑ j, g i j (a, x) * ξ i * ξ j
      let l := H a * japaneseBracket ξ
      0 ≤ q ∧ Real.sqrt q ≤ M * l ∧ l ≤ 1 + M * Real.sqrt q)
    (v : Bool) :
    let p := scheduleSymbolJet (physicalLevelMetricComplement H g
      (levelTransitionLo K width i) (levelTransitionHi K width i)) v
    (∀ x ξ, H a * japaneseBracket ξ < K i / (C / 2) →
      p ((a, x), ξ) = if v then 0 else 1) ∧
    (∀ x ξ, (C / 2) * K i < H a * japaneseBracket ξ → p ((a, x), ξ) = 0) := by
  intro p
  have h := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hlo : 0 ≤ levelTransitionLo K width i := (half_pos (zero_lt_one.trans_le hK)).le.trans h.1.le
  have hhi := h.2.1.trans h.2.2.1
  constructor
  · intro x ξ hl
    obtain ⟨_, hkl, hlk⟩ := hcompare x ξ
    have hk := (cutoff_transition_geometry hK hw hM hC hkl hlk).1 hl
    exact (scheduleSymbolJet_plateau hH hg hlo hhi v).1
      ((Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hk)).mp hk)
  · intro x ξ hl
    obtain ⟨_, hkl, hlk⟩ := hcompare x ξ
    have hk := (cutoff_transition_geometry hK hw hM hC hkl hlk).2 hl
    exact (scheduleSymbolJet_plateau hH hg hlo hhi v).2
      ((Real.lt_sqrt (hlo.trans hhi.le)).mp hk)

private theorem norm_jet_sub {f g : Space → ℂ} {k : ℕ} {x : Space}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := by
  change ‖iteratedFDeriv ℝ k (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_sub_le _ _

private theorem exterior_remainder_data
    {S : Set Space} (hS : IsCompact S) {xExterior : Space} {H a R E : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hE : 0 ≤ E) {d : ℕ} (hd : 4 ≤ 2 * d)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hFreq : LevelScaledFrequencyBounds (Metric.closedBall 0 R) H E a d p)
    (hout : ∀ x ∉ S, ∀ ξ, p ((a, x), ξ) = p ((a, xExterior), ξ))
    (hSpace : ∀ k ≤ 2 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤ E * H ^ (-(d : ℤ))) :
    let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
    let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
    LevelMidpointFourierData ext b ∧ ContDiff ℝ ∞ (Function.uncurry b) ∧
      (∀ ξ, tsupport (fun x ↦ b x ξ) ⊆ S) ∧
      (∀ k ≤ 2 * d, ∀ x ξ,
        ‖iteratedFDeriv ℝ k (fun y ↦ b y ξ) x‖ ≤ 2 * E * H ^ (-(d : ℤ))) := by
  intro ext b
  let F := Metric.closedBall (0 : Space) (R / H)
  let P := fun x ξ ↦ (p ((a, x), ξ) : ℂ)
  have hP : ContDiff ℝ ∞ (Function.uncurry P) :=
    Complex.ofRealCLM.contDiff.comp
      (hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have hPx (x : Space) : ContDiff ℝ ∞ (P x) :=
    hP.comp (contDiff_const.prodMk contDiff_id)
  have hb : ContDiff ℝ ∞ (Function.uncurry b) :=
    hP.sub ((hPx xExterior).comp contDiff_snd)
  have hbS (x : Space) (hx : x ∉ S) (ξ : Space) : b x ξ = 0 := by
    simp only [b, ext, hout x hx ξ, sub_self]
  have hPzero (x ξ : Space) (hξ : ξ ∉ F) : P x ξ = 0 := by
    have hn : H • ξ ∉ Metric.closedBall (0 : Space) R := by
      intro h
      apply hξ
      simp only [F, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hH.le] at h ⊢
      exact (le_div_iff₀ hH).mpr (by simpa only [mul_comm] using h)
    have he := image_eq_zero_of_notMem_tsupport (f := fun ξ ↦ (p ((a, x), H⁻¹ • ξ) : ℂ))
      (fun hm ↦ hn (hFreq.support x hm)) (x := H • ξ)
    simpa only [P, smul_smul, inv_mul_cancel₀ hH.ne', one_smul] using he
  have hs (x : Space) : tsupport (P x) ⊆ F := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    by_contra hn
    exact hξ (hPzero x ξ hn)
  have hbs (x : Space) : tsupport (b x) ⊆ F := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    by_contra hn
    exact hξ (show P x ξ - P xExterior ξ = 0 by rw [hPzero x ξ hn, hPzero xExterior ξ hn, sub_self])
  have hPjet (k : ℕ) (hk : k ≤ 2 * d) (x ξ : Space) :
      ‖iteratedFDeriv ℝ k (P x) ξ‖ ≤ E := by
    let f := fun η ↦ P x (H⁻¹ • η)
    have hf : ContDiff ℝ ∞ f := (hPx x).comp (contDiff_id.const_smul _)
    have he : P x = fun η ↦ f (H • η) := by
      funext η
      simp [f, smul_smul, hH.ne']
    rw [he, iteratedFDeriv_comp_const_smul H (hf.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (pow_nonneg hH.le _)]
    exact (mul_le_mul_of_nonneg_left (hFreq.jet k hk x (H • ξ)) (pow_nonneg hH.le _)).trans
      (mul_le_of_le_one_left hE (pow_le_one₀ hH.le hH₁))
  refine ⟨levelMidpointFourierData_of_compact_symbols hS (isCompact_closedBall _ _)
    (hPx xExterior) (hs xExterior) hb hbs hbS (by positivity : 0 ≤ 2 * E) ?_, hb, ?_, ?_⟩
  · intro k hk x ξ
    exact (norm_jet_sub (hPx x) (hPx xExterior)).trans
      ((add_le_add (hPjet k (hk.trans hd) x ξ) (hPjet k (hk.trans hd) xExterior ξ)).trans_eq
        (by ring))
  · intro ξ
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra hn
    exact hx (hbS x hn ξ)
  · intro k hk x ξ
    have hpc : ContDiff ℝ ∞ (fun y ↦ P y ξ) :=
      hP.comp (contDiff_id.prodMk contDiff_const)
    have hext : ‖iteratedFDeriv ℝ k (fun _ : Space ↦ ext ξ) x‖ ≤ E * H ^ (-(d : ℤ)) := by
      by_cases hk0 : k = 0
      · subst k
        rw [norm_iteratedFDeriv_zero]
        simpa only [P, ext, norm_iteratedFDeriv_zero] using hSpace 0 (by omega) xExterior ξ
      · rw [iteratedFDeriv_const_of_ne hk0 (ext ξ)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
    exact (norm_jet_sub hpc contDiff_const).trans
      ((add_le_add (hSpace k hk x ξ) hext).trans_eq (by ring))

private theorem actual_exterior_jet_eq
    {g : Fin 3 → Fin 3 → ST → ℝ} {S : Set Space} {xExterior : Space}
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g i j (t, xExterior))
    {H : ℝ → ℝ} {lo hi a : ℝ} (v : Bool) (x : Space) (hx : x ∉ S) (ξ : Space) :
    let p := scheduleSymbolJet (physicalLevelMetricComplement H g lo hi) v
    p ((a, x), ξ) = p ((a, xExterior), ξ) := by
  have he (t : ℝ) : physicalLevelMetricComplement H g lo hi ((t, x), ξ) =
      physicalLevelMetricComplement H g lo hi ((t, xExterior), ξ) := by
    simp only [physicalLevelMetricComplement, hext t x hx]
  cases v
  · exact he a
  · exact congrArg (fun f : ℝ → ℝ ↦ deriv f a) (funext he)

private theorem active_weyl_bounds
    {S : Set Space} (hS : IsClosed S) {H K C E J α β : ℝ} {d : ℕ}
    (_hH : 0 < H) (_hE : 0 ≤ E) (hJ : 0 ≤ J) (hα : |α| ≤ J) (hβ : |β| ≤ 1)
    {p : Space → ℂ} {b e : Space → Space → ℂ}
    (hp : ∀ ξ, H * japaneseBracket ξ < K / C → p ξ = 0)
    (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (he : ContDiff ℝ ∞ (Function.uncurry e))
    (hbS : ∀ ξ, tsupport (fun x ↦ b x ξ) ⊆ S)
    (heS : ∀ ξ, tsupport (fun x ↦ e x ξ) ⊆ S)
    (hbF : ∀ x ξ, ξ ∉ annularBand H K (C / 2) → b x ξ = 0)
    (heF : ∀ x ξ, ξ ∉ annularBand H K (C / 2) → e x ξ = 0)
    (hbJ : ∀ k ≤ 2 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ b y ξ) x‖ ≤ 2 * E * H ^ (-(d : ℤ)))
    (heJ : ∀ k ≤ 2 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ e y ξ) x‖ ≤ 2 * E * H ^ (-(d : ℤ))) :
    LevelWeylSymbolBounds S H K C ((J + 1) * (2 * E)) d p
      (fun x ξ ↦ α • b x ξ - β • e x ξ) := by
  have hbs (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ b x ξ) :=
    hb.comp (contDiff_id.prodMk contDiff_const)
  have hes (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ e x ξ) :=
    he.comp (contDiff_id.prodMk contDiff_const)
  have hall (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by simp
  have horder := hall (2 * d)
  refine ⟨hp, ((hb.const_smul α).sub (he.const_smul β)).continuous.measurable,
    fun ξ ↦ (((hbs ξ).const_smul α).sub ((hes ξ).const_smul β)).of_le horder,
    ?_, ?_, ?_⟩
  · intro ξ
    apply closure_minimal _ hS
    intro x hx
    by_contra hn
    exact hx (by
      change α • b x ξ - β • e x ξ = 0
      rw [image_eq_zero_of_notMem_tsupport (f := fun y ↦ b y ξ) (fun h ↦ hn (hbS ξ h)),
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ e y ξ) (fun h ↦ hn (heS ξ h)), smul_zero, smul_zero, sub_self])
  · intro x ξ hx
    rw [hbF x ξ hx, heF x ξ hx, smul_zero, smul_zero, sub_self]
  · intro k hk x ξ
    have hbc := (hbs ξ).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
    have hec := (hes ξ).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
    change ‖iteratedFDeriv ℝ k (α • (fun y ↦ b y ξ) - β • (fun y ↦ e y ξ)) x‖ ≤ _
    change ‖iteratedFDeriv ℝ k ((fun y ↦ α • b y ξ) - fun y ↦ β • e y ξ) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hbc.const_smul α).contDiffAt (hec.const_smul β).contDiffAt,
      iteratedFDeriv_const_smul_apply' hbc.contDiffAt,
      iteratedFDeriv_const_smul_apply' hec.contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    exact (add_le_add
      (mul_le_mul hα (hbJ k hk x ξ) (norm_nonneg _) hJ)
      (mul_le_mul hβ (heJ k hk x ξ) (norm_nonneg _) zero_le_one)).trans_eq (by ring)

private theorem zero_bad_output {L F : ℝ} {G : Space → ℝ} :
    levelBadOutput L F G (0 : Space → WithLp 2 (ℂ × ℂ)) = 0 := by
  ext ξ
  by_cases h : G ξ < F <;> simp [levelBadOutput, levelWeightedOutput, h]

/-- A physical cutoff pair vanishes before its ramp starts, including its time derivative. -/
theorem physical_level_localized_pair_eq_zero_of_lt_start {A a : ℝ} {H : ℝ → ℝ}
    {k : KS → ℝ} {w : ST → ℝ} (ha : a < A - Real.sqrt A) :
    (fun ξ ↦ physicalLevelCutoffPair H (physicalLevelLocalizedTest A k w) (a, ξ)) = 0 := by
  have hz (t : ℝ) (ht : t < A - Real.sqrt A) (x : Space) :
      physicalLevelLocalizedTest A k w (t, x) = 0 := by
    rw [physicalLevelLocalizedTest, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (Real.sqrt_nonneg _)), zero_mul]
  have hd (x : Space) : physicalLevelTimeDerivative (physicalLevelLocalizedTest A k w) (a, x) = 0 := by
    have he : physicalLevelLocalizedTest A k w =ᶠ[𝓝 (a, x)] fun _ ↦ 0 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds ha)] with z hz'
      exact hz z.1 hz' z.2
    rw [physicalLevelTimeDerivative, he.fderiv_eq]
    simp
  funext ξ
  simp only [physicalLevelCutoffPair, weightedLevelTestFourier, hz a ha, hd,
    Complex.ofReal_zero]
  change WithLp.toLp 2 (japaneseBracket ξ • (𝓕 (0 : Space → ℂ)) ξ,
    min 1 (H a * japaneseBracket ξ) • (𝓕 (0 : Space → ℂ)) ξ) = _
  simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
  rfl

private theorem exists_stage_neighbor_bad_output
    {n i : ℕ} {K width : ℕ → ℝ} {C M r Rf E : ℝ} {S : Set Space} (hS : IsCompact S)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : 0 < width i)
    (hM : 1 ≤ M) (hC : 100 * M ≤ C) (hr : 0 < r) (hE : 0 ≤ E) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {H : ℝ → ℝ}
        {w : ST → ℝ} {x₀ xExterior : Space} {T : Set ℝ} {A a F₀ c R : ℝ} {j : ℕ} {Δ : ℕ → ℝ}
        (U : Space → ℂ),
      let K' := fun l ↦ K (l - 1)
      let J := Finset.Icc 1 n
      let h := H a
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let p := physicalLevelMetricComplement H g lo hi
      let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
      let uDot := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      0 < h → h ≤ Real.exp (-1) → 1 ≤ A → j ≤ n → j ≤ i + 1 →
      (∀ l, 0 ≤ Δ l) → (∀ l ∈ J, Δ l ≤ Real.log h⁻¹ / 32) →
      ContDiff ℝ ∞ H → (∀ t, 0 < H t) → (∀ i j, ContDiff ℝ ∞ (g i j)) → 0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ x ξ : Space,
        let q := h ^ 2 * ∑ i, ∑ j, g i j (a, x) * ξ i * ξ j
        0 ≤ q ∧ Real.sqrt q ≤ M * (h * japaneseBracket ξ) ∧
          h * japaneseBracket ξ ≤ 1 + M * Real.sqrt q) →
      (∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g i j (t, xExterior)) →
      IsCompact T → ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      (∀ v : Bool, let P := scheduleSymbolJet p v
        LevelScaledFrequencyBounds (Metric.closedBall 0 Rf) h E a (n + 11) P ∧
        ∀ k ≤ 2 * (n + 11), ∀ x ξ,
          ‖iteratedFDeriv ℝ k (fun y ↦ (P ((a, y), ξ) : ℂ)) x‖ ≤ E * h ^ (-(↑(n + 11) : ℤ))) →
      MemLp (fun ξ ↦ annularTailPlus J K' Δ F₀ C h ξ • (japaneseBracket ξ • u ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity J K' Δ F₀ C h ξ • uDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus J K' Δ F₀ C h ξ • U ξ) 2 volume →
      let q := fun ξ ↦ physicalLevelCutoffPair H
        (physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi) w) (a, ξ)
      let bad := levelBadOutput (Real.log h⁻¹) (F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l)
        (fun ξ ↦ Real.log (thresholdWeightPlus J K' Δ F₀ C h (japaneseBracket ξ))) q
      MemLp bad 2 volume ∧ norm₂ bad ≤ D * h ^ 3 *
        (annularTailX J K' Δ F₀ C h u uDot + annularTailY J K' Δ F₀ C h U) := by
  let K' := fun l : ℕ ↦ K (l - 1)
  have hK' : Monotone K' := fun _ _ h ↦ hKm (Nat.sub_le_sub_right h 1)
  have hiK : 0 < K' (i + 1) := zero_lt_one.trans_le (hK i)
  have hC₂ : 2 ≤ C := by linarith only [hC, hM]
  let Sf := Metric.closedBall (0 : Space) Rf
  have hSf : IsCompact Sf := isCompact_closedBall _ _
  obtain ⟨D₀, hD₀, hmain⟩ := physical_level_bad_output_supported
    (n := n) (i := i + 1) hS hSf hK' hiK hC₂
  obtain ⟨J₀, hJ₀, hderiv⟩ := exists_abs_deriv_level_activation_ramp_le
  let L := compactFourierDecayConstant (n + 11) Sf * E *
    (min (r / 2) 1)⁻¹ ^ (n + 6 + 3) * weylMomentConstant
  have hL : 0 ≤ L := by
    have := weylMomentConstant_nonneg
    unfold L compactFourierDecayConstant
    positivity
  let B₀ := (J₀ + 1) * (2 * E)
  have hB₀ : 0 ≤ B₀ := by positivity
  let D := D₀ * B₀ + 2 * ((2 + J₀) * L) * max 1 (K' n / C)
  have hD : 0 ≤ D := by
    exact add_nonneg (mul_nonneg hD₀ hB₀)
      (mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _)))
  refine ⟨D, hD, ?_⟩
  intro g H w x₀ xExterior T A a F₀ c R j Δ U K'' J h lo hi p u uDot
    hh hsmall hA hj hji hΔ hcap hH hHp hg hc hell hcomp hext hT hw hwc hws hraw
    huAnn huDotAnn hUAnn q bad
  have h₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbounds := levelTransition_bounds (zero_lt_one.trans_le (hK i)) hwid
  have hlo : 0 ≤ lo := (half_pos (zero_lt_one.trans_le (hK i))).le.trans hbounds.1.le
  have hhi : lo < hi := hbounds.2.1.trans hbounds.2.2.1
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi
  have hEven := physicalLevelMetricComplement_even H g lo hi
  let ext := fun v ξ ↦ (scheduleSymbolJet p v ((a, xExterior), ξ) : ℂ)
  let rem := fun v x ξ ↦ (scheduleSymbolJet p v ((a, x), ξ) : ℂ) - ext v ξ
  have hrdata (v : Bool) := exterior_remainder_data hS (xExterior := xExterior) hh h₁ hE
    (by omega : 4 ≤ 2 * (n + 11)) (smooth_scheduleSymbolJet hp v) (hraw v).1
    (actual_exterior_jet_eq hext v) (hraw v).2
  have hplateau (v : Bool) :
      (∀ x ξ, h * japaneseBracket ξ < K i / (C / 2) →
        scheduleSymbolJet p v ((a, x), ξ) = if v then 0 else 1) ∧
      (∀ x ξ, (C / 2) * K i < h * japaneseBracket ξ →
        scheduleSymbolJet p v ((a, x), ξ) = 0) :=
    schedule_symbol_outside_annular (hK i) hwid hM hC
      hH.continuous (fun i j ↦ (hg i j).continuous) hcomp v
  have hrem (v : Bool) (x ξ : Space) (hξ : ξ ∉ annularBand h (K i) (C / 2)) :
      rem v x ξ = 0 := by
    change ¬ (_ ≤ h * japaneseBracket ξ ∧ h * japaneseBracket ξ ≤ _) at hξ
    rcases not_and_or.mp hξ with hl | hu
    · simp only [rem, ext, (hplateau v).1 x ξ (lt_of_not_ge hl),
        (hplateau v).1 xExterior ξ (lt_of_not_ge hl), sub_self]
    · simp only [rem, ext, (hplateau v).2 x ξ (lt_of_not_ge hu),
        (hplateau v).2 xExterior ξ (lt_of_not_ge hu), sub_self]
  let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
  have hθ (t : ℝ) : |θ t| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hθd : |deriv θ a| ≤ J₀ := (hderiv A a (zero_lt_one.trans_le hA)).trans
    (div_le_self hJ₀ ((Real.le_sqrt (by norm_num) (zero_le_one.trans hA)).mpr (by simpa using hA)))
  have hCpos : 0 < C := zero_lt_two.trans_le hC₂
  have hExtLow (ξ : Space) (hξ : h * japaneseBracket ξ < K i / C) :
      ext false ξ = 1 ∧ ext true ξ = 0 := by
    have hl : h * japaneseBracket ξ < K i / (C / 2) := hξ.trans_le
      (div_le_div_of_nonneg_left (zero_le_one.trans (hK i)) (half_pos hCpos) (by linarith))
    exact ⟨by simpa only [ext, Bool.false_eq_true, ite_false, Complex.ofReal_one]
                using congrArg Complex.ofReal ((hplateau false).1 xExterior ξ hl),
      by simpa only [ext, ite_true, Complex.ofReal_zero]
                using congrArg Complex.ofReal ((hplateau true).1 xExterior ξ hl)⟩
  have hb₀ : LevelWeylSymbolBounds S h (K i) C B₀ (n + 11)
      (fun ξ ↦ θ a • (1 - ext false ξ)) (fun x ξ ↦ -θ a • rem false x ξ) := by
    have h := active_weyl_bounds hS.isClosed hh hE hJ₀
      (show |(0 : ℝ)| ≤ J₀ by simpa using hJ₀) (hθ a)
      (p := fun ξ ↦ θ a • (1 - ext false ξ)) (b := rem false) (e := rem false)
      (fun ξ hξ ↦ by rw [(hExtLow ξ hξ).1, sub_self, smul_zero])
      (hrdata false).2.1 (hrdata false).2.1 (hrdata false).2.2.1 (hrdata false).2.2.1
      (hrem false) (hrem false) (hrdata false).2.2.2 (hrdata false).2.2.2
    simpa only [B₀, zero_smul, zero_sub, neg_smul] using h
  have hb₁ : LevelWeylSymbolBounds S h (K i) C B₀ (n + 11)
      (fun ξ ↦ deriv θ a • (1 - ext false ξ) - θ a • ext true ξ)
      (fun x ξ ↦ -deriv θ a • rem false x ξ - θ a • rem true x ξ) :=
    active_weyl_bounds hS.isClosed hh hE hJ₀ (by simpa only [abs_neg] using hθd) (hθ a)
      (fun ξ hξ ↦ by rw [(hExtLow ξ hξ).1, (hExtLow ξ hξ).2, sub_self, smul_zero, smul_zero, sub_self])
      (hrdata false).2.1 (hrdata true).2.1 (hrdata false).2.2.1 (hrdata true).2.2.1
      (hrem false) (hrem true) (hrdata false).2.2.2 (hrdata true).2.2.2
  obtain ⟨hwDot, hwdS⟩ := physicalLevelTimeDerivative_test hw
  have hwDotc := hwc.of_isClosed_subset (isClosed_tsupport _) hwdS
  obtain ⟨hW, hWc⟩ := slice_smooth_compact hw hwc a
  obtain ⟨hV, hVc⟩ := slice_smooth_compact hwDot hwDotc a
  have hWi := hW.continuous.integrable_of_hasCompactSupport (μ := volume) hWc
  have hVi := hV.continuous.integrable_of_hasCompactSupport (μ := volume) hVc
  have hremI (v : Bool) (ξ : Space) : Integrable (fun x ↦ rem v x ξ) := by
    have hc : Continuous (fun x ↦ rem v x ξ) :=
      ((hrdata v).2.1.comp (contDiff_id.prodMk contDiff_const)).continuous
    exact hc.integrable_of_hasCompactSupport
      (hS.of_isClosed_subset (isClosed_tsupport _) ((hrdata v).2.2.1 ξ))
  have hremW (v : Bool) (ξ : Space) : Integrable (fun z ↦
      windowSpatialFourier (rem v) z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) :=
    weyl_input_integrable hS (hrdata v).2.1 (hrdata v).2.2.1 (by positivity)
      (fun k hk ↦ (hrdata v).2.2.2 k (by omega)) hWi ξ
  obtain ⟨hv, hvs⟩ := physicalLevelLocalizedTest_test (A := A) hr.le hT.isClosed
    (contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi)
    (fun z y hy ↦ levelMidpointLowKernel_eq_zero_of_lt_dist hr H g lo hi z y hy) hw hwc hws
  have hvc : HasCompactSupport
      (physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi) w) :=
    ((hT.inter_right isClosed_Ici).prod (isCompact_closedBall x₀ (R + r))).of_isClosed_subset
      (isClosed_tsupport _) hvs
  obtain ⟨hvd, hvds⟩ := physicalLevelTimeDerivative_test hv
  have hvdc := hvc.of_isClosed_subset (isClosed_tsupport _) hvds
  obtain ⟨hm, hn⟩ := hmain (ext false) (ext true)
    hh hsmall hr hB₀ hE hj hji hΔ hcap hp hs hEven hw hwc (hrdata false).1 (hrdata true).1
    (compact_fourier_integrable hW hWc) (compact_fourier_integrable hV hVc)
    (continuous_fourier_of_integrable hWi).measurable (continuous_fourier_of_integrable hVi).measurable
    (hremI false) (hremI true) (hremW false) (hremW true) (hraw false).1 (hraw true).1
    hb₀ hb₁ (hW.continuous.memLp_of_hasCompactSupport hWc)
    (hV.continuous.memLp_of_hasCompactSupport hVc)
    (physical_level_slice_integrable hv hvc a) (physical_level_slice_integrable hvd hvdc a)
    U huAnn huDotAnn hUAnn
  refine ⟨hm, hn.trans ?_⟩
  have hd' : (2 + |deriv θ a|) * L ≤ (2 + J₀) * L :=
    mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hθd) hL
  have hKj : max 1 (K' j / C) ≤ max 1 (K' n / C) :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (hK' hj) hCpos.le)
  have hCoef : D₀ * B₀ + 2 * ((2 + |deriv θ a|) * L) * max 1 (K' j / C) ≤ D :=
    add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left hd' zero_le_two) hKj
      (zero_le_one.trans (le_max_left _ _)) (by positivity)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity))
    (add_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)

private theorem metric_bracket_comparison {s H c M : ℝ} {ξ : Space}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c)
    (hl : c * ‖ξ‖ ^ 2 ≤ s) (hu : s ≤ M ^ 2 * ‖ξ‖ ^ 2) :
    0 ≤ H ^ 2 * s ∧ Real.sqrt (H ^ 2 * s) ≤ M * (H * japaneseBracket ξ) ∧
      H * japaneseBracket ξ ≤ 1 + M * Real.sqrt (H ^ 2 * s) := by
  have hs : 0 ≤ s := (by positivity : 0 ≤ c * ‖ξ‖ ^ 2).trans hl
  have hs₁ : ‖ξ‖ ≤ M * Real.sqrt s := by
    have h := Real.sqrt_le_sqrt hl
    rw [Real.sqrt_mul hc.le] at h
    have hroot : Real.sqrt (‖ξ‖ ^ 2) = ‖ξ‖ := Real.sqrt_sq (norm_nonneg _)
    rw [hroot] at h
    exact (le_mul_of_one_le_left (norm_nonneg ξ) hcM).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (zero_le_one.trans hM))
  have hs₂ : Real.sqrt s ≤ M * ‖ξ‖ := by
    have h := Real.sqrt_le_sqrt hu
    rwa [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (zero_le_one.trans hM),
      Real.sqrt_sq (norm_nonneg _)] at h
  refine ⟨mul_nonneg (sq_nonneg H) hs, ?_, ?_⟩
  · rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hs₂.trans (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) (zero_le_one.trans hM))) hH.le
  · rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH.le, mul_left_comm M H]
    have hj : japaneseBracket ξ ≤ 1 + ‖ξ‖ := sqrt_one_add_norm_sq_le ξ
    exact (mul_le_mul_of_nonneg_left hj hH.le).trans (by
      rw [mul_add, mul_one]
      exact add_le_add hH₁ (mul_le_mul_of_nonneg_left hs₁ hH.le))

private theorem threshold_inverse_memLp {n : ℕ} {K Δ : ℕ → ℝ} {F s H : ℝ}
    (hΔ : ∀ l, 0 ≤ Δ l) {u : Space → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun ξ ↦ (thresholdWeight (Finset.Icc 1 n) K Δ F s H (japaneseBracket ξ))⁻¹ • u ξ)
      2 volume := by
  have hm := (measurable_thresholdWeight (Finset.Icc 1 n) K Δ F s H).comp
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  refine (hu.const_smul (Real.exp (-F))).norm.mono'
    (hm.inv.aestronglyMeasurable.smul hu.aestronglyMeasurable) (.of_forall ?_)
  intro ξ
  have hpos : 0 < thresholdWeight (Finset.Icc 1 n) K Δ F s H (japaneseBracket ξ) :=
    Real.exp_pos _
  have hle : (thresholdWeight (Finset.Icc 1 n) K Δ F s H (japaneseBracket ξ))⁻¹ ≤ Real.exp (-F) := by
    rw [thresholdWeight, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [Finset.sum_nonneg (fun i _ ↦ hΔ i :
      ∀ i ∈ thresholdLevels (Finset.Icc 1 n) K s (H * japaneseBracket ξ), 0 ≤ Δ i)])
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem Fourier_test_bracket_memLp {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a : ℝ) (k : ℤ) (hk : k ≤ 4) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ k • weightedLevelTestFourier w (a, ξ)) 2 volume := by
  have hwC : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hwc.mono fun z hz h ↦ hz (by simp only [h, Complex.ofReal_zero])
  exact memLp_backwardWaveSpatialFourier_slice (Complex.ofRealCLM.contDiff.comp hw) hwC a
    (j := k) hk

private theorem schedule_annular_test_memLp
    {n : ℕ} {K Δ : ℕ → ℝ} {F C H a : ℝ} (hH : 0 < H) (hΔ : ∀ l, 0 ≤ Δ l)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let J := Finset.Icc 1 n
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let uDot := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
    MemLp (fun ξ ↦ annularTailPlus J K Δ F C H ξ • (japaneseBracket ξ • u ξ)) 2 volume ∧
    MemLp (fun ξ ↦ annularTailVelocity J K Δ F C H ξ • uDot ξ) 2 volume := by
  intro J u uDot
  obtain ⟨hWd, hWs⟩ := physicalLevelTimeDerivative_test hw
  have hWdc := hwc.of_isClosed_subset (isClosed_tsupport _) hWs
  have hU : MemLp (fun ξ ↦ japaneseBracket ξ • u ξ) 2 volume := by
    simpa only [zpow_one] using Fourier_test_bracket_memLp hw hwc a 1 (by norm_num)
  have hUD : MemLp uDot 2 volume := by
    simpa only [zpow_zero, one_smul] using Fourier_test_bracket_memLp hWd hWdc a 0 (by norm_num)
  let A₀ := (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹
  have hplus {f : Space → ℂ} (hf : MemLp f 2 volume) :
      MemLp (fun ξ ↦ annularTailPlus J K Δ F C H ξ • f ξ) 2 volume := by
    have hh := (threshold_inverse_memLp (n := n) (K := K) (F := F)
      (s := C⁻¹) (H := H) hΔ hf).const_smul A₀
    change MemLp (fun ξ ↦ A₀ •
      ((thresholdWeightPlus J K Δ F C H (japaneseBracket ξ))⁻¹ • f ξ)) 2 volume at hh
    simpa only [annularTailPlus, A₀, mul_smul] using hh
  refine ⟨hplus hU, ?_⟩
  · have hP := hplus hUD
    have hm : Measurable (fun ξ : Space ↦ min 1 (H * japaneseBracket ξ)) :=
      measurable_const.min (measurable_const.mul (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable)
    have he (ξ : Space) :
        annularTailVelocity J K Δ F C H ξ • uDot ξ =
          min 1 (H * japaneseBracket ξ) • (annularTailPlus J K Δ F C H ξ • uDot ξ) := by
      rw [annularTailVelocity, smul_smul, mul_comm]
    simp_rw [he]
    refine hP.norm.mono' (hm.aestronglyMeasurable.smul hP.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le))]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The two neighboring physical midpoint tests satisfy the scheduled bad-output tail
bound. The stage constants depend on the cutoffs, ellipticity, proper-support radius,
and metric jet bounds. They are chosen before the activation times. -/
theorem exists_physical_level_schedule_bad_output
    {K width D : ℕ → ℝ} {S : Set Space} (hS : IsCompact S)
    {c M C δ r : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hδ : 0 ≤ δ) (hr : 0 < r)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hD : ∀ k, 1 ≤ D k) :
    ∃ Cost : ℕ → ℝ, (∀ n, 0 ≤ Cost n) ∧
      ∀ {A t : ℕ → ℝ} (_ht : ∀ i, 0 < t i) (_hA : ∀ i, 1 ≤ A i)
        (_hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
        (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        {h γ : ℝ} (_hh : 0 < h) (_hh₁ : h ≤ Real.exp (-1))
        {g : Fin 3 → Fin 3 → ST → ℝ} (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        {xExterior : Space}
        (_hext : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g i j (a, xExterior)),
      let H := sourceScheduleScale h δ
      let B := levelScheduleMetric g
      let N := delayedLevelCount A hstart
      (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      (∀ a ≥ 0, let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
        ContDiff ℝ ∞ b ∧
        ∀ k ≤ 2 * (N a + 11), ∀ x,
          ‖iteratedFDeriv ℝ k b x‖ ≤ D (N a) ^ k * D (N a) / Real.sqrt (H a) ^ k) →
      ∀ {T : Set ℝ} (_hT : IsCompact T) {x₀ : Space} {R : ℝ}
        (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R))
        (a : ℝ) (_ha : 0 ≤ a) (U : Space → ℂ) (_hU : MemLp U 2 volume),
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) w
      let Fplus := fun ξ ↦ Real.log
        (weightedLevelFrequencyWeight hstart t K γ h δ C⁻¹ (a, ξ))
      let X := norm₂ (levelWeightedOutput (levelDelayLog h δ a) Fplus (q 0 a))
      let Y := norm₂ (fun ξ ↦ (weightedLevelFrequencyWeight hstart t K γ h δ C (a, ξ))⁻¹ • U ξ)
      ∀ j ≤ N a, 0 < N a →
      let bad := levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t j a) Fplus
      norm₂ (bad (q j a)) + norm₂ (bad (q (j + 1) a)) ≤ Cost (N a) * H a ^ 3 * (X + Y) := by
  let lo := levelTransitionLo K width
  let hi := levelTransitionHi K width
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (zero_lt_one.trans_le (hK i))).le.trans
      (levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let hb := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
    hb.2.1.trans hb.2.2.1
  let Rf := fun i ↦ hi i / Real.sqrt c
  have hRf (i : ℕ) : 0 ≤ Rf i := div_nonneg ((hlo i).trans (hhi i).le) (Real.sqrt_nonneg _)
  have hRad (i : ℕ) : hi i ^ 2 ≤ c * Rf i ^ 2 := by
    dsimp only [Rf]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  choose E hE hjet using fun (n i : ℕ) ↦ exists_physical_level_schedule_jet_bounds
    (hlo i) (hhi i) hc (hRf i) (hRad i) (hD n) δ (n + 11)
  choose Bnd hBnd hneighbor using fun (n i : ℕ) ↦
    exists_stage_neighbor_bad_output (n := n) (i := i) (Rf := Rf i) hS
      hK hKm (hwid i) hM hC hr (hE n i)
  let Cost := fun n ↦ 2 * ∑ i ∈ Finset.range n, Bnd n i
  have hCost (n : ℕ) : 0 ≤ Cost n := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun i _ ↦ hBnd n i)
  refine ⟨Cost, hCost, ?_⟩
  intro A t ht hA hgap hstart h γ hh hh₁ g hg xExterior hext H B N htime hell hupp
    hmetric T hT x₀ R w a ha U hU q Fplus X Y j hj hn bad
  let n := N a
  let J := Finset.Icc 1 n
  let K' := fun l ↦ K (l - 1)
  let Δ := fun l ↦ smoothStageIncrement A t δ (l - 1) a
  let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
  let uDot := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
  have hHp (b : ℝ) : 0 < H b := mul_pos hh (Real.exp_pos _)
  have hhOne := hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hsmall : H a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  have hH₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hL : 0 ≤ levelDelayLog h δ a := Real.log_nonneg ((one_le_inv₀ (hHp a)).mpr hH₁)
  have hinc (l : ℕ) := smoothStageIncrement_bounds (ht (l - 1))
    (zero_le_one.trans (hA (l - 1))) hh hhOne hδ ha
  have hΔ : ∀ l, 0 ≤ Δ l := fun l ↦ (hinc l).1
  obtain ⟨hu, huDot⟩ := schedule_annular_test_memLp (n := n) (K := K') (F := γ * a)
    (C := C) (hHp a) hΔ w.property.1 w.property.2.1
  have hUAnn : MemLp (fun ξ ↦ annularTailMinus J K' Δ (γ * a) C (H a) ξ • U ξ) 2 volume :=
    threshold_inverse_memLp hΔ hU
  have hnorm : X = annularTailX J K' Δ (γ * a) C (H a) u uDot ∧
      Y = annularTailY J K' Δ (γ * a) C (H a) U :=
    physical_level_midpoint_scheduled_norms ht hgap hstart hL g lo hi w U hu huDot
  by_cases hj0 : j = 0
  · subst j
    obtain ⟨h0, h1⟩ := physical_level_midpoint_bad_output_zero ht hgap hstart K hδ
      γ h C a r g lo hi w
    change norm₂ (bad (q 0 a)) + norm₂ (bad (q 1 a)) ≤ _
    rw [show bad (q 0 a) = 0 from h0, show bad (q 1 a) = 0 from h1]
    simp only [lpNorm_zero, add_zero]
    exact mul_nonneg (mul_nonneg (hCost n) (pow_nonneg (hHp a).le _))
      (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have hXY : 0 ≤ X + Y := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hstage (i : ℕ) (hi' : i < n) (hji : j ≤ i + 1) :
      norm₂ (bad (q (i + 1) a)) ≤ (∑ k ∈ Finset.range n, Bnd n k) * H a ^ 3 * (X + Y) := by
    have hSpace : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B a x) ξ := fun x ξ ↦ by
      rw [show B = levelScheduleMetric g from rfl, levelScheduleMetric_sq]
      exact hell (a, x) ξ
    have hcomp (x ξ : Space) := metric_bracket_comparison (hHp a) hH₁ hc hM hcM
      (hell (a, x) ξ) (hupp (a, x) ξ)
    have hraw := hjet n i g hg h a hh hH₁ htime hSpace (hmetric a ha).1 (hmetric a ha).2
    obtain ⟨_, hbound⟩ := hneighbor n i (j := j) U (hHp a) hsmall (hA i) hj hji
      hΔ (fun l _ ↦ (hinc l).2.2) (schedule_scale_smooth h δ) hHp hg hc hell hcomp hext
      hT w.property.1 w.property.2.1 w.property.2.2 hraw hu huDot hUAnn
    have heq := levelBadOutput_schedule_eq_stage ht hgap hstart j (q (i + 1) a)
      (K := K) (h := h) (δ := δ) (γ := γ) (C := C) (a := a)
    change norm₂ (levelBadOutput (levelDelayLog h δ a)
      (smoothLevel γ (δ / 32) A t j a) Fplus (q (i + 1) a)) ≤ _
    rw [heq, hnorm.1, hnorm.2]
    refine (show _ ≤ Bnd n i * H a ^ 3 *
        (annularTailX J K' Δ (γ * a) C (H a) u uDot + annularTailY J K' Δ (γ * a) C (H a) U)
      from hbound).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by rw [← hnorm.1, ← hnorm.2]; exact hXY)
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hBnd n k) (Finset.mem_range.mpr hi'))
      (pow_nonneg (hHp a).le _)
  have hlower : norm₂ (bad (q j a)) ≤ (∑ k ∈ Finset.range n, Bnd n k) * H a ^ 3 * (X + Y) := by
    cases j with
    | zero => exact (hj0 rfl).elim
    | succ i => exact hstage i (by omega) le_rfl
  have hupper : norm₂ (bad (q (j + 1) a)) ≤
      (∑ k ∈ Finset.range n, Bnd n k) * H a ^ 3 * (X + Y) := by
    by_cases hlt : j < n
    · exact hstage j hlt (Nat.le_succ j)
    · have hpre : a < A j - Real.sqrt (A j) := by
        apply lt_of_not_ge
        intro hjA
        have hm := (mem_sourceActiveLevels
          (hB := hstart) (i := j) (a := a)).mpr hjA
        rw [sourceActiveLevels_eq_range hstart (monotone_smoothStageStart ht hgap),
          Finset.mem_range] at hm
        exact hlt hm
      have hzero : q (j + 1) a = 0 := physical_level_localized_pair_eq_zero_of_lt_start hpre
      rw [hzero, show bad 0 = 0 from zero_bad_output]
      simp only [lpNorm_zero]
      exact mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun i _ ↦ hBnd n i) (pow_nonneg (hHp a).le _)) hXY
  exact (add_le_add hlower hupper).trans_eq (by dsimp only [Cost]; ring)

end NLW
