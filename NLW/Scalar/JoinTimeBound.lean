module

public import NLW.Scalar.JoinTimeTransport
public import NLW.Scalar.JoinedSchedule

import NLW.Scalar.JoinOrderGain
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Comparison bound for the time-derivative terms of the join

On the logarithmic transition the temporal input weight saturates and the
inverse spatial order controls the temporal input multiplier. The coefficient
moments control the transport contribution on the same comparison profile.
-/

public section

open Filter MeasureTheory Set

namespace NLW

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket
local notation "L[" H "]" => (fun a : ℝ ↦ Real.log (H a)⁻¹)

private theorem memLp_lpNorm_le_of_ae_norm_bound {μ : Measure ST} {U V : ST → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hU : AEStronglyMeasurable U μ) (hV : MemLp V 2 μ)
    (hle : ∀ᵐ z ∂μ, ‖U z‖ ≤ c * ‖V z‖) :
    MemLp U 2 μ ∧ lpNorm U 2 μ ≤ c * lpNorm V 2 μ := by
  have hmajor := hV.const_smul c
  have hcmp : ∀ᵐ z ∂μ, ‖U z‖ ≤ ‖(c • V) z‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hle
  refine ⟨hmajor.of_le hU hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • V) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hU hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem joinedErrorProfile_add {H f : ℝ → ℝ} (u v : ST → ℂ) :
    joinedErrorProfile H f (u + v) = joinedErrorProfile H f u + joinedErrorProfile H f v := by
  funext z
  simp only [joinedErrorProfile, Pi.add_apply, smul_add]

private theorem norm_joinedErrorProfile_smul {H f : ℝ → ℝ} {z : ST}
    {m : ST → ℝ} {u : ST → ℂ} (hL : 0 ≤ L[H] z.1) :
    ‖joinedErrorProfile H f (fun y ↦ m y • u y) z‖ =
      (sourceTimeWeight H z.1 * (lam z.2)⁻¹ * d4 (H z.1) (lam z.2) * ‖m z‖) *
        (Real.exp (f z.1) * ‖u z‖) := by
  have ht : 0 ≤ sourceTimeWeight H z.1 := Real.rpow_nonneg hL _
  have hd : 0 ≤ d4 (H z.1) (lam z.2) := by unfold d4; positivity
  have hi : 0 ≤ (lam z.2)⁻¹ := inv_nonneg.mpr (japaneseBracket_pos _).le
  simp only [joinedErrorProfile, norm_smul, norm_mul, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hi, Real.norm_of_nonneg (Real.exp_nonneg _)]
  ring

private theorem measurable_joinedErrorProfile_smul {μ : Measure ST} {H f : ℝ → ℝ}
    (hH : Measurable H) (hf : Measurable f) {m : ST → ℝ} (hm : AEStronglyMeasurable m μ)
    {u : ST → ℂ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (joinedErrorProfile H f (fun z ↦ m z • u z)) μ := by
  have hfreq : Measurable (fun z : ST ↦ lam z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hscale := hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have htime : Measurable (fun z : ST ↦ sourceTimeWeight H z.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hscale.inv)
  have hd : Measurable (fun z : ST ↦ d4 (H z.1) (lam z.2)) := by
    unfold d4
    exact (((hscale.pow_const (5 : ℕ)).mul hfreq).pow_const (4 : ℕ)).const_add 1
  exact htime.aestronglyMeasurable.smul
    (((Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
      (hfreq.inv.mul hd)).aestronglyMeasurable.smul (hm.smul hu))

private theorem ae_measurable_join_time_derivatives {h δ : ℝ} {μ : Measure ST}
    (hH : Measurable (sourceScheduleScale h δ)) (hh : 0 < h)
    (hL : ∀ᵐ z ∂μ, 0 < L[sourceScheduleScale h δ] z.1) :
    AEStronglyMeasurable (joinSymbolDt h δ) μ ∧
      AEStronglyMeasurable (joinSymbolDtt h δ) μ := by
  have hl := Real.measurable_log.comp
    (hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))).inv
  have hf := Real.measurable_log.comp
    (lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ST → Space)))
  have harg := (hf.div hl).sub_const 4
  have hv := (hf.mul_const δ).neg.div (hl.pow_const (2 : ℕ))
  have hw := ((hf.const_mul 2).mul_const (δ ^ 2)).div (hl.pow_const (3 : ℕ))
  have hd := ((measurable_deriv joinCutoff).comp harg).mul hv
  have hdd := (((measurable_deriv (deriv joinCutoff)).comp harg).mul
    (hv.pow_const (2 : ℕ))).add (((measurable_deriv joinCutoff).comp harg).mul hw)
  exact ⟨hd.aestronglyMeasurable.congr (hL.mono fun z hz ↦ (joinSymbolDt_eq hh hz.ne').symm),
    hdd.aestronglyMeasurable.congr (hL.mono fun z hz ↦ (joinSymbolDtt_eq hh hz.ne').symm)⟩

/-- The two pure time terms gain three quarters of a logarithmic power in the
full comparison profile. The only matching condition on the input weight is
its equality with the full exponential on the closed join transition. -/
theorem exists_join_pure_time_comparison_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {h aStar : ℝ}, 0 < h → ∀ {μ : Measure ST} {f : ℝ → ℝ} {W : ST → ℝ}
      {w wDt : ST → ℂ}, Measurable f →
      AEStronglyMeasurable w μ → AEStronglyMeasurable wDt μ →
      (∀ᵐ z ∂μ, aStar ≤ z.1) →
      1 ≤ L[sourceScheduleScale h δ] aStar →
      (∀ᵐ z ∂μ, ((sourceScheduleScale h δ z.1 ^ 4)⁻¹ ≤ lam z.2) →
        lam z.2 ≤ (sourceScheduleScale h δ z.1 ^ 5)⁻¹ → W z = Real.exp (f z.1)) →
      let H := sourceScheduleScale h δ
      let V := fun z ↦ W z • w z
      let VDt := fun z ↦ (W z * (lam z.2 + (H z.1)⁻¹)⁻¹) • wDt z
      MemLp V 2 μ → MemLp VDt 2 μ →
      let G := fun z ↦ (2 * joinSymbolDt h δ z) • wDt z
      let J := fun z ↦ joinSymbolDtt h δ z • w z
      MemLp (joinedErrorProfile H f (G + J)) 2 μ ∧
        lpNorm (joinedErrorProfile H f (G + J)) 2 μ ≤
          (D * L[H] aStar ^ (-(3 / 4) : ℝ)) * (lpNorm V 2 μ + lpNorm VDt 2 μ) := by
  obtain ⟨D, hD, hratios⟩ := join_time_derivative_multiplier_ratios δ
  refine ⟨8 * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro h aStar hh μ f W w wDt hf hw hwDt ha hstar hsat H V VDt hV hVDt G J
  let c := 8 * D * L[H] aStar ^ (-(3 / 4) : ℝ)
  have hstar₀ := zero_lt_one.trans_le hstar
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hD) (Real.rpow_nonneg hstar₀.le _)
  have hLle : ∀ᵐ z ∂μ, L[H] aStar ≤ L[H] z.1 := ha.mono fun z hz ↦ by
    dsimp only [H]
    rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hz hδ) _
  have hL := hLle.mono fun _ hz ↦ hstar₀.trans_le hz
  have hH : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  obtain ⟨hdt, hdtt⟩ := ae_measurable_join_time_derivatives hH hh hL
  have hG := measurable_joinedErrorProfile_smul hH hf (hdt.const_mul 2) hwDt
  have hJ := measurable_joinedErrorProfile_smul hH hf hdtt hw
  have hcmp : ∀ᵐ z ∂μ,
      ‖joinedErrorProfile H f G z‖ ≤ c * ‖VDt z‖ ∧
      ‖joinedErrorProfile H f J z‖ ≤ c * ‖V z‖ := by
    filter_upwards [hsat, hLle] with z hz hl
    have hpos : 0 < L[H] z.1 := hstar₀.trans_le hl
    have hμ : 0 ≤ (lam z.2 + (H z.1)⁻¹)⁻¹ :=
      inv_nonneg.mpr (add_nonneg (japaneseBracket_pos _).le
        (inv_nonneg.mpr (mul_nonneg hh.le (Real.exp_nonneg _))))
    by_cases hb : (H z.1 ^ 4)⁻¹ ≤ lam z.2 ∧ lam z.2 ≤ (H z.1 ^ 5)⁻¹
    · have hdec := Real.rpow_le_rpow_of_nonpos hstar₀ hl (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
      have hfirst : 8 * D * L[H] z.1 ^ (-(3 / 4) : ℝ) ≤ c :=
        mul_le_mul_of_nonneg_left hdec (mul_nonneg (by norm_num) hD)
      have hsecond : 2 * D * L[H] z.1 ^ (-(3 / 4) : ℝ) ≤ c :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hD)
          (Real.rpow_nonneg hpos.le _)).trans hfirst
      obtain ⟨rG, rJ⟩ := hratios h hh z (hstar.trans hl)
      constructor
      · dsimp only [G]
        rw [norm_joinedErrorProfile_smul hpos.le]
        calc
          _ ≤ (c * (lam z.2 + (H z.1)⁻¹)⁻¹) * (Real.exp (f z.1) * ‖wDt z‖) :=
            mul_le_mul_of_nonneg_right (rG.trans (mul_le_mul_of_nonneg_right hfirst hμ))
              (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          _ = _ := by
            simp only [VDt, hz hb.1 hb.2, norm_smul,
              Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hμ)]
            ring
      · dsimp only [J]
        rw [norm_joinedErrorProfile_smul hpos.le]
        calc
          _ ≤ c * (Real.exp (f z.1) * ‖w z‖) :=
            mul_le_mul_of_nonneg_right (rJ.trans hsecond)
              (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          _ = _ := by simp only [V, hz hb.1 hb.2, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    · have hout : lam z.2 < (H z.1 ^ 4)⁻¹ ∨ (H z.1 ^ 5)⁻¹ < lam z.2 := by
        by_contra! hn
        exact hb hn
      obtain ⟨hg, hj⟩ := joinSymbol_time_derivatives_eq_zero hh hpos hout
      simp only [G, J, joinedErrorProfile, hg, hj, mul_zero, zero_smul, smul_zero, norm_zero]
      exact ⟨mul_nonneg hc (norm_nonneg _), mul_nonneg hc (norm_nonneg _)⟩
  obtain ⟨hmG, hnG⟩ := memLp_lpNorm_le_of_ae_norm_bound hc hG hVDt (hcmp.mono fun _ hz ↦ hz.1)
  obtain ⟨hmJ, hnJ⟩ := memLp_lpNorm_le_of_ae_norm_bound hc hJ hV (hcmp.mono fun _ hz ↦ hz.2)
  rw [joinedErrorProfile_add]
  refine ⟨hmG.add hmJ, (lpNorm_add_le hmG (by norm_num)).trans ?_⟩
  calc
    _ ≤ c * lpNorm VDt 2 μ + c * lpNorm V 2 μ := add_le_add hnG hnJ
    _ = _ := by rw [add_comm, ← mul_add]

/-- The three time-derivative terms of the logarithmic join have the full
comparison bound before the final spatial cutoff. The inputs are the two
localized temporal profiles with the schedule weight at threshold factor
`s`. The coefficient envelope supplies the second and fourth shift moments
for the first-order transport. The constant depends on the schedule rate
and the common moment bound and is uniform in the starting time. -/
theorem exists_join_time_comparison_bound {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {h aStar γ s : ℝ} {A t K : ℕ → ℝ}
      (_ht : ∀ i, 0 < t i) (_hA : ∀ i, 0 ≤ A i) (_hlim : Tendsto A atTop atTop)
      (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_hh : 0 < h) (_hh₁ : h ≤ 1) (_hs : 0 < s)
      (_hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
      (ν : Measure ℝ) [SFinite ν] (σ : Measure Space) [SFinite σ]
      (_haStar : 0 ≤ aStar) (_ha : ∀ᵐ a ∂ν, aStar ≤ a)
      (_hL : 1 ≤ L[sourceScheduleScale h δ] aStar)
      (_hsStar : s ≤ (sourceScheduleScale h δ aStar)⁻¹)
      {c₀ : ST → ℂ} {c₁ : ST → Space →L[ℝ] ℂ} {B : Space → ℝ}
      (_hc₀ : Measurable c₀) (_hc₁ : @Measurable ST (Space →L[ℝ] ℂ) _ (borel _) c₁)
      (_hcoeff : ∀ᵐ a ∂ν, ∀ᵐ η ∂σ,
        ‖c₀ (a, η)‖ + (1 + lam η / 2) * ‖c₁ (a, η)‖ ≤ B η)
      (_hmoment : ∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun η ↦ B η * (2 * lam η) ^ n) σ)
      (_hbound : ∀ n ∈ ({2, 4} : Set ℕ), (∫ η, B η * (2 * lam η) ^ n ∂σ) ≤ M)
      {w wDt : ST → ℂ} (_hw : Measurable w)
      (_hwDt : AEStronglyMeasurable wDt (ν.prod volume)),
      let μ := ν.prod (volume : Measure Space)
      let H := sourceScheduleScale h δ
      let f := smoothLevelLimit γ (δ / 32) A t
      let W := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
        (fun a ↦ γ * a) H s⁻¹
      let V := fun z ↦ W z • w z
      let VDt := fun z ↦ (W z * (lam z.2 + (H z.1)⁻¹)⁻¹) • wDt z
      MemLp V 2 μ → MemLp VDt 2 μ →
      let F := (fun z ↦ (2 * joinSymbolDt h δ z) • wDt z) +
        (fun z ↦ joinSymbolDtt h δ z • w z) +
        timeWeylShiftIntegral σ (joinTransportAmplitude c₀ c₁)
          (fun z ↦ joinSymbolDt h δ z • w z)
      MemLp (joinedErrorProfile H f F) 2 μ ∧
        lpNorm (joinedErrorProfile H f F) 2 μ ≤
          (D * L[H] aStar ^ (-(3 / 4) : ℝ)) * (lpNorm V 2 μ + lpNorm VDt 2 μ) := by
  obtain ⟨P, hP, hpure⟩ := exists_join_pure_time_comparison_bound δ hδ.le
  obtain ⟨T, hT, htransport⟩ := exists_join_time_transport_bound δ hδ.le
  refine ⟨P + 2 * M * T, add_nonneg hP (mul_nonneg (mul_nonneg (by norm_num) hM) hT), ?_⟩
  intro h aStar γ s A t K ht hA hlim hB hh hh₁ hs hdelay ν _ σ _
    haStar ha hstar hsStar c₀ c₁ B hc₀ hc₁ hcoeff hmoment hbound w wDt hw hwDt μ H f W V VDt hV hVDt F
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hsat : ∀ᵐ a ∂ν, ∀ ξ : Space, (H a ^ 4)⁻¹ ≤ lam ξ →
      lam ξ ≤ (H a ^ 5)⁻¹ → W (a, ξ) = Real.exp (f a) := by
    filter_upwards [ha] with a hat ξ hlow _
    have hHle : H a ≤ H aStar := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr hδ.le))
    have hsH := hsStar.trans (inv_anti₀ (hHpos a) hHle)
    have hlog : 0 < L[H] a := by
      dsimp only [H] at hstar ⊢
      rw [log_inv_sourceScheduleScale hh] at hstar ⊢
      exact zero_lt_one.trans_le (hstar.trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hat hδ.le) _))
    have hsmall : H a ≤ 1 :=
      ((one_lt_inv₀ (hHpos a)).1 ((Real.log_pos_iff (inv_nonneg.mpr (hHpos a).le)).1 hlog)).le
    exact sourcePlusWeight_smooth_eq_exp_on_join_transition ht hA hB hh hh₁ hδ hs hdelay
      (haStar.trans hat) hsmall hsH hlow
  have hfst := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))
  have hsat' : ∀ᵐ z ∂μ, (H z.1 ^ 4)⁻¹ ≤ lam z.2 →
      lam z.2 ≤ (H z.1 ^ 5)⁻¹ → W z = Real.exp (f z.1) :=
    (hfst.ae hsat).mono fun z hz ↦ hz z.2
  obtain ⟨hmP, hnP⟩ := hpure hh hf hw.aestronglyMeasurable hwDt
    (hfst.ae ha) hstar hsat' hV hVDt
  have hq := measurable_joinTransportAmplitude hc₀ hc₁
  have hAmp : ∀ᵐ a ∂ν, ∀ᵐ η ∂σ, ∀ ξ,
      ‖joinTransportAmplitude c₀ c₁ (a, η, ξ)‖ ≤ B η * lam ξ := by
    filter_upwards [hcoeff] with a hca
    exact hca.mono fun η hη ξ ↦ (norm_joinTransportAmplitude_le c₀ c₁ a η ξ).trans
      (mul_le_mul_of_nonneg_right hη (japaneseBracket_pos ξ).le)
  have hExp : Measurable (fun z : ST ↦ Real.exp (f z.1)) :=
    Real.continuous_exp.measurable.comp (hf.comp measurable_fst)
  obtain ⟨hmT, hnT, _, _, _⟩ := htransport hh ν σ hq hAmp hmoment hM hbound hf hExp hw ha
    hstar hsat (Eventually.of_forall fun _ ↦ ⟨Real.exp_nonneg _, le_rfl⟩) hV
  dsimp only [F]
  rw [joinedErrorProfile_add]
  refine ⟨hmP.add hmT, (lpNorm_add_le hmP (by norm_num)).trans ?_⟩
  let r := L[H] aStar ^ (-(3 / 4) : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (zero_le_one.trans hstar) _
  have hcoef : 0 ≤ 2 * M * T * r := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hT) hr
  calc
    _ ≤ (P * r) * (lpNorm V 2 μ + lpNorm VDt 2 μ) +
          (2 * M * T * r) * lpNorm V 2 μ := add_le_add hnP hnT
    _ ≤ (P * r) * (lpNorm V 2 μ + lpNorm VDt 2 μ) +
          (2 * M * T * r) * (lpNorm V 2 μ + lpNorm VDt 2 μ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right lpNorm_nonneg) hcoef)
    _ = _ := by dsimp only [r]; ring

end NLW
