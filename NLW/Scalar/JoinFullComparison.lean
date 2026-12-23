module

public import NLW.Scalar.JoinTruncationSum
public import NLW.Scalar.JoinOuterCutoff
public import NLW.Scalar.JoinLocalizedDecay
public import NLW.Scalar.BackwardWeightedTests

import NLW.Scalar.RegularSchedule
import NLW.Scalar.TemporalScheduledEstimate
import Mathlib.Tactic.Ring

/-! # The full localized joining commutator

The scheduled temporal estimate supplies the localized displacement and velocity.
The main symbol and the kernel truncation error together give the commutator,
and the outer spatial cutoff preserves its full comparison norm.
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ

/-- The full Fourier commutator with the kernel-localized smoothing multiplier,
followed by multiplication by the outer physical cutoff. Its inputs are the
Fourier fields after the inner localization. -/
@[expose] noncomputable def joinFullCommutator (χ ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (g gDt : ST → ℂ) : ST → ℂ :=
  joinOuterCutoff χ
    (joinMainCommutator h δ c₁ c₂ (fun i a ↦ (b₁ i a : ℂ)) g gDt +
     joinTruncationCommutator ρ h δ c₁ c₂ b₁ g gDt)

/-- The outer Fourier convolution respects almost-everywhere equality of the
input on the product of time and spatial measures. -/
theorem joinOuterCutoff_congr_ae {ν : Measure ℝ} [SFinite ν]
    (χ : 𝓢(Space, ℂ)) {F G : ST → ℂ} (h : F =ᵐ[ν.prod volume] G) :
    joinOuterCutoff χ F =ᵐ[ν.prod volume] joinOuterCutoff χ G := by
  have hs := Measure.ae_ae_of_ae_prod h
  have hp := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))).ae hs
  filter_upwards [hp] with x hx
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x.2).quasiMeasurePreserving.ae hx]
    with z hz
  rw [show F (x.1, x.2 - z) = G (x.1, x.2 - z) from hz]

private theorem aestronglyMeasurable_of_joinedErrorProfile {ν : Measure ℝ} [SFinite ν]
    {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hscale : ∀ᵐ a ∂ν, 0 < H a ∧ H a < 1) {F : ST → ℂ}
    (hF : MemLp (joinedErrorProfile H f F) 2 (ν.prod volume)) :
    AEStronglyMeasurable F (ν.prod volume) := by
  let Q (p : ST) := sourceTimeWeight H p.1 *
    (Real.exp (f p.1) * ((lam p.2)⁻¹ * d4 (H p.1) (lam p.2)))
  have hHt := hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have hlam := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hQ : Measurable Q :=
    (hHt.inv.log.pow_const _).mul ((Real.measurable_exp.comp (hf.comp measurable_fst)).mul
      (hlam.inv.mul (measurable_const.add (((hHt.pow_const 5).mul hlam).pow_const 4))))
  refine (hQ.inv.aestronglyMeasurable.smul hF.aestronglyMeasurable).congr ?_
  have hs := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))).ae hscale
  filter_upwards [hs] with p hp
  have ht : 0 < sourceTimeWeight H p.1 :=
    Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hp.1).2 hp.2)) _
  have hd : 0 < d4 (H p.1) (lam p.2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg
      (mul_nonneg (pow_nonneg hp.1.le _) (japaneseBracket_pos _).le) _)
  have hpos : 0 < Q p :=
    mul_pos ht (mul_pos (Real.exp_pos _) (mul_pos (inv_pos.mpr (japaneseBracket_pos _)) hd))
  rw [Pi.smul_apply', Pi.inv_apply]
  have heq : joinedErrorProfile H f F p = Q p • F p := by
    rw [joinedErrorProfile, smul_smul]
  rw [heq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The final cutoff estimate requires only membership of the weighted input
in L², since the positive comparison weight recovers an a.e. measurable
representative before taking the cutoff convolution. -/
theorem joinOuterCutoff_joinedErrorProfile_bound_of_memLp {ν : Measure ℝ} [SFinite ν]
    {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hscale : ∀ᵐ a ∂ν, 0 < H a ∧ H a < 1)
    (χ : 𝓢(Space, ℂ)) {F : ST → ℂ}
    (hF : MemLp (joinedErrorProfile H f F) 2 (ν.prod volume)) :
    AEStronglyMeasurable (joinOuterCutoff χ F) (ν.prod volume) ∧
    MemLp (joinedErrorProfile H f (joinOuterCutoff χ F)) 2 (ν.prod volume) ∧
    lpNorm (joinedErrorProfile H f (joinOuterCutoff χ F)) 2 (ν.prod volume) ≤
      (8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) *
        lpNorm (joinedErrorProfile H f F) 2 (ν.prod volume) := by
  have hFm := aestronglyMeasurable_of_joinedErrorProfile hH hf hscale hF
  have hcongr {u v : ST → ℂ} (h : u =ᵐ[ν.prod volume] v) :
      joinedErrorProfile H f u =ᵐ[ν.prod volume] joinedErrorProfile H f v :=
    h.mono fun p hp ↦ by simp only [joinedErrorProfile, hp]
  have hin := hcongr hFm.ae_eq_mk
  have hout := hcongr (joinOuterCutoff_congr_ae χ hFm.ae_eq_mk)
  obtain ⟨hm, hb⟩ :=
    joinOuterCutoff_joinedErrorProfile_bound hH hf hscale χ hFm.measurable_mk (hF.ae_eq hin)
  have hm' := hm.ae_eq hout.symm
  refine ⟨aestronglyMeasurable_of_joinedErrorProfile hH hf hscale hm', hm', ?_⟩
  simpa only [← toReal_eLpNorm, eLpNorm_congr_ae hout, eLpNorm_congr_ae hin] using hb

/-- The full Fourier error has the unprojected comparison bound on every
start beyond the maximum of the comparison and temporal thresholds.
The scheduled temporal estimate supplies the localized input bounds at
twice the base threshold. Its constant is multiplied by the main and
truncation bound and by eight times the cubic Fourier moment of the outer
cutoff. The prescribed activation delays also enforce smallness at the
actual active count. The measure and plus weight are those used by the
joined-wave Neumann correction. -/
theorem exists_join_full_comparison_bound {h δ C_b M N a₀ : ℝ}
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hb₁ : ∀ i, Measurable (b₁ i))
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hm₁ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M)
    (hm₂ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M)
    (hfull₁ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (hfull₂ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (B : Space → ℝ)
    (hcoeff : ∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ (fun i a ↦ (b₁ i a : ℂ)) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ (fun i a ↦ (b₁ i a : ℂ))) (a, z)‖ ≤ B z)
    (hmoment : ∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure)
    (hbound : ∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) :
    ∃ (b : ℕ → ℝ) (T D : ℝ), (∀ i, b₀ i ≤ b i) ∧ 0 ≤ T ∧
      a₀ ≤ T ∧ 1 ≤ Real.log (H[h, δ] T)⁻¹ ∧ 0 ≤ D ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, b i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ (Ttemporal Ctemporal : ℝ), 0 ≤ Ctemporal →
      let Ccomm := (8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) * D * Ctemporal
      0 ≤ Ccomm ∧
      ∀ aStar ≥ max T Ttemporal, ∀ {F g gDt : ST → ℂ}, Measurable g → Measurable gDt →
        let μ := backwardSourceMeasure aStar
        let H := H[h, δ]
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hB) K
          (smoothStageIncrement A t δ) (fun a ↦ (100 * δ) * a) H C_b
        let U := sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b) 0 g
        let V := sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b) 1 gDt
        let E₁ := joinFullCommutator χ ρ h δ c₁ c₂ b₁ g gDt
        MemLp U 2 μ → MemLp V 2 μ →
        lpNorm U 2 μ + lpNorm V 2 μ ≤ Ctemporal * sourceX0 μ H plus F →
        AEStronglyMeasurable E₁ μ ∧ MemLp (joinedErrorProfile H f E₁) 2 μ ∧
        lpNorm (joinedErrorProfile H f E₁) 2 μ ≤
          (Ccomm * Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)) * sourceX0 μ H plus F ∧
        MemLp g 2 μ ∧ MemLp (fun x : ST ↦ (lam x.2)⁻¹ • gDt x) 2 μ ∧
        scalarTailDecay H lam 0 aStar volume
          ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ lam x.2}.indicator g) := by
  have hs : 0 < 2 * C_b := mul_pos zero_lt_two (zero_lt_one.trans_le hCb)
  obtain ⟨b, ε, hb, hε, D, hD, hmain⟩ :=
    exists_join_main_and_truncation_comparison_bound ρ hρ b₀ hh hh₁ hδ hs hM hN
      c₁ c₂ b₁ hc₁ hc₂ hb₁ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hmain
  let Tε (i : ℕ) := -Real.log (ε i / h) / δ
  let b' (i : ℕ) := max 0 (max (b i) (Tε (i + 1)))
  let Tlog := (1 - Real.log h⁻¹) / δ
  let T := max (max (max T₀ a₀) 0) (max Tlog (Tε 0))
  have hTlog : Tlog ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTε : Tε 0 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT₀T : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hTa : a₀ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hlog {a : ℝ} (ha : T ≤ a) : 1 ≤ Real.log (H[h, δ] a)⁻¹ := by
    have h := (div_le_iff₀ hδ).mp (hTlog.trans ha)
    rw [log_inv_sourceScheduleScale hh]
    linarith only [h]
  let Cχ := 8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖
  have hCχ : 0 ≤ Cχ := mul_nonneg (by norm_num)
    (integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _))
  refine ⟨b', T, D, fun i ↦ (hb i).trans ((le_max_left _ _).trans (le_max_right _ _)),
    hT, hTa, hlog le_rfl, hD, ?_⟩
  intro A t K ht hA hB hmono hb' hdelay Ttemporal Ctemporal hCtemporal Ccomm
  refine ⟨mul_nonneg (mul_nonneg hCχ hD) hCtemporal, ?_⟩
  intro aStar ha' F g gDt hg hgDt μ H f plus U V E₁ hU hV hUV
  have ha : T ≤ aStar := (le_max_left _ _).trans ha'
  have hμ : μ = sourceTailMeasure aStar := backwardSourceMeasure_eq_sourceTailMeasure _
  rw [hμ] at hU hV hUV ⊢
  let ν := (volume : Measure ℝ).restrict (Ioi aStar)
  have hs₁ : (2 * C_b)⁻¹⁻¹ = 2 * C_b := inv_inv _
  have hUeq : U = fun x : ST ↦
      sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
        (fun a ↦ (100 * δ) * a) H (2 * C_b)⁻¹ x • g x := by
    funext x
    simp only [U, sourceTemporalWeightedProfile, pow_zero, mul_one, sourcePlusWeight,
      thresholdWeightPlus, hs₁, smoothScheduleWeight, H]
  have hVeq : V = fun x : ST ↦
      (sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
        (fun a ↦ (100 * δ) * a) H (2 * C_b)⁻¹ x * (lam x.2 + (H x.1)⁻¹)⁻¹) • gDt x := by
    funext x
    simp only [V, sourceTemporalWeightedProfile, pow_one, sourceTemporalMultiplier, sourcePlusWeight,
      thresholdWeightPlus, hs₁, smoothScheduleWeight, H]
  have hsmall : ∀ᵐ a ∂ν, H a ≤ ε ((sourceActiveLevels _ hB a).card) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := aStar))]
      with a htime
    apply sourceScheduleScale_le_of_time_ge hh hδ (hε _).1
    change Tε _ ≤ a
    generalize hn : (sourceActiveLevels _ hB a).card = n
    cases n with
    | zero => exact hTε.trans (ha.trans htime.le)
    | succ i =>
        have hi : i ∈ sourceActiveLevels _ hB a := by
          rw [sourceActiveLevels_eq_range hB hmono a, Finset.mem_range, hn]
          exact Nat.lt_succ_self i
        exact ((le_max_right _ _).trans ((le_max_right _ _).trans (hb' i))).trans
          (mem_sourceActiveLevels.mp hi)
  obtain ⟨hpre, hpreN⟩ :=
    hT₀ aStar (hT₀T.trans ha) A t K (100 * δ) ht hA hB hmono
      (fun i ↦ ((le_max_left _ _).trans (le_max_right _ _)).trans (hb' i))
      hdelay hsmall hg hgDt (hUeq ▸ hU) (hVeq ▸ hV)
  rw [← hUeq, ← hVeq] at hpreN
  have hlim : Tendsto A atTop atTop := tendsto_atTop.mpr fun r ↦
    (hB.eventually_ge_atTop r).mono fun i hi ↦ hi.trans (sub_le_self _ (Real.sqrt_nonneg _))
  have hH : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hf : Measurable f := (contDiff_smoothLevelLimit (100 * δ) (δ / 32) ht hlim).continuous.measurable
  have hscale : ∀ᵐ a ∂ν, 0 < H a ∧ H a < 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := aStar))]
      with a htime
    have hp : 0 < H a := mul_pos hh (Real.exp_pos _)
    have hl : 0 < Real.log (H a)⁻¹ := zero_lt_one.trans_le (hlog (ha.trans htime.le))
    exact ⟨hp, (one_lt_inv₀ hp).mp ((Real.log_pos_iff (inv_pos.mpr hp).le).mp hl)⟩
  obtain ⟨hE, hmem, hcut⟩ := joinOuterCutoff_joinedErrorProfile_bound_of_memLp hH hf hscale χ hpre
  have hrate : 0 ≤ Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans (hlog ha)) _
  have hcap (i : ℕ) (a : ℝ) (hia : A i - Real.sqrt (A i) ≤ a) :
      K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ) := by
    have haz : 0 ≤ a := (le_max_left _ _).trans ((hb' i).trans hia)
    exact (smooth_schedule_active_bounds ht hA hB hh hh₁ hδ haz hdelay i
      (mem_sourceActiveLevels.mpr hia)).2.2.2
  have ha₀ := hT.trans ha
  refine ⟨hE, hmem, ?_, memLp_join_localized_field hB ht hδ.le ha₀ hg hU,
    memLp_join_localized_velocity hB ht hh hδ.le ha₀ hgDt hV,
    scalar_tail_decay_join_localized_high hB ht hh hδ ha₀ (zero_le_one.trans hCb) hcap hg hU⟩
  calc
    _ ≤ Cχ * ((D * Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)) *
        (lpNorm U 2 (sourceTailMeasure aStar) + lpNorm V 2 (sourceTailMeasure aStar))) :=
      hcut.trans (mul_le_mul_of_nonneg_left hpreN hCχ)
    _ ≤ Cχ * ((D * Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)) *
        (Ctemporal * sourceX0 (sourceTailMeasure aStar) H plus F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUV (mul_nonneg hD hrate)) hCχ
    _ = _ := by change _ = (Cχ * D * Ctemporal * _) * _; ring

end NLW
