module

public import NLW.Scalar.BackwardCoordinates
public import NLW.Scalar.BackwardDensity

import all NLW.Scalar.BackwardSlope
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sobolev bounds in the joint encoding of the backward wave problem -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "J[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

variable {h δ γ a : ℝ} {S t : ℕ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "W" => backwardWaveWeight h δ γ S t

/-- The time weight in the highest-order pair dominates every fixed inverse-scale
power on a closed late half-line. The slope of the smooth level ultimately exceeds
every fixed rate, and continuity controls the initial compact interval. -/
theorem exists_inv_rpow_le_mul_backwardWaveWeight_twenty
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) :
    ∃ C > 0, ∀ s ∈ Ici a, H s ^ (-A) ≤ C * W 20 s := by
  let L : ℝ → ℝ := fun s ↦ Real.log (H s)⁻¹
  let g : ℝ → ℝ := fun s ↦ A * L s - Real.log (W 20 s)
  have hL (s : ℝ) (hs : Real.log h / δ < s) : 0 < L s :=
    (log_inv_sourceScheduleScale_pos_iff hh hδ).2 hs
  have hLd (s : ℝ) : HasDerivAt L δ s := by
    dsimp only [L]
    simp_rw [log_inv_sourceScheduleScale hh]
    simpa only [mul_one, id_eq] using (((hasDerivAt_id s).const_mul δ).add_const (Real.log h⁻¹))
  have hd (s : ℝ) (hs : Real.log h / δ < s) :
      HasDerivAt g (A * δ - (deriv (smoothLevelLimit γ (δ / 32) S t) s +
        δ / (4 * L s) - ((20 : ℤ) : ℝ) * δ)) s := by
    exact ((hLd s).const_mul A).sub
      (hasDerivAt_log_backwardWaveWeight (γ := γ) (l := 20) hh ht hS (hL s hs))
  have hν : 0 < δ / 32 := div_pos hδ (by norm_num)
  have hlate := (tendsto_deriv_smoothLevelLimit_atTop (γ := γ) hν ht hS).eventually_ge_atTop
    ((A + ((20 : ℤ) : ℝ)) * δ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 hlate
  let B := max a b
  have haB : a ≤ B := le_max_left _ _
  have hcont : ContinuousOn g (Ici a) :=
    fun s hs ↦ (hd s (ha.trans_le hs)).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Ici B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici B)
    · exact hcont.mono (fun _ hs ↦ haB.trans hs)
    · intro s hs
      exact (hd s (ha.trans_le (haB.trans (interior_subset hs)))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsB : B ≤ s := interior_subset hs
      have hs' := ha.trans_le (haB.trans hsB)
      rw [(hd s hs').deriv]
      have hrate := hb s ((le_max_right a b).trans hsB)
      have hterm : 0 ≤ δ / (4 * L s) := div_nonneg hδ.le (mul_nonneg (by norm_num) (hL s hs').le)
      linarith only [hrate, hterm]
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr haB)
    (hcont.mono (fun _ hs ↦ hs.1))
  refine ⟨Real.exp (g m), Real.exp_pos _, fun s hs ↦ ?_⟩
  have hgs : g s ≤ g m := by
    rcases le_total s B with hsB | hBs
    · exact hm ⟨hs, hsB⟩
    · exact (hanti (show B ∈ Ici B from le_rfl) hBs hBs).trans (hm ⟨haB, le_rfl⟩)
  have hUs := backwardWaveWeight_pos (γ := γ) (A := S) (t := t) (l := 20) hh hδ (ha.trans_le hs)
  have hHs : 0 < H s := mul_pos hh (Real.exp_pos _)
  apply (div_le_iff₀ hUs).mp
  calc
    H s ^ (-A) / W 20 s = Real.exp (g s) := by
      dsimp only [g, L]
      rw [Real.exp_sub, Real.exp_log hUs, Real.rpow_def_of_pos hHs, Real.log_inv]
      ring_nf
    _ ≤ Real.exp (g m) := Real.exp_le_exp.mpr hgs

/-- One constant works for all nonnegative Sobolev orders up to three in the
source or time derivative encoding, and up to four in the field encoding.
The extra cap costs only the factor `R^k`. -/
theorem exists_inv_rpow_pow_cap_le_mul_backwardTotalWeight
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) :
    ∃ C > 0, ∀ (loss : ℤ) (j : ℕ), (j : ℤ) ≤ 4 - loss →
      ∀ (R : ℝ), 0 ≤ R → ∀ (k : ℕ) (q : ST), q.1 ∈ Ici a →
        H q.1 ^ (-A) * japaneseBracket q.2 ^ j * (min (japaneseBracket q.2) R) ^ k ≤
          (C * R ^ k) * backwardTotalWeight W loss q := by
  obtain ⟨C, hC, htime⟩ :=
    exists_inv_rpow_le_mul_backwardWaveWeight_twenty (γ := γ) hh hδ ht hS ha A
  refine ⟨C, hC, fun loss j hj R hR k q hq ↦ ?_⟩
  have hp : ((4, 20) : ℤ × ℤ) ∈ backwardWavePairs := by simp [backwardWavePairs]
  have hterm : W 20 q.1 * japaneseBracket q.2 ^ ((4 : ℤ) - loss) ≤
      backwardTotalWeight W loss q := by
    apply Finset.single_le_sum (f := fun p ↦ backwardCoordinateWeight W loss p q) _ hp
    exact fun p _ ↦ mul_nonneg (backwardWaveWeight_pos hh hδ (ha.trans_le hq)).le
      (zpow_nonneg (japaneseBracket_pos q.2).le _)
  have hbr := japaneseBracket_pos q.2
  have hj' : japaneseBracket q.2 ^ j ≤ japaneseBracket q.2 ^ ((4 : ℤ) - loss) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (one_le_japaneseBracket _) hj
  have hmin : 0 ≤ min (japaneseBracket q.2) R := le_min hbr.le hR
  have hpow := pow_le_pow_left₀ hmin (min_le_right (japaneseBracket q.2) R) k
  calc
    _ ≤ ((C * W 20 q.1) * japaneseBracket q.2 ^ j) * R ^ k :=
      mul_le_mul (mul_le_mul_of_nonneg_right (htime q.1 hq) (pow_nonneg hbr.le _))
        hpow (pow_nonneg hmin _) (mul_nonneg
          (mul_nonneg hC.le (backwardWaveWeight_pos hh hδ (ha.trans_le hq)).le)
          (pow_nonneg hbr.le _))
    _ = (C * R ^ k) * (W 20 q.1 * japaneseBracket q.2 ^ j) := by ring
    _ ≤ (C * R ^ k) * backwardTotalWeight W loss q :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hj' (backwardWaveWeight_pos hh hδ (ha.trans_le hq)).le).trans hterm)
        (mul_nonneg hC.le (pow_nonneg hR _))

/-- The uncapped inverse-scale Sobolev multipliers are dominated uniformly over the
four source orders and the five field orders. -/
theorem exists_inv_rpow_pow_le_mul_backwardTotalWeight
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) :
    ∃ C > 0, ∀ (loss : ℤ) (j : ℕ), (j : ℤ) ≤ 4 - loss →
      ∀ q : ST, q.1 ∈ Ici a →
        H q.1 ^ (-A) * japaneseBracket q.2 ^ j ≤ C * backwardTotalWeight W loss q := by
  obtain ⟨C, hC, hb⟩ :=
    exists_inv_rpow_pow_cap_le_mul_backwardTotalWeight (γ := γ) hh hδ ht hS ha A
  exact ⟨C, hC, fun loss j hj q hq ↦ by
    simpa only [pow_zero, mul_one] using hb loss j hj 1 zero_le_one 0 q hq⟩

/-- The multiplier for a weighted Sobolev profile with a fixed frequency cap. -/
@[expose] def backwardCappedSobolevWeight (h δ A : ℝ) (j : ℕ) (R : ℝ) (k : ℕ)
    (q : ST) : ℝ :=
  sourceScheduleScale h δ q.1 ^ (-A) * japaneseBracket q.2 ^ j *
    (min (japaneseBracket q.2) R) ^ k

/-- Apply the capped Sobolev multiplier to the decoded Fourier profile. -/
@[expose] def backwardCappedSobolevProfile (h δ γ : ℝ) (S t : ℕ → ℝ) (A : ℝ)
    (loss : ℤ) (j : ℕ) (R : ℝ) (k : ℕ) (u : ST → ℂ) (q : ST) : ℂ :=
  backwardCappedSobolevWeight h δ A j R k q •
    backwardDecode (backwardWaveWeight h δ γ S t) loss u q

/-- Applying the capped profile map to an encoded raw profile recovers the
weighted raw profile almost everywhere. -/
theorem backwardCappedSobolevProfile_toLp_encode_ae
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    (A : ℝ) (loss : ℤ) (j : ℕ) (R : ℝ) (k : ℕ) {F : ST → ℂ}
    (hF : MemLp (backwardEncode W loss F) 2 (backwardSourceMeasure a)) :
    backwardCappedSobolevProfile h δ γ S t A loss j R k (hF.toLp _) =ᵐ[backwardSourceMeasure a]
      fun q ↦ backwardCappedSobolevWeight h δ A j R k q • F q := by
  have hpos : ∀ᵐ q ∂backwardSourceMeasure a, ∀ p ∈ backwardWavePairs, 0 < W p.2 q.1 :=
    ae_backwardWaveWeight_pos hh hδ
      ((ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hq ↦ ha.trans hq.1)
  filter_upwards [hF.coeFn_toLp, backwardDecode_encode_ae hpos (loss := loss) (F := F)]
    with q he hd
  change backwardCappedSobolevWeight h δ A j R k q • (_⁻¹ • hF.toLp _ q) = _
  rw [he]
  exact congrArg (backwardCappedSobolevWeight h δ A j R k q • ·) hd

/-- The capped profile of the encoded difference represents the difference
of the two capped profiles. -/
theorem backwardCappedSobolevProfile_sub_ae
    (A : ℝ) (loss : ℤ) (j : ℕ) (R : ℝ) (k : ℕ) (u v : J[a]) :
    backwardCappedSobolevProfile h δ γ S t A loss j R k (⇑(u - v)) =ᵐ[backwardSourceMeasure a]
      (backwardCappedSobolevProfile h δ γ S t A loss j R k u -
        backwardCappedSobolevProfile h δ γ S t A loss j R k v) := by
  filter_upwards [Lp.coeFn_sub u v] with q hq
  simp only [backwardCappedSobolevProfile, backwardDecode, Pi.sub_apply, hq, smul_sub]

private theorem measurable_backwardCappedSobolevWeight (hh : 0 < h) (A : ℝ)
    (j : ℕ) (R : ℝ) (k : ℕ) :
    Measurable (backwardCappedSobolevWeight h δ A j R k) := by
  have hH : Continuous H := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  have hpow : Measurable (fun s ↦ H s ^ (-A)) :=
    (hH.rpow_const (fun s ↦ Or.inl (mul_pos hh (Real.exp_pos (-δ * s))).ne')).measurable
  have hbr := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  exact ((hpow.comp measurable_fst).mul (hbr.pow_const j)).mul
    ((hbr.min measurable_const).pow_const k)

private theorem aestronglyMeasurable_backwardCappedSobolevProfile
    {μ : Measure ST} {u : ST → ℂ} (hu : AEStronglyMeasurable u μ)
    (hh : 0 < h) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (A : ℝ) (loss : ℤ) (j : ℕ) (R : ℝ) (k : ℕ) :
    AEStronglyMeasurable (backwardCappedSobolevProfile h δ γ S t A loss j R k u) μ :=
  (measurable_backwardCappedSobolevWeight hh A j R k).aestronglyMeasurable.smul
    ((measurable_backwardTotalWeight (loss := loss) (U := W) fun p _ ↦
      measurable_backwardWaveWeight ht hS p.2).inv.aestronglyMeasurable.smul hu)

private theorem norm_backwardCappedSobolevProfile_le {A C R : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {loss : ℤ} {j k : ℕ} (hR : 0 ≤ R) {q : ST} (hq : Real.log h / δ < q.1)
    (hbound : backwardCappedSobolevWeight h δ A j R k q ≤
      (C * R ^ k) * backwardTotalWeight W loss q) (u : ST → ℂ) :
    ‖backwardCappedSobolevProfile h δ γ S t A loss j R k u q‖ ≤ (C * R ^ k) * ‖u q‖ := by
  have hw := backwardTotalWeight_pos (U := W) (loss := loss) (z := q)
    (fun p _ ↦ backwardWaveWeight_pos (l := p.2) hh hδ hq)
  have hn : 0 ≤ backwardCappedSobolevWeight h δ A j R k q :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
      (pow_nonneg (japaneseBracket_pos q.2).le _))
      (pow_nonneg (le_min (japaneseBracket_pos q.2).le hR) _)
  rw [backwardCappedSobolevProfile, backwardDecode, ← mul_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hn (inv_nonneg.mpr hw.le)), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).2 hbound) (norm_nonneg _)

private theorem lpNorm_le_mul_of_ae_norm_le_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : MemLp g 2 μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 2)

/-- A fixed capped Sobolev profile belongs to joint L², with a norm bound by the
encoded input norm. Applying the bound to differences gives continuity. -/
theorem exists_memLp_norm_backwardCappedSobolevProfile
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) :
    ∃ C > 0, ∀ (loss : ℤ) (j : ℕ), (j : ℤ) ≤ 4 - loss →
      ∀ (R : ℝ), 0 ≤ R → ∀ (k : ℕ) (u : J[a]),
        let F := backwardCappedSobolevProfile h δ γ S t A loss j R k u
        MemLp F 2 (backwardSourceMeasure a) ∧
          lpNorm F 2 (backwardSourceMeasure a) ≤ (C * R ^ k) * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ :=
    exists_inv_rpow_pow_cap_le_mul_backwardTotalWeight (γ := γ) hh hδ ht hS ha A
  refine ⟨C, hC, fun loss j hj R hR k u ↦ ?_⟩
  have hf := aestronglyMeasurable_backwardCappedSobolevProfile (δ := δ) (γ := γ)
    (Lp.aestronglyMeasurable u) hh ht hS A loss j R k
  have hnorm : ∀ᵐ q ∂backwardSourceMeasure a,
      ‖backwardCappedSobolevProfile h δ γ S t A loss j R k u q‖ ≤ (C * R ^ k) * ‖u q‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    exact norm_backwardCappedSobolevProfile_le hh hδ hR (ha.trans hq.1)
      (hb loss j hj R hR k q hq.1.le) u
  refine ⟨(Lp.memLp u).of_le_mul hf hnorm, ?_⟩
  rw [Lp.norm_def, toReal_eLpNorm]
  exact lpNorm_le_mul_of_ae_norm_le_mul (mul_nonneg hC.le (pow_nonneg hR _)) (Lp.memLp u) hf hnorm

/-- The joint capped Sobolev norm of the encoded error tends to zero along
any filter on which the base encodings converge in norm. -/
theorem tendsto_lpNorm_backwardCappedSobolevProfile_sub {ι : Type*} {l : Filter ι}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) {loss : ℤ} {j : ℕ} (hj : (j : ℤ) ≤ 4 - loss)
    {R : ℝ} (hR : 0 ≤ R) (k : ℕ) {u : ι → J[a]} {v : J[a]} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i ↦ lpNorm
      (backwardCappedSobolevProfile h δ γ S t A loss j R k (⇑(u i - v)))
      2 (backwardSourceMeasure a)) l (𝓝 0) := by
  obtain ⟨C, _, hb⟩ :=
    exists_memLp_norm_backwardCappedSobolevProfile (γ := γ) hh hδ ht hS ha A
  have hlim : Tendsto (fun i ↦ (C * R ^ k) * ‖u i - v‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (hu.sub (tendsto_const_nhds (x := v))).norm.const_mul (C * R ^ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ lpNorm_nonneg) (fun i ↦ (hb loss j hj R hR k (u i - v)).2)

private theorem backwardSourceMeasure_eq_prod (a : ℝ) :
    backwardSourceMeasure a = μ[a].prod (volume : Measure Space) := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioi a ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private theorem sq_lpNorm_two_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure X} {g : X → E} (hm : AEStronglyMeasurable g ν) :
    lpNorm g 2 ν ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private theorem eLpNorm_slice_lpNorm {μ : Measure ℝ} [SFinite μ] {f : ST → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) :
    (∀ᵐ s ∂μ, MemLp (fun ξ ↦ f (s, ξ)) 2 volume) ∧
      eLpNorm (fun s ↦ lpNorm (fun ξ ↦ f (s, ξ)) 2 volume) 2 μ =
        eLpNorm f 2 (μ.prod volume) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hs : ∀ᵐ s ∂μ, MemLp (fun ξ ↦ f (s, ξ)) 2 volume := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left,
      ((integrable_prod_iff hI.aestronglyMeasurable).mp hI).1] with s hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  let N := fun s : ℝ ↦ lpNorm (fun ξ ↦ f (s, ξ)) 2 volume
  have he : (fun s ↦ N s ^ 2) =ᵐ[μ] fun s ↦ ∫ ξ, ‖f (s, ξ)‖ ^ 2 :=
    hs.mono fun s hm ↦ by
      change lpNorm (fun ξ : Space ↦ f (s, ξ)) 2 volume ^ 2 = ∫ ξ : Space, ‖f (s, ξ)‖ ^ 2
      exact sq_lpNorm_two_eq_integral hm.aestronglyMeasurable
  have hm : AEStronglyMeasurable N μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hI.integral_prod_left.aestronglyMeasurable).congr
    filter_upwards [he] with s hs'
    change Real.sqrt (∫ ξ, ‖f (s, ξ)‖ ^ 2) = N s
    rw [← hs', Real.sqrt_sq lpNorm_nonneg]
  have he' : (fun s ↦ ‖N s‖ ^ 2) =ᵐ[μ] fun s ↦ ∫ ξ, ‖f (s, ξ)‖ ^ 2 :=
    he.mono fun s h ↦ by
      change ‖N s‖ ^ 2 = ∫ ξ : Space, ‖f (s, ξ)‖ ^ 2
      rw [Real.norm_of_nonneg (show 0 ≤ N s from lpNorm_nonneg)]
      exact h
  have hN : MemLp N 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (hI.integral_prod_left.congr he'.symm)
  refine ⟨hs, ?_⟩
  have hnorm : lpNorm N 2 μ = lpNorm f 2 (μ.prod volume) := by
    apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
    rw [sq_lpNorm_two_eq_integral hm, sq_lpNorm_two_eq_integral hf.aestronglyMeasurable,
      integral_prod _ hI]
    exact integral_congr_ae he'
  rw [← toReal_eLpNorm, ← toReal_eLpNorm] at hnorm
  simpa only [ENNReal.ofReal_toReal hN.eLpNorm_ne_top, ENNReal.ofReal_toReal hf.eLpNorm_ne_top] using
    congrArg ENNReal.ofReal hnorm

/-- One subsequence gives spatial Sobolev convergence of the decoded errors
at almost every time. The same subsequence and exceptional set work for every
fixed exponent, admissible order and finite cap. -/
theorem exists_subseq_ae_tendsto_lpNorm_backwardCappedSobolevProfile_sub
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) {u : ℕ → J[a]} {v : J[a]} (hu : Tendsto u atTop (𝓝 v)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ s ∂μ[a],
      ∀ (A : ℝ) (loss : ℤ) (j : ℕ), (j : ℤ) ≤ 4 - loss →
        ∀ (R : ℝ), 0 ≤ R → ∀ k : ℕ,
          (∀ i, MemLp (fun ξ ↦ backwardCappedSobolevProfile h δ γ S t A loss j R k
            ⇑(u (n i) - v) (s, ξ)) 2 volume) ∧
          Tendsto (fun i ↦ lpNorm (fun ξ ↦ backwardCappedSobolevProfile h δ γ S t A loss j R k
            ⇑(u (n i) - v) (s, ξ)) 2 volume) atTop (𝓝 0) := by
  let N := fun i s ↦ lpNorm (fun ξ ↦ (u i - v) (s, ξ)) 2 (volume : Measure Space)
  have hF (i : ℕ) : MemLp (⇑(u i - v)) 2 (μ[a].prod volume) := by
    rw [← backwardSourceMeasure_eq_prod]
    exact Lp.memLp _
  have hs := fun i ↦ eLpNorm_slice_lpNorm (hF i)
  have hN : Tendsto (fun i ↦ eLpNorm (N i) 2 μ[a]) atTop (𝓝 0) := by
    have he (i : ℕ) : eLpNorm (N i) 2 μ[a] =
        eLpNorm (⇑(u i) - ⇑v) 2 (backwardSourceMeasure a) := by
      calc
        _ = eLpNorm (⇑(u i - v)) 2 (μ[a].prod volume) := (hs i).2
        _ = eLpNorm (⇑(u i - v)) 2 (backwardSourceMeasure a) :=
          congrArg (fun ν : Measure ST ↦ eLpNorm (⇑(u i - v)) 2 ν)
            (backwardSourceMeasure_eq_prod a).symm
        _ = _ := eLpNorm_congr_ae (Lp.coeFn_sub (u i) v)
    simpa only [he] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).1 hu
  have hmeasure : TendstoInMeasure μ[a] N atTop (0 : ℝ → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (by simpa only [sub_zero] using hN)
  obtain ⟨n, hn, hnlim⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨n, hn, ?_⟩
  filter_upwards [hnlim, ae_all_iff.mpr (fun i ↦ (hs i).1),
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hlim hmem hsa
  intro A loss j hj R hR k
  obtain ⟨C, hC, hb⟩ :=
    exists_inv_rpow_pow_cap_le_mul_backwardTotalWeight (γ := γ) hh hδ ht hS ha A
  let F := fun i ξ ↦ backwardCappedSobolevProfile h δ γ S t A loss j R k ⇑(u (n i) - v) (s, ξ)
  have hnorm (i : ℕ) : ∀ᵐ ξ ∂(volume : Measure Space),
      ‖F i ξ‖ ≤ (C * R ^ k) * ‖⇑(u (n i) - v) (s, ξ)‖ :=
    ae_of_all _ fun ξ ↦ norm_backwardCappedSobolevProfile_le hh hδ hR (ha.trans (show a < s from hsa))
      (hb loss j hj R hR k (s, ξ) (show a ≤ s from hsa.le)) (⇑(u (n i) - v))
  have hm (i : ℕ) : AEStronglyMeasurable (F i) volume := by
    let ratio := fun ξ ↦ backwardCappedSobolevWeight h δ A j R k (s, ξ) *
      (backwardTotalWeight W loss (s, ξ))⁻¹
    have hr : Measurable ratio :=
      (((measurable_backwardCappedSobolevWeight hh A j R k).mul
        (measurable_backwardTotalWeight (loss := loss) (U := W) fun p _ ↦
          measurable_backwardWaveWeight ht hS p.2).inv).comp measurable_prodMk_left)
    convert hr.aestronglyMeasurable.smul (hmem (n i)).aestronglyMeasurable using 1
    funext ξ
    exact (mul_smul (backwardCappedSobolevWeight h δ A j R k (s, ξ))
      (backwardTotalWeight W loss (s, ξ))⁻¹ (⇑(u (n i) - v) (s, ξ))).symm
  refine ⟨fun i ↦ (hmem (n i)).of_le_mul (hm i) (hnorm i), ?_⟩
  have hC' := mul_nonneg hC.le (pow_nonneg hR k)
  have hlim' : Tendsto (fun i ↦ (C * R ^ k) * N (n i) s) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, mul_zero] using hlim.const_mul (C * R ^ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ lpNorm_nonneg)
    (fun i ↦ lpNorm_le_mul_of_ae_norm_le_mul hC' (hmem (n i)) (hm i) (hnorm i))

/-- The encoded field and time derivative have a common subsequence with
almost-everywhere spatial Sobolev convergence for all fixed caps.
The two components use losses zero and one, respectively. -/
theorem exists_subseq_ae_tendsto_lpNorm_backwardCappedSobolevProfile_joint
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) {u : ℕ → J[a] × J[a]} {v : J[a] × J[a]}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ s ∂μ[a],
      ∀ (A : ℝ) (j j' : ℕ), j ≤ 4 → j' ≤ 3 →
        ∀ (R : ℝ), 0 ≤ R → ∀ k : ℕ,
          Tendsto (fun i ↦ lpNorm (fun ξ ↦ backwardCappedSobolevProfile h δ γ S t A 0 j R k
            (⇑((u (n i)).1 - v.1)) (s, ξ)) 2 volume) atTop (𝓝 0) ∧
          Tendsto (fun i ↦ lpNorm (fun ξ ↦ backwardCappedSobolevProfile h δ γ S t A 1 j' R k
            (⇑((u (n i)).2 - v.2)) (s, ξ)) 2 volume) atTop (𝓝 0) := by
  have hzlim : Tendsto (fun i ↦ (u i).1) atTop (𝓝 v.1) :=
    (continuous_fst.tendsto v).comp hu
  have hdlim : Tendsto (fun i ↦ (u i).2) atTop (𝓝 v.2) :=
    (continuous_snd.tendsto v).comp hu
  obtain ⟨n, hn, hz⟩ :=
    exists_subseq_ae_tendsto_lpNorm_backwardCappedSobolevProfile_sub (γ := γ) hh hδ ht hS ha hzlim
  obtain ⟨m, hm, hd⟩ :=
    exists_subseq_ae_tendsto_lpNorm_backwardCappedSobolevProfile_sub (γ := γ) hh hδ ht hS ha
      (hdlim.comp hn.tendsto_atTop)
  refine ⟨n ∘ m, hn.comp hm, ?_⟩
  filter_upwards [hz, hd] with s hzs hds
  intro A j j' hj hj' R hR k
  exact ⟨((hzs A 0 j (by omega) R hR k).2).comp hm.tendsto_atTop,
    (hds A 1 j' (by omega) R hR k).2⟩

end NLW
