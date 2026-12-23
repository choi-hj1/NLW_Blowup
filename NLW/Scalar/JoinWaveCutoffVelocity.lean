module

public import NLW.Scalar.JoinLowVelocity
public import NLW.Scalar.JoinWaveTestPair
public import NLW.Scalar.TerminalIteration

import NLW.Scalar.TerminalPhysical
import NLW.Scalar.TerminalProduct
import NLW.Scalar.WeightedProduct
import Mathlib.Tactic.Ring

/-! # Weak velocity of the localized terminal wave

The fixed spatial multiplier is transported to the physical test. The actual
backward regular profiles control the integrability of both localized fields.
-/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "λ₀" => japaneseBracket
local notation "FT" => backwardWaveSpatialFourier
local notation "Dt" => backwardWavePhysicalTimeDerivative

private theorem join_cutoff_tail_prod (a : ℝ) : μ[a] = (ν[a]).prod volume := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem measurable_join_cutoff_bracket : Measurable (fun q : ST ↦ λ₀ q.2) :=
  lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd

/-- The regular backward displacement and velocity both have three unweighted
spatial powers on the open tail at any baseline at least `20 * δ`. -/
theorem joinWave_memLp_order_three_of_regular
    {A t : ℕ → ℝ} {h δ γ a : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hγ : 20 * δ ≤ γ)
    (ha : 0 ≤ a) (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    {z dz : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hzreg : MemLp (fun q ↦ (backwardWaveWeight h δ γ A t 0 q.1 *
      d4 (sourceScheduleScale h δ q.1) (λ₀ q.2)) • z q) 2 μ[a])
    (hdzreg : MemLp (fun q ↦ (backwardWaveWeight h δ γ A t 0 q.1 *
      (d4 (sourceScheduleScale h δ q.1) (λ₀ q.2) * (λ₀ q.2)⁻¹)) • dz q) 2 μ[a]) :
    MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • z q) 2 μ[a] ∧
    MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • dz q) 2 μ[a] := by
  let H := sourceScheduleScale h δ
  let U := backwardWaveWeight h δ γ A t 0
  have htmem : ∀ᵐ q ∂μ[a], q.1 ∈ Ioi a := by
    rw [join_cutoff_tail_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have htbound : ∀ s ∈ Ioi a, h ^ (20 : ℕ) ≤ U s * H s ^ (20 : ℕ) := by
    intro s hs
    have hs₀ : 0 ≤ s := ha.trans (le_of_lt hs)
    have hexpo : γ * s ≤ smoothLevelLimit γ (δ / 32) A t s := by
      rw [← sourceFullExponent_eq_smoothLevelLimit ht hstarts, sourceFullExponent]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
        (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ hs₀).1)
    have htime : Real.exp (20 * δ * s) ≤ U s := by
      have hle := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hγ hs₀).trans hexpo)
      change Real.exp _ ≤ backwardWaveWeight h δ γ A t 0 s
      rw [backwardWaveWeight, zpow_zero, mul_one]
      exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_rpow (hL s hs) (by norm_num)))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right htime (pow_nonneg
      (mul_pos hh (Real.exp_pos _)).le _))
    rw [show H s = h * Real.exp (-δ * s) from rfl, mul_pow, ← Real.exp_mul_natCast,
      mul_left_comm, ← Real.exp_add]
    rw [show 20 * δ * s + -δ * s * ((20 : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.exp_zero, mul_one]
  have hweights : ∀ᵐ q ∂μ[a],
      h ^ (20 : ℕ) * λ₀ q.2 ^ (3 : ℕ) ≤ U q.1 * d4 (H q.1) (λ₀ q.2) ∧
      h ^ (20 : ℕ) * λ₀ q.2 ^ (3 : ℕ) ≤ U q.1 * (d4 (H q.1) (λ₀ q.2) * (λ₀ q.2)⁻¹) := by
    filter_upwards [htmem] with q hq
    have hd : H q.1 ^ (20 : ℕ) * λ₀ q.2 ^ (4 : ℕ) ≤ d4 (H q.1) (λ₀ q.2) := by
      rw [d4, mul_pow, ← pow_mul]
      exact le_add_of_nonneg_left zero_le_one
    have hbr := japaneseBracket_pos q.2
    have hu : 0 ≤ U q.1 := by
      change 0 ≤ backwardWaveWeight h δ γ A t 0 q.1
      rw [backwardWaveWeight, zpow_zero, mul_one]
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hL _ hq)) _) (Real.exp_pos _).le
    have hv : h ^ (20 : ℕ) * λ₀ q.2 ^ (4 : ℕ) ≤ U q.1 * d4 (H q.1) (λ₀ q.2) :=
      (mul_le_mul_of_nonneg_right (htbound _ hq) (pow_nonneg hbr.le 4)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hu)
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_japaneseBracket _)
      (by decide : 3 ≤ 4)) (pow_nonneg hh.le _)).trans hv, ?_⟩
    rw [← mul_assoc, mul_comm (U q.1 * d4 _ _) (λ₀ q.2)⁻¹]
    apply (le_inv_mul_iff₀ hbr).2
    rw [mul_left_comm, mul_comm (λ₀ q.2) (λ₀ q.2 ^ (3 : ℕ)), ← pow_succ]
    exact hv
  have hstrip {u : ST → ℂ} (hu : Measurable u) {m : ST → ℝ}
      (hm : MemLp (fun q ↦ m q • u q) 2 μ[a])
      (hle : ∀ᵐ q ∂μ[a], h ^ (20 : ℕ) * λ₀ q.2 ^ (3 : ℕ) ≤ m q) :
      MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • u q) 2 μ[a] := by
    refine hm.of_le_mul (c := (h ^ (20 : ℕ))⁻¹)
      (((measurable_join_cutoff_bracket.pow_const (3 : ℕ)).smul hu).aestronglyMeasurable) ?_
    filter_upwards [hle] with q hq
    have hpos : 0 < h ^ (20 : ℕ) := pow_pos hh _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _),
      Real.norm_of_nonneg ((mul_nonneg hpos.le (pow_nonneg (japaneseBracket_pos _).le _)).trans hq),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hpos).2 hq) (norm_nonneg _)
  exact ⟨hstrip hz hzreg (hweights.mono fun _ hq ↦ hq.1),
    hstrip hdz hdzreg (hweights.mono fun _ hq ↦ hq.2)⟩

private theorem join_cutoff_memLp_zero {a : ℝ} {u : ST → ℂ} (hu : Measurable u)
    (hu₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • u q) 2 μ[a]) : MemLp u 2 μ[a] := by
  refine hu₃.mono hu.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket _))

private theorem join_cutoff_ae_integrable {a : ℝ} {u : ST → ℂ} (hu : Measurable u)
    (hu₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • u q) 2 μ[a]) :
    ∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ u (s, ξ)) := by
  rw [join_cutoff_tail_prod] at hu₃
  have hm : Measurable (fun q : ST ↦ λ₀ q.2 ^ (3 : ℕ) • u q) :=
    (measurable_join_cutoff_bracket.pow_const _).smul hu
  have hs := ((memLp_two_prod_iff_slice hm).mp hu₃).1
  filter_upwards [hs] with s hs
  apply integrable_fourier_of_memLp_japaneseBracket_cube_weighted
  simpa only [show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast] using hs

private theorem join_cutoff_inverse_memLp_and_pairing {a : ℝ} {u : ST → ℂ}
    (hu : Measurable u) (hu₂ : MemLp u 2 μ[a])
    (hu₁ : ∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ u (s, ξ))) :
    let U := fun q : ST ↦ 𝓕⁻ (fun ξ ↦ u (q.1, ξ)) q.2
    MemLp U 2 μ[a] ∧ ∀ {f : ST → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (fun q ↦ U q * conj (f q)) μ[a] ∧
      (∫ q, U q * conj (f q) ∂μ[a]) = joinWaveSelectionPairing a f u := by
  classical
  intro U
  have hU : Measurable U := measurable_fourierInv_spatial_slices (u := fun s ξ ↦ u (s, ξ)) hu
  rw [join_cutoff_tail_prod] at hu₂
  obtain ⟨hs, hn⟩ := (memLp_two_prod_iff_slice hu).mp hu₂
  let v (s : ℝ) : Lp ℂ 2 (volume : Measure Space) :=
    if h : MemLp (fun ξ ↦ u (s, ξ)) 2 volume then 𝓕⁻ (h.toLp _) else 0
  have hv : ∀ᵐ s ∂ν[a], v s =ᵐ[volume] fun x ↦ U (s, x) := by
    filter_upwards [hs, hu₁] with s hs hi
    simpa only [v, dite_eq_left hs] using fourierInv_toLp_ae_eq hi hs
  have hF : ∀ᵐ s ∂ν[a], (𝓕 (v s) : Lp ℂ 2 (volume : Measure Space)) =ᵐ[volume]
      fun ξ ↦ u (s, ξ) := by
    filter_upwards [hs] with s hs
    simpa only [v, dite_eq_left hs, fourier_fourierInv_eq] using hs.coeFn_toLp
  have hU₂ : MemLp U 2 ((ν[a]).prod volume) := by
    refine (memLp_two_prod_iff_slice hU).mpr ⟨hv.mono fun s h ↦ (Lp.memLp (v s)).ae_eq h, ?_⟩
    refine hn.ae_eq ?_
    filter_upwards [hv, hF] with s hs hs'
    change lpNorm (fun ξ ↦ u (s, ξ)) 2 volume = lpNorm (fun x ↦ U (s, x)) 2 volume
    simp only [lpNorm, ← eLpNorm_congr_ae hs, ← eLpNorm_congr_ae hs', ← Lp.norm_def,
      Lp.norm_fourier_eq]
  refine ⟨(join_cutoff_tail_prod a).symm ▸ hU₂, ?_⟩
  intro f hf hfc
  have hf₂ : MemLp (fun q ↦ conj (f q)) 2 ((ν[a]).prod volume) :=
    (contDiff_weightedPhysicalTest_conj hf).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_weightedPhysicalTest_conj hfc)
  have hi : Integrable (fun q ↦ U q * conj (f q)) ((ν[a]).prod volume) :=
    hU₂.integrable_mul hf₂
  have hu₂' : MemLp u 2 μ[a] := (join_cutoff_tail_prod a).symm ▸ hu₂
  have hI : Integrable (fun q : ST ↦ u q * conj (𝓕 (fun x ↦ f (q.1, x)) q.2))
      ((ν[a]).prod volume) := by
    simpa only [join_cutoff_tail_prod, backwardWaveSpatialFourier, RCLike.inner_apply]
      using joinWaveSelection_integrable_fieldPairing hf hfc hu₂'
  refine ⟨(join_cutoff_tail_prod a).symm ▸ hi, ?_⟩
  rw [joinWaveSelectionPairing, join_cutoff_tail_prod]
  simpa only [backwardWaveSpatialFourier, RCLike.inner_apply] using
    integral_physical_eq_fourier_of_slice hf hfc hv hF hi hI

private theorem join_cutoff_dt_mul {c : Space → ℂ} (hc : ContDiff ℝ ∞ c) {f : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    Dt (fun q ↦ c q.2 * f q) = fun q ↦ c q.2 * Dt f q := by
  funext q
  have hp := (hc.differentiable (by simp) q.2).hasFDerivAt.comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have he := congrArg (fun D : ST →L[ℝ] ℂ ↦ D (1, 0))
    (hp.mul (hf.differentiable (by simp) q).hasFDerivAt).fderiv
  change (fderiv ℝ (fun p : ST ↦ c p.2 * f p) q) (1, 0) =
    c q.2 * (fderiv ℝ f q) (1, 0) + f q * (fderiv ℝ c q.2) 0 at he
  simpa only [map_zero, mul_zero, add_zero, backwardWavePhysicalTimeDerivative] using he

/-- Spatial localization of the backward weak derivative, in ordinary physical
integrals and with the same localized Fourier profiles used in the graph join. -/
theorem joinWaveCutoffVelocity_weak_test_identity {a : ℝ} (ψ : 𝓢(Space, ℂ))
    {z dz : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hz₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • z q) 2 μ[a])
    (hdz₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • dz q) 2 μ[a])
    (hweak : ∀ f : ST → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi a ×ˢ (univ : Set Space) →
      joinWaveSelectionPairing a f dz = -joinWaveSelectionPairing a (Dt f) z)
    {f : ST → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioi a ×ˢ (univ : Set Space)) :
    let L := fun q : ST ↦ ψ q.2 * 𝓕⁻ (fun ξ ↦ z (q.1, ξ)) q.2 * conj (Dt f q)
    let V := fun q : ST ↦ ψ q.2 * 𝓕⁻ (fun ξ ↦ dz (q.1, ξ)) q.2 * conj (f q)
    Integrable L μ[a] ∧ Integrable V μ[a] ∧
      (∫ q, L q ∂μ[a]) = -(∫ q, V q ∂μ[a]) ∧
      (∫ q, L q ∂μ[a]) = joinWaveSelectionPairing a (Dt f)
        (fun q ↦ scalarSpatialCutoffFourier ψ z q.1 q.2) ∧
      (∫ q, V q ∂μ[a]) = joinWaveSelectionPairing a f
        (fun q ↦ scalarSpatialCutoffFourier ψ dz q.1 q.2) := by
  intro L V
  have hD : ContDiff ℝ ∞ (Dt f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc : HasCompactSupport (Dt f) := hfc.fderiv_apply ℝ (1, 0)
  have hψbar : ContDiff ℝ ∞ (fun x : Space ↦ conj (ψ x)) :=
    Complex.conjCLE.contDiff.comp ψ.smooth'
  have hp : ContDiff ℝ ∞ (fun q : ST ↦ conj (ψ q.2)) := hψbar.comp contDiff_snd
  let cut (g : ST → ℂ) : ST → ℂ := fun q ↦ conj (ψ q.2) * g q
  have hcutc (g : ST → ℂ) (hg : HasCompactSupport g) : HasCompactSupport (cut g) := hg.mul_left
  have hcuts : tsupport (cut f) ⊆ Ioi a ×ˢ (univ : Set Space) := by
    exact (tsupport_mul_subset_right (f := fun q : ST ↦ conj (ψ q.2)) (g := f)).trans hfs
  have hpull (u : ST → ℂ) (hu : Measurable u)
      (hu₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • u q) 2 μ[a])
      {g : ST → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      let I := fun q : ST ↦ ψ q.2 * 𝓕⁻ (fun ξ ↦ u (q.1, ξ)) q.2 * conj (g q)
      Integrable I μ[a] ∧
        (∫ q, I q ∂μ[a]) = joinWaveSelectionPairing a (cut g) u ∧
        (∫ q, I q ∂μ[a]) = joinWaveSelectionPairing a g
          (fun q ↦ scalarSpatialCutoffFourier ψ u q.1 q.2) := by
    intro I
    have hu₁ := join_cutoff_ae_integrable hu hu₃
    obtain ⟨hi, he⟩ := (join_cutoff_inverse_memLp_and_pairing hu
      (join_cutoff_memLp_zero hu hu₃) hu₁).2 (hp.mul hg) (hcutc g hgc)
    have hEq (q : ST) : 𝓕⁻ (fun ξ ↦ u (q.1, ξ)) q.2 * conj (cut g q) = I q := by
      dsimp only [cut, I]
      rw [map_mul, RCLike.conj_conj, ← mul_assoc, mul_comm _ (ψ q.2)]
    let ucut : ST → ℂ := fun q ↦ scalarSpatialCutoffFourier ψ u q.1 q.2
    have hucm : Measurable ucut := measurable_scalarSpatialCutoffFourier ψ hu
    have huc₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • ucut q) 2 μ[a] := by
      rw [join_cutoff_tail_prod] at hu₃ ⊢
      exact memLp_scalarSpatialCutoffFourier ψ hu 3 hu₃
    have hrep : (fun q : ST ↦ 𝓕⁻ (fun ξ ↦ ucut (q.1, ξ)) q.2 * conj (g q)) =ᵐ[μ[a]] I := by
      rw [join_cutoff_tail_prod]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu₁] with q hq
      exact congrArg (· * conj (g q)) (fourierInv_scalarSpatialCutoffFourier ψ hq q.2)
    refine ⟨hi.congr (ae_of_all _ hEq), (integral_congr_ae (ae_of_all _ hEq)).symm.trans he, ?_⟩
    exact (integral_congr_ae hrep).symm.trans
      ((join_cutoff_inverse_memLp_and_pairing hucm (join_cutoff_memLp_zero hucm huc₃)
        (join_cutoff_ae_integrable hucm huc₃)).2 hg hgc).2
  obtain ⟨hiL, hLc, hLF⟩ := hpull z hz hz₃ hD hDc
  obtain ⟨hiV, hVc, hVF⟩ := hpull dz hdz hdz₃ hf hfc
  refine ⟨hiL, hiV, ?_, hLF, hVF⟩
  have hdt : Dt (cut f) = cut (Dt f) := join_cutoff_dt_mul hψbar hf
  rw [hLc, hVc, ← hdt]
  rw [hweak (cut f) (hp.mul hf) (hcutc f hfc) hcuts, neg_neg]

local notation "Tests" => spacetimeTests Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The low product rule and the localized terminal velocity give one weak identity
on the open tail. The terminal contribution is an ordinary physical pairing.
The two low velocity summands use the low symbol and its time derivative, with
the same fixed exterior multiplier as the terminal contribution. -/
theorem joinWaveCutoffVelocity_joinLow_weak_test_identity
    {a h δ : ℝ} (hh : 0 < h) (ρ ψ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ))
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ s)⁻¹)
    (W G : ℝ → L²)
    (hW : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a →
      Integrable (fun s ↦ (𝓕⁻ (W s : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f s)) ν[a])
    (hG : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a →
      Integrable (fun s ↦ physicalHnegOneSlice (G s) (joinSpatialTestSlice f s)) ν[a])
    (hweakLow : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a →
      (∫ s, (𝓕⁻ (W s : 𝓢'(Space, ℂ))) (joinSpatialTestSlice (spacetimeTestDt f) s) ∂ν[a]) =
        -(∫ s, physicalHnegOneSlice (G s) (joinSpatialTestSlice f s) ∂ν[a]))
    {z dz : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hz₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • z q) 2 μ[a])
    (hdz₃ : MemLp (fun q ↦ λ₀ q.2 ^ (3 : ℕ) • dz q) 2 μ[a])
    (hweakTerminal : ∀ f : ST → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi a ×ˢ (univ : Set Space) →
      joinWaveSelectionPairing a f dz = -joinWaveSelectionPairing a (Dt f) z)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    let M := joinTestMul (ψ.smooth'.comp contDiff_snd)
    let L := joinLowFourierTestPair (joinLowSymbol ρ h δ) W (M (spacetimeTestDt f))
    let V := joinLowFourierTestPair
      (fun q ↦ joinLowSymbol ρ h δ q * (λ₀ q.2 : ℂ)) G (M f)
    let J := joinLowFourierTestPair (joinLowSymbolDt ρ h δ) W (M f)
    let Z := fun s ↦ ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ z (s, ξ)) x * (spacetimeTestDt f).val (s, x)
    let DZ := fun s ↦ ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ dz (s, ξ)) x * f.val (s, x)
    Integrable (fun s ↦ L s + Z s) ν[a] ∧
      Integrable (fun s ↦ (V s + J s) + DZ s) ν[a] ∧
      (∫ s, L s + Z s ∂ν[a]) = -(∫ s, (V s + J s) + DZ s ∂ν[a]) := by
  intro M L V J Z DZ
  have hl := joinLowVelocity_weak_test_identity hh ρ ψ hρ hlate W G hW hG hweakLow f hf
  change Integrable L ν[a] ∧ Integrable V ν[a] ∧ Integrable J ν[a] ∧
    (∫ s, L s ∂ν[a]) = -(∫ s, V s + J s ∂ν[a]) at hl
  obtain ⟨hiL, hiV, hiJ, heLow⟩ := hl
  let fbar : ST → ℂ := fun q ↦ conj (f.val q)
  have hfb : ContDiff ℝ ∞ fbar := contDiff_weightedPhysicalTest_conj f.property.1
  have hfbc : HasCompactSupport fbar := hasCompactSupport_weightedPhysicalTest_conj f.property.2
  have hfbs : tsupport fbar ⊆ Ioi a ×ˢ (univ : Set Space) := by
    apply Subset.trans (closure_mono (t := Function.support (f : ST → ℂ)) ?_)
    · intro q hq
      exact ⟨hf ⟨q, hq, rfl⟩, mem_univ _⟩
    · intro q hq hz
      exact hq (by change conj (f.val q) = 0; rw [show f.val q = 0 from hz, map_zero])
  have hbarDt (q : ST) : Dt fbar q = conj ((spacetimeTestDt f).val q) :=
    congrArg (fun D : ST →L[ℝ] ℂ ↦ D (1, 0))
      (Complex.conjCLE.comp_fderiv (f := (f : ST → ℂ)) (x := q))
  have hTerm := joinWaveCutoffVelocity_weak_test_identity ψ hz hdz hz₃ hdz₃ hweakTerminal
    hfb hfbc hfbs
  dsimp only at hTerm
  simp only [hbarDt, fbar, RCLike.conj_conj] at hTerm
  obtain ⟨hiZ, hiDZ, heTerm, _, _⟩ := hTerm
  rw [join_cutoff_tail_prod] at hiZ hiDZ heTerm
  rw [integral_prod _ hiZ, integral_prod _ hiDZ] at heTerm
  have hiZ' : Integrable Z ν[a] := hiZ.integral_prod_left
  have hiDZ' : Integrable DZ ν[a] := hiDZ.integral_prod_left
  have heTerm' : (∫ s, Z s ∂ν[a]) = -(∫ s, DZ s ∂ν[a]) := heTerm
  have hiVJ : Integrable (fun s ↦ V s + J s) ν[a] := hiV.add hiJ
  refine ⟨hiL.add hiZ', hiVJ.add hiDZ', ?_⟩
  rw [integral_add hiL hiZ', integral_add hiVJ hiDZ', heLow, heTerm', neg_add]

end NLW
