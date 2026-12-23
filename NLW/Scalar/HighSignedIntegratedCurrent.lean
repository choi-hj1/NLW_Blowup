module

public import NLW.Scalar.HighSignedReconstruction
public import NLW.Scalar.PositivePairingCore
public import NLW.Scalar.PositiveSchwartzDisplacement
public import NLW.Scalar.HighSignMass
public import NLW.Scalar.HighGraphTransportLimit

import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Ring

/-! # Integrated tests of the high-frequency signed current

The estimates are in time and Fourier frequency, with the time measure allowed
to be restricted to a slab. The slow test uses a compact magnitude coordinate.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff Convolution Matrix

local notation "J" => japaneseBracket

private theorem norm_signed_spacetime_pairing_le {X : Type*} [MeasurableSpace X]
    {σ : Measure X} {u v : X → ℂ} (hu : MemLp u 2 σ) (hv : MemLp v 2 σ) :
    ‖∫ x, v x * star (u x) ∂σ‖ ≤ lpNorm v 2 σ * lpNorm u 2 σ := by
  have hle := norm_integral_le_integral_norm (μ := σ) (fun x ↦ v x * star (u x))
  simp only [norm_mul, norm_star] at hle
  refine hle.trans ?_
  have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (ht.symm ▸ hv) (ht.symm ▸ hu)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hv.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

/-- The upper Fourier commutator disappears in the integrated current pairing
against any uniformly bounded spacetime L² family. -/
theorem tendsto_integral_high_signed_upper_cutoff_commutator
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → ℂ} {v : ℝ × Space → ℂ}
    {u : ℝ → ℝ × Space → ℂ} {M : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hqA : ∀ᵐ t ∂τ, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (τ.prod volume))
    (hu : ∀ᶠ R in atTop, MemLp (u R) 2 (τ.prod volume) ∧
      lpNorm (u R) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun R : ℝ ↦ ∫ p : ℝ × Space,
      (∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) (q p.1)
        (fun y ↦ v (p.1, y)) p.2 z ∂σ) * star (u R p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let W (R : ℝ) (p : ℝ × Space) := ∫ z, highCutoffCommutatorKernel R⁻¹ χ
    (fun _ ↦ 1) (q p.1) (fun y ↦ v (p.1, y)) p.2 z ∂σ
  have hlim : Tendsto (fun R ↦ lpNorm (W R) 2 (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_lpNorm_upper_cutoff_commutator_spacetime ha hb hA hL hχ hone hz hq hqA hσ hv hv₂
  have hW (R : ℝ) (hR : 0 < R) : MemLp (W R) 2 (τ.prod volume) := by
    have hK : Measurable (fun p : (ℝ × Space) × Space ↦
        highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) (q p.1.1)
          (fun y ↦ v (p.1.1, y)) p.1.2 p.2) := by
      have hc : Measurable (carrierP χ R⁻¹ : Space → ℝ) :=
        hL.continuous.measurable.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul R⁻¹)
      have hshift : Measurable (fun p : (ℝ × Space) × Space ↦ p.1.2 - p.2) :=
        measurable_fst.snd.sub measurable_snd
      simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
      exact ((hq.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        (measurable_fst.snd.sub (measurable_snd.fun_const_smul _)))).mul
        (Complex.continuous_ofReal.measurable.comp
          ((hc.comp hshift).sub (hc.comp measurable_fst.snd)))).mul
        (hv.comp (measurable_fst.fst.prodMk hshift))
    have hm : Measurable (W R) := hK.stronglyMeasurable.integral_prod_right'.measurable
    apply (spacetime_memLp_two_of_slice_bound
      (C := A * (b * (L : ℝ) + 1) * ∫ z, ‖z‖ ∂σ)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
      hv₂ hm.aestronglyMeasurable ?_).1
    filter_upwards [hqA] with t hqt ht
    exact (memLp_upper_cutoff_commutator (q := q t) (v := fun x ↦ v (t, x)) hR hb hA hL hχ hz
      (hq.comp ((measurable_const (a := t).prodMk measurable_fst).prodMk measurable_snd)) hqt hσ
      (hv.comp measurable_prodMk_left) ht).2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun R ↦ lpNorm (W R) 2 (τ.prod volume) * M)
    (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hu] with R hR huR
    exact (norm_signed_spacetime_pairing_le huR.1 (hW R hR)).trans
      (mul_le_mul_of_nonneg_left huR.2 lpNorm_nonneg)
  · simpa only [zero_mul] using hlim.mul_const M

/-- Removing the upper Fourier cutoff after forming the tested equation
costs a vanishing error when the order-one term is moved past that cutoff. -/
theorem tendsto_integral_high_signed_upper_cutoff_ordering_error
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → ℂ} {v : ℝ × Space → ℂ}
    {u : ℝ → ℝ × Space → ℂ} {M : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hqA : ∀ᵐ t ∂τ, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (τ.prod volume))
    (hu : ∀ᶠ R in atTop, MemLp (u R) 2 (τ.prod volume) ∧
      lpNorm (u R) 2 (τ.prod volume) ≤ M)
    (hvi : ∀ᵐ p : ℝ × Space ∂(τ.prod volume),
      Integrable (fun z ↦ q p.1 z (p.2 - (1 / 2 : ℝ) • z) * v (p.1, p.2 - z)) σ) :
    let P (R : ℝ) (x : Space) := (carrierP χ R⁻¹ x : ℂ)
    Tendsto (fun R : ℝ ↦ ∫ p : ℝ × Space,
      (weylFourierOp σ (q p.1) (fun x ↦ P R x * v (p.1, x)) p.2 -
        P R p.2 * weylFourierOp σ (q p.1) (fun x ↦ v (p.1, x)) p.2) *
          star (u R p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro P
  apply (tendsto_integral_high_signed_upper_cutoff_commutator
    ha hb hA hL hχ hone hz hq hqA hσ hv hv₂ hu).congr
  intro R
  apply integral_congr_ae
  filter_upwards [hvi] with p hp
  have hpχ : Integrable (fun z ↦ q p.1 z (p.2 - (1 / 2 : ℝ) • z) *
      (P R (p.2 - z) * v (p.1, p.2 - z))) σ := by
    refine hp.norm.mono' ?_ (.of_forall fun z ↦ ?_)
    · have hP : Measurable fun z ↦ P R (p.2 - z) :=
        Complex.continuous_ofReal.measurable.comp (hL.continuous.measurable.comp
          ((lipschitzWith_japaneseBracket.continuous.measurable.comp
            (measurable_const.sub measurable_id)).const_mul _))
      refine (hp.aestronglyMeasurable.mul hP.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
      simp only [Pi.mul_apply]
      ring
    · have hχz : carrierP χ R⁻¹ (p.2 - z) ∈ Icc (0 : ℝ) 1 := hχ _
      have hP : ‖P R (p.2 - z)‖ ≤ 1 := by
        change ‖(carrierP χ R⁻¹ (p.2 - z) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχz.1]
        exact hχz.2
      simp only [norm_mul]
      calc
        _ = ‖P R (p.2 - z)‖ *
            (‖q p.1 z (p.2 - (1 / 2 : ℝ) • z)‖ * ‖v (p.1, p.2 - z)‖) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hP
  rw [integral_high_cutoff_commutator_eq _ _ _ _ _ _ hp hpχ]
  simp only [carrierP, Complex.ofReal_one, one_mul, P]

/-- Outside a wider high-frequency plateau, the midpoint support of a
high-frequency test forces a shift of size at least twice the scaled margin. -/
theorem high_signed_forcing_midpoint_separation {H a b : ℝ} (hH : 0 < H)
    {χ : ℝ → ℝ} (hone : ∀ k, b ≤ k → χ k = 1)
    {q : Space → Space → ℂ} (hs : ∀ z x, H * J x < a → q z x = 0)
    (x z : Space) (hz : ‖z‖ < 2 * (a - b) / H) :
    (1 - (carrierP χ H x : ℂ)) * q z (x - (1 / 2 : ℝ) • z) = 0 := by
  by_cases hx : b ≤ H * J x
  · simp [carrierP, hone _ hx]
  have hm := (lipschitzWith_japaneseBracket (E := Space)).dist_le_mul
    (x - (1 / 2 : ℝ) • z) x
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hm
  have hm' := (le_abs_self _).trans hm
  have hdiff := mul_le_mul_of_nonneg_left hm' hH.le
  have hshift := (lt_div_iff₀ hH).mp hz
  rw [hs _ _ (by linarith only [hdiff, hshift, lt_of_not_ge hx]), mul_zero]

/-- The part of a high-frequency Weyl test discarded by a wider output
plateau is bounded in spacetime by the separated shift tail of its envelope. -/
theorem memLp_high_signed_forcing_plateau_complement
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b h : ℝ} {H : ℝ → ℝ} {χ : ℝ → ℝ} {A : Space → ℝ}
    {q : ℝ × Space × Space → ℂ} {u : ℝ × Space → ℂ}
    (hh : 0 < h) (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hHm : Measurable H) (hχm : Measurable χ) (hχ : ∀ k, χ k ∈ Icc (0 : ℝ) 1)
    (hone : ∀ k, b ≤ k → χ k = 1)
    (hq : Measurable q) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A σ)
    (hb : ∀ᵐ t ∂τ, ∀ᵐ z ∂σ, ∀ x, ‖q (t, z, x)‖ ≤ A z)
    (hs : ∀ᵐ t ∂τ, ∀ z x, H t * J x < a → q (t, z, x) = 0)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
    let w := fun p : ℝ × Space ↦ (1 - (carrierP χ (H p.1) p.2 : ℂ)) *
      timeWeylShiftIntegral σ q u p
    MemLp w 2 (τ.prod volume) ∧ lpNorm w 2 (τ.prod volume) ≤
      (∫ z in {z : Space | 2 * (a - b) / h ≤ ‖z‖}, A z ∂σ) *
        lpNorm u 2 (τ.prod volume) := by
  intro w
  let S := {z : Space | 2 * (a - b) / h ≤ ‖z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  let q' (p : ℝ × Space × Space) :=
    (1 - (carrierP χ (H p.1) (p.2.2 + (1 / 2 : ℝ) • p.2.1) : ℂ)) * q p
  have hq' : Measurable q' := by
    have hm : Measurable (fun p : ℝ × Space × Space ↦
        p.2.2 + (1 / 2 : ℝ) • p.2.1) :=
      measurable_snd.snd.add (measurable_snd.fst.fun_const_smul _)
    unfold q' carrierP
    exact (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
      (hχm.comp ((hHm.comp measurable_fst).mul
        (lipschitzWith_japaneseBracket.continuous.measurable.comp hm))))).mul hq
  have hA' : ∀ᵐ t ∂τ, ∀ᵐ z ∂σ, ∀ x, ‖q' (t, z, x)‖ ≤ S.indicator A z := by
    filter_upwards [hH, hb, hs] with t ht hbt hst
    filter_upwards [hbt] with z hz
    intro x
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have hχx := hχ (H t * J (x + (1 / 2 : ℝ) • z))
      simp only [q', carrierP, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hχx.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hχx.1])).trans (hz x)
    · rw [indicator_of_notMem hzS]
      have hzlt : ‖z‖ < 2 * (a - b) / h := lt_of_not_ge hzS
      have hzHt : ‖z‖ < 2 * (a - b) / H t :=
        (lt_div_iff₀ ht.1).mpr ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)).trans_lt
          ((lt_div_iff₀ hh).mp hzlt))
      have hzero := high_signed_forcing_midpoint_separation ht.1 hone
        (q := fun z x ↦ q (t, z, x)) hst (x + (1 / 2 : ℝ) • z) z hzHt
      rw [add_sub_cancel_right] at hzero
      change ‖(1 - (carrierP χ (H t) (x + (1 / 2 : ℝ) • z) : ℂ)) * q (t, z, x)‖ ≤ 0
      rw [hzero, norm_zero]
  have hAi : Integrable (S.indicator A) σ := hA.indicator hS
  have hC : 0 ≤ ∫ z, S.indicator A z ∂σ :=
    integral_nonneg (indicator_nonneg fun z _ ↦ hA₀ z)
  have hM := memLp_timeWeylShiftIntegral (τ := τ) (ν := σ) 0 0 hq' hu
    (by simpa only [Real.rpow_zero, mul_one] using hA')
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hAi)
    hC (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  have heq : timeWeylShiftIntegral σ q' u = w := by
    funext p
    simp only [timeWeylShiftIntegral, weylShiftIntegral, w, q', sub_add_cancel,
      mul_assoc, integral_const_mul]
  simpa only [sub_zero, spatialFourierWeight_zero, heq, integral_indicator hS] using hM

/-- In a spacetime forcing pairing one can insert the wider high cutoff on
the forcing. The error is controlled by the separated midpoint shift tail. -/
theorem norm_high_signed_forcing_pairing_sub_plateau
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b h : ℝ} {H : ℝ → ℝ} {χ : ℝ → ℝ} {A : Space → ℝ}
    {q : ℝ × Space × Space → ℂ} {u F : ℝ × Space → ℂ}
    (hh : 0 < h) (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hHm : Measurable H) (hχm : Measurable χ) (hχ : ∀ k, χ k ∈ Icc (0 : ℝ) 1)
    (hone : ∀ k, b ≤ k → χ k = 1)
    (hq : Measurable q) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A σ)
    (hb : ∀ᵐ t ∂τ, ∀ᵐ z ∂σ, ∀ x, ‖q (t, z, x)‖ ≤ A z)
    (hs : ∀ᵐ t ∂τ, ∀ z x, H t * J x < a → q (t, z, x) = 0)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hF : MemLp F 2 (τ.prod volume)) :
    let P (p : ℝ × Space) := carrierP χ (H p.1) p.2
    let v := timeWeylShiftIntegral σ q u
    ‖(∫ p, v p * star (F p) ∂(τ.prod volume)) -
      (∫ p, v p * star ((P p : ℂ) * F p) ∂(τ.prod volume))‖ ≤
      (∫ z in {z : Space | 2 * (a - b) / h ≤ ‖z‖}, A z ∂σ) *
        lpNorm u 2 (τ.prod volume) * lpNorm F 2 (τ.prod volume) := by
  intro P v
  obtain ⟨hw, hwle⟩ := memLp_high_signed_forcing_plateau_complement
    hh hH hHm hχm hχ hone hq hA₀ hA hb hs hu hu₂
  have hv₂ : MemLp v 2 (τ.prod volume) := by
    have hv := (memLp_timeWeylShiftIntegral (τ := τ) (ν := σ) 0 0 hq hu
      (by simpa only [Real.rpow_zero, mul_one] using hb)
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
      (C := ∫ z, A z ∂σ) (integral_nonneg hA₀)
      (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
      (by simpa only [spatialFourierWeight_zero] using hu₂)).1
    simpa only [sub_zero, spatialFourierWeight_zero] using hv
  have hPm : Measurable P :=
    hχm.comp ((hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hstar : MemLp (fun p ↦ star (F p)) 2 (τ.prod volume) :=
    hF.mono (continuous_star.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (.of_forall fun p ↦ (norm_star (F p)).le)
  have hpstar : MemLp (fun p ↦ star ((P p : ℂ) * F p)) 2 (τ.prod volume) := by
    apply hF.mono (continuous_star.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.measurable.comp hPm).aestronglyMeasurable.mul
        hF.aestronglyMeasurable))
    refine .of_forall fun p ↦ ?_
    have hp : P p ∈ Icc (0 : ℝ) 1 := hχ (H p.1 * J p.2)
    change ‖star ((P p : ℂ) * F p)‖ ≤ ‖F p‖
    rw [norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  have hi₁ : Integrable (fun p ↦ v p * star (F p)) (τ.prod volume) :=
    hv₂.integrable_mul (q := 2) hstar
  have hi₂ : Integrable (fun p ↦ v p * star ((P p : ℂ) * F p)) (τ.prod volume) :=
    hv₂.integrable_mul (q := 2) hpstar
  rw [← integral_sub hi₁ hi₂]
  have heq (p : ℝ × Space) : v p * star (F p) - v p * star ((P p : ℂ) * F p) =
      ((1 - (P p : ℂ)) * v p) * star (F p) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [heq]
  exact (norm_signed_spacetime_pairing_le hF hw).trans
    (mul_le_mul_of_nonneg_right hwle lpNorm_nonneg)

/-- For the graph test the coefficient in the slow derivative is the exact
scale rate `δ + N'/N`. The drift acts on the same evaluated test, including
at the chart face where the reciprocal scale is zero. -/
theorem high_signed_slow_add_graph_drift
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : P × (TorusPhase × E) → E →L[ℝ] E}
    {B : P × (TorusPhase × E) → E} {Q : ResolvedRayPhase E → ℝ}
    {H N : ℝ → ℝ} {p : ℝ → P} {phase : ℝ → TorusPhase}
    {a δ n' R e : ℝ} {pd : P} {Ω : ℝ × ℝ} {y ξ : E}
    (hHpos : 0 < H a) (hNpos : 0 < N a) (hR : 0 < R)
    (hH : HasDerivAt H (-δ * H a) a) (hN : HasDerivAt N n' a)
    (hp : HasDerivAt p pd a)
    (hphase : HasDerivAt phase (torusAngularVelocity Ω (phase a)) a)
    (hb : ContDiff ℝ ∞ b) (hQ : ContDiff ℝ ∞ Q) (hξ : ξ ≠ 0)
    (hm : 0 < e + inner ℝ (b (p a, phase a, y) ξ) ξ) :
    let τ := N a / H a / R
    let z : TorusRayPhase E := (phase a, y, ξ)
    deriv (fun t ↦ highGraphChartTest b Q ((p t, N t / H t / R, e), phase t, y, ξ)) a +
      fderiv ℝ (highGraphChartTest b Q) ((p a, τ, e), z)
        (0, highGraphHamilton (graphHamiltonianM (fun w ↦ B (p a, w))) z) =
    (highGraphChartTransport b B Q Ω δ (((p a, τ, e), pd, n' / N a), z)).2 := by
  intro τ z
  rw [(hasDerivAt_high_graph_chart_test_slow_time hHpos hNpos hR hH hN hp hphase hb hQ hξ hm).deriv]
  rw [← map_add]
  simp only [τ, z, highGraphChartTransport, Prod.mk_add_mk, add_zero]

/-- The slow chart derivative is independent of the scale rate on the
reciprocal-zero face corresponding to infinite magnitude. -/
theorem high_signed_chart_transport_rate_at_infinity
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (B : P × (TorusPhase × E) → E) (Q : ResolvedRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ e r s : ℝ) (p pd : P) (z : TorusRayPhase E) :
    highGraphChartTransport b B Q Ω δ (((p, 0, e), pd, r), z) =
    highGraphChartTransport b B Q Ω δ (((p, 0, e), pd, s), z) := by
  simp only [highGraphChartTransport, mul_zero]

/-- The surviving sum of the original diagonal tests is twice the sum of the
free-sign diagonal tests. The two original entries carry opposite mixed terms. -/
theorem high_signed_hamilton_diagonal_sum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (z₁ z₂ : E) :
    let u := highSignPlus z₁ z₂
    let v := highSignMinus z₁ z₂
    ((⟪z₁, A z₁⟫_ℂ).re + (⟪z₂, A z₂⟫_ℂ).re) / 2 =
      (⟪u, A u⟫_ℂ).re + (⟪v, A v⟫_ℂ).re := by
  intro u v
  obtain ⟨h₁, h₂, _⟩ := high_sign_test_decomposition A hA z₁ z₂
  change (⟪z₁, A z₁⟫_ℂ).re = (⟪u, A u⟫_ℂ).re + (⟪v, A v⟫_ℂ).re +
    2 * (⟪v, A u⟫_ℂ).re at h₁
  change (⟪z₂, A z₂⟫_ℂ).re = (⟪u, A u⟫_ℂ).re + (⟪v, A v⟫_ℂ).re -
    2 * (⟪v, A u⟫_ℂ).re at h₂
  rw [h₁, h₂]
  ring

/-- The fixed reciprocal cutoff in the upper potential preserves the exact
zeroth-order current cancellation at every phase-space point. -/
theorem high_signed_cutoff_generator_zeroth (χ : ℝ → ℝ) (H V lam : ℝ) (Q : ℂ) :
    let G := highSignedGenerator H lam (χ (H * lam) * V)
    Gᴴ * (Q • hillCurrentMatrix) + (Q • hillCurrentMatrix) * G = 0 :=
  high_signed_generator_zeroth H lam (χ (H * lam) * V) Q

/-- The two diagonal Hamilton pairings and the signed pairing decompose
exactly for the actual cutoff displacement and drift velocity in Fourier L². -/
theorem positiveFrequencyState_high_sign_test_decomposition
    {ν : Measure Space} {q : Space → Space → ℂ} {χ : ℝ → ℝ}
    {H a : ℝ} {w v : Space → ℂ} {A : Space → ℝ}
    (hH : 0 ≤ H) (ha : 0 < a) (hχm : Measurable χ) (hv : Measurable v)
    (hχ : ∀ t, |χ t| ≤ 1) (hz : ∀ t, t ≤ a → χ t = 0)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ᵐ z ∂ν, ∀ x, ‖q z x‖ ≤ A z * J x)
    (hA : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hw : MemLp (fun x ↦ J x • w x) 2 volume)
    (hv₂ : MemLp (fun x ↦ carrierR H x • v x) 2 volume)
    (T : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space))
    (hT : (T : Lp ℂ 2 (volume : Measure Space) →ₗ[ℂ] Lp ℂ 2 (volume : Measure Space)).IsSymmetric) :
    let Z := positiveFrequencyState ν q χ H w v
    let hZ := memLp_positiveFrequencyState hH ha hχm hv hχ hz hq hqA hA hw hv₂
    let z₁ := hZ.1.toLp Z.1
    let z₂ := hZ.2.1.toLp Z.2
    let yPlus := highSignPlus z₁ z₂
    let yMinus := highSignMinus z₁ z₂
    let p := (⟪yPlus, T yPlus⟫_ℂ).re
    let m := (⟪yMinus, T yMinus⟫_ℂ).re
    let mix := (⟪yMinus, T yPlus⟫_ℂ).re
    (⟪z₁, T z₁⟫_ℂ).re = p + m + 2 * mix ∧
      (⟪z₂, T z₂⟫_ℂ).re = p + m - 2 * mix ∧
      (⟪z₁, T z₂⟫_ℂ).im = p - m := by
  intro Z hZ z₁ z₂ yPlus yMinus p m mix
  exact high_sign_test_decomposition T hT z₁ z₂

private theorem signed_nonneg_of_le_bracket {a c e : ℝ} {x : Space}
    (h : a ≤ c * J x ^ e) (ha : 0 ≤ a) : 0 ≤ c :=
  nonneg_of_mul_nonneg_left (ha.trans h) (Real.rpow_pos_of_pos (japaneseBracket_pos x) e)

section CurrentDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem hasDerivAt_signed_clm_apply {A : ℝ → E →L[ℂ] E} {A' : E →L[ℂ] E}
    {z : ℝ → E} {z' : E} {t : ℝ} (hA : HasDerivAt A A' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ A s (z s)) (A' (z t) + A t z') t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hr : HasDerivAt (fun s ↦ (A s).restrictScalars ℝ) (A'.restrictScalars ℝ) t :=
    restrict.hasFDerivAt.comp_hasDerivAt t hA
  exact hr.clm_apply hz

private theorem contDiff_signed_current {A : ℝ → E →L[ℂ] E} {z₁ z₂ : ℝ → E}
    (hA : ContDiff ℝ 1 A) (h₁ : ContDiff ℝ 1 z₁) (h₂ : ContDiff ℝ 1 z₂) :
    ContDiff ℝ 1 (fun t ↦ (⟪z₁ t, A t (z₂ t)⟫_ℂ).im) := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hr : ContDiff ℝ 1 (fun t ↦ (A t).restrictScalars ℝ) := restrict.contDiff.comp hA
  have hApp : ContDiff ℝ 1 (fun t ↦ A t (z₂ t)) := hr.clm_apply h₂
  exact Complex.imCLM.contDiff.comp (h₁.inner ℂ hApp)

/-- In the differentiated two-row current the real dispersion operators enter
only through commutators. The upper potential is included in `K` and has
the same cancellation as the free part. -/
theorem hasDerivAt_high_signed_current_of_rows
    {t r c : ℝ} {A : ℝ → E →L[ℂ] E} {A' D L K : E →L[ℂ] E}
    {z₁ z₂ : ℝ → E} {F₁ F₂ : E}
    (hA : HasDerivAt A A' t)
    (hAs : ((A t) : E →ₗ[ℂ] E).IsSymmetric)
    (hLs : (L : E →ₗ[ℂ] E).IsSymmetric) (hKs : (K : E →ₗ[ℂ] E).IsSymmetric)
    (hD : ∀ x y, ⟪D x, y⟫_ℂ = -⟪x, D y⟫_ℂ)
    (hz₁ : HasDerivAt z₁ (D (z₁ t) + L (z₂ t) + (r : ℂ) • z₁ t + F₁) t)
    (hz₂ : HasDerivAt z₂ (D (z₂ t) - K (z₁ t) + ((-2 * c : ℝ) : ℂ) • z₂ t + F₂) t) :
    HasDerivAt (fun a ↦ (⟪z₁ a, A a (z₂ a)⟫_ℂ).im)
      ((⟪z₁ t, A' (z₂ t) + A t (D (z₂ t)) - D (A t (z₂ t))⟫_ℂ).im +
        (r - 2 * c) * (⟪z₁ t, A t (z₂ t)⟫_ℂ).im +
        (⟪z₁ t, K (A t (z₁ t)) - A t (K (z₁ t))⟫_ℂ).im / 2 +
        (⟪z₂ t, L (A t (z₂ t)) - A t (L (z₂ t))⟫_ℂ).im / 2 +
        (⟪F₁, A t (z₂ t)⟫_ℂ).im + (⟪z₁ t, A t F₂⟫_ℂ).im) t := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hz₁.inner ℂ (hasDerivAt_signed_clm_apply hA hz₂))
  apply hd.congr_deriv
  rw [Complex.imCLM_apply]
  have HK : (⟪z₁ t, K (A t (z₁ t))⟫_ℂ).im =
      -(⟪z₁ t, A t (K (z₁ t))⟫_ℂ).im := by
    rw [← hKs.apply_clm, ← inner_conj_symm (K (z₁ t)) (A t (z₁ t)),
      hAs.apply_clm, Complex.conj_im]
  have HL : (⟪z₂ t, L (A t (z₂ t))⟫_ℂ).im =
      -(⟪z₂ t, A t (L (z₂ t))⟫_ℂ).im := by
    rw [← hLs.apply_clm, ← inner_conj_symm (L (z₂ t)) (A t (z₂ t)),
      hAs.apply_clm, Complex.conj_im]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_right,
    inner_smul_left, inner_smul_right, hD, hLs.apply_clm (z₂ t) (A t (z₂ t)),
    Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    neg_zero, HK, HL]
  ring

/-- The two-row signed current balance for a differentiable state tested on a
finite time slab. The potential remains in the upper generator commutator,
and the damping acts on the original signed pairing. -/
theorem integral_high_signed_current_of_rows
    {a b : ℝ} {A D L K : ℝ → E →L[ℂ] E}
    {r c : ℝ → ℝ} {z₁ z₂ F₁ F₂ : ℝ → E}
    (hab : a ≤ b) (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (h₁ : ContDiff ℝ 1 z₁) (h₂ : ContDiff ℝ 1 z₂)
    (hSymA : ∀ t, ((A t) : E →ₗ[ℂ] E).IsSymmetric)
    (hSymL : ∀ t, ((L t) : E →ₗ[ℂ] E).IsSymmetric)
    (hSymK : ∀ t, ((K t) : E →ₗ[ℂ] E).IsSymmetric)
    (hD : ∀ t x y, ⟪D t x, y⟫_ℂ = -⟪x, D t y⟫_ℂ)
    (hz₁ : ∀ t ∈ Icc a b,
      HasDerivAt z₁ (D t (z₁ t) + L t (z₂ t) + (r t : ℂ) • z₁ t + F₁ t) t)
    (hz₂ : ∀ t ∈ Icc a b,
      HasDerivAt z₂ (D t (z₂ t) - K t (z₁ t) + ((-2 * c t : ℝ) : ℂ) • z₂ t + F₂ t) t) :
    (∫ t in a..b,
      (⟪z₁ t, deriv A t (z₂ t) + A t (D t (z₂ t)) - D t (A t (z₂ t))⟫_ℂ).im +
        (r t - 2 * c t) * (⟪z₁ t, A t (z₂ t)⟫_ℂ).im +
        (⟪z₁ t, K t (A t (z₁ t)) - A t (K t (z₁ t))⟫_ℂ).im / 2 +
        (⟪z₂ t, L t (A t (z₂ t)) - A t (L t (z₂ t))⟫_ℂ).im / 2 +
        (⟪F₁ t, A t (z₂ t)⟫_ℂ).im + (⟪z₁ t, A t (F₂ t)⟫_ℂ).im) = 0 := by
  let e (t : ℝ) := (⟪z₁ t, A t (z₂ t)⟫_ℂ).im
  have he : ContDiff ℝ 1 e := contDiff_signed_current hA h₁ h₂
  have hzero (t : ℝ) (ht : t ∉ Ioo a b) : e t = 0 := by
    have hAt := image_eq_zero_of_notMem_tsupport (f := A) (x := t) (fun h ↦ ht (hAs h))
    simp [e, hAt]
  calc
    _ = ∫ t in a..b, deriv e t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (hasDerivAt_high_signed_current_of_rows
        (hA.differentiable one_ne_zero t).hasDerivAt (hSymA t) (hSymL t) (hSymK t)
        (hD t) (hz₁ t ht) (hz₂ t ht)).deriv.symm
    _ = e b - e a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (he.differentiable one_ne_zero t).hasDerivAt)
      ((he.continuous_deriv le_rfl).intervalIntegrable a b)
    _ = 0 := by rw [hzero a (fun h ↦ lt_irrefl a h.1),
      hzero b (fun h ↦ lt_irrefl b h.2), sub_zero]

variable [CompleteSpace E]

/-- For a compactly supported time test the integrated signed current
derivative of the time-mollified weak rows is zero. The cutoff rows can be
used as the input and the right-hand sides of the weak equations. -/
theorem integral_high_signed_mollified_current
    {a₀ b₀ a b r : ℝ} {A : ℝ → E →L[ℂ] E} {ρ : ℝ → ℝ}
    {z₁ z₂ f₁ f₂ : ℝ → E}
    (hab : a ≤ b) (ha₀ : a₀ < a - r) (hb₀ : b + r < b₀)
    (h₁ : LocallyIntegrable z₁ volume) (h₂ : LocallyIntegrable z₂ volume)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Icc (-r) r)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₁ s) = -(∫ s, φ s • f₁ s))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₂ s) = -(∫ s, φ s • f₂ s))
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b) :
    let U₁ (t : ℝ) := ∫ s, ρ (t - s) • z₁ s
    let U₂ (t : ℝ) := ∫ s, ρ (t - s) • z₂ s
    let V₁ (t : ℝ) := ∫ s, ρ (t - s) • f₁ s
    let V₂ (t : ℝ) := ∫ s, ρ (t - s) • f₂ s
    (∫ t in a..b, (⟪U₁ t, deriv A t (U₂ t) + A t (V₂ t)⟫_ℂ).im +
      (⟪V₁ t, A t (U₂ t)⟫_ℂ).im) = 0 := by
  intro U₁ U₂ V₁ V₂
  have hρc : HasCompactSupport ρ := isCompact_Icc.of_isClosed_subset isClosed_closure hρs
  have hu {z : ℝ → E} (hz : LocallyIntegrable z volume) :
      ContDiff ℝ 1 (fun t ↦ ∫ s, ρ (t - s) • z s) := by
    have heq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] z) =
        (fun t ↦ ∫ s, ρ (t - s) • z s) :=
      funext fun _ ↦ convolution_lsmul_swap
    rw [← heq]
    exact hρc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ.of_le (by simp)) hz
  let e (t : ℝ) := (⟪U₁ t, A t (U₂ t)⟫_ℂ).im
  have he : ContDiff ℝ 1 e :=
    contDiff_signed_current hA (show ContDiff ℝ 1 U₁ from hu h₁) (show ContDiff ℝ 1 U₂ from hu h₂)
  have hea : e a = 0 := by
    have haz := image_eq_zero_of_notMem_tsupport (f := A) (x := a)
      (fun h ↦ lt_irrefl a (hAs h).1)
    simp [e, haz]
  have heb : e b = 0 := by
    have hbz := image_eq_zero_of_notMem_tsupport (f := A) (x := b)
      (fun h ↦ lt_irrefl b (hAs h).2)
    simp [e, hbz]
  calc
    _ = ∫ t in a..b, deriv e t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      have hleft := ha₀.trans_le (sub_le_sub_right ht.1 r)
      have hright := (add_le_add_left ht.2 r).trans_lt hb₀
      have H₁ : HasDerivAt U₁ (V₁ t) t :=
        hasDerivAt_time_convolution_of_weak_deriv h₁ hρ hρs hleft hright hw₁
      have H₂ : HasDerivAt U₂ (V₂ t) t :=
        hasDerivAt_time_convolution_of_weak_deriv h₂ hρ hρs hleft hright hw₂
      have HA := (hA.differentiable one_ne_zero t).hasDerivAt
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (H₁.inner ℂ (hasDerivAt_signed_clm_apply HA H₂))
      rw [show deriv e t = _ from hd.deriv]
      exact (Complex.add_im _ _).symm
    _ = e b - e a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (he.differentiable one_ne_zero t).hasDerivAt)
      ((he.continuous_deriv le_rfl).intervalIntegrable a b)
    _ = 0 := by rw [hea, heb, sub_zero]

end CurrentDerivative

private def signedOrderZeroAsOne {q : Space → Space → ℂ} (h : WeylAmplitudeBounds q 0) :
    WeylAmplitudeBounds q 1 where
  measurable := h.measurable
  contDiff := h.contDiff
  C₀ := h.C₀
  C₁ := h.C₁
  C₂ := h.C₂
  norm_le z x := (h.norm_le z x).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by norm_num))
      (signed_nonneg_of_le_bracket (h.norm_le 0 0) (norm_nonneg _)))
  norm_fderiv_le z x := (h.norm_fderiv_le z x).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by norm_num))
      (signed_nonneg_of_le_bracket (h.norm_fderiv_le 0 0) (norm_nonneg _)))
  norm_second_fderiv_le z x := (h.norm_second_fderiv_le z x).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by norm_num))
      (signed_nonneg_of_le_bracket (h.norm_second_fderiv_le 0 0)
        (fderiv ℝ (fderiv ℝ (q 0)) 0).opNorm_nonneg))

private theorem integrable_signed_order_one_moment {μ : Measure Space}
    (h : Integrable (weylPairMoment (-1) (-1)) μ) :
    Integrable (weylPairMoment 0 0) μ := by
  have hm : Continuous (weylPairMoment 0 0) :=
    (continuous_const.mul lipschitzWith_japaneseBracket.continuous).rpow_const
      (fun z ↦ Or.inl (mul_ne_zero (by norm_num) (japaneseBracket_pos z).ne'))
  apply h.mono' hm.aestronglyMeasurable
  refine .of_forall fun z ↦ ?_
  unfold weylPairMoment
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity [japaneseBracket_pos z]) _)]
  apply Real.rpow_le_rpow_of_exponent_le
  · linarith only [one_le_japaneseBracket z]
  · norm_num

private theorem signed_schwartz_remainder_memLp {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν) (v : SchwartzMap Space ℂ) :
    MemLp (weylCommutatorRemainder μ ν q f v) 2 volume := by
  have hv : MemLp (fun x ↦ J x ^ (-1 : ℝ) • v x) 2 volume := by
    apply (v.memLp 2 (by norm_num) volume).mono
      ((continuous_japaneseBracket_rpow (-1)).smul v.continuous).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    change ‖J x ^ (-1 : ℝ) • v x‖ ≤ ‖v x‖
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num))
  exact (memLp_high_signed_commutator_remainder_slice hq hf hμ hν v.continuous.measurable hv).1


/-- Reconstruction of the signed scalar commutator on Schwartz input and test slices. -/
theorem integral_high_signed_commutator_eq_schwartz {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (v g : SchwartzMap Space ℂ)
    (ha : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude q f p η / Complex.I) (μ.prod ν))
    (hb : ∀ η, Integrable (fun z ↦ b z η) ρ)
    (hrec : ∀ y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude q f p x / Complex.I) y η =
      weylShiftSymbol ρ b y η)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude q f p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, (weylFourierOp μ q (weylFourierOp ν f v) x -
      weylFourierOp ν f (weylFourierOp μ q v) x) * star (g x)) =
      (∫ x, weylFourierOp ρ b v x * star (g x)) +
        ∫ x, weylCommutatorRemainder μ ν q f v x * star (g x) := by
  let a (p : Space × Space) (x : Space) := weylPairPoissonAmplitude q f p x / Complex.I
  let P := weylPairIntegral μ ν a v
  let R := weylCommutatorRemainder μ ν q f v
  have he := weyl_fourier_commutator_expansion_schwartz (signedOrderZeroAsOne hq) hf
    (integrable_signed_order_one_moment hμ) (integrable_signed_order_one_moment hν) v
  have hR := signed_schwartz_remainder_memLp hq hf hμ hν v
  have hPg : Integrable (fun x ↦ P x * star (g x)) := by
    apply hA.integral_prod_right.congr
    refine .of_forall fun x ↦ ?_
    simp only [P, weylPairIntegral, ← integral_mul_const, mul_assoc, a]
  have hg : MemLp (fun x ↦ star (g x)) 2 volume :=
    (g.memLp 2 (by norm_num) volume).mono (continuous_star.comp g.continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hRg : Integrable (fun x ↦ R x * star (g x)) := hR.integrable_mul (q := 2) hg
  have hp := integral_weyl_pairing_eq_of_radian_symbols_eq
    (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id ha hb (fun η y ↦ hrec y η)
    v g hA hB
  change (∫ x, P x * star (g x)) = ∫ x, weylFourierOp ρ b v x * star (g x) at hp
  simp_rw [he, add_mul]
  rw [integral_add hPg hRg, hp]

/-- Separating the free Hamilton correction leaves the potential correction and the
quadratic remainder, on Schwartz slices. -/
theorem integral_high_signed_commutator_sub_free_schwartz {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b₀ b₁ : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (v g : SchwartzMap Space ℂ)
    (ha : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude q f p η / Complex.I) (μ.prod ν))
    (hb₀ : ∀ η, Integrable (fun z ↦ b₀ z η) ρ) (hb₁ : ∀ η, Integrable (fun z ↦ b₁ z η) ρ)
    (hrec : ∀ y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude q f p x / Complex.I) y η =
      weylShiftSymbol ρ b₀ y η + weylShiftSymbol ρ b₁ y η)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude q f p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB₀ : Integrable (fun p : Space × Space ↦ b₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume))
    (hB₁ : Integrable (fun p : Space × Space ↦ b₁ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, (weylFourierOp μ q (weylFourierOp ν f v) x -
      weylFourierOp ν f (weylFourierOp μ q v) x) * star (g x)) -
      (∫ x, weylFourierOp ρ b₀ v x * star (g x)) =
      (∫ x, weylFourierOp ρ b₁ v x * star (g x)) +
        ∫ x, weylCommutatorRemainder μ ν q f v x * star (g x) := by
  let b (z ξ : Space) := b₀ z ξ + b₁ z ξ
  have hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume) := by
    apply (hB₀.add hB₁).congr
    exact .of_forall fun p ↦ by
      change _ + _ = b p.1 (p.2 - (1 / 2 : ℝ) • p.1) * _
      simp only [b, add_mul]
  have hb (η : Space) : Integrable (fun z ↦ b z η) ρ := (hb₀ η).add (hb₁ η)
  have hsum (y η : Space) :
      weylShiftSymbol ρ b y η = weylShiftSymbol ρ b₀ y η + weylShiftSymbol ρ b₁ y η := by
    have hm : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
    have hi (c : Space → ℂ) (hc : Integrable c ρ) :
        Integrable (fun z ↦ radianPhase y z * c z) ρ :=
      hc.norm.mono' (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
    simp only [weylShiftSymbol, b, mul_add]
    exact integral_add (hi _ (hb₀ η)) (hi _ (hb₁ η))
  have he := integral_high_signed_commutator_eq_schwartz hq hf hμ hν v g ha hb
    (fun y η ↦ (hrec y η).trans (hsum y η).symm) hA hB
  have hsplit :
      (∫ x, weylFourierOp ρ b v x * star (g x)) =
        (∫ x, weylFourierOp ρ b₀ v x * star (g x)) +
          ∫ x, weylFourierOp ρ b₁ v x * star (g x) := by
    simp only [weylFourierOp, ← integral_mul_const, mul_assoc]
    rw [← integral_add hB₀.integral_prod_right hB₁.integral_prod_right]
    apply integral_congr_ae
    filter_upwards [hB₀.prod_left_ae, hB₁.prod_left_ae] with x hx₀ hx₁
    simp only [b, add_mul]
    exact integral_add hx₀ hx₁
  rw [he, hsplit]
  abel

/-- On escaping Schwartz slices the integrated signed scalar commutator has the
free Hamilton pairing as its leading term. No compact Fourier support is required. -/
theorem tendsto_integral_high_signed_commutator_sub_free_schwartz
    {τ : Measure ℝ} [SFinite τ] {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    {b₀ b₁ : ℕ → ℝ × Space × Space → ℂ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ}
    {A : Space → ℝ} {eta C : ℝ} {N : ℕ → ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hC : 0 ≤ C)
    (hcoeff : ∀ n t, 2 * ((((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
        (hq n t).C₁ * (hf n t).C₁ / 4) *
      ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
        (∫ z, weylPairMoment (-1) (-1) z ∂ν))) ≤ C)
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hRm : ∀ n, AEStronglyMeasurable (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q n p.1) (f n p.1) (v n p.1) p.2) (τ.prod volume))
    (hb : ∀ n, Measurable (b₁ n)) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A ρ)
    (hpot : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂ρ, ∀ x, ‖b₁ n (a, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (ha : ∀ n t η,
      Integrable (fun p ↦ weylPairPoissonAmplitude (q n t) (f n t) p η / Complex.I) (μ.prod ν))
    (hb₀ : ∀ n t η, Integrable (fun z ↦ b₀ n (t, z, η)) ρ)
    (hb₁ : ∀ n t η, Integrable (fun z ↦ b₁ n (t, z, η)) ρ)
    (hrec : ∀ n t y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude (q n t) (f n t) p x / Complex.I) y η =
      weylShiftSymbol ρ (fun z x ↦ b₀ n (t, z, x)) y η +
        weylShiftSymbol ρ (fun z x ↦ b₁ n (t, z, x)) y η)
    (hK : ∀ n t, Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude (q n t) (f n t) p.1
        (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v n t (p.2 - (p.1.1 + p.1.2)) * star (v n t p.2))) ((μ.prod ν).prod volume))
    (hB₀ : ∀ n t, Integrable (fun p : Space × Space ↦
      b₀ n (t, p.1, p.2 - (1 / 2 : ℝ) • p.1) * (v n t (p.2 - p.1) * star (v n t p.2)))
      (ρ.prod volume))
    (hB₁ : ∀ n t, Integrable (fun p : Space × Space ↦
      b₁ n (t, p.1, p.2 - (1 / 2 : ℝ) • p.1) * (v n t (p.2 - p.1) * star (v n t p.2)))
      (ρ.prod volume)) :
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (f n t) (v n t)) x -
        weylFourierOp ν (f n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
        ∫ x, weylFourierOp ρ (fun z y ↦ b₀ n (t, z, y)) (v n t) x * star (v n t x)) ∂τ)
      atTop (𝓝 0) := by
  let u (n : ℕ) (p : ℝ × Space) := v n p.1 p.2
  let R (n : ℕ) (p : ℝ × Space) := weylCommutatorRemainder μ ν (q n p.1) (f n p.1) (v n p.1) p.2
  have hjoint (n : ℕ) := memLp_high_signed_commutator_remainder
    (hq n) (hf n) hμ hν hC (hcoeff n) (hv.1 n) (hvm n) (hRm n)
  have hlim := tendsto_iterated_integral_high_signed_errors (u := u) (R := R) hv hvm
    (fun n ↦ (hjoint n).1) (fun n ↦ (hjoint n).2) hb hA₀ hA hpot heta hN
  apply hlim.congr
  intro n
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  let P := weylFourierOp ρ (fun z y ↦ b₁ n (t, z, y)) (v n t)
  have hP : Integrable (fun x ↦ P x * star (v n t x)) := by
    apply (hB₁ n t).integral_prod_right.congr
    exact .of_forall fun x ↦ by simp only [P, weylFourierOp, ← integral_mul_const, mul_assoc]
  have hR := signed_schwartz_remainder_memLp (hq n t) (hf n t) hμ hν (v n t)
  have hvL : MemLp (fun x ↦ star (v n t x)) 2 volume :=
    ((v n t).memLp 2 (by norm_num) volume).mono
      (continuous_star.comp (v n t).continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hr : Integrable (fun x ↦ R n (t, x) * star (v n t x)) :=
    hR.integrable_mul (q := 2) hvL
  change (∫ x, (P x + R n (t, x)) * star (v n t x)) = _
  simp_rw [add_mul]
  rw [integral_add hP hr]
  exact (integral_high_signed_commutator_sub_free_schwartz (hq n t) (hf n t) hμ hν
    (v n t) (v n t) (ha n t) (hb₀ n t) (hb₁ n t) (hrec n t)
    (hK n t) (hB₀ n t) (hB₁ n t)).symm

private theorem tendsto_integral_high_signed_of_compact_reconstruction_schwartz
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {H V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {χ : ℝ → ℝ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ} {K : Set Space}
    {eta k₀ C B D Vmax : ℝ}
    (hK : IsCompact K) (hχd : ContDiff ℝ ∞ χ) (hχ : ∀ k, k₀ < k → χ k = 1)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hH : ∀ n t, 0 < H n t) (hlp : ∀ n t w, 0 < lam n t w)
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hNpos : ∀ n, 0 < eta * N n) (hNcut : ∀ n, k₀ < eta * N n)
    (hbig : ∀ n t, ∀ w ∈ tsupport (Q n t), eta * N n ≤ H n t * lam n t w)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hV : ∀ n t, |V n t| ≤ Vmax)
    (hrel : ∀ n t, ∀ w ∈ tsupport (Q n t), ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun y ↦ H n t * lam n t (y, w.2)) w.1‖ ≤
        D * (H n t * lam n t w))
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B)
    (hpotm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦
      highSignedPotentialSymbol (H n w.1) (V n w.1) (lam n w.1) (Q n w.1) w.2.1 w.2.2))
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hfi : ∀ n t, WeylAmplitudeBounds (fun z x ↦ (Complex.I / 2) * f n t z x) 1)
    (hqr : ∀ n t y ξ, weylShiftSymbol μ (q n t) y ξ = Q n t (y, ξ))
    (hfr : ∀ n t y ξ, weylShiftSymbol ν (f n t) y ξ =
      cutoffHighSignedProfile χ (H n t) (V n t) (lam n t) (y, ξ))
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hC : 0 ≤ C)
    (hcoeff : ∀ n t, 2 * ((((hq n t).C₂ * (hfi n t).C₀ + (hq n t).C₀ * (hfi n t).C₂) / 8 +
        (hq n t).C₁ * (hfi n t).C₁ / 4) *
      ((∫ z, weylPairMoment (-1) (-1) z ∂μ) * (∫ z, weylPairMoment (-1) (-1) z ∂ν))) ≤ C)
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hRm : ∀ n, AEStronglyMeasurable (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q n p.1)
        (fun z x ↦ (Complex.I / 2) * f n p.1 z x) (v n p.1) p.2) (τ.prod volume)) :
    let g := fun n t z x ↦ (Complex.I / 2) * f n t z x
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (g n t) (v n t)) x -
        weylFourierOp ν (g n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
      ∫ x, weylFourierOp radianShiftMeasure
        (signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))) (v n t) x *
          star (v n t x)) ∂τ) atTop (𝓝 0) := by
  let b₀ (n : ℕ) (p : ℝ × Space × Space) :=
    signedCompactAmplitude (highSignedFreeSymbol (lam n p.1) (Q n p.1)) p.2.1 p.2.2
  let b₁ (n : ℕ) (p : ℝ × Space × Space) :=
    signedCompactAmplitude (highSignedPotentialSymbol (H n p.1) (V n p.1)
      (lam n p.1) (Q n p.1)) p.2.1 p.2.2
  obtain ⟨A, hA₀, hAi, hpot⟩ :=
    exists_signed_potential_family_envelope hK hD hB hV hNpos hQ hl hH hlp hs hbig hrel hjet
  obtain ⟨W, hWi, hm₀, hfree⟩ := exists_signed_free_family_envelope hK hQ hl hs hB hjet
  have hm₁ (n : ℕ) : Measurable (b₁ n) :=
    measurable_signedCompactAmplitude_family (a := fun t ↦
      highSignedPotentialSymbol (H n t) (V n t) (lam n t) (Q n t)) (hpotm n)
  have hm₁' (n : ℕ) (t : ℝ) :
      Measurable (Function.uncurry (fun z x ↦ b₁ n (t, z, x))) :=
    (hm₁ n).comp (measurable_const.prodMk measurable_id)
  have hInt (n : ℕ) (t : ℝ) := signed_pairing_integrability
    (hq n t) (hfi n t) hμ hν (v n t) (hm₀ n t) (hm₁' n t) hWi
    (hAi.const_mul ((eta * N n)⁻¹ ^ 2)) (hfree n t) (hpot n t)
  exact tendsto_integral_high_signed_commutator_sub_free_schwartz (b₀ := b₀) (b₁ := b₁)
    hq hfi hμ hν hC hcoeff hv hvm hRm
    hm₁ hA₀ hAi
    (fun n ↦ .of_forall fun t ↦ .of_forall fun z ↦ hpot n t z) heta hN
    (fun n t ↦ (hInt n t).1) (fun n t ↦ (hInt n t).2.1) (fun n t ↦ (hInt n t).2.2.1)
    (fun n t y ξ ↦ weyl_pair_shift_symbol_high_signed_compact_reconstruction hK (hq n t) (hf n t)
      hμ hν (hQ n t) (hl n t) hχd (hqr n t) (hfr n t) (hH n t).ne'
      (fun w ↦ (hlp n t w).ne') hχ (hs n t)
      (fun w hw ↦ (hNcut n).trans_le (hbig n t w hw)) y ξ)
    (fun n t ↦ (hInt n t).2.2.2.1) (fun n t ↦ (hInt n t).2.2.2.2.1)
    (fun n t ↦ (hInt n t).2.2.2.2.2)

/-- The integrated physical signed generator on escaping Schwartz slices. The
free Hamilton term remains after the first potential correction and quadratic
Weyl remainder tend to zero. -/
theorem tendsto_integral_high_signed_physical_generator_schwartz
    {τ : Measure ℝ} [SFinite τ]
    {p : ℕ → ℝ → Space → ℝ}
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {H V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {χ : ℝ → ℝ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ} {K : Set Space}
    {eta k₀ L B D Vmax : ℝ}
    (hK : IsCompact K) (hχd : ContDiff ℝ ∞ χ) (hχ : ∀ k, k₀ < k → χ k = 1)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hH : ∀ n t, 0 < H n t) (hlp : ∀ n t w, 0 < lam n t w)
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K)
    (hext : ∀ n t y, y ∉ K → ∀ ξ, lam n t (y, ξ) = p n t ξ)
    (hL : 0 ≤ L)
    (hqjet : ∀ n t,
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t (x, ξ)) y‖ ≤ L) ∧
      (∀ i ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fun w ↦ Q n t (x, w)) ξ) y‖ ≤
          L * japaneseBracket ξ ^ (-1 : ℝ)) ∧
      (∀ i ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fderiv ℝ (fun w ↦ Q n t (x, w))) ξ) y‖ ≤
          L * japaneseBracket ξ ^ (-2 : ℝ)))
    (hfjet : ∀ n t,
      let a := highSignedCompactGenerator χ (H n t) (V n t) (lam n t) (p n t)
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ a x ξ) y‖ ≤ L * japaneseBracket ξ) ∧
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤ L) ∧
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (-1 : ℝ)))
    (hejet : ∀ n t,
      let a := highSignedExterior χ (H n t) (V n t) (p n t)
      (∀ ξ, ‖a ξ‖ ≤ L * japaneseBracket ξ) ∧
      (∀ ξ, ‖fderiv ℝ a ξ‖ ≤ L) ∧
      (∀ ξ, ‖fderiv ℝ (fderiv ℝ a) ξ‖ ≤ L * japaneseBracket ξ ^ (-1 : ℝ)))
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hNpos : ∀ n, 0 < eta * N n) (hNcut : ∀ n, k₀ < eta * N n)
    (hbig : ∀ n t, ∀ w ∈ tsupport (Q n t), eta * N n ≤ H n t * lam n t w)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hV : ∀ n t, |V n t| ≤ Vmax)
    (hrel : ∀ n t, ∀ w ∈ tsupport (Q n t), ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun y ↦ H n t * lam n t (y, w.2)) w.1‖ ≤
        D * (H n t * lam n t w))
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B)
    (hpotm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦
      highSignedPotentialSymbol (H n w.1) (V n w.1) (lam n w.1) (Q n w.1) w.2.1 w.2.2))
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hRm : ∀ n, AEStronglyMeasurable (fun w : ℝ × Space ↦
      weylCommutatorRemainder highSignedShiftMeasure highSignedShiftMeasure
        (highSignedTestAmplitude (Q n w.1))
        (fun z x ↦ (Complex.I / 2) * highSignedGeneratorAmplitude χ
          (H n w.1) (V n w.1) (lam n w.1) (p n w.1) z x) (v n w.1) w.2) (τ.prod volume)) :
    let μ := highSignedShiftMeasure
    let ν := highSignedShiftMeasure
    let q := fun n t ↦ highSignedTestAmplitude (Q n t)
    let g := fun n t z x ↦ (Complex.I / 2) *
      highSignedGeneratorAmplitude χ (H n t) (V n t) (lam n t) (p n t) z x
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (g n t) (v n t)) x -
        weylFourierOp ν (g n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
      ∫ x, weylFourierOp radianShiftMeasure
        (signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))) (v n t) x *
          star (v n t x)) ∂τ) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, henv⟩ := exists_highSignedShiftAmplitude_bounds hK
  have hqa (n : ℕ) (t : ℝ) := henv (a := fun y ξ ↦ Q n t (y, ξ)) (p := 0) (j := 0) hL
    (hQ n t) (highSignedTest_support (hs n t))
    (by simpa only [Real.rpow_zero, mul_one] using (hqjet n t).1)
    (by simpa only [zero_sub] using (hqjet n t).2.1)
    (by simpa only [zero_sub] using (hqjet n t).2.2)
    (show ContDiff ℝ 2 (0 : Space → ℂ) from contDiff_const)
    (fun ξ ↦ by simp [hL])
    (fun ξ ↦ by simpa using mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
    (fun ξ ↦ by
      rw [show fderiv ℝ (fderiv ℝ (0 : Space → ℂ)) ξ = 0 by rw [fderiv_zero, fderiv_zero]; rfl,
        ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
  have hfa (n : ℕ) (t : ℝ) := by
    have hreg := highSignedCompactGenerator_smooth (H := H n t) (V := V n t)
      hK (hext n t) (hl n t) hχd (fun w ↦ (hlp n t w).ne')
    exact henv (a := highSignedCompactGenerator χ (H n t) (V n t) (lam n t) (p n t))
      (p := highSignedExterior χ (H n t) (V n t) (p n t)) (j := 1) hL hreg.2
      (highSignedCompactGenerator_support hK.isClosed (hext n t))
      (by simpa only [Real.rpow_one] using (hfjet n t).1)
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using (hfjet n t).2.1)
      (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using (hfjet n t).2.2)
      (hreg.1.of_le (by simp)) (by simpa only [Real.rpow_one] using (hejet n t).1)
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using (hejet n t).2.1)
      (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using (hejet n t).2.2)
  choose hqa hqC using hqa
  choose hfa hfC using hfa
  let hfi n t := signedScaleBounds (hfa n t) (Complex.I / 2)
  let M := ∫ z, weylPairMoment (-1) (-1) z ∂highSignedShiftMeasure
  let c := ‖(Complex.I / 2 : ℂ)‖ * (C * L)
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (mul_nonneg hC hL)
  have hM : 0 ≤ M * M := mul_self_nonneg _
  refine tendsto_integral_high_signed_of_compact_reconstruction_schwartz hK hχd hχ hQ hl hH hlp hs
    heta hN hNpos hNcut hbig hD hB hV hrel hjet hpotm hqa hfa hfi
    (fun n t ↦ weylShiftSymbol_highSignedTestAmplitude hK (hQ n t) (hs n t))
    (fun n t ↦ weylShiftSymbol_highSignedGeneratorAmplitude hK (hext n t) (hl n t)
      hχd (fun w ↦ (hlp n t w).ne'))
    integrable_highSignedShiftMeasure_moment integrable_highSignedShiftMeasure_moment
    (C := 2 * (((C * L * c + C * L * c) / 8 + C * L * c / 4) * (M * M)))
    (by positivity) ?_ hv hvm hRm
  intro n t
  obtain ⟨hq₀, hq₁, hq₂⟩ := hqC n t
  obtain ⟨hf₀, hf₁, hf₂⟩ := hfC n t
  simp only [hfi, signedScaleBounds, hq₀, hq₁, hq₂, hf₀, hf₁, hf₂, c, M, le_refl]

end NLW
