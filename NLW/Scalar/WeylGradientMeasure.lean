module

public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.WeylPairOrder
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import NLW.Scalar.TerminalMoment
import NLW.Scalar.FourierField

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Frequency escape and the Weyl square

An order-one Weyl action on fields bounded in spatial `H¹` and tending to zero
in `L²` escapes every fixed bounded spatial frequency set. For scalar symbols
the linear midpoint terms cancel upon exchanging the two shifts of the square.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped ENNReal Topology

/-- An order-one Weyl action with a uniform first shift moment is bounded in
joint `L²` for spatial `H¹`-bounded input. If the input tends strongly to zero
in joint `L²`, the output has vanishing mass in each fixed spatial frequency
sublevel set. The shift measure may include an atom at zero. -/
theorem free_of_bounded_frequencies_timeWeylShiftIntegral_order_one
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {q : ℕ → T × Space × Space → ℂ} {A : ℕ → Space → ℝ}
    {u : ℕ → T × Space → ℂ} {C B : ℝ}
    (hq : ∀ n, Measurable (q n)) (hu : ∀ n, Measurable (u n))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖q n (t, z, ξ)‖ ≤ A n z * japaneseBracket ξ)
    (hM : ∀ n, Integrable (fun z ↦ A n z * (2 * japaneseBracket z)) ν)
    (hC : 0 ≤ C) (hCM : ∀ n, (∫ z, A n z * (2 * japaneseBracket z) ∂ν) ≤ C)
    (hu₀ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hu₁ : ∀ n, MemLp (spatialFourierWeight 1 (u n)) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (spatialFourierWeight 1 (u n)) 2 (τ.prod volume) ≤ B)
    (hzero : Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    free_of_bounded_frequencies (τ.prod volume)
      (fun n ↦ timeWeylShiftIntegral ν (q n) (u n)) := by
  have hA' (n : ℕ) : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ,
      ‖q n (t, z, ξ)‖ ≤ A n z * japaneseBracket ξ ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hA n
  have h₁ (n : ℕ) := memLp_timeWeylShiftIntegral 1 1 (hq n) (hu n) (hA' n)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hM n)
    hC (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hCM n) (hu₁ n)
  have hmem (n : ℕ) : MemLp (timeWeylShiftIntegral ν (q n) (u n)) 2 (τ.prod volume) := by
    simpa only [sub_self, spatialFourierWeight_zero] using (h₁ n).1
  have hbound : ∃ D : ℝ, ∀ n,
      lpNorm (timeWeylShiftIntegral ν (q n) (u n)) 2 (τ.prod volume) ≤ D := by
    refine ⟨C * B, fun n ↦ ?_⟩
    have hn := (h₁ n).2.trans (mul_le_mul_of_nonneg_left (hB n) hC)
    simpa only [sub_self, spatialFourierWeight_zero] using hn
  -- At orders 0 and -1 the same moment suffices: weight the output directly.
  apply (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (s := -1) (by norm_num) hmem hbound).2
  have hneg (n : ℕ) : lpNorm
      (spatialFourierWeight (-1) (timeWeylShiftIntegral ν (q n) (u n))) 2
      (τ.prod volume) ≤ C * lpNorm (u n) 2 (τ.prod volume) := by
    have hshift (t : T) (z ξ : Space)
        (hz : ∀ η, ‖q n (t, z, η)‖ ≤ A n z * japaneseBracket η) :
        ‖japaneseBracket ξ ^ (-1 : ℝ) • q n (t, z, ξ - (1 / 2 : ℝ) • z)‖ ≤
          A n z * (2 * japaneseBracket z) := by
      have hAz : 0 ≤ A n z := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hz ξ))
        (japaneseBracket_pos ξ)
      have hmid : japaneseBracket (ξ - (1 / 2 : ℝ) • z) ≤
          (2 * japaneseBracket z) * japaneseBracket ξ := by
        have h := japaneseBracket_add_smul_rpow_le ξ z (s := -(1 / 2 : ℝ))
          (by norm_num) 1
        simpa only [neg_smul, ← sub_eq_add_neg, abs_one, Real.rpow_one] using h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
        (japaneseBracket_pos ξ).le _), Real.rpow_neg (japaneseBracket_pos ξ).le, Real.rpow_one]
      calc
        _ ≤ (japaneseBracket ξ)⁻¹ *
            (A n z * ((2 * japaneseBracket z) * japaneseBracket ξ)) :=
          mul_le_mul_of_nonneg_left ((hz _).trans (mul_le_mul_of_nonneg_left hmid hAz))
            (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
        _ = _ := by rw [← mul_assoc (A n z), mul_comm _ (japaneseBracket ξ),
            ← mul_assoc, inv_mul_cancel₀ (japaneseBracket_pos ξ).ne', one_mul]
    let p : T × Space × Space → ℂ := fun v ↦
      japaneseBracket (v.2.2 + (1 / 2 : ℝ) • v.2.1) ^ (-1 : ℝ) • q n v
    have hp : Measurable p :=
      ((continuous_japaneseBracket_rpow (-1)).measurable.comp (by fun_prop)).smul (hq n)
    have hpA : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ η,
        ‖p (t, z, η)‖ ≤ (A n z * (2 * japaneseBracket z)) * japaneseBracket η ^ (0 : ℝ) :=
      (hA n).mono fun t ht ↦ ht.mono fun z hz η ↦ by
        have he : η + (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = η := add_sub_cancel_right ..
        simpa only [p, he, Real.rpow_zero, mul_one] using
          hshift t z (η + (1 / 2 : ℝ) • z) hz
    have h := memLp_timeWeylShiftIntegral 0 0 hp (hu n) hpA
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hM n) hC
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hCM n)
      (by simpa only [spatialFourierWeight_zero] using hu₀ n)
    have heq : timeWeylShiftIntegral ν p (u n) =
        spatialFourierWeight (-1) (timeWeylShiftIntegral ν (q n) (u n)) := by
      funext v
      simp only [timeWeylShiftIntegral, weylShiftIntegral, p, sub_add_cancel,
        spatialFourierWeight, smul_mul_assoc, integral_smul]
    simpa only [sub_zero, spatialFourierWeight_zero, heq] using h.2
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hneg
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hzero)

/-- Squaring a scalar order-one Weyl action differs from the Weyl action of
the principal product by an order-zero error. The principal product is
represented on the two shifts before pushing their sum forward. The linear
midpoint terms cancel by symmetry of the product measure. -/
theorem lpNorm_weylFourierOp_sq_sub_pointwise_product_le {ν : Measure Space}
    [IsFiniteMeasure ν] {q : Space → Space → ℂ} {v : Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) (hν : Integrable (weylPairMoment 0 0) ν)
    (hv : Measurable v) (hvi : MemLp v 2 volume) {B : ℝ} (hvB : ∀ ξ, ‖v ξ‖ ≤ B) :
    let e := fun ξ ↦ weylFourierOp ν q (weylFourierOp ν q v) ξ -
      weylPairIntegral ν ν (fun p η ↦ q p.1 η * q p.2 η) v ξ
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      ((hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4) *
        (∫ z, weylPairMoment 0 0 z ∂ν) ^ 2 * lpNorm v 2 volume := by
  have hm (n : ℕ) (hn : n ≤ 6) : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ n) ν := by
    refine hν.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
    calc
      _ ≤ (2 * japaneseBracket z) ^ n := pow_le_pow_left₀ (by positivity) hz _
      _ ≤ (2 * japaneseBracket z) ^ (6 : ℕ) :=
        pow_le_pow_right₀ ((le_add_of_nonneg_right (japaneseBracket_pos z).le :
          japaneseBracket z ≤ japaneseBracket z + japaneseBracket z).trans'
          (one_le_japaneseBracket z) |>.trans_eq (two_mul _).symm) hn
      _ = weylPairMoment 0 0 z := by
        simp only [weylPairMoment, sub_zero, abs_zero, add_zero, ← Real.rpow_natCast]
        norm_num
  have hC : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq.norm_le 0 0))
    (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hgrow (z η : Space) : ‖q z η‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖η‖) ^ (1 : ℕ) := by
    have hj := japaneseBracket_add_le (0 : Space) η
    have hz : japaneseBracket (0 : Space) = 1 := by norm_num [japaneseBracket]
    rw [zero_add, hz] at hj
    rw [pow_one]
    exact (by simpa only [Real.rpow_one] using hq.norm_le z η :
      ‖q z η‖ ≤ hq.C₀ * japaneseBracket η).trans <|
      mul_le_mul_of_nonneg_left
        (hj.trans (add_le_add (le_add_of_nonneg_right (norm_nonneg z)) le_rfl)) hC
  have hr := memLp_weyl_pair_remainder (μ := ν) (ν := ν) 0 hq hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num at *; exact hν) (by norm_num at *; exact hν) hv
    (by simpa only [Real.rpow_zero, one_smul] using hvi)
  change MemLp _ _ _ ∧ _ ≤ _
  have heq : (fun ξ ↦ weylFourierOp ν q (weylFourierOp ν q v) ξ -
      weylPairIntegral ν ν (fun p η ↦ q p.1 η * q p.2 η) v ξ) =ᵐ[volume]
      weylPairIntegral ν ν (weylPairRemainderAmplitude q q) v := by
    filter_upwards [hr.1] with ξ hrem
    let η (p : Space × Space) := ξ - (1 / 2 : ℝ) • (p.1 + p.2)
    let u (p : Space × Space) := v (ξ - (p.1 + p.2))
    let E (p : Space × Space) := weylComposeAmplitude q q p.1 p.2 (η p) * u p
    let R (p : Space × Space) := weylPairRemainderAmplitude q q p (η p) * u p
    let L (p : Space × Space) := weylPairTaylorAmplitude q q p (η p) * u p
    let P (p : Space × Space) := q p.1 (η p) * q p.2 (η p) * u p
    have hE : Integrable E (ν.prod ν) :=
      integrable_weyl_compose_integrand hq.measurable hq.measurable hv hC hC
        hgrow hgrow hvB (hm 2 (by decide)) (hm 1 (by decide)) ξ
    have hR : Integrable R (ν.prod ν) := hrem
    have hEL (p : Space × Space) : E p - R p = L p := by
      dsimp only [E, R, L, weylPairRemainderAmplitude]
      ring
    have hL : Integrable L (ν.prod ν) := (hE.sub hR).congr (.of_forall hEL)
    have hsum (p : Space × Space) : L p + L p.swap = (2 : ℂ) * P p := by
      have hη : η p.swap = η p := by dsimp only [η, Prod.swap]; rw [add_comm p.2 p.1]
      have hu : u p.swap = u p := by dsimp only [u, Prod.swap]; rw [add_comm p.2 p.1]
      simp only [L, P, hη, hu, weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
      rw [weyl_shift_correction_swap]
      ring
    have hsumInt : (∫ p, (2 : ℂ) * P p ∂(ν.prod ν)) =
        (∫ p, L p ∂(ν.prod ν)) + ∫ p, L p ∂(ν.prod ν) := by
      simp_rw [← hsum]
      change (∫ p, L p + (L ∘ Prod.swap) p ∂(ν.prod ν)) = _
      rw [integral_add hL hL.swap]
      congr 1
      exact integral_prod_swap L
    have hP : (∫ p, P p ∂(ν.prod ν)) = ∫ p, L p ∂(ν.prod ν) := by
      rw [integral_const_mul, ← two_mul] at hsumInt
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsumInt
    change weylFourierOp ν q (weylFourierOp ν q v) ξ -
      (∫ p, P p ∂(ν.prod ν)) = ∫ p, R p ∂(ν.prod ν)
    rw [weyl_fourier_op_comp hq.measurable hq.measurable hv hC hC hgrow hgrow hvB
      (hm 2 (by decide)) (hm 1 (by decide))]
    change (∫ p, E p ∂(ν.prod ν)) - (∫ p, P p ∂(ν.prod ν)) = _
    rw [hP]
    have hI : (∫ p, E p ∂(ν.prod ν)) - (∫ p, R p ∂(ν.prod ν)) =
        ∫ p, L p ∂(ν.prod ν) := by
      rw [← integral_sub hE hR]
      exact integral_congr_ae (.of_forall hEL)
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hI).trans (add_comm _ _))
  have hnorm := hr.2
  norm_num [Real.rpow_zero, one_smul, sq] at hnorm
  refine ⟨(memLp_congr_ae heq).2 hnorm.1, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae heq, toReal_eLpNorm, sq]
  exact hnorm.2


open FourierTransform
open scoped RealInnerProductSpace

private theorem measurable_spatial_fourier_parameter {P : Type*} [MeasurableSpace P]
    {f : P × Space → ℂ} (hf : Measurable f) :
    Measurable (fun p : P × Space ↦ 𝓕 (fun y ↦ f (p.1, y)) p.2) := by
  simp_rw [Real.fourier_eq']
  have hc : Continuous (fun q : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * ⟪q.2, q.1⟫) * Complex.I)) := by fun_prop
  exact ((hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).smul
    (hf.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_fourier_compact_spatial_symbol_le {K : Set Space}
    (hK : IsCompact K) {f : Space → ℂ} (hf : ContDiff ℝ 8 f) (hs : tsupport f ⊆ K)
    {D : ℝ} (hD : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ D) (z : Space) :
    ‖𝓕 f z‖ ≤ (4112 * (9 * volume.real K)) * D * japaneseBracket z ^ (-8 : ℤ) := by
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  have hd (n : ℕ) (hn : n ∈ Finset.range 9) :
      (∫ y, ‖iteratedFDeriv ℝ n f y‖) ≤ volume.real K * D := by
    have hn8 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hi : Integrable (iteratedFDeriv ℝ n f) :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hn8)).integrable_of_hasCompactSupport
        (hcs.iteratedFDeriv n)
    have hz (y : Space) (hy : y ∉ K) : ‖iteratedFDeriv ℝ n f y‖ = 0 := by
      by_contra h
      exact hy (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) n
        (show y ∈ Function.support (iteratedFDeriv ℝ n f) from
          fun he ↦ h (by rw [he, norm_zero]))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hi.norm.integrableOn
        (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
        (fun y _ ↦ hD n hn8 y)
  have hb : japaneseBracket z ^ 8 * ‖𝓕 f z‖ ≤ (4112 * (9 * volume.real K)) * D := by
    calc
      _ ≤ 4112 * ∑ n ∈ Finset.range 9, ∫ y, ‖iteratedFDeriv ℝ n f y‖ :=
        japaneseBracket_pow_eight_mul_norm_fourier_le hf hcs z
      _ ≤ 4112 * ∑ _n ∈ Finset.range 9, volume.real K * D :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [zpow_neg]
  change ‖𝓕 f z‖ ≤ _ * (japaneseBracket z ^ (8 : ℕ))⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (japaneseBracket_pos z) _)).2 (by rwa [mul_comm])

/-- The Fourier shift amplitude of a symbol that is constant outside a fixed
spatial compact set. The shift measure is spatial volume plus the atom at zero.
The spatial argument of the compact part is Fourier transformed with Mathlib's
`2π` convention, so the covariable of a symbol written with exponent `i y · ξ`
is evaluated at `2π` times the frequencies used here. -/
@[expose] noncomputable def compactWeylShiftAmplitude {T : Type*}
    (c : T × Space → ℂ) (q : T × Space × Space → ℂ) (p : T × Space × Space) : ℂ := by
  classical
  exact if p.2.1 = 0 then c (p.1, p.2.2) else 𝓕 (fun y ↦ q (p.1, y, p.2.2)) p.2.1

/-- Eight uniform spatial symbol bounds on the compact part, and the order-one
bound on the spatially constant part, imply bounded-frequency escape for the
Weyl action. This applies to the metric square root symbol with those bounds
by taking its exterior value as `c` and its compact difference as `q`. -/
theorem free_of_bounded_frequencies_compact_weyl_order_one
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {c : ℕ → T × Space → ℂ} {q : ℕ → T × Space × Space → ℂ}
    {u : ℕ → T × Space → ℂ} {K : Set Space} (hK : IsCompact K) {D B : ℝ}
    (hD : 0 ≤ D) (hc : ∀ n, Measurable (c n)) (hq : ∀ n, Measurable (q n))
    (hcD : ∀ n t ξ, ‖c n (t, ξ)‖ ≤ D * japaneseBracket ξ)
    (hsmooth : ∀ n t ξ, ContDiff ℝ 8 (fun y ↦ q n (t, y, ξ)))
    (hsupport : ∀ n t ξ, tsupport (fun y ↦ q n (t, y, ξ)) ⊆ K)
    (hderiv : ∀ n t ξ k, k ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ k (fun x ↦ q n (t, x, ξ)) y‖ ≤ D * japaneseBracket ξ)
    (hu : ∀ n, Measurable (u n)) (hu₀ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hu₁ : ∀ n, MemLp (spatialFourierWeight 1 (u n)) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (spatialFourierWeight 1 (u n)) 2 (τ.prod volume) ≤ B)
    (hzero : Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    free_of_bounded_frequencies (τ.prod volume) (fun n ↦ timeWeylShiftIntegral
      (volume + Measure.dirac 0) (compactWeylShiftAmplitude (c n) (q n)) (u n)) := by
  classical
  let ν : Measure Space := volume + Measure.dirac 0
  let M := (4112 * (9 * volume.real K) + 1) * D
  let A (z : Space) := M * japaneseBracket z ^ (-8 : ℤ)
  have hM : 0 ≤ M := mul_nonneg (by positivity) hD
  have hAmp (n : ℕ) : Measurable (compactWeylShiftAmplitude (c n) (q n)) := by
    have hf : Measurable (fun p : (T × Space) × Space ↦ q n (p.1.1, p.2, p.1.2)) :=
      (hq n).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    have htc : Measurable (fun p : T × Space × Space ↦ (p.1, p.2.2)) :=
      measurable_fst.prodMk measurable_snd.snd
    have hz : Measurable (fun p : T × Space × Space ↦ p.2.1) := measurable_snd.fst
    have hvar := (measurable_spatial_fourier_parameter hf).comp (htc.prodMk hz)
    unfold compactWeylShiftAmplitude
    exact Measurable.ite (measurableSet_eq_fun hz measurable_const) ((hc n).comp htc) hvar
  have hAmp_bound (n : ℕ) (t : T) (z ξ : Space) :
      ‖compactWeylShiftAmplitude (c n) (q n) (t, z, ξ)‖ ≤ A z * japaneseBracket ξ := by
    by_cases hz : z = 0
    · subst z
      simp only [compactWeylShiftAmplitude, A]
      have hzeroBr : japaneseBracket (0 : Space) = 1 := by norm_num [japaneseBracket]
      rw [hzeroBr, one_zpow, mul_one]
      have hDM : D ≤ M := by
        dsimp only [M]
        exact le_mul_of_one_le_left hD (le_add_of_nonneg_left (by positivity))
      exact (hcD n t ξ).trans (mul_le_mul_of_nonneg_right hDM (japaneseBracket_pos ξ).le)
    · simp only [compactWeylShiftAmplitude, ite_eq_right hz, A]
      calc
        _ ≤ (4112 * (9 * volume.real K)) * (D * japaneseBracket ξ) *
              japaneseBracket z ^ (-8 : ℤ) :=
          norm_fourier_compact_spatial_symbol_le hK (hsmooth n t ξ) (hsupport n t ξ)
            (hderiv n t ξ) z
        _ = (4112 * (9 * volume.real K) * D * japaneseBracket z ^ (-8 : ℤ)) *
              japaneseBracket ξ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD)
            (zpow_nonneg (japaneseBracket_pos z).le _)) (japaneseBracket_pos ξ).le
  have hdecay_meas : Measurable (fun z : Space ↦ japaneseBracket z ^ (-8 : ℤ)) := by
    simpa only [show (-8 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] using
      (continuous_japaneseBracket_rpow (-8)).measurable
  have hmom : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) ν := by
    apply Integrable.add_measure
    · refine (integrable_japaneseBracket_neg_four.const_mul (2 * M)).mono'
        (((hdecay_meas.const_mul M).mul
          (lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2)).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      have hpos := japaneseBracket_pos z
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM (zpow_nonneg hpos.le _))
        (mul_nonneg (by norm_num) hpos.le))]
      calc
        _ = (2 * M) * (japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z) := by ring
        _ = (2 * M) * japaneseBracket z ^ (-7 : ℤ) := by
          rw [show japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z =
            japaneseBracket z ^ (-7 : ℤ) by
              simpa only [zpow_one, show (-8 : ℤ) + 1 = -7 by decide] using
                (zpow_add₀ hpos.ne' (-8) 1).symm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) (by positivity)
    · exact integrable_dirac eNorm_lt_top
  exact free_of_bounded_frequencies_timeWeylShiftIntegral_order_one (ν := ν)
    (A := fun _ ↦ A) hAmp hu (fun n ↦ .of_forall fun t ↦ .of_forall (hAmp_bound n t))
    (fun _ ↦ hmom) (integral_nonneg fun z ↦ mul_nonneg
      (mul_nonneg hM (zpow_nonneg (japaneseBracket_pos z).le _))
      (mul_nonneg (by norm_num) (japaneseBracket_pos z).le))
    (fun _ ↦ le_rfl) hu₀ hu₁ hB hzero


open scoped ContDiff SchwartzMap
open LineDeriv

/-- Fourier transform in the spatial coordinate only, with Mathlib's Fourier
normalization. -/
@[expose] noncomputable def spatialFourierSlices {T : Type*}
    (w : T × Space → ℂ) (p : T × Space) : ℂ :=
  𝓕 (fun y ↦ w (p.1, y)) p.2

/-- A jointly measurable field has a jointly measurable spatial Fourier integral. -/
theorem measurable_spatialFourierSlices {T : Type*} [MeasurableSpace T]
    {w : T × Space → ℂ} (hw : Measurable w) : Measurable (spatialFourierSlices w) :=
  measurable_spatial_fourier_parameter hw

private theorem norm_sq_spatialFourierWeight_schwartz
    (f : 𝓢(Space, ℂ)) (ξ : Space) :
    ‖japaneseBracket ξ • (𝓕 f) ξ‖ ^ 2 = ‖(𝓕 f) ξ‖ ^ 2 +
      (2 * Real.pi)⁻¹ ^ 2 *
        ∑ i : Fin 3, ‖(𝓕 (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} f)) ξ‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoord (i : Fin 3) : ‖(𝓕 (∂_{b i} f)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (‖⟪b i, ξ⟫‖ ^ 2 * ‖(𝓕 f) ξ‖ ^ 2) := by
    have htemp : (fun x : Space ↦ ⟪x, b i⟫).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b i)).hasTemperateGrowth
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    change ‖(2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun x : Space ↦ ⟪x, b i⟫) (𝓕 f) ξ‖ ^ 2 = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, norm_smul, norm_smul, norm_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two, real_inner_comm ξ]
    ring
  change _ = _ + _ * ∑ i : Fin 3, ‖(𝓕 (∂_{b i} f)) ξ‖ ^ 2
  simp_rw [hcoord]
  rw [← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_norm_inner_right,
    norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le, mul_pow, japaneseBracket,
    Real.sq_sqrt (by positivity), ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)]
  ring

/-- The spatial order-one Fourier weight has exactly the physical `L²` mass
plus the physical gradient energy divided by `(2π)²` on Schwartz tests. -/
theorem integral_norm_sq_spatialFourierWeight_schwartz (f : 𝓢(Space, ℂ)) :
    Integrable (fun ξ ↦ ‖japaneseBracket ξ • (𝓕 f) ξ‖ ^ 2) ∧
    (∫ ξ, ‖japaneseBracket ξ • (𝓕 f) ξ‖ ^ 2) =
      (∫ y, ‖f y‖ ^ 2) +
        (2 * Real.pi)⁻¹ ^ 2 *
          ∑ i : Fin 3, ∫ y, ‖(∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} f) y‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hF (g : 𝓢(Space, ℂ)) : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) :=
    (g.memLp 2 (by norm_num) volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hsum : Integrable (fun ξ ↦ ∑ i : Fin 3, ‖(𝓕 (∂_{b i} f)) ξ‖ ^ 2) :=
    integrable_finsetSum _ (fun i _ ↦ hF (𝓕 (∂_{b i} f)))
  simp_rw [norm_sq_spatialFourierWeight_schwartz]
  refine ⟨(hF (𝓕 f)).add (hsum.const_mul _), ?_⟩
  rw [integral_add (hF (𝓕 f)) (hsum.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ hF (𝓕 (∂_{b i} f)))]
  simp only [b, SchwartzMap.integral_norm_sq_fourier]


private theorem lpNorm_sq_eq_integral_norm_sq {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {f : P → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem memLp_two_of_integrable_sq {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {f : P → ℂ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) : MemLp f 2 μ :=
  (integrable_norm_rpow_iff hf (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).1
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hi)

private theorem integral_prod_eq_of_slice_integral_eq {T : Type*} [MeasurableSpace T]
    {τ : Measure T} [SFinite τ] {f g : T × Space → ℝ}
    (hm : AEStronglyMeasurable f (τ.prod volume)) (hg : Integrable g (τ.prod volume))
    (h₀ : ∀ p, 0 ≤ f p) (hfi : ∀ t, Integrable (fun ξ ↦ f (t, ξ)))
    (heq : ∀ᵐ t ∂τ, (∫ ξ, f (t, ξ)) = ∫ y, g (t, y)) :
    Integrable f (τ.prod volume) ∧ (∫ p, f p ∂(τ.prod volume)) = ∫ p, g p ∂(τ.prod volume) := by
  have hI : Integrable f (τ.prod volume) := (integrable_prod_iff hm).2
    ⟨Eventually.of_forall hfi, (hg.integral_prod_left.congr (heq.mono fun _ h ↦ h.symm)).congr
      (.of_forall fun t ↦ integral_congr_ae (.of_forall fun ξ ↦
        (Real.norm_of_nonneg (h₀ (t, ξ))).symm))⟩
  exact ⟨hI, by rw [integral_prod _ hI, integral_prod _ hg]; exact integral_congr_ae heq⟩

/-- Spatial Plancherel in joint time–space `L²` for time slices with smooth
compact support. The spatial `H¹` norm uses only the field and its three
physical directional derivatives. -/
theorem spatialFourierSlices_plancherel {T : Type*} [MeasurableSpace T]
    {τ : Measure T} [SFinite τ] {w : T × Space → ℂ}
    (hm : Measurable w) (hs : ∀ t, ContDiff ℝ ∞ (fun y ↦ w (t, y)))
    (hc : ∀ t, HasCompactSupport (fun y ↦ w (t, y)))
    (h₀ : MemLp w 2 (τ.prod volume))
    (h₁ : ∀ i : Fin 3, MemLp (fun p ↦ fderiv ℝ (fun y ↦ w (p.1, y)) p.2
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume)) :
    MemLp (spatialFourierSlices w) 2 (τ.prod volume) ∧
    lpNorm (spatialFourierSlices w) 2 (τ.prod volume) = lpNorm w 2 (τ.prod volume) ∧
    MemLp (spatialFourierWeight 1 (spatialFourierSlices w)) 2 (τ.prod volume) ∧
    lpNorm (spatialFourierWeight 1 (spatialFourierSlices w)) 2 (τ.prod volume) ^ 2 =
      lpNorm w 2 (τ.prod volume) ^ 2 + (2 * Real.pi)⁻¹ ^ 2 *
        ∑ i : Fin 3, lpNorm (fun p ↦ fderiv ℝ (fun y ↦ w (p.1, y)) p.2
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume) ^ 2 := by
  let f (t : T) := (hc t).toSchwartzMap (hs t)
  let d (i : Fin 3) (p : T × Space) :=
    fderiv ℝ (fun y ↦ w (p.1, y)) p.2 (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let W := spatialFourierSlices w
  let U := spatialFourierWeight 1 W
  let e₀ (p : T × Space) := ‖w p‖ ^ 2
  let e₁ (p : T × Space) := e₀ p + (2 * Real.pi)⁻¹ ^ 2 * ∑ i : Fin 3, ‖d i p‖ ^ 2
  have hW : Measurable W := measurable_spatialFourierSlices hm
  have hU : Measurable U :=
    ((continuous_japaneseBracket_rpow 1).measurable.comp measurable_snd).smul hW
  have hf (t : T) : (f t : Space → ℂ) = fun y ↦ w (t, y) := rfl
  have hWf (t : T) (ξ : Space) : W (t, ξ) = (𝓕 (f t)) ξ := by
    rw [SchwartzMap.fourier_coe, hf]
    rfl
  have hUf (t : T) (ξ : Space) : U (t, ξ) = japaneseBracket ξ • (𝓕 (f t)) ξ := by
    simp only [U, spatialFourierWeight, Real.rpow_one, hWf]
  have he₀ : Integrable e₀ (τ.prod volume) :=
    h₀.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hd (i : Fin 3) : Integrable (fun p ↦ ‖d i p‖ ^ 2) (τ.prod volume) :=
    (h₁ i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hdSlice (t : T) (i : Fin 3) :
      Integrable (fun y ↦ ‖d i (t, y)‖ ^ 2) :=
    ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (f t)).memLp 2 (by norm_num) volume
      |>.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr
      (.of_forall fun y ↦ by
        change ‖(∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (f t)) y‖ ^ 2 = ‖d i (t, y)‖ ^ 2
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hf])
  have heSum : Integrable (fun p ↦ ∑ i : Fin 3, ‖d i p‖ ^ 2) (τ.prod volume) :=
    integrable_finsetSum _ fun i _ ↦ hd i
  have he₁ : Integrable e₁ (τ.prod volume) := he₀.add (heSum.const_mul _)
  have hBase := integral_prod_eq_of_slice_integral_eq
    (f := fun p ↦ ‖W p‖ ^ 2) (hW.aestronglyMeasurable.norm.pow 2) he₀
    (fun _ ↦ sq_nonneg _) (fun t ↦ by
      simp_rw [hWf]
      exact ((𝓕 (f t)).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide))
    (.of_forall fun t ↦ by
      simp_rw [hWf]
      exact SchwartzMap.integral_norm_sq_fourier (f t))
  have hWeighted := integral_prod_eq_of_slice_integral_eq
    (f := fun p ↦ ‖U p‖ ^ 2) (hU.aestronglyMeasurable.norm.pow 2) he₁
    (fun _ ↦ sq_nonneg _) (fun t ↦ by
      simp_rw [hUf]
      exact (integral_norm_sq_spatialFourierWeight_schwartz (f t)).1)
    (.of_forall fun t ↦ by
      simp_rw [hUf]
      rw [(integral_norm_sq_spatialFourierWeight_schwartz (f t)).2]
      have hzeroSlice : Integrable (fun y ↦ e₀ (t, y)) :=
        ((f t).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide)
      have hsumSlice : Integrable (fun y ↦ ∑ i : Fin 3, ‖d i (t, y)‖ ^ 2) :=
        integrable_finsetSum _ fun i _ ↦ hdSlice t i
      change _ = ∫ y, e₀ (t, y) + (2 * Real.pi)⁻¹ ^ 2 * ∑ i : Fin 3, ‖d i (t, y)‖ ^ 2
      rw [integral_add hzeroSlice (hsumSlice.const_mul _), integral_const_mul,
        integral_finsetSum _ (fun i _ ↦ hdSlice t i)]
      simp only [e₀, d, SchwartzMap.lineDerivOp_apply_eq_fderiv, hf])
  refine ⟨memLp_two_of_integrable_sq hW.aestronglyMeasurable hBase.1, ?_,
    memLp_two_of_integrable_sq hU.aestronglyMeasurable hWeighted.1, ?_⟩
  · apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (n := 2) (by decide) lpNorm_nonneg
    · rw [lpNorm_sq_eq_integral_norm_sq hW.aestronglyMeasurable,
        lpNorm_sq_eq_integral_norm_sq h₀.aestronglyMeasurable, hBase.2]
    · rw [lpNorm_sq_eq_integral_norm_sq hW.aestronglyMeasurable,
        lpNorm_sq_eq_integral_norm_sq h₀.aestronglyMeasurable, hBase.2]
  · rw [lpNorm_sq_eq_integral_norm_sq hU.aestronglyMeasurable, hWeighted.2,
      lpNorm_sq_eq_integral_norm_sq h₀.aestronglyMeasurable]
    change (∫ p, e₀ p + (2 * Real.pi)⁻¹ ^ 2 * ∑ i : Fin 3, ‖d i p‖ ^ 2
      ∂(τ.prod volume)) = _
    rw [integral_add he₀ (heSum.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ hd i)]
    simp_rw [lpNorm_sq_eq_integral_norm_sq (h₁ _).aestronglyMeasurable]
    rfl

/-- For smooth compact spatial tests bounded in physical spatial `H¹` and
vanishing in joint `L²`, a compact perturbation of a spatially constant
order-one Weyl symbol gives a bounded output that escapes bounded frequencies.
The exterior and compact parts can be the exterior metric square root and its
spatial perturbation. -/
theorem free_of_bounded_frequencies_compact_weyl_of_spatialH1
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {c : ℕ → T × Space → ℂ} {q : ℕ → T × Space × Space → ℂ}
    {w : ℕ → T × Space → ℂ} {K : Set Space} (hK : IsCompact K) {D B : ℝ}
    (hD : 0 ≤ D) (hc : ∀ n, Measurable (c n)) (hq : ∀ n, Measurable (q n))
    (hcD : ∀ n t ξ, ‖c n (t, ξ)‖ ≤ D * japaneseBracket ξ)
    (hsmooth : ∀ n t ξ, ContDiff ℝ 8 (fun y ↦ q n (t, y, ξ)))
    (hsupport : ∀ n t ξ, tsupport (fun y ↦ q n (t, y, ξ)) ⊆ K)
    (hderiv : ∀ n t ξ k, k ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ k (fun x ↦ q n (t, x, ξ)) y‖ ≤ D * japaneseBracket ξ)
    (hwm : ∀ n, Measurable (w n)) (hws : ∀ n t, ContDiff ℝ ∞ (fun y ↦ w n (t, y)))
    (hwc : ∀ n t, HasCompactSupport (fun y ↦ w n (t, y)))
    (hw₀ : ∀ n, MemLp (w n) 2 (τ.prod volume))
    (hw₁ : ∀ n (i : Fin 3), MemLp (fun p ↦ fderiv ℝ (fun y ↦ w n (p.1, y)) p.2
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (w n) 2 (τ.prod volume) ^ 2 + (2 * Real.pi)⁻¹ ^ 2 *
      ∑ i : Fin 3, lpNorm (fun p ↦ fderiv ℝ (fun y ↦ w n (p.1, y)) p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume) ^ 2 ≤ B ^ 2)
    (hzero : Tendsto (fun n ↦ lpNorm (w n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    free_of_bounded_frequencies (τ.prod volume) (fun n ↦ timeWeylShiftIntegral
      (volume + Measure.dirac 0) (compactWeylShiftAmplitude (c n) (q n))
        (spatialFourierSlices (w n))) := by
  have hPl (n : ℕ) := spatialFourierSlices_plancherel (hwm n) (hws n) (hwc n) (hw₀ n) (hw₁ n)
  refine free_of_bounded_frequencies_compact_weyl_order_one hK hD hc hq hcD hsmooth hsupport
    hderiv (fun n ↦ measurable_spatialFourierSlices (hwm n)) (fun n ↦ (hPl n).1)
    (fun n ↦ (hPl n).2.2.1) (B := |B|) (fun n ↦ ?_) ?_
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (abs_nonneg B)
    rw [(hPl n).2.2.2, sq_abs]
    exact hB n
  · exact hzero.congr (fun n ↦ (hPl n).2.1.symm)

/-- Inverting the spatial shift amplitude recovers the original symbol
pointwise. The atom gives the exterior value and Fourier inversion gives the
compact part. -/
theorem integral_compactWeylShiftAmplitude {T : Type*}
    (c : T × Space → ℂ) (q : T × Space × Space → ℂ) (t : T) (y ξ : Space)
    (hq : ContDiff ℝ 8 (fun x ↦ q (t, x, ξ))) (hs : HasCompactSupport (fun x ↦ q (t, x, ξ))) :
    (∫ z : Space, Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) •
        compactWeylShiftAmplitude c q (t, z, ξ) ∂(volume + Measure.dirac 0)) =
      c (t, ξ) + q (t, y, ξ) := by
  let f (x : Space) := q (t, x, ξ)
  let G (z : Space) := Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) •
    compactWeylShiftAmplitude c q (t, z, ξ)
  let F (z : Space) := Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) • (𝓕 f) z
  obtain ⟨_, _, hdecay⟩ := exists_cubic_fourier_moment_le
  obtain ⟨_, _, hfi, hF, hInv⟩ := hdecay (f := f) hq hs
  have hEq : G =ᵐ[volume] F := (Measure.ae_ne volume (0 : Space)).mono fun z hz ↦ by
    simp only [G, F, compactWeylShiftAmplitude, ite_eq_right hz, f]
  have hphase (z : Space) : ‖Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hFc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfi
  have hp : Continuous (fun z : Space ↦
      Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I)) := by fun_prop
  have hFi : Integrable F := hF.norm.mono' (hp.smul hFc).aestronglyMeasurable
    (.of_forall fun z ↦ by
      change ‖Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) • (𝓕 f) z‖ ≤ ‖(𝓕 f) z‖
      rw [norm_smul, hphase, one_mul])
  have hGi : Integrable G := hFi.congr hEq.symm
  have hzero : G 0 = c (t, ξ) := by
    simp [G, compactWeylShiftAmplitude]
  change (∫ z, G z ∂(volume + Measure.dirac 0)) = _
  rw [integral_add_measure hGi (integrable_dirac eNorm_lt_top), integral_dirac, hzero,
    integral_congr_ae hEq, add_comm (c (t, ξ))]
  change (∫ z, F z) + c (t, ξ) = f y + c (t, ξ)
  rw [← congrFun hInv y, Real.fourierInv_eq']

/-- The midpoint symbol of a symmetric bilinear metric differs from the
mixed input–output gradient symbol by the pure shift quadratic term. -/
theorem weyl_midpoint_metric_sub_gradient (B : Space →L[ℝ] Space →L[ℝ] ℂ)
    (hs : ∀ x y, B x y = B y x) (ξ z : Space) :
    B (ξ - (1 / 2 : ℝ) • z) (ξ - (1 / 2 : ℝ) • z) - B ξ (ξ - z) =
      (1 / 4 : ℝ) • B z z := by
  rw [map_sub B, map_smul B]
  change B ξ (ξ - (1 / 2 : ℝ) • z) - (1 / 2 : ℝ) • B z (ξ - (1 / 2 : ℝ) • z) -
    B ξ (ξ - z) = _
  simp only [map_sub, map_smul, hs z ξ, Complex.real_smul]
  push_cast
  ring

/-- The difference between the metric Weyl midpoint and the mixed gradient
kernel is bounded on joint `L²` by the second absolute shift moment of the
metric amplitude. -/
theorem memLp_timeWeyl_midpoint_metric_sub_gradient
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {B : T × Space → Space →L[ℝ] Space →L[ℝ] ℂ} {A : Space → ℝ}
    {v : T × Space → ℂ} (hB : Measurable B)
    (hs : ∀ t z ξ η, B (t, z) ξ η = B (t, z) η ξ)
    (hA : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ‖B (t, z)‖ ≤ A z)
    (hM : Integrable (fun z ↦ (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2)) ν)
    (hA₀ : ∀ z, 0 ≤ A z) (hv : Measurable v) (hvi : MemLp v 2 (τ.prod volume)) :
    let q := fun (p : T × Space × Space) ↦ B (p.1, p.2.1) p.2.2 p.2.2 -
      B (p.1, p.2.1) (p.2.2 + (1 / 2 : ℝ) • p.2.1) (p.2.2 - (1 / 2 : ℝ) • p.2.1)
    MemLp (timeWeylShiftIntegral ν q v) 2 (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral ν q v) 2 (τ.prod volume) ≤
        (∫ z, (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2) ∂ν) * lpNorm v 2 (τ.prod volume) := by
  let a (z : Space) := (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2)
  let p (x : T × Space × Space) := (1 / 4 : ℝ) • B (x.1, x.2.1) x.2.1 x.2.1
  have he (t : T) (z η : Space) :
      B (t, z) η η - B (t, z) (η + (1 / 2 : ℝ) • z) (η - (1 / 2 : ℝ) • z) =
        p (t, z, η) := by
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by rw [← add_smul]; norm_num
    have hR : η + (1 / 2 : ℝ) • z - z = η - (1 / 2 : ℝ) • z := calc
      _ = η + (1 / 2 : ℝ) • z - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) :=
        congrArg (fun w ↦ η + (1 / 2 : ℝ) • z - w) hz.symm
      _ = _ := by abel
    have h := weyl_midpoint_metric_sub_gradient (B (t, z)) (hs t z)
      (η + (1 / 2 : ℝ) • z) z
    simpa only [add_sub_cancel_right, hR, p] using h
  have hp : Measurable p := by
    have hpair : Measurable (fun x : T × Space × Space ↦ B (x.1, x.2.1)) :=
      hB.comp (measurable_fst.prodMk measurable_snd.fst)
    have heval : Continuous (fun x : (Space →L[ℝ] Space →L[ℝ] ℂ) × Space ↦ x.1 x.2 x.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact (heval.measurable.comp (hpair.prodMk measurable_snd.fst)).const_smul (1 / 4 : ℝ)
  have hpA : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ η, ‖p (t, z, η)‖ ≤ a z * japaneseBracket η ^ (0 : ℝ) :=
    hA.mono fun t ht ↦ ht.mono fun z hz η ↦ by
      simp only [p, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        Real.rpow_zero, mul_one, a, sq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← mul_assoc]
      exact (ContinuousLinearMap.le_opNorm (B (t, z) z) z).trans <|
        mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm (B (t, z)) z).trans <|
            mul_le_mul_of_nonneg_right hz (norm_nonneg z)) (norm_nonneg z)
  have hC : 0 ≤ ∫ z, a z ∂ν := integral_nonneg fun z ↦
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (mul_nonneg (hA₀ z) (sq_nonneg ‖z‖))
  have h := memLp_timeWeylShiftIntegral (C := ∫ z, a z ∂ν) 0 0 hp hv hpA
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hM) hC
    (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one]; exact le_rfl)
    (by simpa only [spatialFourierWeight_zero] using hvi)
  have hq : (fun (x : T × Space × Space) ↦ B (x.1, x.2.1) x.2.2 x.2.2 -
      B (x.1, x.2.1) (x.2.2 + (1 / 2 : ℝ) • x.2.1) (x.2.2 - (1 / 2 : ℝ) • x.2.1)) = p :=
    funext fun x ↦ he x.1 x.2.1 x.2.2
  dsimp only
  rw [hq]
  simpa only [sub_zero, spatialFourierWeight_zero, a] using h

end NLW
