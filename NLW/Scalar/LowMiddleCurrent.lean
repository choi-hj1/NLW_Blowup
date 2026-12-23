module

public import NLW.Scalar.CarrierSystem
public import NLW.Scalar.LowWeylDiagonal
public import NLW.Scalar.LowCurrent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Current on the positive part of the low band

Fourier separation controls the discarded velocity before division by the
scale. The carrier rows and the normalized frame identify the principal
physical current on a positive annulus.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- A second shift moment gives two powers of the scale when the left Fourier
cutoff and the midpoint amplitude are separated. -/
theorem memLp_low_middle_separated_cutoff {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν] {q : ℝ × Space × Space → ℂ}
    {u : ℝ × Space → ℂ} {ℓ : ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℝ → ℝ} {lam : ℝ → Space → ℝ} {a b h : ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ h)
    (hlam : ∀ t, LipschitzWith 1 (lam t))
    (hℓ : ∀ t x, ℓ (t, x) ≠ 0 → H t * lam t x ≤ a)
    (hs : ∀ t z η, q (t, z, η) ≠ 0 → b ≤ H t * lam t η)
    (hℓm : Measurable ℓ) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume))
    (hℓb : ∀ t x, ‖ℓ (t, x)‖ ≤ 1) (hA₀ : ∀ z, 0 ≤ A z)
    (hA : ∀ t z η, ‖q (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖ ^ 2) ν) :
    let F := fun x ↦ ℓ x * timeWeylShiftIntegral ν q u x
    MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤
        ((h / (2 * (b - a))) ^ 2 * ∫ z, A z * ‖z‖ ^ 2 ∂ν) *
          lpNorm u 2 (τ.prod volume) := by
  let c := h / (2 * (b - a))
  have hc : 0 ≤ c := div_nonneg hh (by linarith)
  let ds : Set (ℝ × Space × Space) := {x | 1 ≤ c * ‖x.2.1‖}
  let Q := ds.indicator q
  have hds : MeasurableSet ds := measurableSet_le measurable_const
    (measurable_snd.fst.norm.const_mul c)
  have hQ := memLp_low_weyl_separated_cutoff hab hh hH hlam hℓ
    (q := Q) (A := fun z ↦ c * (A z * ‖z‖))
    (fun t z η hz ↦ hs t z η fun hzero ↦ hz (by simp [Q, hzero]))
    hℓm (hqm.indicator hds) hum hu hℓb
    (fun z ↦ mul_nonneg hc (mul_nonneg (hA₀ z) (norm_nonneg _)))
    (fun t z η ↦ by
      by_cases hz : (t, z, η) ∈ ds
      · dsimp only [Q]; rw [Set.indicator_of_mem hz]
        exact (hA t z η).trans
          (by simpa only [mul_comm c, mul_assoc] using
            (le_mul_of_one_le_right (hA₀ z) (show 1 ≤ c * ‖z‖ from hz)))
      · dsimp only [Q]; rw [Set.indicator_of_notMem hz, norm_zero]
        exact mul_nonneg hc (mul_nonneg (hA₀ z) (norm_nonneg _)))
    ((hAm.mul continuous_norm.measurable).const_mul c)
    (by
      convert hi.const_mul c using 1
      funext z
      ring)
  have heq : (fun x ↦ ℓ x * timeWeylShiftIntegral ν Q u x) =
      fun x ↦ ℓ x * timeWeylShiftIntegral ν q u x := by
    funext x
    by_cases hzero : ℓ x = 0
    · simp only [hzero, zero_mul]
    · congr 1
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      let η := x.2 - (1 / 2 : ℝ) • z
      change Q (x.1, z, η) * u (x.1, x.2 - z) =
        q (x.1, z, η) * u (x.1, x.2 - z)
      by_cases hz : q (x.1, z, η) = 0
      · simp [Q, hz]
      have hd := (hlam x.1).dist_le_mul η x.2
      have hη : η - x.2 = -(1 / 2 : ℝ) • z := by
        dsimp only [η]
        rw [sub_sub_cancel_left, neg_smul]
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, hη, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), neg_neg] at hd
      have hgap : b - a ≤ h * ((1 / 2 : ℝ) * ‖z‖) := by
        calc
          _ ≤ H x.1 * lam x.1 η - H x.1 * lam x.1 x.2 :=
            sub_le_sub (hs _ _ _ hz) (hℓ _ _ hzero)
          _ ≤ H x.1 * ((1 / 2 : ℝ) * ‖z‖) := by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (hH _).1
          _ ≤ _ := mul_le_mul_of_nonneg_right (hH _).2 (by positivity)
      have hz' : (x.1, z, η) ∈ ds := by
        change 1 ≤ h / (2 * (b - a)) * ‖z‖
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * (b - a)), one_mul]
        linarith only [hgap]
      dsimp only [Q]; rw [Set.indicator_of_mem hz']
  rw [heq] at hQ
  refine ⟨hQ.1, hQ.2.trans_eq ?_⟩
  have hmoment : (∫ z, c * (A z * ‖z‖) * ‖z‖ ∂ν) = c * ∫ z, A z * ‖z‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  rw [hmoment]
  change (c * (c * _) * _) = (c ^ 2 * _ * _)
  ring

/-- If the input cutoff is separated from the test midpoint, the discarded
velocity is controlled by the weighted velocity `HDw`. Both shift moments
are used before removing the factor of `H` from the input. -/
theorem memLp_low_middle_right_velocity_tail {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν] {q : ℝ × Space × Space → ℂ}
    {u ℓ : ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℝ → ℝ} {lam : ℝ → Space → ℝ} {d h : ℝ}
    (hd : 0 < d) (hH : ∀ t, 0 < H t ∧ H t ≤ h) (hHm : Measurable H)
    (hlam : ∀ t, LipschitzWith 1 (lam t))
    (hsep : ∀ t z ξ η, q (t, z, ξ) ≠ 0 → ℓ (t, η) ≠ 0 →
      d ≤ |H t * lam t ξ - H t * lam t η|)
    (hℓm : Measurable ℓ) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume)) (hℓb : ∀ t x, ‖ℓ (t, x)‖ ≤ 1)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ t z η, ‖q (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖ ^ 2) ν) :
    let F := timeWeylShiftIntegral ν q (fun x ↦ ℓ x * ((H x.1 : ℂ)⁻¹ * u x))
    MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤
        (h / (2 * d) ^ 2 * ∫ z, A z * ‖z‖ ^ 2 ∂ν) * lpNorm u 2 (τ.prod volume) := by
  let c := h / (2 * d) ^ 2
  have hc : 0 ≤ c := div_nonneg ((hH 0).1.le.trans (hH 0).2) (sq_nonneg _)
  let B (z : Space) := c * (A z * ‖z‖ ^ 2)
  have hB : ∀ z, 0 ≤ B z := fun z ↦ mul_nonneg hc (mul_nonneg (hA₀ z) (sq_nonneg _))
  let v (x : ℝ × Space) := ℓ x * ((H x.1 : ℂ)⁻¹ * u x)
  have hv : Measurable v := hℓm.mul
    ((Complex.continuous_ofReal.measurable.comp (hHm.comp measurable_fst)).inv.mul hum)
  let K (t : ℝ) (x z : Space) := q (t, z, x - (1 / 2 : ℝ) • z) * v (t, x - z)
  have hK (t : ℝ) : Measurable (Function.uncurry (K t)) :=
    (hqm.comp (by fun_prop)).mul (hv.comp (by fun_prop))
  have hdom (t : ℝ) (x z : Space) : ‖K t x z‖ ≤ B z * ‖u (t, x - z)‖ := by
    let ξ := x - (1 / 2 : ℝ) • z
    let η := x - z
    change ‖q (t, z, ξ) * (ℓ (t, η) * ((H t : ℂ)⁻¹ * u (t, η)))‖ ≤ _
    by_cases hq : q (t, z, ξ) = 0
    · simp only [hq, zero_mul, norm_zero]
      exact mul_nonneg (hB z) (norm_nonneg _)
    by_cases hℓ : ℓ (t, η) = 0
    · simp only [hℓ, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (hB z) (norm_nonneg _)
    have hsub : ξ - η = (1 / 2 : ℝ) • z := by
      dsimp only [ξ, η]
      module
    have hdist := (hlam t).dist_le_mul ξ η
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, hsub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdist
    have hgap := (hsep t z ξ η hq hℓ).trans (show
          |H t * lam t ξ - H t * lam t η| ≤ H t * ((1 / 2 : ℝ) * ‖z‖) by
        rw [← mul_sub, abs_mul, abs_of_pos (hH t).1]
        exact mul_le_mul_of_nonneg_left hdist (hH t).1.le)
    have hb : (2 * d) ≤ H t * ‖z‖ := by linarith only [hgap]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * d) hb 2
    have hinv : (H t)⁻¹ ≤ c * ‖z‖ ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (hH t).1]
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc
        _ = (2 * d) ^ 2 := one_mul _
        _ ≤ (H t * ‖z‖) ^ 2 := hsq
        _ = H t * H t * ‖z‖ ^ 2 := by ring
        _ ≤ H t * h * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hH t).2 (hH t).1.le) (sq_nonneg _)
        _ = h * ‖z‖ ^ 2 * H t := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hH t).1.le]
    calc
      _ ≤ A z * (1 * (c * ‖z‖ ^ 2 * ‖u (t, η)‖)) := by
        have hnonneg := mul_nonneg (inv_nonneg.mpr (hH t).1.le) (norm_nonneg (u (t, η)))
        exact mul_le_mul (hA t z ξ)
          (mul_le_mul (hℓb t η) (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
            hnonneg zero_le_one) (mul_nonneg (norm_nonneg _) hnonneg) (hA₀ z)
      _ = B z * ‖u (t, x - z)‖ := by dsimp only [B, η]; ring
  have hBm : Measurable B := (hAm.mul (continuous_norm.measurable.pow_const 2)).const_mul c
  have hBi : Integrable B ν := hi.const_mul c
  have hFm : AEStronglyMeasurable (timeWeylShiftIntegral ν q v) (τ.prod volume) :=
    (measurable_timeWeylShiftIntegral (ν := ν) hqm hv).aestronglyMeasurable
  have hnorm := spacetime_memLp_two_of_slice_bound (integral_nonneg hB) hu hFm
    (.of_forall fun t ht ↦ by
      obtain ⟨_, hmem, hbound⟩ := memLp_integral_of_norm_le_parametric_shift
        (s := id) measurable_id (hK t) hBm hBi hB
        (hum.comp (measurable_const.prodMk measurable_id)) ht (hdom t)
      exact ⟨hmem, hbound⟩)
  simpa only [B, c, integral_const_mul] using hnorm

/-- The reciprocal in the singular row is extended using a cutoff in the
positive scaled frequency. -/
@[expose] noncomputable def lowMiddleChange (P g χ : ℝ → ℝ) (α k θ : ℝ) : Mat :=
  Complex.ofRealHom.mapMatrix
    !![g θ, k * (α * P θ); deriv g θ * (χ k / k), (1 + α) * g θ]

/-- A smooth cutoff vanishing near zero extends the reciprocal smoothly
through zero. In particular, a cutoff supported on a wider positive annulus
can be used in the second row. -/
theorem contDiff_low_middle_reciprocal {χ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hχ : ContDiff ℝ n χ) (h₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ n (fun k ↦ χ k / k) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h₀] with k hk
    rw [show χ k = 0 from hk, zero_div]
  · exact hχ.contDiffAt.div contDiffAt_id hk

/-- On its plateau the extended change is the physical Hill change. -/
theorem lowMiddleChange_eq {P g χ : ℝ → ℝ} {α k θ : ℝ} (hχ : χ k = 1) :
    lowMiddleChange P g χ α k θ =
      Complex.ofRealHom.mapMatrix (smallHillChange P g α k θ) := by
  simp only [lowMiddleChange, smallHillChange, hχ, div_eq_mul_inv, one_mul]

/-- The physical pair and the low carrier pair are related by the extended
change on a positive plateau, with the exact momentum correction retained. -/
theorem low_middle_carrier_rows {p : ℕ} {P g H θ b χ : ℝ → ℝ} {c δ t freq : ℝ}
    (w : ℝ → ℂ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ s, HasDerivAt P (g s) s) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (h₀ : P 0 ≠ 0) (hH : H t ≠ 0) (hfreq : freq ≠ 0) (hχ : χ (H t * freq) = 1) :
    let uv := carrierAmplitudes p P g H θ b c δ w t
    ![(freq : ℂ) * w t, carrierTransport b 0 w t + ((c + δ / 2 : ℝ) : ℂ) * w t] =
      lowMiddleChange P g χ (oscillatorAlpha p) (H t * freq) (θ t) *ᵥ
        ![(freq : ℂ) * uv.1, uv.2] := by
  intro uv
  obtain ⟨hw, hz⟩ := carrier_rows w hp ho hP hg h₀ hH
  change w t = _ * uv.1 + _ * (_ * uv.2) at hw
  change carrierMomentum H b c δ w t = _ * uv.1 + _ * (_ * uv.2) at hz
  simp only [RCLike.ofReal_eq_complex_ofReal] at hw hz
  rw [lowMiddleChange_eq hχ]
  have hH' : (H t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hfreq' : (freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfreq
  have hs : carrierTransport b 0 w t + ((c + δ / 2 : ℝ) : ℂ) * w t =
      carrierTransport b (c + δ / 2) w t := by
    simp only [carrierTransport, add_zero, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_add, add_mul, add_assoc]
  have hz' : carrierTransport b (c + δ / 2) w t =
      (((-(P (θ t) ^ p) : ℝ) : ℂ) * uv.1 +
        (((1 + oscillatorAlpha p) * g (θ t) : ℝ) : ℂ) * ((H t : ℂ) * uv.2)) / (H t : ℂ) :=
    (eq_div_iff hH').mpr (by rw [mul_comm]; exact hz)
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, smallHillChange, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (freq : ℂ) * w t =
      (g (θ t) : ℂ) * ((freq : ℂ) * uv.1) +
        ((H t * freq * (oscillatorAlpha p * P (θ t)) : ℝ) : ℂ) * uv.2
    rw [hw]
    simp only [Complex.ofReal_mul]
    ring
  · simp only [Fin.succ_zero_eq_one', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, smallHillChange,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change carrierTransport b 0 w t + ((c + δ / 2 : ℝ) : ℂ) * w t =
      ((deriv g (θ t) / (H t * freq) : ℝ) : ℂ) * ((freq : ℂ) * uv.1) +
        (((1 + oscillatorAlpha p) * g (θ t) : ℝ) : ℂ) * uv.2
    rw [hs, hz', (hg (θ t)).deriv]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hH', hfreq']

/-- The physical pair is recovered from inverse-frame coordinates by
`S R₀`. Subtracting the momentum correction recovers the unshifted velocity. -/
theorem low_middle_reconstruct_frame {p : ℕ} {P g H θ b χ : ℝ → ℝ}
    {c δ t freq : ℝ} {R : Mat} (w : ℝ → ℂ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ s, HasDerivAt P (g s) s) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (h₀ : P 0 ≠ 0) (hH : H t ≠ 0) (hfreq : freq ≠ 0)
    (hχ : χ (H t * freq) = 1) (hR : R.det ≠ 0) :
    let uv := carrierAmplitudes p P g H θ b c δ w t
    let Y := R⁻¹ *ᵥ ![(freq : ℂ) * uv.1, uv.2]
    ![(freq : ℂ) * w t, carrierTransport b 0 w t] =
      (lowMiddleChange P g χ (oscillatorAlpha p) (H t * freq) (θ t) * R) *ᵥ Y -
        ![0, ((c + δ / 2 : ℝ) : ℂ) * w t] := by
  intro uv Y
  have hw := low_middle_carrier_rows (θ := θ) (b := b) (c := c) (δ := δ)
    w hp ho hP hg h₀ hH hfreq hχ
  change ![(freq : ℂ) * w t, carrierTransport b 0 w t + ((c + δ / 2 : ℝ) : ℂ) * w t] =
    lowMiddleChange P g χ (oscillatorAlpha p) (H t * freq) (θ t) *ᵥ
      ![(freq : ℂ) * uv.1, uv.2] at hw
  dsimp only [Y]
  rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR),
    mul_one, ← hw]
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
  · exact (sub_zero _).symm
  · exact (add_sub_cancel_right _ _).symm

/-- The conjugated physical current is the signed diagonal form on the test
plateau. The normalization is the energy normalization of the regular frame. -/
theorem low_middle_frame_current {p : ℕ} {P g χ : ℝ → ℝ} {k θ : ℝ} {R : Mat}
    (hp : 1 < p) (hk : k ≠ 0) (hχ : χ k = 1)
    (hP : ∀ s, HasDerivAt P (g s) s) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (hR : Rᴴ * ((smallHillEnergy p P g : ℂ) • hillCurrentMatrix) * R = lowSignedCurrent) :
    let B := lowMiddleChange P g χ (oscillatorAlpha p) k θ * R
    Bᴴ * hillCurrentMatrix * B = lowSignedCurrent := by
  dsimp only
  rw [lowMiddleChange_eq hχ, Matrix.conjTranspose_mul]
  let S := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k θ)
  change (Rᴴ * Sᴴ) * hillCurrentMatrix * (S * R) = _
  calc
    _ = Rᴴ * (Sᴴ * hillCurrentMatrix * S) * R := by simp only [mul_assoc]
    _ = _ := by
      rw [smallHillChange_current_matrix hp hk hP hg 0 θ]
      exact hR

/-- A test supported in the plateau pulls back to the two signed
diagonal entries of the low frame, including where the test vanishes. -/
theorem low_middle_test_symbol {p : ℕ} {P g χ : ℝ → ℝ} {Q : ℂ} {k θ : ℝ} {R : Mat}
    (hp : 1 < p) (hQ : Q ≠ 0 → k ≠ 0 ∧ χ k = 1)
    (hP : ∀ s, HasDerivAt P (g s) s) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (hR : Q ≠ 0 → Rᴴ * ((smallHillEnergy p P g : ℂ) • hillCurrentMatrix) * R = lowSignedCurrent) :
    let B := lowMiddleChange P g χ (oscillatorAlpha p) k θ * R
    Bᴴ * (Q • hillCurrentMatrix) * B = Matrix.diagonal ![Q, -Q] := by
  intro B
  by_cases hzero : Q = 0
  · subst Q
    simp only [zero_smul, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    change Q • (Bᴴ * hillCurrentMatrix * B) = _
    rw [low_middle_frame_current hp (hQ hzero).1 (hQ hzero).2 hP hg (hR hzero)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowSignedCurrent, Matrix.smul_apply, smul_eq_mul]

/-- The pointwise tested form in the reconstructed physical coordinates
is the difference of the two component pairings. -/
theorem low_middle_test_pairing {p : ℕ} {P g χ : ℝ → ℝ} {Q : ℂ} {k θ : ℝ} {R : Mat}
    (hp : 1 < p) (hQ : Q ≠ 0 → k ≠ 0 ∧ χ k = 1)
    (hP : ∀ s, HasDerivAt P (g s) s) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (hR : Q ≠ 0 → Rᴴ * ((smallHillEnergy p P g : ℂ) • hillCurrentMatrix) * R = lowSignedCurrent)
    (u v : Fin 2 → ℂ) :
    let B := lowMiddleChange P g χ (oscillatorAlpha p) k θ * R
    star (B *ᵥ v) ⬝ᵥ ((Q • hillCurrentMatrix) *ᵥ (B *ᵥ u)) =
      Q * u 0 * star (v 0) - Q * u 1 * star (v 1) := by
  intro B
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  have h := low_middle_test_symbol (θ := θ) hp hQ hP hg hR
  change Bᴴ * (Q • hillCurrentMatrix) * B = _ at h
  rw [h]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Pi.star_apply]
  ring

/-- The tested symbol identity holds for the actual oscillator frame on
the positive portion of the regular band. -/
theorem exists_oscillator_low_middle_test_pairing :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {χ : ℝ → ℝ} {Q : ℂ} {θ k : ℝ},
        (Q ≠ 0 → k ∈ Ioc 0 (1 / 8) ∧ χ k = 1) →
        ∀ u v : Fin 2 → ℂ,
          let R := oscillatorRegularHillFrame p hPc hgc (θ, k)
          let B := lowMiddleChange P g χ (oscillatorAlpha p) k θ * R
          star (B *ᵥ v) ⬝ᵥ ((Q • hillCurrentMatrix) *ᵥ (B *ᵥ u)) =
            Q * u 0 * star (v 0) - Q * u 1 * star (v 1) := by
  obtain ⟨p₀, _, _, hband⟩ := exists_oscillator_regular_hill_frame_band
  refine ⟨max p₀ 2, ?_⟩
  intro p P g hp hodd hP hg hP₀ he ha hPc hgc χ Q θ k hQ u v
  obtain ⟨_, _, _, _, _, _, _, hclosed⟩ :=
    hband ((le_max_left p₀ 2).trans hp) hodd hP hg hP₀ he ha
  have hp' : 1 < p := lt_of_lt_of_le (by decide : 1 < (2 : ℕ))
    ((le_max_right p₀ 2).trans hp)
  exact low_middle_test_pairing hp' (fun h ↦ ⟨(hQ h).1.1.ne', (hQ h).2⟩)
    hP hg (fun h ↦ ((hclosed k ⟨(hQ h).1.1.le, (hQ h).1.2⟩).2.2.2 θ).2.1) u v

private theorem norm_low_middle_pairing_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v w : X → ℂ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    ‖∫ x, v x * star (w x) ∂μ‖ ≤ lpNorm v 2 μ * lpNorm w 2 μ := by
  have h := norm_integral_le_integral_norm (μ := μ) (fun x ↦ v x * star (w x))
  simp only [norm_mul, norm_star] at h
  refine h.trans ?_
  have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp v (ENNReal.ofReal 2) μ by rw [ht]; exact hv)
    (show MemLp w (ENNReal.ofReal 2) μ by rw [ht]; exact hw)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    hv.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
    ENNReal.ofNat_ne_top hw.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using hh

/-- The discarded velocity vanishes in the tested pairing under a uniform
bound on `HDw` and a fixed cutoff margin. The input cutoff can be the
difference of two real cutoffs valued in `[0,1]`. -/
theorem tendsto_low_middle_right_velocity_pairing {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν] {q : ℕ → ℝ × Space × Space → ℂ}
    {u v ℓ : ℕ → ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℕ → ℝ → ℝ} {scale : ℕ → ℝ} {lam : ℕ → ℝ → Space → ℝ} {d M N : ℝ}
    (hd : 0 < d) (hH : ∀ n t, 0 < H n t ∧ H n t ≤ scale n)
    (hscale : Tendsto scale atTop (𝓝 0)) (hHm : ∀ n, Measurable (H n))
    (hlam : ∀ n t, LipschitzWith 1 (lam n t))
    (hsep : ∀ n t z ξ η, q n (t, z, ξ) ≠ 0 → ℓ n (t, η) ≠ 0 →
      d ≤ |H n t * lam n t ξ - H n t * lam n t η|)
    (hℓm : ∀ n, Measurable (ℓ n)) (hqm : ∀ n, Measurable (q n))
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hN : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ N)
    (hℓb : ∀ n t x, ‖ℓ n (t, x)‖ ≤ 1)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ n t z η, ‖q n (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖ ^ 2) ν) :
    let F n := timeWeylShiftIntegral ν (q n)
      (fun x ↦ ℓ n x * ((H n x.1 : ℂ)⁻¹ * u n x))
    Tendsto (fun n ↦ ∫ x, F n x * star (v n x) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro F
  let C := ∫ z, A z * ‖z‖ ^ 2 ∂ν
  have hC : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg (hA₀ z) (sq_nonneg _)
  have hF n := memLp_low_middle_right_velocity_tail hd (hH n) (hHm n) (hlam n) (hsep n)
    (hℓm n) (hqm n) (hum n) (hu n) (hℓb n) hA₀ (hA n) hAm hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ ((scale n / (2 * d) ^ 2 * C) * M) * N)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · have hs : 0 ≤ scale n := (hH n 0).1.le.trans (hH n 0).2
    have hb : 0 ≤ scale n / (2 * d) ^ 2 * C :=
      mul_nonneg (div_nonneg hs (sq_nonneg _)) hC
    exact (norm_low_middle_pairing_le (hF n).1 (hv n)).trans
      (mul_le_mul ((hF n).2.trans (mul_le_mul_of_nonneg_left (hM n) hb))
        (hN n) lpNorm_nonneg (mul_nonneg hb (lpNorm_nonneg.trans (hM n))))
  · simpa only [zero_div, zero_mul] using
      (((hscale.div_const ((2 * d) ^ 2)).mul_const C).mul_const M).mul_const N

/-- An order-minus-one midpoint product error gives a vanishing pairing
against a bounded sequence when its input escapes bounded frequencies. -/
theorem tendsto_low_middle_pair_order_neg_one {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ]
    {e : ℕ → ℝ → Space × Space → Space → ℂ}
    {u v : ℕ → ℝ × Space → ℂ} {A : Space × Space → ℝ} {M : ℝ}
    (he : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (e n t))))
    (hu : ∀ n, Measurable (u n)) (hu₂ : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume)) (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖e n t z ξ‖ ≤ A z * japaneseBracket ξ ^ (-1 : ℝ)) :
    let E n := fun x : ℝ × Space ↦ weylPairIntegral μ ν (e n x.1) (fun y ↦ u n (x.1, y)) x.2
    Tendsto (fun n ↦ ∫ x, E n x * star (v n x) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro E
  let C := ∫ z, A z * (2 * japaneseBracket (z.1 + z.2)) ∂(μ.prod ν)
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hE n := memLp_low_weyl_pair_order_neg_one (he n) (hu n)
    (memLp_spatialFourierWeight_of_nonpos hneg.le (hu₂.1 n)).1 hA hA₀ hi (hb n)
  have hsmall :=
    (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hneg hu₂.1 hu₂.2.1).mp hu₂
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦
    (C * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume)) * M)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · exact (norm_low_middle_pairing_le (hE n).1 (hv n)).trans
      (mul_le_mul (hE n).2 (hM n) lpNorm_nonneg ((hE n).2.trans' lpNorm_nonneg))
  · simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hsmall).mul_const M

open scoped ComplexConjugate in
/-- The principal midpoint product can be tested using any realization of
the same radian symbol. This permits testing the signed diagonal entries
after the pointwise current identity is applied. -/
theorem integral_low_middle_principal_pairing {μ ν ρ : Measure Space}
    [SFinite μ] [SFinite ν] [SFinite ρ] {q f a : Space → Space → ℂ}
    (u v : SchwartzMap Space ℂ)
    (hs : ∀ y ξ, weylShiftSymbol μ q y ξ * weylShiftSymbol ν f y ξ =
      weylShiftSymbol ρ a y ξ)
    (hqf : ∀ ξ, Integrable (fun z : Space × Space ↦ q z.1 ξ * f z.2 ξ) (μ.prod ν))
    (ha : ∀ ξ, Integrable (fun z ↦ a z ξ) ρ)
    (hK : Integrable (fun p : (Space × Space) × Space ↦
      (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (u (p.2 - (p.1.1 + p.1.2)) * conj (v p.2))) ((μ.prod ν).prod volume))
    (hA : Integrable (fun p : Space × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (u (p.2 - p.1) * conj (v p.2))) (ρ.prod volume)) :
    (∫ ξ, weylPairIntegral μ ν (fun z η ↦ q z.1 η * f z.2 η) u ξ * conj (v ξ)) =
      ∫ ξ, weylFourierOp ρ a u ξ * conj (v ξ) := by
  have hsum : Measurable (fun z : Space × Space ↦ z.1 + z.2) :=
    measurable_fst.add measurable_snd
  have hleft := integral_radian_weyl_pairing (σ := μ.prod ν) _ hsum _ u v hqf hK
  have hright := integral_radian_weyl_pairing (σ := ρ) id measurable_id a u v ha hA
  rw [show (∫ ξ, weylPairIntegral μ ν (fun z η ↦ q z.1 η * f z.2 η) u ξ * conj (v ξ)) =
    _ from hleft, show (∫ ξ, weylFourierOp ρ a u ξ * conj (v ξ)) = _ from hright]
  simp only [id_eq]
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  dsimp only
  congr 1
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have h := low_weyl_pair_zero_order_symbol (μ := μ) (ν := ν) (q := q) (f := f)
    (y := y) (η := ξ)
  change (∫ z : Space × Space, radianPhase y (z.1 + z.2) * (q z.1 ξ * f z.2 ξ) ∂(μ.prod ν)) =
    _ at h
  exact congrArg (fun a ↦ a * _) (h.trans (hs y ξ))

/-- In a tested composition of order-zero operators, the zeroth midpoint
product gives the pairing up to a vanishing error on escaping input. -/
theorem tendsto_low_middle_weyl_comp_pairing {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    {u v : ℕ → ℝ × Space → ℂ} {A : Space × Space → ℝ} {M : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0) (hf : ∀ n t, WeylAmplitudeBounds (f n t) 0)
    (hu : ∀ n, Measurable (u n)) (hu₂ : free_of_bounded_frequencies (τ.prod volume) u)
    (huBound : ∀ n t, ∃ D, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume)) (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (he : ∀ n, Measurable (Function.uncurry
      (fun t ↦ Function.uncurry (metricFactorErrorAmplitude (q n t) (f n t)))))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ t ∂τ, ∀ z, (hq n t).C₀ * (hf n t).C₁ *
        (2 * japaneseBracket z.1) * ‖z.1‖ +
        (hq n t).C₁ * (hf n t).C₀ * (2 * japaneseBracket z.2) * ‖z.2‖ ≤ A z) :
    let F n := fun x : ℝ × Space ↦
      weylFourierOp μ (q n x.1) (weylFourierOp ν (f n x.1) (fun y ↦ u n (x.1, y))) x.2
    let G n := fun x : ℝ × Space ↦ weylPairIntegral μ ν
      (fun z y ↦ q n x.1 z.1 y * f n x.1 z.2 y) (fun y ↦ u n (x.1, y)) x.2
    (∀ n, MemLp (F n) 2 (τ.prod volume)) →
    Tendsto (fun n ↦ (∫ x, F n x * star (v n x) ∂(τ.prod volume)) -
      (∫ x, G n x * star (v n x) ∂(τ.prod volume))) atTop (𝓝 0) := by
  intro F G hF
  let e n t := metricFactorErrorAmplitude (q n t) (f n t)
  let E n := fun x : ℝ × Space ↦ weylPairIntegral μ ν (e n x.1) (fun y ↦ u n (x.1, y)) x.2
  have herr n : ∀ᵐ t ∂τ, ∀ z ξ, ‖e n t z ξ‖ ≤ A z * japaneseBracket ξ ^ (-1 : ℝ) := by
    filter_upwards [hb n] with t ht z ξ
    exact (norm_low_weyl_order_zero_product_error (hq n t) (hf n t) z ξ).trans
      (mul_le_mul_of_nonneg_right (ht z) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
  have hE n := (memLp_low_weyl_pair_order_neg_one (he n) (hu n)
    (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) (hu₂.1 n)).1
    hA hA₀ hi (herr n)).1
  have heq n (x : ℝ × Space) : F n x = G n x + E n x := by
    obtain ⟨D, hD⟩ := huBound n x.1
    exact low_weyl_order_zero_comp_eq (hq n x.1) (hf n x.1)
      ((hu n).comp (measurable_const.prodMk measurable_id)) hD x.2
  have hG n : MemLp (G n) 2 (τ.prod volume) := by
    apply ((hF n).sub (hE n)).ae_eq
    exact .of_forall fun x ↦ by
      change F n x - E n x = G n x
      rw [heq, add_sub_cancel_right]
  have hpair n : (∫ x, F n x * star (v n x) ∂(τ.prod volume)) -
      (∫ x, G n x * star (v n x) ∂(τ.prod volume)) =
      ∫ x, E n x * star (v n x) ∂(τ.prod volume) := by
    have hv' : MemLp (fun x ↦ star (v n x)) 2 (τ.prod volume) :=
      (hv n).mono (continuous_star.comp_aestronglyMeasurable (hv n).aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_star _).le)
    have hFi : Integrable (fun x ↦ F n x * star (v n x)) (τ.prod volume) :=
      (hF n).integrable_mul hv'
    have hGi : Integrable (fun x ↦ G n x * star (v n x)) (τ.prod volume) :=
      (hG n).integrable_mul hv'
    rw [← integral_sub hFi hGi]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [heq, add_mul, add_sub_cancel_left])
  simp_rw [hpair]
  exact tendsto_low_middle_pair_order_neg_one (e := e) he hu hu₂ hv hM hA hA₀ hi herr

end NLW
