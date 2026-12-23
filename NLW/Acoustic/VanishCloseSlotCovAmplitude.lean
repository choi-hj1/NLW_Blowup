module

public import NLW.Acoustic.VanishCloseSlotCovProduct
public import NLW.Scalar.WeylCompactCovector

import all NLW.Scalar.WeylCompactCovector
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WindowFourierDecay
import NLW.Acoustic.VanishCloseSlotCovSwap
import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.FourierField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Order-zero Weyl amplitudes of evaluated compact symbols

Lemma B.5 and (B.19). An evaluated compact symbol satisfies `|∂_ξ^i ∂_y^j q| ≤ C ⟨ξ⟩^{-i}`,
uniformly in the two scales. Twelve spatial jets give its Fourier amplitude a decay `⟨z⟩^{-12}`,
which is used as the density of a finite shift measure. The amplitude divided by this density
satisfies the order-zero bounds which the frozen pairings require, with uniform constants.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

/-- The density `⟨z⟩^{-12}` of the shift measure. -/
@[expose] noncomputable def slotCovWeight (z : Space) : ℝ := (japaneseBracket z ^ (12 : ℕ))⁻¹

theorem slotCovWeight_pos (z : Space) : 0 < slotCovWeight z :=
  inv_pos.mpr (pow_pos (japaneseBracket_pos z) _)

theorem measurable_slotCovWeight : Measurable slotCovWeight :=
  ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12).inv

private theorem slotCov_integrable_moment (k : ℕ) (hk : k ≤ 8) :
    Integrable fun z : Space ↦ slotCovWeight z * japaneseBracket z ^ k := by
  have hJ : Measurable (japaneseBracket (E := Space)) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  refine integrable_japaneseBracket_neg_four.mono'
    (measurable_slotCovWeight.mul (hJ.pow_const k)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hz := japaneseBracket_pos z
  rw [Real.norm_of_nonneg (mul_nonneg (slotCovWeight_pos z).le (pow_nonneg hz.le _)),
    slotCovWeight, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz.ne']
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by omega)

/-- The shift measure with density `⟨z⟩^{-12}` is finite. -/
theorem isFiniteMeasure_slotCovWeight : IsFiniteMeasure (slotCovShiftMeasure slotCovWeight) := by
  refine isFiniteMeasure_slotCovShiftMeasure ?_
  simpa only [pow_zero, mul_one] using slotCov_integrable_moment 0 (by norm_num)

private theorem slotCov_integrable_pow (k : ℕ) (hk : k ≤ 8) :
    Integrable (fun z : Space ↦ japaneseBracket z ^ k) (slotCovShiftMeasure slotCovWeight) := by
  refine (integrable_withDensity_iff_integrable_smul'
    measurable_slotCovWeight.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
  refine (slotCov_integrable_moment k hk).congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (slotCovWeight_pos z).le, smul_eq_mul]

/-- The shift moment required by the errors of the frozen pairings. -/
theorem integrable_slotCovWeight_shift :
    Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2)))
      ((slotCovShiftMeasure slotCovWeight).prod (slotCovShiftMeasure slotCovWeight)) := by
  have := isFiniteMeasure_slotCovWeight
  have hJ : Continuous (japaneseBracket (E := Space)) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous
  have h₃ := slotCov_integrable_pow 3 (by norm_num)
  refine ((h₃.mul_prod h₃).const_mul 16).mono' (Continuous.aestronglyMeasurable ?_)
    (.of_forall fun z ↦ ?_)
  · exact (((continuous_const.mul (hJ.comp continuous_fst)).mul continuous_fst.norm).add
      ((continuous_const.mul (hJ.comp continuous_snd)).mul continuous_snd.norm)).mul
        (continuous_const.mul (hJ.comp (continuous_fst.add continuous_snd)))
  · have h₁ := one_le_japaneseBracket z.1
    have h₂ := one_le_japaneseBracket z.2
    have hn₁ := norm_le_japaneseBracket z.1
    have hn₂ := norm_le_japaneseBracket z.2
    have hs : japaneseBracket (z.1 + z.2) ≤ japaneseBracket z.1 + ‖z.2‖ :=
      japaneseBracket_add_le z.1 z.2
    have hp := japaneseBracket_pos (z.1 + z.2)
    generalize japaneseBracket z.1 = x at *
    generalize japaneseBracket z.2 = y at *
    have hx₀ : 0 ≤ x := zero_le_one.trans h₁
    have hy₀ : 0 ≤ y := zero_le_one.trans h₂
    have hxy : x + y ≤ 2 * (x * y) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), h₁, h₂,
        mul_nonneg hx₀ (sub_nonneg.mpr h₂), mul_nonneg hy₀ (sub_nonneg.mpr h₁)]
    have hsq : x ^ 2 + y ^ 2 ≤ 2 * (x ^ 2 * y ^ 2) := by
      have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ h₁
      have hy₂ : 1 ≤ y ^ 2 := one_le_pow₀ h₂
      nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hy₂),
        mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx₂)]
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * x * x + 2 * y * y) * (2 * (x + y)) := by
        refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hn₁ (by positivity))
          (mul_le_mul_of_nonneg_left hn₂ (by positivity)))
          (mul_le_mul_of_nonneg_left (hs.trans (by linarith)) (by norm_num))
          (by positivity) (by positivity)
      _ = 4 * ((x ^ 2 + y ^ 2) * (x + y)) := by ring
      _ ≤ 4 * ((2 * (x ^ 2 * y ^ 2)) * (2 * (x * y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsq hxy (by positivity) (by positivity)) (by norm_num)
      _ = 16 * (x ^ 3 * y ^ 3) := by ring

/-- The Fourier amplitude of a symbol `a ξ y`, divided by the density of the shift
measure. -/
@[expose] noncomputable def slotCovAmplitude (a : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  (slotCovWeight z)⁻¹ • 𝓕 (a ξ) z

private theorem slotCov_norm_mul_le {r : ℝ} {z : Space} {C : ℝ}
    (h : r ≤ C * japaneseBracket z ^ (-12 : ℤ)) : ‖(slotCovWeight z)⁻¹‖ * r ≤ C := by
  have hz := japaneseBracket_pos z
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (slotCovWeight_pos z).le), slotCovWeight, inv_inv]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hz.le _)).trans_eq ?_
  rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  field_simp

/-- Appendix B.4, (B.19): symbols of order zero with spatially compact support have order-zero shift
amplitudes; the constants depend on the support only, apart from a linear dependence on the symbol
bound. -/
theorem exists_slotCovAmplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → Space → ℂ} {L : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (Function.uncurry a) → (∀ ξ, tsupport (a ξ) ⊆ K) →
      (∀ i ≤ 2, ∀ j ≤ 12, ∀ ξ y, ‖iteratedFDeriv ℝ i (fun η ↦ iteratedFDeriv ℝ j (a η) y) ξ‖ ≤
        L * (japaneseBracket ξ)⁻¹ ^ i) →
      ∃ b : WeylAmplitudeBounds (slotCovAmplitude a) 0,
        b.C₀ = C * L ∧ b.C₁ = C * L ∧ b.C₂ = C * L := by
  refine ⟨signedFourierConstant K, signedFourierConstant_nonneg K, ?_⟩
  intro a L hL ha hs hj
  let a' (y ξ : Space) : ℂ := a ξ y
  have ha' : ContDiff ℝ ∞ (Function.uncurry a') := ha.comp (contDiff_snd.prodMk contDiff_fst)
  have hs' (ξ : Space) : tsupport (fun y ↦ a' y ξ) ⊆ K := hs ξ
  have hpow (i : ℕ) (ξ : Space) : (japaneseBracket ξ)⁻¹ ^ i = japaneseBracket ξ ^ ((0 : ℝ) - i) := by
    rw [zero_sub, Real.rpow_neg (japaneseBracket_pos ξ).le, Real.rpow_natCast, inv_pow]
  have h₀ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a' x ξ) y‖ ≤
      L * japaneseBracket ξ ^ (0 : ℝ) := fun n hn y ξ ↦ by
    have h := hj 0 (by norm_num) n hn ξ y
    rw [norm_iteratedFDeriv_zero, pow_zero] at h
    rw [Real.rpow_zero]
    exact h
  have h₁ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a' x) ξ) y‖ ≤
      L * japaneseBracket ξ ^ ((0 : ℝ) - 1) := fun n hn y ξ ↦ by
    have h := (norm_slotCov_iteratedFDeriv_fderiv_le ha n ξ y).trans (hj 1 (by norm_num) n hn ξ y)
    rw [hpow, Nat.cast_one] at h
    exact h
  have h₂ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a' x)) ξ) y‖ ≤
      L * japaneseBracket ξ ^ ((0 : ℝ) - 2) := fun n hn y ξ ↦ by
    have h := (norm_slotCov_iteratedFDeriv_fderiv_fderiv_le ha n ξ y).trans
      (hj 2 le_rfl n hn ξ y)
    rw [hpow, Nat.cast_ofNat] at h
    exact h
  have hb (z ξ : Space) := signed_compact_bounds hK hL ha' hs' h₀ h₁ h₂ z ξ
  have hdiff (l ξ : Space) := window_spatial_fourier_z_derivatives hK ha' hs' l ξ
  have hreg (l : Space) : ContDiff ℝ 2 (windowSpatialFourier a' l) := by
    have hfirst : Differentiable ℝ (windowSpatialFourier a' l) :=
      fun ξ ↦ (hdiff l ξ).1.differentiableAt
    have hsecond : Differentiable ℝ (fderiv ℝ (windowSpatialFourier a' l)) :=
      fun ξ ↦ (hdiff l ξ).2.differentiableAt
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hfirst, by simp, contDiff_one_iff_fderiv.mpr ⟨hsecond, ?_⟩⟩
    have ha₂ := contDiff_window_z_fderiv (q := fun y ↦ fderiv ℝ (a' y))
      (contDiff_window_z_fderiv ha')
    have hz (y : Space) (hy : y ∉ K) : a' y = 0 := by
      funext ξ
      exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ a' x ξ) (fun h ↦ hy (hs' ξ h))
    rw [show fderiv ℝ (fderiv ℝ (windowSpatialFourier a' l)) =
      (fun ξ ↦ 𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (a' y)) ξ) l) from
      funext fun ξ ↦ (hdiff l ξ).2.fderiv]
    exact (show Differentiable ℝ (fun ξ ↦ 𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (a' y)) ξ) l) from
      fun ξ ↦ (hasFDerivAt_window_fourier (q := fun y ↦ fderiv ℝ (fderiv ℝ (a' y))) hK
        (ha₂.of_le (by simp)) (fun y hy z ↦ by
          simp only [hz y hy, fderiv_zero, Pi.zero_apply]) l ξ).differentiableAt).continuous
  have hfun (z : Space) :
      slotCovAmplitude a z = (slotCovWeight z)⁻¹ • windowSpatialFourier a' z := rfl
  have hmeas : Measurable (Function.uncurry (slotCovAmplitude a)) :=
    (measurable_slotCovWeight.inv.comp measurable_fst).smul
      (measurable_window_spatial_fourier ha'.continuous.measurable)
  let b : WeylAmplitudeBounds (slotCovAmplitude a) 0 := {
    measurable := hmeas
    contDiff := fun z ↦ by
      rw [hfun]
      exact contDiff_const.smul (hreg z)
    C₀ := signedFourierConstant K * L
    C₁ := signedFourierConstant K * L
    C₂ := signedFourierConstant K * L
    norm_le := fun z ξ ↦ by
      rw [hfun, Pi.smul_apply, mul_assoc, norm_smul]
      exact slotCov_norm_mul_le (hb z ξ).1
    norm_fderiv_le := fun z ξ ↦ by
      rw [hfun, fderiv_const_smul_field, Pi.smul_apply, mul_assoc, norm_smul]
      exact slotCov_norm_mul_le (hb z ξ).2.1
    norm_second_fderiv_le := fun z ξ ↦ by
      rw [hfun]
      simp_rw [fderiv_const_smul_field]
      rw [Pi.smul_apply, mul_assoc]
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (slotCov_norm_mul_le (hb z ξ).2.2) }
  exact ⟨b, rfl, rfl, rfl⟩

/-- An evaluated test is jointly smooth in the covector and in the position. -/
theorem contDiff_uncurry_slotCov_test
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {ε R : ℝ}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) {p : P} {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    (hEll : ∀ y v, 0 ≤ ⟪v, B (p, y) v⟫_ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (compactWeylTestWithDirection B χ ρ Q p H N)) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  have h := contDiff_spatial_jet_evaluated (p := p) hB hχ hQ hρ hε hlo hhi hH hN hEll 0 n
  let L := (continuousMultilinearCurryFin0 ℝ Space ℂ).toContinuousLinearEquiv
  have he := L.contDiff.comp h
  simpa [L, Function.comp_def, iteratedFDeriv_zero_apply, Function.uncurry_def] using he

/-- Appendix B.4, (B.19): the evaluated compact Weyl tests have order-zero shift amplitudes,
uniformly over a compact set of parameters and over both scales. -/
theorem exists_slotCov_test_amplitude_bounds
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0,
      ∃ b : WeylAmplitudeBounds
        (slotCovAmplitude (compactWeylTestWithDirection B χ ρ Q p H N)) 0,
        b.C₀ = C ∧ b.C₁ = C ∧ b.C₂ = C := by
  obtain ⟨C, hC, hamp⟩ := exists_slotCovAmplitude_bounds hK
  choose D hD hjet using fun k : Fin 3 × Fin 13 ↦
    exists_uniform_mixed_jet_compactWeylTestWithDirection
      hA hK hc hEll hB hχ hχK hQ hρ hε hlo hhi (k.1 : ℕ) (k.2 : ℕ)
  let L := ∑ k, D k
  have hL : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ hD k
  refine ⟨C * L, mul_nonneg hC hL, fun p hp H hH N hN ↦ hamp hL
    (contDiff_uncurry_slotCov_test hB hχ hQ hρ hε hlo hhi hH hN
      fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y v))
    (fun ξ ↦ tsupport_evaluated_subset hχK p H N ξ) fun i hi j hj ξ y ↦ ?_⟩
  let k : Fin 3 × Fin 13 := (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hjet k p hp H hH N hN ξ y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_univ k))
    (pow_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le) _))

end NLW
