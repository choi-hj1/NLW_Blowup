module

public import NLW.Acoustic.FinitePhysicalDiskEnergy
public import NLW.Angular.OutgoingEnergyCorrection
public import NLW.Angular.OutgoingSelectedCauchyJets
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Outgoing finite-coefficient budgets

The logarithm in the zero-time-letter forcing estimate is retained in the
energy estimate and charged against the logarithmic bootstrap allowance.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped Matrix

/-- Section 4.4, (4.31) and (4.32): the undifferentiated-in-time source contribution, measured in
units of the paper's bootstrap allowance, is at most `U / R₀^(1/8)` on every prefix. This divides
out the logarithmic allowance at the terminal time; it does not improve the source. -/
theorem outgoing_low_source_div_bootstrap_le {ε R₀ b U : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hab : ε ^ 2 * R₀ ≤ b) (hU : 0 ≤ U)
    (hf : ContinuousOn f (Icc (ε ^ 2 * R₀) b))
    (hle : ∀ t ∈ Icc (ε ^ 2 * R₀) b, f t ≤ U * ε ^ 2) (D : ℕ) (hD : 1 ≤ D) :
    let a := ε ^ 2 * R₀
    (∫ t in a..b, f t / t) /
      (ε ^ 2 * R₀ ^ (1 / 8 : ℝ) * (1 + Real.log (b / a)) ^ D) ≤ U / R₀ ^ (1 / 8 : ℝ) := by
  intro a
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hM : 0 < R₀ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  let v := Real.log (b / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hp : v ≤ (1 + v) ^ D := (le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_right hv) hD)
  have hI : (∫ t in a..b, f t / t) ≤ U * ε ^ 2 * v := by
    have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ (fun _ ht ↦ (ha.trans_le ht.1).ne')
    simp only [div_eq_mul_inv]
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      ((hf.mul hc).intervalIntegrable_of_Icc hab) ((hc.const_mul (U * ε ^ 2)).intervalIntegrable_of_Icc hab)
      (fun t ht ↦ mul_le_mul_of_nonneg_right (hle t ht) (inv_nonneg.mpr (ha.le.trans ht.1)))
    rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)] at h
  apply (div_le_iff₀ (show 0 < ε ^ 2 * R₀ ^ (1 / 8 : ℝ) * (1 + v) ^ D by positivity)).mpr
  calc
    _ ≤ (U * ε ^ 2) * (1 + v) ^ D := hI.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by field_simp

private theorem finiteAcousticPointJet_zero (mode : FiniteGraphNormalization) (ε γ : ℝ)
    (p : FiniteAcousticPoint) : finiteAcousticPointJet mode ε γ (p.1, 0) = p.prevFirst := by
  simp [finiteAcousticPointJet, finiteGraphOrdinaryVelocity, acousticOuterShiftFirst,
    Matrix.mulVec, dotProduct, show (Fin.cases (0 : ℝ) (fun _ : Fin 4 ↦ 0) : Fin 5 → ℝ) = 0 from
      funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)]

/-- Section 4.4: the velocity slot at the zero perturbation is the normal Hessian coefficient of the
comparison jet, multiplied by the outgoing sign and normalization. The rotation completion does not
alter this slot. -/
theorem finiteAcoustic_outgoing_zero_velocity_mass {ε α ℓ δ γ : ℝ} (hε : ε ≠ 0)
    (p : FiniteAcousticPoint) (hd : p.speed ≠ 0) (hs : p.shear = 0) :
    let A := (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1
    A = -(acousticOuterPhysicalTensor α ℓ p.height p.prevFirst 0 0) / 2 := by
  intro A
  change (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α ℓ p.height
    (finiteAcousticPointJet .outgoing ε γ (p.1, 0)) p.shear (Matrix.of p.frame)).1 = _
  rw [finiteAcousticPointJet_zero, hs]
  let C := acousticOuterPhysicalTensor α ℓ p.height p.prevFirst
  let S := acousticOuterSignedFrame .outgoing ε p.speed 0 (ε⁻¹ • Matrix.of p.frame)
  have hS (i : Fin 4) : S i 0 = Fin.cases (-p.speed)⁻¹ (fun _ ↦ 0) i := by
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp [S, acousticOuterSignedFrame, acousticOuterSectionFrame]
  change (p.speed / (2 * ε)) * (-(p.speed * ε) * acousticOuterSectionTensor C S 0 0) = -C 0 0 / 2
  simp only [acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ (n := 3), hS, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  field_simp

/-- Section 4.4, (4.20): the finite velocity mass on an untilted section is within the finite-power
error of the outgoing model reciprocal mass. -/
theorem finiteAcoustic_outgoing_zero_velocity_mass_defect {ε α ℓ δ γ B : ℝ}
    (hε : ε ≠ 0) (p : FiniteAcousticPoint) (hd : p.speed ≠ 0) (hs : p.shear = 0)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hℓ : |ℓ| ≤ B) (hκ : |p.height| ≤ B) (hR : 0 < p.prevFirst.1)
    (hRi : p.prevFirst.1⁻¹ ≤ B)
    (hj₀ : (acousticOuterJet p.prevFirst 0).Bounded B)
    (hj₁ : (acousticOuterJet p.prevFirst (Pi.single 0 1)).Bounded B) :
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1 -
      (1 / p.prevFirst.1 - p.height)| ≤ 2 * α * (2 * B) ^ 128 := by
  have hδ : |(0 : ℝ)| ≤ B := by simpa using (zero_le_one.trans hB)
  have h₀ := ((acousticOuterJet p.prevFirst 0).scaledRhs_model_estimate hB hα hsmall
    hℓ hκ hδ hj₀ hR hRi).2.2.2
  have h₁ := ((acousticOuterJet p.prevFirst (Pi.single 0 1)).scaledRhs_model_estimate hB hα hsmall
    hℓ hκ hδ hj₁ hR hRi).2.2.2
  have he : (acousticOuterJet p.prevFirst (Pi.single 0 1)).modelRhs ℓ p.height 0 -
      (acousticOuterJet p.prevFirst 0).modelRhs ℓ p.height 0 = p.height - 1 / p.prevFirst.1 := by
    norm_num [ScaledAcousticJet.modelRhs, acousticOuterJet, ScaledAcousticJet.lapG, Pi.single_apply]
  rw [finiteAcoustic_outgoing_zero_velocity_mass hε p hd hs]
  change |-(2 * acousticOuterSecondSlot α ℓ p.height p.prevFirst 0) / 2 - _| ≤ _
  rw [show -(2 * acousticOuterSecondSlot α ℓ p.height p.prevFirst 0) / 2 -
      (1 / p.prevFirst.1 - p.height) =
        ((acousticOuterJet p.prevFirst 0).scaledRhs α ℓ p.height 0 -
          (acousticOuterJet p.prevFirst 0).modelRhs ℓ p.height 0) -
        ((acousticOuterJet p.prevFirst (Pi.single 0 1)).scaledRhs α ℓ p.height 0 -
          (acousticOuterJet p.prevFirst (Pi.single 0 1)).modelRhs ℓ p.height 0) by
    simp only [acousticOuterSecondSlot, acousticOuterPrincipal, acousticOuterResidual]
    linarith only [he]]
  exact ((abs_sub _ _).trans (add_le_add h₀ h₁)).trans (by simp only [two_mul α, add_mul, le_refl])

/-- Section 4.3, the residual of the profile: transfer the model residual at the comparison jet to
the finite velocity forcing. The additional error includes the finite damping term `δ R`. -/
theorem finiteAcoustic_outgoing_source_le {ε α ℓ δ γ B U : ℝ}
    (p : FiniteAcousticPoint) (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hℓ : |ℓ| ≤ B) (hκ : |p.height| ≤ B) (hδ : |δ| ≤ B)
    (hj : (acousticOuterJet p.prevFirst p.prevSecond).Bounded B)
    (hR : 0 < p.prevFirst.1) (hRi : p.prevFirst.1⁻¹ ≤ B)
    (hflat : |(acousticOuterJet p.prevFirst p.prevSecond).modelRhs ℓ p.height 0| ≤ U * ε ^ 2) :
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).2.2.2 1| ≤
      |p.speed| * (U * ε ^ 2 + |δ| * |p.prevFirst.1| + α * (2 * B) ^ 128) := by
  let j := acousticOuterJet p.prevFirst p.prevSecond
  have he := (j.scaledRhs_model_estimate hB hα hsmall hℓ hκ hδ hj hR hRi).2.2.2
  change |acousticOuterSignedComparisonSource .outgoing ε p.speed
      (j.scaledRhs α ℓ p.height δ)| ≤ _
  rw [acoustic_outer_signed_comparison_source_eq, abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show j.scaledRhs α ℓ p.height δ = j.modelRhs ℓ p.height 0 + δ * j.R +
      (j.scaledRhs α ℓ p.height δ - j.modelRhs ℓ p.height δ) by
    simp only [ScaledAcousticJet.modelRhs]; ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add hflat (by rw [abs_mul]; rfl))) he)

/-- The physical conormal with the graph-speed denominator removed. -/
noncomputable def finiteAcousticOutgoingConormal (ε : ℝ) (p : FiniteAcousticPoint) : Fin 4 → ℝ :=
  let S := acousticOuterSignedFrame .outgoing ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
  fun i ↦ p.speed * S i 0

private theorem outgoing_velocity_mass_conormal {ε α ℓ δ γ : ℝ} (hε : ε ≠ 0)
    (p : FiniteAcousticPoint) :
    let v := finiteAcousticOutgoingConormal ε p
    (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1 =
      -(finiteGraphContract (acousticOuterPhysicalTensor α ℓ p.height p.prevFirst)
        (Matrix.of fun i j ↦ v i * v j)) / 2 := by
  intro v
  change (acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α ℓ p.height
    (finiteAcousticPointJet .outgoing ε γ (p.1, 0)) p.shear (Matrix.of p.frame)).1 = _
  rw [finiteAcousticPointJet_zero]
  let C := acousticOuterPhysicalTensor α ℓ p.height p.prevFirst
  let S := acousticOuterSignedFrame .outgoing ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
  change (p.speed / (2 * ε)) * (-(p.speed * ε) * acousticOuterSectionTensor C S 0 0) = _
  have he : finiteGraphContract C (Matrix.of fun i j ↦ v i * v j) =
      p.speed ^ 2 * acousticOuterSectionTensor C S 0 0 := by
    simp only [finiteGraphContract, v, finiteAcousticOutgoingConormal,
      acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hC : C.IsSymm := acoustic_outer_physical_tensor_isSymm _ _ _ _
    rw [hC.apply j i]
    dsimp only [S]
    ring
  rw [he]
  field_simp

private theorem modelRhs_eq_flatGraphResidual {ε ℓ κ : ℝ} (hε : ε ≠ 0)
    (q : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) :
    (acousticOuterJet q K).modelRhs ℓ κ 0 =
      flatGraphResidual ε κ q.1 (K 0) ℓ (ε * K 1) (ε ^ 2 * (K 7 + K 9)) := by
  simp only [ScaledAcousticJet.modelRhs, acousticOuterJet, ScaledAcousticJet.lapG,
    flatGraphResidual, zero_mul, add_zero]
  field_simp
  ring

/-- Section 4.4: a bound from the flat profile residual transfers directly to its comparison jet in
the finite outgoing system, including damping. -/
theorem finiteAcoustic_outgoing_source_le_of_flat {ε α ℓ δ γ B U : ℝ} (hε : ε ≠ 0)
    (p : FiniteAcousticPoint) (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hℓ : |ℓ| ≤ B) (hκ : |p.height| ≤ B) (hδ : |δ| ≤ B)
    (hj : (acousticOuterJet p.prevFirst p.prevSecond).Bounded B)
    (hR : 0 < p.prevFirst.1) (hRi : p.prevFirst.1⁻¹ ≤ B)
    (hflat : |flatGraphResidual ε p.height p.prevFirst.1 (p.prevSecond 0) ℓ
      (ε * p.prevSecond 1) (ε ^ 2 * (p.prevSecond 7 + p.prevSecond 9))| ≤ U * ε ^ 2) :
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).2.2.2 1| ≤
      |p.speed| * (U * ε ^ 2 + |δ| * |p.prevFirst.1| + α * (2 * B) ^ 128) := by
  apply finiteAcoustic_outgoing_source_le p hB hα hsmall hℓ hκ hδ hj hR hRi
  rwa [modelRhs_eq_flatGraphResidual hε]

/-- Section 4.4, (4.20): the finite normal velocity coefficient differs from the tilted outgoing
model coefficient by the finite-power error. The model coefficient uses the very same conormal as
the finite coefficient. -/
theorem finiteAcoustic_outgoing_zero_tilted_mass_defect {ε α ℓ δ γ B : ℝ}
    (hε : ε ≠ 0) (p : FiniteAcousticPoint)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hℓ : |ℓ| ≤ B) (hκ : |p.height| ≤ B) (hR : 0 < p.prevFirst.1)
    (hRi : p.prevFirst.1⁻¹ ≤ B) (hj₀ : (acousticOuterJet p.prevFirst 0).Bounded B) :
    let v := finiteAcousticOutgoingConormal ε p
    let K : AcousticOuterSecondJet := ![2 * v 0 ^ 2, 2 * v 1 * v 0, v 1 ^ 2,
      v 0 * v 2, v 0 * v 3, v 1 * v 2, v 1 * v 3, v 2 ^ 2, v 2 * v 3, v 3 ^ 2]
    (acousticOuterJet p.prevFirst K).Bounded B →
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1 -
      ((1 / p.prevFirst.1 - p.height) * v 0 ^ 2 - v 1 * v 0 - (v 2 ^ 2 + v 3 ^ 2) / 4)| ≤
      α * (2 * B) ^ 128 := by
  intro v K hj
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ v i * v j
  have hs : J.IsSymm := by ext i j; exact mul_comm _ _
  have hK : K = ![2 * J 0 0, 2 * J 1 0, J 1 1, J 0 2, J 0 3,
      J 1 2, J 1 3, J 2 2, J 2 3, J 3 3] := by
    simp only [K, J, Matrix.of_apply, pow_two, mul_assoc]
  rw [outgoing_velocity_mass_conormal hε p]
  change |-(finiteGraphContract (acousticOuterPhysicalTensor α ℓ p.height p.prevFirst) J) / 2 - _| ≤ _
  rw [← acoustic_outer_principal_eq_contract α ℓ p.height p.prevFirst J hs, ← hK]
  have hδ : |(0 : ℝ)| ≤ B := by simpa using (zero_le_one.trans hB)
  let j₀ := acousticOuterJet p.prevFirst 0
  let j := acousticOuterJet p.prevFirst K
  have h₀ := (j₀.scaledRhs_model_estimate hB hα hsmall hℓ hκ hδ hj₀ hR hRi).2.2.2
  have h₁ := (j.scaledRhs_model_estimate hB hα hsmall hℓ hκ hδ hj hR hRi).2.2.2
  have he : -(j.modelRhs ℓ p.height 0 - j₀.modelRhs ℓ p.height 0) / 2 =
      (1 / p.prevFirst.1 - p.height) * v 0 ^ 2 - v 1 * v 0 - (v 2 ^ 2 + v 3 ^ 2) / 4 := by
    simp [j, j₀, ScaledAcousticJet.modelRhs, acousticOuterJet, ScaledAcousticJet.lapG, K]
    ring
  rw [← he]
  change |-(j.scaledRhs α ℓ p.height 0 - j₀.scaledRhs α ℓ p.height 0) / 2 - _| ≤ _
  rw [show -(j.scaledRhs α ℓ p.height 0 - j₀.scaledRhs α ℓ p.height 0) / 2 -
      (-(j.modelRhs ℓ p.height 0 - j₀.modelRhs ℓ p.height 0) / 2) =
      ((j₀.scaledRhs α ℓ p.height 0 - j₀.modelRhs ℓ p.height 0) -
        (j.scaledRhs α ℓ p.height 0 - j.modelRhs ℓ p.height 0)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (((abs_sub _ _).trans (add_le_add h₀ h₁)).trans_eq (by rw [mul_two]))

private theorem outgoing_conormal_radial {ε : ℝ} (p : FiniteAcousticPoint) (hd : p.speed ≠ 0) :
    finiteAcousticOutgoingConormal ε p 0 = -1 := by
  change p.speed * (-p.speed)⁻¹ = _
  field_simp

private theorem outgoing_conormal_clock {ε : ℝ} (p : FiniteAcousticPoint) (hd : p.speed ≠ 0) :
    finiteAcousticOutgoingConormal ε p 1 = p.shear 0 / ε := by
  change p.speed * (-((ε⁻¹ • finiteGraphE0) ⬝ᵥ p.shear) / -p.speed) = _
  simp only [dotProduct, Fin.sum_univ_succ (n := 3), finiteGraphE0, Pi.smul_apply, smul_eq_mul,
    ite_true, Fin.succ_ne_zero, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one]
  rw [div_eq_mul_inv (p.shear 0) ε]
  field_simp

/-- Section 4.4, (4.20): compare to the coefficient (4.1) of the paper, with clock and angular
shears read from the finite frame. -/
theorem finiteAcoustic_outgoing_zero_mass_sub_time_le {ε α ℓ δ γ B C t : ℝ}
    (hε : ε ≠ 0) (p : FiniteAcousticPoint) (hd : p.speed ≠ 0)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hℓ : |ℓ| ≤ B) (hκ : |p.height| ≤ B) (hR : 0 < p.prevFirst.1)
    (hRi : p.prevFirst.1⁻¹ ≤ B) (hj₀ : (acousticOuterJet p.prevFirst 0).Bounded B) :
    let v := finiteAcousticOutgoingConormal ε p
    let K : AcousticOuterSecondJet := ![2 * v 0 ^ 2, 2 * v 1 * v 0, v 1 ^ 2,
      v 0 * v 2, v 0 * v 3, v 1 * v 2, v 1 * v 3, v 2 ^ 2, v 2 * v 3, v 3 ^ 2]
    (acousticOuterJet p.prevFirst K).Bounded B →
    |outgoingTimeCoeff ε p.height p.prevFirst.1 (p.shear 0) (ε * v 2, ε * v 3) - t| ≤ C * ε ^ 2 →
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1 - t| ≤
      α * (2 * B) ^ 128 + C * ε ^ 2 := by
  intro v K hj hmodel
  have he : (1 / p.prevFirst.1 - p.height) * v 0 ^ 2 - v 1 * v 0 - (v 2 ^ 2 + v 3 ^ 2) / 4 =
      outgoingTimeCoeff ε p.height p.prevFirst.1 (p.shear 0) (ε * v 2, ε * v 3) := by
    have h₀ : v 0 = -1 := outgoing_conormal_radial p hd
    have h₁ : v 1 = p.shear 0 / ε := outgoing_conormal_clock p hd
    rw [h₀, h₁]
    simp only [outgoingTimeCoeff, graphTilt, planarNormSq, mul_pow]
    field_simp
    ring
  have h := finiteAcoustic_outgoing_zero_tilted_mass_defect (δ := δ) (γ := γ)
    hε p hB hα hsmall hℓ hκ hR hRi hj₀ hj
  change |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)).1 1 1 -
    ((1 / p.prevFirst.1 - p.height) * v 0 ^ 2 - v 1 * v 0 - (v 2 ^ 2 + v 3 ^ 2) / 4)| ≤ _ at h
  rw [he] at h
  exact (abs_sub_le ..).trans (add_le_add h hmodel)

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

private theorem outgoing_weighted_density_le {χ ρ e : X → ℝ}
    (hχ : Continuous χ) (hρ : Continuous ρ) (he : Continuous e)
    {C V : ℝ} (hC : 0 ≤ C) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (hχ₁ : ∀ x, χ x ≤ 1) (hρn : ∀ x, 0 ≤ ρ x) (hen : ∀ x, 0 ≤ e x)
    (hle : ∀ x, e x ≤ C) :
    (∫ x, χ x * (ρ x * e x) ∂μ) ≤ V * C := by
  calc
    _ ≤ ∫ x, ρ x * C ∂μ := by
      apply integral_mono (disk_integrable (hχ.mul (hρ.mul he)))
        (disk_integrable (hρ.mul continuous_const))
      intro x
      exact (mul_le_of_le_one_left (mul_nonneg (hρn x) (hen x)) (hχ₁ x)).trans
        (mul_le_mul_of_nonneg_left (hle x) (hρn x))
    _ = (∫ x, ρ x ∂μ) * C := integral_mul_const _ _
    _ ≤ V * C := mul_le_mul_of_nonneg_right hρV hC

/-- Section 4.4, (4.24): convert pointwise selected Cauchy jet estimates into the weighted squared
energy. Use the scalar bounds for each component, including each spatial or time derivative to be
counted. -/
theorem outgoing_weighted_cauchy_jet_energy_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    {a V A B : ℝ} (ha : 0 ≤ a) {χ ρ : X → ℝ}
    (hχ : Continuous χ) (hχ₁ : ∀ x, χ x ≤ 1)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    {w : ι → X → ℝ} {p : ν → X → ℝ}
    (hw : ∀ i, Continuous (w i)) (hp : ∀ i, Continuous (p i))
    (hwA : ∀ i x, |w i x| ≤ A) (hpB : ∀ i x, |p i x| ≤ B) :
    (∫ x, χ x * (ρ x * (a * (∑ i, w i x ^ 2) + ∑ i, p i x ^ 2)) ∂μ) ≤
      V * (a * ((Fintype.card ι : ℝ) * A ^ 2) + (Fintype.card ν : ℝ) * B ^ 2) := by
  refine outgoing_weighted_density_le (e := fun x ↦ a * (∑ i, w i x ^ 2) + ∑ i, p i x ^ 2)
    (C := a * ((Fintype.card ι : ℝ) * A ^ 2) + (Fintype.card ν : ℝ) * B ^ 2)
    hχ hρ
    ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (hw i).pow 2)).add
      (continuous_finsetSum _ fun i _ ↦ (hp i).pow 2))
    (by positivity) hρV hχ₁ hρn (fun x ↦ by positivity) ?_
  intro x
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ha
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦
        (sq_abs (w i x)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hwA i x) 2))
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ν)) (fun i _ ↦
        (sq_abs (p i x)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hpB i x) 2))

/-- Section 4.3, (4.16) and (4.24): the layer matching formula supplies the velocity part of the
weighted initial energy; the second sum (4.18) in the potential supplies the pointwise bound for the
gradient part. -/
theorem outgoing_weighted_initial_energy_le {ν : Type*} [Fintype ν]
    {ε R₀ Γmax C T B V : ℝ} (hR₀ : 1 ≤ R₀) (hsmall : T * ε ≤ 1)
    {χ ρ w Γ c₂ : X → ℝ} {p : ν → X → ℝ}
    (hχ : Continuous χ) (hχ₁ : ∀ x, χ x ≤ 1)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (hw : Continuous w) (hp : ∀ i, Continuous (p i))
    (hΓ : ∀ x, 0 < Γ x) (hmax : ∀ x, Γ x ≤ Γmax) (hc₂ : ∀ x, |c₂ x| ≤ C)
    (hmatch : ∀ x, |w x - ε ^ 2 * (R₀ - layerRoot (Γ x) R₀ + c₂ x)| ≤ T * ε ^ 3)
    (hpB : ∀ i x, |p i x| ≤ B * ε ^ 4) :
    (∫ x, χ x * (ρ x * (ε ^ 2 * R₀ * w x ^ 2 + ∑ i, p i x ^ 2)) ∂μ) ≤
      V * (ε ^ 2 * R₀ * ((Γmax + C + 1) * ε ^ 2 * (1 + Real.log R₀)) ^ 2 +
        (Fintype.card ν : ℝ) * (B * ε ^ 4) ^ 2) := by
  simpa only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, one_mul] using
    outgoing_weighted_cauchy_jet_energy_le (ι := Fin 1) (a := ε ^ 2 * R₀) (w := fun _ ↦ w)
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans hR₀)) hχ hχ₁ hρ hρn hρV (fun _ ↦ hw) hp
      (fun _ x ↦ abs_outgoing_initial_velocity_le (hΓ x) (hmax x) hR₀ (hc₂ x) hsmall (hmatch x)) hpB

/-- A constant source saturates the unweighted-in-log normalized budget;
the logarithmic allowance cannot simply be omitted from the estimate. -/
theorem outgoing_low_constant_source_budget {ε a b : ℝ} (hε : ε ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) :
    (∫ t in a..b, ε ^ 2 / t) / ε ^ 2 = Real.log (b / a) := by
  rw [show (fun t : ℝ ↦ ε ^ 2 / t) = fun t ↦ ε ^ 2 * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]
  field_simp

/-- The factor left after charging the forcing against the logarithmic
bootstrap allowance is arbitrarily small for all sufficiently large `R₀`. -/
theorem outgoing_small_bootstrap_source_threshold (U η : ℝ) (hη : 0 < η) :
    ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, U / R₀ ^ (1 / 8 : ℝ) < η := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ U * x ^ (-(1 / 8 : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).const_mul U
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  refine ⟨max 1 A, le_max_left _ _, fun R₀ hr ↦ ?_⟩
  have hpos : 0 ≤ R₀ := zero_le_one.trans ((le_max_left _ _).trans hr)
  rw [div_eq_mul_inv, ← Real.rpow_neg hpos]
  exact hA R₀ ((le_max_right _ _).trans hr)

/-- Section 4.4, (4.32): the finite zero-state residual has a uniformly small contribution relative
to the logarithmic bootstrap size. The only residual input here is the scalar comparison bound,
before localization. -/
theorem finiteAcoustic_outgoing_low_weighted_budget {ε α ℓ δ γ R₀ b U V : ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hab : ε ^ 2 * R₀ ≤ b) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {H : ℝ → ℝ} {height ρ : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (n : ℕ) (p : ℝ → X → FiniteAcousticPoint)
    (D : ℕ) (hD : 1 ≤ D) :
    let a := ε ^ 2 * R₀
    let f (t : ℝ) (x : X) :=
      (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ ((p t x).1, 0)).2.2.2 1
    ContinuousOn (uncurry f) (Icc a b ×ˢ (univ : Set X)) →
    (∀ t ∈ Icc a b, ∀ x, |f t x| ≤ U * ε ^ 2) →
    (∫ t in a..b, Real.sqrt (∫ x, finiteAcousticDiskCutoff n H height t x *
      (ρ x * f t x ^ 2) ∂μ) / t) /
      (ε ^ 2 * R₀ ^ (1 / 8 : ℝ) * (1 + Real.log (b / a)) ^ D) ≤
      Real.sqrt V * U / R₀ ^ (1 / 8 : ℝ) := by
  intro a f hf hbound
  refine outgoing_low_source_div_bootstrap_le hε hR hab (mul_nonneg (Real.sqrt_nonneg _) hU)
    (Real.continuous_sqrt.comp_continuousOn (disk_cutoff_continuousOn (e := fun t x ↦ ρ x * f t x ^ 2) hH hh
      (show ContinuousOn (uncurry fun t x ↦ ρ x * f t x ^ 2) (Icc a b ×ˢ (univ : Set X)) from
        (hρ.comp continuous_snd).continuousOn.mul (hf.pow 2)) n)) ?_ D hD
  intro t ht
  have hcut : Continuous (finiteAcousticDiskCutoff n H height t) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul (hh.sub continuous_const))
  have hft := continuousOn_univ.mp (hf.uncurry_left t ht)
  have hb := outgoing_weighted_density_le hcut hρ (hft.pow 2) (sq_nonneg (U * ε ^ 2))
    hρV (fun x ↦ Real.smoothTransition.le_one _) hρn (fun x ↦ sq_nonneg _)
    (fun x ↦ (sq_abs (f t x)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hbound t ht x) 2))
  refine (Real.sqrt_le_sqrt hb).trans_eq ?_
  rw [Real.sqrt_mul hV, Real.sqrt_sq (mul_nonneg hU (sq_nonneg _)), mul_assoc]

/-- Section 4.4, positive time-letter order: after the extra `ε` from time commutation, the squared
spacetime source is uniformly small relative to the squared high-energy bootstrap allowance on a
bounded slab. -/
theorem outgoing_high_weighted_source_div_bootstrap_le {ε R₀ b S U V : ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hab : ε ^ 2 * R₀ ≤ b) (hb : b ≤ S) (hV : 0 ≤ V)
    {H : ℝ → ℝ} {height ρ : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (n : ℕ) {f : ℝ → X → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc (ε ^ 2 * R₀) b ×ˢ (univ : Set X)))
    (hbound : ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x, |f t x| ≤ U * ε ^ 3) :
    (∫ t in (ε ^ 2 * R₀)..b, ∫ x, finiteAcousticDiskCutoff n H height t x *
      (ρ x * f t x ^ 2) ∂μ) / (ε ^ 6 * (R₀ ^ (1 / 8 : ℝ)) ^ 2) ≤
        V * U ^ 2 * S / (R₀ ^ (1 / 8 : ℝ)) ^ 2 := by
  let a := ε ^ 2 * R₀
  let Q := (R₀ ^ (1 / 8 : ℝ)) ^ 2
  have hRpos := zero_lt_one.trans_le hR
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hQ : 0 < Q := sq_pos_of_pos (Real.rpow_pos_of_pos hRpos _)
  have hc : ContinuousOn (uncurry fun t x ↦ ρ x * f t x ^ 2) (Icc a b ×ˢ (univ : Set X)) :=
    (hρ.comp continuous_snd).continuousOn.mul (hf.pow 2)
  have step := intervalIntegral.integral_mono_on hab
    ((disk_cutoff_continuousOn hH hh hc n).intervalIntegrable_of_Icc hab :
      IntervalIntegrable _ volume a b)
    (continuous_const.intervalIntegrable a b) (g := fun _ ↦ V * (U * ε ^ 3) ^ 2) (fun t ht ↦ by
      have hcut : Continuous (finiteAcousticDiskCutoff n H height t) :=
        Real.smoothTransition.continuous.comp (continuous_const.mul (hh.sub continuous_const))
      have hft := continuousOn_univ.mp (hf.uncurry_left t ht)
      exact outgoing_weighted_density_le hcut hρ (hft.pow 2) (sq_nonneg (U * ε ^ 3))
        hρV (fun x ↦ Real.smoothTransition.le_one _) hρn (fun x ↦ sq_nonneg _)
        (fun x ↦ (sq_abs (f t x)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hbound t ht x) 2)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at step
  change _ / (ε ^ 6 * Q) ≤ V * U ^ 2 * S / Q
  apply (div_le_iff₀ (mul_pos (pow_pos hε _) hQ)).mpr
  refine step.trans ((mul_le_mul_of_nonneg_right (show b - a ≤ S by linarith only [ha, hb])
    (mul_nonneg hV (sq_nonneg _))).trans_eq ?_)
  field_simp

/-- Section 4.4, (4.30), zero spatial word: transfer the fast Fourier cancellation to the finite
velocity bulk. The inputs compare the finite transport acting on the correction and the
*uncorrected* finite divergence and reaction separately. `dS j` is the directional derivative of the
velocity flux entry, and `dK j` that of the unscaled correction. -/
theorem finiteAcoustic_outgoing_corrected_velocity_bulk_le
    {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : 0 < ε)
    {M : ProfilePoint → WaveLattice → ℂ} (hM : RapidProfile a S M)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ × ℝ)
    (α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (Ω : ℝ × ℝ)
    (dS dK : ShiftedAcousticTangentialLetter → ℝ) (C₀ C₁ C₂ C₃ C₄ : ℝ) :
    let coeff := finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)
    let T j := finiteAcousticGeneratorFlux Ω coeff.2.1 j 1 1
    let K := outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z θ 0 0
    let mean := (angularMeanComplex fun β ↦ latticeReconstruct 1 (M z) β 0).re
    let V := (∑ j, dS j) + 2 * coeff.2.2.1 1 1
    let L := ∑ j, T j * (ε * dK j)
    |mean| ≤ ε * C₀ →
    |L - deriv (fun t : ℝ ↦ ε * outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z
      (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) 0 0) 0| ≤ ε * C₁ →
    |V + (latticeReconstruct 1 (M z) θ 0).re| ≤ ε * C₂ →
    |K| ≤ C₃ → |V| ≤ C₄ →
    |L + (1 + ε * K) * V| ≤ ε * (C₀ + C₁ + C₂ + C₃ * C₄) := by
  intro coeff T K mean V L hm ht hv hK hV
  rw [(hasDerivAt_smul_outgoingEnergyCorrection_fastTransport (ι := Fin 1) hP hε.ne'
    (fun _ _ ↦ hM) hz θ 0 0).deriv] at ht
  let F := (latticeReconstruct 1 (M z) θ 0).re
  change |L - (F - mean)| ≤ ε * C₁ at ht
  change |V + F| ≤ ε * C₂ at hv
  rw [show L + (1 + ε * K) * V = ((L - (F - mean)) + (V + F)) + (-mean + ε * (K * V)) by ring]
  have hp : |ε * (K * V)| ≤ ε * (C₃ * C₄) := by
    rw [abs_mul, abs_of_pos hε, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hK hV (abs_nonneg _) ((abs_nonneg _).trans hK)) hε.le
  refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ht hv))
    ((abs_add_le ..).trans (add_le_add ((abs_neg mean).le.trans hm) hp)))).trans_eq ?_
  ring

end NLW
