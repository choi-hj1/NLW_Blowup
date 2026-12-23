module

public import NLW.Scalar.AdjointCarrierBounds
public import NLW.Scalar.AdjointEnergy

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum

/-! # Angular frequency coordinates for the adjoint carrier estimates -/

public section

open MeasureTheory
open scoped BigOperators ENNReal ContDiff

namespace NLW

noncomputable section

variable {n : ℕ}

local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "FT" => ℝ × Y

/-- The spatial change from Mathlib's Fourier coordinate to angular frequency. -/
@[expose] def adjointAngularFrequency : Y ≃ᵐ Y :=
  (Homeomorph.smulOfNeZero (α := Y) (2 * Real.pi)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)).toMeasurableEquiv

/-- The frequency change multiplies the Fourier covariable by two pi. -/
@[simp] theorem adjointAngularFrequency_apply (x : Y) :
    adjointAngularFrequency x = (2 * Real.pi) • x := rfl

/-- Angular frequency changes the spatial coordinate and keeps time fixed. -/
@[expose] def adjointAngularCoordinates : FT ≃ᵐ FT :=
  (MeasurableEquiv.refl ℝ).prodCongr adjointAngularFrequency

/-- The product coordinate map applies the frequency dilation to the second entry. -/
@[simp] theorem adjointAngularCoordinates_apply (z : FT) :
    adjointAngularCoordinates z = (z.1, adjointAngularFrequency z.2) := rfl

/-- The measure for angular Fourier data, with the dilation included in the measure. -/
@[expose] def adjointAngularMeasure (n : ℕ) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Measure.map adjointAngularCoordinates volume

/-- Angular frequency data are the original Fourier data composed with the inverse dilation. -/
@[expose] def adjointAngularProfile (F : FT → ℂ) : FT → ℂ :=
  F ∘ adjointAngularCoordinates.symm

/-- The physical bracket is exactly the Japanese bracket in angular coordinates. -/
@[simp] theorem japaneseBracket_adjointAngularFrequency (x : Y) :
    japaneseBracket (adjointAngularFrequency x) = scalarBracketFrequency x := by
  rw [adjointAngularFrequency_apply, japaneseBracket, scalarBracketFrequency, norm_smul,
    Real.norm_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le), mul_pow]

private theorem angularProfile_comp (F : FT → ℂ) (m : ℝ → Y → ℝ) :
    (fun z ↦ m z.1 z.2 • adjointAngularProfile F z) ∘ adjointAngularCoordinates =
      fun z : FT ↦ m z.1 (adjointAngularFrequency z.2) • F z := by
  funext z
  change m (adjointAngularCoordinates z).1 (adjointAngularCoordinates z).2 •
    F (adjointAngularCoordinates.symm (adjointAngularCoordinates z)) = _
  rw [MeasurableEquiv.symm_apply_apply, adjointAngularCoordinates_apply]

/-- A multiplier in angular coordinates has identical extended norm after pullback. -/
theorem eLpNorm_adjointAngularProfile (F : FT → ℂ) (m : ℝ → Y → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ m z.1 z.2 • adjointAngularProfile F z) p (adjointAngularMeasure n) =
      eLpNorm (fun z : FT ↦ m z.1 (adjointAngularFrequency z.2) • F z) p volume := by
  rw [adjointAngularMeasure, adjointAngularCoordinates.measurableEmbedding.eLpNorm_map_measure,
    angularProfile_comp]

/-- The change of coordinates preserves Lebesgue space membership for a multiplier. -/
theorem memLp_adjointAngularProfile_iff (F : FT → ℂ) (m : ℝ → Y → ℝ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ m z.1 z.2 • adjointAngularProfile F z) p (adjointAngularMeasure n) ↔
      MemLp (fun z : FT ↦ m z.1 (adjointAngularFrequency z.2) • F z) p volume := by
  rw [adjointAngularMeasure, adjointAngularCoordinates.measurableEmbedding.memLp_map_measure_iff,
    angularProfile_comp]

/-- The real-valued Lebesgue norms use the same measure convention as the extended norms. -/
theorem lpNorm_adjointAngularProfile (F : FT → ℂ) (m : ℝ → Y → ℝ) (p : ℝ≥0∞) :
    lpNorm (fun z ↦ m z.1 z.2 • adjointAngularProfile F z) p (adjointAngularMeasure n) =
      lpNorm (fun z : FT ↦ m z.1 (adjointAngularFrequency z.2) • F z) p volume := by
  simp only [← toReal_eLpNorm, eLpNorm_adjointAngularProfile]

/-- For an almost everywhere strongly measurable complex field, the square-integral
norm equals the real-valued Lebesgue norm at exponent two. -/
theorem scalarL2Norm_eq_lpNorm {X : Type*} [MeasureSpace X] {f : X → ℂ}
    (hf : AEStronglyMeasurable f volume) : scalarL2Norm f = lpNorm f 2 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, scalarL2Norm,
    show ENNReal.toReal 2 = 2 by norm_num, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

/-- The coordinate change carries the closed low set to the closed physical low set. -/
theorem preimage_adjointAngularCoordinates_low (H : ℝ → ℝ) (L : ℝ) :
    adjointAngularCoordinates ⁻¹' {z : FT | H z.1 * japaneseBracket z.2 ≤ L} =
      {z : FT | H z.1 * scalarBracketFrequency z.2 ≤ L} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, adjointAngularCoordinates_apply,
    japaneseBracket_adjointAngularFrequency]

/-- Sharp inverse-scale localization in angular coordinates gives the physical norm with
the same threshold, including frequencies on its boundary. -/
theorem lpNorm_adjointAngularProfile_low (H : ℝ → ℝ) (F : FT → ℂ) :
    lpNorm (fun z ↦ (if H z.1 * japaneseBracket z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      adjointAngularProfile F z) 2 (adjointAngularMeasure n) =
    lpNorm (fun z : FT ↦ (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      F z) 2 volume := by
  simpa only [japaneseBracket_adjointAngularFrequency] using
    lpNorm_adjointAngularProfile F (fun a x ↦ if H a * japaneseBracket x ≤ 2 then (H a)⁻¹ else 0) 2

/-- The physical saturation, smooth cutoff and sharp truncation use the same scaled bracket.
The bounded carrier weight lies below the sharp truncation and controls it within square root two. -/
theorem adjoint_carrier_weights_angular {H : ℝ} (hH : 0 ≤ H) (χ : ℝ → ℝ) (x : Y) :
    carrierQ H (adjointAngularFrequency x) =
      scalarBracketFrequency x / Real.sqrt (1 + (H * scalarBracketFrequency x) ^ 2) ∧
    carrierP χ H (adjointAngularFrequency x) = χ (H * scalarBracketFrequency x) ∧
    min 1 (H * scalarBracketFrequency x) ≤
      Real.sqrt 2 * carrierR H (adjointAngularFrequency x) ∧
    carrierR H (adjointAngularFrequency x) ≤ min 1 (H * scalarBracketFrequency x) := by
  refine ⟨by rw [carrierQ, japaneseBracket_adjointAngularFrequency],
    by rw [carrierP, japaneseBracket_adjointAngularFrequency], ?_⟩
  simpa only [japaneseBracket_adjointAngularFrequency] using
    carrierR_compare hH (adjointAngularFrequency x)

private theorem aestronglyMeasurable_angularProfile {F : FT → ℂ}
    (hf : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (adjointAngularProfile F) (adjointAngularMeasure n) := by
  rw [adjointAngularMeasure, adjointAngularCoordinates.measurableEmbedding.aestronglyMeasurable_map_iff]
  have he : adjointAngularProfile F ∘ adjointAngularCoordinates = F := by
    funext z
    exact congrArg F (adjointAngularCoordinates.symm_apply_apply z)
  rwa [he]

/-- The two input-size inequalities for the carrier pairings have the physical spatial
bracket on the right and the exact pulled-back carrier multipliers on the left. -/
theorem adjoint_carrier_pairing_sizes_physical {H : ℝ → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ}
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a) (hH₁ : ∀ a, H a ≤ 1)
    (hv : AEStronglyMeasurable v volume)
    (hv₁ : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 • v z) 2 volume) :
    let A := lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 • v z) 2 volume
    lpNorm v 2 volume + lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ H z.1 • (scalarBracketFrequency z.2 • v z)) 2 volume ≤
      2 * A ∧
    lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) • v z) 2 volume +
      lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 •
        (carrierR (H z.1) (adjointAngularFrequency z.2) • v z)) 2 volume ≤ 2 * A := by
  have hvA₁ : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ japaneseBracket z.2 • adjointAngularProfile v z)
      2 (adjointAngularMeasure 3) :=
    (memLp_adjointAngularProfile_iff v (fun _ x ↦ japaneseBracket x) 2).2
      (by simpa only [japaneseBracket_adjointAngularFrequency] using hv₁)
  have hb := adjoint_carrier_pairing_sizes hH (.of_forall fun z ↦ hH₀ z.1)
    (.of_forall fun z ↦ hH₁ z.1) (aestronglyMeasurable_angularProfile hv) hvA₁
  dsimp only at hb ⊢
  have h₁ := lpNorm_adjointAngularProfile v (fun _ _ ↦ 1) 2
  simp only [one_smul] at h₁
  rw [h₁] at hb
  simp only [smul_smul] at hb ⊢
  rw [lpNorm_adjointAngularProfile v (fun a x ↦ H a * japaneseBracket x),
    lpNorm_adjointAngularProfile v (fun a x ↦ carrierQ (H a) x),
    lpNorm_adjointAngularProfile v (fun a x ↦ japaneseBracket x * carrierR (H a) x),
    lpNorm_adjointAngularProfile v (fun _ x ↦ japaneseBracket x)] at hb
  simpa only [japaneseBracket_adjointAngularFrequency] using hb

/-- The pairing-size inequalities apply when the scale is at most one only where
the input can be nonzero. This covers exponential scales on forward-time tests. -/
theorem adjoint_carrier_pairing_sizes_physical_of_support {H : ℝ → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ}
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    (hH₁ : ∀ z, v z ≠ 0 → H z.1 ≤ 1)
    (hv : AEStronglyMeasurable v volume)
    (hv₁ : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 • v z) 2 volume) :
    let A := lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 • v z) 2 volume
    lpNorm v 2 volume + lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      H z.1 • (scalarBracketFrequency z.2 • v z)) 2 volume ≤ 2 * A ∧
    lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      carrierQ (H z.1) (adjointAngularFrequency z.2) • v z) 2 volume +
      lpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ scalarBracketFrequency z.2 •
        (carrierR (H z.1) (adjointAngularFrequency z.2) • v z)) 2 volume ≤ 2 * A := by
  let H' := fun a ↦ min (H a) 1
  have he (m : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ m (H' z.1) z.2 • v z) =
        fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ m (H z.1) z.2 • v z := by
    funext z
    by_cases hz : v z = 0
    · simp only [hz, smul_zero]
    · rw [show H' z.1 = H z.1 from min_eq_left (hH₁ z hz)]
  have hb := adjoint_carrier_pairing_sizes_physical (H := H') (hH.min measurable_const)
    (fun a ↦ le_min (hH₀ a) zero_le_one) (fun _ ↦ min_le_right _ _) hv hv₁
  simp only [smul_smul] at hb ⊢
  rw [he (fun a x ↦ a * scalarBracketFrequency x),
    he (fun a x ↦ carrierQ a (adjointAngularFrequency x)),
    he (fun a x ↦ scalarBracketFrequency x * carrierR a (adjointAngularFrequency x))] at hb
  exact hb

/-- Subtracting the spatial drift from the saturated full drift gives the sharply
truncated time derivative in the physical Fourier convention. -/
theorem memLp_adjoint_truncated_time_deriv_physical {H : ℝ → ℝ} {Dt B : FT → ℂ}
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a) (hDt : AEStronglyMeasurable Dt volume)
    (hB : MemLp B 2 volume)
    (hD : MemLp (fun z : FT ↦ carrierR (H z.1) (adjointAngularFrequency z.2) • (Dt z + B z))
      2 volume) :
    MemLp (fun z : FT ↦ min 1 (H z.1 * scalarBracketFrequency z.2) • Dt z) 2 volume ∧
    lpNorm (fun z : FT ↦ min 1 (H z.1 * scalarBracketFrequency z.2) • Dt z) 2 volume ≤
      Real.sqrt 2 * lpNorm (fun z : FT ↦
        carrierR (H z.1) (adjointAngularFrequency z.2) • (Dt z + B z)) 2 volume +
      Real.sqrt 2 * lpNorm B 2 volume := by
  have hBA : MemLp (adjointAngularProfile B) 2 (adjointAngularMeasure n) := by
    simpa only [one_smul] using
      (memLp_adjointAngularProfile_iff B (fun _ _ ↦ 1) 2).2 (by simpa only [one_smul] using hB)
  have hDA := (memLp_adjointAngularProfile_iff (fun z ↦ Dt z + B z) (fun a x ↦ carrierR (H a) x) 2).2 hD
  obtain ⟨hm, hn⟩ := memLp_truncated_adjoint_time_deriv hH
    (.of_forall fun z ↦ hH₀ z.1) (aestronglyMeasurable_angularProfile hDt) hBA hDA
  have hBn := lpNorm_adjointAngularProfile B (fun _ _ ↦ 1) 2
  simp only [one_smul] at hBn
  change _ ≤ Real.sqrt 2 * lpNorm (fun z ↦ carrierR (H z.1) z.2 •
    adjointAngularProfile (fun p ↦ Dt p + B p) z) 2 (adjointAngularMeasure n) + _ at hn
  rw [hBn, lpNorm_adjointAngularProfile (fun z ↦ Dt z + B z) (fun a x ↦ carrierR (H a) x),
    lpNorm_adjointAngularProfile Dt (fun a x ↦ min 1 (H a * japaneseBracket x))] at hn
  exact ⟨by simpa only [japaneseBracket_adjointAngularFrequency] using
      (memLp_adjointAngularProfile_iff Dt (fun a x ↦ min 1 (H a * japaneseBracket x)) 2).1 hm,
    by simpa only [japaneseBracket_adjointAngularFrequency] using hn⟩

/-- Dilation sends the start of a Weyl shift and its midpoint to the corresponding
angular start and midpoint. -/
theorem adjoint_angular_weyl_arguments (x z : Y) :
    adjointAngularFrequency (x - z) = adjointAngularFrequency x - adjointAngularFrequency z ∧
    adjointAngularFrequency (x - (1 / 2 : ℝ) • z) =
      adjointAngularFrequency x - (1 / 2 : ℝ) • adjointAngularFrequency z := by
  simp only [adjointAngularFrequency_apply, smul_sub, smul_comm (2 * Real.pi) (1 / 2 : ℝ), and_self]

/-- The angular Weyl operator pushes forward the shift measure and changes both arguments
of the amplitude. This also transports the contribution of the atom at zero. -/
theorem weylFourierOp_adjointAngularFrequency (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ)
    (v : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    weylFourierOp (Measure.map adjointAngularFrequency σ)
      (fun z y ↦ q (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm y))
      (v ∘ adjointAngularFrequency.symm) (adjointAngularFrequency x) =
    weylFourierOp σ q v x := by
  simp only [weylFourierOp, integral_map_equiv adjointAngularFrequency, Function.comp_apply]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change q (adjointAngularFrequency.symm (adjointAngularFrequency z))
    (adjointAngularFrequency.symm (adjointAngularFrequency x - (1 / 2 : ℝ) • adjointAngularFrequency z)) *
    v (adjointAngularFrequency.symm (adjointAngularFrequency x - adjointAngularFrequency z)) = _
  rw [← (adjoint_angular_weyl_arguments x z).1, ← (adjoint_angular_weyl_arguments x z).2]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Angular shift moments are the original moments with the physical bracket in the integrand. -/
theorem integral_adjointAngularFrequency_moment (σ : Measure Y) (A : Y → ℝ) (k : ℕ) :
    (∫ z, A (adjointAngularFrequency.symm z) * (2 * japaneseBracket z) ^ k
      ∂(Measure.map adjointAngularFrequency σ)) =
    ∫ z, A z * (2 * scalarBracketFrequency z) ^ k ∂σ := by
  simp only [integral_map_equiv adjointAngularFrequency, MeasurableEquiv.symm_apply_apply,
    japaneseBracket_adjointAngularFrequency]

/-- The two-shift Weyl integral changes coordinates by pushing forward both shift
measures and rescaling their common midpoint and summed translation. -/
theorem weylPairIntegral_adjointAngularFrequency (σ τ : Measure (EuclideanSpace ℝ (Fin 3)))
    [SFinite τ] (a : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) → ℂ) (v : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    weylPairIntegral (Measure.map adjointAngularFrequency σ) (Measure.map adjointAngularFrequency τ)
      (fun p y ↦ a (adjointAngularFrequency.symm p.1, adjointAngularFrequency.symm p.2)
        (adjointAngularFrequency.symm y))
      (v ∘ adjointAngularFrequency.symm) (adjointAngularFrequency x) =
    weylPairIntegral σ τ a v x := by
  let e := adjointAngularFrequency (n := 3)
  have hmap : (Measure.map e σ).prod (Measure.map e τ) =
      Measure.map (e.prodCongr e) (σ.prod τ) :=
    Measure.map_prod_map σ τ e.measurable e.measurable
  unfold weylPairIntegral
  rw [hmap, integral_map_equiv (e.prodCongr e)]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  change a (e.symm (e p.1), e.symm (e p.2))
      (e.symm (e x - (1 / 2 : ℝ) • (e p.1 + e p.2))) *
      v (e.symm (e x - (e p.1 + e p.2))) = _
  have hadd : e p.1 + e p.2 = e (p.1 + p.2) := (smul_add (2 * Real.pi) p.1 p.2).symm
  rw [hadd, ← (adjoint_angular_weyl_arguments x (p.1 + p.2)).1,
    ← (adjoint_angular_weyl_arguments x (p.1 + p.2)).2]
  simp only [e, MeasurableEquiv.symm_apply_apply, Prod.eta]

/-- The angular Fourier measure is Lebesgue measure with the inverse dilation Jacobian. -/
theorem adjointAngularMeasure_eq_smul_volume (n : ℕ) :
    adjointAngularMeasure n =
      ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹) • (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) := by
  have hsp : Measure.map adjointAngularFrequency (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rw [show (adjointAngularFrequency : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ (2 * Real.pi) • x from funext adjointAngularFrequency_apply]
    simpa only [finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) n))] using h
  have hmap : Measure.map (adjointAngularCoordinates (n := n)) (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      volume.prod (Measure.map adjointAngularFrequency (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [show (adjointAngularCoordinates : (ℝ × EuclideanSpace ℝ (Fin n)) → _) =
      Prod.map id adjointAngularFrequency from funext adjointAngularCoordinates_apply]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin n)))
        measurable_id adjointAngularFrequency.measurable).symm
  rw [adjointAngularMeasure, Measure.volume_eq_prod, hmap, hsp, Measure.prod_smul_right]

private theorem angularJacobian_pos (n : ℕ) : 0 < ((2 * Real.pi) ^ n)⁻¹ :=
  inv_pos.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) n)

/-- The same fields belong to the angular and Lebesgue spaces at exponent two. -/
theorem memLp_adjointAngularMeasure_iff {F : FT → ℂ} :
    MemLp F 2 (adjointAngularMeasure n) ↔ MemLp F 2 volume := by
  rw [adjointAngularMeasure_eq_smul_volume]
  let c := ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (angularJacobian_pos n)).ne'
  have hc' : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  change MemLp F 2 (c • volume) ↔ MemLp F 2 volume
  constructor
  · intro hf
    have h := hf.smul_measure (ENNReal.inv_ne_top.mpr hc)
    rwa [smul_smul, ENNReal.inv_mul_cancel hc hc', one_smul] at h
  · exact fun hf ↦ hf.smul_measure hc'

/-- A change from the angular Fourier measure to Lebesgue measure multiplies each
square-integral norm by the same positive Jacobian factor. -/
theorem lpNorm_adjointAngularMeasure (F : FT → ℂ) :
    lpNorm F 2 (adjointAngularMeasure n) =
      Real.sqrt (((2 * Real.pi) ^ n)⁻¹) * lpNorm F 2 volume := by
  rw [adjointAngularMeasure_eq_smul_volume, ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (angularJacobian_pos n)).ne',
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (angularJacobian_pos n).le, Real.sqrt_eq_rpow]
  norm_num

/-- A homogeneous two-norm estimate with its Lebesgue constant holds with the
same constant for the angular Fourier measure. -/
theorem lpNorm_adjointAngularMeasure_le_iff (F G : FT → ℂ) (C : ℝ) :
    lpNorm F 2 (adjointAngularMeasure n) ≤ C * lpNorm G 2 (adjointAngularMeasure n) ↔
      lpNorm F 2 volume ≤ C * lpNorm G 2 volume := by
  rw [lpNorm_adjointAngularMeasure, lpNorm_adjointAngularMeasure,
    mul_left_comm C, mul_le_mul_iff_right₀ (Real.sqrt_pos.2 (angularJacobian_pos n))]

/-- Plancherel on angular Fourier data gives the physical spatial Sobolev energy
with the same unit coefficient on each Cartesian derivative. -/
theorem adjoint_angular_bracket_plancherel {w : ScalarCoordinates n → ℂ}
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) w) (hc : HasCompactSupport w) :
    let F := fun z : FT ↦ japaneseBracket z.2 • adjointAngularProfile (scalarSpatialFourier w) z
    MemLp F 2 (adjointAngularMeasure n) ∧
      lpNorm F 2 (adjointAngularMeasure n) ^ 2 =
        scalarL2Norm w ^ 2 + ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 := by
  obtain ⟨hm, hn⟩ := scalarBracketFrequency_plancherel hw hc
  dsimp only
  rw [memLp_adjointAngularProfile_iff (scalarSpatialFourier w) (fun _ x ↦ japaneseBracket x),
    lpNorm_adjointAngularProfile (scalarSpatialFourier w) (fun _ x ↦ japaneseBracket x)]
  simp only [japaneseBracket_adjointAngularFrequency]
  exact ⟨hm, (congrArg (fun r : ℝ ↦ r ^ 2)
    (scalarL2Norm_eq_lpNorm hm.aestronglyMeasurable).symm).trans hn⟩

/-- The angular sharp-low norm equals the square-integral norm with the physical
sharp cutoff used in the large-shift estimate. -/
theorem lpNorm_adjointAngularProfile_low_eq_scalarL2Norm (H : ℝ → ℝ) (F : FT → ℂ)
    (hH : Measurable H) (hF : Measurable F) :
    lpNorm (fun z ↦ (if H z.1 * japaneseBracket z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      adjointAngularProfile F z) 2 (adjointAngularMeasure n) =
    scalarL2Norm (fun z : FT ↦ (if H z.1 * scalarBracketFrequency z.2 ≤ 2
      then (H z.1)⁻¹ else 0) • F z) := by
  rw [lpNorm_adjointAngularProfile_low]
  symm
  apply scalarL2Norm_eq_lpNorm
  have hf : Measurable (fun z : FT ↦ scalarBracketFrequency z.2) := by
    apply Continuous.measurable
    unfold scalarBracketFrequency
    fun_prop
  have hs := measurableSet_le ((hH.comp measurable_fst).mul hf) measurable_const
    (g := fun _ : FT ↦ (2 : ℝ))
  exact (((hH.comp measurable_fst).inv.ite hs measurable_const).smul hF).aestronglyMeasurable

/-- Pulling an angular field back along the dilation preserves Lebesgue space
membership when its angular norm uses the pushed-forward measure. -/
theorem memLp_adjointAngularCoordinates_comp_iff (F : FT → ℂ) (p : ℝ≥0∞) :
    MemLp (F ∘ adjointAngularCoordinates) p volume ↔ MemLp F p (adjointAngularMeasure n) :=
  (adjointAngularCoordinates.measurableEmbedding.memLp_map_measure_iff).symm

/-- The norm of a pullback is the norm in the pushed-forward measure. -/
theorem lpNorm_adjointAngularCoordinates_comp (F : FT → ℂ) (p : ℝ≥0∞) :
    lpNorm (F ∘ adjointAngularCoordinates) p volume = lpNorm F p (adjointAngularMeasure n) := by
  simp only [← toReal_eLpNorm, adjointAngularMeasure,
    adjointAngularCoordinates.measurableEmbedding.eLpNorm_map_measure]

local notation "Y₃" => EuclideanSpace ℝ (Fin 3)
local notation "FT₃" => ℝ × Y₃

/-- The first saturated carrier commutator estimate in physical Fourier coordinates.
The shift measure and amplitude are in angular coordinates, and the coefficient
moment constant is exactly the one in the raw Weyl estimate. Order zero gives the
spatial drift commutator and order one gives the spatial operator commutator. -/
theorem memLp_adjoint_carrierR_commutator_physical {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ} {v : FT₃ → ℂ} {H : ℝ → ℝ} (k : ℕ)
    (hH : Measurable H) (hH₀ : ∀ᵐ a ∂(volume : Measure ℝ), 0 ≤ H a)
    (hq : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x ^ (k + 1))
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (k + 3)) σ)
    (hv : Measurable v) (hv₂ : MemLp (fun p : FT₃ ↦ scalarBracketFrequency p.2 ^ k • v p) 2 volume) :
    let F := fun p : FT₃ ↦ weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1)))
      (fun x ↦ adjointAngularProfile v (p.1, x)) (adjointAngularFrequency p.2)
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ (k + 3) ∂σ) *
        lpNorm (fun p : FT₃ ↦ scalarBracketFrequency p.2 ^ k • v p) 2 volume := by
  let G := fun p : FT₃ ↦ japaneseBracket p.2 ^ k • adjointAngularProfile v p
  have hg : MemLp G 2 (adjointAngularMeasure 3) :=
    (memLp_adjointAngularProfile_iff v (fun _ x ↦ japaneseBracket x ^ k) 2).2
      (by simpa only [japaneseBracket_adjointAngularFrequency] using hv₂)
  have hg' : MemLp G 2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact memLp_adjointAngularMeasure_iff.mp hg
  obtain ⟨hm, hn⟩ := memLp_adjoint_carrierR_commutator_spacetime k hH hH₀ hq hA hqA hI
    (hv.comp adjointAngularCoordinates.symm.measurable) hg'
  rw [← Measure.volume_eq_prod] at hm hn
  refine ⟨(memLp_adjointAngularCoordinates_comp_iff _ 2).2
    (memLp_adjointAngularMeasure_iff.mpr hm), ?_⟩
  let W := fun p : FT₃ ↦ weylFourierOp σ
    (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1)))
    (fun x ↦ adjointAngularProfile v (p.1, x)) p.2
  have hb := (lpNorm_adjointAngularMeasure_le_iff W G _).2 hn
  change lpNorm (W ∘ adjointAngularCoordinates) 2 volume ≤ _
  rw [lpNorm_adjointAngularCoordinates_comp]
  have hgNorm := lpNorm_adjointAngularProfile v (fun _ x ↦ japaneseBracket x ^ k) 2
  simpa only [G, hgNorm, japaneseBracket_adjointAngularFrequency] using hb

/-- The double spatial Weyl commutator with the saturated carrier weight has
the same order-zero bound and coefficient moment constant in physical coordinates. -/
theorem memLp_adjoint_double_carrierR_commutator_physical {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ} {v : FT₃ → ℂ} {H : ℝ → ℝ}
    (hH : Measurable H) (hH₀ : ∀ᵐ a ∂(volume : Measure ℝ), 0 ≤ H a)
    (hqm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z) (hq : ∀ a z, Differentiable ℝ (q a z))
    (hq₀ : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    let F := fun p : FT₃ ↦ weylPairIntegral σ σ
      (adjointWeylCommutatorAmplitude (q p.1)
        (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1))))
      (fun x ↦ adjointAngularProfile v (p.1, x)) (adjointAngularFrequency p.2)
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      (12 * ((∫ z, A z * (2 * japaneseBracket z) ^ 2 ∂σ) *
        (∫ z, A z * (2 * japaneseBracket z) ^ 4 ∂σ))) * lpNorm v 2 volume := by
  have hvA : MemLp (adjointAngularProfile v) 2 (adjointAngularMeasure 3) := by
    simpa only [one_smul] using
      (memLp_adjointAngularProfile_iff v (fun _ _ ↦ 1) 2).2 (by simpa only [one_smul] using hv₂)
  have hvA' : MemLp (adjointAngularProfile v) 2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact memLp_adjointAngularMeasure_iff.mp hvA
  obtain ⟨hm, hn⟩ := memLp_adjoint_double_carrierR_commutator_spacetime hH hH₀ hqm
    hAm hA hq hq₀ hq₁ hA₂ hA₄ (hv.comp adjointAngularCoordinates.symm.measurable) hvA'
  rw [← Measure.volume_eq_prod] at hm hn
  refine ⟨(memLp_adjointAngularCoordinates_comp_iff _ 2).2
    (memLp_adjointAngularMeasure_iff.mpr hm), ?_⟩
  let W := fun p : FT₃ ↦ weylPairIntegral σ σ
    (adjointWeylCommutatorAmplitude (q p.1)
      (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1))))
    (fun x ↦ adjointAngularProfile v (p.1, x)) p.2
  have hb := (lpNorm_adjointAngularMeasure_le_iff W (adjointAngularProfile v) _).2 hn
  change lpNorm (W ∘ adjointAngularCoordinates) 2 volume ≤ _
  rw [lpNorm_adjointAngularCoordinates_comp]
  simpa only [one_smul] using
    hb.trans_eq (congrArg (_ * ·) (by
      simpa only [one_smul] using lpNorm_adjointAngularProfile v (fun _ _ ↦ 1) 2))

end

end NLW
