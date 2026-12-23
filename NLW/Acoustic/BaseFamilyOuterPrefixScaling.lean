module

public import NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock

/-! # The weight of the potential in the outgoing comparison system

Section 6.2, in the normalization `outgoing`. The potential satisfies `h_t = b₁ u` with `b₁ = d_B /
(2 ε)`, so the reaction matrix of the augmented system on `(h, v, q)` is not bounded uniformly in
`ε`. The potential does not enter the mass or the fluxes of the other unknowns. A weight `θ` on the
potential therefore leaves the principal part unchanged and conjugates the reaction. For `θ` of
order `ε` the conjugated reaction is bounded.
-/

public section

namespace NLW

open Set
open scoped Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Jet" => AcousticJet

/-- The weight `θ` on the potential slot and `1` on the other five slots. -/
@[expose] def outgoingPotentialWeight (θ : ℝ) (i : Fin 6) : ℝ := if i = 0 then θ else 1

theorem outgoingPotentialWeight_pos {θ : ℝ} (hθ : 0 < θ) (i : Fin 6) :
    0 < outgoingPotentialWeight θ i := by
  unfold outgoingPotentialWeight
  split_ifs
  exacts [hθ, one_pos]

theorem outgoingPotentialWeight_le_one {θ : ℝ} (hθ₁ : θ ≤ 1) (i : Fin 6) :
    outgoingPotentialWeight θ i ≤ 1 := by
  unfold outgoingPotentialWeight
  split_ifs
  exacts [hθ₁, le_rfl]

theorem le_outgoingPotentialWeight {θ : ℝ} (hθ₁ : θ ≤ 1) (i : Fin 6) :
    θ ≤ outgoingPotentialWeight θ i := by
  unfold outgoingPotentialWeight
  split_ifs
  exacts [le_rfl, hθ₁]

/-- Multiplication of the potential slot by `θ`. -/
noncomputable def outgoingScaleVec (θ : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i ↦ outgoingPotentialWeight θ i • ContinuousLinearMap.proj i

/-- Conjugation of a matrix by the weight of the potential slot. -/
noncomputable def outgoingScaleMat (θ : ℝ) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (outgoingPotentialWeight θ i * (outgoingPotentialWeight θ j)⁻¹) •
      ((ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i : Mat →L[ℝ] Vec))

theorem outgoingScaleVec_apply (θ : ℝ) (z : Vec) (i : Fin 6) :
    outgoingScaleVec θ z i = outgoingPotentialWeight θ i * z i := by
  rfl

theorem outgoingScaleMat_apply (θ : ℝ) (R : Mat) (i j : Fin 6) :
    outgoingScaleMat θ R i j =
      outgoingPotentialWeight θ i * (outgoingPotentialWeight θ j)⁻¹ * R i j := by
  rfl

theorem norm_outgoingScaleVec_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (z : Vec) :
    ‖outgoingScaleVec θ z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [outgoingScaleVec_apply, norm_mul, Real.norm_eq_abs,
    abs_of_pos (outgoingPotentialWeight_pos hθ i)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (outgoingPotentialWeight_le_one hθ₁ i)).trans
    (norm_le_pi_norm z i)

theorem mul_norm_le_norm_outgoingScaleVec {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (z : Vec) :
    θ * ‖z‖ ≤ ‖outgoingScaleVec θ z‖ := by
  rw [mul_comm, ← le_div_iff₀ hθ]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [le_div_iff₀ hθ, mul_comm]
  refine (mul_le_mul_of_nonneg_right (le_outgoingPotentialWeight hθ₁ i) (norm_nonneg _)).trans ?_
  have h := norm_le_pi_norm (outgoingScaleVec θ z) i
  rwa [outgoingScaleVec_apply, norm_mul, Real.norm_eq_abs,
    abs_of_pos (outgoingPotentialWeight_pos hθ i)] at h

private theorem scaleMat_factor {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (i j : Fin 6) :
    θ ≤ outgoingPotentialWeight θ i * (outgoingPotentialWeight θ j)⁻¹ ∧
      outgoingPotentialWeight θ i * (outgoingPotentialWeight θ j)⁻¹ ≤ θ⁻¹ := by
  have hj := outgoingPotentialWeight_pos hθ j
  have hi := outgoingPotentialWeight_pos hθ i
  constructor
  · calc
      θ = θ * 1 := (mul_one θ).symm
      _ ≤ _ := mul_le_mul (le_outgoingPotentialWeight hθ₁ i)
        ((one_le_inv₀ hj).mpr (outgoingPotentialWeight_le_one hθ₁ j)) zero_le_one hi.le
  · calc
      _ ≤ 1 * θ⁻¹ := mul_le_mul (outgoingPotentialWeight_le_one hθ₁ i)
        (inv_anti₀ hθ (le_outgoingPotentialWeight hθ₁ j)) (inv_nonneg.mpr hj.le) zero_le_one
      _ = _ := one_mul _

theorem norm_outgoingScaleMat_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (R : Mat) :
    ‖outgoingScaleMat θ R‖ ≤ θ⁻¹ * ‖R‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have h := scaleMat_factor hθ hθ₁ i j
  rw [outgoingScaleMat_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (hθ.trans_le h.1)]
  exact mul_le_mul h.2 ((norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i)) (norm_nonneg _)
    (by positivity)

theorem mul_norm_le_norm_outgoingScaleMat {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (R : Mat) :
    θ * ‖R‖ ≤ ‖outgoingScaleMat θ R‖ := by
  rw [mul_comm, ← le_div_iff₀ hθ]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have h := (scaleMat_factor hθ hθ₁ i j).1
  rw [le_div_iff₀ hθ, mul_comm]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  have h' := (norm_le_pi_norm (outgoingScaleMat θ R i) j).trans
    (norm_le_pi_norm (outgoingScaleMat θ R) i)
  rwa [outgoingScaleMat_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (hθ.trans_le h)] at h'

/-- The conjugated matrix acts on scaled vectors as the matrix does. -/
theorem outgoingScaleMat_mulVec {θ : ℝ} (hθ : 0 < θ) (R : Mat) (z : Vec) :
    Matrix.of (outgoingScaleMat θ R) *ᵥ outgoingScaleVec θ z =
      outgoingScaleVec θ (Matrix.of R *ᵥ z) := by
  funext i
  rw [outgoingScaleVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, outgoingScaleMat_apply,
    outgoingScaleVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := (outgoingPotentialWeight_pos hθ j).ne'
  field_simp

/-- Conjugation fixes a matrix that does not couple the potential slot. -/
theorem outgoingScaleMat_eq_self {θ : ℝ} (hθ : 0 < θ) {R : Mat}
    (h : ∀ i : Fin 5, R 0 i.succ = 0 ∧ R i.succ 0 = 0) : outgoingScaleMat θ R = R := by
  funext i j
  rw [outgoingScaleMat_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [outgoingPotentialWeight, hθ.ne']
  · rw [(h j).1, mul_zero]
  · rw [(h i).2, mul_zero]
  · simp [outgoingPotentialWeight]

/-- Section 6.2: the mass and the generator fluxes of the outgoing system do not couple the
potential slot. -/
theorem outgoingScaleMat_principal {θ : ℝ} (hθ : 0 < θ) (mode : FiniteGraphNormalization)
    (ε α ℓ δ γ : ℝ) (Ω : ℝ × ℝ) (p : FiniteAcousticPoint) :
    outgoingScaleMat θ (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 ∧
      ∀ j, outgoingScaleMat θ (finiteAcousticGeneratorFlux Ω
          (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.1 j) =
        finiteAcousticGeneratorFlux Ω (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.1 j := by
  have hS (k : Fin 4) : outgoingScaleMat θ
      ((finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.1 k) =
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.1 k :=
    outgoingScaleMat_eq_self hθ fun i ↦ ⟨rfl, rfl⟩
  refine ⟨outgoingScaleMat_eq_self hθ fun i ↦ ⟨rfl, rfl⟩, fun j ↦ ?_⟩
  rcases j with j | j
  · fin_cases j
    · change outgoingScaleMat θ (finiteAcousticGeneratorFlux Ω _ (.inl 0)) =
        finiteAcousticGeneratorFlux Ω _ (.inl 0)
      rw [finiteAcousticGeneratorFlux_inl_zero, map_smul, hS]
    · change outgoingScaleMat θ (finiteAcousticGeneratorFlux Ω _ (.inl 1)) =
        finiteAcousticGeneratorFlux Ω _ (.inl 1)
      rw [finiteAcousticGeneratorFlux_inl_one, map_smul, hS]
  · rw [finiteAcousticGeneratorFlux_inr, hS]

/-- A continuous linear map preserves mixed jets. -/
theorem HasMixedJets.clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ J a b : ℝ} {k : ℕ} {P : Jet E}
    (h : HasMixedJets σ J a b k P) (Q : E →L[ℝ] F) :
    HasMixedJets σ J a b k (fun p t x ↦ Q (P p t x)) :=
  fun w hw j t ht x ↦ Q.hasFDerivAt.comp_hasDerivAt 0 (h w hw j t ht x)

end NLW
