module

public import NLW.Scalar.LevelGapIntegratedSquare
public import NLW.Scalar.LevelGapSquareIdentification

import all NLW.Scalar.LevelGapPhysicalEvolution
import Mathlib.Tactic.Ring

/-! # Ordered matrix defects of the annular gap energy

The angular Hill action is expressed in Mathlib's Fourier coordinates. The
matrix adjoint and common-midpoint products then use the same shift convention.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ComplexConjugate FourierTransform InnerProductSpace Matrix SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "MatR" => Matrix (Fin 2) (Fin 2) ℝ
local notation "τ" => (2 * Real.pi)
local notation "c₃" => (Real.sqrt ((τ ^ (3 : ℕ))⁻¹))

private theorem unitaryAngularFourier_rescale (w : S) (ξ : Space) :
    unitaryAngularFourier w (τ • ξ) = (c₃ : ℂ) * 𝓕 w ξ := by
  rw [unitaryAngularFourier_apply, angularFourier, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, SchwartzMap.fourier_coe]

private theorem integral_angular_hill_rescale (H : ℝ) (ξ : Space) (i j : Fin 3) (g v : S) :
    (c₃ : ℂ) * (∫ q : Space,
      (H * (τ • ξ - (1 / 2 : ℝ) • q) i : ℝ) *
      (H * (τ • ξ - (1 / 2 : ℝ) • q) j : ℝ) *
      unitaryAngularFourier g q * unitaryAngularFourier v (τ • ξ - q)) =
    (c₃ : ℂ) * ∫ q : Space,
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) i : ℝ) *
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) j : ℝ) * 𝓕 g q * 𝓕 v (ξ - q) := by
  let f (q : Space) : ℂ :=
      (H * (τ • ξ - (1 / 2 : ℝ) • q) i : ℝ) *
      (H * (τ • ξ - (1 / 2 : ℝ) • q) j : ℝ) *
      unitaryAngularFourier g q * unitaryAngularFourier v (τ • ξ - q)
  let k (q : Space) : ℂ :=
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) i : ℝ) *
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) j : ℝ) * 𝓕 g q * 𝓕 v (ξ - q)
  change (c₃ : ℂ) * (∫ q, f q) = (c₃ : ℂ) * ∫ q, k q
  have hk (q : Space) : f (τ • q) = (c₃ : ℂ) ^ 2 * k q := by
    dsimp only [f, k]
    rw [smul_sub, ← smul_sub τ ξ q, smul_comm τ (1 / 2 : ℝ) q,
      unitaryAngularFourier_rescale, unitaryAngularFourier_rescale]
    ring
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Space) f τ
    (hR := Real.two_pi_pos.le)
  simp_rw [hk, integral_const_mul, finrank_euclideanSpace_fin] at hs
  have hc : (c₃ : ℂ) ^ 2 = (((τ ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [hc, Complex.real_smul] at hs
  rw [mul_left_cancel₀ (by exact_mod_cast inv_ne_zero (pow_ne_zero 3 Real.two_pi_pos.ne')) hs]

/-- In Mathlib covectors the continuous lower Hill row uses the ordinary
Fourier transforms. The constant metric and potential are evaluated at zero
shift, with a factor of 2π in each differentiated coordinate. -/
theorem fourier_annular_physical_hill_action_snd_mathlib
    (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (z : S × S) (ξ : Space) :
    𝓕 (annularPhysicalHillAction H V₀ g₀ g₁ z).2 ξ =
      -(∑ i : Fin 3, ∑ j : Fin 3,
        g₀ i j * (H * (τ • ξ) i : ℝ) * (H * (τ • ξ) j : ℝ) + (V₀ : ℂ)) * 𝓕 z.1 ξ -
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ q : Space,
        (H * (τ • (ξ - (1 / 2 : ℝ) • q)) i : ℝ) *
        (H * (τ • (ξ - (1 / 2 : ℝ) • q)) j : ℝ) * 𝓕 (g₁ i j) q * 𝓕 z.1 (ξ - q) := by
  have h := fourier_annularPhysicalHillAction_snd H V₀ g₀ g₁ z (τ • ξ)
  simp_rw [integral_angular_hill_rescale, unitaryAngularFourier_rescale] at h
  have hc : (c₃ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  apply mul_left_cancel₀ hc
  convert h using 1
  rw [mul_sub, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  ring

/-- The constant-coefficient part and the continuous Weyl part can be
represented by a single shift measure containing a Dirac mass at zero. -/
theorem weyl_fourier_op_volume_add_dirac_zero
    (b : Space → ℂ) (q : Space → Space → ℂ) (u : Space → ℂ) (ξ : Space)
    (h : Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) volume) :
    weylFourierOp (volume + Measure.dirac (0 : Space))
      (fun z η ↦ if z = 0 then b η else q z η) u ξ =
      b ξ * u ξ + weylFourierOp volume q u ξ := by
  classical
  have hne : ∀ᵐ z : Space ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have heq : (fun z ↦ (if z = 0 then b (ξ - (1 / 2 : ℝ) • z)
        else q z (ξ - (1 / 2 : ℝ) • z)) * u (ξ - z)) =ᵐ[volume]
      fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z) := by
    filter_upwards [hne] with z hz
    simp only [hz, ite_false]
  simp only [weylFourierOp]
  rw [integral_add_measure (h.congr heq.symm) (integrable_dirac eNorm_lt_top),
    integral_congr_ae heq, integral_dirac]
  simp only [ite_true, smul_zero, sub_zero, add_comm]

/-- The Fourier shift amplitude of a matrix adjoint reflects the shift,
conjugates the coefficient, and interchanges the input and output rows. -/
@[expose] def gapMatrixAdjointAmplitude (a : Space → Space → Mat) (z η : Space) : Mat :=
  Matrix.of fun i j ↦ conj (a (-z) η j i)

/-- The entrywise Fourier pairing of the two-row Weyl action. -/
@[expose] def gapMatrixWeylPairing (μ : Measure Space) (a : Space → Space → Mat)
    (u v : Fin 2 → Space → ℂ) : ℂ :=
  ∑ i, ∑ j, ∫ ξ, weylFourierOp μ (fun z η ↦ a z η i j) (u j) ξ * conj (v i ξ)

/-- The reflected and transposed amplitude realizes the adjoint in the
Fourier pairing. The kernel hypothesis is absolute
integrability on shift and covector space. -/
theorem gap_matrix_weyl_pairing_adjoint
    {μ : Measure Space} [SFinite μ] (a : Space → Space → Mat) (u v : Fin 2 → Space → ℂ)
    (h : ∀ i j, Integrable (fun p : Space × Space ↦
      a p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2))
      (μ.prod volume)) :
    gapMatrixWeylPairing μ a u v =
      conj (gapMatrixWeylPairing (μ.map (fun z : Space ↦ -z))
        (gapMatrixAdjointAmplitude a) v u) := by
  unfold gapMatrixWeylPairing
  rw [map_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_conj]
  simpa only [gapMatrixAdjointAmplitude, Matrix.of_apply, map_mul, Complex.conj_conj, Complex.star_def,
    mul_comm (conj (weylFourierOp _ _ _ _))] using
    integral_weyl_fourier_op_adjoint_of_integrable (fun z η ↦ a z η i j) (u j) (v i) (h i j)

/-- Fourier inversion recovers each Schwartz physical coefficient at
fixed covector. -/
theorem integral_shift_phase_fourier_schwartz (g : S) (y : Space) :
    (∫ z, shiftPhase z y * 𝓕 g z) = g y := by
  have hi : (𝓕⁻ (𝓕 g : S) : S) = g := fourierInv_fourier_eq g
  have h := congrArg (fun f : S ↦ f y) hi
  simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
    shiftPhase, smul_eq_mul, real_inner_comm y] using h

/-- Fourier inversion of the reflected entry gives the conjugate transpose
of the reconstructed matrix. -/
theorem integral_shift_phase_gap_matrix_adjoint (μ : Measure Space)
    (a : Space → Space → Mat) (y η : Space) (i j : Fin 2) :
    (∫ z, shiftPhase z y * gapMatrixAdjointAmplitude a z η i j
      ∂(μ.map (fun z : Space ↦ -z))) =
      conj (∫ z, shiftPhase z y * a z η j i ∂μ) :=
  integral_shiftPhase_reflect_conj μ (fun z ↦ a z η j i) y

/-- A scalar entry of the exact ordered defect, with the intermediate
matrix index retained in the two amplitudes. -/
@[expose] def gapOrderedDefect (μ ν : Measure Space) (q f : Space → Space → ℂ)
    (u : Space → ℂ) : Space → ℂ :=
  weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y) u

/-- Entrywise expansion of a matrix ordered product minus its
common-midpoint product on Schwartz input. The two indices in the sum
are the intermediate row and the input column. -/
theorem sum_gap_ordered_defect_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (a b : Space → Space → Mat) (A B : Fin 2 → Fin 2 → Space → ℝ)
    (hA : ∀ i j z, 0 ≤ A i j z) (hB : ∀ i j z, 0 ≤ B i j z)
    (haM : ∀ i j, Measurable (Function.uncurry fun z η ↦ a z η i j))
    (hbM : ∀ i j, Measurable (Function.uncurry fun z η ↦ b z η i j))
    (ha : ∀ i j z x, ‖a z x i j‖ ≤ A i j z * (1 + H * ‖x‖) ^ 2)
    (hb : ∀ i j z x, ‖b z x i j‖ ≤ B i j z * (1 + H * ‖x‖) ^ 2)
    (hm : ∀ i k j, Integrable (fun p : Space × Space ↦
      A i k p.1 * B k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (μ.prod ν))
    (u : Fin 2 → S) (i : Fin 2) (ξ : Space) :
    (∑ k, ∑ j, (weylFourierOp μ (fun z η ↦ a z η i k)
      (weylFourierOp ν (fun z η ↦ b z η k j) (u j)) ξ -
      weylPairIntegral μ ν (fun p y ↦ a p.1 y i k * b p.2 y k j) (u j) ξ)) =
    ∑ k, ∑ j, gapOrderedDefect μ ν (fun z η ↦ a z η i k) (fun z η ↦ b z η k j) (u j) ξ := by
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  exact weyl_fourier_comp_sub_midpoint_eq hH hH₁ (hA i k) (hB k j) (haM i k) (hbM k j)
    (ha i k) (hb k j) (hm i k j) (u j).continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ (u j)) ξ

/-- A matrix-valued Fourier amplitude and its shift measure. -/
structure GapMatrixShiftKernel where
  /-- The measure of the spatial Fourier shifts. -/
  measure : Measure Space
  /-- The shift measure permits integration on product spaces. -/
  sfinite : SFinite measure
  /-- The amplitude as a function of shift and covector. -/
  amplitude : Space → Space → Mat

attribute [instance] GapMatrixShiftKernel.sfinite

/-- Reflection of the measure together with conjugate transpose of the amplitude. -/
@[expose] def GapMatrixShiftKernel.adjoint (a : GapMatrixShiftKernel) : GapMatrixShiftKernel :=
  ⟨a.measure.map (fun z : Space ↦ -z), inferInstance, gapMatrixAdjointAmplitude a.amplitude⟩

/-- The four factor pairs in the annular energy identity, in the order
A₂*Q, QA₂, C*C, R*R. -/
@[expose] def gapOrderedFactors (a q c r : GapMatrixShiftKernel) :
    Fin 4 → GapMatrixShiftKernel × GapMatrixShiftKernel :=
  ![(a.adjoint, q), (q, a), (c.adjoint, c), (r.adjoint, r)]

/-- The two Hill defects enter positively and the two square defects negatively. -/
@[expose] def gapSignedSum {E : Type*} [Add E] [Sub E] (d : Fin 4 → E) : E :=
  d 0 + d 1 - d 2 - d 3

private theorem norm_gap_signed_sum_le (d : Fin 4 → ℂ) :
    ‖gapSignedSum d‖ ≤ ∑ n, ‖d n‖ := by
  have h₁ := norm_sub_le (d 0 + d 1 - d 2) (d 3)
  have h₂ := norm_sub_le (d 0 + d 1) (d 2)
  have h₃ := norm_add_le (d 0) (d 1)
  simp only [gapSignedSum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ‖d 0 + d 1 - d 2 - d 3‖ ≤ ‖d 0‖ + (‖d 1‖ + (‖d 2‖ + ‖d 3‖))
  linarith only [h₁, h₂, h₃]

/-- Each ordered difference has an L² realization entry by entry. Their
signed sum obeys the sum of the enlarged-annulus and exterior estimates,
with the zeroth and order-n absolute shift moments kept explicitly. -/
theorem gap_signed_ordered_defects_quadratic_bound
    (a q c r : GapMatrixShiftKernel) {H K C : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    (A B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ) (n : ℕ) :
    let l := fun t ↦ (gapOrderedFactors a q c r t).1
    let s := fun t ↦ (gapOrderedFactors a q c r t).2
    let μ := fun t ↦ (l t).measure.prod (s t).measure
    let M := fun t i k j (p : Space × Space) ↦
      A t i k p.1 * B t k j p.2 * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    (∀ t i k, Measurable (A t i k)) →
    (∀ t k j, Measurable (B t k j)) →
    (∀ t i k z, 0 ≤ A t i k z) →
    (∀ t k j z, 0 ≤ B t k j z) →
    (∀ t i k, Measurable (Function.uncurry fun z η ↦ (l t).amplitude z η i k)) →
    (∀ t k j, Measurable (Function.uncurry fun z η ↦ (s t).amplitude z η k j)) →
    (∀ t i k z x, ‖(l t).amplitude z x i k‖ ≤ A t i k z * (1 + H * ‖x‖) ^ 2) →
    (∀ t k j z x, ‖(s t).amplitude z x k j‖ ≤ B t k j z * (1 + H * ‖x‖) ^ 2) →
    (∀ t i k z x y, ‖(l t).amplitude z x i k - (l t).amplitude z y i k‖ ≤
      H * A t i k z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t k j z x y, ‖(s t).amplitude z x k j - (s t).amplitude z y k j‖ ≤
      H * B t k j z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t i k j, (∀ z x, (l t).amplitude z x i k ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, (s t).amplitude z x k j ≠ 0 → x ∈ annularBand H K C)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (μ t)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n *
        (A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (μ t)) →
    ∃ D : Fin 4 → Fin 2 → Fin 2 → Fin 2 → L² →L[ℂ] L²,
      (∀ t i k j u, (D t i k j u : L²) =ᵐ[volume]
        gapOrderedDefect (l t).measure (s t).measure
          (fun z η ↦ (l t).amplitude z η i k) (fun z η ↦ (s t).amplitude z η k j) u) ∧
      ∀ u v : Fin 2 → L²,
        H⁻¹ * ‖gapSignedSum (fun t ↦ ∑ i, ∑ k, ∑ j, inner ℂ (v i) (D t i k j (u j)))‖ ≤
          ∑ t, ∑ i, ∑ k, ∑ j,
            ((∫ p, M t i k j p ∂(μ t)) * (‖P (v i)‖ ^ 2 + ‖P (u j)‖ ^ 2) / 2 +
            ((K / (2 * C))⁻¹ ^ n * ∫ p, (‖p.1‖ + ‖p.2‖) ^ n * M t i k j p ∂(μ t)) *
              H ^ n * (‖v i‖ ^ 2 + ‖u j‖ ^ 2) / 2) := by
  intro l s μ M P hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn
  have hex (t : Fin 4) (i k j : Fin 2) :=
    level_gap_divided_product_quadratic_bound hH hH₁ hK hC
      (hAM t i k) (hBM t k j) (hA t i k) (hB t k j) (haM t i k) (hbM t k j)
      (ha t i k) (hb t k j) (haL t i k) (hbL t k j) (hsupp t i k j) (h₀ t i k j) n (hn t i k j)
  choose R E hRE hbound using hex
  refine ⟨fun t i k j ↦ R t i k j + E t i k j, ?_, ?_⟩
  · intro t i k j u
    exact hRE t i k j u
  · intro u v
    let d (t : Fin 4) (i k j : Fin 2) :=
      inner ℂ (v i) (R t i k j (u j) + E t i k j (u j))
    have hd (t : Fin 4) : ‖∑ i, ∑ k, ∑ j, d t i k j‖ ≤ ∑ i, ∑ k, ∑ j, ‖d t i k j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      exact norm_sum_le _ _
    change H⁻¹ * ‖gapSignedSum (fun t ↦ ∑ i, ∑ k, ∑ j, d t i k j)‖ ≤ _
    calc
      _ ≤ H⁻¹ * ∑ t, ∑ i, ∑ k, ∑ j, ‖d t i k j‖ :=
        mul_le_mul_of_nonneg_left ((norm_gap_signed_sum_le _).trans
          (Finset.sum_le_sum fun t _ ↦ hd t)) (inv_nonneg.mpr hH.le)
      _ ≤ _ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hbound t i k j (u j) (v i)

/-- The reconstructed physical matrix at a fixed covector. -/
@[expose] def GapMatrixShiftKernel.inverseSymbol (a : GapMatrixShiftKernel) (y η : Space) : Mat :=
  Matrix.of fun i j ↦ ∫ z, shiftPhase z y * a.amplitude z η i j ∂a.measure

/-- The reflected action reconstructs the pointwise conjugate transpose. -/
theorem GapMatrixShiftKernel.inverseSymbol_adjoint (a : GapMatrixShiftKernel) (y η : Space) :
    a.adjoint.inverseSymbol y η = (a.inverseSymbol y η)ᴴ := by
  ext i j
  exact integral_shift_phase_gap_matrix_adjoint a.measure a.amplitude y η i j

/-- The product at the common midpoint reconstructs the product of the
physical matrix symbols in their given order. -/
theorem integral_gap_principal_matrix_product
    (a b : GapMatrixShiftKernel) (y η : Space)
    (ha : ∀ i j, Integrable (fun z ↦ a.amplitude z η i j) a.measure)
    (hb : ∀ i j, Integrable (fun z ↦ b.amplitude z η i j) b.measure)
    (i j : Fin 2) :
    (∫ p : Space × Space, shiftPhase (p.1 + p.2) y *
        (a.amplitude p.1 η * b.amplitude p.2 η) i j ∂(a.measure.prod b.measure)) =
      (a.inverseSymbol y η * b.inverseSymbol y η) i j :=
  integral_shiftPhase_principal_matrix_product (fun z ↦ a.amplitude z η)
    (fun z ↦ b.amplitude z η) ha hb i j y

/-- Absolute integrability of the shift entries is preserved by the
matrix adjoint. -/
theorem GapMatrixShiftKernel.integrable_adjoint
    (a : GapMatrixShiftKernel) (η : Space)
    (ha : ∀ i j, Integrable (fun z ↦ a.amplitude z η i j) a.measure)
    (i j : Fin 2) : Integrable (fun z ↦ a.adjoint.amplitude z η i j) a.adjoint.measure := by
  change Integrable (fun z ↦ conj (a.amplitude (-z) η j i))
    (a.measure.map (MeasurableEquiv.neg Space))
  rw [(MeasurableEquiv.neg Space).measurableEmbedding.integrable_map_iff]
  change Integrable (fun z ↦ conj (a.amplitude (- -z) η j i)) a.measure
  simp only [neg_neg]
  exact (ha j i).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (ha j i).aestronglyMeasurable)
    (.of_forall fun z ↦ le_of_eq (Complex.norm_conj (a.amplitude z η j i)))

/-- Fourier inversion of a continuous integrable physical slice with
integrable Fourier transform. This applies to the fast derivative, metric,
cutoff, and Cholesky entries at a fixed covector. -/
theorem integral_shift_phase_window_spatial_fourier
    (b : Space → Space → ℂ) (η : Space) (hcont : Continuous (fun y ↦ b y η))
    (hb : Integrable (fun y ↦ b y η) volume)
    (hF : Integrable (fun z ↦ windowSpatialFourier b z η) volume) (y : Space) :
    (∫ z, shiftPhase z y * windowSpatialFourier b z η) = b y η := by
  have h := congrFun (hcont.fourierInv_fourier_eq hb hF) y
  simpa only [Real.fourierInv_eq', smul_eq_mul, shiftPhase, real_inner_comm y,
    windowSpatialFourier] using h

/-- The fast derivative uses one Fourier shift, and each ordered product
uses two shifts. The unused second shift in the fast term is zero. -/
@[expose] def gapPrincipalMeasure (fast a q c r : GapMatrixShiftKernel) : Fin 5 → Measure (Space × Space) :=
  ![fast.measure.prod (Measure.dirac 0), a.adjoint.measure.prod q.measure,
    q.measure.prod a.measure, c.adjoint.measure.prod c.measure, r.adjoint.measure.prod r.measure]

/-- Signed common-midpoint amplitudes in the order of the fast derivative,
the two Hill products, and the negatives of the two squares. -/
@[expose] def gapPrincipalAmplitude (fast a q c r : GapMatrixShiftKernel) :
    Fin 5 → Space × Space → Space → Mat :=
  ![fun p η ↦ fast.amplitude p.1 η,
    fun p η ↦ a.adjoint.amplitude p.1 η * q.amplitude p.2 η,
    fun p η ↦ q.amplitude p.1 η * a.amplitude p.2 η,
    fun p η ↦ -(c.adjoint.amplitude p.1 η * c.amplitude p.2 η),
    fun p η ↦ -(r.adjoint.amplitude p.1 η * r.amplitude p.2 η)]

private theorem integral_gap_principal_fast (fast : GapMatrixShiftKernel) (η y : Space)
    (i j : Fin 2) :
    (∫ p : Space × Space, shiftPhase (p.1 + p.2) y * fast.amplitude p.1 η i j
      ∂(fast.measure.prod (Measure.dirac 0))) = fast.inverseSymbol y η i j := by
  rw [Measure.prod_dirac]
  have he : MeasurableEmbedding (fun z : Space ↦ (z, (0 : Space))) :=
    measurableEmbedding_prod_mk_right _
  rw [he.integral_map]
  simp only [add_zero, GapMatrixShiftKernel.inverseSymbol, Matrix.of_apply]

private theorem real_matrix_mul_cast (a b : MatR) (i j : Fin 2) :
    (a.map Complex.ofReal * b.map Complex.ofReal) i j = ((a * b) i j : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem real_matrix_adjoint_cast (a : MatR) :
    (a.map Complex.ofReal)ᴴ = aᵀ.map Complex.ofReal := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- Reconstruct all five signed symbols from single-factor inversions.
The ordered products use matrix multiplication at the common midpoint. -/
theorem integral_gap_principal_symbols
    (fast a q c r : GapMatrixShiftKernel) (F A Q C R : MatR) (y η : Space)
    (ha : ∀ i j, Integrable (fun z ↦ a.amplitude z η i j) a.measure)
    (hq : ∀ i j, Integrable (fun z ↦ q.amplitude z η i j) q.measure)
    (hc : ∀ i j, Integrable (fun z ↦ c.amplitude z η i j) c.measure)
    (hr : ∀ i j, Integrable (fun z ↦ r.amplitude z η i j) r.measure)
    (hF : fast.inverseSymbol y η = F.map Complex.ofReal)
    (hA : a.inverseSymbol y η = A.map Complex.ofReal)
    (hQ : q.inverseSymbol y η = Q.map Complex.ofReal)
    (hC : c.inverseSymbol y η = C.map Complex.ofReal)
    (hR : r.inverseSymbol y η = R.map Complex.ofReal)
    (t : Fin 5) (i j : Fin 2) :
    (∫ p, shiftPhase (p.1 + p.2) y * gapPrincipalAmplitude fast a q c r t p η i j
      ∂(gapPrincipalMeasure fast a q c r t)) =
      (![F, Aᵀ * Q, Q * A, -(Cᵀ * C), -(Rᵀ * R)] t i j : ℝ) := by
  have product (u v : GapMatrixShiftKernel) (U V : MatR)
      (hu : ∀ i j, Integrable (fun z ↦ u.amplitude z η i j) u.measure)
      (hv : ∀ i j, Integrable (fun z ↦ v.amplitude z η i j) v.measure)
      (hU : u.inverseSymbol y η = U.map Complex.ofReal)
      (hV : v.inverseSymbol y η = V.map Complex.ofReal) :
      (∫ p : Space × Space, shiftPhase (p.1 + p.2) y *
        (u.amplitude p.1 η * v.amplitude p.2 η) i j ∂(u.measure.prod v.measure)) =
        ((U * V) i j : ℝ) := by
    rw [integral_gap_principal_matrix_product u v y η hu hv, hU, hV, real_matrix_mul_cast]
  have hstar (u : GapMatrixShiftKernel) (U : MatR)
      (hU : u.inverseSymbol y η = U.map Complex.ofReal) :
      u.adjoint.inverseSymbol y η = Uᵀ.map Complex.ofReal := by
    rw [GapMatrixShiftKernel.inverseSymbol_adjoint, hU, real_matrix_adjoint_cast]
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by fin_cases t <;> decide
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simpa [gapPrincipalMeasure, gapPrincipalAmplitude, hF] using
      integral_gap_principal_fast fast η y i j
  · simpa [gapPrincipalMeasure, gapPrincipalAmplitude] using
      product a.adjoint q Aᵀ Q (a.integrable_adjoint η ha) hq (hstar a A hA) hQ
  · simpa [gapPrincipalMeasure, gapPrincipalAmplitude] using
      product q a Q A hq ha hQ hA
  · simpa [gapPrincipalMeasure, gapPrincipalAmplitude, integral_neg, mul_neg]
      using congrArg Neg.neg
        (product c.adjoint c Cᵀ C (c.integrable_adjoint η hc) hc (hstar c C hC) hC)
  · simpa [gapPrincipalMeasure, gapPrincipalAmplitude, integral_neg, mul_neg]
      using congrArg Neg.neg
        (product r.adjoint r Rᵀ R (r.integrable_adjoint η hr) hr (hstar r R hR) hR)

/-- On a physical slice the fast derivative and the four common-midpoint
products cancel in the real Hilbert pairing. The symbols of the individual
factors determine all five terms by Fourier inversion and matrix multiplication. -/
theorem sum_gap_matrix_principal_pairings_eq_zero
    (fast a q c r : GapMatrixShiftKernel)
    (M A : ℝ × ℝ → MatR) (χ : ℝ × ℝ → ℝ) (phase : Space → Space → ℝ × ℝ)
    (hpos : ∀ x, χ x ≠ 0 → (annularEnergyMatrix M A (0, 1) x).PosDef)
    (f : Fin 2 → S) (z : WithLp 2 (L² × L²)) (P : Fin 5 → WithLp 2 (L² × L²))
    (hz₁ : (𝓕 z.fst : L²) =ᵐ[volume] f 0) (hz₂ : (𝓕 z.snd : L²) =ᵐ[volume] f 1)
    (ha : ∀ η i j, Integrable (fun s ↦ a.amplitude s η i j) a.measure)
    (hq : ∀ η i j, Integrable (fun s ↦ q.amplitude s η i j) q.measure)
    (hc : ∀ η i j, Integrable (fun s ↦ c.amplitude s η i j) c.measure)
    (hr : ∀ η i j, Integrable (fun s ↦ r.amplitude s η i j) r.measure)
    (hSymbol : ∀ y η,
      let x := phase y η
      fast.inverseSymbol y η = (χ x ^ 2 • fderiv ℝ M x (0, 1)).map Complex.ofReal ∧
      a.inverseSymbol y η = (A x).map Complex.ofReal ∧
      q.inverseSymbol y η = (χ x ^ 2 • M x).map Complex.ofReal ∧
      c.inverseSymbol y η = (χ x • (1 : MatR)).map Complex.ofReal ∧
      r.inverseSymbol y η =
        (χ x • cholesky2 (annularEnergyMatrix M A (0, 1) x)).map Complex.ofReal) :
    let μ := gapPrincipalMeasure fast a q c r
    let b := gapPrincipalAmplitude fast a q c r
    (∀ t, (𝓕 (P t).fst : L²) =ᵐ[volume] fun ξ ↦ ∑ j, ∫ p : Space × Space,
      b t p (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) 0 j * f j (ξ - (p.1 + p.2)) ∂(μ t)) →
    (∀ t, (𝓕 (P t).snd : L²) =ᵐ[volume] fun ξ ↦ ∑ j, ∫ p : Space × Space,
      b t p (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) 1 j * f j (ξ - (p.1 + p.2)) ∂(μ t)) →
    (∀ t i j η, Integrable (fun p ↦ b t p η i j) (μ t)) →
    (∀ t i j, Integrable (fun p : (Space × Space) × Space ↦
      b t p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) i j *
        (f j (p.2 - (p.1.1 + p.1.2)) * conj (f i p.2))) ((μ t).prod volume)) →
    (∑ t, inner ℝ z (P t)) = 0 := by
  intro μ b hP₁ hP₂ hb hK
  let (t : Fin 5) : SFinite (μ t) := by
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by fin_cases t <;> decide
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [μ, gapPrincipalMeasure] <;> infer_instance
  refine sum_annular_gap_principal_pairings_eq_zero M A χ phase hpos μ
    (fun _ p ↦ p.1 + p.2) (fun _ ↦ measurable_fst.add measurable_snd) b f z P
    hz₁ hz₂ hP₁ hP₂ hb hK ?_
  intro y η
  obtain ⟨hF, hA, hQ, hC, hR⟩ := hSymbol y η
  exact integral_gap_principal_symbols fast a q c r _ _ _ _ _ y η
    (ha η) (hq η) (hc η) (hr η) hF hA hQ hC hR

/-- The Fourier amplitudes of a spatially varying physical matrix symbol. -/
@[expose] def gapWindowKernel (b : Space → Space → Mat) : GapMatrixShiftKernel :=
  ⟨volume, inferInstance, fun s η ↦ Matrix.of fun i j ↦
    windowSpatialFourier (fun y ξ ↦ b y ξ i j) s η⟩

/-- The window kernel of a continuous physical symbol reconstructs that
symbol when both the slices and their transforms are integrable. -/
theorem gap_window_kernel_inverse_symbol (b : Space → Space → Mat) (y η : Space)
    (hcont : ∀ i j, Continuous (fun y ↦ b y η i j))
    (hb : ∀ i j, Integrable (fun y ↦ b y η i j) volume)
    (hF : ∀ i j, Integrable (fun z ↦ (gapWindowKernel b).amplitude z η i j) volume) :
    (gapWindowKernel b).inverseSymbol y η = b y η := by
  ext i j
  exact integral_shift_phase_window_spatial_fourier (fun y ξ ↦ b y ξ i j) η
    (hcont i j) (hb i j) (hF i j) y

private theorem integrable_mathlib_hill_midpoint
    (H : ℝ) (ξ : Space) (i j : Fin 3) (g v : S) :
    Integrable (fun q : Space ↦
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) i : ℝ) *
      (H * (τ • (ξ - (1 / 2 : ℝ) • q)) j : ℝ) * 𝓕 g q * 𝓕 v (ξ - q)) volume := by
  have hc : (c₃ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hu := ((integrable_annular_gap_hill_midpoint H (τ • ξ) i j g v).comp_smul
    Real.two_pi_pos.ne').const_mul (((c₃ : ℂ) ^ 2)⁻¹)
  refine hu.congr (.of_forall fun q ↦ ?_)
  dsimp only
  rw [← smul_sub τ ξ q, smul_comm (1 / 2 : ℝ) τ q, ← smul_sub τ ξ,
    unitaryAngularFourier_rescale, unitaryAngularFourier_rescale]
  field_simp [hc]

/-- The Hill generator kernel on Mathlib covectors. The zero-shift matrix
contains the constant metric, the potential, and the upper row of the
generator. The continuous part contains the varying metric alone. -/
@[expose] def annularHillMatrixKernel (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → S) : GapMatrixShiftKernel :=
  ⟨volume + Measure.dirac 0, inferInstance, fun z η ↦ Matrix.of fun k l ↦
    if z = 0 then
      (!![0, 1;
        -(∑ i : Fin 3, ∑ j : Fin 3,
          g₀ i j * (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ) + (V₀ : ℂ)), 0] : Mat) k l
    else
      (!![0, 0;
        -(∑ i : Fin 3, ∑ j : Fin 3, (H * (τ • η) i : ℝ) *
          (H * (τ • η) j : ℝ) * 𝓕 (g₁ i j) z), 0] : Mat) k l⟩

/-- The full uncompressed Hill action on a Schwartz pair is the Fourier
Weyl action of the atomic-plus-continuous matrix kernel. -/
theorem fourier_annular_physical_hill_action_matrix
    (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (z : S × S) (ξ : Space) (i : Fin 2) :
    let a := annularHillMatrixKernel H V₀ g₀ g₁
    let f : Fin 2 → S := ![𝓕 z.1, 𝓕 z.2]
    let v := annularPhysicalHillAction H V₀ g₀ g₁ z
    (![𝓕 v.1, 𝓕 v.2] : Fin 2 → S) i ξ =
      ∑ j, weylFourierOp a.measure (fun s η ↦ a.amplitude s η i j) (f j) ξ := by
  intro a f v
  have zero_entry (u : Space → ℂ) :
      weylFourierOp (volume + Measure.dirac (0 : Space)) (fun _ _ ↦ 0) u ξ = 0 := by simp [weylFourierOp]
  have int_entry (i j : Fin 3) := integrable_mathlib_hill_midpoint H ξ i j (g₁ i j) z.1
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [Fin.sum_univ_two, a, f, v, annularPhysicalHillAction, annularHillMatrixKernel,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_self]
    rw [zero_entry, zero_add, weyl_fourier_op_volume_add_dirac_zero _ _ _ _ (by simp)]
    simp [weylFourierOp]
  · simp only [Fin.sum_univ_two, a, f, v, annularHillMatrixKernel, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_self]
    rw [zero_entry, add_zero, weyl_fourier_op_volume_add_dirac_zero]
    · rw [fourier_annular_physical_hill_action_snd_mathlib, sub_eq_add_neg]
      simp only [weylFourierOp, neg_mul, Finset.sum_mul, integral_neg]
      have hrow (i : Fin 3) := integral_finsetSum Finset.univ (fun j _ ↦ int_entry i j)
      rw [integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ (fun j _ ↦ int_entry i j))]
      simp_rw [hrow]
    · refine (integrable_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ
        (fun j _ ↦ int_entry i j))).neg.congr (.of_forall fun s ↦ ?_)
      simp only [Pi.neg_apply, neg_mul, Finset.sum_mul]

private theorem integral_shift_phase_volume_add_dirac_zero
    (b : ℂ) (g : Space → ℂ) (y : Space)
    (hg : Integrable (fun z ↦ shiftPhase z y * g z) volume) :
    (∫ z, shiftPhase z y * (if z = 0 then b else g z)
      ∂(volume + Measure.dirac (0 : Space))) =
      b + ∫ z, shiftPhase z y * g z := by
  classical
  have hne : ∀ᵐ z : Space ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have heq : (fun z ↦ shiftPhase z y * (if z = 0 then b else g z)) =ᵐ[volume]
      fun z ↦ shiftPhase z y * g z := by
    filter_upwards [hne] with z hz
    simp only [hz, ite_false]
  rw [integral_add_measure (hg.congr heq.symm) (integrable_dirac eNorm_lt_top),
    integral_congr_ae heq, integral_dirac]
  simp [shiftPhase, add_comm]

/-- The physical symbol of the full Hill kernel has the constant plus
varying metric, with both factors of the angular covector retained. -/
theorem annular_hill_matrix_kernel_inverse_symbol
    (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (y η : Space) :
    (annularHillMatrixKernel H V₀ g₀ g₁).inverseSymbol y η =
      !![0, 1;
        -(∑ i : Fin 3, ∑ j : Fin 3,
          (g₀ i j + g₁ i j y) * (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ) + (V₀ : ℂ)), 0] := by
  let c (i j : Fin 3) : ℂ := (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ)
  have hphase : Continuous (fun z ↦ shiftPhase z y) := by unfold shiftPhase; fun_prop
  have hf (i j : Fin 3) : Integrable (fun z ↦ shiftPhase z y * 𝓕 (g₁ i j) z) volume := by
    refine (𝓕 (g₁ i j) : S).integrable.norm.mono'
      ((hphase.mul (𝓕 (g₁ i j) : S).continuous).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp only [norm_mul, shiftPhase, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hi (i j : Fin 3) : Integrable
      (fun z ↦ c i j * (shiftPhase z y * 𝓕 (g₁ i j) z)) volume := (hf i j).const_mul _
  ext i j
  have hi₀ : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj₀ : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi₀ with rfl | rfl <;> rcases hj₀ with rfl | rfl
  · simp [GapMatrixShiftKernel.inverseSymbol, annularHillMatrixKernel]
  · simp only [GapMatrixShiftKernel.inverseSymbol, annularHillMatrixKernel, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_shift_phase_volume_add_dirac_zero _ _ _ (by simp)]
    simp
  · simp only [GapMatrixShiftKernel.inverseSymbol, annularHillMatrixKernel, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_shift_phase_volume_add_dirac_zero]
    · simp only [mul_neg, Finset.mul_sum, integral_neg, ← mul_assoc]
      have he (z : Space) (i j : Fin 3) :
          shiftPhase z y * (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ) * 𝓕 (g₁ i j) z =
            c i j * (shiftPhase z y * 𝓕 (g₁ i j) z) := by dsimp [c]; ring
      simp_rw [he, integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hi i j)),
        integral_finsetSum Finset.univ (fun j _ ↦ hi _ j), integral_const_mul,
        integral_shift_phase_fourier_schwartz]
      simp only [add_mul, Finset.sum_add_distrib, c]
      have hc (i : Fin 3) : (∑ j, (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ) * g₁ i j y) =
          ∑ j, g₁ i j y * (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hc]
      ring
    · refine (integrable_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ
        (fun j _ ↦ hi i j))).neg.congr (.of_forall fun s ↦ ?_)
      simp only [Pi.neg_apply, mul_neg, Finset.mul_sum, c, mul_left_comm]
  · simp [GapMatrixShiftKernel.inverseSymbol, annularHillMatrixKernel]

/-- The Fourier action of a two-row matrix kernel on the supplied profile. -/
@[expose] def GapMatrixShiftKernel.action (a : GapMatrixShiftKernel)
    (u : Fin 2 → Space → ℂ) (i : Fin 2) (ξ : Space) : ℂ :=
  ∑ j, weylFourierOp a.measure (fun z η ↦ a.amplitude z η i j) (u j) ξ

/-- The entrywise pairing is the integral pairing of the full matrix
action when the shift-covector kernels are integrable. -/
theorem GapMatrixShiftKernel.pairing_eq_action (a : GapMatrixShiftKernel)
    (u v : Fin 2 → Space → ℂ)
    (hK : ∀ i j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2))
      (a.measure.prod volume)) :
    gapMatrixWeylPairing a.measure a.amplitude u v =
      ∑ i, ∫ ξ, a.action u i ξ * conj (v i ξ) := by
  have hi (i j : Fin 2) : Integrable (fun ξ ↦
      weylFourierOp a.measure (fun z η ↦ a.amplitude z η i j) (u j) ξ * conj (v i ξ))
      volume := by
    simpa only [weylFourierOp, ← integral_mul_const] using (hK i j).integral_prod_right
  simp only [gapMatrixWeylPairing, GapMatrixShiftKernel.action, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ (fun j _ ↦ hi i j)).symm

/-- Adjoints of the matrix Weyl action in the Fourier integral pairing.
The profiles may be the outputs of other kernels, as in the two squares
and the Hill product with the metric. -/
theorem GapMatrixShiftKernel.action_adjoint_pairing (a : GapMatrixShiftKernel)
    (u v : Fin 2 → Space → ℂ)
    (hK : ∀ i j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2))
      (a.measure.prod volume))
    (hKstar : ∀ i j, Integrable (fun p : Space × Space ↦
      a.adjoint.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * v j (p.2 - p.1) * conj (u i p.2))
      (a.adjoint.measure.prod volume)) :
    (∑ i, ∫ ξ, a.action u i ξ * conj (v i ξ)) =
      conj (∑ i, ∫ ξ, a.adjoint.action v i ξ * conj (u i ξ)) := by
  rw [← a.pairing_eq_action u v hK, ← a.adjoint.pairing_eq_action v u hKstar]
  exact gap_matrix_weyl_pairing_adjoint a.amplitude u v hK

/-- The principal ordered action uses ordinary matrix multiplication at the
common covector midpoint. -/
@[expose] def GapMatrixShiftKernel.principalProductAction (a b : GapMatrixShiftKernel)
    (u : Fin 2 → Space → ℂ) (i : Fin 2) (ξ : Space) : ℂ :=
  ∑ j, weylPairIntegral a.measure b.measure
    (fun p η ↦ (a.amplitude p.1 η * b.amplitude p.2 η) i j) (u j) ξ

private theorem integrable_outer_weyl_composition {μ ν : Measure Space} [SFinite ν]
    (q f : Space → Space → ℂ) (u : Space → ℂ) (ξ : Space)
    (h : Integrable (fun p : Space × Space ↦
      q p.1 (ξ - (1 / 2 : ℝ) • p.1) * f p.2 (ξ - p.1 - (1 / 2 : ℝ) • p.2) *
        u (ξ - (p.1 + p.2))) (μ.prod ν)) :
    Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * weylFourierOp ν f u (ξ - z)) μ := by
  simpa only [weylFourierOp, ← integral_const_mul, sub_add_eq_sub_sub, mul_assoc] using
    h.integral_prod_left

/-- The actual ordered matrix composition minus its principal product is
the sum of the scalar ordered differences. The hypotheses justify moving
the finite row sums through the outer and common-midpoint integrals. -/
theorem gap_matrix_ordered_difference_eq_sum
    (a b : GapMatrixShiftKernel) (u : Fin 2 → S) (i : Fin 2) (ξ : Space)
    (hcomp : ∀ k j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (ξ - (1 / 2 : ℝ) • p.1) i k *
        b.amplitude p.2 (ξ - p.1 - (1 / 2 : ℝ) • p.2) k j * u j (ξ - (p.1 + p.2)))
      (a.measure.prod b.measure))
    (hprincipal : ∀ k j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) i k *
        b.amplitude p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) k j * u j (ξ - (p.1 + p.2)))
      (a.measure.prod b.measure)) :
    a.action (b.action (fun j ↦ u j)) i ξ - a.principalProductAction b (fun j ↦ u j) i ξ =
      ∑ k, ∑ j, (weylFourierOp a.measure (fun z η ↦ a.amplitude z η i k)
        (weylFourierOp b.measure (fun z η ↦ b.amplitude z η k j) (u j)) ξ -
        weylPairIntegral a.measure b.measure (fun p y ↦ a.amplitude p.1 y i k *
          b.amplitude p.2 y k j) (u j) ξ) := by
  simp only [GapMatrixShiftKernel.action, GapMatrixShiftKernel.principalProductAction,
    weylFourierOp, weylPairIntegral, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  have hc (k : Fin 2) := integral_finsetSum Finset.univ
    (fun j _ ↦ integrable_outer_weyl_composition (fun z η ↦ a.amplitude z η i k)
      (fun z η ↦ b.amplitude z η k j) (u j) ξ (hcomp k j))
  simp only [weylFourierOp] at hc
  simp_rw [hc, integral_finsetSum Finset.univ (fun k _ ↦ hprincipal k _),
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k ↦ ∫ p : Space × Space,
      a.amplitude p.1 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) i k *
        b.amplitude p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) k j * u j (ξ - (p.1 + p.2))
          ∂(a.measure.prod b.measure))]

private theorem integrable_gap_product
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    {q f : Space → Space → ℂ} {Q F : Space → ℝ}
    (hqM : Measurable (Function.uncurry q)) (hfM : Measurable (Function.uncurry f))
    (hQ : ∀ z, 0 ≤ Q z) (hF : ∀ z, 0 ≤ F z)
    (hq : ∀ z x, ‖q z x‖ ≤ Q z * (1 + H * ‖x‖) ^ 2)
    (hf : ∀ z x, ‖f z x‖ ≤ F z * (1 + H * ‖x‖) ^ 2)
    (hm : Integrable (fun p : Space × Space ↦ Q p.1 * F p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)
      (μ.prod ν))
    (u : S) (ξ : Space) (v w : Space × Space → Space) (hv : Measurable v) (hw : Measurable w)
    (hvB : ∀ p, ‖v p‖ ≤ ‖ξ‖ + ‖p.1‖ + ‖p.2‖)
    (hwB : ∀ p, ‖w p‖ ≤ ‖ξ‖ + ‖p.1‖ + ‖p.2‖) :
    Integrable (fun p : Space × Space ↦ q p.1 (v p) * f p.2 (w p) * u (ξ - (p.1 + p.2)))
      (μ.prod ν) := by
  let B := SchwartzMap.seminorm ℝ 0 0 u
  have hB : 0 ≤ B := (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℝ u 0)
  refine (hm.const_mul (B * (1 + ‖ξ‖) ^ 4)).mono' ?_ (.of_forall fun p ↦ ?_)
  · exact (((hqM.comp (measurable_fst.prodMk hv)).mul (hfM.comp (measurable_snd.prodMk hw))).mul
      (u.continuous.measurable.comp (measurable_const.sub (measurable_fst.add measurable_snd)))
      ).aestronglyMeasurable
  · let wgt := 1 + (‖p.1‖ + ‖p.2‖)
    let L := (1 + ‖ξ‖) * wgt
    have hS : 1 ≤ wgt := le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hL (x : Space) (hx : ‖x‖ ≤ ‖ξ‖ + ‖p.1‖ + ‖p.2‖) : 1 + H * ‖x‖ ≤ L := by
      have hmul := (mul_le_of_le_one_left (norm_nonneg x) hH₁).trans hx
      dsimp only [L, wgt]
      nlinarith only [hmul, mul_nonneg (norm_nonneg ξ)
        (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))]
    have hq' := (hq p.1 (v p)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hL _ (hvB p)) 2) (hQ _))
    have hf' := (hf p.2 (w p)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hL _ (hwB p)) 2) (hF _))
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (Q p.1 * L ^ 2) * (F p.2 * L ^ 2) * B :=
        mul_le_mul (mul_le_mul hq' hf' (norm_nonneg _) ((norm_nonneg _).trans hq'))
          (SchwartzMap.norm_le_seminorm ℝ u _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (hQ _) (sq_nonneg _)) (mul_nonneg (hF _) (sq_nonneg _)))
      _ = (B * (1 + ‖ξ‖) ^ 4) * (Q p.1 * F p.2) * wgt ^ 4 := by dsimp only [L]; ring
      _ ≤ (B * (1 + ‖ξ‖) ^ 4) * (Q p.1 * F p.2) * wgt ^ 5 := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg hB (by positivity)) (mul_nonneg (hQ _) (hF _)))
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hS
      _ = _ := by dsimp only [wgt]; ring

/-- The difference of the actual matrix composition and its common-midpoint
action on Schwartz data is the matrix sum of the exact scalar defects.
The same shift moment justifies both finite-sum interchanges. -/
theorem gap_matrix_ordered_difference_eq
    (a b : GapMatrixShiftKernel) {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (A B : Fin 2 → Fin 2 → Space → ℝ)
    (hA : ∀ i k z, 0 ≤ A i k z) (hB : ∀ k j z, 0 ≤ B k j z)
    (haM : ∀ i k, Measurable (Function.uncurry fun z η ↦ a.amplitude z η i k))
    (hbM : ∀ k j, Measurable (Function.uncurry fun z η ↦ b.amplitude z η k j))
    (ha : ∀ i k z x, ‖a.amplitude z x i k‖ ≤ A i k z * (1 + H * ‖x‖) ^ 2)
    (hb : ∀ k j z x, ‖b.amplitude z x k j‖ ≤ B k j z * (1 + H * ‖x‖) ^ 2)
    (hm : ∀ i k j, Integrable (fun p : Space × Space ↦
      A i k p.1 * B k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (a.measure.prod b.measure))
    (u : Fin 2 → S) (i : Fin 2) (ξ : Space) :
    a.action (b.action (fun j ↦ u j)) i ξ - a.principalProductAction b (fun j ↦ u j) i ξ =
      ∑ k, ∑ j, gapOrderedDefect a.measure b.measure (fun z η ↦ a.amplitude z η i k)
        (fun z η ↦ b.amplitude z η k j) (u j) ξ := by
  have half (z : Space) : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith only [norm_nonneg z]
  refine (gap_matrix_ordered_difference_eq_sum a b u i ξ ?_ ?_).trans
    (sum_gap_ordered_defect_eq hH hH₁ a.amplitude b.amplitude A B hA hB haM hbM ha hb hm u i ξ)
  · intro k j
    refine integrable_gap_product hH hH₁ (haM i k) (hbM k j) (hA i k) (hB k j)
      (ha i k) (hb k j) (hm i k j) (u j) ξ _ _ (by fun_prop) (by fun_prop) ?_ ?_
    · intro p
      linarith only [norm_sub_le ξ ((1 / 2 : ℝ) • p.1), half p.1, norm_nonneg p.2]
    · intro p
      linarith only [norm_sub_le (ξ - p.1) ((1 / 2 : ℝ) • p.2),
        norm_sub_le ξ p.1, half p.2]
  · intro k j
    have hmid (p : Space × Space) :
        ‖ξ - (1 / 2 : ℝ) • (p.1 + p.2)‖ ≤ ‖ξ‖ + ‖p.1‖ + ‖p.2‖ := by
      linarith only [norm_sub_le ξ ((1 / 2 : ℝ) • (p.1 + p.2)),
        half (p.1 + p.2), norm_add_le p.1 p.2]
    exact integrable_gap_product hH hH₁ (haM i k) (hbM k j) (hA i k) (hB k j)
      (ha i k) (hb k j) (hm i k j) (u j) ξ _ _ (by fun_prop) (by fun_prop) hmid hmid

/-- A physical matrix symbol split into its spatially constant part and
a varying part. The constant part contributes a zero-shift atom. -/
@[expose] def gapWindowKernelWithAtom (b₀ : Space → Mat) (b₁ : Space → Space → Mat) :
    GapMatrixShiftKernel :=
  ⟨volume + Measure.dirac 0, inferInstance, fun z η ↦ Matrix.of fun i j ↦
    if z = 0 then b₀ η i j else (gapWindowKernel b₁).amplitude z η i j⟩

/-- Reconstruct a physical symbol with a constant background and an
integrable spatial perturbation. -/
theorem gap_window_kernel_with_atom_inverse_symbol
    (b₀ : Space → Mat) (b₁ : Space → Space → Mat) (y η : Space)
    (hcont : ∀ i j, Continuous (fun y ↦ b₁ y η i j))
    (hb : ∀ i j, Integrable (fun y ↦ b₁ y η i j) volume)
    (hF : ∀ i j, Integrable (fun z ↦ (gapWindowKernel b₁).amplitude z η i j) volume) :
    (gapWindowKernelWithAtom b₀ b₁).inverseSymbol y η = b₀ η + b₁ y η := by
  ext i j
  change (∫ z, shiftPhase z y * (if z = 0 then b₀ η i j
      else (gapWindowKernel b₁).amplitude z η i j) ∂(volume + Measure.dirac 0)) =
    b₀ η i j + b₁ y η i j
  have hcontPhase : Continuous (fun z ↦ shiftPhase z y) := by unfold shiftPhase; fun_prop
  rw [integral_shift_phase_volume_add_dirac_zero]
  · exact congrArg (fun x : ℂ ↦ b₀ η i j + x)
      (integral_shift_phase_window_spatial_fourier
        (fun y ξ ↦ b₁ y ξ i j) η (hcont i j) (hb i j) (hF i j) y)
  · exact (hF i j).norm.mono'
      (hcontPhase.aestronglyMeasurable.mul (hF i j).aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [norm_mul, shiftPhase, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- For a real metric with nonnegative quadratic form, the reconstructed
Hill matrix is the real generator evaluated at the physical magnitude. -/
theorem annular_hill_matrix_kernel_inverse_symbol_eq_generator
    (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (g : Fin 3 → Fin 3 → ℝ) (y η : Space)
    (hg : ∀ i j, (g i j : ℂ) = g₀ i j + g₁ i j y)
    (hpos : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, g i j * (H * (τ • η) i) * (H * (τ • η) j)) :
    (annularHillMatrixKernel H V₀ g₀ g₁).inverseSymbol y η =
      (annularHillGenerator (annularPhysicalMagnitude g H (τ • η)) V₀).map Complex.ofReal := by
  rw [annular_hill_matrix_kernel_inverse_symbol, annularHillGenerator_physicalMagnitude g H V₀ _ hpos]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (g₀ i j + g₁ i j y) * (H * (τ • η) i : ℝ) * (H * (τ • η) j : ℝ)) =
      ((∑ i : Fin 3, ∑ j : Fin 3, g i j * (H * (τ • η) i) * (H * (τ • η) j) : ℝ) : ℂ) := by
    simp only [← hg, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hsum]
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_add]

/-- Ordered defects respect almost-everywhere equality of Fourier
profiles. This identifies their L² realizations with Schwartz representatives. -/
theorem gap_ordered_defect_congr_ae
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q f : Space → Space → ℂ)
    {u v : Space → ℂ} (h : u =ᵐ[volume] v) :
    gapOrderedDefect μ ν q f u =ᵐ[volume] gapOrderedDefect μ ν q f v := by
  let ρ := μ.prod ν
  have hT : MeasurePreserving (fun p : (Space × Space) × Space ↦
      (p.1, p.2 + -(p.1.1 + p.1.2))) (ρ.prod (volume : Measure Space)) (ρ.prod volume) :=
    MeasurePreserving.skew_product (g := fun s ξ ↦ ξ + -(s.1 + s.2))
      (MeasurePreserving.id ρ) (by fun_prop)
      (.of_forall fun s ↦ map_add_right_eq_self volume _)
  have hshift : QuasiMeasurePreserving (fun p : Space × (Space × Space) ↦ p.1 - (p.2.1 + p.2.2))
      ((volume : Measure Space).prod ρ) volume := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, sub_eq_add_neg] using
      Measure.quasiMeasurePreserving_snd.comp
      (hT.comp (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (volume.prod ρ)
        (ρ.prod volume))).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hshift.ae h)] with ξ hξ
  exact integral_congr_ae (hξ.mono fun p hp ↦ congrArg
    ((weylComposeAmplitude q f p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) -
      q p.1 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) * f p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2))) * ·) hp)

end NLW
