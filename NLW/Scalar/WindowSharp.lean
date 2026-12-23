module

public import NLW.Scalar.WindowMatrixError
public import NLW.Scalar.WindowMatrixIdentity

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp Gårding and the norm bound for the matrix Weyl action

The normalized windows retain the frozen matrix norm and diagonal positivity.
The Fourier kernel comparison transfers both bounds to the Weyl action, with
an explicit error proportional to the semiclassical scale.
-/

public section

noncomputable section

namespace NLW

open MeasureTheory WithLp
open scoped ComplexConjugate ComplexOrder FourierTransform InnerProductSpace

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The coefficient of the Weyl error, including the second frequency
derivative bound for the spatially constant matrix. -/
@[expose] def windowMatrixErrorCoefficient
    (A B : Fin 2 → Fin 2 → Space → ℝ) (B₀ : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A i j l) + (∫ l, B i j l) + B₀ i j)

section Action

variable {q : Fin 2 → Fin 2 → Space → Space → ℂ} {p : Space → Mat₂}
  {A : Fin 2 → Fin 2 → Space → ℝ} {A₀ : Fin 2 → Fin 2 → ℝ} {H : ℝ}
  (hq : ∀ i j, Measurable (Function.uncurry (q i j)))
  (hA : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖q i j l z‖ ≤ A i j l)
  (hAi : ∀ i j, Integrable (A i j))
  (hp : ∀ i j, Continuous (fun z ↦ p z i j))
  (hpA : ∀ i j z, ‖p z i j‖ ≤ A₀ i j)

private theorem measurable_scaled (H : ℝ) {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (scaledWeylAmplitude q H)) :=
  hq.comp (measurable_fst.prodMk (measurable_snd.const_smul H))

include hq hA hAi hp hpA in
/-- An integrable shift envelope and a bounded spatially constant part give
an L² Fourier output in each matrix row. -/
theorem memLp_windowMatrixWeylFourierRow (u : PairL²) (i : Fin 2) :
    MemLp (windowMatrixWeylFourierRow q p H u i) 2 V := by
  rw [windowMatrixWeylFourierRow]
  refine memLp_finsetSum' _ fun j _ ↦ ?_
  have hu : MemLp (⇑(𝓕 (u j) : L²)) 2 V := Lp.memLp _
  have hqj := memLp_weylFourierOp_of_norm_le (measurable_scaled H (hq i j))
    ((hA i j).mono fun l hl m ↦ hl (H • m)) (hAi i j) hu
  have hpj := memLp_weylFourierOp_of_norm_le (μ := Measure.dirac (0 : Space))
    (A := fun _ ↦ A₀ i j)
    (measurable_scaled H (q := fun _ z ↦ p z i j) ((hp i j).measurable.comp measurable_snd))
    (Filter.Eventually.of_forall fun _ m ↦ hpA i j (H • m))
    (integrable_dirac (by simp)) hu
  exact hqj.2.1.add hpj.2.1

/-- The physical Weyl action obtained by taking the inverse Fourier transform
of each L² output row, including the spatially constant multiplier. -/
def windowMatrixWeylAction (u : PairL²) : PairL² :=
  toLp 2 fun i ↦ 𝓕⁻ ((memLp_windowMatrixWeylFourierRow (H := H) hq hA hAi hp hpA u i).toLp _)

/-- The Weyl pairing puts the test in the conjugate-linear slot and the physical
Weyl action in the linear slot of the inner product. -/
theorem windowMatrixWeylPairing_eq_inner_action (u v : PairL²) :
    windowMatrixWeylPairing q p H u v = ⟪v, windowMatrixWeylAction (H := H) hq hA hAi hp hpA u⟫_ℂ := by
  rw [windowMatrixWeylAction]
  exact windowMatrixWeylPairing_eq_inner q p H u v _

private theorem weylFourierOp_ae_linear {μ : Measure Space} [SFinite μ]
    {k : Space → Space → ℂ} {D : Space → ℝ}
    (hk : Measurable (Function.uncurry k)) (hD : ∀ᵐ l ∂μ, ∀ m, ‖k l m‖ ≤ D l)
    (hDi : Integrable D μ) (a b : ℂ) (f g : L²) :
    ∀ᵐ ξ ∂V, weylFourierOp μ k (↑(a • f + b • g)) ξ =
      a * weylFourierOp μ k f ξ + b * weylFourierOp μ k g ξ := by
  have hf := (memLp_weylFourierOp_of_norm_le hk hD hDi (Lp.memLp f)).1
  have hg := (memLp_weylFourierOp_of_norm_le hk hD hDi (Lp.memLp g)).1
  have hlin : ∀ᵐ x ∂V, (a • f + b • g) x = a * f x + b * g x := by
    filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
      with x hadd ha hb
    rw [hadd, Pi.add_apply, ha, hb]
    rfl
  have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2) ((V).prod μ) V :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod V μ).quasiMeasurePreserving
  filter_upwards [hf, hg, Measure.ae_ae_of_ae_prod (hshift.ae hlin)] with ξ hfξ hgξ hξ
  simp only [weylFourierOp]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hfξ.const_mul a) (hgξ.const_mul b)]
  apply integral_congr_ae
  filter_upwards [hξ] with l hl
  change (a • f + b • g) (ξ - l) = a * f (ξ - l) + b * g (ξ - l) at hl
  rw [hl]
  ring

include hq hA hAi hp hpA in
private theorem windowMatrixWeylAction_linear (a b : ℂ) (u v : PairL²) :
    windowMatrixWeylAction (H := H) hq hA hAi hp hpA (a • u + b • v) =
      a • windowMatrixWeylAction (H := H) hq hA hAi hp hpA u +
        b • windowMatrixWeylAction (H := H) hq hA hAi hp hpA v := by
  let row (w : PairL²) (i : Fin 2) := windowMatrixWeylFourierRow q p H w i
  let mem (w : PairL²) := memLp_windowMatrixWeylFourierRow (H := H) hq hA hAi hp hpA w
  have hrows (i : Fin 2) : (mem (a • u + b • v) i).toLp (row (a • u + b • v) i) =
      a • (mem u i).toLp (row u i) + b • (mem v i).toLp (row v i) := by
    have hlin (j : Fin 2) := weylFourierOp_ae_linear (measurable_scaled H (hq i j))
      ((hA i j).mono fun l hl m ↦ hl (H • m)) (hAi i j) a b (𝓕 (u j)) (𝓕 (v j))
    have hlin₀ (j : Fin 2) := weylFourierOp_ae_linear (μ := Measure.dirac (0 : Space))
      (D := fun _ ↦ A₀ i j)
      (measurable_scaled H (q := fun _ z ↦ p z i j) ((hp i j).measurable.comp measurable_snd))
      (Filter.Eventually.of_forall fun _ m ↦ hpA i j (H • m))
      (integrable_dirac (by simp)) a b (𝓕 (u j)) (𝓕 (v j))
    apply Lp.ext
    filter_upwards [(mem (a • u + b • v) i).coeFn_toLp, (mem u i).coeFn_toLp,
      (mem v i).coeFn_toLp, Lp.coeFn_add (a • (mem u i).toLp _) (b • (mem v i).toLp _),
      Lp.coeFn_smul a ((mem u i).toLp _), Lp.coeFn_smul b ((mem v i).toLp _),
      ae_all_iff.2 hlin, ae_all_iff.2 hlin₀] with ξ hcomb hu hv hadd ha hb hd hzero
    rw [hcomb, hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, hu, hv]
    simp only [windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, FourierTransform.fourier_add, FourierTransform.fourier_smul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j, hzero j]; ring
  apply PiLp.ext
  intro i
  simp only [windowMatrixWeylAction, PiLp.add_apply, PiLp.smul_apply]
  change 𝓕⁻ ((mem (a • u + b • v) i).toLp (row (a • u + b • v) i)) =
    a • 𝓕⁻ ((mem u i).toLp (row u i)) + b • 𝓕⁻ ((mem v i).toLp (row v i))
  rw [hrows, FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul,
    FourierTransform.fourierInv_smul]

end Action

section Sharp

variable {q : Fin 2 → Fin 2 → Space → Space → ℂ} {p : Space → Mat₂}
  {A B : Fin 2 → Fin 2 → Space → ℝ} {A₀ B₀ : Fin 2 → Fin 2 → ℝ} {H M : ℝ}
  (hH : 0 < H)
  (hq : ∀ i j, Measurable (Function.uncurry (q i j)))
  (hreg : ∀ i j, ∀ᵐ l ∂V,
    Differentiable ℝ (q i j l) ∧ Differentiable ℝ (fderiv ℝ (q i j l)))
  (hA : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖q i j l z‖ ≤ A i j l)
  (hB : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖fderiv ℝ (fderiv ℝ (q i j l)) z‖ ≤ B i j l)
  (hAi : ∀ i j, Integrable (A i j))
  (hA₂ : ∀ i j, Integrable (fun l ↦ ‖l‖ ^ 2 * A i j l))
  (hBi : ∀ i j, Integrable (B i j))
  (hp : ∀ i j, Differentiable ℝ (fun z ↦ p z i j))
  (hp₂ : ∀ i j, Differentiable ℝ (fderiv ℝ (fun z ↦ p z i j)))
  (hpA : ∀ i j z, ‖p z i j‖ ≤ A₀ i j)
  (hpB : ∀ i j z, ‖fderiv ℝ (fderiv ℝ (fun z ↦ p z i j)) z‖ ≤ B₀ i j)
  (hM : 0 ≤ M)
  (hbound : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt H), ∀ᵐ x ∂V,
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (windowMatrixSymbol (fun i j l ↦ q i j l z) (p z) x)‖ ≤ M)

local notation "Q" => (fun z i j l ↦ q i j l z)
local notation "S" => (fun z i j ↦ integrable_windowMultiplier_slice (hq i j) (hAi i j) (hA i j) z)
local notation "C" => (windowMatrixErrorCoefficient A B B₀)

include hA hB hpB in
private theorem windowMatrixErrorCoefficient_nonneg : 0 ≤ C := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have ha : ∀ᵐ l ∂V, 0 ≤ ‖l‖ ^ 2 * A i j l :=
    (hA i j).mono fun l hl ↦ mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (hl 0))
  have hb : ∀ᵐ l ∂V, 0 ≤ B i j l :=
    (hB i j).mono fun l hl ↦ (norm_nonneg (fderiv ℝ (fderiv ℝ (q i j l)) 0)).trans (hl 0)
  have hc : 0 ≤ windowWeylErrorConstant := by
    unfold windowWeylErrorConstant
    positivity
  exact add_nonneg (add_nonneg (mul_nonneg hc (integral_nonneg_of_ae ha)) (integral_nonneg_of_ae hb))
    ((norm_nonneg (fderiv ℝ (fderiv ℝ (fun z ↦ p z i j)) 0)).trans (hpB i j 0))

include hreg in
private theorem aestronglyMeasurable_slices :
    ∀ i j, AEStronglyMeasurable (fun z ↦ (S z i j).toL1 (Q z i j))
      (windowCenterMeasure (Real.sqrt H)) :=
  aestronglyMeasurable_windowMatrixAmplitude_toL1 Q hq hAi hA
    (fun i j ↦ (hreg i j).mono fun _ hl ↦ hl.1.continuous) (Real.sqrt H)

local notation "F" => (windowMatrixForm (H := H) Q p S
  (aestronglyMeasurable_slices hq hreg hA hAi) (fun i j ↦ Continuous.aestronglyMeasurable (Differentiable.continuous (hp i j)))
  (Real.sqrt_pos.mpr hH) hM hbound)

include hpA in
private theorem compression_eq_conj_form (u v : PairL²) :
    windowMatrixCompressionPairing q p H u v = conj (F u v) := by
  rw [windowMatrixCompressionPairing_eq_sum]
  exact (conj_windowMatrixForm_swap_eq_fourierCompression Q p hq hAi hA
    (fun i j ↦ (hp i j).continuous) hpA hH hM
    (aestronglyMeasurable_slices hq hreg hA hAi) hbound v u).symm

include hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB in
private theorem norm_weyl_sub_compression_le (u v : PairL²) :
    ‖windowMatrixWeylPairing q p H u v - windowMatrixCompressionPairing q p H u v‖ ≤
      H * C * ‖u‖ * ‖v‖ :=
  (norm_windowMatrixWeylPairing_sub_windowMatrixCompressionPairing_le
    hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB u v).2

include hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB hM hbound in
/-- The Weyl pairing retains the frozen matrix norm bound up to the integrated
Fourier envelope error. This bound applies to general, possibly non-Hermitian symbols. -/
theorem norm_windowMatrixWeylPairing_le (u v : PairL²) :
    ‖windowMatrixWeylPairing q p H u v‖ ≤ (M + H * C) * ‖u‖ * ‖v‖ := by
  have hform : ‖F‖ ≤ M :=
    norm_windowMatrixForm_le Q p S (aestronglyMeasurable_slices hq hreg hA hAi)
      (fun i j ↦ Continuous.aestronglyMeasurable (Differentiable.continuous (hp i j))) (Real.sqrt_pos.mpr hH) hM hbound
  have hcomp : ‖windowMatrixCompressionPairing q p H u v‖ ≤ M * ‖u‖ * ‖v‖ := by
    rw [compression_eq_conj_form hH hq hreg hA hAi hp hpA hM hbound, Complex.norm_conj]
    exact (ContinuousLinearMap.le_opNorm₂ F u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hform (norm_nonneg _)) (norm_nonneg _))
  calc
    _ ≤ ‖windowMatrixWeylPairing q p H u v - windowMatrixCompressionPairing q p H u v‖ +
        ‖windowMatrixCompressionPairing q p H u v‖ := norm_le_norm_sub_add _ _
    _ ≤ H * C * ‖u‖ * ‖v‖ + M * ‖u‖ * ‖v‖ :=
      add_le_add (norm_weyl_sub_compression_le hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB u v) hcomp
    _ = _ := by ring

include hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB hM hbound in
/-- Sharp Gårding for a positive semidefinite frozen matrix. The real part of
the Weyl diagonal is bounded below by the negative Fourier envelope error. -/
theorem re_windowMatrixWeylPairing_diagonal_ge
    (hpos : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt H), ∀ᵐ x ∂V,
      (windowMatrixSymbol (Q z) (p z) x).PosSemidef) (u : PairL²) :
    -(H * C) * ‖u‖ ^ 2 ≤ (windowMatrixWeylPairing q p H u u).re := by
  have hf : 0 ≤ F u u :=
    windowMatrixForm_diagonal_nonneg Q p S (aestronglyMeasurable_slices hq hreg hA hAi)
      (fun i j ↦ Continuous.aestronglyMeasurable (Differentiable.continuous (hp i j))) (Real.sqrt_pos.mpr hH) hM hbound hpos u
  have hc : 0 ≤ (windowMatrixCompressionPairing q p H u u).re := by
    rw [compression_eq_conj_form hH hq hreg hA hAi hp hpA hM hbound, Complex.conj_re]
    exact (Complex.nonneg_iff.1 hf).1
  have he := norm_weyl_sub_compression_le hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB u u
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re] at hr
  calc
    -(H * C) * ‖u‖ ^ 2 = -(H * C * ‖u‖ * ‖u‖) := by ring
    _ ≤ (windowMatrixWeylPairing q p H u u).re -
        (windowMatrixCompressionPairing q p H u u).re := hr
    _ ≤ _ := sub_le_self _ hc

include hH hreg hB hA₂ hBi hp₂ hpB hM hbound in
/-- The physical matrix Weyl action obeys the frozen matrix norm bound with
the same first-order Fourier envelope error as the pairing. -/
theorem norm_windowMatrixWeylAction_le (u : PairL²) :
    ‖windowMatrixWeylAction (H := H) hq hA hAi (fun i j ↦ (hp i j).continuous) hpA u‖ ≤
      (M + H * C) * ‖u‖ := by
  let w := windowMatrixWeylAction (H := H) hq hA hAi (fun i j ↦ (hp i j).continuous) hpA u
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    exact mul_nonneg
      (add_nonneg hM (mul_nonneg hH.le (windowMatrixErrorCoefficient_nonneg hA hB hpB)))
      (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.2 hw)
    have hpair := norm_windowMatrixWeylPairing_le hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB
      hM hbound u w
    rw [windowMatrixWeylPairing_eq_inner_action hq hA hAi (fun i j ↦ (hp i j).continuous) hpA] at hpair
    change ‖⟪w, w⟫_ℂ‖ ≤ _ at hpair
    exact ((Complex.re_le_norm _).trans hpair).trans_eq' (by
      exact inner_self_eq_norm_mul_norm (𝕜 := ℂ) w)

include hH hreg hB hA₂ hBi hp₂ hpB hM hbound in
/-- The bounded physical Weyl operator on pairs of L² fields. -/
def windowMatrixWeylOperator : PairL² →L[ℂ] PairL² :=
  let W := windowMatrixWeylAction (H := H) hq hA hAi (fun i j ↦ (hp i j).continuous) hpA
  let hW := windowMatrixWeylAction_linear (H := H) hq hA hAi (fun i j ↦ (hp i j).continuous) hpA
  ({ toFun := W
     map_add' := fun u v ↦ by simpa only [one_smul] using hW 1 1 u v
     map_smul' := fun a u ↦ by
       simpa only [RingHom.id_apply, zero_smul, add_zero] using hW a 0 u u } :
    PairL² →ₗ[ℂ] PairL²).mkContinuous (M + H * C)
      (norm_windowMatrixWeylAction_le hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB hM hbound)

local notation "Wop" => (windowMatrixWeylOperator hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB hM hbound)

/-- The bounded Weyl operator applies the inverse-transformed Fourier rows to its input. -/
theorem windowMatrixWeylOperator_apply (u : PairL²) :
    Wop u = windowMatrixWeylAction (H := H) hq hA hAi (fun i j ↦ (hp i j).continuous) hpA u := by
  unfold windowMatrixWeylOperator
  rfl

/-- The matrix Weyl operator norm is bounded by the frozen symbol norm plus the
first-order Fourier envelope error. -/
theorem norm_windowMatrixWeylOperator_le : ‖Wop‖ ≤ M + H * C := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hM (mul_nonneg hH.le (windowMatrixErrorCoefficient_nonneg hA hB hpB)))
  intro u
  rw [windowMatrixWeylOperator_apply]
  exact norm_windowMatrixWeylAction_le hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB hM hbound u


/-- Sharp Gårding stated directly for the bounded physical Weyl operator. -/
theorem re_inner_windowMatrixWeylOperator_diagonal_ge
    (hpos : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt H), ∀ᵐ x ∂V,
      (windowMatrixSymbol (Q z) (p z) x).PosSemidef) (u : PairL²) :
    -(H * C) * ‖u‖ ^ 2 ≤ (⟪u, Wop u⟫_ℂ).re := by
  rw [windowMatrixWeylOperator_apply,
    ← windowMatrixWeylPairing_eq_inner_action hq hA hAi (fun i j ↦ (hp i j).continuous) hpA]
  exact re_windowMatrixWeylPairing_diagonal_ge hH hq hreg hA hB hAi hA₂ hBi hp hp₂ hpA hpB
    hM hbound hpos u

end Sharp

end NLW
