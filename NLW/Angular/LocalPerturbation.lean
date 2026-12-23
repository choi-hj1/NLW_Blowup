module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # Local second-order perturbations

The symmetric principal form paired against a vector-field multiplier reduces
to the derivative of its quadratic form and first-order terms. On a chart,
integration moves the derivative of the quadratic form onto the density.
-/

public section

open MeasureTheory Function
open scoped BigOperators ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The derivative of a scalar function along a variable vector field. -/
@[expose] noncomputable def localFieldDeriv (V : E → E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (V x)

/-- The commutator vector field, with the order corresponding to `Y (V f) - V (Y f)`. -/
@[expose] noncomputable def localFieldBracket (Y V : E → E) (x : E) : E :=
  fderiv ℝ V x (Y x) - fderiv ℝ Y x (V x)

/-- The bilinear contraction with a finite array of scalar coefficients. -/
@[expose] noncomputable def localTensorForm
    (e : ι → ι → E → ℝ) (u w : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, e i j x * u i x * w j x

/-- The commutator of two vector-field differentiations is first order. -/
theorem local_field_deriv_commutator {Y V : E → E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hY : DifferentiableAt ℝ Y x) (hV : DifferentiableAt ℝ V x) :
    localFieldDeriv Y (localFieldDeriv V f) x -
        localFieldDeriv V (localFieldDeriv Y f) x =
      localFieldDeriv (localFieldBracket Y V) f x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq (Y x) (V x)
  unfold localFieldDeriv localFieldBracket
  rw [fderiv_clm_apply hd hV, fderiv_clm_apply hd hY]
  simp [hs]

private theorem local_field_deriv_mul {V : E → E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    localFieldDeriv V (fun y ↦ f y * g y) x =
      localFieldDeriv V f x * g x + f x * localFieldDeriv V g x := by
  simp [localFieldDeriv, fderiv_fun_mul hf hg, mul_comm, add_comm]

private theorem local_field_deriv_sum {α : Type*} [Fintype α] {V : E → E} {u : α → E → ℝ}
    {x : E} (hu : ∀ i, DifferentiableAt ℝ (u i) x) :
    localFieldDeriv V (fun y ↦ ∑ i, u i y) x = ∑ i, localFieldDeriv V (u i) x := by
  unfold localFieldDeriv
  rw [fderiv_fun_sum (fun i _ ↦ hu i)]
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem local_tensor_form_swap {e : ι → ι → E → ℝ}
    (he : ∀ i j, e i j = e j i) (u w : ι → E → ℝ) (x : E) :
    localTensorForm e u w x = localTensorForm e w u x := by
  unfold localTensorForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he j i]
  ring

/-- The local symmetric-tensor cancellation in the proof of Lemma 5.6. The commutator remainder
involves only a first derivative of `f`. -/
theorem local_tensor_multiplier_cancellation {e : ι → ι → E → ℝ}
    {Y : ι → E → E} {V : E → E} {f : E → ℝ} {x : E}
    (hsym : ∀ i j, e i j = e j i) (he : ∀ i j, DifferentiableAt ℝ (e i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hY : ∀ i, DifferentiableAt ℝ (Y i) x)
    (hV : DifferentiableAt ℝ V x) :
    2 * localTensorForm e (fun i ↦ localFieldDeriv (Y i) f)
        (fun j ↦ localFieldDeriv (Y j) (localFieldDeriv V f)) x =
      localFieldDeriv V
        (localTensorForm e (fun i ↦ localFieldDeriv (Y i) f)
          (fun i ↦ localFieldDeriv (Y i) f)) x -
      localTensorForm (fun i j ↦ localFieldDeriv V (e i j))
        (fun i ↦ localFieldDeriv (Y i) f) (fun i ↦ localFieldDeriv (Y i) f) x +
      2 * localTensorForm e (fun i ↦ localFieldDeriv (Y i) f)
        (fun j ↦ localFieldDeriv (localFieldBracket (Y j) V) f) x := by
  let u := fun i ↦ localFieldDeriv (Y i) f
  have hu (i : ι) : DifferentiableAt ℝ (u i) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (hY i)
  have hprod (i j : ι) : DifferentiableAt ℝ (fun y ↦ e i j y * u i y * u j y) x :=
    ((he i j).mul (hu i)).mul (hu j)
  have hdiff :
      localFieldDeriv V (localTensorForm e u u) x =
        localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x +
          localTensorForm e (fun i ↦ localFieldDeriv V (u i)) u x +
          localTensorForm e u (fun i ↦ localFieldDeriv V (u i)) x := by
    unfold localTensorForm
    rw [local_field_deriv_sum (fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ hprod i j)]
    have hinner (i : ι) :
        localFieldDeriv V (fun y ↦ ∑ j, e i j y * u i y * u j y) x =
          ∑ j, (localFieldDeriv V (e i j) x * u i x * u j x +
            e i j x * localFieldDeriv V (u i) x * u j x +
            e i j x * u i x * localFieldDeriv V (u j) x) := by
      rw [local_field_deriv_sum (hprod i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [local_field_deriv_mul (f := fun y ↦ e i j y * u i y) ((he i j).mul (hu i)) (hu j),
        local_field_deriv_mul (he i j) (hu i), add_mul]
    simp only [hinner, Finset.sum_add_distrib]
  have hcomm (j : ι) :
      localFieldDeriv (Y j) (localFieldDeriv V f) x =
        localFieldDeriv V (u j) x + localFieldDeriv (localFieldBracket (Y j) V) f x :=
    eq_add_of_sub_eq' (local_field_deriv_commutator hf (hY j) hV)
  change 2 * localTensorForm e u _ x = localFieldDeriv V (localTensorForm e u u) x -
    localTensorForm _ u u x + 2 * localTensorForm e u _ x
  rw [hdiff, local_tensor_form_swap hsym (fun i ↦ localFieldDeriv V (u i)) u]
  simp only [localTensorForm, hcomm, mul_add, Finset.sum_add_distrib]
  ring

/-- The divergence of the density times the field `∑ k, v k • d k`, where
the directions `d k` are constant. -/
@[expose] noncomputable def localDensityDivergence
    (ρ : E → ℝ) (d : κ → E) (v : κ → E → ℝ) (x : E) : ℝ :=
  ∑ k, fderiv ℝ (fun y ↦ ρ y * v k y) x (d k)

private theorem contDiff_local_field_deriv {V : E → E} {f : E → ℝ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (localFieldDeriv V f) :=
  (hf.fderiv_right (by norm_num)).clm_apply hV

private theorem continuous_local_field_deriv {V : E → E} {f : E → ℝ}
    (hV : Continuous V) (hf : ContDiff ℝ 1 f) :
    Continuous (localFieldDeriv V f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply hV

private theorem local_field_deriv_eq_zero_off_tsupport {V : E → E} {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : localFieldDeriv V f x = 0 := by
  rw [localFieldDeriv, fderiv_of_notMem_tsupport ℝ hx]
  rfl

private theorem contDiff_local_tensor_form {e : ι → ι → E → ℝ} {u w : ι → E → ℝ}
    (he : ∀ i j, ContDiff ℝ 1 (e i j))
    (hu : ∀ i, ContDiff ℝ 1 (u i)) (hw : ∀ i, ContDiff ℝ 1 (w i)) :
    ContDiff ℝ 1 (localTensorForm e u w) :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((he i j).mul (hu i)).mul (hw j)

omit [NormedSpace ℝ E] in
private theorem continuous_local_tensor_form {e : ι → ι → E → ℝ} {u w : ι → E → ℝ}
    (he : ∀ i j, Continuous (e i j)) (hu : ∀ i, Continuous (u i)) (hw : ∀ i, Continuous (w i)) :
    Continuous (localTensorForm e u w) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((he i j).mul (hu i)).mul (hw j)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem local_tensor_form_eq_zero {e : ι → ι → E → ℝ} {u w : ι → E → ℝ}
    {x : E} (hu : ∀ i, u i x = 0) : localTensorForm e u w x = 0 := by
  simp [localTensorForm, hu]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem abs_local_tensor_form_le {e : ι → ι → E → ℝ} {u w : ι → E → ℝ}
    {x : E} {B : ℝ} (he : ∀ i j, |e i j x| ≤ B) :
    |localTensorForm e u w x| ≤ B * (∑ i, |u i x|) * (∑ j, |w j x|) := by
  unfold localTensorForm
  calc
    _ ≤ ∑ i, ∑ j, |e i j x * u i x * w j x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, B * |u i x| * |w j x| := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he i j) (abs_nonneg _))
        (abs_nonneg _)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

/-- A frame expansion of a commutator gives a pointwise bound in terms of
first derivatives in the frame, even when the frame is redundant. -/
theorem abs_local_field_deriv_le_of_frame {Y : ι → E → E} {W : E → E}
    {f : E → ℝ} {x : E} {c : ι → ℝ} {B : ℝ}
    (hW : W x = ∑ k, c k • Y k x) (hc : ∀ k, |c k| ≤ B) :
    |localFieldDeriv W f x| ≤ B * ∑ k, |localFieldDeriv (Y k) f x| := by
  simp only [localFieldDeriv, hW, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Weighted integration by parts along a variable field expressed in
constant chart directions. Compact support of the test removes the boundary term. -/
theorem integral_local_field_deriv_eq_neg_density_divergence
    {ρ q : E → ℝ} {d : κ → E} {v : κ → E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hq : ContDiff ℝ 1 q) (hq₀ : HasCompactSupport q) :
    (∫ x, ρ x * localFieldDeriv (fun y ↦ ∑ k, v k y • d k) q x ∂μ) =
      -∫ x, localDensityDivergence ρ d v x * q x ∂μ := by
  have hleft (k : κ) : Integrable (fun x ↦ (ρ x * v k x) * fderiv ℝ q x (d k)) μ :=
    ((hρ.continuous.mul (hv k).continuous).mul
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hq₀.fderiv_apply ℝ (d k)).mul_left
  have hright (k : κ) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ ρ y * v k y) x (d k) * q x) μ :=
    (((((hρ.mul (hv k)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
      hq.continuous).integrable_of_hasCompactSupport hq₀.mul_left
  have hparts (k : κ) :
      (∫ x, (ρ x * v k x) * fderiv ℝ q x (d k) ∂μ) =
        -∫ x, fderiv ℝ (fun y ↦ ρ y * v k y) x (d k) * q x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright k) (hleft k)
      (((hρ.continuous.mul (hv k).continuous).mul hq.continuous).integrable_of_hasCompactSupport
        hq₀.mul_left)
      (fun x _ ↦ (hρ.mul (hv k)).differentiable one_ne_zero x)
      (fun x _ ↦ hq.differentiable one_ne_zero x)
  calc
    _ = ∫ x, ∑ k, (ρ x * v k x) * fderiv ℝ q x (d k) ∂μ := by
      congr 1
      funext x
      simp only [localFieldDeriv, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ k, ∫ x, (ρ x * v k x) * fderiv ℝ q x (d k) ∂μ :=
      integral_finsetSum _ (fun k _ ↦ hleft k)
    _ = -(∑ k, ∫ x, fderiv ℝ (fun y ↦ ρ y * v k y) x (d k) * q x ∂μ) := by
      simp only [hparts, Finset.sum_neg_distrib]
    _ = _ := by rw [← integral_finsetSum _ (fun k _ ↦ hright k)]; simp [localDensityDivergence, Finset.sum_mul]

/-- The integrated symmetric-tensor identity. The right side contains the
density divergence, the directional derivative of the coefficients, and the
first-order commutator. -/
theorem integral_local_tensor_multiplier_eq {e : ι → ι → E → ℝ} {Y : ι → E → E}
    {ρ f : E → ℝ} {d : κ → E} {v : κ → E → ℝ}
    (hsym : ∀ i j, e i j = e j i) (he : ∀ i j, ContDiff ℝ 1 (e i j))
    (hY : ∀ i, ContDiff ℝ 1 (Y i)) (hρ : ContDiff ℝ 1 ρ) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hf : ContDiff ℝ 2 f) (hf₀ : HasCompactSupport f) :
    let V := fun x ↦ ∑ k, v k x • d k
    let u := fun i ↦ localFieldDeriv (Y i) f
    2 * (∫ x, ρ x * localTensorForm e u
        (fun j ↦ localFieldDeriv (Y j) (localFieldDeriv V f)) x ∂μ) =
      ∫ x, -(localDensityDivergence ρ d v x * localTensorForm e u u x) -
        ρ x * localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x +
        2 * ρ x * localTensorForm e u (fun j ↦ localFieldDeriv (localFieldBracket (Y j) V) f) x ∂μ := by
  dsimp only
  simp only [sub_eq_add_neg, add_assoc]
  let V := fun x ↦ ∑ k, v k x • d k
  let u := fun i ↦ localFieldDeriv (Y i) f
  let q := localTensorForm e u u
  let p := localTensorForm e u (fun j ↦ localFieldDeriv (Y j) (localFieldDeriv V f))
  let r := fun x ↦ -(ρ x * localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x) +
    2 * ρ x * localTensorForm e u (fun j ↦ localFieldDeriv (localFieldBracket (Y j) V) f) x
  change 2 * (∫ x, ρ x * p x ∂μ) =
    ∫ x, -(localDensityDivergence ρ d v x * q x) + r x ∂μ
  have hV : ContDiff ℝ 1 V := ContDiff.sum fun k _ ↦ (hv k).smul contDiff_const
  have hu (i : ι) : ContDiff ℝ 1 (u i) := contDiff_local_field_deriv (hY i) hf
  have hq : ContDiff ℝ 1 q := contDiff_local_tensor_form he hu hu
  have hu₀ {x : E} (hx : x ∉ tsupport f) (i : ι) : u i x = 0 :=
    local_field_deriv_eq_zero_off_tsupport hx
  have hq₀ : HasCompactSupport q := hf₀.mono' fun x hx ↦ by
    by_contra hn
    exact hx (local_tensor_form_eq_zero (hu₀ hn))
  have hp : Continuous p := continuous_local_tensor_form (fun i j ↦ (he i j).continuous)
    (fun i ↦ (hu i).continuous) (fun j ↦
      continuous_local_field_deriv (hY j).continuous (contDiff_local_field_deriv hV hf))
  have hp₀ : HasCompactSupport p := hf₀.mono' fun x hx ↦ by
    by_contra hn
    exact hx (local_tensor_form_eq_zero (hu₀ hn))
  have hip : Integrable (fun x ↦ ρ x * p x) μ :=
    (hρ.continuous.mul hp).integrable_of_hasCompactSupport hp₀.mul_left
  have hiV : Integrable (fun x ↦ ρ x * localFieldDeriv V q x) μ :=
    (hρ.continuous.mul (continuous_local_field_deriv hV.continuous hq))
      |>.integrable_of_hasCompactSupport (hq₀.mono' fun x hx ↦ by
        by_contra hn
        apply hx
        change ρ x * localFieldDeriv V q x = 0
        rw [local_field_deriv_eq_zero_off_tsupport hn, mul_zero])
  have hid : Integrable (fun x ↦ -(localDensityDivergence ρ d v x * q x)) μ := by
    apply Integrable.neg
    refine (Continuous.mul ?_ hq.continuous).integrable_of_hasCompactSupport hq₀.mul_left
    exact continuous_finsetSum _ fun k _ ↦
      ((hρ.mul (hv k)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpoint (x : E) : 2 * (ρ x * p x) = ρ x * localFieldDeriv V q x + r x := by
    have h := local_tensor_multiplier_cancellation hsym
      (fun i j ↦ (he i j).differentiable one_ne_zero x) (hf.contDiffAt (x := x))
      (fun i ↦ (hY i).differentiable one_ne_zero x) (hV.differentiable one_ne_zero x)
    calc
      _ = ρ x * (2 * p x) := by ring
      _ = _ := by
        dsimp only [p, q, r, u]
        rw [h]
        ring
  have hir : Integrable r μ := by
    convert (hip.const_mul 2).sub hiV using 1
    funext x
    exact (eq_sub_of_add_eq' (hpoint x).symm)
  calc
    _ = ∫ x, 2 * (ρ x * p x) ∂μ := (integral_const_mul 2 _).symm
    _ = ∫ x, ρ x * localFieldDeriv V q x + r x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ x, ρ x * localFieldDeriv V q x ∂μ) + ∫ x, r x ∂μ := integral_add hiV hir
    _ = _ := by
      rw [integral_local_field_deriv_eq_neg_density_divergence hρ hv hq hq₀,
        ← integral_neg, ← integral_add hid hir]

/-- A quantitative local perturbation estimate after the first integration
by parts. Entrywise bounds on the tensor and its multiplier derivative,
a relative bound on the density divergence, and bounded frame coefficients
for the brackets give the displayed constant times the weighted first-order energy. -/
theorem abs_integral_local_tensor_multiplier_le {e : ι → ι → E → ℝ} {Y : ι → E → E}
    {ρ f : E → ℝ} {d : κ → E} {v : κ → E → ℝ} {c : ι → ι → E → ℝ}
    {B A D C : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hsym : ∀ i j, e i j = e j i) (he : ∀ i j, ContDiff ℝ 1 (e i j))
    (hY : ∀ i, ContDiff ℝ 1 (Y i)) (hρ : ContDiff ℝ 1 ρ) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hf : ContDiff ℝ 2 f) (hf₀ : HasCompactSupport f) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (heB : ∀ i j x, |e i j x| ≤ B)
    (heA : ∀ i j x, |localFieldDeriv (fun y ↦ ∑ k, v k y • d k) (e i j) x| ≤ A)
    (hdiv : ∀ x, |localDensityDivergence ρ d v x| ≤ D * ρ x)
    (hframe : ∀ j x, localFieldBracket (Y j) (fun y ↦ ∑ k, v k y • d k) x =
      ∑ k, c j k x • Y k x)
    (hc : ∀ j k x, |c j k x| ≤ C) :
    let V := fun x ↦ ∑ k, v k x • d k
    let u := fun i ↦ localFieldDeriv (Y i) f
    2 * |∫ x, ρ x * localTensorForm e u
      (fun j ↦ localFieldDeriv (Y j) (localFieldDeriv V f)) x ∂μ| ≤
      ((D * B + A + 2 * B * C * Fintype.card ι) * Fintype.card ι) *
        ∫ x, ρ x * ∑ i, (u i x) ^ 2 ∂μ := by
  dsimp only
  let V := fun x ↦ ∑ k, v k x • d k
  let u := fun i ↦ localFieldDeriv (Y i) f
  let b := fun j ↦ localFieldDeriv (localFieldBracket (Y j) V) f
  let n : ℝ := Fintype.card ι
  let K := D * B + A + 2 * B * C * n
  let G := fun x ↦ ρ x * ∑ i, (u i x) ^ 2
  let R := fun x ↦ -(localDensityDivergence ρ d v x * localTensorForm e u u x) -
    ρ x * localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x +
    2 * ρ x * localTensorForm e u b x
  change 2 * |∫ x, ρ x * localTensorForm e u
    (fun j ↦ localFieldDeriv (Y j) (localFieldDeriv V f)) x ∂μ| ≤ (K * n) * ∫ x, G x ∂μ
  rw [← abs_of_nonneg (zero_le_two (α := ℝ)), ← abs_mul,
    integral_local_tensor_multiplier_eq hsym he hY hρ hv hf hf₀]
  change |∫ x, R x ∂μ| ≤ (K * n) * ∫ x, G x ∂μ
  have hV : ContDiff ℝ 1 V := ContDiff.sum fun k _ ↦ (hv k).smul contDiff_const
  have hu (i : ι) : Continuous (u i) := (contDiff_local_field_deriv (hY i) hf).continuous
  have hb (j : ι) : Continuous (b j) := by
    refine continuous_local_field_deriv ?_ (hf.of_le (by norm_num))
    exact (((hV.continuous_fderiv one_ne_zero).clm_apply (hY j).continuous).sub
      (((hY j).continuous_fderiv one_ne_zero).clm_apply hV.continuous))
  have hdc : Continuous (localDensityDivergence ρ d v) :=
    continuous_finsetSum _ fun k _ ↦
      ((hρ.mul (hv k)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hRc : Continuous R := by
    have ht := continuous_local_tensor_form (fun i j ↦ (he i j).continuous) hu hu
    have ht' := continuous_local_tensor_form
      (fun i j ↦ continuous_local_field_deriv hV.continuous (he i j)) hu hu
    have htb := continuous_local_tensor_form (fun i j ↦ (he i j).continuous) hu hb
    exact ((hdc.mul ht).neg.sub (hρ.continuous.mul ht')).add
      ((continuous_const.mul hρ.continuous).mul htb)
  have hGi : Integrable G μ := by
    refine (hρ.continuous.mul (continuous_finsetSum _ fun i _ ↦ (hu i).pow 2))
      |>.integrable_of_hasCompactSupport (hf₀.mono' ?_)
    intro x hx
    by_contra hn
    apply hx
    change ρ x * (∑ i, (u i x) ^ 2) = 0
    have hzero (i : ι) : u i x = 0 := local_field_deriv_eq_zero_off_tsupport hn
    simp [hzero]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hK : 0 ≤ K := by
    exact add_nonneg (add_nonneg (mul_nonneg hD hB) hA)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hB) hC) hn)
  have hpoint (x : E) : |R x| ≤ (K * n) * G x := by
    let s := ∑ i, |u i x|
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs₂ : s ^ 2 ≤ n * ∑ i, (u i x) ^ 2 := by
      simpa [s, n, sq_abs] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |u i x|))
    have hbs : ∑ j, |b j x| ≤ n * (C * s) := by
      calc
        _ ≤ ∑ _ : ι, C * s :=
          Finset.sum_le_sum fun j _ ↦ abs_local_field_deriv_le_of_frame (hframe j x)
            (fun k ↦ hc j k x)
        _ = _ := by simp [n, nsmul_eq_mul]
    have ht : |localTensorForm e u u x| ≤ B * s * s :=
      abs_local_tensor_form_le (fun i j ↦ heB i j x)
    have ht' : |localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x| ≤ A * s * s :=
      abs_local_tensor_form_le (fun i j ↦ heA i j x)
    have htb : |localTensorForm e u b x| ≤ B * s * (n * (C * s)) :=
      (abs_local_tensor_form_le (fun i j ↦ heB i j x)).trans
        (mul_le_mul_of_nonneg_left hbs (mul_nonneg hB hs))
    have h₁ : |localDensityDivergence ρ d v x * localTensorForm e u u x| ≤
        (D * ρ x) * (B * s * s) := by
      rw [abs_mul]
      exact mul_le_mul (hdiv x) ht (abs_nonneg _) (mul_nonneg hD (hρ_nonneg x))
    have h₂ : |ρ x * localTensorForm (fun i j ↦ localFieldDeriv V (e i j)) u u x| ≤
        ρ x * (A * s * s) := by
      rw [abs_mul, abs_of_nonneg (hρ_nonneg x)]
      exact mul_le_mul_of_nonneg_left ht' (hρ_nonneg x)
    have h₃ : |2 * ρ x * localTensorForm e u b x| ≤ 2 * ρ x * (B * s * (n * (C * s))) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hρ_nonneg x))]
      exact mul_le_mul_of_nonneg_left htb (mul_nonneg zero_le_two (hρ_nonneg x))
    calc
      _ ≤ (D * ρ x) * (B * s * s) + ρ x * (A * s * s) +
          2 * ρ x * (B * s * (n * (C * s))) := by
        unfold R
        refine (abs_add_le ..).trans (add_le_add ?_ h₃)
        rw [sub_eq_add_neg]
        exact (abs_add_le ..).trans (by simpa only [abs_neg] using add_le_add h₁ h₂)
      _ = (K * ρ x) * s ^ 2 := by dsimp only [K]; ring
      _ ≤ (K * ρ x) * (n * ∑ i, (u i x) ^ 2) :=
        mul_le_mul_of_nonneg_left hs₂ (mul_nonneg hK (hρ_nonneg x))
      _ = _ := by dsimp only [G]; ring
  have hbound := hGi.const_mul (K * n)
  have hRi : Integrable R μ := hbound.mono' hRc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpoint x)
  calc
    _ ≤ ∫ x, |R x| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) R)
    _ ≤ ∫ x, (K * n) * G x ∂μ := integral_mono hRi.abs hbound hpoint
    _ = _ := integral_const_mul _ _

end NLW
