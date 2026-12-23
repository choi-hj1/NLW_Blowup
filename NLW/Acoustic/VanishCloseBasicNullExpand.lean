module

public import NLW.Acoustic.VanishCloseBasicNullCoefficients
public import NLW.Acoustic.VanishCloseBasicNullWord

import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The adjoint operator in partial derivatives

(8.1): `𝓛_c^* = (D + c)² + M + V` with `D = ∂_t + ∑ B_i ∂_i + (div B) / 2` and `M = -∑ ∂_i (g_{ij}
∂_j)`. Here it is written as `∂_t²`, plus the potential, plus a sum over the derivatives of order at
most two with at most one time derivative. The constants of the coefficients are separated: the
remaining parts vanish where `B = 0` and `g` is the identity.

* `basicNullDerivative`: the derivatives, with the index set `BasicNullIndex`.
* `basicNullConstant`, `basicNullCoefficient`: the coefficients.
* `scalarShiftedOperator_eq_sum`: the formula.
* `basicNullUniform_coefficient`: the coefficients of a uniform family are uniform.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- The index of a derivative: the function, its time derivative and its spatial derivatives, and the spatial
derivatives of its time derivative and of its spatial derivatives. -/
abbrev BasicNullIndex : Type := Option (Option (Fin 3)) ⊕ Fin 3 × Option (Fin 3)

/-- The derivative of a test with a given index. -/
@[expose] def basicNullDerivative : BasicNullIndex → (CT → ℂ) → CT → ℂ
  | .inl none, v => v
  | .inl (some none), v => scalarTimeDeriv v
  | .inl (some (some j)), v => scalarSpatialDeriv j v
  | .inr (i, none), v => scalarSpatialDeriv i (scalarTimeDeriv v)
  | .inr (i, some j), v => scalarSpatialDeriv i (scalarSpatialDeriv j v)

/-- The constant part of a coefficient. -/
@[expose] def basicNullConstant (c : ℝ) : BasicNullIndex → ℝ
  | .inl none => c ^ 2
  | .inl (some none) => 2 * c
  | .inl (some (some _)) => 0
  | .inr (_, none) => 0
  | .inr (i, some j) => if i = j then -1 else 0

/-- Half of the divergence of the drift. -/
@[expose] def basicNullDivergence (B : Fin 3 → CT → ℝ) (x : CT) : ℝ :=
  1 / 2 * ∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)

/-- The part of a coefficient which vanishes where the drift vanishes and the metric is the identity. The metric is
`1 + γ`. -/
@[expose] def basicNullCoefficient (B : Fin 3 → CT → ℝ) (γ : Fin 3 → Fin 3 → CT → ℝ) (c : ℝ) :
    BasicNullIndex → CT → ℝ
  | .inl none => fun x ↦ fderiv ℝ (basicNullDivergence B) x (1, 0) +
      ∑ i, B i x * fderiv ℝ (basicNullDivergence B) x (scalarSpatialDirection i) +
        basicNullDivergence B x * basicNullDivergence B x + 2 * c * basicNullDivergence B x
  | .inl (some none) => fun x ↦ 2 * basicNullDivergence B x
  | .inl (some (some j)) => fun x ↦ fderiv ℝ (B j) x (1, 0) +
      ∑ i, B i x * fderiv ℝ (B j) x (scalarSpatialDirection i) + 2 * (basicNullDivergence B x * B j x) +
        2 * c * B j x + -1 * ∑ i, fderiv ℝ (γ i j) x (scalarSpatialDirection i)
  | .inr (i, none) => fun x ↦ 2 * B i x
  | .inr (i, some j) => fun x ↦ B i x * B j x + -1 * γ i j x

/-- The derivative of a product of a real coefficient and a complex function. -/
private theorem fderiv_coefficient_mul {a : CT → ℝ} {u : CT → ℂ} {x : CT} (ha : DifferentiableAt ℝ a x)
    (hu : DifferentiableAt ℝ u x) (d : CT) :
    fderiv ℝ (fun y ↦ (a y : ℂ) * u y) x d = (fderiv ℝ a x d : ℝ) * u x + (a x : ℂ) * fderiv ℝ u x d := by
  have h₁ : HasFDerivAt (fun y ↦ a y • u y) _ x := ha.hasFDerivAt.smul hu.hasFDerivAt
  rw [show (fun y ↦ (a y : ℂ) * u y) = fun y ↦ a y • u y from funext fun y ↦ (Complex.real_smul).symm, h₁.fderiv]
  simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  ring

/-- The transport as a sum of derivatives. -/
private theorem transport_eq {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i)) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) :
    scalarTransport B u = fun x ↦ scalarTimeDeriv u x + ∑ i, (B i x : ℂ) * scalarSpatialDeriv i u x +
      (basicNullDivergence B x : ℂ) * u x := by
  funext x
  rw [scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp only [Complex.real_smul, scalarTimeDeriv, scalarSpatialDeriv, basicNullDivergence, div_eq_inv_mul, mul_one]

private theorem time_spatial_comm {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (x : CT) (d e : CT) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y d) x e = fderiv ℝ (fun y ↦ fderiv ℝ u y e) x d := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have h (d : CT) : HasFDerivAt (fun y ↦ fderiv ℝ u y d) _ x := hd.hasFDerivAt.clm_apply (hasFDerivAt_const d x)
  rw [(h d).fderiv, (h e).fderiv]
  simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d

theorem contDiff_basicNullDivergence {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    ContDiff ℝ ∞ (basicNullDivergence B) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ ((hB i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- A directional derivative of the shifted transport. -/
private theorem fderiv_shifted {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i)) {v : CT → ℂ}
    (hv : ContDiff ℝ ∞ v) (c : ℝ) (x d : CT) :
    fderiv ℝ (fun y ↦ scalarTimeDeriv v y + ∑ j, (B j y : ℂ) * scalarSpatialDeriv j v y +
        (basicNullDivergence B y : ℂ) * v y + (c : ℂ) * v y) x d =
      fderiv ℝ (scalarTimeDeriv v) x d + ∑ j, ((fderiv ℝ (B j) x d : ℝ) * scalarSpatialDeriv j v x +
        (B j x : ℂ) * fderiv ℝ (scalarSpatialDeriv j v) x d) +
          ((fderiv ℝ (basicNullDivergence B) x d : ℝ) * v x + (basicNullDivergence B x : ℂ) * fderiv ℝ v x d) +
            (c : ℂ) * fderiv ℝ v x d := by
  have hdv : DifferentiableAt ℝ v x := hv.differentiable (by simp) x
  have h₀ : DifferentiableAt ℝ (scalarTimeDeriv v) x := (basicNull_smooth_time hv).differentiable (by simp) x
  have hj (j : Fin 3) : DifferentiableAt ℝ (scalarSpatialDeriv j v) x :=
    (basicNull_smooth_spatial hv j).differentiable (by simp) x
  have hb (j : Fin 3) : DifferentiableAt ℝ (B j) x := (hB j).differentiable (by simp) x
  have hβ : DifferentiableAt ℝ (basicNullDivergence B) x :=
    (contDiff_basicNullDivergence hB).differentiable (by simp) x
  have hof {a : CT → ℝ} (ha : DifferentiableAt ℝ a x) : DifferentiableAt ℝ (fun y ↦ (a y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ha
  have h₁ (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ (B j y : ℂ) * scalarSpatialDeriv j v y) x :=
    (hof (hb j)).mul (hj j)
  have h₂ : DifferentiableAt ℝ (fun y ↦ (basicNullDivergence B y : ℂ) * v y) x := (hof hβ).mul hdv
  have h₃ : DifferentiableAt ℝ (fun y ↦ ∑ j, (B j y : ℂ) * scalarSpatialDeriv j v y) x :=
    DifferentiableAt.fun_sum fun j _ ↦ h₁ j
  rw [fderiv_fun_add ((h₀.fun_add h₃).fun_add h₂) (hdv.const_mul _), fderiv_fun_add (h₀.fun_add h₃) h₂,
    fderiv_fun_add h₀ h₃, fderiv_fun_sum fun j _ ↦ h₁ j, fderiv_const_mul hdv]
  simp only [add_apply, _root_.smul_apply, smul_eq_mul, fderiv_coefficient_mul hβ hdv]
  rw [show (∑ j, fderiv ℝ (fun y ↦ (B j y : ℂ) * scalarSpatialDeriv j v y) x) d =
    ∑ j, fderiv ℝ (fun y ↦ (B j y : ℂ) * scalarSpatialDeriv j v y) x d by simp]
  simp only [fderiv_coefficient_mul (hb _) (hj _)]

/-- The principal part in partial derivatives. -/
private theorem divergence_eq {g : Fin 3 → Fin 3 → CT → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) {v : CT → ℂ}
    (hv : ContDiff ℝ ∞ v) (x : CT) :
    scalarDivergenceOperator g v x = -∑ i, ∑ j, ((fderiv ℝ (g i j) x (scalarSpatialDirection i) : ℝ) *
      scalarSpatialDeriv j v x + (g i j x : ℂ) * scalarSpatialDeriv i (scalarSpatialDeriv j v) x) := by
  have hj (j : Fin 3) : DifferentiableAt ℝ (scalarSpatialDeriv j v) x :=
    (basicNull_smooth_spatial hv j).differentiable (by simp) x
  have hgd (i j : Fin 3) : DifferentiableAt ℝ (g i j) x := (hg i j).differentiable (by simp) x
  have h₁ (i j : Fin 3) : DifferentiableAt ℝ (fun y ↦ (g i j y : ℂ) * scalarSpatialDeriv j v y) x :=
    (Complex.ofRealCLM.differentiableAt.comp x (hgd i j)).mul (hj j)
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (∑ j, g i j • fun y ↦ fderiv ℝ v y (scalarSpatialDirection j)) =
      fun y ↦ ∑ j, (g i j y : ℂ) * scalarSpatialDeriv j v y := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply', Complex.real_smul, scalarSpatialDeriv]
  rw [he, fderiv_fun_sum fun j _ ↦ h₁ i j]
  rw [show (∑ j, fderiv ℝ (fun y ↦ (g i j y : ℂ) * scalarSpatialDeriv j v y) x) (scalarSpatialDirection i) =
    ∑ j, fderiv ℝ (fun y ↦ (g i j y : ℂ) * scalarSpatialDeriv j v y) x (scalarSpatialDirection i) by simp]
  exact Finset.sum_congr rfl fun j _ ↦ fderiv_coefficient_mul (hgd i j) (hj j) _

/-- (8.1): the operator `𝓛_c^*` in partial derivatives. -/
theorem scalarShiftedOperator_eq_sum {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {g γ : Fin 3 → Fin 3 → CT → ℝ} (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j))
    (hg : ∀ i j x, g i j x = (if i = j then 1 else 0) + γ i j x) (V : CT → ℝ) (c : ℝ) {v : CT → ℂ}
    (hv : ContDiff ℝ ∞ v) (x : CT) :
    scalarShiftedOperator B g V c v x = scalarTimeDeriv (scalarTimeDeriv v) x +
      ∑ α, ((basicNullConstant c α + basicNullCoefficient B γ c α x : ℝ) : ℂ) * basicNullDerivative α v x +
        (V x : ℂ) * v x := by
  let p (y : CT) : ℂ := scalarTimeDeriv v y + ∑ j, (B j y : ℂ) * scalarSpatialDeriv j v y +
    (basicNullDivergence B y : ℂ) * v y + (c : ℂ) * v y
  have hp : ContDiff ℝ ∞ p := by
    have hof {a : CT → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ fun y ↦ (a y : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ha
    exact (((basicNull_smooth_time hv).add (ContDiff.sum fun j _ ↦
      (hof (hB j)).mul (basicNull_smooth_spatial hv j))).add
        ((hof (contDiff_basicNullDivergence hB)).mul hv)).add (contDiff_const.mul hv)
  have hA : scalarTransport B v + c • v = p := by
    rw [transport_eq hB hv]
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, p]
  have hg' : g = fun i j x ↦ (if i = j then 1 else 0) + γ i j x := by
    funext i j x
    exact hg i j x
  have hgs (i j : Fin 3) : ContDiff ℝ ∞ (g i j) := by
    rw [hg']
    exact contDiff_const.add (hγ i j)
  have hgd (i j : Fin 3) (d : CT) : fderiv ℝ (g i j) x d = fderiv ℝ (γ i j) x d := by
    rw [hg']
    exact congrArg (fun L : CT →L[ℝ] ℝ ↦ L d) (fderiv_const_add _)
  have ht (j : Fin 3) : fderiv ℝ (scalarSpatialDeriv j v) x (1, 0) = scalarSpatialDeriv j (scalarTimeDeriv v) x :=
    time_spatial_comm hv x (scalarSpatialDirection j) (1, 0)
  have hop : scalarShiftedOperator B g V c v x =
      scalarTransport B p x + (c : ℂ) * p x + scalarDivergenceOperator g v x + (V x : ℂ) * v x := by
    unfold scalarShiftedOperator
    simp only [hA, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Complex.real_smul]
  rw [hop, transport_eq hB hp, divergence_eq hgs hv]
  simp only [scalarTimeDeriv.eq_1 p, scalarSpatialDeriv.eq_1 _ p, p, fderiv_shifted hB hv, hgd, ht]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, basicNullDerivative,
    basicNullConstant, basicNullCoefficient, hg, Fin.sum_univ_three]
  push_cast
  simp only [Fin.isValue, scalarTimeDeriv, scalarSpatialDeriv]
  ring

/-- The coefficients of a family with uniform drift and metric are uniform. -/
theorem basicNullUniform_coefficient {ι : Type*} {K : Set Space} (hK : IsClosed K) {B : ι → Fin 3 → CT → ℝ}
    {γ : ι → Fin 3 → Fin 3 → CT → ℝ} (hB : ∀ j, basicNullUniform K 14 fun i ↦ B i j)
    (hγ : ∀ j k, basicNullUniform K 13 fun i ↦ γ i j k) (c : ℝ) (α : BasicNullIndex) :
    basicNullUniform K 12 fun i ↦ basicNullCoefficient (B i) (γ i) c α := by
  have hβ : basicNullUniform K 13 fun i ↦ basicNullDivergence (B i) :=
    (basicNullUniform.sum Finset.univ fun j ↦ (hB j).fderiv_apply hK (scalarSpatialDirection j)).const_mul _
  have hβ' := hβ.mono (by norm_num : 12 ≤ 13)
  have hB' (j : Fin 3) := (hB j).mono (by norm_num : 12 ≤ 14)
  have hd (j : Fin 3) (e : CT) := ((hB j).mono (by norm_num : 13 ≤ 14)).fderiv_apply hK e
  match α with
  | .inl none =>
    have h₁ := basicNullUniform.sum Finset.univ fun j ↦ (hB' j).mul (hβ.fderiv_apply hK (scalarSpatialDirection j))
    exact (((hβ.fderiv_apply hK (1, 0)).add h₁).add (hβ'.mul hβ')).add (hβ'.const_mul (2 * c))
  | .inl (some none) => exact hβ'.const_mul 2
  | .inl (some (some j)) =>
    have h₁ := basicNullUniform.sum Finset.univ fun k ↦ (hB' k).mul (hd j (scalarSpatialDirection k))
    have h₂ := basicNullUniform.sum Finset.univ fun k ↦ (hγ k j).fderiv_apply hK (scalarSpatialDirection k)
    exact ((((hd j (1, 0)).add h₁).add ((hβ'.mul (hB' j)).const_mul 2)).add
      ((hB' j).const_mul (2 * c))).add (h₂.const_mul (-1))
  | .inr (j, none) => exact (hB' j).const_mul 2
  | .inr (j, some k) => exact ((hB' j).mul (hB' k)).add (((hγ j k).mono (by norm_num)).const_mul (-1))

end NLW
