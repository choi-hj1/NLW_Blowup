module

public import NLW.Acoustic.VanishCloseLowActualJetRows

import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Fields from smooth functions of time and position

Lemma 8.7. A smooth function on spacetime which is constant outside a compact set of positions and
has bounded derivatives gives, after a translation in time, a field with one derivative in the
position and with a rate which is a field.

* `lowActual_joint_field`: fields with values in a normed space.
* `vanishCloseLowActualJointMetric`: the matrix field of nine coefficients.
* `vanishCloseLowActualJointMetric_single`, `inner_vanishCloseLowActualJointMetric`,
  `exists_vanishCloseLowActualJointMetric_jets`: its entries, quadratic form and derivatives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ST → E} {D : ℝ}

/-- The derivatives of a directional derivative along a vector of norm at most one. -/
private theorem norm_jet_direction_le (hF : ContDiff ℝ ∞ F) {v : ST} (hv : ‖v‖ ≤ 1) (n : ℕ) (z : ST) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ F z v) ∧
      ‖iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ F z v) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F z‖ := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  let T : (ST →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have hT : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    refine (L.le_opNorm v).trans ?_
    rw [one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hv
  refine ⟨T.contDiff.comp h₁, ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left h₁.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [← norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hT

variable [MeasurableSpace E] [BorelSpace E] {K : Set Space} {y₀ : Space}

private theorem joint_field (hF : ContDiff ℝ ∞ F) (hj : ∀ n ≤ 14, ∀ z, ‖iteratedFDeriv ℝ n F z‖ ≤ D)
    {c : E} (hc : ∀ t, ∀ y ∉ K, F (t, y) = c) (hy₀ : y₀ ∉ K) (a : ℝ) :
    VanishCloseLowActualField K y₀ D fun t y ↦ F (t + a, y) where
  smooth _ := hF.comp (contDiff_const.prodMk contDiff_id)
  measurable := hF.continuous.measurable.comp
    ((measurable_fst.add measurable_const).prodMk measurable_snd)
  exterior _ y hy := (hc _ y hy).trans (hc _ y₀ hy₀).symm
  jets t n hn y := (norm_iteratedFDeriv_graph_spatial_slice_le hF (t + a) y n).trans (hj n hn _)

/-- A smooth function on spacetime with bounded derivatives which is constant outside a compact set of
positions gives a field with one derivative and with a rate, after a translation in time. -/
theorem lowActual_joint_field (hK : IsClosed K) (hy₀ : y₀ ∉ K) (hF : ContDiff ℝ ∞ F)
    (hj : ∀ n ≤ 15, ∀ z, ‖iteratedFDeriv ℝ n F z‖ ≤ D) {c : E} (hc : ∀ t, ∀ y ∉ K, F (t, y) = c)
    (a : ℝ) :
    let f := fun (t : ℝ) (y : Space) ↦ F (t + a, y)
    let f' := fun (t : ℝ) (y : Space) ↦ fderiv ℝ F (t + a, y) (1, 0)
    VanishCloseLowActualFieldJet K y₀ D f ∧ VanishCloseLowActualField K y₀ D f' ∧
      ContDiff ℝ ∞ (uncurry f) ∧ ∀ t y, HasDerivAt (fun s ↦ f s y) (f' t y) t := by
  intro f f'
  have hd (z : ST) : HasFDerivAt F (fderiv ℝ F z) z := (hF.differentiable (by simp) z).hasFDerivAt
  have hzero (v : ST) (t : ℝ) (y : Space) (hy : y ∉ K) : fderiv ℝ F (t, y) v = 0 := by
    have h₁ : F =ᶠ[𝓝 (t, y)] fun _ ↦ c := by
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, y) ∈ Prod.snd ⁻¹' Kᶜ from hy)] with z hz
      exact hc z.1 z.2 hz
    rw [h₁.fderiv_eq, fderiv_const_apply]
    rfl
  have hdir (v : ST) (hv : ‖v‖ ≤ 1) :
      VanishCloseLowActualField K y₀ D fun t y ↦ fderiv ℝ F (t + a, y) v :=
    joint_field (F := fun z ↦ fderiv ℝ F z v) (norm_jet_direction_le hF hv 0 0).1
      (fun n hn z ↦ (norm_jet_direction_le hF hv n z).2.trans (hj (n + 1) (Nat.succ_le_succ hn) z))
      (fun t y hy ↦ hzero v t y hy) hy₀ a
  have hv₁ : ‖((1 : ℝ), (0 : Space))‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, norm_one]
    exact (max_eq_left zero_le_one).le
  have hv₂ (i : Fin 3) : ‖((0 : ℝ), (𝐞 i : Space))‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, (𝐞).orthonormal.1 i]
    exact (max_eq_right zero_le_one).le
  refine ⟨⟨joint_field hF (fun n hn ↦ hj n (hn.trans (by norm_num))) hc hy₀ a, fun i ↦ ?_⟩,
    hdir _ hv₁, hF.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd), fun t y ↦ ?_⟩
  · have h₁ : (fun (t : ℝ) (y : Space) ↦ fderiv ℝ (f t) y (𝐞 i)) =
        fun t y ↦ fderiv ℝ F (t + a, y) (0, 𝐞 i) := by
      funext t y
      have h₂ : HasFDerivAt (f t) ((fderiv ℝ F (t + a, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
        (hd (t + a, y)).comp y (hasFDerivAt_prodMk_right (t + a) y)
      rw [h₂.fderiv]
      rfl
    rw [h₁]
    exact hdir _ (hv₂ i)
  · have h₁ : HasDerivAt (fun s : ℝ ↦ (s + a, y)) ((1 : ℝ), (0 : Space)) t :=
      ((hasDerivAt_id' t).add_const a).prodMk (hasDerivAt_const t y)
    exact (hd (t + a, y)).comp_hasDerivAt t h₁

end Field

section Metric

/-- The operator of the matrix unit at `(i, j)`. -/
private def unitMat (i j : Fin 3) : Mat :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)

/-- The field of the matrix with the entries `m i j`, as an operator. -/
@[expose] def vanishCloseLowActualJointMetric (m : Fin 3 → Fin 3 → ST → ℝ) (z : ST) : Mat :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of fun i j ↦ m i j z)

private theorem jointMetric_apply (m : Fin 3 → Fin 3 → ST → ℝ) (z : ST) (v : Space) (i : Fin 3) :
    vanishCloseLowActualJointMetric m z v i = ∑ j, m i j z * v j := by
  rw [vanishCloseLowActualJointMetric, Matrix.ofLp_toEuclideanCLM]
  rfl

private theorem jointMetric_eq_sum (m : Fin 3 → Fin 3 → ST → ℝ) (z : ST) :
    vanishCloseLowActualJointMetric m z = ∑ i, ∑ j, m i j z • unitMat i j := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext l
  let E : Mat →ₗ[ℝ] ℝ := ⟨⟨fun A ↦ A v l, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h₁ (i j : Fin 3) : E (unitMat i j) = v j * if l = i then 1 else 0 := by
    change v j * (EuclideanSpace.single i (1 : ℝ) : Space) l = _
    rw [PiLp.single_apply]
  have h₂ : E (∑ i, ∑ j, m i j z • unitMat i j) = ∑ i, ∑ j, m i j z * (v j * if l = i then 1 else 0) := by
    simp only [map_sum, map_smul, smul_eq_mul, h₁]
  change _ = E (∑ i, ∑ j, m i j z • unitMat i j)
  have h₃ : ∑ i, ∑ j, m i j z * (v j * if l = i then 1 else 0) = ∑ j, m l j z * v j := by
    rw [Finset.sum_eq_single l]
    · simp only [ite_true, mul_one]
    · intro i _ hi
      simp only [Ne.symm hi, ite_false, mul_zero, Finset.sum_const_zero]
    · exact fun h ↦ (h (Finset.mem_univ l)).elim
  rw [jointMetric_apply, h₂, h₃]

/-- The entries of the operator are the coefficients. -/
theorem vanishCloseLowActualJointMetric_single (m : Fin 3 → Fin 3 → ST → ℝ) (z : ST) (i j : Fin 3) :
    vanishCloseLowActualJointMetric m z (EuclideanSpace.single j 1) i = m i j z := by
  rw [jointMetric_apply]
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The quadratic form of the operator. -/
theorem inner_vanishCloseLowActualJointMetric (m : Fin 3 → Fin 3 → ST → ℝ) (z : ST) (v : Space) :
    ⟪v, vanishCloseLowActualJointMetric m z v⟫_ℝ = ∑ i, ∑ j, m i j z * (v i * v j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointMetric_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The operator of the identity matrix. -/
theorem vanishCloseLowActualJointMetric_id {m : Fin 3 → Fin 3 → ST → ℝ} {z : ST}
    (h : ∀ i j, m i j z = if i = j then 1 else 0) :
    vanishCloseLowActualJointMetric m z = ContinuousLinearMap.id ℝ Space := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext i
  rw [jointMetric_apply]
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The derivatives of the matrix field are bounded by those of the coefficients. -/
theorem exists_vanishCloseLowActualJointMetric_jets : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m : Fin 3 → Fin 3 → ST → ℝ} {D : ℝ} {N : ℕ}, (∀ i j, ContDiff ℝ ∞ (m i j)) →
      (∀ n ≤ N, ∀ z i j, ‖iteratedFDeriv ℝ n (m i j) z‖ ≤ D) →
      ContDiff ℝ ∞ (vanishCloseLowActualJointMetric m) ∧
        ∀ n ≤ N, ∀ z, ‖iteratedFDeriv ℝ n (vanishCloseLowActualJointMetric m) z‖ ≤ C * D := by
  refine ⟨∑ i, ∑ j, ‖unitMat i j‖, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _,
    fun {m D N} hm hj ↦ ?_⟩
  have he : vanishCloseLowActualJointMetric m = fun z ↦ ∑ i, ∑ j, m i j z • unitMat i j :=
    funext (jointMetric_eq_sum m)
  have h₁ (i j : Fin 3) : ContDiff ℝ ∞ fun z ↦ m i j z • unitMat i j := (hm i j).smul contDiff_const
  have h₂ (i : Fin 3) : ContDiff ℝ ∞ fun z ↦ ∑ j, m i j z • unitMat i j :=
    ContDiff.sum fun j _ ↦ h₁ i j
  rw [he]
  refine ⟨ContDiff.sum fun i _ ↦ h₂ i, fun n hn z ↦ ?_⟩
  have h₃ (i j : Fin 3) : ‖iteratedFDeriv ℝ n (fun z ↦ m i j z • unitMat i j) z‖ ≤ ‖unitMat i j‖ * D := by
    let T : ℝ →L[ℝ] Mat := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitMat i j)
    have hT : ‖T‖ ≤ ‖unitMat i j‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      change ‖x • unitMat i j‖ ≤ _
      rw [norm_smul, mul_comm]
    exact (T.norm_iteratedFDeriv_comp_left (hm i j).contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul hT (hj n hn z i j) (norm_nonneg _) (norm_nonneg _))
  have hn' : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDeriv_sum fun i _ ↦ ((h₂ i).of_le hn'), Finset.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [iteratedFDeriv_sum fun j _ ↦ ((h₁ i j).of_le hn'), Finset.sum_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h₃ i j)

end Metric

end NLW
