module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-! # Weak limits for regularized Hilbert space equations -/

public section

open Filter
open scoped InnerProduct InnerProductSpace NNReal Topology

namespace NLW

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {l : Filter ι} {u : ι → E} {x : E}

/-- In a real Hilbert space, weak convergence is convergence against each fixed inner-product test. -/
theorem tendsto_weakSpace_iff_inner :
    Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ y : E, Tendsto (fun i ↦ ⟪y, u i⟫_ℝ) l (𝓝 ⟪y, x⟫_ℝ) := by
  have hPairing :
      Tendsto (fun i f ↦ WeakSpace.pairing ℝ E (toWeakSpace ℝ E (u i)) f) l
        (𝓝 (fun f ↦ WeakSpace.pairing ℝ E (toWeakSpace ℝ E x) f)) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)) :=
    ((WeakSpace.isWeak (𝕜 := ℝ) (E := E)).isInducing.tendsto_nhds_iff).symm
  rw [← hPairing, tendsto_pi_nhds]
  simp only [WeakSpace.pairing_apply_toWeakSpace_apply]
  constructor
  · intro h y
    simpa only [InnerProductSpace.toDual_apply_apply] using h (InnerProductSpace.toDual ℝ E y)
  · intro h f
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    simpa only [InnerProductSpace.toDual_apply_apply] using h y

/-- A strongly convergent test may vary against an eventually norm-bounded, weakly convergent
family. -/
theorem tendsto_inner_of_strong_of_weak {v : ι → E} {y : E} {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i ↦ ⟪v i, u i⟫_ℝ) l (𝓝 ⟪y, x⟫_ℝ) := by
  have hnorm : Tendsto (fun i ↦ ‖v i - y‖ * M) l (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hv).mul_const M
  have herr : Tendsto (fun i ↦ ⟪v i - y, u i⟫_ℝ) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) (hM.mono ?_) hnorm
    intro i hi
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  simpa only [zero_add, inner_sub_left, sub_add_cancel] using
    herr.add (tendsto_weakSpace_iff_inner.mp hu y)

/-- Pointwise strong convergence of the adjoints passes a bounded weakly convergent family
through varying operators. -/
theorem tendsto_weakSpace_apply_of_adjoint {A : ι → E →L[ℝ] F} {B : E →L[ℝ] F} {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M)
    (hA : ∀ y : F, Tendsto (fun i ↦ ((A i)†) y) l (𝓝 ((B†) y))) :
    Tendsto (fun i ↦ toWeakSpace ℝ F (A i (u i))) l (𝓝 (toWeakSpace ℝ F (B x))) := by
  apply tendsto_weakSpace_iff_inner.mpr
  intro y
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    tendsto_inner_of_strong_of_weak hu hM (hA y)

/-- Fixed continuous linear operators preserve convergence in the weak topology. -/
theorem tendsto_weakSpace_apply (W : E →L[ℝ] F)
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun i ↦ toWeakSpace ℝ F (W (u i))) l (𝓝 (toWeakSpace ℝ F (W x))) := by
  apply tendsto_weakSpace_iff_inner.mpr
  intro y
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    tendsto_weakSpace_iff_inner.mp hu ((W†) y)

/-- Two averages approaching the identity on adjoint tests can surround a fixed coefficient
operator. A uniform bound on the inner average supplies the bound used at the outer average. -/
theorem tendsto_weakSpace_nested_averages (A : ι → E →L[ℝ] E) (B : ι → F →L[ℝ] F)
    (C : E →L[ℝ] F) {M K : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M) (hK : ∀ᶠ i in l, ‖A i‖ ≤ K)
    (hA : ∀ y : E, Tendsto (fun i ↦ ((A i)†) y) l (𝓝 y))
    (hB : ∀ y : F, Tendsto (fun i ↦ ((B i)†) y) l (𝓝 y)) :
    Tendsto (fun i ↦ toWeakSpace ℝ F (B i (C (A i (u i)))))
      l (𝓝 (toWeakSpace ℝ F (C x))) := by
  have hInner : Tendsto (fun i ↦ toWeakSpace ℝ E (A i (u i)))
      l (𝓝 (toWeakSpace ℝ E x)) := by
    refine tendsto_weakSpace_apply_of_adjoint (B := ContinuousLinearMap.id ℝ E) hu hM ?_
    simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hA
  refine tendsto_weakSpace_apply_of_adjoint (B := ContinuousLinearMap.id ℝ F)
    (tendsto_weakSpace_apply C hInner) (M := ‖C‖ * (K * M)) ?_ ?_
  · filter_upwards [hM, hK] with i hiM hiK
    have hAi : ‖A i (u i)‖ ≤ K * M :=
      ((A i).le_opNorm _).trans (mul_le_mul hiK hiM (norm_nonneg _) ((norm_nonneg _).trans hiK))
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hAi (norm_nonneg _))
  · simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hB

/-- Uniform operator bounds extend strong adjoint convergence from a dense set of tests to
every test in the target Hilbert space. -/
theorem tendsto_adjoint_apply_of_dense {A : ι → E →L[ℝ] F} {B : E →L[ℝ] F}
    {S : Set F} {K : ℝ≥0} (hS : Dense S) (hK : ∀ i, ‖A i‖₊ ≤ K)
    (hA : ∀ y ∈ S, Tendsto (fun i ↦ ((A i)†) y) l (𝓝 ((B†) y))) (y : F) :
    Tendsto (fun i ↦ ((A i)†) y) l (𝓝 ((B†) y)) := by
  have hEq : Equicontinuous (fun i ↦ ((A i)† : F → E)) :=
    (LipschitzWith.uniformEquicontinuous _ K fun i ↦
      ((A i)†).lipschitzWith.weaken (by
        rw [LinearIsometryEquiv.nnNorm_map]
        exact hK i)).equicontinuous
  have hClosed : IsClosed {y : F | Tendsto (fun i ↦ ((A i)†) y) l (𝓝 ((B†) y))} :=
    hEq.isClosed_setOfPred_tendsto (B†).continuous
  exact closure_minimal (fun y hy ↦ hA y hy) hClosed (hS y)

/-- The nested-average limit follows from strong convergence of each adjoint on its own dense
test set when both averaging families have uniform operator bounds. -/
theorem tendsto_weakSpace_nested_averages_of_dense
    (A : ι → E →L[ℝ] E) (B : ι → F →L[ℝ] F) (C : E →L[ℝ] F)
    {S : Set E} {T : Set F} {M : ℝ} {K₁ K₂ : ℝ≥0} (hS : Dense S) (hT : Dense T)
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M)
    (hK₁ : ∀ i, ‖A i‖₊ ≤ K₁) (hK₂ : ∀ i, ‖B i‖₊ ≤ K₂)
    (hA : ∀ y ∈ S, Tendsto (fun i ↦ ((A i)†) y) l (𝓝 y))
    (hB : ∀ y ∈ T, Tendsto (fun i ↦ ((B i)†) y) l (𝓝 y)) :
    Tendsto (fun i ↦ toWeakSpace ℝ F (B i (C (A i (u i)))))
      l (𝓝 (toWeakSpace ℝ F (C x))) := by
  refine tendsto_weakSpace_nested_averages A B C hu hM
    (Eventually.of_forall fun i ↦ NNReal.coe_le_coe.mpr (hK₁ i)) ?_ ?_
  · simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
      (tendsto_adjoint_apply_of_dense (B := ContinuousLinearMap.id ℝ E) hS hK₁
        (by simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hA))
  · simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
      (tendsto_adjoint_apply_of_dense (B := ContinuousLinearMap.id ℝ F) hT hK₂
        (by simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hB))

/-- A weakly converging regularized term can be added to a fixed bounded principal operator
when passing to the limit in a tested equation. -/
theorem eq_of_eventually_tested_eq_of_tendsto_weakSpace [l.NeBot]
    (P : E →L[ℝ] F) {v f : ι → F} {z g : F}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hv : Tendsto (fun i ↦ toWeakSpace ℝ F (v i)) l (𝓝 (toWeakSpace ℝ F z)))
    (hf : Tendsto (fun i ↦ toWeakSpace ℝ F (f i)) l (𝓝 (toWeakSpace ℝ F g)))
    (heq : ∀ y : F, ∀ᶠ i in l, ⟪y, P (u i) + v i⟫_ℝ = ⟪y, f i⟫_ℝ) :
    P x + z = g := by
  apply ext_inner_left ℝ
  intro y
  have hP := tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply P hu) y
  have hsum : Tendsto (fun i ↦ ⟪y, P (u i) + v i⟫_ℝ) l (𝓝 ⟪y, P x + z⟫_ℝ) := by
    simpa only [inner_add_right] using hP.add (tendsto_weakSpace_iff_inner.mp hv y)
  exact tendsto_nhds_unique (hsum.congr' (heq y)) (tendsto_weakSpace_iff_inner.mp hf y)

/-- Every strict lower bound for the norm of a weak limit is eventually a strict lower
bound for the approximating norms. -/
theorem eventually_lt_norm_of_tendsto_weakSpace
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    {r : ℝ} (hr : r < ‖x‖) : ∀ᶠ i in l, r < ‖u i‖ := by
  by_cases hr₀ : r < 0
  · exact Eventually.of_forall fun i ↦ hr₀.trans_le (norm_nonneg _)
  have hx : 0 < ‖x‖ := (le_of_not_gt hr₀).trans_lt hr
  have hlt : r * ‖x‖ < ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, pow_two]
    exact mul_lt_mul_of_pos_right hr hx
  filter_upwards [(tendsto_weakSpace_iff_inner.mp hu x).eventually_const_lt hlt] with i hi
  apply lt_of_mul_lt_mul_left _ (norm_nonneg x)
  rw [mul_comm ‖x‖ r]
  exact hi.trans_le (real_inner_le_norm _ _)

/-- An eventual norm bound passes to the weak limit. -/
theorem norm_le_of_tendsto_weakSpace [l.NeBot] {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M) : ‖x‖ ≤ M := by
  by_contra! h
  obtain ⟨i, hle, hlt⟩ := (hM.and (eventually_lt_norm_of_tendsto_weakSpace hu h)).exists
  exact (not_lt_of_ge hle) hlt

/-- Weak lower semicontinuity of a Hilbert norm, expressed using the real lower limit of
an eventually bounded family. -/
theorem norm_le_liminf_of_tendsto_weakSpace [l.NeBot] {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖u i‖ ≤ M) :
    ‖x‖ ≤ liminf (fun i ↦ ‖u i‖) l := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l hM)
    ((eventually_lt_norm_of_tendsto_weakSpace hu hr).mono fun _ h ↦ h.le)

/-- A fixed bounded localization or weight map preserves an eventual norm bound at the
same weak limit. -/
theorem norm_weight_le_of_tendsto_weakSpace [l.NeBot] (W : E →L[ℝ] F) {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖W (u i)‖ ≤ M) : ‖W x‖ ≤ M :=
  norm_le_of_tendsto_weakSpace (tendsto_weakSpace_apply W hu) hM

/-- A fixed bounded localization or weight map has weakly lower semicontinuous output norm. -/
theorem norm_weight_le_liminf_of_tendsto_weakSpace [l.NeBot] (W : E →L[ℝ] F) {M : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (hM : ∀ᶠ i in l, ‖W (u i)‖ ≤ M) :
    ‖W x‖ ≤ liminf (fun i ↦ ‖W (u i)‖) l :=
  norm_le_liminf_of_tendsto_weakSpace (tendsto_weakSpace_apply W hu) hM

end NLW
