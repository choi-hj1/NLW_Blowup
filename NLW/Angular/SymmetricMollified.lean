module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local solutions of the symmetric-mollified equation

The fixed mollifier and each regularized spatial derivative act as bounded linear
maps on the state space. Operator norm estimates give a state-Lipschitz bound
for the vector field and Picard–Lindelöf gives a local solution in the same space.
-/

public section

namespace NLW

open Metric Set
open scoped BigOperators NNReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The right-hand side with exterior mollifier `P` and regularized spatial
derivatives `D i = X_i P`. -/
@[expose] def symmetricMollifiedRhs (P : E →L[ℝ] E) (D : ι → E →L[ℝ] E)
    (B : ι → ℝ → E → E →L[ℝ] E) (f : ℝ → E → E) (t : ℝ) (u : E) : E :=
  -(∑ i, P (B i t u (D i u))) + f t u

/-- On a ball about `u₀`, the transport term contributes the operator bound of
each coefficient plus its Lipschitz bound times the largest state norm. -/
theorem lipschitzOnWith_symmetricMollifiedRhs
    (P : E →L[ℝ] E) (D : ι → E →L[ℝ] E)
    (B : ι → ℝ → E → E →L[ℝ] E) (f : ℝ → E → E)
    {t : ℝ} {u₀ : E} {r : ℝ≥0} {M L : ι → ℝ≥0} {Lf : ℝ≥0}
    (hM : ∀ i u, u ∈ closedBall u₀ r → ‖B i t u‖ ≤ M i)
    (hB : ∀ i, LipschitzOnWith (L i) (B i t) (closedBall u₀ r))
    (hf : LipschitzOnWith Lf (f t) (closedBall u₀ r)) :
    LipschitzOnWith
      (‖P‖₊ * (∑ i, ‖D i‖₊ * (M i + L i * (‖u₀‖₊ + r))) + Lf)
      (symmetricMollifiedRhs P D B f t) (closedBall u₀ r) := by
  classical
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum, coe_nnNorm]
  have hvnorm : ‖v‖ ≤ ‖u₀‖ + r := by
    calc
      ‖v‖ = ‖(v - u₀) + u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + r := by
        rw [add_comm ‖u₀‖]
        exact add_le_add_left (mem_closedBall_iff_norm.mp hv) _
  have hterm (i : ι) :
      ‖P (B i t u (D i u)) - P (B i t v (D i v))‖ ≤
        ‖P‖ * (‖D i‖ * ((M i : ℝ) + L i * (‖u₀‖ + r)) * ‖u - v‖) := by
    have hsplit :
        B i t u (D i u) - B i t v (D i v) =
          B i t u (D i (u - v)) + (B i t u - B i t v) (D i v) := by
      simp only [map_sub, sub_apply]
      abel
    have hdiff : ‖B i t u - B i t v‖ ≤ (L i : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using (hB i).dist_le_mul _ hu _ hv
    have hleft :
        ‖B i t u (D i (u - v))‖ ≤ (M i : ℝ) * (‖D i‖ * ‖u - v‖) := by
      exact ((B i t u).le_opNorm _).trans
        (mul_le_mul (hM i u hu) ((D i).le_opNorm _) (norm_nonneg _) (M i).2)
    have hright :
        ‖(B i t u - B i t v) (D i v)‖ ≤
          ((L i : ℝ) * ‖u - v‖) * (‖D i‖ * (‖u₀‖ + r)) := by
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      exact mul_le_mul hdiff ((D i).le_opNorm_of_le hvnorm) (norm_nonneg _)
        (mul_nonneg (L i).2 (norm_nonneg _))
    rw [← map_sub, hsplit]
    calc
      ‖P (B i t u (D i (u - v)) + (B i t u - B i t v) (D i v))‖
        ≤ ‖P‖ * (‖B i t u (D i (u - v))‖ + ‖(B i t u - B i t v) (D i v)‖) :=
          (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ‖P‖ * ((M i : ℝ) * (‖D i‖ * ‖u - v‖) +
          ((L i : ℝ) * ‖u - v‖) * (‖D i‖ * (‖u₀‖ + r))) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft hright) (norm_nonneg _)
      _ = _ := by ring
  let T : E → E := fun w => ∑ i, P (B i t w (D i w))
  have hT : ‖T u - T v‖ ≤
      ‖P‖ * (∑ i, ‖D i‖ * ((M i : ℝ) + L i * (‖u₀‖ + r))) * ‖u - v‖ := by
    dsimp only [T]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hterm i).trans_eq (by ring)
  have hsource : ‖f t u - f t v‖ ≤ (Lf : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul _ hu _ hv
  change ‖(-T u + f t u) - (-T v + f t v)‖ ≤ _
  rw [show (-T u + f t u) - (-T v + f t v) = -(T u - T v) + (f t u - f t v) by abel]
  calc
    _ ≤ ‖T u - T v‖ + ‖f t u - f t v‖ := by simpa only [norm_neg] using norm_add_le (-(T u - T v)) (f t u - f t v)
    _ ≤ _ := by rw [add_mul]; exact add_le_add hT hsource

/-- At a fixed state, time continuity of the coefficients and source gives time
continuity of the mollified right-hand side. -/
theorem continuousOn_symmetricMollifiedRhs_time
    (P : E →L[ℝ] E) (D : ι → E →L[ℝ] E)
    (B : ι → ℝ → E → E →L[ℝ] E) (f : ℝ → E → E)
    {J : Set ℝ} {u : E}
    (hB : ∀ i, ContinuousOn (fun t => B i t u) J)
    (hf : ContinuousOn (fun t => f t u) J) :
    ContinuousOn (fun t => symmetricMollifiedRhs P D B f t u) J := by
  unfold symmetricMollifiedRhs
  exact (continuousOn_finsetSum _ fun i _ =>
    P.continuous.comp_continuousOn ((hB i).clm_apply continuousOn_const)).neg.add hf

private theorem exists_contDiffOn_Ioo_ode
    [CompleteSpace E] (V : ℝ → E → E) (t₀ : ℝ) (u₀ : E)
    {δ : ℝ} (hδ : 0 < δ) {r K : ℝ≥0} (hr : 0 < r)
    (hlip : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), LipschitzOnWith K (V t) (closedBall u₀ r))
    (hcont : ∀ u ∈ closedBall u₀ r, ContinuousOn (fun t => V t u) (Icc (t₀ - δ) (t₀ + δ))) :
    ∃ ε ∈ Ioc 0 δ, ∃ u : ℝ → E,
      u t₀ = u₀ ∧ ContDiffOn ℝ 1 u (Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt u (V t (u t)) t ∧ u t ∈ closedBall u₀ r := by
  have hcenter : u₀ ∈ closedBall u₀ (r : ℝ) := mem_closedBall_self r.2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont u₀ hcenter)
  let A : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  let S : ℝ≥0 := A + K * r
  have hbound t (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) u (hu : u ∈ closedBall u₀ (r : ℝ)) :
      ‖V t u‖ ≤ S := by
    calc
      ‖V t u‖ = ‖(V t u - V t u₀) + V t u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖V t u - V t u₀‖ + ‖V t u₀‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * r + A := by
        apply add_le_add _ ((hC t ht).trans (le_max_right _ _))
        rw [← dist_eq_norm]
        exact ((hlip t ht).dist_le_mul _ hu _ hcenter).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) K.2)
      _ = S := by simp only [S, NNReal.coe_add, NNReal.coe_mul, add_comm]
  let ε := min δ ((r : ℝ) / ((S : ℝ) + 1))
  have hS : 0 < (S : ℝ) + 1 := add_pos_of_nonneg_of_pos S.2 zero_lt_one
  have hε : 0 < ε := lt_min hδ (div_pos (NNReal.coe_pos.mpr hr) hS)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hsmall : (S : ℝ) * ε ≤ r := by
    have h := (le_div_iff₀ hS).mp (min_le_right δ ((r : ℝ) / ((S : ℝ) + 1)))
    change ε * ((S : ℝ) + 1) ≤ r at h
    rw [mul_add, mul_one, mul_comm ε] at h
    linarith
  have hsub : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - δ) (t₀ + δ) :=
    Icc_subset_Icc (sub_le_sub_left hεδ _) (add_le_add_right hεδ _)
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  let tInit : Icc (t₀ - ε) (t₀ + ε) := ⟨t₀, Ioo_subset_Icc_self ht₀⟩
  have hp : IsPicardLindelof V tInit u₀ r 0 S K := by
    refine ⟨fun t ht => hlip t (hsub ht), fun u hu => (hcont u hu).mono hsub,
      fun t ht => hbound t (hsub ht), ?_⟩
    change (S : ℝ) * max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) ≤ (r : ℝ) - 0
    rw [show t₀ + ε - t₀ = ε by ring, show t₀ - (t₀ - ε) = ε by ring, max_self, sub_zero]
    exact hsmall
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hp (mem_closedBall_self (by simp))
  have hrange (t : ℝ) : α.compProj t ∈ closedBall u₀ (r : ℝ) :=
    α.compProj_mem_closedBall hp.mul_max_le
  have hderiv t (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
      HasDerivAt α.compProj (V t (α.compProj t)) t := by
    apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds ht.1 ht.2)
    refine (ODE.hasDerivWithinAt_picard_Icc tInit.property hp.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun t _ => hrange t) u₀
      (Ioo_subset_Icc_self ht)).congr_of_mem ?_ (Ioo_subset_Icc_self ht)
    intro s hs
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]
  refine ⟨ε, ⟨hε, hεδ⟩, α.compProj, ?_, ?_, fun t ht => ⟨hderiv t ht, hrange t⟩⟩
  · change α.compProj (tInit : ℝ) = u₀
    rw [ODE.FunSpace.compProj_val,
      ← hα, ODE.FunSpace.next_apply₀]
  · refine (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).2 ⟨?_, ?_⟩
    · exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    · refine (ODE.continuousOn_comp hp.continuousOn_uncurry
        α.continuous_compProj.continuousOn (fun t _ => hrange t)).mono
        Ioo_subset_Icc_self |>.congr ?_
      exact fun t ht => (hderiv t ht).hasDerivWithinAt.derivWithin
        (isOpen_Ioo.uniqueDiffOn t ht)

/-- For fixed smoothing, the mollified initial-value problem has a real-time
`C¹` solution on an open interval about `t₀`. It lies in the prescribed
state ball and is unique there among solutions with the same initial value.
The hypotheses only require time continuity at each fixed state and uniform
state-Lipschitz estimates for the operator-valued coefficients and source. -/
theorem exists_unique_symmetricMollified
    [CompleteSpace E] (P : E →L[ℝ] E) (D : ι → E →L[ℝ] E)
    (B : ι → ℝ → E → E →L[ℝ] E) (f : ℝ → E → E)
    (t₀ : ℝ) (u₀ : E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} (hr : 0 < r) {L : ι → ℝ≥0} {Lf : ℝ≥0}
    (hBtime : ∀ i u, u ∈ closedBall u₀ r →
      ContinuousOn (fun t => B i t u) (Icc (t₀ - δ) (t₀ + δ)))
    (hftime : ∀ u ∈ closedBall u₀ r,
      ContinuousOn (fun t => f t u) (Icc (t₀ - δ) (t₀ + δ)))
    (hB : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ i,
      LipschitzOnWith (L i) (B i t) (closedBall u₀ r))
    (hf : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), LipschitzOnWith Lf (f t) (closedBall u₀ r)) :
    ∃ ε ∈ Ioc 0 δ, ∃ u : ℝ → E,
      u t₀ = u₀ ∧ ContDiffOn ℝ 1 u (Ioo (t₀ - ε) (t₀ + ε)) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt u (symmetricMollifiedRhs P D B f t (u t)) t ∧ u t ∈ closedBall u₀ r) ∧
      ∀ v : ℝ → E, v t₀ = u₀ →
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt v (symmetricMollifiedRhs P D B f t (v t)) t ∧ v t ∈ closedBall u₀ r) →
        EqOn v u (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hcenter : u₀ ∈ closedBall u₀ (r : ℝ) := mem_closedBall_self r.2
  have hC i := isCompact_Icc.exists_bound_of_continuousOn (hBtime i u₀ hcenter)
  choose C hC using hC
  let M (i : ι) : ℝ≥0 := ⟨max 0 (C i), le_max_left _ _⟩ + L i * r
  have hM t (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) i u (hu : u ∈ closedBall u₀ (r : ℝ)) :
      ‖B i t u‖ ≤ M i := by
    calc
      ‖B i t u‖ = ‖(B i t u - B i t u₀) + B i t u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖B i t u - B i t u₀‖ + ‖B i t u₀‖ := norm_add_le _ _
      _ ≤ (L i : ℝ) * r + max 0 (C i) := by
        apply add_le_add _ ((hC i t ht).trans (le_max_right _ _))
        rw [← dist_eq_norm]
        exact ((hB t ht i).dist_le_mul _ hu _ hcenter).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) (L i).2)
      _ = M i := by
        change (L i : ℝ) * r + max 0 (C i) = max 0 (C i) + (L i : ℝ) * r
        exact add_comm _ _
  have hlip t (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :=
    lipschitzOnWith_symmetricMollifiedRhs P D B f (hM t ht) (hB t ht) (hf t ht)
  obtain ⟨ε, hε, u, hu₀, hC1, hu⟩ :=
    exists_contDiffOn_Ioo_ode (symmetricMollifiedRhs P D B f) t₀ u₀ hδ hr hlip
      (fun w hw => continuousOn_symmetricMollifiedRhs_time P D B f
        (fun i => hBtime i w hw) (hftime w hw))
  refine ⟨ε, hε, u, hu₀, hC1, hu, fun v hv₀ hv => ?_⟩
  have hsub : Ioo (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - δ) (t₀ + δ) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (sub_le_sub_left hε.2 _) (add_le_add_right hε.2 _))
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨sub_lt_self _ hε.1, lt_add_of_pos_right _ hε.1⟩
  exact ODE_solution_unique_of_mem_Ioo (fun t ht => hlip t (hsub ht)) ht₀ hv hu (hv₀.trans hu₀.symm)

end NLW
