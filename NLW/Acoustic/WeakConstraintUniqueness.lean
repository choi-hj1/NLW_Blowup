module

public import NLW.Acoustic.WeakFiniteConstraint
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Weak uniqueness for the finite-graph constraint

The adjoint test is differentiated through the characteristic flow. Its regularity
concerns the test and the transport coefficient alone.
-/

public section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace NLW

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a T η : ℝ} {d : E} {b : ℝ × E → ℝ} {B L : ℝ≥0}
variable (h : FiniteConstraintCoefficient a T d b B L)

private theorem displacement_sub_le {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (x y : E) :
    ‖finiteConstraintDisplacement h η r x s - finiteConstraintDisplacement h η r y s‖ ≤
      gronwallBound 0 (‖η‖ * (K : ℝ) * ‖d‖) (‖η‖ * (K : ℝ) * ‖x - y‖) (s - r) := by
  let γ := finiteConstraintDisplacement h η r x
  let δ := finiteConstraintDisplacement h η r y
  have hsub : Icc (r : ℝ) T ⊆ Icc a T := Icc_subset_Icc_left r.2.1
  have hd (q : ℝ) (hq : q ∈ Icc (r : ℝ) T) :=
    ((hasDerivWithinAt_finiteConstraintDisplacement (η := η) h r x (hsub hq)).sub
      (hasDerivWithinAt_finiteConstraintDisplacement (η := η) h r y (hsub hq))).mono hsub
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (fun q hq => (hd q hq).continuousWithinAt)
    (fun q hq => (hd q (mem_Icc_of_Ico hq)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hq)) _ _ s ⟨hrs, s.2.2⟩
  · change ‖γ r - δ r‖ ≤ 0
    simp only [γ, δ, finite_constraint_displacement_self, sub_self, norm_zero, le_refl]
  · intro q hq
    have hp := (hb q (hsub (mem_Icc_of_Ico hq))).dist_le_mul
      (x + γ q • d) (y + δ q • d)
    rw [dist_eq_norm, dist_eq_norm] at hp
    have hxy : x + γ q • d - (y + δ q • d) = (x - y) + (γ q - δ q) • d := by
      rw [sub_smul]
      abel
    change ‖η * b (q, x + γ q • d) - η * b (q, y + δ q • d)‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖η‖ * ((K : ℝ) * ‖x + γ q • d - (y + δ q • d)‖) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ ‖η‖ * ((K : ℝ) * (‖x - y‖ + ‖γ q - δ q‖ * ‖d‖)) := by
        rw [hxy]
        gcongr
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ = (‖η‖ * ↑K * ‖d‖) * ‖γ q - δ q‖ + ‖η‖ * ↑K * ‖x - y‖ := by ring

private theorem displacement_terminal_lipschitz (ha : a ≤ T) {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x))) :
    ∃ C : ℝ≥0, ∀ r s : Icc a T, (r : ℝ) ≤ s →
      LipschitzWith C (fun x => finiteConstraintDisplacement h η r x s) := by
  let D := ‖η‖ * (K : ℝ)
  let c := gronwallBound 0 (D * ‖d‖) D (T - a)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) K.2
  have hKD : 0 ≤ D * ‖d‖ := mul_nonneg hD (norm_nonneg _)
  have hc : 0 ≤ c := by
    have hm := gronwallBound_mono (δ := 0) (ε := D) (K := D * ‖d‖)
      le_rfl hD hKD (show 0 ≤ T - a from sub_nonneg.mpr ha)
    rwa [gronwallBound_x0] at hm
  refine ⟨c.toNNReal, fun r s hrs => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ hc, dist_eq_norm, dist_eq_norm]
  refine (displacement_sub_le (η := η) h hb r s hrs x y).trans ?_
  change gronwallBound 0 (D * ‖d‖) (D * ‖x - y‖) (s - r) ≤ c * ‖x - y‖
  have hm := gronwallBound_mono (δ := 0) (ε := D * ‖x - y‖) (K := D * ‖d‖)
    le_rfl (mul_nonneg hD (norm_nonneg _)) (mul_nonneg hD (norm_nonneg _))
    (show (s : ℝ) - r ≤ T - a from sub_le_sub s.2.2 r.2.1)
  refine hm.trans_eq ?_
  by_cases he : D * ‖d‖ = 0
  · simp only [c, he, gronwallBound_K0]
    ring
  · simp only [c, gronwallBound_of_K_ne_0 he]
    ring

private theorem displacement_comp (r s t : Icc a T) (x : E) :
    finiteConstraintDisplacement h η r x t = finiteConstraintDisplacement h η r x s +
      finiteConstraintDisplacement h η s (finiteConstraintFlow h η r s x) t := by
  let γ := finiteConstraintDisplacement h η r x
  let y := finiteConstraintFlow h η r s x
  let δ := finiteConstraintDisplacement h η s y
  have hd (q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt (fun v => γ s + δ v)
        (η * b (q, x + (γ s + δ q) • d)) (Icc a T) q := by
    rw [add_smul, ← add_assoc]
    exact (hasDerivWithinAt_finiteConstraintDisplacement h s y hq).const_add (γ s)
  exact finite_constraint_displacement_eqOn h s x
    (fun q hq => hasDerivWithinAt_finiteConstraintDisplacement h r x hq) hd
    (by rw [show δ s = 0 from finite_constraint_displacement_self h s y, add_zero]) t.2

private theorem displacement_time_sub_le (r q s : Icc a T) (x : E) :
    ‖finiteConstraintDisplacement h η r x q - finiteConstraintDisplacement h η r x s‖ ≤
      (‖η‖ * B) * ‖(q : ℝ) - s‖ := by
  apply (convex_Icc a T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hasDerivWithinAt_finiteConstraintDisplacement h r x ht) _ s.2 q.2
  intro t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.norm_le t ht _) (norm_nonneg _)

private theorem displacement_abs_le (r q : Icc a T) (x : E) :
    ‖finiteConstraintDisplacement h η r x q‖ ≤ (‖η‖ * B) * ‖(q : ℝ) - r‖ := by
  simpa only [finite_constraint_displacement_self, sub_zero] using
    displacement_time_sub_le (η := η) h r q r x

private theorem displacement_anchor_sub_le {C : ℝ≥0} {s : Icc a T}
    (hC : ∀ r : Icc a T, (r : ℝ) ≤ s →
      LipschitzWith C (fun x => finiteConstraintDisplacement h η r x s))
    (r q : Icc a T) (hr : (r : ℝ) ≤ s) (_hq : (q : ℝ) ≤ s) (x : E) :
    ‖finiteConstraintDisplacement h η r x s - finiteConstraintDisplacement h η q x s‖ ≤
      ((1 + (C : ℝ) * ‖d‖) * (‖η‖ * B)) * ‖(r : ℝ) - q‖ := by
  have aux (u v : Icc a T) (hv : (v : ℝ) ≤ s) :
      ‖finiteConstraintDisplacement h η u x s - finiteConstraintDisplacement h η v x s‖ ≤
        ((1 + (C : ℝ) * ‖d‖) * (‖η‖ * B)) * ‖(v : ℝ) - u‖ := by
    let w := finiteConstraintDisplacement h η u x v
    have hh := (hC v hv).dist_le_mul (finiteConstraintFlow h η u v x) x
    rw [dist_eq_norm, dist_eq_norm, finiteConstraintFlow, add_sub_cancel_left, norm_smul] at hh
    rw [displacement_comp h u v s x, add_sub_assoc]
    calc
      _ ≤ ‖w‖ + ‖finiteConstraintDisplacement h η v (finiteConstraintFlow h η u v x) s -
          finiteConstraintDisplacement h η v x s‖ := norm_add_le _ _
      _ ≤ ‖w‖ + (C : ℝ) * (‖w‖ * ‖d‖) := add_le_add_right hh _
      _ = (1 + (C : ℝ) * ‖d‖) * ‖w‖ := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (displacement_abs_le (η := η) h u v x) (by positivity)
  rw [norm_sub_rev (finiteConstraintDisplacement h η r x s)]
  exact aux q r hr

private theorem continuous_displacement_to_terminal {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x))) (ha : a ≤ T) :
    Continuous (fun p : Icc a T × E =>
      finiteConstraintDisplacement h η p.1 p.2 T) := by
  let s : Icc a T := ⟨T, ha, le_rfl⟩
  obtain ⟨C, hC⟩ := displacement_terminal_lipschitz (η := η) h ha hb
  apply continuous_prod_of_continuous_lipschitzWith' (K := C)
  · intro r
    exact hC r s r.2.2
  · intro x
    let M := ((1 + (C : ℝ) * ‖d‖) * (‖η‖ * B)).toNNReal
    apply (show LipschitzWith M (fun r : Icc a T =>
      finiteConstraintDisplacement h η r x T) from LipschitzWith.of_dist_le_mul fun r q => ?_).continuous
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact displacement_anchor_sub_le h (s := s) (fun r hr => hC r s hr) r q r.2.2 q.2.2 x

/-- The characteristic arriving at the final time varies continuously with its starting time
and position when the coefficient is uniformly Lipschitz in the lifted spatial variables. -/
theorem continuous_finiteConstraintFlow_to_terminal {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x))) (ha : a ≤ T) :
    Continuous (fun p : Icc a T × E => finiteConstraintFlow h η p.1 T p.2) :=
  continuous_snd.add ((continuous_displacement_to_terminal (η := η) h hb ha).smul continuous_const)

private theorem continuous_displacement_clamped {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x))) (ha : a ≤ T) :
    Continuous (fun p : (Icc a T × Icc a T) × E =>
      finiteConstraintDisplacement h η p.1.1 p.2 (max (p.1.1 : ℝ) (p.1.2 : ℝ))) := by
  obtain ⟨C, hC⟩ := displacement_terminal_lipschitz (η := η) h ha hb
  let m (r s : Icc a T) : Icc a T := ⟨max (r : ℝ) (s : ℝ),
    r.2.1.trans (le_max_left _ _), max_le r.2.2 s.2.2⟩
  let D := ‖η‖ * (B : ℝ)
  let M := (1 + (C : ℝ) * ‖d‖) * D
  have hD : 0 ≤ D := by positivity
  have hM : 0 ≤ M := by positivity
  apply continuous_prod_of_continuous_lipschitzWith' (K := C)
  · rintro ⟨r, s⟩
    exact hC r (m r s) (le_max_left _ _)
  · intro x
    apply continuous_prod_of_continuous_lipschitzWith (K := (D + M).toNNReal)
    · intro r
      have hLip : LipschitzWith D.toNNReal
          (fun s : Icc a T => finiteConstraintDisplacement h η r x s) :=
        LipschitzWith.of_dist_le_mul fun q s => by
          rw [Real.coe_toNNReal _ hD, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
          exact displacement_time_sub_le h r q s x
      have hm : Continuous (fun s : Icc a T => m r s) :=
        (continuous_const.max continuous_subtypeVal).subtype_mk _
      exact hLip.continuous.comp hm
    · intro s
      apply LipschitzWith.of_dist_le_mul
      intro r q
      let z := m (m r s) (m q s)
      have hz₁ : (m r s : ℝ) ≤ z := le_max_left _ _
      have hz₂ : (m q s : ℝ) ≤ z := le_max_right _ _
      let f := finiteConstraintDisplacement h η
      have hd₁ := displacement_time_sub_le (η := η) h r (m r s) z x
      have hd₂ := displacement_time_sub_le (η := η) h q z (m q s) x
      have hd₃ := displacement_anchor_sub_le h (s := z) (fun r hr => hC r z hr) r q
        ((le_max_left _ _).trans hz₁) ((le_max_left _ _).trans hz₂) x
      rw [Real.coe_toNNReal _ (add_nonneg hD hM), Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖f r x (m r s) - f q x (m q s)‖ ≤ _
      calc
        _ ≤ ‖f r x (m r s) - f r x z‖ + ‖f r x z - f q x z‖ +
              ‖f q x z - f q x (m q s)‖ := by
          rw [show f r x (m r s) - f q x (m q s) =
              (f r x (m r s) - f r x z + (f r x z - f q x z)) +
                (f q x z - f q x (m q s)) by ring]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ D * ‖(m r s : ℝ) - z‖ + M * ‖(r : ℝ) - q‖ +
              D * ‖(z : ℝ) - m q s‖ := add_le_add (add_le_add hd₁ hd₃) hd₂
        _ = D * ‖(m r s : ℝ) - m q s‖ + M * ‖(r : ℝ) - q‖ := by
          have he : ‖(m r s : ℝ) - z‖ + ‖(z : ℝ) - m q s‖ =
              ‖(m r s : ℝ) - m q s‖ := by
            change ‖(m r s : ℝ) - max (m r s : ℝ) (m q s : ℝ)‖ +
                ‖max (m r s : ℝ) (m q s : ℝ) - (m q s : ℝ)‖ = _
            rcases le_total (m r s : ℝ) (m q s : ℝ) with hh | hh
            · rw [max_eq_right hh, sub_self, norm_zero, add_zero]
            · rw [max_eq_left hh, sub_self, norm_zero, zero_add]
          rw [← he, mul_add]
          ring
        _ ≤ (D + M) * ‖(r : ℝ) - q‖ := by
          rw [add_mul]
          apply add_le_add_left _ _
          apply mul_le_mul_of_nonneg_left _ hD
          simpa only [m, id_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
            (LipschitzWith.id.max_const (s : ℝ)).dist_le_mul (r : ℝ) (q : ℝ)

/-- The terminal characteristic Jacobian depends continuously on its starting point and time. -/
theorem continuous_finiteConstraintJacobian_to_terminal {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x => b (q, x))) (ha : a ≤ T)
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E))) :
    Continuous (fun p : Icc a T × E => finiteConstraintJacobian h η p.1 p.2 T) := by
  let cl := projIcc a T ha
  let G (p : Icc a T × E) (q : ℝ) : ℝ :=
    η * fderiv ℝ b ((cl q : ℝ), p.2 +
      finiteConstraintDisplacement h η p.1 p.2 (max (p.1 : ℝ) (cl q : ℝ)) • d) (0, d)
  have hcl : Continuous cl := continuous_projIcc
  have hcl' : Continuous (fun q => (cl q : ℝ)) := continuous_subtypeVal.comp hcl
  have hG : Continuous (Function.uncurry G) := by
    have hd := (continuous_displacement_clamped (η := η) h hb ha).comp
      (((continuous_fst.comp continuous_fst).prodMk (hcl.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
    exact continuous_const.mul (hc.comp_continuous
      ((hcl'.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_fst).add (hd.smul continuous_const)))
      (fun p => ⟨(cl p.2).2, mem_univ _⟩))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := T) hG (continuous_subtypeVal.comp continuous_fst)
  have he (p : Icc a T × E) :
      finiteConstraintJacobian h η p.1 p.2 T = Real.exp (-(∫ q in T..(p.1 : ℝ), G p q)) := by
    rw [finiteConstraintJacobian, ← intervalIntegral.integral_symm]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.1.2.2]
    intro q hq
    have hq' : q ∈ Icc a T := ⟨p.1.2.1.trans hq.1, hq.2⟩
    simp only [G, cl, projIcc_of_mem _ hq', max_eq_right hq.1, finiteConstraintFlow]
  simp_rw [he]
  exact Real.continuous_exp.comp hi.neg

/-- A terminal test with a continuous derivative in the angular direction has a
continuous directional derivative after backward transport. -/
theorem hasDerivAt_finiteConstraintBackwardTest_of_directional
    (ha : a ≤ T)
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (φ Dφ : E → ℝ) (hφ : ∀ x, HasDerivAt (fun u : ℝ => φ (x + u • d)) (Dφ x) 0)
    (r : Icc a T) (x : E) :
    HasDerivAt (fun u : ℝ =>
      finiteConstraintBackwardTest h η ⟨T, ha, le_rfl⟩ φ r (x + u • d))
      (finiteConstraintJacobian h η r x T * Dφ (finiteConstraintFlow h η r T x)) 0 := by
  let s : Icc a T := ⟨T, ha, le_rfl⟩
  let U (u : ℝ) := u + finiteConstraintDisplacement h η r (x + u • d) T
  have hU := hasDerivAt_finiteConstraintOffset (η := η) h hc r s r.2.2 x
  change HasDerivAt U (finiteConstraintJacobian h η r x T) 0 at hU
  have he (u : ℝ) : x + u • d + finiteConstraintDisplacement h η r (x + u • d) T • d =
      finiteConstraintFlow h η r T x + (U u - U 0) • d := by
    simp only [U, finiteConstraintFlow, zero_smul, add_zero, zero_add, add_smul, sub_smul]
    abel
  have hz : U 0 - U 0 = 0 := sub_self _
  have houter := hφ (finiteConstraintFlow h η r T x)
  rw [← hz] at houter
  have hh := houter.comp 0 (hU.sub_const (U 0))
  simpa only [Function.comp_def, he, finiteConstraintBackwardTest, finiteConstraintFlow,
    mul_comm] using hh

/-- A test with continuous angular derivative, constant on the characteristics, has
the corresponding backward time derivative even at the two slab endpoints. -/
theorem hasDerivWithinAt_of_constant_on_finiteConstraintFlow (ha : a ≤ T)
    (ψ D : Icc a T → E → ℝ)
    (hD : ∀ x, Continuous (fun p : Icc a T × ℝ => D p.1 (x + p.2 • d)))
    (hd : ∀ q x, HasDerivAt (fun u : ℝ => ψ q (x + u • d)) (D q x) 0)
    (hψ : ∀ r q : Icc a T, ∀ x, ψ q (finiteConstraintFlow h η r q x) = ψ r x)
    (r : Icc a T) (x : E) :
    HasDerivWithinAt (fun t => ψ (projIcc a T ha t) x)
      (-(η * b (r, x)) * D r x) (Icc a T) r := by
  let cl := projIcc a T ha
  let γ := finiteConstraintDisplacement h η r x
  have hγ : ContinuousOn γ (Icc a T) := fun q hq =>
    (hasDerivWithinAt_finiteConstraintDisplacement (η := η) h r x hq).continuousWithinAt
  have hz : γ r = 0 := finite_constraint_displacement_self h r x
  let G (q v : ℝ) := D (cl q) (x + (v * γ (cl q)) • d)
  have hc : Continuous cl := continuous_projIcc
  have hγc : Continuous (fun q => γ (cl q)) :=
    hγ.comp_continuous (continuous_subtypeVal.comp hc) (fun q => (cl q).2)
  have hG : Continuous (Function.uncurry G) := (hD x).comp
    ((hc.comp continuous_fst).prodMk (continuous_snd.mul (hγc.comp continuous_fst)))
  let M (q : ℝ) := ∫ v in (0 : ℝ)..1, G q v
  have hM : Continuous M :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 1
  have hMc : M r = D r x := by
    simp only [M, G, cl, projIcc_of_mem _ r.2, hz, mul_zero, zero_smul, add_zero,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have he (q : ℝ) (hq : q ∈ Icc a T) :
      ψ (cl q) x - ψ r x = -(γ q * M q) := by
    have hclq : cl q = ⟨q, hq⟩ := projIcc_of_mem _ hq
    let F (v : ℝ) := ψ (cl q) (x + (v * γ q) • d)
    have hF (v : ℝ) : HasDerivAt F (γ q * G q v) v := by
      have hinner : HasDerivAt (fun u : ℝ => (u - v) * γ q) (γ q) v := by
        simpa only [one_mul] using ((hasDerivAt_id' v).sub_const v).mul_const (γ q)
      have hh := hd (cl q) (x + (v * γ q) • d)
      rw [← show (v - v) * γ q = 0 by rw [sub_self, zero_mul]] at hh
      have heq (u : ℝ) : x + (v * γ q) • d + ((u - v) * γ q) • d =
          x + (u * γ q) • d := by
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      have hder := hh.comp v hinner
      simpa only [Function.comp_def, heq, G, hclq, F, mul_comm] using hder
    have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hF v)
      ((continuous_const.mul (hG.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hu
    have ht : F 1 = ψ r x := by
      simpa only [F, one_mul, finiteConstraintFlow, hclq, γ] using hψ r ⟨q, hq⟩ x
    have hb : F 0 = ψ (cl q) x := by simp only [F, zero_mul, zero_smul, add_zero]
    rw [ht, hb] at hu
    change γ q * M q = _ at hu
    linarith
  have hr : cl r = r := projIcc_of_mem _ r.2
  have hg := hasDerivWithinAt_finiteConstraintDisplacement (η := η) h r x r.2
  change HasDerivWithinAt γ (η * b (r, x + γ r • d)) (Icc a T) r at hg
  rw [hz, zero_smul, add_zero, hasDerivWithinAt_iff_tendsto_slope] at hg
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hm : Tendsto M (𝓝[Icc a T \ {(r : ℝ)}] (r : ℝ)) (𝓝 (M r)) :=
    hM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hMc] at hm
  apply (hg.neg.mul hm).congr'
  filter_upwards [self_mem_nhdsWithin (s := Icc a T \ {(r : ℝ)})] with q hq
  change -(slope γ (r : ℝ) q) * M q = slope (fun t => ψ (cl t) x) (r : ℝ) q
  simp only [slope, smul_eq_mul, vsub_eq_sub, hz, sub_zero, hr, he q hq.1]
  ring

end Lift

section Separation

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {z : X → ℝ}

private theorem integrable_mul_continuousMap (hz : Integrable z μ) (g : C(X, ℝ)) :
    Integrable (fun p => z p * g p) μ := by
  simpa only [mul_comm] using
    hz.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)

private theorem ae_eq_zero_of_continuousMap_pairing (hz : Integrable z μ)
    (h : ∀ g : C(X, ℝ), ∫ x, z x * g x ∂μ = 0) : z =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hz
  intro F hF
  let g (n : ℕ) : C(X, ℝ) := ⟨fun x => hF.apprSeq n x,
    NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩
  have hlim (x : X) : Tendsto (fun n => z x * g n x) atTop (𝓝 (F.indicator z x)) := by
    have hpt := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have hpt' := (tendsto_const_nhds (x := z x) (f := atTop (α := ℕ))).mul (NNReal.continuous_coe.continuousAt.tendsto.comp hpt)
    change Tendsto (fun n => z x * (hF.apprSeq n x : ℝ)) atTop
      (𝓝 (F.indicator z x))
    by_cases hx : x ∈ F
    · simpa only [Function.comp_def, indicator_of_mem hx, NNReal.coe_one, mul_one] using hpt'
    · simpa only [Function.comp_def, indicator_of_notMem hx, NNReal.coe_zero, mul_zero] using hpt'
  have hdc := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => ‖z x‖)
    (fun n => (integrable_mul_continuousMap hz (g n)).aestronglyMeasurable)
    hz.norm
    (fun n => ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ g n x from (hF.apprSeq n x).2)]
      exact mul_le_of_le_one_right (norm_nonneg _) (HasOuterApproxClosed.apprSeq_apply_le_one hF n x))
    (ae_of_all _ hlim)
  rw [integral_indicator hF.measurableSet] at hdc
  simp_rw [h (g _)] at hdc
  exact (tendsto_nhds_unique tendsto_const_nhds hdc).symm

private theorem continuous_integral_mul_continuousMap (hz : Integrable z μ) :
    Continuous (fun g : C(X, ℝ) => ∫ x, z x * g x ∂μ) := by
  let C := ∫ x, ‖z x‖ ∂μ
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  apply (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC,
    ← integral_sub (integrable_mul_continuousMap hz f) (integrable_mul_continuousMap hz g)]
  calc
    _ ≤ ∫ x, ‖z x * f x - z x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖z x‖ * ‖f - g‖ ∂μ := by
      apply integral_mono
        ((integrable_mul_continuousMap hz f).sub (integrable_mul_continuousMap hz g)).norm
        (hz.norm.mul_const _)
      intro x
      change ‖z x * f x - z x * g x‖ ≤ ‖z x‖ * ‖f - g‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm x) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- Continuous multiplicative test functions that separate points determine an integrable
real density on a compact metric space. -/
theorem ae_eq_zero_of_separating_continuous_pairings (hz : Integrable z μ)
    (S : Submonoid C(X, ℝ)) (hS : ∀ x y, x ≠ y → ∃ f ∈ S, (f : C(X, ℝ)) x ≠ f y)
    (h : ∀ g ∈ S, ∫ x, z x * (g : C(X, ℝ)) x ∂μ = 0) : z =ᵐ[μ] 0 := by
  let A := Algebra.adjoin ℝ (S : Set C(X, ℝ))
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, hf, hne⟩ := hS x y hxy
    exact ⟨f, ⟨f, Algebra.subset_adjoin hf, rfl⟩, hne⟩
  let I : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, z x * g x ∂μ
      map_add' := fun f g => by
        simp only [add_apply, mul_add]
        exact integral_add (integrable_mul_continuousMap hz f) (integrable_mul_continuousMap hz g)
      map_smul' := fun c f => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm (z _)]
        exact integral_const_mul c _ }
  have hIA : (A : Set C(X, ℝ)) ⊆ I.ker := by
    change A.toSubmodule ≤ I.ker
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    exact fun f hf => h f hf
  apply ae_eq_zero_of_continuousMap_pairing hz
  intro g
  have hclosed : IsClosed (I.ker : Set C(X, ℝ)) :=
    isClosed_eq (continuous_integral_mul_continuousMap hz) continuous_const
  exact closure_minimal hIA hclosed
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hA g)

end Separation

section WeakTests

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {a T : ℝ} (ha : a ≤ T)
variable (shift : ℝ → X → X)

/-- A test and its continuous time and angular derivatives on a closed slab. The
test vanishes at the final time, so the weak identity retains only the initial trace. -/
structure FiniteConstraintWeakTest where
  value : C(Icc a T × X, ℝ)
  time : C(Icc a T × X, ℝ)
  angle : C(Icc a T × X, ℝ)
  time_deriv (p : Icc a T × X) :
    HasDerivWithinAt (fun q => value (projIcc a T ha q, p.2)) (time p) (Icc a T) p.1
  angle_deriv (p : Icc a T × X) :
    HasDerivAt (fun u => value (p.1, shift u p.2)) (angle p) 0
  terminal (x : X) : value (⟨T, ha, le_rfl⟩, x) = 0

/-- Distributional divergence-form transport on a time slab, with the initial
trace included in the integration-by-parts identity. -/
@[expose] def IsWeakFiniteConstraintSolution [MeasurableSpace X]
    (ν : Measure (Icc a T × X)) (σ : Measure X) (c : Icc a T × X → ℝ)
    (z : Icc a T × X → ℝ) (g : X → ℝ) : Prop :=
  ∀ φ : FiniteConstraintWeakTest ha shift,
    (∫ p, z p * (φ.time p + c p * φ.angle p) ∂ν) =
      -(∫ x, g x * φ.value (⟨a, le_rfl, ha⟩, x) ∂σ)

private def directionalTerminalTests (shift_zero : ∀ x, shift 0 x = x) :
    Submonoid C(X, ℝ) where
  carrier := {φ | ∃ D : C(X, ℝ), ∀ x, HasDerivAt (fun u => φ (shift u x)) (D x) 0}
  one_mem' := ⟨0, fun _ => hasDerivAt_const _ _⟩
  mul_mem' := by
    rintro φ ψ ⟨Dφ, hφ⟩ ⟨Dψ, hψ⟩
    exact ⟨Dφ * ψ + φ * Dψ, fun x => by
      have hh := (hφ x).mul (hψ x)
      change HasDerivAt (fun u => φ (shift u x) * ψ (shift u x)) _ 0 at hh
      simpa only [add_apply, mul_apply, shift_zero, mul_comm, add_comm] using hh⟩

omit [CompactSpace X] in
private theorem directionalTerminalTests_separate
    (hshift : Continuous (Function.uncurry shift)) (hzero : ∀ x, shift 0 x = x)
    (hadd : ∀ u v x, shift u (shift v x) = shift (u + v) x) :
    ∀ x y : X, x ≠ y → ∃ φ ∈ directionalTerminalTests shift hzero, φ x ≠ φ y := by
  intro x y hxy
  let f (w : X) := dist w x
  let A (e : ℝ) (w : X) := ∫ s in (0 : ℝ)..1, f (shift (e * s) w)
  have hA : Continuous (Function.uncurry A) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_id.dist continuous_const).comp
      (hshift.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))
  have hA0 (w : X) : A 0 w = f w := by
    simp only [A, zero_mul, hzero, intervalIntegral.integral_const, sub_zero, one_smul]
  have hne : A 0 x ≠ A 0 y := by
    rw [hA0, hA0]
    change dist x x ≠ dist y x
    rw [dist_self]
    exact (dist_ne_zero.mpr hxy.symm).symm
  have hx : Continuous (fun e => A e x) := hA.comp (continuous_id.prodMk continuous_const)
  have hy : Continuous (fun e => A e y) := hA.comp (continuous_id.prodMk continuous_const)
  have hnear : ∀ᶠ e in 𝓝 (0 : ℝ), A e x ≠ A e y :=
    (isOpen_ne_fun hx hy).mem_nhds hne
  obtain ⟨e, he, hsep⟩ : ∃ e : ℝ, 0 < e ∧ A e x ≠ A e y := by
    have hE := hnear.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hj : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact (hj.and hE).exists
  let φ : C(X, ℝ) := ⟨A e, hA.comp (continuous_const.prodMk continuous_id)⟩
  let D : C(X, ℝ) := ⟨fun w => (f (shift e w) - f w) / e,
    (((continuous_id.dist continuous_const).comp
      (hshift.comp (continuous_const.prodMk continuous_id))).sub
      (continuous_id.dist continuous_const)).div_const e⟩
  refine ⟨φ, ⟨D, ?_⟩, hsep⟩
  intro w
  let k (t : ℝ) := f (shift t w)
  have hk : Continuous k :=
    (continuous_id.dist continuous_const).comp (hshift.comp (continuous_id.prodMk continuous_const))
  have hd (t : ℝ) : HasDerivAt (fun u => ∫ q in (0 : ℝ)..u, k q) (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hde : HasDerivAt (fun u => ∫ q in (0 : ℝ)..u, k q) (k e) (e + 0) := by
    simpa only [add_zero] using hd e
  have hder := ((hde.comp 0 ((hasDerivAt_id' 0).const_add e)).sub (hd 0)).div_const e
  have heq (u : ℝ) : φ (shift u w) =
      ((∫ q in (0 : ℝ)..(e + u), k q) - ∫ q in (0 : ℝ)..u, k q) / e := by
    change (∫ s in (0 : ℝ)..1, f (shift (e * s) (shift u w))) = _
    simp_rw [hadd]
    change (∫ s in (0 : ℝ)..1, k (e * s + u)) = _
    rw [intervalIntegral.integral_comp_mul_left (fun t => k (t + u)) he.ne']
    simp only [mul_zero, mul_one]
    rw [intervalIntegral.integral_comp_add_right]
    simp only [zero_add, smul_eq_mul]
    rw [intervalIntegral.integral_interval_sub_left (hk.intervalIntegrable 0 (e + u))
      (hk.intervalIntegrable 0 u), div_eq_inv_mul, mul_comm]
  have hder' : HasDerivAt
      (fun u => ((∫ q in (0 : ℝ)..(e + u), k q) - ∫ q in (0 : ℝ)..u, k q) / e)
      (D w) 0 := by
    change HasDerivAt
      (fun u => ((∫ q in (0 : ℝ)..(e + u), k q) - ∫ q in (0 : ℝ)..u, k q) / e)
      ((k e * 1 - k 0) / e) 0 at hder
    change HasDerivAt _ ((k e - f w) / e) 0
    simpa only [mul_one, k, hzero] using hder
  exact (funext heq).symm ▸ hder'

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [BorelSpace X] in
private theorem weak_pairing_of_backward_test {ν : Measure (Icc a T × X)} {σ : Measure X}
    {c : Icc a T × X → ℝ} {z : Icc a T × X → ℝ} {g : X → ℝ}
    (hz : IsWeakFiniteConstraintSolution ha shift ν σ c z g)
    (k : C(Icc a T, ℝ)) (ψ D : C(Icc a T × X, ℝ))
    (ht : ∀ p : Icc a T × X,
      HasDerivWithinAt (fun q => ψ (projIcc a T ha q, p.2)) (-(c p * D p)) (Icc a T) p.1)
    (hd : ∀ p : Icc a T × X, HasDerivAt (fun u => ψ (p.1, shift u p.2)) (D p) 0)
    (hc : Continuous c) :
    (∫ p, z p * (k p.1 * ψ p) ∂ν) =
      (∫ q in a..T, k (projIcc a T ha q)) *
        (∫ x, g x * ψ (⟨a, le_rfl, ha⟩, x) ∂σ) := by
  let G (q : ℝ) := ∫ v in T..q, k (projIcc a T ha v)
  have hk : Continuous (fun q => k (projIcc a T ha q)) :=
    k.continuous.comp continuous_projIcc
  have hG (q : ℝ) : HasDerivAt G (k (projIcc a T ha q)) q :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable T q)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun q => (hG q).continuousAt
  let G' : C(Icc a T × X, ℝ) :=
    ⟨fun p => G p.1, hGc.comp (continuous_subtypeVal.comp continuous_fst)⟩
  let k' : C(Icc a T × X, ℝ) := ⟨fun p => k p.1, k.continuous.comp continuous_fst⟩
  let c' : C(Icc a T × X, ℝ) :=
    ⟨fun p => c p * D p, hc.mul D.continuous⟩
  let φ : FiniteConstraintWeakTest ha shift :=
    { value := G' * ψ
      time := k' * ψ - G' * c'
      angle := G' * D
      time_deriv := fun p => by
        have hcomp : HasDerivWithinAt (fun q => G (projIcc a T ha q : ℝ)) (k p.1)
            (Icc a T) p.1 := by
          have he : projIcc a T ha (p.1 : ℝ) = p.1 := projIcc_of_mem _ p.1.2
          apply ((hG p.1).hasDerivWithinAt.congr (fun q hq => by
            simp only [projIcc_of_mem _ hq]) (by simp only [he])).congr_deriv
          rw [he]
        have hh := hcomp.mul (ht p)
        change HasDerivWithinAt (fun q => G (projIcc a T ha q) *
          ψ (projIcc a T ha q, p.2)) _ _ _ at hh
        have he : projIcc a T ha (p.1 : ℝ) = p.1 := projIcc_of_mem _ p.1.2
        simpa only [G', k', c', mul_apply, sub_apply, ContinuousMap.coe_mk,
          mul_neg, ← sub_eq_add_neg, he, mul_comm (ψ p)] using hh
      angle_deriv := fun p => by
        simpa only [G', mul_apply, ContinuousMap.coe_mk] using (hd p).const_mul (G p.1)
      terminal := fun x => by
        change G T * ψ (⟨T, ha, le_rfl⟩, x) = 0
        simp only [G, intervalIntegral.integral_same, zero_mul] }
  have hp (p : Icc a T × X) : φ.time p + c p * φ.angle p = k p.1 * ψ p := by
    simp only [φ, G', k', c', mul_apply, sub_apply, ContinuousMap.coe_mk]
    ring
  have hweak := hz φ
  simp_rw [hp] at hweak
  rw [hweak]
  change -(∫ x, g x * (G a * ψ (⟨a, le_rfl, ha⟩, x)) ∂σ) = _
  simp_rw [mul_left_comm (g _), integral_const_mul]
  rw [← neg_mul]
  dsimp only [G]
  rw [intervalIntegral.integral_symm, neg_neg]

private theorem ae_eq_zero_of_backward_pairings
    {ν : Measure (Icc a T × X)} {z : Icc a T × X → ℝ} (hz : Integrable z ν)
    (F : Icc a T × X → X) (hF : Continuous F)
    (hinj : ∀ t, Function.Injective (fun x => F (t, x)))
    (hshift : Continuous (Function.uncurry shift)) (hzero : ∀ x, shift 0 x = x)
    (hadd : ∀ u v x, shift u (shift v x) = shift (u + v) x)
    (h : ∀ (k : C(Icc a T, ℝ)) (φ : C(X, ℝ)),
      φ ∈ directionalTerminalTests shift hzero → ∫ p, z p * (k p.1 * φ (F p)) ∂ν = 0) :
    z =ᵐ[ν] 0 := by
  let f (k : C(Icc a T, ℝ)) (φ : C(X, ℝ)) : C(Icc a T × X, ℝ) :=
    ⟨fun p => k p.1 * φ (F p), (k.continuous.comp continuous_fst).mul (φ.continuous.comp hF)⟩
  let S : Submonoid C(Icc a T × X, ℝ) :=
    { carrier := {u | ∃ k φ, φ ∈ directionalTerminalTests shift hzero ∧ u = f k φ}
      one_mem' := ⟨1, 1, (directionalTerminalTests shift hzero).one_mem, by ext; simp [f]⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, φ₁, hφ₁, rfl⟩ ⟨k₂, φ₂, hφ₂, rfl⟩
        refine ⟨k₁ * k₂, φ₁ * φ₂, (directionalTerminalTests shift hzero).mul_mem hφ₁ hφ₂, ?_⟩
        ext p
        simp only [f, mul_apply, ContinuousMap.coe_mk]
        ring }
  apply ae_eq_zero_of_separating_continuous_pairings hz S
  · intro p q hpq
    rcases eq_or_ne p.1 q.1 with he | he
    · have hn : F p ≠ F q := by
        rcases p with ⟨t, x⟩
        rcases q with ⟨u, y⟩
        change t = u at he
        subst u
        exact fun hxy => hpq (Prod.ext rfl (hinj t hxy))
      obtain ⟨φ, hφ, hne⟩ := directionalTerminalTests_separate shift hshift hzero hadd _ _ hn
      exact ⟨f 1 φ, ⟨1, φ, hφ, rfl⟩, by simpa [f] using hne⟩
    · let k : C(Icc a T, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
      exact ⟨f k 1, ⟨k, 1, (directionalTerminalTests shift hzero).one_mem, rfl⟩,
        by simpa [f, k] using fun hh => he (Subtype.ext hh)⟩
  · rintro _ ⟨k, φ, hφ, rfl⟩
    exact h k φ hφ

end WeakTests

section Torus

open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {P a T η : ℝ} {B L : ℝ≥0}
variable {v : ℝ × ℝ} {S : Set V}

private theorem torusQuotient_add (x y : ℝ × ℝ) :
    finiteConstraintTorusQuotient P (x + y) =
      finiteConstraintTorusQuotient P x + finiteConstraintTorusQuotient P y :=
  Prod.ext (AddCircle.coe_add P x.1 y.1) (AddCircle.coe_add P x.2 y.2)

private theorem torusQuotient_zero : finiteConstraintTorusQuotient P 0 = 0 :=
  Prod.ext (AddCircle.coe_zero P) (AddCircle.coe_zero P)

/-- Angular translation by a real multiple of the transport direction on the two
periodic angles, with the transverse coordinate carried along unchanged. -/
@[expose] def finiteConstraintTorusShift (v : ℝ × ℝ) (u : ℝ)
    (x : (AddCircle P × AddCircle P) × S) : (AddCircle P × AddCircle P) × S :=
  (x.1 + finiteConstraintTorusQuotient P (u • v), x.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem torusShift_zero (x : (AddCircle P × AddCircle P) × S) :
    finiteConstraintTorusShift v 0 x = x := by
  simp only [finiteConstraintTorusShift, zero_smul, torusQuotient_zero, add_zero]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem torusShift_add (u w : ℝ) (x : (AddCircle P × AddCircle P) × S) :
    finiteConstraintTorusShift v u (finiteConstraintTorusShift v w x) =
      finiteConstraintTorusShift v (u + w) x := by
  simp only [finiteConstraintTorusShift, add_smul, torusQuotient_add, add_assoc]
  rw [add_comm (finiteConstraintTorusQuotient P (w • v))]

private theorem torus_quotient_open :
    IsOpenQuotientMap (finiteConstraintTorusQuotient P) :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk)

omit [NormedSpace ℝ V] in
private theorem continuous_torusShift :
    Continuous (Function.uncurry (finiteConstraintTorusShift (S := S) (P := P) v)) :=
  (continuous_fst.comp continuous_snd).add
    (torus_quotient_open.continuous.comp (continuous_fst.smul continuous_const)) |>.prodMk
      (continuous_snd.comp continuous_snd)

variable (β : ℝ × ((AddCircle P × AddCircle P) × V) → ℝ)
local notation "E" => ((ℝ × ℝ) × V)
local notation "X" => ((AddCircle P × AddCircle P) × S)
local notation "d" => ((v, 0) : E)
/-- The periodic lift of a coefficient on the angular torus with a transverse parameter. -/
@[expose] def finiteConstraintTorusLiftCoefficient (q : ℝ × E) : ℝ :=
  β (q.1, finiteConstraintTorusQuotient P q.2.1, q.2.2)

local notation "liftB" => finiteConstraintTorusLiftCoefficient β
variable (h : FiniteConstraintCoefficient a T
  ((v, (0 : V)) : (ℝ × ℝ) × V) (finiteConstraintTorusLiftCoefficient (P := P) β) B L)

private noncomputable def torusRepresentative (θ : AddCircle P × AddCircle P) : ℝ × ℝ :=
  (finite_constraint_torus_quotient_surjective P θ).choose

private theorem torusRepresentative_spec (θ : AddCircle P × AddCircle P) :
    finiteConstraintTorusQuotient P (torusRepresentative θ) = θ :=
  (finite_constraint_torus_quotient_surjective P θ).choose_spec

private def torusLift (x : (ℝ × ℝ) × S) : E := (x.1, x.2)

private def torusProject (x : (ℝ × ℝ) × S) : X :=
  (finiteConstraintTorusQuotient P x.1, x.2)

omit [NormedSpace ℝ V] in
private theorem torusPeriod (x y : ℝ × ℝ)
    (hxy : finiteConstraintTorusQuotient P y = finiteConstraintTorusQuotient P x)
    (q : ℝ) (z : E) : liftB (q, z + ((y - x), (0 : V))) = liftB (q, z) := by
  have hzero : finiteConstraintTorusQuotient P (y - x) = 0 := by
    have hh := torusQuotient_add (P := P) x (y - x)
    rw [add_sub_cancel, hxy] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  change β (q, finiteConstraintTorusQuotient P (z.1 + (y - x)), z.2 + 0) =
    β (q, finiteConstraintTorusQuotient P z.1, z.2)
  rw [torusQuotient_add, hzero, add_zero, add_zero]

include h

private theorem torus_displacement_rep (r s : Icc a T) (x y : ℝ × ℝ) (w : V)
    (hxy : finiteConstraintTorusQuotient P y = finiteConstraintTorusQuotient P x) :
    finiteConstraintDisplacement h η r (y, w) s =
      finiteConstraintDisplacement h η r (x, w) s := by
  let γ := finiteConstraintDisplacement h η r (x, w)
  have he (q : ℝ) : (y, w) + γ q • d = ((x, w) + γ q • d) + (y - x, 0) := by
    apply Prod.ext
    · change y + γ q • v = x + γ q • v + (y - x)
      abel
    · simp
  have hd (q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt γ (η * liftB (q, (y, w) + γ q • d)) (Icc a T) q := by
    rw [he, torusPeriod β x y hxy]
    exact hasDerivWithinAt_finiteConstraintDisplacement h r (x, w) hq
  exact finite_constraint_displacement_eqOn h r (y, w)
    (fun q hq => hasDerivWithinAt_finiteConstraintDisplacement h r (y, w) hq) hd
    (by simp only [γ, finite_constraint_displacement_self]) s.2

/-- The finite-constraint characteristic on the two-angle torus with a passive
transverse parameter in a subset of a real normed space. -/
noncomputable def finiteConstraintTorusTransverseFlow (η : ℝ)
    (r s : Icc a T) (x : X) : X :=
  finiteConstraintTorusShift v
    (finiteConstraintDisplacement h η r (torusRepresentative x.1, (x.2 : V)) s) x

private theorem torus_transverse_flow_apply (r s : Icc a T) (x : (ℝ × ℝ) × S) :
    finiteConstraintTorusTransverseFlow β h η r s (torusProject x) =
      torusProject (x.1 + finiteConstraintDisplacement h η r (torusLift x) s • v, x.2) := by
  have he := torus_displacement_rep (η := η) β h r s x.1
    (torusRepresentative (finiteConstraintTorusQuotient P x.1)) (x.2 : V)
    (torusRepresentative_spec _)
  simp only [finiteConstraintTorusTransverseFlow, finiteConstraintTorusShift,
    torusProject, torusLift, he, torusQuotient_add]

omit h [NormedSpace ℝ V] in
private theorem torus_project_open : IsOpenQuotientMap (torusProject (P := P) (S := S)) :=
  torus_quotient_open.prodMap IsOpenQuotientMap.id

private theorem torus_transverse_flow_comp (r q s : Icc a T) (θ : X) :
    finiteConstraintTorusTransverseFlow β h η q s
      (finiteConstraintTorusTransverseFlow β h η r q θ) =
    finiteConstraintTorusTransverseFlow β h η r s θ := by
  obtain ⟨x, rfl⟩ := torus_project_open.surjective θ
  rw [torus_transverse_flow_apply, torus_transverse_flow_apply, torus_transverse_flow_apply]
  have hl :
      torusLift (x.1 + finiteConstraintDisplacement h η r (torusLift x) q • v, x.2) =
        finiteConstraintFlow h η r q (torusLift x) := by
    simp only [torusLift, finiteConstraintFlow, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  rw [hl, displacement_comp h r q s (torusLift x), add_smul, add_assoc]

private theorem torus_transverse_flow_self (r : Icc a T) (θ : X) :
    finiteConstraintTorusTransverseFlow β h η r r θ = θ := by
  rw [finiteConstraintTorusTransverseFlow, finite_constraint_displacement_self, torusShift_zero]

private theorem continuous_torus_transverse_flow {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x))) (ha : a ≤ T) :
    Continuous (fun p : Icc a T × X =>
      finiteConstraintTorusTransverseFlow β h η p.1 ⟨T, ha, le_rfl⟩ p.2) := by
  rw [(IsOpenQuotientMap.id.prodMap torus_project_open).isQuotientMap.continuous_iff]
  have hl : Continuous (torusLift (S := S)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hg := (continuous_displacement_to_terminal (η := η) h hb ha).comp
    (continuous_fst.prodMk (hl.comp continuous_snd))
  have hcont := (continuous_fst.comp continuous_snd).add (hg.smul (continuous_const (y := v)))
  change Continuous (fun p : Icc a T × ((ℝ × ℝ) × S) =>
    finiteConstraintTorusTransverseFlow β h η p.1 ⟨T, ha, le_rfl⟩ (torusProject p.2))
  simp_rw [torus_transverse_flow_apply]
  exact torus_project_open.continuous.comp (hcont.prodMk (continuous_snd.comp continuous_snd))

private noncomputable def torusTerminalJacobian (η : ℝ) (r : Icc a T) (x : X) : ℝ :=
  finiteConstraintJacobian h η r (torusRepresentative x.1, (x.2 : V)) T

private theorem torusTerminalJacobian_apply (ha : a ≤ T) (r : Icc a T)
    (x : (ℝ × ℝ) × S) :
    torusTerminalJacobian β h η r (torusProject x) =
      finiteConstraintJacobian h η r (torusLift x) T := by
  let s : Icc a T := ⟨T, ha, le_rfl⟩
  let y := torusRepresentative (finiteConstraintTorusQuotient P x.1)
  have hy : finiteConstraintTorusQuotient P y = finiteConstraintTorusQuotient P x.1 :=
    torusRepresentative_spec _
  have he : (x.1, (x.2 : V)) + (y - x.1, 0) = (y, (x.2 : V)) :=
    Prod.ext (by change x.1 + (y - x.1) = y; abel) (add_zero _)
  have H := finite_constraint_jacobian_add_of_period (η := η) h r s (x.1, (x.2 : V))
    (y - x.1, 0) (fun q _ z => torusPeriod β _ _ hy q z)
  rw [he] at H
  exact H

private theorem continuous_torusTerminalJacobian {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x))) (ha : a ≤ T)
    (hc : ContinuousOn (fun q => fderiv ℝ liftB q (0, d)) ((Icc a T) ×ˢ (univ : Set E))) :
    Continuous (fun p : Icc a T × X => torusTerminalJacobian β h η p.1 p.2) := by
  rw [(IsOpenQuotientMap.id.prodMap torus_project_open).isQuotientMap.continuous_iff]
  have hl : Continuous (torusLift (S := S)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  change Continuous (fun p : Icc a T × ((ℝ × ℝ) × S) =>
    torusTerminalJacobian β h η p.1 (torusProject p.2))
  simp_rw [torusTerminalJacobian_apply β h ha]
  exact (continuous_finiteConstraintJacobian_to_terminal (η := η) h hb ha hc).comp
    (continuous_fst.prodMk (hl.comp continuous_snd))

omit h in
private noncomputable def extendTorusTerminal (φ : X → ℝ) (y : E) : ℝ :=
  if hw : y.2 ∈ S then φ (finiteConstraintTorusQuotient P y.1, ⟨y.2, hw⟩) else 0

omit h in
private theorem extendTorusTerminal_shift (φ : X → ℝ) (y : E) (u : ℝ) :
    extendTorusTerminal φ (y + u • d) =
      if hw : y.2 ∈ S then
        φ (finiteConstraintTorusShift v u (finiteConstraintTorusQuotient P y.1, ⟨y.2, hw⟩))
      else 0 := by
  rcases y with ⟨y, w⟩
  simp only [extendTorusTerminal, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    finiteConstraintTorusShift, torusQuotient_add]

private theorem backward_test_torus_derivatives {K : ℝ≥0}
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x))) (ha : a ≤ T)
    (hc : ContinuousOn (fun q => fderiv ℝ liftB q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (φ Dφ : C(X, ℝ))
    (hφ : ∀ x, HasDerivAt (fun u => φ (finiteConstraintTorusShift v u x)) (Dφ x) 0) :
    ∃ ψ D : C(Icc a T × X, ℝ),
      (∀ p, ψ p = φ (finiteConstraintTorusTransverseFlow β h η p.1 ⟨T, ha, le_rfl⟩ p.2)) ∧
      (∀ p : Icc a T × X, HasDerivWithinAt (fun q => ψ (projIcc a T ha q, p.2))
        (-(η * β (p.1, p.2.1, p.2.2) * D p)) (Icc a T) p.1) ∧
      (∀ p : Icc a T × X,
        HasDerivAt (fun u => ψ (p.1, finiteConstraintTorusShift v u p.2)) (D p) 0) := by
  let s : Icc a T := ⟨T, ha, le_rfl⟩
  let Φ := fun p : Icc a T × X => finiteConstraintTorusTransverseFlow β h η p.1 s p.2
  have hΦ : Continuous Φ := continuous_torus_transverse_flow (η := η) β h hb ha
  let ψ : C(Icc a T × X, ℝ) := ⟨φ ∘ Φ, φ.continuous.comp hΦ⟩
  let D : C(Icc a T × X, ℝ) := ⟨fun p => torusTerminalJacobian β h η p.1 p.2 * Dφ (Φ p),
    (continuous_torusTerminalJacobian (η := η) β h hb ha hc).mul (Dφ.continuous.comp hΦ)⟩
  let φ' := extendTorusTerminal (S := S) φ
  let Dφ' := extendTorusTerminal (S := S) Dφ
  let ψ' := finiteConstraintBackwardTest h η s φ'
  let D' (r : Icc a T) (x : E) :=
    finiteConstraintJacobian h η r x T * Dφ' (finiteConstraintFlow h η r T x)
  have hφ' (x : E) : HasDerivAt (fun u : ℝ => φ' (x + u • d)) (Dφ' x) 0 := by
    simp only [φ', extendTorusTerminal_shift]
    by_cases hx : x.2 ∈ S
    · simpa only [Dφ', extendTorusTerminal, dite_eq_left hx] using
        hφ (finiteConstraintTorusQuotient P x.1, ⟨x.2, hx⟩)
    · simp only [Dφ', extendTorusTerminal, dite_eq_right hx]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hψ' (r : Icc a T) (x : E) (hx : x.2 ∈ S) :
      ψ' r x = ψ (r, (finiteConstraintTorusQuotient P x.1, ⟨x.2, hx⟩)) := by
    let y : (ℝ × ℝ) × S := (x.1, ⟨x.2, hx⟩)
    have hf := torus_transverse_flow_apply (η := η) β h r s y
    change ψ' r x = φ (Φ (r, torusProject y))
    rw [show Φ (r, torusProject y) = _ from hf]
    change extendTorusTerminal φ (x + finiteConstraintDisplacement h η r x T • d) = _
    rw [extendTorusTerminal_shift, dite_eq_left hx]
    simp only [torusProject, torusLift, y, Prod.eta, finiteConstraintTorusShift,
      torusQuotient_add, s]
  have hD' (r : Icc a T) (x : E) (hx : x.2 ∈ S) :
      D' r x = D (r, (finiteConstraintTorusQuotient P x.1, ⟨x.2, hx⟩)) := by
    let y : (ℝ × ℝ) × S := (x.1, ⟨x.2, hx⟩)
    have hf := torus_transverse_flow_apply (η := η) β h r s y
    have hj := torusTerminalJacobian_apply (η := η) β h ha r y
    change _ = torusTerminalJacobian β h η r (torusProject y) * Dφ (Φ (r, torusProject y))
    rw [hj, show Φ (r, torusProject y) = _ from hf]
    change finiteConstraintJacobian h η r x T *
      extendTorusTerminal Dφ (x + finiteConstraintDisplacement h η r x T • d) = _
    rw [extendTorusTerminal_shift, dite_eq_left hx]
    simp only [torusProject, torusLift, y, Prod.eta, finiteConstraintTorusShift,
      torusQuotient_add, s]
  have hcD (x : E) : Continuous (fun p : Icc a T × ℝ => D' p.1 (x + p.2 • d)) := by
    by_cases hx : x.2 ∈ S
    · have he (p : Icc a T × ℝ) :
          D' p.1 (x + p.2 • d) =
            D (p.1, finiteConstraintTorusShift v p.2
              (finiteConstraintTorusQuotient P x.1, ⟨x.2, hx⟩)) := by
        have hw : (x + p.2 • d).2 ∈ S := by
          simpa only [Prod.smul_mk, Prod.snd_add, smul_zero, add_zero] using hx
        simpa only [finiteConstraintTorusShift, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
          smul_zero, add_zero, torusQuotient_add] using hD' p.1 (x + p.2 • d) hw
      simp_rw [he]
      exact D.continuous.comp (continuous_fst.prodMk
        (continuous_torusShift.comp (continuous_snd.prodMk continuous_const)))
    · have he (p : Icc a T × ℝ) : D' p.1 (x + p.2 • d) = 0 := by
        have hw : (finiteConstraintFlow h η p.1 T (x + p.2 • d)).2 ∉ S := by
          simpa only [finiteConstraintFlow, Prod.smul_mk, Prod.snd_add, smul_zero, add_zero] using hx
        simp only [D', Dφ', extendTorusTerminal, dite_eq_right hw, mul_zero]
      simp_rw [he]
      exact continuous_const
  refine ⟨ψ, D, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨r, θ⟩
    obtain ⟨x, rfl⟩ := torus_project_open.surjective θ
    have hh := hasDerivWithinAt_of_constant_on_finiteConstraintFlow (η := η) h ha ψ' D' hcD
      (fun r x => hasDerivAt_finiteConstraintBackwardTest_of_directional (η := η)
        h ha hc φ' Dφ' hφ' r x)
      (fun r q x => finite_constraint_backward_test_flow (η := η) h r q s φ' x) r (torusLift x)
    have heψ (q : Icc a T) : ψ' q (torusLift x) = ψ (q, torusProject x) := hψ' q _ x.2.2
    have heD : D' r (torusLift x) = D (r, torusProject x) := hD' r _ x.2.2
    change HasDerivWithinAt (fun q => ψ' (projIcc a T ha q) (torusLift x))
      (-(η * β (r, (torusProject x).1, (torusProject (P := P) x).2)) * D' r (torusLift x)) (Icc a T) r at hh
    simpa only [heψ, heD, neg_mul] using hh
  · rintro ⟨r, θ⟩
    obtain ⟨x, rfl⟩ := torus_project_open.surjective θ
    have hh := hasDerivAt_finiteConstraintBackwardTest_of_directional (η := η) h ha hc φ' Dφ' hφ'
      r (torusLift x)
    change HasDerivAt (fun u : ℝ => ψ' r (torusLift x + u • d)) (D' r (torusLift x)) 0 at hh
    have he (u : ℝ) : ψ' r (torusLift x + u • d) =
        ψ (r, finiteConstraintTorusShift v u (torusProject x)) := by
      have hw : (torusLift x + u • d).2 ∈ S := by
        simpa only [torusLift, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using x.2.2
      simpa only [torusLift, torusProject, finiteConstraintTorusShift, Prod.smul_mk,
        Prod.mk_add_mk, smul_zero, add_zero, torusQuotient_add] using hψ' r _ hw
    simp_rw [he, hD' r (torusLift x) x.2.2] at hh
    exact hh

variable [Fact (0 < P)] [CompactSpace S]
variable [MeasurableSpace (AddCircle P)] [BorelSpace (AddCircle P)]
variable [MeasurableSpace V] [BorelSpace V]

omit [Fact (0 < P)] [CompactSpace S] [BorelSpace (AddCircle P)] [BorelSpace V] in
/-- The weak solution with prescribed initial trace has the characteristic pairing
against every continuous terminal test with continuous angular derivative. -/
theorem finite_constraint_torus_weak_characteristic_pairing {K : ℝ≥0}
    (ha : a ≤ T)
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x)))
    (hc : ContinuousOn (fun q => fderiv ℝ liftB q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (hβ : Continuous (fun p : Icc a T × X => β (p.1, p.2.1, p.2.2)))
    {ν : Measure (Icc a T × X)} {σ : Measure X} {z : Icc a T × X → ℝ} {g : X → ℝ}
    (hz : IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift v) ν σ
      (fun p => η * β (p.1, p.2.1, p.2.2)) z g)
    (k : C(Icc a T, ℝ)) (φ Dφ : C(X, ℝ))
    (hφ : ∀ x, HasDerivAt (fun u => φ (finiteConstraintTorusShift v u x)) (Dφ x) 0) :
    (∫ p, z p * (k p.1 * φ (finiteConstraintTorusTransverseFlow β h η p.1
      ⟨T, ha, le_rfl⟩ p.2)) ∂ν) =
      (∫ q in a..T, k (projIcc a T ha q)) *
        (∫ x, g x * φ (finiteConstraintTorusTransverseFlow β h η ⟨a, le_rfl, ha⟩
          ⟨T, ha, le_rfl⟩ x) ∂σ) := by
  obtain ⟨ψ, D, he, ht, hd⟩ := backward_test_torus_derivatives β h hb ha hc φ Dφ hφ
  simpa only [he] using weak_pairing_of_backward_test ha _ hz k ψ D ht hd
    (continuous_const.mul hβ)

/-- Two integrable distributional solutions of the finite constraint with the
same prescribed initial trace agree almost everywhere on the slab. The transverse
parameter can range over a compact sphere in a finite-dimensional real space. -/
theorem finite_constraint_torus_weak_unique {K : ℝ≥0}
    (ha : a ≤ T)
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x)))
    (hc : ContinuousOn (fun q => fderiv ℝ liftB q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (hβ : Continuous (fun p : Icc a T × X => β (p.1, p.2.1, p.2.2)))
    {ν : Measure (Icc a T × X)} {σ : Measure X} {z₁ z₂ : Icc a T × X → ℝ} {g : X → ℝ}
    (hz₁ : Integrable z₁ ν) (hz₂ : Integrable z₂ ν)
    (h₁ : IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift v) ν σ
      (fun p => η * β (p.1, p.2.1, p.2.2)) z₁ g)
    (h₂ : IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift v) ν σ
      (fun p => η * β (p.1, p.2.1, p.2.2)) z₂ g) :
    z₁ =ᵐ[ν] z₂ := by
  let s : Icc a T := ⟨T, ha, le_rfl⟩
  let F (p : Icc a T × X) := finiteConstraintTorusTransverseFlow β h η p.1 s p.2
  have hF : Continuous F := continuous_torus_transverse_flow (η := η) β h hb ha
  have hinj (t : Icc a T) : Function.Injective (fun x : X => F (t, x)) := by
    have hleft (x : X) : finiteConstraintTorusTransverseFlow β h η s t (F (t, x)) = x :=
      (torus_transverse_flow_comp β h t s t x).trans (torus_transverse_flow_self β h t x)
    exact (show Function.LeftInverse (finiteConstraintTorusTransverseFlow β h η s t)
      (fun x : X => F (t, x)) from hleft).injective
  have hzero := ae_eq_zero_of_backward_pairings (finiteConstraintTorusShift v)
    (hz₁.sub hz₂) F hF hinj continuous_torusShift torusShift_zero torusShift_add
    (fun k φ hφ => by
      obtain ⟨Dφ, hdφ⟩ := hφ
      let w : C(Icc a T × X, ℝ) :=
        ⟨fun p => k p.1 * φ (F p), (k.continuous.comp continuous_fst).mul (φ.continuous.comp hF)⟩
      have he₁ := finite_constraint_torus_weak_characteristic_pairing β h ha hb hc hβ h₁ k φ Dφ hdφ
      have he₂ := finite_constraint_torus_weak_characteristic_pairing β h ha hb hc hβ h₂ k φ Dφ hdφ
      change (∫ p, (z₁ p - z₂ p) * w p ∂ν) = 0
      simp only [sub_mul]
      rw [integral_sub (integrable_mul_continuousMap hz₁ w) (integrable_mul_continuousMap hz₂ w)]
      exact sub_eq_zero.mpr (he₁.trans he₂.symm))
  exact hzero.mono fun _ hp => sub_eq_zero.mp hp

/-- A weak finite-graph curl constraint with zero initial trace vanishes almost
everywhere on the two-angle torus times the compact transverse carrier. -/
theorem finite_graph_constraint_ae_eq_zero_of_weak {K : ℝ≥0}
    (ha : a ≤ T)
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : E => liftB (q, x)))
    (hc : ContinuousOn (fun q => fderiv ℝ liftB q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (hβ : Continuous (fun p : Icc a T × X => β (p.1, p.2.1, p.2.2)))
    {ν : Measure (Icc a T × X)} {σ : Measure X} {z : Icc a T × X → ℝ}
    (hz : Integrable z ν)
    (hw : IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift v) ν σ
      (fun p => η * β (p.1, p.2.1, p.2.2)) z 0) :
    z =ᵐ[ν] 0 :=
  finite_constraint_torus_weak_unique β h ha hb hc hβ hz (integrable_zero _ ℝ ν) hw
    (fun φ => by simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero])

end Torus

end NLW
