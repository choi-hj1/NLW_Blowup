module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth parameter dependence of fixed points -/

public section

open Filter Function ContinuousLinearMap
open scoped ContDiff Topology

namespace NLW

/-- A continuous local fixed-point branch of a smooth map is smooth at the base point
if the derivative in the fixed-point variable has norm less than one. The parameter
space may be any real normed space and the fixed-point space is a real Banach space. -/
theorem contDiffAt_fixedPoint_of_norm_fderiv_lt_one
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : P → E} {G : P × E → E} {x : P}
    (hh : ContinuousAt h x) (hG : ContDiffAt ℝ ∞ G (x, h x))
    (hfixed : ∀ᶠ y in 𝓝 x, h y = G (y, h y))
    (hsmall : ‖fderiv ℝ (fun z => G (x, z)) (h x)‖ < 1) : ContDiffAt ℝ ∞ h x := by
  let graph : P → P × E := fun y => (y, h y)
  let residual : P × E → P × E := fun v => (v.1, v.2 - G v)
  let A : P × E → E →L[ℝ] E := fun v => (fderiv ℝ G v).comp (inr ℝ P E)
  let B : P × E → P →L[ℝ] E := fun v => (fderiv ℝ G v).comp (inl ℝ P E)
  let T : P × E → E →L[ℝ] E := fun v => 1 - A v
  have hgraph : ContinuousAt graph x := continuousAt_id.prodMk hh
  have hG₁ : ContDiffAt ℝ 1 G (graph x) := contDiffAt_infty.mp hG 1
  have hG' : ContDiffAt ℝ ∞ (fderiv ℝ G) (graph x) :=
    hG.fderiv_right_succ
  have hA : ‖A (graph x)‖ < 1 := by
    have hslice : HasFDerivAt (fun z : E => (x, z)) (inr ℝ P E) (h x) :=
      (hasFDerivAt_const x (h x)).prodMk (hasFDerivAt_id (h x))
    have hd := hG₁.differentiableAt_one.hasFDerivAt.comp (h x) hslice
    change HasFDerivAt (fun z => G (x, z)) (A (graph x)) (h x) at hd
    rwa [hd.fderiv] at hsmall
  -- The derivative of the residual is triangular, with a unit on its vertical block.
  let vertical (v : P × E) (hv : ‖A v‖ < 1) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (A v) hv)
  have hvertical (v : P × E) (hv : ‖A v‖ < 1) :
      (vertical v hv : E →L[ℝ] E) = T v := rfl
  let D (v : P × E) (hv : ‖A v‖ < 1) : (P × E) ≃L[ℝ] (P × E) :=
    (ContinuousLinearEquiv.refl ℝ P).skewProd (vertical v hv) (-B v)
  have hD (v : P × E) (hv : ‖A v‖ < 1) (hd : DifferentiableAt ℝ G v) :
      HasFDerivAt residual (D v hv : (P × E) →L[ℝ] (P × E)) v := by
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hd.hasFDerivAt)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · rfl
    · change w.2 - fderiv ℝ G v w = vertical v hv w.2 + (-B v) w.1
      rw [← (fderiv ℝ G v).comp_inl_add_comp_inr w]
      change w.2 - (B v w.1 + A v w.2) = (w.2 - A v w.2) + -(B v w.1)
      rw [← sub_eq_add_neg, sub_sub, add_comm (A v w.2) (B v w.1)]
  have hcomp : residual ∘ graph =ᶠ[𝓝 x] (inl ℝ P E : P → P × E) := by
    filter_upwards [hfixed] with y hy
    change (y, h y - G (y, h y)) = (y, 0)
    rw [sub_eq_zero.mpr hy]
  -- Strict differentiability of the graph gives continuity throughout a neighborhood.
  have hres : ContDiffAt ℝ 1 residual (graph x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub hG₁)
  have hstrict := HasStrictFDerivAt.of_comp_of_leftInverse
    (f'symm := ((D (graph x) hA).symm : (P × E) →L[ℝ] (P × E))) hgraph
    (hres.hasStrictFDerivAt (hD (graph x) hA hG₁.differentiableAt_one) one_ne_zero)
    (inl ℝ P E).hasStrictFDerivAt hcomp (D (graph x) hA).symm_apply_apply
  obtain ⟨K, s, hs, hlip⟩ := hstrict.exists_lipschitzOnWith
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have hgraph_near : ∀ᶠ y in 𝓝 x, ContinuousAt graph y := by
    filter_upwards [hu.mem_nhds hxu] with y hy
    exact (hlip.mono hus).continuousOn.continuousAt (hu.mem_nhds hy)
  have hA_smooth (n : ℕ) : ContDiffAt ℝ n A (graph x) :=
    (contDiffAt_infty.mp hG' n).clm_comp contDiffAt_const
  have hA_near : ∀ᶠ y in 𝓝 x, ‖A (graph y)‖ < 1 :=
    (((hA_smooth 0).continuousAt.comp hgraph).norm).eventually_lt continuousAt_const hA
  have hG_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (graph y) :=
    hgraph.tendsto.eventually ((hG₁.eventually (by simp)).mono fun _ hy =>
      hy.differentiableAt_one)
  -- Differentiate the inverse relation along the graph and keep only the vertical component.
  let deriv : P → P →L[ℝ] E := fun y => (T (graph y)).inverse.comp (B (graph y))
  have hderiv : ∀ᶠ y in 𝓝 x, HasFDerivAt h (deriv y) y := by
    filter_upwards [hgraph_near, hA_near, hG_near, hcomp.eventually_nhds] with y hc hy hd heq
    have hg := HasFDerivAt.of_comp_of_leftInverse
      (f'symm := ((D (graph y) hy).symm : (P × E) →L[ℝ] (P × E))) hc (hD (graph y) hy hd)
      (inl ℝ P E).hasFDerivAt heq (D (graph y) hy).symm_apply_apply
    refine hg.snd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    change ((D (graph y) hy).symm (w, 0)).2 = (T (graph y)).inverse (B (graph y) w)
    rw [← hvertical (graph y) hy, inverse_equiv]
    simp only [D, ContinuousLinearEquiv.skewProd_symm_apply, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.coe_coe, neg_apply, zero_sub,
      neg_neg]
  refine contDiffAt_infty.mpr ?_
  intro n
  induction n with
  | zero =>
    exact contDiffAt_zero.mpr ⟨u, hu.mem_nhds hxu, (hlip.mono hus).continuousOn.snd⟩
  | succ n ih =>
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨deriv, ⟨_, hderiv, fun _ hy => hy⟩, ?_⟩
    have hg : ContDiffAt ℝ n graph x := contDiffAt_id.prodMk ih
    have hT : ContDiffAt ℝ n T (graph x) := contDiffAt_const.sub (hA_smooth n)
    have hB : ContDiffAt ℝ n B (graph x) :=
      (contDiffAt_infty.mp hG' n).clm_comp contDiffAt_const
    have hinv : ContDiffAt ℝ n (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
        (T (graph x)) := by
      rw [← hvertical (graph x) hA]
      exact contDiffAt_map_inverse (vertical (graph x) hA)
    exact (hinv.comp x (hT.comp x hg)).clm_comp (hB.comp x hg)

end NLW
