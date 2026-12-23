module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Smooth parameter dependence of fixed points

A continuous branch of fixed points is smooth at a parameter where the derivative in
the fixed-point variable has operator norm less than one.
-/

public section

open Filter
open scoped ContDiff NNReal Topology

namespace NLW

variable {P V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in the second variable is bounded by any Lipschitz constant of the
parameter slice on a neighborhood of the point. -/
theorem norm_fderiv_slice_le_of_lipschitzOnWith {F : P × V → V} {p : P} {v : V}
    {s : Set V} {K : ℝ≥0} (hs : s ∈ 𝓝 v)
    (hLip : LipschitzOnWith K (fun w ↦ F (p, w)) s) :
    ‖fderiv ℝ (fun w ↦ F (p, w)) v‖ ≤ (K : ℝ) :=
  norm_fderiv_le_of_lipschitzOn ℝ hs hLip

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A continuous local fixed-point branch of a smooth family is smooth at the base
parameter if the derivative of the parameter slice has norm less than one there. -/
theorem contDiffAt_fixed_point_of_norm_fderiv_lt_one [CompleteSpace P] [CompleteSpace V]
    {F : P × V → V} {u : P → V} {p₀ : P}
    (hF : ContDiffAt ℝ ∞ F (p₀, u p₀)) (hu : ContinuousAt u p₀)
    (hfix : ∀ᶠ p in 𝓝 p₀, u p = F (p, u p))
    (hsmall : ‖fderiv ℝ (fun v ↦ F (p₀, v)) (u p₀)‖ < 1) :
    ContDiffAt ℝ ∞ u p₀ := by
  let a : P × V := (p₀, u p₀)
  let G : P × V → P × V := fun z ↦ (z.1, z.2 - F z)
  let D := fderiv ℝ F a
  have hDF : HasFDerivAt F D a := (hF.differentiableAt (by simp)).hasFDerivAt
  let B : V →L[ℝ] V := D.comp (ContinuousLinearMap.inr ℝ P V)
  have hslice : fderiv ℝ (fun v ↦ F (p₀, v)) (u p₀) = B :=
    (hDF.comp (u p₀) (hasFDerivAt_prodMk_right p₀ (u p₀))).fderiv
  rw [hslice] at hsmall
  let eV : V ≃L[ℝ] V := ContinuousLinearEquiv.ofUnit (Units.oneSub B hsmall)
  let A : P →L[ℝ] V := D.comp (ContinuousLinearMap.inl ℝ P V)
  let e : (P × V) ≃L[ℝ] (P × V) :=
    (ContinuousLinearEquiv.refl ℝ P).skewProd eV (-A)
  have he : (e : (P × V) →L[ℝ] (P × V)) =
      (ContinuousLinearMap.fst ℝ P V).prod (ContinuousLinearMap.snd ℝ P V - D) := by
    apply ContinuousLinearMap.ext
    intro z
    change (z.1, ((1 - B : V →L[ℝ] V) z.2) + (-A) z.1) = (z.1, z.2 - D z)
    have hsum : A z.1 + B z.2 = D z := D.comp_inl_add_comp_inr z
    congr 1
    change z.2 - B z.2 + -A z.1 = z.2 - D z
    rw [← hsum, add_comm (A z.1), sub_add_eq_sub_sub, sub_eq_add_neg (z.2 - B z.2)]
  have hDG : HasFDerivAt G (e : (P × V) →L[ℝ] (P × V)) a := by
    rw [he]
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hDF)
  have hG : ContDiffAt ℝ ∞ G a :=
    contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.sub hF)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hGa : G a = (p₀, 0) := by
    change (p₀, u p₀ - F (p₀, u p₀)) = (p₀, 0)
    rw [← hfix.self_of_nhds, sub_self]
  have hinv := hG.to_localInverse hDG hne
  rw [hGa] at hinv
  have hparam : ContDiffAt ℝ ∞ (fun p : P ↦ (p, (0 : V))) p₀ :=
    contDiff_id.contDiffAt.prodMk contDiff_const.contDiffAt
  have hbranch : ContDiffAt ℝ ∞ (fun p : P ↦ (hG.localInverse hDG hne (p, 0)).2) p₀ :=
    (hinv.comp p₀ hparam).snd
  have hleft : ∀ᶠ z in 𝓝 a, hG.localInverse hDG hne (G z) = z :=
    (hG.hasStrictFDerivAt hDG hne).eventually_left_inverse
  have hgraph : ContinuousAt (fun p : P ↦ (p, u p)) p₀ := continuousAt_id.prodMk hu
  apply hbranch.congr_of_eventuallyEq
  filter_upwards [hgraph.tendsto.eventually hleft, hfix] with p hp hpfix
  change hG.localInverse hDG hne (G (p, u p)) = (p, u p) at hp
  have hGp : G (p, u p) = (p, 0) := by
    change (p, u p - F (p, u p)) = (p, 0)
    rw [← hpfix, sub_self]
  rw [hGp] at hp
  exact (congrArg Prod.snd hp).symm

/-- A local Lipschitz constant less than one for the base parameter slice implies
smoothness of a continuous local fixed-point branch. -/
theorem contDiffAt_fixed_point_of_lipschitzOnWith [CompleteSpace P] [CompleteSpace V]
    {F : P × V → V} {u : P → V} {p₀ : P} {s : Set V} {K : ℝ≥0}
    (hF : ContDiffAt ℝ ∞ F (p₀, u p₀)) (hu : ContinuousAt u p₀)
    (hfix : ∀ᶠ p in 𝓝 p₀, u p = F (p, u p))
    (hs : s ∈ 𝓝 (u p₀)) (hLip : LipschitzOnWith K (fun v ↦ F (p₀, v)) s)
    (hK : (K : ℝ) < 1) :
    ContDiffAt ℝ ∞ u p₀ :=
  contDiffAt_fixed_point_of_norm_fderiv_lt_one hF hu hfix
    ((norm_fderiv_slice_le_of_lipschitzOnWith hs hLip).trans_lt hK)

end NLW
