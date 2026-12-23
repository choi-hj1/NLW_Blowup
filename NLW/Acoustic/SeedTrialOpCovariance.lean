module

public import NLW.Acoustic.SeedTrialOpBoost
public import NLW.Acoustic.BaseFamilySeedEstLocal
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jets of fields in recentered hyperbolic charts

For the operator (6.1) in the hyperbolic charts. The first jet and the covariant second jet of a
field in the chart recentered at a point are the jets of the field itself in a rotated orthonormal
frame.
-/

public section

open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

private theorem time_pos (x : Space) : 0 < joinedHyperboloidTime x := by
  unfold joinedHyperboloidTime
  positivity

private theorem time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold joinedHyperboloidTime
  exact Real.sq_sqrt (by positivity)

/-- The boost is affine for the hyperbolic connection. -/
theorem fderiv_fderiv_boost_add_connection (y c u w : Space) :
    fderiv ℝ (fderiv ℝ fun z => joinedHyperboloidBoost z c) y u w -
        fderiv ℝ (fun z => joinedHyperboloidBoost z c) y (interiorHyperbolicConnection y u w) =
      -interiorHyperbolicConnection (joinedHyperboloidBoost y c)
        (fderiv ℝ (fun z => joinedHyperboloidBoost z c) y u)
        (fderiv ℝ (fun z => joinedHyperboloidBoost z c) y w) := by
  have hT := time_pos y
  have hC := time_pos c
  have hy : ‖y‖ ^ 2 = joinedHyperboloidTime y ^ 2 - 1 := by rw [time_sq]; ring
  have h1 : fderiv ℝ (fun z => joinedHyperboloidBoost z c) y y + (-(joinedHyperboloidTime y)⁻¹) • c =
      joinedHyperboloidBoost y c := by
    rw [fderiv_joinedHyperboloidBoost_apply, joinedHyperboloidBoost, add_assoc, ← add_smul,
      real_inner_self_eq_norm_sq, hy, real_inner_comm y c]
    congr 2
    field_simp
    ring
  have h2 : fderiv ℝ (fderiv ℝ fun z => joinedHyperboloidBoost z c) y u w =
      interiorHyperbolicMetric y u w • ((-(joinedHyperboloidTime y)⁻¹) • c) := by
    rw [fderiv_fderiv_joinedHyperboloidBoost_apply, smul_smul, interiorHyperbolicMetric,
      ← time_sq y]
    congr 1
    field_simp
    ring
  rw [interiorHyperbolicConnection, interiorHyperbolicConnection, interiorHyperbolicMetric_boost,
    h2, ← h1, map_smul]
  simp only [neg_smul, smul_add, smul_neg, neg_add, neg_neg, sub_neg_eq_add]
  rw [add_comm]

private theorem hasFDerivAt_lift (c : Space) (z : ST) :
    HasFDerivAt (fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST))
      ((ContinuousLinearMap.fst ℝ ℝ Space).prod
        ((fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ Space))) z :=
  hasFDerivAt_fst.prodMk
    ((((contDiff_joinedHyperboloidBoost_fixed c).differentiable (by simp) z.2).hasFDerivAt).comp z
      hasFDerivAt_snd)

private theorem contDiff_lift (c : Space) :
    ContDiff ℝ ∞ (fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) :=
  contDiff_fst.prodMk ((contDiff_joinedHyperboloidBoost_fixed c).comp contDiff_snd)

private theorem fderiv_fderiv_lift (c : Space) (z u w : ST) :
    fderiv ℝ (fderiv ℝ fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) z u w =
      (0, fderiv ℝ (fderiv ℝ fun y => joinedHyperboloidBoost y c) z.2 u.2 w.2) := by
  have h : fderiv ℝ (fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) = fun z =>
      (ContinuousLinearMap.fst ℝ ℝ Space).prod
        ((fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ Space)) := funext fun z => (hasFDerivAt_lift c z).fderiv
  have hd : DifferentiableAt ℝ
      (fderiv ℝ fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) z :=
    ((contDiff_lift c).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hd' : DifferentiableAt ℝ (fderiv ℝ fun y => joinedHyperboloidBoost y c) z.2 :=
    ((contDiff_joinedHyperboloidBoost_fixed c).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) z.2
  have h1 : fderiv ℝ (fderiv ℝ fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) z u w =
      fderiv ℝ (fun q => fderiv ℝ
        (fun w : ST => ((w.1, joinedHyperboloidBoost w.2 c) : ST)) q w) z u := by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [h1, h]
  change fderiv ℝ (fun q : ST => ((w.1, fderiv ℝ (fun y => joinedHyperboloidBoost y c) q.2 w.2) :
    ST)) z u = _
  have h2 : HasFDerivAt (fun q : ST => fderiv ℝ (fun y => joinedHyperboloidBoost y c) q.2 w.2)
      (((ContinuousLinearMap.apply ℝ Space w.2).comp
        (fderiv ℝ (fderiv ℝ fun y => joinedHyperboloidBoost y c) z.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ Space)) z :=
    ((ContinuousLinearMap.apply ℝ Space w.2).hasFDerivAt.comp z.2 hd'.hasFDerivAt).comp z
      hasFDerivAt_snd
  rw [((hasFDerivAt_const w.1 z).prodMk h2).fderiv]
  rfl

variable {F : ST → ℝ} {c : Space} {z : ST}

private theorem fderiv_comp_lift
    (hF : DifferentiableAt ℝ F (z.1, joinedHyperboloidBoost z.2 c)) (u : ST) :
    fderiv ℝ (fun w : ST => F (w.1, joinedHyperboloidBoost w.2 c)) z u =
      fderiv ℝ F (z.1, joinedHyperboloidBoost z.2 c)
        (u.1, fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 u.2) := by
  have h := (HasFDerivAt.comp z (g := F) hF.hasFDerivAt (hasFDerivAt_lift c z)).fderiv
  exact congrArg (fun L : ST →L[ℝ] ℝ => L u) h

private theorem fderiv_fderiv_comp_lift
    (hF : ContDiffAt ℝ 2 F (z.1, joinedHyperboloidBoost z.2 c)) (u w : ST) :
    fderiv ℝ (fderiv ℝ fun w : ST => F (w.1, joinedHyperboloidBoost w.2 c)) z u w =
      fderiv ℝ (fderiv ℝ F) (z.1, joinedHyperboloidBoost z.2 c)
          (u.1, fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 u.2)
          (w.1, fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 w.2) +
        fderiv ℝ F (z.1, joinedHyperboloidBoost z.2 c)
          (0, fderiv ℝ (fderiv ℝ fun y => joinedHyperboloidBoost y c) z.2 u.2 w.2) := by
  let B : ST → ST := fun w => (w.1, joinedHyperboloidBoost w.2 c)
  have hB : ContDiff ℝ ∞ B := contDiff_lift c
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ F) (B z) := hF.fderiv_right (by norm_num)
  have hd := hF1.differentiableAt one_ne_zero
  have he : fderiv ℝ (fun w => F (B w)) =ᶠ[nhds z] fun q => (fderiv ℝ F (B q)).comp (fderiv ℝ B q) := by
    have h1 := (hB.continuous.continuousAt (x := z)).eventually (hF.eventually (by simp))
    filter_upwards [h1] with q hq
    exact fderiv_comp q (hq.differentiableAt (by simp)) (hB.differentiable (by simp) q)
  have hBd : DifferentiableAt ℝ (fderiv ℝ B) z :=
    (hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h2 : HasFDerivAt (fun q => (fderiv ℝ F (B q)).comp (fderiv ℝ B q)) _ z :=
    (hd.hasFDerivAt.comp z (hB.differentiable (by simp) z).hasFDerivAt).clm_comp
      hBd.hasFDerivAt
  change fderiv ℝ (fderiv ℝ fun w => F (B w)) z u w = _
  rw [he.fderiv_eq, HasFDerivAt.fderiv h2]
  have h3 (v : ST) : fderiv ℝ B z v =
      (v.1, fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 v.2) := by
    rw [(hasFDerivAt_lift c z).fderiv]
    rfl
  have h4 := fderiv_fderiv_lift c z u w
  change fderiv ℝ F (B z) (fderiv ℝ (fderiv ℝ B) z u w) +
    fderiv ℝ (fderiv ℝ F) (B z) (fderiv ℝ B z u) (fderiv ℝ B z w) = _
  rw [h3, h3, h4, add_comm]

/-- In the recentered chart the first jet of a field is its first jet at the image
point, in the frame carried by the boost. -/
theorem acousticInteriorCartesianFirst_comp_boost {e e' : OrthonormalBasis (Fin 3) ℝ Space}
    (he : ∀ i, interiorHyperbolicFrameMap (joinedHyperboloidBoost z.2 c) (e' i) =
      fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 (interiorHyperbolicFrameMap z.2 (e i)))
    (hF : DifferentiableAt ℝ F (z.1, joinedHyperboloidBoost z.2 c)) :
    acousticInteriorCartesianFirst e (fun w => F (w.1, joinedHyperboloidBoost w.2 c)) z =
      acousticInteriorCartesianFirst e' F (z.1, joinedHyperboloidBoost z.2 c) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change fderiv ℝ _ z ((1 : ℝ), (0 : Space)) = fderiv ℝ F _ ((1 : ℝ), (0 : Space))
    rw [fderiv_comp_lift hF, map_zero]
  · change fderiv ℝ _ z ((0 : ℝ), _) = fderiv ℝ F _ ((0 : ℝ), _)
    rw [fderiv_comp_lift hF, he]

/-- In the recentered chart the covariant second jet of a field is its covariant
second jet at the image point, in the frame carried by the boost. -/
theorem acousticInteriorCartesianSecond_comp_boost {e e' : OrthonormalBasis (Fin 3) ℝ Space}
    (he : ∀ i, interiorHyperbolicFrameMap (joinedHyperboloidBoost z.2 c) (e' i) =
      fderiv ℝ (fun y => joinedHyperboloidBoost y c) z.2 (interiorHyperbolicFrameMap z.2 (e i)))
    (hF : ContDiffAt ℝ 2 F (z.1, joinedHyperboloidBoost z.2 c)) :
    acousticInteriorCartesianSecond e (fun w => F (w.1, joinedHyperboloidBoost w.2 c)) z =
      acousticInteriorCartesianSecond e' F (z.1, joinedHyperboloidBoost z.2 c) := by
  have hF1 := hF.differentiableAt (by simp)
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · change fderiv ℝ (fderiv ℝ _) z ((0 : ℝ), _) ((0 : ℝ), _) - fderiv ℝ _ z ((0 : ℝ), _) =
      fderiv ℝ (fderiv ℝ F) _ ((0 : ℝ), _) ((0 : ℝ), _) - fderiv ℝ F _ ((0 : ℝ), _)
    rw [fderiv_fderiv_comp_lift hF, fderiv_comp_lift hF1, add_sub_assoc, ← map_sub, Prod.mk_sub_mk,
      sub_zero, fderiv_fderiv_boost_add_connection]
    dsimp only
    rw [he, he, sub_eq_add_neg, ← map_neg, Prod.neg_mk, neg_zero]
  · change fderiv ℝ (fderiv ℝ _) z ((1 : ℝ), (0 : Space)) ((0 : ℝ), _) =
      fderiv ℝ (fderiv ℝ F) _ ((1 : ℝ), (0 : Space)) ((0 : ℝ), _)
    rw [fderiv_fderiv_comp_lift hF]
    simp only [map_zero, zero_apply, he, Prod.mk_zero_zero, add_zero]
  · change fderiv ℝ (fderiv ℝ _) z ((1 : ℝ), (0 : Space)) ((1 : ℝ), (0 : Space)) =
      fderiv ℝ (fderiv ℝ F) _ ((1 : ℝ), (0 : Space)) ((1 : ℝ), (0 : Space))
    rw [fderiv_fderiv_comp_lift hF]
    simp only [map_zero, Prod.mk_zero_zero, add_zero]

/-- (6.1): the operator of a trial field `f` on `h` over the base `g`, computed for the three fields
in the chart recentered by a boost, is the operator for the fields themselves at the image point. -/
theorem seedTrialOperator_comp_boost (α κ : ℝ) (e b : OrthonormalBasis (Fin 3) ℝ Space)
    {g f h : ST → ℝ} (hg : ContDiffAt ℝ 2 g (z.1, joinedHyperboloidBoost z.2 c))
    (hf : DifferentiableAt ℝ f (z.1, joinedHyperboloidBoost z.2 c))
    (hh : ContDiffAt ℝ 2 h (z.1, joinedHyperboloidBoost z.2 c)) :
    let P := fun F : ST → ℝ => acousticInteriorCartesianFirst e
      (fun w => F (w.1, joinedHyperboloidBoost w.2 c)) z
    let Q := fun F : ST → ℝ => acousticInteriorCartesianSecond e
      (fun w => F (w.1, joinedHyperboloidBoost w.2 c)) z
    let P' := fun F : ST → ℝ => acousticInteriorCartesianFirst b F
      (z.1, joinedHyperboloidBoost z.2 c)
    let Q' := fun F : ST → ℝ => acousticInteriorCartesianSecond b F
      (z.1, joinedHyperboloidBoost z.2 c)
    seedTrialOperator α κ (P g) (P f) (P h) (Q g) (Q h) =
      seedTrialOperator α κ (P' g) (P' f) (P' h) (Q' g) (Q' h) := by
  obtain ⟨e', he⟩ := exists_basis_boost e z.2 c
  dsimp only
  rw [acousticInteriorCartesianFirst_comp_boost he (hg.differentiableAt (by simp)),
    acousticInteriorCartesianFirst_comp_boost he hf,
    acousticInteriorCartesianFirst_comp_boost he (hh.differentiableAt (by simp)),
    acousticInteriorCartesianSecond_comp_boost he hg,
    acousticInteriorCartesianSecond_comp_boost he hh]
  exact seedTrialOperator_cartesian_basis_eq α κ e' b g f h _

/-- The spacelike factor of the graph in the recentered chart. -/
theorem seedSpacelike_comp_boost (e b : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ}
    (hg : DifferentiableAt ℝ g (z.1, joinedHyperboloidBoost z.2 c)) :
    seedSpacelike (acousticInteriorCartesianFirst e
        (fun w => g (w.1, joinedHyperboloidBoost w.2 c)) z) =
      seedSpacelike (acousticInteriorCartesianFirst b g (z.1, joinedHyperboloidBoost z.2 c)) := by
  obtain ⟨e', he⟩ := exists_basis_boost e z.2 c
  rw [acousticInteriorCartesianFirst_comp_boost he hg]
  exact seedSpacelike_acousticInteriorCartesianFirst_basis_eq e' b g _

end NLW
