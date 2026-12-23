module

public import NLW.Acoustic.OuterSlowFlatMatrix
public import NLW.Acoustic.OuterSlowChain
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The flat part of a background and of its words

(6.9) (Section 6.3) on the slow disks. The geometric entries of a background, except the height, the
frame and the point of the sphere, are replaced by those of the graph `κ = 1
- s + ε² c₀`. This is an affine map, so it acts on the words of derivatives at a point.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter

/-- The linear part of the replacement of the geometric entries. -/
@[expose] def outerSlowFlatPart (b : Bg) : Bg :=
  ((((0, b.1.1.1.2), (0, b.1.1.2.2)), ((0, 0), (0, b.1.2.2.2))), b.2)

/-- The constant part, the speed one. -/
@[expose] def outerSlowFlatConst : Bg := ((((1, 0), 0), 0), 0)

/-- The linear part as a continuous linear map. -/
noncomputable def outerSlowFlatLin : Bg →L[ℝ] Bg :=
  let P : Bg →L[ℝ] ((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))) ×
      (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space)) := .fst ℝ _ _
  let g := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp P)
  let h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp P)
  let y := (ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → Fin 5 → ℝ) Space).comp
    ((ContinuousLinearMap.snd ℝ ((Fin 4 → ℝ) × ℝ) _).comp ((ContinuousLinearMap.snd ℝ _ _).comp P))
  (((((0 : Bg →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp g)).prod
    ((0 : Bg →L[ℝ] (Fin 4 → ℝ)).prod
      ((ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 2 → Fin 3 → ℝ)).comp h))).prod
    ((0 : Bg →L[ℝ] (Fin 4 → ℝ) × ℝ).prod
      ((0 : Bg →L[ℝ] (Fin 4 → Fin 4 → Fin 5 → ℝ)).prod y))).prod (ContinuousLinearMap.snd ℝ _ _))

theorem outerSlowFlatLin_apply (b : Bg) : outerSlowFlatLin b = outerSlowFlatPart b := by rfl

/-- The background with the geometry of the flat graph. -/
@[expose] def outerSlowFlatten (b : Bg) : Bg := outerSlowFlatPart b + outerSlowFlatConst

theorem contDiff_outerSlowFlatten : ContDiff ℝ ∞ outerSlowFlatten :=
  outerSlowFlatLin.contDiff.add contDiff_const

/-- The words of the background with the flat geometry, from the words `b` of the background. -/
@[expose] def outerSlowFlatWord (b : List MixedLetter → Bg) (w : List MixedLetter) : Bg :=
  outerSlowFlatPart (b w) + if w = [] then outerSlowFlatConst else 0

theorem outerSlowFlatWord_nil (b : List MixedLetter → Bg) :
    outerSlowFlatWord b [] = outerSlowFlatten (b []) := by
  change _ + ite _ _ _ = _
  rw [ite_eq_left rfl]
  rfl

private theorem word_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (J : ℝ) (v : W)
    (w : List MixedLetter) (q : ℝ × E) :
    dampingAmbientWord J (fun _ ↦ v) w q = if w = [] then v else 0 := by
  have h := outerSlowWord_affine (J := J) (A := fun _ ↦ 0) (q := q)
    (Filter.Eventually.of_forall fun _ ↦ contDiffAt_const) v 0 w
  simpa using h

/-- The words of the flattened background are the flattened words. -/
theorem outerSlowWord_flatten {F : ℝ × E → Bg} (hF : ContDiff ℝ ∞ F) (J : ℝ)
    (w : List MixedLetter) (q : ℝ × E) :
    dampingAmbientWord J (fun z ↦ outerSlowFlatten (F z)) w q =
      outerSlowFlatWord (fun p ↦ dampingAmbientWord J F p q) w := by
  have h₁ : ContDiff ℝ ∞ (fun z ↦ outerSlowFlatLin (F z)) := outerSlowFlatLin.contDiff.comp hF
  have h := congrFun (outerExactWord_add (J := J) h₁
    (contDiff_const (c := outerSlowFlatConst)) w) q
  rw [congrFun (outerExactWord_clm (J := J) outerSlowFlatLin hF w) q, word_const] at h
  exact h

theorem outerSlowFlatten_snd (b : Bg) : (outerSlowFlatten b).2 = b.2 := add_zero _

theorem outerSlowFlatten_height (b : Bg) : (outerSlowFlatten b).1.1.1.2 = b.1.1.1.2 := add_zero _

/-- The flattened background satisfies the hypotheses of the explicit formulas when the
rotation frame is orthonormal. -/
theorem outerSlowFlatGeometry_flatten {b : Bg}
    (h : (Matrix.of b.1.1.2.2).transpose * Matrix.of b.1.1.2.2 +
      Matrix.vecMulVec (shiftedRotationKernel b.1.2.2.2) (shiftedRotationKernel b.1.2.2.2) = 1) :
    OuterSlowFlatGeometry (outerSlowFlatten b) := by
  have hX : (outerSlowFlatten b).1.1.2.2 = b.1.1.2.2 := add_zero _
  have hy : (outerSlowFlatten b).1.2.2.2 = b.1.2.2.2 := add_zero _
  exact ⟨zero_add _, add_zero _, add_zero _, add_zero _, add_zero _, by rw [hX, hy]; exact h⟩

private theorem norm_flatPart_le (b : Bg) : ‖outerSlowFlatPart b‖ ≤ ‖b‖ := by
  have h₁ : ‖b.1.1.1.2‖ ≤ ‖b‖ := ((norm_snd_le _).trans (norm_fst_le _)).trans
    ((norm_fst_le _).trans (norm_fst_le _))
  have h₂ : ‖b.1.1.2.2‖ ≤ ‖b‖ := ((norm_snd_le _).trans (norm_snd_le _)).trans
    ((norm_fst_le _).trans (norm_fst_le _))
  have h₃ : ‖b.1.2.2.2‖ ≤ ‖b‖ := ((norm_snd_le _).trans (norm_snd_le _)).trans
    ((norm_snd_le _).trans (norm_fst_le _))
  have h₄ : ‖b.2‖ ≤ ‖b‖ := norm_snd_le _
  have h₀ := norm_nonneg b
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨?_, h₁⟩, norm_prod_le_iff.mpr ⟨?_, h₂⟩⟩, norm_prod_le_iff.mpr
      ⟨?_, norm_prod_le_iff.mpr ⟨?_, h₃⟩⟩⟩, h₄⟩
  all_goals exact norm_zero.le.trans h₀

/-- The flat words are bounded by the words plus one. -/
theorem norm_outerSlowFlatWord_le (b : List MixedLetter → Bg) (w : List MixedLetter) :
    ‖outerSlowFlatWord b w‖ ≤ ‖b w‖ + 1 := by
  have hc : ‖outerSlowFlatConst‖ ≤ 1 := by
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨norm_one.le, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals exact norm_zero.le.trans zero_le_one
  refine (norm_add_le _ _).trans (add_le_add (norm_flatPart_le _) ?_)
  split_ifs
  · exact hc
  · exact norm_zero.le.trans zero_le_one

end NLW
