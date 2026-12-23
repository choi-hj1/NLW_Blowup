module

public import NLW.Radial.SmallProductChartOperator
public import NLW.Radial.JoinedHighOrderActualFields
public import NLW.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fields and jets in a chart of the ball

Proposition 5.8, (5.43). A chart of the ball times the torus variables has the constant fields in
the space directions and in finitely many torus directions `t`. For the estimate with all
derivatives these are the two coordinate directions, and for the estimate with derivatives along
`∂_Ω` only there is the one direction `Ω`. The derivatives of a function of the space variable which
depends smoothly on a parameter in a compact set are bounded uniformly. The file also defines the
composition with a map of the space variable and computes its first derivatives. The bounds of its
derivatives are in `SmallProductBallPull`.
-/

public section

open Finset
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The orthonormal directions of a chart. -/
@[expose] noncomputable def smallAxis (l : Fin 3) : Space := EuclideanSpace.basisFun (Fin 3) ℝ l

theorem norm_smallAxis (l : Fin 3) : ‖smallAxis l‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 l

theorem smallAxis_expansion (u : Space) : ∑ l, ⟪smallAxis l, u⟫ • smallAxis l = u :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' u

/-- The size of a function at a point. -/
@[expose] noncomputable def smallPoint (z : Cell) : Seminorm ℝ Ball :=
  (normSeminorm ℝ ℝ).comp
    ((LinearMap.proj z : (Cell → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (joinedSmoothAlgebra Cell).val.toLinearMap)

theorem smallPoint_apply (z : Cell) (f : Ball) : smallPoint z f = |(f : Cell → ℝ) z| := rfl

theorem smallPoint_mul_le (z : Cell) (f g : Ball) :
    smallPoint z (f * g) ≤ smallPoint z f * smallPoint z g := (abs_mul _ _).le

variable {T : Type*} [Fintype T]

/-- The derivative in the torus direction `t`. -/
@[expose] noncomputable def smallTorusField (t : ℝ × ℝ) : Derivation ℝ Ball Ball :=
  joinedAffineDerivation (t, 0) 0

/-- The derivative in the space direction `v` of a chart. -/
@[expose] noncomputable def smallSpaceField (v : Space) : Derivation ℝ Ball Ball :=
  joinedAffineDerivation (0, v) 0

/-- The constant fields of a chart. -/
@[expose] noncomputable def smallBallField (t : T → ℝ × ℝ) : T ⊕ Fin 3 → Derivation ℝ Ball Ball :=
  Sum.elim (fun i => smallTorusField (t i)) fun l => smallSpaceField (smallAxis l)

/-- The frame of a chart: the identity, the derivative `Ω · ∂_Θ` and the three space
derivatives. -/
@[expose] noncomputable def smallBallFrame (Ω : ℝ × ℝ) : Option (Option (Fin 3)) → Ball →ₗ[ℝ] Ball
  | none => LinearMap.id
  | some none => (smallTorusField Ω).toLinearMap
  | some (some l) => (smallSpaceField (smallAxis l)).toLinearMap

theorem smallTorusField_apply (t : ℝ × ℝ) (f : Ball) (z : Cell) :
    (smallTorusField t f : Cell → ℝ) z = fderiv ℝ (f : Cell → ℝ) z (t, 0) := by
  rw [smallTorusField, joinedAffineDerivation_apply, zero_apply, add_zero]

theorem smallSpaceField_apply (v : Space) (f : Ball) (z : Cell) :
    (smallSpaceField v f : Cell → ℝ) z = fderiv ℝ (f : Cell → ℝ) z (0, v) := by
  rw [smallSpaceField, joinedAffineDerivation_apply, zero_apply, add_zero]

private theorem constant_comm (v w : Cell) (f : Ball) :
    joinedAffineDerivation v 0 (joinedAffineDerivation w 0 f) =
      joinedAffineDerivation w 0 (joinedAffineDerivation v 0 f) := by
  rw [← sub_eq_zero, joinedAffineDerivation_comm]
  exact joinedAffineDerivation_eq_zero (by simp) (by simp) f

theorem smallTorusField_comm (t u : ℝ × ℝ) (f : Ball) :
    smallTorusField t (smallTorusField u f) = smallTorusField u (smallTorusField t f) :=
  constant_comm _ _ f

theorem smallTorusField_space (t : ℝ × ℝ) (v : Space) (f : Ball) :
    smallTorusField t (smallSpaceField v f) = smallSpaceField v (smallTorusField t f) :=
  constant_comm _ _ f

theorem smallSpaceField_comm (v w : Space) (f : Ball) :
    smallSpaceField v (smallSpaceField w f) = smallSpaceField w (smallSpaceField v f) :=
  constant_comm _ _ f

section Functions

/-- A function of the space variable. -/
@[expose] noncomputable def smallSpaceFunction (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) : Ball :=
  ⟨fun z => φ z.2, mem_joinedSmoothAlgebra (hφ.comp contDiff_snd)⟩

theorem contDiff_space_deriv {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : Space) :
    ContDiff ℝ ∞ fun w => fderiv ℝ φ w v :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem fderiv_space {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (z q : Cell) :
    fderiv ℝ (fun z : Cell => φ z.2) z q = fderiv ℝ φ z.2 q.2 := by
  have h := ((hφ.differentiable (by simp)) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := Space) (p := z))
  exact congrArg (fun L : Cell →L[ℝ] ℝ => L q) h.fderiv

theorem smallTorusField_spaceFunction (t : ℝ × ℝ) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    smallTorusField t (smallSpaceFunction φ hφ) = 0 := Subtype.ext <| funext fun z => by
  rw [smallTorusField_apply]
  exact (fderiv_space hφ z _).trans (map_zero _)

theorem smallSpaceField_spaceFunction (v : Space) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    smallSpaceField v (smallSpaceFunction φ hφ) =
      smallSpaceFunction (fun w => fderiv ℝ φ w v) (contDiff_space_deriv hφ v) :=
  Subtype.ext <| funext fun z => by
    rw [smallSpaceField_apply]
    exact fderiv_space hφ z _

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem contDiff_slice {F : Space × Q → ℝ} (hF : ContDiff ℝ ∞ F) (q : Q) :
    ContDiff ℝ ∞ fun w => F (w, q) := hF.comp (contDiff_id.prodMk contDiff_const)

/-- The derivatives in the space variable of a smooth function of the space variable and
a parameter are bounded on compact sets, for all systems of torus directions. -/
theorem exists_smallJet_slice_le (n : ℕ) {K : Set (Space × Q)} (hK : IsCompact K)
    {F : Space × Q → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (w : Space) (q : Q), (w, q) ∈ K →
      smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallSpaceFunction (fun w => F (w, q)) (contDiff_slice hF q)) ≤ Λ := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t θ w q hq => (hC _ hq).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    have hG (l : Fin 3) : ContDiff ℝ ∞ fun x : Space × Q => fderiv ℝ F x (smallAxis l, 0) :=
      (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    choose Λ hΛ₀ hΛ using fun l => ih (hG l)
    refine ⟨max C 0 + ∑ l, Λ l, add_nonneg (le_max_right _ _) (sum_nonneg fun l _ => hΛ₀ l),
      fun t θ w q hq => ?_⟩
    have hslice (l : Fin 3) (w : Space) : fderiv ℝ (fun w => F (w, q)) w (smallAxis l) =
        fderiv ℝ F (w, q) (smallAxis l, 0) := by
      have h := ((hF.differentiable (by simp)) (w, q)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) w q)
      exact congrArg (fun L : Space →L[ℝ] ℝ => L (smallAxis l)) h.fderiv
    rw [smallJet, Fintype.sum_sum_type]
    have h₁ (i : T) : smallJet (smallPoint (θ, w)) (smallBallField t) n (smallBallField t (Sum.inl i)
        (smallSpaceFunction (fun w => F (w, q)) (contDiff_slice hF q))) = 0 := by
      change smallJet _ _ n (smallTorusField (t i) _) = 0
      rw [smallTorusField_spaceFunction, smallJet_zero]
    have h₂ (l : Fin 3) : smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallBallField t (Sum.inr l)
          (smallSpaceFunction (fun w => F (w, q)) (contDiff_slice hF q))) ≤ Λ l := by
      refine le_trans (le_of_eq ?_) (hΛ l t θ w q hq)
      refine congrArg _ ?_
      change smallSpaceField (smallAxis l) _ = _
      rw [smallSpaceField_spaceFunction]
      exact Subtype.ext <| funext fun z => hslice l z.2
    simp only [h₁, sum_const_zero, zero_add]
    exact add_le_add ((hC _ hq).trans (le_max_left _ _)) (sum_le_sum fun l _ => h₂ l)

end Functions

section Pull

/-- The composition with a map of the space variable. -/
@[expose] noncomputable def smallPull (Φ : Space → Space) (hΦ : ContDiff ℝ ∞ Φ) : Ball →ₗ[ℝ] Ball where
  toFun f := ⟨fun z => (f : Cell → ℝ) (z.1, Φ z.2), mem_joinedSmoothAlgebra
    ((joinedSmoothAlgebra_contDiff f).comp (contDiff_fst.prodMk (hΦ.comp contDiff_snd)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ)

theorem smallPull_apply (f : Ball) (z : Cell) :
    (smallPull Φ hΦ f : Cell → ℝ) z = (f : Cell → ℝ) (z.1, Φ z.2) := rfl

theorem smallPull_mul (f g : Ball) :
    smallPull Φ hΦ (f * g) = smallPull Φ hΦ f * smallPull Φ hΦ g := rfl

theorem fderiv_smallPull (f : Ball) (z q : Cell) :
    fderiv ℝ (smallPull Φ hΦ f : Cell → ℝ) z q =
      fderiv ℝ (f : Cell → ℝ) (z.1, Φ z.2) (q.1, fderiv ℝ Φ z.2 q.2) := by
  have h₁ := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) (z.1, Φ z.2)).hasFDerivAt
  have h₂ : HasFDerivAt (fun z : Cell => ((z.1, Φ z.2) : Cell))
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).prod
        (fderiv ℝ Φ z.2 ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)) z :=
    hasFDerivAt_fst.prodMk (((hΦ.differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  exact congrArg (fun L : Cell →L[ℝ] ℝ => L q) (h₁.comp z h₂).fderiv

theorem smallTorusField_pull (t : ℝ × ℝ) (f : Ball) :
    smallTorusField t (smallPull Φ hΦ f) = smallPull Φ hΦ (smallTorusField t f) :=
  Subtype.ext <| funext fun z => by
    rw [smallTorusField_apply, fderiv_smallPull, map_zero, smallPull_apply, smallTorusField_apply]

include hΦ in
/-- An entry of the Jacobian of `Φ`. -/
theorem contDiff_smallJacobian (l k : Fin 3) :
    ContDiff ℝ ∞ fun w => ⟪smallAxis k, fderiv ℝ Φ w (smallAxis l)⟫ :=
  contDiff_const.inner ℝ ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem smallSpaceField_pull (l : Fin 3) (f : Ball) :
    smallSpaceField (smallAxis l) (smallPull Φ hΦ f) =
      ∑ k, smallSpaceFunction _ (contDiff_smallJacobian hΦ l k) *
        smallPull Φ hΦ (smallSpaceField (smallAxis k) f) := Subtype.ext <| funext fun z => by
  rw [smallSpaceField_apply, fderiv_smallPull]
  change fderiv ℝ (f : Cell → ℝ) (z.1, Φ z.2) (0, fderiv ℝ Φ z.2 (smallAxis l)) =
    ((∑ k, smallSpaceFunction _ (contDiff_smallJacobian hΦ l k) *
      smallPull Φ hΦ (smallSpaceField (smallAxis k) f) : Ball) : Cell → ℝ) z
  conv_lhs => rw [← smallAxis_expansion (fderiv ℝ Φ z.2 (smallAxis l))]
  have h (c : Fin 3 → ℝ) : ((0, ∑ k, c k • smallAxis k) : Cell) =
      ∑ k, c k • ((0, smallAxis k) : Cell) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul]
  change _ = ⟪smallAxis k, fderiv ℝ Φ z.2 (smallAxis l)⟫ *
    (smallSpaceField (smallAxis k) f : Cell → ℝ) (z.1, Φ z.2)
  rw [smallSpaceField_apply, smul_eq_mul]

end Pull

end NLW
