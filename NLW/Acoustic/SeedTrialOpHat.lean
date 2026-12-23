module

public import NLW.Acoustic.SeedTrialOpFarField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The jets of the base and of a trial field on the outer interval

Proof of Lemma 6.2, the change of the unknown (5.2). The derivative `ε ∂_κ` of the outer
representation at fixed angles is `∂_x - φ' ∂_Ω` after the translation of the angles, and `ε ∂_τ`,
`ε J⁻¹ X_i` are `∂_Ω = Ω · ∂_Θ` and the scaled rotations. With these fields the first and second
derivatives of `G^app = G_b + A`, and the first derivatives of the trial part `(ε / 2) f` of `G`, `f
= d_b⁻¹ F`, are smooth functions of the outer variables. If `A` is polynomially bounded, so are the
derivatives of `G^app`. The first derivatives of the trial part are bounded by the trial field, with
a polynomial loss.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The fields `ε ∂_κ, ε ∂_τ` and `ε J⁻¹ X_i` in the outer variables. -/
@[expose] noncomputable def seedTrialOpHat (q : JoinedParams) : Frame → Derivation ℝ Smooth Smooth
  | none => q.outerField none - seedTrialOpTurnField q • q.outerField (some none)
  | some n => q.outerField (some n)

theorem seedTrialOpHat_none (q : JoinedParams) (u : Smooth) : seedTrialOpHat q none u =
    q.outerField none u - seedTrialOpTurnField q * q.outerField (some none) u := rfl

/-- The ratio `R_b` as a function of the outer variables, cut off. -/
@[expose] noncomputable def seedTrialOpRatioField (q : JoinedParams) : Smooth :=
  seedTrialOpRadialOf fun x => seedTrialOpFarCut q x * seedTrialOpFarRatio q x

/-- The first derivatives of `G^app = G_b + A` along `∂_κ, ∂_τ, J⁻¹ X_i`. -/
@[expose] noncomputable def seedTrialOpShellFirst (q : JoinedParams) (A : Smooth) (k : Frame) : Smooth :=
  (if k = none then (1 / 2 : ℝ) • seedTrialOpRatioField q else 0) + q.ε⁻¹ • seedTrialOpHat q k A

/-- The second derivatives of `G^app = G_b + A` along `∂_κ, ∂_τ, J⁻¹ X_i`. -/
@[expose] noncomputable def seedTrialOpShellSecond (q : JoinedParams) (A : Smooth) (k n : Frame) :
    Smooth := q.ε⁻¹ • seedTrialOpHat q k (seedTrialOpShellFirst q A n)

/-- The first derivatives of `(ε / 2) f`, `f = d_b⁻¹ F`, along `∂_κ, ∂_τ, J⁻¹ X_i`. -/
@[expose] noncomputable def seedTrialOpShellTrial (q : JoinedParams) (F : Smooth) (k : Frame) : Smooth :=
  (1 / 2 : ℝ) • seedTrialOpHat q k (seedTrialOpDampField q * F)

theorem seedTrialOpShellTrial_sub (q : JoinedParams) (F F' : Smooth) (k : Frame) :
    seedTrialOpShellTrial q (F - F') k = seedTrialOpShellTrial q F k - seedTrialOpShellTrial q F' k := by
  rw [seedTrialOpShellTrial, seedTrialOpShellTrial, seedTrialOpShellTrial, mul_sub, map_sub, smul_sub]

theorem seedTrialOpShellTrial_zero (q : JoinedParams) (k : Frame) :
    seedTrialOpShellTrial q 0 k = 0 := by
  rw [seedTrialOpShellTrial, mul_zero, map_zero, smul_zero]

section Mild

variable {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
  {s : JoinedParams → X → Outer → ℝ} {F : JoinedParams → X → Smooth}
  (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z)
  (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1) q z.1)

include hP hF

theorem seedTrialOpMild_turn_one : SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ =>
    seedTrialOpTurnField q :=
  (seedTrialOpMild_turn hP hF).mono hP (a := 0) fun q x z _ => by
    rw [pow_zero, one_mul]
    linarith only [q.alpha_lt]

theorem seedTrialOpMild_hat (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    (h : SeedTrialOpMild P (N + 1) s F) (k : Frame) :
    SeedTrialOpMild P N s fun q x => seedTrialOpHat q k (F q x) := by
  cases k with
  | none =>
    exact .sub hP hs (.outerField hP hs h none)
      (.mul hP (seedTrialOpMild_turn_one hP hF) (.outerField hP hs h (some none)))
  | some n => exact .outerField hP hs h (some n)

theorem seedTrialOpMild_ratio : SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ =>
    seedTrialOpRatioField q :=
  .radial hP (fun q x z hz => contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio N)
    (hF q x z hz).all) hF (((seedTrialOpFarPoly_cut N (N + 1)).mul (fun _ _ h => h.two_le_inv)
      (seedTrialOpFarPoly_ratio N)).mono fun _ _ h => h.far)

omit hF in
private theorem inv_smul {r : JoinedParams → X → Outer → ℝ} (h : SeedTrialOpMild P N r F) :
    SeedTrialOpMild P N r fun q x => q.ε⁻¹ • F q x :=
  .smul hP h (a := 1) fun q x z hz => by rw [pow_one, abs_of_nonneg (hP q x z hz).inv_nonneg]

omit hF in
private theorem half_smul {r : JoinedParams → X → Outer → ℝ} (h : SeedTrialOpMild P N r F) :
    SeedTrialOpMild P N r fun q x => (1 / 2 : ℝ) • F q x :=
  .smul hP h (r := fun _ => 1 / 2) (a := 0) fun q x z _ => by
    rw [pow_zero, abs_of_pos (by norm_num)]
    norm_num

/-- The first derivatives of `G^app` are polynomially bounded. -/
theorem seedTrialOpMild_shellFirst (h : SeedTrialOpMild P (N + 1) (fun _ _ _ => 1) F) (k : Frame) :
    SeedTrialOpMild P N (fun _ _ _ => 1) fun q x => seedTrialOpShellFirst q (F q x) k := by
  have h₁ := inv_smul hP (seedTrialOpMild_hat hP hF (fun _ _ _ _ => zero_le_one) h k)
  cases k with
  | none =>
    exact .add hP (fun _ _ _ _ => zero_le_one)
      ((half_smul hP (seedTrialOpMild_ratio hP hF)).congr fun q _ => ite_eq_left_iff.2 (by simp)) h₁
  | some n =>
    exact .add hP (fun _ _ _ _ => zero_le_one)
      ((SeedTrialOpMild.zero fun _ _ _ _ => zero_le_one).congr fun q _ =>
        ite_eq_right_iff.2 (by simp)) h₁

/-- The first derivatives of the trial part are bounded by the trial field. -/
theorem seedTrialOpMild_shellTrial (hF' : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1 + 1) q z.1)
    (hs : ∀ q x z, P q x z → 0 ≤ s q x z) (h : SeedTrialOpMild P (N + 1) s F) (k : Frame) :
    SeedTrialOpMild P N s fun q x => seedTrialOpShellTrial q (F q x) k :=
  half_smul hP (seedTrialOpMild_hat hP hF hs (.mul hP (seedTrialOpMild_damp hP hF') h) k)

/-- The second derivatives of `G^app` are polynomially bounded. -/
theorem seedTrialOpMild_shellSecond
    (hF' : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1 + 1) q z.1)
    (h : SeedTrialOpMild P (N + 2) (fun _ _ _ => 1) F) (k n : Frame) :
    SeedTrialOpMild P N (fun _ _ _ => 1) fun q x => seedTrialOpShellSecond q (F q x) k n :=
  inv_smul hP (seedTrialOpMild_hat hP hF (fun _ _ _ _ => zero_le_one)
    (seedTrialOpMild_shellFirst hP hF' h n) k)

end Mild

end NLW
