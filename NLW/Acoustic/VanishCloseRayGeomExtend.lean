module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishCloseRayGeomJetCongr

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A base which is glued only over the ball of the seed

The base of the realized trial is an extension of the seed from the closed ball `κ ≥ -1/4` to the
whole space, so that it equals the glued base only over this ball. Outside the ball the outer graph
of a profile can represent every function. Hence the profile can be changed for `κ < -1/4` so that
the glued base equals the given smooth base everywhere. The phase bounds, which are stated on
`-1/4 ≤ κ ≤ K`, do not change.

* `rayGeomExtendProfile`: the changed profile.
* `rayGeomExtendProfile_glued`: the glued base of the changed profile.
* `RayGeomSeed.extend`, `RayPhasePrimitive.extend`: the hypotheses for the changed profile.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Seed" => Angles × ℝ × Space

/-- The profile of the function `b` on the outer region, minus the profile `Gc`. -/
@[expose] def rayGeomProfileDefect (α L : ℝ) (b : Slow → ℝ) (Gc : Seed → ℝ) (x : Seed) : ℝ :=
  (b (x.1, interiorSimilarityRadius α L x.2.1 • (sphereNormalize x.2.2 : Space)) -
      Real.log (1 + interiorSimilarityRadius α L x.2.1)) / α -
    Gc (x.1, x.2.1, (sphereNormalize x.2.2 : Space))

/-- The profile `Gc`, changed for `κ < -1/4` to the profile of `b`. -/
@[expose] def rayGeomExtendProfile (α L : ℝ) (b : Slow → ℝ) (Gc : Seed → ℝ) (x : Seed) : ℝ :=
  if x.2.1 < -(1 / 4) then Gc x + rayGeomProfileDefect α L b Gc x else Gc x

variable {α L K ε : ℝ} {gb : Space → ℝ} {fb : Slow → ℝ} {b : Slow → ℝ} {Gc Zs : Seed → ℝ}

theorem rayGeomExtendProfile_of_le {x : Seed} (hx : -(1 / 4 : ℝ) ≤ x.2.1) :
    rayGeomExtendProfile α L b Gc x = Gc x := ite_eq_right hx.not_gt

/-- The radius of a point is a function of its null coordinate. -/
theorem interiorSimilarityRadius_rayGeomKappa (hα : 0 < α) (hL : 0 < L) (y : Space) :
    interiorSimilarityRadius α L (rayGeomKappa α L y) = ‖y‖ := by
  have h₁ : α * L * rayGeomKappa α L y = (1 - ‖y‖) / (1 + ‖y‖) := by
    rw [rayGeomKappa_eq]
    field_simp
  have h₂ : 1 + ‖y‖ ≠ 0 := by positivity
  rw [interiorSimilarityRadius, h₁]
  field_simp
  ring

/-- The null coordinate `-1/4` is the radius of the closed ball of the seed. -/
theorem interiorSimilarityRadius_neg_quarter :
    interiorSimilarityRadius α L (-(1 / 4)) = fullConeSimilarityRadius α L := by
  rw [interiorSimilarityRadius, fullConeSimilarityRadius]
  congr 1 <;> ring

/-- The closed ball of the seed is the region `κ ≥ -1/4`. -/
theorem norm_le_fullCone_iff (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (y : Space) :
    ‖y‖ ≤ fullConeSimilarityRadius α L ↔ -(1 / 4 : ℝ) ≤ rayGeomKappa α L y := by
  have h := mul_pos hα hL
  rw [fullConeSimilarityRadius, rayGeomKappa_eq, le_div_iff₀ (by linarith only [hαL]),
    le_div_iff₀ (by positivity)]
  constructor <;> intro h₁ <;> linarith only [h₁]

/-- The outer branch of the glued base. -/
private theorem glued_outer_eq {θ : Angles} {y : Space}
    (hy : interiorSimilarityRadius α L K < ‖y‖) :
    graphTrialGluedBase α L K ε gb fb Gc (θ, y) =
      α * Gc (θ, rayGeomKappa α L y, (sphereNormalize y : Space)) + Real.log (1 + ‖y‖) := by
  rw [graphTrialGluedBase, seedSimilarityGraph, ite_eq_right hy.not_ge]
  rfl

/-- **The glued base of the changed profile** is the given function everywhere, when this holds over
the ball `κ ≥ -1/4` for the original profile. -/
theorem rayGeomExtendProfile_glued (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) :
    b = graphTrialGluedBase α L K ε gb fb (rayGeomExtendProfile α L b Gc) := by
  funext ⟨θ, y⟩
  rcases le_or_gt ‖y‖ (interiorSimilarityRadius α L K) with hy | hy
  · have hκ : 0 < rayGeomKappa α L y := by
      by_contra! hle
      have h₁ : interiorSimilarityRadius α L K < 1 := interiorSimilarityRadius_lt_one hα hL hK
      rw [rayGeomKappa_eq, div_le_iff₀ (by positivity)] at hle
      linarith only [hle, hy, h₁]
    have hR : ‖y‖ ≤ fullConeSimilarityRadius α L :=
      (norm_le_fullCone_iff hα hL hαL y).2 (by linarith only [hκ])
    rw [hb θ y (mem_closedBall_zero_iff.mpr hR)]
    simp only [graphTrialGluedBase, seedSimilarityGraph, ite_eq_left hy]
  · rw [glued_outer_eq hy]
    rcases lt_or_ge (rayGeomKappa α L y) (-(1 / 4)) with hκ | hκ
    · have hy₀ : y ≠ 0 := by
        rintro rfl
        have h₁ : 0 < rayGeomKappa α L 0 := by
          rw [rayGeomKappa_eq, norm_zero]
          positivity
        linarith only [h₁, hκ]
      have hn : ‖y‖ • (sphereNormalize y : Space) = y := by
        rw [coe_sphereNormalize_of_ne_zero hy₀, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy₀), one_smul]
      rw [rayGeomExtendProfile, ite_eq_left hκ, rayGeomProfileDefect]
      dsimp only
      rw [interiorSimilarityRadius_rayGeomKappa hα hL, sphereNormalize_coe, hn]
      field_simp
      ring
    · rw [rayGeomExtendProfile_of_le hκ, ← glued_outer_eq hy]
      exact hb θ y (mem_closedBall_zero_iff.mpr ((norm_le_fullCone_iff hα hL hαL y).2 hκ))

/-- The defect vanishes where the function is the glued base. -/
private theorem defect_eq_zero (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) {x : Seed}
    (hx : -(1 / 4 : ℝ) ≤ x.2.1) (hx₁ : x.2.1 < 1) (hK : 1 ≤ K) :
    rayGeomProfileDefect α L b Gc x = 0 := by
  obtain ⟨θ, κ, w⟩ := x
  dsimp only at hx hx₁
  have hl := mul_pos hα hL
  have h₁ : α * L * κ < 1 := by
    have h := mul_lt_mul_of_pos_left hx₁ hl
    linarith only [h, hαL]
  have h₂ : 0 < 1 + α * L * κ := by
    have h := mul_le_mul_of_nonneg_left hx hl.le
    linarith only [h, hαL]
  have hρ : 0 < interiorSimilarityRadius α L κ := div_pos (by linarith only [h₁]) h₂
  set y : Space := interiorSimilarityRadius α L κ • (sphereNormalize w : Space) with hy
  have hn : ‖y‖ = interiorSimilarityRadius α L κ := by
    rw [hy, norm_smul, Real.norm_of_nonneg hρ.le, mem_sphere_zero_iff_norm.mp (sphereNormalize w).2,
      mul_one]
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact hρ.ne')
  have hκ : rayGeomKappa α L y = κ := by
    have h : 1 + α * L * κ ≠ 0 := h₂.ne'
    have hα' := hα.ne'
    have hL' := hL.ne'
    rw [rayGeomKappa_eq, hn, div_eq_iff (by positivity), interiorSimilarityRadius]
    field_simp
    ring
  have hs : (sphereNormalize y : Space) = sphereNormalize w := by
    rw [coe_sphereNormalize_of_ne_zero hy₀, hn, hy, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have ho : interiorSimilarityRadius α L K < ‖y‖ := by
    have h := mul_lt_mul_of_pos_left (hx₁.trans_le hK) hl
    rw [hn, interiorSimilarityRadius, interiorSimilarityRadius,
      div_lt_div_iff₀ (by linarith only [h, h₂]) h₂]
    linarith only [h]
  have hg := hb θ y (mem_closedBall_zero_iff.mpr ((norm_le_fullCone_iff hα hL hαL y).2
    (by rw [hκ]; exact hx)))
  rw [glued_outer_eq ho, hκ, hs, hn] at hg
  rw [rayGeomProfileDefect]
  dsimp only
  rw [← hy, hg]
  field_simp
  ring

/-- The changed profile is twice continuously differentiable at the endpoint. -/
private theorem extend_regular_endpoint (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 1 ≤ K)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) (hbs : ContDiff ℝ 2 b) (θ : Angles)
    (n : UnitSphere) (hG : ContDiffAt ℝ 2 Gc (θ, -(1 / 4), (n : Space))) :
    ContDiffAt ℝ 2 (rayGeomExtendProfile α L b Gc) (θ, -(1 / 4), (n : Space)) := by
  set x₀ : Seed := (θ, -(1 / 4), (n : Space)) with hx₀
  have hl := mul_pos hα hL
  have hn₀ : (n : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp n.2]
    exact one_ne_zero)
  have hev : rayGeomExtendProfile α L b Gc =ᶠ[𝓝 x₀]
      fun x ↦ Gc x + rayGeomProfileDefect α L b Gc x := by
    filter_upwards [continuous_snd.fst.continuousAt.eventually (gt_mem_nhds
      (show x₀.2.1 < 1 by norm_num [hx₀]))] with x hx
    rcases lt_or_ge x.2.1 (-(1 / 4)) with h | h
    · rw [rayGeomExtendProfile, ite_eq_left h]
    · rw [rayGeomExtendProfile_of_le h, defect_eq_zero hα hL hαL hb h hx hK, add_zero]
  have hκ : ContDiffAt ℝ 2 (fun x : Seed ↦ x.2.1) x₀ := contDiffAt_snd.fst
  have hd : 1 + α * L * x₀.2.1 ≠ 0 := by
    change 1 + α * L * (-(1 / 4)) ≠ 0
    have : 0 < 1 + α * L * (-(1 / 4)) := by linarith only [hαL, hl]
    exact this.ne'
  have hρ : ContDiffAt ℝ 2 (fun x : Seed ↦ interiorSimilarityRadius α L x.2.1) x₀ :=
    (contDiffAt_const.sub (contDiffAt_const.mul hκ)).div
      (contDiffAt_const.add (contDiffAt_const.mul hκ)) hd
  have hs : ContDiffAt ℝ 2 (fun x : Seed ↦ (sphereNormalize x.2.2 : Space)) x₀ :=
    ContDiffAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space))
      (f := fun x : Seed ↦ x.2.2) x₀ ((contDiffAt_sphereNormalize hn₀).of_le (by simp))
      contDiffAt_snd.snd
  have hlog : 1 + interiorSimilarityRadius α L x₀.2.1 ≠ 0 := by
    have h : 0 < interiorSimilarityRadius α L x₀.2.1 := by
      change 0 < interiorSimilarityRadius α L (-(1 / 4))
      refine div_pos ?_ ?_ <;> linarith only [hαL, hl]
    positivity
  refine ContDiffAt.congr_of_eventuallyEq (hG.add ((((hbs.contDiffAt.comp x₀
    (contDiffAt_fst.prodMk (hρ.smul hs))).sub ((contDiffAt_const.add hρ).log hlog)).div_const α).sub
      ?_)) hev
  refine ContDiffAt.comp (g := Gc) x₀ ?_ (contDiffAt_fst.prodMk (hκ.prodMk hs))
  change ContDiffAt ℝ 2 Gc (θ, -(1 / 4), (sphereNormalize (n : Space) : Space))
  rw [sphereNormalize_coe]
  exact hG

/-- The changed profile is twice continuously differentiable on the region of the phase bounds. -/
theorem contDiffAt_rayGeomExtendProfile (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 1 ≤ K)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) (hbs : ContDiff ℝ 2 b)
    (hG : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc (θ, κ, (n : Space))) (θ : Angles) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K)
    (n : UnitSphere) : ContDiffAt ℝ 2 (rayGeomExtendProfile α L b Gc) (θ, κ, (n : Space)) := by
  rcases hκ.1.eq_or_lt with h | h
  · subst h
    exact extend_regular_endpoint hα hL hαL hK hb hbs θ n (hG θ _ hκ n)
  · refine (hG θ κ hκ n).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds
      (show -(1 / 4 : ℝ) < ((θ, κ, (n : Space)) : Seed).2.1 from h))] with x hx
    exact rayGeomExtendProfile_of_le hx.le

variable {ι : Type*} {m : ℕ} {Λ d C c η C₁ L₁ L₂ : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}

/-- **The hypotheses on the seed for the changed profile.** -/
theorem RayGeomSeed.extend (h : RayGeomSeed m α L K ε Λ d C c rate center g fb Gc) (hα : 0 < α)
    (hL : 0 < L) (hαL : α * L < 1) (hK : 2 ≤ K)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) (hbs : ContDiff ℝ 2 b) :
    RayGeomSeed m α L K ε Λ d C c rate center g fb (rayGeomExtendProfile α L b Gc) :=
  { h with
    matching := fun θ κ hκ y ↦ by
      rw [rayGeomExtendProfile_of_le (show -(1 / 4 : ℝ) ≤ κ by linarith only [hκ.1, hK])]
      exact h.matching θ κ hκ y
    phase := h.phase.congr_profile hK (fun _ hx ↦ rayGeomExtendProfile_of_le hx.le)
      (contDiffAt_rayGeomExtendProfile hα hL hαL (one_le_two.trans hK) hb hbs h.phase.regular) }

/-- **The hypothesis (2.11) for the changed profile.** -/
theorem RayPhasePrimitive.extend {J : ℝ} (h : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 1 ≤ K)
    (hb : ∀ (θ : Angles), ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      b (θ, y) = graphTrialGluedBase α L K ε gb fb Gc (θ, y)) (hbs : ContDiff ℝ 2 b)
    (hG : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc (θ, κ, (n : Space))) :
    RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate (rayGeomExtendProfile α L b Gc) Zs :=
  h.congr_profile (fun _ hx ↦ rayGeomExtendProfile_of_le hx.le) hG
    (contDiffAt_rayGeomExtendProfile hα hL hαL hK hb hbs hG)

end NLW
