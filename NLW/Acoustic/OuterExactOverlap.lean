module

public import NLW.Acoustic.OuterExactAgree
public import NLW.Acoustic.OuterExactGlue
public import NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Agreement of the transition and the outgoing solutions

Section 6.3. The outgoing solution starts at `s = ε² R₀` from the state of the solution through the
transition, which exists on `[a₁, R₁]` with `a₁ < R₀ < R₁`. The phase of the transition is an exact
phase on the graphs `ε² R₀ ≤ s < ε² R₁` as well. Hence, if the outgoing solution stays inside the
tube of its comparison, its array in the outgoing normalization, relative to the outgoing
comparison, is the outgoing solution there. The two comparisons need not agree and no bound of their
difference after the initial graph is used.

The results summarized here hold under the hypotheses of `OuterExactSolution.eq_transition_phase`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

variable {ε α L J : ℝ} {Ω : Angles} {height ref₁ ref₂ : Phys → ℝ}

/-- The graphs of the transition decrease strictly in the parameter `r = s / ε²`. -/
theorem outerExact_transitionHeight_rate (hε : 0 < ε) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (x : Phys) :
    fderiv ℝ (outerExactTransitionHeight ε height) x (1, (0, 0), 0) < 0 := by
  rw [fderiv_outerExactTransitionHeight ε hh]
  have hv : ((ε ^ 2 * (1 : ℝ), ((0, 0), 0)) : Phys) = ε ^ 2 • ((1, (0, 0), 0) : Phys) := by
    refine Prod.ext ?_ ?_
    · simp
    · change (((0 : ℝ), (0 : ℝ)), (0 : Space)) = ε ^ 2 • (((0 : ℝ), (0 : ℝ)), (0 : Space))
      exact (smul_zero (ε ^ 2)).symm
  dsimp only
  rw [hv, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (pow_pos hε 2) (hrate _)

theorem periodic_outerExactTransitionHeight (hhp : AcousticPhysicalPeriodic height) :
    AcousticPhysicalPeriodic (outerExactTransitionHeight ε height) := by
  intro i x
  have h := hhp i (ε ^ 2 * x.1, x.2)
  have he : ((ε ^ 2 * x.1, x.2) : Phys) + acousticPhysicalAnglePeriod i =
      (ε ^ 2 * (x + acousticPhysicalAnglePeriod i).1, (x + acousticPhysicalAnglePeriod i).2) := by
    have h₀ : (x + acousticPhysicalAnglePeriod i).1 = x.1 := add_zero _
    rw [h₀]
    exact Prod.ext (add_zero _) rfl
  rw [he] at h
  exact h

variable {a₁ R₀ R₁ c₁ : ℝ} {k₁ n : ℕ} {G₁ : List Letter → ℝ → C(X, Vec)} {V₁ : ℝ → C(X, Vec)}

/-- The phase of the transition solution on the graphs `s = ε² r`: it has the derivatives of
the solution and solves the scaled equation. -/
theorem OuterExactSolution.transition_phase
    (h₁ : OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c₁ k₁ G₁ V₁) (hreg : OuterExactRegular a₁ R₁ n G₁) (hn : 2 ≤ n) (hε : 0 < ε)
    (hJ : J ≠ 0) (hR : nullSphereRadius (α * L) = ε * J) (hk : 1 ≤ k₁) (hc₁ : 0 < c₁)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ ref₁)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) {t : ℝ}
    (ht : t ∈ Ioo (ε ^ 2 * a₁) (ε ^ 2 * R₁)) (θ : Angles) (y : UnitSphere) :
    let U := outerExactPhase .transition ε (outerExactTransitionHeight ε height) ref₁ G₁
    ContDiffAt ℝ n U (height (t, θ, (y : Space)), θ, (y : Space)) ∧
      scaledAcousticGraphRhs α L 0 (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y = 0 := by
  intro U
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hrt : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
  have hr : t / ε ^ 2 ∈ Ioo a₁ R₁ := ⟨(lt_div_iff₀' hε₂).mpr ht.1, (div_lt_iff₀' hε₂).mpr ht.2⟩
  have hhr : outerExactTransitionHeight ε height (t / ε ^ 2, θ, (y : Space)) =
      height (t, θ, (y : Space)) := by rw [outerExactTransitionHeight, hrt]
  have hh' := contDiff_outerExactTransitionHeight ε hh
  have hrate' := outerExact_transitionHeight_rate hε hh hrate
  have hne (y : UnitSphere) : (y : Space) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero)
  have hU (r : ℝ) (hr : r ∈ Ioo a₁ R₁) (θ : Angles) (y : UnitSphere) : ContDiffAt ℝ n U
      (outerExactTransitionHeight ε height (r, θ, (y : Space)), θ, (y : Space)) :=
    contDiffAt_outerExactPhase (mode := .transition) hreg hh' href hrate' (x := (r, θ, (y : Space)))
      hr (hne y)
  refine ⟨?_, ?_⟩
  · rw [← hhr]
    exact hU _ hr θ y
  · rw [← hhr]
    exact h₁.scaledAcousticGraphRhs_eq_zero hε.ne' hJ hR hk hc₁ hh' href (fun x ↦ (hrate' x).ne)
      (outerExactProfile_phase hh' hrate' a₁ R₁)
      (fun r hr θ y ↦ (hU r hr θ y).of_le (by exact_mod_cast hn)) hr θ y

/-- Section 6.3, agreement on the common interval. The outgoing solution `G₂` starts at `s = ε² R₀`
from the state of the transition solution `G₁`, changed to the outgoing normalization and to the
outgoing comparison, which is the conclusion of `eventually_exists_outerExactCrossing`. It stays
strictly inside the tube of the outgoing comparison. Then on every interval `[ε² R₀, b]` with `b <
ε² R₁` the array of the transition phase in the outgoing normalization is `G₂`. -/
theorem OuterExactSolution.eq_transition_phase {c₂ c r D b : ℝ} {k₂ : ℕ}
    {G₂ : List Letter → ℝ → C(X, Vec)} {V₂ : ℝ → C(X, Vec)}
    (h₂ : OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) D c₂ k₂ G₂ V₂)
    (h₁ : OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c₁ k₁ G₁ V₁) (hreg : OuterExactRegular a₁ R₁ n G₁) (hn : 2 ≤ n) (hε : 0 < ε)
    (hJ : J ≠ 0) (hR : nullSphereRadius (α * L) = ε * J) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hc₁ : 0 < c₁) (hc : 0 < c) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (href₁ : ContDiff ℝ ∞ ref₁)
    (hrefp₁ : AcousticPhysicalPeriodic ref₁) (href₂ : ContDiff ℝ ∞ ref₂)
    (hrefp₂ : AcousticPhysicalPeriodic ref₂) (hR₀ : R₀ ∈ Ioo a₁ R₁) (hb₀ : ε ^ 2 * R₀ ≤ b)
    (hb₁ : b < ε ^ 2 * R₁) (hbD : b ≤ D)
    (htube : OuterExactPhaseTube .outgoing ε α L J Ω height ref₂ (ε ^ 2 * R₀) D c r)
    (hsmall : ∀ t ∈ Icc (ε ^ 2 * R₀) D, ‖G₂ [] t‖ < r)
    (hcross : ∀ (θ : Angles) (y : UnitSphere),
      G₂ [] (ε ^ 2 * R₀) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactRowMap ε (G₁ [] R₀ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) +
          outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) :
    ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ (θ : Angles) (y : UnitSphere),
      outerExactState .outgoing ε J Ω height
          (outerExactPhase .transition ε (outerExactTransitionHeight ε height) ref₁ G₁) ref₂
          (t, θ, (y : Space)) =
        G₂ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  let U := outerExactPhase .transition ε (outerExactTransitionHeight ε height) ref₁ G₁
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hh' := contDiff_outerExactTransitionHeight ε hh
  have hrate' := outerExact_transitionHeight_rate hε hh hrate
  have hin {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) : t ∈ Ioo (ε ^ 2 * a₁) (ε ^ 2 * R₁) :=
    ⟨(mul_lt_mul_of_pos_left hR₀.1 hε₂).trans_le ht.1, ht.2.trans_lt hb₁⟩
  have hsub : Icc (ε ^ 2 * R₀) b ⊆ Icc (ε ^ 2 * R₀) D := Icc_subset_Icc_right hbD
  have hph {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) (θ : Angles) (y : UnitSphere) :=
    h₁.transition_phase hreg hn hε hJ hR hk₁ hc₁ hh href₁ hrate (hin ht) θ y
  refine (h₂.mono le_rfl hbD).eq_state_of_phase (U := U) hε.ne' hJ hR hb₀ hk₂ hh hhp href₂ hrefp₂
    (fun x ↦ (hrate x).ne) hc (fun t ht ↦ htube t (hsub ht)) (fun t ht ↦ hsmall t (hsub ht))
    (periodic_outerExactPhase hh' hrate' (periodic_outerExactTransitionHeight hhp) hrefp₁)
    (fun t ht θ y ↦ ((hph ht θ y).1).of_le (by exact_mod_cast hn)) (fun t ht θ y ↦ (hph ht θ y).2)
    fun θ y ↦ ?_
  have hd : DifferentiableAt ℝ U (height (ε ^ 2 * R₀, θ, (y : Space)), θ, (y : Space)) :=
    ((hph ⟨le_rfl, hb₀⟩ θ y).1).differentiableAt (by
      exact_mod_cast (show n ≠ 0 by omega))
  have hst := h₁.state_eq_array hε.ne' hJ hk₁ hc₁ hh' href₁
    (outerExactProfile_phase hh' hrate' a₁ R₁) hR₀ θ y (hrate' _).ne hd
  rw [hcross θ y]
  funext i
  refine (outerExactArray_outgoing_eq hε.ne' Ω hh R₀ (θ, (y : Space)) hd
    (href₁.differentiable (by simp) _) (href₂.differentiable (by simp) _) i).trans ?_
  rw [Pi.add_apply, hst]
  rfl

end NLW
