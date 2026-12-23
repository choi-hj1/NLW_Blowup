module

public import NLW.Acoustic.OuterPhaseBounds
public import NLW.Acoustic.OuterPhaseExpandConst
public import NLW.Acoustic.OuterPhaseMain
public import NLW.Acoustic.OuterPhaseExpandOutgoingTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing charts of the phase geometry

Theorem 2 (Section 6.4) on the outgoing charts. Near the point the profile is `(κ - 1) / 2`, plus
`ε²` times the primitives of the outgoing incident waves at the actual phases, plus a remainder. The
remainder contains the mean of the inward potential, the term with `ε³` in (4.15) and the difference
to the exact solution. Its bound is a hypothesis here.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- **The outgoing charts of Theorem 2.** Let `N ≥ 2457600`, `Λ ≥ 1`, and let `B` bound the
derivatives of the envelopes. For all small `ε`, depending on these data only, all smooth envelopes
with values in `[0, 1]`, all `J ≥ 1`, all angles `θ`, all `-1/2 ≤ κ ≤ 1` and all points `n` of the
sphere: if the profile `F` agrees near `(0, κ, n)` with the sum of `(κ - 1) / 2`, of `ε²` times the
primitives of the outgoing waves in the chart with the center `c₀` and of a remainder `E` which has
a description without waves with an error at most `1 / (4 c Λ^(7/2))`, then `F` satisfies
`OuterPhaseNear` with the numerical constant `c = 491520³` and `M = N`. -/
theorem exists_outerPhaseExpand_outgoing {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 1 ≤ Λ) (B : ℕ → ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ j x, ‖iteratedFDeriv ℝ j lam x‖ ≤ B j) → ∀ {J ε : ℝ}, 1 ≤ J → 0 < ε → ε < δ₀ →
        ∀ (c₀ : UnitSphere) (θ : Angles), ∀ κ ∈ Icc (-(1 / 2) : ℝ) 1, ∀ (n : UnitSphere)
          (F E : Profile → ℝ) (η : ℝ) (w' : AngularIndex N → OuterPhaseWave), 0 ≤ η →
          η ≤ 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
          OuterPhaseLeading J ε η 0 0 ∅ w' E κ n →
          (F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ (q.2.1 - 1) / 2 + ∑ i : AngularIndex N, ε ^ 2 *
            outgoingAngularPrimitive N Λ lam i (q.2.1, frameProjection c₀ (J • q.2.2),
              outgoingAngularPhase N Λ ε i q.2.1 (q.1 • (ε⁻¹ • angularTime N) + θ +
                ((Λ : ℝ) / (10 * N) / ε) • frameProjection c₀ (J • q.2.2))) + E q) →
          OuterPhaseNear (AngularIndex N) J ε outerPhaseExpandConst Λ N F κ n := by
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ₀ : (0 : ℝ) < Λ := zero_lt_one.trans_le hΛR
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  obtain ⟨K, hK, hterm⟩ := exists_outerPhaseExpandOut_termBound hN hΛ B
  set c := outerPhaseExpandConst with hc
  have hc₂ : (2 : ℝ) ≤ c := by
    change (2 : ℝ) ≤ 491520 ^ 3
    norm_num
  have hc₀ : 0 < c := two_pos.trans_le hc₂
  set T := 1 / (4 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  let A : ℝ := (Finset.univ : Finset (AngularIndex N)).card * (4 * (K + K ^ 2)) + 1
  have hA : 0 < A := by positivity
  refine ⟨min 1 (T / A), by positivity, ?_⟩
  intro lam hlam hr hB J ε hJ hε hεδ c₀' θ κ hκ n F E η w' hη hη₁ hE hF
  have hε₁ : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hεA : ε * A < T := (lt_div_iff₀ hA).mp (hεδ.trans_le (min_le_right _ _))
  have hg : HasDerivAt (fun k : ℝ ↦ (k - 1) / 2) (1 / 2) κ :=
    ((hasDerivAt_id' κ).sub_const 1).div_const 2
  have hg₁ : deriv (fun k : ℝ ↦ (k - 1) / 2) = fun _ ↦ 1 / 2 :=
    funext fun k ↦ (((hasDerivAt_id' k).sub_const 1).div_const 2).deriv
  refine outerPhaseNear_of_expansion (s := Finset.univ) (g := fun k ↦ (k - 1) / 2)
    (Φ := fun i ↦ outerPhaseExpandTerm J (outerPhaseExpandOut N Λ lam c₀' i))
    (ϑ := fun i ↦ outerPhaseExpandOutPhase N Λ J ε c₀' θ i) hJ hε hε₁ hK
    ((contDiffAt_id.sub contDiffAt_const).div_const 2)
    (fun i _ ↦ hterm lam hlam hr hB hJ hε.ne' c₀' θ i κ hκ n) hE hη (hF.trans ?_)
    (outerPhaseExpandOut_waveSize hN hΛ hlam hr (zero_lt_one.trans_le hJ).ne' hε.ne' hκ θ n) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    refine congrArg (fun x ↦ (q.2.1 - 1) / 2 + x + E q) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← outerPhaseExpandOutPhase_eq hN₁]
    rfl
  · rw [hg₁]
    exact one_div_le_one_div_of_le two_pos hc₂
  · rw [hg₁]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 2).trans hc₂
  · rw [hg₁, deriv_const, abs_zero]
    exact hc₀.le
  · have h₁ : ((Finset.univ : Finset (AngularIndex N)).card : ℝ) * (4 * ε * (K + K ^ 2)) ≤ ε * A := by
      simp only [A]
      linarith only [hε]
    have h₂ : T + T = 1 / (2 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      rw [hT]
      field_simp
      norm_num
    rw [← h₂]
    exact add_le_add (h₁.trans hεA.le) hη₁

end NLW
