module

public import NLW.Acoustic.OuterPhasePrimitiveOutSide
import all NLW.Acoustic.OuterPhasePrimitiveInward
import NLW.Acoustic.OuterPhasePrimitiveDefect
import NLW.Acoustic.OuterPhaseExpandRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial derivative of the difference of the inward and the outgoing waves

Theorem 2, the first inequality of (2.11). The radial derivative of the difference of the sum of the
leading inward terms and the sum of the outgoing terms is at most `(8 c + 1) ε`, `c = 491520³`, for
`1 - ε ≤ κ ≤ 1` and `ε` small depending on the history. The constant of this bound is numerical. The
constant `C₁` of the theorem may depend on `n`, `η_*`, `d₀`, `Λ` and `N`; the final assembly fixes
`η₀` first (`exists_eventually_finalAssembly_geometry`).
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- For `1 - ε ≤ κ ≤ 1`, `κ > 1 - ε^(1/8)`, and small `ε` depending on the history with
`N ≥ 2457600`, the difference of the leading inward terms and of the outgoing terms over the waves
of `outerPhaseActiveSet` has a derivative in `κ` at most `(8 c + 1) ε`, `c = 491520³`. -/
theorem exists_outerPhase_exchange_radial (hN' : 2457600 ≤ N) : ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ →
    ∀ θ : Angles, ∀ κ ∈ Icc (1 - u.eps) 1, u.start < κ → ∀ n : UnitSphere,
      |fderiv ℝ (fun q ↦
        ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
          (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)) q -
        ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
          (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q)
              (0, κ, (n : Space)) (0, 1, 0)| ≤ (8 * outerPhaseExpandConst + 1) * u.eps := by
  obtain ⟨K₁, hK₁, hin⟩ := H.exists_outerPhaseInward_active
  obtain ⟨K₂, hK₂, hout⟩ := H.exists_outerPhaseOutgoing_active hN'
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hc : 0 ≤ outerPhaseExpandConst := zero_le_one.trans one_le_outerPhaseExpandConst
  refine ⟨min (1 / (10 * (Λ : ℝ) ^ 2)) (1 / (4 * N * (K₁ + K₂) + 1)), by positivity, ?_⟩
  intro u hu θ κ hκ hstart n
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hsmall : 4 * N * (K₁ + K₂) * u.eps ≤ 1 := by
    have h := (hu.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, he]
  have hseen : H.OuterPhaseExpandSeen u κ 1 n :=
    H.outerPhaseExpandSeen_one u n (by linarith only [hκ.1, hu.trans_le (min_le_left _ _)])
  have hactive := hout u θ κ ⟨by linarith only [hκ.1, he₁], hκ.2⟩ n
  obtain ⟨hterms, hwaves⟩ := hin u θ κ hstart n
  have hd (Φ : H.OuterPhaseInwardIndex u → Profile × ℝ → ℝ) (ϑ : H.OuterPhaseInwardIndex u → Profile → ℝ)
      (K : ℝ) (hK : 0 ≤ K) (h : ∀ x ∈ H.outerPhaseActiveSet u n,
        OuterPhaseTermBound u.radius u.eps K (Φ x) (ϑ x) (0, κ, (n : Space)))
      (hw : OuterPhaseWaveSize outerPhaseExpandConst Λ N 1 (H.outerPhaseActiveSet u n) fun x ↦
        outerPhaseWaveAt u.radius u.eps (Φ x) (ϑ x) (0, κ, (n : Space))) :
      DifferentiableAt ℝ (fun q ↦ ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile (Φ x) (ϑ x) q)
          (0, κ, (n : Space)) ∧
        |fderiv ℝ (fun q ↦ ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile (Φ x) (ϑ x) q)
          (0, κ, (n : Space)) (0, 1, 0)| ≤
            4 * outerPhaseExpandConst * u.eps + 4 * N * K * u.eps ^ 2 := by
    constructor
    · exact (outerPhaseLeading_sum (w := fun x ↦ outerPhaseWaveAt u.radius u.eps (Φ x) (ϑ x)
        (0, κ, (n : Space))) _ fun x hx ↦
          (h x hx).leading hJ he he₁ hK x rfl).regular.differentiableAt (by simp)
    · have hF : (fun q ↦ ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile (Φ x) (ϑ x) q) =
          fun q ↦ (fun _ : ℝ ↦ (0 : ℝ)) q.2.1 + ∑ x ∈ H.outerPhaseActiveSet u n,
            u.eps ^ 2 * outerPhaseProfile (Φ x) (ϑ x) q + (fun _ : Profile ↦ (0 : ℝ)) q := by
        funext q
        beta_reduce
        rw [zero_add, add_zero]
      have h₁ := abs_outerPhase_radial_sub_le (g := fun _ ↦ 0) (E := fun _ ↦ 0) (η' := 0) he hΛ₁ hN₀ hc
        zero_le_one hK (differentiableAt_const _) h hw (differentiableAt_const _)
          (by rw [fderiv_fun_const]; simp) (Eventually.of_forall fun q ↦ congrFun hF q)
      rwa [deriv_const, sub_zero, add_zero, mul_one] at h₁
  obtain ⟨d₁, b₁⟩ := hd _ _ K₁ hK₁ hterms (hwaves 1 zero_le_one hseen).waves
  obtain ⟨d₂, b₂⟩ := hd _ _ K₂ hK₂ hactive.bound hactive.waves
  rw [fderiv_fun_sub d₁ d₂, sub_apply]
  refine (abs_sub _ _).trans ((add_le_add b₁ b₂).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right hsmall he.le
  linarith only [h₁]

end SeedTaperHistory

end NLW
