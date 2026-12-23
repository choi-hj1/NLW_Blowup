module

public import NLW.Acoustic.SeedTrialOpLimit
public import NLW.Acoustic.JoinedLinearSeedTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The hypotheses of the solver of the seed on the trial operators

For the contraction in the proof of Proposition 6.1. From a family of small operators and a family
of damping operators on the smooth joined fields with norms at most `2 r` one obtains the operators
of all trial fields in the ball of radius `r` with the properties `SeedTrialBounds` of the solver of
the seed.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem lowerSourceSlots_lower (q : JoinedParams) {j k : ℕ} (h : k ≤ j) (i₀ : Option UnitSphere)
    (u : q.SourceSlots j i₀) : q.lowerSourceSlots (Nat.zero_le k) i₀ (q.lowerSourceSlots h i₀ u) =
      q.lowerSourceSlots (Nat.zero_le j) i₀ u :=
  PiLp.ext fun s => match s with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- For the contraction in the proof of Proposition 6.1. Let `S` and `D` be families of small
operators on the smooth fields with norms at most `2 r`, with the sizes `η`, `M` and the pointwise
bounds `Λ`, `Λ'`. Then the operators extend to the trial ball of radius `r`, and the extensions
satisfy the conditions of the solver with the Lipschitz constant `ε ^ (-c) Λ r` for `S` and `ε ^
(-c) Λ' r` for `D`. The exponent `c` depends only on the orders. The source `chirp` of the damping
is an arbitrary source of order `m`. -/
theorem exists_seedTrialBounds_of_family {m mid : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m) (h₇ : mid + 7 ≤ m) :
    ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ} {y₀ : UnitSphere} {r η M Λ Λ' : ℝ}
      {S D : q.fieldSpace → JoinedSmallOperator}, JoinedLinearOrderSmall (m + 1) Ω₀ q → 0 < r →
        SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S → SeedTrialOpFamily q m mid y₀ (2 * r) M Λ' D →
          ∃ Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀),
            SeedTrialOpIsLimit q m y₀ r S Ev ∧ SeedTrialOpIsLimit q m y₀ r D Ed ∧
              ∀ chirp : q.SupSource m y₀, ∃ b : ℝ,
                JoinedParams.SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp r η M (q.ε⁻¹ ^ c * (Λ * r))
                  (q.ε⁻¹ ^ c * (Λ * r)) (q.ε⁻¹ ^ c * (Λ' * r)) b := by
  have hm : 32 ≤ m := h₃₂.trans hmid
  obtain ⟨c₁, h₁⟩ := SeedTrialOpFamily.exists_lipschitz_low m mid hm
  obtain ⟨c₂, h₂⟩ := SeedTrialOpFamily.exists_lipschitz_mid hm h₇ hmid
  refine ⟨c₁ + c₂ + 2, fun {q Ω₀ y₀ r η M Λ Λ' S D} hq hr hS hD => ?_⟩
  obtain ⟨Ev, hEv⟩ := hS.exists_isLimit hq (by omega)
  obtain ⟨Ed, hEd⟩ := hD.exists_isLimit hq (by omega)
  refine ⟨Ev, Ed, hEv, hEd, fun chirp => ?_⟩
  obtain ⟨b, hb, hval⟩ := hD.exists_value_mid hq hm h₇ hr hEd
  have h1 : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
  have hΛ := hS.bound_nonneg
  have hΛ' := hD.bound_nonneg
  have habs {L : ℝ} (hL : 0 ≤ L) {a : ℕ} (ha : a + 2 ≤ c₁ + c₂ + 2) :
      q.ε⁻¹ ^ a * (L * (2 * r)) ≤ q.ε⁻¹ ^ (c₁ + c₂ + 2) * (L * r) := by
    have h := hq.trialOp_absorb (C := 2) (n := 2) (a := a) (b := c₁ + c₂ + 2) (by norm_num) (by omega)
      (X := L * r) (by positivity)
    refine (le_of_eq ?_).trans h
    ring
  have hlim {T : q.fieldSpace → JoinedSmallOperator} {θ L : ℝ}
      (hT : SeedTrialOpFamily q m mid y₀ (2 * r) θ L T)
      {A : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
      (hA : SeedTrialOpIsLimit q m y₀ r T A) (v : q.FieldSlots m (some y₀)) (hv : v ∈ q.seedBall m y₀ r) :
      ∃ E : ℕ → JoinedSmallOperator, (∀ n, (E n).Small q m θ) ∧
        Tendsto (fun n => q.smallField (E n) (some y₀)) atTop (𝓝 (A v)) := by
    obtain ⟨z, hz⟩ := exists_seedTrialOpApprox hr hv
    exact ⟨fun n => T (z n), fun n => hT.small _ (hz.ball n), hA v z hz⟩
  let g₀ : q.Source mid (some y₀) := q.lowerSource hmid (some y₀) (q.ofSupSource m y₀ chirp)
  refine ⟨‖g₀‖ + b,
    { size_nonneg := hD.size_nonneg
      bound_nonneg := by positivity
      trial_limit := hlim hS hEv
      damping_limit := hlim hD hEd
      trial_lipschitz := fun v hv w hw u hu y => (h₁ hq hS hr hEv v hv w hw u hu y).trans
        (mul_le_mul_of_nonneg_right (habs hΛ (by omega)) (JoinedParams.supNorm_nonneg _))
      damping_lipschitz := fun v hv w hw u hu y => (h₁ hq hD hr hEd v hv w hw u hu y).trans
        (mul_le_mul_of_nonneg_right (habs hΛ' (by omega)) (JoinedParams.supNorm_nonneg _))
      trial_mid := fun v hv w hw u hu => ?_
      chirp_mid := fun v hv u hu => ?_ }⟩
  · obtain ⟨g, hg, hgb⟩ := h₂ hq hS hr hEv v hv w hw u hu
    exact ⟨g, hg, hgb.trans (mul_le_mul_of_nonneg_right (habs hΛ (by omega)) (norm_nonneg _))⟩
  · obtain ⟨g, hg, hgb⟩ := hval v hv u hu
    refine ⟨g₀ - g, ?_, (norm_sub_le _ _).trans (add_le_add_right hgb _)⟩
    rw [hg, ← lowerSourceSlots_lower q hmid, ← map_sub]
    rfl

end NLW
