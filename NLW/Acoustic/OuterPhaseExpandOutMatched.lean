module

public import NLW.Acoustic.OuterPhaseExpandOutDiff
import NLW.Acoustic.OuterChartBootHighBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase geometry of matched exact solutions on the outgoing charts

Theorem 2 on the outgoing charts, for an exact solution with the control (4.23) and small data at
`ε² R₀`. The lower bound `Rmin` of `R₀` depends on the constants of the control, of the height and
of the frame, and the bound for `ε` does not depend on `R₀`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The constant of the exact difference is small for large `R₀`, if the data at `ε² R₀` divided by
`ε` are small. -/
private theorem exists_diffConst_le (N Λ j : ℕ) {Q D τ : ℝ} (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ Rmin ≥ (1 : ℝ), ∃ σ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ ε X₀ : ℝ, X₀ / ε ≤ σ →
      outerPhaseExpandDiffConst N Λ j Q D R₀ ε X₀ ≤ τ := by
  let c := 1 + ‖angularTime N‖ + (Λ : ℝ)
  let m := 1 + (Λ / ((10 * N : ℕ) : ℝ))⁻¹
  let A := 4 * (1 + 16 * c ^ 2 * D) ^ 2
  let B := 16 * m ^ 2 * c ^ 2
  let b := Q + B * ((6 * D + 2) * (2 * Q * ChartSystem.capConstant j))
  have hcap := ChartSystem.capConstant_nonneg j
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hb : 0 ≤ b := by positivity
  have hlim : Tendsto (fun R : ℝ ↦ R ^ (-(3 / 8) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)
  have hsmall : 0 < τ / (2 * (A * b + 1)) := by positivity
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hsmall))
  refine ⟨max 1 R₁, le_max_left _ _, τ / (2 * (A * B + 1)), by positivity, fun R₀ hR₀ ε X₀ hX ↦ ?_⟩
  have h₁ : R₀ ^ (-(3 / 8) : ℝ) < τ / (2 * (A * b + 1)) := hR₁ R₀ ((le_max_right _ _).trans hR₀)
  have hR : 0 < R₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hR₀)
  have hp : 0 ≤ R₀ ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg hR.le _
  have h₂ : outerPhaseExpandDiffConst N Λ j Q D R₀ ε X₀ =
      A * b * R₀ ^ (-(3 / 8) : ℝ) + A * B * (X₀ / ε) := by
    simp only [outerPhaseExpandDiffConst, A, B, b, c, m]
    ring
  have h₃ : A * b * R₀ ^ (-(3 / 8) : ℝ) ≤ τ / 2 := by
    calc _ ≤ (A * b + 1) * (τ / (2 * (A * b + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) h₁.le hp (by positivity)
      _ = _ := by field_simp
  have h₄ : A * B * (X₀ / ε) ≤ τ / 2 := by
    calc _ ≤ A * B * (τ / (2 * (A * B + 1))) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (A * B + 1) * (τ / (2 * (A * B + 1))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = _ := by field_simp
  rw [h₂]
  linarith only [h₃, h₄]

/-- **The outgoing charts of Theorem 2 for matched exact solutions.** Let `N ≥ 2457600`, `Λ ≥ 4`,
and fix the order `j ≥ 6` of the control and nonnegative constants `C`, `Q`, `D`. There are `Rmin ≥
1` and a number `σ > 0`, which depend on these data only, such that for every family of outgoing
data with `OuterChartInputBounds`, for all small `ε` depending on the family, and for `R₀ ≥ Rmin`,
the following holds for every exact solution `G` with `OuterPhaseExpandMatched` whose data at `ε²
R₀` are at most `X₀ ≤ σ ε`. Let `R ≥ 1`, let the point `n` of the sphere have its chart position in
the shrinking disk at a time `ε² R₀ ≤ t ≤ 3/2`, and let the height `κ` of the graph there be in
`[-1/2, 1)`. If the profile `F` agrees near `(0, κ, n)` with `G` plus a function `E`, and if the
mean of the outgoing data plus `E` has a description without waves with an error at most `1 / (16 c
Λ^(7/2))`, then `F` satisfies `OuterPhaseNear` at `(κ, n)` with `c = 491520³` and `M = N`. -/
theorem exists_outerPhaseExpand_outgoing_matched {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {j : ℕ} (hj : 6 ≤ j)
    {C Q D : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    ∃ Rmin ≥ (1 : ℝ), ∃ σ > (0 : ℝ), ∀ {P : Type*} {ε : P → ℝ} {I : P → OuterChartInput},
      OuterChartInputBounds ε I → ∃ δ₀ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ i : P, ε i < δ₀ →
      ∀ {O : OuterProfile} {r X₀ : ℝ} {o : ℝ × ℝ} {J : ℕ} {G w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ} {Ω : Set OuterChartPoint}, 0 ≤ X₀ → X₀ ≤ σ * ε i →
        OuterPhaseExpandMatched O (outerChartActualFrame N Λ) (ε i) ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ r Q D
          X₀ o j J G (outerChartPhysical N Λ (ε i) (I i)) w p Ω →
        ∀ {R : ℝ}, 1 ≤ R → ∀ (c₀ n : UnitSphere) (θ : Angles), ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          frameProjection c₀ (R • (n : Space)) ∈ slowDisk C (ε i) R₀ r o t →
          let z := outerPhaseExpandOutPoint N Λ R (ε i) c₀ θ
          let κ := O.height (ε i) (z (0, t, (n : Space)))
          κ ∈ Ico (-(1 / 2) : ℝ) 1 → ∀ (F E : Profile → ℝ) (η : ℝ) (w' : AngularIndex N → OuterPhaseWave),
            0 ≤ η → η ≤ 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
            OuterPhaseLeading R (ε i) η 0 0 ∅ w'
              (fun q ↦ (I i).mean (frameProjection c₀ (R • q.2.2)) + E q) κ n →
            (F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ G (z q) + E q) →
            OuterPhaseNear (AngularIndex N) R (ε i) outerPhaseExpandConst Λ N F κ n := by
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hc₀ : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  set T := 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  obtain ⟨Rmin, hRmin, σ, hσ, hsmall⟩ := exists_diffConst_le N Λ j hQ hD (half_pos hT₀)
  refine ⟨Rmin, hRmin, σ, hσ, ?_⟩
  intro P ε I h
  obtain ⟨δ₀, hδ₀, hreg⟩ := exists_outerPhaseExpand_outgoing_profile h hN hΛ
  refine ⟨δ₀, hδ₀, ?_⟩
  intro R₀ hR₀ i hi O r X₀ o J G w p Ω hX₀ hXσ hm R hR c₀ n θ t ht hn z κ hκ F E η w' hη hη₁ hE hF
  obtain ⟨hε, hε₁⟩ := h.small i
  have hjet := hm.jet hj (by omega) (by omega) hR hε hε₁ (hRmin.trans hR₀) hC hQ hD hX₀ c₀ n θ ht hn
  have hK := hsmall R₀ hR₀ (ε i) X₀ ((div_le_iff₀ hε).mpr hXσ)
  set K := outerPhaseExpandDiffConst N Λ j Q D R₀ (ε i) X₀
  have hlead := (hjet.mono (c₁ := ε i * (T / 2)) (c₂ := T / 2) (mul_le_mul_of_nonneg_left hK hε.le)
    hK).leading (w := w') hR hε.le hε₁ hT₀.le
  have hsum := hE.add hlead
  rw [add_zero] at hsum
  refine hreg i hi hR c₀ θ κ hκ n F (fun q ↦ E q + (G (z q) - outerChartPhysical N Λ (ε i) (I i) (z q)))
    (η + T) w' (add_nonneg hη hT₀.le) ?_ (hsum.congr (Filter.Eventually.of_forall fun q ↦ ?_))
      (hF.trans (Filter.Eventually.of_forall fun q ↦ ?_))
  · have h₁ : T + T = 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      rw [hT]
      field_simp
      norm_num
    exact (add_le_add hη₁ le_rfl).trans_eq h₁
  · exact (add_assoc _ _ _).symm
  · change G (z q) + E q = outerChartPhysical N Λ (ε i) (I i) (z q) +
      (E q + (G (z q) - outerChartPhysical N Λ (ε i) (I i) (z q)))
    ring

end NLW
