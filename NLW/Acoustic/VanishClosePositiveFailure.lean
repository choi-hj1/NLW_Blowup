module

public import NLW.Acoustic.VanishClosePositiveSlots
public import NLW.Acoustic.VanishCloseGapExtractionFailure

/-! # Gap nullity for the failure sequence

Step 3 of the proof of Lemma 8.10, for the sign measures of `GraphJoinFailureSequence`. Both entries
of its pair carry the same cutoff in `H ⟨ξ⟩`, and the first one contains the metric root, so the
normalization of the first field is one.

* `exists_vanishClosePositive_failure_windows`: the zero-mass condition on the windows of (2.20).
  The dynamical input is the finite-scale covariance above a positive slot which depends only on the
  metrics.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)

/-- Step 3 of the proof of Lemma 8.10, with the windows of (2.20), for the failure sequence: the
zero-mass condition of `GraphJoinPlateauSignGapFaceData` for the sign measures `S.μPlus` and
`S.μMinus`, rescaled by `vanishCloseRescale`. The metric and energy hypotheses are those of
`GraphJoinFailureSequence.nonempty_fastExtraction`. -/
theorem exists_vanishClosePositive_failure_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P w' : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (w' t) t) →
        (∀ t, HasDerivAt w' (-(P t ^ p)) t) → 0 < P 0 → w' 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
        ∃ n w : ℕ → ℝ,
          (∀ j, 0 < w j) ∧ (∀ j, w j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
            ContDiff ℝ ∞ Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {δ h₀ c₀ c₁ a : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
              {F : ℝ → Ftest} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
              (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g),
              0 < δ → 0 ≤ c₀ → ∀ {J : ℝ}, (∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) →
              ∀ {K : Set Space}, IsCompact K → ∀ {y₀ : Space}, y₀ ∉ K →
              ∀ {B₀ κ₀ : ℝ}, 0 < B₀ → 0 < κ₀ →
              (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
                (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
                (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
                (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
                (∀ a i j y, g h s a i j y = g h s a j i y) ∧
                (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
                (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))) →
              VanishClosePositiveSlotCovariance V ho Bcomp
                (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
                (fun n ↦ carrierScale (S.k (S.σ n)) δ)
                (fun n ↦ vanishCloseGapAngle δ (S.k (S.σ n)))
                (fun n ↦ (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
                  (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1)
                (fun n ↦ (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n))
                  (S.v (S.σ n))).2)
                (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) a₀ →
              ∀ j, ∀ᵐ x ∂(S.μPlus.map (vanishCloseRescale L Bcomp) +
                  S.μMinus.map (vanishCloseRescale L Bcomp)),
                x ∈ graphJoinFiniteLogFace outer →
                  2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishClosePositive_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P w' hp hpp hP hw' hP₀ hw₀ hleast hVc V
  obtain ⟨n, w, hw, hwn, hmono, hunb, hratio, hnull⟩ :=
    hwin hp hpp hP hw' hP₀ hw₀ hleast hVc
  refine ⟨n, w, hw, hwn, hmono, hunb, hratio, ?_⟩
  intro outer ho L Bcomp κ hB hκ hell
  obtain ⟨a₀, ha₀, hslot⟩ := hnull (ho := ho) L hB.continuous hκ hell
  refine ⟨a₀, ha₀, ?_⟩
  intro δ h₀ c₀ c₁ a rate L₁ L₂ F g S hδ hc₀ J hF K hK y₀ hy₀ B₀ κ₀ hB₀ hκ₀ hmetric hcov
  obtain ⟨E⟩ := S.nonempty_fastExtraction hδ hc₀ hκ hB hell hF hK hy₀ hB₀ hκ₀ hmetric
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  exact hslot E (.inl rfl) hcov S.plus_add_minus.le

end NLW
