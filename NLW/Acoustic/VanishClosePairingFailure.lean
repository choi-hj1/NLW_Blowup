module

public import NLW.Acoustic.VanishClosePairingAverage
public import NLW.Acoustic.VanishCloseGapExtractionFailure
public import NLW.Acoustic.VanishCloseSymbolsSupport

import Mathlib.Tactic.Linarith

/-! # The finite face of the failure sequence from its finite-scale balances

Step 1 of the proof of Proposition 8.1, for the states, the phase and the scale of
`GraphJoinFailureSequence` itself.

* `exists_vanishClosePairing_failure_null`: the extraction with the fast angle and the support in
  the ball of the tests are supplied by the energy and metric bounds of the realized trial. There
  remain the finite-scale covariance on positive slots, the finite-scale balance in step 2 of the
  proof of Lemma 8.10, and class (i) of Proposition 7.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- Step 1 of the proof of Proposition 8.1 above the first instability band, for the actual states
of the failure sequence. The constants `C₀` and `M` and the lower bound for the exponent come first.
The energy and metric bounds are those of the realized trial.

Both states carry the cutoff `graphJoinSignedCutoff`, which is one for `H λ₀ ≥ 2`. The
magnitude `b`, which may depend on `L` and `Bcomp`, has to be above its transition. The
finite magnitudes below `n₁` are not treated here. -/
theorem exists_vanishClosePairing_failure_null :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p → (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1),
        ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
          {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
          ContDiff ℝ ∞ Bcomp → 0 < κ →
          (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
          ∀ {b : ℝ}, 0 < b → ∃ n₁ ∈ Icc (1 / (3 * Real.pi)) (max (1 / Real.pi) (M * b)),
          ∀ {δ h₀ c₀ c₁ a : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
            {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
            {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
            (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g),
            0 < δ → δ < 2 * c₀ →
            ∀ {J : ℝ}, (∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) →
            ∀ {K : Set Space}, IsCompact K → ∀ {y₀ : Space}, y₀ ∉ K →
            ∀ {B₀ κ₀ : ℝ}, 0 < B₀ → 0 < κ₀ →
            (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
              (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
              (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
              (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
              (∀ a i j y, g h s a i j y = g h s a j i y) ∧
              (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
              (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))) →
            let phase (n : ℕ) := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
            let H (n : ℕ) := carrierScale (S.k (S.σ n)) δ
            let θ (n : ℕ) := vanishCloseGapAngle δ (S.k (S.σ n))
            let Z (n : ℕ) := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
              (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
            let Y (n : ℕ) := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n))
              (S.v (S.σ n))).2
            (∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance
              ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp phase H θ Z Y
                (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s) →
            VanishClosePrelimitTransport ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp
              phase H θ Z Y L δ S.cStar b →
            (∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
              vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
                GraphJoinPlateauLimitSymbols outer) δ C₀ lo hi) →
            (S.μPlus + S.μMinus) {x | x ∈ graphJoinFiniteLogFace outer ∧
              n₁ ≤ vanishCloseFrozenMagnitude L Bcomp x.val} = 0 := by
  obtain ⟨C₀, hC₀, M, hM, p₀, hp₀, h⟩ := exists_vanishClosePairing_finite_face_null_of_transport
  refine ⟨C₀, hC₀, M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc outer ho L Bcomp κ hB hκ hell b hb
  obtain ⟨n₁, hn₁, h⟩ := h hp hpp hP hv hP₀ hv₀ hleast hVc (ho := ho) L hB.continuous hκ hell hb
  refine ⟨n₁, hn₁, ?_⟩
  intro δ h₀ c₀ c₁ a rate L₁ L₂ F g S hδ hc J hF K hK y₀ hy₀
    B₀ κ₀ hB₀ hκ₀ hmetric phase H θ Z Y hcov htrans hpath
  have hc₀ : 0 ≤ c₀ := by linarith only [hδ, hc]
  obtain ⟨E⟩ := S.nonempty_fastExtraction hδ hc₀ hκ hB hell hF hK hy₀ hB₀ hκ₀ hmetric
  exact h S E (by linarith only [hc, S.cStar_mem.1]) hcov htrans
    (S.ae_norm_le_of_metric_bounds hδ hc₀ hF hK hy₀ hB₀ hκ₀ hmetric) hpath

end NLW
