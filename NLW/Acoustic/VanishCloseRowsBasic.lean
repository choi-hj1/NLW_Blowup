module

public import NLW.Acoustic.VanishCloseRowsEvolution
public import NLW.Acoustic.VanishCloseRowsPhase

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Gap nullity for the basic sequence from the adjoint equation

(8.1) and Lemma 8.2; Lemma 8.8, Lemma 8.9 and (2.20). The tests of the basic sequence satisfy
`|𝓛_c^* w| → 0` with `𝓛_c^* = (D + c)² + M + H⁻² V(θ) + W₀`, where `θ = 1 / (δ H)` and `δ > 0`. The
evolution of the pair `(Op(λ_b) w, Π₁ D w)` and its uniform bounds are derived from this equation.
Of the inputs of the covariance only the rows at fixed times remain.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Restriction to a set decreases the `L²` norm of a square integrable curve. -/
private theorem lpNorm_restrict_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 volume) (s : Set ℝ) :
    lpNorm f 2 (volume.restrict s) ≤ lpNorm f 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Lemmas 8.8 and 8.9, for the basic sequence. The adjoint equation of (8.1) gives the evolution of
the pair `(Op(λ_b) w, Π₁ D w)`. Its uniform bounds follow from the normalization, the residual and
the saturated carrier bound of Lemma 8.2. The covariance above the slot `a₀` then follows from the
rows at fixed times. The phase may vary with the sequence. -/
theorem vanishClosePositiveSlotCovariance_basic_of_adjoint {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
    (hB : ContDiff ℝ ∞ B) (hEll : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, B (q, y) x⟫_ℝ)
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (s : ℕ → ℝ)
    {δ η c Wb : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hWb : 0 ≤ Wb)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (hg : ∀ n i j, ContDiff ℝ ∞ (g n i j))
    {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n)) (hW : ∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb)
    (hres : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x)
      c (v n))) atTop (𝓝 0))
    (hsat : ∃ K, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ K)
    {f r : (Carrier outer) → ℝ} {a₀ : ℝ}
    (hrow : ∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) →
      VanishCloseFixedTimeRows V ho B (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) δ h
        (fun n ↦ rowsPair (rowsBracketField (v n))
          (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)))
        (fun n ↦ rowsPair (rowsFirstRate δ (h n) (v n)) (rowsSecondRate η δ (h n) (D n) (g n)
          (fun t ↦ V (1 / (δ * carrierScale (h n) δ t))) (v n))) τ f r a₀) :
    VanishClosePositiveSlotCovariance V ho B
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (h n) δ)
      (fun n ↦ vanishCloseGapAngle δ (h n)) (fun n ↦ rowsBracketField (v n))
      (fun n ↦ vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) f r a₀ := by
  let H (n : ℕ) := carrierScale (h n) δ
  let V₀ (n : ℕ) (t : ℝ) : ℝ := V (1 / (δ * H n t))
  have hHp (n : ℕ) (t : ℝ) : 0 < H n t := scale_pos (hh n) δ t
  have hVc (n : ℕ) : Continuous (V₀ n) := V.continuous.comp
    (continuous_const.div (continuous_const.mul (scale_continuous (h n) δ))
      fun t ↦ (mul_pos hδ (hHp n t)).ne')
  obtain ⟨X, hX, hXd⟩ := exists_hasDerivAt_graphJoinLargeRebasedPhase rate L₁ L₂
  obtain ⟨C, hC, hbd⟩ := exists_rowsPair_basic_bounds hη hη₁ δ c hWb
  obtain ⟨K₁, hK₁⟩ := hres.bddAbove_range
  obtain ⟨K₂, hK₂⟩ := hsat
  have hsys (n : ℕ) := hbd (hh n) (hD n) (hg n) (hVc n) (hWc n) (hW n) (hv n).1 (hv n).2.1
  choose τ hτ hτ₀ using fun n ↦ exists_rowsPair_basic_eq_zero (η := η) (δ := δ) (h := h n) (D := D n)
    (hv n).2.1 fun x hx ↦ ((hv n).2.2 x hx).1
  have hS {n : ℕ} {x : ℝ} (hx : x ≤ C * (adjointBracketNorm (v n) + scalarL2Norm
      (scalarShiftedOperator (D n) (g n) (fun x ↦ (H n x.1)⁻¹ ^ 2 * V₀ n x.1 + W₀ n x) c (v n)) +
      lpNorm (fun z : ST ↦ carrierR (H n z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST)) : x ≤ C * (1 + K₁ + K₂) :=
    hx.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hb n).le
      (hK₁ (mem_range_self n))) (hK₂ n)) hC)
  have hZm (n : ℕ) : Measurable (rowsBracketField (v n)) ∧ MemLp (rowsBracketField (v n)) 2 MST :=
    ⟨rowsMultiplier_bracket.measurable.smul
      (memLp_scalarSpatialFourier_of_continuous (hv n).1.continuous (hv n).2.1).1,
      (scalarBracketFrequency_plancherel (hv n).1 (hv n).2.1).1⟩
  have hYm (n : ℕ) : Measurable (vanishClosePositiveTransport η (H n) (D n) (v n)) ∧
      MemLp (vanishClosePositiveTransport η (H n) (D n) (v n)) 2 MST := by
    obtain ⟨_, _, hcut⟩ := exists_rowsCutoff_bounds hη hη₁ δ
    obtain ⟨hcb, hcm⟩ := hcut (hh n)
    have hT : IsTest (scalarTransport (D n) (v n)) :=
      isTest_transport (hD n) ⟨(hv n).1, (hv n).2.1⟩
    have := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 (k := fun _ ↦ 1) continuous_const
      (m := fun z : ST ↦ rowsCutoff η δ (h n) z.1 z.2) hcm.measurable fun z ↦ (hcb z.1 z.2).1
    simp only [one_mul] at this
    exact ⟨this.1, this.2.2⟩
  exact vanishClosePositiveSlotCovariance_of_rows_varying_phase hV ho hκ hB hEll hX
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t) (fun n t ↦ hXd (s n) t) hδ hh hh₀
    (fun n ↦ (hZm n).1) (fun n ↦ (hYm n).1) (fun n ↦ (hZm n).2) (fun n ↦ (hYm n).2) hτ
    (F := fun n ↦ rowsPair (fun _ ↦ 0) (rowsSecondForcing η δ (h n) (D n) (g n) (V₀ n) (W₀ n) c (v n)))
    (fun n ↦ (hsys n).1) hτ₀
    (fun n t _ ↦ hasDerivAt_rowsPair_basic hη hη₁ (hh n) (hD n) (hg n) (hVc n) (hv n).1 (hv n).2.1 t)
    (fun n ↦ (hsys n).2.2.1.restrict _) (fun n ↦ (hsys n).2.2.2.1.restrict _)
    (fun n ↦ ⟨(lpNorm_restrict_le (hsys n).2.1 _).trans (hS (hsys n).2.2.2.2.1),
      (lpNorm_restrict_le (hsys n).2.2.2.1 _).trans (hS (hsys n).2.2.2.2.2)⟩) (hrow τ hτ)

/-- Step 3 of the proof of Lemma 8.10, with the windows of (2.20), for the basic sequence, for tests
which satisfy the adjoint equation of (8.1) and for `δ > 0`. The finite-scale covariance of
`exists_vanishClosePositive_basic_windows` is replaced by the rows at fixed times for the pair
`(Op(λ_b) w, Π₁ D w)`, compared with the metric ratio of the limiting symbols. The rows
`VanishCloseFixedTimeRows` are assumed here. Agreement of the cutoff `Π₁` with one on the relevant
slots is a sufficient localization condition for them; its verification is separate.
-/
theorem exists_vanishCloseRows_basic_windows :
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
          ∀ {outer : ℝ} (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
            ContDiff ℝ ∞ Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {δ η c Wb : ℝ}, 0 < δ → 0 < η → η ≤ 1 / 2 → 0 ≤ Wb →
              ∀ {h : ℕ → ℝ}, (∀ n, h n ∈ Ioc (0 : ℝ) 1) → Tendsto h atTop (𝓝 0) →
              ∀ {v : ℕ → CT → ℂ}, (∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) →
              (∀ n, adjointBracketNorm (v n) = 1) →
              Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) →
              ∀ {D : ℕ → Fin 3 → CT → ℝ}, (∀ n i, ContDiff ℝ ∞ (D n i)) →
              ∀ {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}, (∀ n i j, ContDiff ℝ ∞ (g n i j)) →
              ∀ {W₀ : ℕ → CT → ℝ}, (∀ n, Continuous (W₀ n)) →
              (∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb) →
              Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n) (g n)
                (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 *
                  V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x) c (v n))) atTop (𝓝 0) →
              ∀ (rate : ℝ × ℝ) (L₁ L₂ : ℝ),
              (∃ K, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
                (adjointAngularFrequency z.2) •
                  scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ K) →
              ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)},
              (∀ j, IsFiniteMeasure (μ j)) →
              let H n := carrierScale (h n) δ
              let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
              let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
              let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
              let Y n (z : ST) :=
                carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
              (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
                Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
                  (graphSourceCutoff ho (lt_add_one outer))
                  (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
                  (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
                  (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
                  (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
              ∀ {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM],
                (∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) →
                  VanishCloseFixedTimeRows V ho Bcomp (fun _ ↦ phase) δ h
                    (fun n ↦ rowsPair (rowsBracketField (v n))
                      (vanishClosePositiveTransport η (H n) (D n) (v n)))
                    (fun n ↦ rowsPair (rowsFirstRate δ (h n) (v n))
                      (rowsSecondRate η δ (h n) (D n) (g n) (fun t ↦ V (1 / (δ * H n t))) (v n)))
                    τ (vanishCloseGapFrequencyRatio L Bcomp) (vanishCloseGapMetricRatio L) a₀) →
                μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
                ∀ j, ∀ᵐ x ∂(μP.map (vanishCloseRescale L Bcomp) +
                    μM.map (vanishCloseRescale L Bcomp)),
                  x ∈ graphJoinFiniteLogFace outer →
                    2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishClosePositive_basic_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P w' hp hpp hP hw' hP₀ hw₀ hleast hVc V
  obtain ⟨n, w, hw, hwn, hmono, hunb, hratio, hnull⟩ :=
    hwin hp hpp hP hw' hP₀ hw₀ hleast hVc
  refine ⟨n, w, hw, hwn, hmono, hunb, hratio, ?_⟩
  intro outer ho L Bcomp κ hB hκ hell
  obtain ⟨a₀, ha₀, hslot⟩ := hnull ho L hB hκ hell
  refine ⟨a₀, ha₀, ?_⟩
  intro δ η c Wb hδ hη hη₁ hWb h hh hh₀ v hv hb hz D hD g hg W₀ hWc hW hres rate L₁ L₂ hsat σ hσ μ hμ
    H phase Z T Y hpair μP μM _ _ hrow hsplit
  have hper : Periodic V (2 * Real.pi) := fun t ↦ by
    change (p : ℝ) * P (t + 2 * Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
    rw [hleast.1.2 t]
  have hcov := vanishClosePositiveSlotCovariance_basic_of_adjoint hper ho hκ hB hell rate L₁ L₂
    (fun _ ↦ 0) hδ hη hη₁ hWb (fun n ↦ (hh n).1) hh₀ hv hb hD hg hWc hW hres hsat hrow
  exact hslot hδ.le hη hη₁ hh hh₀ hv hb hz hD rate L₁ L₂ hsat hσ hμ hpair (.inr rfl)
    (hcov.comp_strictMono hσ) hsplit

end NLW
