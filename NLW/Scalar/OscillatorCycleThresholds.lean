module

public import NLW.Scalar.OscillatorThresholdSchedule
public import NLW.Scalar.AnnularSeparation
public import NLW.Scalar.LevelGapSymbolCurves

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cycle-frequency thresholds for angular oscillator gaps

The oscillator forms and delay budget use angular frequency. Midpoint cutoffs,
Fourier annuli and threshold weights use the same sequence in cycles.
-/

public section

open Filter Set WithLp
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "ST" => ℝ × Space
local notation "κ" => (2 * Real.pi)

private theorem angular_factor_pos : 0 < κ := mul_pos zero_lt_two Real.pi_pos

private theorem one_le_angular_factor : 1 ≤ κ := by
  linarith only [Real.one_le_pi_div_two]

/-- A common division by the angular conversion preserves center ratios. -/
theorem cycle_center_ratio (n m : ℝ) : (n / κ) / (m / κ) = n / m :=
  div_div_div_cancel_right₀ angular_factor_pos.ne' n m

/-- Cycle centers can be passed directly to any scheduler that selects from
an unbounded sequence. -/
theorem tendsto_cycle_centers_atTop {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i ↦ n i / κ) atTop atTop := by
  rw [tendsto_atTop_atTop] at hn ⊢
  intro b
  obtain ⟨j, hj⟩ := hn (b * κ)
  exact ⟨j, fun i hi ↦ (le_div_iff₀ angular_factor_pos).mpr (hj i hi)⟩

/-- The cycle transition endpoints are the angular endpoints divided by the
same positive factor, including when the center controls the minimum. -/
theorem levelTransition_cycle_endpoints (n w : ℕ → ℝ) (i : ℕ) :
    levelTransitionLo (fun j ↦ n j / κ) (fun j ↦ w j / κ) i =
      levelTransitionLo n w i / κ ∧
    levelTransitionHi (fun j ↦ n j / κ) (fun j ↦ w j / κ) i =
      levelTransitionHi n w i / κ := by
  have hm : min (w i / κ / 2) (n i / κ / 4) = min (w i / 2) (n i / 4) / κ := by
    rw [← min_div_div_right angular_factor_pos.le]
    congr 1 <;> ring
  exact ⟨by rw [levelTransitionLo, levelTransitionLo, hm, sub_div],
    by rw [levelTransitionHi, levelTransitionHi, hm, add_div]⟩

/-- Membership of the physical transition in cycles is equivalent to membership
of its angular evaluation in the original transition. -/
theorem mem_levelTransition_cycles_iff (n w : ℕ → ℝ) (i : ℕ) (s : ℝ) :
    s ∈ Icc (levelTransitionLo (fun j ↦ n j / κ) (fun j ↦ w j / κ) i)
      (levelTransitionHi (fun j ↦ n j / κ) (fun j ↦ w j / κ) i) ↔
    κ * s ∈ Icc (levelTransitionLo n w i) (levelTransitionHi n w i) := by
  obtain ⟨hl, hu⟩ := levelTransition_cycle_endpoints n w i
  rw [hl, hu, mem_Icc, mem_Icc, div_le_iff₀ angular_factor_pos,
    le_div_iff₀ angular_factor_pos, mul_comm s κ]

/-- The cycle transition gives the closed half-width support hypothesis for
the angular radial cutoff, evaluated at the physical angular radius. -/
theorem levelTransition_cycles_mem_angular_plateau (n w : ℕ → ℝ) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (levelTransitionLo (fun j ↦ n j / κ) (fun j ↦ w j / κ) i)
      (levelTransitionHi (fun j ↦ n j / κ) (fun j ↦ w j / κ) i)) :
    κ * s ∈ Icc (n i - w i / 2) (n i + w i / 2) := by
  obtain ⟨hl, hu⟩ := (mem_levelTransition_cycles_iff n w i s).mp hs
  exact ⟨(sub_le_sub_left (min_le_left _ _) _).trans hl,
    hu.trans (add_le_add_right (min_le_left _ _) _)⟩

/-- Threshold reweighting commutes with the conversion when the frequency
magnitude is multiplied by the same factor as the centers. -/
theorem thresholdWeight_cycles_eq (levels : Finset ℕ) (n Δ : ℕ → ℝ) (F s H r : ℝ) :
    thresholdWeight levels (fun j ↦ n j / κ) Δ F s H r =
      thresholdWeight levels n Δ F s H (κ * r) := by
  have he : thresholdLevels levels (fun j ↦ n j / κ) s (H * r) =
      thresholdLevels levels n s (H * (κ * r)) := by
    ext i
    simp only [mem_thresholdLevels, ← mul_div_assoc, div_le_iff₀ angular_factor_pos]
    rw [show H * r * κ = H * (κ * r) by ring]
  rw [thresholdWeight, thresholdWeight, he]

/-- The one-increment ratio bound survives the conversion to cycle weights
with the original angular separation hypothesis. -/
theorem thresholdWeightPlus_div_minus_cycles {levels : Finset ℕ} {n Δ : ℕ → ℝ}
    {F C H r ν a : ℝ} (hC : 1 ≤ C) (hνa : 0 ≤ ν * a)
    (hn : ∀ i ∈ levels, 0 ≤ n i) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ ν * a)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j → C ^ 2 * n i ≤ n j) :
    let K := fun i ↦ n i / κ
    1 ≤ thresholdWeightPlus levels K Δ F C H r / thresholdWeightMinus levels K Δ F C H r ∧
    thresholdWeightPlus levels K Δ F C H r / thresholdWeightMinus levels K Δ F C H r ≤
      Real.exp (ν * a) := by
  simp only [thresholdWeightPlus, thresholdWeightMinus, thresholdWeight_cycles_eq]
  exact thresholdWeightPlus_div_minus (freq := κ * r) hC hνa hn hΔ hsep

/-- The angular version of the weight magnitude is the scaled cycle bracket.
Its squared constant term scales along with the squared frequency norm. -/
theorem sq_angular_scaled_japaneseBracket (H : ℝ) (ξ : Space) :
    (κ * (H * japaneseBracket ξ)) ^ 2 = (κ * H) ^ 2 + (κ * H * ‖ξ‖) ^ 2 := by
  rw [japaneseBracket, mul_pow κ, mul_pow H, Real.sq_sqrt (by positivity)]
  ring

/-- The bracket of the angular covector lies between the cycle bracket and
the scaled cycle bracket. -/
theorem japaneseBracket_angular_bounds (ξ : Space) :
    japaneseBracket ξ ≤ japaneseBracket (κ • ξ) ∧
      japaneseBracket (κ • ξ) ≤ κ * japaneseBracket ξ := by
  have hn : ‖κ • ξ‖ = κ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg angular_factor_pos.le]
  have hb : 1 ≤ κ ^ 2 := one_le_pow₀ one_le_angular_factor
  unfold japaneseBracket
  rw [hn]
  constructor
  · apply Real.sqrt_le_sqrt
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg ξ)
      (le_mul_of_one_le_left (norm_nonneg ξ) one_le_angular_factor) 2) _
  · rw [show κ * Real.sqrt (1 + ‖ξ‖ ^ 2) =
        Real.sqrt (κ ^ 2 * (1 + ‖ξ‖ ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq angular_factor_pos.le]]
    apply Real.sqrt_le_sqrt
    rw [mul_add, mul_one, mul_pow]
    exact add_le_add_left hb _

/-- If the angular bracket of a rescaled covector is used in a weight,
dividing the threshold scale by the angular conversion covers the full
comparison with the cycle weight. -/
theorem thresholdWeight_cycles_bracket_bounds (levels : Finset ℕ) (n Δ : ℕ → ℝ)
    (F s H : ℝ) (hH : 0 ≤ H) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) (ξ : Space) :
    thresholdWeight levels n Δ F s H (japaneseBracket (κ • ξ)) ≤
      thresholdWeight levels (fun j ↦ n j / κ) Δ F s H (japaneseBracket ξ) ∧
    thresholdWeight levels (fun j ↦ n j / κ) Δ F s H (japaneseBracket ξ) ≤
      thresholdWeight levels n Δ F (s / κ) H (japaneseBracket (κ • ξ)) := by
  rw [thresholdWeight_cycles_eq]
  obtain ⟨hl, hu⟩ := japaneseBracket_angular_bounds ξ
  constructor
  · apply thresholdWeight_le_of_subset hΔ
    intro i hi
    obtain ⟨hiL, hil⟩ := mem_thresholdLevels.mp hi
    exact mem_thresholdLevels.mpr ⟨hiL, hil.trans (mul_le_mul_of_nonneg_left hu hH)⟩
  · apply thresholdWeight_le_of_subset hΔ
    intro i hi
    obtain ⟨hiL, hil⟩ := mem_thresholdLevels.mp hi
    refine mem_thresholdLevels.mpr ⟨hiL, ?_⟩
    rw [show s / κ * n i = s * n i / κ by simp only [div_eq_mul_inv]; ring,
      div_le_iff₀ angular_factor_pos]
    refine hil.trans ?_
    convert mul_le_mul_of_nonneg_left hl (mul_nonneg hH angular_factor_pos.le) using 1 <;> ring

/-- The physical annular projection and all bracket powers are measured at the
cycle covector. Its two support endpoints can equivalently be compared with
the angular center using the scaled cycle bracket. -/
theorem mem_annularBand_cycle_iff (H n C : ℝ) (ξ : Space) :
    ξ ∈ annularBand H (n / κ) C ↔ n / C ≤ κ * (H * japaneseBracket ξ) ∧
      κ * (H * japaneseBracket ξ) ≤ C * n := by
  change (n / κ / C ≤ _ ∧ _ ≤ C * (n / κ)) ↔ _
  rw [show n / κ / C = n / C / κ by ring, ← mul_div_assoc,
    div_le_iff₀ angular_factor_pos, le_div_iff₀ angular_factor_pos, mul_comm _ κ]

/-- The existing angular support theorem applies directly to the selected
cycle transition of the physical metric radius. -/
theorem levelGapRadialCutoff_eq_one_on_cycleSchedule
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ) (hw : 0 < w (σ i))
    (B : LevelMetric) (H : ℝ) (ξ : Space)
    (hs : Real.sqrt (levelMetricSq B (H • ξ)) ∈ Icc
      (levelTransitionLo (fun j ↦ n (σ j) / κ) (fun j ↦ w (σ j) / κ) i)
      (levelTransitionHi (fun j ↦ n (σ j) / κ) (fun j ↦ w (σ j) / κ) i)) :
    levelGapRadialCutoff (n (σ i)) (w (σ i)) (levelGapAngularRadius B H ξ) = 1 :=
  levelGapRadialCutoff_eq_one_on_levelTransition
    (n := n ∘ σ) (w := w ∘ σ) hw hs

/-- With the same selected index, the midpoint low symbol equals the angular
transition at the physical angular covector. -/
theorem levelLowCutoffSymbol_cycleSchedule_eq
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    {B : LevelMetric} {H : ℝ} {ξ : Space} (hB : 0 ≤ levelMetricSq B (H • ξ)) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo (n ∘ σ) (w ∘ σ) i
    let hi := levelTransitionHi (n ∘ σ) (w ∘ σ) i
    levelLowCutoffSymbol (levelTransitionLo K width i ^ 2)
      (levelTransitionHi K width i ^ 2) B (H • ξ) =
      1 - Real.smoothTransition ((levelGapAngularRadius B H ξ ^ 2 - lo ^ 2) / (hi ^ 2 - lo ^ 2)) := by
  obtain ⟨hl, hu⟩ := levelTransition_cycle_endpoints (n ∘ σ) (w ∘ σ) i
  obtain ⟨hpos, hlow, hhigh, _, _⟩ := levelTransition_bounds (i := i)
    (K := n ∘ σ) (width := w ∘ σ) hn hw
  dsimp only
  rw [show (fun j ↦ n (σ j) / κ) = (fun j ↦ (n ∘ σ) j / κ) from rfl,
    show (fun j ↦ w (σ j) / κ) = (fun j ↦ (w ∘ σ) j / κ) from rfl, hl, hu]
  exact levelLowCutoffSymbol_eq_angular_transition
    ((half_pos hn).le.trans hpos.le) (hlow.trans hhigh) hB

/-- The shift budget of a schedule already selected in cycles can also pay for
the angular cap. Tightening this scalar budget keeps the selected indices. -/
theorem angular_cap_le_log_of_cycle_shift_budget {n H q : ℝ} (hH : 0 < H)
    (hshift : H ≤ min q (Real.exp (-(n ^ 16)))) :
    H ≤ q ∧ n ^ 16 ≤ Real.log H⁻¹ := by
  refine ⟨hshift.trans (min_le_left _ _), ?_⟩
  have h := Real.log_le_log hH (hshift.trans (min_le_right _ _))
  rw [Real.log_exp] at h
  rw [Real.log_inv]
  exact le_neg_of_le_neg h

/-- Select one subsequence of the actual oscillator forms for the graph. The midpoint
cutoff, Fourier annulus and weights use cycle centers, while the stage recursion
pays the angular center and reciprocal width costs on the same indices. -/
theorem exists_oscillator_graphJoin_cycle_threshold_schedule
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureTheory.MeasureSpace G] [BorelSpace G]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)] :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ θ, HasDerivAt P (v θ) θ),
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun θ => (hP θ).continuousAt).pow _)
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi ∧
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ => Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R₀ : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R₀) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R₀ ≤ a) ∧
        ∃ (n w : ℕ → ℝ) (R : ℕ → ℝ → ℝ → Mat) (cₚ Cₚ : ℝ),
          let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
          let M := fun j => annularGapMultiplier (n j + 4 * w j) (cₚ * w j)
          let S := fun j k θ => annularGapForm (M j) k (R j k θ)
          0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ n 0 ∈ Icc (2 / 3) 2 ∧
          Tendsto n atTop atTop ∧ Tendsto (fun j => n (j + 1) / n j) atTop (𝓝 1) ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          Pairwise (fun i j => Disjoint (I i) (I j)) ∧
          (∀ j,
            0 < w j ∧ cₚ * Real.exp (-2 * a * n j) ≤ w j ∧ w j ≤ Cₚ / n j ∧
            I j ⊆ connectedComponentIn (hillInstabilitySet hV) (n j) ∧
            IsGreatest {J : Set ℝ | IsOpen J ∧ OrdConnected J ∧ n j ∈ J ∧
              J ⊆ hillInstabilitySet hV} (connectedComponentIn (hillInstabilitySet hV) (n j)) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => R j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              Function.Periodic (R j k) Real.pi ∧ (∀ θ, (R j k θ).IsSymm) ∧
              (∀ r : ℕ, ContDiff ℝ ∞ (fun θ =>
                iteratedDeriv r (fun q => R j q θ) k)) ∧
              ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A := scaledHillGenerator k (V θ)
                cₚ * w j * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (R j k) θ + Aᵀ * R j k θ + R j k θ * A) *ᵥ x)) ∧
          (∀ m r : ℕ, ∃ D > (0 : ℝ), ∀ j k, k ∈ I j → ∀ θ,
            ‖iteratedDeriv m (fun t => iteratedDeriv r (fun q => R j q t) k) θ‖ ≤
              D * (1 + n j) ^ m) ∧
          (∀ j, 0 < n j - 4 * w j ∧ 0 < M j ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              ContDiff ℝ ∞ (S j k) ∧ Function.Periodic (S j k) Real.pi ∧
              (∀ θ, (S j k θ).IsSymm) ∧
              (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A₂ := annularHillGenerator k (V θ)
                2 * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂) *ᵥ x)) ∧
              let T := fun θ =>
                let A₂ := annularHillGenerator k (V θ)
                deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂ - 1
              ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
          ∀ (D : ℕ → ℝ) {δ t₀ h₀ ε bScale : ℝ}, 0 < δ → 0 < h₀ → 0 < ε → 0 < bScale →
            ∃ h, 0 < h ∧ h < h₀ ∧ h < 1 ∧
              sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
              (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
              (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧
              ∀ (graph : RegularGraphTrial h δ t₀) {ρ : ℝ}, 0 < ρ →
                ∀ (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ},
                graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
                  ((q.1 • rate, acousticScale h δ q.1), q)) →
                (∀ i ∈ insert 0 (Finset.Icc 2 199),
                  ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i)) →
                (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ B : ℝ, ∀ y,
                  ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) →
                let d := graphGlobalMatrix t₀ ρ (zero_lt_one.trans graph.one_lt_joinCoefficientRadius)
                  graph.joinCoefficientRadius_lt graph.ψ
                ∀ K₁ : ℝ, ∃ (C : ℝ) (σ : ℕ → ℕ), 10 ≤ C ∧ StrictMono σ ∧
                  let Nω := n ∘ σ
                  let wω := w ∘ σ
                  let K := fun i ↦ Nω i / κ
                  let width := fun i ↦ wω i / κ
                  let Sσ := S ∘ σ
                  StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧
                  (∀ i, 1 ≤ K i ∧ K₁ ≤ K i ∧ 2 * a * Nω i ≤ ε * Nω i ^ 16 ∧
                    0 < width i) ∧
                  (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
                  (∀ i j, i < j → C ^ 2 * K i ≤ K j ∧
                    4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) ∧
                  (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    κ * k ∈ Icc (Nω i - wω i / 2) (Nω i + wω i / 2) ∧
                    κ * k ∈ Ioo (Nω i - 4 * wω i) (Nω i + 4 * wω i) ∧
                    ContDiff ℝ ∞ (Sσ i (κ * k)) ∧ Function.Periodic (Sσ i (κ * k)) Real.pi ∧
                    (∀ θ, (Sσ i (κ * k) θ).IsSymm) ∧
                    (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                      let A₂ := annularHillGenerator (κ * k) (V θ)
                      2 * ‖toLp 2 x‖ ^ 2 ≤
                        x ⬝ᵥ ((deriv (Sσ i (κ * k)) θ + A₂ᵀ * Sσ i (κ * k) θ + Sσ i (κ * k) θ * A₂) *ᵥ x)) ∧
                    let T := fun θ =>
                      let A₂ := annularHillGenerator (κ * k) (V θ)
                      deriv (Sσ i (κ * k)) θ + A₂ᵀ * Sσ i (κ * k) θ + Sσ i (κ * k) θ * A₂ - 1
                    ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
                  (∀ i s, t₀ + 2 * ρ < s → ∀ x ξ : Space,
                    let H := sourceScheduleScale h δ s
                    let k := Real.sqrt (levelMetricSq (levelScheduleMetric d s x) (H • ξ))
                    k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10) ∧
                    ξ ∈ annularBand H (K i) C) ∧
                  ∀ (B hShift b₁ b₂ τ M ε₁ ε₂ : ℕ → ℝ) (γ c a₀ : ℝ),
                    (∀ i, 1 ≤ B i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
                    (∀ i, 0 < τ i) → (∀ i, 0 < ε₁ i) → (∀ i, 0 < ε₂ i) →
                    ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
                      (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
                      max a₀ (max 0 (t₀ + 2 * ρ)) ≤ aₛ ∧
                      (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
                      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
                      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
                      (∀ i, b₁ i < A i / 2 ∧ b₂ i < A i / 2) ∧
                      (∀ i, max (max (Nω i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
                        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * B i))) <
                          levelDelayLog h δ (A i / 2)) ∧
                      (∀ i, B i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
                      (∀ i, (Nω i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
                      (∀ i s, A i - Real.sqrt (A i) ≤ s →
                        K i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                        Nω i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                        (wω i)⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
                        (width i)⁻¹ ≤ (κ * cₚ⁻¹) * sourceScheduleScale h δ s ^ (-ε) ∧
                        sourceScheduleScale h δ s < hShift i ∧
                        sourceScheduleScale h δ s < ε₁ (i + 1) ∧
                        sourceScheduleScale h δ s < ε₂ (i + 1) ∧
                        B i * sourceScheduleScale h δ s ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
                        B i * sourceScheduleScale h δ s ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
                        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) s| < τ i ∧
                        (s ≤ A i → B i * Real.sqrt (levelDelayLog h δ s) / (Real.sqrt (A i)) ^ 2 <
                          (10 ^ 6 : ℝ)⁻¹)) ∧
                      let N := delayedLevelCount A hB
                      (∀ s, 0 ≤ s → levelDelayLog h δ s ^ (-(1 / 2) : ℝ) *
                        levelReconstructionSum D (N s) ≤ 1) ∧
                      (∀ s, aₛ ≤ s →
                        let j := N s
                        let m := 365 + j
                        let H := sourceScheduleScale h δ s
                        (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * M j *
                          H ^ ((m : ℝ) / 2 - 2 - (j : ℝ) / 32 - 180) ≤ 1) ∧
                      (∀ s, aₛ ≤ s → sourceScheduleScale h δ s < ε₁ (N s) ∧
                        sourceScheduleScale h δ s < ε₂ (N s)) ∧
                      ∀ s, 0 < N s →
                        K (N s - 1) ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                        Nω (N s - 1) ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                        (wω (N s - 1))⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
                        (width (N s - 1))⁻¹ ≤ (κ * cₚ⁻¹) * sourceScheduleScale h δ s ^ (-ε) ∧
                        sourceScheduleScale h δ s < ε₁ (N s) ∧ sourceScheduleScale h δ s < ε₂ (N s) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hexists⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V hV η a
  obtain ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, hannular⟩ :=
    hexists hp hpmin hP hv hP₀ hv₀ hleast
  refine ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, hannular, ?_⟩
  intro D δ t₀ h₀ ε bScale hδ hh₀ hε hbScale
  obtain ⟨h, hh, hhmin, hh₁, hzero⟩ :=
    exists_level_delay_initial_scale D δ
      (lt_min hh₀ (mul_pos (lt_min zero_lt_one hbScale) (Real.exp_pos (δ * t₀))))
  have hscale₀ : sourceScheduleScale h δ t₀ ≤ min 1 bScale := by
    rw [sourceScheduleScale, show -δ * t₀ = -(δ * t₀) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (hhmin.le.trans (min_le_right _ _))
  have hscale (s : ℝ) (hs : t₀ < s) : sourceScheduleScale h δ s ≤ 1 := by
    refine le_trans ?_ (hscale₀.trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr hδ.le))) hh.le
  refine ⟨h, hh, hhmin.trans_le (min_le_left _ _), hh₁, hscale₀, hzero, hscale, ?_⟩
  intro graph ρ hρ rate L base corr hphase hf hbd d K₁
  obtain ⟨C, hC, hgeometry⟩ :=
    graph.exists_joinGeometry_threshold_factor hρ hh hscale rate L hphase hf hbd
  have hp₁ : 1 ≤ p := (by decide : 1 ≤ 3).trans (hp₀.trans hpmin)
  let lower := max (κ * (100 * C + 1)) (max (κ * K₁) (2 * a / ε))
  obtain ⟨σ, hσ, hNω, hNωtop, _, hmin, hsucc, hsep, hschedule⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := lower) htop hp₁
      ((by norm_num : (1 : ℝ) ≤ 10).trans hC)
  let Nω := n ∘ σ
  let wω := w ∘ σ
  let K (i : ℕ) := Nω i / κ
  let width (i : ℕ) := wω i / κ
  have hK : StrictMono K := fun i j hij ↦
    (div_lt_div_iff_of_pos_right angular_factor_pos).mpr (hNω hij)
  have hKtop : Tendsto K atTop atTop := tendsto_cycle_centers_atTop hNωtop
  have hmargin (i : ℕ) : 100 * C + 1 ≤ K i := by
    apply (le_div_iff₀ angular_factor_pos).mpr
    exact (mul_comm _ κ).le.trans ((le_max_left _ _).trans (hmin i).2)
  have hK₁ (i : ℕ) : 1 ≤ K i := by linarith only [hC, hmargin i]
  have hlower (i : ℕ) : K₁ ≤ K i := by
    apply (le_div_iff₀ angular_factor_pos).mpr
    exact (mul_comm _ κ).le.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hmin i).2))
  have hle (i : ℕ) : K i ≤ Nω i :=
    div_le_self (zero_le_one.trans (hmin i).1) one_le_angular_factor
  have hwω (i : ℕ) : 0 < wω i := (hgap (σ i)).1
  have hw (i : ℕ) : 0 < width i := div_pos (hwω i) angular_factor_pos
  have hcenter (i : ℕ) : 2 * a * Nω i ≤ ε * Nω i ^ 16 := by
    have hb : 2 * a ≤ ε * Nω i :=
      ((div_le_iff₀ hε).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans (hmin i).2))).trans_eq
        (mul_comm (Nω i) ε)
    calc
      _ ≤ (ε * Nω i) * Nω i := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hmin i).1)
      _ = ε * Nω i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hmin i).1 (by decide)) hε.le
  have hsuccCycles (i : ℕ) : 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1) := by
    dsimp only [K]
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right angular_factor_pos).mpr (hsucc i)
  have hsepCycles (i j : ℕ) (hij : i < j) :
      C ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j := by
    dsimp only [K]
    rw [← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right angular_factor_pos, div_le_div_iff_of_pos_right angular_factor_pos]
    exact hsep i j hij
  refine ⟨C, σ, hC, hσ, hK, hKtop, by linarith only [hmargin 0],
    fun i ↦ ⟨hK₁ i, hlower i, hcenter i, hw i⟩, hsuccCycles, hsepCycles, ?_, ?_, ?_⟩
  · intro i k hk
    have hkω := (mem_levelTransition_cycles_iff Nω wω i k).mp hk
    have hi := (levelTransition_bounds (zero_lt_one.trans_le (hmin i).1) (hwω i)).2.2.2.2 hkω
    exact ⟨levelTransition_cycles_mem_angular_plateau Nω wω i hk, hi,
      (hannular (σ i)).2.2.2 (κ * k) (Ioo_subset_Icc_self hi)⟩
  · intro i s hs x ξ H k hk
    have hbr := (hgeometry K width i (hK₁ i) (hw i) s hs x ξ hk).2
    have hCpos : 0 < C := by linarith only [hC]
    have hKpos : 0 < K i := zero_lt_one.trans_le (hK₁ i)
    have hKC := div_nonneg hKpos.le hCpos.le
    have hCK := mul_nonneg hCpos.le hKpos.le
    refine ⟨hbr, ?_⟩
    change K i / C ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ C * K i
    have hlo : 10 * (K i / C) < H * japaneseBracket ξ := by
      rw [← mul_div_assoc]
      exact hbr.1
    have hhi : H * japaneseBracket ξ < C * K i / 10 := hbr.2
    exact ⟨by linarith only [hKC, hlo], by linarith only [hCK, hhi]⟩
  · intro B hShift b₁ b₂ τ M ε₁ ε₂ γ c a₀ hB₁ hD hShift_pos hτ hε₁ hε₂
    obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hAmono, hAtop, hspace, hhalf, hb, hlog, hcost,
      hdelay, hstage, hrecon, hcoeff, hsmall, hlast⟩ :=
      hschedule D B hShift b₁ b₂ τ M ε₁ ε₂ γ c (max a₀ (max 0 (t₀ + 2 * ρ)))
        hh hδ hB₁ hD hShift_pos hτ hε₁ hε₂ hzero
    have hwidth (i : ℕ) (s : ℝ) (hs : A i - Real.sqrt (A i) ≤ s) :
        (wω i)⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) := by
      apply inv_width_le_rpow_of_threshold_log (mul_pos hh (Real.exp_pos _))
        hcₚ hε.le (hgap (σ i)).2.1 (hcenter i)
      change Nω i ^ 16 ≤ levelDelayLog h δ s
      rw [levelDelayLog_eq hh]
      have hb := (div_le_iff₀ hδ).mp ((hdelay i).trans hs)
      linarith only [hb]
    have hcycleWidth (i : ℕ) (s : ℝ) (hs : A i - Real.sqrt (A i) ≤ s) :
        (width i)⁻¹ ≤ (κ * cₚ⁻¹) * sourceScheduleScale h δ s ^ (-ε) := by
      calc
        (width i)⁻¹ = κ * (wω i)⁻¹ := by rw [show width i = wω i / κ from rfl, inv_div, div_eq_mul_inv]
        _ ≤ κ * (cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (hwidth i s hs) angular_factor_pos.le
        _ = _ := by ring
    refine ⟨aₛ, t, A, hB, (le_max_left _ _).trans haₛ, ht, hA, hAmono, hAtop,
      hspace, hhalf, hb, hlog, hcost, hdelay, ?_, hrecon, hcoeff, hsmall, ?_⟩
    · intro i s hs
      exact ⟨(hle i).trans (hstage i s hs).1, (hstage i s hs).1,
        hwidth i s hs, hcycleWidth i s hs, (hstage i s hs).2⟩
    · intro s hs
      have hi : delayedLevelCount A hB s - 1 ∈
          sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB s := by
        rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hspace), Finset.mem_range]
        exact Nat.sub_lt hs Nat.one_pos
      exact ⟨(hle _).trans (hlast s hs).1, (hlast s hs).1,
        hwidth _ s (mem_sourceActiveLevels.mp hi),
        hcycleWidth _ s (mem_sourceActiveLevels.mp hi), (hlast s hs).2⟩

end NLW
