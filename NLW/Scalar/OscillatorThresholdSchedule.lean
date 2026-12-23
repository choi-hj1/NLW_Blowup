module

public import NLW.Scalar.AnnularGapSequence
public import NLW.Scalar.GraphJoinThresholdSchedule

import NLW.Scalar.NarrowWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Oscillator gaps on the physical graph schedule

The full oscillator sequence remains available for the finite-band and logarithmic
arguments. The graph thresholds use a sparse subsequence of those same gaps.
-/

public section

open Filter Set WithLp
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "ST" => ℝ × Space

/-- The activation bound controls the reciprocal width by a power of the scale
when the selected center's exponential width exponent is bounded by `ε * K ^ 16`. -/
theorem inv_width_le_rpow_of_threshold_log {w c a K ε H : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hε : 0 ≤ ε)
    (hw : c * Real.exp (-2 * a * K) ≤ w)
    (hcenter : 2 * a * K ≤ ε * K ^ 16)
    (hlog : K ^ 16 ≤ Real.log H⁻¹) :
    w⁻¹ ≤ c⁻¹ * H ^ (-ε) := by
  have hexp : 2 * a * K ≤ ε * Real.log H⁻¹ :=
    hcenter.trans (mul_le_mul_of_nonneg_left hlog hε)
  have hcut : a * K ≤ (ε / 2) * Real.log (1 / H) := by
    rw [one_div]
    linarith only [hexp]
  rw [show -2 * a * K = -(2 * a * K) by ring] at hw
  simpa only [show 2 * (ε / 2) = ε by ring] using
    inv_width_le_rpow_of_mul_le_log_cutoff hH hc hw hcut

/-- Choose the full normalized oscillator sequence, then use the extended graph's
metric factor to select its thresholds. The embedding selects the widths and
annular forms along with the centers. The initial scale pays for reconstruction
at level zero, and each delayed stage pays for its reciprocal width. -/
theorem exists_oscillator_graphJoin_threshold_schedule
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
          ∀ (D : ℕ → ℝ) {δ t₀ h₀ ε : ℝ}, 0 < δ → 0 < h₀ → 0 < ε →
            ∃ h, 0 < h ∧ h < h₀ ∧ h < 1 ∧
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
                ∃ (C : ℝ) (σ : ℕ → ℕ), 10 ≤ C ∧ StrictMono σ ∧
                  let K := n ∘ σ
                  let width := w ∘ σ
                  let Sσ := S ∘ σ
                  StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧
                  (∀ i, 1 ≤ K i ∧ 2 * a * K i ≤ ε * K i ^ 16 ∧ 0 < width i) ∧
                  (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
                  (∀ i j, i < j → C ^ 2 * K i ≤ K j ∧
                    4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) ∧
                  (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
                    ContDiff ℝ ∞ (Sσ i k) ∧ Function.Periodic (Sσ i k) Real.pi ∧
                    (∀ θ, (Sσ i k θ).IsSymm) ∧
                    (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                      let A₂ := annularHillGenerator k (V θ)
                      2 * ‖toLp 2 x‖ ^ 2 ≤
                        x ⬝ᵥ ((deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂) *ᵥ x)) ∧
                    let T := fun θ =>
                      let A₂ := annularHillGenerator k (V θ)
                      deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂ - 1
                    ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
                  (∀ i s, t₀ + 2 * ρ < s → ∀ x ξ : Space,
                    let H := sourceScheduleScale h δ s
                    let k := Real.sqrt (levelMetricSq (levelScheduleMetric d s x) (H • ξ))
                    k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10)) ∧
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
                      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
                        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * B i))) <
                          levelDelayLog h δ (A i / 2)) ∧
                      (∀ i, B i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
                      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
                      (∀ i s, A i - Real.sqrt (A i) ≤ s →
                        K i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                        (width i)⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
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
                        (width (N s - 1))⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
                        sourceScheduleScale h δ s < ε₁ (N s) ∧ sourceScheduleScale h δ s < ε₂ (N s) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hexists⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V hV η a
  obtain ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, hannular⟩ :=
    hexists hp hpmin hP hv hP₀ hv₀ hleast
  refine ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, hannular, ?_⟩
  intro D δ t₀ h₀ ε hδ hh₀ hε
  obtain ⟨h, hh, hhmin, hh₁, hzero⟩ :=
    exists_level_delay_initial_scale D δ (lt_min hh₀ (Real.exp_pos (δ * t₀)))
  have hscale (s : ℝ) (hs : t₀ < s) : sourceScheduleScale h δ s ≤ 1 := by
    have hb : h ≤ Real.exp (δ * s) :=
      (hhmin.trans_le (min_le_right _ _)).le.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le hδ.le))
    rw [sourceScheduleScale, show -δ * s = -(δ * s) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul] using hb)
  refine ⟨h, hh, hhmin.trans_le (min_le_left _ _), hh₁, hzero, hscale, ?_⟩
  intro graph ρ hρ rate L base corr hphase hf hbd d
  obtain ⟨C, hC, hgeometry⟩ :=
    graph.exists_joinGeometry_threshold_factor hρ hh hscale rate L hphase hf hbd
  have hp₁ : 1 ≤ p := (by decide : 1 ≤ 3).trans (hp₀.trans hpmin)
  obtain ⟨σ, hσ, hK, hKtop, hfirst, hmin, hsucc, hsep, hschedule⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := 2 * a / ε) htop hp₁
      ((by norm_num : (1 : ℝ) ≤ 10).trans hC)
  let K := n ∘ σ
  let width := w ∘ σ
  have hw (i : ℕ) : 0 < width i := (hgap (σ i)).1
  have hcenter (i : ℕ) : 2 * a * K i ≤ ε * K i ^ 16 := by
    have hb : 2 * a ≤ ε * K i :=
      ((div_le_iff₀ hε).mp (hmin i).2).trans_eq (mul_comm (K i) ε)
    calc
      _ ≤ (ε * K i) * K i := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hmin i).1)
      _ = ε * K i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hmin i).1 (by decide)) hε.le
  refine ⟨C, σ, hC, hσ, hK, hKtop, hfirst, fun i ↦ ⟨(hmin i).1, hcenter i, hw i⟩,
    hsucc, hsep, ?_, ?_, ?_⟩
  · intro i k hk
    have hi := (levelTransition_bounds (zero_lt_one.trans_le (hmin i).1) (hw i)).2.2.2.2 hk
    exact ⟨hi, (hannular (σ i)).2.2.2 k (Ioo_subset_Icc_self hi)⟩
  · intro i s hs x ξ H k hk
    exact (hgeometry K width i (hmin i).1 (hw i) s hs x ξ hk).2
  · intro B hShift b₁ b₂ τ M ε₁ ε₂ γ c a₀ hB₁ hD hShift_pos hτ hε₁ hε₂
    obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hAmono, hAtop, hspace, hhalf, hb, hlog, hcost,
      hdelay, hstage, hrecon, hcoeff, hsmall, hlast⟩ :=
      hschedule D B hShift b₁ b₂ τ M ε₁ ε₂ γ c (max a₀ (max 0 (t₀ + 2 * ρ)))
        hh hδ hB₁ hD hShift_pos hτ hε₁ hε₂ hzero
    have hwidth (i : ℕ) (s : ℝ) (hs : A i - Real.sqrt (A i) ≤ s) :
        (width i)⁻¹ ≤ cₚ⁻¹ * sourceScheduleScale h δ s ^ (-ε) := by
      apply inv_width_le_rpow_of_threshold_log (mul_pos hh (Real.exp_pos _))
        hcₚ hε.le (hgap (σ i)).2.1 (hcenter i)
      change K i ^ 16 ≤ levelDelayLog h δ s
      rw [levelDelayLog_eq hh]
      have hb := (div_le_iff₀ hδ).mp ((hdelay i).trans hs)
      linarith only [hb]
    refine ⟨aₛ, t, A, hB, (le_max_left _ _).trans haₛ, ht, hA, hAmono, hAtop,
      hspace, hhalf, hb, hlog, hcost, hdelay, ?_, hrecon, hcoeff, hsmall, ?_⟩
    · intro i s hs
      exact ⟨(hstage i s hs).1, hwidth i s hs, (hstage i s hs).2⟩
    · intro s hs
      have hi : delayedLevelCount A hB s - 1 ∈
          sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB s := by
        rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hspace), Finset.mem_range]
        exact Nat.sub_lt hs Nat.one_pos
      exact ⟨(hlast s hs).1, hwidth _ s (mem_sourceActiveLevels.mp hi), (hlast s hs).2⟩

end NLW
