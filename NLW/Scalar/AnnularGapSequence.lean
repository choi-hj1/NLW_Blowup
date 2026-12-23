module

public import NLW.Oscillator.Gaps
public import NLW.Scalar.AnnularGapForm

import Mathlib.Tactic.Linarith

/-! # Oscillator gap sequences with annular forms

The normalized forms and their annular pullbacks are available on the same closed intervals. The
strip and sequence estimates remain available together with the annular lower bound used in Section
9.2.
-/

public section

open Filter Set WithLp
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The oscillator gap sequence with both normalized and annular forms.
The same strip determines the width lower bound, and the normalized form `R`
retains the uniform mixed derivative estimates. On each gap the multiplier
is positive and independent of frequency and angle. Its annular pullback `S`
has covariant derivative bounded below by twice the identity, so subtracting
the identity leaves a positive-definite matrix. -/
theorem exists_oscillator_annular_gap_forms_with_sequence :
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
          ∀ j, 0 < n j - 4 * w j ∧ 0 < M j ∧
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
              ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hgaps⟩ := exists_oscillator_gaps
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V hV η a
  obtain ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed⟩ :=
    hgaps hp hpmin hP hv hP₀ hv₀ hleast
  refine ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, ?_⟩
  intro j
  obtain ⟨hw, _, _, hsub, _, hfreq, hinside⟩ := hgap j
  have hlohi : n j - 4 * w j ≤ n j + 4 * w j := by linarith only [hw]
  have hpos : Icc (n j - 4 * w j) (n j + 4 * w j) ⊆ hillInstabilitySet hV :=
    hsub.trans (connectedComponentIn_subset _ _)
  have hlo := (hpos ⟨le_rfl, hlohi⟩).1
  have hhi := (hpos ⟨hlohi, le_rfl⟩).1
  have hangle {k : ℝ} (hk : k ∈ Icc (n j - 4 * w j) (n j + 4 * w j)) :
      ContDiff ℝ ∞ (R j k) := by
    simpa only [iteratedDeriv_zero] using (hinside k hk).2.2.1 0
  obtain ⟨hM, hcov⟩ := annular_gap_form_covariant_lower_bound (V := V) (R := R j)
    hlo hhi (mul_pos hcₚ hw) (fun _ hk => (hangle hk).differentiable (by simp))
    (fun k hk => (hinside k hk).2.2.2)
  refine ⟨hlo, hM, fun θ => ?_, fun k hk => ?_⟩
  · exact contDiffOn_annularGapForm _ contDiffOn_id (fun _ h => (mem_Ioi.mp h).ne') (hfreq θ)
  · obtain ⟨hper, hsymm, _, _⟩ := hinside k hk
    let S := fun t => annularGapForm (annularGapMultiplier (n j + 4 * w j) (cₚ * w j)) k (R j k t)
    have hSangle : ContDiff ℝ ∞ S := contDiffOn_univ.mp
      (contDiffOn_annularGapForm _ contDiffOn_const (fun _ _ => (hlo.trans_le hk.1).ne')
        (hangle hk).contDiffOn)
    have hSsymm (θ : ℝ) : (S θ).IsSymm := isSymm_annularGapForm (hsymm θ) _ _
    exact ⟨hSangle, hper.comp (annularGapForm _ k), hSsymm, hcov k hk,
      contDiff_annular_covariant_deriv_sub_one k hSangle hVs,
      fun θ => posDef_annular_covariant_deriv_sub_one
        (hSangle.differentiable (by simp) θ) hSsymm (hcov k hk θ)⟩

end NLW
