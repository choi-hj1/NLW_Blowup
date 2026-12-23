module

public import NLW.Oscillator.SmallOscillatorPhase
public import NLW.Oscillator.SmallTraveling

import NLW.Oscillator.Normalized
import NLW.Oscillator.SmallExtension
import NLW.Oscillator.SmallInitial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The traveling Hill basis at small frequencies

The divided-entry phase of the regular transfer gives a traveling frame for the
actual Hill equation of the power oscillator. The Hermitian current fixes the
normalization of both columns and the mean squared position equals the phase slope.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise MeasureTheory

namespace NLW

private def travelingMatrix (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i => ![u i, v i]

private theorem travelingMatrix_current_entry (u v : Fin 2 → ℂ) (i j : Fin 2) :
    ((travelingMatrix u v)ᴴ * hillCurrentMatrix * travelingMatrix u v) i j =
      hillCurrentPairing (travelingMatrix u v 0 i) (travelingMatrix u v 1 i)
        (travelingMatrix u v 0 j) (travelingMatrix u v 1 j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Fin.sum_univ_two,
    hillCurrentMatrix, hillCurrentPairing, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_add, add_zero]
  ring

private theorem det_ne_zero_of_traveling_current {R : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Rᴴ * hillCurrentMatrix * R = Matrix.diagonal ![1, -1]) : R.det ≠ 0 := by
  intro hdet
  have hd := congrArg Matrix.det h
  simp [Matrix.det_mul, hdet, Matrix.det_diagonal, Fin.prod_univ_two] at hd

private theorem oscillator_phase_neighborhood {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hP₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    (hsmall : smallHillTransferComparisonConstant * oscillatorAlpha p ≤ 1 / 10) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
    ∃ a b : ℝ, a < 0 ∧ 1 / 8 < b ∧
      ContDiffOn ℝ ∞ (smallBlochPhase (smallHillPeriodMatrix p hPc hgc)) (Ioo a b) := by
  intro hPc hgc
  let M := smallHillPeriodMatrix p hPc hgc
  have hM : ContDiff ℝ ∞ M :=
    contDiff_smallHillTransfer hPc hgc (oscillatorAlpha p) (smallHillEnergy p P g) Real.pi
  have hM₀ : M 0 = 1 := smallHillTransfer_period_zero hPc hgc _ _
  have hcompare (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) (i j : Fin 2) :
      |deriv M k i j -
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
          Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ smallHillTransferComparisonConstant * oscillatorAlpha p := by
    have hentry : deriv (fun u => M u i j) k = deriv M k i j :=
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp ((hM.differentiable (by simp) k).hasDerivAt) i) j).deriv
    rw [← hentry]
    have hrotation : deriv (fun u => rotationTransfer (u * Real.pi) i j) k =
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
          Matrix (Fin 2) (Fin 2) ℝ) i j := by
      have h := (hasDerivAt_id k).const_mul Real.pi
      have hc := h.cos.deriv
      have hs := h.sin.deriv
      have hn := h.sin.neg.deriv
      fin_cases i <;> fin_cases j <;> simp [rotationTransfer, rotationGenerator, mul_comm]
    rw [← hrotation]
    exact (abs_smallHillPeriodMatrix_entry_sub_rotation_le hp hodd hP hg hP₀ heven hanti hk i j).2
  obtain ⟨δ, b, hδ, hb, _, _, hβ, _, _, _⟩ :=
    small_bloch_extension hM hM₀ (smallHillEnergy_pos hp hodd hP hg hP₀)
      (fun k _ => det_smallHillTransfer hPc hgc _ _ k Real.pi)
      (small_bloch_pos_of_deriv_compare hM hM₀ hsmall hcompare)
  exact ⟨-δ, b, neg_lt_zero.mpr hδ, hb, hβ⟩

/-- The small-frequency Hill lemma for an even, nonzero power oscillator with
antiperiod `π`. The phase is smooth on an open interval containing the closed band.
The frame has conjugate columns, antiperiod `π`, period `2π`, and unit
positive and negative current. Both mean squared positions equal the phase slope. -/
theorem exists_small_hill_frame :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (∀ t, HasDerivAt P (g t) t) → (∀ t, HasDerivAt g (-(P t ^ p)) t) →
      P 0 ≠ 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      ∃ (β : ℝ → ℝ) (R : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
        β 0 = 0 ∧ HasDerivAt β (1 / Real.sqrt (1 + 2 * oscillatorAlpha p)) 0 ∧
        (∃ a b : ℝ, a < 0 ∧ 1 / 8 < b ∧ ContDiffOn ℝ ∞ β (Ioo a b)) ∧
        (∀ k ∈ Icc (0 : ℝ) (1 / 8), |deriv β k - 1| ≤ C * oscillatorAlpha p) ∧
        ∀ k ∈ Ioo (0 : ℝ) (1 / 8),
          Function.Antiperiodic (R k) Real.pi ∧ Function.Periodic (R k) (2 * Real.pi) ∧
          (∀ t, ContDiffAt ℝ ∞ (Function.uncurry R) (k, t) ∧
            (∀ i, R k t i 1 = conj (R k t i 0)) ∧
            (R k t)ᴴ * hillCurrentMatrix * R k t = Matrix.diagonal ![1, -1] ∧
            (R k t).det ≠ 0 ∧
            HasDerivAt (R k)
              (Complex.ofRealHom.mapMatrix (scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1))) *
                R k t - R k t * Matrix.diagonal
                  ![(β k : ℂ) * Complex.I, -((β k : ℂ) * Complex.I)]) t) ∧
          ∀ j : Fin 2, (∫ t in 0..(2 * Real.pi), ‖R k t 0 j‖ ^ 2) / (2 * Real.pi) = deriv β k := by
  obtain ⟨p₀, C, hC, hphase⟩ := exists_small_oscillator_phase_vector
  let A := smallHillTransferComparisonConstant
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) (20 * A + 1))
  refine ⟨max n p₀, C, hC, ?_⟩
  intro p P g hp₀ hodd hP hg hP₀ heven hanti
  have hnp : (n : ℝ) ≤ p := by exact_mod_cast (le_max_left n p₀).trans hp₀
  have hp₂ : (2 : ℝ) < p := ((le_max_left _ _).trans_lt hn).trans_le hnp
  have hp : 1 < p := by exact_mod_cast ((by norm_num : (1 : ℝ) < 2).trans hp₂)
  have hlarge : 20 * A + 1 < (p : ℝ) := ((le_max_right _ _).trans_lt hn).trans_le hnp
  have hsmall : A * oscillatorAlpha p ≤ 1 / 10 := by
    rw [oscillatorAlpha, ← mul_div_assoc, div_le_iff₀ (by linarith only [hp₂])]
    linarith only [hlarge]
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let M := smallHillPeriodMatrix p hPc hgc
  let β := smallBlochPhase M
  let z := smallBlochVector M
  obtain ⟨hβ₀, hβ'₀, hband⟩ := hphase ((le_max_right _ _).trans hp₀) hodd hP hg hP₀ heven hanti
  have hwide {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8)) : k ∈ Icc (0 : ℝ) (1 / 8) :=
    ⟨hk.1.le, hk.2.le⟩
  have hβ : ContDiffOn ℝ ∞ β (Ioo 0 (1 / 8 : ℝ)) :=
    fun k hk => (hband k (hwide hk)).1.contDiffWithinAt
  have hz : ContDiffOn ℝ ∞ z (Ioo 0 (1 / 8 : ℝ)) :=
    fun k hk => (hband k (hwide hk)).2.1.contDiffWithinAt
  let u := smallHillTravelingColumn (p := p) hP β z
  let v := fun k t i => conj (u k t i)
  let R := fun k t => travelingMatrix (u k t) (v k t)
  have hcols := small_hill_traveling_columns hp hodd hP hg (Or.inl hP₀) hanti hβ hz
    (fun k hk => (hband k (hwide hk)).2.2.2.2.1)
    (fun k hk => (hband k (hwide hk)).2.2.2.1)
  refine ⟨β, R, hβ₀, hβ'₀, oscillator_phase_neighborhood hp hodd hP hg hP₀ heven hanti hsmall,
    fun k hk => (hband k hk).2.2.2.2.2, ?_⟩
  intro k hk
  obtain ⟨hs, huanti, hvanti, huper, hvper, hc, hd, hau, hav⟩ := hcols k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases j
    · exact congrFun (huanti t) i
    · exact congrFun (hvanti t) i
  · intro t
    ext i j
    fin_cases j
    · exact congrFun (huper t) i
    · exact congrFun (hvper t) i
  · intro t
    obtain ⟨hsu, hsv⟩ := hs t
    obtain ⟨_, _, huu, hvv, huv, hvu⟩ := hc t
    have hcur : (R k t)ᴴ * hillCurrentMatrix * R k t = Matrix.diagonal ![1, -1] := by
      ext i j
      change ((travelingMatrix (u k t) (v k t))ᴴ * hillCurrentMatrix *
        travelingMatrix (u k t) (v k t)) i j = _
      rw [travelingMatrix_current_entry]
      fin_cases i <;> fin_cases j <;> first | exact huu | exact huv | exact hvu | exact hvv
    refine ⟨?_, fun _ => rfl, hcur, det_ne_zero_of_traveling_current hcur, ?_⟩
    · apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      fin_cases j
      · exact contDiffAt_pi.mp hsu i
      · exact contDiffAt_pi.mp hsv i
    · obtain ⟨hu₀, hu₁, hv₀, hv₁⟩ := hd t
      apply hasDerivAt_pi.mpr
      simp only [Fin.forall_fin_two]
      constructor <;> (apply hasDerivAt_pi.mpr; simp only [Fin.forall_fin_two]) <;>
        first
        | refine ⟨hu₀.congr_deriv ?_, hv₀.congr_deriv ?_⟩
        | refine ⟨hu₁.congr_deriv ?_, hv₁.congr_deriv ?_⟩
      all_goals
        simp [R, travelingMatrix, scaledHillGenerator, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  · intro j
    fin_cases j
    · exact hau
    · exact hav

/-- For every sufficiently large odd power, the smooth normalized oscillator
of least period `2π` and its small-frequency Hill frame exist together.
The oscillator hypotheses of `exists_small_hill_frame` are supplied by the
normalized oscillator construction. -/
theorem exists_normalized_oscillator_small_hill_frame :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p₀ ≤ p → Odd p →
      ∃ (P g : ℝ → ℝ) (β : ℝ → ℝ) (R : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
        ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ g ∧ 0 < P 0 ∧ g 0 = 0 ∧
        (∀ t, HasDerivAt P (g t) t) ∧ (∀ t, HasDerivAt g (-(P t ^ p)) t) ∧
        Function.Even P ∧ Function.Antiperiodic P Real.pi ∧
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) ∧
        β 0 = 0 ∧ HasDerivAt β (1 / Real.sqrt (1 + 2 * oscillatorAlpha p)) 0 ∧
        (∃ a b : ℝ, a < 0 ∧ 1 / 8 < b ∧ ContDiffOn ℝ ∞ β (Ioo a b)) ∧
        (∀ k ∈ Icc (0 : ℝ) (1 / 8), |deriv β k - 1| ≤ C * oscillatorAlpha p) ∧
        ∀ k ∈ Ioo (0 : ℝ) (1 / 8),
          Function.Antiperiodic (R k) Real.pi ∧ Function.Periodic (R k) (2 * Real.pi) ∧
          (∀ t, ContDiffAt ℝ ∞ (Function.uncurry R) (k, t) ∧
            (∀ i, R k t i 1 = conj (R k t i 0)) ∧
            (R k t)ᴴ * hillCurrentMatrix * R k t = Matrix.diagonal ![1, -1] ∧
            (R k t).det ≠ 0 ∧
            HasDerivAt (R k)
              (Complex.ofRealHom.mapMatrix (scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1))) *
                R k t - R k t * Matrix.diagonal
                  ![(β k : ℂ) * Complex.I, -((β k : ℂ) * Complex.I)]) t) ∧
          ∀ j : Fin 2, (∫ t in 0..(2 * Real.pi), ‖R k t 0 j‖ ^ 2) / (2 * Real.pi) = deriv β k := by
  obtain ⟨p₀, C, hC, hframe⟩ := exists_small_hill_frame
  refine ⟨max 2 p₀, C, hC, ?_⟩
  intro p hp₀ hodd
  have hp : 1 < p := lt_of_lt_of_le (by decide : 1 < 2) ((le_max_left _ _).trans hp₀)
  obtain ⟨P, g, hPs, hgs, hP₀, hg₀, hP, hg, heven, hanti, hleast, _⟩ :=
    exists_normalized_oscillator hodd hp
  obtain ⟨β, R, hR⟩ := hframe ((le_max_right _ _).trans hp₀) hodd hP hg hP₀.ne' heven hanti
  exact ⟨P, g, β, R, hPs, hgs, hP₀, hg₀, hP, hg, heven, hanti, hleast, hR⟩

end NLW
