module

public import NLW.Oscillator.SmallBloch
public import NLW.Oscillator.SmallTransferComparison

import NLW.Oscillator.SmallInitial
import NLW.Oscillator.SmallPhaseBound
import NLW.Oscillator.SmallRotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase and positive-current initial data for the small oscillator band

The period matrix in small Hill coordinates determines the phase and the
positive-current Bloch vector by its divided entries. The formulas are smooth
at both endpoints of the frequency band.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem deriv_rotationTransfer_entry (k : ℝ) (i j : Fin 2) :
    deriv (fun u => rotationTransfer (u * Real.pi) i j) k =
      (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
          -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
        Mat₂) i j := by
  have h := (hasDerivAt_id k).const_mul Real.pi
  have hc := h.cos.deriv
  have hs := h.sin.deriv
  have hn := h.sin.neg.deriv
  fin_cases i <;> fin_cases j <;> simp [rotationTransfer, rotationGenerator, mul_comm]

private theorem contDiffAt_smallBloch_of_entry_comparison {M : ℝ → Mat₂} {k ε : ℝ}
    (h₀ : M 0 = 1) (hM : ∀ i j, ContDiff ℝ ∞ (fun u => M u i j))
    (hk : k ∈ Icc (0 : ℝ) (1 / 8)) (hε : ε ≤ 1 / 10)
    (hcompare : ∀ x ∈ Icc (0 : ℝ) (1 / 8), ∀ i j,
      |deriv (fun u => M u i j) x -
        (!![-(Real.pi * Real.sin (Real.pi * x)), Real.pi * Real.cos (Real.pi * x);
            -(Real.pi * Real.cos (Real.pi * x)), -(Real.pi * Real.sin (Real.pi * x))] :
          Mat₂) i j| ≤ ε) :
    ContDiffAt ℝ ∞ (smallBlochPhase M) k ∧ ContDiffAt ℝ ∞ (smallBlochVector M) k := by
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors hM
  obtain ⟨hBk, hCk, hDk, _⟩ := small_transfer_factor_bounds h₀ hM hk hcompare
  obtain ⟨hg₀, hg₁⟩ := small_rotation_slope_bounds hk
  obtain ⟨hb, hq, _, hsq, _⟩ := small_phase_discriminant_bounds hε hg₀ hg₁ hBk hCk hDk
  let S (u : ℝ) := Real.sqrt (smallTransferB M u * smallTransferC M u - smallTransferD M u ^ 2)
  have hS : ContDiffAt ℝ ∞ S k :=
    ((hB.contDiffAt.mul hC.contDiffAt).sub (hD.contDiffAt.pow 2)).sqrt hq.ne'
  have hs₀ : 0 ≤ S k := Real.sqrt_nonneg _
  have ha : k * S k ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) < 0).trans_le (mul_nonneg hk.1 hs₀),
      (mul_le_mul hk.2 hsq hs₀ (by norm_num)).trans_lt (by norm_num)⟩
  have hcos : 0 < Real.cos (Real.arcsin (k * S k)) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 ha)))
  constructor
  · have harc : ContDiffAt ℝ ∞ Real.arcsin (k * S k) :=
      Real.sinPartialHomeomorph.contDiffAt_symm_deriv hcos.ne' ha
        (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt
    exact ((harc.comp k (contDiffAt_id.mul hS)).div_const Real.pi)
  · have hofReal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hnum := (hofReal.contDiffAt.comp k hD.contDiffAt).neg.add
      ((hofReal.contDiffAt.comp k hS).mul (contDiffAt_const (c := Complex.I)))
    have hinv := hofReal.contDiffAt.comp k (hB.contDiffAt.fun_inv hb.ne')
    have hy : ContDiffAt ℝ ∞ (fun x => smallHillY (smallTransferB M x)
        (smallTransferC M x) (smallTransferD M x)) k := by
      simpa only [smallHillY, div_eq_mul_inv, Complex.ofReal_inv, Function.comp_apply, S]
        using hnum.mul hinv
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact hy

/-- For all sufficiently large odd powers, the actual small Hill period matrix
has the explicit divided-entry phase and positive-current Bloch vector.
Their ambient smoothness holds at every frequency in the closed band. The
phase vanishes at zero, has the exact initial slope, and its ordinary derivative
differs from one by at most a universal constant times the oscillator exponent parameter. -/
theorem exists_small_oscillator_phase_vector :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ t, HasDerivAt P (g t) t) →
      (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) →
      P 0 ≠ 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
      let M := smallHillPeriodMatrix p hPc hgc
      let β := smallBlochPhase M
      let z := smallBlochVector M
      β 0 = 0 ∧ HasDerivAt β (1 / Real.sqrt (1 + 2 * oscillatorAlpha p)) 0 ∧
        ∀ k ∈ Icc (0 : ℝ) (1 / 8),
          ContDiffAt ℝ ∞ β k ∧ ContDiffAt ℝ ∞ z k ∧ z k 0 = 1 ∧
          Complex.ofRealHom.mapMatrix (M k) *ᵥ z k =
            Complex.exp ((↑(β k * Real.pi) : ℂ) * Complex.I) • z k ∧
          0 < (star (z k 0) * z k 1).im ∧ |deriv β k - 1| ≤ C * oscillatorAlpha p := by
  let A := smallHillTransferComparisonConstant
  have hA : 0 < A := smallHillTransferComparisonConstant_pos
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt (max (2 : ℝ) (20 * A + 1))
  refine ⟨p₀, 100 * A, mul_pos (by norm_num) hA, ?_⟩
  intro p P g hpbound hodd hP hg h₀ heven hanti hPc hgc M β z
  have hpcast : (p₀ : ℝ) ≤ p := by exact_mod_cast hpbound
  have hpgt : (2 : ℝ) < p := ((le_max_left _ _).trans_lt hp₀).trans_le hpcast
  have hp : 1 < p := by exact_mod_cast ((by norm_num : (1 : ℝ) < 2).trans hpgt)
  have hlarge : 20 * A + 1 < (p : ℝ) :=
    ((le_max_right _ _).trans_lt hp₀).trans_le hpcast
  have hε : A * oscillatorAlpha p ≤ 1 / 10 := by
    rw [oscillatorAlpha, ← mul_div_assoc, div_le_iff₀ (by linarith only [hpgt])]
    linarith only [hlarge]
  have hentries (i j : Fin 2) : ContDiff ℝ ∞ (fun k => M k i j) :=
    contDiff_smallHillPeriodMatrix_entry p hPc hgc i j
  have hM : ContDiff ℝ ∞ M :=
    contDiff_smallHillTransfer hPc hgc (oscillatorAlpha p) (smallHillEnergy p P g) Real.pi
  have hM₀ : M 0 = 1 := smallHillTransfer_period_zero hPc hgc _ _
  have hdet (k : ℝ) : (M k).det = 1 := det_smallHillTransfer hPc hgc _ _ k Real.pi
  have hjet : deriv M 0 = !![0, Real.pi; -(Real.pi / (1 + 2 * oscillatorAlpha p)), 0] :=
    deriv_smallHillTransfer_period_zero hp hodd hP hg h₀ heven hanti
  have hcompare (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) (i j : Fin 2) :
      |deriv (fun u => M u i j) k -
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
          Mat₂) i j| ≤ A * oscillatorAlpha p := by
    rw [← deriv_rotationTransfer_entry]
    exact (abs_smallHillPeriodMatrix_entry_sub_rotation_le hp hodd hP hg h₀ heven hanti hk i j).2
  have hentry (k : ℝ) (i j : Fin 2) :
      deriv (fun u => M u i j) k = deriv M k i j := by
    have hd := (hM.differentiable (by simp) k).hasDerivAt
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).deriv
  obtain ⟨_, _, hβ₀, hBloch⟩ := small_bloch_phase_vector hM hM₀ (fun k _ => hdet k) hjet hε
    (fun k hk i j => by rw [← hentry]; exact hcompare k hk i j)
  refine ⟨small_bloch_phase_zero M, hβ₀, ?_⟩
  intro k hk
  obtain ⟨hβ, hz⟩ := contDiffAt_smallBloch_of_entry_comparison hM₀ hentries hk hε hcompare
  obtain ⟨heig, hcur, hbound⟩ := hBloch k hk
  refine ⟨hβ, hz, small_bloch_vector_first M k, ?_, hcur, ?_⟩
  · simpa only [mul_comm Real.pi] using heig
  · simpa only [mul_assoc] using hbound

end NLW
