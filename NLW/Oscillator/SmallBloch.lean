module

public import NLW.Oscillator.SmallDivided
public import NLW.Oscillator.SmallEigen
public import Mathlib.Analysis.Matrix.Normed

import NLW.Oscillator.SmallPhaseBound
import NLW.Oscillator.SmallPhaseDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small-frequency Bloch initial data

The divided transfer entries specify a real phase and a normalized complex
eigenvector. Entrywise first-derivative comparison with rotation controls the
phase derivative through zero.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The real Bloch phase obtained from the divided entries of the transfer. -/
@[expose] noncomputable def smallBlochPhase (M : ℝ → Mat) (k : ℝ) : ℝ :=
  smallHillBeta k (smallTransferB M k) (smallTransferC M k) (smallTransferD M k)

/-- The complex Bloch initial vector with first coordinate one. -/
@[expose] noncomputable def smallBlochVector (M : ℝ → Mat) (k : ℝ) : Fin 2 → ℂ :=
  ![1, smallHillY (smallTransferB M k) (smallTransferC M k) (smallTransferD M k)]

/-- The Bloch phase is zero at zero frequency. -/
@[simp] theorem small_bloch_phase_zero (M : ℝ → Mat) : smallBlochPhase M 0 = 0 :=
  small_hill_beta_zero _ _ _

/-- The first coordinate of the Bloch initial vector is one. -/
@[simp] theorem small_bloch_vector_first (M : ℝ → Mat) (k : ℝ) :
    smallBlochVector M k 0 = 1 := rfl

private theorem contDiffAt_arcsin_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ Real.arcsin x := by
  have hc : 0 < Real.cos (Real.arcsin x) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 hx)))
  exact Real.sinPartialHomeomorph.contDiffAt_symm_deriv hc.ne' hx
    (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt

private theorem hasDerivAt_matrix_entry {M : ℝ → Mat} {M' : Mat} {k : ℝ}
    (h : HasDerivAt M M' k) (i j : Fin 2) :
    HasDerivAt (fun x => M x i j) (M' i j) k :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- A smooth real determinant-one transfer starting at the identity has explicit
smooth Bloch initial data on the closed interval from zero to one eighth.
The multiplier is the exponential of the phase times `π i`, and the current
is positive. The ordinary phase derivative has its exact value at zero and
obeys the uniform comparison with one, including both endpoints. -/
theorem small_bloch_phase_vector {M : ℝ → Mat} {α ε : ℝ}
    (hM : ContDiff ℝ ∞ M) (h₀ : M 0 = 1)
    (hdet : ∀ k ∈ Icc (0 : ℝ) (1 / 8), (M k).det = 1)
    (hjet : deriv M 0 = !![0, Real.pi; -(Real.pi / (1 + 2 * α)), 0])
    (hε : ε ≤ 1 / 10)
    (hcompare : ∀ k ∈ Icc (0 : ℝ) (1 / 8), ∀ i j,
      |deriv M k i j -
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
          Mat) i j| ≤ ε) :
    ContDiffOn ℝ ∞ (smallBlochPhase M) (Icc 0 (1 / 8)) ∧
    ContDiffOn ℝ ∞ (smallBlochVector M) (Icc 0 (1 / 8)) ∧
    HasDerivAt (smallBlochPhase M) (1 / Real.sqrt (1 + 2 * α)) 0 ∧
    ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      (Complex.ofRealHom.mapMatrix (M k)) *ᵥ smallBlochVector M k =
        Complex.exp ((↑(Real.pi * smallBlochPhase M k) : ℂ) * Complex.I) •
          smallBlochVector M k ∧
      0 < (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im ∧
      |deriv (smallBlochPhase M) k - 1| ≤ 100 * ε := by
  have hentries (i j : Fin 2) : ContDiff ℝ ∞ (fun k => M k i j) :=
    contDiff_pi.mp (contDiff_pi.mp hM i) j
  have hentryDeriv (k : ℝ) (i j : Fin 2) :
      deriv (fun x => M x i j) k = deriv M k i j :=
    (hasDerivAt_matrix_entry ((hM.differentiable (by simp) k).hasDerivAt) i j).deriv
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors hentries
  have hδ : ContDiff ℝ ∞ (smallTransferDelta M) :=
    ((hentries 0 0).sub (hentries 1 1)).div_const 2
  have hzero := small_transfer_factors_zero h₀ hentries
    (fun i j => by rw [hentryDeriv, hjet])
  have hcompare' {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :=
    small_transfer_factor_bounds h₀ hentries hk
      (fun x hx i j => by rw [hentryDeriv]; exact hcompare x hx i j)
  have hbounds (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) := by
    obtain ⟨hBk, hCk, hDk, _, htk, hbk, hck, hδk⟩ := hcompare' hk
    obtain ⟨hg₀, hg₁⟩ := small_rotation_slope_bounds hk
    obtain ⟨hs₀, hs₁⟩ := small_rotation_cos_bounds hk
    exact small_phase_ratio_bound hε hg₀ hg₁ hs₀ hs₁ hBk hCk hDk htk hbk hck hδk
  have hdet' (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
      M k 0 0 * M k 1 1 - M k 0 1 * M k 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hdet k hk
  have htrace (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
      (smallTransferTrace M k)^2 +
        k^2 * (smallTransferB M k * smallTransferC M k - (smallTransferD M k)^2) = 1 := by
    obtain ⟨hb, hc, hd⟩ := small_transfer_factorization h₀ k
    exact small_hill_trace_sq_add (hdet' k hk) hd hb hc
  have hα : 0 < 1 + 2 * α := by
    have hk₀ : (0 : ℝ) ∈ Icc 0 (1 / 8) := ⟨le_rfl, by norm_num⟩
    have hC₀ := hzero.2.1
    have hCerr := (hcompare' hk₀).2.1
    rw [hC₀, small_rotation_slope_zero] at hCerr
    apply (div_pos_iff_of_pos_left Real.pi_pos).mp
    linarith only [(abs_le.mp hCerr).1, hε, Real.two_le_pi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hq, _, ht, _⟩ := hbounds k hk
    have hS := contDiffAt_id.mul
      (((hB.contDiffAt.mul hC.contDiffAt).sub (hD.contDiffAt.pow 2)).sqrt hq.ne')
    have harg := abs_lt.mp (abs_small_hill_phase_arg_lt_one ht hq.le (htrace k hk))
    exact (((contDiffAt_arcsin_of_mem_Ioo harg).comp k hS).div_const Real.pi).contDiffWithinAt
  · intro k hk
    obtain ⟨hq, hBk, _, _⟩ := hbounds k hk
    have hS := ((hB.contDiffAt.mul hC.contDiffAt).sub (hD.contDiffAt.pow 2)).sqrt hq.ne'
    have hofReal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hnum := ((hofReal.contDiffAt.comp k hD.contDiffAt).neg.add
      ((hofReal.contDiffAt.comp k hS).mul (contDiffAt_const (c := Complex.I))))
    have hinv := hofReal.contDiffAt.comp k (hB.contDiffAt.fun_inv hBk.ne')
    have hy : ContDiffAt ℝ ∞ (fun x => smallHillY (smallTransferB M x)
        (smallTransferC M x) (smallTransferD M x)) k := by
      simpa only [smallHillY, div_eq_mul_inv, Complex.ofReal_inv, Function.comp_apply]
        using hnum.mul hinv
    apply (contDiffAt_pi.mpr ?_).contDiffWithinAt
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact hy
  · obtain ⟨hB₀, hC₀, hD₀, _⟩ := hzero
    exact hasDerivAt_smallPhase_zero (hB.differentiable (by simp) 0)
      (hC.differentiable (by simp) 0) (hD.differentiable (by simp) 0) hα hB₀ hC₀ hD₀
  · intro k hk
    obtain ⟨hq, hBk, ht, hratio⟩ := hbounds k hk
    obtain ⟨hb, hc, hd⟩ := small_transfer_factorization h₀ k
    obtain ⟨hr₀, hr₁, hcurrent⟩ := small_hill_eigenpair (hdet' k hk) ht hBk hq hd hb hc
    refine ⟨?_, hcurrent, ?_⟩
    · funext i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul, smallBlochVector,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, smallBlochPhase]
      · change _ = _ * (1 : ℂ)
        rwa [mul_one]
      · exact hr₁
    · have hβ := hasDerivWithinAt_smallPhase (s := univ) (mem_univ k) uniqueDiffWithinAt_univ
        ((hB.differentiable (by simp) k).differentiableWithinAt)
        ((hC.differentiable (by simp) k).differentiableWithinAt)
        ((hD.differentiable (by simp) k).differentiableWithinAt)
        ((hentries 0 1).differentiable (by simp) k).hasDerivAt.hasDerivWithinAt
        ((hentries 1 0).differentiable (by simp) k).hasDerivAt.hasDerivWithinAt
        (hδ.differentiable (by simp) k).hasDerivAt.hasDerivWithinAt
        (fun x _ => (small_transfer_factorization h₀ x).1)
        (fun x _ => (small_transfer_factorization h₀ x).2.1)
        (fun x _ => (small_transfer_factorization h₀ x).2.2)
        hq ht (by linarith only [htrace k hk])
      have heq := (hasDerivWithinAt_univ.mp hβ).deriv
      change deriv (smallBlochPhase M) k = _ at heq
      rw [heq]
      exact hratio

end NLW
