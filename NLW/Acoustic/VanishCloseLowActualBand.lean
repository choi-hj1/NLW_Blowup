module

public import NLW.Oscillator.RegularAssembly
public import NLW.Scalar.LowWeylDiagonal

import all NLW.Oscillator.RegularAssembly
import NLW.Acoustic.VanishCloseReadoutTests
import NLW.Oscillator.Existence
import NLW.Oscillator.SmallExtension
import NLW.Oscillator.SmallInitial
import NLW.Oscillator.SmallTransferComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regular frame on an open band

Lemma A.7. The regular frame of the normalized oscillator is periodic and invertible and solves the
angle equation on an open set of frequencies which contains the closed band `[0, 1 / 8]`. Hence the
frame can be cut off by a function which is one near the closed band.

* `exists_lowActual_open_band`: the frame on an open band.
-/

public section

noncomputable section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem band_eigen {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {k : ℝ} (h₀ : M 0 = 1)
    (hdet : (M k).det = 1) (ht : 0 < smallTransferTrace M k) (hB : 0 < smallTransferB M k)
    (hq : 0 < smallBlochDiscriminant M k) :
    Complex.ofRealHom.mapMatrix (M k) *ᵥ smallBlochVector M k =
      Complex.exp ((↑(smallBlochPhase M k * Real.pi) : ℂ) * Complex.I) • smallBlochVector M k := by
  have h := small_bloch_current_vector_mulVec (E := 1) h₀ hdet ht hB hq
  have hn : (↑((Real.sqrt (1 * (Real.sqrt (smallBlochDiscriminant M k) /
      smallTransferB M k)))⁻¹) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 ?_).ne')
    have := Real.sqrt_pos.2 hq
    positivity
  rw [smallBlochCurrentVector, Matrix.mulVec_smul, smul_comm] at h
  rw [mul_comm (smallBlochPhase M k)]
  exact smul_right_injective _ hn h

/-- For exponents above a numerical bound, the divided phase and the regular frame are smooth on an
open set of frequencies containing `[0, 1 / 8]`, where the frame is periodic and invertible and
solves the angle equation. -/
theorem exists_lowActual_open_band :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let E := smallHillEnergy p P g
      let M := smallHillPeriodMatrix p hPc hgc
      let R := oscillatorRegularHillFrame p hPc hgc
      0 < E ∧ ∃ U : Set ℝ, IsOpen U ∧ Icc 0 (1 / 8) ⊆ U ∧
        ContDiffOn ℝ ∞ (smallBlochPhaseDivided M) U ∧ ContDiffOn ℝ ∞ R (univ ×ˢ U) ∧
        ∀ k ∈ U, Function.Periodic (fun θ ↦ R (θ, k)) Real.pi ∧ ∀ θ, (R (θ, k)).det ≠ 0 ∧
          HasDerivAt (fun s ↦ R (s, k))
            (k • (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map Complex.ofReal *
              R (θ, k) - R (θ, k) * lowFrameDiagonal (smallBlochPhase M k)) θ := by
  obtain ⟨n, C, hC, hband⟩ := exists_oscillator_regular_hill_frame_band
  obtain ⟨n', _, _, hband'⟩ := exists_small_oscillator_regular_band
  obtain ⟨m, hm⟩ := exists_nat_gt (20 * smallHillTransferComparisonConstant + 1)
  refine ⟨max (max (max n n') m) 2, le_max_right _ _, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc E M R
  have hp₂ : 1 < p := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hp)
  have hpm : (m : ℝ) ≤ p := by exact_mod_cast ((le_max_right (max n n') m).trans (le_max_left _ _)).trans hp
  obtain ⟨hE, -, -, -, -, -, ⟨U, hU, hIU, -, hb, hR, -⟩, -⟩ :=
    hband ((((le_max_left n n').trans (le_max_left _ m)).trans (le_max_left _ _)).trans hp) hodd
      hP hg h₀ heven hanti
  obtain ⟨-, -, -, -, -, hclosed'⟩ :=
    hband' ((((le_max_right n n').trans (le_max_left _ m)).trans (le_max_left _ _)).trans hp) hodd
      hP hg h₀.ne' heven hanti
  have hA := smallHillTransferComparisonConstant_pos
  have hden : 0 < (p : ℝ) - 1 := by linarith only [hm, hpm, hA]
  have hsmall : smallHillTransferComparisonConstant * oscillatorAlpha p ≤ 1 / 10 := by
    rw [oscillatorAlpha, ← mul_div_assoc, div_le_iff₀ hden]
    linarith only [hm, hpm]
  have hMs (i j : Fin 2) : ContDiff ℝ ∞ (fun k ↦ M k i j) :=
    contDiff_smallHillPeriodMatrix_entry p hPc hgc i j
  obtain ⟨hB, hCs, hD, -⟩ := contDiff_small_transfer_factors hMs
  have hq : ContDiff ℝ ∞ (smallBlochDiscriminant M) := (hB.mul hCs).sub (hD.pow 2)
  have htr : ContDiff ℝ ∞ (smallTransferTrace M) := ((hMs 0 0).add (hMs 1 1)).div_const 2
  let V := U ∩ ({k | 0 < smallTransferB M k} ∩ ({k | 0 < smallBlochDiscriminant M k} ∩
    {k | 0 < smallTransferTrace M k}))
  have hV : IsOpen V := hU.inter ((isOpen_lt continuous_const hB.continuous).inter
    ((isOpen_lt continuous_const hq.continuous).inter (isOpen_lt continuous_const htr.continuous)))
  have hcur (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
      0 < smallTransferB M k ∧ 0 < smallBlochDiscriminant M k := by
    have hc := (hclosed' k hk).2.2.2.1
    change 0 < (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im at hc
    rw [small_bloch_vector_current] at hc
    rcases div_pos_iff.1 hc with ⟨hs, hBk⟩ | ⟨hs, -⟩
    · exact ⟨hBk, Real.sqrt_pos.1 hs⟩
    · exact ((Real.sqrt_nonneg _).not_gt hs).elim
  have htrace (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) : 0 < smallTransferTrace M k := by
    have hentry (i : Fin 2) : 7 / 10 ≤ M k i i := by
      have h := (abs_smallHillPeriodMatrix_entry_sub_rotation_le hp₂ hodd hP hg h₀.ne' heven hanti
        hk i i).1
      have h₁ : smallHillTransferComparisonConstant * oscillatorAlpha p * k ≤ 1 / 10 := by
        refine (mul_le_of_le_one_right ?_ (hk.2.trans (by norm_num))).trans hsmall
        exact mul_nonneg hA.le (div_nonneg two_pos.le hden.le)
      have h₂ : rotationTransfer (k * Real.pi) i i = Real.cos (k * Real.pi) := by
        fin_cases i <;> simp [rotationTransfer, rotationGenerator]
      have h₃ : 8 / 10 ≤ Real.cos (k * Real.pi) := by
        have h₄ := Real.one_sub_sq_div_two_le_cos (x := k * Real.pi)
        have h₅ : k * Real.pi ≤ 1 / 2 := by
          nlinarith only [hk.2, Real.pi_le_four, Real.pi_pos]
        have h₆ : 0 ≤ k * Real.pi := mul_nonneg hk.1 Real.pi_pos.le
        nlinarith only [h₄, h₅, h₆]
      rw [h₂] at h
      have h₇ := (abs_le.1 (h.trans h₁)).1
      change _ ≤ smallHillPeriodMatrix p _ _ k i i
      linarith only [h₇, h₃]
    rw [smallTransferTrace]
    linarith only [hentry 0, hentry 1]
  have hVU : V ⊆ U := inter_subset_left
  refine ⟨hE, V, hV, fun k hk ↦ ⟨hIU hk, (hcur k hk).1, (hcur k hk).2, htrace k hk⟩, hb.mono hVU,
    hR.mono (prod_mono_right hVU), fun k hk ↦ ?_⟩
  have hdet : (M k).det = 1 := det_smallHillTransfer hPc hgc _ _ _ _
  have heig := band_eigen (smallHillTransfer_period_zero hPc hgc _ _) hdet hk.2.2.2 hk.2.1 hk.2.2.1
  have hc : 0 < (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im := by
    rw [small_bloch_vector_current]
    exact div_pos (Real.sqrt_pos.2 hk.2.2.1) hk.2.1
  obtain ⟨hper, h⟩ := oscillator_regular_hill_frame_at hPc hgc hP hanti hE heig hc
  refine ⟨hper, fun θ ↦ ⟨(h θ).2.2, ?_⟩⟩
  have hd := (h θ).1
  rw [lowFrameDiagonal, neg_mul]
  exact hd

end NLW
