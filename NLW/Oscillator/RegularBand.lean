module

public import NLW.Oscillator.SmallOscillatorPhase
public import NLW.Oscillator.SmallExtension

import NLW.Oscillator.SmallInitial
import NLW.Oscillator.SmallRotation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular small-frequency oscillator band

The actual Bloch phase and its divided difference satisfy strict bounds on an
open interval containing the closed small-frequency band.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- The divided difference from zero equals an ordinary derivative on the
closed segment, including when the segment consists only of zero. -/
theorem exists_deriv_eq_dslope_zero {f : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hf : DifferentiableOn ℝ f (Icc 0 k)) :
    ∃ x ∈ Icc 0 k, deriv f x = dslope f 0 k := by
  rcases hk.eq_or_lt with h | h
  · subst k
    exact ⟨0, ⟨le_rfl, le_rfl⟩, (dslope_same f 0).symm⟩
  · obtain ⟨x, hx, heq⟩ := exists_deriv_eq_slope' f h hf.continuousOn
      (hf.mono Ioo_subset_Icc_self)
    exact ⟨x, Ioo_subset_Icc_self hx, heq.trans (dslope_of_ne f h.ne').symm⟩

private theorem exists_interval_containing_small_band {U : Set ℝ} (hU : IsOpen U)
    (hsub : Icc (0 : ℝ) (1 / 8) ⊆ U) :
    ∃ a u : ℝ, a < 0 ∧ 1 / 8 < u ∧ Ioo a u ⊆ U := by
  have hzero : (0 : ℝ) ∈ U := hsub ⟨le_rfl, by norm_num⟩
  have height : (1 / 8 : ℝ) ∈ U := hsub ⟨by norm_num, le_rfl⟩
  obtain ⟨a, r, ha, har⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hzero)
  obtain ⟨l, u, hu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds height)
  refine ⟨a, u, ha.1, hu.2, fun k hk => ?_⟩
  rcases lt_or_ge k 0 with hk₀ | hk₀
  · exact har ⟨hk.1, hk₀.trans ha.2⟩
  rcases le_or_gt k (1 / 8 : ℝ) with hk₁ | hk₁
  · exact hsub ⟨hk₀, hk₁⟩
  · exact hlu ⟨hu.1.trans hk₁, hk.2⟩

private theorem small_oscillator_phase_divided_smooth {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hP₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    (hsmall : smallHillTransferComparisonConstant * oscillatorAlpha p ≤ 1 / 10) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
    let M := smallHillPeriodMatrix p hPc hgc
    ∃ a u : ℝ, a < 0 ∧ 1 / 8 < u ∧
      ContDiffOn ℝ ∞ (smallBlochPhase M) (Ioo a u) ∧
      ContDiffOn ℝ ∞ (smallBlochPhaseDivided M) (Ioo a u) := by
  intro hPc hgc M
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
    have hrotation : deriv (fun u => rotationTransfer (u * Real.pi) i j) k =
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] :
          Matrix (Fin 2) (Fin 2) ℝ) i j := by
      have h := (hasDerivAt_id k).const_mul Real.pi
      have hc := h.cos.deriv
      have hs := h.sin.deriv
      have hn := h.sin.neg.deriv
      fin_cases i <;> fin_cases j <;> simp [rotationTransfer, rotationGenerator, mul_comm]
    rw [← hentry, ← hrotation]
    exact (abs_smallHillPeriodMatrix_entry_sub_rotation_le hp hodd hP hg hP₀ heven hanti hk i j).2
  obtain ⟨δ, u, hδ, hu, _, _, hβ, hb, _, _⟩ :=
    small_bloch_extension hM hM₀ (smallHillEnergy_pos hp hodd hP hg hP₀)
      (fun k _ => det_smallHillTransfer hPc hgc _ _ k Real.pi)
      (small_bloch_pos_of_deriv_compare hM hM₀ hsmall hcompare)
  exact ⟨-δ, u, neg_lt_zero.mpr hδ, hu, hβ, hb⟩

/-- For all sufficiently large odd powers, the actual Bloch phase and its
divided extension are smooth on an open interval around `[0, 1/8]`. Both
the phase derivative and the quotient lie strictly between `3/4` and
`5/4` there, and the doubled phase has absolute value below `1/2`. The
normalized eigenvector and positive current hold throughout the closed band. -/
theorem exists_small_oscillator_regular_band :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ t, HasDerivAt P (g t) t) →
      (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) →
      P 0 ≠ 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
      let M := smallHillPeriodMatrix p hPc hgc
      let β := smallBlochPhase M
      let b := smallBlochPhaseDivided M
      let z := smallBlochVector M
      β 0 = 0 ∧ HasDerivAt β (1 / Real.sqrt (1 + 2 * oscillatorAlpha p)) 0 ∧
      b 0 = 1 / Real.sqrt (1 + 2 * oscillatorAlpha p) ∧
      (∀ k, β k = k * b k) ∧
      (∃ a u : ℝ, a < 0 ∧ 1 / 8 < u ∧
        ContDiffOn ℝ ∞ β (Ioo a u) ∧ ContDiffOn ℝ ∞ b (Ioo a u) ∧
        ∀ k ∈ Ioo a u, |2 * β k| < 1 / 2 ∧
          (3 / 4 < deriv β k ∧ deriv β k < 5 / 4) ∧ (3 / 4 < b k ∧ b k < 5 / 4)) ∧
      ∀ k ∈ Icc (0 : ℝ) (1 / 8),
        ContDiffAt ℝ ∞ z k ∧ z k 0 = 1 ∧
        Complex.ofRealHom.mapMatrix (M k) *ᵥ z k =
          Complex.exp ((↑(β k * Real.pi) : ℂ) * Complex.I) • z k ∧
        0 < (star (z k 0) * z k 1).im ∧
        |deriv β k - 1| ≤ C * oscillatorAlpha p ∧ |b k - 1| ≤ C * oscillatorAlpha p := by
  obtain ⟨n, C, hC, hphase⟩ := exists_small_oscillator_phase_vector
  let A := smallHillTransferComparisonConstant
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (max (20 * A + 1) (16 * C + 1)))
  refine ⟨max n m, C, hC, ?_⟩
  intro p P g hp hodd hP hg hP₀ heven hanti hPc hgc M β b z
  have hn : n ≤ p := (le_max_left _ _).trans hp
  have hmcast : (m : ℝ) ≤ p := by exact_mod_cast (le_max_right n m).trans hp
  have hlarge := hm.trans_le hmcast
  have hgt : (2 : ℝ) < p := (le_max_left _ _).trans_lt hlarge
  have hp' : 1 < p := by exact_mod_cast ((by norm_num : (1 : ℝ) < 2).trans hgt)
  have hden : 0 < (p : ℝ) - 1 := by linarith only [hgt]
  have hsmall : A * oscillatorAlpha p ≤ 1 / 10 := by
    rw [oscillatorAlpha, ← mul_div_assoc, div_le_iff₀ hden]
    linarith only [(le_max_left (20 * A + 1) (16 * C + 1)).trans_lt
      ((le_max_right (2 : ℝ) _).trans_lt hlarge)]
  have herr : C * oscillatorAlpha p ≤ 1 / 8 := by
    rw [oscillatorAlpha, ← mul_div_assoc, div_le_iff₀ hden]
    linarith only [(le_max_right (20 * A + 1) (16 * C + 1)).trans_lt
      ((le_max_right (2 : ℝ) _).trans_lt hlarge)]
  obtain ⟨hzero, hzero', hclosed⟩ := hphase hn hodd hP hg hP₀ heven hanti
  obtain ⟨a, u, ha, hu, hβ, hb⟩ :=
    small_oscillator_phase_divided_smooth hp' hodd hP hg hP₀ heven hanti hsmall
  have hfac (k : ℝ) : β k = k * b k := (mul_small_bloch_phase_divided M k).symm
  have hb₀ : b 0 = 1 / Real.sqrt (1 + 2 * oscillatorAlpha p) :=
    (dslope_same β 0).trans hzero'.deriv
  have hder (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
      |deriv β k - 1| ≤ C * oscillatorAlpha p := (hclosed k hk).2.2.2.2.2
  have hbErr (k : ℝ) (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
      |b k - 1| ≤ C * oscillatorAlpha p := by
    obtain ⟨x, hx, heq⟩ := exists_deriv_eq_dslope_zero (f := β) hk.1 (fun y hy =>
      ((hclosed y ⟨hy.1, hy.2.trans hk.2⟩).1.differentiableAt (by simp)).differentiableWithinAt)
    change deriv β x = b k at heq
    rw [← heq]
    exact hder x ⟨hx.1, hx.2.trans hk.2⟩
  let V := Ioo a u
  let W := V ∩ (fun k => |2 * β k|) ⁻¹' Iio (1 / 2) ∩
    deriv β ⁻¹' Ioo (3 / 4) (5 / 4) ∩ b ⁻¹' Ioo (3 / 4) (5 / 4)
  have hV : IsOpen V := isOpen_Ioo
  have hβabs : ContinuousOn (fun k => |2 * β k|) V :=
    (continuousOn_const.mul hβ.continuousOn).abs
  have hβ' : ContinuousOn (deriv β) V := hβ.continuousOn_deriv_of_isOpen hV (by simp)
  have hW₁ : IsOpen (V ∩ (fun k => |2 * β k|) ⁻¹' Iio (1 / 2)) :=
    hβabs.isOpen_inter_preimage hV isOpen_Iio
  have hW₂ := (hβ'.mono (inter_subset_left (t := (fun k => |2 * β k|) ⁻¹' Iio (1 / 2)))).isOpen_inter_preimage
    hW₁ (isOpen_Ioo (a := (3 / 4 : ℝ)) (b := 5 / 4))
  have hW : IsOpen W :=
    (hb.continuousOn.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage
      hW₂ isOpen_Ioo
  have hsub : Icc (0 : ℝ) (1 / 8) ⊆ W := by
    intro k hk
    have hβk := abs_le.mp ((hder k hk).trans herr)
    have hbk := abs_le.mp ((hbErr k hk).trans herr)
    have hband : k ∈ V := ⟨ha.trans_le hk.1, hk.2.trans_lt hu⟩
    have hbabs : |b k| ≤ 5 / 4 := by
      rw [abs_of_nonneg (by linarith only [hbk.1])]
      linarith only [hbk.2]
    have habs : |2 * β k| < 1 / 2 := by
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hk.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        (2 : ℝ) * (k * |b k|) ≤ 2 * ((1 / 8) * (5 / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hk.2 hbabs (abs_nonneg _) (by norm_num)) (by norm_num)
        _ < 1 / 2 := by norm_num
    exact ⟨⟨⟨hband, habs⟩, ⟨by linarith only [hβk.1], by linarith only [hβk.2]⟩⟩,
      ⟨by linarith only [hbk.1], by linarith only [hbk.2]⟩⟩
  obtain ⟨l, r, hl, hr, hI⟩ := exists_interval_containing_small_band hW hsub
  have hIV : Ioo l r ⊆ V := fun k hk => (hI hk).1.1.1
  refine ⟨hzero, hzero', hb₀, hfac, ⟨l, r, hl, hr, hβ.mono hIV, hb.mono hIV, ?_⟩, ?_⟩
  · intro k hk
    have hw := hI hk
    exact ⟨hw.1.1.2, hw.1.2, hw.2⟩
  · intro k hk
    obtain ⟨_, hz, hz₀, heig, hcur, he⟩ := hclosed k hk
    exact ⟨hz, hz₀, heig, hcur, he, hbErr k hk⟩

end NLW
