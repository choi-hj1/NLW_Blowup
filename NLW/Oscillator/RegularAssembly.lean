module

public import NLW.Oscillator.RegularBand
public import NLW.Oscillator.RegularColumn

import NLW.Oscillator.Existence
import NLW.Oscillator.RegularJoint
import NLW.Oscillator.SmallGeneratorBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The regular frame of the normalized oscillator

The Bloch phase, its smooth quotient, and the current-normalized frame give the
small-frequency diagonalization in the regular oscillator coordinates.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Operator

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The regular frame of the normalized oscillator, with the angle first and the
frequency second in its argument. -/
@[expose] noncomputable def oscillatorRegularHillFrame (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (x : ℝ × ℝ) : Mat₂ :=
  let M := smallHillPeriodMatrix p hP hg
  regularHillFrame hP hg (oscillatorAlpha p) (smallHillEnergy p P g)
    x.2 (smallBlochPhase M x.2) (smallBlochVector M x.2) x.1

private noncomputable def matrixOfEntries :
    (Fin 2 → Fin 2 → ℂ) →L[ℝ] Mat₂ :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat₂ from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

/-- The angle-first regular frame is jointly smooth for smooth Bloch data with
positive energy-weighted initial current. The target carries the operator norm. -/
theorem contDiffAt_regularHillFrame_joint {P g β : ℝ → ℝ} {α E θ k : ℝ}
    {z : ℝ → Fin 2 → ℂ} (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (hβ : ContDiffAt ℝ ∞ β k) (hz : ContDiffAt ℝ ∞ z k)
    (hcur : 0 < E * (conj (z k 0) * z k 1).im) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      regularHillFrame hP.continuous hg.continuous α E x.2 (β x.2) (z x.2) x.1) (θ, k) := by
  have hcol (i : Fin 2) : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      regularHillColumn hP.continuous hg.continuous α E x.2 (β x.2) (z x.2) x.1 i)
      (θ, k) := by
    have h := (contDiffAt_smallHillTransfer_normalized_entry (α := α) hP hg hz hβ hcur θ i).comp
      (θ, k) (contDiffAt_snd.prodMk contDiffAt_fst)
    simpa only [Function.comp_def, regularHillColumn, RingHom.mapMatrix_apply,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using h
  apply matrixOfEntries.contDiff.contDiffAt.comp (θ, k)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  change ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
    ![regularHillColumn hP.continuous hg.continuous α E x.2 (β x.2) (z x.2) x.1 i,
      conj (regularHillColumn hP.continuous hg.continuous α E x.2 (β x.2) (z x.2) x.1 i)] j)
    (θ, k)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hcol i, Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp (θ, k) (hcol i)⟩

/-- The angle equation in the operator norm, with the frequency factored out
of the complexified generator. -/
theorem hasDerivAt_regularHillFrame_angle {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) {α E k β : ℝ}
    (z : Fin 2 → ℂ) (θ : ℝ) :
    let R := regularHillFrame hP hg α E k β z
    HasDerivAt R
      (k • (smallHillReducedGenerator P g α E k θ).map Complex.ofReal * R θ -
        R θ * Matrix.diagonal ![(β : ℂ) * Complex.I, -((β : ℂ) * Complex.I)]) θ := by
  intro R
  have h := matrixOfEntries.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_regularHillFrame hP hg (α := α) (E := E) (k := k) (β := β) z θ)
  have hmap : Complex.ofRealHom.mapMatrix (smallHillGenerator P g α E k θ) =
      k • (smallHillReducedGenerator P g α E k θ).map Complex.ofReal := by
    ext i j
    simp only [smallHillGenerator, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofRealHom_eq_coe,
      Complex.ofReal_mul]
  refine h.congr_deriv ?_
  change Complex.ofRealHom.mapMatrix (smallHillGenerator P g α E k θ) * R θ -
    R θ * Matrix.diagonal ![(β : ℂ) * Complex.I, -((β : ℂ) * Complex.I)] = _
  rw [hmap]

private theorem contDiffOn_smallBlochVector_of_pos
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U : Set ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun k => M k i j))
    (hpos : ∀ k ∈ U, 0 < smallTransferB M k ∧ 0 < smallBlochDiscriminant M k) :
    ContDiffOn ℝ ∞ (smallBlochVector M) U := by
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors hM
  have hq : ContDiffOn ℝ ∞ (smallBlochDiscriminant M) U :=
    ((hB.mul hC).sub (hD.pow 2)).contDiffOn
  have hs := hq.sqrt (fun k hk => (hpos k hk).2.ne')
  have hc : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hnum := (hc.comp_contDiffOn hD.contDiffOn).neg.add
    ((hc.comp_contDiffOn hs).mul (contDiffOn_const (c := Complex.I)))
  have hy : ContDiffOn ℝ ∞ (fun k => smallHillY (smallTransferB M k)
      (smallTransferC M k) (smallTransferD M k)) U := by
    simpa only [smallHillY, smallBlochDiscriminant, div_eq_mul_inv, Complex.ofReal_inv,
      Function.comp_apply] using
      hnum.mul (hc.comp_contDiffOn (hB.contDiffOn.fun_inv (fun k hk => (hpos k hk).1.ne')))
  apply contDiffOn_pi.mpr
  simp only [Fin.forall_fin_two, smallBlochVector, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨contDiffOn_const, hy⟩

private theorem small_bloch_vector_current (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) :
    (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im =
      Real.sqrt (smallBlochDiscriminant M k) / smallTransferB M k :=
  small_hill_current _ _ _

private theorem exists_open_regular_band_smooth {p : ℕ} {P g : ℝ → ℝ} {a u : ℝ}
    (hPs : ContDiff ℝ ∞ P) (hgs : ContDiff ℝ ∞ g) (ha : a < 0) (hu : 1 / 8 < u)
    (hE : 0 < smallHillEnergy p P g)
    {β b : ℝ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β (Ioo a u)) (hb : ContDiffOn ℝ ∞ b (Ioo a u))
    (hbounds : ∀ k ∈ Ioo a u, |2 * β k| < 1 / 2 ∧
      (3 / 4 < deriv β k ∧ deriv β k < 5 / 4) ∧ (3 / 4 < b k ∧ b k < 5 / 4))
    (hβeq : β = smallBlochPhase (smallHillPeriodMatrix p hPs.continuous hgs.continuous))
    (hclosed : let M := smallHillPeriodMatrix p hPs.continuous hgs.continuous
      ∀ k ∈ Icc (0 : ℝ) (1 / 8),
        0 < (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc 0 (1 / 8) ⊆ U ∧
      ContDiffOn ℝ ∞ β U ∧ ContDiffOn ℝ ∞ b U ∧
      ContDiffOn ℝ ∞ (oscillatorRegularHillFrame p hPs.continuous hgs.continuous) (univ ×ˢ U) ∧
      ∀ k ∈ U, |2 * β k| < 1 / 2 ∧
        (3 / 4 < deriv β k ∧ deriv β k < 5 / 4) ∧ (3 / 4 < b k ∧ b k < 5 / 4) := by
  let M := smallHillPeriodMatrix p hPs.continuous hgs.continuous
  let U := Ioo a u ∩ {k | 0 < smallTransferB M k} ∩ {k | 0 < smallBlochDiscriminant M k}
  have hMs (i j : Fin 2) : ContDiff ℝ ∞ (fun k => M k i j) :=
    contDiff_smallHillPeriodMatrix_entry p hPs.continuous hgs.continuous i j
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors hMs
  have hq : ContDiff ℝ ∞ (smallBlochDiscriminant M) := (hB.mul hC).sub (hD.pow 2)
  have hU : IsOpen U := (isOpen_Ioo.inter (isOpen_lt continuous_const hB.continuous)).inter
    (isOpen_lt continuous_const hq.continuous)
  have hsub : Icc (0 : ℝ) (1 / 8) ⊆ U := by
    intro k hk
    have hc := hclosed k hk
    rw [small_bloch_vector_current] at hc
    rcases (div_pos_iff.mp hc) with ⟨hs, hBk⟩ | ⟨hs, _⟩
    · exact ⟨⟨⟨ha.trans_le hk.1, hk.2.trans_lt hu⟩, hBk⟩, Real.sqrt_pos.mp hs⟩
    · exact ((Real.sqrt_nonneg _).not_gt hs).elim
  have hUI : U ⊆ Ioo a u := fun _ hk => hk.1.1
  have hz := contDiffOn_smallBlochVector_of_pos hMs (U := U) (fun _ hk => ⟨hk.1.2, hk.2⟩)
  refine ⟨U, hU, hsub, hβ.mono hUI, hb.mono hUI, ?_, fun k hk => hbounds k (hUI hk)⟩
  rintro ⟨θ, k⟩ hk
  have hkn := hU.mem_nhds hk.2
  have hcur : 0 < smallHillEnergy p P g * (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im := by
    rw [small_bloch_vector_current]
    exact mul_pos hE (div_pos (Real.sqrt_pos.mpr hk.2.2) hk.2.1.2)
  have hβk := (hβ.mono hUI).contDiffAt hkn
  rw [hβeq] at hβk
  exact (contDiffAt_regularHillFrame_joint hPs hgs
    hβk (hz.contDiffAt hkn) hcur).contDiffWithinAt

private theorem oscillator_regular_hill_frame_at {p : ℕ} {P g : ℝ → ℝ} {k : ℝ}
    (hPc : Continuous P) (hgc : Continuous g) (hP : ∀ θ, HasDerivAt P (g θ) θ)
    (hanti : Function.Antiperiodic P Real.pi)
    (hE : 0 < smallHillEnergy p P g)
    (heig : let M := smallHillPeriodMatrix p hPc hgc
      Complex.ofRealHom.mapMatrix (M k) *ᵥ smallBlochVector M k =
        Complex.exp ((↑(smallBlochPhase M k * Real.pi) : ℂ) * Complex.I) • smallBlochVector M k)
    (hcur : let z := smallBlochVector (smallHillPeriodMatrix p hPc hgc) k
      0 < (conj (z 0) * z 1).im) :
    let R := oscillatorRegularHillFrame p hPc hgc
    let E := smallHillEnergy p P g
    let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc) k
    Function.Periodic (fun θ => R (θ, k)) Real.pi ∧
    ∀ θ, HasDerivAt (fun s => R (s, k))
      (k • (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map Complex.ofReal *
        R (θ, k) - R (θ, k) * Matrix.diagonal ![(β : ℂ) * Complex.I, -((β : ℂ) * Complex.I)]) θ ∧
      (R (θ, k))ᴴ * ((E : ℂ) • hillCurrentMatrix) * R (θ, k) =
        Matrix.diagonal ![1, -1] ∧
      (R (θ, k)).det ≠ 0 := by
  intro R E β
  let z := smallBlochVector (smallHillPeriodMatrix p hPc hgc) k
  refine ⟨?_, fun θ => ⟨?_, ?_, ?_⟩⟩
  · exact periodic_regularHillFrame_pi hPc hgc (α := oscillatorAlpha p)
      (E := E) (k := k) (β := β) hP hanti z heig
  · exact hasDerivAt_regularHillFrame_angle hPc hgc (α := oscillatorAlpha p)
      (E := E) (k := k) (β := β) z θ
  · exact regularHillFrame_current hPc hgc (α := oscillatorAlpha p) (E := E)
      (k := k) (β := β) z hE hcur θ
  · exact det_regularHillFrame_ne_zero hPc hgc (α := oscillatorAlpha p) (E := E)
      (k := k) (β := β) z hE hcur θ

/-- For every sufficiently large odd power and its normalized oscillator, the
actual phase, quotient and signed-current frame are smooth on a neighborhood of
the closed small-frequency band. The frame solves the angle equation, is
π-periodic and invertible on the band, and has the explicit value at zero.
The derivative and quotient estimates have a numerical constant independent of
the oscillator and power. -/
theorem exists_oscillator_regular_hill_frame_band :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hg θ).continuousAt
      let E := smallHillEnergy p P g
      let M := smallHillPeriodMatrix p hPc hgc
      let β := smallBlochPhase M
      let b := smallBlochPhaseDivided M
      let R := oscillatorRegularHillFrame p hPc hgc
      0 < E ∧ β 0 = 0 ∧ HasDerivAt β (1 / Real.sqrt (1 + 2 * oscillatorAlpha p)) 0 ∧
      b 0 = 1 / Real.sqrt (1 + 2 * oscillatorAlpha p) ∧
      (∀ k, β k = k * b k) ∧
      (∀ θ, R (θ, 0) =
        (↑(Real.sqrt (E * b 0)) : ℂ)⁻¹ •
          !![1, 1; (b 0 : ℂ) * Complex.I, -((b 0 : ℂ) * Complex.I)]) ∧
      (∃ U : Set ℝ, IsOpen U ∧ Icc 0 (1 / 8) ⊆ U ∧
        ContDiffOn ℝ ∞ β U ∧ ContDiffOn ℝ ∞ b U ∧
        ContDiffOn ℝ ∞ R (univ ×ˢ U) ∧
        ∀ k ∈ U, |2 * β k| < 1 / 2 ∧
          (3 / 4 < deriv β k ∧ deriv β k < 5 / 4) ∧ (3 / 4 < b k ∧ b k < 5 / 4)) ∧
      ∀ k ∈ Icc 0 (1 / 8),
        |deriv β k - 1| ≤ C * oscillatorAlpha p ∧ |b k - 1| ≤ C * oscillatorAlpha p ∧
        Function.Periodic (fun θ => R (θ, k)) Real.pi ∧
        ∀ θ, HasDerivAt (fun s => R (s, k))
          (k • (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map Complex.ofReal *
            R (θ, k) - R (θ, k) * Matrix.diagonal ![(β k : ℂ) * Complex.I, -((β k : ℂ) * Complex.I)]) θ ∧
          (R (θ, k))ᴴ * ((E : ℂ) • hillCurrentMatrix) * R (θ, k) =
            Matrix.diagonal ![1, -1] ∧
          (R (θ, k)).det ≠ 0 := by
  obtain ⟨n, C, hC, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n 2, C, hC, ?_⟩
  intro p P g hp hodd hP hg hP₀ heven hanti hPc hgc E M β b R
  have hp' : 1 < p := lt_of_lt_of_le (by decide : 1 < (2 : ℕ)) ((le_max_right n 2).trans hp)
  have hE : 0 < E := smallHillEnergy_pos hp' hodd hP hg hP₀.ne'
  obtain ⟨hβ₀, hβ'₀, hb₀, hfac, ⟨a, u, ha, hu, hβ, hb, hbounds⟩, hclosed⟩ :=
    hband ((le_max_left n 2).trans hp) hodd hP hg hP₀.ne' heven hanti
  obtain ⟨hPs, hgs⟩ := oscillator_contDiff hP hg
  refine ⟨hE, hβ₀, hβ'₀, hb₀, hfac, ?_, ?_, ?_⟩
  · intro θ
    change b 0 = 1 / Real.sqrt (1 + 2 * oscillatorAlpha p) at hb₀
    rw [hb₀]
    exact regularHillFrame_oscillator_zero hp' hodd hP hg hP₀.ne' heven hanti θ
  · exact exists_open_regular_band_smooth hPs hgs ha hu hE hβ hb hbounds rfl
      (fun k hk => (hclosed k hk).2.2.2.1)
  · intro k hk
    obtain ⟨_, _, heig, hcur, hder, hquot⟩ := hclosed k hk
    exact ⟨hder, hquot, oscillator_regular_hill_frame_at hPc hgc hP hanti hE heig hcur⟩

end NLW
