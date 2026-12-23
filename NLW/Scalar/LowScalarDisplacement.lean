module

public import NLW.Scalar.LowCarrierPhysicalEvolution
public import NLW.Scalar.LowMiddleCurrent
public import NLW.Scalar.LowFourierTransport
public import NLW.Scalar.LowMeasureTransport
public import NLW.Scalar.LowSignedWeylEvolution

import all NLW.Angular.MultiplierCommutator
import NLW.Oscillator.CurrentDerivative
import NLW.Oscillator.Existence
import NLW.Oscillator.SmallGeneratorBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The low-frequency displacement row

The regular carrier coordinates give a displacement row defined also at zero
magnitude. Its two column weights are determined by the Bloch phase derivative.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => (2 * Real.pi)

/-- The displacement row in the signed carrier coordinates, with no division
by the scaled magnitude. -/
@[expose] noncomputable def oscillatorLowDisplacementRow (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (x : ℝ × ℝ) : Fin 2 → ℂ :=
  ![(g x.1 : ℂ), (↑(x.2 * (oscillatorAlpha p * P x.1)) : ℂ)] ᵥ*
    oscillatorRegularHillFrame p hP hg x

private noncomputable def lowFrameEntry (i j : Fin 2) : Mat →L[ℝ] ℂ :=
  ({ toFun := fun m : Mat => m i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Mat →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem low_displacement_column_conj {p : ℕ} {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (x : ℝ × ℝ) :
    oscillatorLowDisplacementRow p hP hg x 1 =
      conj (oscillatorLowDisplacementRow p hP hg x 0) := by
  simp only [oscillatorLowDisplacementRow, oscillatorRegularHillFrame, regularHillFrame,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, Complex.conj_ofReal]

private theorem hasDerivAt_low_physical_column {p : ℕ} {P g : ℝ → ℝ} {E β k t : ℝ}
    {Z : ℝ → Fin 2 → ℂ}
    (hp : 1 < p) (hk : k ≠ 0) (hE : E ≠ 0)
    (hP : HasDerivAt P (g t) t) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (he : (1 + oscillatorAlpha p) * g t ^ 2 + oscillatorAlpha p * P t ^ (p + 1) = E)
    (hZ : HasDerivAt Z
      (Complex.ofRealHom.mapMatrix (smallHillGenerator P g (oscillatorAlpha p) E k t) *ᵥ Z t -
        ((β : ℂ) * Complex.I) • Z t) t) :
    let S s := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k s)
    let W s := S s *ᵥ Z s
    let A := Complex.ofRealHom.mapMatrix (scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1)))
    HasDerivAt W (A *ᵥ W t - ((β : ℂ) * Complex.I) • W t) t := by
  intro S W A
  let B := Complex.ofRealHom.mapMatrix (smallHillGenerator P g (oscillatorAlpha p) E k t)
  have hS (i j : Fin 2) : HasDerivAt (fun s => S s i j) ((A * S t - S t * B) i j) t := by
    dsimp only [S, A, B]
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_smallHillChange hp hk hE hP hg he) i) j).ofReal_comp
  have hZ' j := hasDerivAt_pi.mp hZ j
  have hmul : HasDerivAt W ((A * S t - S t * B) *ᵥ Z t +
      S t *ᵥ (B *ᵥ Z t - ((β : ℂ) * Complex.I) • Z t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply] using
      ((hS i 0).fun_mul (hZ' 0)).fun_add ((hS i 1).fun_mul (hZ' 1)) |>.congr_deriv
        (by ring)
  refine hmul.congr_deriv ?_
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_sub_cancel, show W t = S t *ᵥ Z t from rfl]

/-- The two periodic displacement columns have the same squared full-angle
mean. That mean is the derivative of the regular Bloch phase throughout the
closed low band. -/
theorem exists_oscillator_low_displacement_mean :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hg θ).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      let r := oscillatorLowDisplacementRow p hPc hgc
      (∀ k ∈ Icc (0 : ℝ) (1 / 8), Function.Periodic (fun θ => r (θ, k)) T) ∧
      (∀ j, Continuous (fun x : Icc (0 : ℝ) (1 / 8) × ℝ => r (x.2, x.1) j)) ∧
      ∀ k ∈ Icc (0 : ℝ) (1 / 8), ∀ j,
        (∫ θ in 0..T, ‖r (θ, k) j‖ ^ 2) / T = deriv β k := by
  obtain ⟨n, _, _, hframe⟩ := exists_oscillator_regular_hill_frame_band
  obtain ⟨m, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max (max n m) 2, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc β r
  have hp' : 1 < p := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hp)
  have hn := ((le_max_left n m).trans (le_max_left (max n m) 2)).trans hp
  have hm := ((le_max_right n m).trans (le_max_left (max n m) 2)).trans hp
  obtain ⟨hE, _, _, _, _, _, ⟨U, hU, hsub, hβ, _, hR, _⟩, hRband⟩ :=
    hframe hn ho hP hg h₀ heven hanti
  obtain ⟨_, _, _, _, _, hzband⟩ := hband hm ho hP hg h₀.ne' heven hanti
  let M := smallHillPeriodMatrix p hPc hgc
  let E := smallHillEnergy p P g
  let R := oscillatorRegularHillFrame p hPc hgc
  let Z u := regularHillColumn hPc hgc (oscillatorAlpha p) E u (β u) (smallBlochVector M u)
  let S u s := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) u s)
  let W u s := S u s *ᵥ Z u s
  let V s := (p : ℝ) * P s ^ (p - 1)
  have hRZ u s j : Z u s j = R (s, u) j 0 := rfl
  have ⟨hPs, hgs⟩ := oscillator_contDiff hP hg
  have hga := antiperiodic_of_hasDerivAt hP hanti
  have hSper (u : ℝ) : Function.Periodic (S u) T := by
    intro s
    ext i j
    simp only [S, smallHillChange, RingHom.mapMatrix_apply,
      hanti.periodic_two_mul s, hga.periodic_two_mul s, funext (fun s => (hg s).deriv)]
  have hRper (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 8)) :
      Function.Periodic (fun s => R (s, u)) T := by
    simpa only [two_nsmul, two_mul] using (hRband u hu).2.2.1.nsmul 2
  have hZper u (hu : u ∈ Icc (0 : ℝ) (1 / 8)) : Function.Periodic (Z u) T := by
    intro s
    funext i
    exact congrArg (fun a : Mat => a i 0) (hRper u hu s)
  have hrper u (hu : u ∈ Icc (0 : ℝ) (1 / 8)) : Function.Periodic (fun s => r (s, u)) T := by
    intro s
    have h : R (s + T, u) = R (s, u) := hRper u hu s
    simp only [r, oscillatorLowDisplacementRow, ← show R = oscillatorRegularHillFrame p hPc hgc from rfl,
      h, hanti.periodic_two_mul s, hga.periodic_two_mul s]
  have hpos u s : W u s 0 = r (s, u) 0 := by
    simp only [W, S, Z, r, oscillatorLowDisplacementRow, oscillatorRegularHillFrame,
      regularHillFrame, smallHillChange, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, RingHom.mapMatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  let J := Ioo (0 : ℝ) (1 / 8)
  have hJ u (hu : u ∈ J) : u ∈ Icc (0 : ℝ) (1 / 8) := Ioo_subset_Icc_self hu
  have hrsm (i j : Fin 2) u (hu : u ∈ U) s :
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => R (x.2, x.1) i j) (u, s) := by
    have hRU := hR.contDiffAt ((isOpen_univ.prod hU).mem_nhds (show (s, u) ∈ (univ : Set ℝ) ×ˢ U from ⟨mem_univ s, hu⟩))
    exact (lowFrameEntry i j).contDiff.contDiffAt.comp (u, s)
      (hRU.comp (u, s) (contDiffAt_snd.prodMk contDiffAt_fst))
  have hWsm (i : Fin 2) u (hu : u ∈ J) s :
      ContDiffAt ℝ 2 (Function.uncurry fun u s => W u s i) (u, s) := by
    have hP' := hPs.contDiffAt.comp (u, s) contDiffAt_snd
    have hg' := hgs.contDiffAt.comp (u, s) contDiffAt_snd
    have hS' (j : Fin 2) : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => S x.1 x.2 i j) (u, s) := by
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp (u, s)
      fin_cases i <;> fin_cases j
      · exact hg'
      · exact contDiffAt_fst.mul (contDiffAt_const.mul hP')
      · simp only [funext (fun s => (hg s).deriv)]
        exact (hP'.pow p).neg.div contDiffAt_fst hu.1.ne'
      · exact contDiffAt_const.mul hg'
    have hZ' (j : Fin 2) := hrsm j 0 u (hsub (hJ u hu)) s
    have h : ContDiffAt ℝ ∞ (Function.uncurry fun u s => W u s i) (u, s) := by
      simpa only [Function.uncurry_def, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hRZ] using
        (((hS' 0).mul (hZ' 0)).add ((hS' 1).mul (hZ' 1)))
    exact h.of_le (by simp)
  have hWder u (hu : u ∈ J) s : HasDerivAt (W u)
      (Complex.ofRealHom.mapMatrix (scaledHillGenerator u (V s)) *ᵥ W u s -
        ((β u : ℂ) * Complex.I) • W u s) s :=
    hasDerivAt_low_physical_column hp' hu.1.ne' hE.ne' (hP s) hg
      (smallHillEnergy_eq hp' hP hg s).symm
      (hasDerivAt_regularHillColumn hPc hgc (smallBlochVector M u) s)
  have hX u (hu : u ∈ J) s : HasDerivAt (fun s => W u s 0)
      ((u : ℂ) * W u s 1 - (β u : ℂ) * Complex.I * W u s 0) s := by
    simpa only [V, scaledHillGenerator, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofRealHom_eq_coe,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_zero, zero_mul,
      zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hasDerivAt_pi.mp (hWder u hu s) 0
  have hY u (hu : u ∈ J) s : HasDerivAt (fun s => W u s 1)
      (-(↑(u + V s / u) : ℂ) * W u s 0 - (β u : ℂ) * Complex.I * W u s 1) s := by
    simpa only [scaledHillGenerator, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_add, neg_add, sub_eq_add_neg,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_zero, zero_mul,
      add_zero, zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hasDerivAt_pi.mp (hWder u hu s) 1
  have hWper i u (hu : u ∈ J) : Function.Periodic (fun s => W u s i) T := by
    intro s
    simp only [W, hSper u s, hZper u (hJ u hu) s]
  have hcur u (hu : u ∈ J) : (conj (W u 0 0) * W u 0 1).im = 1 := by
    have h := smallHillChange_current hp' hu.1.ne' hP hg 0 0 (Z u 0)
    change (conj (W u 0 0) * W u 0 1).im = _ at h
    rw [h, ← smallHillEnergy]
    exact regularHillColumn_current hPc hgc (smallBlochVector M u) hE
      (hzband u (hJ u hu)).2.2.2.1 0
  have hmean u (hu : u ∈ J) : (∫ s in 0..T, ‖r (s, u) 0‖ ^ 2) / T = deriv β u := by
    have h := deriv_bloch_phase_eq_average_norm_sq isOpen_Ioo hu (hWsm 0) (hWsm 1)
      ((hβ.contDiffAt (hU.mem_nhds (hsub (hJ u hu)))).differentiableAt (by simp))
      hX hY (mul_pos two_pos Real.pi_pos) hu.1
      ((continuous_const.mul (hPc.pow _)).continuousOn) (hWper 0) (hWper 1) (hcur u hu)
    simpa only [hpos] using h.symm
  have hrow (j : Fin 2) : Continuous (fun x : Icc (0 : ℝ) (1 / 8) × ℝ =>
      r (x.2, x.1) j) := by
    have hR' i : Continuous (fun x : Icc (0 : ℝ) (1 / 8) × ℝ =>
        R (x.2, x.1) i j) := by
      rw [continuous_iff_continuousAt]
      intro x
      let f : Icc (0 : ℝ) (1 / 8) × ℝ → ℝ × ℝ := fun x => ((x.1 : ℝ), x.2)
      have hc : Continuous f :=
        (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
      exact (hrsm i j x.1 (hsub x.1.property) x.2).continuousAt.comp_of_eq
        (f := f) hc.continuousAt rfl
    have hG : Continuous (fun x : Icc (0 : ℝ) (1 / 8) × ℝ => (g x.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (hgc.comp continuous_snd)
    have hP' : Continuous (fun x : Icc (0 : ℝ) (1 / 8) × ℝ =>
        (↑((x.1 : ℝ) * (oscillatorAlpha p * P x.2)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_const.mul (hPc.comp continuous_snd)))
    have h := (hG.mul (hR' 0)).add (hP'.mul (hR' 1))
    exact h.congr (fun x => by
      simp only [r, oscillatorLowDisplacementRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, R, Pi.add_apply, Pi.mul_apply])
  refine ⟨hrper, hrow, ?_⟩
  have hpband : ContinuousOn (fun u => (∫ s in 0..T, ‖r (s, u) 0‖ ^ 2) / T)
      (Icc (0 : ℝ) (1 / 8)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont := (hrow 0).norm.pow 2
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 T).div_const T
  have hβband : ContinuousOn (deriv β) (Icc (0 : ℝ) (1 / 8)) :=
    (hβ.continuousOn_deriv_of_isOpen hU (by simp)).mono hsub
  have hclosed := (show EqOn _ _ J from hmean).of_subset_closure hpband hβband
    Ioo_subset_Icc_self (by
      rw [show closure J = Icc (0 : ℝ) (1 / 8) from closure_Ioo (by norm_num)])
  intro k hk j
  fin_cases j
  · exact hclosed hk
  · change (∫ θ in 0..T, ‖r (θ, k) 1‖ ^ 2) / T = deriv β k
    simpa only [r, low_displacement_column_conj, Complex.norm_conj] using hclosed hk

open scoped SchwartzMap FourierTransform

/-- After commuting the dispersion with the carrier projection, its action
on the actual projected displacement is the regular row in the two carrier
amplitudes, with the single dispersion commutator displayed explicitly. -/
theorem unitaryAngularFourier_low_displacement_dispersion {p : ℕ} {P g H θ χ : ℝ → ℝ}
    {b : Fin 3 → ScalarCoordinates 3 → ℝ} {c δ a : ℝ} {w : ScalarCoordinates 3 → ℂ}
    {U V wₛ : 𝓢(Space, ℂ)} {ν : Measure Space} {q : Space → Space → ℂ}
    (hp : 1 < p) (ho : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (hH : ∀ t, H t ≠ 0) (hHc : Continuous H)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwₛ : (wₛ : Space → ℂ) = w ∘ scalarSliceMap a)
    (hU : ∀ ξ, 𝓕 U ξ = adjointLowFourier χ H
      (fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1) (a, ξ))
    (hV : ∀ ξ, 𝓕 V ξ = adjointLowFourier χ H
      (fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2) (a, ξ))
    (x : Space)
    (hi : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      unitaryAngularFourier wₛ (x - z)) ν)
    (hiU : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      unitaryAngularFourier U (x - z)) ν)
    (hiV : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      unitaryAngularFourier V (x - z)) ν) :
    (carrierP χ (H a) x : ℂ) * weylFourierOp ν q (unitaryAngularFourier wₛ) x =
      (g (θ a) : ℂ) * weylFourierOp ν q (unitaryAngularFourier U) x +
        (↑(oscillatorAlpha p * P (θ a)) : ℂ) *
          ((H a : ℂ) * weylFourierOp ν q (unitaryAngularFourier V) x) -
        lowCarrierCommutator ν (H a) χ q (unitaryAngularFourier wₛ) x := by
  have hr y := unitaryAngularFourier_low_carrier_reconstruction (θ := θ)
    hp ho hP hg h₀ hH hHc hb hw hwc hwₛ hU hV y
  have hr' y : (carrierP χ (H a) y : ℂ) * unitaryAngularFourier wₛ y =
      (g (θ a) : ℂ) * unitaryAngularFourier U y +
        (↑(H a * (oscillatorAlpha p * P (θ a))) : ℂ) * unitaryAngularFourier V y := by
    rw [← hr]
    simp only [unitaryAngularFourier, FourierTransform.fourier_add, FourierTransform.fourier_smul,
      map_add, smul_add, add_apply, smul_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, Complex.real_smul]
    ring
  have hiχ : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (H a) (x - z) : ℂ) * unitaryAngularFourier wₛ (x - z))) ν := by
    simp_rw [hr', mul_add, mul_left_comm (q _ _)]
    exact (hiU.const_mul _).add (hiV.const_mul _)
  have he := integral_high_cutoff_commutator_eq (H a) χ (fun _ ↦ 1) q
    (unitaryAngularFourier wₛ) x hi hiχ
  change lowCarrierCommutator ν (H a) χ q (unitaryAngularFourier wₛ) x = _ at he
  rw [show (carrierP (fun _ ↦ 1) (H a) x : ℂ) = 1 by simp [carrierP], one_mul] at he
  rw [he]
  have hop : weylFourierOp ν q
      (fun y ↦ (carrierP χ (H a) y : ℂ) * unitaryAngularFourier wₛ y) x =
      (g (θ a) : ℂ) * weylFourierOp ν q (unitaryAngularFourier U) x +
        (↑(H a * (oscillatorAlpha p * P (θ a))) : ℂ) *
          weylFourierOp ν q (unitaryAngularFourier V) x := by
    simp only [weylFourierOp, hr', mul_add, mul_left_comm (q _ _)]
    rw [integral_add (hiU.const_mul _) (hiV.const_mul _), integral_const_mul, integral_const_mul]
  rw [hop]
  push_cast
  ring

/-- A low Weyl test suppresses the complementary high Fourier projection
by one power of the scale. The separation is between the test midpoint
and the output frequency, with a fixed margin above the test support. -/
theorem memLp_low_displacement_high_output {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν]
    {q : ℝ × Space × Space → ℂ} {u ℓ : ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℝ → ℝ} {a b h : ℝ} (hab : a < b) (hh : 0 ≤ h)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ h)
    (hℓ : ∀ t x, ℓ (t, x) ≠ 0 → b ≤ H t * japaneseBracket x)
    (hs : ∀ t z η, q (t, z, η) ≠ 0 → H t * japaneseBracket η ≤ a)
    (hℓm : Measurable ℓ) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume))
    (hℓb : ∀ t x, ‖ℓ (t, x)‖ ≤ 1) (hA₀ : ∀ z, 0 ≤ A z)
    (hA : ∀ t z η, ‖q (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    let F := fun x ↦ ℓ x * timeWeylShiftIntegral ν q u x
    MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤
        (h / (2 * (b - a)) * ∫ z, A z * ‖z‖ ∂ν) * lpNorm u 2 (τ.prod volume) := by
  have h := memLp_low_weyl_separated_cutoff (lam := fun _ x ↦ -japaneseBracket x)
    (neg_lt_neg hab) hh hH (fun _ ↦ lipschitzWith_japaneseBracket.neg)
    (fun t x hx ↦ by rw [mul_neg]; exact neg_le_neg (hℓ t x hx))
    (fun t z η hq ↦ by rw [mul_neg]; exact neg_le_neg (hs t z η hq))
    hℓm hqm hum hu hℓb hA₀ hA hAm hi
  simpa only [neg_sub_neg] using h

/-- The Gram symbol of the displacement row contributes precisely the two
weighted slow marginals when the diagonal harmonics and the cross harmonics
have their transport limits. The coefficient assumption describes the
continuous circle representation of the row. -/
theorem integral_low_displacement_weighted_diagonals {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ × ℝ → Fin 2 → ℂ} {β : ℝ → ℝ} {κ : X → ℝ}
    (hκ : Measurable κ)
    (R : Fin 2 → C(X × AddCircle T, ℂ))
    (hR : ∀ j x (s : ℝ), R j (x, (s : AddCircle T)) = r (s, κ x) j)
    (hmeans : ∀ x j, (∫ s in 0..T, ‖r (s, κ x) j‖ ^ 2) / T = deriv β (κ x))
    (μ₀ μ₁ : Measure (X × AddCircle T)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (F₀₁ F₁₀ : C(X × AddCircle T, ℂ) →L[ℂ] ℂ)
    (hμ₀ : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ x, circleModeTest q n x ∂μ₀) = 0)
    (hμ₁ : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ x, circleModeTest q n x ∂μ₁) = 0)
    (h₀₁ : ∀ (q : C(X, ℂ)) (n : ℤ), F₀₁ (circleModeTest q n) = 0)
    (h₁₀ : ∀ (q : C(X, ℂ)) (n : ℤ), F₁₀ (circleModeTest q n) = 0)
    (q : C(X, ℂ)) :
    let Q := q.comp (ContinuousMap.fst : C(X × AddCircle T, X))
    let μᵢ (μ : Measure (X × AddCircle T)) :=
      lowTransportMeasure (μ.map Prod.fst) (deriv β ∘ κ)
    (∫ x, (Q * (star (R 0) * R 0)) x ∂μ₀) + (∫ x, (Q * (star (R 1) * R 1)) x ∂μ₁) +
      F₀₁ (Q * (star (R 0) * R 1)) + F₁₀ (Q * (star (R 1) * R 0)) =
      (∫ x, q x ∂μᵢ μ₀) + (∫ x, q x ∂μᵢ μ₁) := by
  intro Q μᵢ
  have havg (j : Fin 2) (x : X) : circleAverage (star (R j) * R j) x = ↑(deriv β (κ x)) := by
    rw [circleAverage_apply, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage T 0, zero_add]
    simp only [mul_apply, ContinuousMap.star_apply, hR,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hi : IntervalIntegrable (fun s => ‖r (s, κ x) j‖ ^ 2) volume 0 T := by
      simp_rw [← hR j x]
      exact (((R j).continuous.comp (continuous_const.prodMk
        (AddCircle.continuous_mk' T))).norm.pow 2).intervalIntegrable 0 T
    have he := Complex.ofRealCLM.intervalIntegral_comp_comm hi
    simp only [Complex.ofRealCLM_apply] at he
    rw [he, Complex.real_smul, ← Complex.ofReal_mul, ← div_eq_inv_mul, hmeans x j]
  have hn x : 0 ≤ deriv β (κ x) := by
    rw [← hmeans x 0]
    exact div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
      fun _ _ => sq_nonneg _) (mul_nonneg two_pos.le Real.pi_pos.le)
  have hdiag j (μ : Measure (X × AddCircle T)) [IsFiniteMeasure μ]
      (hm : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ x, circleModeTest q n x ∂μ) = 0) :
      (∫ x, (Q * (star (R j) * R j)) x ∂μ) = ∫ x, q x ∂μᵢ μ := by
    rw [show (∫ x, (Q * (star (R j) * R j)) x ∂μ) =
      ∫ x, q x * circleAverage (star (R j) * R j) x ∂μ.map Prod.fst from
        integral_low_weyl_periodic_diagonal μ hm q (star (R j) * R j)]
    change _ = ∫ x, q x ∂(μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (deriv β (κ x)))
    rw [integral_withDensity_eq_integral_toReal_smul
        (μ := μ.map Prod.fst) (f := fun x : X => ENNReal.ofReal (deriv β (κ x)))
        (((measurable_deriv β).comp hκ).ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x : X => q x)]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change q x * circleAverage (star (R j) * R j) x =
        (ENNReal.ofReal (deriv β (κ x))).toReal • q x
      rw [havg, ENNReal.toReal_ofReal (hn x), Complex.real_smul, mul_comm]
  rw [hdiag 0 μ₀ hμ₀, hdiag 1 μ₁ hμ₁, circle_functional_eq_zero F₀₁ h₀₁,
    circle_functional_eq_zero F₁₀ h₁₀]
  simp

/-- Multiplying the regular displacement row by the cutoff inverse frame
recovers the cutoff carrier row, also at zero magnitude. -/
theorem oscillator_low_displacement_mul_frame_symbol {p : ℕ} {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g)
    (χ : ℝ → ℝ) (θ H : ℝ) (lam : Space → Space → ℝ) (y ξ : Space)
    (hdet : (oscillatorRegularHillFrame p hP hg (θ, H * lam y ξ)).det ≠ 0) :
    oscillatorLowDisplacementRow p hP hg (θ, H * lam y ξ) ᵥ*
      oscillatorLowWeylFrameSymbol p hP hg χ θ H lam y ξ =
      χ (H * lam y ξ) •
        ![(g θ : ℂ), (↑((H * lam y ξ) * (oscillatorAlpha p * P θ)) : ℂ)] := by
  rw [oscillatorLowDisplacementRow, oscillatorLowWeylFrameSymbol, Matrix.vecMul_smul,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.vecMul_one]

/-- The two order-zero compositions of a Weyl test with the quantized
displacement row may be replaced by their midpoint products in a bounded
pairing. The two amplitudes of the row act on the corresponding signed
fields. -/
theorem tendsto_low_displacement_row_comp_pairing {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : Measure ℝ} [SFinite τ]
    {q : ℕ → ℝ → Space → Space → ℂ}
    {f : Fin 2 → ℕ → ℝ → Space → Space → ℂ}
    {u : Fin 2 → ℕ → ℝ × Space → ℂ} {v : ℕ → ℝ × Space → ℂ}
    {A : Fin 2 → Space × Space → ℝ} {M : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ j n t, WeylAmplitudeBounds (f j n t) 0)
    (hu : ∀ j n, Measurable (u j n))
    (hu₂ : ∀ j, free_of_bounded_frequencies (τ.prod volume) (u j))
    (huBound : ∀ j n t, ∃ D, ∀ x, ‖u j n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume)) (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (he : ∀ j n, Measurable (Function.uncurry
      (fun t ↦ Function.uncurry (metricFactorErrorAmplitude (q n t) (f j n t)))))
    (hA : ∀ j, Measurable (A j)) (hA₀ : ∀ j z, 0 ≤ A j z)
    (hi : ∀ j, Integrable (fun z ↦ A j z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ j n, ∀ᵐ t ∂τ, ∀ z, (hq n t).C₀ * (hf j n t).C₁ *
        (2 * japaneseBracket z.1) * ‖z.1‖ +
        (hq n t).C₁ * (hf j n t).C₀ * (2 * japaneseBracket z.2) * ‖z.2‖ ≤ A j z) :
    let F j n := fun x : ℝ × Space ↦
      weylFourierOp μ (q n x.1) (weylFourierOp ν (f j n x.1) (fun y ↦ u j n (x.1, y))) x.2
    let G j n := fun x : ℝ × Space ↦ weylPairIntegral μ ν
      (fun z y ↦ q n x.1 z.1 y * f j n x.1 z.2 y) (fun y ↦ u j n (x.1, y)) x.2
    (∀ j n, MemLp (F j n) 2 (τ.prod volume)) →
    Tendsto (fun n ↦ ∑ j : Fin 2,
      ((∫ x, F j n x * star (v n x) ∂(τ.prod volume)) -
        (∫ x, G j n x * star (v n x) ∂(τ.prod volume)))) atTop (𝓝 0) := by
  intro F G hF
  have hpair (j : Fin 2) :
      Tendsto (fun n ↦ (∫ x, F j n x * star (v n x) ∂(τ.prod volume)) -
        (∫ x, G j n x * star (v n x) ∂(τ.prod volume))) atTop (𝓝 0) :=
    tendsto_low_middle_weyl_comp_pairing hq (hf j) (hu j) (hu₂ j) (huBound j)
      hv hM (he j) (hA j) (hA₀ j) (hi j) (hb j) (hF j)
  simpa only [Fin.sum_univ_two, add_zero] using (hpair 0).add (hpair 1)

/-- The periodic displacement row on the closed band has continuous
coefficients on the slow space times the angle circle, with circle averages
given by the actual Bloch phase derivative. -/
theorem exists_oscillator_low_displacement_circle :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hg θ).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      let r := oscillatorLowDisplacementRow p hPc hgc
      ∀ {X : Type} [TopologicalSpace X] (k : C(X, Icc (0 : ℝ) (1 / 8))),
        ∃ R : Fin 2 → C(X × AddCircle T, ℂ),
          (∀ j x (s : ℝ), R j (x, (s : AddCircle T)) = r (s, k x) j) ∧
          ∀ x j, (∫ s in 0..T, ‖r (s, k x) j‖ ^ 2) / T = deriv β (k x) := by
  obtain ⟨p₀, h⟩ := exists_oscillator_low_displacement_mean
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc β r X _ k
  obtain ⟨hper, hcont, hmean⟩ := h hp ho hP hg h₀ heven hanti
  let f (j : Fin 2) (x : X × AddCircle T) : ℂ :=
    ((hper (k x.1) (k x.1).property).comp (fun z : Fin 2 → ℂ => z j)).lift x.2
  let π : X × ℝ → X × AddCircle T := Prod.map id ((↑) : ℝ → AddCircle T)
  have hπ : IsOpenQuotientMap π :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have hf j : Continuous (f j) := by
    rw [← hπ.continuous_comp_iff]
    change Continuous (fun x : X × ℝ => r (x.2, k x.1) j)
    exact (hcont j).comp ((k.continuous.comp continuous_fst).prodMk continuous_snd)
  exact ⟨fun j => ⟨f j, hf j⟩, fun _ _ _ => rfl, fun x j => hmean (k x) (k x).property j⟩

/-- The cutoff displacement row has the same radian shift measure as the
inverse frame, with an atom for the spatially constant exterior. -/
@[expose] noncomputable def lowDisplacementWeylAmplitude (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ) (θ H : ℝ)
    (lam : Space → Space → ℝ) (ext : Space → ℝ) (i : Fin 2) : Space → Space → ℂ :=
  let R k := (χ k : ℂ) * oscillatorLowDisplacementRow p hP hg (θ, k) i
  highSignedShiftAmplitude (fun ξ => R (H * ext ξ))
    (fun y ξ => R (H * lam y ξ) - R (H * ext ξ))

/-- Synthesis of the displacement amplitude recovers the cutoff regular
row with its exterior part included. -/
theorem weylShiftSymbol_lowDisplacementWeylAmplitude (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ) (θ H : ℝ)
    (lam : Space → Space → ℝ) (ext : Space → ℝ) (i : Fin 2) (y ξ : Space) :
    let R k := (χ k : ℂ) * oscillatorLowDisplacementRow p hP hg (θ, k) i
    ContDiff ℝ 8 (fun y => R (H * lam y ξ) - R (H * ext ξ)) →
    HasCompactSupport (fun y => R (H * lam y ξ) - R (H * ext ξ)) →
    Integrable (fun z => lowDisplacementWeylAmplitude p hP hg χ θ H lam ext i z ξ)
      highSignedShiftMeasure ∧
    weylShiftSymbol highSignedShiftMeasure
      (lowDisplacementWeylAmplitude p hP hg χ θ H lam ext i) y ξ = R (H * lam y ξ) := by
  intro R hR hs
  obtain ⟨hi, he⟩ := weylShiftSymbol_highSignedShiftAmplitude
    (a := fun y ξ => R (H * lam y ξ) - R (H * ext ξ)) (fun ξ => R (H * ext ξ)) y ξ hR hs
  exact ⟨hi, he.trans (add_sub_cancel _ _)⟩

/-- In the midpoint kernel of the dispersion commutator, the cutoff increment
contributes one power of the scale and one shift moment. -/
theorem norm_low_displacement_commutator_kernel {q : Space → Space → ℂ}
    {A : Space → ℝ} {χ : ℝ → ℝ} {H : ℝ} {L : NNReal}
    (hH : 0 ≤ H) (hχ : LipschitzWith L χ)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z * japaneseBracket ξ)
    (v : Space → ℂ) (x z : Space) :
    ‖highCutoffCommutatorKernel H χ (fun _ => 1) q v x z‖ ≤
      H * ((L : ℝ) * A z * (2 * japaneseBracket z) * ‖z‖) *
        (japaneseBracket (x - z) * ‖v (x - z)‖) := by
  have hdiff := hχ.dist_le_mul (H * japaneseBracket (x - z)) (H * japaneseBracket x)
  have hz := lipschitzWith_japaneseBracket.dist_le_mul (x - z) x
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hz
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hH] at hdiff
  have hδ : |carrierP χ H (x - z) - carrierP χ H x| ≤ (L : ℝ) * (H * ‖z‖) :=
    hdiff.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hH) L.coe_nonneg)
  have hA₀ : 0 ≤ A z := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq z x)) (japaneseBracket_pos x)
  have hm : japaneseBracket (x - (1 / 2 : ℝ) • z) ≤
      (2 * japaneseBracket z) * japaneseBracket (x - z) := by
    have h := japaneseBracket_add_smul_rpow_le (x - z) z
      (s := (1 / 2 : ℝ)) (by norm_num) 1
    simp only [abs_one, Real.rpow_one] at h
    convert h using 1
    · congr 1
      module
  rw [highCutoffCommutatorKernel]
  simp only [carrierP, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    _ ≤ (A z * ((2 * japaneseBracket z) * japaneseBracket (x - z))) *
        ((L : ℝ) * (H * ‖z‖)) * ‖v (x - z)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ((hq _ _).trans (mul_le_mul_of_nonneg_left hm hA₀)) hδ
          (abs_nonneg _) (mul_nonneg hA₀ (mul_nonneg
            (mul_nonneg two_pos.le (japaneseBracket_pos z).le) (japaneseBracket_pos (x - z)).le))) (norm_nonneg _)
    _ = _ := by ring

/-- The actual oscillator displacement Gram row integrates to the sum of
the two derivative-weighted slow diagonal measures. The slow magnitude
takes values in the closed low band. -/
theorem exists_oscillator_low_displacement_weighted_pairing :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hg θ).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      let r := oscillatorLowDisplacementRow p hPc hgc
      ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [MeasurableSpace X] [BorelSpace X] (k : C(X, Icc (0 : ℝ) (1 / 8))),
        ∃ R : Fin 2 → C(X × AddCircle T, ℂ),
          (∀ j x (s : ℝ), R j (x, (s : AddCircle T)) = r (s, k x) j) ∧
          ∀ (μ₀ μ₁ : Measure (X × AddCircle T)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
            (F₀₁ F₁₀ : C(X × AddCircle T, ℂ) →L[ℂ] ℂ),
            (∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ x, circleModeTest q n x ∂μ₀) = 0) →
            (∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ x, circleModeTest q n x ∂μ₁) = 0) →
            (∀ (q : C(X, ℂ)) (n : ℤ), F₀₁ (circleModeTest q n) = 0) →
            (∀ (q : C(X, ℂ)) (n : ℤ), F₁₀ (circleModeTest q n) = 0) →
            ∀ q : C(X, ℂ),
              let Q := q.comp (ContinuousMap.fst : C(X × AddCircle T, X))
              let μᵢ (μ : Measure (X × AddCircle T)) :=
                lowTransportMeasure (μ.map Prod.fst) (fun x => deriv β (k x))
              (∫ x, (Q * (star (R 0) * R 0)) x ∂μ₀) +
                (∫ x, (Q * (star (R 1) * R 1)) x ∂μ₁) +
                F₀₁ (Q * (star (R 0) * R 1)) + F₁₀ (Q * (star (R 1) * R 0)) =
                (∫ x, q x ∂μᵢ μ₀) + (∫ x, q x ∂μᵢ μ₁) := by
  obtain ⟨p₀, h⟩ := exists_oscillator_low_displacement_circle
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc β r X _ _ _ _ _ k
  obtain ⟨R, hR, hmean⟩ := h hp ho hP hg h₀ heven hanti k
  refine ⟨R, hR, ?_⟩
  intro μ₀ μ₁ _ _ F₀₁ F₁₀ hμ₀ hμ₁ h₀₁ h₁₀ q
  exact integral_low_displacement_weighted_diagonals
    (continuous_subtypeVal.comp k.continuous).measurable
    R hR hmean μ₀ μ₁ F₀₁ F₁₀ hμ₀ hμ₁ h₀₁ h₁₀ q

/-- The dispersion commutator with the carrier projection vanishes in
joint (L^2) on a sequence with bounded displacement energy. -/
theorem tendsto_lpNorm_low_displacement_commutator {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {w : ℕ → ℝ × Space → ℂ}
    {H : ℕ → ℝ → ℝ} {h : ℕ → ℝ} {A : Space → ℝ} {M : ℝ}
    {χ : ℝ → ℝ} {L : NNReal} (hχ : LipschitzWith L χ)
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n) (hHm : ∀ n, Measurable (H n))
    (hlim : Tendsto h atTop (𝓝 0))
    (hq : ∀ n, Measurable (q n)) (hw : ∀ n, Measurable (w n))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ (L : ℝ) * A z * (2 * japaneseBracket z) * ‖z‖) ν)
    (hb : ∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ A z * japaneseBracket ξ)
    (hw₂ : ∀ n, MemLp (spatialFourierWeight 1 (w n)) 2 (τ.prod volume))
    (hwM : ∀ n, lpNorm (spatialFourierWeight 1 (w n)) 2 (τ.prod volume) ≤ M) :
    let C n := fun x : ℝ × Space ↦ lowCarrierCommutator ν (H n x.1) χ
      (fun z ξ ↦ q n (x.1, z, ξ)) (fun ξ ↦ w n (x.1, ξ)) x.2
    (∀ n, MemLp (C n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (C n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro C
  let A' z := (L : ℝ) * A z * (2 * japaneseBracket z) * ‖z‖
  have hA' : Measurable A' :=
    (((hA.const_mul _).mul (lipschitzWith_japaneseBracket.continuous.measurable.const_mul _)).mul
      continuous_norm.measurable)
  have hB₀ z : 0 ≤ A' z := by
    dsimp only [A']
    exact mul_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg (hA₀ z))
      (mul_nonneg two_pos.le (japaneseBracket_pos z).le)) (norm_nonneg z)
  have hh n : 0 ≤ h n := (hH n 0).1.trans (hH n 0).2
  have hbound n : MemLp (C n) 2 (τ.prod volume) ∧ lpNorm (C n) 2 (τ.prod volume) ≤
      (h n * ∫ z, A' z ∂ν) * lpNorm (spatialFourierWeight 1 (w n)) 2 (τ.prod volume) := by
    let K (x : ℝ × Space) (z : Space) :=
      highCutoffCommutatorKernel (H n x.1) χ (fun _ => 1)
        (fun z ξ => q n (x.1, z, ξ)) (fun ξ => w n (x.1, ξ)) x.2 z
    have hKm : Measurable (Function.uncurry K) := by
      have hJ : Measurable (japaneseBracket : Space → ℝ) :=
        lipschitzWith_japaneseBracket.continuous.measurable
      have hχm := hχ.continuous.measurable
      have hζ : Measurable (fun p : (ℝ × Space) × Space => p.1.2 - p.2) :=
        measurable_fst.snd.sub measurable_snd
      have hη : Measurable (fun p : (ℝ × Space) × Space => p.1.2 - (1 / 2 : ℝ) • p.2) :=
        measurable_fst.snd.sub (measurable_snd.fun_const_smul _)
      have htime := (hHm n).comp (measurable_fst.fst :
        Measurable (fun p : (ℝ × Space) × Space => p.1.1))
      simp only [K, highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
      exact (((hq n).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk hη))).mul
        (Complex.continuous_ofReal.measurable.comp
          ((hχm.comp (htime.mul (hJ.comp hζ))).sub
            (hχm.comp (htime.mul (hJ.comp measurable_fst.snd)))))).mul
        ((hw n).comp (measurable_fst.fst.prodMk hζ))
    have hCm : Measurable (C n) := hKm.stronglyMeasurable.integral_prod_right'.measurable
    have hA'i : 0 ≤ ∫ z, A' z ∂ν := integral_nonneg hB₀
    apply spacetime_memLp_two_of_slice_bound (mul_nonneg (hh n) hA'i) (hw₂ n)
      hCm.aestronglyMeasurable
    refine .of_forall fun t ht => ?_
    have hm' : Measurable (Function.uncurry (fun x z => K (t, x) z)) :=
      hKm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hw' : Measurable (fun x => spatialFourierWeight 1 (w n) (t, x)) := by
      simp only [spatialFourierWeight, Real.rpow_one]
      exact lipschitzWith_japaneseBracket.continuous.measurable.smul
        ((hw n).comp (measurable_const.prodMk measurable_id))
    have hdom (x z : Space) : ‖K (t, x) z‖ ≤
        (h n * A' z) * ‖spatialFourierWeight 1 (w n) (t, x - z)‖ := by
      have hK := norm_low_displacement_commutator_kernel (hH n t).1 hχ (hb n t)
        (fun ξ => w n (t, ξ)) x z
      refine hK.trans ?_
      rw [spatialFourierWeight, Real.rpow_one, norm_smul,
        Real.norm_of_nonneg (japaneseBracket_pos _).le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hH n t).2 (hB₀ z))
        (mul_nonneg (japaneseBracket_pos _).le (norm_nonneg _))
    obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift (s := id) (σ := ν)
      measurable_id hm' (hA'.const_mul _) (hi.const_mul (h n))
      (fun z => mul_nonneg (hh n) (hB₀ z)) hw' ht hdom
    simpa only [C, K, lowCarrierCommutator, integral_const_mul] using And.intro hm hn
  refine ⟨fun n => (hbound n).1, ?_⟩
  refine squeeze_zero (g := fun n ↦ (h n * ∫ z, A' z ∂ν) * M) (fun _ => lpNorm_nonneg)
    (fun n => (hbound n).2.trans
      (mul_le_mul_of_nonneg_left (hwM n) (mul_nonneg (hh n) (integral_nonneg hB₀)))) ?_
  simpa only [zero_mul] using (hlim.mul_const (∫ z, A' z ∂ν)).mul_const M

/-- On the common plateau, the composed midpoint symbols of the quantized
displacement row and the signed frame give precisely the original carrier
row. The statement uses the amplitudes of the signed Weyl field. -/
theorem weyl_pair_shift_symbol_low_displacement_recovery {p : ℕ} {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ χ' : ℝ → ℝ) (θ H : ℝ)
    (lam : Space → Space → ℝ) (ext : Space → ℝ) (j : Fin 2) (y ξ : Space) :
    let k := H * lam y ξ
    let R i k := (χ' k : ℂ) * oscillatorLowDisplacementRow p hP hg (θ, k) i
    let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
    χ k = 1 → χ' k = 1 →
    (oscillatorRegularHillFrame p hP hg (θ, k)).det ≠ 0 →
    (∀ i, ContDiff ℝ 8 (fun y => R i (H * lam y ξ) - R i (H * ext ξ))) →
    (∀ i, HasCompactSupport (fun y => R i (H * lam y ξ) - R i (H * ext ξ))) →
    (∀ i, ContDiff ℝ 8 (fun y => Q lam y ξ i j - Q (fun _ => ext) 0 ξ i j)) →
    (∀ i, HasCompactSupport (fun y => Q lam y ξ i j - Q (fun _ => ext) 0 ξ i j)) →
    (∑ i : Fin 2, weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (fun z η => lowDisplacementWeylAmplitude p hP hg χ' θ H lam ext i z.1 η *
        lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j z.2 η) y ξ) =
      ![(g θ : ℂ), (↑(k * (oscillatorAlpha p * P θ)) : ℂ)] j := by
  intro k R Q hχ hχ' hdet hR hRs hQ hQs
  have h (i : Fin 2) : weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (fun z η => lowDisplacementWeylAmplitude p hP hg χ' θ H lam ext i z.1 η *
        lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j z.2 η) y ξ =
      oscillatorLowDisplacementRow p hP hg (θ, k) i * Q lam y ξ i j := by
    rw [weyl_pair_shift_symbol_mul,
      (weylShiftSymbol_lowDisplacementWeylAmplitude p hP hg χ' θ H lam ext i y ξ (hR i) (hRs i)).2,
      (weylShiftSymbol_lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j y ξ (hQ i) (hQs i)).2]
    change ((χ' k : ℂ) * _) * _ = _
    rw [hχ', Complex.ofReal_one, one_mul]
  simp_rw [h]
  change (oscillatorLowDisplacementRow p hP hg (θ, k) ᵥ* Q lam y ξ) j = _
  rw [show Q lam y ξ = oscillatorLowWeylFrameSymbol p hP hg χ θ H lam y ξ from rfl,
    oscillator_low_displacement_mul_frame_symbol hP hg χ θ H lam y ξ hdet]
  change (χ k • (![(g θ : ℂ), (↑(k * (oscillatorAlpha p * P θ)) : ℂ)] : Fin 2 → ℂ)) j = _
  rw [hχ, one_smul]

/-- The part of a tested displacement pairing above the carrier plateau
vanishes. This estimate only needs an upper bound on the support of the
midpoint test and a fixed margin to the high projection. -/
theorem tendsto_low_displacement_high_output_pairing {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν] {q : ℕ → ℝ × Space × Space → ℂ}
    {u v : ℕ → ℝ × Space → ℂ} {A : Space → ℝ} {H : ℕ → ℝ → ℝ} {h : ℕ → ℝ}
    {a b M N : ℝ} {χ : ℝ → ℝ}
    (hab : a < b) (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0))
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n) (hHm : ∀ n, Measurable (H n))
    (hχ : Continuous χ) (hχb : ∀ s, χ s ∈ Icc (0 : ℝ) 1)
    (hχ₁ : ∀ s ≤ b, χ s = 1)
    (hs : ∀ n t z ξ, q n (t, z, ξ) ≠ 0 → H n t * japaneseBracket ξ ≤ a)
    (hq : ∀ n, Measurable (q n)) (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume)) (huM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume)) (hvN : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ N)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    Tendsto (fun n ↦ ∫ x, (1 - (carrierP χ (H n x.1) x.2 : ℂ)) *
      timeWeylShiftIntegral ν (q n) (u n) x * star (v n x) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let ℓ n (x : ℝ × Space) : ℂ := 1 - (carrierP χ (H n x.1) x.2 : ℂ)
  let F n x := ℓ n x * timeWeylShiftIntegral ν (q n) (u n) x
  have hℓ n t x (hx : ℓ n (t, x) ≠ 0) : b ≤ H n t * japaneseBracket x := by
    by_contra! hbad
    exact hx (by simp only [ℓ, carrierP, hχ₁ _ hbad.le, Complex.ofReal_one, sub_self])
  have hℓm n : Measurable (ℓ n) := measurable_const.sub
    (Complex.continuous_ofReal.measurable.comp (hχ.measurable.comp
      (((hHm n).comp measurable_fst).mul
        (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))))
  have hℓb n t x : ‖ℓ n (t, x)‖ ≤ 1 := by
    have hx := hχb (H n t * japaneseBracket x)
    simp only [ℓ, carrierP, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2), sub_le_self _ hx.1]
  have hF n := memLp_low_displacement_high_output hab (hh n) (hH n) (hℓ n) (hs n)
    (hℓm n) (hq n) (hu n) (hu₂ n) (hℓb n) hA₀ (hA n) hAm hi
  have hFn : Tendsto (fun n ↦ lpNorm (F n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    have hi₀ : 0 ≤ ∫ z, A z * ‖z‖ ∂ν := integral_nonneg (fun z ↦ mul_nonneg (hA₀ z) (norm_nonneg z))
    refine squeeze_zero (g := fun n ↦ (h n / (2 * (b - a)) * ∫ z, A z * ‖z‖ ∂ν) * M)
      (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hF n).2.trans (mul_le_mul_of_nonneg_left
        (huM n) (mul_nonneg (div_nonneg (hh n) (mul_nonneg two_pos.le (sub_pos.mpr hab).le)) hi₀))) ?_
    simpa only [zero_div, zero_mul] using
      (((hlim.div_const (2 * (b - a))).mul_const (∫ z, A z * ‖z‖ ∂ν)).mul_const M)
  have h := tendsto_integral_low_weyl_remainder_of_lpNorm (R := F) (W := fun _ _ ↦ 1)
    (fun n ↦ (hF n).1) hv hvN (fun _ _ ↦ norm_one) hFn
  simpa only [F, ℓ, one_mul] using h

end NLW
