module

public import NLW.Acoustic.VanishCloseGapExtractionFailure

import all NLW.Acoustic.VanishCloseGapExtraction
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen covariance from the finite-scale pairing

Lemma 8.9 and (8.24). The pairing of the frozen symbol `Q_θ + A^* Q + Q A` with the actual pair of
fields converges, on the extended extraction, to the integral of (8.24).

The magnitude slot of the carrier records `H √(1 + ⟨ξ, B ξ⟩)` for a comparison
metric `B` chosen before the trial, in the Fourier variable `ξ` for which the
physical covector is `2 π ξ`. The frequency in the generator `A` is the length of
the physical covector in the frozen graph metric. It is therefore a multiple `f`
of the slot, with `f` a function of phase, position and direction. This function
and the normalization `r` of the first field have only finite regularity, so the
finite-scale statement is made for smooth approximations of the two.

* `vanishCloseGapSymbol`: the frozen symbol of a slow weight times a periodic
  profile, at frequency `f k` and normalized by `diag (r, 1)`.
* `VanishCloseGapPrelimitCovariance`: at finite scale the pairings of the frozen symbols are
  eventually small. Lemmas 8.8 and 8.9 give this only when the cutoff is identically one on the test
  region; the predicate asks it at all positive slots and is a hypothesis. For a fixed cutoff pair
  the corresponding restricted output is `VanishClosePositiveSlotCovariance`
  (`VanishClosePositiveSlots`).
* `VanishCloseGapFastExtraction.integral_symbol_eq_zero`: passage to the limit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Lemma 8.9: the operator `R_θ + A^* R + R A` at frequency `k` and fast angle `t`, normalized by
`diag (r, 1)`. -/
@[expose] def vanishCloseGapMatrix (V : C(ℝ, ℝ)) (R : ℝ → CMat) (r k : ℝ) (t : Circle) : CMat :=
  vanishCloseGapRoot r * covarianceOperator (complexScaledHillGenerator k (V (Complex.arg t)))
    (R (Complex.arg t)) (deriv R (Complex.arg t)) * vanishCloseGapRoot r

/-- The frozen symbol for the test `φ R`, at frequency `f` times the magnitude slot. -/
@[expose] def vanishCloseGapSymbol (V : C(ℝ, ℝ)) (f r φ : WeylTestAmbient → ℝ) (R : ℝ → CMat)
    (z : FastWeylTestAmbient) : CMat :=
  φ z.2 • vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2) z.1

/-- Lemma 8.9: at the level of the sequence, the Weyl pairings of the frozen symbols with the pair
`(Z, Y)` are eventually small, for smooth approximations `g`, `s` of the frequency factor `f` and of
the normalization `r`. This is asked for tests at all positive magnitude slots. The paper's Lemma
8.8 supplies it only if the cutoff is identically one on the test region; for a fixed cutoff pair
use `VanishClosePositiveSlotCovariance`. -/
@[expose] def VanishCloseGapPrelimitCovariance (V : C(ℝ, ℝ)) {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (Z Y : ℕ → ST → ℂ) (f r : (Carrier outer) → ℝ) : Prop :=
  ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), 0 < a → b < 1 → ContDiff ℝ ∞ φ →
    (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R → Periodic R (2 * Real.pi) →
    (∀ t, (R t).IsHermitian) → ∀ ε > (0 : ℝ), ∃ g s : WeylTestAmbient → ℝ,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ s ∧ (∀ x, 0 < g x) ∧
      (∀ x : Carrier outer, |g x - f x| ≤ ε ∧ |s x - r x| ≤ ε) ∧
      ∀ᶠ n in atTop, |evaluatedFastWeylMatrixPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseGapSymbol V g s φ R)
        (θ n) (phase n) (H n) (fun a ↦ max 1 (Real.log (1 / H n a))) (Z n) (Y n)| ≤ ε

section Separated

/-- Products of a continuous function of the fast angle and a smooth slow function. -/
private def vanishCloseGapSeparated : Submonoid (FastWeylTestAmbient → ℂ) where
  carrier := {q | ∃ (c : Circle → ℂ) (f : WeylTestAmbient → ℂ), Continuous c ∧
    ContDiff ℝ ∞ f ∧ q = fun z ↦ c z.1 * f z.2}
  one_mem' := ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, contDiff_const, by
    funext z
    exact (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, f, hc, hf, rfl⟩ ⟨d, g, hd, hg, rfl⟩
    refine ⟨fun z ↦ c z * d z, fun x ↦ f x * g x, hc.mul hd, hf.mul hg, ?_⟩
    funext z
    exact mul_mul_mul_comm _ _ _ _

private abbrev vanishCloseGapAlgebra : Subalgebra ℂ (FastWeylTestAmbient → ℂ) :=
  Algebra.adjoin ℂ (vanishCloseGapSeparated : Set (FastWeylTestAmbient → ℂ))

private theorem vanishCloseGapAlgebra_jets {q : FastWeylTestAmbient → ℂ}
    (hq : q ∈ vanishCloseGapAlgebra) :
    Continuous q ∧ (∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) ∧
      ∀ k : ℕ, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2 := by
  have hs : q ∈ Submodule.span ℂ (vanishCloseGapSeparated : Set (FastWeylTestAmbient → ℂ)) := by
    have h : q ∈ Subalgebra.toSubmodule vanishCloseGapAlgebra := hq
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  clear hq
  induction hs using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨c, f, hc, hf, rfl⟩ := hq
    refine ⟨(hc.comp continuous_fst).mul (hf.continuous.comp continuous_snd),
      fun z ↦ (contDiff_const (c := c z)).mul hf, fun k ↦ ?_⟩
    have he (w : FastWeylTestAmbient) : iteratedFDeriv ℝ k (fun x ↦ c w.1 * f x) w.2 =
        c w.1 • iteratedFDeriv ℝ k f w.2 :=
      iteratedFDeriv_const_smul_apply (a := c w.1) (hf.contDiffAt.of_le (mod_cast le_top))
    simp only [he]
    exact (hc.comp continuous_fst).smul
      ((hf.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_snd)
  | zero =>
    refine ⟨continuous_const, fun z ↦ contDiff_const, fun k ↦ ?_⟩
    have he (w : FastWeylTestAmbient) : iteratedFDeriv ℝ k
        (fun x ↦ (0 : FastWeylTestAmbient → ℂ) (w.1, x)) w.2 = 0 :=
      congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := WeylTestAmbient) (F := ℂ) (n := k)) w.2
    simp only [he]
    exact continuous_const
  | add p q _ _ ihp ihq =>
    obtain ⟨hp, hps, hpj⟩ := ihp
    obtain ⟨hq, hqs, hqj⟩ := ihq
    refine ⟨hp.add hq, fun z ↦ (hps z).add (hqs z), fun k ↦ ?_⟩
    have he (w : FastWeylTestAmbient) : iteratedFDeriv ℝ k (fun x ↦ (p + q) (w.1, x)) w.2 =
        iteratedFDeriv ℝ k (fun x ↦ p (w.1, x)) w.2 +
          iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2 :=
      iteratedFDeriv_add_apply ((hps w.1).contDiffAt.of_le (mod_cast le_top))
        ((hqs w.1).contDiffAt.of_le (mod_cast le_top))
    simp only [he]
    exact (hpj k).add (hqj k)
  | smul c q _ ihq =>
    obtain ⟨hq, hqs, hqj⟩ := ihq
    refine ⟨hq.const_smul c, fun z ↦ (hqs z).const_smul c, fun k ↦ ?_⟩
    have he (w : FastWeylTestAmbient) : iteratedFDeriv ℝ k (fun x ↦ (c • q) (w.1, x)) w.2 =
        c • iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2 :=
      iteratedFDeriv_const_smul_apply (a := c) ((hqs w.1).contDiffAt.of_le (mod_cast le_top))
    simp only [he]
    exact (hqj k).const_smul c

private theorem vanishCloseGapAlgebra_re {q : FastWeylTestAmbient → ℂ}
    (hq : q ∈ vanishCloseGapAlgebra) :
    Continuous (fun z ↦ (q z).re) ∧ (∀ z, ContDiff ℝ ∞ fun x ↦ (q (z, x)).re) ∧
      ∀ k : ℕ, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ (q (w.1, x)).re) w.2 := by
  obtain ⟨hc, hs, hj⟩ := vanishCloseGapAlgebra_jets hq
  refine ⟨Complex.continuous_re.comp hc, fun z ↦ Complex.reCLM.contDiff.comp (hs z), fun k ↦ ?_⟩
  have he (w : FastWeylTestAmbient) : iteratedFDeriv ℝ k (fun x ↦ (q (w.1, x)).re) w.2 =
      Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2) :=
    Complex.reCLM.iteratedFDeriv_comp_left (hs w.1).contDiffAt (mod_cast le_top)
  simp only [he]
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ WeylTestAmbient)
    ℂ ℝ Complex.reCLM).continuous.comp (hj k)

private theorem vanishCloseGapAlgebra_slow {f : WeylTestAmbient → ℝ} (hf : ContDiff ℝ ∞ f) :
    (fun z : FastWeylTestAmbient ↦ (f z.2 : ℂ)) ∈ vanishCloseGapAlgebra :=
  Algebra.subset_adjoin ⟨fun _ ↦ 1, fun x ↦ (f x : ℂ), continuous_const,
    Complex.ofRealCLM.contDiff.comp hf, funext fun _ ↦ (one_mul _).symm⟩

private theorem vanishCloseGap_continuous_arg {E : Type*} [TopologicalSpace E] {G : ℝ → E}
    (hG : Continuous G) (hper : Periodic G (2 * Real.pi)) :
    Continuous fun z : Circle ↦ G (Complex.arg z) := by
  have hl : Continuous hper.lift := isQuotientMap_quotient_mk'.continuous_iff.mpr hG
  exact hl.comp AddCircle.homeomorphCircle'.symm.continuous

private theorem vanishCloseGapAlgebra_angle {G : ℝ → ℂ} (hG : Continuous G)
    (hper : Periodic G (2 * Real.pi)) :
    (fun z : FastWeylTestAmbient ↦ G (Complex.arg z.1)) ∈ vanishCloseGapAlgebra :=
  Algebra.subset_adjoin ⟨fun z ↦ G (Complex.arg z), fun _ ↦ 1,
    vanishCloseGap_continuous_arg hG hper, contDiff_const, funext fun _ ↦ (mul_one _).symm⟩

private theorem vanishCloseGap_periodic_deriv {R : ℝ → CMat} (hper : Periodic R (2 * Real.pi)) :
    Periodic (deriv R) (2 * Real.pi) := fun u ↦
  (deriv_comp_add_const R (2 * Real.pi) u).symm.trans (congrFun (congrArg deriv (funext hper)) u)

end Separated

private theorem contDiff_vanishCloseGap_mul {φ g : WeylTestAmbient → ℝ} {a b : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b)
    (hg : ∀ x : WeylTestAmbient, x.2.2.2.1 ∈ Icc a b → ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ fun x ↦ φ x * g x := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x.2.2.2.1 ∈ Icc a b
  · exact hφ.contDiffAt.mul (hg x hx)
  · have hu : Continuous fun x : WeylTestAmbient ↦ x.2.2.2.1 := by fun_prop
    have hn : ∀ᶠ y : WeylTestAmbient in 𝓝 x, φ y * g y = 0 := by
      filter_upwards [(isClosed_Icc.preimage hu).isOpen_compl.mem_nhds hx] with y hy
      rw [of_not_not fun h ↦ hy (hs y h), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hn

/-- Each polarization probe of the frozen symbol is an admissible joint test. -/
private theorem vanishCloseGapSymbol_probe {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {f r φ : WeylTestAmbient → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, 0 < f x)
    (hr : ContDiff ℝ ∞ r) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) {R : ℝ → CMat}
    (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)) (j : Fin 4) :
    let q := weylMatrixTraceProbe (vanishCloseGapSymbol V f r φ R) j
    Continuous q ∧ (∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) ∧
      ∀ k : ℕ, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2 := by
  intro q
  let κ (x : WeylTestAmbient) : ℝ := f x * graphJoinCompactMagnitude x
  have hu : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.2.1 := by fun_prop
  have hκ (x : WeylTestAmbient) (hx : x.2.2.2.1 ∈ Icc a b) : ContDiffAt ℝ ∞ κ x :=
    hf.contDiffAt.mul (hu.contDiffAt.div (contDiffAt_const.sub hu.contDiffAt)
      (sub_pos.mpr (hx.2.trans_lt hb)).ne')
  have hκ₀ (x : WeylTestAmbient) (hx : x.2.2.2.1 ∈ Icc a b) : κ x ≠ 0 :=
    (mul_pos (hf₀ x) (div_pos (ha.trans_le hx.1) (sub_pos.mpr (hx.2.trans_lt hb)))).ne'
  have hd := vanishCloseGap_periodic_deriv hper
  have hdc : Continuous (deriv R) := hR.continuous_deriv (by simp)
  let p : FastWeylTestAmbient → ℂ := fun z ↦ (φ z.2 : ℂ)
  let s : FastWeylTestAmbient → ℂ := fun z ↦ (r z.2 : ℂ)
  let l : FastWeylTestAmbient → ℂ := fun z ↦ ((φ z.2 * κ z.2 : ℝ) : ℂ)
  let m : FastWeylTestAmbient → ℂ := fun z ↦ ((φ z.2 * (κ z.2)⁻¹ : ℝ) : ℂ)
  let v : FastWeylTestAmbient → ℂ := fun z ↦ (V (Complex.arg z.1) : ℂ)
  let P (i k : Fin 2) : FastWeylTestAmbient → ℂ := fun z ↦ R (Complex.arg z.1) i k
  let D (i k : Fin 2) : FastWeylTestAmbient → ℂ := fun z ↦ deriv R (Complex.arg z.1) i k
  have hp : p ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_slow hφ
  have hs' : s ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_slow hr
  have hl : l ∈ vanishCloseGapAlgebra :=
    vanishCloseGapAlgebra_slow (contDiff_vanishCloseGap_mul hφ hs hκ)
  have hm : m ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_slow
    (contDiff_vanishCloseGap_mul hφ hs fun x hx ↦ (hκ x hx).inv (hκ₀ x hx))
  have hv : v ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_angle
    (G := fun t ↦ (V t : ℂ)) (Complex.continuous_ofReal.comp V.continuous)
    fun t ↦ congrArg Complex.ofReal (hV t)
  have hP (i k : Fin 2) : P i k ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_angle
    (G := fun t ↦ R t i k) (hR.continuous.matrix_elem i k)
    fun t ↦ congrFun (congrFun (hper t) i) k
  have hD (i k : Fin 2) : D i k ∈ vanishCloseGapAlgebra := vanishCloseGapAlgebra_angle
    (G := fun t ↦ deriv R t i k) (hdc.matrix_elem i k)
    fun t ↦ congrFun (congrFun (hd t) i) k
  let 𝒜 := vanishCloseGapAlgebra
  let E : Fin 2 → Fin 2 → FastWeylTestAmbient → ℂ := ![
    ![s * s * (p * D 0 0 - (l + v * m) * (P 1 0 + P 0 1)),
      s * (p * D 0 1 - (l + v * m) * P 1 1 + l * P 0 0)],
    ![s * (p * D 1 0 + l * P 0 0 - (l + v * m) * P 1 1),
      p * D 1 1 + l * (P 0 1 + P 1 0)]]
  have hlv : l + v * m ∈ 𝒜 := 𝒜.add_mem hl (𝒜.mul_mem hv hm)
  have hE (i k : Fin 2) : E i k ∈ 𝒜 := by
    fin_cases i <;> fin_cases k
    · exact 𝒜.mul_mem (𝒜.mul_mem hs' hs') (𝒜.sub_mem (𝒜.mul_mem hp (hD 0 0))
        (𝒜.mul_mem hlv (𝒜.add_mem (hP 1 0) (hP 0 1))))
    · exact 𝒜.mul_mem hs' (𝒜.add_mem (𝒜.sub_mem (𝒜.mul_mem hp (hD 0 1))
        (𝒜.mul_mem hlv (hP 1 1))) (𝒜.mul_mem hl (hP 0 0)))
    · exact 𝒜.mul_mem hs' (𝒜.sub_mem (𝒜.add_mem (𝒜.mul_mem hp (hD 1 0))
        (𝒜.mul_mem hl (hP 0 0))) (𝒜.mul_mem hlv (hP 1 1)))
    · exact 𝒜.add_mem (𝒜.mul_mem hp (hD 1 1)) (𝒜.mul_mem hl (𝒜.add_mem (hP 0 1) (hP 1 0)))
  have hentry (z : FastWeylTestAmbient) (i k : Fin 2) :
      vanishCloseGapSymbol V f r φ R z i k = E i k z := by
    have hκz : f z.2 * graphJoinCompactMagnitude z.2 = κ z.2 := rfl
    simp only [vanishCloseGapSymbol, vanishCloseGapMatrix, hκz, covarianceOperator,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.conjTranspose_apply]
    generalize hk : κ z.2 = k₀
    fin_cases i <;> fin_cases k <;>
      simp [complexScaledHillGenerator, scaledHillGenerator, vanishCloseGapRoot,
        E, p, s, l, m, v, P, D, hk, div_eq_mul_inv] <;> ring
  let W := weylPolarizationMatrix (Pi.single j 1)
  let T : FastWeylTestAmbient → ℂ := W 0 0 • E 0 0 + W 1 0 • E 0 1 + (W 0 1 • E 1 0 + W 1 1 • E 1 1)
  have hT : T ∈ 𝒜 := 𝒜.add_mem (𝒜.add_mem (𝒜.smul_mem (hE 0 0) _) (𝒜.smul_mem (hE 0 1) _))
    (𝒜.add_mem (𝒜.smul_mem (hE 1 0) _) (𝒜.smul_mem (hE 1 1) _))
  have hq : q = fun z ↦ (T z).re := by
    funext z
    change (Matrix.trace (vanishCloseGapSymbol V f r φ R z * W)).re = _
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hentry]
    change _ = W 0 0 * E 0 0 z + W 1 0 * E 0 1 z + (W 0 1 * E 1 0 z + W 1 1 * E 1 1 z)
    ring
  rw [hq]
  exact vanishCloseGapAlgebra_re hT

section Continuity

private theorem continuous_vanishCloseGapMatrix {X : Type*} [TopologicalSpace X] {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) {r k : X → ℝ} {t : X → Circle} (hr : Continuous r)
    (hk : Continuous k) (hk₀ : ∀ x, k x ≠ 0) (ht : Continuous t) :
    Continuous fun x ↦ vanishCloseGapMatrix V R (r x) (k x) (t x) := by
  have hr' : Continuous fun x ↦ (r x : ℂ) := Complex.continuous_ofReal.comp hr
  have hD : Continuous fun x ↦ vanishCloseGapRoot (r x) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> fun_prop
  have hv : Continuous fun x ↦ V (Complex.arg (t x)) :=
    (vanishCloseGap_continuous_arg V.continuous hV).comp ht
  have hq : Continuous fun x ↦ -k x - V (Complex.arg (t x)) / k x := hk.neg.sub (hv.div hk hk₀)
  have hA : Continuous fun x ↦ complexScaledHillGenerator (k x) (V (Complex.arg (t x))) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact (continuous_const : Continuous fun _ : X ↦ ((0 : ℝ) : ℂ))
    · exact Complex.continuous_ofReal.comp hk
    · exact Complex.continuous_ofReal.comp hq
    · exact (continuous_const : Continuous fun _ : X ↦ ((0 : ℝ) : ℂ))
  have hR₀ : Continuous fun x ↦ R (Complex.arg (t x)) :=
    (vanishCloseGap_continuous_arg hR.continuous hper).comp ht
  have hR₁ : Continuous fun x ↦ deriv R (Complex.arg (t x)) :=
    (vanishCloseGap_continuous_arg (hR.continuous_deriv (by simp))
      (vanishCloseGap_periodic_deriv hper)).comp ht
  exact (hD.matrix_mul ((hR₁.add (hA.matrix_conjTranspose.matrix_mul hR₀)).add
    (hR₀.matrix_mul hA))).matrix_mul hD

variable {outer : ℝ}

/-- A continuous positive extension of the magnitude from a compact range of the slot. -/
private theorem exists_vanishCloseGap_magnitude {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ k : C(Carrier outer, ℝ), (∀ x, 0 < k x) ∧
      ∀ x : Carrier outer, x.val.2.2.2.1 ∈ Icc a b → k x = graphJoinCompactMagnitude x.val := by
  let cl (u : ℝ) : ℝ := max a (min u b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcl₀ (u : ℝ) : 0 < cl u := ha.trans_le (le_max_left _ _)
  have hcl₁ (u : ℝ) : cl u < 1 := max_lt (hab.trans_lt hb) ((min_le_right _ _).trans_lt hb)
  have huc : Continuous fun x : Carrier outer ↦ x.val.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtypeVal)))
  refine ⟨⟨fun x ↦ cl x.val.2.2.2.1 / (1 - cl x.val.2.2.2.1),
    (hcl.comp huc).div (continuous_const.sub (hcl.comp huc))
      fun x ↦ (sub_pos.mpr (hcl₁ _)).ne'⟩, fun x ↦ div_pos (hcl₀ _) (sub_pos.mpr (hcl₁ _)),
    fun x hx ↦ ?_⟩
  have h : cl x.val.2.2.2.1 = x.val.2.2.2.1 := by
    change max _ (min _ _) = _
    rw [min_eq_left hx.2, max_eq_right hx.1]
  change cl _ / (1 - cl _) = _
  rw [h]
  rfl

/-- The weighted frozen matrix is continuous when the weight is supported at slots in a
compact part of `(0, 1)`. -/
private theorem continuous_vanishCloseGap_weighted {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi))
    {f r φ : (Carrier outer) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hs : ∀ x, φ x ≠ 0 → x.val.2.2.2.1 ∈ Icc a b) :
    Continuous fun z : Circle × Carrier outer ↦ φ z.2 •
      vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1 := by
  by_cases hab : a ≤ b
  · obtain ⟨k, hk, hkm⟩ := exists_vanishCloseGap_magnitude (outer := outer) ha hab hb
    have h := (hφ.comp continuous_snd).smul (continuous_vanishCloseGapMatrix hV hR hper
      (X := Circle × Carrier outer) (r := fun z ↦ r z.2) (k := fun z ↦ f z.2 * k z.2)
      (t := Prod.fst) (hr.comp continuous_snd)
      ((hf.mul k.continuous).comp continuous_snd) (fun z ↦ (mul_pos (hf₀ _) (hk _)).ne')
      continuous_fst)
    refine h.congr fun z ↦ ?_
    change φ z.2 • vanishCloseGapMatrix V R (r z.2) (f z.2 * k z.2) z.1 = _
    by_cases hz : φ z.2 = 0
    · rw [hz, zero_smul, zero_smul]
    · rw [hkm _ (hs _ hz)]
  · have hz (x : Carrier outer) : φ x = 0 := by
      by_contra h
      exact hab ((hs x h).1.trans (hs x h).2)
    simp only [hz, zero_smul]
    exact continuous_const

end Continuity

private theorem exists_vanishCloseGap_pos_lower {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) : ∃ c > (0 : ℝ), ∀ x, c ≤ f x := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, one_pos, fun x ↦ h.elim x⟩
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    exact ⟨f x, hf₀ x, fun y ↦ hx (mem_univ y)⟩

/-- Lemma 8.9: the finite-scale pairings of the frozen symbols converge to the weak form (8.24), at
the frequency `f k` and with the normalization `r`, both only continuous.

The proof is a two-stage approximation. For each accuracy `ε` the hypothesis
gives smooth `g`, `s` within `ε` of `f`, `r`; first `n → ∞` along the extraction
at this fixed symbol, bounding its limit pairing by `ε`, then `ε → 0`.

Limitation: the hypothesis `VanishCloseGapPrelimitCovariance` covers tests at
every positive magnitude slot. A pair built with a fixed cutoff supplies the
covariance only above the cutoff transition, so this theorem is not suited to
such a pair; use `VanishClosePositiveSlotCovariance`
(`NLW.Acoustic.VanishClosePositiveSlots`) there. -/
theorem VanishCloseGapFastExtraction.integral_symbol_eq_zero {outer : ℝ} {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {f r : (Carrier outer) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    (h : VanishCloseGapPrelimitCovariance V ho B phase H θ Z Y f r)
    {φ : WeylTestAmbient → ℝ} {a b : ℝ} {R : ℝ → CMat} (ha : 0 < a) (hb : b < 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (hherm : ∀ t, (R t).IsHermitian) :
    weylMatrixMeasureTraceIntegral E.ν (fun z ↦ φ z.2 •
      vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1) = 0 := by
  have := E.isFiniteMeasure
  by_cases hab : a ≤ b
  swap
  · have hz (x : WeylTestAmbient) : φ x = 0 := by
      by_contra h
      exact hab ((hs x h).1.trans (hs x h).2)
    simp [weylMatrixMeasureTraceIntegral, hz]
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hε (m : ℕ) : 0 < ε m := by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g s hg hs' hg₀ happ hev using fun m ↦ h φ a b R ha hb hφ hs hR hper hherm (ε m) (hε m)
  let I (m : ℕ) : ℝ := weylMatrixMeasureTraceIntegral E.ν
    (fun z : Circle × Carrier outer ↦ vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2))
  have hI (m : ℕ) : |I m| ≤ ε m := by
    have hprobe := vanishCloseGapSymbol_probe hV (hg m) (hg₀ m) (hs' m) ha hb hφ hs hR hper
    have hlim := tendsto_evaluatedFastWeylMatrixPairing E.ν
      (vanishCloseGapSymbol V (g m) (s m) φ R) fun j ↦
        E.tendsto_pairing j _ (hprobe j).1 (hprobe j).2.1 fun k _ ↦ (hprobe j).2.2 k
    exact le_of_tendsto hlim.abs (E.strictMono.tendsto_atTop.eventually (hev m))
  have hI₀ : Tendsto I atTop (𝓝 0) := squeeze_zero_norm hI hεt
  obtain ⟨k, hk, hkm⟩ := exists_vanishCloseGap_magnitude (outer := outer) ha hab hb
  obtain ⟨c, hc, hcf⟩ := exists_vanishCloseGap_pos_lower hf hf₀
  obtain ⟨Cf, hCf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Cr, hCr⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  let M (w : ℝ × ℝ × (Circle × Carrier outer)) : CMat := φ w.2.2.2.val •
    vanishCloseGapMatrix V R w.2.1 (max w.1 (c / 2) * k w.2.2.2) w.2.2.1
  have hM : Continuous M := by
    refine (hφ.continuous.comp (continuous_subtypeVal.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).smul
      (continuous_vanishCloseGapMatrix hV hR hper (continuous_fst.comp continuous_snd)
        ((continuous_fst.max continuous_const).mul (k.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))) (fun w ↦ ?_)
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact (mul_pos ((half_pos hc).trans_le (le_max_right _ _)) (hk _)).ne'
  have hMeq {x y : ℝ} (hx : c / 2 ≤ x) (z : Circle × Carrier outer) :
      M (x, y, z) = φ z.2 • vanishCloseGapMatrix V R y (x * graphJoinCompactMagnitude z.2.val) z.1 := by
    change φ z.2 • vanishCloseGapMatrix V R y (max x (c / 2) * k z.2) z.1 = _
    rw [max_eq_left hx]
    by_cases hz : φ z.2 = 0
    · rw [hz, zero_smul, zero_smul]
    · rw [hkm _ (hs _ hz)]
  have hsmall : ∀ᶠ m in atTop, ε m ≤ min (c / 2) 1 :=
    hεt.eventually (eventually_le_nhds (lt_min (half_pos hc) one_pos))
  have hge {m : ℕ} (hm : ε m ≤ min (c / 2) 1) (x : Carrier outer) : c / 2 ≤ g m x := by
    have h₁ := (abs_le.mp (happ m x).1).1
    linarith [hcf x, hm.trans (min_le_left _ _)]
  let K : Set (ℝ × ℝ × (Circle × Carrier outer)) :=
    Icc (-(Cf + 1)) (Cf + 1) ×ˢ (Icc (-(Cr + 1)) (Cr + 1) ×ˢ univ)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hlim (j : Fin 4) : Tendsto (fun m ↦ ∫ z : Circle × Carrier outer,
      vanishCloseGapProbe j (vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2)) ∂E.ν j) atTop
      (𝓝 (∫ z : Circle × Carrier outer, vanishCloseGapProbe j (φ z.2 •
        vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1)
          ∂E.ν j)) := by
    have hP : Continuous fun w ↦ vanishCloseGapProbe j (M w) :=
      (vanishCloseGapProbe j).continuous.comp hM
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP.continuousOn
    have hval (m : ℕ) (hm : ε m ≤ min (c / 2) 1) (z : Circle × Carrier outer) :
        vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2) = M (g m z.2, s m z.2, z) :=
      (hMeq (hge hm z.2) z).symm
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      (integrable_const C) (.of_forall fun z ↦ ?_)
    · filter_upwards [hsmall] with m hm
      simp only [hval m hm]
      exact (hP.comp (((hg m).continuous.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (((hs' m).continuous.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
          continuous_id))).aestronglyMeasurable
    · filter_upwards [hsmall] with m hm
      refine .of_forall fun z ↦ ?_
      rw [hval m hm]
      have hm₁ : ε m ≤ 1 := hm.trans (min_le_right _ _)
      have h₁ := abs_le.mp (happ m z.2).1
      have h₂ := abs_le.mp (happ m z.2).2
      have h₃ := abs_le.mp (hCf z.2 (mem_univ _))
      have h₄ := abs_le.mp (hCr z.2 (mem_univ _))
      refine hC _ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, mem_univ _⟩ <;>
        linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
    · rw [← hMeq ((half_le_self hc.le).trans (hcf z.2)) z]
      have hgz : Tendsto (fun m ↦ g m z.2) atTop (𝓝 (f z.2)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (happ m z.2).1) hεt)
      have hsz : Tendsto (fun m ↦ s m z.2) atTop (𝓝 (r z.2)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (happ m z.2).2) hεt)
      refine ((hP.tendsto (f z.2, r z.2, z)).comp
        (hgz.prodMk_nhds (hsz.prodMk_nhds tendsto_const_nhds))).congr' ?_
      filter_upwards [hsmall] with m hm
      rw [hval m hm]
      rfl
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ hlim j) hI₀

end NLW
