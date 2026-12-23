module

public import NLW.Acoustic.VanishClosePairingAverage

import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Admissible symbols for the finite-scale balance

Step 2 of the proof of Lemma 8.10.

The two principal terms of the integrated derivative of the pairing with `𝖩` depend on the fast
angle only through the factor `𝒱 / k²` of the commutator with the generator `A`. The limiting
symbols are only `C²`, so the principal terms are continuous in the slow variables and are not
smooth. This module gives smooth symbols which are uniformly close to them.

* `vanishCloseSplitSymbol`: the matrix symbol with three slow coefficients.
* `vanishCloseSplitSymbol_probe`: its polarization probes are admissible joint tests.
* `vanishCloseTransport_zero_mul_radial`: at control zero a factor depending on the
  magnitude commutes with the transport, since the magnitude is constant along this field.
* `GraphJoinPlateauLimitSymbols.exists_smooth_transport_coefficients`: smooth compactly
  supported approximations of the three slow coefficients.
* `GraphJoinPlateauLimitSymbols.exists_transport_symbol`: an admissible symbol within `η` of
  the two principal terms at all unit directions of the carrier.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Split

/-- The matrix `diag (r / 2 - 𝒱 w, r / 2) + s 𝖩` with slow coefficients `r`, `s`, `w`. For `w = r /
(2 k²)` it is the matrix of the two principal terms in step 2 of the proof of Lemma 8.10. -/
@[expose] def vanishCloseSplitSymbol (V : C(ℝ, ℝ)) (r s w : WeylTestAmbient → ℝ)
    (z : FastWeylTestAmbient) : Mat₂ :=
  !![((r z.2 / 2 - V (Complex.arg z.1) * w z.2 : ℝ) : ℂ), 0; 0, ((r z.2 / 2 : ℝ) : ℂ)] +
    (s z.2 : ℂ) • hillCurrentMatrix

/-- The polarization probes of the split symbol are admissible joint tests. -/
theorem vanishCloseSplitSymbol_probe {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {r s w : WeylTestAmbient → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s)
    (hw : ContDiff ℝ ∞ w) (j : Fin 4) :
    let q := weylMatrixTraceProbe (vanishCloseSplitSymbol V r s w) j
    Continuous q ∧ (∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) ∧
      ∀ k : ℕ, Continuous fun y : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ q (y.1, x)) y.2 := by
  intro q
  let 𝒜 := vanishCloseGapAlgebra
  let R : FastWeylTestAmbient → ℂ := fun z ↦ (r z.2 : ℂ)
  let S : FastWeylTestAmbient → ℂ := fun z ↦ (s z.2 : ℂ)
  let W : FastWeylTestAmbient → ℂ := fun z ↦ (w z.2 : ℂ)
  let v : FastWeylTestAmbient → ℂ := fun z ↦ (V (Complex.arg z.1) : ℂ)
  have hR : R ∈ 𝒜 := vanishCloseGapAlgebra_slow hr
  have hS : S ∈ 𝒜 := vanishCloseGapAlgebra_slow hs
  have hW : W ∈ 𝒜 := vanishCloseGapAlgebra_slow hw
  have hv : v ∈ 𝒜 := vanishCloseGapAlgebra_angle
    (G := fun t ↦ (V t : ℂ)) (Complex.continuous_ofReal.comp V.continuous)
    fun t ↦ congrArg Complex.ofReal (hV t)
  let P := weylPolarizationMatrix (Pi.single j 1)
  let T : FastWeylTestAmbient → ℂ := P 0 0 • ((1 / 2 : ℂ) • R - v * W) +
    (P 1 0 * hillCurrentMatrix 0 1) • S + ((P 0 1 * hillCurrentMatrix 1 0) • S +
      P 1 1 • ((1 / 2 : ℂ) • R))
  have hT : T ∈ 𝒜 := 𝒜.add_mem (𝒜.add_mem
    (𝒜.smul_mem (𝒜.sub_mem (𝒜.smul_mem hR _) (𝒜.mul_mem hv hW)) _) (𝒜.smul_mem hS _))
    (𝒜.add_mem (𝒜.smul_mem hS _) (𝒜.smul_mem (𝒜.smul_mem hR _) _))
  have hq : q = fun z ↦ (T z).re := by
    funext z
    change (Matrix.trace (vanishCloseSplitSymbol V r s w z * P)).re = _
    congr 1
    have h₀ : hillCurrentMatrix 0 0 = 0 := rfl
    have h₁ : hillCurrentMatrix 1 1 = 0 := rfl
    change _ = P 0 0 * ((1 / 2 : ℂ) * (r z.2 : ℂ) - (V (Complex.arg z.1) : ℂ) * (w z.2 : ℂ)) +
      (P 1 0 * hillCurrentMatrix 0 1) * (s z.2 : ℂ) +
        ((P 0 1 * hillCurrentMatrix 1 0) * (s z.2 : ℂ) + P 1 1 * ((1 / 2 : ℂ) * (r z.2 : ℂ)))
    simp only [vanishCloseSplitSymbol, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h₀, h₁,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    ring
  rw [hq]
  exact vanishCloseGapAlgebra_re hT

/-- The matrix of the two principal terms is a split symbol. -/
private theorem transportMatrix_apply_sub {V : C(ℝ, ℝ)} {r s w : WeylTestAmbient → ℝ}
    {k r₀ s₀ w₀ D η : ℝ} (hw₀ : w₀ = r₀ / (2 * k ^ 2)) (z : FastWeylTestAmbient)
    (hV : |V (Complex.arg z.1)| ≤ D) (hr : |r z.2 - r₀| ≤ η) (hs : |s z.2 - s₀| ≤ 2 * η)
    (hw : |w z.2 - w₀| ≤ η) (i j : Fin 2) :
    ‖vanishCloseSplitSymbol V r s w z i j -
      vanishCloseTransportMatrix (V (Complex.arg z.1)) k r₀ s₀ i j‖ ≤ (1 + D) * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hr
  have hD : 0 ≤ D := (abs_nonneg _).trans hV
  have hDη : 0 ≤ D * η := mul_nonneg hD hη
  have hJ₁ : ‖hillCurrentMatrix 0 1‖ = 1 / 2 := by
    change ‖(1 / (2 * Complex.I) : ℂ)‖ = _
    simp
  have hJ₂ : ‖hillCurrentMatrix 1 0‖ = 1 / 2 := by
    change ‖(-(1 / (2 * Complex.I)) : ℂ)‖ = _
    simp
  have hoff {J : ℂ} (hJ : ‖J‖ = 1 / 2) :
      ‖(0 + (s z.2 : ℂ) * J) - (0 + (s₀ : ℂ) * J)‖ ≤ (1 + D) * η := by
    rw [zero_add, zero_add, ← sub_mul, norm_mul, hJ, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  obtain ⟨p₁, p₂⟩ := abs_le.mp hr
  have hdiag : |r z.2 / 2 - r₀ / 2| ≤ η := by
    rw [abs_le]
    constructor <;> linarith
  fin_cases i <;> fin_cases j
  · change ‖(((r z.2 / 2 - V (Complex.arg z.1) * w z.2 : ℝ) : ℂ) + (s z.2 : ℂ) * 0) -
      (((r₀ * ((1 - V (Complex.arg z.1) / k ^ 2) / 2) : ℝ) : ℂ) + (s₀ : ℂ) * 0)‖ ≤ _
    rw [mul_zero, mul_zero, add_zero, add_zero, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have he : r z.2 / 2 - V (Complex.arg z.1) * w z.2 -
        r₀ * ((1 - V (Complex.arg z.1) / k ^ 2) / 2) =
          (r z.2 / 2 - r₀ / 2) - V (Complex.arg z.1) * (w z.2 - w₀) := by
      rw [hw₀, ← div_div]
      ring
    have hm : |V (Complex.arg z.1) * (w z.2 - w₀)| ≤ D * η := by
      rw [abs_mul]
      exact mul_le_mul hV hw (abs_nonneg _) hD
    rw [he, add_mul, one_mul]
    exact (abs_sub _ _).trans (add_le_add hdiag hm)
  · exact hoff hJ₁
  · exact hoff hJ₂
  · change ‖(((r z.2 / 2 : ℝ) : ℂ) + (s z.2 : ℂ) * 0) -
      (((r₀ * (1 / 2) : ℝ) : ℂ) + (s₀ : ℂ) * 0)‖ ≤ _
    rw [mul_zero, mul_zero, add_zero, add_zero, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_one_div]
    linarith

end Split

section Radial

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)

/-- A windowed ray test divided by a multiple of the squared magnitude is a smooth test. -/
private theorem contDiff_window_div {a d e : ℝ} (ha : 0 < a) (he : e ≠ 0) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) :
    ContDiff ℝ ∞ fun x : Ray ↦ (e * x 10 ^ 2)⁻¹ * f x := by
  have h₁₀ : ContDiff ℝ ∞ fun x : Ray ↦ x 10 :=
    contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x 10 < a
  · have hn : ∀ᶠ y : Ray in 𝓝 x, (e * y 10 ^ 2)⁻¹ * f y = 0 := by
      filter_upwards [(isOpen_lt (continuous_apply 10) continuous_const).mem_nhds hx] with y hy
      rw [hf₀ y fun h ↦ (not_le.mpr hy) h.1, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hn
  · have h₀ : x 10 ≠ 0 := (ha.trans_le (not_lt.mp hx)).ne'
    exact ((contDiffAt_const.mul (h₁₀.contDiffAt.pow 2)).inv
      (mul_ne_zero he (pow_ne_zero 2 h₀))).mul hf.contDiffAt

/-- (8.8): at control zero the magnitude is constant along the field, so a factor depending on the
magnitude commutes with the transport. -/
theorem vanishCloseTransport_zero_mul_radial (δ c : ℝ) {f : Ray → ℝ} {g : ℝ → ℝ} {x : Ray}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (x 10)) :
    vanishCloseTransport (L.field δ c) (fun y ↦ g (y 10) * f y) x 0 =
      g (x 10) * vanishCloseTransport (L.field δ c) f x 0 := by
  have h₁₀ : HasFDerivAt (fun y : Ray ↦ y 10) (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) (10 : Fin 11)).hasFDerivAt
  have hm := (hg.hasDerivAt.comp_hasFDerivAt x h₁₀).mul hf.hasFDerivAt
  have hv : (L.field δ c x 0).1 10 = 0 := by
    change (logFaceRayField L.k L.mom L.Ω δ c x 0).1 10 = 0
    rw [logFaceRayField_magnitude, mul_zero, mul_zero]
  have hw : (L.field δ c x 0).2 = 0 := logFaceRayField_action_zero L.k L.mom L.Ω δ c x
  unfold vanishCloseTransport
  rw [hw, zero_mul, zero_mul, add_zero, add_zero]
  have hd : fderiv ℝ (fun y : Ray ↦ g (y 10) * f y) x = _ := hm.fderiv
  rw [hd]
  change g (x 10) * fderiv ℝ f x (L.field δ c x 0).1 +
    f x * (deriv g (x 10) * (L.field δ c x 0).1 10) = _
  rw [hv, mul_zero, mul_zero, add_zero]

end Radial

section Coefficients

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Lemmas 8.9 and 8.10: smooth compactly supported approximations of the three slow coefficients of
the principal terms. The third one is the coefficient of `𝒱`, with the frequency `k = 2 π κ` of the
frozen slot. -/
theorem GraphJoinPlateauLimitSymbols.exists_smooth_transport_coefficients {κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hB : Continuous Bcomp) (δ c : ℝ) {a d : ℝ} (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) {η : ℝ} (hη : 0 < η) :
    let ray (x : WeylTestAmbient) := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x
    ∃ r s w : WeylTestAmbient → ℝ,
      (ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ w) ∧
      (HasCompactSupport r ∧ HasCompactSupport s ∧ HasCompactSupport w) ∧
      ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 →
        |r x.val - vanishCloseTransport (L.field δ c) f (ray x.val) 0| ≤ η ∧
        |s x.val - (vanishCloseTransport (L.field δ c) f (ray x.val) 1 -
          vanishCloseTransport (L.field δ c) f (ray x.val) 0)| ≤ 2 * η ∧
        |w x.val - vanishCloseTransport (L.field δ c) f (ray x.val) 0 /
          (2 * (2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val) ^ 2)| ≤ η := by
  intro ray
  have he : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  let g (t : ℝ) : ℝ := (8 * Real.pi ^ 2 * t ^ 2)⁻¹
  let f' (x : Ray) : ℝ := g (x 10) * f x
  have hf' : ContDiff ℝ ∞ f' := contDiff_window_div ha he hf hf₀
  have hf₀' (x : Ray) (hx : x 10 ∉ Icc a d) : f' x = 0 := by
    change g (x 10) * f x = 0
    rw [hf₀ x hx, mul_zero]
  obtain ⟨Q, hQ, hQc, hQr, -⟩ := L.exists_smooth_window_readout hκ₀ hell hB δ c ha hf hf₀ hη
  obtain ⟨P, hP, hPc, hPr, -⟩ := L.exists_smooth_window_readout hκ₀ hell hB δ c ha hf' hf₀' hη
  have h00 (r s : ℝ) : vanishClosePositionReadoutMatrix r s 0 0 = (r : ℂ) := by
    simp [vanishClosePositionReadoutMatrix, hillCurrentMatrix]
  have h01 (r s : ℝ) : 2 * Complex.I * vanishClosePositionReadoutMatrix r s 0 1 = (s : ℂ) := by
    simp only [vanishClosePositionReadoutMatrix, hillCurrentMatrix, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hI := Complex.I_ne_zero
    simp
    field_simp
    rw [Complex.I_sq, neg_one_mul, neg_neg]
  refine ⟨fun x ↦ (Q x 0 0).re, fun x ↦ (2 * Complex.I * Q x 0 1).re, fun x ↦ (P x 0 0).re,
    ⟨Complex.reCLM.contDiff.comp (hQ 0 0),
      Complex.reCLM.contDiff.comp (contDiff_const.mul (hQ 0 1)),
      Complex.reCLM.contDiff.comp (hP 0 0)⟩,
    ⟨(hQc 0 0).comp_left (g := Complex.re) Complex.zero_re,
      (hQc 0 1).comp_left (g := fun z ↦ (2 * Complex.I * z).re) (by simp),
      (hPc 0 0).comp_left (g := Complex.re) Complex.zero_re⟩, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := (Complex.abs_re_le_norm _).trans (hQr x hx 0 0)
    rwa [h00, Complex.sub_re, Complex.ofReal_re] at h
  · have h := hQr x hx 0 1
    rw [← Complex.ofReal_re (vanishCloseTransport (L.field δ c) f (ray x.val) 1 -
      vanishCloseTransport (L.field δ c) f (ray x.val) 0), ← h01
        (vanishCloseTransport (L.field δ c) f (ray x.val) 0), ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left h zero_le_two
  · have h := (Complex.abs_re_le_norm _).trans (hPr x hx 0 0)
    rw [h00, Complex.sub_re, Complex.ofReal_re] at h
    have hT : vanishCloseTransport (L.field δ c) f' (ray x.val) 0 =
        vanishCloseTransport (L.field δ c) f (ray x.val) 0 /
          (2 * (2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val) ^ 2) := by
      have h10 : ray x.val 10 = vanishCloseFrozenMagnitude L Bcomp x.val := rfl
      by_cases hw : ray x.val 10 ∈ Icc a d
      · have h₀ : ray x.val 10 ≠ 0 := (ha.trans_le hw.1).ne'
        have hg : DifferentiableAt ℝ g (ray x.val 10) :=
          ((differentiableAt_const _).mul (differentiableAt_id.pow 2)).inv
            (mul_ne_zero he (pow_ne_zero 2 h₀))
        refine (vanishCloseTransport_zero_mul_radial L δ c
          (hf.differentiable (by simp)).differentiableAt hg).trans ?_
        rw [div_eq_inv_mul, ← h10]
        congr 2
        ring
      · rw [vanishCloseTransport_eq_zero_of_window _ hf₀' hw,
          vanishCloseTransport_eq_zero_of_window _ hf₀ hw, zero_div]
    rwa [hT] at h

/-- Lemmas 8.9 and 8.10: for a ray test in a compact window of positive magnitudes and `η > 0` there
are smooth slow coefficients whose split symbol is admissible and within `η` of the two principal
terms at all unit directions. This is the symbol part of `VanishClosePrelimitTransport`, for symbols
of class `C²`. -/
theorem GraphJoinPlateauLimitSymbols.exists_transport_symbol {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hB : Continuous Bcomp) {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) (δ c : ℝ) {a d : ℝ}
    (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ r s w : WeylTestAmbient → ℝ,
      (ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ w) ∧
      (HasCompactSupport r ∧ HasCompactSupport s ∧ HasCompactSupport w) ∧
      (∀ j, Continuous (weylMatrixTraceProbe (vanishCloseSplitSymbol V r s w) j) ∧
        (∀ z, ContDiff ℝ ∞ fun x ↦
          weylMatrixTraceProbe (vanishCloseSplitSymbol V r s w) j (z, x)) ∧
        ∀ k ≤ 8, Continuous fun y : FastWeylTestAmbient ↦ iteratedFDeriv ℝ k
          (fun x ↦ weylMatrixTraceProbe (vanishCloseSplitSymbol V r s w) j (y.1, x)) y.2) ∧
      ∀ (t : Circle) (x : Carrier outer), ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖vanishCloseSplitSymbol V r s w (t, x.val) i j -
          vanishCloseTransportMatrix (V (Complex.arg t))
            (2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val)
            (vanishCloseTransport (L.field δ c) f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0)
            (vanishCloseTransport (L.field δ c) f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 1 -
                vanishCloseTransport (L.field δ c) f
                  (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0) i j‖
                    ≤ η := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-Real.pi) Real.pi) V.continuous.continuousOn
  have hVb (t : Circle) : |V (Complex.arg t)| ≤ D :=
    hD _ ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hD₀ : 0 < 1 + D := by linarith [(abs_nonneg _).trans (hVb 1)]
  obtain ⟨r, s, w, ⟨hr, hs, hw⟩, hsupp, h⟩ :=
    L.exists_smooth_transport_coefficients hκ₀ hell hB δ c ha hf hf₀ (div_pos hη hD₀)
  refine ⟨r, s, w, ⟨hr, hs, hw⟩, hsupp, fun j ↦ ?_, fun t x hx i j ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := vanishCloseSplitSymbol_probe hV hr hs hw j
    exact ⟨h₁, h₂, fun k _ ↦ h₃ k⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h x hx
    exact (transportMatrix_apply_sub rfl (t, x.val) (hVb t) h₁ h₂ h₃ i j).trans
      (mul_div_cancel₀ _ hD₀.ne').le

end Coefficients

end NLW
