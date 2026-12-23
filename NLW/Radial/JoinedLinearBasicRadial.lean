module

public import NLW.Radial.JoinedLinearBasicOuter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large term against the outer multiplier

Proposition 5.7, step 2 of the proof. For the large coefficient `P₁` with bounds `p` for itself and
its derivatives along `∂ₓ` and `∂_Ω`, the pairing in the weight `ρ_c` of the averaged large term
with the multiplier `F_x + η ∂_Ω F + ε λ F` is `(j₀ + 1/2) ⟨(∂ₓ P₁) Π_τ u, Π_τ u⟩` with `u = √ρ χ
F_x`, up to terms with a factor `λ` or `ε λ` and a term with the logarithmic gradient of the weight.
No derivative of `F_x` enters, and the bounds are uniform in the width of the averages.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

/-- The bounds of the large coefficient used at order zero: it is periodic, supported in `1/2 ≤ κ ≤
K/2`, and bounded by `p` with its derivatives along `∂ₓ` and `∂_Ω`. -/
structure BasicLarge (q : JoinedParams) (P₁ : Smooth) (p : ℝ) : Prop where
  periodic : P₁ ∈ smallPeriodic
  support : JoinedRadialSupport q.largeSupport P₁
  nonneg : 0 ≤ p
  bound : ∀ z : Outer, ‖z.2.2‖ = 1 → |(P₁ : Outer → ℝ) z| ≤ p
  bound_radial : ∀ z : Outer, ‖z.2.2‖ = 1 → |(joinedSmoothRadial P₁ : Outer → ℝ) z| ≤ p
  bound_time : ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.outerField (some none) P₁ : Outer → ℝ) z| ≤ p

variable {q : JoinedParams} {P₁ : Smooth} {p : ℝ}

theorem BasicLarge.inside (h : q.BasicLarge P₁ p) : SmallInside P₁ := by
  refine ⟨h.periodic, max |-(1 / 2) / q.ε| |(q.K / 2 - 1) / q.ε|, fun z hz => h.support z fun hz' => ?_⟩
  exact (not_lt.2 (abs_le_max_abs_abs hz'.1 hz'.2)) hz

theorem BasicLarge.smallBounded (h : q.BasicLarge P₁ p) : SmallBounded (smallLineFun P₁) p :=
  smallBounded_line h.periodic (abs_smallLineFun_le h.bound)

theorem BasicLarge.smallBounded_radial (h : q.BasicLarge P₁ p) :
    SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p :=
  smallBounded_line (radial_mem_smallPeriodic h.periodic) (abs_smallLineFun_le h.bound_radial)

/-- The derivative of the cutoff vanishes at distance at most one from the large coefficient. -/
theorem radial_cut_eq_zero (hq : JoinedLinearOrderRange q) {z : Outer}
    (hz : z.1 ∈ Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1)) :
    (joinedSmoothRadial q.cut : Outer → ℝ) z = 0 := by
  have h₁ := hasDerivAt_joinedLinearRadial q.cut z.1 z.2
  refine h₁.unique ((hasDerivAt_const z.1 (1 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (sub_one_lt z.1) (lt_add_one z.1)] with x hx
  exact cut_eq_one hq (z := (x, z.2)) ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩

theorem time_cut_mul (G : Smooth) : q.outerField (some none) (q.cut * G) =
    q.cut * q.outerField (some none) G := by
  have h : q.outerField (some none) q.cut = 0 := by
    change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) q.cut +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) q.cut = 0
    rw [show joinedSmoothLetter q.S (Sum.inl 0) q.cut = 0 from
      joinedSmoothLetter_radialFunction _ _ _ _, show joinedSmoothLetter q.S (Sum.inl 1) q.cut = 0
        from joinedSmoothLetter_radialFunction _ _ _ _, smul_zero, smul_zero, add_zero]
  rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]

theorem radial_cut_mul (G : Smooth) : joinedSmoothRadial (q.cut * G) =
    q.cut * joinedSmoothRadial G + joinedSmoothRadial q.cut * G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm G]

theorem time_radial (F : Smooth) : joinedSmoothRadial (q.outerField (some none) F) =
    q.outerField (some none) (joinedSmoothRadial F) := by
  rw [← outerField_phase, ← outerField_phase]
  exact joinedSmoothRadial_phase F q.Ω

variable {τ : ℝ} {i : Option UnitSphere}

/-- On the support of the large coefficient the derivative of the cutoff does not contribute. -/
private theorem mul_average_radial_cut (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (h : q.BasicLarge P₁ p) {G : Smooth} (hG : G ∈ smallPeriodic)
    (h₁ : SmallInside (joinedSmoothRadial (q.cut * G))) (h₂ : SmallInside (q.cut * joinedSmoothRadial G)) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    smallMul (smallLineMeasure q.S) h.smallBounded (Q (q.lineVec i h₁)) =
      smallMul (smallLineMeasure q.S) h.smallBounded (Q (q.lineVec i h₂)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro Q
  have h₃ : SmallInside (joinedSmoothRadial q.cut * G) :=
    (q.small_outerField_inside (g := q.cut) (by
      have h := (basicCut_mul_outerInside q (one_mem smallPeriodic)).small
      rwa [mul_one] at h) none).mul_right hG
  have h₄ := smallMul_average_eq_zero (i := i) hq hτ h.smallBounded h.periodic h.support h₃
    fun z hz => by
      change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
      rw [radial_cut_eq_zero hq hz, zero_mul]
  rw [lineVec_congr h₁ (h₂.add h₃) (radial_cut_mul G), lineVec_add h₂ h₃, map_add, map_add]
  exact (congrArg (_ + ·) h₄).trans (add_zero _)

/-- The bounds of the errors of the pairing with the outer multiplier. The three numbers are the
weighted norms of `F_x`, `∂_Ω F` and `F`; `δ` bounds the change of the averages by the weight. -/
@[expose] noncomputable def basicRadialError (q : JoinedParams) (D M δ p j U V Φ : ℝ) : ℝ :=
  (4 + 3 * j) * (δ * p) * U * (U + D * q.lam * V + q.ε * q.lam * Φ) +
    (p * (D * q.lam) * U ^ 2 + (2 * (M * (D * q.lam)) + j * (D * q.lam)) * (p * (U * V))) +
      q.ε * q.lam * (p * U ^ 2 + j * (p * (U * Φ)))

/-- Proposition 5.7, step 2 of the proof: the averaged large term against the outer multiplier. The
constant `D` is numerical, `M` depends on `|Ω|` only, and `δ` is a multiple of the logarithmic
gradient of the weight. -/
theorem abs_largePairing_sub_le (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (h : q.BasicLarge P₁ p) {D : ℝ} (hD₁ : 1 ≤ D) (hD : ∀ t, |basicEtaProfile t| ≤ D)
    (hD' : ∀ t, |deriv basicEtaProfile t| ≤ D) {Λ δ : ℝ} (hΛ₀ : 0 ≤ Λ) (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1) (j : ℕ) {F : Smooth}
    (hF : F ∈ smallPeriodic) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
    let u := q.lineVec i (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small
    |(∫ w, (q.outerMultiplier F : Outer → ℝ) w * ((q.calculus P₁ τ).T j F : Outer → ℝ) w
        ∂q.outerMeasure i) - ((j : ℝ) + 1 / 2) * ⟪smallMul (smallLineMeasure q.S)
          h.smallBounded_radial (Q u), Q u⟫_ℝ| ≤
      q.basicRadialError D (smallUnitConstant smallShellProfile q.Ω) δ p j
        (N (joinedSmoothRadial F)) (N (q.outerField (some none) F)) (N F) := by
  have hmass := (smallRotationLaw_cayley q.S_pos τ).mass
  intro Q N u
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hFx := radial_mem_smallPeriodic hF
  have hFt := time_mem_smallPeriodic (q := q) hF
  let hu := (basicCut_mul_outerInside q hFx).small
  let hw := (basicCut_mul_outerInside q hFt).small
  let hf := (basicCut_mul_outerInside q hF).small
  let X := flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0
  let T := flowDeriv (smallOuterFlow q.S q.Ω (some none)).lpFlow 0
  let A := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
  let u' := q.lineVec i (q.small_outerField_inside hu none)
  let w := q.lineVec i hw
  let f := q.lineVec i hf
  let P := smallMul (smallLineMeasure q.S) h.smallBounded
  let P' := smallMul (smallLineMeasure q.S) h.smallBounded_radial
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hl := q.lam_pos
  have hDl : 0 ≤ D * q.lam := mul_nonneg hD₀ hl.le
  have hX : SmallSkew X 0 := by
    have h := smallSkew_flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow
      (0 : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S))
    rwa [norm_zero, mul_zero] at h
  have hT : SmallSkew T 0 := by
    have h := smallSkew_flowDeriv (smallOuterFlow q.S q.Ω (some none)).lpFlow
      (0 : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S))
    rwa [norm_zero, mul_zero] at h
  have hQX : JoinedBasicAverage X Q := joinedBasicAverage_unit _ q.Ω hν hτ none
  have hQT : JoinedBasicAverage T Q := joinedBasicAverage_unit _ q.Ω hν hτ (some none)
  have hPX : JoinedBasicCoefficient X P P' p p := q.basicCoefficient_line h.inside none h.nonneg
    h.nonneg h.smallBounded.bound h.smallBounded_radial.bound
  have hPT := q.basicCoefficient_line h.inside (some none) h.nonneg h.nonneg h.smallBounded.bound
    (abs_smallLineFun_le h.bound_time)
  -- the coefficient `η`
  have hηb : SmallBounded (smallLineFun q.cutEta) (D * q.lam) :=
    smallBounded_line q.cutEta_periodic (abs_smallLineFun_le fun z _ => q.abs_cutEta_le hD z)
  let η := smallMul (smallLineMeasure q.S) hηb
  have hηX := q.basicCoefficient_line q.cutEta_inside none hDl hDl hηb.bound
    (abs_smallLineFun_le fun z _ => q.abs_radial_cutEta_le hD₀ hD' z)
  have hM₁ : 1 ≤ smallUnitConstant smallShellProfile q.Ω := one_le_smallUnitConstant _ _
  have hηX' : JoinedBasicCoefficient X η _ (D * q.lam)
      (smallUnitConstant smallShellProfile q.Ω * (D * q.lam)) :=
    ⟨hηX.norm_le, hηX.norm_deriv_le.trans (le_mul_of_one_le_left hDl hM₁), hηX.symm, hηX.leibniz⟩
  have hηT ⦃v v' : Lp ℝ 2 (smallLineMeasure q.S)⦄ (hv : T v v') : T (η v) (η v') := by
    have h₁ := smallMul_lpFlow_comm (smallOuterFlow q.S q.Ω (some none)) hηb fun _ _ => rfl
    have h₂ := η.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (show HasDerivAt _ _ _ from hv)
    refine (h₂.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => h₁ t v)
    exact congrArg η rfl |>.trans (by
      change η (v' + 0) = η v' + 0
      rw [add_zero, add_zero])
  have hηP (v) : η (P v) = P (η v) := smallMul_comm hηb h.smallBounded v
  have hgain : SmallGain X η Q (smallUnitConstant smallShellProfile q.Ω * (D * q.lam)) :=
    smallGain_radial_average hτ (a := fun x => -q.lam * basicEtaProfile ((1 + q.ε * x) / q.K))
      (fun _ => rfl) q.cutEta_periodic hDl hηb (q.abs_radial_cutEta_le hD₀ hD')
  -- the derivatives of the elements
  have hXu : X u u' := flowDeriv_lineVec hu (Or.inl rfl)
  have hTu := hQT.deriv (flowDeriv_lineVec (q := q) (i := i) hu (Or.inr rfl))
  have hXw := flowDeriv_lineVec (q := q) (i := i) hw (Or.inl rfl)
  have hXf := flowDeriv_lineVec (q := q) (i := i) hf (Or.inl rfl)
  have hw' : P (Q (q.lineVec i (q.small_outerField_inside hw none))) =
      P (Q (q.lineVec i (q.small_outerField_inside hu (some none)))) := by
    have h₁ : q.cut * joinedSmoothRadial (q.outerField (some none) F) =
        q.outerField (some none) (q.cut * joinedSmoothRadial F) := by rw [time_cut_mul, time_radial]
    have h₂ := (basicCut_mul_outerInside q (radial_mem_smallPeriodic hFt)).small
    refine (mul_average_radial_cut hq hτ h hFt (q.small_outerField_inside hw none) h₂).trans ?_
    rw [lineVec_congr h₂ (q.small_outerField_inside hu (some none)) h₁]
  have hf' : P (Q (q.lineVec i (q.small_outerField_inside hf none))) = P (Q u) :=
    mul_average_radial_cut hq hτ h hF (q.small_outerField_inside hf none) hu
  -- the three pairings with the unweighted averages
  have e₁ := inner_joinedBasicLarge_self hX hQX hPX (j : ℝ) hXu
  have e₂ := abs_inner_joinedBasicLarge_time_le hX hT hQX hPX hPT hηX' hηT hηP hgain hj hXu hTu hXw hw'
  have e₃ := abs_inner_joinedBasicLarge_field_le hX hQX hPX hj hXu hXf hf'
  -- the change of the averages by the weight
  have hm := smallShellProfile.radialDerivativeMass_nonneg
  have hd := norm_smallUnitWeighted_sub_le smallShellProfile q.Ω
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i) hν (q.contDiff_basicRho i) hΛ hΛ₀
      ((mul_le_of_le_one_right (by positivity) hτ).trans hΛ₁)
  have hδ₀ : 0 ≤ δ := le_trans (by positivity) hδ
  have hΛδ : 6 * Λ ≤ δ := by nlinarith [mul_nonneg hΛ₀ hm]
  have hΛδ' : 6 * Λ * smallShellProfile.radialDerivativeMass ≤ δ := by nlinarith
  have hA₁ (v) : ‖A v - Q v‖ ≤ δ * ‖v‖ := (hd.1 v).trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) hτ).trans hΛδ) (norm_nonneg v))
  have hA₂ ⦃v v'⦄ (hv : X v v') : ‖A v' - Q v'‖ ≤ δ * ‖v‖ :=
    (hd.2 hv).trans (mul_le_mul_of_nonneg_right hΛδ' (norm_nonneg v))
  have hA₀ : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => by
    have h₁ : A v = (A v - Q v) + Q v := (sub_add_cancel _ _).symm
    rw [h₁]
    refine (norm_add_le _ _).trans ((add_le_add (hA₁ v) (hQX.norm_apply_le v)).trans ?_)
    nlinarith [norm_nonneg v]
  have hAX ⦃v v'⦄ (hv : X v v') : X (A v) (A v') := by
    have hr := smallRegularizer_unit (S := q.S) (τ := τ) smallShellProfile q.Ω
      (q.contDiff_basicRho i).continuous (q.basicRho_pos i) (q.contDiff_basicRho i)
        (fun y => (hΛ y).trans (by linarith)) hν hτ
    have hz : (smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i)
        (fun y => (hΛ y).trans (by linarith : Λ ≤ 1 / 3))).frame.weight none = 0 :=
      smallOuterGeometry_central_radial.frame.weight_eq_zero
    have h₁ := hr.deriv none v v'
    unfold SmallFrame.deriv at h₁
    rw [hz] at h₁
    exact h₁ hv
  have e₀ := norm_joinedBasicLarge_sub_le hQX hPX hA₀ hAX hA₁ hA₂ hδ₀ hj hXu
  -- the pairing as a scalar product
  have hTin := largeTerm_outerInside (j := j) hq hτ h.support h.periodic hu
  have hTe : (q.calculus P₁ τ).T j F = q.largeTerm P₁ τ j (q.cut * joinedSmoothRadial F) := by
    rw [calculus_T_eq, largeTerm_cut hq hτ h.support]
  have hηw := hw.mul_left q.cutEta_periodic
  have hlf := smallInside_smul (q.ε * q.lam) hf
  have hMF : q.cut * q.outerMultiplier F = q.cut * joinedSmoothRadial F +
      q.cutEta * (q.cut * q.outerField (some none) F) + (q.ε * q.lam) • (q.cut * F) := by
    rw [outerMultiplier, mul_add, mul_add, cut_mul_eta, mul_smul_comm]
  have hint : ∫ w, (q.outerMultiplier F : Outer → ℝ) w * ((q.calculus P₁ τ).T j F : Outer → ℝ) w
      ∂q.outerMeasure i = ⟪joinedBasicLarge A P P' j u u', u + η w + (q.ε * q.lam) • f⟫_ℝ := by
    have h₁ := inner_lineVec (i := i) hTin ((hu.add hηw).add hlf)
    rw [lineVec_add (hu.add hηw) hlf, lineVec_add hu hηw, lineVec_smul (q.ε * q.lam) hf,
      ← smallMul_lineVec hηb q.cutEta_periodic hw,
      lineVec_largeTerm hτ h.periodic j hu h.smallBounded h.smallBounded_radial] at h₁
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h₁.symm
    rw [← hMF, hTe]
    have h₂ := congrArg (fun g : Smooth => (g : Outer → ℝ) z) (cut_mul_largeTerm (τ := τ) hq hτ
      h.support j (q.cut * joinedSmoothRadial F))
    change (q.cut : Outer → ℝ) z * (q.largeTerm P₁ τ j _ : Outer → ℝ) z = _ at h₂
    change _ * (q.largeTerm P₁ τ j _ : Outer → ℝ) z = (q.largeTerm P₁ τ j _ : Outer → ℝ) z *
      ((q.cut : Outer → ℝ) z * _)
    rw [← mul_assoc, mul_comm ((q.largeTerm P₁ τ j _ : Outer → ℝ) z) ((q.cut : Outer → ℝ) z), h₂,
      mul_comm]
  -- the norms
  have nu : ‖u‖ ≤ N (joinedSmoothRadial F) := norm_lineVec_cut_le hFx
  have nw : ‖w‖ ≤ N (q.outerField (some none) F) := norm_lineVec_cut_le hFt
  have nf : ‖f‖ ≤ N F := norm_lineVec_cut_le hF
  set U := N (joinedSmoothRadial F)
  set V := N (q.outerField (some none) F)
  set Φ := N F
  have hU : 0 ≤ U := apply_nonneg N _
  have hV : 0 ≤ V := apply_nonneg N _
  have hΦ : 0 ≤ Φ := apply_nonneg N _
  have hel : 0 ≤ q.ε * q.lam := mul_nonneg q.eps_pos.le hl.le
  have hp := h.nonneg
  have b₀ : |⟪joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u',
      u + η w + (q.ε * q.lam) • f⟫_ℝ| ≤
        (4 + 3 * j) * (δ * p) * U * (U + D * q.lam * V + q.ε * q.lam * Φ) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · refine e₀.trans ((mul_le_mul_of_nonneg_left nu (by positivity)).trans_eq (by ring))
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add nu ?_)) ?_)
      · exact (η.le_of_opNorm_le hηX.norm_le w).trans (mul_le_mul_of_nonneg_left nw hDl)
      · rw [norm_smul, Real.norm_of_nonneg hel]
        exact mul_le_mul_of_nonneg_left nf hel
  have b₂ := e₂.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) nu 2)
    (mul_nonneg hp hDl)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul nu nw
      (norm_nonneg _) hU) hp) (by positivity)))
  have b₃ : |q.ε * q.lam * ⟪joinedBasicLarge Q P P' j u u', f⟫_ℝ| ≤
      q.ε * q.lam * (p * U ^ 2 + j * (p * (U * Φ))) := by
    rw [abs_mul, abs_of_nonneg hel]
    refine mul_le_mul_of_nonneg_left (e₃.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u) nu 2) hp) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul nu nf (norm_nonneg _) hU) hp) hj))) hel
  have hsum : ⟪joinedBasicLarge A P P' j u u', u + η w + (q.ε * q.lam) • f⟫_ℝ -
      ((j : ℝ) + 1 / 2) * ⟪P' (Q u), Q u⟫_ℝ =
        ⟪joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u',
          u + η w + (q.ε * q.lam) • f⟫_ℝ + ⟪joinedBasicLarge Q P P' j u u', η w⟫_ℝ +
            q.ε * q.lam * ⟪joinedBasicLarge Q P P' j u u', f⟫_ℝ := by
    rw [← e₁, inner_sub_left, inner_add_right (joinedBasicLarge Q P P' j u u'), inner_add_right
      (joinedBasicLarge Q P P' j u u'), real_inner_smul_right]
    ring
  rw [hint, hsum, basicRadialError]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b₀ b₂)) b₃)

end JoinedParams

end NLW
