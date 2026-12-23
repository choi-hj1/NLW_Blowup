module

public import NLW.Radial.JoinedEnergyClosure
public import NLW.Radial.BallForcingDensity
public import NLW.Radial.ShellModeContinuation
public import NLW.Radial.OuterCoefficientExtension
public import NLW.Angular.SourceTime
public import Mathlib.Analysis.InnerProductSpace.l2Space

import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Coordinate changes and radial jets on joined annuli -/

public section

open Function Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace NLW

/-- The outer coordinate differentiated with respect to physical radius. -/
theorem hasDerivAt_annularOuterCoordinate (ε α L ξ : ℝ) :
    HasDerivAt (radialOuterCoordinate ε α L id) (-(2 * radialKappa α L ξ / ε)) ξ := by
  change HasDerivAt (fun x ↦ (radialKappa α L x - 1) / ε) _ ξ
  simpa only [neg_mul, neg_div] using
    (((hasDerivAt_radial_kappa α L ξ).sub_const 1).div_const ε)

/-- The common annular chart applying the radial phase shift before reading the outer field. -/
@[expose] noncomputable def joinedAnnularChart
    (ε α L : ℝ) (Ω : ℝ × ℝ) (H : ℝ → ℝ)
    (z : ℝ × (OuterTorus × UnitSphere)) : ℝ × (OuterTorus × UnitSphere) :=
  (radialOuterCoordinate ε α L id z.1,
    z.2.1 + outerPhaseShift (ε⁻¹ • Ω) (H z.1), z.2.2)

/-- The chart carries the absolute radial Jacobian times scaled spherical area
to the outer product measure. -/
theorem measurePreserving_joinedAnnularChart
    {ε α L R a b : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H) :
    MeasurePreserving (joinedAnnularChart ε α L Ω H)
      (((volume.restrict (Icc a b)).withDensity
        (fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε))).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure))
      ((volume.restrict (radialOuterCoordinate ε α L id '' Icc a b)).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)) := by
  let X := radialOuterCoordinate ε α L id
  let J := fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε)
  have hd (ξ : ℝ) := hasDerivAt_annularOuterCoordinate ε α L ξ
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun ξ ↦ (hd ξ).continuousAt
  have hpos (ξ : ℝ) : 0 < 2 * radialKappa α L ξ / ε :=
    div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε
  have hinj : Injective X :=
    (strictAnti_of_deriv_neg fun ξ ↦ by rw [(hd ξ).deriv]; exact neg_neg_of_pos (hpos ξ)).injective
  have hX : MeasurePreserving X ((volume.restrict (Icc a b)).withDensity J)
      (volume.restrict (X '' Icc a b)) := by
    refine ⟨hc.measurable, ?_⟩
    convert map_withDensity_abs_det_fderiv_eq_addHaar volume
        (s := Icc a b) measurableSet_Icc.nullMeasurableSet
        (fun ξ _ ↦ (hd ξ).hasFDerivAt.hasFDerivWithinAt) hinj.injOn using 3
    ext ξ
    rw [ContinuousLinearMap.det_toSpanSingleton, abs_neg, abs_of_pos (hpos ξ)]
  have : IsFiniteMeasure ((volume.restrict (Icc a b)).withDensity J) := by
    constructor
    have he := hX.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at he
    rw [he]
    exact (isCompact_Icc.image hc).measure_lt_top
  unfold joinedAnnularChart
  refine hX.skew_product
    (g := fun ξ (z : OuterTorus × UnitSphere) ↦ (z.1 + outerPhaseShift (ε⁻¹ • Ω) (H ξ), z.2)) ?_ ?_
  · have hphase : Continuous (fun ξ ↦ outerPhaseShift (ε⁻¹ • Ω) (H ξ)) := by
      unfold outerPhaseShift
      exact ((AddCircle.continuous_mk' 1).comp (hH.const_mul _)).prodMk
        ((AddCircle.continuous_mk' 1).comp (hH.const_mul _))
    exact ((measurable_fst.comp measurable_snd).add (hphase.measurable.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)
  · apply ae_of_all
    intro ξ
    have ht : MeasurePreserving (fun θ : OuterTorus ↦ θ + outerPhaseShift (ε⁻¹ • Ω) (H ξ))
        outerTorusMeasure outerTorusMeasure :=
      (measurePreserving_add_right (volume : Measure UnitAddCircle)
        (outerPhaseShift (ε⁻¹ • Ω) (H ξ)).1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle)
        (outerPhaseShift (ε⁻¹ • Ω) (H ξ)).2)
    exact ((ht.prod (MeasurePreserving.id sphereProb)).smul_measure _).map_eq

/-- A radial shift differentiates in the scaled phase direction, in addition
to the derivative through the outer radius. -/
theorem hasDerivAt_joinedAnnularPhase
    {ε α L ξ H' : ℝ} (Ω : ℝ × ℝ) (θ : OuterTorus) {H : ℝ → ℝ}
    {F : ℝ → OuterTorus → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hH : HasDerivAt H H' ξ)
    (hF : HasFDerivAt
      (fun p : ℝ × ℝ ↦ F p.1 (θ + outerPhaseShift (ε⁻¹ • Ω) p.2)) D
      (radialOuterCoordinate ε α L id ξ, H ξ)) :
    HasDerivAt (fun r ↦ F (radialOuterCoordinate ε α L id r)
        (θ + outerPhaseShift (ε⁻¹ • Ω) (H r)))
      (-(2 * radialKappa α L ξ / ε) * D (1, 0) + H' * D (0, 1)) ξ := by
  have h := hF.comp_hasDerivAt ξ ((hasDerivAt_annularOuterCoordinate ε α L ξ).prodMk hH)
  change HasDerivAt _ (D (-(2 * radialKappa α L ξ / ε), H')) ξ at h
  have he : (-(2 * radialKappa α L ξ / ε), H') =
      (-(2 * radialKappa α L ξ / ε)) • ((1 : ℝ), (0 : ℝ)) +
        H' • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

/-- Normal integration-by-parts terms cancel for matching fluxes and a test
that vanishes at the exterior ends. -/
theorem integral_joinedAnnular_flux_parts
    {a c b : ℝ} {φ φ' U V U' V' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hU : ∀ x ∈ uIcc a c, HasDerivWithinAt U (U' x) (uIcc a c) x)
    (hV : ∀ x ∈ uIcc c b, HasDerivWithinAt V (V' x) (uIcc c b) x)
    (hφ' : Continuous φ') (hU' : IntervalIntegrable U' volume a c)
    (hV' : IntervalIntegrable V' volume c b)
    (ha : φ a = 0) (hb : φ b = 0) (hc : U c = V c) :
    (∫ x in a..c, φ x * U' x) + (∫ x in c..b, φ x * V' x) =
      -((∫ x in a..c, φ' x * U x) + (∫ x in c..b, φ' x * V x)) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x _ ↦ (hφ x).hasDerivWithinAt) hU (hφ'.intervalIntegrable a c) hU',
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x _ ↦ (hφ x).hasDerivWithinAt) hV (hφ'.intervalIntegrable c b) hV',
    ha, hb, hc]
  ring

/-- The unweighted hyperbolic annular measure in radial and angular
coordinates, using normalized angular measure. -/
@[expose] noncomputable def joinedAnnularBallMeasure (a b : ℝ) :
    Measure (ℝ × (OuterTorus × UnitSphere)) :=
  ((volume.restrict (Icc a b)).withDensity
    (fun ξ ↦ ENNReal.ofReal (Real.sinh ξ ^ 2))).prod outerTransverseMeasure

/-- The physical density is bounded by a finite multiple of the radial
Jacobian times the scaled spherical density. -/
theorem exists_joinedAnnularBallMeasure_le
    {ε α L R a b : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hR : R ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ joinedAnnularBallMeasure a b ≤ ENNReal.ofReal C •
      (((volume.restrict (Icc a b)).withDensity
        (fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε))).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)) := by
  let J := fun ξ ↦ 2 * radialKappa α L ξ / ε
  have hj (ξ : ℝ) : 0 < J ξ :=
    div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε
  have hJ : Continuous J := by
    unfold J radialKappa
    fun_prop
  have hR₂ : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  let ratio := fun ξ ↦ Real.sinh ξ ^ 2 / (R ^ 2 * J ξ)
  have hr : Continuous ratio :=
    (Real.continuous_sinh.pow 2).div (hJ.const_mul _) (fun ξ ↦ (mul_pos hR₂ (hj ξ)).ne')
  obtain ⟨ξ₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hr.continuousOn
  refine ⟨ratio ξ₀, div_nonneg (sq_nonneg _) (mul_pos hR₂ (hj ξ₀)).le, ?_⟩
  rw [joinedAnnularBallMeasure, Measure.prod_smul_right, smul_smul,
    ← Measure.prod_smul_left, ← withDensity_smul _
      hJ.measurable.ennreal_ofReal]
  apply Measure.prod_mono _ le_rfl
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with ξ hξ
  have he := (div_le_iff₀ (mul_pos hR₂ (hj ξ))).mp (hmax hξ)
  change ENNReal.ofReal (Real.sinh ξ ^ 2) ≤
    (ENNReal.ofReal (ratio ξ₀) * ENNReal.ofReal (R ^ 2)) * ENNReal.ofReal (J ξ)
  have hratio : 0 ≤ ratio ξ₀ := div_nonneg (sq_nonneg _) (mul_pos hR₂ (hj ξ₀)).le
  rw [mul_assoc, ← ENNReal.ofReal_mul hR₂.le, ← ENNReal.ofReal_mul hratio]
  exact ENNReal.ofReal_le_ofReal he

/-- The pullback from the scaled outer annulus to the physical annulus, on
scalar or vector-valued energy and source slots. -/
noncomputable def joinedAnnularPullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε α L R a b C : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H)
    (hC : joinedAnnularBallMeasure a b ≤ ENNReal.ofReal C •
      (((volume.restrict (Icc a b)).withDensity
        (fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε))).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure))) :
    Lp E 2 ((volume.restrict (radialOuterCoordinate ε α L id '' Icc a b)).prod
      (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)) →L[ℝ]
      Lp E 2 (joinedAnnularBallMeasure a b) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hC).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (joinedAnnularChart ε α L Ω H)
      (measurePreserving_joinedAnnularChart hε hα hL Ω hH)).toContinuousLinearMap

/-- For a complex Fourier and spherical mode in divergence form, the source
through order m gives m+2 radial derivatives of the position and m+1 of
the flux, up to both ends of the closed interval. -/
theorem IsComplexShellMode.contDiffOn_radialJets
    {a b : ℝ} (hab : a < b) {P : ℝ → ℝ} {D : ℂ} {V g F J : ℝ → ℂ}
    (h : IsComplexShellMode a b P D V g F J)
    (hP : ContDiffOn ℝ ∞ (fun x ↦ (P x : ℂ)) (Icc a b))
    (hP₀ : ∀ x ∈ Icc a b, P x ≠ 0) (hV : ContDiffOn ℝ ∞ V (Icc a b))
    {m : ℕ} (hg : ContDiffOn ℝ m g (Icc a b)) :
    ContDiffOn ℝ ((m : ℕ∞ω) + 1 + 1) F (Icc a b) ∧
      ContDiffOn ℝ ((m : ℕ∞ω) + 1) J (Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have hvel (x : ℝ) (hx : x ∈ Icc a b) := h.hasDerivWithinAt_position x hx
  have hflux (x : ℝ) (hx : x ∈ Icc a b) := h.hasDerivWithinAt_flux x hx
  have gain (n : ℕ) (u u' : ℝ → ℂ)
      (hd : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
      (hs : ContDiffOn ℝ n u' (Icc a b)) : ContDiffOn ℝ ((n : ℕ∞ω) + 1) u (Icc a b) :=
    (contDiffOn_succ_iff_derivWithin hu).mpr
      ⟨fun x hx ↦ (hd x hx).differentiableWithinAt, by simp,
        hs.congr (fun x hx ↦ (hd x hx).derivWithin (hu x hx))⟩
  have hvel_reg (n : ℕ) (hj : ContDiffOn ℝ n J (Icc a b)) :
      ContDiffOn ℝ n (fun x ↦ J x / (P x : ℂ)) (Icc a b) := by
    have hi := (hP.of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).inv
      (fun x hx ↦ Complex.ofReal_ne_zero.mpr (hP₀ x hx))
    simpa only [div_eq_mul_inv, Pi.inv_apply] using hj.mul hi
  have step (n : ℕ) (hs : ContDiffOn ℝ n g (Icc a b))
      (hf : ContDiffOn ℝ n F (Icc a b)) (hj : ContDiffOn ℝ n J (Icc a b)) :
      ContDiffOn ℝ ((n : ℕ∞ω) + 1) F (Icc a b) ∧
        ContDiffOn ℝ ((n : ℕ∞ω) + 1) J (Icc a b) :=
    ⟨gain n _ _ hvel (hvel_reg n hj),
      gain n _ _ hflux
        ((hs.sub (contDiffOn_const.mul (hvel_reg n hj))).add
          ((hV.of_le (by simp)).mul hf))⟩
  have hall : ContDiffOn ℝ ((m : ℕ∞ω) + 1) F (Icc a b) ∧
      ContDiffOn ℝ ((m : ℕ∞ω) + 1) J (Icc a b) := by
    induction m with
    | zero =>
      exact step 0 hg (contDiffOn_zero.mpr fun x hx ↦ (hvel x hx).continuousWithinAt)
        (contDiffOn_zero.mpr fun x hx ↦ (hflux x hx).continuousWithinAt)
    | succ n ih =>
      have hprev := ih (hg.of_le (by exact_mod_cast Nat.le_succ n))
      exact step (n + 1) hg hprev.1 hprev.2
  exact ⟨gain (m + 1) _ _ hvel (hvel_reg (m + 1) hall.2), hall.2⟩

/-- One-sided derivatives over two closed intervals join whenever they give a
single derivative at the common endpoint. -/
theorem hasDerivWithinAt_Icc_of_adjacent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {u u' : ℝ → E}
    (hl : ∀ x ∈ Icc a c, HasDerivWithinAt u (u' x) (Icc a c) x)
    (hr : ∀ x ∈ Icc c b, HasDerivWithinAt u (u' x) (Icc c b) x)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt u (u' x) (Icc a b) x := by
  rcases lt_trichotomy x c with hlc | rfl | hrc
  · apply (hasDerivWithinAt_inter (Iio_mem_nhds hlc)).mp
    exact (hl x ⟨hx.1, hlc.le⟩).mono (fun _ hy ↦ ⟨hy.1.1, hy.2.le⟩)
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (hl x ⟨hac, le_rfl⟩).union (hr x ⟨le_rfl, hcb⟩)
  · apply (hasDerivWithinAt_inter (Ioi_mem_nhds hrc)).mp
    exact (hr x ⟨hrc.le, hx.2⟩).mono (fun _ hy ↦ ⟨hy.2.le, hy.1.2⟩)

/-- Two restrictions of the common mode obey the same divergence-form ODE
on their union, including the seam. -/
theorem IsComplexShellMode.of_adjacent {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {P : ℝ → ℝ} {D : ℂ} {V g F J : ℝ → ℂ}
    (hl : IsComplexShellMode a c P D V g F J)
    (hr : IsComplexShellMode c b P D V g F J) :
    IsComplexShellMode a b P D V g F J :=
  ⟨fun _ ↦ hasDerivWithinAt_Icc_of_adjacent hac hcb
      hl.hasDerivWithinAt_position hr.hasDerivWithinAt_position,
    fun _ ↦ hasDerivWithinAt_Icc_of_adjacent hac hcb
      hl.hasDerivWithinAt_flux hr.hasDerivWithinAt_flux⟩

/-- The exact outer operator is equivariant under each torus translation,
with the same translation applied to the radial and temporal jets. -/
theorem OuterCoefficients.operator_outerOrbitFields_translate
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    (F U V : ℝ → OuterTorus → Space → ℝ) (θ σ : OuterTorus)
    (y : UnitSphere) (x t : ℝ) :
    c.operator (outerOrbitFields R Ω
      (fun r ζ ↦ F r (ζ + σ)) (fun r ζ ↦ U r (ζ + σ))
      (fun r ζ ↦ V r (ζ + σ)) θ y) x t =
    c.operator (outerOrbitFields R Ω F U V (θ + σ) y) x t := by
  have hshift (s : ℝ) : (θ + outerPhaseShift Ω s) + σ = (θ + σ) + outerPhaseShift Ω s :=
    add_right_comm _ _ _
  simp only [OuterCoefficients.operator, outerOrbitFields, hshift]

/-- A common finite set of Hilbert coordinates approximates any finite family
of jets in the same Hilbert space. This applies to a direct sum of chart
norms, with separate coordinates for either side. -/
theorem tendsto_joinedAnnular_hilbertSums
    {ι K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (u : K → E) :
    Tendsto (fun s : Finset ι ↦ fun k ↦ ∑ i ∈ s, (b.repr (u k) i) • b i)
      atTop (𝓝 u) :=
  tendsto_pi_nhds.mpr fun k ↦ b.hasSum_repr (u k)

/-- For sufficiently small rounded scales the exact shell coefficients give
radial regularity through the artificial left endpoint. The divergence
form of the equation uses the source only through the prescribed order. -/
theorem eventually_radialOuterCoefficients_shellMode_radialJets {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let a := -3 * radialCut ε / ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          let c := radialOuterCoefficients ε ℓ α v
          a < c.xc → ∀ (l m : ℕ) (ν : ℝ) (g F J : ℝ → ℂ),
            IsComplexShellMode a c.xc c.P (shellFourierDrift ε ν c.k c.B)
              (shellFourierPotential l (radialOuterRadius ε ℓ α) c.b c.q) g F J →
            ContDiffOn ℝ m g (Icc a c.xc) →
            ContDiffOn ℝ ((m : ℕ∞ω) + 1 + 1) F (Icc a c.xc) ∧
              ContDiffOn ℝ ((m : ℕ∞ω) + 1) J (Icc a c.xc) := by
  filter_upwards [eventually_radialOuterCoefficients hℓ, self_mem_nhdsWithin]
    with ε he hε
  intro L a α hα hα₁ hround hlog v hv hode href c ha l m ν g F J hmode hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcoef, _⟩ := he α hα hα₁ hround hlog v hv hode href
  have hP : ContDiffOn ℝ ∞ c.P (Icc a c.xc) :=
    fun x hx ↦ (hcoef x hx).1.contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ c.b (Icc a c.xc) :=
    fun x hx ↦ (hcoef x hx).2.1.contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ c.q (Icc a c.xc) :=
    fun x hx ↦ (hcoef x hx).2.2.1.contDiffWithinAt
  have hp₀ (x : ℝ) (hx : x ∈ Icc a c.xc) : c.P x ≠ 0 := by
    have hsmall : 0 < min 1 (ℓ / 16) := lt_min zero_lt_one (by positivity)
    exact ((mul_pos hsmall (sq_pos_of_pos hε)).trans_le (hcoef x hx).2.2.2.1).ne'
  apply hmode.contDiffOn_radialJets ha (Complex.ofRealCLM.contDiff.comp_contDiffOn hP) hp₀ _ hg
  unfold shellFourierPotential
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((((hb.mul contDiffOn_const).mul contDiffOn_const).div_const _).add hq)

/-- The bounded coordinate pullback has the expected almost-everywhere
representative on the physical annulus. -/
theorem coeFn_joinedAnnularPullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε α L R a b C : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H)
    (hC : joinedAnnularBallMeasure a b ≤ ENNReal.ofReal C •
      (((volume.restrict (Icc a b)).withDensity
        (fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε))).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)))
    (f : Lp E 2 ((volume.restrict (radialOuterCoordinate ε α L id '' Icc a b)).prod
      (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure))) :
    joinedAnnularPullback hε hα hL Ω hH hC f =ᵐ[joinedAnnularBallMeasure a b]
      f ∘ joinedAnnularChart ε α L Ω H := by
  refine (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hC _).trans ?_
  exact (Measure.absolutelyContinuous_of_le_smul hC).ae_eq
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_joinedAnnularChart hε hα hL Ω hH))

private theorem memLp_top_joinedAnnular_radial {a b : ℝ} {q : ℝ → ℝ}
    (hq : Continuous q) : MemLp (fun z ↦ q z.1) ⊤ (joinedAnnularBallMeasure a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hq.norm.continuousOn
  apply memLp_top_of_bound (hq.comp continuous_fst).aestronglyMeasurable M
  have hrad : ∀ᵐ r ∂(volume.restrict (Icc a b)).withDensity
      (fun ξ ↦ ENNReal.ofReal (Real.sinh ξ ^ 2)), r ∈ Icc a b :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Icc)
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hrad] with z hz
  exact hM (mem_image_of_mem _ hz)

/-- Multiplication by a continuous radial factor is bounded on every energy
or source slot on a closed physical annulus. -/
noncomputable def joinedAnnularRadialMultiplier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {q : ℝ → ℝ} (hq : Continuous q) :
    Lp E 2 (joinedAnnularBallMeasure a b) →L[ℝ] Lp E 2 (joinedAnnularBallMeasure a b) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (joinedAnnularBallMeasure a b) ⊤ 2 2
    ((memLp_top_joinedAnnular_radial (a := a) (b := b) hq).toLp _)

/-- Evaluation of the radial multiplier on an energy or source slot. -/
theorem coeFn_joinedAnnularRadialMultiplier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {q : ℝ → ℝ} (hq : Continuous q) (f : Lp E 2 (joinedAnnularBallMeasure a b)) :
    joinedAnnularRadialMultiplier hq f =ᵐ[joinedAnnularBallMeasure a b]
      fun z ↦ q z.1 • f z := by
  let h := memLp_top_joinedAnnular_radial (a := a) (b := b) hq
  have hh := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).coeFn_holder (r := 2) (h.toLp _) f
  filter_upwards [hh, h.coeFn_toLp] with z hz hqz
  exact hz.trans (by rw [hqz]; rfl)

/-- Undoing the conjugation in the physical overlap identifies vanishing of
the two residuals, with the acoustic source converted by the same factor as
the radial operator. -/
theorem joined_overlap_operator_eq_source_iff {ε ℓ α r d B O : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hd : d ≠ 0) (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hclock : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere)
    (hres : B = (2 * α * radialKappa α (ε ^ 2 * ℓ) (ξ r)) * O) :
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u ↦ radialA α (v (ξ u)))
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let f := outerOrbitFields (radialOuterRadius ε ℓ α) Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) (F ∘ X)
      (fun u θ' y' ↦ -(2 * c.P (X u) / ε) * U (X u) θ' y')
      (fun u θ' y' ↦ V (X u) θ' y' / ε) θ y
    OuterHasDerivatives c f (X r) 0 →
      (c.operator f (X r) 0 = d * ε * O ↔
        b.operator g r 0 / (d * radialA α (v (ξ r))) = B / (α * ε / 2)) := by
  intro c b X f g hjet
  have he := joined_overlap_operator_source hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hd hphysical
    hclock Ω F U V θ y hres hjet
  change c.operator f (X r) 0 - d * ε * O =
    (d * ε ^ 2 / (4 * radialKappa α (ε ^ 2 * ℓ) (ξ r))) *
      (b.operator g r 0 / (d * radialA α (v (ξ r))) - B / (α * ε / 2)) at he
  have hz : d * ε ^ 2 / (4 * radialKappa α (ε ^ 2 * ℓ) (ξ r)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hd (pow_ne_zero _ hε.ne'))
      (mul_ne_zero (by norm_num) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hphysical).ne')
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hz, sub_eq_zero]

/-- The ambient formula for the spherical Laplacian is invariant under
precomposition by an orthogonal change of spatial coordinates. -/
theorem sphericalLaplaceAt_comp_linearIsometryEquiv {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (Q : Space ≃ₗᵢ[ℝ] Space) (y : Space) :
    sphericalLaplaceAt (F ∘ Q) y = sphericalLaplaceAt F (Q y) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let T : Space →L[ℝ] Space := Q.toContinuousLinearEquiv.toContinuousLinearMap
  change sphericalLaplaceAt (F ∘ T) y = sphericalLaplaceAt F (Q y)
  have h₂ := T.iteratedFDeriv_comp_right hF y (i := 2) (by simp)
  have h₁ := fderiv_comp y (hF.differentiable (by simp) (T y)) T.differentiableAt
  have hyy : iteratedFDeriv ℝ 2 (F ∘ T) y ![y, y] = fderiv ℝ (fderiv ℝ (F ∘ T)) y y y := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      (iteratedFDeriv_two_apply (F ∘ T) y ![y, y])
  have hQQ : iteratedFDeriv ℝ 2 F (Q y) ![Q y, Q y] = fderiv ℝ (fderiv ℝ F) (Q y) (Q y) (Q y) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      (iteratedFDeriv_two_apply F (Q y) ![Q y, Q y])
  rw [sphericalLaplaceAt, sphericalLaplaceAt,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map Q),
    ← hyy, ← hQQ, h₂, h₁, T.fderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.comp_apply, OrthonormalBasis.map_apply]
  have het (u : Space) : (fun i : Fin 2 ↦ T (![u, u] i)) = ![Q u, Q u] := by
    funext i
    fin_cases i <;> rfl
  simp only [h₂, ContinuousMultilinearMap.compContinuousLinearMap_apply, het]
  rfl

private theorem contDiff_rotPlane_uncurry (i j : Fin 3) (hij : i ≠ j) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ rotPlane i j hij p.1 p.2) := by
  let toSpace := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  apply toSpace.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  have hc (l : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2 l) := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) l).contDiff.comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Space → Space))
  change ContDiff ℝ ∞ (fun p : ℝ × Space ↦ rotPlane i j hij p.1 p.2 k)
  simp only [rot_plane_apply]
  split_ifs
  · exact ((Real.contDiff_cos.comp contDiff_fst).mul (hc i)).sub
      ((Real.contDiff_sin.comp contDiff_fst).mul (hc j))
  · exact ((Real.contDiff_sin.comp contDiff_fst).mul (hc i)).add
      ((Real.contDiff_cos.comp contDiff_fst).mul (hc j))
  · exact hc k

/-- Each scaled infinitesimal rotation commutes with the exact spherical
Laplacian on smooth ambient representatives. -/
theorem sphericalLaplaceAt_scaledRotation {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (R : ℝ) (i j : Fin 3) (y : UnitSphere) :
    sphericalLaplaceAt (scaledAngularWord R [(i, j)] F) y =
      scaledAngularWord R [(i, j)] (sphericalLaplaceAt F) y := by
  have hA : ContDiff ℝ ∞ (angularDerivative i j F) := contDiff_angular_derivative hF i j
  simp only [scaledAngularWord]
  rw [sphericalLaplaceAt_const_mul _ (hA.contDiffAt.of_le (by simp))]
  congr 1
  by_cases hij : i = j
  · subst j
    have hz : angularDerivative i i F = fun _ ↦ 0 := by
      funext z
      simp only [angularDerivative, sub_self, map_zero]
    rw [hz]
    simp [sphericalLaplaceAt, angularDerivative, fderiv_const_apply]
  let f := fun t z ↦ F (rotPlane i j hij t z)
  have hf : ContDiff ℝ ∞ (uncurry f) := hF.comp (contDiff_rotPlane_uncurry i j hij)
  have hd {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (z : Space) :
      deriv (fun t ↦ G (rotPlane i j hij t z)) 0 = angularDerivative i j G z := by
    have hdG := (hG.differentiable (by simp) (rotPlane i j hij 0 z)).hasFDerivAt
    simpa only [rot_plane_zero_apply, angularDerivative, Function.comp_def] using
      (hdG.comp_hasDerivAt 0 (hasDerivAt_rot_plane i j hij 0 z)).deriv
  have h := iteratedDeriv_iterate_sphericalLaplaceAt hf 1 1 0 y
  simp only [iteratedDeriv_one, Function.iterate_one] at h
  have he : (fun t ↦ sphericalLaplaceAt (f t) y) =
      fun t ↦ sphericalLaplaceAt F (rotPlane i j hij t y) :=
    funext fun t ↦ sphericalLaplaceAt_comp_linearIsometryEquiv hF (rotPlane i j hij t) y
  rw [he, hd (contDiff_sphericalLaplaceAt hF)] at h
  have he' : (fun z ↦ deriv (fun s ↦ f s z) 0) = angularDerivative i j F :=
    funext (hd hF)
  rw [he'] at h
  exact h.symm

/-- A phase translation multiplies the separated mode by its scalar character.
The angle and spherical factors therefore have the same labels in the two charts. -/
theorem ballTimeCharacter_translate (k : ℤ × ℤ) (θ σ : OuterTorus) :
    ballTimeCharacter k (θ + σ) = ballTimeCharacter k θ * ballTimeCharacter k σ := by
  simp only [ballTimeCharacter_apply, Prod.fst_add, Prod.snd_add, AddCircle.fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- Differentiation along any torus direction acts diagonally on the Fourier
characters. The coordinate directions give the two separate phase derivatives. -/
theorem hasDerivAt_ballTimeCharacter_translate (k : ℤ × ℤ) (Ω : ℝ × ℝ)
    (θ : OuterTorus) (t : ℝ) :
    HasDerivAt (fun s ↦ ballTimeCharacter k (θ + outerPhaseShift Ω s))
      ((Complex.I * (↑(2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)) : ℂ)) *
        ballTimeCharacter k (θ + outerPhaseShift Ω t)) t := by
  let w : ℂ := Complex.I * (↑(2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)) : ℂ)
  have hphase (s : ℝ) : ballTimeCharacter k (θ + outerPhaseShift Ω s) =
      ballTimeCharacter k θ * Complex.exp (w * (s : ℂ)) := by
    rw [ballTimeCharacter_translate, ballTimeCharacter_outerPhaseShift]
  rw [show (fun s ↦ ballTimeCharacter k (θ + outerPhaseShift Ω s)) =
    (fun s : ℝ ↦ ballTimeCharacter k θ * Complex.exp (w * (s : ℂ))) from funext hphase,
    hphase]
  have hz := (Complex.hasDerivAt_exp (w * (t : ℂ))).comp (t : ℂ)
    (hasDerivAt_const_mul (x := (t : ℂ)) w)
  exact (hz.comp_ofReal.const_mul (ballTimeCharacter k θ)).congr_deriv (by
    change ballTimeCharacter k θ * (Complex.exp (w * (t : ℂ)) * w) =
      w * (ballTimeCharacter k θ * Complex.exp (w * (t : ℂ)))
    ring)

/-- Each exact radial mode equation is invariant under a constant complex
multiplier on its position, flux and source. -/
theorem IsComplexShellMode.const_mul {a b : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g F J : ℝ → ℂ}
    (h : IsComplexShellMode a b P D V g F J) (z : ℂ) :
    IsComplexShellMode a b P D V (fun x ↦ z * g x)
      (fun x ↦ z * F x) (fun x ↦ z * J x) := by
  constructor
  · intro x hx
    simpa only [mul_div_assoc] using (h.hasDerivWithinAt_position x hx).const_mul z
  · intro x hx
    convert (h.hasDerivWithinAt_flux x hx).const_mul z using 1
    simp only [mul_div_assoc, mul_add, mul_sub]
    ring

/-- Matching position and flux traces give a single solution on a closed
annulus. Both halves are written in the common radial coordinate and use
the same source there. -/
theorem IsComplexShellMode.piecewise_Iic {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {P : ℝ → ℝ} {D : ℂ} {V g Fl Fr Jl Jr : ℝ → ℂ}
    (hl : IsComplexShellMode a c P D V g Fl Jl)
    (hr : IsComplexShellMode c b P D V g Fr Jr)
    (hF : Fl c = Fr c) (hJ : Jl c = Jr c) :
    IsComplexShellMode a b P D V g ((Iic c).piecewise Fl Fr) ((Iic c).piecewise Jl Jr) := by
  let F := (Iic c).piecewise Fl Fr
  let J := (Iic c).piecewise Jl Jr
  have hleft (u v : ℝ → ℂ) : EqOn ((Iic c).piecewise u v) u (Icc a c) :=
    fun _ hx ↦ piecewise_eq_of_mem (Iic c) u v hx.2
  have hright (u v : ℝ → ℂ) (huv : u c = v c) :
      EqOn ((Iic c).piecewise u v) v (Icc c b) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | he
    · subst x
      exact (piecewise_eq_of_mem (Iic c) u v (show c ∈ Iic c from le_rfl)).trans huv
    · exact piecewise_eq_of_notMem (Iic c) u v (not_le.mpr he)
  have hrestrict {s t : ℝ} {G K : ℝ → ℂ}
      (hm : IsComplexShellMode s t P D V g G K)
      (hf : EqOn F G (Icc s t)) (hj : EqOn J K (Icc s t)) :
      IsComplexShellMode s t P D V g F J := by
    constructor
    · intro x hx
      simpa only [hj hx] using
        (hm.hasDerivWithinAt_position x hx).congr (fun _ hz ↦ hf hz) (hf hx)
    · intro x hx
      simpa only [hf hx, hj hx] using
        (hm.hasDerivWithinAt_flux x hx).congr (fun _ hz ↦ hj hz) (hj hx)
  exact IsComplexShellMode.of_adjacent hac hcb
    (hrestrict hl (hleft Fl Fr) (hleft Jl Jr))
    (hrestrict hr (hright Fl Fr hF) (hright Jl Jr hJ))

/-- The exact outer operator is equivariant under a fixed rotation of the
spatial coordinates, with the radial and phase derivatives left in their
native coordinates. -/
theorem OuterCoefficients.operator_outerOrbitFields_rotate
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    (F U V : ℝ → OuterTorus → Space → ℝ) (θ : OuterTorus)
    (y : UnitSphere) (x t : ℝ) (Q : Space ≃ₗᵢ[ℝ] Space)
    (hF : ContDiff ℝ ∞ (F x (θ + outerPhaseShift Ω t))) :
    let Qy : UnitSphere := ⟨Q y, mem_sphere_zero_iff_norm.mpr
      ((Q.norm_map y).trans (mem_sphere_zero_iff_norm.mp y.property))⟩
    c.operator (outerOrbitFields R Ω
      (fun r ζ ↦ F r ζ ∘ Q) (fun r ζ ↦ U r ζ ∘ Q) (fun r ζ ↦ V r ζ ∘ Q) θ y) x t =
    c.operator (outerOrbitFields R Ω F U V θ Qy) x t := by
  intro Qy
  have hFQ : ContDiff ℝ ∞ (F x (θ + outerPhaseShift Ω t) ∘ Q) :=
    hF.comp Q.toContinuousLinearEquiv.contDiff
  have hLap :
      sphereLaplacian (fun z : UnitSphere ↦ F x (θ + outerPhaseShift Ω t) (Q z)) y =
        sphereLaplacian (fun z : UnitSphere ↦ F x (θ + outerPhaseShift Ω t) z) Qy := by
    rw [show (fun z : UnitSphere ↦ F x (θ + outerPhaseShift Ω t) (Q z)) =
      (fun z : UnitSphere ↦ (F x (θ + outerPhaseShift Ω t) ∘ Q) z) from rfl,
      sphereLaplacian_restrict hFQ, sphereLaplacian_restrict hF,
      sphericalLaplaceAt_comp_linearIsometryEquiv hF Q]
  simp only [OuterCoefficients.operator, outerOrbitFields, Function.comp_apply, hLap, Qy]

/-- Scaled rotations of a solid harmonic restriction keep the same spherical
eigenvalue and therefore the same angular coefficient in the radial ODE. -/
theorem IsSolidHarmonic.sphericalLaplaceAt_scaledRotation {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (R : ℝ) (i j : Fin 3) (y : UnitSphere) :
    sphericalLaplaceAt (scaledAngularWord R [(i, j)] P) y =
      (-(l : ℝ) * ((l : ℝ) + 1)) * scaledAngularWord R [(i, j)] P y := by
  have he : sphericalLaplaceAt P = fun z ↦ (-(l : ℝ) * ((l : ℝ) + 1)) * P z := by
    funext z
    rw [sphericalLaplaceAt_of_homogeneous hP.contDiff hP.homogeneous,
      hP.laplacian_eq_zero, zero_sub, neg_mul, neg_mul]
  rw [NLW.sphericalLaplaceAt_scaledRotation hP.contDiff, he,
    scaledAngularWord_const_mul R _ _ hP.contDiff]

end NLW
