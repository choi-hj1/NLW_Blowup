module

public import NLW.Radial.JoinPairings

import NLW.Radial.OuterTrace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer multiplier norm and source pairing

The left Dirichlet condition controls the zero-order part of the test.
The remaining terms use the radial and phase derivatives in the outer energy.
-/

public section

open Function MeasureTheory Set
open scoped Interval NNReal

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The L² norm with density `ρ` in the radial and transverse measure of
the outer cylinder. -/
@[expose] noncomputable def outerWeightedL2Norm (a b : ℝ) (μ : Measure Transverse)
    (ρ : Space → ℝ) (f : ℝ × Transverse → ℝ) : ℝ :=
  Real.sqrt (∫ z, (∫ x in a..b, ρ z.2 * f (x, z) ^ 2) ∂μ)

private theorem outer_strip_integrable (area : ℝ≥0) {a b : ℝ}
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Integrable f ((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem outer_strip_intervalIntegrable {a b : ℝ} (hab : a ≤ b)
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) (z : Transverse) :
    IntervalIntegrable (fun x => f (x, z)) volume a b :=
  (hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx, mem_univ _⟩)).intervalIntegrable_of_Icc hab

private theorem outer_strip_integral_eq (area : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    (∫ z, (∫ x in a..b, f (x, z)) ∂(area • outerTransverseMeasure)) =
      ∫ q, f q ∂((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_prod_symm f (outer_strip_integrable area hf)).symm

private theorem outer_multiplier_sq_le (c : OuterCoefficients) {a x u v f : ℝ}
    (hε : 0 < c.eps) (hlam : 0 < c.lam) (hK : 0 < c.K)
    (hlength : c.xc - a ≤ 4 * c.K / c.eps) (hx : x ∈ Icc a c.xc) :
    (u + c.eta x * v + c.eps * c.lam * f) ^ 2 ≤
      3 * u ^ 2 + (75 * c.lam ^ 2) * v ^ 2 + (3 * (c.eps * c.lam) ^ 2) * f ^ 2 := by
  have hfrac : 0 ≤ c.eps * (c.xc - x) / c.K :=
    div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hx.2)) hK.le
  have hfrac' : c.eps * (c.xc - x) / c.K ≤ 4 := by
    apply (div_le_iff₀ hK).2
    apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _)
      hε.le).trans
    calc
      _ ≤ c.eps * (4 * c.K / c.eps) := mul_le_mul_of_nonneg_left hlength hε.le
      _ = _ := by field_simp
  have heta : |c.eta x| ≤ 5 * c.lam := by
    rw [OuterCoefficients.eta, abs_mul, abs_neg, abs_of_pos hlam,
      abs_of_nonneg (by linarith only [hfrac])]
    calc
      _ ≤ c.lam * 5 := mul_le_mul_of_nonneg_left (by linarith only [hfrac']) hlam.le
      _ = _ := mul_comm _ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) heta 2
  rw [sq_abs, mul_pow] at hs
  calc
    _ ≤ 3 * u ^ 2 + 3 * (c.eta x * v) ^ 2 + 3 * (c.eps * c.lam * f) ^ 2 := by
      nlinarith only [sq_nonneg (u - c.eta x * v), sq_nonneg (u - c.eps * c.lam * f),
        sq_nonneg (c.eta x * v - c.eps * c.lam * f)]
    _ ≤ _ := by
      rw [mul_pow (c.eta x), mul_pow (c.eps * c.lam)]
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

/-- Cauchy–Schwarz for the actual iterated source pairing with a nonnegative
transverse density. Each factor contributes its weighted L² norm. -/
theorem outer_source_pairing_abs_le (area : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ y : UnitSphere, 0 ≤ ρ y)
    {m h : ℝ × Transverse → ℝ}
    (hm : ContinuousOn m (Icc a b ×ˢ univ)) (hh : ContinuousOn h (Icc a b ×ˢ univ)) :
    |∫ z, (∫ x in a..b, ρ z.2 * m (x, z) * h (x, z)) ∂(area • outerTransverseMeasure)| ≤
      outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ m *
        outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ h := by
  let μ := (volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)
  let w := fun q : ℝ × Transverse => ρ q.2.2
  let f := fun q => Real.sqrt (w q) * m q
  let g := fun q => Real.sqrt (w q) * h q
  have hw : Continuous w :=
    hρ.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hf : ContinuousOn f (Icc a b ×ˢ univ) := hw.sqrt.continuousOn.mul hm
  have hg : ContinuousOn g (Icc a b ×ˢ univ) := hw.sqrt.continuousOn.mul hh
  have hf₂ : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (outer_strip_integrable area hf).aestronglyMeasurable).2
      (outer_strip_integrable area (hf.pow 2))
  have hg₂ : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq (outer_strip_integrable area hg).aestronglyMeasurable).2
      (outer_strip_integrable area (hg.pow 2))
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf₂ : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using hg₂ : MemLp g (ENNReal.ofReal 2) μ)
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at hCS
  have hmul (q : ℝ × Transverse) : f q * g q = w q * m q * h q := by
    calc
      _ = Real.sqrt (w q) ^ 2 * m q * h q := by dsimp only [f, g]; ring
      _ = _ := by rw [Real.sq_sqrt (hρ₀ q.2.2)]
  have hf_sq (q : ℝ × Transverse) : f q ^ 2 = w q * m q ^ 2 := by
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hρ₀ q.2.2)]
  have hg_sq (q : ℝ × Transverse) : g q ^ 2 = w q * h q ^ 2 := by
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hρ₀ q.2.2)]
  rw [outerWeightedL2Norm, outerWeightedL2Norm,
    outer_strip_integral_eq area hab (f := fun q => w q * m q * h q)
      ((hw.continuousOn.mul hm).mul hh),
    outer_strip_integral_eq area hab (f := fun q => w q * m q ^ 2)
      (hw.continuousOn.mul (hm.pow 2)),
    outer_strip_integral_eq area hab (f := fun q => w q * h q ^ 2)
      (hw.continuousOn.mul (hh.pow 2))]
  simp_rw [← hmul, ← hf_sq, ← hg_sq]
  calc
    _ ≤ ∫ q, ‖f q * g q‖ ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = ∫ q, |f q| * |g q| ∂μ := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ _ := hCS

/-- On an outer annulus of length at most `4 K / ε`, the actual multiplier
has weighted norm at most `2 √(Iouter / ε)`. With a nonnegative ball bulk added,
the same constant bounds the norm by `2 𝓑(F)` and the absolute source
pairing by `2 𝓑(F) ‖h‖_{L²(ρ_c)}`. The derivatives and the transverse
area are those of the joined pairing. -/
theorem outer_multiplier_norm_and_source_pairing_le
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    {ρ : Space → ℝ} {F U V : ℝ → OuterTorus → Space → ℝ}
    {a Iball : ℝ}
    (hab : a ≤ c.xc) (hε : 0 < c.eps) (hlam : 0 < c.lam) (hK : 1 ≤ c.K)
    (hsmall : c.lam * c.K ≤ 1 / 250) (hlength : c.xc - a ≤ 4 * c.K / c.eps)
    (hρ : Continuous ρ) (hρ₀ : ∀ y : UnitSphere, 0 ≤ ρ y)
    (hzero : ∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0)
    (hderiv : ∀ x ∈ Ioo a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      HasDerivAt (fun s => (outerOrbitFields R Ω F U V θ y).F s 0)
        ((outerOrbitFields R Ω F U V θ y).U x 0) x) :
    let f := fun z : Transverse => outerOrbitFields R Ω F U V z.1 z.2
    let μ := joinedAngularArea R • outerTransverseMeasure
    let m := fun q : ℝ × Transverse => c.multiplier (f q.2) q.1 0
    (ContinuousOn (fun q : ℝ × Transverse => (f q.2).F q.1 0) (Icc a c.xc ×ˢ univ)) →
    (ContinuousOn (fun q : ℝ × Transverse => (f q.2).U q.1 0) (Icc a c.xc ×ˢ univ)) →
    (ContinuousOn (fun q : ℝ × Transverse => (f q.2).V q.1 0) (Icc a c.xc ×ˢ univ)) →
    (ContinuousOn (fun q : ℝ × Transverse => (f q.2).G q.1 0) (Icc a c.xc ×ˢ univ)) →
    0 ≤ Iball →
    let E := ∫ z, (∫ x in a..c.xc, ρ z.2 *
      ((f z).U x 0 ^ 2 + c.lam / c.K * (f z).V x 0 ^ 2 + c.lam * ‖(f z).G x 0‖ ^ 2)) ∂μ
    let B := Real.sqrt (Iball + c.eps * E) / Real.sqrt c.eps
    outerWeightedL2Norm a c.xc μ ρ m ≤ 2 * Real.sqrt E ∧
      outerWeightedL2Norm a c.xc μ ρ m ≤ 2 * B ∧
      (∀ h : ℝ × Transverse → ℝ, ContinuousOn h (Icc a c.xc ×ˢ univ) →
        |∫ z, (∫ x in a..c.xc, ρ z.2 * m (x, z) * h (x, z)) ∂μ| ≤
          2 * B * outerWeightedL2Norm a c.xc μ ρ h) := by
  intro f μ m hF hU hV hG hIball E B
  let u := fun q : ℝ × Transverse => (f q.2).U q.1 0
  let v := fun q : ℝ × Transverse => (f q.2).V q.1 0
  let p := fun q : ℝ × Transverse => (f q.2).F q.1 0
  let d := fun q : ℝ × Transverse => u q ^ 2 + c.lam / c.K * v q ^ 2 +
    c.lam * ‖(f q.2).G q.1 0‖ ^ 2
  have hK₀ : 0 < c.K := zero_lt_one.trans_le hK
  have hη : Continuous c.eta := by
    unfold OuterCoefficients.eta
    fun_prop
  have hm : ContinuousOn m (Icc a c.xc ×ˢ univ) :=
    (hU.add (((hη.comp continuous_fst).continuousOn.mul hV).add
      (hF.const_mul (c.eps * c.lam)))).congr
      (fun q _ => add_assoc (u q) (c.eta q.1 * v q) (c.eps * c.lam * p q))
  have hd : ContinuousOn d (Icc a c.xc ×ˢ univ) :=
    ((hU.pow 2).add ((hV.pow 2).const_mul _)).add ((hG.norm.pow 2).const_mul _)
  have hw : Continuous (fun q : ℝ × Transverse => ρ q.2.2) :=
    hρ.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hphase : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  have hleft (z : Transverse) : p (a, z) = 0 := by
    simpa only [p, f, outerOrbitFields, hphase, add_zero] using hzero z.1 z.2
  have hKsmall : 0 ≤ c.lam * c.K := mul_nonneg hlam.le hK₀.le
  have hcostV : 75 * c.lam ^ 2 ≤ 4 * (c.lam / c.K) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hK₀).2
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hlam.le, hlam.le]
  have hcostF : (3 * (c.eps * c.lam) ^ 2) * (c.xc - a) ^ 2 ≤ 1 := by
    have hlen := pow_le_pow_left₀ (sub_nonneg.mpr hab) hlength 2
    calc
      _ ≤ (3 * (c.eps * c.lam) ^ 2) * (4 * c.K / c.eps) ^ 2 :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 48 * (c.lam * c.K) ^ 2 := by field_simp; ring
      _ ≤ 1 := by
        have hs := pow_le_pow_left₀ hKsmall hsmall 2
        nlinarith only [hs]
  have hline (z : Transverse) :
      (∫ x in a..c.xc, m (x, z) ^ 2) ≤ 4 * (∫ x in a..c.xc, d (x, z)) := by
    have hsU : IntervalIntegrable (fun x => u (x, z) ^ 2) volume a c.xc :=
      outer_strip_intervalIntegrable hab (hU.pow 2) z
    have hsV : IntervalIntegrable (fun x => v (x, z) ^ 2) volume a c.xc :=
      outer_strip_intervalIntegrable hab (hV.pow 2) z
    have hsF : IntervalIntegrable (fun x => p (x, z) ^ 2) volume a c.xc :=
      outer_strip_intervalIntegrable hab (hF.pow 2) z
    have hsG : IntervalIntegrable (fun x => ‖(f z).G x 0‖ ^ 2) volume a c.xc :=
      outer_strip_intervalIntegrable hab (hG.norm.pow 2) z
    have hprimitive : (∫ x in a..c.xc, p (x, z) ^ 2) ≤
        (c.xc - a) ^ 2 * (∫ x in a..c.xc, u (x, z) ^ 2) :=
      intervalIntegral_sq_le_length_sq_mul_intervalIntegral_sq hab
      (hleft z) ((hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, mem_univ _⟩)))
      (fun x hx => hderiv x hx z.1 z.2)
      (outer_strip_intervalIntegrable hab hU z) hsU
    calc
      _ ≤ ∫ x in a..c.xc, 3 * u (x,z) ^ 2 + (75 * c.lam ^ 2) * v (x,z) ^ 2 +
          (3 * (c.eps * c.lam) ^ 2) * p (x,z) ^ 2 := by
        exact intervalIntegral.integral_mono_on hab (outer_strip_intervalIntegrable hab (hm.pow 2) z)
          (((hsU.const_mul _).add (hsV.const_mul _)).add (hsF.const_mul _))
          (fun _ hx => outer_multiplier_sq_le c hε hlam hK₀ hlength hx)
      _ ≤ 4 * (∫ x in a..c.xc, d (x, z)) := by
        have hu₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
          hab (fun x => sq_nonneg (u (x, z)))
        have hv₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
          hab (fun x => sq_nonneg (v (x, z)))
        have hg₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
          (fun x => sq_nonneg ‖(f z).G x 0‖)
        have hp := mul_le_mul_of_nonneg_left hprimitive
          (show 0 ≤ 3 * (c.eps * c.lam) ^ 2 by positivity)
        rw [← mul_assoc] at hp
        have hp' := mul_le_mul_of_nonneg_right hcostF hu₀
        have hv := mul_le_mul_of_nonneg_right hcostV hv₀
        have hg := mul_nonneg hlam.le hg₀
        change _ ≤ 4 * (∫ x in a..c.xc, u (x,z) ^ 2 + c.lam / c.K * v (x,z) ^ 2 +
          c.lam * ‖(f z).G x 0‖ ^ 2)
        rw [intervalIntegral.integral_add
              ((hsU.const_mul _).add (hsV.const_mul _)) (hsF.const_mul _),
          intervalIntegral.integral_add (hsU.const_mul _) (hsV.const_mul _),
          intervalIntegral.integral_add (hsU.add (hsV.const_mul _)) (hsG.const_mul _),
          intervalIntegral.integral_add hsU (hsV.const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
        linarith only [hp, hp', hv, hg]
  have hn : outerWeightedL2Norm a c.xc μ ρ m ≤ 2 * Real.sqrt E := by
    have hsq : (∫ z, (∫ x in a..c.xc, ρ z.2 * m (x,z) ^ 2) ∂μ) ≤ 4 * E := by
      have hi {J : ℝ × Transverse → ℝ} (hJ : ContinuousOn J (Icc a c.xc ×ˢ univ)) :
          Integrable (fun z => ∫ x in a..c.xc, J (x, z)) μ := by
        simp_rw [intervalIntegral.integral_of_le hab]
        exact (outer_strip_integrable (joinedAngularArea R) hJ).integral_prod_right
      rw [← integral_const_mul]
      apply integral_mono (hi (hw.continuousOn.mul (hm.pow 2)))
        ((hi (hw.continuousOn.mul hd)).const_mul _)
      intro z
      change (∫ x in a..c.xc, ρ z.2 * m (x,z) ^ 2) ≤
        4 * (∫ x in a..c.xc, ρ z.2 * d (x,z))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [mul_left_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hline z) (hρ₀ z.2)
    unfold outerWeightedL2Norm
    have hfour : Real.sqrt 4 = 2 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by norm_num), hfour])
  have hEB : Real.sqrt E ≤ B := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hε)).2
    rw [mul_comm, ← Real.sqrt_mul hε.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hIball)
  have hnB := hn.trans (mul_le_mul_of_nonneg_left hEB (by norm_num))
  refine ⟨hn, hnB, fun h hh => ?_⟩
  exact (outer_source_pairing_abs_le (joinedAngularArea R) hab hρ hρ₀ hm hh).trans
    (mul_le_mul_of_nonneg_right hnB (Real.sqrt_nonneg _))

end NLW
