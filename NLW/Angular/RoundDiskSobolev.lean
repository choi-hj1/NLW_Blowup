module

public import NLW.Angular.ChartIsometry
public import NLW.Angular.ChordAngle
public import NLW.Angular.RotationWords
import NLW.Angular.ProjectionArea
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise estimates on round disks

A square ending at the evaluation point lies in the original projection disk
after a change of frame fixing the cap center. The fundamental theorem of
calculus on coordinate lines followed by Cauchy–Schwarz gives the estimate.
The coordinate derivatives are expressed using scaled rotations, and the
projection area density transfers the square norms to the same physical cap.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace NLW

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem norm_le_interval_average {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    {f g : ℝ → F} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ‖f x‖ ≤ (b - a)⁻¹ * (∫ t in Icc a b, ‖f t‖) + ∫ t in Icc a b, ‖g t‖ := by
  have hint := hg.norm.integrableOn_Icc (μ := volume)
  let G := ∫ t in Icc a b, ‖g t‖
  have hpt : ∀ t ∈ Icc a b, ‖f x‖ ≤ ‖f t‖ + G := by
    intro t ht
    have hsub : uIcc t x ⊆ Icc a b :=
      uIcc_subset_Icc ht hx
    have hi : IntervalIntegrable g volume t x :=
      (hg.mono hsub).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hsub hs)) hi
    have hbound : ‖f x - f t‖ ≤ G := calc
      _ = ‖∫ s in t..x, g s‖ := by rw [he]
      _ ≤ ∫ s in uIoc t x, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ G := setIntegral_mono_set hint (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall (fun _ ht => hsub (uIoc_subset_uIcc ht)))
    calc
      ‖f x‖ = ‖(f x - f t) + f t‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - f t‖ + ‖f t‖ := norm_add_le _ _
      _ ≤ ‖f t‖ + G := by linarith only [hbound]
  have hi := setIntegral_mono_on (μ := volume) (integrable_const (‖f x‖ : ℝ))
    (hf.norm.integrableOn_Icc.add (integrable_const G)) measurableSet_Icc hpt
  rw [integral_add' hf.norm.integrableOn_Icc (integrable_const G)] at hi
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hi
  have hmul : ‖f x‖ * (b - a) ≤ (∫ t in Icc a b, ‖f t‖) + G * (b - a) := by
    rw [mul_comm ‖f x‖, mul_comm G]
    exact hi
  have hdv := (le_div_iff₀ (sub_pos.mpr hab)).2 hmul
  rw [add_div, mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne', div_eq_inv_mul] at hdv
  exact hdv

/-- A square of side one quarter of the disk radius fits inside the disk with
upper corner at any nonnegative diagonal point of the open disk. -/
theorem diagonal_square_subset_frameChartDisk {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hdiag : (q, q) ∈ frameChartDisk R) :
    Icc (q - R / 4) q ×ˢ Icc (q - R / 4) q ⊆ frameChartDisk R := by
  intro z hz
  have hd : q ^ 2 + q ^ 2 < R ^ 2 := by
    rw [← frameChart_pair_norm_sq (q, q)]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).2 hdiag
  change ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ < R
  apply (sq_lt_sq₀ (norm_nonneg _) hR.le).1
  rw [frameChart_pair_norm_sq]
  by_cases h : R / 4 ≤ 2 * q
  · have hb (t : ℝ) (ht : t ∈ Icc (q - R / 4) q) : t ^ 2 ≤ q ^ 2 := by
      have hl : -q ≤ t := by linarith only [ht.1, h]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t) hq).2 (abs_le.mpr ⟨hl, ht.2⟩)
    exact (add_le_add (hb _ hz.1) (hb _ hz.2)).trans_lt hd
  · have hb (t : ℝ) (ht : t ∈ Icc (q - R / 4) q) : t ^ 2 ≤ (R / 4) ^ 2 := by
      have hl : -(R / 4) ≤ t := by linarith only [ht.1, hq]
      have hu : t ≤ R / 4 := by linarith only [ht.2, h, hR]
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg t) (by positivity : 0 ≤ R / 4)).2 (abs_le.mpr ⟨hl, hu⟩)
    have hb' := add_le_add (hb _ hz.1) (hb _ hz.2)
    nlinarith only [hb', sq_pos_of_pos hR]

private theorem integral_prod_Icc (f : ℝ × ℝ → ℝ) {a b : ℝ}
    (hf : IntegrableOn f (Icc a b ×ˢ Icc a b)) :
    (∫ z in Icc a b ×ˢ Icc a b, f z) =
      ∫ y in Icc a b, ∫ x in Icc a b, f (x, y) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm f hf

/-- Averaging the two coordinate lines bounds a value in a square by its
integrals of the function, both first derivatives, and the mixed derivative. -/
theorem norm_le_square_average {a b : ℝ} (hab : a < b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {f f₁ f₂ f₁₂ : ℝ × ℝ → F}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a b))
    (h₁ : ContinuousOn f₁ (Icc a b ×ˢ Icc a b))
    (h₂ : ContinuousOn f₂ (Icc a b ×ˢ Icc a b))
    (h₁₂ : ContinuousOn f₁₂ (Icc a b ×ˢ Icc a b))
    (hd₁ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f (t, z.2)) (f₁ z) z.1)
    (hd₂ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f (z.1, t)) (f₂ z) z.2)
    (hd₁₂ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f₂ (t, z.2)) (f₁₂ z) z.1) :
    ‖f (x, y)‖ ≤
      (b - a)⁻¹ * ((b - a)⁻¹ * (∫ z in Icc a b ×ˢ Icc a b, ‖f z‖) +
        (∫ z in Icc a b ×ˢ Icc a b, ‖f₁ z‖)) +
      ((b - a)⁻¹ * (∫ z in Icc a b ×ˢ Icc a b, ‖f₂ z‖) +
        (∫ z in Icc a b ×ˢ Icc a b, ‖f₁₂ z‖)) := by
  have hslice₁ {g : ℝ × ℝ → F} (hg : ContinuousOn g (Icc a b ×ˢ Icc a b))
      {t : ℝ} (ht : t ∈ Icc a b) : ContinuousOn (fun s => g (s, t)) (Icc a b) :=
    hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, ht⟩)
  have hslice₂ {g : ℝ × ℝ → F} (hg : ContinuousOn g (Icc a b ×ˢ Icc a b)) :
      ContinuousOn (fun t => g (x, t)) (Icc a b) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)
  have hint {g : ℝ × ℝ → F} (hg : ContinuousOn g (Icc a b ×ˢ Icc a b)) :
      IntegrableOn (fun z => ‖g z‖) (Icc a b ×ˢ Icc a b) :=
    hg.norm.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hiter {g : ℝ × ℝ → F} (hg : ContinuousOn g (Icc a b ×ˢ Icc a b)) :
      IntegrableOn (fun t => ∫ s in Icc a b, ‖g (s, t)‖) (Icc a b) := by
    have hi := hint hg
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_right
  have hline {g d : ℝ × ℝ → F}
      (hg : ContinuousOn g (Icc a b ×ˢ Icc a b))
      (hd : ContinuousOn d (Icc a b ×ˢ Icc a b))
      (hder : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => g (t, z.2)) (d z) z.1) :
      (∫ t in Icc a b, ‖g (x, t)‖) ≤
        (b - a)⁻¹ * (∫ z in Icc a b ×ˢ Icc a b, ‖g z‖) +
          ∫ z in Icc a b ×ˢ Icc a b, ‖d z‖ := by
    have hi := setIntegral_mono_on (hslice₂ hg).norm.integrableOn_Icc
      (((hiter hg).const_mul (b - a)⁻¹).add (hiter hd)) measurableSet_Icc
      (fun t ht => norm_le_interval_average hab hx (hslice₁ hg ht) (hslice₁ hd ht)
        (fun s hs => hder (s, t) ⟨hs, ht⟩))
    simpa only [Pi.add_apply, integral_add ((hiter hg).const_mul (b - a)⁻¹) (hiter hd),
      integral_const_mul, ← integral_prod_Icc _ (hint hg), ← integral_prod_Icc _ (hint hd)] using hi
  exact (norm_le_interval_average hab hy (hslice₂ hf) (hslice₂ h₂)
      (fun t ht => hd₂ (x, t) ⟨hx, ht⟩)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hline hf h₁ hd₁) (by positivity)) (hline h₂ h₁₂ hd₁₂))

/-- The square root of the integral of the squared norm over a restricted measure. -/
@[expose] noncomputable def localSquareNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Set X) (f : X → F) : ℝ :=
  Real.sqrt (∫ x in s, ‖f x‖ ^ 2 ∂μ)

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem square_cauchy_schwarz {a b : ℝ} (hab : a < b) {f : ℝ × ℝ → F}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a b)) :
    (∫ z in Icc a b ×ˢ Icc a b, ‖f z‖) ≤
      (b - a) * localSquareNorm volume (Icc a b ×ˢ Icc a b) f := by
  let S := Icc a b ×ˢ Icc a b
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hcomp.measure_lt_top⟩
  have hsq : Integrable (fun z => ‖f z‖ ^ 2) μ :=
    (hf.norm.pow 2).integrableOn_compact hcomp
  have hg : MemLp (fun z => ‖f z‖) 2 μ :=
    (memLp_two_iff_integrable_sq
      (hf.norm.integrableOn_compact (μ := volume) hcomp).aestronglyMeasurable).2 hsq
  have hc : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ)) (g := fun z => ‖f z‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hc)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have hvol : μ.real univ = (b - a) ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ]
    change (volume (Icc a b ×ˢ Icc a b)).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), pow_two]
  have htwo (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_natCast z 2
  change (∫ z, ‖f z‖ ∂μ) ≤ (b - a) * Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂μ)
  simpa only [one_mul, ← Real.sqrt_eq_rpow, Real.one_rpow, htwo, one_pow, integral_const,
    smul_eq_mul, mul_one, hvol, Real.sqrt_sq (sub_nonneg.mpr hab.le), localSquareNorm] using h

/-- The pointwise estimate on a square has inverse-length, unit, and length
weights on the three derivative orders. -/
theorem norm_le_square_sobolev {a b : ℝ} (hab : a < b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {f f₁ f₂ f₁₂ : ℝ × ℝ → F}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a b))
    (h₁ : ContinuousOn f₁ (Icc a b ×ˢ Icc a b))
    (h₂ : ContinuousOn f₂ (Icc a b ×ˢ Icc a b))
    (h₁₂ : ContinuousOn f₁₂ (Icc a b ×ˢ Icc a b))
    (hd₁ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f (t, z.2)) (f₁ z) z.1)
    (hd₂ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f (z.1, t)) (f₂ z) z.2)
    (hd₁₂ : ∀ z ∈ Icc a b ×ˢ Icc a b, HasDerivAt (fun t => f₂ (t, z.2)) (f₁₂ z) z.1) :
    let S := Icc a b ×ˢ Icc a b
    ‖f (x, y)‖ ≤
      (b - a)⁻¹ * localSquareNorm volume S f + localSquareNorm volume S f₁ +
        localSquareNorm volume S f₂ + (b - a) * localSquareNorm volume S f₁₂ := by
  dsimp only
  have hpos : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hab.le)
  have h := (norm_le_square_average hab hx hy hf h₁ h₂ h₁₂ hd₁ hd₂ hd₁₂).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (square_cauchy_schwarz hab hf) hpos)
        (square_cauchy_schwarz hab h₁)) hpos)
      (add_le_add (mul_le_mul_of_nonneg_left (square_cauchy_schwarz hab h₂) hpos)
        (square_cauchy_schwarz hab h₁₂)))
  apply h.trans_eq
  have hcancel : (b - a)⁻¹ * (b - a) = 1 := inv_mul_cancel₀ (sub_pos.mpr hab).ne'
  simp only [← mul_assoc, hcancel, one_mul, mul_add]
  ring

private noncomputable def diskHeight (J : ℝ) (z : ℝ × ℝ) : ℝ :=
  projectionChartHeight J !₂[z.1, z.2]

private def diskLine (i : Bool) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if i then (z.1, t) else (t, z.2)

private def diskCoord (i : Bool) (z : ℝ × ℝ) : ℝ :=
  if i then z.2 else z.1

/-- The centered frame's rotation from the vertical axis toward the indicated planar axis.
The two planar axes are indexed by `false` and `true`. -/
@[expose] noncomputable def roundDiskRotation (p : UnitSphere) (i : Bool) : Space →L[ℝ] Space :=
  let e := sphereFrame p
  let axis : Fin 3 := if i then 1 else 0
  let b : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun (Fin 3) ℝ
  let P := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ)
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((P 2).smulRight (b axis) - (P axis).smulRight (b 2)).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem hasDerivAt_diskHeight {J : ℝ} {z : ℝ × ℝ} (hz : z ∈ frameChartDisk J)
    (i : Bool) : HasDerivAt (fun t => diskHeight J (diskLine i z t))
      (-diskCoord i z / diskHeight J z) (diskCoord i z) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hline : HasDerivAt (fun t => !₂[(diskLine i z t).1, (diskLine i z t).2])
      !₂[(if i then (0 : ℝ) else 1), (if i then (1 : ℝ) else 0)] (diskCoord i z) := by
    apply L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    apply hasDerivAt_pi.mpr
    intro j
    cases i <;> fin_cases j
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
  have heq : diskLine i z (diskCoord i z) = z := by cases i <;> rfl
  have hd := (hasFDerivAt_projection_chart_height hz).comp_hasDerivAt_of_eq
    (diskCoord i z) hline (by rw [heq])
  change HasDerivAt (fun t => diskHeight J (diskLine i z t)) _ _ at hd
  convert hd using 1
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
  cases i <;> simp [diskCoord, diskHeight, div_eq_mul_inv, mul_comm]

private theorem hasDerivAt_diskChart {J : ℝ} (p : UnitSphere) {z : ℝ × ℝ}
    (hz : z ∈ frameChartDisk J) (i : Bool) :
    HasDerivAt (fun t => frameChart p J (diskLine i z t))
      ((diskHeight J z)⁻¹ • roundDiskRotation p i (frameChart p J z)) (diskCoord i z) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hpath : HasDerivAt
      (fun t => !₂[(diskLine i z t).1, (diskLine i z t).2, diskHeight J (diskLine i z t)])
      !₂[(if i then (0 : ℝ) else 1), (if i then (1 : ℝ) else 0),
        -diskCoord i z / diskHeight J z] (diskCoord i z) := by
    apply L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    apply hasDerivAt_pi.mpr
    intro j
    cases i <;> fin_cases j
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_diskHeight hz false
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
    · exact hasDerivAt_diskHeight hz true
  have hd := (sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt (diskCoord i z) hpath
  change HasDerivAt (fun t => frameChart p J (diskLine i z t)) _ _ at hd
  convert hd using 1
  simp only [roundDiskRotation, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← map_smul, frameChart, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  have hheight : projectionChartHeight J !₂[z.1, z.2] ≠ 0 := (projection_chart_height_pos hz).ne'
  apply PiLp.ext
  intro j
  cases i <;> fin_cases j <;>
    simp [diskCoord, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.smulRight_apply, hheight, diskHeight, div_eq_mul_inv, mul_comm]

omit [CompleteSpace F] in
private theorem hasDerivAt_diskPullback {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {z : ℝ × ℝ} (hz : z ∈ frameChartDisk J) (i : Bool)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun t => f (frameChart p J (diskLine i z t)))
      ((J / diskHeight J z) • scaledRotationDeriv J (roundDiskRotation p i) f
        (frameChart p J z)) (diskCoord i z) := by
  have heq : diskLine i z (diskCoord i z) = z := by cases i <;> rfl
  have hd := ((hf.differentiable (by simp) (frameChart p J z)).hasFDerivAt)
    |>.comp_hasDerivAt_of_eq (diskCoord i z) (hasDerivAt_diskChart p hz i) (by rw [heq])
  change HasDerivAt (fun t => f (frameChart p J (diskLine i z t))) _ _ at hd
  convert hd using 1
  simp only [scaledRotationDeriv, map_smul, smul_smul, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ hJ.ne', one_mul]

private theorem hasDerivAt_diskCoefficient {J : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ frameChartDisk J) (i : Bool) :
    HasDerivAt (fun t => J / diskHeight J (diskLine i z t))
      (J * diskCoord i z / diskHeight J z ^ 3) (diskCoord i z) := by
  have heq : diskLine i z (diskCoord i z) = z := by cases i <;> rfl
  have hn : diskHeight J z ≠ 0 := (projection_chart_height_pos hz).ne'
  have hd := ((hasDerivAt_diskHeight hz i).inv (by rw [heq]; exact hn)).const_mul J
  simp only [heq] at hd
  have he : (fun t => J * (diskHeight J (diskLine i z t))⁻¹) =
      (fun t => J / diskHeight J (diskLine i z t)) := by simp only [div_eq_mul_inv]
  change HasDerivAt (fun t => J * (diskHeight J (diskLine i z t))⁻¹) _ _ at hd
  rw [he] at hd
  convert hd using 1
  field_simp [hn]

/-- The physical round cap of projected radius `r`, in the unit-direction representation. -/
@[expose] noncomputable def physicalRoundDisk (p : UnitSphere) (J r : ℝ) : Set UnitSphere :=
  frameChartUnitHemisphere p ∩
    (fun w : UnitSphere => frameProjection p (J • (w : Space))) ⁻¹' frameChartDisk r

/-- Round caps are measurable for the physical surface measure. -/
theorem measurableSet_physicalRoundDisk (p : UnitSphere) (J r : ℝ) :
    MeasurableSet (physicalRoundDisk p J r) :=
  (measurableSet_frameChartUnitHemisphere p).inter
    ((measurableSet_frameChartDisk r).preimage
      ((contDiff_frameProjection (n := ∞) p).continuous.measurable.comp
        ((measurable_const_smul J).comp measurable_subtypeVal)))

/-- In the open chart, cap membership is exactly membership in the planar disk. -/
theorem frameChartDirection_mem_physicalRoundDisk_iff {J r : ℝ} (hJ : 0 < J)
    (p : UnitSphere) {z : ℝ × ℝ} (hz : z ∈ frameChartDisk J) :
    frameChartDirection p J z ∈ physicalRoundDisk p J r ↔ z ∈ frameChartDisk r := by
  change (_ ∧ frameProjection p (J • (frameChartDirection p J z : Space)) ∈ frameChartDisk r) ↔ _
  rw [smul_frameChartDirection hJ p hz, frameProjection_frameChart]
  exact and_iff_right (frameChartDirection_mem_hemisphere hJ p hz)

private theorem diskHeight_le {J : ℝ} (hJ : 0 < J) (z : ℝ × ℝ) :
    diskHeight J z ≤ J := by
  change Real.sqrt (J ^ 2 - ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤ J
  exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hJ.le)

private theorem frameChartAreaDensity_ge_one {J : ℝ} (hJ : 0 < J) {z : ℝ × ℝ}
    (hz : z ∈ frameChartDisk J) : 1 ≤ (frameChartAreaDensity J z : ℝ≥0∞) := by
  have h : (1 : ℝ) ≤ (frameChartAreaDensity J z : ℝ) := by
    rw [coe_frameChartAreaDensity hJ, ← frameChart_pair_norm_sq]
    change 1 ≤ J / diskHeight J z
    have hH : 0 < diskHeight J z := projection_chart_height_pos hz
    rw [le_div_iff₀ hH, one_mul]
    exact diskHeight_le hJ z
  exact_mod_cast h

private theorem lintegral_north_for_roundDisk {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in northHemisphere, g w ∂sphereProb) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ z in northProjectionDisk, ENNReal.ofReal (northProjectionHeight z)⁻¹ *
          g (northProjectionChart z) := by
  rw [← map_northProjectionChart_withDensity, lintegral_map hg measurable_northProjectionChart]
  change (∫⁻ z, (g ∘ northProjectionChart) z ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_northProjectionDensity.coe_nnreal_ennreal)
    (hg.comp measurable_northProjectionChart)]
  have hh : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (northProjectionHeight z)⁻¹) := by
    have hc : Continuous (fun z : ℝ × ℝ => Real.sqrt (1 - z.1 ^ 2 - z.2 ^ 2)) := by fun_prop
    exact hc.measurable.inv.ennreal_ofReal
  let k := fun z : ℝ × ℝ => ENNReal.ofReal (northProjectionHeight z)⁻¹ * g (northProjectionChart z)
  have hk : Measurable k := hh.mul (hg.comp measurable_northProjectionChart)
  change _ = ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ z in northProjectionDisk, k z
  rw [← lintegral_const_mul _ hk]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, k]
  rw [← ENNReal.ofReal_coe_nnreal, coe_northProjectionDensity]
  rw [show 1 / (4 * Real.pi * northProjectionHeight z) =
    (1 / (4 * Real.pi)) * (northProjectionHeight z)⁻¹ by simp only [one_div, mul_inv],
    ENNReal.ofReal_mul (by positivity), mul_assoc]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem square_norm_pullback_le {J r a b : ℝ} (hJ : 0 < J) (hrJ : r < J)
    (p : UnitSphere) (hS : Icc a b ×ˢ Icc a b ⊆ frameChartDisk r)
    {f : Space → F} (hf : Continuous f) :
    localSquareNorm volume (Icc a b ×ˢ Icc a b) (fun z => f (frameChart p J z)) ≤
      localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
        (fun w => f (J • (w : Space))) := by
  let S := Icc a b ×ˢ Icc a b
  let C := physicalRoundDisk p J r
  let g : UnitSphere → ℝ := fun w => ‖f (J • (w : Space))‖ ^ 2
  let u : ℝ × ℝ → ℝ := fun z => ‖f (frameChart p J z)‖ ^ 2
  have hS' : S ⊆ frameChartDisk J := fun _ hz => (hS hz).trans hrJ
  have hC : MeasurableSet C := measurableSet_physicalRoundDisk p J r
  have hg : Continuous g :=
    (hf.comp ((continuous_const (y := J)).smul continuous_subtypeVal)).norm.pow 2
  have hu : IntegrableOn u S :=
    ((hf.comp_continuousOn' ((contDiffOn_frameChart (n := 0) p J).continuousOn.mono hS')).norm.pow
      2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgint : IntegrableOn g C (physicalSphereArea J) :=
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hl := lintegral_frameChartArea lintegral_north_for_roundDisk hJ p
    ((hg.measurable.ennreal_ofReal).indicator hC)
  have hcap : C ⊆ frameChartUnitHemisphere p := fun _ hw => hw.1
  rw [lintegral_indicator hC, Measure.restrict_restrict_of_subset hcap] at hl
  apply Real.sqrt_le_sqrt
  change (∫ z in S, u z) ≤ ∫ w in C, g w ∂physicalSphereArea J
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ fun _ => sq_nonneg _), hl]
  rw [← Measure.restrict_restrict_of_subset hS',
    ← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  apply setLIntegral_mono' (measurableSet_frameChartDisk J)
  intro z hz
  by_cases hzS : z ∈ S
  · have hcapz : frameChartDirection p J z ∈ C :=
      (frameChartDirection_mem_physicalRoundDisk_iff hJ p hz).2 (hS hzS)
    rw [indicator_of_mem hcapz]
    have he : u z = g (frameChartDirection p J z) := by
      dsimp only [u, g]
      rw [smul_frameChartDirection hJ p hz]
    rw [indicator_of_mem hzS, he]
    exact le_mul_of_one_le_left' (frameChartAreaDensity_ge_one hJ hz)
  · rw [indicator_of_notMem hzS]
    exact bot_le

private theorem diskCoefficient_bounds {J r : ℝ} (hr : 0 < r) (hrJ : r ≤ J / 4)
    {z : ℝ × ℝ} (hz : z ∈ frameChartDisk r) :
    |J / diskHeight J z| ≤ 2 ∧ |J * z.1 / diskHeight J z ^ 3| ≤ r⁻¹ := by
  have hJ : 0 < J := by linarith only [hr, hrJ]
  have hrJ' : r < J := by linarith only [hrJ, hJ]
  have hzJ : z ∈ frameChartDisk J := hz.trans hrJ'
  have hH : 0 < diskHeight J z := projection_chart_height_pos hzJ
  have hzsq := (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hz
  rw [frameChart_pair_norm_sq] at hzsq
  have hHsq : diskHeight J z ^ 2 = J ^ 2 - (z.1 ^ 2 + z.2 ^ 2) := by
    rw [diskHeight, projection_chart_height_sq hzJ.le, frameChart_pair_norm_sq]
  have hrJ₂ : r ^ 2 ≤ (J / 4) ^ 2 := pow_le_pow_left₀ hr.le hrJ 2
  have hlarge : J / 2 ≤ diskHeight J z := by
    apply (sq_le_sq₀ (by positivity) hH.le).1
    nlinarith only [hHsq, hzsq, hrJ₂, sq_nonneg J]
  have hz₁ : |z.1| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr.le).1
    rw [sq_abs]
    nlinarith only [hzsq, sq_nonneg z.2]
  constructor
  · rw [abs_of_nonneg (div_nonneg hJ.le hH.le), div_le_iff₀ hH]
    linarith only [hlarge]
  · rw [abs_div, abs_mul, abs_of_pos hJ, abs_of_pos (pow_pos hH 3), div_le_iff₀ (pow_pos hH 3)]
    rw [← div_eq_inv_mul, le_div_iff₀ hr]
    have h1 := mul_le_mul_of_nonneg_left hz₁ hJ.le
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    have h3 := mul_le_mul_of_nonneg_left hrJ₂ hJ.le
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ J / 2) hlarge 3
    nlinarith only [h2, h3, h4, pow_nonneg hJ.le 3]

/-- The same-cap pointwise estimate in a centered frame where the evaluation point
has nonnegative equal planar coordinates. -/
theorem norm_frameChart_diagonal_le_roundDisk_sobolev {J r q : ℝ}
    (hr : 0 < r) (hrJ : r ≤ J / 4) (hq : 0 ≤ q) (hz : (q, q) ∈ frameChartDisk r)
    (p : UnitSphere) {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    let N := fun g : Space → F =>
      localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
        (fun w => g (J • (w : Space)))
    let X : (Space → F) → Space → F := scaledRotationDeriv J (roundDiskRotation p false)
    let Y : (Space → F) → Space → F := scaledRotationDeriv J (roundDiskRotation p true)
    ‖f (frameChart p J (q, q))‖ ≤
      (4 / r) * N f + 2 * N (X f) + 3 * N (Y f) + r * N (X (Y f)) := by
  dsimp only
  let N := fun g : Space → F =>
    localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
      (fun w => g (J • (w : Space)))
  let X : (Space → F) → Space → F := scaledRotationDeriv J (roundDiskRotation p false)
  let Y : (Space → F) → Space → F := scaledRotationDeriv J (roundDiskRotation p true)
  change ‖f (frameChart p J (q, q))‖ ≤
    (4 / r) * N f + 2 * N (X f) + 3 * N (Y f) + r * N (X (Y f))
  let a := q - r / 4
  let S := Icc a q ×ˢ Icc a q
  let u := fun g : Space → F => fun z => g (frameChart p J z)
  let c := fun z => J / diskHeight J z
  let d := fun z : ℝ × ℝ => J * z.1 / diskHeight J z ^ 3
  let U₁ := fun z => c z • u (X f) z
  let U₂ := fun z => c z • u (Y f) z
  let U₁₂ := fun z => d z • u (Y f) z + (c z * c z) • u (X (Y f)) z
  have hJ : 0 < J := by linarith only [hr, hrJ]
  have hrJ' : r < J := by linarith only [hrJ, hJ]
  have hab : a < q := by dsimp [a]; linarith only [hr]
  have hS : S ⊆ frameChartDisk r := diagonal_square_subset_frameChartDisk hr hq hz
  have hD : S ⊆ frameChartDisk J := fun _ hw => (hS hw).trans hrJ'
  have hqS : q ∈ Icc a q := ⟨hab.le, le_rfl⟩
  have hX := contDiff_scaledRotationDeriv J (roundDiskRotation p false) hf
  have hY := contDiff_scaledRotationDeriv J (roundDiskRotation p true) hf
  have hXY := contDiff_scaledRotationDeriv J (roundDiskRotation p false) hY
  have hu {g : Space → F} (hg : Continuous g) : ContinuousOn (u g) S :=
    hg.comp_continuousOn' ((contDiffOn_frameChart (n := 0) p J).continuousOn.mono hD)
  have hH : ContinuousOn (diskHeight J) S := by
    have he : diskHeight J = fun z => Real.sqrt (J ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) := by
      funext z
      rw [diskHeight, projectionChartHeight, frameChart_pair_norm_sq]
    rw [he]
    fun_prop
  have hne : ∀ z ∈ S, diskHeight J z ≠ 0 :=
    fun _ hw => (projection_chart_height_pos (hD hw)).ne'
  have hc : ContinuousOn c S := continuousOn_const.div hH hne
  have hd : ContinuousOn d S :=
    (continuous_const.mul continuous_fst).continuousOn.div (hH.pow 3)
      (fun z hw => pow_ne_zero 3 (hne z hw))
  have h₁ : ContinuousOn U₁ S := hc.smul (hu hX.continuous)
  have h₂ : ContinuousOn U₂ S := hc.smul (hu hY.continuous)
  have h₁₂ : ContinuousOn U₁₂ S :=
    (hd.smul (hu hY.continuous)).add ((hc.mul hc).smul (hu hXY.continuous))
  have hd₁ : ∀ z ∈ S, HasDerivAt (fun t => u f (t, z.2)) (U₁ z) z.1 :=
    fun _ hw => hasDerivAt_diskPullback hJ p (hD hw) false hf
  have hd₂ : ∀ z ∈ S, HasDerivAt (fun t => u f (z.1, t)) (U₂ z) z.2 :=
    fun _ hw => hasDerivAt_diskPullback hJ p (hD hw) true hf
  have hd₁₂ : ∀ z ∈ S, HasDerivAt (fun t => U₂ (t, z.2)) (U₁₂ z) z.1 := by
    intro z hw
    have he := (hasDerivAt_diskCoefficient (hD hw) false).fun_smul
      (hasDerivAt_diskPullback hJ p (hD hw) false hY)
    rw [add_comm] at he
    simpa only [U₂, U₁₂, c, d, u, X, Y, diskLine, diskCoord, Bool.false_eq_true, ite_false,
      Prod.mk.eta, smul_smul] using he
  have hbase := norm_le_square_average hab hqS hqS (hu hf.continuous) h₁ h₂ h₁₂ hd₁ hd₂ hd₁₂
  have hint {g : ℝ × ℝ → F} (hg : ContinuousOn g S) : IntegrableOn (fun z => ‖g z‖) S :=
    hg.norm.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hcs {g : Space → F} (hg : Continuous g) :
      (∫ z in S, ‖u g z‖) ≤ (q - a) * N g :=
    (square_cauchy_schwarz hab (hu hg)).trans
      (mul_le_mul_of_nonneg_left (square_norm_pullback_le hJ hrJ' p hS hg) (sub_nonneg.mpr hab.le))
  have hfirst {g : Space → F} (hg : Continuous g) :
      (∫ z in S, ‖c z • u g z‖) ≤ 2 * ((q - a) * N g) := by
    have hi := setIntegral_mono_on (hint (hc.smul (hu hg))) ((hint (hu hg)).const_mul 2)
      (measurableSet_Icc.prod measurableSet_Icc) (fun z hw => by
        change ‖c z • u g z‖ ≤ 2 * ‖u g z‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (diskCoefficient_bounds hr hrJ (hS hw)).1 (norm_nonneg _))
    rw [integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hcs hg) (by norm_num))
  have hmix : (∫ z in S, ‖U₁₂ z‖) ≤
      r⁻¹ * ((q - a) * N (Y f)) + 4 * ((q - a) * N (X (Y f))) := by
    have hIy := (hint (hu hY.continuous)).const_mul r⁻¹
    have hIxy := (hint (hu hXY.continuous)).const_mul 4
    have hi := setIntegral_mono_on (hint h₁₂) (hIy.add hIxy)
      (measurableSet_Icc.prod measurableSet_Icc) (fun z hw => by
        have hB := diskCoefficient_bounds hr hrJ (hS hw)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hB.2 (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (show |c z| * |c z| ≤ 4 by nlinarith only [hB.1, abs_nonneg (c z)])
            (norm_nonneg _))
    rw [integral_add' hIy hIxy, integral_const_mul, integral_const_mul] at hi
    exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left (hcs hY.continuous) (by positivity))
      (mul_le_mul_of_nonneg_left (hcs hXY.continuous) (by norm_num)))
  have hnonneg : 0 ≤ (q - a)⁻¹ := by positivity
  refine hbase.trans ((add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hcs hf.continuous) hnonneg)
        (hfirst hX.continuous)) hnonneg)
    (add_le_add (mul_le_mul_of_nonneg_left (hfirst hY.continuous) hnonneg) hmix)).trans ?_)
  have hlen : q - a = r / 4 := by dsimp [a]; ring
  rw [hlen]
  have he : (r / 4)⁻¹ = 4 / r := by rw [inv_div]
  rw [he]
  have hyN : 0 ≤ N (Y f) := Real.sqrt_nonneg _
  calc
    _ = (4 / r) * N f + 2 * N (X f) + (9 / 4) * N (Y f) + r * N (X (Y f)) := by
      field_simp [hr.ne']
      ring
    _ ≤ _ := by linarith only [hyN]

private theorem frameProjection_sq_direction (p w : UnitSphere) (J : ℝ) :
    let z := frameProjection p (J • (w : Space))
    z.1 ^ 2 + z.2 ^ 2 = J ^ 2 * (1 - (sphereFrame p (w : Space) 2) ^ 2) := by
  have hn : ‖sphereFrame p (w : Space)‖ ^ 2 = 1 := by
    rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp w.property, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn
  dsimp only
  unfold frameProjection
  rw [map_smul]
  change (J * sphereFrame p (w : Space) 0) ^ 2 + (J * sphereFrame p (w : Space) 1) ^ 2 = _
  rw [mul_pow, mul_pow, ← mul_add]
  congr 1
  linarith only [hn]

private theorem physicalRoundDisk_preimage_sphereMap {J r : ℝ} (hr : 0 ≤ r)
    (p : UnitSphere) (E : Space ≃ₗᵢ[ℝ] Space) (hE : E (p : Space) = p) :
    sphereMap E ⁻¹' physicalRoundDisk p J r = physicalRoundDisk p J r := by
  ext w
  have ht : sphereFrame p (E (w : Space)) 2 = sphereFrame p (w : Space) 2 := by
    rw [sphereFrame_vertical_eq_inner, sphereFrame_vertical_eq_inner]
    conv_lhs => rw [← hE, E.inner_map_map]
  change (_ ∧ frameProjection p (J • (sphereMap E w : Space)) ∈ frameChartDisk r) ↔
    (_ ∧ frameProjection p (J • (w : Space)) ∈ frameChartDisk r)
  change (0 < sphereFrame p (E (w : Space)) 2 ∧ _) ↔
    (0 < sphereFrame p (w : Space) 2 ∧ _)
  rw [ht]
  apply and_congr_right
  intro _
  change ‖(!₂[_, _] : EuclideanSpace ℝ (Fin 2))‖ < r ↔
    ‖(!₂[_, _] : EuclideanSpace ℝ (Fin 2))‖ < r
  rw [← sq_lt_sq₀ (norm_nonneg _) hr, ← sq_lt_sq₀ (norm_nonneg _) hr,
    frameChart_pair_norm_sq, frameChart_pair_norm_sq, frameProjection_sq_direction,
    frameProjection_sq_direction]
  change J ^ 2 * (1 - (sphereFrame p (E (w : Space)) 2) ^ 2) < r ^ 2 ↔ _
  rw [ht]

/-- Every point of a round cap can be put at a nonnegative diagonal point by an
orthogonal map fixing the center. -/
theorem exists_roundDisk_diagonal {J r : ℝ} (hr : 0 < r) (hrJ : r < J)
    (p w : UnitSphere) (hw : w ∈ physicalRoundDisk p J r) :
    ∃ q : ℝ, 0 ≤ q ∧ (q, q) ∈ frameChartDisk r ∧
      ∃ E : Space ≃ₗᵢ[ℝ] Space, E (p : Space) = p ∧
        E (frameChart p J (q, q)) = J • (w : Space) := by
  have hJ := hr.trans hrJ
  let x := J • (w : Space)
  have hnx : ‖x‖ = J := by
    rw [show x = J • (w : Space) from rfl, norm_smul, Real.norm_of_nonneg hJ.le,
      mem_sphere_zero_iff_norm.mp w.property, mul_one]
  have hx : x ∈ frameChartHemisphere p J := by
    refine ⟨hnx, ?_⟩
    change 0 < sphereFrame p (J • (w : Space)) 2
    rw [map_smul]
    exact mul_pos hJ hw.1
  let z := frameProjection p x
  let q := Real.sqrt ((z.1 ^ 2 + z.2 ^ 2) / 2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : q ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm : ‖(!₂[q, q] : EuclideanSpace ℝ (Fin 2))‖ =
      ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frameChart_pair_norm_sq (q, q), frameChart_pair_norm_sq z, hq₂]
    ring
  have hqr : (q, q) ∈ frameChartDisk r := by
    change ‖(!₂[q, q] : EuclideanSpace ℝ (Fin 2))‖ < r
    exact hnorm.trans_lt hw.2
  let v := frameChart p J (q, q)
  have hnv : ‖v‖ = J := norm_frameChart p (hqr.trans hrJ).le
  have hvertical : sphereFrame p v 2 = sphereFrame p x 2 := by
    conv_rhs => rw [← frameChart_frameProjection hx]
    change sphereFrame p (frameChart p J (q, q)) 2 =
      sphereFrame p (frameChart p J z) 2
    rw [frameChart, frameChart, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    change projectionChartHeight J !₂[q, q] = projectionChartHeight J !₂[z.1, z.2]
    rw [projectionChartHeight, projectionChartHeight, hnorm]
  let K : Submodule ℝ Space := (ℝ ∙ (v - x))ᗮ
  have hp : (p : Space) ∈ K := by
    rw [show K = (ℝ ∙ (v - x))ᗮ from rfl, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_left, ← sphereFrame_vertical_eq_inner, ← sphereFrame_vertical_eq_inner, hvertical,
      sub_self]
  refine ⟨q, hq, hqr, K.reflection, Submodule.reflection_mem_subspace_eq_self hp, ?_⟩
  exact Submodule.reflection_sub (hnv.trans hnx.symm)

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem localSquareNorm_comp_sphereMap {J r : ℝ} (hr : 0 ≤ r)
    (p : UnitSphere) (E : Space ≃ₗᵢ[ℝ] Space) (hE : E (p : Space) = p)
    {g : Space → F} (hg : Continuous g) :
    localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
        (fun w => g (E (J • (w : Space)))) =
      localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
        (fun w => g (J • (w : Space))) := by
  let C := physicalRoundDisk p J r
  let μ := physicalSphereArea J
  have hM := (measurePreserving_sphereMap E).measurable
  have hfull : Measure.map (sphereMap E) μ = μ := by
    simp only [μ, physicalSphereArea, Measure.map_smul _ hM.aemeasurable,
      (measurePreserving_sphereMap E).map_eq]
  have hpre : sphereMap E ⁻¹' C = C := physicalRoundDisk_preimage_sphereMap hr p E hE
  have hmap : Measure.map (sphereMap E) (μ.restrict C) = μ.restrict C := by
    have hh := Measure.restrict_map (μ := μ) hM (measurableSet_physicalRoundDisk p J r)
    rw [hfull, hpre] at hh
    exact hh.symm
  have hG : Measurable (fun w : UnitSphere => ‖g (J • (w : Space))‖ ^ 2) :=
    (((hg.comp ((continuous_const (y := J)).smul continuous_subtypeVal)).norm).pow 2).measurable
  unfold localSquareNorm
  congr 1
  have hh := (integral_map (μ := μ.restrict C) hM.aemeasurable hG.aestronglyMeasurable)
  rw [hmap] at hh
  simpa only [map_smul, sphereMap] using hh.symm

/-- A centered chart's planar rotation transported by the ambient isometry `E`. -/
@[expose] noncomputable def transportedRoundDiskRotation (p : UnitSphere)
    (E : Space ≃ₗᵢ[ℝ] Space) (i : Bool) : Space →L[ℝ] Space :=
  E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((roundDiskRotation p i).comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace F] in
private theorem scaledRotationDeriv_comp_isometry {J : ℝ} {p : UnitSphere}
    (E : Space ≃ₗᵢ[ℝ] Space) (i : Bool) {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    scaledRotationDeriv J (roundDiskRotation p i) (f ∘ E) =
      scaledRotationDeriv J (transportedRoundDiskRotation p E i) f ∘ E := by
  funext z
  have hd := ((hf.differentiable (by simp) (E z)).hasFDerivAt.comp z
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold scaledRotationDeriv
  rw [hd]
  simp only [transportedRoundDiskRotation, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul,
    LinearIsometryEquiv.symm_apply_apply]

/-- At every point of a physical round cap the pointwise bound uses only norms on
that cap. The two rotation directions are those of an inward square at the point. -/
theorem norm_le_physicalRoundDisk_sobolev {J r : ℝ} (hr : 0 < r) (hrJ : r ≤ J / 4)
    (p w : UnitSphere) (hw : w ∈ physicalRoundDisk p J r)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    ∃ E : Space ≃ₗᵢ[ℝ] Space, E (p : Space) = p ∧
      let N := fun g : Space → F =>
        localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
          (fun v => g (J • (v : Space)))
      let X : (Space → F) → Space → F := scaledRotationDeriv J (transportedRoundDiskRotation p E false)
      let Y : (Space → F) → Space → F := scaledRotationDeriv J (transportedRoundDiskRotation p E true)
      ‖f (J • (w : Space))‖ ≤ (4 / r) * N f + 2 * N (X f) + 3 * N (Y f) + r * N (X (Y f)) := by
  have hrJ' : r < J := by linarith only [hr, hrJ]
  obtain ⟨q, hq, hz, E, hE, hv⟩ := exists_roundDisk_diagonal hr hrJ' p w hw
  refine ⟨E, hE, ?_⟩
  dsimp only
  let X : (Space → F) → Space → F := scaledRotationDeriv J (transportedRoundDiskRotation p E false)
  let Y : (Space → F) → Space → F := scaledRotationDeriv J (transportedRoundDiskRotation p E true)
  have hX : Continuous (X f) := (contDiff_scaledRotationDeriv _ _ hf).continuous
  have hY : ContDiff ℝ ∞ (Y f) := contDiff_scaledRotationDeriv _ _ hf
  have hXY : Continuous (X (Y f)) := (contDiff_scaledRotationDeriv _ _ hY).continuous
  have h := norm_frameChart_diagonal_le_roundDisk_sobolev hr hrJ hq hz p
    (hf.comp E.toContinuousLinearEquiv.contDiff)
  dsimp only at h
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [scaledRotationDeriv_comp_isometry (J := J) (p := p) E false hf,
    scaledRotationDeriv_comp_isometry (J := J) (p := p) E true hf,
    scaledRotationDeriv_comp_isometry (J := J) (p := p) E false hY] at h
  simp only [Function.comp_apply, hv] at h
  rw [localSquareNorm_comp_sphereMap hr.le p E hE hf.continuous,
    localSquareNorm_comp_sphereMap hr.le p E hE hX,
    localSquareNorm_comp_sphereMap hr.le p E hE hY.continuous,
    localSquareNorm_comp_sphereMap hr.le p E hE hXY] at h
  exact h

/-- Applying the same-cap estimate to a word uses at most two additional rotation
letters. The higher-order terms have the indicated prepended directions. -/
theorem norm_rotationWord_le_physicalRoundDisk_sobolev {J r : ℝ} (hr : 0 < r)
    (hrJ : r ≤ J / 4) (p w : UnitSphere) (hw : w ∈ physicalRoundDisk p J r)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) (W : List (Space →L[ℝ] Space)) :
    ∃ E : Space ≃ₗᵢ[ℝ] Space, E (p : Space) = p ∧
      let N := fun V : List (Space →L[ℝ] Space) =>
        localSquareNorm (physicalSphereArea J) (physicalRoundDisk p J r)
          (fun v => rotationWord J V f (J • (v : Space)))
      let A := transportedRoundDiskRotation p E false
      let B := transportedRoundDiskRotation p E true
      ‖rotationWord J W f (J • (w : Space))‖ ≤
        (4 / r) * N W + 2 * N (A :: W) + 3 * N (B :: W) + r * N (A :: B :: W) := by
  simpa only [rotationWord_cons] using
    norm_le_physicalRoundDisk_sobolev hr hrJ p w hw (contDiff_rotationWord J W hf)

/-- A cap of angular radius `θ` on the physical sphere projects to a disk
of radius `J * sin θ` in the chart at its center. -/
theorem physicalRoundDisk_eq_arcBall {J θ : ℝ} (hJ : 0 < J) (hθ : 0 ≤ θ)
    (hθ' : θ < Real.pi / 2) (p : UnitSphere) :
    physicalRoundDisk p J (J * Real.sin θ) = {w | sphericalArc w p < θ} := by
  ext w
  have hθπ : θ ≤ Real.pi := by linarith only [hθ', Real.pi_pos]
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ, Real.pi_pos], hθ'⟩
  have hR : 0 ≤ J * Real.sin θ :=
    mul_nonneg hJ.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθπ)
  have hinner := abs_real_inner_le_norm (w : Space) (p : Space)
  rw [mem_sphere_zero_iff_norm.mp w.property, mem_sphere_zero_iff_norm.mp p.property,
    one_mul] at hinner
  have hcos : Real.cos (sphericalArc w p) = sphereFrame p (w : Space) 2 := by
    rw [sphereFrame_vertical_eq_inner]
    exact Real.cos_arccos (abs_le.mp hinner).1 (abs_le.mp hinner).2
  have hcos_iff : Real.cos θ < sphereFrame p (w : Space) 2 ↔ sphericalArc w p < θ := by
    rw [← hcos]
    exact Real.strictAntiOn_cos.lt_iff_gt ⟨hθ, hθπ⟩
      ⟨sphericalArc_nonneg w p, sphericalArc_le_pi w p⟩
  let z := frameProjection p (J • (w : Space))
  have hplane : z ∈ frameChartDisk (J * Real.sin θ) ↔
      Real.cos θ ^ 2 < (sphereFrame p (w : Space) 2) ^ 2 := by
    change ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ < J * Real.sin θ ↔ _
    rw [← sq_lt_sq₀ (norm_nonneg _) hR, frameChart_pair_norm_sq,
      show z.1 ^ 2 + z.2 ^ 2 = _ from frameProjection_sq_direction p w J,
      mul_pow, mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hJ)]
    constructor <;> intro h <;> linarith only [h, Real.sin_sq_add_cos_sq θ]
  change (0 < sphereFrame p (w : Space) 2 ∧ z ∈ frameChartDisk (J * Real.sin θ)) ↔
    sphericalArc w p < θ
  rw [hplane, ← hcos_iff]
  constructor
  · rintro ⟨hw, hsq⟩
    exact (sq_lt_sq₀ hcθ.le hw.le).1 hsq
  · intro hw
    exact ⟨hcθ.trans hw, (sq_lt_sq₀ hcθ.le (hcθ.trans hw).le).2 hw⟩

/-- The same-cap word estimate for physical arc radius, with two spare rotation orders. -/
theorem norm_rotationWord_le_physicalArcBall_sobolev {J r : ℝ}
    (hr : 0 < r) (hrJ : r ≤ J / 4) (p w : UnitSphere)
    (hw : J * sphericalArc w p < r) {f : Space → F} (hf : ContDiff ℝ ∞ f)
    (W : List (Space →L[ℝ] Space)) :
    ∃ E : Space ≃ₗᵢ[ℝ] Space, E (p : Space) = p ∧
      let N := fun V : List (Space →L[ℝ] Space) =>
        localSquareNorm (physicalSphereArea J) {v | J * sphericalArc v p < r}
          (fun v => rotationWord J V f (J • (v : Space)))
      let A := transportedRoundDiskRotation p E false
      let B := transportedRoundDiskRotation p E true
      ‖rotationWord J W f (J • (w : Space))‖ ≤
        (8 / r) * N W + 2 * N (A :: W) + 3 * N (B :: W) + r * N (A :: B :: W) := by
  have hJ : 0 < J := by linarith only [hr, hrJ]
  let θ := r / J
  let R := J * Real.sin θ
  have hθ : 0 < θ := div_pos hr hJ
  have hθJ : J * θ = r := by
    dsimp only [θ]
    rw [mul_comm, div_mul_cancel₀ _ hJ.ne']
  have hθ' : θ < Real.pi / 2 := by
    have ht : θ ≤ 1 / 4 := (div_le_iff₀ hJ).mpr (by linarith only [hrJ])
    linarith only [ht, Real.one_le_pi_div_two]
  have hupper : R ≤ r :=
    (mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) hJ.le).trans_eq hθJ
  have hlower : r / 2 ≤ R := by
    have hc : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      linarith only [Real.pi_le_four]
    have ht := (mul_le_mul_of_nonneg_right hc hθ.le).trans (Real.mul_le_sin hθ.le hθ'.le)
    have h := mul_le_mul_of_nonneg_left ht hJ.le
    calc
      r / 2 = (J * θ) * (1 / 2) := by rw [hθJ]; ring
      _ ≤ R := by
        rw [mul_right_comm J θ, mul_assoc]
        exact h
  have hR : 0 < R := (half_pos hr).trans_le hlower
  have hcap : physicalRoundDisk p J R = {v | J * sphericalArc v p < r} := by
    rw [physicalRoundDisk_eq_arcBall hJ hθ.le hθ' p]
    ext v
    change sphericalArc v p < r / J ↔ J * sphericalArc v p < r
    rw [lt_div_iff₀ hJ, mul_comm (sphericalArc v p) J]
  have hw' : w ∈ physicalRoundDisk p J R := by rw [hcap]; exact hw
  obtain ⟨E, hE, h⟩ := norm_rotationWord_le_physicalRoundDisk_sobolev hR
    (hupper.trans hrJ) p w hw' hf W
  refine ⟨E, hE, ?_⟩
  dsimp only at h ⊢
  rw [hcap] at h
  have hcoeff : 4 / R ≤ 8 / r := by
    apply (div_le_div_iff₀ hR hr).2
    linarith only [hlower]
  exact h.trans (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_right hupper (Real.sqrt_nonneg _)))

/-- Same-cap pointwise estimate for a smooth field on a disk of physical arc radius. -/
theorem norm_le_physicalArcBall_sobolev {J r : ℝ} (hr : 0 < r) (hrJ : r ≤ J / 4)
    (p w : UnitSphere) (hw : J * sphericalArc w p < r)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    ∃ E : Space ≃ₗᵢ[ℝ] Space, E (p : Space) = p ∧
      let N := fun g : Space → F =>
        localSquareNorm (physicalSphereArea J) {v | J * sphericalArc v p < r}
          (fun v => g (J • (v : Space)))
      let X := scaledRotationDeriv J (transportedRoundDiskRotation p E false)
      let Y := scaledRotationDeriv J (transportedRoundDiskRotation p E true)
      ‖f (J • (w : Space))‖ ≤ (8 / r) * N f + 2 * N (X f) + 3 * N (Y f) + r * N (X (Y f)) := by
  simpa only [rotationWord_nil, rotationWord_cons] using
    norm_rotationWord_le_physicalArcBall_sobolev hr hrJ p w hw hf []

end NLW
