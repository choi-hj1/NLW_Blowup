module

public import NLW.Scalar.NonproductSource
public import NLW.Scalar.EncodedOperator
public import NLW.Scalar.ConvolutionLinear
import Mathlib.Tactic.Positivity

/-! # The source operator for the convolution fold

The fixed schedule, coefficient slices and field slices supply the inputs to the joint source
estimate of Section 9.4. The scaled convolution then gives a continuous real multilinear operator in
the weighted source coordinates.
-/

public section

namespace NLW.Fold

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

/-- The fixed time scale, threshold data and schedule conditions of Section 9.4. -/
structure Schedule (p l : ℕ) where
  h : ℝ
  δ : ℝ
  C : ℝ
  t : ℝ
  K : ℕ → ℝ
  levels : ℝ → Finset ℕ
  Δ : ℕ → ℝ → ℝ
  h_pos : 0 < h
  h_le_one : h ≤ 1
  δ_pos : 0 < δ
  t_nonneg : 0 ≤ t
  one_le_C : 1 ≤ C
  two_le_l : 2 ≤ l
  l_le_p : l ≤ p
  K_nonneg : ∀ i, 0 ≤ K i
  gap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)
  measurable_active : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0)
  increment_bounds : ∀ᵐ a ∂(volume.restrict (Ioi t)), ∀ i ∈ levels a,
    0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a
  threshold_cap : ∀ᵐ a ∂(volume.restrict (Ioi t)), ∀ i ∈ levels a,
    K i ≤ Real.log (h * Real.exp (-δ * a))⁻¹ ^ (1 / 16 : ℝ)

variable {p l : ℕ} (s : Schedule p l)

/-- Time measure on the open half-line of the schedule. -/
@[expose] noncomputable def Schedule.timeMeasure : Measure ℝ := volume.restrict (Ioi s.t)

/-- Joint time and spatial frequency measure. -/
@[expose] noncomputable def Schedule.jointMeasure : Measure (ℝ × Space) :=
  s.timeMeasure.prod volume

/-- The exponentially decreasing scale. -/
@[expose] noncomputable def Schedule.scale (a : ℝ) : ℝ := s.h * Real.exp (-s.δ * a)

/-- The base exponent of all threshold weights. -/
@[expose] def Schedule.base (a : ℝ) : ℝ := 100 * s.δ * a

/-- The full exponent used on the high-frequency source. -/
@[expose] noncomputable def Schedule.exponent : ℝ → ℝ :=
  sourceFullExponent s.levels s.Δ s.base

/-- The source threshold weight on time and frequency. -/
@[expose] noncomputable def Schedule.plusWeight : ℝ × Space → ℝ :=
  sourcePlusWeight s.levels s.K s.Δ s.base s.scale s.C

/-- Spatial slice weight for the coefficient. -/
@[expose] noncomputable def Schedule.coefficientWeight (a : ℝ) (x : Space) : ℝ :=
  thresholdWeightPlus (s.levels a) s.K (fun i => s.Δ i a) (s.base a) s.C (s.scale a)
    (japaneseBracket x) * thresholdD4 (s.scale a) (japaneseBracket x)

/-- Spatial slice weight for the fields. -/
@[expose] noncomputable def Schedule.fieldWeight (a : ℝ) (x : Space) : ℝ :=
  thresholdWeightOut (s.levels a) s.K (fun i => s.Δ i a) (s.base a) s.C (s.scale a)
    (japaneseBracket x) * thresholdD4 (s.scale a) (japaneseBracket x)

/-- The time-weighted Fourier L¹ mass of a field. -/
@[expose] noncomputable def Schedule.mass (v : ℝ → Space → ℂ) (a : ℝ) : ℝ :=
  Real.exp (s.base a) * s.scale a ^ (20 : ℕ) * lpNorm (v a) 1 volume

/-- The spatial L² norm of the weighted Fourier field at each time. -/
@[expose] noncomputable def Schedule.weightedField (v : ℝ → Space → ℂ) (a : ℝ) : ℝ :=
  lpNorm (fun x => s.fieldWeight a x • v a x) 2 volume

/-- The jointly measurable fixed coefficient and its slice estimates. -/
structure Coefficient (c : ℝ → Space → ℂ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  measurable : Measurable (uncurry c)
  slices : ∀ᵐ a ∂s.timeMeasure,
    Integrable (c a) ∧ MemLp (fun x => s.coefficientWeight a x • c a x) 2 volume ∧
    lpNorm (c a) 1 volume ≤ D ∧
    lpNorm (fun x => s.coefficientWeight a x • c a x) 2 volume ≤ D * Real.exp (s.base a)

/-- Slice estimates for one jointly measurable field. The common bound controls
the two time-L² norms and the essential bound for the mass. -/
structure FieldSlices (v : ℝ → Space → ℂ) (B : ℝ) : Prop where
  measurable : Measurable (uncurry v)
  slices : ∀ᵐ a ∂s.timeMeasure,
    Integrable (v a) ∧ MemLp (fun x => s.fieldWeight a x • v a x) 2 volume
  mass_memLp : MemLp (s.mass v) 2 s.timeMeasure
  weighted_memLp : MemLp (s.weightedField v) 2 s.timeMeasure
  mass_lpNorm_le : lpNorm (s.mass v) 2 s.timeMeasure ≤ B
  weighted_lpNorm_le : lpNorm (s.weightedField v) 2 s.timeMeasure ≤ B
  mass_le_ae : ∀ᵐ a ∂s.timeMeasure, s.mass v a ≤ B

variable {E : Type*} [NormedAddCommGroup E]

/-- The coefficient-initialized convolution in index order, scaled by the
inverse square of the time scale. -/
@[expose] noncomputable def profile (c : ℝ → Space → ℂ)
    (q : E → ℝ → Space → ℂ) (u : Fin l → E) (z : ℝ × Space) : ℂ :=
  s.scale z.1 ^ (-2 : ℝ) • fieldConvolution (c z.1) (fun i => q (u i) z.1) z.2

/-- The mixed time weight and explicit convolution constant for the operator. -/
@[expose] noncomputable def bound (D Cq : ℝ) : ℝ :=
  2 * (((p : ℝ) + 1) ^ 4 * D * ((l : ℝ) + 1) *
    (⨆ a : Ioi s.t, nonproductWeight s.h s.δ l a) * Cq ^ l)

private theorem bound_mul_prod (D Cq : ℝ) (u : Fin l → E) :
    2 * (((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) *
      (⨆ a : Ioi s.t, nonproductWeight s.h s.δ l a) * ∏ i, Cq * ‖u i‖) =
      bound s D Cq * ∏ i, ‖u i‖ := by
  rw [Finset.prod_mul_distrib]
  simp only [bound, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [mul_assoc]

/-- The three joint source memberships and the source norm bound for a tuple
of fields follow from the individual slice estimates. -/
theorem nonproduct_source_memLp_and_le {c : ℝ → Space → ℂ} {D Cq : ℝ}
    {q : E → ℝ → Space → ℂ} (hc : Coefficient s c D)
    (hq : ∀ v : E, FieldSlices s (q v) (Cq * ‖v‖)) (u : Fin l → E) :
    MemLp (sourceX0Profile s.scale s.plusWeight (profile s c q u)) 2 s.jointMeasure ∧
    MemLp (sourceLowProfile s.scale s.plusWeight (profile s c q u)) 2 s.jointMeasure ∧
    MemLp (sourceHighProfile s.scale s.exponent (profile s c q u)) 2 s.jointMeasure ∧
    sourceX s.jointMeasure s.scale s.exponent s.plusWeight (profile s c q u) ≤
      bound s D Cq * ∏ i, ‖u i‖ := by
  have result := NLW.nonproduct_source_memLp_and_le
    (q := fun i => q (u i)) (B := fun i => Cq * ‖u i‖)
    s.h_pos s.h_le_one s.δ_pos s.t_nonneg s.one_le_C hc.nonneg s.two_le_l s.l_le_p
    s.K_nonneg s.gap s.measurable_active hc.measurable (fun i => (hq (u i)).measurable)
    s.increment_bounds hc.slices (fun i => (hq (u i)).slices)
    (fun i => (hq (u i)).mass_memLp) (fun i => (hq (u i)).weighted_memLp)
    (fun i => (hq (u i)).mass_lpNorm_le) (fun i => (hq (u i)).weighted_lpNorm_le)
    (fun i => (hq (u i)).mass_le_ae) s.threshold_cap
  exact ⟨result.1, result.2.1, result.2.2.1,
    result.2.2.2.trans_eq (bound_mul_prod s D Cq u)⟩

private theorem Schedule.scale_pos (a : ℝ) : 0 < s.scale a :=
  mul_pos s.h_pos (Real.exp_pos _)

private theorem Schedule.scale_lt_one {a : ℝ} (ha : a ∈ Ioi s.t) : s.scale a < 1 := by
  have hexp : Real.exp (-s.δ * a) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr s.δ_pos)
      (s.t_nonneg.trans_lt ha))
  exact (mul_lt_mul_of_pos_left hexp s.h_pos).trans_le (by rw [mul_one]; exact s.h_le_one)

/-- The time scale is continuous on the real time axis. -/
theorem Schedule.continuous_scale : Continuous s.scale := by
  unfold Schedule.scale
  fun_prop

private theorem Schedule.measurable_base : Measurable s.base := by
  unfold Schedule.base
  fun_prop

private theorem Schedule.coordinates_pos :
    ∀ᵐ z ∂s.jointMeasure, 0 < s.scale z.1 ∧ s.scale z.1 < 1 ∧ 0 < s.plusWeight z := by
  have hfst : QuasiMeasurePreserving Prod.fst s.jointMeasure s.timeMeasure :=
    Measure.quasiMeasurePreserving_fst
  have htime : ∀ᵐ a ∂s.timeMeasure, a ∈ Ioi s.t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hfst.ae htime] with z hz
  exact ⟨s.scale_pos _, s.scale_lt_one hz, Real.exp_pos _⟩

omit [NormedAddCommGroup E] in
/-- The actual scaled fold is jointly measurable when its inputs are. -/
theorem measurable_profile {c : ℝ → Space → ℂ} {q : E → ℝ → Space → ℂ}
    (hc : Measurable (uncurry c)) (hq : ∀ v, Measurable (uncurry (q v))) (u : Fin l → E) :
    Measurable (profile s c q u) := by
  have hscale : Continuous (fun a => s.scale a ^ (-2 : ℝ)) :=
    s.continuous_scale.rpow_const (fun a => Or.inl (s.scale_pos a).ne')
  exact (hscale.measurable.comp measurable_fst).smul
    (measurable_fieldConvolution hc (fun i => hq (u i)))

private theorem fieldConvolution_update_congr_ae_prod {μ : Measure ℝ}
    {c x y : ℝ → Space → ℂ} {v : Fin l → ℝ → Space → ℂ} (i : Fin l)
    (hc : Measurable (uncurry c)) (hv : ∀ j, Measurable (uncurry (v j)))
    (hx : Measurable (uncurry x)) (hy : Measurable (uncurry y))
    (hxy : uncurry x =ᵐ[μ.prod volume] uncurry y) :
    (fun z : ℝ × Space =>
      fieldConvolution (c z.1) (update (fun j => v j z.1) i (x z.1)) z.2)
    =ᵐ[μ.prod volume] (fun z =>
      fieldConvolution (c z.1) (update (fun j => v j z.1) i (y z.1)) z.2) := by
  have hupdate (w : ℝ → Space → ℂ) (a : ℝ) :
      (fun j => update v i w j a) = update (fun j => v j a) i (w a) :=
    comp_update (fun f : ℝ → Space → ℂ => f a) v i w
  simp only [← hupdate]
  apply fieldConvolution_congr_ae_prod hc hc
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hx
    · simpa only [update_of_ne hj] using hv j
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hy
    · simpa only [update_of_ne hj] using hv j
  · exact EventuallyEq.rfl
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hxy
    · rw [update_of_ne hj, update_of_ne hj]

section Operator

variable [NormedSpace ℝ E]

variable {c : ℝ → Space → ℂ} {D Cq : ℝ} {q : E → ℝ → Space → ℂ}
  (hc : Coefficient s c D) (hq : ∀ v : E, FieldSlices s (q v) (Cq * ‖v‖))
  (hqAdd : ∀ x y : E, uncurry (q (x + y)) =ᵐ[s.jointMeasure] uncurry (q x) + uncurry (q y))
  (hqSmul : ∀ (r : ℝ) (x : E), uncurry (q (r • x)) =ᵐ[s.jointMeasure] r • uncurry (q x))

include hc hq hqAdd in
omit [NormedSpace ℝ E] in
private theorem profile_update_add_ae (u : Fin l → E) (i : Fin l) (x y : E) :
    profile s c q (update u i (x + y)) =ᵐ[s.jointMeasure]
      profile s c q (update u i x) + profile s c q (update u i y) := by
  have hcongr := fieldConvolution_update_congr_ae_prod (μ := s.timeMeasure)
    (v := fun j => q (u j)) i hc.measurable (fun j => (hq (u j)).measurable)
    (hq (x + y)).measurable
    (show Measurable (uncurry (q x + q y)) from (hq x).measurable.add (hq y).measurable)
    (hqAdd x y)
  have hlinear := fieldConvolution_update_add_ae_prod (μ := s.timeMeasure)
    (q := fun j => q (u j)) i hc.measurable (fun j => (hq (u j)).measurable)
    (hq x).measurable (hq y).measurable (hc.slices.mono fun _ ha => ha.1)
    (fun j => (hq (u j)).slices.mono fun _ ha => ha.1)
    ((hq x).slices.mono fun _ ha => ha.1) ((hq y).slices.mono fun _ ha => ha.1)
  refine (hcongr.trans hlinear).mono ?_
  intro z hz
  have hupdate (v : E) :
      (fun j => q (update u i v j) z.1) = update (fun j => q (u j) z.1) i (q v z.1) :=
    comp_update (fun v => q v z.1) u i v
  simp only [Pi.add_apply, profile, hupdate, hz, smul_add]

include hc hq hqSmul in
private theorem profile_update_smul_ae (u : Fin l → E) (i : Fin l) (r : ℝ) (x : E) :
    profile s c q (update u i (r • x)) =ᵐ[s.jointMeasure] r • profile s c q (update u i x) := by
  have hcongr := fieldConvolution_update_congr_ae_prod (μ := s.timeMeasure)
    (v := fun j => q (u j)) i hc.measurable (fun j => (hq (u j)).measurable)
    (hq (r • x)).measurable
    (show Measurable (uncurry (r • q x)) from
      (measurable_const (a := r)).smul (hq x).measurable)
    (hqSmul r x)
  have hlinear := fieldConvolution_update_smul_ae_prod (μ := s.timeMeasure)
    (q := fun j => q (u j)) (r := fun _ => r) i measurable_const
    hc.measurable (fun j => (hq (u j)).measurable) (hq x).measurable
  refine (hcongr.trans hlinear).mono ?_
  intro z hz
  have hupdate (v : E) :
      (fun j => q (update u i v j) z.1) = update (fun j => q (u j) z.1) i (q v z.1) :=
    comp_update (fun v => q v z.1) u i v
  simp only [Pi.smul_apply, profile, hupdate, hz]
  exact smul_comm _ _ _

/-- The continuous real multilinear operator obtained by encoding the scaled
convolution in the source coordinates. -/
noncomputable def encodedOperator :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => E) (Lp ℂ 2 s.jointMeasure) :=
  sourceEncodedOperator (profile s c q) s.continuous_scale.measurable
    (measurable_sourceFullExponent s.levels s.measurable_active s.measurable_base)
    (measurable_thresholdWeightPlus_schedule_of_finite_levels s.levels s.K s.C
      s.measurable_active s.measurable_base s.continuous_scale.measurable)
    s.coordinates_pos
    (fun u => ⟨(nonproduct_source_memLp_and_le s hc hq u).1,
      (nonproduct_source_memLp_and_le s hc hq u).2.2.1⟩)
    (profile_update_add_ae s hc hq hqAdd)
    (profile_update_smul_ae s hc hq hqSmul)
    (fun u => (nonproduct_source_memLp_and_le s hc hq u).2.2.2)

private theorem bound_nonneg (hD : 0 ≤ D) (hCq : 0 ≤ Cq) : 0 ≤ bound s D Cq := by
  have hS : 0 ≤ ⨆ a : Ioi s.t, nonproductWeight s.h s.δ l a := by
    apply Real.iSup_nonneg
    intro a
    have Hpos := s.scale_pos a
    have Hle := (s.scale_lt_one a.property).le
    have hlog : 0 ≤ Real.log (1 / s.scale a) :=
      Real.log_nonneg ((le_div_iff₀ Hpos).2 (by rwa [one_mul]))
    unfold nonproductWeight
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog _)
      (Real.rpow_nonneg Hpos.le _)) (Real.exp_pos _).le
  unfold bound
  positivity

/-- The encoded multilinear operator has the explicit Section 9.4 product bound. -/
theorem norm_encodedOperator_le (hCq : 0 ≤ Cq) :
    ‖encodedOperator s hc hq hqAdd hqSmul‖ ≤ bound s D Cq := by
  unfold encodedOperator
  exact norm_sourceEncodedOperator_le _ _ _ _ _ _ _ _ _ (bound_nonneg s hc.nonneg hCq)

/-- Decoding gives the actual scaled convolution almost everywhere in time and
frequency. -/
theorem sourceDecode_encodedOperator_ae (u : Fin l → E) :
    sourceDecode s.scale s.exponent s.plusWeight (encodedOperator s hc hq hqAdd hqSmul u)
      =ᵐ[s.jointMeasure] profile s c q u := by
  unfold encodedOperator
  exact sourceDecode_sourceEncodedOperator_ae _ _ _ _ _ _ _ _ _ u

end Operator

end NLW.Fold
