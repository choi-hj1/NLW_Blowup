module

public import NLW.Cauchy.UnitCone
public import NLW.Cauchy.Sphere
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
import NLW.Cauchy.CompactIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Retarded integration on the compact unit backward cone -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace NLW

private theorem continuous_sample_proj :
    Continuous (fun q : (UnitCone × ℝ) × UnitSphere ↦
      coneSample q.1.1 (projIcc 0 1 zero_le_one q.1.2) q.2) := by
  have hproj : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact continuous_coneSample.comp
    (continuous_fst.fst.prodMk
      ((hproj.comp continuous_fst.snd).prodMk continuous_snd))

private noncomputable def coneAngular (f : C(UnitCone, ℝ)) (z : UnitCone) (s : ℝ) : ℝ :=
  ∫ η : UnitSphere, f (coneSample z (projIcc 0 1 zero_le_one s) η) ∂sphereProb

private theorem continuous_coneAngular (f : C(UnitCone, ℝ)) :
    Continuous (fun q : UnitCone × ℝ ↦ coneAngular f q.1 q.2) :=
  continuous_compact_integral (μ := sphereProb)
    (F := fun (q : UnitCone × ℝ) η ↦ f (coneSample q.1 (projIcc 0 1 zero_le_one q.2) η))
    (f.continuous.comp continuous_sample_proj)

private theorem integrable_coneSample (f : C(UnitCone, ℝ)) (z : UnitCone) (s : ℝ) :
    Integrable (fun η : UnitSphere ↦ f (coneSample z (projIcc 0 1 zero_le_one s) η)) sphereProb :=
  ((f.continuous.comp continuous_sample_proj).comp
    (Continuous.prodMk_right (z, s))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem norm_coneAngular_le (f : C(UnitCone, ℝ)) (z : UnitCone) (s : ℝ) :
    ‖coneAngular f z s‖ ≤ ‖f‖ := by
  simpa only [coneAngular, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := sphereProb)
      (Filter.Eventually.of_forall fun η ↦ f.norm_coe_le_norm
        (coneSample z (projIcc 0 1 zero_le_one s) η)))

private noncomputable def coneWeighted (f : C(UnitCone, ℝ)) (z : UnitCone) (s : ℝ) : ℝ :=
  (1 - s) * coneAngular f z s

private theorem continuous_coneWeighted (f : C(UnitCone, ℝ)) :
    Continuous (fun q : UnitCone × ℝ ↦ coneWeighted f q.1 q.2) :=
  (continuous_const.sub continuous_snd).mul (continuous_coneAngular f)

private theorem integrableOn_coneWeighted (f : C(UnitCone, ℝ)) (z : UnitCone) :
    IntegrableOn (coneWeighted f z) (Ioc (0 : ℝ) 1) := by
  have hc : Continuous (coneWeighted f z) :=
    (continuous_coneWeighted f).comp (Continuous.prodMk_right z)
  exact (hc.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private noncomputable def coneIntegral (f : C(UnitCone, ℝ)) (z : UnitCone) : ℝ :=
  z.val.1 ^ 2 * ∫ s in Ioc (0 : ℝ) 1, coneWeighted f z s

private theorem continuous_coneIntegral (f : C(UnitCone, ℝ)) : Continuous (coneIntegral f) := by
  have htime : Continuous (fun z : UnitCone ↦ z.val.1) := continuous_fst.comp continuous_subtypeVal
  have hint : Continuous (fun z ↦ ∫ s in Ioc (0 : ℝ) 1, coneWeighted f z s) := by
    simpa only [integral_Icc_eq_integral_Ioc] using
      (continuous_parametric_integral_of_continuous
        (μ := volume) (f := coneWeighted f) (continuous_coneWeighted f)
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  exact (htime.pow 2).mul hint

private theorem norm_coneIntegral_le (f : C(UnitCone, ℝ)) (z : UnitCone) :
    ‖coneIntegral f z‖ ≤ ‖f‖ := by
  have houter : ‖∫ s in Ioc (0 : ℝ) 1, coneWeighted f z s‖ ≤ ‖f‖ := by
    have hlen : volume.real (Ioc (0 : ℝ) 1) = 1 := by
      simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    calc
      _ ≤ ‖f‖ * volume.real (Ioc (0 : ℝ) 1) := by
        refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs ↦ ?_
        rw [coneWeighted, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hs.1.le)).trans
          (norm_coneAngular_le f z s)
      _ = ‖f‖ := by rw [hlen, mul_one]
  rw [coneIntegral, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ z.property.1 z.property.2.1)).trans houter

private noncomputable def coneDuhamelLinear : C(UnitCone, ℝ) →ₗ[ℝ] C(UnitCone, ℝ) where
  toFun f := ⟨coneIntegral f, continuous_coneIntegral f⟩
  map_add' f g := by
    ext z
    change coneIntegral (f + g) z = coneIntegral f z + coneIntegral g z
    have hweight : coneWeighted (f + g) z = fun s ↦ coneWeighted f z s + coneWeighted g z s := by
      funext s
      simp only [coneWeighted, coneAngular, add_apply]
      rw [integral_add (integrable_coneSample f z s) (integrable_coneSample g z s), mul_add]
    dsimp only [coneIntegral]
    rw [hweight, integral_add (integrableOn_coneWeighted f z) (integrableOn_coneWeighted g z),
      mul_add]
  map_smul' c f := by
    ext z
    change coneIntegral (c • f) z = c * coneIntegral f z
    have hweight : coneWeighted (c • f) z = fun s ↦ c * coneWeighted f z s := by
      funext s
      simp only [coneWeighted, coneAngular, smul_apply, smul_eq_mul,
        integral_const_mul]
      rw [mul_left_comm]
    dsimp only [coneIntegral]
    rw [hweight, integral_const_mul, mul_left_comm]

private theorem norm_coneDuhamelLinear_le (f : C(UnitCone, ℝ)) :
    ‖coneDuhamelLinear f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 (norm_coneIntegral_le f)

/-- Retarded Duhamel averaging on the unit cone as a continuous linear map
in the supremum norm. -/
noncomputable def coneDuhamel : C(UnitCone, ℝ) →L[ℝ] C(UnitCone, ℝ) :=
  coneDuhamelLinear.mkContinuous 1 norm_coneDuhamelLinear_le

/-- Evaluation of the cone operator. Projecting onto the closed unit interval
defines the integrand for all real s and is the identity on the integration interval. -/
theorem coneDuhamel_apply (f : C(UnitCone, ℝ)) (z : UnitCone) :
    coneDuhamel f z = z.val.1 ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
      ∫ η : UnitSphere, f (coneSample z (projIcc 0 1 zero_le_one s) η) ∂sphereProb := by
  unfold coneDuhamel coneDuhamelLinear coneIntegral coneWeighted coneAngular
  rfl

/-- The cone Duhamel operator has supremum operator norm at most one. -/
theorem norm_coneDuhamel_le : ‖coneDuhamel‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one norm_coneDuhamelLinear_le

private theorem continuous_cone_pull_arg :
    Continuous (fun p : (ℝ × Space) × UnitCone ↦
      (p.1.1 * p.2.val.1, p.1.2 + p.1.1 • p.2.val.2)) := by
  have hz : Continuous (fun p : (ℝ × Space) × UnitCone ↦ p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact (continuous_fst.fst.mul hz.fst).prodMk
    (continuous_fst.snd.add (continuous_fst.fst.smul hz.snd))

/-- Pull a spacetime field back to the fixed unit cone by translating space
by the second coordinate of q and scaling both coordinates by its first coordinate. -/
def conePull (u : (ℝ × Space) →ᵇ ℝ) (q : ℝ × Space) : C(UnitCone, ℝ) :=
  ⟨fun z ↦ u (q.1 * z.val.1, q.2 + q.1 • z.val.2),
    u.continuous.comp (continuous_cone_pull_arg.comp (Continuous.prodMk_right q))⟩

/-- The pointwise formula for the pullback to the unit cone. -/
@[simp] theorem conePull_apply (u : (ℝ × Space) →ᵇ ℝ) (q : ℝ × Space) (z : UnitCone) :
    conePull u q z = u (q.1 * z.val.1, q.2 + q.1 • z.val.2) := by
  unfold conePull
  rfl

/-- The pullback varies continuously with its tip in the supremum norm. -/
theorem continuous_conePull (u : (ℝ × Space) →ᵇ ℝ) : Continuous (conePull u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (u.continuous.comp continuous_cone_pull_arg)

/-- Pullback to the unit cone does not increase the supremum norm. -/
theorem norm_conePull_le (u : (ℝ × Space) →ᵇ ℝ) (q : ℝ × Space) :
    ‖conePull u q‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z ↦ ?_
  rw [conePull_apply]
  exact u.norm_coe_le_norm (q.1 * z.val.1, q.2 + q.1 • z.val.2)

end NLW
