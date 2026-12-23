module

public import NLW.Radial.SmallProductRadial
import NLW.Radial.SmallProductPeriod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tangential averages on the outer interval

Lemma B.1. The structure `SmallTangentialAverage` records the properties of an average in the
tangential variables: it commutes with the radial derivative, with the torus derivatives and the
scaled rotations and with the multiplication by radial functions, and it is bounded in the weighted
norms on functions periodic in the torus variables. They are proved here for the averages along the
two torus directions, of arbitrary width, for a weight which does not depend on the torus variables.
The averages over rotations of the sphere are treated in `SmallProductRotation`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The unit vectors of the two torus directions. -/
@[expose] def smallTorusUnit (i : Fin 2) : Outer := (0, (if i = 0 then (1, 0) else (0, 1)), 0)

/-- The smooth functions of period one in both torus variables. -/
@[expose] def smallPeriodic : Subalgebra ℝ Smooth where
  carrier := {u | ∀ i z, (u : Outer → ℝ) (z + smallTorusUnit i) = (u : Outer → ℝ) z}
  mul_mem' {u v} hu hv i z := by
    change (u : Outer → ℝ) _ * (v : Outer → ℝ) _ = (u : Outer → ℝ) _ * (v : Outer → ℝ) _
    rw [hu i z, hv i z]
  add_mem' {u v} hu hv i z := by
    change (u : Outer → ℝ) _ + (v : Outer → ℝ) _ = (u : Outer → ℝ) _ + (v : Outer → ℝ) _
    rw [hu i z, hv i z]
  algebraMap_mem' c i z := rfl

theorem mem_smallPeriodic {u : Smooth} : u ∈ smallPeriodic ↔
    ∀ i z, (u : Outer → ℝ) (z + smallTorusUnit i) = (u : Outer → ℝ) z := Iff.rfl

theorem affineDerivation_mem_smallPeriodic {u : Smooth} (hu : u ∈ smallPeriodic) (v : Outer)
    {L : Outer →L[ℝ] Outer} (hL : ∀ i, L (smallTorusUnit i) = 0) :
    joinedAffineDerivation v L u ∈ smallPeriodic := by
  intro i z
  have h : (fun y => (u : Outer → ℝ) (y + smallTorusUnit i)) = (u : Outer → ℝ) := funext (hu i)
  have h₁ : fderiv ℝ (u : Outer → ℝ) (z + smallTorusUnit i) = fderiv ℝ (u : Outer → ℝ) z := by
    rw [← fderiv_comp_add_right, h]
  change fderiv ℝ (u : Outer → ℝ) (z + smallTorusUnit i) (v + L (z + smallTorusUnit i)) = _
  rw [h₁, map_add L, hL, add_zero]
  rfl

theorem joinedOuterRotation_torusUnit (S : ℝ) (k : Fin 3) (i : Fin 2) :
    joinedOuterRotation S k (smallTorusUnit i) = 0 :=
  joinedOuterRotation_eq_zero S k rfl

theorem radial_mem_smallPeriodic {u : Smooth} (hu : u ∈ smallPeriodic) :
    joinedSmoothRadial u ∈ smallPeriodic :=
  affineDerivation_mem_smallPeriodic hu _ fun _ => rfl

theorem letter_mem_smallPeriodic (S : ℝ) (j : Letters) {u : Smooth} (hu : u ∈ smallPeriodic) :
    joinedSmoothLetter S j u ∈ smallPeriodic := by
  cases j with
  | inl i => exact affineDerivation_mem_smallPeriodic hu _ fun _ => rfl
  | inr k => exact affineDerivation_mem_smallPeriodic hu _ (joinedOuterRotation_torusUnit S k)

theorem radialFunction_mem_smallPeriodic {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) :
    joinedSmoothRadialFunction t ht ∈ smallPeriodic := fun i z => by
  change t (z.1 + 0) = t z.1
  rw [add_zero]

/-- The average along one direction preserves the periodic functions. -/
theorem average_mem_smallPeriodic (e : Outer) (τ : ℝ) {u : Smooth} (hu : u ∈ smallPeriodic) :
    joinedSmoothAverage e τ u ∈ smallPeriodic := fun i z => by
  rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change (u : Outer → ℝ) (z + smallTorusUnit i + _) = (u : Outer → ℝ) (z + _)
  rw [add_right_comm, hu]

/-- The properties of the tangential part of the average `Π_τ`, with the bound
`C` in the weighted norms. -/
structure SmallTangentialAverage (S : ℝ) {ρ : Cell → ℝ} (hρ : Continuous ρ)
    (T : Smooth →ₗ[ℝ] Smooth) (C : ℝ) : Prop where
  radial : ∀ u, joinedSmoothRadial (T u) = T (joinedSmoothRadial u)
  letter : ∀ j u, joinedSmoothLetter S j (T u) = T (joinedSmoothLetter S j u)
  mul : ∀ (t : ℝ → ℝ) (ht : ContDiff ℝ ∞ t) u,
    T (joinedSmoothRadialFunction t ht * u) = joinedSmoothRadialFunction t ht * T u
  periodic : ∀ u ∈ smallPeriodic, T u ∈ smallPeriodic
  support : ∀ X u, JoinedRadialSupport X u → JoinedRadialSupport X (T u)
  norm_le : ∀ a b, ∀ u ∈ smallPeriodic, smallSeminorm S a b hρ (T u) ≤ C * smallSeminorm S a b hρ u

namespace SmallTangentialAverage

variable {S : ℝ} {ρ : Cell → ℝ} {hρ : Continuous ρ} {T T' : Smooth →ₗ[ℝ] Smooth} {C C' : ℝ}

theorem id : SmallTangentialAverage S hρ LinearMap.id 1 where
  radial _ := rfl
  letter _ _ := rfl
  mul _ _ _ := rfl
  periodic _ hu := hu
  support _ _ hu := hu
  norm_le _ _ _ _ := (one_mul _).ge

theorem comp (h : SmallTangentialAverage S hρ T C) (h' : SmallTangentialAverage S hρ T' C')
    (hC : 0 ≤ C) : SmallTangentialAverage S hρ (T ∘ₗ T') (C * C') where
  radial u := by rw [LinearMap.comp_apply, h.radial, h'.radial, LinearMap.comp_apply]
  letter j u := by rw [LinearMap.comp_apply, h.letter, h'.letter, LinearMap.comp_apply]
  mul t ht u := by rw [LinearMap.comp_apply, h'.mul, h.mul, LinearMap.comp_apply]
  periodic u hu := h.periodic _ (h'.periodic u hu)
  support X u hu := h.support X _ (h'.support X u hu)
  norm_le a b u hu := by
    rw [mul_assoc]
    exact (h.norm_le a b _ (h'.periodic u hu)).trans
      (mul_le_mul_of_nonneg_left (h'.norm_le a b u hu) hC)

end SmallTangentialAverage

section Average

variable {S : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)

/-- Jensen's inequality for an average over a compact family of maps with
probability measure, from the bound for almost every map. -/
theorem smallSeminorm_average_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {κ : Measure K}
    [IsProbabilityMeasure κ] {Φ : K → Outer → Outer}
    (hΦ : Continuous (Function.uncurry Φ)) {F u : Smooth}
    (hF : ∀ z, (F : Outer → ℝ) z = ∫ k, (u : Outer → ℝ) (Φ k z) ∂κ) {a b q : ℝ} (hq : 0 ≤ q)
    (h : ∀ᵐ k ∂κ, ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) (Φ k z)‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ ENNReal.ofReal q ^ (2 : ℝ) *
      ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S)) :
    smallSeminorm S a b hρ F ≤ q * smallSeminorm S a b hρ u := by
  have huc := (joinedSmoothAlgebra_contDiff u).continuous
  have hV₀ : 0 ≤ smallSeminorm S a b hρ u := apply_nonneg _ _
  have huV := (smallSeminorm_le_iff hρ hV₀ u).1 le_rfl
  have hρm : Measurable fun z : Outer => ENNReal.ofReal (ρ z.2) :=
    (hρ.comp continuous_snd).measurable.ennreal_ofReal
  have hj : Measurable (Function.uncurry fun (z : Outer) (k : K) =>
      ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) (Φ k z)‖ₑ ^ (2 : ℝ)) :=
    (hρm.comp measurable_fst).mul
      ((huc.comp (hΦ.comp continuous_swap)).measurable.eNorm.pow_const _)
  rw [smallSeminorm_le_iff hρ (by positivity)]
  calc
    _ ≤ ∫⁻ z in Icc a b ×ˢ univ, ∫⁻ k, ENNReal.ofReal (ρ z.2) *
        ‖(u : Outer → ℝ) (Φ k z)‖ₑ ^ (2 : ℝ) ∂κ ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
      refine lintegral_mono fun z => ?_
      have hm : Measurable fun k => ‖(u : Outer → ℝ) (Φ k z)‖ₑ :=
        (huc.comp (hΦ.comp (continuous_id.prodMk continuous_const))).measurable.eNorm
      rw [lintegral_const_mul _ (hm.pow_const _)]
      refine mul_le_mul_right ?_ _
      rw [hF]
      exact (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)).trans
        (lintegral_sq_le_of_measure_one (measure_univ (μ := κ)).le hm.aemeasurable)
    _ = ∫⁻ k, ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) *
        ‖(u : Outer → ℝ) (Φ k z)‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ).prod (smallCellMeasure S) ∂κ :=
      lintegral_lintegral_swap hj.aemeasurable
    _ ≤ ∫⁻ _k, ENNReal.ofReal q ^ (2 : ℝ) * ENNReal.ofReal (smallSeminorm S a b hρ u) ^ (2 : ℝ) ∂κ :=
      lintegral_mono_ae (h.mono fun k hk => hk.trans (mul_le_mul_right huV _))
    _ = _ := by
      rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul hq,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- Integration over a radial interval as an iterated integral. -/
theorem setLIntegral_outer (S a b : ℝ) {φ : Outer → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z in Icc a b ×ˢ univ, φ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) =
      ∫⁻ t in Icc a b, ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1,
        ∫⁻ v, φ (t, (r, s), v) ∂smallSphereMeasure S := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun t => ?_
  have h₁ : Measurable fun q : Cell => φ (t, q) := hφ.comp measurable_prodMk_left
  rw [smallCellMeasure, lintegral_prod _ h₁.aemeasurable]
  have h₂ : Measurable fun q : ℝ × ℝ => ∫⁻ v, φ (t, q, v) ∂smallSphereMeasure S :=
    h₁.lintegral_prod_right'
  rw [lintegral_prod _ h₂.aemeasurable]

private theorem lintegral_torus_shift (i : Fin 2) (s a b : ℝ) {φ : Outer → ℝ≥0∞} (hφ : Measurable φ)
    (hper : ∀ z, φ (z + smallTorusUnit i) = φ z) :
    ∫⁻ z in Icc a b ×ˢ univ, φ (z + s • smallTorusUnit i)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) =
      ∫⁻ z in Icc a b ×ˢ univ, φ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  have hs : Measurable fun z : Outer => z + s • smallTorusUnit i :=
    (continuous_id.add continuous_const).measurable
  rw [setLIntegral_outer S a b hφ, setLIntegral_outer S a b (φ := fun z => φ (z + s • smallTorusUnit i))
    (hφ.comp hs)]
  refine lintegral_congr fun t => ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have h (c r q : ℝ) (v : Space₃) : ((t, (r, q), v) : Outer) + c • smallTorusUnit 0 =
        (t, (r + c, q), v) := by simp [smallTorusUnit]
    simp only [h]
    refine lintegral_unit_period (fun r => ∫⁻ q in Icc (0 : ℝ) 1, ∫⁻ v, φ (t, (r, q), v)
      ∂smallSphereMeasure S) (fun r => ?_) s
    refine lintegral_congr fun q => lintegral_congr fun v => ?_
    have h₁ := hper (t, (r, q), v)
    rwa [← one_smul ℝ (smallTorusUnit _), h] at h₁
  · have h (c r q : ℝ) (v : Space₃) : ((t, (r, q), v) : Outer) + c • smallTorusUnit 1 =
        (t, (r, q + c), v) := by simp [smallTorusUnit]
    simp only [h]
    refine lintegral_congr fun r => ?_
    refine lintegral_unit_period (fun q => ∫⁻ v, φ (t, (r, q), v) ∂smallSphereMeasure S) (fun q => ?_) s
    refine lintegral_congr fun v => ?_
    have h₁ := hper (t, (r, q), v)
    rwa [← one_smul ℝ (smallTorusUnit _), h] at h₁

/-- Lemma B.1: the average along a torus direction, of any width, is a tangential average with bound
one. -/
theorem smallTangentialAverage_torus (hρΘ : ∀ Θ Θ' y, ρ (Θ, y) = ρ (Θ', y)) (i : Fin 2) (τ : ℝ) :
    SmallTangentialAverage S hρ (joinedSmoothAverage (smallTorusUnit i) τ) 1 where
  radial u := joinedAffineDerivation_average _ rfl τ u
  letter j u := by
    cases j with
    | inl k => exact joinedAffineDerivation_average _ rfl τ u
    | inr k => exact joinedAffineDerivation_average _ (joinedOuterRotation_torusUnit S k i) τ u
  mul t ht u := Subtype.ext <| funext fun z => by
    change _ = t z.1 * (joinedSmoothAverage (smallTorusUnit i) τ u : Outer → ℝ) z
    rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change t (z.1 + (τ * (k : ℝ)) * 0) * _ = _
    rw [mul_zero, add_zero]
  periodic u hu := average_mem_smallPeriodic _ τ hu
  support X u hu z hz := by
    rw [joinedSmoothAverage_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k => hu _ ?_)
    change z.1 + (τ * (k : ℝ)) * 0 ∉ X
    rwa [mul_zero, add_zero]
  norm_le a b u hu := by
    refine smallSeminorm_average_le hρ (κ := joinedKernelMeasure)
      (Φ := fun k z => z + (τ * (k : ℝ)) • smallTorusUnit i) (by fun_prop)
      (fun z => joinedSmoothAverage_apply _ _ _ _) zero_le_one
      (Filter.Eventually.of_forall fun k => ?_)
    rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
    have hm : Measurable fun z : Outer => ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ) :=
      (hρ.comp continuous_snd).measurable.ennreal_ofReal.mul (measurable_smooth_sq u)
    have hρs (z : Outer) (c : ℝ) : ρ (z + c • smallTorusUnit i).2 = ρ z.2 := by
      have h : (z + c • smallTorusUnit i).2.2 = z.2.2 := by
        change z.2.2 + c • (0 : Space₃) = z.2.2
        rw [smul_zero, add_zero]
      calc
        _ = ρ ((z + c • smallTorusUnit i).2.1, (z + c • smallTorusUnit i).2.2) := rfl
        _ = ρ (z.2.1, z.2.2) := by rw [h]; exact hρΘ _ _ _
    have h := lintegral_torus_shift (S := S) i (τ * (k : ℝ)) a b hm fun z => by
      have h₁ := hρs z 1
      rw [one_smul] at h₁
      rw [h₁, hu i z]
    simp only [hρs] at h
    exact h.le

end Average

end NLW
