module

public import NLW.Acoustic.VanishCloseAssembleFaceFunctional
public import NLW.Acoustic.VanishClosePairingCurrent

import all NLW.Acoustic.VanishClosePairingCurrent
import NLW.Acoustic.GraphJoinCurrentReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Domination of the current with a weight on the first field

Lemma 8.10, the bound `|ν| ≤ C₀ μ` at finite `k ≥ k_- = 1/8`, and (8.23), when the first field is
the Euclidean gradient. With the ratio `r` of the two roots, the position measure of the paper is
`r² μ₀` and its current is `r (p - m)`.

* `assembleFaceWeighted`: a measure with a continuous nonnegative density.
* `exists_assembleFace_current_bound`: the bound of the current, with a numerical constant.
* `assembleFace_velocity_null`: absolute continuity of the velocity measure.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

local instance instVanishCloseAssembleFaceDominationFactTwoPi : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

variable {outer : ℝ}

/-- The measure with density `r`. -/
@[expose] def assembleFaceWeighted (μ : Measure (Carrier outer)) (r : (Carrier outer) → ℝ) :
    Measure (Carrier outer) := μ.withDensity fun x ↦ ENNReal.ofReal (r x)

/-- A continuous density gives a finite measure. -/
theorem isFiniteMeasure_assembleFaceWeighted (μ : Measure (Carrier outer)) [IsFiniteMeasure μ]
    (r : C(Carrier outer, ℝ)) : IsFiniteMeasure (assembleFaceWeighted μ r) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn r.continuous.continuousOn
  refine isFiniteMeasure_withDensity ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (hC x (mem_univ x)))).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem assembleFaceWeighted_ac (μ : Measure (Carrier outer)) (r : (Carrier outer) → ℝ) :
    assembleFaceWeighted μ r ≪ μ := withDensity_absolutelyContinuous _ _

/-- A positive density gives an equivalent measure. -/
theorem ac_assembleFaceWeighted (μ : Measure (Carrier outer)) (r : C(Carrier outer, ℝ))
    (hr : ∀ x, 0 < r x) : μ ≪ assembleFaceWeighted μ r :=
  withDensity_absolutelyContinuous' (r.continuous.measurable.ennreal_ofReal.aemeasurable)
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hr x)).ne')

section Slab

variable {a b : ℝ}

private theorem comap_weighted (ξ : Measure (Carrier outer)) (r : C(Carrier outer, ℝ)) :
    (assembleFaceWeighted ξ r).comap (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer) =
      (ξ.comap Subtype.val).withDensity fun x ↦ ENNReal.ofReal (r x.val) := by
  have hemb := MeasurableEmbedding.subtypeVal (isClosed_vanishCloseGapSlab outer a b).measurableSet
  refine Measure.ext fun s hs ↦ ?_
  have hs' := hemb.measurableSet_image.mpr hs
  rw [hemb.comap_apply, assembleFaceWeighted, withDensity_apply _ hs', withDensity_apply _ hs]
  have h : (ξ.comap Subtype.val).restrict s = (ξ.restrict (Subtype.val '' s)).comap
      (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer) := by
    rw [hemb.comap_restrict, preimage_image_eq _ hemb.injective]
  have hr : range (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer) =
      vanishCloseGapSlab outer a b := Subtype.range_val
  rw [h, ← hemb.lintegral_map (fun x ↦ ENNReal.ofReal (r x)), hemb.map_comap, Measure.restrict_restrict,
    inter_eq_right.mpr (image_subset_range _ _)]
  rw [hr]
  exact (isClosed_vanishCloseGapSlab outer a b).measurableSet

private theorem integral_weighted (ξ : Measure (Carrier outer)) (r : C(Carrier outer, ℝ))
    (hr : ∀ x, 0 < r x) (f : vanishCloseGapSlab outer a b → ℝ) :
    ∫ x, f x ∂(assembleFaceWeighted ξ r).comap Subtype.val = ∫ x, f x * r x.val ∂ξ.comap Subtype.val := by
  have hm : Measurable fun x : vanishCloseGapSlab outer a b ↦ ENNReal.ofReal (r x.val) :=
    (r.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal
  rw [comap_weighted, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (ENNReal.ofReal (r x.val)).toReal • f x = f x * r x.val
  rw [ENNReal.toReal_ofReal (hr _).le, smul_eq_mul, mul_comm]

end Slab

private theorem moment_position (r : ℝ) (j : Fin 4) :
    assembleFaceMoment (Matrix.diagonal ![(1 : ℂ), 0]) r j = ![r ^ 2, 0, 0, 0] j := by
  have h : vanishCloseGapRoot r * Matrix.diagonal ![(1 : ℂ), 0] * vanishCloseGapRoot r =
      (r ^ 2) • Matrix.diagonal ![(1 : ℂ), 0] := by
    have hd : (Matrix.diagonal ![(1 : ℂ), 0] : CMat) = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot, Matrix.mul_apply, Fin.sum_univ_two,
      pow_two]
  rw [assembleFaceMoment, h, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, pairingCurrent_trace_diag]
  fin_cases j <;> simp

private theorem moment_velocity (r : ℝ) (j : Fin 4) :
    assembleFaceMoment !![0, 0; 0, 1] r j = ![0, 1, 0, 0] j := by
  have h : vanishCloseGapRoot r * (!![0, 0; 0, 1] : CMat) * vanishCloseGapRoot r = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot, Matrix.mul_apply, Fin.sum_univ_two]
  rw [assembleFaceMoment, h, pairingCurrent_trace_velocity]

private theorem moment_current (r : ℝ) (j : Fin 4) :
    assembleFaceMoment hillCurrentMatrix r j = ![-(r / 2), -(r / 2), 0, r / 2] j := by
  have h : vanishCloseGapRoot r * hillCurrentMatrix * vanishCloseGapRoot r = r • hillCurrentMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot, Matrix.mul_apply, Fin.sum_univ_two,
      hillCurrentMatrix, mul_comm]
  rw [assembleFaceMoment, h, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, pairingCurrent_trace_current]
  fin_cases j <;> simp <;> ring

/-- The bound of Lemma 8.10 with a weight `r` on the first field: there is a numerical constant
`C₀`, chosen before the exponent, such that the current `r (p - m)` is dominated by `C₀ r² μ₀` on
the finite face at all magnitudes `k ≥ k_- = 1/8`. The analytic input is (8.24) with the weight `r`.
-/
theorem exists_assembleFace_current_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} {P v : ℝ → ℝ} (_ : ∀ t, HasDerivAt P (v t) t),
      Odd q → 3 ≤ q → (∀ t, HasDerivAt v (-(P t ^ q)) t) → 0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
      ∀ (hVc : Continuous fun t ↦ (q : ℝ) * P t ^ (q - 1)) {outer : ℝ}
        {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
        {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
        (r : C(Carrier outer, ℝ)), (∀ x, 0 < r x) →
        (∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) →
        VanishCloseGapWeakCovariance ⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩ r ν →
        p + (1 / 2 : ℝ≥0) • ((ν 0).map Prod.snd + (ν 1).map Prod.snd) =
          m + (1 / 2 : ℝ≥0) • (ν 3).map Prod.snd →
        ∀ A, MeasurableSet A → A ⊆ vanishClosePairingUpper outer (1 / 8) →
          |(assembleFaceWeighted p r).real A - (assembleFaceWeighted m r).real A| ≤
            C * (assembleFaceWeighted ((ν 0).map Prod.snd) fun x ↦ r x ^ 2).real A := by
  obtain ⟨C, hC, hbound⟩ := exists_frozen_current_bound
  refine ⟨C, hC, ?_⟩
  intro q P v hP hq hq₃ hv hP₀ hv₀ hleast hVc outer ν _ p m _ _ r hr hpsd hweak hrel A hA hAs
  have hνf (j : Fin 4) : IsFiniteMeasure ((ν j).map (Prod.snd : Circle × (Carrier outer) → _)) :=
    Measure.isFiniteMeasure_map _ _
  have := isFiniteMeasure_assembleFaceWeighted p r
  have := isFiniteMeasure_assembleFaceWeighted m r
  let r₂ : C(Carrier outer, ℝ) := ⟨fun x ↦ r x ^ 2, r.continuous.pow 2⟩
  have hr₂ (x : Carrier outer) : 0 < r₂ x := pow_pos (hr x) 2
  have hf₂ : IsFiniteMeasure (assembleFaceWeighted ((ν 0).map Prod.snd) fun x ↦ r x ^ 2) :=
    isFiniteMeasure_assembleFaceWeighted ((ν 0).map Prod.snd) r₂
  refine pairingCurrent_exhaust (fun b hab B hB hBs hBb ↦ ?_) hA hAs
  have hb : (0 : ℝ) ≤ b := (by norm_num : (0 : ℝ) ≤ 1 / 8).trans hab
  have ha : (0 : ℝ) < 1 / 8 := by norm_num
  have hV : Periodic (⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩ : C(ℝ, ℝ)) (2 * Real.pi) :=
    hleast.1.2.comp fun r : ℝ ↦ (q : ℝ) * r ^ (q - 1)
  obtain ⟨Λ, hstar, hpos, hcirc, hmom⟩ := exists_assembleFace_functional hV ha hab hb hpsd r hweak
  obtain ⟨G, hG, hGstar, hGpos, hGweak⟩ := hcirc.exists_intervalLift hstar hpos
  let S := vanishCloseGapSlab outer (1 / 8) b
  have hemb : MeasurableEmbedding (Subtype.val : S → Carrier outer) :=
    MeasurableEmbedding.subtypeVal (isClosed_vanishCloseGapSlab outer _ b).measurableSet
  have hBS : B ⊆ S := fun x hx ↦ mem_vanishCloseGapSlab ha.le hb (hBs hx).1 ⟨(hBs hx).2, hBb x hx⟩
  let σ (j : Fin 4) : Measure S := ((ν j).map Prod.snd).comap Subtype.val
  have hσ (j : Fin 4) : IsFiniteMeasure (σ j) := pairingCurrent_comap_finite _
  have hp' : IsFiniteMeasure (p.comap (Subtype.val : S → Carrier outer)) := pairingCurrent_comap_finite _
  have hm' : IsFiniteMeasure (m.comap (Subtype.val : S → Carrier outer)) := pairingCurrent_comap_finite _
  have h₁ : IsFiniteMeasure ((assembleFaceWeighted p r).comap (Subtype.val : S → Carrier outer)) :=
    pairingCurrent_comap_finite _
  have h₂ : IsFiniteMeasure ((assembleFaceWeighted m r).comap (Subtype.val : S → Carrier outer)) :=
    pairingCurrent_comap_finite _
  have h₃ : IsFiniteMeasure ((assembleFaceWeighted ((ν 0).map Prod.snd) r₂).comap
    (Subtype.val : S → Carrier outer)) := pairingCurrent_comap_finite _
  have hrel' : p.comap (Subtype.val : S → Carrier outer) + (1 / 2 : ℝ≥0) • (σ 0 + σ 1) =
      m.comap Subtype.val + (1 / 2 : ℝ≥0) • σ 3 := by
    refine Measure.ext fun s _ ↦ ?_
    have h := congrArg (fun ξ : Measure (Carrier outer) ↦ ξ (Subtype.val '' s)) hrel
    simp only [add_apply, smul_apply] at h ⊢
    simpa only [σ, hemb.comap_apply] using h
  have hint {f : S → ℝ} (hf : Continuous f) (ξ : Measure S) [IsFiniteMeasure ξ] : Integrable f ξ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hrc : Continuous fun x : S ↦ r x.val := r.continuous.comp continuous_subtypeVal
  have hcur (f : C(S, ℝ)) : (∫ x, f x ∂(assembleFaceWeighted p r).comap Subtype.val) -
      ∫ x, f x ∂(assembleFaceWeighted m r).comap Subtype.val =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ hillCurrentMatrix f) := by
    have hf : Continuous fun x : S ↦ f x * r x.val := f.continuous.mul hrc
    have h := congrArg (fun ξ : Measure S ↦ ∫ x, f x * r x.val ∂ξ) hrel'
    rw [integral_add_measure (hint hf _) (hint hf _), integral_add_measure (hint hf _) (hint hf _),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_add_measure (hint hf _) (hint hf _)] at h
    simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      smul_eq_mul] at h
    rw [hmom, integral_weighted p r hr, integral_weighted m r hr]
    simp only [moment_current, Fin.sum_univ_four]
    have h0 (j : Fin 4) (c : ℝ) : ∫ x, f x * (c * r x.val) ∂σ j = c * ∫ x, f x * r x.val ∂σ j := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    change _ = (∫ x, f x * -(r x.val / 2) ∂σ 0) + (∫ x, f x * -(r x.val / 2) ∂σ 1) +
      (∫ x, f x * 0 ∂σ 2) + ∫ x, f x * (r x.val / 2) ∂σ 3
    have e₁ (j : Fin 4) : ∫ x, f x * -(r x.val / 2) ∂σ j = -(1 / 2) * ∫ x, f x * r x.val ∂σ j := by
      rw [← h0]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have e₂ : ∫ x, f x * (r x.val / 2) ∂σ 3 = 1 / 2 * ∫ x, f x * r x.val ∂σ 3 := by
      rw [← h0]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [e₁, e₁, e₂]
    simp only [mul_zero, integral_zero]
    linarith only [h]
  have hposn (f : C(S, ℝ)) : (∫ x, f x ∂(assembleFaceWeighted ((ν 0).map Prod.snd) r₂).comap
      Subtype.val) =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ (Matrix.diagonal ![(1 : ℂ), 0]) f) := by
    rw [hmom, integral_weighted _ r₂ hr₂]
    simp only [moment_position, Fin.sum_univ_four]
    change _ = (∫ x, f x * r x.val ^ 2 ∂σ 0) + (∫ x, f x * 0 ∂σ 1) + (∫ x, f x * 0 ∂σ 2) +
      ∫ x, f x * 0 ∂σ 3
    simp only [mul_zero, integral_zero, add_zero]
    rfl
  have h := abs_measureReal_sub_le_of_continuous_tests
    ((assembleFaceWeighted ((ν 0).map Prod.snd) r₂).comap (Subtype.val : S → Carrier outer))
    ((assembleFaceWeighted p r).comap Subtype.val) ((assembleFaceWeighted m r).comap Subtype.val)
    isOpen_univ (C := C) (fun f hf _ ↦ by
      rw [hcur, hposn, ← hG, ← hG]
      exact hbound G _ _ _ (vanishCloseGapMagnitude_pos ha hb) hP hq hq₃ hv hP₀ hv₀ hleast
        hGstar hGpos hGweak f hf fun x _ ↦
          (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8).trans (pairingCurrent_slab_magnitude ha hb _))
    (Subtype.val ⁻¹' B) (hB.preimage measurable_subtypeVal) (subset_univ _)
  rwa [pairingCurrent_comap_real _ hBS, pairingCurrent_comap_real _ hBS,
    pairingCurrent_comap_real _ hBS] at h

/-- The second identity of (8.23), with a weight on the first field: at magnitudes at least `a > 0`
a set of zero position measure has zero velocity measure. -/
theorem assembleFace_velocity_null {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    (r : C(Carrier outer, ℝ)) (hr : ∀ x, 0 < r x)
    (hpsd : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef)
    (hweak : VanishCloseGapWeakCovariance V r ν) {a : ℝ} (ha : 0 < a)
    {A : Set (Carrier outer)} (hA : MeasurableSet A) (hAs : A ⊆ vanishClosePairingUpper outer a)
    (hA₀ : (ν 0).map Prod.snd A = 0) : (ν 1).map Prod.snd A = 0 := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) V.continuous.continuousOn
  let K := 1 + D / a ^ 2
  have hfin (j : Fin 4) : IsFiniteMeasure ((ν j).map (Prod.snd : Circle × (Carrier outer) → _)) :=
    Measure.isFiniteMeasure_map _ _
  let r₂ : C(Carrier outer, ℝ) := ⟨fun x ↦ r x ^ 2, r.continuous.pow 2⟩
  have hr₂ (x : Carrier outer) : 0 < r₂ x := pow_pos (hr x) 2
  have hf₂ : IsFiniteMeasure (assembleFaceWeighted ((ν 0).map Prod.snd) fun x ↦ r x ^ 2) :=
    isFiniteMeasure_assembleFaceWeighted ((ν 0).map Prod.snd) r₂
  have hreal : |((ν 1).map Prod.snd).real A - (0 : Measure (Carrier outer)).real A| ≤
      K * (assembleFaceWeighted ((ν 0).map Prod.snd) fun x ↦ r x ^ 2).real A := by
    refine pairingCurrent_exhaust (fun b hab B hB hBs hBb ↦ ?_) hA hAs
    have hb : 0 ≤ b := ha.le.trans hab
    obtain ⟨Λ, hstar, hpos, hcirc, hmom⟩ := exists_assembleFace_functional hV ha hab hb hpsd r hweak
    obtain ⟨G, hG, hGstar, hGpos, hGweak⟩ := hcirc.exists_intervalLift hstar hpos
    let S := vanishCloseGapSlab outer a b
    have hBS : B ⊆ S :=
      fun x hx ↦ mem_vanishCloseGapSlab ha.le hb (hBs hx).1 ⟨(hBs hx).2, hBb x hx⟩
    let σ (j : Fin 4) : Measure S := ((ν j).map Prod.snd).comap Subtype.val
    let σ₀ : Measure S := (assembleFaceWeighted ((ν 0).map Prod.snd) r₂).comap Subtype.val
    have hσ (j : Fin 4) : IsFiniteMeasure (σ j) := pairingCurrent_comap_finite _
    have hσ₀ : IsFiniteMeasure σ₀ := pairingCurrent_comap_finite _
    have hposn (f : C(S, ℝ)) : (∫ x, f x ∂σ₀) =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ (Matrix.diagonal ![(1 : ℂ), 0]) f) := by
      rw [hmom, integral_weighted _ r₂ hr₂]
      simp only [moment_position, Fin.sum_univ_four]
      change _ = (∫ x, f x * r x.val ^ 2 ∂σ 0) + (∫ x, f x * 0 ∂σ 1) + (∫ x, f x * 0 ∂σ 2) +
        ∫ x, f x * 0 ∂σ 3
      simp only [mul_zero, integral_zero, add_zero]
      rfl
    have hvel (f : C(S, ℝ)) : (∫ x, f x ∂σ 1) =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ !![0, 0; 0, 1] f) := by
      rw [hmom]
      simp only [moment_velocity, Fin.sum_univ_four]
      change _ = (∫ x, f x * 0 ∂σ 0) + (∫ x, f x * 1 ∂σ 1) + (∫ x, f x * 0 ∂σ 2) +
        ∫ x, f x * 0 ∂σ 3
      simp only [mul_zero, integral_zero, add_zero, zero_add, mul_one]
    have htest (f : C(S, ℝ)) (hf : ∀ x, 0 ≤ f x) :
        |(∫ x, f x ∂σ 1) - ∫ x, f x ∂(0 : Measure S)| ≤ K * ∫ x, f x ∂σ₀ := by
      have h₀ : 0 ≤ ∫ x, f x ∂σ 1 := integral_nonneg hf
      rw [integral_zero_measure, sub_zero, abs_of_nonneg h₀, hvel, hposn, ← hG, ← hG]
      let angle : C(AddCircle (2 * Real.pi) × S, AddCircle (2 * Real.pi)) :=
        ⟨Prod.fst, continuous_fst⟩
      let slow : C(AddCircle (2 * Real.pi) × S, S) := ⟨Prod.snd, continuous_snd⟩
      let X₀ : C(CircleIntervalLift angle, CMat) :=
        (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f).comp
          (CircleIntervalLift.proj angle)
      let X₁ : C(CircleIntervalLift angle, CMat) :=
        (slowCovarianceTest slow !![0, 0; 0, 1] f).comp (CircleIntervalLift.proj angle)
      change G X₁ ≤ K * G X₀
      have hsm : K * G X₀ = G (K • X₀) := (map_smul G K X₀).symm
      have hvir := hGweak.velocity_virial f
      change G X₁ = G _ at hvir
      rw [hsm, ← sub_nonneg, hvir, ← map_sub]
      refine nonneg_apply_of_nonneg_weighted_outer_products G hGpos _ fun z ↦ ?_
      let s : S := (CircleIntervalLift.proj
        (⟨Prod.fst, continuous_fst⟩ : C(AddCircle (2 * Real.pi) × S, AddCircle (2 * Real.pi))) z).2
      let t : ℝ := CircleIntervalLift.repr
        (⟨Prod.fst, continuous_fst⟩ : C(AddCircle (2 * Real.pi) × S, AddCircle (2 * Real.pi))) z
      have hk : a ≤ vanishCloseGapMagnitude outer a b hb s := pairingCurrent_slab_magnitude ha hb s
      have hVt : V t ≤ D := (le_abs_self _).trans (hD t (CircleIntervalLift.repr_mem _ z))
      have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD t (CircleIntervalLift.repr_mem _ z))
      have hq : 1 + V t / vanishCloseGapMagnitude outer a b hb s ^ 2 ≤ K := by
        have h₁ : V t / vanishCloseGapMagnitude outer a b hb s ^ 2 ≤
            D / vanishCloseGapMagnitude outer a b hb s ^ 2 :=
          div_le_div_of_nonneg_right hVt (sq_nonneg _)
        have h₂ : D / vanishCloseGapMagnitude outer a b hb s ^ 2 ≤ D / a ^ 2 :=
          div_le_div_of_nonneg_left hD₀ (pow_pos ha 2) (pow_le_pow_left₀ ha.le hk 2)
        change _ ≤ 1 + D / a ^ 2
        linarith only [h₁, h₂]
      have hval : (Matrix.diagonal ![((f s * (K -
          (1 + V t / vanishCloseGapMagnitude outer a b hb s ^ 2)) : ℝ) : ℂ), 0] : CMat).PosSemidef := by
        refine Matrix.PosSemidef.diagonal fun i ↦ ?_
        fin_cases i
        · exact Complex.zero_le_real.mpr (mul_nonneg (hf s) (sub_nonneg.mpr hq))
        · exact le_rfl
      convert hval using 1
      change K • (f s • (Matrix.diagonal ![(1 : ℂ), 0] : CMat)) -
        f s • ((1 + V (covarianceAngle (CircleIntervalLift.intervalAngle _) z) /
          vanishCloseGapMagnitude outer a b hb s ^ 2) • (!![1, 0; 0, 0] : CMat)) = _
      rw [CircleIntervalLift.covarianceAngle_intervalAngle]
      change K • (f s • (Matrix.diagonal ![(1 : ℂ), 0] : CMat)) -
        f s • ((1 + V t / vanishCloseGapMagnitude outer a b hb s ^ 2) •
          (!![1, 0; 0, 0] : CMat)) = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      ring
    have h := abs_measureReal_sub_le_of_continuous_tests σ₀ (σ 1) 0 isOpen_univ
      (fun f hf _ ↦ htest f hf) (Subtype.val ⁻¹' B) (hB.preimage measurable_subtypeVal)
        (subset_univ _)
    rw [pairingCurrent_comap_real _ hBS, pairingCurrent_comap_real _ hBS] at h
    rw [measureReal_zero_apply] at h ⊢
    exact h
  have hz := assembleFaceWeighted_ac ((ν 0).map Prod.snd) (fun x ↦ r x ^ 2) hA₀
  rw [measureReal_zero_apply, sub_zero, abs_of_nonneg measureReal_nonneg,
    measureReal_def (assembleFaceWeighted _ _), hz, ENNReal.toReal_zero, mul_zero] at hreal
  exact (measureReal_eq_zero_iff (measure_ne_top _ A)).mp (le_antisymm hreal measureReal_nonneg)

end NLW
