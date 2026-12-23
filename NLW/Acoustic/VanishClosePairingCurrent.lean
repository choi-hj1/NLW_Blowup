module

public import NLW.Acoustic.VanishClosePairingCovariance

import NLW.Acoustic.GraphJoinCurrentReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Current domination and velocity control from the frozen covariance

Lemma 8.10: the bound `|ν| ≤ C₀ μ` at all finite `k ≥ k_- = 1/8`, and (8.23).

The four measures `μ j` on the carrier are the slow marginals of a positive matrix measure on the
fast circle times the carrier which satisfies (8.24). The position measure is `μ 0` and the velocity
measure is `μ 1`. The two sign measures `p`, `m` enter only through the measure form of `p - m = -Im
W₀₁`.

* `exists_vanishClosePairing_current_bound`: `|p - m| ≤ C₀ μ 0` on the finite
  face at magnitudes at least `1/8`, with `C₀` chosen before the exponent.
* `vanishClosePairing_velocity_null`: on the finite face at magnitudes at least
  `a > 0` the velocity measure is absolutely continuous with respect to the
  position measure.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

local instance instVanishClosePairingCurrentFactTwoPi : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

variable {outer : ℝ}

/-- The set relation `p - m = -Im W₀₁` between the sign measures and the matrix
measure, written as an equality of positive measures. -/
theorem vanishClosePairing_sign_relation {X : Type*} [MeasurableSpace X] {μ : Fin 4 → Measure X}
    [∀ j, IsFiniteMeasure (μ j)] {p m : Measure X} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hd : ∀ A, p.real A - m.real A = -((weylMatrixMeasure μ A) 0 1).im) :
    p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3 := by
  refine Measure.ext fun A _ ↦ ?_
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ A) (measure_ne_top _ A)).mp ?_
  have h := hd A
  have hi : ((weylMatrixMeasure μ A) 0 1).im =
      ((μ 0).real A + (μ 1).real A - (μ 3).real A) / 2 := rfl
  rw [hi] at h
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, measureReal_add_apply]
  norm_num
  linarith only [h]

private theorem pairingCurrent_trace_diag (j : Fin 4) :
    (Matrix.trace (Matrix.diagonal ![(1 : ℂ), 0] * weylPolarizationMatrix (Pi.single j 1))).re =
      ![1, 0, 0, 0] j := by
  fin_cases j <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    weylPolarizationMatrix]

private theorem pairingCurrent_trace_velocity (j : Fin 4) :
    (Matrix.trace ((!![0, 0; 0, 1] : CMat) * weylPolarizationMatrix (Pi.single j 1))).re =
      ![0, 1, 0, 0] j := by
  fin_cases j <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    weylPolarizationMatrix]

private theorem pairingCurrent_trace_current (j : Fin 4) :
    (Matrix.trace (hillCurrentMatrix * weylPolarizationMatrix (Pi.single j 1))).re =
      ![-(1 / 2), -(1 / 2), 0, 1 / 2] j := by
  have hI : (1 : ℂ) / (2 * Complex.I) = -(1 / 2) * Complex.I := by
    rw [div_mul_eq_div_div, Complex.div_I, neg_mul]
  fin_cases j <;>
    norm_num [hillCurrentMatrix, hI, weylPolarizationMatrix, Pi.single_apply, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]

/-- Finite-face points with magnitude at least `a`. -/
@[expose] def vanishClosePairingUpper (outer a : ℝ) : Set (Carrier outer) :=
  {x | x ∈ graphJoinFiniteLogFace outer ∧ a ≤ graphJoinCompactMagnitude x.val}

private theorem pairingCurrent_slab_magnitude {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (x : vanishCloseGapSlab outer a b) : a ≤ vanishCloseGapMagnitude outer a b hb x := by
  have hu : x.val.val.2.2.2.1 < 1 :=
    x.property.2.2.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  change a ≤ x.val.val.2.2.2.1 / (1 - x.val.val.2.2.2.1)
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  have h := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + a)).mp x.property.2.1
  linarith

/-- A bound on all compact slabs above `a` gives the bound above `a`. -/
private theorem pairingCurrent_exhaust {a C : ℝ} {μ₀ p m : Measure (Carrier outer)}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure p] [IsFiniteMeasure m]
    (h : ∀ b, a ≤ b → ∀ A, MeasurableSet A → A ⊆ vanishClosePairingUpper outer a →
      (∀ x ∈ A, graphJoinCompactMagnitude x.val ≤ b) → |p.real A - m.real A| ≤ C * μ₀.real A)
    {A : Set (Carrier outer)} (hA : MeasurableSet A) (hAs : A ⊆ vanishClosePairingUpper outer a) :
    |p.real A - m.real A| ≤ C * μ₀.real A := by
  have hκ : Measurable fun x : Carrier outer ↦ graphJoinCompactMagnitude x.val :=
    measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal
  let B (n : ℕ) : Set (Carrier outer) := A ∩ {x | graphJoinCompactMagnitude x.val ≤ a + n}
  have hB (n : ℕ) : MeasurableSet (B n) := hA.inter (measurableSet_le hκ measurable_const)
  have hmono : Monotone B := fun i j hij x hx ↦ ⟨hx.1, (show _ ≤ a + (i : ℝ) from hx.2).trans
    (add_le_add_right (Nat.cast_le.mpr hij) a)⟩
  have hU : ⋃ n, B n = A := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (graphJoinCompactMagnitude x.val - a)
    exact mem_iUnion.mpr ⟨n, hx, show _ ≤ a + (n : ℝ) by linarith⟩
  have ht (ξ : Measure (Carrier outer)) [IsFiniteMeasure ξ] :
      Tendsto (fun n ↦ ξ.real (B n)) atTop (𝓝 (ξ.real A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top ξ A)).comp h
  exact le_of_tendsto_of_tendsto' ((ht p).sub (ht m)).abs ((ht μ₀).const_mul C) fun n ↦
    h (a + n) (le_add_of_nonneg_right n.cast_nonneg) (B n) (hB n) (inter_subset_left.trans hAs)
      fun x hx ↦ hx.2

section Slab

variable {V : C(ℝ, ℝ)} {ν : Fin 4 → Measure (Circle × Carrier outer)}

private theorem pairingCurrent_comap_finite {a b : ℝ} (ξ : Measure (Carrier outer))
    [IsFiniteMeasure ξ] :
    IsFiniteMeasure (ξ.comap (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer)) := by
  have hemb := MeasurableEmbedding.subtypeVal (isClosed_vanishCloseGapSlab outer a b).measurableSet
  refine ⟨?_⟩
  rw [hemb.comap_apply]
  exact measure_lt_top _ _

private theorem pairingCurrent_comap_real {a b : ℝ} (ξ : Measure (Carrier outer))
    {A : Set (Carrier outer)} (hA : A ⊆ vanishCloseGapSlab outer a b) :
    (ξ.comap (Subtype.val : vanishCloseGapSlab outer a b → Carrier outer)).real
      (Subtype.val ⁻¹' A) = ξ.real A := by
  have hemb := MeasurableEmbedding.subtypeVal (isClosed_vanishCloseGapSlab outer a b).measurableSet
  rw [measureReal_def, hemb.comap_apply, Subtype.image_preimage_coe,
    inter_eq_right.mpr hA, measureReal_def]

end Slab

/-- The bound of Lemma 8.10: there is a numerical constant `C₀`, chosen before the exponent, such
that for every normalized odd oscillator the current is dominated by `C₀` times the position measure
on the finite face at all magnitudes `k ≥ k_- = 1/8`. The only analytic input is (8.24). -/
theorem exists_vanishClosePairing_current_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} {P v : ℝ → ℝ} (_ : ∀ t, HasDerivAt P (v t) t),
      Odd q → 3 ≤ q → (∀ t, HasDerivAt v (-(P t ^ q)) t) → 0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
      ∀ (hVc : Continuous fun t ↦ (q : ℝ) * P t ^ (q - 1)) {outer : ℝ}
        {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
        {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m],
        (∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) →
        VanishCloseGapWeakCovariance ⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩ (fun _ ↦ 1) ν →
        p + (1 / 2 : ℝ≥0) • ((ν 0).map Prod.snd + (ν 1).map Prod.snd) =
          m + (1 / 2 : ℝ≥0) • (ν 3).map Prod.snd →
        ∀ A, MeasurableSet A → A ⊆ vanishClosePairingUpper outer (1 / 8) →
          |p.real A - m.real A| ≤ C * ((ν 0).map Prod.snd).real A := by
  obtain ⟨C, hC, hbound⟩ := exists_frozen_current_bound
  refine ⟨C, hC, ?_⟩
  intro q P v hP hq hq₃ hv hP₀ hv₀ hleast hVc outer ν _ p m _ _ hpsd hweak hrel A hA hAs
  refine pairingCurrent_exhaust (fun b hab B hB hBs hBb ↦ ?_) hA hAs
  have hb : (0 : ℝ) ≤ b := (by norm_num : (0 : ℝ) ≤ 1 / 8).trans hab
  have ha : (0 : ℝ) < 1 / 8 := by norm_num
  have hV : Periodic (⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩ : C(ℝ, ℝ)) (2 * Real.pi) :=
    hleast.1.2.comp fun r : ℝ ↦ (q : ℝ) * r ^ (q - 1)
  obtain ⟨Λ, hstar, hpos, hcirc, hmom⟩ :=
    exists_vanishClosePairing_slab_functional hV ha hab hb hpsd hweak
  obtain ⟨G, hG, hGstar, hGpos, hGweak⟩ := hcirc.exists_intervalLift hstar hpos
  let S := vanishCloseGapSlab outer (1 / 8) b
  have hSm : MeasurableSet S := (isClosed_vanishCloseGapSlab outer _ b).measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : S → Carrier outer) :=
    MeasurableEmbedding.subtypeVal hSm
  have hBS : B ⊆ S := fun x hx ↦ mem_vanishCloseGapSlab ha.le hb (hBs hx).1 ⟨(hBs hx).2, hBb x hx⟩
  let σ (j : Fin 4) : Measure S := ((ν j).map Prod.snd).comap Subtype.val
  let p' : Measure S := p.comap Subtype.val
  let m' : Measure S := m.comap Subtype.val
  have hσ (j : Fin 4) : IsFiniteMeasure (σ j) := pairingCurrent_comap_finite _
  have hp' : IsFiniteMeasure p' := pairingCurrent_comap_finite _
  have hm' : IsFiniteMeasure m' := pairingCurrent_comap_finite _
  have hrel' : p' + (1 / 2 : ℝ≥0) • (σ 0 + σ 1) = m' + (1 / 2 : ℝ≥0) • σ 3 := by
    refine Measure.ext fun s _ ↦ ?_
    have h := congrArg (fun ξ : Measure (Carrier outer) ↦ ξ (Subtype.val '' s)) hrel
    simp only [add_apply, smul_apply] at h ⊢
    simpa only [σ, p', m', hemb.comap_apply] using h
  have hint (f : C(S, ℝ)) (ξ : Measure S) [IsFiniteMeasure ξ] : Integrable f ξ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hcur (f : C(S, ℝ)) : (∫ x, f x ∂p') - ∫ x, f x ∂m' =
      Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ hillCurrentMatrix f) := by
    have h := congrArg (fun ξ : Measure S ↦ ∫ x, f x ∂ξ) hrel'
    rw [integral_add_measure (hint f _) (hint f _), integral_add_measure (hint f _) (hint f _),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_add_measure (hint f _) (hint f _)] at h
    simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      smul_eq_mul] at h
    rw [hmom]
    simp only [pairingCurrent_trace_current, Fin.sum_univ_four]
    change _ = -(1 / 2) * (∫ x, f x ∂σ 0) + -(1 / 2) * (∫ x, f x ∂σ 1) +
      0 * (∫ x, f x ∂σ 2) + 1 / 2 * ∫ x, f x ∂σ 3
    linarith only [h]
  have hposn (f : C(S, ℝ)) : (∫ x, f x ∂σ 0) =
      Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ (Matrix.diagonal ![(1 : ℂ), 0]) f) := by
    rw [hmom]
    simp only [pairingCurrent_trace_diag, Fin.sum_univ_four]
    change _ = 1 * (∫ x, f x ∂σ 0) + 0 * (∫ x, f x ∂σ 1) + 0 * (∫ x, f x ∂σ 2) +
      0 * ∫ x, f x ∂σ 3
    ring
  have htest (f : C(S, ℝ)) (hf : ∀ x, 0 ≤ f x) :
      |(∫ x, f x ∂p') - ∫ x, f x ∂m'| ≤ C * ∫ x, f x ∂σ 0 := by
    rw [hcur, hposn, ← hG, ← hG]
    exact hbound G _ _ _ (vanishCloseGapMagnitude_pos ha hb) hP hq hq₃ hv hP₀ hv₀ hleast
      hGstar hGpos hGweak f hf fun x _ ↦
        (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8).trans (pairingCurrent_slab_magnitude ha hb _)
  have h := abs_measureReal_sub_le_of_continuous_tests (σ 0) p' m' isOpen_univ
    (fun f hf _ ↦ htest f hf) (Subtype.val ⁻¹' B) (hB.preimage measurable_subtypeVal)
      (subset_univ _)
  rwa [pairingCurrent_comap_real p hBS, pairingCurrent_comap_real m hBS,
    pairingCurrent_comap_real _ hBS] at h

/-- The second identity of (8.23), `∫ φ dΣ₂₂ = ∫ φ (1 + 𝒱 / k²) dΣ₁₁`: at magnitudes at least `a >
0` a set of zero position measure has zero velocity measure. -/
theorem vanishClosePairing_velocity_null {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    (hpsd : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef)
    (hweak : VanishCloseGapWeakCovariance V (fun _ ↦ 1) ν) {a : ℝ} (ha : 0 < a)
    {A : Set (Carrier outer)} (hA : MeasurableSet A) (hAs : A ⊆ vanishClosePairingUpper outer a)
    (hA₀ : (ν 0).map Prod.snd A = 0) : (ν 1).map Prod.snd A = 0 := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) V.continuous.continuousOn
  let K := 1 + D / a ^ 2
  have hfin (j : Fin 4) : IsFiniteMeasure ((ν j).map (Prod.snd : Circle × (Carrier outer) → _)) :=
    Measure.isFiniteMeasure_map _ _
  have hreal : |((ν 1).map Prod.snd).real A - (0 : Measure (Carrier outer)).real A| ≤
      K * ((ν 0).map Prod.snd).real A := by
    refine pairingCurrent_exhaust (fun b hab B hB hBs hBb ↦ ?_) hA hAs
    have hb : 0 ≤ b := ha.le.trans hab
    obtain ⟨Λ, hstar, hpos, hcirc, hmom⟩ :=
      exists_vanishClosePairing_slab_functional hV ha hab hb hpsd hweak
    obtain ⟨G, hG, hGstar, hGpos, hGweak⟩ := hcirc.exists_intervalLift hstar hpos
    let S := vanishCloseGapSlab outer a b
    have hBS : B ⊆ S :=
      fun x hx ↦ mem_vanishCloseGapSlab ha.le hb (hBs hx).1 ⟨(hBs hx).2, hBb x hx⟩
    let σ (j : Fin 4) : Measure S := ((ν j).map Prod.snd).comap Subtype.val
    have hσ (j : Fin 4) : IsFiniteMeasure (σ j) := pairingCurrent_comap_finite _
    have hposn (f : C(S, ℝ)) : (∫ x, f x ∂σ 0) =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ (Matrix.diagonal ![(1 : ℂ), 0]) f) := by
      rw [hmom]
      simp only [pairingCurrent_trace_diag, Fin.sum_univ_four]
      change _ = 1 * (∫ x, f x ∂σ 0) + 0 * (∫ x, f x ∂σ 1) + 0 * (∫ x, f x ∂σ 2) +
        0 * ∫ x, f x ∂σ 3
      ring
    have hvel (f : C(S, ℝ)) : (∫ x, f x ∂σ 1) =
        Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ !![0, 0; 0, 1] f) := by
      rw [hmom]
      simp only [pairingCurrent_trace_velocity, Fin.sum_univ_four]
      change _ = 0 * (∫ x, f x ∂σ 0) + 1 * (∫ x, f x ∂σ 1) + 0 * (∫ x, f x ∂σ 2) +
        0 * ∫ x, f x ∂σ 3
      ring
    have htest (f : C(S, ℝ)) (hf : ∀ x, 0 ≤ f x) :
        |(∫ x, f x ∂σ 1) - ∫ x, f x ∂(0 : Measure S)| ≤ K * ∫ x, f x ∂σ 0 := by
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
    have h := abs_measureReal_sub_le_of_continuous_tests (σ 0) (σ 1) 0 isOpen_univ
      (fun f hf _ ↦ htest f hf) (Subtype.val ⁻¹' B) (hB.preimage measurable_subtypeVal)
        (subset_univ _)
    rw [pairingCurrent_comap_real _ hBS, pairingCurrent_comap_real _ hBS] at h
    simpa only [measureReal_zero_apply] using h
  rw [measureReal_zero_apply, sub_zero, abs_of_nonneg measureReal_nonneg,
    measureReal_def ((ν 0).map Prod.snd), hA₀, ENNReal.toReal_zero, mul_zero] at hreal
  exact (measureReal_eq_zero_iff (measure_ne_top _ A)).mp (le_antisymm hreal measureReal_nonneg)

end NLW
