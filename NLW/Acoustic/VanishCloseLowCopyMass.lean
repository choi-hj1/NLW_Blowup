module

public import NLW.Acoustic.VanishCloseLowCopyModes
public import NLW.Scalar.ClassTwoExclusion
public import NLW.Scalar.LowScalarDisplacement
public import NLW.Scalar.LowSignJoin

import NLW.Scalar.CurrentDomination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The mass identity of the two low copies

Step 2 of the proof of Lemma 8.11. The two low fields `Y₊`, `Y₋` have four limiting measures on slow
states times the fast circle: the squares of `Y₊`, `Y₋`, `Y₊ + Y₋`, `Y₊ - i Y₋`. The first component
of the scalar pair is the row `(g, k ℓ) Ψ₀` applied to `(Y₊, Y₋)`, a statement which is regular down
to `k = 0`. Its Gram pairing and the orthogonality of the harmonics give `μ = β'(k) (μ^Y₊ + μ^Y₋)`
on `0 ≤ k < k_-`, with the zero slice included. Here `β` is the exponent `ν` of Lemma A.7.

* `vanishCloseLowCross`: the polarization weights of the cross pairing `Y₊ conj Y₋`.
* `VanishCloseLowOrthogonal`: vanishing of the diagonal nonzero harmonics and of all cross
  harmonics, for smooth slow tests supported below the threshold.
* `vanishCloseLowCopies`: the slow marginals of the two diagonal measures.
* `exists_vanishCloseLowCopies_mass`: the mass identity with the derivative of the actual phase.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)

/-- The cross entry `u conj v` in terms of the squares of `u`, `v`, `u + v`, `u - i v`. -/
@[expose] def vanishCloseLowCross : Fin 4 → ℂ :=
  ![(-1 + Complex.I) / 2, (-1 + Complex.I) / 2, 1 / 2, -Complex.I / 2]

theorem sum_vanishCloseLowCross_polarization (u v : ℂ) :
    ∑ j, vanishCloseLowCross j * (‖(![u, v, u + v, u + (-Complex.I) * v] : Fin 4 → ℂ) j‖ ^ 2 : ℝ) =
      u * conj v := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, vanishCloseLowCross, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;>
    simp [Complex.normSq_apply] <;> ring

/-- The representative in `[0, 2 π)` of a fast angle. -/
@[expose] def vanishCloseLowAngle (t : 𝕋) : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 t : ℝ)

theorem coe_vanishCloseLowAngle (t : 𝕋) : ((vanishCloseLowAngle t : ℝ) : 𝕋) = t :=
  AddCircle.coe_equivIco

/-- The diagonal slot of a sign: `Y₊` is the first and `Y₋` the second component. -/
@[expose] def vanishCloseLowSlot (s : Bool) : Fin 2 := if s then 0 else 1

/-- The polarization measure of the square of `Y₊` or `Y₋`. -/
@[expose] def vanishCloseLowSquare {X : Type*} [MeasurableSpace X] (ω' : Fin 4 → Measure X)
    (s : Bool) : Measure X := if s then ω' 0 else ω' 1

section Copies

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Step 1 of the proof of Lemma 8.11, by which the diagonal entries do not depend on the fast angle
and the others vanish: the limits of the time integrations against weighted harmonics. The slow
tests are supported below the threshold; the region includes `κ = 0`. -/
structure VanishCloseLowOrthogonal (κ : E → ℝ) (η : Fin 4 → Measure (E × 𝕋)) : Prop where
  diagonal : ∀ (s : Bool) (n : ℤ), n ≠ 0 → ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | κ x < classTwoThreshold} →
    ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂vanishCloseLowSquare η s = 0
  cross : ∀ (n : ℤ) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | κ x < classTwoThreshold} →
    ∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂η j = 0

/-- The squared measures `μ^Y₊`, `μ^Y₋` of the slow variables. -/
@[expose] def vanishCloseLowCopies (η : Fin 4 → Measure (E × 𝕋)) (s : Bool) : Measure E :=
  (vanishCloseLowSquare η s).map Prod.fst

theorem isFiniteMeasure_vanishCloseLowSquare {X : Type*} [MeasurableSpace X]
    {η : Fin 4 → Measure X} (hη : ∀ j, IsFiniteMeasure (η j)) (s : Bool) :
    IsFiniteMeasure (vanishCloseLowSquare η s) := by
  cases s
  · exact hη 1
  · exact hη 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isFiniteMeasure_vanishCloseLowCopies {η : Fin 4 → Measure (E × 𝕋)}
    (hη : ∀ j, IsFiniteMeasure (η j)) (s : Bool) : IsFiniteMeasure (vanishCloseLowCopies η s) :=
  have := isFiniteMeasure_vanishCloseLowSquare hη s
  Measure.isFiniteMeasure_map _ _

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Step 2 of the proof of Lemma 8.11: a position measure which is the Gram pairing of the
displacement row `(g, k ℓ) Ψ₀` with the two low fields is `β'(k) (μ^Y₊ + μ^Y₋)` below the threshold
(`β` is the exponent `ν` of Lemma A.7). The two squared measures stay separate, and the slice `k =
0` is included. -/
theorem exists_vanishCloseLowCopies_mass :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      let r := oscillatorLowDisplacementRow p hPc hgc
      ∀ {κ : E → ℝ}, Continuous κ → ∀ {η : Fin 4 → Measure (E × 𝕋)} {ν : Measure E},
        (∀ j, IsFiniteMeasure (η j)) → IsFiniteMeasure ν →
        (∀ j, ∀ᵐ x ∂η j, 0 ≤ κ x.1) → VanishCloseLowOrthogonal κ η →
        (∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | κ x < classTwoThreshold} →
          ((∫ x, f x ∂ν : ℝ) : ℂ) =
            (∫ x, (f x.1 : ℂ) * (‖r (vanishCloseLowAngle x.2, κ x.1) 0‖ ^ 2 : ℝ) ∂η 0) +
            (∫ x, (f x.1 : ℂ) * (‖r (vanishCloseLowAngle x.2, κ x.1) 1‖ ^ 2 : ℝ) ∂η 1) +
            (2 * (∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
              (r (vanishCloseLowAngle x.2, κ x.1) 0 * conj (r (vanishCloseLowAngle x.2, κ x.1) 1))
                ∂η j).re : ℝ)) →
        lowTransportMeasure (lowSheetDiagonal κ (vanishCloseLowCopies η) true) (deriv β ∘ κ) +
          lowTransportMeasure (lowSheetDiagonal κ (vanishCloseLowCopies η) false) (deriv β ∘ κ) =
            ν.restrict {x | κ x < classTwoThreshold} := by
  obtain ⟨n, hrow⟩ := exists_oscillator_low_displacement_circle
  obtain ⟨m, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n m, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc β r κ hκ η ν hη hν hη₀ horth hgram
  obtain ⟨_, _, _, _, ⟨a, u, ha, hu, hβs, _, hβb⟩, _⟩ :=
    hband ((le_max_right n m).trans hp) ho hP hg h₀.ne' heven hanti
  have h8 : classTwoThreshold = 1 / 8 := rfl
  have h01 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  let S : Set E := {x | κ x < classTwoThreshold}
  have hS : IsOpen S := isOpen_lt hκ continuous_const
  let k : C(E, Icc (0 : ℝ) (1 / 8)) :=
    ⟨fun x ↦ projIcc 0 (1 / 8) h01 (κ x), continuous_projIcc.comp hκ⟩
  have hk {x : E} (hx₀ : 0 ≤ κ x) (hx : κ x < classTwoThreshold) : ((k x : ℝ)) = κ x := by
    change ((projIcc 0 (1 / 8) h01 (κ x) : Icc (0 : ℝ) (1 / 8)) : ℝ) = κ x
    rw [projIcc_of_mem h01 ⟨hx₀, (h8 ▸ hx).le⟩]
  have hsub (q : Icc (0 : ℝ) (1 / 8)) : (q : ℝ) ∈ Ioo a u :=
    ⟨ha.trans_le q.2.1, q.2.2.trans_lt hu⟩
  have hβpos (q : Icc (0 : ℝ) (1 / 8)) : 0 < deriv β q :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans (hβb q (hsub q)).2.1.1
  have hβlt (q : Icc (0 : ℝ) (1 / 8)) : deriv β q ≤ 5 / 4 := (hβb q (hsub q)).2.1.2.le
  have hβc : Continuous fun q : Icc (0 : ℝ) (1 / 8) ↦ deriv β q :=
    (hβs.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).comp_continuous
      continuous_subtypeVal hsub
  obtain ⟨R, hR, hmean⟩ := hrow ((le_max_left n m).trans hp) ho hP hg h₀ heven hanti k
  -- the row on the support of a test
  have hRr {x : E × 𝕋} (hx₀ : 0 ≤ κ x.1) (hx : κ x.1 < classTwoThreshold) (i : Fin 2) :
      R i x = r (vanishCloseLowAngle x.2, κ x.1) i := by
    have h := hR i x.1 (vanishCloseLowAngle x.2)
    rw [coe_vanishCloseLowAngle, hk hx₀ hx] at h
    exact h
  have hsupp {f : E → ℝ} (hfS : tsupport f ⊆ S) {x : E} (hx : x ∉ S) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfS h)
  let d : C(E, ℂ) := ⟨fun x ↦ ((deriv β (k x : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (hβc.comp k.continuous)⟩
  -- one diagonal pairing sees only the mean of the squared row entry
  have hdiag (s : Bool) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfS : tsupport f ⊆ S) :
      ∫ x, (f x.1 : ℂ) *
          (‖r (vanishCloseLowAngle x.2, κ x.1) (vanishCloseLowSlot s)‖ ^ 2 : ℝ)
            ∂vanishCloseLowSquare η s =
        ((∫ x in S, deriv β (κ x) * f x ∂vanishCloseLowCopies η s : ℝ) : ℂ) := by
    have := isFiniteMeasure_vanishCloseLowSquare hη s
    have hae : ∀ᵐ x ∂vanishCloseLowSquare η s, 0 ≤ κ x.1 := by
      cases s
      · exact hη₀ 1
      · exact hη₀ 0
    let G : C(E × 𝕋, ℂ) := ⟨fun x ↦ ((‖R (vanishCloseLowSlot s) x‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩
    have h := integral_mul_eq_integral_circle_average_of_modes (vanishCloseLowSquare η s)
      (U := S) (fun n hn f hf hfc hfU ↦ horth.diagonal s n hn f hf hfc hfU) hf hfc hfS G d
      (fun x _ ↦ by
        change ∫ t, ((‖R (vanishCloseLowSlot s) (x, t)‖ ^ 2 : ℝ) : ℂ) ∂AddCircle.haarAddCircle =
          ((deriv β (k x : ℝ) : ℝ) : ℂ)
        rw [integral_complex_ofReal, AddCircle.integral_haarAddCircle,
          ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add, smul_eq_mul,
          ← div_eq_inv_mul]
        simp only [hR]
        rw [hmean x (vanishCloseLowSlot s)])
    have hleft : ∫ x, (f x.1 : ℂ) *
        (‖r (vanishCloseLowAngle x.2, κ x.1) (vanishCloseLowSlot s)‖ ^ 2 : ℝ)
          ∂vanishCloseLowSquare η s = ∫ x, (f x.1 : ℂ) * G x ∂vanishCloseLowSquare η s := by
      refine integral_congr_ae (hae.mono fun x hx₀ ↦ ?_)
      by_cases hx : x.1 ∈ S
      · change _ = (f x.1 : ℂ) * ((‖R (vanishCloseLowSlot s) x‖ ^ 2 : ℝ) : ℂ)
        rw [hRr hx₀ hx]
      · simp only [hsupp hfS hx, Complex.ofReal_zero, zero_mul]
    rw [hleft, h, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hsupp hfS hx, mul_zero], ← integral_complex_ofReal, vanishCloseLowCopies,
      integral_map measurable_fst.aemeasurable ?_]
    · refine integral_congr_ae (hae.mono fun x hx₀ ↦ ?_)
      by_cases hx : x.1 ∈ S
      · change (f x.1 : ℂ) * ((deriv β (k x.1 : ℝ) : ℝ) : ℂ) = _
        rw [hk hx₀ hx, mul_comm]
        push_cast
        rfl
      · simp only [hsupp hfS hx, Complex.ofReal_zero, zero_mul, mul_zero]
    · exact (Complex.measurable_ofReal.comp (((measurable_deriv β).comp hκ.measurable).mul
        hf.continuous.measurable)).aestronglyMeasurable
  have hcross {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfS : tsupport f ⊆ S) :
      ∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
        (r (vanishCloseLowAngle x.2, κ x.1) 0 *
          conj (r (vanishCloseLowAngle x.2, κ x.1) 1)) ∂η j = 0 := by
    let G : C(E × 𝕋, ℂ) := ⟨fun x ↦ R 0 x * conj (R 1 x), by fun_prop⟩
    have h := sum_integral_mul_eq_zero_of_modes vanishCloseLowCross η (U := S)
      (fun n f hf hfc hfU ↦ horth.cross n f hf hfc hfU) hf hfc hfS G
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (vanishCloseLowCross j * ·)
      (integral_congr_ae ((hη₀ j).mono fun x hx₀ ↦ ?_))
    by_cases hx : x.1 ∈ S
    · change _ = (f x.1 : ℂ) * (R 0 x * conj (R 1 x))
      rw [hRr hx₀ hx, hRr hx₀ hx]
    · simp only [hsupp hfS hx, Complex.ofReal_zero, zero_mul]
  -- comparison of the two finite measures by smooth tests below the threshold
  let Y (s : Bool) : Measure E :=
    lowTransportMeasure (lowSheetDiagonal κ (vanishCloseLowCopies η) s) (deriv β ∘ κ)
  have hcopy₀ (s : Bool) : ∀ᵐ x ∂vanishCloseLowCopies η s, 0 ≤ κ x := by
    refine (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_const hκ.measurable)).mpr ?_
    cases s
    · exact hη₀ 1
    · exact hη₀ 0
  have hsheet (s : Bool) : ∀ᵐ x ∂lowSheetDiagonal κ (vanishCloseLowCopies η) s,
      0 < (deriv β ∘ κ) x ∧ (deriv β ∘ κ) x ≤ 5 / 4 := by
    filter_upwards [ae_restrict_of_ae (hcopy₀ s), ae_restrict_mem hS.measurableSet] with x h₁ h₂
    simp only [comp_apply, ← hk h₁ h₂]
    exact ⟨hβpos _, hβlt _⟩
  have hYfin (s : Bool) : IsFiniteMeasure (Y s) := by
    have := isFiniteMeasure_vanishCloseLowCopies hη s
    have : IsFiniteMeasure (lowSheetDiagonal κ (vanishCloseLowCopies η) s) := by
      unfold lowSheetDiagonal
      infer_instance
    exact isFiniteMeasure_lowTransportMeasure ((hsheet s).mono fun _ hx ↦ hx.2)
  have hYint (s : Bool) (f : E → ℝ) :
      ∫ x, f x ∂Y s = ∫ x in S, deriv β (κ x) * f x ∂vanishCloseLowCopies η s := by
    change ∫ x, f x ∂(lowSheetDiagonal κ (vanishCloseLowCopies η) s).withDensity _ = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (((measurable_deriv β).comp hκ.measurable).ennreal_ofReal)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ((hsheet s).mono fun x hx ↦ ?_)
    change (ENNReal.ofReal ((deriv β ∘ κ) x)).toReal • f x = _
    rw [ENNReal.toReal_ofReal hx.1.le]
    rfl
  have htest {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfS : tsupport f ⊆ S) : ∫ x, f x ∂(Y true + Y false) = ∫ x, f x ∂ν := by
    have hi (s : Bool) : Integrable f (Y s) := hf.continuous.integrable_of_hasCompactSupport hfc
    rw [integral_add_measure (hi true) (hi false), hYint, hYint]
    have h := hgram f hf hfc hfS
    rw [hcross hf hfc hfS] at h
    have h₁ := hdiag true hf hfc hfS
    have h₂ := hdiag false hf hfc hfS
    change ∫ x, (f x.1 : ℂ) * (‖r (vanishCloseLowAngle x.2, κ x.1) 0‖ ^ 2 : ℝ) ∂η 0 = _ at h₁
    change ∫ x, (f x.1 : ℂ) * (‖r (vanishCloseLowAngle x.2, κ x.1) 1‖ ^ 2 : ℝ) ∂η 1 = _ at h₂
    rw [h₁, h₂, Complex.zero_re, mul_zero, Complex.ofReal_zero, add_zero, ← Complex.ofReal_add]
      at h
    exact (Complex.ofReal_injective h).symm
  have hoff (s : Bool) : Y s Sᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [lowSheetDiagonal, Measure.restrict_apply hS.measurableSet.compl]
    change vanishCloseLowCopies η s (Sᶜ ∩ S) = 0
    rw [compl_inter_self, measure_empty]
  refine Measure.ext fun A hA ↦ ?_
  have hreal : (Y true + Y false).real (A ∩ S) = ν.real (A ∩ S) := by
    have h := abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff (μ := ν)
      (ν₁ := Y true + Y false) (ν₂ := ν) hS le_rfl
      (fun f hf hfc hfS _ ↦ by rw [htest hf hfc hfS, sub_self, abs_zero, zero_mul])
      (hA.inter hS.measurableSet) inter_subset_right
    rw [zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  have hAS : (Y true + Y false) (A ∩ S) = ν (A ∩ S) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  rw [Measure.restrict_apply hA]
  refine Eq.trans ?_ hAS
  refine (measure_inter_conull ?_).symm
  rw [add_apply]
  exact (congrArg₂ (· + ·) (hoff true) (hoff false)).trans (add_zero 0)

end Copies

end NLW
