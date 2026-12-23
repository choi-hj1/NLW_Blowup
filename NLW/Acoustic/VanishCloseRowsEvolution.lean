module

public import NLW.Acoustic.VanishCloseRowsSlices
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.TerminalProduct
import NLW.Scalar.FiniteAnnulusBalance
import NLW.Scalar.LevelSeparatedTerms
import NLW.Scalar.PositiveVelocityTightness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive system of the basic pair from the adjoint equation

Lemmas 8.2 and 8.8. Let `f = 𝓛_c^* w` be the adjoint equation of (8.1), with `𝓛_c^* = (D + c)² + M +
H⁻² V₀ + W₀`. The pair `(⟨ξ⟩ ŵ, Π₁ (D w)^)` of the basic extraction satisfies `U' = H⁻¹ V + F`,
where `V` contains the transport terms, the principal part `M w` and the potential `H⁻² V₀`, and `F`
contains the residual `f`, the terms of the shift `c`, the slow potential and the derivative of the
moving cutoff. The field `F` is bounded in `L²` by the bracket norm, the residual and the saturated
carrier norm of `D w`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

section Plancherel

/-- Plancherel's identity in the space variables for a continuous compactly supported field. -/
theorem memLp_scalarSpatialFourier_of_continuous {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) :
    Measurable (scalarSpatialFourier u) ∧ (∀ t, MemLp (fun x ↦ scalarSpatialFourier u (t, x)) 2 volume) ∧
      MemLp (scalarSpatialFourier u) 2 MST ∧ lpNorm (scalarSpatialFourier u) 2 MST = scalarL2Norm u := by
  have hm := measurable_scalarSpatialFourier hu
  have hsc (a : ℝ) : Continuous (u ∘ scalarSliceMap a) := hu.comp (contDiff_scalarSliceMap a).continuous
  have hcc (a : ℝ) : HasCompactSupport (u ∘ scalarSliceMap a) := hasCompactSupport_scalarSlice u hc a
  have hs (a : ℝ) := memLp_fourier_and_lpNorm_eq
    ((hsc a).integrable_of_hasCompactSupport (hcc a)) ((hsc a).memLp_of_hasCompactSupport (hcc a))
  have hsq (a : ℝ) : (∫ ξ : Space, ‖scalarSpatialFourier u (a, ξ)‖ ^ 2) =
      ∫ y : Fin 3 → ℝ, ‖u (a, y)‖ ^ 2 := by
    have he := scalarSliceMap_measurePreserving_ofLp (n := 3)
    rw [← he.integral_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.measurableEmbedding
      (fun y ↦ ‖u (a, y)‖ ^ 2)]
    have h₁ := lpNorm_two_sq_eq_integral (hs a).1.aestronglyMeasurable
    have h₂ := lpNorm_two_sq_eq_integral (hsc a).aestronglyMeasurable (ν := (volume : Measure Space))
    exact h₁.symm.trans ((congrArg (· ^ 2) (hs a).2).trans h₂)
  have hp := integrable_sq_of_continuous_compact hu hc
  rw [Measure.volume_eq_prod ℝ (Fin 3 → ℝ)] at hp
  have hf : Integrable (fun z : ST ↦ ‖scalarSpatialFourier u z‖ ^ 2) MST := by
    refine (integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall fun a ↦ (memLp_two_iff_integrable_sq_norm (hs a).1.aestronglyMeasurable).mp (hs a).1, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _), hsq]
    exact hp.integral_prod_left
  have hm₂ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hf
  refine ⟨hm, fun t ↦ (hs t).1, hm₂, ?_⟩
  rw [← Measure.volume_eq_prod, ← scalarL2Norm_eq_lpNorm hm.aestronglyMeasurable, scalarL2Norm,
    scalarL2Norm, Measure.volume_eq_prod, Measure.volume_eq_prod, integral_prod _ hf, integral_prod _ hp]
  simp only [hsq]

/-- A bounded multiplier and a continuous weight in time preserve square integrability of
the transform of a continuous compactly supported field. -/
theorem memLp_time_mul_scalarSpatialFourier {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) {k : ℝ → ℝ} (hk : Continuous k) {m : ST → ℝ} (hm : Measurable m)
    {C : ℝ} (hb : ∀ z, |m z| ≤ C) :
    Measurable (fun z : ST ↦ (k z.1 * m z) • scalarSpatialFourier u z) ∧
      (∀ t, MemLp (fun x ↦ (k t * m (t, x)) • scalarSpatialFourier u (t, x)) 2 volume) ∧
      MemLp (fun z : ST ↦ (k z.1 * m z) • scalarSpatialFourier u z) 2 MST := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hku : Continuous fun x : CT ↦ k x.1 • u x := (hk.comp continuous_fst).smul hu
  have hkc : HasCompactSupport fun x : CT ↦ k x.1 • u x := hc.smul_left (f := fun x : CT ↦ k x.1)
  obtain ⟨h₁, h₂, h₃, -⟩ := memLp_scalarSpatialFourier_of_continuous hku hkc
  have he (z : ST) : (k z.1 * m z) • scalarSpatialFourier u z =
      m z • scalarSpatialFourier (fun x ↦ k x.1 • u x) z := by
    rw [spatial_fourier_time_smul, smul_smul, mul_comm]
  have hle (z : ST) : ‖m z • scalarSpatialFourier (fun x ↦ k x.1 • u x) z‖ ≤
      C * ‖scalarSpatialFourier (fun x ↦ k x.1 • u x) z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  have hms : Measurable fun z ↦ m z • scalarSpatialFourier (fun x : CT ↦ k x.1 • u x) z := hm.smul h₁
  simp only [he, fun t (x : Space) ↦ he (t, x)]
  exact ⟨hms, fun t ↦ (h₂ t).of_le_mul (hms.comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun x ↦ hle (t, x)), h₃.of_le_mul hms.aestronglyMeasurable (.of_forall hle)⟩

end Plancherel

section Algebra

/-- The skew part of the transport `D`. -/
@[expose] def rowsDrift (D : Fin 3 → CT → ℝ) (u : CT → ℂ) : CT → ℂ :=
  ∑ i, scalarSkewDirection (scalarSpatialDirection i) (D i) u

theorem scalarTransport_eq_rowsDrift (D : Fin 3 → CT → ℝ) (u : CT → ℂ) :
    scalarTransport D u = scalarTimeDeriv u + rowsDrift D u := rfl

/-- The principal part `-M w - B · ∇ D w` of the second equation. -/
@[expose] def rowsPrincipal (D : Fin 3 → CT → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ) (v : CT → ℂ) : CT → ℂ :=
  -scalarDivergenceOperator g v - rowsDrift D (scalarTransport D v)

/-- The bounded part `f - (W₀ + c²) w` of the second equation. -/
@[expose] def rowsForcing (D : Fin 3 → CT → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ) (H V₀ : ℝ → ℝ)
    (W₀ : CT → ℝ) (c : ℝ) (v : CT → ℂ) (x : CT) : ℂ :=
  scalarShiftedOperator D g (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v x - (W₀ x + c ^ 2) • v x

variable {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {c : ℝ}
  {v : CT → ℂ}

theorem isTest_rowsDrift (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : ContDiff ℝ ∞ (rowsDrift D v) ∧ HasCompactSupport (rowsDrift D v) :=
  IsTest.sum _ _ fun i _ ↦ isTest_skewDirection _ (hD i) ⟨hv, hc⟩

theorem isTest_rowsPrincipal (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ContDiff ℝ ∞ (rowsPrincipal D g v) ∧ HasCompactSupport (rowsPrincipal D g v) := by
  have h₁ : IsTest (scalarDivergenceOperator g v) := isTest_divergence hg ⟨hv, hc⟩
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have h₂ : IsTest (rowsDrift D (scalarTransport D v)) := isTest_rowsDrift hD hT.1 hT.2
  have h : IsTest (-scalarDivergenceOperator g v + -rowsDrift D (scalarTransport D v)) :=
    h₁.neg.add h₂.neg
  rw [rowsPrincipal, sub_eq_add_neg]
  exact h

/-- (8.1): the adjoint equation solved for the time derivative of the velocity `D w`. -/
theorem scalarTimeDeriv_transport_eq (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    scalarTimeDeriv (scalarTransport D v) = rowsPrincipal D g v +
      (fun x ↦ (-((H x.1)⁻¹ ^ 2 * V₀ x.1)) • v x) + (rowsForcing D g H V₀ W₀ c v +
        fun x ↦ (-(2 * c)) • scalarTransport D v x) := by
  have h := scalarShiftedOperator_eq_unshifted_velocity (g := g)
    (V := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) (c := c) hD hv hc
  dsimp only at h
  have ht := scalarTransport_eq_rowsDrift D (scalarTransport D v)
  funext x
  have h' := congrFun h x
  have ht' := congrFun ht x
  simp only [Pi.add_apply, Pi.smul_apply] at h' ht'
  simp only [Pi.add_apply, rowsPrincipal, rowsForcing, Pi.sub_apply, Pi.neg_apply, h', ht']
  module

theorem continuous_rowsForcing (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hH : Continuous H) (hH₀ : ∀ t, H t ≠ 0)
    (hV : Continuous V₀) :
    Continuous (rowsForcing D g H V₀ W₀ c v) ∧ HasCompactSupport (rowsForcing D g H V₀ W₀ c v) := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hTt : IsTest (scalarTimeDeriv (scalarTransport D v)) := hT.direction (1, 0)
  have hP := isTest_rowsPrincipal hD hg hv hc
  let k (t : ℝ) : ℝ := (H t)⁻¹ ^ 2 * V₀ t
  have hk : Continuous k := ((hH.inv₀ hH₀).pow 2).mul hV
  have he : rowsForcing D g H V₀ W₀ c v = scalarTimeDeriv (scalarTransport D v) +
      -rowsPrincipal D g v + ((fun x : CT ↦ k x.1 • v x) + fun x ↦ (2 * c) • scalarTransport D v x) := by
    rw [scalarTimeDeriv_transport_eq (g := g) (H := H) (V₀ := V₀) (W₀ := W₀) (c := c) hD hv hc]
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, k]
    module
  rw [he]
  exact ⟨(hTt.1.continuous.add hP.1.continuous.neg).add
      (((hk.comp continuous_fst).smul hv.continuous).add (hT.1.continuous.const_smul (2 * c))),
    (hTt.2.add hP.2.neg).add ((hc.smul_left (f := fun x : CT ↦ k x.1)).add
      (hT.2.smul_left (f := fun _ : CT ↦ 2 * c)))⟩

/-- The Fourier transform of the second equation. -/
theorem scalarSpatialFourier_timeDeriv_transport (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hH : Continuous H) (hH₀ : ∀ t, H t ≠ 0) (hV : Continuous V₀) (z : ST) :
    scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) z =
      scalarSpatialFourier (rowsPrincipal D g v) z +
        (-((H z.1)⁻¹ ^ 2 * V₀ z.1)) • scalarSpatialFourier v z +
        (scalarSpatialFourier (rowsForcing D g H V₀ W₀ c v) z +
          (-(2 * c)) • scalarSpatialFourier (scalarTransport D v) z) := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hP := isTest_rowsPrincipal hD hg hv hc
  obtain ⟨hF, hFc⟩ := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hH hH₀ hV
  let k (t : ℝ) : ℝ := -((H t)⁻¹ ^ 2 * V₀ t)
  have hk : Continuous k := (((hH.inv₀ hH₀).pow 2).mul hV).neg
  have h₁ : Continuous fun x : CT ↦ k x.1 • v x := (hk.comp continuous_fst).smul hv.continuous
  have h₁c : HasCompactSupport fun x : CT ↦ k x.1 • v x := hc.smul_left (f := fun x : CT ↦ k x.1)
  have h₂ : Continuous fun x : CT ↦ (-(2 * c)) • scalarTransport D v x :=
    hT.1.continuous.const_smul (-(2 * c))
  have h₂c : HasCompactSupport fun x : CT ↦ (-(2 * c)) • scalarTransport D v x :=
    hT.2.smul_left (f := fun _ : CT ↦ -(2 * c))
  rw [scalarTimeDeriv_transport_eq (g := g) (H := H) (V₀ := V₀) (W₀ := W₀) (c := c) hD hv hc,
    spatial_fourier_add (hP.1.continuous.add h₁) (hP.2.add h₁c) (hF.add h₂) (hFc.add h₂c),
    spatial_fourier_add hP.1.continuous hP.2 h₁ h₁c, spatial_fourier_add hF hFc h₂ h₂c,
    spatial_fourier_time_smul k v, spatial_fourier_time_smul (fun _ ↦ -(2 * c)) (scalarTransport D v)]
  rfl

end Algebra

section Pair

variable (η δ h : ℝ) (D : Fin 3 → CT → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ) (V₀ : ℝ → ℝ) (W₀ : CT → ℝ)
  (c : ℝ) (v : CT → ℂ)

/-- The moving cutoff `P₁`, with its transition at `H ⟨ξ⟩ ≈ η`. -/
@[expose] def rowsCutoff (t : ℝ) (x : Space) : ℝ := carrierP σ₁ (carrierScale h δ t / η) x

/-- The time derivative of the moving cutoff. -/
@[expose] def rowsCutoffDeriv (t : ℝ) (x : Space) : ℝ :=
  deriv σ₁ (carrierScale h δ t / η * J x) * (-δ * (carrierScale h δ t / η * J x))

/-- The first component `⟨ξ⟩ ŵ` of the basic pair. -/
@[expose] def rowsBracketField (z : ST) : ℂ := scalarBracketFrequency z.2 • scalarSpatialFourier v z

/-- The part of the first equation with the factor `H⁻¹`. -/
@[expose] def rowsFirstRate (z : ST) : ℂ :=
  (carrierScale h δ z.1 * scalarBracketFrequency z.2) • scalarSpatialFourier (scalarTimeDeriv v) z

/-- The part of the second equation with the factor `H⁻¹`. -/
@[expose] def rowsSecondRate (z : ST) : ℂ :=
  (carrierScale h δ z.1 * rowsCutoff η δ h z.1 z.2) • scalarSpatialFourier (rowsPrincipal D g v) z -
    ((carrierScale h δ z.1)⁻¹ * V₀ z.1 * rowsCutoff η δ h z.1 z.2) • scalarSpatialFourier v z

/-- The bounded part of the second equation. -/
@[expose] def rowsSecondForcing (z : ST) : ℂ :=
  rowsCutoff η δ h z.1 z.2 •
      scalarSpatialFourier (rowsForcing D g (carrierScale h δ) V₀ W₀ c v) z +
    (rowsCutoffDeriv η δ h z.1 z.2 - 2 * c * rowsCutoff η δ h z.1 z.2) •
      scalarSpatialFourier (scalarTransport D v) z

end Pair

section Cutoff

/-- The transition function has a bounded derivative supported in the unit interval. -/
private theorem exists_abs_deriv_shift_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv σ₁ s| ≤ M ∧ (s ≤ 1 ∨ 2 ≤ s → deriv σ₁ s = 0) := by
  have hc : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hz (s : ℝ) (hs : s ≤ 1 ∨ 2 ≤ s) : deriv σ₁ s = 0 := by
    rcases hs with hs | hs
    · refine (IsLocalMin.deriv_eq_zero (.of_forall fun t ↦ ?_))
      change Real.smoothTransition (s - 1) ≤ Real.smoothTransition (t - 1)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      exact Real.smoothTransition.nonneg _
    · refine (IsLocalMax.deriv_eq_zero (.of_forall fun t ↦ ?_))
      change Real.smoothTransition (t - 1) ≤ Real.smoothTransition (s - 1)
      rw [Real.smoothTransition.one_of_one_le (x := s - 1) (by linarith)]
      exact Real.smoothTransition.le_one _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image
    (f := fun s ↦ |deriv σ₁ s|) (hc.continuous_deriv (by simp)).abs.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun s ↦ ⟨?_, hz s⟩⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact (hM (mem_image_of_mem _ hs)).trans (le_max_right _ _)
  · rw [hz s, abs_zero]
    · exact le_max_left _ _
    · rcases le_or_gt s 1 with h | h
      · exact .inl h
      · exact .inr (not_lt.1 fun h' ↦ hs ⟨h.le, h'.le⟩)

private theorem continuous_scale (h δ : ℝ) : Continuous (carrierScale h δ) := by
  unfold carrierScale
  fun_prop

private theorem contDiff_scale (h δ : ℝ) : ContDiff ℝ ∞ (carrierScale h δ) := by
  unfold carrierScale
  fun_prop

private theorem scale_positive {h : ℝ} (hh : 0 < h) (δ t : ℝ) : 0 < carrierScale h δ t :=
  mul_pos hh (Real.exp_pos _)

/-- Both the moving cutoff and its time derivative are bounded, and they are controlled by
the saturated carrier multiplier `H q₀`, since they vanish for `H ⟨ξ⟩ ≤ η`. -/
theorem exists_rowsCutoff_bounds {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (δ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {h : ℝ}, 0 < h →
      (∀ t x, |rowsCutoff η δ h t x| ≤ 1 ∧ |rowsCutoffDeriv η δ h t x| ≤ K ∧
        |rowsCutoff η δ h t x| ≤ K * carrierR (carrierScale h δ t) (adjointAngularFrequency x) ∧
        |rowsCutoffDeriv η δ h t x| ≤
          K * carrierR (carrierScale h δ t) (adjointAngularFrequency x)) ∧
      RowsMultiplier (rowsCutoff η δ h) (rowsCutoffDeriv η δ h) := by
  obtain ⟨M, hM, hd⟩ := exists_abs_deriv_shift_smoothTransition_le
  let N := 2 * M * |δ|
  have hN : 0 ≤ N := by positivity
  let q := Real.sqrt 2 / η
  have hq : 1 ≤ q := (one_le_div hη).2 ((hη₁.trans (by norm_num)).trans
    (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)))
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hK : 1 + N ≤ (1 + N) * q := le_mul_of_one_le_right (by positivity) hq
  refine ⟨(1 + N) * q, by linarith, fun {h} hh ↦ ?_⟩
  have hb (t : ℝ) (x : Space) : |rowsCutoff η δ h t x| ≤ 1 := by
    rw [rowsCutoff, carrierP, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hb' (t : ℝ) (x : Space) : |rowsCutoffDeriv η δ h t x| ≤ N := by
    rw [rowsCutoffDeriv]
    generalize carrierScale h δ t / η * J x = s
    by_cases hs : s ≤ 1 ∨ 2 ≤ s
    · rw [(hd s).2 hs, zero_mul, abs_zero]
      exact hN
    · rw [not_or, not_le, not_le] at hs
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hs.1)]
      calc
        _ ≤ M * (|δ| * 2) := mul_le_mul (hd s).1
          (mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg δ)) (by have := hs.1; positivity) hM
        _ = N := by ring
  have hzero {t : ℝ} {x : Space} (hs : carrierScale h δ t / η * J x ≤ 1) :
      rowsCutoff η δ h t x = 0 ∧ rowsCutoffDeriv η δ h t x = 0 := by
    refine ⟨Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs), ?_⟩
    rw [rowsCutoffDeriv, (hd _).2 (.inl hs), zero_mul]
  have hR (t : ℝ) (x : Space) : 0 ≤ carrierR (carrierScale h δ t) (adjointAngularFrequency x) := by
    have h₁ := (carrierR_compare (scale_positive hh δ t).le (adjointAngularFrequency x)).1
    have h₂ : 0 ≤ min 1 (carrierScale h δ t * J (adjointAngularFrequency x)) :=
      le_min zero_le_one (mul_nonneg (scale_positive hh δ t).le (japaneseBracket_pos _).le)
    exact nonneg_of_mul_nonneg_right (h₂.trans h₁) (Real.sqrt_pos.2 two_pos)
  have hsat {t : ℝ} {x : Space} (hs : 1 < carrierScale h δ t / η * J x) :
      1 ≤ q * carrierR (carrierScale h δ t) (adjointAngularFrequency x) := by
    have hle : J x ≤ J (adjointAngularFrequency x) := by
      rw [adjointAngularFrequency_apply]
      refine Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
    rw [div_mul_eq_mul_div, one_lt_div hη] at hs
    have h₁ : η ≤ min 1 (carrierScale h δ t * J (adjointAngularFrequency x)) :=
      le_min (by linarith) (hs.le.trans (mul_le_mul_of_nonneg_left hle (scale_positive hh δ t).le))
    have h₂ := h₁.trans (carrierR_compare (scale_positive hh δ t).le (adjointAngularFrequency x)).1
    rw [div_mul_eq_mul_div, one_le_div hη]
    exact h₂
  have hmain {a : ℝ} {t : ℝ} {x : Space} (ha : a ≤ 1 + N)
      (h0 : carrierScale h δ t / η * J x ≤ 1 → a = 0) :
      a ≤ (1 + N) * q * carrierR (carrierScale h δ t) (adjointAngularFrequency x) := by
    rcases le_or_gt (carrierScale h δ t / η * J x) 1 with hs | hs
    · rw [h0 hs]
      exact mul_nonneg (by positivity) (hR t x)
    · rw [mul_assoc]
      exact ha.trans (le_mul_of_one_le_right (by positivity) (hsat hs))
  have hJ : Measurable fun z : ST ↦ J z.2 :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have harg : Measurable fun z : ST ↦ carrierScale h δ z.1 / η * J z.2 :=
    (((continuous_scale h δ).measurable.comp measurable_fst).div_const η).mul hJ
  have hσ : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun t x ↦ ⟨hb t x, (hb' t x).trans (by linarith),
    hmain ((hb t x).trans (by linarith)) fun hs ↦ by rw [(hzero hs).1, abs_zero],
    hmain ((hb' t x).trans (by linarith)) fun hs ↦ by rw [(hzero hs).2, abs_zero]⟩, ?_, ?_, ?_, ?_⟩
  · exact hσ.continuous.measurable.comp harg
  · exact ((hσ.continuous_deriv (by simp)).measurable.comp harg).mul (harg.const_mul (-δ))
  · intro t x
    have h₁ : HasDerivAt (fun s ↦ carrierScale h δ s / η * J x)
        (-δ * (carrierScale h δ t / η * J x)) t := by
      have h₀ : HasDerivAt (fun s : ℝ ↦ -δ * s) (-δ) t := by
        simpa using (hasDerivAt_id t).const_mul (-δ)
      refine (((h₀.exp.const_mul h).div_const η).mul_const (J x)).congr_deriv ?_
      rw [carrierScale]
      ring
    exact ((hσ.differentiable (by simp) _).hasDerivAt).comp t h₁
  · intro a
    refine ⟨1 + N, fun t _ x ↦ ⟨(hb t x).trans ?_, (hb' t x).trans ?_⟩⟩ <;>
      nlinarith [one_le_japaneseBracket x, mul_nonneg hN (japaneseBracket_pos x).le]

theorem rowsMultiplier_bracket :
    RowsMultiplier (fun _ x ↦ scalarBracketFrequency x) (fun _ _ ↦ 0) := by
  have hm : Continuous (scalarBracketFrequency : Space → ℝ) := by
    unfold scalarBracketFrequency
    fun_prop
  refine ⟨hm.measurable.comp measurable_snd, measurable_const, fun t x ↦ hasDerivAt_const _ _,
    fun a ↦ ⟨2 * Real.pi, fun t _ x ↦ ⟨?_, ?_⟩⟩⟩
  · have hp : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
    rw [scalarBracketFrequency, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left
      (mul_nonneg Real.two_pi_pos.le (japaneseBracket_pos x).le), mul_pow (2 * Real.pi) (J x),
      japaneseBracket, Real.sq_sqrt (by positivity), mul_add, mul_one]
    exact add_le_add hp le_rfl
  · rw [abs_zero]
    exact mul_nonneg Real.two_pi_pos.le (japaneseBracket_pos x).le

end Cutoff

section System

/-- Slices are additive and homogeneous. -/
theorem rowsSlice_smul_add {A F G : ST → ℂ} {t r : ℝ} (hA : MemLp (fun x ↦ A (t, x)) 2 volume)
    (hF : MemLp (fun x ↦ F (t, x)) 2 volume) (h : ∀ x, G (t, x) = r • A (t, x) + F (t, x)) :
    rowsSlice G t = r • rowsSlice A t + rowsSlice F t := by
  have hG : MemLp (fun x ↦ G (t, x)) 2 volume := by
    simp only [h]
    exact (hA.const_smul r).add hF
  refine Lp.ext ((rowsSlice_ae hG).trans ?_)
  filter_upwards [Lp.coeFn_add (r • rowsSlice A t) (rowsSlice F t),
    Lp.coeFn_smul r (rowsSlice A t), rowsSlice_ae hA, rowsSlice_ae hF] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h]

theorem hasDerivAt_rowsPair {Z Y : ST → ℂ} {z y : Lp ℂ 2 (volume : Measure Space)} {t : ℝ}
    (hZ : HasDerivAt (rowsSlice Z) z t) (hY : HasDerivAt (rowsSlice Y) y t) :
    HasDerivAt (rowsPair Z Y) (rowsInclusion 0 z + rowsInclusion 1 y) t :=
  (((rowsInclusion 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hZ).add
    (((rowsInclusion 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hY)

private theorem scalarSpatialFourier_eq_zero_of_slice {u : CT → ℂ} {t : ℝ}
    (h : ∀ y, u (t, y) = 0) (x : Space) : scalarSpatialFourier u (t, x) = 0 := by
  have h₀ : u ∘ scalarSliceMap t = fun _ ↦ 0 := funext fun y ↦ h _
  rw [scalarSpatialFourier]
  dsimp only
  rw [h₀, Real.fourier_eq']
  simp

variable {η δ : ℝ}

/-- Lemma 8.8, for the basic pair: the first component is `⟨ξ⟩ ŵ`, the second is the high part of
`(D w)^`, and the adjoint equation `𝓛_c^* w = f` of (8.1) gives `U' = H⁻¹ V + F` at every time. No
bound is used. -/
theorem hasDerivAt_rowsPair_basic (hη : 0 < η) (hη₁ : η ≤ 1 / 2) {h : ℝ} (hh : 0 < h)
    {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {c : ℝ}
    {v : CT → ℂ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : Continuous V₀) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (t : ℝ) :
    HasDerivAt (rowsPair (rowsBracketField v) (vanishClosePositiveTransport η (carrierScale h δ) D v))
      ((carrierScale h δ t)⁻¹ • rowsPair (rowsFirstRate δ h v) (rowsSecondRate η δ h D g V₀ v) t +
        rowsPair (fun _ ↦ 0) (rowsSecondForcing η δ h D g V₀ W₀ c v) t) t := by
  obtain ⟨K, hK, hKb⟩ := exists_rowsCutoff_bounds hη hη₁ δ
  obtain ⟨hb, hm⟩ := hKb hh
  have hH := scale_positive hh δ t
  have hHc := continuous_scale h δ
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hvt : IsTest (scalarTimeDeriv v) := IsTest.direction ⟨hv, hc⟩ (1, 0)
  have hP := isTest_rowsPrincipal hD hg hv hc
  have hF := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hHc
    (fun t ↦ (scale_positive hh δ t).ne') hV
  have hmP : Measurable fun z : ST ↦ rowsCutoff η δ h z.1 z.2 := hm.measurable
  have hmP' : Measurable fun z : ST ↦ rowsCutoffDeriv η δ h z.1 z.2 := hm.measurable_deriv
  have d₁ := hasDerivAt_rowsSlice_weighted rowsMultiplier_bracket hv hc t
  have d₂ := hasDerivAt_rowsSlice_weighted hm hT.1 hT.2 t
  have s₁ : MemLp (fun x ↦ rowsFirstRate δ h v (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    have := memLp_rowsWeighted_slice (t := t) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t ⟨by linarith, by linarith⟩ x).1) hvt.1 hvt.2
    refine (this.const_smul (carrierScale h δ t)).ae_eq (.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, rowsWeighted, rowsFirstRate, smul_smul]
  have s₂ : MemLp (fun x ↦ rowsSecondRate η δ h D g V₀ v (t, x)) 2 volume :=
    ((memLp_time_mul_scalarSpatialFourier hP.1.continuous hP.2 hHc hmP fun z ↦ (hb z.1 z.2).1).2.1
      t).sub ((memLp_time_mul_scalarSpatialFourier hv.continuous hc
        ((hHc.inv₀ fun t ↦ (scale_positive hh δ t).ne').mul hV) hmP fun z ↦ (hb z.1 z.2).1).2.1 t)
  have s₃ : MemLp (fun x ↦ rowsSecondForcing η δ h D g V₀ W₀ c v (t, x)) 2 volume := by
    have a₁ := (memLp_time_mul_scalarSpatialFourier hF.1 hF.2 (continuous_const (y := (1 : ℝ))) hmP
      fun z ↦ (hb z.1 z.2).1).2.1 t
    have a₂ := (memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 (continuous_const (y := (1 : ℝ)))
      (hmP'.sub (hmP.const_mul (2 * c))) (C := K + |2 * c|) fun z ↦ (abs_sub _ _).trans
        (add_le_add (hb z.1 z.2).2.1 ((abs_mul _ _).trans_le
          (mul_le_of_le_one_right (abs_nonneg _) (hb z.1 z.2).1)))).2.1 t
    simp only [one_mul] at a₁ a₂
    exact a₁.add a₂
  have e₁ := rowsSlice_smul_add (G := fun z ↦ rowsWeighted (fun _ _ ↦ 0) v z +
      rowsWeighted (fun _ x ↦ scalarBracketFrequency x) (scalarTimeDeriv v) z)
    (F := fun _ ↦ 0) (r := (carrierScale h δ t)⁻¹) s₁ MemLp.zero fun x ↦ by
      simp only [rowsWeighted, rowsFirstRate, zero_smul, zero_add, add_zero, smul_smul]
      rw [inv_mul_cancel_left₀ hH.ne']
  have e₂ := rowsSlice_smul_add (G := fun z ↦ rowsWeighted (rowsCutoffDeriv η δ h) (scalarTransport D v) z +
      rowsWeighted (rowsCutoff η δ h) (scalarTimeDeriv (scalarTransport D v)) z)
    (r := (carrierScale h δ t)⁻¹) s₂ s₃ fun x ↦ by
      simp only [rowsWeighted, rowsSecondRate, rowsSecondForcing]
      rw [scalarSpatialFourier_timeDeriv_transport (W₀ := W₀) (c := c) hD hg hv hc hHc
        (fun t ↦ (scale_positive hh δ t).ne') hV (t, x), smul_sub, smul_smul, smul_smul,
        ← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
      module
  rw [e₁] at d₁
  rw [e₂] at d₂
  refine (hasDerivAt_rowsPair d₁ d₂).congr_deriv ?_
  simp only [rowsPair, map_add, smul_add, ContinuousLinearMap.map_smul_of_tower]
  abel

private theorem lpNorm_le_add_of_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B G : X → ℂ} {L : ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hL : 0 ≤ L)
    (h : ∀ z, ‖G z‖ ≤ ‖A z‖ + L * ‖B z‖) :
    lpNorm G 2 μ ≤ lpNorm A 2 μ + L * lpNorm B 2 μ := by
  have hB' : MemLp (L • fun z ↦ ‖B z‖) 2 μ := hB.norm.const_smul L
  refine (lpNorm_mono_real (hA.norm.add hB') h).trans
    ((lpNorm_add_le hA.norm (by norm_num)).trans_eq ?_)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hL, lpNorm_norm hA.aestronglyMeasurable,
    lpNorm_norm hB.aestronglyMeasurable]

/-- The saturated carrier multiplier is between zero and one, and it preserves square
integrability of the transform of a test. -/
private theorem memLp_saturated {H : ℝ → ℝ} (hH : Measurable H) (hH₀ : ∀ t, 0 < H t) {T : CT → ℂ}
    (hT : Continuous T) (hTc : HasCompactSupport T) :
    let R (z : ST) : ℂ := carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier T z
    MemLp R 2 MST ∧ ∀ z, ‖R z‖ = carrierR (H z.1) (adjointAngularFrequency z.2) *
      ‖scalarSpatialFourier T z‖ := by
  intro R
  let m (z : ST) : ℝ := carrierR (H z.1) (adjointAngularFrequency z.2)
  have h₀ (z : ST) : 0 ≤ m z := by
    have h₁ := (carrierR_compare (hH₀ z.1).le (adjointAngularFrequency z.2)).1
    have h₂ : 0 ≤ min 1 (H z.1 * J (adjointAngularFrequency z.2)) :=
      le_min zero_le_one (mul_nonneg (hH₀ z.1).le (japaneseBracket_pos _).le)
    exact nonneg_of_mul_nonneg_right (h₂.trans h₁) (Real.sqrt_pos.2 two_pos)
  have hp : Measurable fun z : ST ↦ (z.1, adjointAngularFrequency z.2) :=
    measurable_fst.prodMk (adjointAngularFrequency.measurable.comp measurable_snd)
  have hm₀ : Measurable fun z : ST ↦ carrierR (H z.1) z.2 := measurable_carrierR hH
  have hm : Measurable m := hm₀.comp hp
  have hb (z : ST) : |m z| ≤ 1 := by
    rw [abs_of_nonneg (h₀ z)]
    exact (carrierR_compare (hH₀ z.1).le _).2.trans (min_le_left _ _)
  have h := (memLp_time_mul_scalarSpatialFourier hT hTc (k := fun _ ↦ 1) continuous_const hm hb).2.2
  simp only [one_mul] at h
  exact ⟨h, fun z ↦ by rw [norm_smul, Real.norm_of_nonneg (h₀ z)]⟩

private theorem scalarL2Norm_le_adjointBracketNorm {v : CT → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : scalarL2Norm v ≤ adjointBracketNorm v := by
  have h₁ := (memLp_scalarSpatialFourier_of_continuous hv.continuous hc)
  have hZ₂ := (scalarBracketFrequency_plancherel hv hc).1
  rw [← h₁.2.2.2]
  refine (lpNorm_mono_real hZ₂.norm fun z ↦ ?_).trans_eq ((lpNorm_norm hZ₂.aestronglyMeasurable
    2).trans (scalarL2Norm_eq_lpNorm hZ₂.aestronglyMeasurable).symm)
  rw [norm_smul]
  refine le_mul_of_one_le_left (norm_nonneg _) ((?_ : 1 ≤ scalarBracketFrequency z.2).trans
    (le_abs_self _))
  rw [← japaneseBracket_adjointAngularFrequency]
  exact one_le_japaneseBracket _

private theorem memLp_rowsFirstRate (h δ : ℝ) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    Measurable (rowsFirstRate δ h v) ∧ MemLp (rowsFirstRate δ h v) 2 MST := by
  have hvt : IsTest (scalarTimeDeriv v) := IsTest.direction ⟨hv, hc⟩ (1, 0)
  have hbr : Measurable fun z : ST ↦ scalarBracketFrequency z.2 := rowsMultiplier_bracket.measurable
  have hrt : IsTest fun x : CT ↦ carrierScale h δ x.1 • scalarTimeDeriv v x :=
    ⟨((contDiff_scale h δ).comp contDiff_fst).smul hvt.1,
      hvt.2.smul_left (f := fun x : CT ↦ carrierScale h δ x.1)⟩
  have hfe : rowsFirstRate δ h v = fun z ↦ scalarBracketFrequency z.2 •
      scalarSpatialFourier (fun x : CT ↦ carrierScale h δ x.1 • scalarTimeDeriv v x) z := by
    funext z
    rw [spatial_fourier_time_smul, smul_smul, mul_comm]
    rfl
  rw [hfe]
  exact ⟨hbr.smul (memLp_scalarSpatialFourier_of_continuous hrt.1.continuous hrt.2).1,
    (scalarBracketFrequency_plancherel hrt.1 hrt.2).1⟩

/-- The bounded part of the adjoint equation in terms of the residual. -/
private theorem scalarL2Norm_rowsForcing_le {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ}
    {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {c Wb : ℝ} {v : CT → ℂ} (hWb : 0 ≤ Wb) (hWc : Continuous W₀)
    (hW : ∀ x, v x ≠ 0 → |W₀ x| ≤ Wb) (hv : Continuous v) (hc : HasCompactSupport v)
    (hF : Continuous (rowsForcing D g H V₀ W₀ c v))
    (hFc : HasCompactSupport (rowsForcing D g H V₀ W₀ c v)) :
    scalarL2Norm (rowsForcing D g H V₀ W₀ c v) ≤
      scalarL2Norm (scalarShiftedOperator D g (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v) +
        (Wb + c ^ 2) * scalarL2Norm v := by
  have hv₂ : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hc
  have hw₂ : MemLp (fun x ↦ (W₀ x + c ^ 2) • v x) 2 volume :=
    ((hWc.add continuous_const).smul hv).memLp_of_hasCompactSupport
      (hc.smul_left (f := fun x ↦ W₀ x + c ^ 2))
  have hg₂ : MemLp (rowsForcing D g H V₀ W₀ c v) 2 volume := hF.memLp_of_hasCompactSupport hFc
  have hf₂ : MemLp (scalarShiftedOperator D g
      (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v) 2 volume :=
    (hg₂.add hw₂).ae_eq (.of_forall fun x ↦ sub_add_cancel _ _)
  rw [scalarL2Norm_eq_lpNorm hg₂.aestronglyMeasurable, scalarL2Norm_eq_lpNorm
    hf₂.aestronglyMeasurable, scalarL2Norm_eq_lpNorm hv₂.aestronglyMeasurable]
  refine lpNorm_le_add_of_norm_le hf₂ hv₂ (by positivity) fun x ↦ (norm_sub_le _ _).trans ?_
  refine add_le_add le_rfl ?_
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : v x = 0
  · rw [hx, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hW x hx) (abs_of_nonneg (sq_nonneg c)).le)) (norm_nonneg _)

private theorem rows_system_arithmetic {K q r a f s x y z w : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hf : 0 ≤ f) (hs : 0 ≤ s) (hx : x ≤ K * s) (hw : w ≤ a)
    (hz : z ≤ f + q * w) (hy : y ≤ z + r * s) :
    a + x ≤ (1 + K + q + r) * (a + f + s) ∧ y ≤ (1 + K + q + r) * (a + f + s) := by
  have := mul_le_mul_of_nonneg_left hw hq
  constructor <;>
    nlinarith [mul_nonneg hK ha, mul_nonneg hK hf, mul_nonneg hK hs, mul_nonneg hq ha,
      mul_nonneg hq hf, mul_nonneg hq hs, mul_nonneg hr ha, mul_nonneg hr hf, mul_nonneg hr hs]

/-- Lemmas 8.2 and 8.8: the pair and the forcing of the system `U' = H⁻¹ V + F` of
`hasDerivAt_rowsPair_basic` are bounded in `L²` by the bracket norm, the residual of the adjoint
equation and the saturated carrier norm of `D w`. The constant depends on the cutoff, `δ`, the shift
and the bound of the slow potential only. The field `V` is square integrable, without a uniform
bound. -/
theorem exists_rowsPair_basic_bounds (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (δ c : ℝ) {Wb : ℝ}
    (hWb : 0 ≤ Wb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → ∀ {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ}
      {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {v : CT → ℂ}, (∀ i, ContDiff ℝ ∞ (D i)) →
      (∀ i j, ContDiff ℝ ∞ (g i j)) → Continuous V₀ → Continuous W₀ →
      (∀ x, v x ≠ 0 → |W₀ x| ≤ Wb) → ContDiff ℝ ∞ v → HasCompactSupport v →
      let H := carrierScale h δ
      let U := rowsPair (rowsBracketField v) (vanishClosePositiveTransport η H D v)
      let V := rowsPair (rowsFirstRate δ h v) (rowsSecondRate η δ h D g V₀ v)
      let F := rowsPair (fun _ ↦ 0) (rowsSecondForcing η δ h D g V₀ W₀ c v)
      let S := adjointBracketNorm v +
        scalarL2Norm (scalarShiftedOperator D g (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v) +
        lpNorm (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) •
          scalarSpatialFourier (scalarTransport D v) z) 2 MST
      (∀ t, (U t 0 =ᵐ[volume] fun x ↦ rowsBracketField v (t, x)) ∧
        U t 1 =ᵐ[volume] fun x ↦ vanishClosePositiveTransport η H D v (t, x)) ∧
      MemLp U 2 volume ∧ MemLp V 2 volume ∧ MemLp F 2 volume ∧
      lpNorm U 2 volume ≤ C * S ∧ lpNorm F 2 volume ≤ C * S := by
  obtain ⟨K, hK, hKb⟩ := exists_rowsCutoff_bounds hη hη₁ δ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let N := rowsInclusionConstant
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let A := 1 + K + (Wb + c ^ 2) + K * (1 + |2 * c|)
  have hA : 0 ≤ A := by positivity
  refine ⟨N * A, mul_nonneg hN hA, ?_⟩
  intro h hh D g V₀ W₀ v hD hg hV hWc hW hv hc H U V F S
  obtain ⟨hb, hm⟩ := hKb hh
  have hHc : Continuous H := continuous_scale h δ
  have hH₀ (t : ℝ) : H t ≠ 0 := (scale_positive hh δ t).ne'
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hP := isTest_rowsPrincipal hD hg hv hc
  have hF := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hHc hH₀ hV
  have hmP : Measurable fun z : ST ↦ rowsCutoff η δ h z.1 z.2 := hm.measurable
  have hmP' : Measurable fun z : ST ↦ rowsCutoffDeriv η δ h z.1 z.2 := hm.measurable_deriv
  have hone : Continuous fun _ : ℝ ↦ (1 : ℝ) := continuous_const
  -- the saturated carrier norm of the velocity
  let R (z : ST) : ℂ := carrierR (H z.1) (adjointAngularFrequency z.2) •
    scalarSpatialFourier (scalarTransport D v) z
  obtain ⟨hR₂, hRn⟩ : MemLp R 2 MST ∧ ∀ z, ‖R z‖ =
      carrierR (H z.1) (adjointAngularFrequency z.2) *
        ‖scalarSpatialFourier (scalarTransport D v) z‖ :=
    memLp_saturated hHc.measurable (scale_positive hh δ) hT.1.continuous hT.2
  -- the components of the pair
  have hZ₂ : MemLp (rowsBracketField v) 2 MST := (scalarBracketFrequency_plancherel hv hc).1
  have hbr : Measurable fun z : ST ↦ scalarBracketFrequency z.2 := rowsMultiplier_bracket.measurable
  have hZm : Measurable (rowsBracketField v) :=
    hbr.smul (memLp_scalarSpatialFourier_of_continuous hv.continuous hc).1
  have hZn : lpNorm (rowsBracketField v) 2 MST = adjointBracketNorm v :=
    (scalarL2Norm_eq_lpNorm hZ₂.aestronglyMeasurable).symm
  have hY := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 hone hmP fun z ↦ (hb z.1 z.2).1
  simp only [one_mul] at hY
  have hYb : lpNorm (vanishClosePositiveTransport η H D v) 2 MST ≤ K * lpNorm R 2 MST := by
    have := lpNorm_le_add_of_norm_le (A := fun _ ↦ (0 : ℂ))
      (G := vanishClosePositiveTransport η H D v) MemLp.zero hR₂ hK₀ fun z ↦ by
        change ‖rowsCutoff η δ h z.1 z.2 • scalarSpatialFourier (scalarTransport D v) z‖ ≤ _
        rw [norm_zero, zero_add, norm_smul, Real.norm_eq_abs, hRn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb z.1 z.2).2.2.1 (norm_nonneg _)
    rwa [show lpNorm (fun _ : ST ↦ (0 : ℂ)) 2 MST = 0 from lpNorm_zero 2 _, zero_add] at this
  have hvZ := scalarL2Norm_le_adjointBracketNorm hv hc
  -- the rate
  have hV₁ := memLp_rowsFirstRate h δ hv hc
  have hV₂a := memLp_time_mul_scalarSpatialFourier hP.1.continuous hP.2 hHc hmP
    fun z ↦ (hb z.1 z.2).1
  have hV₂b := memLp_time_mul_scalarSpatialFourier hv.continuous hc ((hHc.inv₀ hH₀).mul hV) hmP
    fun z ↦ (hb z.1 z.2).1
  -- the forcing
  obtain ⟨hGm, -, hG₂, hGn⟩ := memLp_scalarSpatialFourier_of_continuous hF.1 hF.2
  let f := scalarShiftedOperator D g (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v
  have hGb : scalarL2Norm (rowsForcing D g H V₀ W₀ c v) ≤
      scalarL2Norm f + (Wb + c ^ 2) * scalarL2Norm v :=
    scalarL2Norm_rowsForcing_le hWb hWc hW hv.continuous hc hF.1 hF.2
  have hF₂a := memLp_time_mul_scalarSpatialFourier hF.1 hF.2 hone hmP fun z ↦ (hb z.1 z.2).1
  have hF₂b := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 hone
    (hmP'.sub (hmP.const_mul (2 * c))) (C := K + |2 * c|) fun z ↦ (abs_sub _ _).trans
      (add_le_add (hb z.1 z.2).2.1 ((abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (hb z.1 z.2).1)))
  simp only [one_mul] at hF₂a hF₂b
  have hFb : lpNorm (rowsSecondForcing η δ h D g V₀ W₀ c v) 2 MST ≤
      scalarL2Norm (rowsForcing D g H V₀ W₀ c v) + K * (1 + |2 * c|) * lpNorm R 2 MST := by
    rw [← hGn]
    refine lpNorm_le_add_of_norm_le hG₂ hR₂ (by positivity) fun z ↦ (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb z.1 z.2).1
    · rw [norm_smul, Real.norm_eq_abs, hRn, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (abs_sub _ _).trans ((add_le_add (hb z.1 z.2).2.2.2 ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hb z.1 z.2).2.2.1 (abs_nonneg _)))).trans_eq ?_)
      ring
  have hUp := memLp_rowsPair hZm hZ₂ hY.1 hY.2.2
  have hVp := memLp_rowsPair hV₁.1 hV₁.2 (hV₂a.1.sub hV₂b.1) (hV₂a.2.2.sub hV₂b.2.2)
  have hFp := memLp_rowsPair (Z := fun _ ↦ (0 : ℂ)) measurable_const MemLp.zero
    (hF₂a.1.add hF₂b.1) (hF₂a.2.2.add hF₂b.2.2)
  have n₁ : 0 ≤ adjointBracketNorm v := Real.sqrt_nonneg _
  have n₂ : 0 ≤ scalarL2Norm f := Real.sqrt_nonneg _
  have n₃ : 0 ≤ lpNorm R 2 MST := lpNorm_nonneg
  have hfin {x : ℝ} (hx : x ≤ A * S) : N * x ≤ N * A * S := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx hN
  have hq : 0 ≤ Wb + c ^ 2 := by positivity
  have hr : 0 ≤ K * (1 + |2 * c|) := by positivity
  have har := rows_system_arithmetic hK₀ hq hr n₁ n₂ n₃ hYb hvZ hGb hFb
  refine ⟨fun t ↦ ⟨?_, ?_⟩, hUp.1, hVp.1, hFp.1, hUp.2.trans (hfin ?_), hFp.2.trans (hfin ?_)⟩
  · rw [rowsPair_zero]
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    exact rowsSlice_ae (memLp_rowsWeighted_slice (t := t) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t ⟨by linarith, by linarith⟩ x).1) hv hc)
  · rw [rowsPair_one]
    exact rowsSlice_ae (hY.2.1 t)
  · rw [hZn]
    exact har.1
  · rw [show lpNorm (fun _ : ST ↦ (0 : ℂ)) 2 MST = 0 from lpNorm_zero 2 _, zero_add]
    exact har.2

/-- The basic pair is supported in a bounded interval of times when the test is supported in
positive times. -/
theorem exists_rowsPair_basic_eq_zero {h : ℝ} {D : Fin 3 → CT → ℝ} {v : CT → ℂ}
    (hc : HasCompactSupport v) (hpos : ∀ x ∈ tsupport v, 0 < x.1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ t ∉ Ioo (0 : ℝ) τ,
      rowsPair (rowsBracketField v) (vanishClosePositiveTransport η (carrierScale h δ) D v) t = 0 := by
  obtain ⟨b, hb⟩ := (hc.isCompact.image continuous_fst).bddAbove
  refine ⟨max 0 b + 1, by positivity, fun t ht ↦ ?_⟩
  have hout (y : Fin 3 → ℝ) : (t, y) ∉ tsupport v := fun hy ↦ ht ⟨hpos _ hy,
    ((hb (mem_image_of_mem _ hy)).trans (le_max_right _ _)).trans_lt (lt_add_one _)⟩
  have h₁ := scalarSpatialFourier_eq_zero_of_slice (u := v) (t := t)
    fun y ↦ image_eq_zero_of_notMem_tsupport (hout y)
  have h₂ := scalarSpatialFourier_eq_zero_of_slice (u := scalarTransport D v) (t := t)
    fun y ↦ image_eq_zero_of_notMem_tsupport fun hy ↦ hout y (tsupport_scalarTransport_subset D v hy)
  rw [rowsPair, rowsSlice_eq_zero (f := rowsBracketField v) fun x ↦ by rw [rowsBracketField, h₁, smul_zero],
    rowsSlice_eq_zero (f := vanishClosePositiveTransport η (carrierScale h δ) D v) fun x ↦ by
      rw [vanishClosePositiveTransport, h₂, smul_zero], map_zero, map_zero, add_zero]

end System

end NLW
