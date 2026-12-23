module

public import NLW.Radial.JoinedLinearDefsSlots
public import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Slots of derivatives are weak derivatives

Section 5.1 (the fields and sources of order `j`). In the closure of smooth jets in `L²` the slot of
a derivative `D f` vanishes when the slot of `f` vanishes (`JoinedLinearAdjoint.slot_eq_zero`), and
hence all slots of words vanish when the slot of the empty word does. The proof passes an
integration by parts formula to the closure; the weak derivative identity for general elements of
the closure is not stated here. The hypotheses are the integration by parts formula for `D` against
smooth functions with compact support in an open set `U` which carries the measure
(`JoinedLinearAdjoint`), and comparisons of the measures.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts for the derivation `D` against tests with compact support in `U`. -/
@[expose] def JoinedLinearAdjoint (M₀ : Measure E) (U : Set E)
    (D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) : Prop :=
  ∀ φ : joinedSmoothAlgebra E, HasCompactSupport (φ : E → ℝ) → tsupport (φ : E → ℝ) ⊆ U →
    ∃ ψ : joinedSmoothAlgebra E, HasCompactSupport (ψ : E → ℝ) ∧ tsupport (ψ : E → ℝ) ⊆ U ∧
      ∀ h : joinedSmoothAlgebra E,
        ∫ z, (D h : E → ℝ) z * (φ : E → ℝ) z ∂M₀ = ∫ z, (h : E → ℝ) z * (ψ : E → ℝ) z ∂M₀

omit [MeasurableSpace E] [BorelSpace E] in
/-- A derivation does not enlarge the support. -/
theorem tsupport_derivation_subset
    (D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (g : joinedSmoothAlgebra E) :
    tsupport (D g : E → ℝ) ⊆ tsupport (g : E → ℝ) := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra h
  have h₀ : (g : E → ℝ) =ᶠ[𝓝 z] ((0 : joinedSmoothAlgebra E) : E → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.1 h
  have h₁ := (joinedLinearDerivation_congr D h₀).self_of_nhds
  rw [map_zero] at h₁
  exact hz h₁

section Closure

variable {M₀ M : Measure E} {U : Set E} {c : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The pairing with a test in the measure `M₀` on `U`, on the space `L²` of a measure `M` which
dominates it. -/
private theorem exists_pairing (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    (hc : c ≠ ⊤) (h : M₀.restrict U ≤ c • M) (φ : joinedSmoothAlgebra E) :
    ∃ L : Lp ℝ 2 M →L[ℝ] ℝ, ∀ g : Lp ℝ 2 M, L g = ∫ z in U, (φ : E → ℝ) z * g z ∂M₀ := by
  have hφ : MemLp (φ : E → ℝ) 2 (M₀.restrict U) := (hM φ).of_measure_le_smul hc h
  let R : Lp ℝ 2 M →L[ℝ] Lp ℝ 2 (M₀.restrict U) := Lp.LpToLpOfMeasureLeSMul hc h
  refine ⟨innerSL ℝ (hφ.toLp _) ∘L R, fun g => ?_⟩
  change ⟪hφ.toLp _, R g⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, Lp.coeFn_LpToLpOfMeasureLeSMul hc h g] with z h₁ h₂
  rw [h₁, h₂]
  exact mul_comm _ _

/-- In the closure of the smooth jets the slot of `D (f v)` vanishes when the slot of `f v`
vanishes. -/
theorem JoinedLinearAdjoint.slot_eq_zero {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [IsFiniteMeasure M] {jet : V →ₗ[ℝ] W}
    {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : JoinedLinearAdjoint M₀ U D) (hU : IsOpen U)
    (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) (hc : c ≠ ⊤)
    (h : M₀.restrict U ≤ c • M) (h' : M ≪ M₀.restrict U) {f : V → joinedSmoothAlgebra E}
    (T₀ T₁ : W →L[ℝ] Lp ℝ 2 M) (h₀ : ∀ v, T₀ (jet v) = joinedSmoothToLp hM (f v))
    (h₁ : ∀ v, T₁ (jet v) = joinedSmoothToLp hM (D (f v))) {u : W}
    (hu : u ∈ joinedHigherSource jet) (hu₀ : T₀ u = 0) : T₁ u = 0 := by
  have key (φ : joinedSmoothAlgebra E) (hφ : HasCompactSupport (φ : E → ℝ))
      (hφU : tsupport (φ : E → ℝ) ⊆ U) : ∫ z in U, (φ : E → ℝ) z * T₁ u z ∂M₀ = 0 := by
    obtain ⟨ψ, hψ, hψU, hint⟩ := hD φ hφ hφU
    obtain ⟨L, hL⟩ := exists_pairing hM hc h φ
    obtain ⟨L', hL'⟩ := exists_pairing hM hc h ψ
    have hlp (g η : joinedSmoothAlgebra E) (hη : tsupport (η : E → ℝ) ⊆ U) :
        ∫ z in U, (η : E → ℝ) z * (joinedSmoothToLp hM g : E → ℝ) z ∂M₀ =
          ∫ z, (g : E → ℝ) z * (η : E → ℝ) z ∂M₀ := by
      have h₂ : (joinedSmoothToLp hM g : E → ℝ) =ᵐ[M₀.restrict U] (g : E → ℝ) :=
        (Measure.absolutelyContinuous_of_le_smul h).ae_le (hM g).coeFn_toLp
      refine Eq.trans (integral_congr_ae (h₂.mono fun z hz => ?_))
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport fun hz' => hz (hη hz'), mul_zero])
      change (η : E → ℝ) z * (joinedSmoothToLp hM g : E → ℝ) z = (g : E → ℝ) z * (η : E → ℝ) z
      rw [hz, mul_comm]
    have hzero : (L ∘L T₁ - L' ∘L T₀) u = 0 := by
      have hcl : IsClosed {u : W | (L ∘L T₁ - L' ∘L T₀) u = 0} :=
        isClosed_singleton.preimage (L ∘L T₁ - L' ∘L T₀).continuous
      have hsub : (joinedHigherSource jet : Set W) ⊆ {u : W | (L ∘L T₁ - L' ∘L T₀) u = 0} := by
        refine closure_minimal ?_ hcl
        rintro _ ⟨v, rfl⟩
        change L (T₁ (jet v)) - L' (T₀ (jet v)) = 0
        rw [h₀, h₁, hL, hL', hlp _ _ hφU, hlp _ _ hψU, hint, sub_self]
      exact hsub hu
    change L (T₁ u) - L' (T₀ u) = 0 at hzero
    rw [hu₀, map_zero, sub_zero, hL] at hzero
    exact hzero
  have hfin : IsFiniteMeasure (M₀.restrict U) :=
    ⟨(h univ).trans_lt (ENNReal.mul_lt_top hc.lt_top (measure_lt_top M univ))⟩
  have hint : Integrable (T₁ u : E → ℝ) (M₀.restrict U) :=
    ((Lp.memLp (T₁ u)).of_measure_le_smul hc h).integrable one_le_two
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := M₀.restrict U)
    (hint.locallyIntegrable.locallyIntegrableOn U) fun g hg hg' hgU =>
      key ⟨g, mem_joinedSmoothAlgebra hg⟩ hg' hgU
  have hae' : ∀ᵐ z ∂M, T₁ u z = 0 := h'.ae_le (by
    filter_upwards [hae, ae_restrict_mem hU.measurableSet] with z hz hzU
    exact hz hzU)
  exact Lp.ext (EventuallyEq.trans hae' (Lp.coeFn_zero ℝ 2 M).symm)

/-- In the closure of the smooth jets all slots of words vanish when the slot of the empty word
vanishes. -/
theorem joinedLinearWord_slot_eq_zero {I V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [IsFiniteMeasure M] {jet : V →ₗ[ℝ] W}
    {D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : ∀ i, JoinedLinearAdjoint M₀ U (D i)) (hU : IsOpen U)
    (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) (hc : c ≠ ⊤)
    (h : M₀.restrict U ≤ c • M) (h' : M ≪ M₀.restrict U) {j : ℕ} {f : V → joinedSmoothAlgebra E}
    (T : JoinedLinearWord I j → W →L[ℝ] Lp ℝ 2 M)
    (hT : ∀ w v, T w (jet v) = joinedSmoothToLp hM (w.map D (f v))) {u : W}
    (hu : u ∈ joinedHigherSource jet) (hu₀ : ∀ g, T ⟨0, g⟩ u = 0) (w : JoinedLinearWord I j) :
    T w u = 0 := by
  have key (n : ℕ) (hn : n < j + 1) (g : Fin n → I) : T ⟨⟨n, hn⟩, g⟩ u = 0 := by
    induction n with
    | zero => exact hu₀ g
    | succ n ih =>
      refine (hD (g 0)).slot_eq_zero hU hM hc h h'
        (f := fun v => JoinedLinearWord.map D (⟨⟨n, by omega⟩, fun i => g i.succ⟩ :
          JoinedLinearWord I j) (f v))
        (T ⟨⟨n, by omega⟩, fun i => g i.succ⟩) (T ⟨⟨n + 1, hn⟩, g⟩) (fun v => hT _ v) (fun v => ?_) hu
          (ih (by omega) _)
      rw [hT]
      refine congrArg (joinedSmoothToLp hM) ?_
      change derivationWord D (List.ofFn g) (f v) = _
      rw [List.ofFn_succ]
      rfl
  exact key w.1 w.1.2 w.2

end Closure

section Algebra

variable {M₀ : Measure E} [IsFiniteMeasureOnCompacts M₀] {U : Set E}
  {D D' : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}

omit [FiniteDimensional ℝ E] in
theorem JoinedLinearAdjoint.add (hD : JoinedLinearAdjoint M₀ U D)
    (hD' : JoinedLinearAdjoint M₀ U D') : JoinedLinearAdjoint M₀ U (D + D') := fun φ hφ hφU => by
  obtain ⟨ψ, hψ, hψU, h⟩ := hD φ hφ hφU
  obtain ⟨ψ', hψ', hψU', h'⟩ := hD' φ hφ hφU
  have hc (g : joinedSmoothAlgebra E) := (joinedSmoothAlgebra_contDiff g).continuous
  refine ⟨ψ + ψ', hψ.add hψ', (tsupport_add (ψ : E → ℝ) ψ').trans (union_subset hψU hψU'),
    fun g => ?_⟩
  have e₁ : ∫ z, ((D + D') g : E → ℝ) z * (φ : E → ℝ) z ∂M₀ =
      ∫ z, ((D g : E → ℝ) z * (φ : E → ℝ) z + (D' g : E → ℝ) z * (φ : E → ℝ) z) ∂M₀ :=
    integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
  have e₂ : ∫ z, (g : E → ℝ) z * ((ψ + ψ' : joinedSmoothAlgebra E) : E → ℝ) z ∂M₀ =
      ∫ z, ((g : E → ℝ) z * (ψ : E → ℝ) z + (g : E → ℝ) z * (ψ' : E → ℝ) z) ∂M₀ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
  have hi (u η : joinedSmoothAlgebra E) (hη : HasCompactSupport (η : E → ℝ)) :
      Integrable (fun z => (u : E → ℝ) z * (η : E → ℝ) z) M₀ :=
    ((hc u).mul (hc η)).integrable_of_hasCompactSupport hη.mul_left
  rw [e₁, e₂, integral_add (hi _ _ hφ) (hi _ _ hφ), integral_add (hi _ _ hψ) (hi _ _ hψ'), h, h']

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts M₀] in
theorem JoinedLinearAdjoint.smul (a : joinedSmoothAlgebra E) (hD : JoinedLinearAdjoint M₀ U D) :
    JoinedLinearAdjoint M₀ U (a • D) := fun φ hφ hφU => by
  obtain ⟨ψ, hψ, hψU, h⟩ := hD (a * φ) hφ.mul_left ((tsupport_mul_subset_right).trans hφU)
  refine ⟨ψ, hψ, hψU, fun g => (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (h g)⟩
  change (a : E → ℝ) z * (D g : E → ℝ) z * (φ : E → ℝ) z =
    (D g : E → ℝ) z * ((a : E → ℝ) z * (φ : E → ℝ) z)
  ring

end Algebra

section Flow

variable {M₀ : Measure E} [IsFiniteMeasureOnCompacts M₀]

/-- The integral of the derivative along a measure preserving flow vanishes. -/
theorem integral_flow_derivative_eq_zero
    {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {Φ : ℝ → E → E}
    (hΦ : Continuous fun p : ℝ × E => Φ p.1 p.2) (hM : ∀ t, MeasurePreserving (Φ t) M₀ M₀)
    (h₀ : ∀ z, Φ 0 z = z) (hinv : ∀ t z, Φ (-t) (Φ t z) = z)
    (hD : ∀ (g : joinedSmoothAlgebra E) (z : E) (t : ℝ),
      HasDerivAt (fun t => (g : E → ℝ) (Φ t z)) ((D g : E → ℝ) (Φ t z)) t)
    {g : joinedSmoothAlgebra E} (hg : HasCompactSupport (g : E → ℝ)) :
    ∫ z, (D g : E → ℝ) z ∂M₀ = 0 := by
  have hgc := (joinedSmoothAlgebra_contDiff g).continuous
  have hdc := (joinedSmoothAlgebra_contDiff (D g)).continuous
  have hdg : HasCompactSupport (D g : E → ℝ) :=
    hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_derivation_subset D g)
  let K : Set E := (fun p : ℝ × E => Φ p.1 p.2) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport (g : E → ℝ))
  have hK : IsCompact K := (isCompact_Icc.prod hg).image hΦ
  obtain ⟨C, hC⟩ := hdg.exists_bound_of_continuous hdc
  have hsub (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (z : E) (hz : z ∉ K) : (D g : E → ℝ) (Φ t z) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    exact ⟨(-t, Φ t z), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
      tsupport_derivation_subset D g h⟩, hinv t z⟩
  have hslice (t : ℝ) : Continuous (Φ t) := hΦ.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M₀) (x₀ := (0 : ℝ))
    (F := fun t z => (g : E → ℝ) (Φ t z)) (F' := fun t z => (D g : E → ℝ) (Φ t z))
    (bound := K.indicator fun _ => C) (s := Icc (-1 : ℝ) 1)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (hgc.comp (hslice t)).aestronglyMeasurable)
    (by
      simp only [h₀]
      exact hgc.integrable_of_hasCompactSupport hg)
    (hdc.comp (hslice 0)).aestronglyMeasurable
    (Eventually.of_forall fun z t ht => by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]
        exact hC _
      · rw [indicator_of_notMem hz, hsub t ht z hz, norm_zero])
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    (Eventually.of_forall fun z t _ => hD g z t)
  have hconst : (fun t : ℝ => ∫ z, (g : E → ℝ) (Φ t z) ∂M₀) = fun _ => ∫ z, (g : E → ℝ) z ∂M₀ := by
    funext t
    have h₁ := integral_map (μ := M₀) (hM t).measurable.aemeasurable
      (f := (g : E → ℝ)) hgc.aestronglyMeasurable
    rw [(hM t).map_eq] at h₁
    exact h₁.symm
  have h₂ := h.2
  rw [hconst] at h₂
  have h₃ := h₂.unique (hasDerivAt_const (0 : ℝ) _)
  simpa only [h₀] using h₃

/-- Integration by parts along a measure preserving flow. -/
theorem joinedLinearAdjoint_of_flow {U : Set E}
    {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : ∀ g : joinedSmoothAlgebra E, HasCompactSupport (g : E → ℝ) →
      ∫ z, (D g : E → ℝ) z ∂M₀ = 0) : JoinedLinearAdjoint M₀ U D := fun φ hφ hφU => by
  have hs := tsupport_derivation_subset D φ
  have hd : HasCompactSupport (D φ : E → ℝ) := hφ.of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨-D φ, hd.neg, ?_, fun h => ?_⟩
  · have h₁ : tsupport ((-D φ : joinedSmoothAlgebra E) : E → ℝ) = tsupport (D φ : E → ℝ) :=
      tsupport_neg _
    rw [h₁]
    exact hs.trans hφU
  · have hh := (joinedSmoothAlgebra_contDiff h).continuous
    have hdh := (joinedSmoothAlgebra_contDiff (D h)).continuous
    have hφc := (joinedSmoothAlgebra_contDiff φ).continuous
    have hdφ := (joinedSmoothAlgebra_contDiff (D φ)).continuous
    have i₁ : Integrable (fun z => (D h : E → ℝ) z * (φ : E → ℝ) z) M₀ :=
      (hdh.mul hφc).integrable_of_hasCompactSupport hφ.mul_left
    have i₂ : Integrable (fun z => (h : E → ℝ) z * (D φ : E → ℝ) z) M₀ :=
      (hh.mul hdφ).integrable_of_hasCompactSupport hd.mul_left
    have h₁ := hD (h * φ) hφ.mul_left
    have h₂ : (D (h * φ) : E → ℝ) = fun z => (D h : E → ℝ) z * (φ : E → ℝ) z +
        (h : E → ℝ) z * (D φ : E → ℝ) z := by
      rw [Derivation.leibniz]
      funext z
      change (h : E → ℝ) z * (D φ : E → ℝ) z + (φ : E → ℝ) z * (D h : E → ℝ) z = _
      ring
    rw [h₂, integral_add i₁ i₂] at h₁
    have h₃ : ∫ z, (h : E → ℝ) z * ((-D φ : joinedSmoothAlgebra E) : E → ℝ) z ∂M₀ =
        -∫ z, (h : E → ℝ) z * (D φ : E → ℝ) z ∂M₀ := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_neg _ _)
    rw [h₃]
    linarith

end Flow

end NLW
