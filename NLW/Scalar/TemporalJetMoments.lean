module

public import NLW.Scalar.JoinCoefficientJets
public import NLW.Scalar.TemporalPhysicalMoments
public import NLW.Scalar.TemporalPhysicalSum

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Temporal coefficient moments from physical jets

The physical monomials are grouped by their ordered spatial derivatives.
Their cycles Fourier terms share the cutoff's scale budget.
-/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff FourierTransform LineDeriv SchwartzMap Topology

local notation "S" => 𝓢(Space, ℂ)

variable {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}

private theorem measurable_spatial_partial_on (hT : MeasurableSet T)
    {f : ℝ → Space → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ a ∈ T, Differentiable ℝ (f a)) (i : Fin 3) :
    Measurable (fun p : ℝ × Space ↦ @ite ℝ (p.1 ∈ T) (Classical.propDecidable _)
      (temporalSlicePartial i (f p.1) p.2) 0) := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let q (n : ℕ) (p : ℝ × Space) :=
    if p.1 ∈ T then (t n)⁻¹ • (f p.1 (p.2 + t n • e) - f p.1 p.2) else 0
  refine measurable_of_tendsto_metrizable (f := q) (fun n ↦ ?_) (tendsto_pi_nhds.mpr ?_)
  · have hshift : Measurable (fun p : ℝ × Space ↦ (p.1, p.2 + t n • e)) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    have hdiff := (hf.comp hshift).sub hf
    exact (hdiff.const_smul ((t n)⁻¹)).ite (measurable_fst hT) measurable_const
  · intro p
    by_cases hp : p.1 ∈ T
    · have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n ↦ show 0 < t n by dsimp [t]; positivity⟩
      have hl := ((hd p.1 hp p.2).hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right.comp ht
      simpa only [q, ite_eq_left hp, LineDeriv, zero_add, zero_smul, add_zero, temporalSlicePartial,
        Function.comp_def] using hl
    · simpa only [q, ite_eq_right hp] using (tendsto_const_nhds (x := (0 : ℝ)))

private structure Jet (K : Set Space) (T : Set ℝ) (H : ℝ → ℝ) (r : ℕ) where
  value : ℝ → Space → ℝ
  exterior : ℝ → ℝ
  measurable_value : Measurable (Function.uncurry value)
  bounds : JoinCoefficientJetBounds K T H r value exterior

namespace Jet

private def lower {r s : ℕ} (u : Jet K T H r) (h : s ≤ r)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) : Jet K T H s :=
  ⟨u.value, u.exterior, u.measurable_value, u.bounds.of_le_reserve h hH⟩

private def const {r : ℕ} (c : ℝ) : Jet K T H r :=
  ⟨fun _ _ ↦ c, fun _ ↦ c, measurable_const, JoinCoefficientJetBounds.const c⟩

private def add {r : ℕ} (u v : Jet K T H r) : Jet K T H r :=
  ⟨fun a ↦ u.value a + v.value a, u.exterior + v.exterior,
    u.measurable_value.add v.measurable_value, u.bounds.add v.bounds⟩

private def mul {r : ℕ} (u v : Jet K T H r)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) : Jet K T H r :=
  ⟨fun a ↦ u.value a * v.value a, u.exterior * v.exterior,
    u.measurable_value.mul v.measurable_value, u.bounds.mul v.bounds hH⟩

private def scale {r : ℕ} (u : Jet K T H r) (c : ℝ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) : Jet K T H r :=
  ⟨fun a ↦ c • u.value a, c • u.exterior,
    u.measurable_value.const_smul c, u.bounds.scale c hH⟩

private def sum {r : ℕ} (u : Fin 3 → Jet K T H r) : Jet K T H r :=
  ⟨∑ i, (u i).value, ∑ i, (u i).exterior,
    by
      convert Finset.measurable_sum Finset.univ (fun i _ ↦ (u i).measurable_value) using 1
      funext p
      simp only [Function.uncurry, Finset.sum_apply],
    JoinCoefficientJetBounds.sum Finset.univ (fun i _ ↦ (u i).bounds)⟩

private def spatialPartial {r : ℕ} (u : Jet K T H (r + 1)) (hK : IsClosed K)
    (hT : MeasurableSet T) (i : Fin 3) : Jet K T H r := by
  classical
  let v (a : ℝ) : Space → ℝ :=
    if a ∈ T then temporalSlicePartial i (u.value a) else 0
  have he (a) (ha : a ∈ T) : v a = temporalSlicePartial i (u.value a) := ite_eq_left ha
  have hu := u.bounds.spatial_partial hK i
  refine ⟨v, 0, ?_, ⟨fun a ha ↦ he a ha ▸ hu.smooth a ha,
    fun a ha x hx ↦ ?_, ?_⟩⟩
  · convert measurable_spatial_partial_on hT u.measurable_value
      (fun a ha ↦ (u.bounds.smooth a ha).differentiable (by simp)) i using 1
    funext p
    by_cases hp : p.1 ∈ T <;> simp [Function.uncurry, v, hp]
  · rw [he a ha]
    exact hu.exterior a ha x hx
  · obtain ⟨J, hJ, hj⟩ := hu.bound
    exact ⟨J, hJ, fun a ha n x ↦ he a ha ▸ hj a ha n x⟩

private def toPhysical (u : Jet K T H 0) (hK : IsCompact K) (hT : MeasurableSet T)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) : TemporalPhysicalCoefficient H T := by
  classical
  have hex : ∃ x, x ∉ K := by
    by_contra! hall
    exact hK.ne_univ (eq_univ_of_forall hall)
  let x := hex.choose
  have hx : x ∉ K := hex.choose_spec
  let c (a : ℝ) := if a ∈ T then u.value a x else 0
  have he (a) (ha : a ∈ T) : c a = u.exterior a := (ite_eq_left ha).trans (u.bounds.exterior a ha x hx)
  have hb := (u.bounds.cycle_jets hH).2.2
  let M := hb.choose
  let J := hb.choose_spec.choose
  have hdata := hb.choose_spec.choose_spec
  exact {
    value := fun a y ↦ (u.value a y : ℂ)
    exterior := fun a ↦ (c a : ℂ)
    measurable_value := Complex.continuous_ofReal.measurable.comp u.measurable_value
    measurable_exterior := Complex.continuous_ofReal.measurable.comp
      (((u.measurable_value.comp (measurable_id.prodMk measurable_const))).ite hT measurable_const)
    supportSet := K
    compact_supportSet := hK
    smooth := (u.bounds.cycle_jets hH).1
    eq_exterior := fun a ha y hy ↦ by rw [he a ha, u.bounds.exterior a ha y hy]
    lowBound := M
    lowBound_nonneg := hdata.1
    lowJets := hdata.2.2.1
    jetBound := J
    jetBound_nonneg := hdata.2.1
    jets := hdata.2.2.2 }

private def represents {r : ℕ} (u : Jet K T H r) (a : ℝ)
    (p : TemporalCoefficientSlice) : Prop :=
  p.physical = fun x ↦ (u.value a x : ℂ)

private theorem represents_lower {r s : ℕ} {u : Jet K T H r} {a : ℝ}
    {p : TemporalCoefficientSlice} (hp : u.represents a p) (h : s ≤ r)
    (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1) : (u.lower h hH).represents a p := hp

private theorem represents_const {r : ℕ} (a c : ℝ) :
    (const (K := K) (T := T) (H := H) (r := r) c).represents a (.const (c : ℂ)) := by
  funext x
  simp only [const, TemporalCoefficientSlice.physical, TemporalCoefficientSlice.const,
    backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
    map_zero, zero_apply, add_zero]

private theorem represents_add {r : ℕ} {u v : Jet K T H r} {a : ℝ}
    {p q : TemporalCoefficientSlice} (hp : u.represents a p) (hq : v.represents a q) :
    (u.add v).represents a (p.add q) := by
  funext x
  have ht : (p.add q).physical x = p.physical x + q.physical x := by
    simp only [TemporalCoefficientSlice.physical, TemporalCoefficientSlice.add,
      backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
      map_add, add_apply]
    abel
  rw [ht, congrFun hp x, congrFun hq x]
  exact (Complex.ofReal_add _ _).symm

private theorem represents_scale {r : ℕ} {u : Jet K T H r} {a : ℝ}
    {p : TemporalCoefficientSlice} (hp : u.represents a p) (c : ℝ)
    (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1) :
    (u.scale c hH).represents a (p.scale (c : ℂ)) := by
  funext x
  have ht : (p.scale (c : ℂ)).physical x = (c : ℂ) * p.physical x := by
    simp only [TemporalCoefficientSlice.physical, TemporalCoefficientSlice.scale,
      backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
      map_smul, smul_apply, smul_eq_mul, mul_add]
  rw [ht, congrFun hp x]
  exact (Complex.ofReal_mul _ _).symm

private theorem represents_sum {r : ℕ} {u : Fin 3 → Jet K T H r} {a : ℝ}
    {p : Fin 3 → TemporalCoefficientSlice} (hp : ∀ i, (u i).represents a (p i)) :
    (sum u).represents a (.sum p) := by
  funext x
  have ht : (TemporalCoefficientSlice.sum p).physical x = ∑ i, (p i).physical x := by
    simp only [TemporalCoefficientSlice.physical, TemporalCoefficientSlice.sum,
      backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
      map_sum, _root_.sum_apply, Finset.sum_add_distrib]
  change (TemporalCoefficientSlice.sum p).physical x = ((∑ i, (u i).value) a x : ℂ)
  rw [ht]
  simp only [Finset.sum_apply, Complex.ofReal_sum, congrFun (hp _) _]

private theorem represents_mul {r : ℕ} {u v : Jet K T H r} {a : ℝ}
    {p q : TemporalCoefficientSlice} (hp : u.represents a p) (hq : v.represents a q)
    (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1) : (u.mul v hH).represents a (p.mul q) :=
  temporalSliceMul_profile p.constant q.constant p.profile q.profile hp hq

private theorem represents_spatialPartial {r : ℕ} {u : Jet K T H (r + 1)} {a : ℝ}
    {p : TemporalCoefficientSlice} (hp : u.represents a p) (ha : a ∈ T)
    (hK : IsClosed K) (hT : MeasurableSet T) (i : Fin 3) :
    (u.spatialPartial hK hT i).represents a (p.spatialPartial i) := by
  classical
  simpa only [represents, spatialPartial, ite_eq_left ha,
    TemporalCoefficientSlice.physical, TemporalCoefficientSlice.spatialPartial] using
    temporalSlicePartial_profile i p.constant p.profile hp

end Jet

/-- If a Schwartz slice represents a physical coefficient on the active time
domain, its diagonal and kernel agree with the cycles-normalized coefficient.
Each piece carries the same factor `(2 * π)^m`. -/
theorem TemporalPhysicalCoefficient.toFourier_eq_slice
    (u : TemporalPhysicalCoefficient H T) {a : ℝ} (ha : a ∈ T)
    (p : TemporalCoefficientSlice) (hp : p.physical = u.value a) (m : ℕ) :
    (u.toFourier m).constant a = (((2 * Real.pi) ^ m : ℝ) : ℂ) * p.constant ∧
    ∀ z, (u.toFourier m).kernel (a, z) = (((2 * Real.pi) ^ m : ℝ) : ℂ) * p.profile z := by
  have hlim : Tendsto p.physical (cocompact Space) (𝓝 p.constant) := by
    change Tendsto (fun x : Space ↦ p.constant + (𝓕⁻ p.profile : S) x) _ _
    simpa only [add_zero] using
      (tendsto_const_nhds (x := p.constant)).add (SchwartzMap.tendsto_cocompact (𝓕⁻ p.profile : S))
  have he : p.physical =ᶠ[cocompact Space] fun _ ↦ u.exterior a :=
    Eventually.mono u.compact_supportSet.compl_mem_cocompact fun x hx ↦ by
      rw [hp, u.eq_exterior a ha x hx]
  have hc : u.exterior a = p.constant :=
    tendsto_nhds_unique ((tendsto_congr' he).mpr tendsto_const_nhds) hlim
  have hr : (fun x ↦ u.value a x - u.exterior a) = ⇑(𝓕⁻ p.profile : S) := by
    rw [← hp, hc]
    funext x
    change p.constant + (𝓕⁻ p.profile : S) x - p.constant = _
    exact add_sub_cancel_left _ _
  constructor
  · change ((2 * Real.pi) ^ m : ℝ) • u.exterior a = _
    rw [hc, Complex.real_smul]
  · intro z
    change ((2 * Real.pi) ^ m : ℝ) • 𝓕 (fun x ↦ u.value a x - u.exterior a) z = _
    rw [hr, ← SchwartzMap.fourier_coe,
      fourier_fourierInv_eq, Complex.real_smul]

/-- The exact diagonal and Schwartz profile of any represented coefficient
family are jointly measurable after extension by zero off the time domain. -/
theorem TemporalPhysicalCoefficient.measurable_slice_pieces
    (u : TemporalPhysicalCoefficient H T) (hT : MeasurableSet T)
    (p : ℝ → TemporalCoefficientSlice) (hp : ∀ a ∈ T, (p a).physical = u.value a) :
    Measurable (fun a ↦ @ite ℂ (a ∈ T) (Classical.propDecidable _) (p a).constant 0) ∧
    Measurable (fun z : ℝ × Space ↦ @ite ℂ (z.1 ∈ T) (Classical.propDecidable _)
      ((p z.1).profile z.2) 0) := by
  classical
  have he (a) (ha : a ∈ T) :
      (u.toFourier 0).constant a = (p a).constant ∧
      ∀ z, (u.toFourier 0).kernel (a, z) = (p a).profile z := by
    simpa only [pow_zero, Complex.ofReal_one, one_mul] using u.toFourier_eq_slice ha (p a) (hp a ha) 0
  constructor
  · have hc : Measurable (fun a ↦ if a ∈ T then (u.toFourier 0).constant a else 0) :=
      (u.toFourier 0).measurable_constant.ite hT measurable_const
    convert hc using 1
    funext a
    by_cases ha : a ∈ T
    · simpa only [ite_eq_left ha] using (he a ha).1.symm
    · simp only [ite_eq_right ha]
  · have hk : Measurable (fun z : ℝ × Space ↦ if z.1 ∈ T then (u.toFourier 0).kernel z else 0) :=
      (u.toFourier 0).measurable_kernel.ite (measurable_fst hT) measurable_const
    convert hk using 1
    funext z
    by_cases hz : z.1 ∈ T
    · simpa only [ite_eq_left hz] using ((he z.1 hz).2 z.2).symm
    · simp only [ite_eq_right hz]

/-- The normalized terms obtained from physical jets give the exact
unscaled Fourier sum of the group of physical slices they represent. -/
theorem temporalFourierOperator_of_physical_coefficients {ι : Type*}
    (J : Finset ι) (is : ι → List (Fin 3))
    (u : ι → TemporalPhysicalCoefficient H T) {a : ℝ} (ha : a ∈ T)
    (p : ι → TemporalCoefficientSlice) (hp : ∀ j ∈ J, (p j).physical = (u j).value a)
    (v : ℝ × Space → ℂ) (ξ : Space) :
    temporalFourierOperator J (fun j ↦ (u j).toTerm (is j)) v (a, ξ) =
      temporalPhysicalFourierSum J is p (fun z ↦ v (a, z)) ξ := by
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hc, hk⟩ := (u j).toFourier_eq_slice ha (p j) (hp j hj) (is j).length
  let d : ℂ := (((2 * Real.pi) ^ (is j).length : ℝ) : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _).ne'
  have hcancel (A B C : ℂ) : (d * A) * ((B / d) * C) = A * (B * C) := by
    rw [div_eq_mul_inv]
    calc
      _ = (d * d⁻¹) * (A * (B * C)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]
  change ((u j).toFourier (is j).length).constant a *
      ((temporalSpatialDerivativeSymbol (is j) ξ / d) * v (a, ξ)) +
      (∫ η, ((u j).toFourier (is j).length).kernel (a, η) *
        ((temporalSpatialDerivativeSymbol (is j) (ξ - η) / d) * v (a, ξ - η))) =
    temporalUnscaledFourierTerm (is j) (p j).constant (p j).profile (fun z ↦ v (a, z)) ξ
  simp only [hc, hk, temporalUnscaledFourierTerm]
  exact congrArg₂ (· + ·) (hcancel _ _ _) (integral_congr_ae (.of_forall fun _ ↦ hcancel _ _ _))

/-- A positive scale threshold for each active count can be enforced by a
common sequence of stage start times when the physical scale tends to zero. -/
theorem exists_temporal_stage_delays_of_scale_budget
    (hlim : Tendsto H atTop (𝓝 0)) {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i)
    (A₀ : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∀ i, A₀ i ≤ A i) ∧ ∀ i a, A i ≤ a → H a ≤ ε i := by
  choose A hA using fun i ↦ eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε i) (hε i))
  exact ⟨fun i ↦ max (A₀ i) (A i), fun i ↦ le_max_left _ _,
    fun i a ha ↦ (hA i a ((le_max_right _ _).trans ha)).le⟩

/-- The grouped physical coefficients of `T₁`, `∂ₐT₁`, and `T₂` and the
cutoff `χ₁` have a common scale budget and moment bounds. The drift has two
reserved spatial derivatives, its time derivative and the metric have one,
and the potential has zero. The physical identifications use the exact
coefficient tables of `TemporalPhysicalSum`, including the divergence sign
and the transpose of the physical metric. -/
theorem exists_temporalJet_momentBounds
    (hK : IsCompact K) (hT : MeasurableSet T) (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (b : ℝ) {B : ℝ × Space → Space} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
    {W : ℝ → Space → ℝ} {βInf βtInf : Fin 3 → ℝ → ℝ}
    {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hBm : Measurable B) (hdm : ∀ i j, Measurable (d i j))
    (hWm : Measurable (Function.uncurry W))
    (hB : ∀ i, JoinCoefficientJetBounds K T H 2 (fun a x ↦ B (a, x) i) (βInf i))
    (hBt : ∀ i, JoinCoefficientJetBounds K T H 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hd : ∀ i j, JoinCoefficientJetBounds K T H 1 (fun a x ↦ d i j (a, x)) (dInf i j))
    (hW : JoinCoefficientJetBounds K T H 0 W WInf)
    (χ₁ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ₁) (hχc : HasCompactSupport χ₁)
    {C_b sMid sOut κ : ℝ} (hmid : C_b < sMid) (hout : sMid < sOut) (hκ : 0 < κ)
    (gain : ℕ) (cap : ℕ → ℝ) (hcap : ∀ i, cap i ∈ Ioc (0 : ℝ) 1) :
    ∃ (u₁ ud : TemporalT1Index → TemporalPhysicalCoefficient H T)
      (u₂ : TemporalT2Index → TemporalPhysicalCoefficient H T)
      (D M : ℝ) (ε : ℕ → ℝ),
      0 ≤ D ∧ 0 ≤ M ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ (∀ i, ε i ≤ cap i) ∧
      (∀ a ∈ T, ∀ (p pt : Fin 3 → TemporalCoefficientSlice)
          (g : Fin 3 → Fin 3 → TemporalCoefficientSlice) (w : TemporalCoefficientSlice),
        (∀ i, (p i).physical = fun x ↦ (B (a, x) i : ℂ)) →
        (∀ i, (pt i).physical = fun x ↦ ((fderiv ℝ B (a, x) (1, 0)) i : ℂ)) →
        (∀ i j, (g i j).physical = fun x ↦ (d j i (a, x) : ℂ)) →
        w.physical = (fun x ↦ (W a x : ℂ)) →
        (∀ j, (temporalT1Coefficients b p j).physical = (u₁ j).value a) ∧
        (∀ j, (temporalDtT1Coefficients pt j).physical = (ud j).value a) ∧
        (∀ j, (temporalT2Coefficients b p pt g w j).physical = (u₂ j).value a)) ∧
      ∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ) {R : ℝ},
        (∀ᵐ a ∂ν, a ∈ T ∧ H a ≤ ε (levels a).card ∧ H a ^ gain ≤ R) →
        (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length ((sMid - C_b) * κ) D M R) ∧
        (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length ((sMid - C_b) * κ) D M R) ∧
        (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
          ν H levels (temporalT2Derivatives j).length ((sMid - C_b) * κ) D M R) ∧
        ((TemporalPhysicalCoefficient.ofCutoff χ₁ hχ hχc hH).toFourier 0).MomentBounds
          ν H levels 0 ((sOut - sMid) * κ) D M R := by
  let β (i : Fin 3) : Jet K T H 2 :=
    ⟨fun a x ↦ B (a, x) i, βInf i,
      (PiLp.continuous_apply 2 _ i).measurable.comp hBm, hB i⟩
  let βt (i : Fin 3) : Jet K T H 1 :=
    ⟨fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i, βtInf i,
      (PiLp.continuous_apply 2 _ i).measurable.comp
        (measurable_fderiv_apply_const ℝ B (1, 0)), hBt i⟩
  let G (i j : Fin 3) : Jet K T H 1 := ⟨fun a x ↦ d j i (a, x), dInf j i, hdm j i, hd j i⟩
  let V : Jet K T H 0 := ⟨W, WInf, hWm, hW⟩
  let v (i : Fin 3) := (β i).lower (Nat.zero_le _) hH
  let vt (i : Fin 3) := (βt i).lower (Nat.zero_le _) hH
  let c := (Jet.sum fun i ↦ (β i).spatialPartial hK.isClosed hT i)
    |>.scale (1 / 2) hH |>.add (Jet.const b)
  let c₀ := c.lower (Nat.zero_le _) hH
  let J₁ : TemporalT1Index → Jet K T H 0
    | none => (Jet.sum fun i ↦ ((β i).spatialPartial hK.isClosed hT i).lower
        (Nat.zero_le _) hH).add (Jet.const (2 * b))
    | some i => (v i).scale 2 hH
  let Jd : TemporalT1Index → Jet K T H 0
    | none => Jet.sum fun i ↦ (βt i).spatialPartial hK.isClosed hT i
    | some i => (vt i).scale 2 hH
  let J₂ : TemporalT2Index → Jet K T H 0
    | .inl (i, j) => ((v i).mul (v j) hH).add (((G i j).lower (Nat.zero_le _) hH).scale (-1) hH)
    | .inr (some j) => ((vt j).add (Jet.sum fun i ↦
        ((v i).mul (((β j).spatialPartial hK.isClosed hT i).lower (Nat.zero_le _) hH) hH).add
        (((G i j).spatialPartial hK.isClosed hT i).scale (-1) hH))).add
        (((v j).mul c₀ hH).add (c₀.mul (v j) hH))
    | .inr none => (((Jet.sum fun i ↦ (βt i).spatialPartial hK.isClosed hT i).scale (1 / 2) hH).add
        (Jet.sum fun i ↦ (v i).mul (c.spatialPartial hK.isClosed hT i) hH)).add ((c₀.mul c₀ hH).add V)
  let u₁ (j : TemporalT1Index) := (J₁ j).toPhysical hK hT hH
  let ud (j : TemporalT1Index) := (Jd j).toPhysical hK hT hH
  let u₂ (j : TemporalT2Index) := (J₂ j).toPhysical hK hT hH
  obtain ⟨D, M, ε, hD, hM, hε, hεcap, hmoment⟩ :=
    exists_temporalPhysicalEquation_momentBounds Finset.univ Finset.univ Finset.univ
      u₁ ud u₂ temporalT1Derivatives temporalT1Derivatives temporalT2Derivatives
      (fun j _ ↦ temporalT1Derivatives_length_le j)
      (fun j _ ↦ temporalT1Derivatives_length_le j)
      (fun j _ ↦ temporalT2Derivatives_length_le j) χ₁ hχ hχc hH hmid hout hκ gain cap hcap
  refine ⟨u₁, ud, u₂, D, M, ε, hD, hM, hε, hεcap, ?_, ?_⟩
  · intro a ha p pt g w hp hpt hg hw
    have hβ (i) : (β i).represents a (p i) := hp i
    have hβt (i) : (βt i).represents a (pt i) := hpt i
    have hG (i j) : (G i j).represents a (g i j) := hg i j
    have hV : V.represents a w := hw
    have hv (i) : (v i).represents a (p i) := hp i
    have hvt (i) : (vt i).represents a (pt i) := hpt i
    have hdp (i j) := Jet.represents_spatialPartial (hβ j) ha hK.isClosed hT i
    have hdpt (i) := Jet.represents_spatialPartial (hβt i) ha hK.isClosed hT i
    have hdg (i j) := Jet.represents_spatialPartial (hG i j) ha hK.isClosed hT i
    have hc : c.represents a (temporalTransportShift b p) :=
      Jet.represents_add (Jet.represents_scale (Jet.represents_sum fun i ↦ hdp i i) (1 / 2) hH)
        (Jet.represents_const a b)
    have hc₀ : c₀.represents a (temporalTransportShift b p) := Jet.represents_lower hc _ hH
    refine ⟨?_, ?_, ?_⟩
    · intro j
      change (J₁ j).represents a (temporalT1Coefficients b p j)
      cases j with
      | none =>
        simpa only [J₁, temporalT1Coefficients, Complex.ofReal_mul, Complex.ofReal_ofNat] using
          Jet.represents_add (Jet.represents_sum fun i ↦ Jet.represents_lower (hdp i i) (Nat.zero_le _) hH)
            (Jet.represents_const a (2 * b))
      | some i =>
        simpa only [J₁, temporalT1Coefficients, Complex.ofReal_ofNat] using Jet.represents_scale (hv i) 2 hH
    · intro j
      change (Jd j).represents a (temporalDtT1Coefficients pt j)
      cases j with
      | none => exact Jet.represents_sum hdpt
      | some i =>
        simpa only [Jd, temporalDtT1Coefficients, Complex.ofReal_ofNat] using Jet.represents_scale (hvt i) 2 hH
    · intro j
      change (J₂ j).represents a (temporalT2Coefficients b p pt g w j)
      rcases j with ⟨i, j⟩ | (_ | j)
      · simpa only [J₂, temporalT2Coefficients, Complex.ofReal_neg, Complex.ofReal_one] using
          Jet.represents_add (Jet.represents_mul (hv i) (hv j) hH)
            (Jet.represents_scale (Jet.represents_lower (hG i j) (Nat.zero_le _) hH) (-1) hH)
      · exact Jet.represents_add
          (Jet.represents_add (Jet.represents_scale (Jet.represents_sum hdpt) (1 / 2) hH)
            (Jet.represents_sum fun i ↦ Jet.represents_mul (hv i)
              (Jet.represents_spatialPartial hc ha hK.isClosed hT i) hH))
          (Jet.represents_add (Jet.represents_mul hc₀ hc₀ hH) hV)
      · have hsum := Jet.represents_sum fun i ↦
          Jet.represents_add
            (Jet.represents_mul (hv i) (Jet.represents_lower (hdp i j) (Nat.zero_le _) hH) hH)
            (Jet.represents_scale (hdg i j) (-1) hH)
        simpa only [J₂, temporalT2Coefficients, Complex.ofReal_neg, Complex.ofReal_one] using
          Jet.represents_add (Jet.represents_add (hvt j) hsum)
            (Jet.represents_add (Jet.represents_mul (hv j) hc₀ hH) (Jet.represents_mul hc₀ (hv j) hH))
  · intro ν levels R hae
    obtain ⟨h₁, ht, h₂, hχ'⟩ := hmoment ν levels hae
    exact ⟨fun j ↦ h₁ j (Finset.mem_univ j), fun j ↦ ht j (Finset.mem_univ j),
      fun j ↦ h₂ j (Finset.mem_univ j), hχ'⟩

end NLW
