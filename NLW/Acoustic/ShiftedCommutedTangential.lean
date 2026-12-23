module

public import NLW.Acoustic.ShiftedCommutedRadial

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Commuted tangential estimates without shift-invariant tangential columns

`ShiftedCommutedRadial` proves the commuted estimate from the radial paired inequality `h0` under
the hypothesis that the coefficients of the tangential test columns are invariant under the torus
shifts. This hypothesis fails for the actual perturbed coefficients. This file removes it. As in
Section 5.5, a tangential derivative which falls on a coefficient gives a source of size `ε` times a
top-order field, and this source is absorbed. The small tangential variation of the coefficients is
as in Proposition 5.3(ii).

* Discrete integration by parts on the torus moves a shift of the test to the
  field (`inner_periodicEnergySourceTranslate`); in the limit it moves the
  tangential derivative of the test slot onto an `L²` source
  (`inner_tangentialSlot_eq`).
* A slot source whose tangential slots have tangential derivatives is equal,
  as a functional, to a radial source
  (`periodicEnergySlotSource_eq_radialization`).
* Differentiating the commuted equation along a tangential direction gives the
  equation of the tangential derivative with coefficient-derivative flux
  (`periodicEnergyForm_slope_eq`), and the product rule for the flux
  (`tendsto_slope_holder`) shows that its tangential part becomes a radial
  source containing the top-order term `A' · ∂ₖ u`.
* The radial paired inequality then gives the commuted estimate at the next
  order (`norm_tangentialDerivative_le`), and the top-order terms are absorbed
  under the explicit smallness condition
  `C * ε * (card (Option I) * card T) < 1`, where `ε` bounds the
  tangential derivatives of the tangential columns of the coefficients
  (`sum_norm_tangentialDerivative_le`).

The derivative of the solution again solves a problem with a radial source
(`periodicEnergyForm_tangentialDerivative_eq`), so the step can be reapplied at the next
order. The identification of the tangential jet slots with strong tangential
derivatives of the value slot is the explicit hypothesis `hV`; the passage
to the Euclidean weak words of `ShiftedNormalRegularity` is not carried out.
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

section CommutedTangential

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "W" => PeriodicEnergySlots I R
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)
local notation "S∞" => Lp ℝ ∞ (periodicEnergyMeasure R)
local notation "𝓜" => ContinuousLinearMap.holderL (B := ContinuousLinearMap.mul ℝ ℝ)
  (periodicEnergyMeasure R) ∞ 2 2

noncomputable section

local instance shiftedCommutedTangentialInst1 : NormedAddCommGroup V := inferInstance
local instance shiftedCommutedTangentialInst2 : NormedSpace ℝ V := inferInstance
local instance shiftedCommutedTangentialInst3 : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance shiftedCommutedTangentialInst4 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance

private theorem tendsto_apply_aux {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {f : α → E →L[ℝ] F} {x : α → E}
    {f₀ : E →L[ℝ] F} {x₀ : E} (hf : Tendsto f l (𝓝 f₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a ↦ f a (x a)) l (𝓝 (f₀ x₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, x₀)).comp (hf.prodMk_nhds hx)

private theorem tendsto_neg_nhdsNE_aux : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 (-0)) := (continuous_neg (G := ℝ)).tendsto 0
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr ht

/-- A family with a difference quotient at `0` tends to its base point. -/
theorem tendsto_of_tendsto_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x D : E} (h : Tendsto (fun t : ℝ ↦ t⁻¹ • (f t - x)) (𝓝[≠] 0) (𝓝 D)) :
    Tendsto f (𝓝[≠] 0) (𝓝 x) := by
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have h2 := (h0.smul h).add_const x
  rw [zero_smul, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]

/-- Translation of a single `L∞` coefficient entry. -/
@[expose] def periodicEnergyEntryTranslate (a : OuterTorus) (b : S∞) : S∞ :=
  Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R a) b

theorem periodicEnergySourceTranslate_neg_apply (a : OuterTorus) (g : S₂) :
    periodicEnergySourceTranslate R a (periodicEnergySourceTranslate R (-a) g) = g := by
  have h := congrArg (fun w : PeriodicEnergySlots Unit R ↦ w none)
    (slotTranslate_neg R (-a) (WithLp.toLp 2 fun _ ↦ g))
  change periodicEnergySourceTranslate R (-(-a)) (periodicEnergySourceTranslate R (-a) g) = g at h
  rwa [neg_neg] at h

/-- Discrete integration by parts on the torus: a shift of one factor is a
shift of the other factor in the opposite direction. -/
theorem inner_periodicEnergySourceTranslate (a : OuterTorus) (f g : S₂) :
    inner ℝ (periodicEnergySourceTranslate R a f) g =
      inner ℝ f (periodicEnergySourceTranslate R (-a) g) := by
  conv_lhs => rw [← periodicEnergySourceTranslate_neg_apply R a g]
  exact (periodicEnergySourceTranslate R a).inner_map_map _ _

/-- Tangential integration by parts: if `b` is the tangential derivative of
`a` and `Dg` that of `g` along the same one-parameter group of shifts, then
`⟪g, b⟫ = -⟪Dg, a⟫`. -/
theorem inner_tangentialSlot_eq (φ : ℝ →+ OuterTorus) {a b g Dg : S₂}
    (hab : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t) a - a))
      (𝓝[≠] 0) (𝓝 b))
    (hg : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t) g - g))
      (𝓝[≠] 0) (𝓝 Dg)) :
    inner ℝ g b = -inner ℝ Dg a := by
  have h1 := (tendsto_const_nhds (x := g)).inner (𝕜 := ℝ) hab
  have h2 := ((hg.comp tendsto_neg_nhdsNE_aux).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := a))).neg
  refine tendsto_nhds_unique h1 (h2.congr fun t ↦ ?_)
  have key : inner ℝ g (periodicEnergySourceTranslate R (φ t) a) =
      inner ℝ (periodicEnergySourceTranslate R (-(φ t)) g) a := by
    rw [real_inner_comm (periodicEnergySourceTranslate R (φ t) a) g,
      inner_periodicEnergySourceTranslate, real_inner_comm a]
  simp only [Function.comp_apply, map_neg, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inv_neg, key]
  ring

/-- Torus shifts act on products of coefficients and fields factorwise. -/
theorem periodicEnergySourceTranslate_holder (a : OuterTorus) (b : S∞) (x : S₂) :
    periodicEnergySourceTranslate R a (𝓜 b x) =
      𝓜 (periodicEnergyEntryTranslate R a b) (periodicEnergySourceTranslate R a x) := by
  have h := measurePreserving_periodicEnergyShift R a
  apply Lp.ext
  simp only [ContinuousLinearMap.holderL_apply_apply]
  change (Lp.compMeasurePreserving _ h ((ContinuousLinearMap.mul ℝ ℝ).holder 2 b x) :
      _ → ℝ) =ᵐ[_] ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (Lp.compMeasurePreserving _ h b)
        (Lp.compMeasurePreserving _ h x) : _ → ℝ)
  filter_upwards [Lp.coeFn_compMeasurePreserving ((ContinuousLinearMap.mul ℝ ℝ).holder 2 b x) h,
    h.quasiMeasurePreserving.ae ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) b x),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (Lp.compMeasurePreserving _ h b)
      (Lp.compMeasurePreserving _ h x),
    Lp.coeFn_compMeasurePreserving b h, Lp.coeFn_compMeasurePreserving x h]
    with z h1 h2 h3 h4 h5
  rw [h1, h3, Function.comp_apply, h2, h4, h5]
  rfl

/-- Product rule for tangential derivatives of a coefficient times a field. -/
theorem tendsto_slope_holder (φ : ℝ →+ OuterTorus) {b Db : S∞} {x Dx : S₂}
    (hb : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergyEntryTranslate R (φ t) b - b))
      (𝓝[≠] 0) (𝓝 Db))
    (hx : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t) x - x))
      (𝓝[≠] 0) (𝓝 Dx)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t) (𝓜 b x) - 𝓜 b x))
      (𝓝[≠] 0) (𝓝 (𝓜 Db x + 𝓜 b Dx)) := by
  have hτ := tendsto_of_tendsto_slope hx
  have h1 := tendsto_apply_aux (((𝓜).continuous.tendsto Db).comp hb) hτ
  have h2 := ((𝓜 b).continuous.tendsto Dx).comp hx
  refine (h1.add h2).congr fun t ↦ ?_
  simp only [Function.comp_apply]
  rw [ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_sub₂, map_smul, map_sub,
    periodicEnergySourceTranslate_holder, smul_sub, smul_sub, smul_sub]
  abel

/-- The slot field with the tangential slots `T` removed. -/
@[expose] def periodicEnergyRadialPart [DecidableEq I] (T : Finset I) (σ : W) : W :=
  WithLp.toLp 2 fun m ↦ m.elim (σ none) fun k ↦ if k ∈ T then 0 else σ (some k)

/-- The slot field concentrated in the value slot. -/
@[expose] def periodicEnergyValuePart (g : S₂) : W :=
  WithLp.toLp 2 fun m ↦ m.elim g fun _ ↦ 0

omit [Fintype I] in
theorem periodicEnergyRadialPart_some [DecidableEq I] (T : Finset I) (σ : W) {k : I}
    (hk : k ∈ T) : periodicEnergyRadialPart R T σ (some k) = 0 := by
  simp [periodicEnergyRadialPart, hk]

omit [Fintype I] in
theorem periodicEnergyValuePart_some (g : S₂) (k : I) :
    periodicEnergyValuePart (I := I) R g (some k) = 0 := by
  simp [periodicEnergyValuePart]

theorem inner_periodicEnergyRadialPart [DecidableEq I] (T : Finset I) (σ y : W) :
    inner ℝ (periodicEnergyRadialPart R T σ) y = inner ℝ (σ none) (y none) +
      ∑ k, if k ∈ T then 0 else inner ℝ (σ (some k)) (y (some k)) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [periodicEnergyRadialPart, PiLp.toLp_apply, Option.elim_none, Option.elim_some]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

theorem inner_periodicEnergyValuePart (g : S₂) (y : W) :
    inner ℝ (periodicEnergyValuePart (I := I) R g) y = inner ℝ g (y none) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp [periodicEnergyValuePart]

theorem norm_periodicEnergyRadialPart_le [DecidableEq I] (T : Finset I) (σ : W) :
    ‖periodicEnergyRadialPart R T σ‖ ≤ ‖σ‖ := by
  have h : ‖periodicEnergyRadialPart R T σ‖ ^ 2 ≤ ‖σ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_option]
    simp only [periodicEnergyRadialPart, PiLp.toLp_apply, Option.elim_none, Option.elim_some]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
    · exact le_rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_periodicEnergyValuePart_le (g : S₂) :
    ‖periodicEnergyValuePart (I := I) R g‖ ≤ ‖g‖ := by
  have h : ‖periodicEnergyValuePart (I := I) R g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
    simp [periodicEnergyValuePart]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

private theorem clm_smul_apply_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (L : E →L[ℝ] F) (x : E) :
    (c • L) x = c • L x := rfl

private theorem clm_neg_apply_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    (-L) x = -L x := rfl

/-- **Tangential integration by parts for slot sources** (Section 5.5). If the tangential slots of a
slot source have tangential derivatives, the source is equal, as a functional on the energy space,
to the radial source obtained by removing these slots and subtracting their derivatives from the
value slot. The hypothesis `hV` identifies the tangential slots of energy vectors with the
tangential derivatives of their value slot. -/
theorem periodicEnergySlotSource_eq_radialization [DecidableEq I]
    (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    (hV : ∀ k ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ k t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some k))))
    (σ : W) (Dσ : I → S₂)
    (hσ : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ k t) (σ (some k)) - σ (some k))) (𝓝[≠] 0)
        (𝓝 (Dσ k))) :
    periodicEnergySlotSource d R σ = periodicEnergySlotSource d R
      (periodicEnergyRadialPart R T σ + periodicEnergyValuePart R (-∑ k ∈ T, Dσ k)) := by
  ext v
  simp only [periodicEnergySlotSource_apply, inner_add_left, inner_periodicEnergyRadialPart,
    inner_periodicEnergyValuePart]
  rw [PiLp.inner_apply, Fintype.sum_option, inner_neg_left, sum_inner]
  have hk : ∀ k ∈ T, inner ℝ (Dσ k) (v.val none) =
      -inner ℝ (σ (some k)) (v.val (some k)) := by
    intro k hk
    rw [inner_tangentialSlot_eq R (θ k) (hV k hk v) (hσ k hk), neg_neg]
  rw [Finset.sum_congr rfl hk, Finset.sum_neg_distrib, neg_neg]
  have hsplit : ∀ k : I, inner ℝ (σ (some k)) (v.val (some k)) =
      (if k ∈ T then inner ℝ (σ (some k)) (v.val (some k)) else 0) +
        (if k ∈ T then 0 else inner ℝ (σ (some k)) (v.val (some k))) := by
    intro k
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter]
  ring

/-- A tangential derivative of a slot field vanishes in every slot where the
field vanishes. -/
theorem slope_slot_eq_zero (φ : ℝ →+ OuterTorus) {s s' : W}
    (hs' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (φ t) s - s))
      (𝓝[≠] 0) (𝓝 s'))
    {m : Option I} (hm : s m = 0) : s' m = 0 := by
  have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option I ↦ S₂) m).continuous.tendsto s').comp hs'
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun t ↦ ?_)
  change (0 : S₂) = t⁻¹ • (Lp.compMeasurePreserving _
    (measurePreserving_periodicEnergyShift R (φ t)) (s m) - s m)
  rw [hm, map_zero, sub_zero, smul_zero]

theorem periodicEnergyFlux_apply (D : PeriodicEnergyCoefficients I R) (x : W) (k : Option I) :
    periodicEnergyFlux R D x k = ∑ i, 𝓜 (D i k) (x i) := by
  simp only [periodicEnergyFlux, PiLp.toLp_apply]

/-- Product rule for one slot of the flux of a coefficient array. -/
theorem tendsto_slope_flux_slot (φ : ℝ →+ OuterTorus) (D : PeriodicEnergyCoefficients I R)
    (D' : Option I → S∞) (k : Option I) {x : W} {x' : Option I → S₂}
    (hD : ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (φ t) (D i k) - D i k)) (𝓝[≠] 0) (𝓝 (D' i)))
    (hx : ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (φ t) (x i) - x i)) (𝓝[≠] 0) (𝓝 (x' i))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t)
        (periodicEnergyFlux R D x k) - periodicEnergyFlux R D x k)) (𝓝[≠] 0)
      (𝓝 (∑ i, (𝓜 (D' i) (x i) + 𝓜 (D i k) (x' i)))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Option I))
    fun i _ ↦ tendsto_slope_holder R φ (hD i) (hx i)
  refine h.congr fun t ↦ ?_
  rw [periodicEnergyFlux_apply, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

/-- **Differentiated commuted equation** (Section 5.5). If the solution, the slot source and the
coefficients have tangential derivatives along a one-parameter group of torus shifts, the derivative
of the solution solves the problem whose source is the derivative of the source minus the flux of
the coefficient derivative. -/
theorem periodicEnergyForm_slope_eq (A : PeriodicEnergyCoefficients I R)
    (φ : ℝ →+ OuterTorus) {u u' : V} {s s' : W} {A' : PeriodicEnergyCoefficients I R}
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    (hu' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (φ t) u - u))
      (𝓝[≠] 0) (𝓝 u'))
    (hs' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (φ t) s - s))
      (𝓝[≠] 0) (𝓝 s'))
    (hA' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergyCoefficientTranslate R (φ t) A - A))
      (𝓝[≠] 0) (𝓝 A')) :
    periodicEnergyForm d R A u' =
      periodicEnergySlotSource d R (s' - periodicEnergyFlux R A' u.val) := by
  ext v
  have hτ := tendsto_of_tendsto_slope hu'
  have h1 : Tendsto (fun t : ℝ ↦ periodicEnergyForm d R A
      (t⁻¹ • (periodicDirichletTranslate d R (φ t) u - u)) v) (𝓝[≠] 0)
        (𝓝 (periodicEnergyForm d R A u' v)) :=
    tendsto_apply_aux (((periodicEnergyForm d R A).continuous.tendsto u').comp hu')
      tendsto_const_nhds
  have h2 := (hs'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v.val))).add
    (tendsto_apply_aux (tendsto_apply_aux
      (((periodicEnergyForm d R).continuous.tendsto (-A')).comp hA'.neg) hτ)
      (tendsto_const_nhds (x := v)))
  have he : periodicEnergyForm d R A u' v =
      inner ℝ s' v.val + periodicEnergyForm d R (-A') u v := by
    refine tendsto_nhds_unique h1 (h2.congr fun t ↦ ?_)
    have hc : periodicEnergyForm d R A (periodicDirichletTranslate d R (φ t) u - u) v =
        inner ℝ (periodicEnergySlotTranslate R (φ t) s - s) v.val +
          periodicEnergyForm d R (A - periodicEnergyCoefficientTranslate R (φ t) A)
            (periodicDirichletTranslate d R (φ t) u) v := by
      rw [periodicEnergyForm_translate_sub_slot d R A (φ t) hu, periodicEnergySlotSource_apply,
        inner_add_left, periodicEnergyForm_eq_inner_flux]
    have hneg : -(t⁻¹ • (periodicEnergyCoefficientTranslate R (φ t) A - A)) =
        t⁻¹ • (A - periodicEnergyCoefficientTranslate R (φ t) A) := by
      rw [← smul_neg, neg_sub]
    simp only [Function.comp_apply]
    rw [hneg, map_smul, clm_smul_apply_aux, clm_smul_apply_aux, map_smul, clm_smul_apply_aux,
      hc, real_inner_smul_left]
    simp only [smul_eq_mul]
    ring
  rw [he, periodicEnergySlotSource_apply, inner_sub_left, ← periodicEnergyForm_eq_inner_flux,
    map_neg, clm_neg_apply_aux, clm_neg_apply_aux, sub_eq_add_neg]

theorem norm_periodicEnergyMul_le (a : S∞) (x : S₂) : ‖𝓜 a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le a x).trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖a‖ * ‖x‖ ≤ 1 * ‖a‖ * ‖x‖ := by gcongr
    _ = ‖a‖ * ‖x‖ := by rw [one_mul]

theorem norm_periodicDirichletEnergy_slot_le (v : V) (i : Option I) : ‖v.val i‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v.val i

/-- A tangential derivative of an energy vector differentiates every slot. -/
theorem tendsto_slope_slot (φ : ℝ →+ OuterTorus) {u u' : V}
    (hu' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (φ t) u - u))
      (𝓝[≠] 0) (𝓝 u')) (i : Option I) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (φ t) (u.val i) - u.val i))
      (𝓝[≠] 0) (𝓝 (u'.val i)) := by
  refine (((periodicEnergyProj d R i).continuous.tendsto u').comp hu').congr fun t ↦ ?_
  simp only [Function.comp_apply, map_smul, map_sub]
  rfl

/-- The commuted source of a tangential derivative after tangential
integration by parts: the radial part of the differentiated source minus the
coefficient-derivative flux, plus the value source collecting the tangential
derivatives of the tangential flux slots. The terms `A' i (some k) · ∂ₖ uᵢ`
are of top order. -/
@[expose] def periodicEnergyTangentialSource [DecidableEq I] (T : Finset I)
    (A' : PeriodicEnergyCoefficients I R) (A'' : I → Option I → S∞) (u : V) (u' : I → V)
    (s' : W) : W :=
  periodicEnergyRadialPart R T (s' - periodicEnergyFlux R A' u.val) +
    periodicEnergyValuePart R (∑ k ∈ T, ∑ i,
      (𝓜 (A'' k i) (u.val i) + 𝓜 (A' i (some k)) ((u' k).val i)))

/-- **Equation of a tangential derivative with a radial source** (Section 5.5). Without invariance
of the tangential columns, the tangential derivative of a solution with a radial source again solves
a problem with a radial source, namely `periodicEnergyTangentialSource`. Hence the step can be
reapplied wherever the next step's derivative hypotheses and, for absorption, smallness hold.
-/
theorem periodicEnergyForm_tangentialDerivative_eq [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    (hV : ∀ k ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ k t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some k))))
    {u : V} {s : W} (hs : ∀ k ∈ T, s (some k) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    {u' : I → V} (hu' : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicDirichletTranslate d R (θ k t) u - u)) (𝓝[≠] 0) (𝓝 (u' k)))
    {j : I} (hj : j ∈ T) {s' : W}
    (hs' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) s - s))
      (𝓝[≠] 0) (𝓝 s'))
    {A' : PeriodicEnergyCoefficients I R}
    (hA' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergyCoefficientTranslate R (θ j t) A - A))
      (𝓝[≠] 0) (𝓝 A'))
    {A'' : I → Option I → S∞}
    (hA'' : ∀ k ∈ T, ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (θ k t) (A' i (some k)) - A' i (some k))) (𝓝[≠] 0)
        (𝓝 (A'' k i))) :
    periodicEnergyForm d R A (u' j) =
        periodicEnergySlotSource d R (periodicEnergyTangentialSource d R T A' A'' u u' s') ∧
      ∀ k ∈ T, periodicEnergyTangentialSource d R T A' A'' u u' s' (some k) = 0 := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h1 := periodicEnergyForm_slope_eq d R A (θ j) hu (hu' j hj) hs' hA'
    have hσ : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (θ k t)
        ((s' - periodicEnergyFlux R A' u.val) (some k)) -
          (s' - periodicEnergyFlux R A' u.val) (some k))) (𝓝[≠] 0)
        (𝓝 (-∑ i, (𝓜 (A'' k i) (u.val i) + 𝓜 (A' i (some k)) ((u' k).val i)))) := by
      intro k hk
      have hz : s' (some k) = 0 := slope_slot_eq_zero R (θ j) hs' (hs k hk)
      refine (tendsto_slope_flux_slot R (θ k) A' (A'' k) (some k) (hA'' k hk)
        (tendsto_slope_slot d R (θ k) (hu' k hk))).neg.congr fun t ↦ ?_
      rw [PiLp.sub_apply, hz, zero_sub, map_neg]
      simp only [smul_sub, smul_neg]
      abel
    rw [h1, periodicEnergySlotSource_eq_radialization d R θ T hV _ _ hσ,
      Finset.sum_neg_distrib, neg_neg]
    rfl
  · change (periodicEnergyRadialPart R T _ + periodicEnergyValuePart R _ : W) (some k) = 0
    rw [PiLp.add_apply, periodicEnergyRadialPart_some R T _ hk, periodicEnergyValuePart_some,
      add_zero]

/-- **Commuted estimate for one tangential derivative** (Section 5.5; Theorem 3(i)). From the radial
paired inequality `h0` only, the tangential derivative is bounded by the differentiated source, the
coefficient-derivative flux, the second coefficient derivatives, and the top-order terms `‖A' i
(some k)‖ * ‖∂ₖ u‖` coming from the tangential columns.
-/
theorem norm_tangentialDerivative_le [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I) {C : ℝ}
    (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (σ : W), (∀ k ∈ T, σ (some k) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hV : ∀ k ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ k t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some k))))
    {u : V} {s : W} (hs : ∀ k ∈ T, s (some k) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    {u' : I → V} (hu' : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicDirichletTranslate d R (θ k t) u - u)) (𝓝[≠] 0) (𝓝 (u' k)))
    {j : I} (hj : j ∈ T) {s' : W}
    (hs' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) s - s))
      (𝓝[≠] 0) (𝓝 s'))
    {A' : PeriodicEnergyCoefficients I R}
    (hA' : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergyCoefficientTranslate R (θ j t) A - A))
      (𝓝[≠] 0) (𝓝 A'))
    {A'' : I → Option I → S∞}
    (hA'' : ∀ k ∈ T, ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (θ k t) (A' i (some k)) - A' i (some k))) (𝓝[≠] 0)
        (𝓝 (A'' k i))) :
    ‖u' j‖ ≤ C * (‖s'‖ + ‖periodicEnergyFlux R A' u.val‖ + ∑ k ∈ T, ∑ i, ‖A'' k i‖ * ‖u‖ +
      ∑ k ∈ T, ∑ i, ‖A' i (some k)‖ * ‖u' k‖) := by
  obtain ⟨he, hr⟩ := periodicEnergyForm_tangentialDerivative_eq d R A θ T hV hs hu hu' hj hs'
    hA' hA''
  refine (h0 _ _ hr he).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hg : ‖∑ k ∈ T, ∑ i, (𝓜 (A'' k i) (u.val i) + 𝓜 (A' i (some k)) ((u' k).val i))‖ ≤
      ∑ k ∈ T, ∑ i, ‖A'' k i‖ * ‖u‖ + ∑ k ∈ T, ∑ i, ‖A' i (some k)‖ * ‖u' k‖ := by
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_periodicEnergyMul_le R _ _).trans (mul_le_mul_of_nonneg_left
        (norm_periodicDirichletEnergy_slot_le d R u i) (norm_nonneg _))
    · exact (norm_periodicEnergyMul_le R _ _).trans (mul_le_mul_of_nonneg_left
        (norm_periodicDirichletEnergy_slot_le d R (u' k) i) (norm_nonneg _))
  unfold periodicEnergyTangentialSource
  calc _ ≤ ‖periodicEnergyRadialPart R T (s' - periodicEnergyFlux R A' u.val)‖ +
        ‖periodicEnergyValuePart (I := I) R (∑ k ∈ T, ∑ i,
          (𝓜 (A'' k i) (u.val i) + 𝓜 (A' i (some k)) ((u' k).val i)))‖ := norm_add_le _ _
    _ ≤ (‖s'‖ + ‖periodicEnergyFlux R A' u.val‖) + (∑ k ∈ T, ∑ i, ‖A'' k i‖ * ‖u‖ +
        ∑ k ∈ T, ∑ i, ‖A' i (some k)‖ * ‖u' k‖) :=
      add_le_add ((norm_periodicEnergyRadialPart_le R T _).trans (norm_sub_le _ _))
        ((norm_periodicEnergyValuePart_le R _).trans hg)
    _ = _ := by ring

/-- **Commuted tangential estimate with absorption** (Section 5.5, absorption of the `ε` terms;
Proposition 5.3(ii), small tangential variation of the coefficients). The coefficients need not be
invariant under the shifts in the tangential test columns. Suppose the tangential derivatives `A' j`
of the coefficients are at most `ε` in the tangential columns, and the smallness condition `C
* ε * (card (Option I) * card T) < 1` holds, where `C` is the constant of the radial paired
inequality `h0`. Then the tangential derivatives of a solution with a radial source are bounded by
the differentiated sources and the coefficient derivatives times the solution. The output equation
of `periodicEnergyForm_tangentialDerivative_eq` has the same form as the input, so the estimate can
be reapplied wherever the next step's derivative hypotheses and, for absorption, smallness hold. -/
theorem sum_norm_tangentialDerivative_le [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I) {C ε : ℝ}
    (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (σ : W), (∀ k ∈ T, σ (some k) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hV : ∀ k ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ k t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some k))))
    {u : V} {s : W} (hs : ∀ k ∈ T, s (some k) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    {u' : I → V} (hu' : ∀ k ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicDirichletTranslate d R (θ k t) u - u)) (𝓝[≠] 0) (𝓝 (u' k)))
    {s' : I → W} (hs' : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySlotTranslate R (θ j t) s - s)) (𝓝[≠] 0) (𝓝 (s' j)))
    {A' : I → PeriodicEnergyCoefficients I R} (hA' : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' j)))
    {A'' : I → I → Option I → S∞}
    (hA'' : ∀ j ∈ T, ∀ k ∈ T, ∀ i, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (θ k t) (A' j i (some k)) - A' j i (some k))) (𝓝[≠] 0)
        (𝓝 (A'' j k i)))
    (hε : ∀ j ∈ T, ∀ k ∈ T, ∀ i, ‖A' j i (some k)‖ ≤ ε)
    (hsmall : C * ε * (Fintype.card (Option I) * T.card) < 1) :
    ∑ j ∈ T, ‖u' j‖ ≤ C * (∑ j ∈ T, (‖s' j‖ + ‖periodicEnergyFlux R (A' j) u.val‖ +
        ∑ k ∈ T, ∑ i, ‖A'' j k i‖ * ‖u‖)) /
      (1 - C * ε * (Fintype.card (Option I) * T.card)) := by
  set M := ∑ k ∈ T, ‖u' k‖ with hM
  set N : ℝ := (Fintype.card (Option I) : ℝ) with hN
  set K : I → ℝ := fun j ↦ ‖s' j‖ + ‖periodicEnergyFlux R (A' j) u.val‖ +
    ∑ k ∈ T, ∑ i, ‖A'' j k i‖ * ‖u‖ with hK
  have hstep : ∀ j ∈ T, ‖u' j‖ ≤ C * K j + C * ε * N * M := by
    intro j hj
    have h1 := norm_tangentialDerivative_le d R A θ T hC h0 hV hs hu hu' hj (hs' j hj)
      (hA' j hj) (hA'' j hj)
    have h2 : ∑ k ∈ T, ∑ i, ‖A' j i (some k)‖ * ‖u' k‖ ≤ ε * N * M := by
      calc ∑ k ∈ T, ∑ i, ‖A' j i (some k)‖ * ‖u' k‖ ≤ ∑ k ∈ T, ∑ _i : Option I, ε * ‖u' k‖ :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hε j hj k hk i) (norm_nonneg _)
        _ = ε * N * M := by
          rw [hM, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    calc ‖u' j‖ ≤ C * (K j + ∑ k ∈ T, ∑ i, ‖A' j i (some k)‖ * ‖u' k‖) := h1
      _ ≤ C * (K j + ε * N * M) := by gcongr
      _ = C * K j + C * ε * N * M := by ring
  have hsum : M ≤ C * ∑ j ∈ T, K j + C * ε * (N * T.card) * M := by
    calc M ≤ ∑ j ∈ T, (C * K j + C * ε * N * M) := Finset.sum_le_sum hstep
      _ = C * ∑ j ∈ T, K j + C * ε * (N * T.card) * M := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  have hpos : 0 < 1 - C * ε * (N * T.card) := sub_pos.mpr hsmall
  rw [le_div_iff₀ hpos]
  have he : M * (1 - C * ε * (N * T.card)) = M - C * ε * (N * T.card) * M := by ring
  rw [he]
  linarith

end

end CommutedTangential

end NLW
