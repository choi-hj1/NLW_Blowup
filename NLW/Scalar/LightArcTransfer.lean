module

public import NLW.Scalar.LightCanonical
public import NLW.Scalar.LightConstant
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Transfer of absolutely continuous Minkowski null arcs

The cotangent lift of a local spacetime chart preserves the normalized Hamilton
equations almost everywhere. The physical cotangent arc is constant and its
spatial trajectory is a line in the remaining time coordinate.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "E" => ℝ × Space
local notation "D" => StrongDual ℝ E

/-- Resolve a spacetime covector into its time coefficient and its Euclidean spatial vector. -/
@[expose] noncomputable def lightCovectorComponents : D →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ ℝ (1, (0 : Space))).prod
    ((InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((compL ℝ Space E ℝ).flip (inr ℝ ℝ Space)))

/-- The time and spatial components recover the full spacetime covector. -/
theorem light_covector_apply_eq (η : D) (w : E) :
    η w = (lightCovectorComponents η).1 * w.1 +
      ⟪(lightCovectorComponents η).2, w.2⟫_ℝ := by
  have hw : w = w.1 • (1, (0 : Space)) + (0, w.2) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, smul_eq_mul]
  change w.1 * η (1, 0) + η (0, w.2) =
    η (1, 0) * w.1 + ⟪(InnerProductSpace.toDual ℝ Space).symm
      (η.comp (inr ℝ ℝ Space)), w.2⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, comp_apply, inr_apply, mul_comm w.1]

/-- Pull back the product of the scalar components minus the spatial inner product. -/
@[expose] noncomputable def lightMinkowskiFormOfComponents
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (T : V →L[ℝ] ℝ) (X : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  let B : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp T T - B.bilinearComp X X

/-- The inverse Minkowski metric on physical covectors for the signature `(+,-,-,-)`. -/
@[expose] noncomputable def lightMinkowskiForm : D →L[ℝ] D →L[ℝ] ℝ :=
  lightMinkowskiFormOfComponents
    ((fst ℝ ℝ Space).comp lightCovectorComponents)
    ((snd ℝ ℝ Space).comp lightCovectorComponents)

/-- The Minkowski form is the product of time components minus the spatial inner product. -/
theorem light_minkowski_form_apply (η ζ : D) :
    lightMinkowskiForm η ζ = (lightCovectorComponents η).1 * (lightCovectorComponents ζ).1 -
      ⟪(lightCovectorComponents η).2, (lightCovectorComponents ζ).2⟫_ℝ := rfl

/-- The physical quadratic Hamiltonian is the square of the time coefficient minus the
squared spatial norm. -/
theorem light_minkowski_form_self (η : D) :
    lightMinkowskiForm η η =
      (lightCovectorComponents η).1 ^ 2 - ‖(lightCovectorComponents η).2‖ ^ 2 := by
  rw [light_minkowski_form_apply, real_inner_self_eq_norm_sq, pow_two ((lightCovectorComponents η).1)]

/-- Evaluate the pulled-back Minkowski quadratic using the inverse-transposed chart
covector in the physical time and space coordinates. -/
theorem light_minkowski_pullback_symbol_eq (Φ : E → E) (x : E) (ξ : D) :
    lightPullbackSymbol Φ lightMinkowskiForm x ξ =
      (lightCovectorComponents (lightPhysicalCovector Φ x ξ)).1 ^ 2 -
        ‖(lightCovectorComponents (lightPhysicalCovector Φ x ξ)).2‖ ^ 2 :=
  light_minkowski_form_self (lightPhysicalCovector Φ x ξ)

/-- The fiber Hamiltonian velocity is twice the Minkowski-raised covector. -/
theorem light_minkowski_direction_eq (η : D) :
    lightQuadraticDirection lightMinkowskiForm η =
      (2 : ℝ) • ((lightCovectorComponents η).1, -(lightCovectorComponents η).2) := by
  apply (Module.bijective_dual_eval ℝ E).1
  ext ζ
  let ζ' : D := LinearMap.toContinuousLinearMap ζ
  change ζ' _ = ζ' _
  rw [apply_light_quadratic_direction, map_smul, smul_eq_mul, light_covector_apply_eq ζ',
    light_minkowski_form_apply, light_minkowski_form_apply]
  simp only [inner_neg_right, ← sub_eq_add_neg]
  rw [real_inner_comm (lightCovectorComponents ζ').2, mul_comm (lightCovectorComponents ζ').1,
    two_mul]

private theorem ac_comp_of_contDiffAt_on_image
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℝ → V} {F : V → W} {a b : ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hF : ∀ v ∈ q '' uIcc a b, ContDiffAt ℝ 1 F v) :
    AbsolutelyContinuousOnInterval (fun s ↦ F (q s)) a b := by
  have hloc : LocallyLipschitzOn (q '' uIcc a b) F := by
    intro v hv
    obtain ⟨L, U, hU, hL⟩ := (hF v hv).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hq.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hq

private theorem ac_comp_covector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → V} {ξ : ℝ → StrongDual ℝ V} {F : V → V →L[ℝ] V} {a b : ℝ}
    (hAC : AbsolutelyContinuousOnInterval (fun s ↦ (x s, ξ s)) a b)
    (hF : ∀ s ∈ uIcc a b, ContDiffAt ℝ 1 F (x s)) :
    AbsolutelyContinuousOnInterval (fun s ↦ (ξ s).comp (F (x s))) a b := by
  let q : ℝ → V × StrongDual ℝ V := fun s ↦ (x s, ξ s)
  let G : V × StrongDual ℝ V → StrongDual ℝ V := fun u ↦ u.2.comp (F u.1)
  have hG : ∀ u ∈ q '' uIcc a b, ContDiffAt ℝ 1 G u := by
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : ContDiffAt ℝ 1 (fun u : V × StrongDual ℝ V ↦ F u.1) (q s) :=
      (hF s hs).comp (q s) (fst ℝ V (StrongDual ℝ V)).contDiff.contDiffAt
    have h₂ : ContDiffAt ℝ 1 (snd ℝ V (StrongDual ℝ V)) (q s) :=
      (snd ℝ V (StrongDual ℝ V)).contDiff.contDiffAt
    exact h₂.clm_comp h₁
  exact ac_comp_of_contDiffAt_on_image (q := q) (F := G) hAC hG

private theorem light_chart_inverse_derivative
    (Φ : OpenPartialHomeomorph E E) {x : E} (hx : x ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ x) {B : E →L[ℝ] E}
    (hB : HasFDerivAt Φ.symm B (Φ x)) :
    IsUnit (fderiv ℝ Φ x) ∧ Ring.inverse (fderiv ℝ Φ x) = B := by
  have hleft : (fun z ↦ Φ.symm (Φ z)) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 x, z ∈ Φ.source from Φ.open_source.mem_nhds hx)
      fun _ hz ↦ Φ.left_inv hz
  have hright : (fun z ↦ Φ (Φ.symm z)) =ᶠ[𝓝 (Φ x)] id :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 (Φ x), z ∈ Φ.target from
      Φ.open_target.mem_nhds (Φ.map_source hx)) fun _ hz ↦ Φ.right_inv hz
  have hc : B * fderiv ℝ Φ x = 1 :=
    ((hB.comp x hΦ.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id x)
  have hd : fderiv ℝ Φ x * B = 1 := by
    have hf : HasFDerivAt Φ (fderiv ℝ Φ x) (Φ.symm (Φ x)) := by
      rw [Φ.left_inv hx]
      exact hΦ.hasFDerivAt
    exact ((hf.comp (Φ x) hB).congr_of_eventuallyEq hright.symm).unique (hasFDerivAt_id (Φ x))
  let u : (E →L[ℝ] E)ˣ := ⟨fderiv ℝ Φ x, B, hd, hc⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

/-- An absolutely continuous normalized chart arc for the pulled-back Minkowski quadratic
satisfies the physical Hamilton equations almost everywhere. Its base and covector remain
absolutely continuous. Here `A` is the specified derivative of the inverse chart on its
open target and `factor` is the common Hamiltonian multiplier. -/
theorem light_minkowski_arc_transfer
    (Φ : OpenPartialHomeomorph E E) (A : E → E →L[ℝ] E)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hA : ContDiffOn ℝ 1 A Φ.target)
    (hInv : ∀ y ∈ Φ.target, HasFDerivAt Φ.symm (A y) y)
    {a b : ℝ} {x v : ℝ → E} {ξ p : ℝ → D} {factor : ℝ → ℝ}
    (hchart : MapsTo x (uIcc a b) Φ.source)
    (hAC : AbsolutelyContinuousOnInterval (fun s ↦ (x s, ξ s)) a b)
    (hHam : ∀ᵐ s ∂volume, s ∈ uIcc a b →
      HasDerivAt x (v s) s ∧ HasDerivAt ξ (p s) s ∧
      (∀ ζ : D, ζ (v s) = factor s *
        fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x s)) (ξ s) ζ) ∧
      (∀ w : E, p s w = -(factor s *
        fderiv ℝ (fun y ↦ lightPullbackSymbol Φ lightMinkowskiForm y (ξ s)) (x s) w))) :
    let z := fun s ↦ Φ (x s)
    let η := fun s ↦ lightPhysicalCovector Φ (x s) (ξ s)
    AbsolutelyContinuousOnInterval z a b ∧ AbsolutelyContinuousOnInterval η a b ∧
      ∀ᵐ s ∂volume, s ∈ uIcc a b →
        HasDerivAt z ((2 * factor s) •
          ((lightCovectorComponents (η s)).1, -(lightCovectorComponents (η s)).2)) s ∧
        HasDerivAt η 0 s := by
  intro z η
  have hΦat (s : ℝ) (hs : s ∈ uIcc a b) : ContDiffAt ℝ 2 Φ (x s) :=
    hΦ.contDiffAt (Φ.open_source.mem_nhds (hchart hs))
  have hinv (s : ℝ) (hs : s ∈ uIcc a b) :
      IsUnit (fderiv ℝ Φ (x s)) ∧ Ring.inverse (fderiv ℝ Φ (x s)) = A (Φ (x s)) :=
    light_chart_inverse_derivative Φ (hchart hs)
      ((hΦat s hs).differentiableAt (by decide)) (hInv _ (Φ.map_source (hchart hs)))
  have hxAC : AbsolutelyContinuousOnInterval x a b :=
    (fst ℝ E D).lipschitzWith.comp_absolutelyContinuousOnInterval
      (g := fun s ↦ (x s, ξ s)) hAC
  refine ⟨ac_comp_of_contDiffAt_on_image hxAC ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hΦat s hs).of_le (by decide)
  · have hAcomp (s : ℝ) (hs : s ∈ uIcc a b) : ContDiffAt ℝ 1 (fun q ↦ A (Φ q)) (x s) := by
      have hAa : ContDiffAt ℝ 1 A (Φ (x s)) :=
        hA.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source (hchart hs)))
      have hΦa : ContDiffAt ℝ 1 Φ (x s) := (hΦat s hs).of_le (by decide)
      exact hAa.comp _ hΦa
    have hac := ac_comp_covector hAC hAcomp
    apply hac.congr
    intro s hs
    change (ξ s).comp (A (Φ (x s))) =
      (ξ s).comp (Ring.inverse (fderiv ℝ Φ (x s)))
    rw [(hinv s hs).2]
  · filter_upwards [hHam] with s hs hmem
    obtain ⟨hx, hξ, hv, hp⟩ := hs hmem
    have hunit := (hinv s hmem).1
    have hreg := hΦat s hmem
    have hz := hasDerivAt_light_physical_position lightMinkowskiForm
      (hreg.differentiableAt (by decide)) hunit hx hv
    rw [light_minkowski_direction_eq, smul_smul, mul_comm (factor s) 2] at hz
    exact ⟨hz, hasDerivAt_light_physical_covector_zero lightMinkowskiForm hreg hunit hx hξ hv hp⟩

/-- A nonzero null chart covector gives a constant physical covector of the form
`τ (dt + e · dx)` and a unit-speed spatial line in remaining physical time `T = -t`.
Nullity at the initial endpoint propagates along the entire arc. -/
theorem light_minkowski_null_arc_eq_line
    (Φ : OpenPartialHomeomorph E E) (A : E → E →L[ℝ] E)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hA : ContDiffOn ℝ 1 A Φ.target)
    (hInv : ∀ y ∈ Φ.target, HasFDerivAt Φ.symm (A y) y)
    {a b : ℝ} {x v : ℝ → E} {ξ p : ℝ → D} {factor : ℝ → ℝ}
    (hab : a ≠ b) (hchart : MapsTo x (uIcc a b) Φ.source)
    (hAC : AbsolutelyContinuousOnInterval (fun s ↦ (x s, ξ s)) a b)
    (hHam : ∀ᵐ s ∂volume, s ∈ uIcc a b →
      HasDerivAt x (v s) s ∧ HasDerivAt ξ (p s) s ∧
      (∀ ζ : D, ζ (v s) = factor s *
        fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x s)) (ξ s) ζ) ∧
      (∀ w : E, p s w = -(factor s *
        fderiv ℝ (fun y ↦ lightPullbackSymbol Φ lightMinkowskiForm y (ξ s)) (x s) w)))
    (hξ : ξ a ≠ 0) (hnull : lightPullbackSymbol Φ lightMinkowskiForm (x a) (ξ a) = 0) :
    let z := fun s ↦ Φ (x s)
    let η := fun s ↦ lightPhysicalCovector Φ (x s) (ξ s)
    ∃ e : Space, ‖e‖ = 1 ∧
      (lightCovectorComponents (η a)).1 ≠ 0 ∧ EqOn η (fun _ ↦ η a) (uIcc a b) ∧
      (∀ s ∈ uIcc a b, ∀ w : E, η s w =
        (lightCovectorComponents (η a)).1 * (w.1 + ⟪e, w.2⟫_ℝ)) ∧
      ∀ r ∈ uIcc a b, ∀ s ∈ uIcc a b,
        (z s).2 = (z r).2 + ((z r).1 - (z s).1) • e := by
  intro z η
  obtain ⟨hzAC, hηAC, hphys⟩ :=
    light_minkowski_arc_transfer Φ A hΦ hA hInv hchart hAC hHam
  let π := fun s ↦ lightCovectorComponents (η s)
  have hπAC : AbsolutelyContinuousOnInterval π a b :=
    lightCovectorComponents.lipschitzWith.comp_absolutelyContinuousOnInterval hηAC
  have hzero : ∀ᵐ s ∂volume, s ∈ uIcc a b → HasDerivAt η 0 s := by
    filter_upwards [hphys] with s hs hm
    exact (hs hm).2
  obtain ⟨η₀, hη₀⟩ := hηAC.const_of_ae_hasDerivAt_zero hzero
  have hconst : EqOn η (fun _ ↦ η a) (uIcc a b) :=
    fun s hs ↦ (hη₀ s hs).trans (hη₀ a left_mem_uIcc).symm
  have hn : (π a).1 ^ 2 = ‖(π a).2‖ ^ 2 := by
    rw [light_minkowski_pullback_symbol_eq, sub_eq_zero] at hnull
    exact hnull
  have hτ : (π a).1 ≠ 0 := by
    intro ht
    have hspace : (π a).2 = 0 := by
      rw [ht, zero_pow (by decide : (2 : ℕ) ≠ 0), eq_comm, pow_eq_zero_iff (by decide),
        norm_eq_zero] at hn
      exact hn
    have hη : η a = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      rw [light_covector_apply_eq, show (lightCovectorComponents (η a)).1 = 0 from ht,
        show (lightCovectorComponents (η a)).2 = 0 from hspace, zero_mul, inner_zero_left,
        zero_add, zero_apply]
    have hxa := hchart (left_mem_uIcc (a := a) (b := b))
    have hd := (hΦ.contDiffAt (Φ.open_source.mem_nhds hxa)).differentiableAt (by decide)
    have hunit := (light_chart_inverse_derivative Φ hxa hd (hInv _ (Φ.map_source hxa))).1
    apply hξ
    apply ContinuousLinearMap.ext
    intro w
    rw [← light_physical_covector_apply_fderiv hunit (ξ a) w]
    change η a _ = _
    rw [hη, zero_apply, zero_apply]
  have hπzero : ∀ᵐ s ∂volume, s ∈ uIcc a b → HasDerivAt π 0 s := by
    filter_upwards [hzero] with s hs hm
    have hd := lightCovectorComponents.hasFDerivAt.comp_hasDerivAt s (hs hm)
    rw [map_zero] at hd
    exact hd
  have hπnull : ∀ᵐ s ∂volume, s ∈ uIcc a b → (π s).1 ^ 2 = ‖(π s).2‖ ^ 2 := by
    filter_upwards with s hs
    simpa only [π, hconst hs] using hn
  have hvel : ∀ᵐ s ∂volume, s ∈ uIcc a b →
      HasDerivAt z ((2 * factor s) • ((π s).1, -(π s).2)) s := by
    filter_upwards [hphys] with s hs hm
    exact (hs hm).1
  obtain ⟨e, he, hπ, hline⟩ := physical_null_arc_eq_line hab hzAC hπAC hτ hπzero hπnull hvel
  refine ⟨e, he, hτ, hconst, ?_, hline⟩
  intro s hs w
  rw [light_covector_apply_eq, show lightCovectorComponents (η s) = π s by rfl, hπ hs]
  change (π a).1 * w.1 + ⟪(π a).1 • e, w.2⟫_ℝ = (π a).1 * (w.1 + ⟪e, w.2⟫_ℝ)
  rw [real_inner_smul_left, mul_add]

end NLW
