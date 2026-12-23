module

public import NLW.Scalar.LiftedStationary
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Abel

/-! # Stationarity of two lifted controlled fields

Each sign has its own measurable control and its own graph measure. The sum
of their stationary pairings follows from the global identity at height zero
and the separate identities for the height corrections.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

section Control

variable {X : Type*} [MeasurableSpace X]

/-- Extend a scalar control to the graph coordinates by forgetting the height. -/
@[expose] def extendGraphControl (v : X → ℝ) (y : X × ℝ) : ℝ := v y.1

/-- A measurable control stays measurable after extending it to the graph coordinates. -/
theorem measurable_extendGraphControl {v : X → ℝ} (hv : Measurable v) :
    Measurable (extendGraphControl v) :=
  hv.comp measurable_fst

/-- Membership in a measurable state–control graph passes to the graph measure. -/
theorem ae_map_mem_of_extendGraphControl
    {μ : Measure X} {z : X → ℝ} {v : X → ℝ} {S : Set ((X × ℝ) × ℝ)}
    (hz : Measurable z) (hv : Measurable v) (hS : MeasurableSet S)
    (hmem : ∀ᵐ x ∂μ, ((x, z x), v x) ∈ S) :
    ∀ᵐ y ∂μ.map (fun x ↦ (x, z x)), (y, extendGraphControl v y) ∈ S := by
  exact (ae_map_iff (measurable_id.prodMk hz).aemeasurable
    (hS.preimage (measurable_id.prodMk (measurable_extendGraphControl hv)))).2 hmem

end Control

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous observables of a graph state and its extended control are integrable
when the source measure is finite and concentrated on a compact set and the control
lies almost everywhere in a bounded interval. -/
theorem integrable_map_extendGraphControl
    {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {z v : E → ℝ}
    {a b : ℝ} {H : (E × ℝ) × ℝ → G}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hz : Continuous z) (hv : Measurable v) (hvbound : ∀ᵐ x ∂μ, v x ∈ Icc a b)
    (hH : Continuous H) :
    Integrable (fun y ↦ H (y, extendGraphControl v y)) (μ.map (fun x ↦ (x, z x))) := by
  have hL : Continuous (fun x : E ↦ (x, z x)) := continuous_id.prodMk hz
  have hmeas : AEStronglyMeasurable (fun y ↦ H (y, extendGraphControl v y))
      (μ.map (fun x ↦ (x, z x))) := (hH.measurable.comp
    (measurable_id.prodMk (measurable_extendGraphControl hv))).aestronglyMeasurable
  apply (integrable_map_measure hmeas hL.measurable.aemeasurable).2
  have hcompact := (hK.image hL).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hH.continuousOn
  refine (integrable_const C).mono'
    (hH.measurable.comp (hL.measurable.prodMk hv)).aestronglyMeasurable ?_
  filter_upwards [hμ, hvbound] with x hx hxb
  exact hC ((x, z x), v x) ⟨mem_image_of_mem _ hx, hxb⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integrable_stationaryIntegrand_of_compact
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {R : ℝ}
    {Z : E → E} {q f : E → ℝ} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hf : ContDiff ℝ 1 f) : Integrable (stationaryIntegrand Z q f) μ := by
  have hp : Continuous (fun p : E × (E × ℝ) ↦
      fderiv ℝ f p.1 p.2.1 + p.2.2 * f p.1) :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).add
      ((continuous_snd.comp continuous_snd).mul (hf.continuous.comp continuous_fst))
  have hcompact := hK.prod (isCompact_closedBall (0 : E × ℝ) R)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hp.continuousOn
  refine (integrable_const C).mono'
    (hp.measurable.comp (measurable_id.prodMk (hZ.prodMk hq))).aestronglyMeasurable ?_
  filter_upwards [hμ, hR] with x hx hr
  exact hC (x, Z x, q x) ⟨hx, mem_closedBall_zero_iff.mpr hr⟩

/-- The two graph measures contribute one stationary pairing each. Their directions and
rates can be different at a common graph state. The global source pairing handles the
zero-height test, and the separate source pairings handle the two height corrections. -/
theorem integral_stationaryIntegrand_signLift_pair_add_eq_zero
    {n : ℕ∞ω} (hn : 1 ≤ n)
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {K : Set E} {R : ℝ} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {k : E → ℝ} {g : ℝ → ℝ} {W : Bool → E × ℝ → E × ℝ} {Q : Bool → E × ℝ → ℝ}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R)
    (hk : ContDiff ℝ n k) (hg : ContDiff ℝ n g) (hzero : ∀ t ≤ 0, g t = 0)
    (hW : ∀ s, Measurable (W s)) (hQ : ∀ s, Measurable (Q s))
    (hpair : ∀ s : Bool, ∀ᵐ x ∂μ s,
      W s (signLift id k g (if s then 1 else -1) x) =
        fderiv ℝ (signLift id k g (if s then 1 else -1)) x (Z s x) ∧
      Q s (signLift id k g (if s then 1 else -1) x) = q s x)
    (hglobal : ∀ a : E → ℝ, ContDiff ℝ n a →
      (∫ x, stationaryIntegrand (Z true) (q true) a x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) a x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (a : E → ℝ), ContDiff ℝ n a → tsupport a ⊆ {x | 0 < k x} →
      (∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s) = 0)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ n f) :
    (∫ y, stationaryIntegrand (W true) (Q true) f y ∂(μ true).map (signLift id k g 1)) +
    (∫ y, stationaryIntegrand (W false) (Q false) f y ∂(μ false).map (signLift id k g (-1))) =
      0 := by
  let L (s : Bool) := signLift id k g (if s then 1 else -1)
  let a (x : E) := f (x, 0)
  have ha : ContDiff ℝ n a := hf.comp (contDiff_id.prodMk contDiff_const)
  have hcopy (s : Bool) :
      (∫ y, stationaryIntegrand (W s) (Q s) f y ∂(μ s).map (L s)) =
        ∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s := by
    have hL : ContDiff ℝ n (L s) := contDiff_signLift _ contDiff_id hk hg
    have hfL : ContDiff ℝ 1 (f ∘ L s) := (hf.comp hL).of_le hn
    have ha₁ := ha.of_le hn
    rw [integral_stationaryIntegrand_map (hL.of_le hn) (hf.of_le hn)
      (hW s) (hQ s) (hpair s)]
    apply sub_eq_zero.mp
    rw [← integral_sub
      (integrable_stationaryIntegrand_of_compact hK (hμ s) (hZ s) (hq s) (hR s) hfL)
      (integrable_stationaryIntegrand_of_compact hK (hμ s) (hZ s) (hq s) (hR s) ha₁)]
    calc
      _ = ∫ x, stationaryIntegrand (Z s) (q s) (fun y ↦ f (L s y) - a y) x ∂μ s := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x ↦ ?_
        change stationaryIntegrand (Z s) (q s) (f ∘ L s) x -
          stationaryIntegrand (Z s) (q s) a x =
          stationaryIntegrand (Z s) (q s) (fun y ↦ (f ∘ L s) y - a y) x
        simp only [stationaryIntegrand, fderiv_fun_sub (hfL.differentiable one_ne_zero x)
          (ha₁.differentiable one_ne_zero x), mul_sub]
        change fderiv ℝ (f ∘ L s) x (Z s x) + q s x * f (L s x) -
          (fderiv ℝ a x (Z s x) + q s x * a x) =
          fderiv ℝ (f ∘ L s) x (Z s x) - fderiv ℝ a x (Z s x) +
            (q s x * f (L s x) - q s x * a x)
        abel
      _ = 0 := integral_signLift_correction_eq_zero hn _ hK (hμ s) (hZ s) (hq s) (hR s)
        contDiff_id hk hg hzero hf (hsep s)
  change (∫ y, stationaryIntegrand (W true) (Q true) f y ∂(μ true).map (L true)) +
    (∫ y, stationaryIntegrand (W false) (Q false) f y ∂(μ false).map (L false)) = 0
  rw [hcopy true, hcopy false]
  exact hglobal a ha

omit [FiniteDimensional ℝ E] in
/-- The stationary integrand of a controlled field is integrable on the graph
measure for every (C^1) test. -/
theorem integrable_stationaryIntegrand_map_extendGraphControl
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {z v : E → ℝ}
    {a b : ℝ} {A : (E × ℝ) → ℝ →ᵃ[ℝ] ((E × ℝ) × ℝ)} {f : E × ℝ → ℝ}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hz : Continuous z) (hv : Measurable v) (hvbound : ∀ᵐ x ∂μ, v x ∈ Icc a b)
    (hA : Continuous (fun p : (E × ℝ) × ℝ ↦ A p.1 p.2)) (hf : ContDiff ℝ 1 f) :
    Integrable (stationaryIntegrand
      (fun y ↦ (A y (extendGraphControl v y)).1)
      (fun y ↦ (A y (extendGraphControl v y)).2) f) (μ.map (fun x ↦ (x, z x))) := by
  have hc : Continuous (fun p : (E × ℝ) × ℝ ↦
      fderiv ℝ f p.1 (A p.1 p.2).1 + (A p.1 p.2).2 * f p.1) :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hA.fst).add
      (hA.snd.mul (hf.continuous.comp continuous_fst))
  exact integrable_map_extendGraphControl hK hμ hz hv hvbound hc

/-- A common continuous family of affine velocity–rate maps gives a separate lifted
field from each original control. The sum of their pairings against the two graph
measures vanishes for every test with the regularity of the source identities. -/
theorem integral_stationaryIntegrand_signLift_control_add_eq_zero
    {n : ℕ∞ω} (hn : 1 ≤ n)
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {K : Set E} {a b : ℝ} {Z : Bool → E → E} {q v : Bool → E → ℝ}
    {k : E → ℝ} {g : ℝ → ℝ} {A : (E × ℝ) → ℝ →ᵃ[ℝ] ((E × ℝ) × ℝ)}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hv : ∀ s, Measurable (v s)) (hvbound : ∀ s, ∀ᵐ x ∂μ s, v s x ∈ Icc a b)
    (hk : ContDiff ℝ n k) (hg : ContDiff ℝ n g) (hzero : ∀ t ≤ 0, g t = 0)
    (hA : Continuous (fun p : (E × ℝ) × ℝ ↦ A p.1 p.2))
    (hpair : ∀ s : Bool, ∀ᵐ x ∂μ s,
      A (signLift id k g (if s then 1 else -1) x) (v s x) =
        (fderiv ℝ (signLift id k g (if s then 1 else -1)) x (Z s x), q s x))
    (hglobal : ∀ d : E → ℝ, ContDiff ℝ n d →
      (∫ x, stationaryIntegrand (Z true) (q true) d x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) d x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (d : E → ℝ), ContDiff ℝ n d → tsupport d ⊆ {x | 0 < k x} →
      (∫ x, stationaryIntegrand (Z s) (q s) d x ∂μ s) = 0)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ n f) :
    let P (s : Bool) (y : E × ℝ) := A y (extendGraphControl (v s) y)
    (∫ y, stationaryIntegrand (fun z ↦ (P true z).1) (fun z ↦ (P true z).2) f y
      ∂(μ true).map (signLift id k g 1)) +
    (∫ y, stationaryIntegrand (fun z ↦ (P false z).1) (fun z ↦ (P false z).2) f y
      ∂(μ false).map (signLift id k g (-1))) = 0 := by
  intro P
  let L (s : Bool) := signLift id k g (if s then 1 else -1)
  have hL (s : Bool) : ContDiff ℝ n (L s) := contDiff_signLift _ contDiff_id hk hg
  have hP (s : Bool) : Measurable (P s) :=
    hA.measurable.comp (measurable_id.prodMk (measurable_extendGraphControl (hv s)))
  have hbound (s : Bool) : ∃ R : ℝ, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R := by
    have hcompact := (hK.image (hL s).continuous).prod (isCompact_Icc (a := a) (b := b))
    have hc : Continuous (fun p : (E × ℝ) × ℝ ↦ ((A p.1 p.2).1.1, (A p.1 p.2).2)) :=
      hA.fst.fst.prodMk hA.snd
    obtain ⟨R, hR⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨R, ?_⟩
    filter_upwards [hμ s, hvbound s, hpair s] with x hx hvx hpx
    have hfst : (fderiv ℝ (L s) x (Z s x)).1 = Z s x := by
      rw [fderiv_signLift_apply _ differentiableAt_id
        ((hk.of_le hn).differentiable one_ne_zero x)
        ((hg.of_le hn).differentiable one_ne_zero (k x)), fderiv_id]
      rfl
    have hRx := hR (L s x, v s x) ⟨mem_image_of_mem _ hx, hvx⟩
    change ‖((A (L s x) (v s x)).1.1, (A (L s x) (v s x)).2)‖ ≤ R at hRx
    change A (L s x) (v s x) = _ at hpx
    rw [hpx] at hRx
    change ‖((fderiv ℝ (L s) x (Z s x)).1, q s x)‖ ≤ R at hRx
    rwa [hfst] at hRx
  obtain ⟨Rt, ht⟩ := hbound true
  obtain ⟨Rf, hf'⟩ := hbound false
  have hR (s : Bool) : ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ max Rt Rf := by
    cases s
    · exact hf'.mono fun _ hx ↦ hx.trans (le_max_right _ _)
    · exact ht.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  refine integral_stationaryIntegrand_signLift_pair_add_eq_zero hn hK hμ hZ hq hR hk hg
    hzero (fun s ↦ (hP s).fst) (fun s ↦ (hP s).snd) ?_ hglobal hsep hf
  intro s
  exact (hpair s).mono fun x hx ↦ ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

end NLW
