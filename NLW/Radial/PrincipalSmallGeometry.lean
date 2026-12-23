module

public import NLW.Radial.PrincipalSmallMul
public import NLW.Radial.PrincipalSmallPairing
public import NLW.Radial.PrincipalSmallWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flows with a density, and fields with two derivatives along them

Proposition 5.7, step 1 of the proof and Lemma 5.6. The geometry `SmallGeometry` consists of
measure-preserving flows and a density `ω`, the square root of the weight `ϖ₊` in the paper, whose
derivative along each orbit is `ω` times a bounded function. The structure does not assume that `ω`
is positive; positivity is assumed separately where it is needed. A function `f` is represented in
`L²` by `ω f`, and the derivative of `ω f` is `ω` times the derivative of `f` plus the logarithmic
derivative times `ω f`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Measure-preserving flows and a density with bounded logarithmic derivatives. -/
structure SmallGeometry (ι X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- The flows of the first-order fields. -/
  flow : ι → SmallPointFlow X μ
  /-- The square root of the weight. -/
  density : X → ℝ
  /-- The logarithmic derivatives of the density. -/
  logDeriv : ι → X → ℝ
  /-- The bound for the logarithmic derivatives. -/
  bound : ℝ
  /-- The density is measurable. -/
  measurable_density : Measurable density
  /-- The logarithmic derivatives are measurable and bounded. -/
  bounded : ∀ i, SmallBounded (logDeriv i) bound
  /-- The logarithmic derivatives are continuous along the orbits. -/
  continuous_logDeriv : ∀ i x, Continuous fun t => logDeriv i ((flow i).map t x)
  /-- The derivative of the density along the orbits. -/
  hasDerivAt_density : ∀ i x t, HasDerivAt (fun t => density ((flow i).map t x))
    (logDeriv i ((flow i).map t x) * density ((flow i).map t x)) t

/-- The flow with index `r` commutes with all the flows, and the density does not
change along it. -/
structure SmallGeometry.Central {μ : Measure X} (G : SmallGeometry ι X μ) (r : ι) : Prop where
  /-- The flows commute. -/
  comm : ∀ i s t x, (G.flow r).map s ((G.flow i).map t x) = (G.flow i).map t ((G.flow r).map s x)
  /-- The density is constant along the flow. -/
  logDeriv_eq_zero : ∀ x, G.logDeriv r x = 0
  /-- The logarithmic derivatives are constant along the flow. -/
  logDeriv_map : ∀ i t x, G.logDeriv i ((G.flow r).map t x) = G.logDeriv i x

/-- A function with its first derivatives `u i` and second derivatives `w i j`
along the flows, all square integrable with the weight. The derivatives `w i j` can
jump at countably many times on an orbit. -/
structure SmallField {μ : Measure X} (G : SmallGeometry ι X μ) (f : X → ℝ) (u : ι → X → ℝ)
    (w : ι → ι → X → ℝ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The first derivatives are measurable. -/
  measurable_first : ∀ i, Measurable (u i)
  /-- The second derivatives are measurable. -/
  measurable_second : ∀ i j, Measurable (w i j)
  /-- `u i` is the derivative of `f` along the flow `i`. -/
  first : ∀ i, (G.flow i).Deriv f (u i)
  /-- `w i j` is the derivative of `u j` along the flow `i`. -/
  second : ∀ i j, (G.flow i).Deriv (u j) (w i j)
  /-- The function has finite weighted norm. -/
  memLp : MemLp (fun x => G.density x * f x) 2 μ
  /-- The first derivatives have finite weighted norm. -/
  memLp_first : ∀ i, MemLp (fun x => G.density x * u i x) 2 μ
  /-- The second derivatives have finite weighted norm. No bound for these norms
  enters the estimates. -/
  memLp_second : ∀ i j, MemLp (fun x => G.density x * w i j x) 2 μ

/-- The coefficients of a small operator of second order: a symmetric array of
size `δ` with Lipschitz constant `δ` along the flows, and lower coefficients of
size `δ`. -/
structure SmallCoefficientField {μ : Measure X} (G : SmallGeometry ι X μ)
    (e : ι → ι → X → ℝ) (b : ι → X → ℝ) (c : X → ℝ) (δ : ℝ) : Prop where
  /-- The principal part is symmetric. -/
  array_symm : ∀ i j x, e i j x = e j i x
  /-- The principal coefficients are bounded. -/
  bounded : ∀ i j, SmallBounded (e i j) δ
  /-- The principal coefficients are Lipschitz along the flows. -/
  lip : ∀ k i j t x, |e i j ((G.flow k).map t x) - e i j x| ≤ δ * |t|
  /-- The first-order coefficients are bounded. -/
  bounded_first : ∀ i, SmallBounded (b i) δ
  /-- The zeroth-order coefficient is bounded. -/
  bounded_zeroth : SmallBounded c δ

variable {μ : Measure X} [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop]

/-- The derivatives on `L²` given by the flows and the density. -/
@[expose] noncomputable def SmallGeometry.frame (G : SmallGeometry ι X μ) :
    SmallFrame ι (Lp ℝ 2 μ) where
  flow i := (G.flow i).lpFlow
  weight i := smallMul μ (G.bounded i)

theorem SmallGeometry.norm_weight_le (G : SmallGeometry ι X μ) (hG : 0 ≤ G.bound) (i : ι) :
    ‖G.frame.weight i‖ ≤ G.bound :=
  norm_smallMul_le (G.bounded i) hG

theorem SmallGeometry.Central.frame {G : SmallGeometry ι X μ} {r : ι} (h : G.Central r) :
    G.frame.Central r where
  weight_eq_zero := by
    ext1 u
    apply Lp.ext
    filter_upwards [smallMul_ae (G.bounded r) u, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂
    change smallMul μ (G.bounded r) u x = (0 : Lp ℝ 2 μ) x
    rw [h₁, h₂, h.logDeriv_eq_zero, zero_mul]
    rfl
  comm_flow i s t u := (G.flow r).lpFlow_comm (G.flow i) (h.comm i) s t u
  comm_weight i s u := smallMul_lpFlow_comm (G.flow r) (G.bounded i) (h.logDeriv_map i) s u

/-- The derivative of a function along a flow, on the weighted representatives. -/
theorem SmallGeometry.deriv_toLp [SecondCountableTopology X] [SFinite μ]
    (G : SmallGeometry ι X μ) {i : ι} {f f' : X → ℝ} (hd : (G.flow i).Deriv f f')
    (hfm : Measurable f) (hfm' : Measurable f') (hf : MemLp (fun x => G.density x * f x) 2 μ)
    (hf' : MemLp (fun x => G.density x * f' x) 2 μ) :
    G.frame.deriv i (hf.toLp _) (hf'.toLp _) := by
  have hl := (G.bounded i).memLp_mul hf
  let g : X → ℝ := fun x => G.density x * f' x + G.logDeriv i x * (G.density x * f x)
  have hg : MemLp g 2 μ := hf'.add hl
  have hder : (G.flow i).Deriv (fun x => G.density x * f x) g := by
    intro x
    obtain ⟨hc, ⟨s, hs, hs'⟩, hi⟩ := hd x
    have hω : Continuous fun t => G.density ((G.flow i).map t x) :=
      continuous_iff_continuousAt.2 fun t => (G.hasDerivAt_density i x t).continuousAt
    refine ⟨hω.mul hc, ⟨s, hs, fun t ht => ?_⟩, fun a b => ?_⟩
    · refine ((G.hasDerivAt_density i x t).mul (hs' t ht)).congr_deriv ?_
      change _ = G.density _ * f' _ + G.logDeriv i _ * (G.density _ * f _)
      ring
    · exact ((hi a b).continuousOn_mul hω.continuousOn).add
        (((G.continuous_logDeriv i x).mul (hω.mul hc)).intervalIntegrable a b)
  have hgm : Measurable g := (G.measurable_density.mul hfm').add
    ((G.bounded i).measurable.mul (G.measurable_density.mul hfm))
  have h := hder.hasDerivAt_toLp hf hgm hg
  change HasDerivAt _ (hf'.toLp _ + smallMul μ (G.bounded i) (hf.toLp _)) 0
  rw [smallMul_toLp, ← MemLp.toLp_add]
  exact h

variable {G : SmallGeometry ι X μ} {f : X → ℝ} {u : ι → X → ℝ} {w : ι → ι → X → ℝ}

/-- The weighted representatives of a field have the corresponding derivatives. -/
theorem SmallField.jet [SecondCountableTopology X] [SFinite μ] (h : SmallField G f u w) :
    SmallJet G.frame.deriv (h.memLp.toLp _) (fun i => (h.memLp_first i).toLp _)
      (fun i j => (h.memLp_second i j).toLp _) where
  first i := G.deriv_toLp (h.first i) h.measurable (h.measurable_first i) h.memLp (h.memLp_first i)
  second i j := G.deriv_toLp (h.second i j) (h.measurable_first j) (h.measurable_second i j)
    (h.memLp_first j) (h.memLp_second i j)

variable {e : ι → ι → X → ℝ} {b : ι → X → ℝ} {c : X → ℝ} {δ : ℝ}

/-- The coefficients act on `L²` as a small operator of second order. -/
theorem SmallCoefficientField.smallCoefficients (h : SmallCoefficientField G e b c δ)
    (hδ : 0 ≤ δ) : SmallCoefficients G.frame (fun i j => smallMul μ (h.bounded i j))
      (fun i => smallMul μ (h.bounded_first i)) (smallMul μ h.bounded_zeroth) δ where
  array_symm i j := by
    congr 1
    exact funext (h.array_symm i j)
  symm i j := smallMul_symm (h.bounded i j)
  norm_principal i j := norm_smallMul_le (h.bounded i j) hδ
  lip k i j := smallLip_smallMul (G.flow k) (h.bounded i j) (h.lip k i j)
  comm_weight k i j := smallMul_comm (h.bounded i j) (G.bounded k)
  norm_first i := norm_smallMul_le (h.bounded_first i) hδ
  norm_zeroth := norm_smallMul_le h.bounded_zeroth hδ

/-- A bounded coefficient with Lipschitz constant `P` along the flows is a test
operator. -/
theorem smallMultiplier_smallMul (G : SmallGeometry ι X μ) {m : X → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hm : SmallBounded m P) (hlip : ∀ i t x, |m ((G.flow i).map t x) - m x| ≤ P * |t|) :
    SmallMultiplier G.frame (smallMul μ hm) P where
  norm_le := norm_smallMul_le hm hP
  symm := smallMul_symm hm
  lip i := smallLip_smallMul (G.flow i) hm (hlip i)

end NLW
