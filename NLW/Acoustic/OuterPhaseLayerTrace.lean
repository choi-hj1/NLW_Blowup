module

public import NLW.Acoustic.OuterPhaseLayerChain
public import NLW.Acoustic.OuterChartDataLayerField
import NLW.Acoustic.SeedTaperSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer potential as a function of the layer variable

Section 4.2, (4.10), (4.11). The potential of the layer is `ε⁴ h`, where `h` is a function of `ρ =
(κ - 1) / ε²`, of the chart position and of the angles. Its restriction to the graphs is `R̂₀ H`,
with `R̂₀` of (4.11), `R̂₀ (1 + ε w)` is the velocity of the layer and `H = C.pot w`. The
restriction of `∂_ρ h` is `-R̂₀ (1 + ε w) / 2`, and `2 ∂_ρ² h` is `R̂₀ / (Γ + R̂₀)` up to terms of
order `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

namespace SeedTaperGraph

variable (g : SeedTaperGraph C) (w : K → Lift → ℝ)

/-- The trace `R̂₀ H` of the function `h` of the layer. -/
@[expose] def outerPhaseLayerValue (_ : SeedTaperGraph C) (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  C.root k q * C.pot w k q

/-- The trace `-R̂₀ (1 + ε w) / 2` of the derivative of `h` in the layer variable. -/
@[expose] def outerPhaseLayerSlope (_ : SeedTaperGraph C) (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  -(1 / 2) * (C.root k q * A.one w k q)

/-- The function `h` in chart coordinates, `ε⁴ h` being the layer potential. -/
@[expose] def outerPhaseLayerLift : K → Lift → ℝ := A.chartLift g.rise (g.outerPhaseLayerValue w)

/-- The function `h` of the layer variable, the scaled position and the angles. -/
@[expose] def outerPhaseLayerFun (k : K) (x : ℝ × Tan) : ℝ :=
  g.outerPhaseLayerLift w k (outerPhaseLayerPoint (A.eps (A.base k)) x)

variable {g w} (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hw : A.Good w)

include hd in
theorem outerPhaseLayer_rise_neg (k : K) (q : Lift) (hq : q ∈ A.dom k) :
    seedTaperDir seedTaperNull g.rise k q < 0 := by
  rw [g.speed_eq k q hq]
  linarith only [hd k q hq]

include hw

theorem outerPhaseLayerValue_good : A.Good (g.outerPhaseLayerValue w) :=
  C.root_good.mul (SeedTaperCoeff.pot_good hw)

theorem outerPhaseLayerSlope_good : A.Good (g.outerPhaseLayerSlope w) :=
  (SeedTaperAtlas.Good.const A (-(1 / 2))).mul (C.root_good.mul hw.one)

/-- The derivative of the trace along the radius. -/
theorem outerPhaseLayerValue_radial {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir seedTaperNull (g.outerPhaseLayerValue w) k q =
      C.root k q * (1 / 2 * (1 + A.eps (A.base k) * C.speed k q) * A.one w k q) :=
  ((((SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good).mul hw.one).reg).dir_radial_root_mul_tail
    C.gap_prop hq

/-- The derivative of the slope along the radius. -/
theorem outerPhaseLayerSlope_radial {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir seedTaperNull (g.outerPhaseLayerSlope w) k q =
      -(1 / 2) * (C.root k q * (C.rate k q * A.one w k q +
        A.eps (A.base k) * seedTaperDir seedTaperNull w k q)) := by
  have h₁ := seedTaperDir_const_mul (C.root_good.mul hw.one).reg (fun _ ↦ -(1 / 2)) seedTaperNull hq
  have h₂ := seedTaperDir_mul C.root_good.reg hw.one.reg seedTaperNull hq
  have h₃ : seedTaperDir seedTaperNull C.root k q = C.root k q * C.rate k q := C.gap_prop.dir_radial_root hq
  have h₄ : seedTaperDir seedTaperNull (A.one w) k q = A.eps (A.base k) * seedTaperDir seedTaperNull w k q := by
    have h₅ := seedTaperDir_add (SeedTaperAtlas.Good.const A 1).reg ((SeedTaperAtlas.Good.eps A).mul hw).reg
      seedTaperNull hq
    have h₆ := seedTaperDir_const_mul hw.reg (fun k ↦ A.eps (A.base k)) seedTaperNull hq
    refine h₅.trans ?_
    rw [seedTaperDir_const (fun _ : K ↦ (1 : ℝ)), h₆, zero_add]
  refine h₁.trans ?_
  rw [h₂, h₃, h₄]
  ring

include hd

/-- The function `h` is smooth near the graphs. -/
theorem contDiffAt_outerPhaseLayerLift {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    ContDiffAt ℝ ∞ (g.outerPhaseLayerLift w k) (seedTaperGraphMap (g.rise k) q) := by
  have hB := g.rise_good.reg
  have hneg := outerPhaseLayer_rise_neg (g := g) hd
  obtain ⟨H, hH, hHq, hinv⟩ := exists_seedTaperGraphMap_inverse (hB.contDiffAt hq) (hneg k q hq).ne
  have hnear : ∀ᶠ p in 𝓝 (seedTaperGraphMap (g.rise k) q), H p ∈ A.dom k :=
    hH.continuousAt.eventually ((A.isOpen_dom k).mem_nhds (by rw [hHq]; exact hq))
  have h₁ : g.outerPhaseLayerLift w k =ᶠ[𝓝 (seedTaperGraphMap (g.rise k) q)] g.outerPhaseLayerValue w k ∘ H := by
    filter_upwards [hnear, hinv] with p h₃ h₄
    have h₅ := SeedTaperAtlas.chartLift_graph (S := g.outerPhaseLayerValue w) hB hneg h₃
    rw [h₄] at h₅
    exact h₅
  have h₂ : ContDiffAt ℝ ∞ (g.outerPhaseLayerValue w k) (H (seedTaperGraphMap (g.rise k) q)) := by
    rw [hHq]
    exact (outerPhaseLayerValue_good (g := g) hw).reg.contDiffAt hq
  exact (h₂.comp _ hH).congr_of_eventuallyEq h₁

omit hw in
/-- The trace of `h`. -/
theorem outerPhaseLayerLift_trace {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    g.outerPhaseLayerValue w k =ᶠ[𝓝 q] g.outerPhaseLayerLift w k ∘ seedTaperGraphMap (g.rise k) := by
  filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
  exact (SeedTaperAtlas.chartLift_graph (S := g.outerPhaseLayerValue w) g.rise_good.reg
    (outerPhaseLayer_rise_neg (g := g) hd) hp).symm

/-- The trace of the derivative of `h` in the layer variable. -/
theorem outerPhaseLayerLift_slope {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    g.outerPhaseLayerSlope w k =ᶠ[𝓝 q]
      (fun p ↦ fderiv ℝ (g.outerPhaseLayerLift w k) p seedTaperNull) ∘ seedTaperGraphMap (g.rise k) := by
  filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
  have h₁ := seedTaper_fderiv_comp_graph_radial (g.rise_good.reg.differentiableAt hp)
    ((contDiffAt_outerPhaseLayerLift (g := g) hd hw hp).differentiableAt (by simp))
      (outerPhaseLayerLift_trace (g := g) hd hp)
  have h₂ := outerPhaseLayerValue_radial (g := g) hw hp
  have h₃ := g.speed_eq k p hp
  have hne : 1 + A.eps (A.base k) * C.speed k p ≠ 0 := by
    have := hd k p hp
    exact (by linarith only [this] : (0 : ℝ) < 1 + A.eps (A.base k) * C.speed k p).ne'
  change fderiv ℝ (g.outerPhaseLayerValue w k) p seedTaperNull = _ at h₂
  change fderiv ℝ (g.rise k) p seedTaperNull = _ at h₃
  change fderiv ℝ (g.outerPhaseLayerValue w k) p seedTaperNull =
    fderiv ℝ (g.rise k) p seedTaperNull * fderiv ℝ (g.outerPhaseLayerLift w k) _ seedTaperNull at h₁
  rw [h₂, h₃] at h₁
  change -(1 / 2) * (C.root k p * A.one w k p) =
    fderiv ℝ (g.outerPhaseLayerLift w k) (seedTaperGraphMap (g.rise k) p) seedTaperNull
  apply mul_left_cancel₀ hne
  linarith only [h₁]

/-- (4.11): twice the quotient of the radial derivatives of the slope and of the graph is `R̂₀ / (Γ
+ R̂₀)` up to a term of order `ε`, which is displayed. -/
theorem outerPhaseLayer_quotient {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    2 * (fderiv ℝ (g.outerPhaseLayerSlope w k) q seedTaperNull / fderiv ℝ (g.rise k) q seedTaperNull) =
      C.root k q * C.rate k q + (1 + A.eps (A.base k) * C.speed k q)⁻¹ * (A.eps (A.base k) *
        (C.root k q * (C.rate k q * (w k q - C.speed k q) + seedTaperDir seedTaperNull w k q))) := by
  have h₁ := outerPhaseLayerSlope_radial (g := g) hw hq
  have h₂ := g.speed_eq k q hq
  have hne : 1 + A.eps (A.base k) * C.speed k q ≠ 0 := by
    have := hd k q hq
    exact (by linarith only [this] : (0 : ℝ) < 1 + A.eps (A.base k) * C.speed k q).ne'
  change fderiv ℝ (g.outerPhaseLayerSlope w k) q seedTaperNull = _ at h₁
  change fderiv ℝ (g.rise k) q seedTaperNull = _ at h₂
  rw [h₁, h₂, SeedTaperAtlas.one]
  field_simp
  ring

end SeedTaperGraph

end NLW
