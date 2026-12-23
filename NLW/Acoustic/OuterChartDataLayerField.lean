module

public import NLW.Acoustic.SeedTaperModel
public import NLW.Acoustic.SeedTaperLift
public import NLW.Acoustic.SeedTaperSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The transition approximation as a function of the null height

Sections 4.2 and 4.3. The layer potential `ε⁴ R̂₀ H`, with `R̂₀` of (4.11), is given on the moving
graphs. It extends to a function of the null height which is smooth near the graphs. The sum with
the inward potential is the transition approximation. Its velocity, the radial derivative of the
velocity and the residual of the model equation are computed on the graphs.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

namespace SeedTaperGraph

/-- The layer potential `ε⁴ R̂₀ H` with `H = C.pot w`, as a function of the null height. -/
@[expose] def outerChartLayerExt (g : SeedTaperGraph C) (w : K → Lift → ℝ) : K → Lift → ℝ :=
  A.chartLift g.height fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q)

/-- The transition approximation: the inward potential plus the layer potential. -/
@[expose] def outerChartField (g : SeedTaperGraph C) (w : K → Lift → ℝ) (k : K) (p : Lift) : ℝ :=
  g.inward k p + g.outerChartLayerExt w k p

variable {g : SeedTaperGraph C} {w : K → Lift → ℝ}
  (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hw : A.Good w)
include hd hw

/-- The extended layer potential is smooth near the graphs and has the right trace. -/
theorem outerChartLayerExt_extends : g.Extends (C.pot w) (g.outerChartLayerExt w) := by
  have hB := g.height_good.reg
  have hneg := height_neg (g := g) hd
  have hS : A.Good fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q) :=
    (SeedTaperAtlas.Good.eps_pow A 4).mul (C.root_good.mul (SeedTaperCoeff.pot_good hw))
  refine ⟨fun k q hq ↦ ?_, fun k q hq ↦ SeedTaperAtlas.chartLift_graph hB hneg hq⟩
  obtain ⟨H, hH, hHq, hinv⟩ := exists_seedTaperGraphMap_inverse (hB.contDiffAt hq)
    (hneg k q hq).ne
  have hnear : ∀ᶠ p in 𝓝 (seedTaperGraphMap (g.height k) q), H p ∈ A.dom k :=
    hH.continuousAt.eventually ((A.isOpen_dom k).mem_nhds (by rw [hHq]; exact hq))
  have h₁ : g.outerChartLayerExt w k =ᶠ[𝓝 (seedTaperGraphMap (g.height k) q)]
      (fun q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q)) ∘ H := by
    filter_upwards [hnear, hinv] with p h₃ h₄
    have h₅ := SeedTaperAtlas.chartLift_graph
      (S := fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q)) hB hneg h₃
    rw [h₄] at h₅
    exact h₅
  have h₂ : ContDiffAt ℝ ∞ (fun q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q))
      (H (seedTaperGraphMap (g.height k) q)) := by
    rw [hHq]
    exact hS.reg.contDiffAt hq
  exact (h₂.comp _ hH).congr_of_eventuallyEq h₁

theorem outerChartField_smooth {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    ContDiffAt ℝ ∞ (g.outerChartField w k) (g.map k q) :=
  (g.inward_smooth k q hq).add ((outerChartLayerExt_extends hd hw).smooth k q hq)

/-- The transition approximation on the graphs. -/
theorem outerChartField_trace {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    g.outerChartField w k (g.map k q) = g.inward k (g.map k q) +
      A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q) :=
  congrArg (_ + ·) ((outerChartLayerExt_extends hd hw).trace k q hq)

private theorem null_eventually {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    (fun p ↦ 2 * fderiv ℝ (g.outerChartField w k) p seedTaperNull) =ᶠ[𝓝 (g.map k q)]
      fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull +
        2 * fderiv ℝ (g.outerChartLayerExt w k) p seedTaperNull := by
  have h₁ : ContDiffAt ℝ ∞ (g.inward k) (g.map k q) := g.inward_smooth k q hq
  have h₂ := (outerChartLayerExt_extends (g := g) hd hw).smooth k q hq
  filter_upwards [(h₁.of_le (m := 1) (by simp)).eventually (by simp),
    (h₂.of_le (m := 1) (by simp)).eventually (by simp)] with p h₃ h₄
  have h₅ := DFunLike.congr_fun (fderiv_fun_add (h₃.differentiableAt one_ne_zero)
    (h₄.differentiableAt one_ne_zero)) seedTaperNull
  change 2 * fderiv ℝ (fun p ↦ g.inward k p + g.outerChartLayerExt w k p) p seedTaperNull = _
  rw [h₅]
  exact mul_add _ _ _

/-- The velocity of the transition approximation on the graphs (Section 4.2): the inward velocity
minus `ε² R̂₀ (1 + ε w)`. -/
theorem outerChartField_velocity {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    2 * fderiv ℝ (g.outerChartField w k) (g.map k q) seedTaperNull =
      1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q) := by
  have h₁ := (null_eventually hd hw hq (g := g)).self_of_nhds
  have h₂ : 2 * fderiv ℝ (g.inward k) (g.map k q) seedTaperNull = _ := g.velocity_eq k q hq
  have h₃ := Extends.null_eq hd (SeedTaperCoeff.pot_good hw)
    (outerChartLayerExt_extends (g := g) hd hw) hq
  have h₄ := SeedTaperCoeff.vel_pot (C := C) hd hw k hq
  beta_reduce at h₁
  rw [h₁, h₂, h₃, h₄]
  ring

/-- The radial derivative of the velocity of the transition approximation on the
graphs. -/
theorem outerChartField_radial {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.outerChartField w k) p seedTaperNull) (g.map k q)
      seedTaperNull = -1 + C.charge k q + A.eps (A.base k) * C.slope k q +
        C.root k q * (C.rate k q * A.one w k q + seedTaperDir seedTaperNull (A.one w) k q) *
          (1 + A.eps (A.base k) * C.speed k q)⁻¹ := by
  have hext := outerChartLayerExt_extends (g := g) hd hw
  have hin : ContDiffAt ℝ ∞ (g.inward k) (g.map k q) := g.inward_smooth k q hq
  have h₁ : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) :=
    ((hin.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (g.outerChartLayerExt w k) p seedTaperNull)
      (g.map k q) := (((hext.smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).differentiableAt (by simp)
  have h₃ : 2 * fderiv ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
      seedTaperNull = _ := g.slope_eq k q hq
  have h₄ := Extends.null_null_eq hd (SeedTaperCoeff.pot_good hw) hext hq
  have hv := SeedTaperCoeff.vel_pot (C := C) hd hw k
  have h₅ : seedTaperDir seedTaperNull (C.vel (C.pot w)) k q =
      seedTaperDir seedTaperNull (A.one w) k q :=
    DFunLike.congr_fun (hv.eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)).fderiv_eq _
  rw [hv hq, h₅] at h₄
  rw [(null_eventually hd hw hq (g := g)).fderiv_eq,
    fderiv_fun_add (h₁.const_mul 2) (h₂.const_mul 2), fderiv_const_mul h₁, fderiv_const_mul h₂]
  change 2 * fderiv ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
    seedTaperNull + 2 * fderiv ℝ (fun p ↦ fderiv ℝ (g.outerChartLayerExt w k) p seedTaperNull)
      (g.map k q) seedTaperNull = _
  have hd₀ : 1 + A.eps (A.base k) * C.speed k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hd k q hq)).ne'
  rw [h₃, h₄, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_eq_mul_inv]

/-- Section 4.2, (4.10): on the graphs the residual of the model equation for the transition
approximation is that of the inward potential, minus a multiple of the residual of the layer
equation, at points where both velocities are not zero. -/
theorem outerChartField_model (L : ι → ℝ) {k : K} {q : Lift} (hq : q ∈ A.dom k)
    (hV : 1 + A.eps (A.base k) * C.velocity k q ≠ 0)
    (hu : 1 + A.eps (A.base k) * C.velocity k q -
      A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q) ≠ 0) :
    A.model L (g.outerChartField w) k (g.map k q) = A.model L g.inward k (g.map k q) -
      A.eps (A.base k) ^ 2 * C.root k q * C.res w k q *
        ((1 + A.eps (A.base k) * C.speed k q) * C.dens (A.one w) k q)⁻¹ := by
  have hv := SeedTaperCoeff.vel_pot (C := C) hd hw k
  have hv' : C.vel (C.pot w) k =ᶠ[𝓝 q] A.one w k :=
    hv.eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)
  have h₁ := Extends.model_eq hd (SeedTaperCoeff.pot_good hw)
    (outerChartLayerExt_extends (g := g) hd hw) L hq hV (by rw [hv hq]; exact hu)
  have h₂ : C.dens (C.vel (C.pot w)) k q = C.dens (A.one w) k q := by
    simp only [SeedTaperCoeff.dens, hv hq]
  rw [SeedTaperCoeff.raw_congr hv' (EventuallyEq.refl _ _), SeedTaperCoeff.raw_one_pot hw hq,
    h₂, div_eq_mul_inv] at h₁
  exact h₁

end SeedTaperGraph

end NLW
