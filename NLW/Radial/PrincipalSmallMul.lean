module

public import NLW.Radial.PrincipalSmallSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplication by a bounded coefficient on `L²`

Lemma 5.6, (5.38), and Lemma B.1(ii). A measurable bounded real function acts on `L²` by a symmetric
multiplication, multiplications commute, and a function that is Lipschitz along the orbits of a flow
gives an operator whose commutator with the flow is controlled by the Lipschitz constant.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace NLW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable coefficient bounded by `C`. -/
structure SmallBounded (a : X → ℝ) (C : ℝ) : Prop where
  /-- The coefficient is measurable. -/
  measurable : Measurable a
  /-- The bound. -/
  bound : ∀ x, |a x| ≤ C

theorem SmallBounded.memLp_mul {a : X → ℝ} {C : ℝ} (h : SmallBounded a C) {u : X → ℝ}
    (hu : MemLp u 2 μ) : MemLp (fun x => a x * u x) 2 μ :=
  hu.of_le_mul (c := C) (h.measurable.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.bound x) (norm_nonneg _))

/-- Multiplication by a bounded coefficient on `L²`. -/
@[expose] noncomputable def smallMul (μ : Measure X) {a : X → ℝ} {C : ℝ} (h : SmallBounded a C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (h.memLp_mul (Lp.memLp u)).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx]
        exact mul_add _ _ _
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul r u] with x hx
        rw [hx]
        exact mul_left_comm _ _ _ } C fun u =>
      Lp.norm_le_mul_norm_of_ae_le_mul <| by
        filter_upwards [(h.memLp_mul (Lp.memLp u)).coeFn_toLp] with x hx
        change ‖(h.memLp_mul (Lp.memLp u)).toLp _ x‖ ≤ _
        rw [hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (h.bound x) (norm_nonneg _)

variable {a b : X → ℝ} {C D : ℝ}

theorem smallMul_ae (h : SmallBounded a C) (u : Lp ℝ 2 μ) :
    smallMul μ h u =ᵐ[μ] fun x => a x * u x :=
  (h.memLp_mul (Lp.memLp u)).coeFn_toLp

theorem smallMul_toLp (h : SmallBounded a C) {f : X → ℝ} (hf : MemLp f 2 μ) :
    smallMul μ h (hf.toLp f) = (h.memLp_mul hf).toLp _ := by
  apply Lp.ext
  filter_upwards [smallMul_ae h (hf.toLp f), hf.coeFn_toLp, (h.memLp_mul hf).coeFn_toLp]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

theorem norm_smallMul_le (h : SmallBounded a C) (hC : 0 ≤ C) : ‖smallMul μ h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem smallMul_symm (h : SmallBounded a C) (u v : Lp ℝ 2 μ) :
    ⟪smallMul μ h u, v⟫_ℝ = ⟪u, smallMul μ h v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [smallMul_ae h u, smallMul_ae h v] with x h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem smallMul_comm (h : SmallBounded a C) (h' : SmallBounded b D) (u : Lp ℝ 2 μ) :
    smallMul μ h (smallMul μ h' u) = smallMul μ h' (smallMul μ h u) := by
  apply Lp.ext
  filter_upwards [smallMul_ae h (smallMul μ h' u), smallMul_ae h' (smallMul μ h u),
    smallMul_ae h u, smallMul_ae h' u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

/-- Two multiplications have zero commutator, so the hypothesis `SmallGain` holds
for local tests. -/
theorem smallGain_smallMul (R : Lp ℝ 2 μ → Lp ℝ 2 μ → Prop) (h : SmallBounded a C)
    (h' : SmallBounded b D) {g : ℝ} (hg : 0 ≤ g) :
    SmallGain R (smallMul μ h) (smallMul μ h') g := fun u u' _ => by
  rw [smallMul_comm h h', sub_self, norm_zero]
  positivity

variable [TopologicalSpace X] [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop]

/-- A coefficient that is Lipschitz along the orbits gives a Lipschitz operator. -/
theorem smallLip_smallMul (φ : SmallPointFlow X μ) (h : SmallBounded a C) {L : ℝ}
    (hlip : ∀ t x, |a (φ.map t x) - a x| ≤ L * |t|) : SmallLip φ.lpFlow (smallMul μ h) L := by
  intro t u
  have hc : ∀ᵐ x ∂μ, ‖(φ.lpFlow.act t (smallMul μ h u) - smallMul μ h (φ.lpFlow.act t u)) x‖ ≤
      L * |t| * ‖φ.lpFlow.act t u x‖ := by
    filter_upwards [Lp.coeFn_sub (φ.lpFlow.act t (smallMul μ h u))
      (smallMul μ h (φ.lpFlow.act t u)), φ.lpFlow_ae t (smallMul μ h u),
      smallMul_ae h (φ.lpFlow.act t u), φ.lpFlow_ae t u,
      (φ.measurePreserving t).quasiMeasurePreserving.ae_eq_comp (smallMul_ae h u)]
      with x h₁ h₂ h₃ h₄ h₅
    have h₆ : φ.lpFlow.act t (smallMul μ h u) x = a (φ.map t x) * u (φ.map t x) := h₂.trans h₅
    rw [h₁, Pi.sub_apply, h₆, h₃, h₄, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hlip t x) (norm_nonneg _)
  have := Lp.norm_le_mul_norm_of_ae_le_mul hc
  rwa [(φ.lpFlow.act t).norm_map] at this

/-- A coefficient that is constant along the orbits commutes with the flow. -/
theorem smallMul_lpFlow_comm (φ : SmallPointFlow X μ) (h : SmallBounded a C)
    (hinv : ∀ t x, a (φ.map t x) = a x) (t : ℝ) (u : Lp ℝ 2 μ) :
    φ.lpFlow.act t (smallMul μ h u) = smallMul μ h (φ.lpFlow.act t u) := by
  have := smallLip_smallMul φ h (L := 0) (fun t x => by rw [hinv, sub_self, abs_zero, zero_mul]) t u
  rw [zero_mul, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end NLW
