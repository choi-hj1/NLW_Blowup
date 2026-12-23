module

public import NLW.Acoustic.OuterChartDataBounded
public import NLW.Angular.OutgoingDifference

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The difference system from normalized outgoing profiles

Section 4.4, (4.20): the graph is `B = 1 - s + ε² Q` and the outgoing velocity on it is `U = 1 + ε
∂_Ω Q + ε² r`. The order-`ε` terms of the reciprocal velocity and of `∂_Ω B / ε` cancel in the time
coefficient. The flat residual is `ε² e`. All coefficients are then explicit expressions in `Q`,
`r`, `e` and `w₁`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The angle directions of `∂_Ω` and of the two components of `𝒦`. -/
structure OuterFrame where
  time : ℝ × ℝ
  fast : Fin 2 → ℝ × ℝ

/-- The direction of `∂_Ω` on the real chart. -/
@[expose] def OuterFrame.D (F : OuterFrame) : InwardTraceParameters := (0, F.time)

/-- The direction of a component of `ε ∇_ω = 𝒦 + ε ∂_ω` on the real chart. -/
@[expose] def OuterFrame.Y (F : OuterFrame) (ε : ℝ) (v : Fin 2) : InwardTraceParameters :=
  ((if v = 0 then ε else 0, if v = 0 then 0 else ε), F.fast v)

/-- The coefficients of a chart direction in the four coordinate directions. -/
@[expose] noncomputable def outerCoeff (V : InwardTraceParameters) : BootLetter → ℝ
  | Sum.inl i => (if i = 0 then V.2.1 else V.2.2) / (2 * Real.pi)
  | Sum.inr i => if i = 0 then V.1.1 else V.1.2

/-- The derivative in a chart direction with the evolution variable fixed. -/
@[expose] noncomputable def outerDir (V : InwardTraceParameters) (f : OuterChartPoint → ℝ) :
    OuterChartPoint → ℝ := inwardTraceDirectional (0, V) f

theorem outerCoeff_sum (V : InwardTraceParameters) :
    ∑ j, outerCoeff V j • outerChartDirection j = V := by
  have h : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rcases V with ⟨⟨a, b⟩, c, d⟩
  simp [Fintype.sum_sum_type, outerCoeff, outerChartDirection, div_mul_cancel₀ _ h]

/-- A derivative in a chart direction in terms of the coordinate derivatives. -/
theorem outerDir_eq_sum (V : InwardTraceParameters) (f : OuterChartPoint → ℝ) (z) :
    outerDir V f z = ∑ j, outerCoeff V j * outerChartSpace j f z := by
  have h : ((0 : ℝ), V) = ∑ j, outerCoeff V j • ((0 : ℝ), outerChartDirection j) := by
    refine Prod.ext ?_ ?_
    · simp
    · rw [Prod.snd_sum]
      exact (outerCoeff_sum V).symm
  unfold outerDir outerChartSpace inwardTraceDirectional
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (fderiv ℝ f z).map_smul _ _

theorem contDiff_outerDir {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (V : InwardTraceParameters) : ContDiff ℝ ∞ (outerDir V f) :=
  contDiff_inwardTraceDirectional hf _

/-- The matrix of `ε ∇_ω` in the coordinate directions is the lift used for the energy estimates. -/
theorem outerCoeff_Y (F : OuterFrame) (ε : ℝ) (j : BootLetter) (v : Fin 2) :
    outerCoeff (F.Y ε v) j =
      bootLift ε (fun i v ↦ (if i = 0 then (F.fast v).1 else (F.fast v).2) / (2 * Real.pi)) j v := by
  rcases j with i | i <;> fin_cases i <;> fin_cases v <;>
    simp [outerCoeff, OuterFrame.Y, bootLift]

theorem outerCoeff_D_slow (F : OuterFrame) (i : Fin 2) : outerCoeff F.D (Sum.inr i) = 0 := by
  fin_cases i <;> simp [outerCoeff, OuterFrame.D]

/-- The normalized outgoing profiles on the graphs: the height `Q`, the
second-order velocity `r` and the flat residual divided by `ε²`. -/
structure OuterProfile where
  Q : OuterChartPoint → ℝ
  r : OuterChartPoint → ℝ
  e : OuterChartPoint → ℝ

namespace OuterProfile

variable (O : OuterProfile) (F : OuterFrame) (ε : ℝ)

/-- The graph `B(s) = 1 - s + ε² Q`. -/
@[expose] def height (z : OuterChartPoint) : ℝ := 1 - z.1 + ε ^ 2 * O.Q z

/-- The outgoing velocity `R^out` on the graph. -/
@[expose] noncomputable def speed (z : OuterChartPoint) : ℝ :=
  1 + ε * outerDir F.D O.Q z + ε ^ 2 * O.r z

/-- The function `d₁` in `d_B = 1 + ε d₁`. -/
@[expose] noncomputable def d₁ (z : OuterChartPoint) : ℝ := -(ε * outerChartTime O.Q z)

/-- The graph speed `d_B = -∂_s B`. -/
@[expose] noncomputable def d (z : OuterChartPoint) : ℝ := 1 + ε * O.d₁ ε z

/-- The function `a₁` in `A = s + ε² a₁ - w₁ / (R^out (R^out + w₁))`. -/
@[expose] noncomputable def a₁ (z : OuterChartPoint) : ℝ :=
  (outerDir F.D O.Q z * outerDir F.D O.Q z + ε * outerDir F.D O.Q z * O.r z - O.r z) *
      (O.speed F ε z)⁻¹ - O.Q z -
    1 / 4 * ∑ v, outerDir (F.Y ε v) O.Q z * outerDir (F.Y ε v) O.Q z

/-- The transport coefficients `T₁` in the coordinate directions. -/
@[expose] noncomputable def T₁ (j : BootLetter) (z : OuterChartPoint) : ℝ :=
  outerCoeff F.D j * O.d₁ ε z -
    1 / 2 * (O.d ε z * ∑ v, outerCoeff (F.Y ε v) j * outerDir (F.Y ε v) O.Q z)

/-- The reaction `c₁⁰`, equal to `c₁` at `w₁ = 0`. -/
@[expose] noncomputable def reaction (z : OuterChartPoint) : ℝ :=
  -(1 / 4 * (O.d ε z * ∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) z)) -
    outerChartTime (O.speed F ε) z * ((O.speed F ε z)⁻¹ * (O.speed F ε z)⁻¹)

/-- The difference system (4.19) for given profiles and unknowns. -/
@[expose] noncomputable def system (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) :
    OuterChartSystem where
  A z := z.1 + ε ^ 2 * O.a₁ F ε z - w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹)
  T₀ := outerCoeff F.D
  T₁ := O.T₁ F ε
  d := O.d ε
  c₀ := O.reaction F ε
  c₁ z := w z * (outerChartTime (O.speed F ε) z *
    ((O.speed F ε z)⁻¹ * (O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹))
  f z := -(ε ^ 2 * (O.d ε z * O.e z))
  w := w
  p := p

/-- Smoothness of the three profiles. -/
structure Smooth : Prop where
  Q : ContDiff ℝ ∞ O.Q
  r : ContDiff ℝ ∞ O.r
  e : ContDiff ℝ ∞ O.e

variable {O} {F} {ε}

theorem Smooth.speed (h : O.Smooth) : ContDiff ℝ ∞ (O.speed F ε) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_outerDir h.Q _))).add (contDiff_const.mul h.r)

theorem Smooth.d₁ (h : O.Smooth) : ContDiff ℝ ∞ (O.d₁ ε) :=
  (contDiff_const.mul (contDiff_outerChartTime h.Q)).neg

theorem Smooth.d (h : O.Smooth) : ContDiff ℝ ∞ (O.d ε) :=
  contDiff_const.add (contDiff_const.mul h.d₁)

/-- The system has smooth coefficients as long as both velocities do not vanish. -/
theorem Smooth.system (h : O.Smooth) (hU : ∀ z, O.speed F ε z ≠ 0) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ v, ContDiff ℝ ∞ (p v))
    (hUw : ∀ z, O.speed F ε z + w z ≠ 0) : (O.system F ε w p).Smooth := by
  have hUi : ContDiff ℝ ∞ fun z ↦ (O.speed F ε z)⁻¹ := h.speed.inv hU
  have hWi : ContDiff ℝ ∞ fun z ↦ (O.speed F ε z + w z)⁻¹ := (h.speed.add hw).inv hUw
  have hD := contDiff_outerDir h.Q F.D
  have hY (v) := contDiff_outerDir h.Q (F.Y ε v)
  have hUs : ContDiff ℝ ∞ (outerChartTime (O.speed F ε)) := contDiff_outerChartTime h.speed
  have ha : ContDiff ℝ ∞ (O.a₁ F ε) :=
    (((((hD.mul hD).add ((contDiff_const.mul hD).mul h.r)).sub h.r).mul hUi).sub h.Q).sub
      (contDiff_const.mul (ContDiff.sum fun v _ ↦ (hY v).mul (hY v)))
  exact
    { A := (contDiff_fst.add (contDiff_const.mul ha)).sub (hw.mul (hUi.mul hWi))
      T₁ := fun j ↦ (contDiff_const.mul h.d₁).sub (contDiff_const.mul
        (h.d.mul (ContDiff.sum fun v _ ↦ contDiff_const.mul (hY v))))
      d := h.d
      c₀ := (contDiff_const.mul (h.d.mul (ContDiff.sum fun v _ ↦
        contDiff_outerDir (hY v) (F.Y ε v)))).neg.sub (hUs.mul (hUi.mul hUi))
      c₁ := hw.mul (hUs.mul ((hUi.mul hUi).mul hWi))
      f := (contDiff_const.mul (h.d.mul h.e)).neg
      w := hw
      p := hp }

private theorem inverse_speed {ε q r U : ℝ} (hU : U ≠ 0) (h : U = 1 + ε * q + ε ^ 2 * r) :
    1 / U = 1 - ε * q + ε ^ 2 * ((q * q + ε * q * r - r) * U⁻¹) := by
  have := outgoing_inverse_velocity_decomposition hU h
  rw [this]
  ring

/-- The time coefficient of the system is `𝒜(R)` with `R = R^out + w₁`. -/
theorem time_eq (hε : ε ≠ 0) (hU : ∀ z, O.speed F ε z ≠ 0)
    {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} (z : OuterChartPoint)
    (hUw : O.speed F ε z + w z ≠ 0) :
    (O.system F ε w p).A z = outgoingTimeCoeff ε (O.height ε z) (O.speed F ε z + w z)
      (ε ^ 2 * outerDir F.D O.Q z)
      (ε ^ 2 * outerDir (F.Y ε 0) O.Q z, ε ^ 2 * outerDir (F.Y ε 1) O.Q z) := by
  have h := outgoing_time_coeff_decomposition (ε := ε) (s := z.1) (w := w z) (b := 0)
    (YB := (outerDir (F.Y ε 0) O.Q z, outerDir (F.Y ε 1) O.Q z)) (B := O.height ε z)
    (d0B := ε ^ 2 * outerDir F.D O.Q z) hε (hU z) hUw rfl
    (inverse_speed (hU z) rfl) (by ring)
  rw [h]
  simp only [system, a₁, Fin.sum_univ_two, planarNormSq, div_eq_mul_inv, mul_inv]
  ring

/-- The transport of the system is `d_B (∂_Ω / ε - ∇_ω B · ∇_ω / 2)`. -/
theorem transport_eq (hε : ε ≠ 0) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (g : OuterChartPoint → ℝ) (z : OuterChartPoint) :
    ∑ j, ((O.system F ε w p).T₀ j / ε + (O.system F ε w p).T₁ j z) * outerChartSpace j g z =
      O.d ε z * (outerDir F.D g z / ε -
        planarDot (ε ^ 2 * outerDir (F.Y ε 0) O.Q z, ε ^ 2 * outerDir (F.Y ε 1) O.Q z)
          (outerDir (F.Y ε 0) g z, outerDir (F.Y ε 1) g z) / (2 * ε ^ 2)) := by
  have h := outgoing_transport_decomposition (ε := ε) (d1 := O.d₁ ε z) (D := outerDir F.D g z)
    (outerDir (F.Y ε 0) O.Q z, outerDir (F.Y ε 1) O.Q z)
    (outerDir (F.Y ε 0) g z, outerDir (F.Y ε 1) g z) hε
  change _ = (1 + ε * O.d₁ ε z) * _
  rw [h]
  simp only [system, T₁, d, planarDot, outerDir_eq_sum F.D g, outerDir_eq_sum (F.Y ε 0) g,
    outerDir_eq_sum (F.Y ε 1) g, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The reaction of the system is `c₁` of (4.19), where `V` is the radial derivative of `R^out` on
the graph. -/
theorem reaction_eq (hε : ε ≠ 0) (hU : ∀ z, O.speed F ε z ≠ 0) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} {V : ℝ} (z : OuterChartPoint)
    (hUw : O.speed F ε z + w z ≠ 0)
    (hV : outerChartTime (O.speed F ε) z = -(O.d ε z * V)) :
    (O.system F ε w p).c₀ z + (O.system F ε w p).c₁ z = outgoingReaction ε (O.d ε z)
      (ε ^ 2 * ∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) z) (O.speed F ε z)
      (O.speed F ε z + w z) V := by
  rw [outgoing_reaction_sub (hU z) hUw]
  simp only [system, reaction, outgoingReaction, hV]
  have h := hU z
  field_simp
  ring

end OuterProfile

end NLW
