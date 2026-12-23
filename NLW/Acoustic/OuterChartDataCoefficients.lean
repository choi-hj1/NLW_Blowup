module

public import NLW.Acoustic.OuterChartDataEquation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the coefficients of the difference system

Section 4.4, after (4.20): if the normalized graph height `Q`, the velocity remainder `r` and the
residual `e` have bounded derivatives in `∂` and `ε ∂_s`, and the frame and velocity conditions of
`OuterProfileBounds` hold, then `a₁`, `T₁`, `d₁` and `c₁⁰` have bounded derivatives. The slow
components of `T₁` have an additional factor `ε`, and `∂_s R^out` is bounded.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

namespace OuterBounded

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}
  {f : P → OuterChartPoint → ℝ}

/-- A derivative in a direction with bounded coefficients costs one order. -/
theorem dir (hf : OuterBounded (n + 1) ε Ω f) {V : P → InwardTraceParameters} {C : ℝ}
    (hV : ∀ i j, |outerCoeff (V i) j| ≤ C) : OuterBounded n ε Ω fun i ↦ outerDir (V i) (f i) := by
  have h := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ fun j ↦
    (hf.space j).const_mul fun i ↦ hV i j
  have e : (fun i ↦ outerDir (V i) (f i)) =
      fun i z ↦ ∑ j, outerCoeff (V i) j * outerChartSpace j (f i) z :=
    funext fun i ↦ funext fun z ↦ outerDir_eq_sum (V i) (f i) z
  rw [e]
  exact h

end OuterBounded

/-- Normalized outgoing profiles with uniformly bounded scaled derivatives.
The orders are those needed for `n` derivatives of all coefficients. -/
structure OuterProfileBounds {P : Type*} (n : ℕ) (ε : P → ℝ) (Ω : P → Set OuterChartPoint)
    (O : P → OuterProfile) (F : P → OuterFrame) : Prop where
  small : ∀ i, 0 < ε i ∧ ε i ≤ 1
  Q : OuterBounded (n + 3) ε Ω fun i ↦ (O i).Q
  r : OuterBounded (n + 1) ε Ω fun i ↦ (O i).r
  e : OuterBounded n ε Ω fun i ↦ (O i).e
  frame : ∃ C, ∀ i j, |outerCoeff (F i).D j| ≤ C ∧ ∀ v, |outerCoeff ((F i).Y (ε i) v) j| ≤ C
  ne_zero : ∀ i z, (O i).speed (F i) (ε i) z ≠ 0
  speed : ∀ i, ∀ z ∈ Ω i, 3 / 4 ≤ (O i).speed (F i) (ε i) z ∧ (O i).speed (F i) (ε i) z ≤ 2

namespace OuterProfileBounds

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

theorem smooth (h : OuterProfileBounds n ε Ω O F) (i : P) : (O i).Smooth :=
  ⟨h.Q.1 i, h.r.1 i, h.e.1 i⟩

theorem abs_small (h : OuterProfileBounds n ε Ω O F) (i : P) : |ε i| ≤ 1 := by
  rw [abs_of_pos (h.small i).1]
  exact (h.small i).2

theorem slope_time (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 2) ε Ω fun i ↦ outerDir (F i).D (O i).Q := by
  obtain ⟨C, hC⟩ := h.frame
  exact h.Q.dir fun i j ↦ (hC i j).1

theorem slope_space (h : OuterProfileBounds n ε Ω O F) (v : Fin 2) :
    OuterBounded (n + 2) ε Ω fun i ↦ outerDir ((F i).Y (ε i) v) (O i).Q := by
  obtain ⟨C, hC⟩ := h.frame
  exact h.Q.dir fun i j ↦ (hC i j).2 v

theorem bounded_d₁ (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 2) ε Ω fun i ↦ (O i).d₁ (ε i) := h.Q.time.neg

theorem bounded_d (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 2) ε Ω fun i ↦ (O i).d (ε i) :=
  (OuterBounded.const (c := fun _ ↦ 1) (C := 1) fun _ ↦ abs_one.le).add
    (h.bounded_d₁.const_mul h.abs_small)

theorem bounded_speed (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 1) ε Ω fun i ↦ (O i).speed (F i) (ε i) := by
  have hsq (i : P) : |ε i ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h.abs_small i)
  exact ((OuterBounded.const (c := fun _ ↦ 1) (C := 1) fun _ ↦ abs_one.le).add
    ((h.slope_time.mono (by omega)).const_mul h.abs_small)).add (h.r.const_mul hsq)

theorem bounded_speed_inv (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 1) ε Ω fun i z ↦ ((O i).speed (F i) (ε i) z)⁻¹ :=
  h.bounded_speed.inv h.ne_zero (c := 3 / 4) (by norm_num) fun i z hz ↦
    (h.speed i z hz).1.trans (le_abs_self _)

/-- The evolution derivative of the outgoing velocity is bounded without a factor `ε`. -/
theorem bounded_speed_time (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded n ε Ω fun i ↦ outerChartTime ((O i).speed (F i) (ε i)) := by
  have hq := (h.slope_time.mono (show n + 1 ≤ n + 2 by omega)).time
  have h₁ := hq.add (h.r.time.const_mul h.abs_small)
  have e : (fun i ↦ outerChartTime ((O i).speed (F i) (ε i))) = fun i z ↦
      ε i * outerChartTime (outerDir (F i).D (O i).Q) z +
        ε i * (ε i * outerChartTime (O i).r z) := by
    funext i z
    have hD := contDiff_outerDir (h.Q.1 i) (F i).D
    have hr := h.r.1 i
    have h₂ := ((hasDerivAt_outerChartTime hD z).const_mul (ε i)).const_add 1 |>.add
      ((hasDerivAt_outerChartTime hr z).const_mul (ε i ^ 2))
    have h₃ := (hasDerivAt_outerChartTime (h.smooth i).speed z).unique h₂
    rw [h₃]
    ring
  rw [e]
  exact h₁

theorem bounded_a₁ (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded (n + 1) ε Ω fun i ↦ (O i).a₁ (F i) (ε i) := by
  have hD := h.slope_time.mono (show n + 1 ≤ n + 2 by omega)
  have hY (v) := (h.slope_space v).mono (show n + 1 ≤ n + 2 by omega)
  exact ((((((hD.mul hD).add ((hD.const_mul h.abs_small).mul h.r)).sub h.r).mul
    h.bounded_speed_inv).sub (h.Q.mono (by omega))).sub
      ((OuterBounded.sum Finset.univ fun v ↦ (hY v).mul (hY v)).const_mul
        (c := fun _ ↦ 1 / 4) (C := 1 / 4) fun _ ↦ (abs_of_pos (by norm_num)).le))

theorem bounded_T₁ (h : OuterProfileBounds n ε Ω O F) (j : BootLetter) :
    OuterBounded (n + 2) ε Ω fun i ↦ (O i).T₁ (F i) (ε i) j := by
  obtain ⟨C, hC⟩ := h.frame
  exact (h.bounded_d₁.const_mul fun i ↦ (hC i j).1).sub
    ((h.bounded_d.mul (OuterBounded.sum Finset.univ fun v ↦
      (h.slope_space v).const_mul fun i ↦ (hC i j).2 v)).const_mul
        (c := fun _ ↦ 1 / 2) (C := 1 / 2) fun _ ↦ (abs_of_pos (by norm_num)).le)

/-- The slow components of the transport carry an explicit factor `ε`. -/
theorem _root_.NLW.OuterProfile.T₁_slow (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (i : Fin 2)
    (z : OuterChartPoint) : O.T₁ F ε (Sum.inr i) z =
      -(ε / 2 * (O.d ε z * outerDir (F.Y ε i) O.Q z)) := by
  have h (v : Fin 2) : outerCoeff (F.Y ε v) (Sum.inr i) = if i = v then ε else 0 :=
    outerCoeff_Y F ε (Sum.inr i) v
  simp only [OuterProfile.T₁, outerCoeff_D_slow, h, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

theorem bounded_reaction (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded n ε Ω fun i ↦ (O i).reaction (F i) (ε i) := by
  obtain ⟨C, hC⟩ := h.frame
  have hYY (v : Fin 2) : OuterBounded n ε Ω fun i ↦ outerDir ((F i).Y (ε i) v)
      (outerDir ((F i).Y (ε i) v) (O i).Q) :=
    ((h.slope_space v).mono (show n + 1 ≤ n + 2 by omega)).dir fun i j ↦ (hC i j).2 v
  have hU := h.bounded_speed_inv.mono (show n ≤ n + 1 by omega)
  exact (((h.bounded_d.mono (by omega)).mul (OuterBounded.sum Finset.univ hYY)).const_mul
    (c := fun _ ↦ 1 / 4) (C := 1 / 4) fun _ ↦ (abs_of_pos (by norm_num)).le).neg.sub
      (h.bounded_speed_time.mul (hU.mul hU))

/-- The source of the difference system has size `ε²`. -/
theorem bounded_source (h : OuterProfileBounds n ε Ω O F) (w : P → OuterChartPoint → ℝ)
    (p : P → Fin 2 → OuterChartPoint → ℝ) :
    OuterBounded n ε Ω fun i z ↦ (ε i ^ 2)⁻¹ * ((O i).system (F i) (ε i) (w i) (p i)).f z := by
  have h₁ := ((h.bounded_d.mono (show n ≤ n + 2 by omega)).mul h.e).neg
  have e : (fun i z ↦ (ε i ^ 2)⁻¹ * ((O i).system (F i) (ε i) (w i) (p i)).f z) =
      fun i z ↦ -((O i).d (ε i) z * (O i).e z) := by
    funext i z
    have hne : ε i ^ 2 ≠ 0 := pow_ne_zero 2 (h.small i).1.ne'
    simp only [OuterProfile.system]
    rw [mul_neg, inv_mul_cancel_left₀ hne]
  rw [e]
  exact h₁

end OuterProfileBounds

end NLW
