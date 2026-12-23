module

public import NLW.Acoustic.VanishCloseBandSumGapRate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The forms and their rates as payloads

Theorem 4 and Lemma 8.14: the entries of the forms `S_j`, of their derivatives in the frequency, and
of their rates along the Hill flow are smooth in the frequency and the angle together on the strips,
with the bounds needed for the sums over gaps.

* `VanishCloseBandSumForms.contDiffAt_entry`, `.contDiffAt_frequency`, `.contDiffAt_rate` and
  `.entry_jets`, `.frequency_jets`, `.rate_payload_jets`: smoothness and jets.
* `VanishCloseBandSumForms.rate_entries`: the entries of the rate.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Partial derivatives of a function which is smooth on an open strip. -/
private theorem contDiffAt_partials {T : ℝ → ℝ → ℝ} {u θ : ℝ}
    (hT : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, θ), ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T p.1 p.2) p) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun v ↦ T v p.2) p.1) (u, θ) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (T p.1) p.2) (u, θ) := by
  let f (p : ℝ × ℝ) := T p.1 p.2
  have hf : ContDiffAt ℝ ∞ f (u, θ) := hT.self_of_nhds
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (u, θ) := hf.fderiv_right (by simp)
  constructor
  · refine (hd.clm_apply (contDiffAt_const (c := ((1, 0) : ℝ × ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [hT] with p hp
    have h := (hp.differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt p.1 h ((hasDerivAt_id p.1).prodMk
      (hasDerivAt_const p.1 p.2))).deriv
  · refine (hd.clm_apply (contDiffAt_const (c := ((0, 1) : ℝ × ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [hT] with p hp
    have h := (hp.differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt p.2 h ((hasDerivAt_const p.2 p.1).prodMk
      (hasDerivAt_id p.2))).deriv

namespace VanishCloseBandSumForms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {a c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A a c J₀ c' C')

include hA

theorem strip_pos' {j : ℕ} (hj : j ≥ J₀) {u : ℝ} (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) :
    0 < u := zero_lt_one.trans ((hA.high j hj).trans_lt hu.1)

/-- The entries of the forms are smooth in both variables at positive frequencies. -/
theorem contDiffAt_entry (j : ℕ) (i l : Fin 2) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ A j p.1 p.2 i l) (u, θ) :=
  (hA.smooth j i l).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hu, mem_univ _⟩)

private theorem eventually_entry (j : ℕ) (i l : Fin 2) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (u, θ), ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ A j p.1 p.2 i l) p := by
  filter_upwards [(continuous_fst.continuousAt (x := (u, θ))).eventually (Ioi_mem_nhds hu)] with p hp
  exact hA.contDiffAt_entry j i l hp p.2

/-- The derivatives of the entries in the frequency. -/
theorem contDiffAt_frequency (j : ℕ) (i l : Fin 2) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun v ↦ A j v p.2 i l) p.1) (u, θ) :=
  (contDiffAt_partials (T := fun v s ↦ A j v s i l) (hA.eventually_entry j i l hu θ)).1

theorem frequency_jets (i l : Fin 2) (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ)
    (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) (r : ℕ) (hr : r ≤ 30) :
    ‖iteratedDeriv r (fun v ↦ deriv (fun v ↦ A j v θ i l) v) u‖ ≤ C' * (1 + n j) ^ 0 := by
  have h := hA.form_jets θ j hj u hu i l (r + 1) (by omega)
  rw [iteratedDeriv_succ'] at h
  rw [pow_zero, mul_one]
  exact h

theorem entry_jets (i l : Fin 2) (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ)
    (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) (r : ℕ) (hr : r ≤ 30) :
    ‖iteratedDeriv r (fun v ↦ A j v θ i l) u‖ ≤ C' * (1 + n j) ^ 0 := by
  rw [pow_zero, mul_one]
  exact hA.form_jets θ j hj u hu i l r (hr.trans (by norm_num))

/-- The derivative of the form in the angle, entry by entry. -/
theorem deriv_entry (j : ℕ) {u : ℝ} (hu : 0 < u) (θ : ℝ) (i l : Fin 2) :
    deriv (A j u) θ i l = deriv (fun s ↦ A j u s i l) θ := by
  have hd (i l : Fin 2) : HasDerivAt (fun s ↦ A j u s i l) (deriv (fun s ↦ A j u s i l) θ) θ :=
    ((ContDiffAt.comp θ (g := fun p : ℝ × ℝ ↦ A j p.1 p.2 i l) (f := fun s ↦ (u, s))
      (hA.contDiffAt_entry j i l hu θ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasDerivAt
  have h : HasDerivAt (fun s (i l : Fin 2) ↦ A j u s i l)
      (fun i l ↦ deriv (fun s ↦ A j u s i l) θ) θ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun l ↦ hd i l
  have h' : deriv (A j u) θ = fun i l ↦ deriv (fun s ↦ A j u s i l) θ := h.deriv
  exact congrFun (congrFun h' i) l

/-- The entries of the rate of the form along the Hill flow. -/
theorem rate_entries (j : ℕ) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    hillFormCovariantDerivative V (A j u) u θ 0 0 =
        deriv (fun s ↦ A j u s 0 0) θ - 2 * (u + V θ / u) * A j u θ 0 1 ∧
      hillFormCovariantDerivative V (A j u) u θ 1 1 =
        deriv (fun s ↦ A j u s 1 1) θ + 2 * u * A j u θ 0 1 ∧
      hillFormCovariantDerivative V (A j u) u θ 0 1 =
        deriv (fun s ↦ A j u s 0 1) θ + u * A j u θ 0 0 - (u + V θ / u) * A j u θ 1 1 ∧
      hillFormCovariantDerivative V (A j u) u θ 1 0 =
        hillFormCovariantDerivative V (A j u) u θ 0 1 := by
  have hs := hA.symm j u θ
  have hd (i l : Fin 2) := hA.deriv_entry j hu θ i l
  have hds : deriv (fun s ↦ A j u s 1 0) θ = deriv (fun s ↦ A j u s 0 1) θ :=
    congrArg (fun f ↦ deriv f θ) (funext fun s ↦ hA.symm j u s)
  simp only [hillFormCovariantDerivative, Matrix.add_apply, hd, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, scaledHillGenerator, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hs, hds]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The entries of the rate are smooth in both variables at positive frequencies. -/
theorem contDiffAt_rate (j : ℕ) (i l : Fin 2) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      hillFormCovariantDerivative V (A j p.1) p.1 p.2 i l) (u, θ) := by
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, θ), 0 < p.1 :=
    (continuous_fst.continuousAt (x := (u, θ))).eventually (Ioi_mem_nhds hu)
  have hD (i l : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ A j p.1 s i l) p.2) (u, θ) :=
    (contDiffAt_partials (T := fun v s ↦ A j v s i l) (hA.eventually_entry j i l hu θ)).2
  have hE (i l : Fin 2) := hA.contDiffAt_entry j i l hu θ
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) (u, θ) := contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 + V p.2 / p.1) (u, θ) :=
    h₁.add ((hA.potential_smooth.contDiffAt.comp (u, θ) contDiffAt_snd).div h₁ hu.ne')
  have h₀₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      hillFormCovariantDerivative V (A j p.1) p.1 p.2 0 1) (u, θ) := by
    refine (((hD 0 1).add (h₁.mul (hE 0 0))).sub (hq.mul (hE 1 1))).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with p hp
    exact (hA.rate_entries j hp p.2).2.2.1
  fin_cases i <;> fin_cases l
  · refine ((hD 0 0).sub (((contDiffAt_const (c := (2 : ℝ))).mul hq).mul
      (hE 0 1))).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with p hp
    exact (hA.rate_entries j hp p.2).1
  · exact h₀₁
  · refine h₀₁.congr_of_eventuallyEq ?_
    filter_upwards [hpos] with p hp
    exact (hA.rate_entries j hp p.2).2.2.2
  · refine ((hD 1 1).add (((contDiffAt_const (c := (2 : ℝ))).mul h₁).mul
      (hE 0 1))).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with p hp
    exact (hA.rate_entries j hp p.2).2.1

theorem rate_payload_jets (i l : Fin 2) (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ)
    (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) (r : ℕ) (hr : r ≤ 30) :
    ‖iteratedDeriv r (fun v ↦ hillFormCovariantDerivative V (A j v) v θ i l) u‖ ≤
      C' * (1 + n j) ^ 1 := by
  rw [pow_one]
  exact (hA.rate_jets θ j hj u hu i l).2 r hr

/-- The lower bound of the rate, in entries. -/
theorem coercive_entries (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ)
    (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) (x y : ℝ) :
    let G := hillFormCovariantDerivative V (A j u) u θ
    c' * w j * (x ^ 2 + y ^ 2) ≤ G 0 0 * x ^ 2 + 2 * (G 0 1 * (x * y)) + G 1 1 * y ^ 2 := by
  intro G
  have h := hA.coercive θ j hj u hu ![x, y]
  have hs := (hA.rate_entries j (hA.strip_pos' hj hu) θ).2.2.2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hs] at h
  refine h.trans_eq ?_
  simp only [G]
  ring

end VanishCloseBandSumForms
end NLW
