module

public import NLW.Acoustic.OuterChartBootReciprocal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing difference system as a system of jets

Section 4.4, (4.19) and (4.20): the undifferentiated system for `w₁`, `p₁` on moving disks, with the
decomposition of its coefficients into known functions and the reciprocal term `q = w₁ / (R^out
(R^out + w₁))`. The equations hold only on the disks. They are differentiated there by the rule of
Leibniz.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

/-- The functions in (4.19) and (4.20) with their scaled derivatives: `R^out = 1 + ε u`, `d_B = 1 +
ε d`, `A = s + ε² a - q`, `T = T₀ / ε + T₁`, `c₁ = c + g q` with `c = c₁⁰`, and the source `ε² f`.
The last four are torus primitives of `c₁⁰` and `T₁` in the direction `∂_Ω` and the means divided by
`ε`; they are used for the corrected energy. -/
structure ChartSystem where
  w : ChartJet
  q : ChartJet
  p : Fin 2 → ChartJet
  a : ChartJet
  u : ChartJet
  d : ChartJet
  c : ChartJet
  g : ChartJet
  f : ChartJet
  T₀ : BootLetter → ℝ
  T₁ : BootLetter → ChartJet
  kc : ChartJet
  mc : ChartJet
  kT : BootLetter → ChartJet
  mT : BootLetter → ChartJet

/-- A known coefficient: a jet with a gain `ε` for each `ε² ∂ₛ` on the disks, that is, with bounded
derivatives in `∂, ε ∂ₛ`. -/
structure IsChartCoefficient (c ε a b : ℝ) (K : ℕ) (V : ℝ → Set BootPlane) (u : ChartJet) :
    Prop where
  jet : IsChartJet ε a b K u
  bound : ∀ s : Multiset ChartMixed, card s ≤ K → ∀ t ∈ Icc a b, ∀ x ∈ V t,
    |u s t x| ≤ c * ε ^ chartRadial s

namespace ChartSystem

/-- The time coefficient `A = s + ε² a₁ - q`. -/
@[expose] noncomputable def A (S : ChartSystem) (ε : ℝ) : ChartJet := fun s t x ↦
  ChartJet.clock ε s t x + (ε ^ 2 * S.a s t x + (-1) * S.q s t x)

/-- Section 4.4, (4.19) with (4.20), on the disks `V t`. The known functions are bounded with their
derivatives in `∂, ε ∂ₛ` through order `K`. The equations are the undifferentiated ones, and nothing
is assumed about the size of `w₁`, `p₁` or the reciprocal term.
-/
structure IsSystem (S : ChartSystem) (ε c a b : ℝ) (K : ℕ) (η : BootLetter → Fin 2 → ℝ)
    (V : ℝ → Set BootPlane) : Prop where
  jet_w : IsChartJet ε a b K S.w
  jet_q : IsChartJet ε a b K S.q
  jet_p : ∀ v, IsChartJet ε a b K (S.p v)
  coef_a : IsChartCoefficient c ε a b K V S.a
  coef_u : IsChartCoefficient c ε a b K V S.u
  coef_d : IsChartCoefficient c ε a b K V S.d
  coef_c : IsChartCoefficient c ε a b K V S.c
  coef_g : IsChartCoefficient c ε a b K V S.g
  coef_f : IsChartCoefficient c ε a b K V S.f
  coef_T₁ : ∀ j, IsChartCoefficient c ε a b K V (S.T₁ j)
  coef_kc : IsChartCoefficient c ε a b K V S.kc
  coef_mc : IsChartCoefficient c ε a b K V S.mc
  coef_kT : ∀ j, IsChartCoefficient c ε a b K V (S.kT j)
  coef_mT : ∀ j, IsChartCoefficient c ε a b K V (S.mT j)
  velocity : ∀ t ∈ Ioo a b, ∀ x ∈ V t,
    (t + ε ^ 2 * S.a 0 t x - S.q 0 t x) * ((ε ^ 2)⁻¹ * S.w {none} t x) +
      (∑ j, (S.T₀ j / ε + S.T₁ j 0 t x) * S.w {some j} t x) +
      (1 + ε * S.d 0 t x) / (2 * ε) * (∑ j, ∑ v, η j v * S.p v {some j} t x) +
      (S.c 0 t x + S.g 0 t x * S.q 0 t x) * S.w 0 t x = ε ^ 2 * S.f 0 t x
  gradient : ∀ t ∈ Ioo a b, ∀ x ∈ V t, ∀ v, (ε ^ 2)⁻¹ * S.p v {none} t x +
    1 / (2 * ε) * ∑ j, η j v * ((1 + ε * S.d 0 t x) * S.w {some j} t x +
      ε * S.d {some j} t x * S.w 0 t x) = 0
  reciprocal : ∀ t ∈ Ioo a b, ∀ x ∈ V t,
    S.q 0 t x * ((1 + ε * S.u 0 t x) * (1 + ε * S.u 0 t x + S.w 0 t x)) = S.w 0 t x
  primitive_c : ∀ t ∈ Ioo a b, ∀ x ∈ V t,
    ∑ j, S.T₀ j * S.kc {some j} t x = S.c 0 t x - ε * S.mc 0 t x
  primitive_T : ∀ t ∈ Ioo a b, ∀ x ∈ V t, ∀ i,
    ∑ j, S.T₀ j * S.kT i {some j} t x = S.T₁ i 0 t x - ε * S.mT i 0 t x

variable {S : ChartSystem} {ε c a b : ℝ} {K : ℕ} {η : BootLetter → Fin 2 → ℝ} {H : ℝ → ℝ}
  {height : BootPlane → ℝ}

theorem A_nil (S : ChartSystem) (ε t : ℝ) (x : BootPlane) :
    S.A ε 0 t x = t + ε ^ 2 * S.a 0 t x - S.q 0 t x := by
  simp only [A, ChartJet.clock, ite_true]
  ring

theorem IsSystem.jet_A {V : ℝ → Set BootPlane} (hS : S.IsSystem ε c a b K η V) (hε : ε ≠ 0) :
    IsChartJet ε a b K (S.A ε) :=
  (IsChartJet.clock hε).add ((hS.coef_a.jet.const_mul _).add (hS.jet_q.const_mul _))

private theorem jet_affine {u : ChartJet} (hu : IsChartJet ε a b K u) :
    IsChartJet ε a b K (ChartJet.affine ε u) := by
  have hone : IsChartJet ε a b K (fun s _ _ ↦ if s = 0 then (1 : ℝ) else 0) :=
    ⟨fun _ _ ↦ continuousOn_const,
      fun s _ t _ _ ↦ (hasDerivAt_const t _).congr_deriv (by simp),
      fun s _ t _ j r x ↦ (hasDerivAt_const r _).congr_deriv (by simp)⟩
  exact hone.add (hu.const_mul ε)

/-- The velocity equation of (4.19) differentiated by a word. -/
theorem IsSystem.velocity_word
    (hS : S.IsSystem ε c a b (K + 1) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0)
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) {s : Multiset ChartMixed}
    (hs : card s ≤ K) {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane} (hx : H t < height x) :
    (ε ^ 2)⁻¹ * ChartJet.mul (S.A ε) (S.w.shift none) s t x +
      (∑ j, (S.T₀ j / ε * S.w (some j ::ₘ s) t x +
        ChartJet.mul (S.T₁ j) (S.w.shift (some j)) s t x)) +
      (∑ j, ∑ v, η j v / (2 * ε) * (S.p v (some j ::ₘ s) t x +
        ε * ChartJet.mul S.d ((S.p v).shift (some j)) s t x)) +
      ChartJet.mul S.c S.w s t x + ChartJet.mul S.g (ChartJet.mul S.q S.w) s t x =
      ε ^ 2 * S.f s t x := by
  have up {u : ChartJet} (hu : IsChartJet ε a b (K + 1) u) : IsChartJet ε a b K u :=
    hu.mono (Nat.le_succ K)
  have h₁ := ((up (hS.jet_A hε)).mul (hS.jet_w.shift none)).const_mul (ε ^ 2)⁻¹
  have h₂ := IsChartJet.sum Finset.univ fun j _ ↦ ((hS.jet_w.shift (some j)).const_mul
    (S.T₀ j / ε)).add ((up (hS.coef_T₁ j).jet).mul (hS.jet_w.shift (some j)))
  have h₃ := IsChartJet.sum Finset.univ fun j _ ↦ IsChartJet.sum Finset.univ fun v _ ↦
    (((hS.jet_p v).shift (some j)).add (((up hS.coef_d.jet).mul
      ((hS.jet_p v).shift (some j))).const_mul ε)).const_mul (η j v / (2 * ε))
  have h₄ := (up hS.coef_c.jet).mul (up hS.jet_w)
  have h₅ := (up hS.coef_g.jet).mul ((up hS.jet_q).mul (up hS.jet_w))
  have h₆ := (up hS.coef_f.jet).const_mul (-ε ^ 2)
  have h := ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  have h₀ := h.eq_zero_of_disk hε hH hh (fun t ht x hx ↦ by
    have e := hS.velocity t ht x hx
    simp only [ChartJet.mul_nil, ChartJet.shift, A_nil, cons_zero]
    have e₂ : (1 + ε * S.d 0 t x) / (2 * ε) * (∑ j, ∑ v, η j v * S.p v {some j} t x) =
        ∑ j, ∑ v, η j v / (2 * ε) * (S.p v {some j} t x +
          ε * (S.d 0 t x * S.p v {some j} t x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e₁ : ∑ j, (S.T₀ j / ε + S.T₁ j 0 t x) * S.w {some j} t x =
        ∑ j, (S.T₀ j / ε * S.w {some j} t x + S.T₁ j 0 t x * S.w {some j} t x) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e₁, e₂] at e
    linear_combination e) s hs t ht x hx
  simp only [ChartJet.shift] at h₀
  linear_combination h₀

/-- The gradient equation of (4.19) differentiated by a word. -/
theorem IsSystem.gradient_word
    (hS : S.IsSystem ε c a b (K + 1) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0)
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) {s : Multiset ChartMixed}
    (hs : card s ≤ K) {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane} (hx : H t < height x) (v : Fin 2) :
    (ε ^ 2)⁻¹ * S.p v (none ::ₘ s) t x + (∑ j, η j v / (2 * ε) * (S.w (some j ::ₘ s) t x +
      ε * ChartJet.mul S.d S.w (some j ::ₘ s) t x)) = 0 := by
  have hdw := hS.coef_d.jet.mul hS.jet_w
  have h₁ := ((hS.jet_p v).shift none).const_mul (ε ^ 2)⁻¹
  have h₂ := IsChartJet.sum Finset.univ fun j _ ↦ ((hS.jet_w.shift (some j)).add
    ((hdw.shift (some j)).const_mul ε)).const_mul (η j v / (2 * ε))
  refine (h₁.add h₂).eq_zero_of_disk hε hH hh (fun t ht x hx ↦ ?_) s hs t ht x hx
  have e := hS.gradient t ht x hx v
  simp only [ChartJet.shift]
  rw [Finset.mul_sum] at e
  have e₁ (j : BootLetter) : ChartJet.mul S.d S.w (some j ::ₘ 0) t x =
      S.d 0 t x * S.w {some j} t x + S.d {some j} t x * S.w 0 t x := by
    rw [ChartJet.mul_cons, ChartJet.mul_nil, ChartJet.mul_nil]
    rfl
  simp only [e₁]
  have e₂ : ∑ j, η j v / (2 * ε) * (S.w (some j ::ₘ 0) t x +
      ε * (S.d 0 t x * S.w {some j} t x + S.d {some j} t x * S.w 0 t x)) =
      ∑ j, 1 / (2 * ε) * (η j v * ((1 + ε * S.d 0 t x) * S.w {some j} t x +
        ε * S.d {some j} t x * S.w 0 t x)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (some j ::ₘ 0 : Multiset ChartMixed) = {some j} from rfl]
      ring
  rw [e₂]
  exact e

/-- The identity of the reciprocal differentiated by a word. -/
theorem IsSystem.reciprocal_word (hS : S.IsSystem ε c a b K η fun t ↦ {x | H t < height x})
    (hε : ε ≠ 0) (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) {s : Multiset ChartMixed}
    (hs : card s ≤ K) {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane} (hx : H t < height x) :
    ChartJet.mul (ChartJet.mul (ChartJet.affine ε S.u) (ChartJet.affine ε S.u)) S.q s t x +
      ChartJet.mul (ChartJet.mul (ChartJet.affine ε S.u) S.w) S.q s t x = S.w s t x := by
  have hU := jet_affine hS.coef_u.jet
  have h := (((hU.mul hU).mul hS.jet_q).add ((hU.mul hS.jet_w).mul hS.jet_q)).add
    (hS.jet_w.const_mul (-1))
  have h₀ := h.eq_zero_of_disk hε hH hh (fun t ht x hx ↦ by
    have e := hS.reciprocal t ht x hx
    simp only [ChartJet.mul_nil, ChartJet.affine, ite_true]
    linear_combination e) s hs t ht x hx
  linear_combination h₀

/-- The torus primitive of `T₁` differentiated once in the chart. -/
theorem IsSystem.primitive_letter
    (hS : S.IsSystem ε c a b (K + 2) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0)
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : BootPlane} (hx : H t < height x) (i k : BootLetter) :
    ∑ j, S.T₀ j * S.kT i (some j ::ₘ {some k}) t x =
      S.T₁ i {some k} t x - ε * S.mT i {some k} t x := by
  have up {u : ChartJet} (hu : IsChartJet ε a b (K + 2) u) : IsChartJet ε a b (K + 1) u :=
    hu.mono (Nat.le_succ _)
  have h₁ := IsChartJet.sum Finset.univ fun j _ ↦
    ((hS.coef_kT i).jet.shift (some j)).const_mul (S.T₀ j)
  have h := (h₁.add ((up (hS.coef_T₁ i).jet).const_mul (-1))).add
    ((up (hS.coef_mT i).jet).const_mul ε)
  have h₀ := h.eq_zero_of_disk hε hH hh (fun t ht x hx ↦ by
    have e := hS.primitive_T t ht x hx i
    change ∑ j, S.T₀ j * S.kT i {some j} t x + (-1) * S.T₁ i 0 t x + ε * S.mT i 0 t x = 0
    linear_combination e) {some k} (by rw [Multiset.card_singleton]; omega) t ht x hx
  change ∑ j, S.T₀ j * S.kT i (some j ::ₘ {some k}) t x + (-1) * S.T₁ i {some k} t x +
    ε * S.mT i {some k} t x = 0 at h₀
  linear_combination h₀

end ChartSystem

end NLW
