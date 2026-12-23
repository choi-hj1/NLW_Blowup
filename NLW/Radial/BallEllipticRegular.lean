module

public import NLW.Radial.BallEllipticCoefficients

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regularity of the chart coefficients from bounds of the profiles

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). The coefficients of `L_b` in a
unit chart are smooth, and their derivatives of order at most `n` at a point are bounded by a fixed
power of one bound of the derivatives of `v`, of `α / (1 - v²)` and of the velocity field at that
point.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

section Profiles

variable {α Λ R : ℝ} {v : ℝ → ℝ} {n : ℕ}

theorem contDiff_ballRatio (hv : ContDiff ℝ ∞ v) (hd : ∀ s, 1 - v s ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (ballRatio α v) := contDiff_const.div (contDiff_const.sub (hv.pow 2)) hd

theorem even_ballRatio (ho : Function.Odd v) : Function.Even (ballRatio α v) := fun r => by
  simp only [ballRatio, ho r, neg_sq]

theorem contDiff_ballRatioSlope (hv : ContDiff ℝ ∞ v) (hd : ∀ s, 1 - v s ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (ballRatioSlope α v) :=
  (contDiff_infty_iff_deriv.1 ((contDiff_ballRatio hv hd).mul hv)).2

theorem even_ballRatioSlope (ho : Function.Odd v) :
    Function.Even (ballRatioSlope α v) := by
  intro r
  have hodd : (fun s => ballRatio α v (-s) * v (-s)) = -fun s => ballRatio α v s * v s := by
    funext s
    simp only [Pi.neg_apply, even_ballRatio (α := α) ho s, ho s, mul_neg]
  have h := deriv_comp_neg (fun s => ballRatio α v s * v s) r
  simp only [hodd, deriv.neg] at h
  exact (neg_inj.mp h).symm

private theorem ballRatio_jets (hv : ContDiff ℝ ∞ v) (hd : ∀ s, 1 - v s ^ 2 ≠ 0) {s : ℝ}
    (h : BallPointJetLe n (fun t => α / (1 - v t ^ 2)) s Λ) :
    BallPointJetLe n (ballRatio α v) s (2 * Λ) := by
  have hc : ContDiff ℝ ∞ fun t => α / (1 - v t ^ 2) :=
    contDiff_const.div (contDiff_const.sub (hv.pow 2)) hd
  have h₂ := h.add hc hc h
  have he : ballRatio α v = fun t => α / (1 - v t ^ 2) + α / (1 - v t ^ 2) := by
    funext t
    rw [ballRatio]
    ring
  rw [he]
  exact h₂.mono le_rfl (by linarith)

private theorem ballRatioSlope_jets (hv : ContDiff ℝ ∞ v) (hd : ∀ s, 1 - v s ^ 2 ≠ 0) {s : ℝ}
    (h : BallPointJetLe (n + 1) (fun t => α / (1 - v t ^ 2)) s Λ)
    (hvj : BallPointJetLe (n + 1) v s Λ) :
    BallPointJetLe n (ballRatioSlope α v) s (2 ^ (n + 1) * (2 * Λ * Λ)) := by
  have h₁ := (ballRatio_jets hv hd h).mul (contDiff_ballRatio hv hd) hv hvj
  rw [ballPointJetLe_real_iff] at h₁ ⊢
  intro j hj
  have := h₁ (j + 1) (by omega)
  rwa [iteratedDeriv_succ'] at this

private theorem ballTime_jets (hv : ContDiff ℝ ∞ v) {s : ℝ} (hvj : BallPointJetLe n v s Λ) :
    BallPointJetLe n (fun t => 1 - v t ^ 2) s (1 + 2 ^ n * (Λ * Λ)) := by
  have h := (BallPointJetLe.const n s (1 : ℝ)).sub contDiff_const (hv.mul hv) (hvj.mul hv hv hvj)
  simp only [norm_one, ← pow_two] at h ⊢
  exact h

end Profiles

private theorem inner_jets {n : ℕ} {x : Space} {Λ : ℝ} {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (h : BallPointJetLe n V x Λ) (k : Fin 3) :
    BallPointJetLe n (fun z => ⟪V z, ballFrame k⟫) x Λ := by
  have h₁ := h.clm hV (innerSL ℝ (ballFrame k))
  have h₂ : ‖innerSL ℝ (ballFrame k)‖ = 1 := (innerSL_apply_norm _ _).trans (norm_ballFrame k)
  rw [h₂, one_mul] at h₁
  simpa only [innerSL_apply_apply, real_inner_comm] using h₁

private theorem contDiff_inner {V : Space → Space} (hV : ContDiff ℝ ∞ V) (k : Fin 3) :
    ContDiff ℝ ∞ fun z => ⟪V z, ballFrame k⟫ := hV.inner ℝ contDiff_const

private theorem id_jets (n : ℕ) {x : Space} (hx : ‖x‖ ≤ 1) :
    BallPointJetLe n (fun z : Space => z) x 1 := by
  intro i hi
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]; exact hx
  · have h₀ : fderiv ℝ (fun z : Space => z) = fun _ => ContinuousLinearMap.id ℝ Space :=
      funext fun z => fderiv_fun_id
    rw [← norm_iteratedFDeriv_fderiv, h₀]
    exact (BallPointJetLe.const i x _ i le_rfl).trans ContinuousLinearMap.norm_id_le

/-- Smoothness of the chart coefficients of `L_b`. -/
theorem contDiff_ballOperatorData {α : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) (hd : ∀ s, 1 - v s ^ 2 ≠ 0) (y : Space) :
    (∀ i, ContDiff ℝ ∞ ((ballOperatorData α v y).second i)) ∧
      (∀ k, ContDiff ℝ ∞ ((ballOperatorData α v y).first k)) ∧
      (∀ k, ContDiff ℝ ∞ ((ballOperatorData α v y).mixed k)) ∧
      ContDiff ℝ ∞ (ballOperatorData α v y).time := by
  have hV := contDiff_acousticChartVelocity hv ho y
  have hi (k : Fin 3) := contDiff_inner hV k
  have hx (k : Fin 3) : ContDiff ℝ ∞ fun z : Space => ⟪z, ballFrame k⟫ := contDiff_inner contDiff_id k
  have hDV : ContDiff ℝ ∞ fun z => fderiv ℝ (acousticChartVelocity v y) z
      (acousticChartVelocity v y z) := (hV.fderiv_right (by simp)).clm_apply hV
  have hq := contDiff_even_comp_acousticChartRadius (contDiff_ballRatio (α := α) hv hd)
    (even_ballRatio ho) y
  have hs := contDiff_even_comp_acousticChartRadius (contDiff_ballRatioSlope (α := α) hv hd)
    (even_ballRatioSlope ho) y
  have ht := contDiff_even_comp_acousticChartRadius (g := fun s => 1 - v s ^ 2)
    (contDiff_const.sub (hv.pow 2)) (fun s => by simp only [ho s, neg_sq]) y
  exact ⟨fun i => (contDiff_const.add ((hx _).mul (hx _))).sub (hq.mul ((hi _).mul (hi _))),
    fun k => (contDiff_const.mul (hx k)).neg.add ((hq.mul (contDiff_inner hDV k)).add
      (hs.mul (hi k))), fun k => contDiff_const.mul (hi k), contDiff_const.mul ht⟩

private theorem second_arith {Λ E a : ℝ} (hΛ : 1 ≤ Λ) (ha : 0 ≤ a) (hE : 0 ≤ E) :
    1 + a * (1 * 1) + a * (E * (2 * Λ) * (a * (Λ * Λ))) ≤ (1 + a + 2 * a * a * E) * Λ ^ 4 := by
  have h₃ : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have h₁ : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  calc
    _ = (1 + a) * 1 + 2 * a * a * E * Λ ^ 3 := by ring
    _ ≤ (1 + a) * Λ ^ 4 + 2 * a * a * E * Λ ^ 4 := by gcongr
    _ = _ := by ring

private theorem first_arith {Λ E a b : ℝ} (hΛ : 1 ≤ Λ) (ha : 0 ≤ a) (hE : 0 ≤ E) (hb : 0 ≤ b) :
    a * (3 * 1) + (a * (E * (2 * Λ) * (a * (Λ * Λ))) + a * (E * (b * (2 * Λ * Λ)) * Λ)) ≤
      (3 * a + 2 * a * a * E + 2 * a * b * E) * Λ ^ 4 := by
  have h₃ : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have h₁ : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  calc
    _ = 3 * a * 1 + (2 * a * a * E + 2 * a * b * E) * Λ ^ 3 := by ring
    _ ≤ 3 * a * Λ ^ 4 + (2 * a * a * E + 2 * a * b * E) * Λ ^ 4 := by gcongr
    _ = _ := by ring

/-- All derivatives of the chart coefficients of `L_b` of order at most `n` at a point
of the unit chart, in terms of the profiles on the radial interval of the point
and the velocity field at the point. -/
theorem exists_ballOperatorData_jets (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (α : ℝ) (v : ℝ → ℝ), 0 ≤ α → α ≤ 1 / 2 →
    ContDiff ℝ ∞ v → Function.Odd v → (∀ s, 1 - v s ^ 2 ≠ 0) → ∀ (x y : Space) (Λ : ℝ), 1 ≤ Λ →
    ‖x‖ ≤ 1 → (∀ s, 0 ≤ s → s ≤ max 1 (acousticChartRadius y x) →
      BallPointJetLe (2 * n + 1) v s Λ ∧
        BallPointJetLe (2 * n + 1) (fun t => α / (1 - v t ^ 2)) s Λ) →
    BallPointJetLe (n + 1) (acousticChartVelocity v y) x Λ →
    (∀ i, BallPointJetLe n ((ballOperatorData α v y).second i) x (C * Λ ^ 4)) ∧
      (∀ k, BallPointJetLe n ((ballOperatorData α v y).first k) x (C * Λ ^ 4)) ∧
      (∀ k, BallPointJetLe n ((ballOperatorData α v y).mixed k) x (C * Λ ^ 4)) ∧
      BallPointJetLe n (ballOperatorData α v y).time x (C * Λ ^ 4) := by
  obtain ⟨E, hE, he⟩ := exists_iteratedFDeriv_even_chartRadius_le n
  let a : ℝ := 2 ^ n
  let b : ℝ := 2 ^ (2 * n + 1)
  have ha : 1 ≤ a := one_le_pow₀ one_le_two
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hb : 1 ≤ b := one_le_pow₀ one_le_two
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  refine ⟨1 + a + 3 * a + 2 * a * a * E + 2 * a * b * E + 4 * a + a * (2 * (E * (1 + b))), by
    have : (0 : ℝ) ≤ 3 * a + 2 * a * a * E + 2 * a * b * E + 4 * a + a * (2 * (E * (1 + b))) := by
      positivity
    linarith only [this, ha₀], ?_⟩
  intro α v hα hα₁ hv ho hd x y Λ hΛ hx hprof hVj
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛ₄ : (0 : ℝ) ≤ Λ ^ 4 := pow_nonneg hΛ₀ 4
  have hV := contDiff_acousticChartVelocity hv ho y
  have hV₀ := hVj.mono (Nat.le_succ n) le_rfl
  have hDV := hVj.fderiv_self hV
  have hDVs : ContDiff ℝ ∞ fun z => fderiv ℝ (acousticChartVelocity v y) z
      (acousticChartVelocity v y z) := (hV.fderiv_right (by simp)).clm_apply hV
  have hX (k : Fin 3) := inner_jets contDiff_id (id_jets n hx) k
  have hXs (k : Fin 3) : ContDiff ℝ ∞ fun z : Space => ⟪z, ballFrame k⟫ := contDiff_inner contDiff_id k
  have cq := contDiff_even_comp_acousticChartRadius (contDiff_ballRatio (α := α) hv hd)
    (even_ballRatio ho) y
  have cs := contDiff_even_comp_acousticChartRadius (contDiff_ballRatioSlope (α := α) hv hd)
    (even_ballRatioSlope ho) y
  have hte : Function.Even fun s => 1 - v s ^ 2 := fun s => by simp only [ho s, neg_sq]
  have hts : ContDiff ℝ ∞ fun s => 1 - v s ^ 2 := contDiff_const.sub (hv.pow 2)
  have ct := contDiff_even_comp_acousticChartRadius hts hte y
  have hq : BallPointJetLe n (fun z => ballRatio α v (acousticChartRadius y z)) x (E * (2 * Λ)) :=
    he _ (contDiff_ballRatio hv hd) (even_ballRatio ho) x y _ hx fun j hj s hs₀ hs₁ =>
      ballPointJetLe_real_iff.mp (ballRatio_jets hv hd (hprof s hs₀ hs₁).2) j (by omega)
  have hs : BallPointJetLe n (fun z => ballRatioSlope α v (acousticChartRadius y z)) x
      (E * (b * (2 * Λ * Λ))) :=
    he _ (contDiff_ballRatioSlope hv hd) (even_ballRatioSlope ho) x y _ hx fun j hj s hs₀ hs₁ =>
      ballPointJetLe_real_iff.mp
        (ballRatioSlope_jets hv hd (hprof s hs₀ hs₁).2 (hprof s hs₀ hs₁).1) j hj
  have ht : BallPointJetLe n (fun z => 1 - v (acousticChartRadius y z) ^ 2) x
      (E * (1 + b * (Λ * Λ))) :=
    he _ hts hte x y _ hx fun j hj s hs₀ hs₁ =>
      ballPointJetLe_real_iff.mp (ballTime_jets hv (hprof s hs₀ hs₁).1) j (by omega)
  have hmono {c : ℝ} (h : c ≤ 1 + a + 3 * a + 2 * a * a * E + 2 * a * b * E + 4 * a +
      a * (2 * (E * (1 + b)))) := mul_le_mul_of_nonneg_right h hΛ₄
  have p₁ : 0 ≤ a * a * E := by positivity
  have p₂ : 0 ≤ a * b * E := by positivity
  have p₃ : 0 ≤ a * (2 * (E * (1 + b))) := by positivity
  have hΛ₁ : Λ ≤ Λ ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have hΛ₂ : Λ * Λ ≤ Λ ^ 4 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hΛ (by norm_num)
  refine ⟨fun i => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · have hδ : BallPointJetLe n (fun _ : Space => if i.1 = i.2 then (1 : ℝ) else 0) x 1 :=
      (BallPointJetLe.const n x _).mono le_rfl (by split_ifs <;> simp)
    have h₁ := hδ.add contDiff_const ((hXs i.1).mul (hXs i.2)) ((hX i.1).mul (hXs i.1) (hXs i.2) (hX i.2))
    have h₂ := hq.mul cq ((contDiff_inner hV i.1).mul (contDiff_inner hV i.2))
      ((inner_jets hV hV₀ i.1).mul (contDiff_inner hV i.1) (contDiff_inner hV i.2)
        (inner_jets hV hV₀ i.2))
    refine (h₁.sub (contDiff_const.add ((hXs i.1).mul (hXs i.2)))
      (cq.mul ((contDiff_inner hV i.1).mul (contDiff_inner hV i.2))) h₂).mono le_rfl ?_
    exact (second_arith hΛ ha₀ hE).trans (hmono (by linarith only [p₂, p₃, ha₀]))
  · have h₃ : BallPointJetLe n (fun z : Space => 3 * ⟪z, ballFrame k⟫) x (a * (3 * 1)) :=
      ((BallPointJetLe.const n x (3 : ℝ)).mono le_rfl (by norm_num)).mul contDiff_const (hXs k) (hX k)
    have h₄ := hq.mul cq (contDiff_inner hDVs k) (inner_jets hDVs hDV k)
    have h₅ := hs.mul cs (contDiff_inner hV k) (inner_jets hV hV₀ k)
    refine (h₃.neg.add (contDiff_const.mul (hXs k)).neg ((cq.mul (contDiff_inner hDVs k)).add
      (cs.mul (contDiff_inner hV k))) (h₄.add (cq.mul (contDiff_inner hDVs k))
        (cs.mul (contDiff_inner hV k)) h₅)).mono le_rfl ?_
    exact (first_arith hΛ ha₀ hE hb₀).trans (hmono (by linarith only [p₃, ha₀]))
  · have hc : BallPointJetLe n (fun _ : Space => 2 * (1 + 2 * α)) x 4 :=
      (BallPointJetLe.const n x _).mono le_rfl (by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith only [hα₁])
    refine (hc.mul contDiff_const (contDiff_inner hV k) (inner_jets hV hV₀ k)).mono le_rfl ?_
    calc
      a * (4 * Λ) = 4 * a * Λ := by ring
      _ ≤ 4 * a * Λ ^ 4 := by gcongr
      _ ≤ _ := hmono (by linarith only [p₁, p₂, p₃, ha₀])
  · have hc : BallPointJetLe n (fun _ : Space => 1 + 2 * α) x 2 :=
      (BallPointJetLe.const n x _).mono le_rfl (by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith only [hα₁])
    refine (hc.mul contDiff_const ct ht).mono le_rfl ?_
    calc
      a * (2 * (E * (1 + b * (Λ * Λ)))) ≤ a * (2 * (E * (Λ ^ 4 + b * Λ ^ 4))) := by
        gcongr
        exact one_le_pow₀ hΛ
      _ = a * (2 * (E * (1 + b))) * Λ ^ 4 := by ring
      _ ≤ _ := hmono (by linarith only [p₁, p₂, ha₀])

/-- The second-order coefficients at a point represent the principal symbol. -/
theorem ballOperatorData_symbol (α : ℝ) (v : ℝ → ℝ) (x y p : Space) :
    ∑ i, (ballOperatorData α v y).second i x * ⟪p, ballFrame i.1⟫ * ⟪p, ballFrame i.2⟫ =
      acousticChartSpatialSymbol α v y x p := by
  have hs (u : Space) : ⟪u, p⟫ = ∑ k, ⟪u, ballFrame k⟫ * ⟪p, ballFrame k⟫ := by
    conv_lhs => rw [ballFrame_expansion p, inner_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]
  have hn : ‖p‖ ^ 2 = ∑ k, ⟪p, ballFrame k⟫ * ⟪p, ballFrame k⟫ := by
    rw [← real_inner_self_eq_norm_sq, hs p]
  rw [acousticChartSpatialSymbol, hn, hs x, hs (acousticChartVelocity v y x)]
  simp only [ballOperatorData, ballRatio, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, reduceIte, Fin.reduceEq]
  ring

end NLW
