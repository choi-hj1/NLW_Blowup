module

public import NLW.Radial.PrincipalSmallFactor

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages along the two torus directions

Section 5.4, (5.36), and Lemma B.1(ii). The outer average is taken along the two unit directions of
the torus, while the coefficients are differentiated only along `∂_Ω`, a combination of the two. The
averages gain the derivatives along both directions; this uses only the test operator. The
derivative `∂_Ω` is then gained through difference quotients, since the translation along `∂_Ω` is
the product of two translations along the unit directions.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

variable {ι κ κ₀ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Y : SmallFrame ι H} {Z : κ → AcousticTranslationFlow H} {j : κ₀ → κ} {τ M : ℝ} {B B' : H →L[ℝ] H}

/-- The frame with additional directions, whose flows are among the additional flows. -/
@[expose] def SmallFrame.extend (Y : SmallFrame ι H) (Z : κ → AcousticTranslationFlow H)
    (j : κ₀ → κ) : SmallFrame (ι ⊕ κ₀) H where
  flow := Sum.elim Y.flow fun i => Z (j i)
  weight := Sum.elim Y.weight fun _ => 0

theorem SmallTestOperator.of_extend {S : H →L[ℝ] H} {P : ℝ}
    (h : SmallTestOperator (Y.extend Z j) Z S P) : SmallTestOperator Y Z S P where
  norm_le := h.norm_le
  symm := h.symm
  lip i := h.lip (Sum.inl i)
  lip_aux := h.lip_aux

theorem SmallTestOperator.extend {S : H →L[ℝ] H} {P : ℝ} (h : SmallTestOperator Y Z S P) :
    SmallTestOperator (Y.extend Z j) Z S P where
  norm_le := h.norm_le
  symm := h.symm
  lip i := by
    rcases i with i | i
    · exact h.lip i
    · exact h.lip_aux (j i)
  lip_aux := h.lip_aux

section Gain

private theorem continuous_orbit' (U : AcousticTranslationFlow H) (w : H) :
    Continuous fun t => U.act t w :=
  U.continuous_act.comp (continuous_id.prodMk continuous_const)

variable [CompleteSpace H]

/-- An operator that is bounded on the derivatives along a flow is bounded on the increments. -/
private theorem norm_increment_le {T : H →L[ℝ] H} {U : AcousticTranslationFlow H} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ u u', HasDerivAt (fun t => U.act t u) u' 0 → ‖T u'‖ ≤ C * ‖u‖) (a : ℝ)
    (w : H) : ‖T (U.act a w - w)‖ ≤ C * (|a| * ‖w‖) := by
  have hc := continuous_orbit' U w
  let W : H := ∫ s in (0 : ℝ)..a, U.act s w
  have hW : HasDerivAt (fun t => U.act t W) (U.act a w - w) 0 := by
    let F : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, U.act s w
    have hF (t : ℝ) : HasDerivAt F (U.act t w) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h₁ : HasDerivAt (fun t => F (a + t) - F t) (U.act a w - w) 0 := by
      have h₂ : HasDerivAt (fun t => F (a + t)) (U.act a w) 0 := by
        have h₃ : HasDerivAt F (U.act a w) (a + 0) := by
          rw [add_zero]
          exact hF a
        exact h₃.comp_const_add a 0
      have h₄ := hF 0
      rw [U.act_zero] at h₄
      exact h₂.sub h₄
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change U.act t W = F (a + t) - F t
    have h₅ : U.act t W = ∫ s in (0 : ℝ)..a, U.act (s + t) w := by
      change (U.act t).toContinuousLinearMap (∫ s in (0 : ℝ)..a, U.act s w) = _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable 0 a)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      change U.act t (U.act s w) = U.act (s + t) w
      rw [add_comm, U.act_add]
    rw [h₅, intervalIntegral.integral_comp_add_right (fun s => U.act s w), zero_add]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  refine (h _ _ hW).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h₆ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := ‖w‖)
    (f := fun s => U.act s w) fun s _ => ((U.act s).norm_map w).le
  rwa [sub_zero, mul_comm] at h₆

/-- An operator which is bounded on the derivatives along two flows is bounded on the
derivatives along a flow whose translations are products of translations along the two. -/
theorem norm_deriv_le_of_two_flows {T : H →L[ℝ] H} {U U' D : AcousticTranslationFlow H}
    {a a' C : ℝ} (hC : 0 ≤ C) (hD : ∀ t u, D.act t u = U.act (a * t) (U'.act (a' * t) u))
    (h : ∀ u u', HasDerivAt (fun t => U.act t u) u' 0 → ‖T u'‖ ≤ C * ‖u‖)
    (h' : ∀ u u', HasDerivAt (fun t => U'.act t u) u' 0 → ‖T u'‖ ≤ C * ‖u‖) {u u' : H}
    (hu : HasDerivAt (fun t => D.act t u) u' 0) : ‖T u'‖ ≤ (|a| + |a'|) * C * ‖u‖ := by
  have hlim : Tendsto (fun t : ℝ => T (t⁻¹ • (D.act t u - u))) (𝓝[≠] 0) (𝓝 (T u')) := by
    have h₁ := hasDerivAt_iff_tendsto_slope_zero.1 hu
    simp only [zero_add, D.act_zero] at h₁
    exact (T.continuous.tendsto u').comp h₁
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < |t| := abs_pos.2 ht
  have h₁ := norm_increment_le hC h (a * t) (U'.act (a' * t) u)
  have h₂ := norm_increment_le hC h' (a' * t) u
  rw [(U'.act _).norm_map] at h₁
  have h₃ : T (D.act t u - u) = T (U.act (a * t) (U'.act (a' * t) u) - U'.act (a' * t) u) +
      T (U'.act (a' * t) u - u) := by rw [hD, ← map_add, sub_add_sub_cancel]
  rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht', h₃]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [abs_mul, abs_mul]
  ring

end Gain

section Extend

variable [CompleteSpace H]

/-- A factor that commutes with the additional flows is a factor for the extended frame. -/
theorem SmallRegularFactor.extend (hB : SmallRegularFactor Y Z τ M B B')
    (hc : ∀ i t u, (Z (j i)).act t (B u) = B ((Z (j i)).act t u))
    (hc' : ∀ i t u, (Z (j i)).act t (B' u) = B' ((Z (j i)).act t u)) :
    SmallRegularFactor (Y.extend Z j) Z τ (2 * M) B B' := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hB.norm_le
  have hle : M ≤ 2 * M := by linarith
  have hflow (i : κ₀) (R : H →L[ℝ] H) (hR : ∀ t u, (Z (j i)).act t (R u) = R ((Z (j i)).act t u))
      (u u' : H) (h : (Y.extend Z j).deriv (Sum.inr i) u u') :
      (Y.extend Z j).deriv (Sum.inr i) (R u) (R u') := by
    have h₁ : HasDerivAt (fun t => (Z (j i)).act t u) (u' + 0) 0 := h
    change HasDerivAt (fun t => (Z (j i)).act t (R u)) (R u' + 0) 0
    rw [add_zero] at h₁ ⊢
    simp only [hR]
    exact R.hasFDerivAt.comp_hasDerivAt 0 h₁
  refine ⟨hB.norm_le.trans hle, hB.norm_adj_le.trans hle, hB.adj, ?_, ?_, fun S P hS => ?_,
    fun S P hS i => ?_⟩
  · rintro (i | i) u u' h
    · exact hB.deriv i u u' h
    · exact hflow i B (hc i) u u' h
  · rintro (i | i)
    · exact (hB.adj_comm i).mono hle
    · exact (smallComm_of_deriv (hflow i B' (hc' i))).mono (by linarith)
  · refine (hB.width hS.of_extend).trans ?_
    have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hP) (abs_nonneg τ)
  · have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    rcases i with i | i
    · exact (hB.comm hS.of_extend i).mono (mul_le_mul_of_nonneg_right hle hP)
    · have hSc : SmallComm ((Y.extend Z j).deriv (Sum.inr i)) S P := by
        have h := (hS.lip_aux (j i)).smallComm (L := 0) (d := 0) fun u => by
          simp
        rwa [add_zero] at h
      have h₁ := ((smallComm_of_deriv (hflow i B' (hc' i))).comp hSc le_rfl).sub
        (hSc.comp (smallComm_of_deriv (hflow i B (hc i))) hP)
      refine h₁.mono ?_
      have h₂ := mul_le_mul_of_nonneg_right hB.norm_adj_le hP
      have h₃ := mul_le_mul_of_nonneg_left hB.norm_le hP
      linarith only [h₂, h₃]

variable (k : AcousticAverageProfile) {Λ : ℝ}

/-- The constant of the average along three central flows times a factor with constant `M`. -/
@[expose] noncomputable def smallThreeConstant (Λ M : ℝ) : ℝ :=
  smallFactorConstant k Λ (4 * (3 + 4 * Λ) * (4 * (3 + 4 * Λ) * M))

/-- The product of the averages along three central flows and of a further factor of the same
width is an average for the three test derivatives, uniformly in the width. -/
theorem SmallRegularFactor.regularizer_three_flows {r o o' : ι} (hr : Y.Central r)
    (ho : Y.Central o) (ho' : Y.Central o') (hB : SmallRegularFactor Y Z τ M B B')
    (hc : ∀ i ∈ ({r, o, o'} : Set ι), ∀ t u, (Y.flow i).act t (B u) = B ((Y.flow i).act t u))
    (hc' : ∀ i ∈ ({r, o, o'} : Set ι), ∀ t u, (Y.flow i).act t (B' u) = B' ((Y.flow i).act t u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM : 0 ≤ M) :
    SmallRegularizer Y Z {r, o, o'} (smallThreeConstant k Λ M)
      (((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp (((Y.flow o').average k τ).comp B)))
      (((Y.flow r).average k τ).comp
        (((Y.flow o).average k τ).comp (((Y.flow o').average k τ).comp B'))) := by
  have hrm : r ∈ ({r, o, o'} : Set ι) := by simp
  have hom : o ∈ ({r, o, o'} : Set ι) := by simp
  have hom' : o' ∈ ({r, o, o'} : Set ι) := by simp
  have hM' : 0 ≤ 4 * (3 + 4 * Λ) * M := by positivity
  have hcomm {i l : ι} (hl : Y.Central l) {E : H →L[ℝ] H}
      (hE : ∀ t u, (Y.flow i).act t (E u) = E ((Y.flow i).act t u)) (t : ℝ) (u : H) :
      (Y.flow i).act t (((Y.flow l).average k τ).comp E u) =
        ((Y.flow l).average k τ).comp E ((Y.flow i).act t u) := by
    change (Y.flow i).act t ((Y.flow l).average k τ (E u)) = (Y.flow l).average k τ (E _)
    rw [(smallFactor_average k hl τ).comm_flow, hE]
  have two {l l' : ι} (hl : Y.Central l) (hl' : Y.Central l') (hlm : l ∈ ({r, o, o'} : Set ι))
      (hlm' : l' ∈ ({r, o, o'} : Set ι)) :=
    (hB.average_mul k hl' (hc l' hlm') (hc' l' hlm') hΛ hΛ₀ hM).regularizer_two_flows k hr hl
      (fun i hi => hcomm hl' (hc i (by rcases hi with rfl | rfl; exacts [hrm, hlm])))
      (fun i hi => hcomm hl' (hc' i (by rcases hi with rfl | rfl; exacts [hrm, hlm]))) hΛ hΛ₀ hM'
  have h₁ := two ho ho' hom hom'
  have h₂ := two ho' ho hom' hom
  have he (E : H →L[ℝ] H) : ((Y.flow o').average k τ).comp (((Y.flow o).average k τ).comp E) =
      ((Y.flow o).average k τ).comp (((Y.flow o').average k τ).comp E) := by
    ext1 u
    exact average_apply_comm k ((smallFactor_average k ho τ).comm_flow o') τ (E u)
  rw [he, he] at h₂
  refine ⟨h₁.norm_le, h₁.norm_adj_le, h₁.adj, h₁.deriv, h₁.comm, ?_⟩
  rintro S P hS l (rfl | rfl | rfl)
  · exact h₁.gain hS _ (by simp)
  · exact h₁.gain hS _ (by simp)
  · exact h₂.gain hS _ (by simp)

/-- An average for the extended frame, for the test derivatives along a direction `r` of the
frame and along two additional directions, is an average for the frame itself and for the
derivatives along `r` and along a direction `o` whose translations are products of translations
along the additional directions. -/
theorem SmallRegularizer.of_extend {j : Fin 2 → κ} {r o : ι} {Q Q' : H →L[ℝ] H} {a a' : ℝ}
    (hQ : SmallRegularizer (Y.extend Z j) Z {Sum.inl r, Sum.inr 0, Sum.inr 1} M Q Q')
    (hw : Y.weight o = 0)
    (hD : ∀ t u, (Y.flow o).act t u = (Z (j 0)).act (a * t) ((Z (j 1)).act (a' * t) u)) :
    SmallRegularizer Y Z {r, o} ((1 + |a| + |a'|) * M) Q Q' := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hQ.norm_le
  have hle : M ≤ (1 + |a| + |a'|) * M :=
    le_mul_of_one_le_left hM (by linarith [abs_nonneg a, abs_nonneg a'])
  refine ⟨hQ.norm_le.trans hle, hQ.norm_adj_le.trans hle, hQ.adj,
    fun i => hQ.deriv (Sum.inl i), fun S P hS i => (hQ.comm hS.extend (Sum.inl i)).mono
      (mul_le_mul_of_nonneg_right hle ((norm_nonneg _).trans hS.norm_le)), ?_⟩
  rintro S P hS l hl u u' hu
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hzero (i : Fin 2) (u u' : H) (h : HasDerivAt (fun t => (Z (j i)).act t u) u' 0) :
      ‖(Q'.comp S - S.comp Q) u'‖ ≤ M * P * ‖u‖ := by
    refine hQ.gain hS.extend (Sum.inr i) (by fin_cases i <;> simp) ?_
    change HasDerivAt (fun t => (Z (j i)).act t u) (u' + 0) 0
    rwa [add_zero]
  have hMP : 0 ≤ M * P * ‖u‖ := by positivity
  rcases hl with rfl | rfl
  · refine (hQ.gain hS.extend (Sum.inl l) (by simp) hu).trans ?_
    have := mul_le_mul_of_nonneg_right hle (mul_nonneg hP (norm_nonneg u))
    linarith only [this]
  · have h₁ : HasDerivAt (fun t => (Y.flow l).act t u) (u' + Y.weight l u) 0 := hu
    rw [hw, zero_apply, add_zero] at h₁
    refine (norm_deriv_le_of_two_flows (by positivity) hD (hzero 0) (hzero 1) h₁).trans ?_
    linarith only [hMP]

end Extend

end NLW
