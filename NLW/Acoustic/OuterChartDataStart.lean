module

public import NLW.Acoustic.OuterChartDataGradient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial data of the outgoing chart system

Section 4.4, (4.24): the scaled derivatives of `w₁` and `p₁` at `s₀ = ε² R₀` in the form used by the
bootstrap. The hypotheses are the comparison of the solution with the transition approximation, the
matching (4.16) of the approximation with the outgoing profile, and the uncanceled mean of the
potentials on the initial slice.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The comparison functions at the initial time. The coefficient and the constant of the
logarithmic layer are `Γ` and `C₂`, the function `β` of (4.16). On the graphs, `velocity` is `R -
R^lay`, `layer` is `R^lay - R^out`, `gradient` is `∇_ω (G - G^lay)` and `gap` is `G^lay - G^out`,
which equals `ε⁴ mean + ε⁵ rest` on the initial slice. -/
structure OuterInitialLayer where
  Γ : InwardTraceParameters → ℝ
  C₂ : InwardTraceParameters → ℝ
  velocity : OuterChartPoint → ℝ
  layer : OuterChartPoint → ℝ
  gradient : Fin 2 → OuterChartPoint → ℝ
  gap : OuterChartPoint → ℝ
  mean : ℝ × ℝ → ℝ
  rest : InwardTraceParameters → ℝ

namespace OuterInitialLayer

/-- The differences to the outgoing profile. -/
@[expose] noncomputable def w (L : OuterInitialLayer) (z : OuterChartPoint) : ℝ :=
  L.velocity z + L.layer z

@[expose] noncomputable def p (L : OuterInitialLayer) (F : OuterFrame) (ε : ℝ) (v : Fin 2)
    (z : OuterChartPoint) : ℝ := L.gradient v z + ε⁻¹ * outerDir (F.Y ε v) L.gap z

/-- The comparison at `s₀ = ε² R₀` through order `n` at one chart point. The constant `T` may depend
on `R₀`; the constants `Γmax`, `D` may not. The field `match_layer` is (4.16) with its derivatives
in `r = s / ε²` and in the chart variables. -/
structure Matches (L : OuterInitialLayer) (n : ℕ) (ε R₀ T Γmax D : ℝ)
    (x : InwardTraceParameters) : Prop where
  smooth_Γ : ContDiff ℝ ∞ L.Γ
  smooth_C₂ : ContDiff ℝ ∞ L.C₂
  smooth_velocity : ContDiff ℝ ∞ L.velocity
  smooth_layer : ContDiff ℝ ∞ L.layer
  smooth_gradient : ∀ v, ContDiff ℝ ∞ (L.gradient v)
  smooth_gap : ContDiff ℝ ∞ L.gap
  smooth_mean : ContDiff ℝ ∞ L.mean
  smooth_rest : ContDiff ℝ ∞ L.rest
  pos_Γ : ∀ x, 0 < L.Γ x
  le_Γ : L.Γ x ≤ Γmax
  jet_Γ : ∀ i, 1 ≤ i → i ≤ n + 1 → ‖iteratedFDeriv ℝ i L.Γ x‖ ≤ D ^ i
  jet_C₂ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i L.C₂ x‖ ≤ D
  velocity_word : ∀ w : List (Option BootLetter), w.length ≤ n →
    |outerChartWord (outerChartLetter ε) w L.velocity (ε ^ 2 * R₀, x)| ≤ T * ε ^ 3
  match_layer : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun q : OuterChartPoint ↦
    L.layer (ε ^ 2 * q.1, q.2) - ε ^ 2 * (outerLayerDefect L.Γ q + L.C₂ q.2)) (R₀, x)‖ ≤
      T * ε ^ 3
  gradient_word : ∀ v, ∀ u : List BootLetter, u.length ≤ n →
    |outerChartWord (outerChartLetter ε) (u.map some) (L.gradient v) (ε ^ 2 * R₀, x)| ≤ T * ε ^ 4
  gap_eq : ∀ y, L.gap (ε ^ 2 * R₀, y) = ε ^ 4 * L.mean y.1 + ε ^ 5 * L.rest y
  mean_word : ∀ u : List BootLetter, u.length ≤ n + 1 →
    |outerChartWord outerChartDirection u (fun y ↦ L.mean y.1) x| ≤ T
  rest_word : ∀ u : List BootLetter, u.length ≤ n + 1 →
    |outerChartWord outerChartDirection u L.rest x| ≤ T

end OuterInitialLayer

private theorem none_mem_toList (s : Multiset ChartMixed) : none ∈ s.toList ↔ chartRadial s ≠ 0 := by
  rw [Multiset.mem_toList, chartRadial, Multiset.count_ne_zero]

/-- Section 4.4, (4.24). For outgoing profiles with bounded scaled derivatives and a solution of the
difference system which matches the transition approximation at `s₀ = ε² R₀`, the scaled derivatives
through order `n` satisfy the four initial bounds. The constant `C` is independent of `R₀`, of `ε`,
and of the constant `T` of the comparison; `ε` is small depending on `R₀` and `T`. Only the bound of
the spatial derivatives of `p₁` contains `T`. -/
theorem OuterProfileBounds.exists_initial_data {P : Type*} {ε : P → ℝ}
    {Ω : P → Set OuterChartPoint} {O : P → OuterProfile} {F : P → OuterFrame} (n : ℕ)
    (h : OuterProfileBounds n ε Ω O F) {Γmax D : ℝ} (hmax : 0 < Γmax) (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ i {R₀ T : ℝ}, 1 ≤ R₀ → 0 ≤ T → T * ε i * R₀ ≤ 1 →
      ∀ {L : OuterInitialLayer} {X : BootPlane} {Ω' : Set OuterChartPoint}, IsOpen Ω' →
      L.Matches (n + 1) (ε i) R₀ T Γmax D (outerChartSection X) →
      (∀ z, (O i).speed (F i) (ε i) z + L.w z ≠ 0) →
      ((O i).system (F i) (ε i) L.w (L.p (F i) (ε i))).Solves (ε i)
        (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) Ω' →
      (ε i ^ 2 * R₀, outerChartSection X) ∈ closure Ω' →
      (ε i ^ 2 * R₀, outerChartSection X) ∈ Ω i →
      ∀ s : Multiset ChartMixed, Multiset.card s ≤ n →
      |outerChartJet (ε i) L.w s (ε i ^ 2 * R₀) X| ≤ C * (ε i ^ 2 * (1 + Real.log R₀)) ∧
      (chartRadial s ≠ 0 →
        |outerChartJet (ε i) L.w s (ε i ^ 2 * R₀) X| ≤ C * (ε i ^ 2 / R₀)) ∧
      ∀ v, (chartRadial s = 0 →
          |outerChartJet (ε i) (L.p (F i) (ε i) v) s (ε i ^ 2 * R₀) X| ≤ C * T * ε i ^ 4) ∧
        (chartRadial s ≠ 0 → |outerChartJet (ε i) (L.p (F i) (ε i) v) s (ε i ^ 2 * R₀) X| ≤
          C * (ε i ^ 3 * (1 + Real.log R₀))) := by
  obtain ⟨B, hB, hvel⟩ := exists_outer_initial_velocity (n + 1) hmax hD
  obtain ⟨H, hH⟩ := h.frame
  obtain ⟨A, hA, hd⟩ := h.bounded_d.nonneg_bound
  have hH₀ : 0 ≤ |H| := abs_nonneg H
  have hF (i) (j) (v) : |outerCoeff ((F i).Y (ε i) v) j| ≤ |H| :=
    ((hH i j).2 v).trans (le_abs_self H)
  refine ⟨B + (2 + 4 * |H|) + 2 ^ (n + 2) * |H| * A * B, by positivity,
    fun i {R₀ T} hR hT hsmall {L X Ω'} hΩ' hL hne hsol hcl hmem s hs ↦ ?_⟩
  have hε := (h.small i).1
  have hε₁ := (h.small i).2
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hlog : 0 ≤ Real.log R₀ := Real.log_nonneg hR
  have hO := h.smooth i
  have hw : ContDiff ℝ ∞ L.w := hL.smooth_velocity.add hL.smooth_layer
  have hp (v) : ContDiff ℝ ∞ (L.p (F i) (ε i) v) := (hL.smooth_gradient v).add
    (contDiff_const.mul (contDiff_outerDir hL.smooth_gap _))
  have hvb := hvel hL.smooth_Γ hL.pos_Γ hL.smooth_C₂ hL.le_Γ
    (fun k h₁ hk ↦ hL.jet_Γ k h₁ (by omega)) (fun k hk ↦ hL.jet_C₂ k (by omega)) hε hR hT hsmall
    hL.smooth_velocity hL.smooth_layer (fun w hw ↦ hL.velocity_word w (by omega))
    fun k hk ↦ hL.match_layer k (by omega)
  have hl : s.toList.length ≤ n := by rwa [Multiset.length_toList]
  have q₀ : 0 ≤ ε i ^ 2 * (1 + Real.log R₀) := by positivity
  have q₁ : 0 ≤ ε i ^ 2 / R₀ := by positivity
  have q₂ : 0 ≤ T * ε i ^ 4 := by positivity
  have q₃ : 0 ≤ ε i ^ 3 * (1 + Real.log R₀) := by positivity
  have c₁ : 0 ≤ 2 + 4 * |H| := by positivity
  have c₂ : 0 ≤ 2 ^ (n + 2) * |H| * A * B := by positivity
  refine ⟨?_, fun hr ↦ ?_, fun v ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩
  · refine (hvb s.toList (by omega)).2.trans (mul_le_mul_of_nonneg_right ?_ q₀)
    linarith only [c₁, c₂]
  · refine ((hvb s.toList (by omega)).1 ((none_mem_toList s).mpr hr)).trans
      (mul_le_mul_of_nonneg_right ?_ q₁)
    linarith only [c₁, c₂]
  · obtain ⟨u, k, hperm, hlen, hk⟩ := outerChart_letters_perm s.toList
    have hk₀ : k = 0 := by
      by_contra h₀
      exact (none_mem_toList s).mp (hk.mpr h₀) hr
    subst hk₀
    have hg : ContDiff ℝ ∞ fun z ↦ (ε i)⁻¹ * outerDir ((F i).Y (ε i) v) L.gap z :=
      contDiff_const.mul (contDiff_outerDir hL.smooth_gap ((F i).Y (ε i) v))
    change |outerChartWord (outerChartLetter (ε i)) s.toList (L.p (F i) (ε i) v)
      (ε i ^ 2 * R₀, outerChartSection X)| ≤ _
    rw [outerChartWord_perm (hp v) hperm, List.replicate_zero, List.append_nil]
    have e : L.p (F i) (ε i) v = fun z ↦ L.gradient v z +
        (ε i)⁻¹ * outerDir ((F i).Y (ε i) v) L.gap z := rfl
    rw [e, outerChartWord_add (hL.smooth_gradient v) hg]
    have h₁ := hL.gradient_word v u (by omega)
    have h₂ := abs_outer_initial_gradient_le hε hH₀ (hF i) hL.smooth_gap hL.smooth_mean
      hL.smooth_rest hL.gap_eq (n := n) (fun u hu ↦ hL.mean_word u (by omega))
      (fun u hu ↦ hL.rest_word u (by omega)) v (u := u) (by omega)
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h₃ : 0 ≤ (B + 2 ^ (n + 2) * |H| * A * B) * (T * ε i ^ 4) := by positivity
    linarith only [h₃]
  · have hU := hO.speed (F := F i) (ε := ε i)
    have hd₁ := hO.d₁ (ε := ε i)
    have hjet : ∀ w : List (Option BootLetter), w.length ≤ n + 1 →
        |outerChartWord (outerChartLetter (ε i)) w ((O i).d (ε i))
          (ε i ^ 2 * R₀, outerChartSection X)| ≤ A := by
      intro w hw
      rw [outerChartWord_letter_eq _ (h.bounded_d.1 i), abs_mul, abs_of_pos (pow_pos hε _)]
      exact (mul_le_mul (pow_le_one₀ hε.le hε₁) (hd w (by omega) i _ hmem) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul A)
    have hwj : ∀ w : List (Option BootLetter), w.length ≤ n + 1 →
        |outerChartWord (outerChartLetter (ε i)) w L.w (ε i ^ 2 * R₀, outerChartSection X)| ≤
          B * (ε i ^ 2 * (1 + Real.log R₀)) := fun w hw ↦ (hvb w hw).2
    have hS : ((O i).system (F i) (ε i) L.w (L.p (F i) (ε i))).Smooth :=
      hO.system (h.ne_zero i) hw hp hne
    have hz := hsol.abs_word_radial_gradient_le hS hΩ' hε hcl hA (by positivity) hH₀ (hF i)
      hjet hwj v (w := s.toList) (by omega) ((none_mem_toList s).mpr hr)
    refine hz.trans ?_
    have h₃ : 0 ≤ (B + (2 + 4 * |H|)) * (ε i ^ 3 * (1 + Real.log R₀)) := by positivity
    linarith only [h₃]

end NLW
