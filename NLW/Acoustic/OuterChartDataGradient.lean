module

public import NLW.Acoustic.OuterChartDataInitial

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial gradient of the outgoing difference system

Section 4.4, (4.24): the two bounds at `s₀ = ε² R₀` for `p₁`. Given bounds of `d_B` and `w₁`, the
second equation of (4.19) bounds the words of `p₁` which contain `ε² ∂ₛ`. Given that the potential
gap on the initial slice is `ε⁴ m(y) + ε⁵ E` with bounded `m` and `E`, the spatial words of its
scaled gradient are `O(ε⁴)`. The bounds of `w₁` are in `OuterChartDataInitial`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- Section 4.4, the fourth bound of (4.24): by the second equation a word of `p₁` with a letter `ε²
∂ₛ` is `ε` times words of `d_B w₁`. The equation is used on an open region whose closure contains
the point. -/
theorem OuterChartSystem.Solves.abs_word_radial_gradient_le {S : OuterChartSystem} {ε : ℝ}
    {η : BootLetter → Fin 2 → ℝ} {Ω : Set OuterChartPoint} (h : S.Solves ε η Ω) (hS : S.Smooth)
    (hΩ : IsOpen Ω) (hε : 0 < ε) {z : OuterChartPoint} (hz : z ∈ closure Ω) {n : ℕ} {A B H : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hη : ∀ j v, |η j v| ≤ H)
    (hd : ∀ w : List (Option BootLetter), w.length ≤ n + 1 →
      |outerChartWord (outerChartLetter ε) w S.d z| ≤ A)
    (hw : ∀ w : List (Option BootLetter), w.length ≤ n + 1 →
      |outerChartWord (outerChartLetter ε) w S.w z| ≤ B)
    (v : Fin 2) {w : List (Option BootLetter)} (hl : w.length ≤ n + 1) (hn : none ∈ w) :
    |outerChartWord (outerChartLetter ε) w (S.p v) z| ≤ 2 ^ (n + 2) * H * A * (ε * B) := by
  obtain ⟨u, hu⟩ := List.append_of_mem hn
  obtain ⟨u', rfl⟩ := hu
  have hdw : ContDiff ℝ ∞ fun q ↦ S.d q * S.w q := hS.d.mul hS.w
  have hperm : (u ++ none :: u').Perm ((u ++ u') ++ [none]) := by
    refine List.perm_middle.trans ?_
    simpa using List.perm_append_comm (l₁ := [none]) (l₂ := u ++ u')
  have hlen : (u ++ u').length ≤ n := by
    have := hperm.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this hl ⊢
    omega
  set W := u ++ u'
  rw [outerChartWord_perm (hS.p v) hperm, outerChartWord_append]
  let G : OuterChartPoint → ℝ := fun q ↦ ∑ j, (-(ε / 2) * η j v) *
    outerChartSpace j (fun q ↦ S.d q * S.w q) q
  have hGs (j : BootLetter) : ContDiff ℝ ∞ (outerChartSpace j fun q ↦ S.d q * S.w q) :=
    contDiff_outerChartSpace hdw j
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun j _ ↦ contDiff_const.mul (hGs j)
  have hps : ContDiff ℝ ∞ (outerChartWord (outerChartLetter ε) [none] (S.p v)) :=
    contDiff_outerChartWord (hS.p v) _
  have heq : EqOn (outerChartWord (outerChartLetter ε) [none] (S.p v)) G Ω := by
    intro q hq
    have h₁ := h.gradient q hq v
    have h₂ : outerChartWord (outerChartLetter ε) [none] (S.p v) q =
        ε ^ 2 * outerChartTime (S.p v) q := by
      have e : outerChartLetter ε none = ε ^ 2 • ((1 : ℝ), (0 : InwardTraceParameters)) := by
        simp [outerChartLetter]
      change fderiv ℝ (S.p v) q (outerChartLetter ε none) = _
      rw [e]
      exact (fderiv ℝ (S.p v) q).map_smul _ _
    rw [h₂]
    simp only [G, mul_assoc]
    rw [← Finset.mul_sum]
    have hne := hε.ne'
    have h₃ : ε ^ 2 * (1 / (2 * ε)) = ε / 2 := by field_simp
    linear_combination ε ^ 2 * h₁ - h₃ * ∑ j, η j v * outerChartSpace j
      (fun q ↦ S.d q * S.w q) q
  have hcl := (outerChartWord_congr_of_isOpen (δ := outerChartLetter ε) hΩ heq W).closure
    (contDiff_outerChartWord hps W).continuous (contDiff_outerChartWord hG W).continuous
  rw [hcl hz, outerChartWord_sum _ fun j ↦ contDiff_const.mul (hGs j)]
  have hterm (j : BootLetter) : |outerChartWord (outerChartLetter ε) W (fun q ↦
      (-(ε / 2) * η j v) * outerChartSpace j (fun q ↦ S.d q * S.w q) q) z| ≤
      ε / 2 * H * (2 ^ (n + 1) * (A * B)) := by
    rw [outerChartWord_const_mul _ (hGs j)]
    have e : outerChartWord (outerChartLetter ε) W (outerChartSpace j fun q ↦ S.d q * S.w q) =
        outerChartWord (outerChartLetter ε) (some j :: W) fun q ↦ S.d q * S.w q := by
      rw [outerChartWord_cons]
      exact outerChartWord_directional hdw W _
    have hb := abs_outerChartWord_mul_le hS.d hS.w hA hB hd hw (w := some j :: W)
      (by simpa using hlen)
    rw [e, abs_mul, abs_mul, abs_neg, abs_of_pos (half_pos hε)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hη j v) (half_pos hε).le) hb (abs_nonneg _)
      (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  have hcard : (Fintype.card BootLetter : ℝ) = 4 := by simp [Fintype.card_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  exact le_of_eq (by ring)

/-- Section 4.4, the second bound of (4.24): a potential gap `ε⁴ m(y) + ε⁵ E(y, Θ)` on the initial
slice has scaled gradient `O(ε⁴)`, because `ε ∇_ω` contributes a factor `ε` on the mean.
-/
theorem abs_outer_initial_gradient_le {F : OuterFrame} {ε : ℝ} (hε : 0 < ε) {H T s : ℝ}
    (hH : 0 ≤ H) (hF : ∀ j v, |outerCoeff (F.Y ε v) j| ≤ H)
    {P : OuterChartPoint → ℝ} (hP : ContDiff ℝ ∞ P) {m : ℝ × ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    {E : InwardTraceParameters → ℝ} (hE : ContDiff ℝ ∞ E)
    (hs : ∀ y, P (s, y) = ε ^ 4 * m y.1 + ε ^ 5 * E y) {x : InwardTraceParameters} {n : ℕ}
    (hmb : ∀ u : List BootLetter, u.length ≤ n + 1 →
      |outerChartWord outerChartDirection u (fun y ↦ m y.1) x| ≤ T)
    (hEb : ∀ u : List BootLetter, u.length ≤ n + 1 →
      |outerChartWord outerChartDirection u E x| ≤ T)
    (v : Fin 2) {u : List BootLetter} (hu : u.length ≤ n) :
    |outerChartWord (outerChartLetter ε) (u.map some)
      (fun z ↦ ε⁻¹ * outerDir (F.Y ε v) P z) (s, x)| ≤ (1 + 4 * H) * T * ε ^ 4 := by
  let M : InwardTraceParameters → ℝ := fun y ↦ m y.1
  have hM : ContDiff ℝ ∞ M := hm.comp contDiff_fst
  have hd {g : InwardTraceParameters → ℝ} (hg : ContDiff ℝ ∞ g) (j : BootLetter) :
      ContDiff ℝ ∞ (inwardTraceDirectional (outerChartDirection j) g) :=
    contDiff_inwardTraceDirectional hg _
  have hslice : (fun y ↦ ε⁻¹ * outerDir (F.Y ε v) P (s, y)) = fun y ↦ ε ^ 4 *
      (inwardTraceDirectional (outerChartDirection (Sum.inr v)) M y +
        ∑ j, outerCoeff (F.Y ε v) j * inwardTraceDirectional (outerChartDirection j) E y) := by
    funext y
    have h₁ := outerDir_slice hP (F.Y ε v) (s, y)
    have h₂ : (fun y ↦ P (s, y)) = fun y ↦ ε ^ 4 * M y + ε ^ 5 * E y := funext hs
    have hMd := (hM.differentiable (by simp) y).hasFDerivAt
    have hEd := (hE.differentiable (by simp) y).hasFDerivAt
    have h₃ := ((hMd.const_mul (ε ^ 4)).add (hEd.const_mul (ε ^ 5))).fderiv
    have hsumE : fderiv ℝ E y (F.Y ε v) = ∑ j, outerCoeff (F.Y ε v) j *
        inwardTraceDirectional (outerChartDirection j) E y := by
      conv_lhs => rw [← outerCoeff_sum (F.Y ε v), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (fderiv ℝ E y).map_smul _ _
    have hsumM : fderiv ℝ M y (F.Y ε v) =
        ε * inwardTraceDirectional (outerChartDirection (Sum.inr v)) M y := by
      have hf : fderiv ℝ M y = (fderiv ℝ m y.1).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
        ((hm.differentiable (by simp) y.1).hasFDerivAt.comp y hasFDerivAt_fst).fderiv
      unfold inwardTraceDirectional
      rw [hf]
      change fderiv ℝ m y.1 (F.Y ε v).1 = ε * fderiv ℝ m y.1 (outerChartDirection (Sum.inr v)).1
      have hV : (F.Y ε v).1 = ε • (outerChartDirection (Sum.inr v)).1 := by
        fin_cases v <;> simp [OuterFrame.Y, outerChartDirection]
      rw [hV, map_smul, smul_eq_mul]
    change fderiv ℝ (fun y ↦ P (s, y)) y (F.Y ε v) = _ at h₁
    rw [h₂] at h₁
    have h₄ : fderiv ℝ (fun y ↦ ε ^ 4 * M y + ε ^ 5 * E y) y (F.Y ε v) =
        ε ^ 4 * fderiv ℝ M y (F.Y ε v) + ε ^ 5 * fderiv ℝ E y (F.Y ε v) :=
      congrArg (fun L : InwardTraceParameters →L[ℝ] ℝ ↦ L (F.Y ε v)) h₃
    rw [← h₁, h₄, hsumM, hsumE]
    have hne := hε.ne'
    field_simp
  have hPs : ContDiff ℝ ∞ fun z ↦ ε⁻¹ * outerDir (F.Y ε v) P z :=
    contDiff_const.mul (contDiff_outerDir hP _)
  have hsum : ContDiff ℝ ∞ fun y ↦ ∑ j, outerCoeff (F.Y ε v) j *
      inwardTraceDirectional (outerChartDirection j) E y :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hd hE j)
  have hword {g : InwardTraceParameters → ℝ} (hg : ContDiff ℝ ∞ g) (j : BootLetter) :
      outerChartWord outerChartDirection u (inwardTraceDirectional (outerChartDirection j) g) =
        outerChartWord outerChartDirection (j :: u) g := by
    rw [outerChartWord_cons]
    exact outerChartWord_directional hg u _
  rw [outerChartWord_slice ε hPs, hslice, outerChartWord_const_mul _ ((hd hM _).add hsum),
    outerChartWord_add (hd hM _) hsum,
    outerChartWord_sum _ fun j ↦ contDiff_const.mul (hd hE j)]
  have h₁ : |outerChartWord outerChartDirection u
      (inwardTraceDirectional (outerChartDirection (Sum.inr v)) M) x| ≤ T := by
    rw [hword hM]
    exact hmb _ (by simpa using hu)
  have h₂ (j : BootLetter) : |outerChartWord outerChartDirection u (fun y ↦
      outerCoeff (F.Y ε v) j * inwardTraceDirectional (outerChartDirection j) E y) x| ≤ H * T := by
    rw [outerChartWord_const_mul _ (hd hE j), hword hE, abs_mul]
    exact mul_le_mul (hF j v) (hEb _ (by simpa using hu)) (abs_nonneg _) hH
  have h₃ := (Finset.abs_sum_le_sum_abs (fun j ↦ outerChartWord outerChartDirection u (fun y ↦
      outerCoeff (F.Y ε v) j * inwardTraceDirectional (outerChartDirection j) E y) x)
    Finset.univ).trans (Finset.sum_le_sum fun j _ ↦ h₂ j)
  have hcard : (Fintype.card BootLetter : ℝ) = 4 := by simp [Fintype.card_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h₃
  rw [abs_mul, abs_of_pos (pow_pos hε 4), mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ((add_le_add h₁ h₃).trans
    (le_of_eq ?_))) (pow_pos hε 4).le
  ring

end NLW
