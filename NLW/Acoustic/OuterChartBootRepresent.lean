module

public import NLW.Acoustic.OuterChartBootCount
public import NLW.Acoustic.BaseFamilyOuterBootEstimate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the differentiated outgoing system

Section 4.4, (4.20): the coefficients of the chart system for `(ε² ∂ₛ)^m ∂^l` have the decomposition
used in the energy estimates. The correction `K_l` is the matrix of the torus primitives of `c₁⁰`
and `T₁`. The bounds (4.26) on `w₁` in supremum are a hypothesis here.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

namespace ChartSystem

/-- The coefficient functions of (4.20) for words of length `l`. -/
@[expose] noncomputable def coefficient (S : ChartSystem) (ε : ℝ) (l : ℕ) :
    BootCoefficient BootPlane BootLetter (Fin l → BootLetter) where
  a₁ := S.a 0
  a₁s := fun t x ↦ (ε ^ 2)⁻¹ * S.a {none} t x
  U := fun t x ↦ 1 + ε * S.u 0 t x
  Us := fun t x ↦ ε * ((ε ^ 2)⁻¹ * S.u {none} t x)
  w := S.w 0
  ws := fun t x ↦ (ε ^ 2)⁻¹ * S.w {none} t x
  K := fun t x ↦ chartMatrix (S.kc 0 t x) fun i j ↦ S.kT j {some i} t x
  DK := fun t x j ↦ chartMatrix (S.kc {some j} t x) fun i j' ↦ S.kT j' (some j ::ₘ {some i}) t x
  T₀ := S.T₀
  T₁ := fun t x j ↦ S.T₁ j 0 t x
  mean := fun t x I J ↦ ε * chartMatrix (S.mc 0 t x) (fun i j ↦ S.mT j {some i} t x) I J

/-- The constant for the coefficients with words of length `l`. -/
@[expose] def coefficientConstant (c : ℝ) (l : ℕ) : ℝ := (6 + 8 * l) * c

theorem le_coefficientConstant {c : ℝ} (hc : 0 ≤ c) (l : ℕ) : c ≤ coefficientConstant c l := by
  have h : 0 ≤ (l : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  unfold coefficientConstant
  linarith only [h, hc]

variable {S : ChartSystem} {ε c a b : ℝ} {K : ℕ} {η : BootLetter → Fin 2 → ℝ} {H : ℝ → ℝ}
  {height : BootPlane → ℝ}

theorem abs_coef_le {u : ChartJet} {V : ℝ → Set BootPlane}
    (hu : IsChartCoefficient c ε a b K V u) {s : Multiset ChartMixed} (hs : card s ≤ K) {t : ℝ}
    (ht : t ∈ Icc a b) {x : BootPlane} (hx : x ∈ V t) {i : ℕ} (hi : chartRadial s = i) :
    |u s t x| ≤ c * ε ^ i := hi ▸ hu.bound s hs t ht x hx

private theorem abs_scaled_le (hε : 0 < ε) {v : ℝ} (h : |v| ≤ c * ε ^ 1) :
    |ε * ((ε ^ 2)⁻¹ * v)| ≤ c := by
  have e : ε * ((ε ^ 2)⁻¹ * v) = v / ε := by
    field_simp
  rw [e, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  rwa [pow_one] at h

private theorem quotient_eq {U w q : ℝ} (hU : 3 / 4 ≤ U) (hw : |w| ≤ 1 / 4)
    (h : q * (U * (U + w)) = w) : q = w / (U * (U + w)) := by
  have h₁ := (abs_le.mp hw).1
  have h₂ : 0 < U * (U + w) := mul_pos (by linarith only [hU]) (by linarith only [hU, h₁])
  exact (eq_div_iff h₂.ne').mpr h

/-- Section 4.4, (4.20): the decomposition with the bounds needed for the energy estimates, for each
length `l`, when `ε` is small and `w₁` and `∂ₛ w₁` satisfy the bounds of (4.26) in supremum. -/
theorem IsSystem.represents {R₀ B s : ℝ} {N m l : ℕ}
    (hS : S.IsSystem ε c (ε ^ 2 * R₀) s (K + 2) η fun t ↦ {x | H t < height x}) (hε : 0 < ε)
    (hc : 0 ≤ c) (hεc : ε * c ≤ 1 / 4) (hH : ContinuousOn H (Icc (ε ^ 2 * R₀) s))
    (hh : Continuous height)
    (hw : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x, H t < height x → |S.w 0 t x| ≤ 1 / 4 ∧
      |S.w 0 t x| ≤ B * (R₀ ^ (1 / 8 : ℝ) * ε ^ 2 * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N) ∧
      |(ε ^ 2)⁻¹ * S.w {none} t x| ≤
        B * (R₀ ^ (1 / 8 : ℝ) * ε * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N / √t)) :
    (S.coefficient ε l).Represents (S.chart ε η m l) N B (coefficientConstant c l) ε R₀ s
      fun t ↦ {x | H t < height x} := by
  have hcl := le_coefficientConstant hc l
  have h0 : card (0 : Multiset ChartMixed) ≤ K + 2 := by simp
  have h0' : card (0 : Multiset ChartMixed) < K + 2 := by simp
  have h1 (i : ChartMixed) : card ({i} : Multiset ChartMixed) ≤ K + 2 := by simp
  have h2 (i k : ChartMixed) : card (i ::ₘ {k} : Multiset ChartMixed) ≤ K + 2 := by simp
  have r0 : chartRadial (0 : Multiset ChartMixed) = 0 := rfl
  have rs (i : BootLetter) : chartRadial ({some i} : Multiset ChartMixed) = 0 :=
    (chartRadial_some i 0).trans r0
  have rn : chartRadial ({none} : Multiset ChartMixed) = 1 := chartRadial_none 0
  have b0 {u : ChartJet} (hu : IsChartCoefficient c ε (ε ^ 2 * R₀) s (K + 2)
      (fun t ↦ {x | H t < height x}) u) {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) s) {x : BootPlane}
      (hx : H t < height x) {z : Multiset ChartMixed} (hz : card z ≤ K + 2)
      (hr : chartRadial z = 0) : |u z t x| ≤ c := by
    simpa only [pow_zero, mul_one] using abs_coef_le hu hz ht hx hr
  have hunit (I J : Fin l → BootLetter) : (bootUnit I J : ℝ) = bootUnit J I := by
    unfold bootUnit
    exact if_congr eq_comm rfl rfl
  constructor
  · intro t ht x hx
    have hu := b0 hS.coef_u ⟨ht.1.le, ht.2.le⟩ hx h0 r0
    have hU : 3 / 4 ≤ 1 + ε * S.u 0 t x := by
      have h : |ε * S.u 0 t x| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_mul_of_nonneg_left hu hε.le).trans hεc
      linarith only [(abs_le.mp h).1]
    have hq := quotient_eq hU (hw t ht x hx).1 (hS.reciprocal t ht x hx)
    change S.A ε 0 t x = _
    rw [A_nil, hq]
    rfl
  · exact fun t ht x _ ↦ hS.coef_a.jet.time 0 h0' t ht x
  · exact fun t ht x _ ↦ ((hS.coef_u.jet.time 0 h0' t ht x).const_mul ε).const_add 1
  · exact fun t ht x _ ↦ hS.jet_w.time 0 h0' t ht x
  · intro t ht x hx
    exact ⟨(b0 hS.coef_a ⟨ht.1.le, ht.2.le⟩ hx h0 r0).trans hcl, (abs_scaled_le hε
      (abs_coef_le hS.coef_a (h1 none) ⟨ht.1.le, ht.2.le⟩ hx rn)).trans hcl⟩
  · intro t ht x hx
    have hu := b0 hS.coef_u ⟨ht.1.le, ht.2.le⟩ hx h0 r0
    have h : |ε * S.u 0 t x| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left hu hε.le).trans hεc
    have h' := abs_le.mp h
    refine ⟨?_, ?_, (abs_scaled_le hε
      (abs_coef_le hS.coef_u (h1 none) ⟨ht.1.le, ht.2.le⟩ hx rn)).trans hcl⟩
    · change 3 / 4 ≤ 1 + ε * S.u 0 t x
      linarith only [h'.1]
    · change 1 + ε * S.u 0 t x ≤ 2
      linarith only [h'.2]
  · exact fun t ht x hx ↦ (hw t ht x hx).2
  · exact fun t _ x _ ↦ rfl
  · exact fun t _ x _ ↦ rfl
  · exact fun t ht x hx I J ↦ abs_chartMatrix_le hc (b0 hS.coef_kc ht hx h0 r0)
      (fun i j ↦ b0 (hS.coef_kT j) ht hx (h1 _) (rs i)) I J
  · exact fun t ht x hx k I J ↦ abs_chartMatrix_le hc
      (b0 hS.coef_kc ⟨ht.1.le, ht.2.le⟩ hx (h1 _) (rs k))
      (fun i j ↦ b0 (hS.coef_kT j) ⟨ht.1.le, ht.2.le⟩ hx (h2 _ _)
        ((chartRadial_some k _).trans (rs i))) I J
  · intro t ht x hx I J
    change |ε * chartMatrix ((ε ^ 2)⁻¹ * S.kc {none} t x)
      (fun i j ↦ (ε ^ 2)⁻¹ * S.kT j (none ::ₘ {some i}) t x) I J| ≤ _
    have hb {v : ℝ} (h : |v| ≤ c * ε ^ 1) : |(ε ^ 2)⁻¹ * v| ≤ c / ε := by
      have k := abs_scaled_le hε h
      rw [abs_mul, abs_of_pos hε] at k
      rw [le_div_iff₀ hε]
      linarith only [k]
    have k := abs_chartMatrix_le (l := l) (div_nonneg hc hε.le)
      (hb (abs_coef_le hS.coef_kc (h1 none) ⟨ht.1.le, ht.2.le⟩ hx rn))
      (fun i j ↦ hb (abs_coef_le (hS.coef_kT j) (h2 none (some i)) ⟨ht.1.le, ht.2.le⟩
        hx ((chartRadial_none _).trans (by rw [rs])))) I J
    rw [abs_mul, abs_of_pos hε]
    have k₂ := mul_le_mul_of_nonneg_left k hε.le
    have e : ε * ((6 + 8 * l) * (c / ε)) = coefficientConstant c l := by
      unfold coefficientConstant
      field_simp
    exact k₂.trans_eq e
  · exact fun t _ x _ ↦ rfl
  · exact fun t ht x hx j ↦ ⟨(b0 (hS.coef_T₁ j) ⟨ht.1.le, ht.2.le⟩ hx h0 r0).trans hcl,
      (b0 (hS.coef_T₁ j) ⟨ht.1.le, ht.2.le⟩ hx (h1 _) (rs j)).trans hcl⟩
  · intro t ht x hx
    have hd := b0 hS.coef_d ⟨ht.1.le, ht.2.le⟩ hx h0 r0
    have h : |ε * S.d 0 t x| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left hd hε.le).trans hεc
    have h' := abs_le.mp h
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · change -2 ≤ 1 + ε * S.d 0 t x
      linarith only [h'.1]
    · change 1 + ε * S.d 0 t x ≤ 2
      linarith only [h'.2]
    · change |ε * S.d {some j} t x / ε| ≤ _
      rw [mul_div_cancel_left₀ _ hε.ne']
      exact (b0 hS.coef_d ⟨ht.1.le, ht.2.le⟩ hx (h1 _) (rs j)).trans hcl
  · intro t ht x hx I J
    change |S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J| ≤ _
    have k₁ : |S.c 0 t x * bootUnit I J| ≤ c := by
      have hu : |(bootUnit I J : ℝ)| ≤ 1 := by
        unfold bootUnit
        split_ifs <;> norm_num
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans
        (b0 hS.coef_c ⟨ht.1.le, ht.2.le⟩ hx h0 r0)
    have k₂ := abs_chartSlope_le hc
      (fun i j ↦ b0 (hS.coef_T₁ j) ⟨ht.1.le, ht.2.le⟩ hx (h1 _) (rs i)) I J
    have k₃ : 0 ≤ (l : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
    unfold coefficientConstant
    linarith only [abs_add_le (S.c 0 t x * bootUnit I J)
      (chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J), k₁, k₂, k₃, hc]
  · intro t ht x hx I J
    change ∑ j, S.T₀ j * chartMatrix (S.kc {some j} t x)
      (fun i j' ↦ S.kT j' (some j ::ₘ {some i}) t x) I J =
      (S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J) +
        (S.c 0 t x * bootUnit J I + chartSlope (fun i j ↦ S.T₁ j {some i} t x) J I) -
          (∑ j, S.T₁ j {some j} t x) * bootUnit I J -
            ε * chartMatrix (S.mc 0 t x) (fun i j ↦ S.mT j {some i} t x) I J
    rw [sum_mul_chartMatrix, hS.primitive_c t ht x hx]
    simp only [hS.primitive_letter hε.ne' hH hh ht hx]
    rw [chartMatrix_sub_smul]
    unfold chartMatrix
    rw [hunit J I]
    ring
  · intro t ht x hx I J
    change |ε * chartMatrix (S.mc 0 t x) (fun i j ↦ S.mT j {some i} t x) I J| ≤ _
    rw [abs_mul, abs_of_pos hε]
    have k := abs_chartMatrix_le hc (b0 hS.coef_mc ⟨ht.1.le, ht.2.le⟩ hx h0 r0)
      (fun i j ↦ b0 (hS.coef_mT j) ⟨ht.1.le, ht.2.le⟩ hx (h1 _) (rs i)) I J
    have k₂ := mul_le_mul_of_nonneg_left k hε.le
    unfold coefficientConstant
    linarith only [k₂]

end ChartSystem

end NLW
