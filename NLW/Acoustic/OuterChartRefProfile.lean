module

public import NLW.Acoustic.OuterChartRefForcing
public import NLW.Acoustic.OuterChartRefControl
import all NLW.Acoustic.OuterChartRefForcing
import all NLW.Acoustic.OuterChartRefControl
import all NLW.Acoustic.OuterChartRefSupply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing profiles for small `ε`

Section 4.4 and Section 6.3. For small `ε` the speed of the graphs is in `[1 / 2, 2]`, the outgoing
velocity is at least `7 / 8`, and the height has derivatives of polynomial size in `ε⁻¹`.
-/

public section

open Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem bounded_congr_const {M : ℕ} {ζ : OuterChartPoint} (c : ℝ) :
    OuterChartRefBounded 1 1 M |c| (fun _ ↦ c) ζ := by
  refine ⟨contDiff_const, fun u _ ↦ ?_⟩
  rw [weight_one, one_mul]
  rcases eq_or_ne u [] with rfl | hu
  · exact le_rfl
  · rw [outerChartWord_const _ hu, abs_zero]
    exact abs_nonneg c

private theorem bounded_time {M : ℕ} {ζ : OuterChartPoint} (h₀ : 0 ≤ ζ.1) (h₁ : ζ.1 ≤ 2) :
    OuterChartRefBounded 1 1 M 3 (fun ζ : OuterChartPoint ↦ 1 - ζ.1) ζ := by
  have hs : ContDiff ℝ ∞ fun ζ : OuterChartPoint ↦ 1 - ζ.1 := contDiff_const.sub contDiff_fst
  refine ⟨hs, fun u _ ↦ ?_⟩
  rw [weight_one, one_mul]
  rcases List.eq_nil_or_concat u with rfl | ⟨v, l, rfl⟩
  · change |1 - ζ.1| ≤ 3
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₀]⟩
  · rw [List.concat_eq_append, outerChartWord_append]
    have h₂ : outerChartWord (outerScaledLetter 1) [l] (fun ζ : OuterChartPoint ↦ 1 - ζ.1) =
        fun _ ↦ if l = none then -1 else 0 := by
      funext z
      change fderiv ℝ (fun z : OuterChartPoint ↦ 1 - z.1) z (outerScaledLetter 1 l) = _
      have h₃ : HasFDerivAt (fun z : OuterChartPoint ↦ 1 - z.1)
          (-(ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters)) z := hasFDerivAt_fst.const_sub 1
      rw [h₃.fderiv]
      cases l
      · rfl
      · exact neg_zero
    rw [h₂]
    have h₃ : |(if l = none then -1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> simp
    rcases eq_or_ne v [] with rfl | hv
    · exact h₃.trans (by norm_num)
    · rw [outerChartWord_const _ hv, abs_zero]
      norm_num

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile} {F : P → OuterFrame}

/-- For small `ε` the speed of the graph is in `[1 / 2, 2]`, the outgoing velocity is at least
`7 / 8`, the height is at most `4`, and its derivatives through order `n` are at most
`ε ^ (-(3 n + 1))`, at the points of the region with evolution time in `[0, 2]`. -/
theorem exists_outerChartRef_profile {j n : ℕ} (hn : n ≤ j + 3) (h : OuterProfileBounds j ε Ω O F) :
    ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ → ∀ ζ ∈ Ω i, 0 ≤ ζ.1 → ζ.1 ≤ 2 →
      1 / 2 ≤ (O i).d (ε i) ζ ∧ (O i).d (ε i) ζ ≤ 2 ∧ 7 / 8 ≤ (O i).speed (F i) (ε i) ζ ∧
        |(O i).height (ε i) ζ| ≤ 4 ∧
          OuterChartRefBounded 1 1 n (ε i ^ (3 * n + 1))⁻¹ ((O i).height (ε i)) ζ := by
  obtain ⟨Cd, hCd, hdb⟩ := h.bounded_d₁.bound
  obtain ⟨CS, hCS, hSb⟩ := h.slope_time.bound
  obtain ⟨Cr, hCr, hrb⟩ := h.r.bound
  obtain ⟨CQ, hCQ, hQb⟩ := h.Q.nonneg_bound
  refine ⟨1 / (8 * (Cd + CS + Cr + CQ + 4)), by positivity, ?_⟩
  intro i hi ζ hζ h₀ h₂
  obtain ⟨hε, hε₁⟩ := h.small i
  have hsum : ε i * (8 * (Cd + CS + Cr + CQ + 4)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hi
  have p₁ := mul_nonneg hε.le hCd
  have p₂ := mul_nonneg hε.le hCS
  have p₃ := mul_nonneg hε.le hCr
  have p₄ := mul_nonneg hε.le hCQ
  have hsq : ε i ^ 2 ≤ ε i := by
    rw [sq]
    exact mul_le_of_le_one_left hε.le hε₁
  have hd := abs_le.mp (hdb i ζ hζ)
  have d₁ := mul_le_mul_of_nonneg_left hd.1 hε.le
  have d₂ := mul_le_mul_of_nonneg_left hd.2 hε.le
  have hS := abs_le.mp (hSb i ζ hζ)
  have s₁ := mul_le_mul_of_nonneg_left hS.1 hε.le
  have hr := abs_le.mp (hrb i ζ hζ)
  have r₁ := mul_le_mul_of_nonneg_left hr.1 (sq_nonneg (ε i))
  have r₂ := mul_le_mul_of_nonneg_right hsq hCr
  -- The profile in the unweighted letters.
  have hQg : OuterChartRefGain 1 (ε i ^ 3) 1 n CQ (O i).Q ζ := by
    refine outerChartRef_gain_of_scaled (a := ε i ^ 2) (c := ε i) (h.Q.1 i) one_pos le_rfl (sq_pos_of_pos hε)
      (hsq.trans hε₁) le_rfl (hsq.trans hε₁) (by ring) (fun u hu ↦ hQb u (hu.trans hn) i ζ hζ) hε.le
  have hQu := hQg.unweighted (pow_pos hε 3) (pow_le_one₀ hε.le hε₁) (pow_le_one₀ hε.le hε₁) le_rfl
  have hH := (bounded_time (M := n) h₀ h₂).add one_pos one_pos (hQu.const_mul (ε i ^ 2))
  have hHb : OuterChartRefBounded 1 1 n (ε i ^ (3 * n + 1))⁻¹ ((O i).height (ε i)) ζ := by
    refine hH.mono ?_
    have h₃ : 1 ≤ ((ε i ^ 3) ^ n)⁻¹ := (one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ (by positivity) (pow_le_one₀ hε.le hε₁))
    have h₄ : 3 + CQ ≤ (ε i)⁻¹ := by
      rw [← one_div, le_div_iff₀ hε]
      linarith only [hsum, p₁, p₂, p₃, p₄, hε]
    have e : (ε i ^ (3 * n + 1))⁻¹ = ((ε i ^ 3) ^ n)⁻¹ * (ε i)⁻¹ := by rw [pow_succ, pow_mul, mul_inv]
    rw [abs_of_nonneg (sq_nonneg _), e]
    have h₅ : ε i ^ 2 * (CQ * ((ε i ^ 3) ^ n)⁻¹) ≤ CQ * ((ε i ^ 3) ^ n)⁻¹ :=
      mul_le_of_le_one_left (by positivity) (hsq.trans hε₁)
    calc _ ≤ ((ε i ^ 3) ^ n)⁻¹ * (3 + CQ) := by linarith only [h₃, h₅]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  refine ⟨?_, ?_, ?_, ?_, hHb⟩
  · change 1 / 2 ≤ 1 + ε i * (O i).d₁ (ε i) ζ
    linarith only [d₁, hsum, p₁, p₂, p₃, p₄, hε]
  · change 1 + ε i * (O i).d₁ (ε i) ζ ≤ 2
    linarith only [d₂, hsum, p₁, p₂, p₃, p₄, hε]
  · change 7 / 8 ≤ 1 + ε i * outerDir (F i).D (O i).Q ζ + ε i ^ 2 * (O i).r ζ
    linarith only [s₁, r₁, r₂, hsum, p₁, p₂, p₃, p₄, hε]
  · have hq := abs_le.mp (hQb [] (Nat.zero_le _) i ζ hζ)
    change -CQ ≤ (O i).Q ζ ∧ (O i).Q ζ ≤ CQ at hq
    have q₁ := mul_le_mul_of_nonneg_left hq.1 (sq_nonneg (ε i))
    have q₂ := mul_le_mul_of_nonneg_left hq.2 (sq_nonneg (ε i))
    have q₃ := mul_le_mul_of_nonneg_right hsq hCQ
    change |1 - ζ.1 + ε i ^ 2 * (O i).Q ζ| ≤ 4
    exact abs_le.mpr ⟨by linarith only [q₁, q₃, hsum, p₁, p₂, p₃, p₄, hε, h₂],
      by linarith only [q₂, q₃, hsum, p₁, p₂, p₃, p₄, hε, h₀]⟩

end OuterProfileBounds

end NLW
