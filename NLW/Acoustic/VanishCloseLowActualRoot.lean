module

public import NLW.Acoustic.VanishCloseLowActualDilated

import all NLW.Acoustic.VanishCloseLowActualSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the low rows

Lemma 8.7. For coefficient fields with uniform jets the quadratic form, the drift, the root of the
metric and its inverse are symbols with uniform jets of orders two, one, one and minus one. A
profile with compact support at the frequency `H λ` is a symbol of order zero, uniformly in the
scale `H`.

* `exists_lowActual_quadratic_symbol`, `exists_lowActual_linear_symbol`.
* `exists_lowActual_root_symbol`, `exists_lowActual_inverse_root_symbol`.
* `VanishCloseLowActualProfile`, `exists_lowActual_profile_symbol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

private theorem bracket_mem (ξ : Space) :
    (J ξ)⁻¹ • ξ ∈ closedBall (0 : Space) 1 ∧ (J ξ)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hJ := japaneseBracket_pos ξ
  refine ⟨?_, inv_nonneg.2 hJ.le, inv_le_one_of_one_le₀ (one_le_japaneseBracket _)⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le,
    inv_mul_le_one₀ hJ]
  exact norm_le_japaneseBracket _

private theorem isCompact_lowActual_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : ℝ) :
    IsCompact (closedBall (0 : E) D ×ˢ closedBall (0 : Space) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)

private theorem contDiff_lowActual_form :
    ContDiff ℝ ∞ fun x : Mat × Space × ℝ ↦ ⟪x.2.1, x.1 x.2.1⟫_ℝ :=
  contDiff_snd.fst.inner ℝ (contDiff_fst.clm_apply contDiff_snd.fst)

/-- The quadratic form of a coefficient field is a symbol of order two. -/
theorem exists_lowActual_quadratic_symbol (K : Set Space) (y₀ : Space) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat}, VanishCloseLowActualField K y₀ D F →
      VanishCloseLowActualSymbol K y₀ 2 C fun t y ξ ↦ (⟪ξ, F t y ξ⟫_ℝ : ℂ) := by
  have hΨ : ContDiff ℝ ∞ fun x : Mat × Space × ℝ ↦ ((⟪x.2.1, x.1 x.2.1⟫_ℝ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_lowActual_form
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := 2)
    (S := (univ : Set Mat)) isOpen_univ (isCompact_lowActual_box D) (subset_univ _)
    (fun x _ ↦ hΨ.contDiffAt) hΨ.continuous.measurable
    (fun M _ hM ξ ↦ ⟨mem_closedBall_zero_iff.2 hM, bracket_mem ξ⟩) fun _ _ _ ↦ mem_univ _
  refine ⟨C, hC, fun hF ↦ h hF (fun _ _ ↦ mem_univ _) fun t y η r _ ↦ ?_⟩
  dsimp only
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, Real.rpow_two, ← Complex.ofReal_mul]
  congr 1
  ring

/-- The pairing with a vector field is a symbol of order one. -/
theorem exists_lowActual_linear_symbol (K : Set Space) (y₀ : Space) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Space}, VanishCloseLowActualField K y₀ D F →
      VanishCloseLowActualSymbol K y₀ 1 C fun t y ξ ↦ (⟪F t y, ξ⟫_ℝ : ℂ) := by
  have hΨ : ContDiff ℝ ∞ fun x : Space × Space × ℝ ↦ ((⟪x.1, x.2.1⟫_ℝ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.inner ℝ contDiff_snd.fst)
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := 1)
    (S := (univ : Set Space)) isOpen_univ (isCompact_lowActual_box D) (subset_univ _)
    (fun x _ ↦ hΨ.contDiffAt) hΨ.continuous.measurable
    (fun M _ hM ξ ↦ ⟨mem_closedBall_zero_iff.2 hM, bracket_mem ξ⟩) fun _ _ _ ↦ mem_univ _
  refine ⟨C, hC, fun hF ↦ h hF (fun _ _ ↦ mem_univ _) fun t y η r _ ↦ ?_⟩
  dsimp only
  rw [real_inner_smul_right, Real.rpow_one, ← Complex.ofReal_mul]

/-- Constants are symbols of order zero. -/
theorem vanishCloseLowActualSymbol_const (K : Set Space) (y₀ : Space) (a : ℂ) :
    VanishCloseLowActualSymbol K y₀ 0 ‖a‖ fun _ _ _ ↦ a := by
  refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ξ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
    exact norm_nonneg _

section Root

variable {κ : ℝ}

private def rootRegion : Set (Mat × Space × ℝ) := {x | 0 < x.2.2 ^ 2 + ⟪x.2.1, x.1 x.2.1⟫_ℝ}

private theorem contDiff_rootForm :
    ContDiff ℝ ∞ fun x : Mat × Space × ℝ ↦ x.2.2 ^ 2 + ⟪x.2.1, x.1 x.2.1⟫_ℝ :=
  (contDiff_snd.snd.pow 2).add contDiff_lowActual_form

private theorem isOpen_rootRegion : IsOpen rootRegion :=
  isOpen_lt continuous_const contDiff_rootForm.continuous

private def rootBox (D κ : ℝ) : Set (Mat × Space × ℝ) :=
  (closedBall (0 : Mat) D ×ˢ closedBall (0 : Space) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    {x | min 1 κ ≤ x.2.2 ^ 2 + ⟪x.2.1, x.1 x.2.1⟫_ℝ}

private theorem isCompact_rootBox (D κ : ℝ) : IsCompact (rootBox D κ) :=
  (isCompact_lowActual_box D).inter_right
    (isClosed_le continuous_const contDiff_rootForm.continuous)

private theorem rootBox_subset {D : ℝ} (hκ : 0 < κ) : rootBox D κ ⊆ rootRegion :=
  fun _ hx ↦ (lt_min one_pos hκ).trans_le hx.2

private theorem mem_rootBox {D : ℝ} {M : Mat} (hM : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) (hD : ‖M‖ ≤ D)
    (ξ : Space) : (M, (J ξ)⁻¹ • ξ, (J ξ)⁻¹) ∈ rootBox D κ := by
  refine ⟨⟨mem_closedBall_zero_iff.2 hD, bracket_mem ξ⟩, ?_⟩
  change min 1 κ ≤ (J ξ)⁻¹ ^ 2 + ⟪(J ξ)⁻¹ • ξ, M ((J ξ)⁻¹ • ξ)⟫_ℝ
  have hJ := japaneseBracket_pos ξ
  have h₁ : (J ξ)⁻¹ ^ 2 + ‖(J ξ)⁻¹ • ξ‖ ^ 2 = 1 := by
    have h₂ : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hJ.le, mul_pow, ← mul_one_add, ← h₂, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hJ.ne')]
  have h₃ := hM ((J ξ)⁻¹ • ξ)
  have h₄ : min 1 κ = min 1 κ * (J ξ)⁻¹ ^ 2 + min 1 κ * ‖(J ξ)⁻¹ • ξ‖ ^ 2 := by
    rw [← mul_add, h₁, mul_one]
  linarith only [h₄, h₃, mul_le_mul_of_nonneg_right (min_le_right 1 κ)
    (sq_nonneg ‖(J ξ)⁻¹ • ξ‖), mul_le_mul_of_nonneg_right (min_le_left 1 κ) (sq_nonneg (J ξ)⁻¹)]

private theorem one_mem_rootRegion (hκ : 0 < κ) {M : Mat} (hM : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ)
    (ξ : Space) : (M, ξ, 1) ∈ rootRegion := by
  change 0 < (1 : ℝ) ^ 2 + ⟪ξ, M ξ⟫_ℝ
  have h := hM ξ
  have h₁ : 0 ≤ κ * ‖ξ‖ ^ 2 := by positivity
  linarith only [h, h₁]

private theorem root_smul (M : Mat) (η : Space) {r : ℝ} (hr : 0 < r) :
    vanishCloseLowActualRoot M (r • η) = r * √(r⁻¹ ^ 2 + ⟪η, M η⟫_ℝ) := by
  rw [vanishCloseLowActualRoot, map_smul, real_inner_smul_left, real_inner_smul_right]
  have h : 1 + r * (r * ⟪η, M η⟫_ℝ) = r ^ 2 * (r⁻¹ ^ 2 + ⟪η, M η⟫_ℝ) := by
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- The root of an elliptic metric is a symbol of order one. -/
theorem exists_lowActual_root_symbol (K : Set Space) (y₀ : Space) (D : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat}, VanishCloseLowActualField K y₀ D F →
      (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, F t y v⟫_ℝ) →
      VanishCloseLowActualSymbol K y₀ 1 C
        fun t y ξ ↦ (vanishCloseLowActualRoot (F t y) ξ : ℂ) := by
  let Ψ (x : Mat × Space × ℝ) : ℂ := ((√(x.2.2 ^ 2 + ⟪x.2.1, x.1 x.2.1⟫_ℝ) : ℝ) : ℂ)
  have hΨ : ∀ x ∈ rootRegion, ContDiffAt ℝ ∞ Ψ x := fun x hx ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiff_rootForm.contDiffAt.sqrt hx.ne')
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := 1)
    (S := {M : Mat | ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ}) isOpen_rootRegion (isCompact_rootBox D κ)
    (rootBox_subset hκ) hΨ (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp contDiff_rootForm.continuous)).measurable
    (fun M hM hD ξ ↦ mem_rootBox hM hD ξ) fun M hM ξ ↦ one_mem_rootRegion hκ hM ξ
  refine ⟨C, hC, fun hF hE ↦ h hF hE fun t y η r hr ↦ ?_⟩
  rw [root_smul _ _ hr, Real.rpow_one, Complex.ofReal_mul]

/-- The inverse root of an elliptic metric is a symbol of order minus one. -/
theorem exists_lowActual_inverse_root_symbol (K : Set Space) (y₀ : Space) (D : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat}, VanishCloseLowActualField K y₀ D F →
      (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, F t y v⟫_ℝ) →
      VanishCloseLowActualSymbol K y₀ (-1) C
        fun t y ξ ↦ (((vanishCloseLowActualRoot (F t y) ξ)⁻¹ : ℝ) : ℂ) := by
  let Ψ (x : Mat × Space × ℝ) : ℂ := (((√(x.2.2 ^ 2 + ⟪x.2.1, x.1 x.2.1⟫_ℝ))⁻¹ : ℝ) : ℂ)
  have hΨ : ∀ x ∈ rootRegion, ContDiffAt ℝ ∞ Ψ x := fun x hx ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiff_rootForm.contDiffAt.sqrt hx.ne').inv (Real.sqrt_pos.2 hx).ne')
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := -1)
    (S := {M : Mat | ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ}) isOpen_rootRegion (isCompact_rootBox D κ)
    (rootBox_subset hκ) hΨ (Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.comp contDiff_rootForm.continuous).measurable.inv)
    (fun M hM hD ξ ↦ mem_rootBox hM hD ξ) fun M hM ξ ↦ one_mem_rootRegion hκ hM ξ
  refine ⟨C, hC, fun hF hE ↦ h hF hE fun t y η r hr ↦ ?_⟩
  rw [root_smul _ _ hr, Real.rpow_neg_one, mul_inv, Complex.ofReal_mul]

end Root

/-- The root of an elliptic metric is at least a multiple of the bracket. -/
theorem mul_bracket_le_vanishCloseLowActualRoot {κ : ℝ} (hκ : 0 ≤ κ) {M : Mat}
    (hM : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) (ξ : Space) :
    √(min 1 κ) * J ξ ≤ vanishCloseLowActualRoot M ξ := by
  have h₀ : 0 ≤ min 1 κ := le_min zero_le_one hκ
  rw [vanishCloseLowActualRoot, japaneseBracket, ← Real.sqrt_mul h₀]
  refine Real.sqrt_le_sqrt ?_
  nlinarith only [hM ξ, min_le_left 1 κ, mul_le_mul_of_nonneg_right (min_le_right 1 κ)
    (sq_nonneg ‖ξ‖)]

theorem vanishCloseLowActualRoot_pos {κ : ℝ} (hκ : 0 < κ) {M : Mat}
    (hM : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) (ξ : Space) : 0 < vanishCloseLowActualRoot M ξ :=
  (mul_pos (Real.sqrt_pos.2 (lt_min one_pos hκ)) (japaneseBracket_pos ξ)).trans_le
    (mul_bracket_le_vanishCloseLowActualRoot hκ.le hM ξ)

/-- A family of profiles in the scaled frequency with support in `κ ≤ Λ` and fourteen derivatives
bounded by `B`. -/
structure VanishCloseLowActualProfile (Λ B : ℝ) (Φ : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (Φ t)
  measurable : Measurable (uncurry Φ)
  bound : ∀ t, ∀ n ≤ 14, ∀ κ, ‖iteratedFDeriv ℝ n (Φ t) κ‖ ≤ B
  support : ∀ t κ, Λ < κ → Φ t κ = 0

/-- A profile at the scaled frequency `H λ` is a symbol of order zero, uniformly in the scale. -/
theorem exists_lowActual_profile_symbol (K : Set Space) (y₀ : Space) (D Λ B : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat} {Φ : ℝ → ℝ → ℂ} {H : ℝ → ℝ},
      VanishCloseLowActualField K y₀ D F → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, F t y v⟫_ℝ) →
      VanishCloseLowActualProfile Λ B Φ → (∀ t, 0 < H t) → Measurable H →
      VanishCloseLowActualSymbol K y₀ 0 C
        fun t y ξ ↦ Φ t (H t * vanishCloseLowActualRoot (F t y) ξ) := by
  obtain ⟨A, hA, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  let m := √(min 1 κ)
  have hm : 0 < m := Real.sqrt_pos.2 (lt_min one_pos hκ)
  let N := max 1 (A * (Λ / m))
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨(Nat.factorial 14 : ℝ) * B * N ^ 14, by positivity, fun {F Φ H} hF hE hΦ hH hHm ↦ ?_⟩
  have hR := hroot hF hE
  have hre (t : ℝ) : ContDiff ℝ ∞ fun x : Space × Space ↦ vanishCloseLowActualRoot (F t x.1) x.2 :=
    Complex.reCLM.contDiff.comp (hR.smooth t)
  have hrm : Measurable fun p : ℝ × Space × Space ↦ vanishCloseLowActualRoot (F p.1 p.2.1) p.2.2 :=
    Complex.measurable_re.comp hR.measurable
  refine ⟨fun t ↦ (hΦ.smooth t).comp (contDiff_const.mul (hre t)), hΦ.measurable.comp
    (measurable_fst.prodMk ((hHm.comp measurable_fst).mul hrm)), fun t y hy ↦ ?_,
    fun t n hn y ξ ↦ ?_⟩
  · funext ξ
    rw [hF.exterior t y hy]
  have hJ := japaneseBracket_pos ξ
  rw [Real.rpow_zero, mul_one]
  let f (x : Space × Space) : ℝ := H t * vanishCloseLowActualRoot (F t x.1) (J ξ • x.2)
  have hsm : ContDiff ℝ ∞ fun x : Space × Space ↦
      vanishCloseLowActualRoot (F t x.1) (J ξ • x.2) :=
    (hre t).comp (contDiff_fst.prodMk (contDiff_snd.const_smul (J ξ)))
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hsm
  have hf₀ : f (y, (J ξ)⁻¹ • ξ) = H t * vanishCloseLowActualRoot (F t y) ξ := by
    dsimp only [f]
    rw [smul_inv_smul₀ hJ.ne']
  change ‖iteratedFDeriv ℝ n (Φ t ∘ f) (y, (J ξ)⁻¹ • ξ)‖ ≤ _
  rcases lt_or_ge Λ (f (y, (J ξ)⁻¹ • ξ)) with h | h
  · have he : Φ t ∘ f =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)] fun _ ↦ 0 := by
      filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact hΦ.support t _ hx
    have hz : iteratedFDeriv ℝ n (fun _ : Space × Space ↦ (0 : ℂ)) (y, (J ξ)⁻¹ • ξ) = 0 := by
      simp
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, hz, norm_zero]
    positivity
  · have hHJ : H t * J ξ ≤ Λ / m := by
      rw [le_div_iff₀ hm]
      have h₁ := mul_le_mul_of_nonneg_left
        (mul_bracket_le_vanishCloseLowActualRoot hκ.le (hE t y) ξ) (hH t).le
      rw [hf₀] at h
      linarith only [h, h₁]
    have hjet (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i f (y, (J ξ)⁻¹ • ξ)‖ ≤ N ^ i := by
      have h₁ := hR.jets t i (hin.trans hn) y ξ
      rw [Real.rpow_one] at h₁
      have h₂ : ‖iteratedFDeriv ℝ i (fun x : Space × Space ↦
          vanishCloseLowActualRoot (F t x.1) (J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ A * J ξ := by
        refine le_trans (le_of_eq ?_) h₁
        exact (LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
          (f := fun x : Space × Space ↦ vanishCloseLowActualRoot (F t x.1) (J ξ • x.2))
          hsm.contDiffAt (by exact_mod_cast le_top)).symm
      have hsi : ContDiffAt ℝ i (fun x : Space × Space ↦
          vanishCloseLowActualRoot (F t x.1) (J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) :=
        (hsm.of_le (by exact_mod_cast le_top)).contDiffAt
      change ‖iteratedFDeriv ℝ i (fun x : Space × Space ↦
        H t • vanishCloseLowActualRoot (F t x.1) (J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hsi, norm_smul, Real.norm_of_nonneg (hH t).le]
      calc _ ≤ H t * (A * J ξ) := mul_le_mul_of_nonneg_left h₂ (hH t).le
        _ = A * (H t * J ξ) := by ring
        _ ≤ A * (Λ / m) := mul_le_mul_of_nonneg_left hHJ hA
        _ ≤ N := le_max_right _ _
        _ ≤ N ^ i := le_self_pow₀ hN (Nat.one_le_iff_ne_zero.1 hi)
    refine (norm_iteratedFDeriv_comp_le (hΦ.smooth t) hf (by exact_mod_cast le_top) _
      (fun i hi ↦ hΦ.bound t i (hi.trans hn) _) hjet).trans ?_
    gcongr

end NLW
