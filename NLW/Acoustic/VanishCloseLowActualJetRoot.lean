module

public import NLW.Acoustic.VanishCloseLowActualJet
public import NLW.Acoustic.VanishCloseLowActualRoot

import all NLW.Acoustic.VanishCloseLowActualRoot
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the root and of the profiles

Lemma 8.7. The first derivatives of `λ = (1 + b^{ij} ξ_i ξ_j)^{1/2}` and of the functions of `H λ`
are symbols, uniformly over the elliptic metrics whose first derivatives in the position have
fourteen bounded jets.

* `VanishCloseLowActualFieldJet`: a field whose first derivatives are fields.
* `exists_lowActual_drift_jet`: the drift `b · ξ`.
* `exists_lowActual_root_jet`: the root.
* `exists_lowActual_profile_jet`: functions of the scaled frequency `H λ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- A family of fields whose first derivatives in the position are fields with the same bound. -/
structure VanishCloseLowActualFieldJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : Set Space) (y₀ : Space) (D : ℝ) (F : ℝ → Space → E) : Prop where
  field : VanishCloseLowActualField K y₀ D F
  space : ∀ i, VanishCloseLowActualField K y₀ D fun t y ↦ fderiv ℝ (F t) y (𝐞 i)

private theorem fderiv_ofReal_apply {f : Space × Space → ℝ} {L : Space × Space →L[ℝ] ℝ}
    {w : Space × Space} (h : HasFDerivAt f L w) (v : Space × Space) :
    fderiv ℝ (fun x ↦ (f x : ℂ)) w v = (L v : ℂ) :=
  congrArg (fun M ↦ M v) (Complex.ofRealCLM.hasFDerivAt.comp w h).fderiv

/-- A scalar field is a symbol of order zero. -/
theorem exists_lowActual_scalar_symbol (K : Set Space) (y₀ : Space) (D : ℝ) (e : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Space}, VanishCloseLowActualField K y₀ D F →
      VanishCloseLowActualSymbol K y₀ 0 C fun t y _ ↦ (⟪F t y, e⟫_ℝ : ℂ) := by
  have hΨ : ContDiff ℝ ∞ fun x : Space × Space × ℝ ↦ ((⟪x.1, e⟫_ℝ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.inner ℝ contDiff_const)
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := 0)
    (S := (univ : Set Space)) isOpen_univ (isCompact_lowActual_box D) (subset_univ _)
    (fun x _ ↦ hΨ.contDiffAt) hΨ.continuous.measurable
    (fun M _ hM ξ ↦ ⟨mem_closedBall_zero_iff.2 hM, bracket_mem ξ⟩) fun _ _ _ ↦ mem_univ _
  refine ⟨C, hC, fun hF ↦ h hF (fun _ _ ↦ mem_univ _) fun t y η r _ ↦ ?_⟩
  dsimp only
  rw [Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The drift is a symbol of order one with its derivatives. -/
theorem exists_lowActual_drift_jet (K : Set Space) (y₀ : Space) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Space}, VanishCloseLowActualFieldJet K y₀ D F →
      VanishCloseLowActualJet K y₀ 1 C fun t y ξ ↦ (⟪F t y, ξ⟫_ℝ : ℂ) := by
  obtain ⟨M, hM, hl⟩ := exists_lowActual_linear_symbol K y₀ D
  choose N hN hs using fun i : Fin 3 ↦ exists_lowActual_scalar_symbol K y₀ D (𝐞 i)
  have hNs (i : Fin 3) : N i ≤ ∑ i, N i :=
    Finset.single_le_sum (fun i _ ↦ hN i) (Finset.mem_univ i)
  have hN₀ : 0 ≤ ∑ i, N i := Finset.sum_nonneg fun i _ ↦ hN i
  refine ⟨M + ∑ i, N i, add_nonneg hM hN₀, fun {F} hF ↦ ⟨(hl hF.field).mono
    (le_add_of_nonneg_right hN₀), fun i ↦ ?_, fun i ↦ ?_⟩⟩
  all_goals
    have hd (t : ℝ) (y ξ : Space) := ((((hF.field.smooth t).differentiable (by simp) y).hasFDerivAt.comp
      (y, ξ) hasFDerivAt_fst).inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := (y, ξ))))
  · refine (congrArg (VanishCloseLowActualSymbol K y₀ 1 _) ?_).mp
      ((hl (hF.space i)).mono (le_add_of_nonneg_right hN₀))
    funext t y ξ
    refine Eq.trans ?_ (fderiv_ofReal_apply (hd t y ξ) (𝐞 i, 0)).symm
    congr 1
    change _ = ⟪F t y, (0 : Space)⟫_ℝ + ⟪fderiv ℝ (F t) y (𝐞 i), ξ⟫_ℝ
    rw [inner_zero_right, zero_add]
  · refine (congrArg₂ (fun j s ↦ VanishCloseLowActualSymbol K y₀ j _ s) (by norm_num) ?_).mp
      ((hs i hF.field).mono ((hNs i).trans (le_add_of_nonneg_left hM)))
    funext t y ξ
    refine Eq.trans ?_ (fderiv_ofReal_apply (hd t y ξ) (0, 𝐞 i)).symm
    congr 1
    change _ = ⟪F t y, 𝐞 i⟫_ℝ + ⟪fderiv ℝ (F t) y 0, ξ⟫_ℝ
    rw [map_zero, inner_zero_left, add_zero]

section Root

variable {κ : ℝ}

/-- The polar form of a coefficient field with a fixed vector is a symbol of order one. -/
private theorem exists_polar_symbol (K : Set Space) (y₀ : Space) (D : ℝ) (e : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat}, VanishCloseLowActualField K y₀ D F →
      VanishCloseLowActualSymbol K y₀ 1 C
        fun t y ξ ↦ ((⟪ξ, F t y e⟫_ℝ + ⟪e, F t y ξ⟫_ℝ : ℝ) : ℂ) := by
  have hΨ : ContDiff ℝ ∞ fun x : Mat × Space × ℝ ↦
      ((⟪x.2.1, x.1 e⟫_ℝ + ⟪e, x.1 x.2.1⟫_ℝ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_snd.fst.inner ℝ
      (contDiff_fst.clm_apply contDiff_const)).add
        (contDiff_const.inner ℝ (contDiff_fst.clm_apply contDiff_snd.fst)))
  obtain ⟨C, hC, h⟩ := exists_lowActual_symbol_of_homogeneous K y₀ (D := D) (j := 1)
    (S := (univ : Set Mat)) isOpen_univ (isCompact_lowActual_box D) (subset_univ _)
    (fun x _ ↦ hΨ.contDiffAt) hΨ.continuous.measurable
    (fun M _ hM ξ ↦ ⟨mem_closedBall_zero_iff.2 hM, bracket_mem ξ⟩) fun _ _ _ ↦ mem_univ _
  refine ⟨C, hC, fun hF ↦ h hF (fun _ _ ↦ mem_univ _) fun t y η r _ ↦ ?_⟩
  dsimp only
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, Real.rpow_one, ← Complex.ofReal_mul]
  congr 1
  ring

/-- The derivative of the root of an elliptic metric. -/
theorem hasFDerivAt_lowActual_root (hκ : 0 < κ) {A : Space → Mat}
    (hA : Differentiable ℝ A) (hE : ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A y v⟫_ℝ) (y ξ : Space) :
    ∃ L : Space × Space →L[ℝ] ℝ,
      HasFDerivAt (fun x : Space × Space ↦ vanishCloseLowActualRoot (A x.1) x.2) L (y, ξ) ∧
      (∀ e, L (e, 0) = 1 / 2 * (⟪ξ, fderiv ℝ A y e ξ⟫_ℝ * (vanishCloseLowActualRoot (A y) ξ)⁻¹)) ∧
      ∀ e, L (0, e) = 1 / 2 * ((⟪ξ, A y e⟫_ℝ + ⟪e, A y ξ⟫_ℝ) *
        (vanishCloseLowActualRoot (A y) ξ)⁻¹) := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (y, ξ))
  have hc := ((hA y).hasFDerivAt.comp (y, ξ) hasFDerivAt_fst).clm_apply hs
  have hq := (hs.inner ℝ hc).const_add 1
  have hpos : 1 + ⟪ξ, A y ξ⟫_ℝ ≠ 0 := by
    have h₁ := hE y ξ
    have h₂ : 0 ≤ κ * ‖ξ‖ ^ 2 := by positivity
    exact (by linarith only [h₁, h₂] : 0 < 1 + ⟪ξ, A y ξ⟫_ℝ).ne'
  refine ⟨_, hq.sqrt hpos, fun e ↦ ?_, fun e ↦ ?_⟩
  · change 1 / (2 * √(1 + ⟪ξ, A y ξ⟫_ℝ)) * (⟪ξ, A y 0 + fderiv ℝ A y e ξ⟫_ℝ +
      ⟪(0 : Space), A y ξ⟫_ℝ) = _
    rw [map_zero, zero_add, inner_zero_left, add_zero, vanishCloseLowActualRoot, one_div, mul_inv]
    ring
  · change 1 / (2 * √(1 + ⟪ξ, A y ξ⟫_ℝ)) * (⟪ξ, A y e + fderiv ℝ A y 0 ξ⟫_ℝ +
      ⟪e, A y ξ⟫_ℝ) = _
    have h₀ : (0 : Mat) ξ = 0 := rfl
    rw [map_zero, h₀, add_zero, vanishCloseLowActualRoot, one_div, mul_inv]
    ring

/-- The root is a symbol of order one with its derivatives. -/
theorem exists_lowActual_root_jet (K : Set Space) (y₀ : Space) (D : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat}, VanishCloseLowActualFieldJet K y₀ D F →
      (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, F t y v⟫_ℝ) →
      VanishCloseLowActualJet K y₀ 1 C
        fun t y ξ ↦ (vanishCloseLowActualRoot (F t y) ξ : ℂ) := by
  obtain ⟨M, hM, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M', hM', hinv⟩ := exists_lowActual_inverse_root_symbol K y₀ D hκ
  obtain ⟨Q, hQ, hquad⟩ := exists_lowActual_quadratic_symbol K y₀ D
  choose N hN hpol using fun i : Fin 3 ↦ exists_polar_symbol K y₀ D (𝐞 i)
  have hNs (i : Fin 3) : N i ≤ ∑ i, N i :=
    Finset.single_le_sum (fun i _ ↦ hN i) (Finset.mem_univ i)
  have hN₀ : 0 ≤ ∑ i, N i := Finset.sum_nonneg fun i _ ↦ hN i
  let C := M + 2 ^ 14 * (Q * M') + 2 ^ 14 * ((∑ i, N i) * M')
  have h₁ : 0 ≤ 2 ^ 14 * (Q * M') := by positivity
  have h₂ : 0 ≤ 2 ^ 14 * ((∑ i, N i) * M') := by positivity
  have hhalf (_ : ℝ) : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  refine ⟨C, by positivity, fun {F} hF hE ↦ ⟨(hroot hF.field hE).mono
    (by dsimp only [C]; linarith only [h₁, h₂]), fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have h := ((hquad (hF.space i)).mul (hinv hF.field hE)).const_mul (c := fun _ ↦ (1 / 2 : ℂ))
      measurable_const hhalf
    refine (congrArg₂ (fun j s ↦ VanishCloseLowActualSymbol K y₀ j C s) (by norm_num) ?_).mp
      (h.mono (by dsimp only [C]; linarith only [h₁, h₂, hM]))
    funext t y ξ
    obtain ⟨L, hL, hs, -⟩ := hasFDerivAt_lowActual_root hκ
      ((hF.field.smooth t).differentiable (by simp)) (hE t) y ξ
    refine Eq.trans ?_ (fderiv_ofReal_apply hL (𝐞 i, 0)).symm
    rw [hs]
    push_cast
    rfl
  · have h := (((hpol i hF.field).mono (hNs i)).mul (hinv hF.field hE)).const_mul
      (c := fun _ ↦ (1 / 2 : ℂ)) measurable_const hhalf
    refine (congrArg₂ (fun j s ↦ VanishCloseLowActualSymbol K y₀ j C s) (by norm_num) ?_).mp
      (h.mono (by dsimp only [C]; linarith only [h₁, h₂, hM]))
    funext t y ξ
    obtain ⟨L, hL, -, hs⟩ := hasFDerivAt_lowActual_root hκ
      ((hF.field.smooth t).differentiable (by simp)) (hE t) y ξ
    refine Eq.trans ?_ (fderiv_ofReal_apply hL (0, 𝐞 i)).symm
    rw [hs]
    push_cast
    rfl

/-- The derivative of a profile at the scaled frequency, through the scaled derivative
`κ ∂_κ` of the profile and the derivative of the root. -/
theorem fderiv_lowActual_profile {φ φ₁ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (h₁ : ∀ x, φ₁ x = x * deriv φ x) {ρ : Space × Space → ℝ} {L : Space × Space →L[ℝ] ℝ}
    {w : Space × Space} (hρ : HasFDerivAt ρ L w) (h₀ : ρ w ≠ 0) (h : ℝ) (v : Space × Space) :
    fderiv ℝ (fun x ↦ φ (h * ρ x)) w v = φ₁ (h * ρ w) * ((L v : ℂ) * ((ρ w)⁻¹ : ℝ)) := by
  have hd := (hφ (h * ρ w)).hasDerivAt.hasFDerivAt.comp w (hρ.const_mul h)
  refine (congrArg (fun M ↦ M v) hd.fderiv).trans ?_
  change (h * L v) • deriv φ (h * ρ w) = _
  have h₀' : (ρ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀
  rw [h₁, Complex.real_smul]
  push_cast
  field_simp

/-- A profile at the scaled frequency is a symbol of order zero with its derivatives. -/
theorem exists_lowActual_profile_jet (K : Set Space) (y₀ : Space) (D Λ B : ℝ) (hκ : 0 < κ)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ → Space → Mat} {Φ Φ₁ : ℝ → ℝ → ℂ} {H : ℝ → ℝ},
      VanishCloseLowActualFieldJet K y₀ D F → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, F t y v⟫_ℝ) →
      VanishCloseLowActualProfile Λ B Φ → VanishCloseLowActualProfile Λ B Φ₁ →
      (∀ t x, Φ₁ t x = x * deriv (Φ t) x) → (∀ t, 0 < H t) → Measurable H →
      VanishCloseLowActualJet K y₀ 0 C
        fun t y ξ ↦ Φ t (H t * vanishCloseLowActualRoot (F t y) ξ) := by
  obtain ⟨M, hM, hprof⟩ := exists_lowActual_profile_symbol K y₀ D Λ B hκ hB
  obtain ⟨R, hR, hroot⟩ := exists_lowActual_root_jet K y₀ D hκ
  obtain ⟨M', hM', hinv⟩ := exists_lowActual_inverse_root_symbol K y₀ D hκ
  let C := M + 2 ^ 14 * (M * (2 ^ 14 * (R * M')))
  have h₁ : 0 ≤ 2 ^ 14 * (M * (2 ^ 14 * (R * M'))) := by positivity
  refine ⟨C, by positivity, fun {F Φ Φ₁ H} hF hE hΦ hΦ₁ hd hH hHm ↦ ?_⟩
  have hs := hprof hF.field hE hΦ hH hHm
  have hs₁ := hprof hF.field hE hΦ₁ hH hHm
  have hr := hroot hF hE
  have hi := hinv hF.field hE
  have he (t : ℝ) (y ξ : Space) (v : Space × Space) :
      fderiv ℝ (uncurry fun y ξ ↦ Φ t (H t * vanishCloseLowActualRoot (F t y) ξ)) (y, ξ) v =
        Φ₁ t (H t * vanishCloseLowActualRoot (F t y) ξ) *
          (fderiv ℝ (uncurry fun y ξ ↦ (vanishCloseLowActualRoot (F t y) ξ : ℂ)) (y, ξ) v *
            ((vanishCloseLowActualRoot (F t y) ξ)⁻¹ : ℝ)) := by
    obtain ⟨L, hL, -, -⟩ := hasFDerivAt_lowActual_root hκ
      ((hF.field.smooth t).differentiable (by simp)) (hE t) y ξ
    have h₂ : fderiv ℝ (uncurry fun y ξ ↦ (vanishCloseLowActualRoot (F t y) ξ : ℂ)) (y, ξ) v = _ :=
      fderiv_ofReal_apply hL v
    rw [h₂]
    exact fderiv_lowActual_profile ((hΦ.smooth t).differentiable (by simp)) (hd t) hL
      (vanishCloseLowActualRoot_pos hκ (hE t y) ξ).ne' (H t) v
  refine ⟨hs.mono (le_add_of_nonneg_right h₁), fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (congrArg₂ (fun j s ↦ VanishCloseLowActualSymbol K y₀ j C s) (by norm_num) ?_).mp
      ((hs₁.mul ((hr.space i).mul hi)).mono (le_add_of_nonneg_left hM))
    funext t y ξ
    exact (he t y ξ _).symm
  · refine (congrArg₂ (fun j s ↦ VanishCloseLowActualSymbol K y₀ j C s) (by norm_num) ?_).mp
      ((hs₁.mul ((hr.frequency i).mul hi)).mono (le_add_of_nonneg_left hM))
    funext t y ξ
    exact (he t y ξ _).symm

end Root

end NLW
