module

public import NLW.Acoustic.VanishCloseSlotCovIdentification
public import NLW.Acoustic.VanishCloseGapExtractionWeak

import all NLW.Acoustic.VanishCloseGapExtractionWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The slot symbol as a frozen covariance symbol

Lemmas 8.8 and 8.9. At one fast angle the symbol of the finite-scale covariance is `Q_θ + A^* Q + Q
A`, where `Q` is the localized weight normalized by `diag (r, 1)` and `A` is the generator of the
positive system, conjugated by the same matrix. The generator is unbounded in the carrier slot. On
the support of a test with slots in a compact part of `(0, 1)` it may be multiplied by a slot
cutoff, and similarly by wider cutoffs in space and frequency. All factors are then evaluated
compact tests, and their amplitudes have uniform order-zero bounds.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "μw" => slotCovShiftMeasure slotCovWeight

/-- A smooth cutoff on the slot interval. For `0 < a ≤ b < 1` it is equal to one on `[a, b]` and
supported in `[a / 2, (1 + b) / 2]`. -/
@[expose] def slotCovCutoff (a b u : ℝ) : ℝ :=
  Real.smoothTransition ((u - a / 2) / (a / 2)) *
    Real.smoothTransition (((1 + b) / 2 - u) / ((1 - b) / 2))

theorem contDiff_slotCovCutoff (a b : ℝ) : ContDiff ℝ ∞ (slotCovCutoff a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem slotCovCutoff_eq_one {a b u : ℝ} (ha : 0 < a) (hb : b < 1) (hu : u ∈ Icc a b) :
    slotCovCutoff a b u = 1 := by
  rw [slotCovCutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul]
  · rw [one_le_div (by linarith)]
    linarith [hu.2]
  · rw [one_le_div (by linarith)]
    linarith [hu.1]

theorem mem_Icc_of_slotCovCutoff_ne_zero {a b u : ℝ} (ha : 0 < a) (hb : b < 1)
    (hu : slotCovCutoff a b u ≠ 0) : u ∈ Icc (a / 2) ((1 + b) / 2) := by
  constructor
  · by_contra h
    refine hu (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · by_contra h
    refine hu (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_))
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The localized weight `φ diag (s, 1) M diag (s, 1)`. -/
@[expose] def slotCovWeightSymbol (φ s : WeylTestAmbient → ℝ) (M : CMat)
    (x : WeylTestAmbient) : CMat :=
  φ x • (vanishCloseGapRoot (s x) * M * vanishCloseGapRoot (s x))

/-- (8.18): the generator at frequency `g k`, conjugated by `diag (s, 1)` and cut off to a compact
part of the carrier slots. -/
@[expose] def slotCovGenerator (a b : ℝ) (g s : WeylTestAmbient → ℝ) (v : ℝ)
    (x : WeylTestAmbient) : CMat :=
  let ψ := slotCovCutoff a b x.2.2.2.1
  let k := g x * graphJoinCompactMagnitude x
  !![0, ((ψ * k * (s x)⁻¹ : ℝ) : ℂ); ((-(ψ * k + v * (ψ * k⁻¹)) * s x : ℝ) : ℂ), 0]

/-- Lemma 8.9: the slot symbol is `Q_θ + A^* Q + Q A` for the localized weight and the cut-off
generator. -/
theorem vanishCloseGapSymbol_eq_slotCov {V : C(ℝ, ℝ)} {g s φ : WeylTestAmbient → ℝ}
    (hs₀ : ∀ x, s x ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hφ : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) (R : ℝ → CMat) (z : Circle)
    (x : WeylTestAmbient) :
    vanishCloseGapSymbol V g s φ R (z, x) =
      slotCovWeightSymbol φ s (deriv R (Complex.arg z)) x +
        ((slotCovGenerator a b g s (V (Complex.arg z)) x)ᴴ *
            slotCovWeightSymbol φ s (R (Complex.arg z)) x +
          slotCovWeightSymbol φ s (R (Complex.arg z)) x *
            slotCovGenerator a b g s (V (Complex.arg z)) x) := by
  by_cases hx : φ x = 0
  · simp [vanishCloseGapSymbol, slotCovWeightSymbol, hx]
  · have hψ := slotCovCutoff_eq_one ha hb (hφ x hx)
    have hs : (s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs₀ x)
    have hG : slotCovGenerator a b g s (V (Complex.arg z)) x =
        !![0, ((g x * graphJoinCompactMagnitude x * (s x)⁻¹ : ℝ) : ℂ);
          ((-(g x * graphJoinCompactMagnitude x + V (Complex.arg z) /
            (g x * graphJoinCompactMagnitude x)) * s x : ℝ) : ℂ), 0] := by
      simp only [slotCovGenerator, hψ, one_mul, div_eq_mul_inv]
    have hC : complexScaledHillGenerator (g x * graphJoinCompactMagnitude x) (V (Complex.arg z)) =
        !![0, ((g x * graphJoinCompactMagnitude x : ℝ) : ℂ);
          ((-(g x * graphJoinCompactMagnitude x) - V (Complex.arg z) /
            (g x * graphJoinCompactMagnitude x) : ℝ) : ℂ), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [complexScaledHillGenerator, scaledHillGenerator]
    rw [hG]
    simp only [vanishCloseGapSymbol, vanishCloseGapMatrix, slotCovWeightSymbol,
      covarianceOperator, hC]
    generalize V (Complex.arg z) / (g x * graphJoinCompactMagnitude x) = w
    generalize g x * graphJoinCompactMagnitude x = k
    generalize deriv R (Complex.arg z) = R'
    generalize R (Complex.arg z) = R₀
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> field_simp <;> ring

section Smooth

/-- The entries of the weight are smooth jointly in the matrix and in the slow variables. -/
theorem contDiff_slotCovWeightSymbol {φ s : WeylTestAmbient → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ContDiff ℝ ∞ s) (i j : Fin 2) :
    ContDiff ℝ ∞ fun w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient ↦
      slotCovWeightSymbol φ s (Matrix.of w.1) w.2 i j := by
  have hφ' : ContDiff ℝ ∞ fun w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient ↦ (φ w.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)
  have hs' : ContDiff ℝ ∞ fun w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient ↦ (s w.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hs.comp contDiff_snd)
  have hM (k l : Fin 2) : ContDiff ℝ ∞ fun w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient ↦ w.1 k l :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_fst k) l
  let d (k : Fin 2) (w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient) : ℂ :=
    if k = 0 then (s w.2 : ℂ) else 1
  have hd (k : Fin 2) : ContDiff ℝ ∞ (d k) := by
    fin_cases k
    · exact hs'
    · exact contDiff_const
  have he : (fun w : (Fin 2 → Fin 2 → ℂ) × WeylTestAmbient ↦
      slotCovWeightSymbol φ s (Matrix.of w.1) w.2 i j) =
      fun w ↦ (φ w.2 : ℂ) * d i w * w.1 i j * d j w := by
    funext w
    simp only [slotCovWeightSymbol, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot, d] <;> ring
  rw [he]
  exact ((hφ'.mul (hd i)).mul (hM i j)).mul (hd j)

/-- The entries of the cut-off generator are smooth jointly in the potential and in the
slow variables. -/
theorem contDiff_slotCovGenerator {g s : WeylTestAmbient → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x, 0 < g x) (hs : ContDiff ℝ ∞ s) (hs₀ : ∀ x, s x ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (i j : Fin 2) :
    ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦ slotCovGenerator a b g s w.1 w.2 i j := by
  let κ (x : WeylTestAmbient) : ℝ := g x * graphJoinCompactMagnitude x
  let ψ (x : WeylTestAmbient) : ℝ := slotCovCutoff a b x.2.2.2.1
  have hu : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.2.1 := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_slotCovCutoff a b).comp hu
  have hψs (x : WeylTestAmbient) (hx : ψ x ≠ 0) : x.2.2.2.1 ∈ Icc (a / 2) ((1 + b) / 2) :=
    mem_Icc_of_slotCovCutoff_ne_zero ha hb hx
  have hb' : (1 + b) / 2 < 1 := by linarith
  have hκ (x : WeylTestAmbient) (hx : x.2.2.2.1 ∈ Icc (a / 2) ((1 + b) / 2)) :
      ContDiffAt ℝ ∞ κ x :=
    hg.contDiffAt.mul (hu.contDiffAt.div (contDiffAt_const.sub hu.contDiffAt)
      (sub_pos.mpr (hx.2.trans_lt hb')).ne')
  have hκ₀ (x : WeylTestAmbient) (hx : x.2.2.2.1 ∈ Icc (a / 2) ((1 + b) / 2)) : κ x ≠ 0 :=
    (mul_pos (hg₀ x) (div_pos ((half_pos ha).trans_le hx.1)
      (sub_pos.mpr (hx.2.trans_lt hb')))).ne'
  have h₁ : ContDiff ℝ ∞ fun x ↦ ψ x * κ x := contDiff_vanishCloseGap_mul hψ hψs hκ
  have h₂ : ContDiff ℝ ∞ fun x ↦ ψ x * (κ x)⁻¹ :=
    contDiff_vanishCloseGap_mul hψ hψs fun x hx ↦ (hκ x hx).inv (hκ₀ x hx)
  have h₀₁ : ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦
      ((ψ w.2 * κ w.2 * (s w.2)⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((h₁.mul (hs.inv hs₀)).comp contDiff_snd)
  have h₁₀ : ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦
      ((-(ψ w.2 * κ w.2 + w.1 * (ψ w.2 * (κ w.2)⁻¹)) * s w.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((((h₁.comp contDiff_snd).add
      (contDiff_fst.mul (h₂.comp contDiff_snd))).neg).mul (hs.comp contDiff_snd))
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact h₀₁
  · exact h₁₀
  · exact contDiff_const

end Smooth

section Evaluated

variable {P : Type*}

/-- The entries of a matrix symbol, evaluated as compact Weyl tests. -/
@[expose] def slotCovEval (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → CMat) (p : P) (H N : ℝ) (i j : Fin 2) :
    Space → Space → ℂ :=
  compactWeylTestWithDirection B χ ρ (fun x ↦ Q x i j) p H N

private theorem slotCov_eval_mul {B : P × Space → Space →L[ℝ] Space} {χ ρ χ₁ ρ₁ : Space → ℂ}
    (hχ : ∀ y, χ y ≠ 0 → χ₁ y = 1) (hρ : ∀ ξ, ρ ξ ≠ 0 → ρ₁ ξ = 1)
    (q f : P × Space × Space × (ℝ × ℝ) → ℂ) (p : P) (H N : ℝ) (ξ y : Space) :
    compactWeylTestWithDirection B χ ρ q p H N ξ y *
        compactWeylTestWithDirection B χ₁ ρ₁ f p H N ξ y =
      compactWeylTestWithDirection B χ ρ (fun x ↦ q x * f x) p H N ξ y := by
  unfold compactWeylTestWithDirection compactWeylTest
  by_cases h₁ : ρ ξ = 0
  · simp only [h₁, zero_mul]
  by_cases h₂ : χ y = 0
  · simp only [h₂, zero_mul, mul_zero]
  rw [hρ ξ h₁, hχ y h₂]
  ring

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Lemma 8.9: for matrix symbols `Q`, `Q_θ` and `A` with smooth entries, the covariance defect of
their evaluated tests is the exact row error against the quantization of the evaluated symbol `Q_θ +
A^* Q + Q A`. The generator carries wider cutoffs. -/
theorem frozenWeylCovarianceDefect_slotCovEval
    {B : P × Space → Space →L[ℝ] Space} {χ ρ χ₁ ρ₁ : Space → ℂ}
    {Q Qθ A S : P × Space × Space × (ℝ × ℝ) → CMat} {c ε R ε₁ R₁ : ℝ} {p : P} (hc : 0 < c)
    (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁c : HasCompactSupport χ₁) (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hε₁ : 0 < ε₁) (hlo₁ : ∀ ξ, ‖ξ‖ < ε₁ → ρ₁ ξ = 0) (hhi₁ : ∀ ξ, R₁ ≤ ‖ξ‖ → ρ₁ ξ = 1)
    (hχχ : ∀ y, χ y ≠ 0 → χ₁ y = 1) (hρρ : ∀ ξ, ρ ξ ≠ 0 → ρ₁ ξ = 1)
    (hQ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) (hQθ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Qθ x i j)
    (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hS : ∀ x, S x = Qθ x + ((A x)ᴴ * Q x + Q x * A x))
    {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    {u : Fin 2 → Space → ℂ} (hu : ∀ l, Measurable (u l)) {D : ℝ} (huD : ∀ l ξ, ‖u l ξ‖ ≤ D)
    (T : ℝ) (d : Space → ℂ) (i : Fin 2) (x : Space) :
    let q := slotCovEval B χ ρ Q p H N
    let qθ := slotCovEval B χ ρ Qθ p H N
    let f := slotCovEval B χ₁ ρ₁ A p H N
    let fs := slotCovEval B χ₁ ρ₁ (fun x ↦ (A x)ᴴ) p H N
    frozenWeylCovarianceDefect μw μw (slotCovMatrixAmplitude q) (slotCovMatrixAmplitude f)
        (slotCovMatrixAmplitude fs) u T d i x =
      frozenWeylMatrixAction volume (slotCovFourierMatrix q)
          (frozenWeylMatrixAction volume (slotCovFourierMatrix f) u) i x +
        frozenWeylMatrixAction volume (slotCovFourierMatrix fs)
          (frozenWeylMatrixAction volume (slotCovFourierMatrix q) u) i x +
        frozenWeylMatrixAction volume (slotCovFourierMatrix qθ) u i x + T • d x -
      frozenWeylMatrixAction volume (slotCovFourierMatrix (slotCovEval B χ ρ S p H N)) u i x := by
  intro q qθ f fs
  have hAs (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦ (A x)ᴴ i j :=
    Complex.conjCLE.contDiff.comp (hA j i)
  have ht {F : P × Space × Space × (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) :
      SlotCovTest (compactWeylTestWithDirection B χ ρ F p H N) :=
    slotCovTest_compactWeylTestWithDirection hc hEll hB hχ hχc hF hρ hε hlo hhi hH hN
  have ht₁ {F : P × Space × Space × (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) :
      SlotCovTest (compactWeylTestWithDirection B χ₁ ρ₁ F p H N) :=
    slotCovTest_compactWeylTestWithDirection hc hEll hB hχ₁ hχ₁c hF hρ₁ hε₁ hlo₁ hhi₁ hH hN
  have hqf (i j k l : Fin 2) (ξ y : Space) : q i j ξ y * f k l ξ y =
      compactWeylTestWithDirection B χ ρ (fun x ↦ Q x i j * A x k l) p H N ξ y :=
    slotCov_eval_mul hχχ hρρ _ _ p H N ξ y
  have hfq (i j k l : Fin 2) (ξ y : Space) : fs i j ξ y * q k l ξ y =
      compactWeylTestWithDirection B χ ρ (fun x ↦ (A x)ᴴ i j * Q x k l) p H N ξ y := by
    rw [mul_comm, show q k l ξ y * fs i j ξ y = _ from slotCov_eval_mul hχχ hρρ _ _ p H N ξ y]
    simp only [mul_comm]
  refine frozenWeylCovarianceDefect_eq_slotCov (fun i j ↦ ht (hQ i j)) (fun i j ↦ ht (hQθ i j))
    (fun i j ↦ ht₁ (hA i j)) (fun i j ↦ ht₁ (hAs i j)) (fun i j l ↦ ?_) (fun i j l ↦ ?_)
    (fun i l ξ y ↦ ?_) hu huD T d i x
  · exact (congrArg SlotCovTest (funext₂ (hqf i j j l))).mpr (ht ((hQ i j).mul (hA j l)))
  · exact (congrArg SlotCovTest (funext₂ (hfq i j j l))).mpr (ht ((hAs i j).mul (hQ j l)))
  · have hSe (x : P × Space × Space × (ℝ × ℝ)) : S x i l = Qθ x i l +
        (((A x)ᴴ i 0 * Q x 0 l + (A x)ᴴ i 1 * Q x 1 l) +
          (Q x i 0 * A x 0 l + Q x i 1 * A x 1 l)) := by
      rw [hS]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    refine Eq.trans ?_ (congrArg (qθ i l ξ y + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hfq i 0 0 l ξ y) (hfq i 1 1 l ξ y))
      (congrArg₂ (· + ·) (hqf i 0 0 l ξ y) (hqf i 1 1 l ξ y)))).symm
    change ρ ξ * (χ y * S _ i l) = ρ ξ * (χ y * Qθ _ i l) + ((ρ ξ * (χ y * _) + ρ ξ * (χ y * _)) +
      (ρ ξ * (χ y * _) + ρ ξ * (χ y * _)))
    rw [hSe]
    ring

/-- Appendix B.4, (B.19): the amplitudes of a family of matrix symbols depending smoothly on a
parameter are bounded at order zero, uniformly for parameters in a compact set. -/
theorem exists_slotCovEval_amplitude_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set P} {E : Set F} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : F → P × Space × Space × (ℝ × ℝ) → CMat} {c ε R : ℝ}
    (hA : IsCompact A) (hE : IsCompact E) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ∀ i j, ContDiff ℝ ∞ fun w : F × P × Space × Space × (ℝ × ℝ) ↦ Q w.1 w.2 i j)
    (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    ∃ C ≥ 0, ∀ e ∈ E, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ i j,
      ∃ b : WeylAmplitudeBounds
        (fun z ξ ↦ slotCovMatrixAmplitude (slotCovEval B χ ρ (Q e) p H N) z ξ i j) 0,
        b.C₀ = C ∧ b.C₁ = C ∧ b.C₂ = C := by
  let B' (w : (P × F) × Space) : Space →L[ℝ] Space := B (w.1.1, w.2)
  let Q' (i j : Fin 2) (w : (P × F) × Space × Space × (ℝ × ℝ)) : ℂ := Q w.1.2 (w.1.1, w.2) i j
  have hB' : ContDiff ℝ ∞ B' := hB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hQ' (i j : Fin 2) : ContDiff ℝ ∞ (Q' i j) :=
    (hQ i j).comp (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd))
  choose C hC h using fun k : Fin 2 × Fin 2 ↦ exists_slotCov_test_amplitude_bounds
    (A := A ×ˢ E) (hA.prod hE) hK hc (fun w hw ↦ hEll w.1 hw.1) hB' hχ hχK (hQ' k.1 k.2) hρ
    hε hlo hhi
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ ↦ hC k, fun e he p hp H hH N hN i j ↦ ?_⟩
  obtain ⟨b, h₀, h₁, h₂⟩ := h (i, j) (p, e) ⟨hp, he⟩ H hH N hN
  have hle : C (i, j) ≤ ∑ k, C k := Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_univ (i, j))
  have hbig (r : ℝ) (ξ : Space) : C (i, j) * japaneseBracket ξ ^ r ≤
      (∑ k, C k) * japaneseBracket ξ ^ r :=
    mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  exact ⟨{ measurable := b.measurable
           contDiff := b.contDiff
           C₀ := ∑ k, C k
           C₁ := ∑ k, C k
           C₂ := ∑ k, C k
           norm_le := fun z ξ ↦ (b.norm_le z ξ).trans (by rw [h₀]; exact hbig _ ξ)
           norm_fderiv_le := fun z ξ ↦ (b.norm_fderiv_le z ξ).trans (by rw [h₁]; exact hbig _ ξ)
           norm_second_fderiv_le := fun z ξ ↦
             (b.norm_second_fderiv_le z ξ).trans (by rw [h₂]; exact hbig _ ξ) }, rfl, rfl, rfl⟩

end Evaluated

end NLW
