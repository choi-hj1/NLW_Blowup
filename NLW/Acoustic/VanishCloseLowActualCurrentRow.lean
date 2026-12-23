module

public import NLW.Acoustic.VanishCloseLowActualRow

import NLW.Acoustic.VanishCloseLowActualBand
import NLW.Oscillator.Existence
import NLW.Oscillator.RegularAssembly
import NLW.Scalar.CurrentDomination
import NLW.Scalar.LowMiddleCurrent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The velocity row of the low frame

Section 8.8, step 4 of the proof of Lemma 8.11. On frequencies which are bounded below the velocity
of the oscillator is the row `(g' / κ, (1 + α) g) R₀` (the second row of `𝖰 Ψ₀` in (8.25), with `g =
P'`) applied to the two signed fields. Together with the displacement row it gives the current: the
imaginary part of the product of the two rows is diagonal and equal to the sign, for every value of
the fast angle.

* `VanishCloseLowActualCurrentCutoff`: the cut-off velocity row.
* `exists_vanishCloseLowActualCurrentCutoff`: its existence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- A cutoff `e` of the frequency, one on `[b, 1 / 8]` and zero up to `b / 2` and from `1 / 4` on, and the
entries `τ i` of the velocity row `(g' / κ, (1 + α) g) R₀` times `e`. The product with the cut-off
inverse frame is `e` times the row, and the current of the velocity row and the displacement row `ρ` is
the sign. -/
structure VanishCloseLowActualCurrentCutoff (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (χ : ℝ → ℝ) (ρ : Bool → ℝ × ℝ → ℂ) (b : ℝ) (e : ℝ → ℝ)
    (τ : Bool → ℝ × ℝ → ℂ) : Prop where
  smooth_cutoff : ContDiff ℝ ∞ e
  low : ∀ κ, κ ≤ b / 2 → e κ = 0
  high : ∀ κ, 1 / 4 < |κ| → e κ = 0
  one : ∀ κ ∈ Icc b (1 / 8), e κ = 1
  smooth : ∀ i, ContDiff ℝ ∞ (τ i)
  periodic : ∀ i θ κ, τ i (θ + 2 * Real.pi, κ) = τ i (θ, κ)
  support : ∀ i θ κ, 1 / 4 < |κ| → τ i (θ, κ) = 0
  first : ∀ θ κ, ∑ i, τ i (θ, κ) * vanishCloseLowActualFrame p hP hg χ i 0 (θ, κ) =
    ((e κ / κ * -(P θ ^ p) : ℝ) : ℂ)
  second : ∀ θ κ, ∑ i, τ i (θ, κ) * vanishCloseLowActualFrame p hP hg χ i 1 (θ, κ) =
    ((e κ * ((1 + oscillatorAlpha p) * g θ) : ℝ) : ℂ)
  current : ∀ θ, ∀ κ ∈ Icc b (1 / 8), ∀ i j,
    τ i (θ, κ) * conj (ρ j (θ, κ)) - ρ i (θ, κ) * conj (τ j (θ, κ)) =
      if i = j then 2 * Complex.I * lowSheetSign i else 0

/-- For exponents above a numerical bound the velocity row can be cut off to frequencies which are
bounded below. -/
theorem exists_vanishCloseLowActualCurrentCutoff :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {χ ζ σ : ℝ → ℝ} {ρ : Bool → ℝ × ℝ → ℂ} {Λ : ℝ}, VanishCloseLowActualCutoff p hPc hgc χ ζ Λ →
        VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ → ∀ b > (0 : ℝ),
          ∃ (e : ℝ → ℝ) (τ : Bool → ℝ × ℝ → ℂ),
            VanishCloseLowActualCurrentCutoff p hPc hgc χ ρ b e τ := by
  obtain ⟨p₀, hp₀, hband⟩ := exists_lowActual_open_band
  obtain ⟨p₁, _, -, hframe⟩ := exists_oscillator_regular_hill_frame_band
  refine ⟨max p₀ p₁, hp₀.trans (le_max_left _ _), ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc χ ζ σ ρ Λ hC hR b hb
  obtain ⟨-, U, hU, hIU, -, hRs, hk⟩ :=
    hband ((le_max_left _ _).trans hp) hodd hP hg h₀ heven hanti
  obtain ⟨-, -, -, -, -, -, -, hcur⟩ :=
    hframe ((le_max_right _ _).trans hp) hodd hP hg h₀ heven hanti
  let R := oscillatorRegularHillFrame p hPc hgc
  have hp₂ : 1 < p := lt_of_lt_of_le one_lt_two ((hp₀.trans (le_max_left _ _)).trans hp)
  have hPg := oscillator_contDiff hP hg
  -- the band
  let O : Set ℝ := {κ | χ =ᶠ[𝓝 κ] fun _ ↦ 1}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  let V : Set ℝ := (U ∩ O) ∩ Ioo (b / 2) (1 / 4)
  have hV : IsOpen V := (hU.inter hO).inter isOpen_Ioo
  have hIV : Icc b (1 / 8) ⊆ V := fun κ hκ ↦
    have h : κ ∈ Icc (0 : ℝ) (1 / 8) := ⟨hb.le.trans hκ.1, hκ.2⟩
    ⟨⟨hIU h, hC.one κ h⟩, by constructor <;> linarith only [hκ.1, hκ.2, hb]⟩
  obtain ⟨e, he, -, heV, -, he₁⟩ := exists_contDiff_cutoff_of_isCompact_subset isCompact_Icc hV hIV
  have he₀ {κ : ℝ} (h : κ ∉ V) : e κ = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (heV h')
  have hout {κ : ℝ} (h : 1 / 4 < |κ|) : e κ = 0 := he₀ fun h' ↦ by
    have h₁ : |κ| < 1 / 4 := abs_lt.2 ⟨by linarith only [h'.2.1, hb], h'.2.2⟩
    exact absurd h₁ h.le.not_gt
  have hχ₁ {κ : ℝ} (h : κ ∈ V) : χ κ = 1 := h.1.2.self_of_nhds
  have hne {κ : ℝ} (h : κ ∈ V) : κ ≠ 0 := (lt_trans (half_pos hb) h.2.1).ne'
  let v₀ (x : ℝ × ℝ) : ℂ := ((e x.2 / x.2 * -(P x.1 ^ p) : ℝ) : ℂ)
  let v₁ (x : ℝ × ℝ) : ℂ := ((e x.2 * ((1 + oscillatorAlpha p) * g x.1) : ℝ) : ℂ)
  let τ (i : Bool) (x : ℝ × ℝ) : ℂ :=
    v₀ x * R x 0 (vanishCloseLowActualIndex i) + v₁ x * R x 1 (vanishCloseLowActualIndex i)
  have hentry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ R x i j) (univ ×ˢ U) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp_contDiffOn hRs
  have hzero {κ : ℝ} (h : κ ∉ V) (θ : ℝ) : v₀ (θ, κ) = 0 ∧ v₁ (θ, κ) = 0 := by
    simp only [v₀, v₁, he₀ h, zero_div, zero_mul, Complex.ofReal_zero, and_self]
  -- the product with the inverse frame
  have hinv (θ : ℝ) {κ : ℝ} (hκ : κ ∈ V) (j : Fin 2) :
      ∑ i, τ i (θ, κ) * vanishCloseLowActualFrame p hPc hgc χ i j (θ, κ) =
        (![v₀ (θ, κ), v₁ (θ, κ)] : Fin 2 → ℂ) j := by
    have hd : IsUnit (R (θ, κ)).det := isUnit_iff_ne_zero.2 ((hk κ hκ.1.1).2 θ).1
    have h : (![v₀ (θ, κ), v₁ (θ, κ)] ᵥ* R (θ, κ)) ᵥ* (R (θ, κ))⁻¹ = ![v₀ (θ, κ), v₁ (θ, κ)] := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hd, Matrix.vecMul_one]
    have hj := congrFun h j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hj
    rw [← hj, Fintype.sum_bool]
    simp only [τ, vanishCloseLowActualFrame, vanishCloseLowActualIndex, hχ₁ hκ, Complex.ofReal_one,
      one_mul, ite_true, Bool.false_eq_true, ite_false, R, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hprod (θ κ : ℝ) (j : Fin 2) :
      ∑ i, τ i (θ, κ) * vanishCloseLowActualFrame p hPc hgc χ i j (θ, κ) =
        (![v₀ (θ, κ), v₁ (θ, κ)] : Fin 2 → ℂ) j := by
    by_cases h : κ ∈ V
    · exact hinv θ h j
    · obtain ⟨h₁, h₂⟩ := hzero h θ
      simp only [τ, h₁, h₂, zero_mul, add_zero, Finset.sum_const_zero]
      fin_cases j <;> rfl
  refine ⟨e, τ, he, fun κ hκ ↦ he₀ fun h ↦ hκ.not_gt h.2.1, fun κ h ↦ hout h, fun κ hκ ↦ he₁ hκ,
    fun i ↦ ?_, fun i θ κ ↦ ?_, fun i θ κ h ↦ ?_, fun θ κ ↦ hprod θ κ 0, fun θ κ ↦ hprod θ κ 1,
    fun θ κ hκ i j ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases h : x.2 ∈ V
    · have hx : (univ : Set ℝ) ×ˢ U ∈ 𝓝 x := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, h.1.1⟩
      have he' : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ e x.2) x := he.contDiffAt.comp x contDiffAt_snd
      have h₁ : ContDiffAt ℝ ∞ v₀ x := Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((he'.div contDiffAt_snd (hne h)).mul ((hPg.1.comp contDiff_fst).pow p).neg.contDiffAt)
      have h₂ : ContDiffAt ℝ ∞ v₁ x := Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (he'.mul (contDiff_const.mul (hPg.2.comp contDiff_fst)).contDiffAt)
      exact (h₁.mul ((hentry 0 _).contDiffAt hx)).add (h₂.mul ((hentry 1 _).contDiffAt hx))
    · have hz := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ h (heV h')
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually hz] with y hy
      simp only [τ, v₀, v₁, hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_div, add_zero]
  · by_cases h : κ ∈ V
    · have hRp : R (θ + 2 * Real.pi, κ) = R (θ, κ) := by
        have h₁ := (hk κ h.1.1).1
        have h₂ : R (θ + Real.pi + Real.pi, κ) = R (θ + Real.pi, κ) := h₁ (θ + Real.pi)
        have h₃ : R (θ + Real.pi, κ) = R (θ, κ) := h₁ θ
        rw [two_mul, ← add_assoc, h₂, h₃]
      have hPp : P (θ + 2 * Real.pi) = P θ := hanti.periodic_two_mul θ
      have hgp : g (θ + 2 * Real.pi) = g θ := by
        have h₁ : HasDerivAt (fun x ↦ P (x + 2 * Real.pi)) (g (θ + 2 * Real.pi)) θ :=
          (hP _).comp_add_const θ _
        rw [show (fun x ↦ P (x + 2 * Real.pi)) = P from funext hanti.periodic_two_mul] at h₁
        exact h₁.unique (hP θ)
      simp only [τ, v₀, v₁, hRp, hPp, hgp]
    · obtain ⟨h₁, h₂⟩ := hzero h θ
      obtain ⟨h₃, h₄⟩ := hzero h (θ + 2 * Real.pi)
      simp only [τ, h₁, h₂, h₃, h₄, zero_mul]
  · simp only [τ, v₀, v₁, hout h, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  · have hκ₀ : κ ≠ 0 := (hb.trans_le hκ.1).ne'
    have hκ' : κ ∈ Icc (0 : ℝ) (1 / 8) := ⟨hb.le.trans hκ.1, hκ.2⟩
    have hmat := low_middle_frame_current (χ := fun _ ↦ 1) (θ := θ) (R := R (θ, κ)) hp₂ hκ₀ rfl hP hg
      ((hcur κ hκ').2.2.2 θ).2.1
    let S := lowMiddleChange P g (fun _ ↦ 1) (oscillatorAlpha p) κ θ * R (θ, κ)
    have hρ (i : Bool) : ρ i (θ, κ) = S 0 (vanishCloseLowActualIndex i) := by
      rw [hR.row i θ κ hκ']
      simp only [S, lowMiddleChange, oscillatorLowDisplacementRow, Matrix.vecMul, Matrix.mul_apply,
        dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofRealHom_eq_coe, R]
    have hτ (i : Bool) : τ i (θ, κ) = S 1 (vanishCloseLowActualIndex i) := by
      simp only [S, τ, v₀, v₁, he₁ hκ, Pi.one_apply, lowMiddleChange, Matrix.mul_apply,
        Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofRealHom_eq_coe, (hg θ).deriv, one_mul]
      rw [mul_comm (1 / κ)]
    have hentry' (i j : Fin 2) :
        S 1 i * conj (S 0 j) - S 0 i * conj (S 1 j) = 2 * Complex.I * lowSignedCurrent j i := by
      have h₁ := congrFun (congrFun hmat j) i
      change (Sᴴ * hillCurrentMatrix * S) j i = _ at h₁
      rw [← h₁]
      simp only [hillCurrentMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
      field_simp
      ring
    rw [hρ, hρ, hτ, hτ, hentry']
    cases i <;> cases j <;>
      simp [lowSignedCurrent, vanishCloseLowActualIndex, lowSheetSign, Matrix.diagonal]

end NLW
