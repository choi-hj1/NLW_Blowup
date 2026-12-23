module

public import NLW.Acoustic.VanishCloseLowActualFrame
public import NLW.Scalar.LowScalarDisplacement

import NLW.Scalar.CurrentDomination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut-off displacement row

(8.17) and step 2 of the proof of Lemma 8.11: the row `(g, k ℓ) Ψ₀` reconstructs the displacement
from the two low fields. It is cut off to a band around `[0, 1 / 8]` in which the regular frame is
smooth and the cutoff of the inverse frame is one.

* `VanishCloseLowActualRowCutoff`: the cutoff `σ` and the entries `ρ i` of the cut-off row.
* `exists_vanishCloseLowActualRowCutoff`: their existence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- A cutoff `σ` of the frequency, one on `[0, 1 / 8]` and zero from `1 / 4` on, and the entries
`ρ i` of the row `(g, κ ℓ) R₀` times `σ`. The entries are smooth and periodic in the angle, and on
`[0, 1 / 8]` their product with the cut-off inverse frame is the row `σ (g, κ ℓ)`. -/
structure VanishCloseLowActualRowCutoff (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (χ σ : ℝ → ℝ) (ρ : Bool → ℝ × ℝ → ℂ) : Prop where
  smooth_cutoff : ContDiff ℝ ∞ σ
  mem : ∀ κ, σ κ ∈ Icc (0 : ℝ) 1
  support_cutoff : ∀ κ, 1 / 4 < |κ| → σ κ = 0
  one : ∀ κ ∈ Icc (0 : ℝ) (1 / 8), σ κ = 1
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  periodic : ∀ i θ κ, ρ i (θ + 2 * Real.pi, κ) = ρ i (θ, κ)
  support : ∀ i θ κ, 1 / 4 < |κ| → ρ i (θ, κ) = 0
  row : ∀ i θ, ∀ κ ∈ Icc (0 : ℝ) (1 / 8),
    ρ i (θ, κ) = oscillatorLowDisplacementRow p hP hg (θ, κ) (vanishCloseLowActualIndex i)
  first : ∀ θ κ, ∑ i, ρ i (θ, κ) * vanishCloseLowActualFrame p hP hg χ i 0 (θ, κ) = σ κ * g θ
  second : ∀ θ κ, ∑ i, ρ i (θ, κ) * vanishCloseLowActualFrame p hP hg χ i 1 (θ, κ) =
    σ κ * (κ * (oscillatorAlpha p * P θ) : ℝ)

/-- For exponents above a numerical bound, the displacement row can be cut off to a band where the
cutoff of the inverse frame is one. -/
theorem exists_vanishCloseLowActualRowCutoff :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {χ ζ : ℝ → ℝ} {Λ : ℝ}, VanishCloseLowActualCutoff p hPc hgc χ ζ Λ →
        ∃ (σ : ℝ → ℝ) (ρ : Bool → ℝ × ℝ → ℂ), VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ := by
  obtain ⟨p₀, hp₀, hband⟩ := exists_lowActual_open_band
  refine ⟨p₀, hp₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc χ ζ Λ hC
  obtain ⟨-, U, hU, hIU, -, hR, hk⟩ := hband hp hodd hP hg h₀ heven hanti
  let R := oscillatorRegularHillFrame p hPc hgc
  have hp₁ : 1 ≤ p := (by norm_num : 1 ≤ 2).trans (hp₀.trans hp)
  -- smoothness of the profile
  have hPg : ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ g := by
    have h (n : ℕ) : ContDiff ℝ n P ∧ ContDiff ℝ n g := by
      induction n with
      | zero => exact ⟨contDiff_zero.2 hPc, contDiff_zero.2 hgc⟩
      | succ n ih =>
        push_cast
        refine ⟨contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hP x).differentiableAt, by simp, ?_⟩,
          contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hg x).differentiableAt, by simp, ?_⟩⟩
        · rw [show deriv P = g from funext fun x ↦ (hP x).deriv]
          exact ih.2
        · rw [show deriv g = fun x ↦ -(P x ^ p) from funext fun x ↦ (hg x).deriv]
          exact (ih.1.pow p).neg
    exact ⟨contDiff_infty.2 fun n ↦ (h n).1, contDiff_infty.2 fun n ↦ (h n).2⟩
  -- the band
  let O : Set ℝ := {κ | χ =ᶠ[𝓝 κ] fun _ ↦ 1}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  let V : Set ℝ := (U ∩ O) ∩ Ioo (-(1 / 4)) (1 / 4)
  have hV : IsOpen V := (hU.inter hO).inter isOpen_Ioo
  have hIV : Icc (0 : ℝ) (1 / 8) ⊆ V := fun κ hκ ↦
    ⟨⟨hIU hκ, hC.one κ hκ⟩, by constructor <;> linarith only [hκ.1, hκ.2]⟩
  obtain ⟨σ, hσ, -, hσV, hσm, hσ₁⟩ := exists_contDiff_cutoff_of_isCompact_subset isCompact_Icc hV hIV
  have hσ₀ {κ : ℝ} (h : κ ∉ V) : σ κ = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (hσV h')
  have hout {κ : ℝ} (h : 1 / 4 < |κ|) : σ κ = 0 := hσ₀ fun h' ↦
    absurd (abs_lt.2 h'.2) h.le.not_gt
  have hχ₁ {κ : ℝ} (h : κ ∈ V) : χ κ = 1 := h.1.2.self_of_nhds
  let ρ (i : Bool) (x : ℝ × ℝ) : ℂ :=
    σ x.2 * oscillatorLowDisplacementRow p hPc hgc x (vanishCloseLowActualIndex i)
  have hentry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ R x i j) (univ ×ˢ U) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp_contDiffOn hR
  have hv₀ : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ (g x.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hPg.2.comp contDiff_fst)
  have hv₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ ((x.2 * (oscillatorAlpha p * P x.1) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul (contDiff_const.mul (hPg.1.comp contDiff_fst)))
  have hrow (x : ℝ × ℝ) (j : Fin 2) : oscillatorLowDisplacementRow p hPc hgc x j =
      (g x.1 : ℂ) * R x 0 j + ((x.2 * (oscillatorAlpha p * P x.1) : ℝ) : ℂ) * R x 1 j := by
    simp only [oscillatorLowDisplacementRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, R]
  -- the product with the inverse frame
  have hinv (θ : ℝ) {κ : ℝ} (hκ : κ ∈ V) (j : Fin 2) :
      ∑ i, ρ i (θ, κ) * vanishCloseLowActualFrame p hPc hgc χ i j (θ, κ) =
        σ κ * (![(g θ : ℂ), ((κ * (oscillatorAlpha p * P θ) : ℝ) : ℂ)] : Fin 2 → ℂ) j := by
    have hd : IsUnit (R (θ, κ)).det := isUnit_iff_ne_zero.2 ((hk κ hκ.1.1).2 θ).1
    have h : oscillatorLowDisplacementRow p hPc hgc (θ, κ) ᵥ* (R (θ, κ))⁻¹ =
        ![(g θ : ℂ), ((κ * (oscillatorAlpha p * P θ) : ℝ) : ℂ)] := by
      rw [oscillatorLowDisplacementRow, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hd,
        Matrix.vecMul_one]
    have hj := congrFun h j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hj
    rw [← hj, Fintype.sum_bool]
    simp only [ρ, vanishCloseLowActualFrame, vanishCloseLowActualIndex, hχ₁ hκ, Complex.ofReal_one,
      one_mul, ite_true, Bool.false_eq_true, ite_false, R]
    ring
  have hzero (θ : ℝ) {κ : ℝ} (hκ : κ ∉ V) (j : Fin 2) :
      ∑ i, ρ i (θ, κ) * vanishCloseLowActualFrame p hPc hgc χ i j (θ, κ) = 0 := by
    simp only [ρ, hσ₀ hκ, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  refine ⟨σ, ρ, hσ, hσm, fun κ h ↦ hout h, fun κ hκ ↦ hσ₁ hκ, fun i ↦ ?_, fun i θ κ ↦ ?_,
    fun i θ κ h ↦ ?_, fun i θ κ hκ ↦ ?_, fun θ κ ↦ ?_, fun θ κ ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases h : x.2 ∈ V
    · have hx : (univ : Set ℝ) ×ˢ U ∈ 𝓝 x := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, h.1.1⟩
      refine (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hσ.contDiffAt.comp x contDiffAt_snd)).mul
        ((((hv₀.contDiffAt.mul ((hentry 0 _).contDiffAt hx)).add
          (hv₁.contDiffAt.mul ((hentry 1 _).contDiffAt hx)))).congr_of_eventuallyEq
            (.of_forall fun y ↦ hrow y _))
    · have he := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ h (hσV h')
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
      simp only [ρ, hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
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
      simp only [ρ, hrow, hRp, hPp, hgp]
    · simp only [ρ, hσ₀ h, Complex.ofReal_zero, zero_mul]
  · simp only [ρ, hout h, Complex.ofReal_zero, zero_mul]
  · have h : σ κ = 1 := hσ₁ hκ
    simp only [ρ, h, Complex.ofReal_one, one_mul]
  · by_cases h : κ ∈ V
    · exact (hinv θ h 0).trans rfl
    · rw [hzero θ h, hσ₀ h, Complex.ofReal_zero, zero_mul]
  · by_cases h : κ ∈ V
    · exact (hinv θ h 1).trans rfl
    · rw [hzero θ h, hσ₀ h, Complex.ofReal_zero, zero_mul]

end NLW
