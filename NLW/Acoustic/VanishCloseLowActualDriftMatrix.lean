module

public import NLW.Acoustic.VanishCloseLowActualProfiles
public import NLW.Acoustic.VanishCloseLowCopyLaw

import NLW.Scalar.CurrentDomination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut-off matrix of the low system

Step 3 of the proof of Lemma 8.11: the matrix `C' = Ψ₀⁻¹ C Ψ₀ + (r₁ - δ) k (∂_k Ψ₀⁻¹) Ψ₀` is affine
in the rate `r₁` (`𝔩` in the paper). Its two coefficients are cut off to a band around `[0, 1 / 8]`
in which the regular frame is smooth.

* `VanishCloseLowActualDriftCutoff`: the coefficients `u i j` and `v i j` of the cut-off matrix.
* `exists_vanishCloseLowActualDriftCutoff`: their existence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

namespace VanishCloseLowActualPeriodic

variable {Λ Λ' : ℝ} {F G : ℝ × ℝ → ℂ}

theorem add (hF : VanishCloseLowActualPeriodic Λ F) (hG : VanishCloseLowActualPeriodic Λ G) :
    VanishCloseLowActualPeriodic Λ fun x ↦ F x + G x :=
  ⟨hF.smooth.add hG.smooth, fun θ κ ↦ by rw [hF.periodic, hG.periodic], fun θ κ h ↦ by
    rw [hF.support θ κ h, hG.support θ κ h, add_zero]⟩

theorem const_mul (hF : VanishCloseLowActualPeriodic Λ F) (c : ℂ) :
    VanishCloseLowActualPeriodic Λ fun x ↦ c * F x :=
  ⟨contDiff_const.mul hF.smooth, fun θ κ ↦ by rw [hF.periodic], fun θ κ h ↦ by
    rw [hF.support θ κ h, mul_zero]⟩

theorem mul (hF : VanishCloseLowActualPeriodic Λ F) (hG : VanishCloseLowActualPeriodic Λ' G) :
    VanishCloseLowActualPeriodic Λ' fun x ↦ F x * G x :=
  ⟨hF.smooth.mul hG.smooth, fun θ κ ↦ by rw [hF.periodic, hG.periodic], fun θ κ h ↦ by
    rw [hG.support θ κ h, mul_zero]⟩

end VanishCloseLowActualPeriodic

/-- The two coefficients `u`, `v` of the matrix `r u + v` which is the matrix `C'` of the low system
with the rate `r₁ = r` for frequencies in `[0, 1 / 8]`. The rows of the matrix applied to the cut-off
inverse frame are the rates of the entries without the damping of the rows. -/
structure VanishCloseLowActualDriftCutoff (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (χ : ℝ → ℝ) (c δ : ℝ) (u v : Bool → Bool → ℝ × ℝ → ℂ) : Prop where
  periodic_rate : ∀ i j, VanishCloseLowActualPeriodic (1 / 4) (u i j)
  periodic_rest : ∀ i j, VanishCloseLowActualPeriodic (1 / 4) (v i j)
  entry : ∀ i j θ, ∀ κ ∈ Icc (0 : ℝ) (1 / 8), ∀ r : ℝ, (r : ℂ) * u i j (θ, κ) + v i j (θ, κ) =
    vanishCloseLowDrift p hP hg c δ (-r) (θ, κ) (vanishCloseLowActualIndex i)
      (vanishCloseLowActualIndex j)
  first : ∀ i θ, ∀ κ ∈ Icc (0 : ℝ) (1 / 8), ∀ r : ℂ,
    r * vanishCloseLowActualFrame p hP hg χ i 0 (θ, κ) +
        (r - δ) * vanishCloseLowActualScaling (vanishCloseLowActualFrame p hP hg χ i 0) (θ, κ) -
          ((c + δ / 2 : ℝ) : ℂ) * vanishCloseLowActualFrame p hP hg χ i 0 (θ, κ) =
      (r * u i true (θ, κ) + v i true (θ, κ)) * vanishCloseLowActualFrame p hP hg χ true 0 (θ, κ) +
        (r * u i false (θ, κ) + v i false (θ, κ)) *
          vanishCloseLowActualFrame p hP hg χ false 0 (θ, κ)
  second : ∀ i θ, ∀ κ ∈ Icc (0 : ℝ) (1 / 8), ∀ r : ℂ,
    (r - δ) * vanishCloseLowActualScaling (vanishCloseLowActualFrame p hP hg χ i 1) (θ, κ) -
        ((c - δ / 2 : ℝ) : ℂ) * vanishCloseLowActualFrame p hP hg χ i 1 (θ, κ) =
      (r * u i true (θ, κ) + v i true (θ, κ)) * vanishCloseLowActualFrame p hP hg χ true 1 (θ, κ) +
        (r * u i false (θ, κ) + v i false (θ, κ)) *
          vanishCloseLowActualFrame p hP hg χ false 1 (θ, κ)
  current : ∀ i θ, ∀ κ ∈ Icc (0 : ℝ) (1 / 8), ∀ r : ℝ,
    2 * ((r : ℂ) * u i i (θ, κ) + v i i (θ, κ)).re = r - 2 * c

/-- For exponents above a numerical bound, the matrix of the low system can be cut off to a band where
the cutoff of the inverse frame is one. -/
theorem exists_vanishCloseLowActualDriftCutoff :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ (c δ : ℝ) {χ ζ : ℝ → ℝ} {Λ : ℝ}, VanishCloseLowActualCutoff p hPc hgc χ ζ Λ →
        ∃ u v : Bool → Bool → ℝ × ℝ → ℂ, VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v := by
  obtain ⟨p₀, hp₀, hband⟩ := exists_lowActual_open_band
  obtain ⟨p₁, hcirc⟩ := exists_vanishCloseLowDrift_circle
  refine ⟨max p₀ p₁, hp₀.trans (le_max_left _ _), ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc c δ χ ζ Λ hC
  obtain ⟨-, U, hU, hIU, -, hR, hk⟩ := hband ((le_max_left _ _).trans hp) hodd hP hg h₀ heven hanti
  let R := oscillatorRegularHillFrame p hPc hgc
  let V : Set ℝ := U ∩ Ioo (-(1 / 4)) (1 / 4)
  have hV : IsOpen V := hU.inter isOpen_Ioo
  have hIV : Icc (0 : ℝ) (1 / 8) ⊆ V := fun κ hκ ↦
    ⟨hIU hκ, by constructor <;> linarith only [hκ.1, hκ.2]⟩
  obtain ⟨σ, hσ, -, hσV, -, hσ₁⟩ := exists_contDiff_cutoff_of_isCompact_subset isCompact_Icc hV hIV
  have hσ₀ {κ : ℝ} (h : κ ∉ V) : σ κ = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (hσV h')
  have hout {κ : ℝ} (h : 1 / 4 < |κ|) : σ κ = 0 := hσ₀ fun h' ↦
    absurd (abs_lt.2 h'.2) h.le.not_gt
  let E (a b : Fin 2) (x : ℝ × ℝ) : ℂ := σ x.2 * R x a b
  have hentry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ R x i j) (univ ×ˢ U) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp_contDiffOn hR
  have hE (a b : Fin 2) : VanishCloseLowActualPeriodic (1 / 4) (E a b) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun θ κ ↦ ?_, fun θ κ h ↦ ?_⟩
    · by_cases h : x.2 ∈ V
      · have hx : (univ : Set ℝ) ×ˢ U ∈ 𝓝 x := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, h.1⟩
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (hσ.contDiffAt.comp x contDiffAt_snd)).mul ((hentry a b).contDiffAt hx)
      · have he := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ h (hσV h')
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
        simp only [E, hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
    · by_cases h : κ ∈ V
      · have h₁ : R (θ + Real.pi, κ) = R (θ, κ) := (hk κ h.1).1 θ
        simp only [E, h₁]
      · simp only [E, hσ₀ h, Complex.ofReal_zero, zero_mul]
    · simp only [E, hout h, Complex.ofReal_zero, zero_mul]
  let F := vanishCloseLowActualFrame p hPc hgc χ
  have hF (i : Bool) (j : Fin 2) : VanishCloseLowActualPeriodic Λ (F i j) := hC.periodic_frame i j
  let S (i : Bool) (j : Fin 2) : ℝ × ℝ → ℂ := vanishCloseLowActualScaling (F i j)
  let w (i j : Bool) (x : ℝ × ℝ) : ℂ := S i 0 x * E 0 (vanishCloseLowActualIndex j) x +
    S i 1 x * E 1 (vanishCloseLowActualIndex j) x
  have hw (i j : Bool) : VanishCloseLowActualPeriodic (1 / 4) (w i j) :=
    ((hF i 0).scaling.mul (hE _ _)).add ((hF i 1).scaling.mul (hE _ _))
  let u (i j : Bool) (x : ℝ × ℝ) : ℂ := F i 0 x * E 0 (vanishCloseLowActualIndex j) x + w i j x
  let v (i j : Bool) (x : ℝ × ℝ) : ℂ :=
    (((-((c + δ / 2 : ℝ) : ℂ)) * (F i 0 x * E 0 (vanishCloseLowActualIndex j) x)) +
      ((-((c - δ / 2 : ℝ) : ℂ)) * (F i 1 x * E 1 (vanishCloseLowActualIndex j) x))) +
        (-(δ : ℂ)) * w i j x
  -- the values on the band
  have hFv (i : Bool) (j : Fin 2) (θ : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) :
      F i j (θ, κ) = (R (θ, κ))⁻¹ (vanishCloseLowActualIndex i) j := by
    have h : χ κ = 1 := (hC.one κ hκ).self_of_nhds
    simp only [F, vanishCloseLowActualFrame, h, Complex.ofReal_one, one_mul, R]
  have hSv (i : Bool) (j : Fin 2) (θ : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) :
      S i j (θ, κ) = κ * deriv (fun k ↦ (R (θ, k))⁻¹ (vanishCloseLowActualIndex i) j) κ := by
    have h₁ := (hF i j).hasDerivAt (θ := fun _ ↦ θ) (κ := fun x ↦ x) (hasDerivAt_const κ θ)
      (hasDerivAt_id κ)
    have h₂ : (fun k ↦ F i j (θ, k)) =ᶠ[𝓝 κ]
        fun k ↦ (R (θ, k))⁻¹ (vanishCloseLowActualIndex i) j := by
      filter_upwards [hC.one κ hκ] with k hk
      simp only [F, vanishCloseLowActualFrame, hk, Complex.ofReal_one, one_mul, R]
    rw [← h₂.deriv_eq, h₁.deriv]
    simp only [S, vanishCloseLowActualScaling]
    simp
  have hEv (a b : Fin 2) (θ : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) :
      E a b (θ, κ) = R (θ, κ) a b := by
    have h : σ κ = 1 := hσ₁ hκ
    simp only [E, h, Complex.ofReal_one, one_mul]
  have hentryv (i j : Bool) (θ : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) (r : ℝ) :
      (r : ℂ) * u i j (θ, κ) + v i j (θ, κ) = vanishCloseLowDrift p hPc hgc c δ (-r) (θ, κ)
        (vanishCloseLowActualIndex i) (vanishCloseLowActualIndex j) := by
    simp only [u, v, w, hFv _ _ θ hκ, hSv _ _ θ hκ, hEv _ _ θ hκ]
    simp only [vanishCloseLowDrift, lowFrameDriftMatrix, lowDriftMatrix, neg_neg, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ite_true, ite_false, Fin.isValue,
      one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, R]
    push_cast
    ring
  have hinv (θ : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) (a b : Fin 2) :
      R (θ, κ) a 0 * (R (θ, κ))⁻¹ 0 b + R (θ, κ) a 1 * (R (θ, κ))⁻¹ 1 b =
        (1 : Mat₂) a b := by
    have hd : IsUnit (R (θ, κ)).det := isUnit_iff_ne_zero.2 ((hk κ (hIU hκ)).2 θ).1
    rw [← Matrix.mul_nonsing_inv _ hd, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨u, v, fun i j ↦ ((hF i 0).mul (hE _ _)).add (hw i j), fun i j ↦
    ((((hF i 0).mul (hE _ _)).const_mul _).add (((hF i 1).mul (hE _ _)).const_mul _)).add
      ((hw i j).const_mul _), fun i j θ κ hκ r ↦ hentryv i j θ hκ r, fun i θ κ hκ r ↦ ?_,
    fun i θ κ hκ r ↦ ?_, fun i θ κ hκ r ↦ ?_⟩
  · have h₁ := hinv θ hκ 0 0
    have h₂ := hinv θ hκ 1 0
    rw [Matrix.one_apply_eq] at h₁
    rw [Matrix.one_apply_ne (by norm_num)] at h₂
    change r * F i 0 (θ, κ) + (r - δ) * S i 0 (θ, κ) - _ * F i 0 (θ, κ) =
      _ * F true 0 (θ, κ) + _ * F false 0 (θ, κ)
    simp only [u, v, w, hEv _ _ θ hκ, hFv true _ θ hκ, hFv false _ θ hκ, vanishCloseLowActualIndex,
      ite_true, Bool.false_eq_true, ite_false]
    linear_combination (-(r * F i 0 (θ, κ) + (r - δ) * S i 0 (θ, κ) -
      ((c + δ / 2 : ℝ) : ℂ) * F i 0 (θ, κ))) * h₁ - ((r - δ) * S i 1 (θ, κ) -
        ((c - δ / 2 : ℝ) : ℂ) * F i 1 (θ, κ)) * h₂
  · have h₁ := hinv θ hκ 0 1
    have h₂ := hinv θ hκ 1 1
    rw [Matrix.one_apply_ne (by norm_num)] at h₁
    rw [Matrix.one_apply_eq] at h₂
    change (r - δ) * S i 1 (θ, κ) - _ * F i 1 (θ, κ) =
      _ * F true 1 (θ, κ) + _ * F false 1 (θ, κ)
    simp only [u, v, w, hEv _ _ θ hκ, hFv true _ θ hκ, hFv false _ θ hκ, vanishCloseLowActualIndex,
      ite_true, Bool.false_eq_true, ite_false]
    linear_combination (-(r * F i 0 (θ, κ) + (r - δ) * S i 0 (θ, κ) -
      ((c + δ / 2 : ℝ) : ℂ) * F i 0 (θ, κ))) * h₁ - ((r - δ) * S i 1 (θ, κ) -
        ((c - δ / 2 : ℝ) : ℂ) * F i 1 (θ, κ)) * h₂
  · obtain ⟨-, -, hd⟩ := hcirc ((le_max_right _ _).trans hp) hodd hP hg h₀ heven hanti c δ
      (X := Unit) ⟨fun _ ↦ ⟨κ, hκ⟩, continuous_const⟩ ⟨fun _ ↦ -r, continuous_const⟩
    rw [hentryv i i θ hκ r]
    refine (hd (vanishCloseLowActualIndex i) () θ).trans ?_
    change - -r - 2 * c = _
    rw [neg_neg]

end NLW
