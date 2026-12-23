module

public import NLW.Acoustic.VanishCloseLowActualReadout
public import NLW.Acoustic.VanishCloseLowActualEvolutionSplit
public import NLW.Acoustic.VanishCloseLowActualDriftMatrix
public import NLW.Acoustic.VanishCloseLowActualForm

import NLW.Acoustic.VanishCloseLowActualGramLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The readouts of the evolution of one signed field

(8.17) and step 3 of the proof of Lemma 8.11. The functions of the fast angle and of the ray state
which test the four polarizations in the evolution of `|Y_±|²`. They are built from smooth
approximations of the diagonal part and of the rate of the readout.

* `lowEvolutionFunction`: the functions, with `lowEvolutionFunction_angle`.
* `lowEvolutionFunction_le`: they are close to the readouts on the low window.
* `vanishCloseLowAngleSymbol_evolution`: their symbols, in terms of the four forms.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

/-- The coefficient of `Y₊ conj Y₋` in the evolution of `|Y_s|²`. -/
@[expose] def lowCrossFunction (s : Bool) (u v : Bool → Bool → ℝ × ℝ → ℂ) (f G₂ : Ray → ℝ)
    (x : ℝ × Ray) : ℂ :=
  let z := (G₂ x.2 : ℂ) * u s (!s) (x.1, 2 * Real.pi * x.2 10) +
    (f x.2 : ℂ) * v s (!s) (x.1, 2 * Real.pi * x.2 10)
  if s then conj z else z

/-- The function of the fast angle and of the ray state which tests a polarization in the evolution
of `|Y_s|²`. -/
@[expose] def lowEvolutionFunction (s : Bool) (u v : Bool → Bool → ℝ × ℝ → ℂ) (f G₁ G₂ : Ray → ℝ)
    (j : Fin 4) (x : ℝ × Ray) : ℝ :=
  (if j = (if s then 0 else 1) then G₁ x.2 else 0) +
    2 * (vanishCloseLowCross j * lowCrossFunction s u v f G₂ x).re

variable {p : ℕ} {P g χ : ℝ → ℝ} {hP : Continuous P} {hg : Continuous g} {c δ : ℝ}
  {u v : Bool → Bool → ℝ × ℝ → ℂ} {f G₁ G₂ : Ray → ℝ}

theorem lowEvolutionFunction_angle (hu : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v)
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₁ : ContDiff ℝ ∞ G₁) (hG₁s : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₂ : ContDiff ℝ ∞ G₂) (hG₂s : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (s : Bool) (j : Fin 4) : VanishCloseLowAngleFunction (lowEvolutionFunction s u v f G₁ G₂ j) where
  smooth := by
    have hx : ContDiff ℝ ∞ fun x : ℝ × Ray ↦ (x.1, 2 * Real.pi * x.2 10) := by fun_prop
    have h₁ : ContDiff ℝ ∞ (lowCrossFunction s u v f G₂) := by
      have h₂ : ContDiff ℝ ∞ fun x : ℝ × Ray ↦
          (G₂ x.2 : ℂ) * u s (!s) (x.1, 2 * Real.pi * x.2 10) +
            (f x.2 : ℂ) * v s (!s) (x.1, 2 * Real.pi * x.2 10) :=
        ((Complex.ofRealCLM.contDiff.comp (hG₂.comp contDiff_snd)).mul
          ((hu.periodic_rate s !s).smooth.comp hx)).add
            ((Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_snd)).mul
              ((hu.periodic_rest s !s).smooth.comp hx))
      cases s
      · exact h₂
      · exact Complex.conjCLE.contDiff.comp h₂
    have h₃ : ContDiff ℝ ∞ fun x : ℝ × Ray ↦ if j = (if s then 0 else 1) then G₁ x.2 else 0 := by
      by_cases hj : j = (if s then 0 else 1)
      · simp only [if_pos hj]
        exact hG₁.comp contDiff_snd
      · simp only [if_neg hj]
        exact contDiff_const
    exact h₃.add (contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul h₁)))
  periodic a r := by
    have h (w : ℝ × ℝ → ℂ) (hw : VanishCloseLowActualPeriodic (1 / 4) w) (κ : ℝ) :
        w (a + 2 * Real.pi, κ) = w (a, κ) := by
      rw [two_mul, ← add_assoc, hw.periodic, hw.periodic]
    simp only [lowEvolutionFunction, lowCrossFunction, h _ (hu.periodic_rate s !s),
      h _ (hu.periodic_rest s !s)]
  support a r hr := by
    have h {G : Ray → ℝ} (hG : tsupport G ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) : G r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        absurd (hG h) (not_lt.2 (by simpa only [classTwoThreshold] using hr))
    simp only [lowEvolutionFunction, lowCrossFunction, h hfs, h hG₁s, h hG₂s, Complex.ofReal_zero,
      zero_mul, add_zero, map_zero, ite_self, mul_zero, Complex.zero_re]

private theorem norm_cross_le (j : Fin 4) : ‖vanishCloseLowCross j‖ ≤ 1 := by
  have h : ‖(-1 + Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_neg, norm_one, Complex.norm_I]
    norm_num
  fin_cases j
  · exact h
  · exact h
  · change ‖(1 : ℂ) / 2‖ ≤ 1
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  · change ‖-Complex.I / 2‖ ≤ 1
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    norm_num

/-- (8.17). On the low window the readout of the evolution of `|Y_s|²` is the function built from
the exact diagonal part and the exact rate, so approximations give approximations of the readout.
The function `om` is the signed control of the ray. -/
theorem lowEvolutionFunction_le {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)
    (hu : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v) {s : Bool} {om : ℝ → ℝ} {ε M : ℝ}
    {x : Ray × 𝕋} (hx : 2 * Real.pi * x.1 10 ∈ Icc (0 : ℝ) (1 / 8))
    (hom : om (2 * Real.pi * x.1 10) = lowSheetSign s *
      deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg)) (2 * Real.pi * x.1 10))
    (h₁ : |G₁ x.1 - lowRayDiagonal L δ c om f x.1| ≤ ε) (h₂ : |G₂ x.1 - lowRayRate L f x.1| ≤ ε)
    (hM : ‖u s (!s) (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10)‖ ≤ M) (j : Fin 4) :
    |lowEvolutionFunction s u v f G₁ G₂ j (vanishCloseLowAngle x.2, x.1) -
      vanishCloseLowEvolutionReadout L p hP hg δ c s f j x| ≤ ε * (1 + 2 * M) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₁
  let κ := 2 * Real.pi * x.1 10
  let a := vanishCloseLowAngle x.2
  let e := lowRayError L x.1
  let C := vanishCloseLowDrift p hP hg c δ e (a, κ)
  have hC (i i' : Bool) : C (vanishCloseLowActualIndex i) (vanishCloseLowActualIndex i') =
      ((-e : ℝ) : ℂ) * u i i' (a, κ) + v i i' (a, κ) := by
    have h := hu.entry i i' a κ hx (-e)
    rw [neg_neg] at h
    exact h.symm
  have hd : 2 * (C (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re = -e - 2 * c := by
    have h := hu.current s a κ hx (-e)
    rw [← hC s s] at h
    exact h
  -- the diagonal part
  have hdiag : fderiv ℝ f x.1 ((L.field δ c x.1 0).1 - (L.field δ c x.1 1).1 -
      (lowSheetSign s * deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg)) κ) •
        (L.field δ c x.1 0).1) + f x.1 * (2 * (C (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re) =
      lowRayDiagonal L δ c om f x.1 := by
    rw [hd, lowRayDiagonal, hom]
    ring
  -- the cross part
  let z₀ := (lowRayRate L f x.1 : ℂ) * u s (!s) (a, κ) + (f x.1 : ℂ) * v s (!s) (a, κ)
  have hcross : (f x.1 : ℂ) * vanishCloseLowCrossRate C s = if s then conj z₀ else z₀ := by
    have h₃ : (f x.1 : ℂ) * C (vanishCloseLowActualIndex s) (vanishCloseLowActualIndex !s) = z₀ := by
      have h₄ : (lowRayRate L f x.1 : ℂ) = ((-e : ℝ) : ℂ) * (f x.1 : ℂ) := by
        rw [← Complex.ofReal_mul]
        rfl
      change _ = (lowRayRate L f x.1 : ℂ) * u s (!s) (a, κ) + (f x.1 : ℂ) * v s (!s) (a, κ)
      rw [hC, h₄]
      ring
    cases s
    · exact h₃
    · have h₄ := congrArg conj h₃
      rw [map_mul, Complex.conj_ofReal] at h₄
      exact h₄
  have hdiff : ‖lowCrossFunction s u v f G₂ (a, x.1) - (f x.1 : ℂ) * vanishCloseLowCrossRate C s‖ ≤
      ε * M := by
    let z := (G₂ x.1 : ℂ) * u s (!s) (a, κ) + (f x.1 : ℂ) * v s (!s) (a, κ)
    have h₃ : ‖z - z₀‖ ≤ ε * M := by
      have h₄ : z - z₀ = ((G₂ x.1 - lowRayRate L f x.1 : ℝ) : ℂ) * u s (!s) (a, κ) := by
        simp only [z, z₀]
        push_cast
        ring
      rw [h₄, norm_mul, Complex.norm_real]
      exact mul_le_mul h₂ hM (norm_nonneg _) hε
    rw [hcross, show lowCrossFunction s u v f G₂ (a, x.1) = if s then conj z else z from rfl]
    cases s
    · exact h₃
    · simp only [ite_true]
      rw [← map_sub, Complex.norm_conj]
      exact h₃
  have hsplit : lowEvolutionFunction s u v f G₁ G₂ j (a, x.1) -
      vanishCloseLowEvolutionReadout L p hP hg δ c s f j x =
        (if j = (if s then 0 else 1) then G₁ x.1 - lowRayDiagonal L δ c om f x.1 else 0) +
          2 * (vanishCloseLowCross j * (lowCrossFunction s u v f G₂ (a, x.1) -
            (f x.1 : ℂ) * vanishCloseLowCrossRate C s)).re := by
    have h₃ : vanishCloseLowEvolutionReadout L p hP hg δ c s f j x =
        (if j = (if s then 0 else 1) then lowRayDiagonal L δ c om f x.1 else 0) +
          2 * (vanishCloseLowCross j * ((f x.1 : ℂ) * vanishCloseLowCrossRate C s)).re := by
      rw [← hdiag]
      rfl
    rw [h₃, mul_sub, Complex.sub_re]
    change (if j = (if s then 0 else 1) then G₁ x.1 else 0) +
      2 * (vanishCloseLowCross j * lowCrossFunction s u v f G₂ (a, x.1)).re - _ = _
    by_cases hj : j = (if s then 0 else 1)
    · simp only [if_pos hj]
      ring
    · simp only [if_neg hj]
      ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h₃ : |if j = (if s then 0 else 1) then G₁ x.1 - lowRayDiagonal L δ c om f x.1 else 0| ≤ ε := by
    by_cases hj : j = (if s then 0 else 1)
    · rw [if_pos hj]
      exact h₁
    · rw [if_neg hj, abs_zero]
      exact hε
  have h₄ : |2 * (vanishCloseLowCross j * (lowCrossFunction s u v f G₂ (a, x.1) -
      (f x.1 : ℂ) * vanishCloseLowCrossRate C s)).re| ≤ 2 * (ε * M) := by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) two_pos.le
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cross_le j)).trans hdiff
  linarith only [h₃, h₄]

/-- The readout vanishes at the top of the low window and beyond. -/
theorem vanishCloseLowEvolutionReadout_eq_zero {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (p : ℕ)
    (hP : Continuous P) (hg : Continuous g) (δ c : ℝ) (s : Bool)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (j : Fin 4) {x : Ray × 𝕋}
    (hx : 1 / 8 ≤ 2 * Real.pi * x.1 10) : vanishCloseLowEvolutionReadout L p hP hg δ c s f j x = 0 := by
  have hn : x.1 ∉ tsupport f := fun h ↦
    absurd (hfs h) (not_lt.2 (by simpa only [classTwoThreshold] using hx))
  have h₁ : f x.1 = 0 := image_eq_zero_of_notMem_tsupport hn
  have h₂ : fderiv ℝ f x.1 = 0 := by
    by_contra h
    exact hn (support_fderiv_subset ℝ h)
  simp only [vanishCloseLowEvolutionReadout, h₁, h₂, Complex.ofReal_zero, zero_mul, mul_zero,
    Complex.zero_re, add_zero]
  split_ifs <;> rfl

/-- The symbol of the test of a polarization is the combination of the four forms of the limiting
identity. -/
theorem vanishCloseLowAngleSymbol_evolution {outer : ℝ} (ho : 0 < outer) (s : Bool)
    (u v : Bool → Bool → ℝ × ℝ → ℂ) (f G₁ G₂ : Ray → ℝ) (phase : ℝ → WeylPhaseAmbient)
    (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) (j : Fin 4) (t : ℝ) (y η : Space) :
    let S (G : Ray → ℝ) : Sym := vanishCloseLowAngleSymbol ho (fun x : ℝ × Ray ↦ G x.2) phase A H Θ
    let n : Sym := fun t y ξ ↦ S G₂ t y ξ * vanishCloseLowActualEntry₂ (u s !s) A H Θ t y ξ +
      S f t y ξ * vanishCloseLowActualEntry₂ (v s !s) A H Θ t y ξ
    let F := lowEvolutionForm s (S G₁) n
    vanishCloseLowAngleSymbol ho (lowEvolutionFunction s u v f G₁ G₂ j) phase A H Θ t y η =
      (if j = 0 then 1 else 0) * F true true t y η + (if j = 1 then 1 else 0) * F false false t y η +
        vanishCloseLowCross j * F true false t y η +
          conj (vanishCloseLowCross j) * F false true t y η := by
  intro S n F
  let κ := H t * vanishCloseLowActualRoot (A t y) η
  let X : Ray := vanishCloseLowRayPoint (phase t) y ((J η)⁻¹ • η) ((2 * Real.pi)⁻¹ * κ)
  let φ : ℝ := graphSourceCutoff ho (lt_add_one outer) y
  have hκ : 2 * Real.pi * X 10 = κ := mul_inv_cancel_left₀ Real.two_pi_pos.ne' κ
  have hS (G : Ray → ℝ) : S G t y η = (φ : ℂ) * (G X : ℂ) := Complex.ofReal_mul _ _
  have hn : n t y η = (φ : ℂ) * ((G₂ X : ℂ) * u s (!s) (Θ t, 2 * Real.pi * X 10) +
      (f X : ℂ) * v s (!s) (Θ t, 2 * Real.pi * X 10)) := by
    change S G₂ t y η * u s (!s) (Θ t, κ) + S f t y η * v s (!s) (Θ t, κ) = _
    rw [hS, hS, hκ]
    ring
  have hre (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + conj z := by
    rw [Complex.add_conj]
  have h₁ : vanishCloseLowAngleSymbol ho (lowEvolutionFunction s u v f G₁ G₂ j) phase A H Θ t y η =
      (φ : ℂ) * ((if j = (if s then 0 else 1) then (G₁ X : ℂ) else 0) +
        (vanishCloseLowCross j * lowCrossFunction s u v f G₂ (Θ t, X) +
          conj (vanishCloseLowCross j * lowCrossFunction s u v f G₂ (Θ t, X)))) := by
    have h₂ : vanishCloseLowAngleSymbol ho (lowEvolutionFunction s u v f G₁ G₂ j) phase A H Θ t y η =
      ((φ * lowEvolutionFunction s u v f G₁ G₂ j (Θ t, X) : ℝ) : ℂ) := rfl
    rw [h₂, Complex.ofReal_mul, lowEvolutionFunction, Complex.ofReal_add, hre]
    congr 2
    split_ifs <;> simp
  rw [h₁, map_mul]
  have hφ : conj (φ : ℂ) = φ := Complex.conj_ofReal φ
  cases s
  · have e₁ : F true true t y η = 0 := rfl
    have e₂ : F false false t y η = (φ : ℂ) * (G₁ X : ℂ) := hS G₁
    have e₃ : F true false t y η = (φ : ℂ) * lowCrossFunction false u v f G₂ (Θ t, X) := hn
    have e₄ : F false true t y η = (φ : ℂ) * conj (lowCrossFunction false u v f G₂ (Θ t, X)) := by
      have h₂ : F false true t y η = conj (F true false t y η) := rfl
      rw [h₂, e₃, map_mul, hφ]
    rw [e₁, e₂, e₃, e₄]
    have e₅ : (if j = (if false then 0 else 1) then (G₁ X : ℂ) else 0) =
        (if j = 1 then 1 else 0) * (G₁ X : ℂ) := by
      simp
    rw [e₅]
    ring
  · have e₁ : F false false t y η = 0 := rfl
    have e₂ : F true true t y η = (φ : ℂ) * (G₁ X : ℂ) := hS G₁
    have e₃ : F false true t y η = (φ : ℂ) * conj (lowCrossFunction true u v f G₂ (Θ t, X)) := by
      refine hn.trans (congrArg ((φ : ℂ) * ·) ?_)
      exact (Complex.conj_conj _).symm
    have e₄ : F true false t y η = (φ : ℂ) * lowCrossFunction true u v f G₂ (Θ t, X) := by
      have h₂ : F true false t y η = conj (F false true t y η) := rfl
      rw [h₂, e₃, map_mul, hφ, Complex.conj_conj]
    rw [e₁, e₂, e₃, e₄]
    have e₅ : (if j = (if true then 0 else 1) then (G₁ X : ℂ) else 0) =
        (if j = 0 then 1 else 0) * (G₁ X : ℂ) := by
      simp
    rw [e₅]
    ring

end NLW
