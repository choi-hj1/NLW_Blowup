module

public import NLW.Acoustic.VanishCloseLowActualSecond

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols whose first derivatives are symbols

Lemma 8.7, with the Weyl calculus of Appendix B.4. The second term of the product of two Weyl
operators is the Poisson bracket of the symbols, so the first derivatives of the symbols have to be
in the classes of symbols too. A derivative in the position has the order of the symbol, a
derivative in the frequency has one order less.

* `VanishCloseLowActualJet`: a symbol whose first derivatives are symbols.
* `VanishCloseLowActualJet.mul`: products.
* `vanishCloseLowActualPoisson`, `VanishCloseLowActualJet.poisson`: the Poisson bracket of symbols of
  orders `j` and `k` is a symbol of order `j + k - 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The derivative of a symbol in the position. -/
@[expose] def vanishCloseLowActualSpace (i : Fin 3) (s : Sym) : Sym :=
  fun t y ξ ↦ fderiv ℝ (uncurry (s t)) (y, ξ) (𝐞 i, 0)

/-- The derivative of a symbol in the frequency. -/
@[expose] def vanishCloseLowActualFrequency (i : Fin 3) (s : Sym) : Sym :=
  fun t y ξ ↦ fderiv ℝ (uncurry (s t)) (y, ξ) (0, 𝐞 i)

/-- The Poisson bracket of two symbols, in the sign of the Hamilton field of the first one. -/
@[expose] def vanishCloseLowActualPoisson (a b : Sym) : Sym :=
  fun t y ξ ↦ highSignedHamilton (uncurry (a t)) (uncurry (b t)) (y, ξ)

/-- A symbol of order `j` whose derivatives in the position are symbols of order `j` and whose
derivatives in the frequency are symbols of order `j - 1`. -/
structure VanishCloseLowActualJet (K : Set Space) (y₀ : Space) (j C : ℝ) (s : Sym) : Prop where
  symbol : VanishCloseLowActualSymbol K y₀ j C s
  space : ∀ i, VanishCloseLowActualSymbol K y₀ j C (vanishCloseLowActualSpace i s)
  frequency : ∀ i, VanishCloseLowActualSymbol K y₀ (j - 1) C (vanishCloseLowActualFrequency i s)

theorem vanishCloseLowActualPoisson_eq (a b : Sym) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualPoisson a b t y ξ = ∑ i : Fin 3,
      (vanishCloseLowActualFrequency i a t y ξ * vanishCloseLowActualSpace i b t y ξ -
        vanishCloseLowActualSpace i a t y ξ * vanishCloseLowActualFrequency i b t y ξ) := rfl

/-- The bracket is antisymmetric. -/
theorem vanishCloseLowActualPoisson_swap (a b : Sym) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualPoisson a b t y ξ = -vanishCloseLowActualPoisson b a t y ξ := by
  rw [vanishCloseLowActualPoisson_eq, vanishCloseLowActualPoisson_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

namespace VanishCloseLowActualJet

variable {K : Set Space} {y₀ : Space} {j k C C' : ℝ} {a b s : Sym}

theorem nonneg (h : VanishCloseLowActualJet K y₀ j C s) : 0 ≤ C := h.symbol.nonneg

theorem mono (h : VanishCloseLowActualJet K y₀ j C s) (hC : C ≤ C') :
    VanishCloseLowActualJet K y₀ j C' s :=
  ⟨h.symbol.mono hC, fun i ↦ (h.space i).mono hC, fun i ↦ (h.frequency i).mono hC⟩

theorem differentiable (h : VanishCloseLowActualJet K y₀ j C s) (t : ℝ) :
    Differentiable ℝ (uncurry (s t)) := (h.symbol.smooth t).differentiable (by simp)

private theorem space_add (ha : VanishCloseLowActualJet K y₀ j C a)
    (hb : VanishCloseLowActualJet K y₀ k C' b) (t : ℝ) (y ξ : Space) (v : Space × Space) :
    fderiv ℝ (uncurry fun y ξ ↦ a t y ξ + b t y ξ) (y, ξ) v =
      fderiv ℝ (uncurry (a t)) (y, ξ) v + fderiv ℝ (uncurry (b t)) (y, ξ) v := by
  have h := ((ha.differentiable t (y, ξ)).hasFDerivAt.add
    (hb.differentiable t (y, ξ)).hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L v) h

private theorem space_mul (ha : VanishCloseLowActualJet K y₀ j C a)
    (hb : VanishCloseLowActualJet K y₀ k C' b) (t : ℝ) (y ξ : Space) (v : Space × Space) :
    fderiv ℝ (uncurry fun y ξ ↦ a t y ξ * b t y ξ) (y, ξ) v =
      a t y ξ * fderiv ℝ (uncurry (b t)) (y, ξ) v +
        fderiv ℝ (uncurry (a t)) (y, ξ) v * b t y ξ := by
  have h := ((ha.differentiable t (y, ξ)).hasFDerivAt.mul
    (hb.differentiable t (y, ξ)).hasFDerivAt).fderiv
  refine (congrArg (fun L ↦ L v) h).trans ?_
  change a t y ξ * fderiv ℝ (uncurry (b t)) (y, ξ) v +
    b t y ξ * fderiv ℝ (uncurry (a t)) (y, ξ) v = _
  ring

theorem add (ha : VanishCloseLowActualJet K y₀ j C a) (hb : VanishCloseLowActualJet K y₀ j C' b) :
    VanishCloseLowActualJet K y₀ j (C + C') fun t y ξ ↦ a t y ξ + b t y ξ := by
  refine ⟨ha.symbol.add hb.symbol, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := (ha.space i).add (hb.space i)
    refine (congrArg (VanishCloseLowActualSymbol K y₀ j (C + C')) ?_).mp h
    funext t y ξ
    exact (space_add ha hb t y ξ _).symm
  · have h := (ha.frequency i).add (hb.frequency i)
    refine (congrArg (VanishCloseLowActualSymbol K y₀ (j - 1) (C + C')) ?_).mp h
    funext t y ξ
    exact (space_add ha hb t y ξ _).symm

/-- A bounded factor depending on the time. -/
theorem const_mul (h : VanishCloseLowActualJet K y₀ j C s) {c : ℝ → ℂ} (hc : Measurable c) {D : ℝ}
    (hD : ∀ t, ‖c t‖ ≤ D) : VanishCloseLowActualJet K y₀ j (D * C) fun t y ξ ↦ c t * s t y ξ := by
  have he (t : ℝ) (y ξ : Space) (v : Space × Space) :
      fderiv ℝ (uncurry fun y ξ ↦ c t * s t y ξ) (y, ξ) v =
        c t * fderiv ℝ (uncurry (s t)) (y, ξ) v :=
    congrArg (fun L ↦ L v) ((h.differentiable t (y, ξ)).hasFDerivAt.const_mul (c t)).fderiv
  refine ⟨h.symbol.const_mul hc hD, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (congrArg (VanishCloseLowActualSymbol K y₀ j (D * C)) ?_).mp
      ((h.space i).const_mul hc hD)
    funext t y ξ
    exact (he t y ξ _).symm
  · refine (congrArg (VanishCloseLowActualSymbol K y₀ (j - 1) (D * C)) ?_).mp
      ((h.frequency i).const_mul hc hD)
    funext t y ξ
    exact (he t y ξ _).symm

/-- The product of symbols of orders `j` and `k`. -/
theorem mul (ha : VanishCloseLowActualJet K y₀ j C a) (hb : VanishCloseLowActualJet K y₀ k C' b) :
    VanishCloseLowActualJet K y₀ (j + k) (2 ^ 15 * (C * C')) fun t y ξ ↦ a t y ξ * b t y ξ := by
  have hCC := mul_nonneg ha.nonneg hb.nonneg
  refine ⟨(ha.symbol.mul hb.symbol).mono (by linarith only [hCC]), fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := (ha.symbol.mul (hb.space i)).add ((ha.space i).mul hb.symbol)
    refine ((congrArg (VanishCloseLowActualSymbol K y₀ (j + k) _) ?_).mp h).mono
      (by linarith only)
    funext t y ξ
    exact (space_mul ha hb t y ξ _).symm
  · have h₁ := ha.symbol.mul (hb.frequency i)
    have h₂ := (ha.frequency i).mul hb.symbol
    rw [show j + (k - 1) = j + k - 1 by ring] at h₁
    rw [show j - 1 + k = j + k - 1 by ring] at h₂
    refine ((congrArg (VanishCloseLowActualSymbol K y₀ (j + k - 1) _) ?_).mp (h₁.add h₂)).mono
      (by linarith only)
    funext t y ξ
    exact (space_mul ha hb t y ξ _).symm

/-- The Poisson bracket of symbols of orders `j` and `k` is a symbol of order `j + k - 1`. -/
theorem poisson (ha : VanishCloseLowActualJet K y₀ j C a) (hb : VanishCloseLowActualJet K y₀ k C' b) :
    VanishCloseLowActualSymbol K y₀ (j + k - 1) (2 ^ 17 * (C * C'))
      (vanishCloseLowActualPoisson a b) := by
  have hCC := mul_nonneg ha.nonneg hb.nonneg
  have h (i : Fin 3) : VanishCloseLowActualSymbol K y₀ (j + k - 1) (2 ^ 15 * (C * C'))
      fun t y ξ ↦ vanishCloseLowActualFrequency i a t y ξ * vanishCloseLowActualSpace i b t y ξ +
        -1 * (vanishCloseLowActualSpace i a t y ξ * vanishCloseLowActualFrequency i b t y ξ) := by
    have h₁ := (ha.frequency i).mul (hb.space i)
    have h₂ := ((ha.space i).mul (hb.frequency i)).const_mul (c := fun _ ↦ -1) (D := 1)
      measurable_const fun _ ↦ by simp
    rw [show j - 1 + k = j + k - 1 by ring] at h₁
    rw [show j + (k - 1) = j + k - 1 by ring] at h₂
    exact (h₁.add h₂).mono (by linarith only)
  refine ((congrArg (VanishCloseLowActualSymbol K y₀ (j + k - 1) _) ?_).mp
    (((h 0).add (h 1)).add (h 2))).mono (by linarith only [hCC])
  funext t y ξ
  rw [vanishCloseLowActualPoisson_eq, Fin.sum_univ_three]
  ring

/-- The bracket of a product in the second slot. -/
theorem poisson_mul (ha : VanishCloseLowActualJet K y₀ j C a)
    (hb : VanishCloseLowActualJet K y₀ k C' b) (s : Sym) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualPoisson s (fun t y ξ ↦ a t y ξ * b t y ξ) t y ξ =
      a t y ξ * vanishCloseLowActualPoisson s b t y ξ +
        vanishCloseLowActualPoisson s a t y ξ * b t y ξ := by
  have h₁ (i : Fin 3) : vanishCloseLowActualSpace i (fun t y ξ ↦ a t y ξ * b t y ξ) t y ξ = _ :=
    space_mul ha hb t y ξ _
  have h₂ (i : Fin 3) : vanishCloseLowActualFrequency i (fun t y ξ ↦ a t y ξ * b t y ξ) t y ξ = _ :=
    space_mul ha hb t y ξ _
  simp only [vanishCloseLowActualPoisson_eq, h₁, h₂, Fin.sum_univ_three]
  simp only [vanishCloseLowActualSpace, vanishCloseLowActualFrequency]
  ring

/-- The bracket of a sum in the second slot. -/
theorem poisson_add (ha : VanishCloseLowActualJet K y₀ j C a)
    (hb : VanishCloseLowActualJet K y₀ k C' b) (s : Sym) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualPoisson s (fun t y ξ ↦ a t y ξ + b t y ξ) t y ξ =
      vanishCloseLowActualPoisson s a t y ξ + vanishCloseLowActualPoisson s b t y ξ := by
  have h₁ (i : Fin 3) : vanishCloseLowActualSpace i (fun t y ξ ↦ a t y ξ + b t y ξ) t y ξ = _ :=
    space_add ha hb t y ξ _
  have h₂ (i : Fin 3) : vanishCloseLowActualFrequency i (fun t y ξ ↦ a t y ξ + b t y ξ) t y ξ = _ :=
    space_add ha hb t y ξ _
  simp only [vanishCloseLowActualPoisson_eq, h₁, h₂, Fin.sum_univ_three]
  simp only [vanishCloseLowActualSpace, vanishCloseLowActualFrequency]
  ring

/-- The bracket with a multiple by a function of the time. -/
theorem poisson_const_mul (h : VanishCloseLowActualJet K y₀ j C a) (c : ℝ → ℂ) (s : Sym) (t : ℝ)
    (y ξ : Space) : vanishCloseLowActualPoisson s (fun t y ξ ↦ c t * a t y ξ) t y ξ =
      c t * vanishCloseLowActualPoisson s a t y ξ := by
  have he (v : Space × Space) : fderiv ℝ (uncurry fun y ξ ↦ c t * a t y ξ) (y, ξ) v =
      c t * fderiv ℝ (uncurry (a t)) (y, ξ) v :=
    congrArg (fun L ↦ L v) ((h.differentiable t (y, ξ)).hasFDerivAt.const_mul (c t)).fderiv
  have h₁ (i : Fin 3) : vanishCloseLowActualSpace i (fun t y ξ ↦ c t * a t y ξ) t y ξ = _ := he _
  have h₂ (i : Fin 3) : vanishCloseLowActualFrequency i (fun t y ξ ↦ c t * a t y ξ) t y ξ = _ :=
    he _
  simp only [vanishCloseLowActualPoisson_eq, h₁, h₂, Fin.sum_univ_three]
  simp only [vanishCloseLowActualSpace, vanishCloseLowActualFrequency]
  ring

end VanishCloseLowActualJet

end NLW
