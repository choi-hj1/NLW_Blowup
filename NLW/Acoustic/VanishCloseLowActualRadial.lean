module

public import NLW.Acoustic.VanishCloseLowActualDriftMatrix
public import NLW.Acoustic.VanishCloseLowActualJetRows
public import NLW.Acoustic.VanishCloseLowActualPair

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions of the root and the rates of the low rows

Proof of Lemma 8.7. The entries of the inverse frame, the phase and the square are functions of the
time and of the root `λ`. Their mutual Poisson brackets vanish. The rate of an entry along the drift
is given by the rate `r₁ = (∂ₐ + H_{⟨b, ξ⟩}) log λ` (`𝔩` in the paper), and on the band the rates of
a row are the matrix `C'` applied to the rows of the cut-off inverse frame.

* `VanishCloseLowActualRadial`: symbols with derivatives which are multiples of those of the root.
* `vanishCloseLowActualTransport`: the rate `r₁`.
* `VanishCloseLowActualGeometry.tested_rate₁`, `VanishCloseLowActualGeometry.tested_rate₂`: the rates
  of the rows, multiplied by a symbol which is supported in the band.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

/-- The derivatives of `s` in the position and the frequency are multiples of those of the root. -/
@[expose] def VanishCloseLowActualRadial (A : ℝ → Space → Mat) (s : Sym) : Prop :=
  ∃ e : Sym, ∀ t y ξ v, fderiv ℝ (uncurry (s t)) (y, ξ) v =
    e t y ξ * fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v

/-- Two functions of the root have the bracket zero. -/
theorem VanishCloseLowActualRadial.poisson {A : ℝ → Space → Mat} {a b : Sym}
    (ha : VanishCloseLowActualRadial A a) (hb : VanishCloseLowActualRadial A b) (t : ℝ)
    (y ξ : Space) : vanishCloseLowActualPoisson a b t y ξ = 0 := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨f, hf⟩ := hb
  simp only [vanishCloseLowActualPoisson_eq, vanishCloseLowActualSpace, vanishCloseLowActualFrequency,
    he, hf, Fin.sum_univ_three]
  ring

/-- The rate `r₁ = (∂ₐ + H_{⟨b, ξ⟩}) log λ` of the root along the drift. -/
@[expose] def vanishCloseLowActualTransport (A A' : ℝ → Space → Mat) (b : ℝ → Space → Space) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualRate A A' t y ξ +
    vanishCloseLowActualPoisson (vanishCloseLowActualDrift b) (vanishCloseLowActualRootSymbol A) t y ξ *
      ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ)

namespace VanishCloseLowActualGeometry

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {G : ℝ × ℝ → ℂ}

private theorem differentiable_root (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (t : ℝ) : Differentiable ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) :=
  fun x ↦ by
    obtain ⟨L, hL, -, -⟩ := hasFDerivAt_lowActual_root hκ
      ((h.metric.smooth t).differentiable (by simp)) (h.elliptic t) x.1 x.2
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hL).differentiableAt

private theorem differentiable_entry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) :
    Differentiable ℝ (uncurry (vanishCloseLowActualEntry₂ G A H θ t)) := fun x ↦ by
  obtain ⟨L, hL, -, -⟩ := hasFDerivAt_lowActual_root hκ
    ((h.metric.smooth t).differentiable (by simp)) (h.elliptic t) x.1 x.2
  exact (hG.smooth.differentiable (by simp)).differentiableAt.comp x
    ((differentiableAt_const (θ t)).prodMk (hL.differentiableAt.const_mul (H t)))

private theorem entry₁_eq (G : ℝ × ℝ → ℂ) (A : ℝ → Space → Mat) (H θ : ℝ → ℝ) (t : ℝ) :
    uncurry (vanishCloseLowActualEntry₁ G A H θ t) = fun x ↦
      uncurry (vanishCloseLowActualRootSymbol A t) x * uncurry (vanishCloseLowActualEntry₂ G A H θ t) x :=
  rfl

/-- The second entry is a function of the root. -/
theorem radial_entry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) :
    VanishCloseLowActualRadial A (vanishCloseLowActualEntry₂ G A H θ) :=
  ⟨fun t y ξ ↦ vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ *
    ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ), fun t y ξ v ↦
      (fderiv_vanishCloseLowActualEntry₂ h hκ hG t y ξ v).trans (by ring)⟩

/-- The derivatives of the first entry are multiples of the derivatives of the root. -/
theorem fderiv_entry₁ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) (v : Space × Space) :
    fderiv ℝ (uncurry (vanishCloseLowActualEntry₁ G A H θ t)) (y, ξ) v =
      (vanishCloseLowActualEntry₂ G A H θ t y ξ +
        vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ) *
          fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v := by
  have hr : (vanishCloseLowActualRoot (A t y) ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).ne'
  rw [entry₁_eq, fderiv_fun_mul (differentiable_root h hκ t _) (differentiable_entry₂ h hκ hG t _)]
  change vanishCloseLowActualRootSymbol A t y ξ * fderiv ℝ _ (y, ξ) v +
    vanishCloseLowActualEntry₂ G A H θ t y ξ * fderiv ℝ _ (y, ξ) v = _
  rw [fderiv_vanishCloseLowActualEntry₂ h hκ hG, vanishCloseLowActualRootSymbol, Complex.ofReal_inv]
  field_simp
  ring

/-- The first entry is a function of the root. -/
theorem radial_entry₁ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) :
    VanishCloseLowActualRadial A (vanishCloseLowActualEntry₁ G A H θ) :=
  ⟨_, h.fderiv_entry₁ hκ hG⟩

/-- The square is a function of the root. -/
theorem radial_square (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ) :
    VanishCloseLowActualRadial A (vanishCloseLowActualSquare A) := by
  refine ⟨fun t y ξ ↦ 2 * vanishCloseLowActualRootSymbol A t y ξ, fun t y ξ v ↦ ?_⟩
  have he : uncurry (vanishCloseLowActualSquare A t) = fun x ↦
      uncurry (vanishCloseLowActualRootSymbol A t) x * uncurry (vanishCloseLowActualRootSymbol A t) x :=
    by rw [vanishCloseLowActualSquare_eq h hκ]; rfl
  rw [he, fderiv_fun_mul (differentiable_root h hκ t _) (differentiable_root h hκ t _)]
  change vanishCloseLowActualRootSymbol A t y ξ * fderiv ℝ _ (y, ξ) v +
    vanishCloseLowActualRootSymbol A t y ξ * fderiv ℝ _ (y, ξ) v = _
  ring

/-- The rate of a first entry along the drift. -/
theorem rate_entry₁ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualRemainder₁ δ G A A' H θ t y ξ + vanishCloseLowActualPoisson
        (vanishCloseLowActualDrift b) (vanishCloseLowActualEntry₁ G A H θ) t y ξ =
      vanishCloseLowActualRoot (A t y) ξ * (vanishCloseLowActualTransport A A' b t y ξ *
        G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) +
          (vanishCloseLowActualTransport A A' b t y ξ - δ) *
            vanishCloseLowActualScaling G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)) := by
  have hr : (vanishCloseLowActualRoot (A t y) ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).ne'
  have hp : vanishCloseLowActualPoisson (vanishCloseLowActualDrift b)
      (vanishCloseLowActualEntry₁ G A H θ) t y ξ =
        (vanishCloseLowActualEntry₂ G A H θ t y ξ +
          vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ) *
            vanishCloseLowActualPoisson (vanishCloseLowActualDrift b)
              (vanishCloseLowActualRootSymbol A) t y ξ := by
    simp only [vanishCloseLowActualPoisson_eq, vanishCloseLowActualSpace,
      vanishCloseLowActualFrequency, h.fderiv_entry₁ hκ hG, Fin.sum_univ_three]
    ring
  rw [hp]
  simp only [vanishCloseLowActualRemainder₁, vanishCloseLowActualTransport, vanishCloseLowActualEntry₁,
    vanishCloseLowActualEntry₂, Complex.ofReal_inv]
  field_simp
  ring

/-- The rate of a second entry along the drift. -/
theorem rate_entry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualRemainder₂ δ G A A' H θ t y ξ + vanishCloseLowActualPoisson
        (vanishCloseLowActualDrift b) (vanishCloseLowActualEntry₂ G A H θ) t y ξ =
      (vanishCloseLowActualTransport A A' b t y ξ - δ) *
        vanishCloseLowActualScaling G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) := by
  rw [vanishCloseLowActualPoisson_entry₂ h hκ hG]
  simp only [vanishCloseLowActualRemainder₂, vanishCloseLowActualTransport, vanishCloseLowActualEntry₂]
  ring

variable {p : ℕ} {P g χ : ℝ → ℝ} {hP : Continuous P} {hg : Continuous g} {c : ℝ}
  {u v : Bool → Bool → ℝ × ℝ → ℂ}

local notation "Φ" => vanishCloseLowActualFrame p hP hg χ

/-- The matrix `C'` of the low system, cut off and evaluated at the frequency `H λ` and the rate `r₁`,
times a symbol. -/
@[expose] def _root_.NLW.vanishCloseLowActualMatrix (q : Sym) (u v : Bool → Bool → ℝ × ℝ → ℂ)
    (A A' : ℝ → Space → Mat) (b : ℝ → Space → Space) (H θ : ℝ → ℝ) (i j : Bool) : Sym :=
  fun t y ξ ↦ q t y ξ * (vanishCloseLowActualTransport A A' b t y ξ *
    vanishCloseLowActualEntry₂ (u i j) A H θ t y ξ + vanishCloseLowActualEntry₂ (v i j) A H θ t y ξ)

/-- The rate of the first entry of a row, damped by `c + δ / 2` and multiplied by a symbol supported in
the band, is the matrix `C'` applied to the first entries. -/
theorem tested_rate₁ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hF : ∀ i j, VanishCloseLowActualPeriodic Λ (Φ i j))
    (hM : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v) {q : Sym}
    (hq : ∀ t y ξ, 1 / 8 < H t * vanishCloseLowActualRoot (A t y) ξ → q t y ξ = 0) (i : Bool)
    (t : ℝ) (y ξ : Space) :
    q t y ξ * (vanishCloseLowActualRemainder₁ δ (Φ i 0) A A' H θ t y ξ + vanishCloseLowActualPoisson
        (vanishCloseLowActualDrift b) (vanishCloseLowActualEntry₁ (Φ i 0) A H θ) t y ξ -
          ((c + δ / 2 : ℝ) : ℂ) * vanishCloseLowActualEntry₁ (Φ i 0) A H θ t y ξ) =
      vanishCloseLowActualMatrix q u v A A' b H θ i true t y ξ *
          vanishCloseLowActualEntry₁ (Φ true 0) A H θ t y ξ +
        vanishCloseLowActualMatrix q u v A A' b H θ i false t y ξ *
          vanishCloseLowActualEntry₁ (Φ false 0) A H θ t y ξ := by
  rcases lt_or_ge (1 / 8) (H t * vanishCloseLowActualRoot (A t y) ξ) with hk | hk
  · simp only [vanishCloseLowActualMatrix, hq t y ξ hk, zero_mul, add_zero]
  · have h₁ := hM.first i (θ t) _ ⟨mul_nonneg (h.scale_pos t).le
      (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).le, hk⟩
        (vanishCloseLowActualTransport A A' b t y ξ)
    rw [h.rate_entry₁ hκ (hF i 0)]
    simp only [vanishCloseLowActualMatrix, vanishCloseLowActualEntry₁, vanishCloseLowActualEntry₂]
    linear_combination (q t y ξ * vanishCloseLowActualRoot (A t y) ξ) * h₁

/-- The rate of the second entry of a row, damped by `c - δ / 2` and multiplied by a symbol supported
in the band, is the matrix `C'` applied to the second entries. -/
theorem tested_rate₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hF : ∀ i j, VanishCloseLowActualPeriodic Λ (Φ i j))
    (hM : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v) {q : Sym}
    (hq : ∀ t y ξ, 1 / 8 < H t * vanishCloseLowActualRoot (A t y) ξ → q t y ξ = 0) (i : Bool)
    (t : ℝ) (y ξ : Space) :
    q t y ξ * (vanishCloseLowActualRemainder₂ δ (Φ i 1) A A' H θ t y ξ + vanishCloseLowActualPoisson
        (vanishCloseLowActualDrift b) (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) t y ξ -
          ((c - δ / 2 : ℝ) : ℂ) * vanishCloseLowActualEntry₂ (Φ i 1) A H θ t y ξ) =
      vanishCloseLowActualMatrix q u v A A' b H θ i true t y ξ *
          vanishCloseLowActualEntry₂ (Φ true 1) A H θ t y ξ +
        vanishCloseLowActualMatrix q u v A A' b H θ i false t y ξ *
          vanishCloseLowActualEntry₂ (Φ false 1) A H θ t y ξ := by
  rcases lt_or_ge (1 / 8) (H t * vanishCloseLowActualRoot (A t y) ξ) with hk | hk
  · simp only [vanishCloseLowActualMatrix, hq t y ξ hk, zero_mul, add_zero]
  · have h₁ := hM.second i (θ t) _ ⟨mul_nonneg (h.scale_pos t).le
      (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).le, hk⟩
        (vanishCloseLowActualTransport A A' b t y ξ)
    rw [h.rate_entry₂ hκ (hF i 1)]
    simp only [vanishCloseLowActualMatrix, vanishCloseLowActualEntry₂]
    linear_combination (q t y ξ) * h₁

end VanishCloseLowActualGeometry

end NLW
