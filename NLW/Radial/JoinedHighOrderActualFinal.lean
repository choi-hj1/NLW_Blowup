module

public import NLW.Radial.JoinedHighOrderActualEnergy
public import NLW.Radial.JoinedHighOrderCloseFinal
public import NLW.Acoustic.OddExponentParameter

import all NLW.Acoustic.OddExponentParameter
import NLW.Radial.ScaleLimit
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear estimate of order `m` for the actual joined operator

Section 5.5, (5.12) at order `m`. The estimate of order `m` is stated for the actual outer
coefficients, the actual cutoff, the radial-only regularization and the weighted norms, for every
odd exponent rounding the prescribed one. The coefficient bounds and the energy control are proved.
The inputs that remain are the basic estimate (5.40) with the `j₀` term of (5.39), the commutators
with the small perturbation and an assumed estimate for an abstract nonnegative quantity `Nball`,
which stands for the elliptic estimate in the ball. Without the small perturbation the bound on the
outer interval needs only the basic estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- (2.5): an odd exponent rounding the prescribed one satisfies the rounding conditions of Section
3.2 with `α = 2 / (p - 1)`. -/
theorem eventually_joinedActual_rounding {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      0 < α ∧ α < 1 / 2 ∧ |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 ∧
        |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α := by
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0] with ε hε hlarge hpow p hp hround α
  have hε : 0 < ε := hε
  have hα₁ : α ≤ ε ^ 0 / 100 := hpow p hp hround
  rw [pow_zero] at hα₁
  have hα : 0 < α := by
    have h := (abs_le.mp hround).1
    rw [oddExponentParameter] at h
    exact div_pos two_pos (by linarith)
  have hα₂ : α < 1 / 2 := lt_of_le_of_lt hα₁ (by norm_num)
  have h₁ : |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 := by
    have h₂ : 1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε) =
        ((p : ℝ) - oddExponentParameter ℓ ε) / 2 := by
      change 1 / (2 / ((p : ℝ) - 1)) - _ = _
      rw [one_div_div, oddExponentParameter]
      ring
    rw [h₂, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hα, hα₂, h₁, abs_log_rounded_radial_scale_sub_inv_le hα hα₂ (by positivity) h₁⟩

/-- Section 5.5, (5.12) at order `m` for the actual joined operator. For all small `ε`, every odd
exponent `p` rounding the prescribed one and all small widths `τ` of the radial-only regularization,
every solution in the class of matched fields with zero values at `x_-` satisfies `𝓝_m ≤ ε^{-c}
𝓗_m`. The exponent `c = orderExponent m a` depends only on `m` and on the exponent `a` of the
polynomial losses, and the bound is uniform in `τ`, including `τ = 0`. The remaining inputs are
(5.40), the bounds `SmallBound` for the small perturbation and an assumed estimate for `Nball`. Here
`Nball` is an abstract nonnegative real number, not a norm constructed from the ball field; the
elliptic estimate in the ball is not proved. -/
theorem exists_eventually_joinedActual_order_estimate (m : ℕ) {a : ℕ} (ha : 3 ≤ a)
    {ℓ C₀ C₁ Ω₀ : ℝ} (hℓ : 0 < ℓ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hΩ₀ : 0 ≤ Ω₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
        (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ), |Ω.1| + |Ω.2| ≤ Ω₀ →
      ∀ (ν : Measure Cell) [IsFiniteMeasure ν] (T : Set Cell) (hT : IsCompact T)
        (hν : ∀ᵐ y ∂ν, y ∈ T) (w : Cell → ℝ) (hw : Continuous w), (∀ y, 0 < w y) →
      ∀ P₁ : Smooth,
      let M := joinedOuterMeasure (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε) ν
        (fun z => w z.2)
      let hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M :=
        joinedOuterMeasure_memLp hT hν (hw.comp continuous_snd)
      let N := joinedWeightedSeminorm hμ
      let N₂ := joinedWeightedSeminorm fun f => (hμ f).restrict (joinedThetaRegion ε)ᶜ
      JoinedLargeCoefficient m C₁ ε S M P₁ →
      ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ →
      ∀ (Lb : Ball →ₗ[ℝ] Ball)
        (hLb : ∀ j f, joinedBallLetter S j (Lb f) = Lb (joinedBallLetter S j f))
        (Ex : Ball × Smooth →ₗ[ℝ] Smooth) (Eb : Ball × Smooth →ₗ[ℝ] Ball)
        {d s r : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
        (Ib : Ball → ℝ), (∀ f, 0 ≤ Ib f) → ∀ (Nb : Seminorm ℝ Ball) (Cb : ℝ),
      0 ≤ Cb → Cb ≤ ε⁻¹ ^ a →
      let p := joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb Ex Eb
      let 𝓑 := joinedActualEnergy p.toJoinedOuterCalculus N Ib ε
      let adm := joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
        (joinedTransition hd hs hr Ω)
      p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb →
      ∀ {z h : Ball × Smooth} {H Nball e : ℝ}, z ∈ adm →
        p.L z.2 + p.T 0 z.2 + p.Ex z = h.2 → p.Lb z.1 + p.Eb z = h.1 →
        p.SourceBound N Nb m h H →
        (∀ i b, i + b.length + 1 ≤ m → N₂ (p.D i (p.W b h.2)) ≤ H) →
        0 ≤ Nball → 0 ≤ e → e ≤ ε ^ JoinedCommutedProblem.orderExponent m a →
        p.SmallBound N Nb m z (e * (p.orderNorm N m z.2 + Nball)) →
        (∀ i b, i + b.length + 1 ≤ m →
          N₂ (p.D i (p.W b (p.Ex z))) ≤ e * (p.orderNorm N m z.2 + Nball)) →
        Nball ≤ ε⁻¹ ^ a * (p.energySum 𝓑 m z + p.orderNorm N m z.2 + H) +
          e * (p.orderNorm N m z.2 + Nball) →
        p.orderNorm N m z.2 + Nball ≤
          ε⁻¹ ^ JoinedCommutedProblem.orderExponent m a * H := by
  obtain ⟨σ, hσ, ε₀, hε₀, hest⟩ := JoinedCommutedProblem.exists_order_estimate Letters m a
    (C₀ := C₀) (C₁ := 4 * C₁) (M₀ := Ω₀ + 4) hC₀ (by positivity) (by linarith)
  obtain ⟨D, -, hbounds⟩ := exists_eventually_joinedActual_bounds m ha
  filter_upwards [Ioo_mem_nhdsGT hε₀.1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_joinedActual_rounding hℓ, hbounds hℓ hσ.1 hC₁ hΩ₀] with ε hε hε₄ hround hB
  intro pexp hodd hp α v hv hP hb hq S Ω hΩ ν _ T hT hν w hw hw₀ P₁ M hμ N N₂ hP₁
  obtain ⟨hα, hα₁, h₁, h₂⟩ := hround pexp hodd hp
  obtain ⟨δ, hδ, hB⟩ := hB α hα hα₁ h₁ h₂ v hv hP hb hq S Ω hΩ ν T hT hν (fun z => w z.2)
    (hw.comp continuous_snd) (fun z => hw₀ z.2) P₁ hP₁
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ Lb hLb Ex Eb d s r hd hs hr Ib hIb Nb Cb hCb₀ hCb p 𝓑 adm hbasic
    z h H Nball e hz hx hbe hH hH₂ hNb he₀ he hR hR₂ hell
  obtain ⟨hd₁, hd₂⟩ := hB τ hτ
  obtain ⟨hE, htime⟩ := joinedActualProblem_energyControl (ℓ := ℓ) (α := α) (v := v) (hP := hP)
    (hb := hb) (hq := hq) (S := S) (Ω := Ω) (P₁ := P₁) (τ := τ) (Lb := Lb) (hLb := hLb) (Ex := Ex)
    (Eb := Eb) (hd := hd) (hs := hs) (hr := hr) hε.1 hε₄.2.le ha hT hν hw hIb
  have hε1 : ε ≤ 1 := hε₄.2.le.trans (by norm_num)
  have hν' : ε ^ (-(3 / 128) : ℝ) ≤ ε⁻¹ ^ a := by
    have ht₁ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).2 hε1
    refine le_trans ?_ (le_self_pow₀ ht₁ (by omega : a ≠ 0))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε1 (by norm_num)
  exact hest ε hε σ ⟨hσ.1.le, le_rfl⟩ p hν' hCb₀ hCb hd₁ hd₂ hE htime hbasic hz hx hbe hH hH₂
    hNb he₀ he hR hR₂ hell

/-- Section 5.5, for the operator with the actual large coefficient and without the small
perturbation: on the outer interval all derivatives through order `m`, including the fields `F_x,
∂_Ω F, ∇_* F`, are bounded by the source of order `m` with a polynomial loss. The only analytic
input is the basic estimate (5.40) with the `j₀` term of (5.39).
-/
theorem exists_eventually_joinedActual_outer_order_estimate (m : ℕ) {a : ℕ} (ha : 3 ≤ a)
    {ℓ C₀ C₁ Ω₀ : ℝ} (hℓ : 0 < ℓ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hΩ₀ : 0 ≤ Ω₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
        (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ), |Ω.1| + |Ω.2| ≤ Ω₀ →
      ∀ (ν : Measure Cell) [IsFiniteMeasure ν] (T : Set Cell) (hT : IsCompact T)
        (hν : ∀ᵐ y ∂ν, y ∈ T) (w : Cell → ℝ) (hw : Continuous w), (∀ y, 0 < w y) →
      ∀ P₁ : Smooth,
      let M := joinedOuterMeasure (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε) ν
        (fun z => w z.2)
      let hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M :=
        joinedOuterMeasure_memLp hT hν (hw.comp continuous_snd)
      let N := joinedWeightedSeminorm hμ
      let N₂ := joinedWeightedSeminorm fun f => (hμ f).restrict (joinedThetaRegion ε)ᶜ
      JoinedLargeCoefficient m C₁ ε S M P₁ →
      ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ →
      ∀ (Lb : Ball →ₗ[ℝ] Ball)
        (hLb : ∀ j f, joinedBallLetter S j (Lb f) = Lb (joinedBallLetter S j f))
        {d s r : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
        (Ib : Ball → ℝ), (∀ f, 0 ≤ Ib f) → ∀ (Nb : Seminorm ℝ Ball) (Cb : ℝ),
      0 ≤ Cb → Cb ≤ ε⁻¹ ^ a →
      let p := joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb 0 0
      let 𝓑 := joinedActualEnergy p.toJoinedOuterCalculus N Ib ε
      let adm := joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
        (joinedTransition hd hs hr Ω)
      p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb →
      ∀ {z : Ball × Smooth} {H : ℝ}, z ∈ adm →
        p.SourceBound N Nb m (p.Lb z.1, p.L z.2 + p.T 0 z.2) H →
        (∀ i b, i + b.length + 1 ≤ m → N₂ (p.D i (p.W b (p.L z.2 + p.T 0 z.2))) ≤ H) →
        p.orderNorm N m z.2 ≤ ε⁻¹ ^ JoinedCommutedProblem.orderExponent m a * H := by
  filter_upwards [self_mem_nhdsWithin, exists_eventually_joinedActual_order_estimate m ha hℓ hC₀
    hC₁ hΩ₀] with ε hε hmain
  have hε : 0 < ε := hε
  intro pexp hodd hp α v hv hP hb hq S Ω hΩ ν _ T hT hν w hw hw₀ P₁ M hμ N N₂ hP₁
  obtain ⟨δ, hδ, hmain⟩ := hmain pexp hodd hp v hv hP hb hq S Ω hΩ ν T hT hν w hw hw₀ P₁ hP₁
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ Lb hLb d s r hd hs hr Ib hIb Nb Cb hCb₀ hCb p 𝓑 adm hbasic z H hz hH hH₂
  have hzero : (0 : ℝ) * (p.orderNorm N m z.2 + 0) = 0 := zero_mul _
  have hE0 : p.Ex z = 0 := rfl
  have hEb0 : p.Eb z = 0 := rfl
  have hEx0 (l b) : p.Ex (p.pair z l b) = 0 := rfl
  have hEbp (l b) : p.Eb (p.pair z l b) = 0 := rfl
  have hS₀ : 0 ≤ p.energySum 𝓑 m z :=
    joinedLowSum_nonneg (joinedWordSum_nonneg fun _ _ => Real.sqrt_nonneg _) _
  have hX₀ : 0 ≤ p.orderNorm N m z.2 := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hH₀ : 0 ≤ H := (apply_nonneg N _).trans (hH.outer 0 [] (Nat.zero_le _))
  have h := hmain τ hτ Lb hLb 0 0 hd hs hr Ib hIb Nb Cb hCb₀ hCb hbasic
    (z := z) (h := (p.Lb z.1, p.L z.2 + p.T 0 z.2)) (H := H) (Nball := 0) (e := 0) hz
    (add_zero _) (add_zero _) hH hH₂ le_rfl le_rfl (by positivity)
    { outer := fun i b _ => by
        rw [hzero, hE0, map_zero, map_zero, mul_zero, map_zero]
      outer_comm := fun l b _ => by
        rw [hzero, hE0, hEx0, map_zero, map_zero, mul_zero, sub_zero, map_zero]
      ball_comm := fun l b _ => by
        rw [hzero, hEb0, hEbp, map_zero, sub_zero, map_zero] }
    (fun i b _ => by
      change N₂ (p.D i (p.W b (p.Ex z))) ≤ 0 * (p.orderNorm N m z.2 + 0)
      rw [hzero, hE0, map_zero, map_zero, map_zero])
    (by
      change 0 ≤ ε⁻¹ ^ a * (p.energySum 𝓑 m z + p.orderNorm N m z.2 + H) +
        0 * (p.orderNorm N m z.2 + 0)
      rw [hzero]
      positivity)
  rwa [add_zero] at h

end NLW
