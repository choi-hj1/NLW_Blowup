module

public import NLW.Acoustic.VanishCloseLowActualGramLimit

import all NLW.Acoustic.VanishCloseLowActualAssembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale form of the reconstruction of the position component

Step 2 of the proof of Lemma 8.11. For the members of the sequence the pairings of the four
polarizations of the signed fields with the readouts of the row `(g, k ℓ) Ψ₀` add up to the pairing
of the position component `Op(λ_b) U`, in the limit. The pairings are those of the frozen metric,
with six derivatives.

* `VanishCloseLowActualData.eq_zero_of_neg`: the fields are forward.
* `vanishCloseLowPrelimit_gram_of_data`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

section Forward

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε : ℝ} {p : ℕ} {P g χ₀ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

/-- The position component and the signed fields vanish for negative times. -/
theorem VanishCloseLowActualData.eq_zero_of_neg (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε)
    (Φ : Fin 2 → ℝ × ℝ → ℂ) {t : ℝ} (ht : t < 0) (ξ : Space) :
    vanishCloseLowActualPosition y₀ A w (t, ξ) = 0 ∧
      vanishCloseLowActualSigned y₀ Φ A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)) (t, ξ) =
          0 := by
  have hnot (y : Fin 3 → ℝ) : ((t, y) : CT) ∉ tsupport w := fun hm ↦ lt_asymm ht (h.start _ hm)
  obtain ⟨⟨-, hus⟩, -, hvs⟩ := h.amplitudes hP hg
  have hz {u : CT → ℂ} (hu : tsupport u ⊆ tsupport w) (ξ : Space) : 𝓟 u (t, ξ) = 0 :=
    physicalCarrierAngularProfile_eq_zero (fun y ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hnot y (hu hm)) ξ
  refine ⟨vanishCloseLowActualSymbolOp_eq_zero _ (hz subset_rfl) ξ, ?_⟩
  have hc {u : CT → ℂ} (hu : tsupport u ⊆ tsupport w) (ξ : Space) :
      vanishCloseLowActualCarrier χ₀ H u (t, ξ) = 0 := by
    rw [vanishCloseLowActualCarrier, hz hu, mul_zero]
  rw [vanishCloseLowActualSigned, vanishCloseLowActualSymbolOp_eq_zero _ (hc hus),
    vanishCloseLowActualSymbolOp_eq_zero _ (hc hvs), add_zero]

end Forward

private theorem polarization_le {r a b : ℝ} {u v : FT → ℂ} (hu : Le r u a) (hv : Le r v b)
    (j : Fin 4) : Le r (weylLpPolarization u v j) (a + b) := by
  have ha := hu.nonneg
  have hb := hv.nonneg
  fin_cases j
  · exact hu.mono (le_add_of_nonneg_right hb)
  · exact hv.mono (le_add_of_nonneg_left ha)
  · exact hu.add hv
  · refine (hu.add (hv.mul (D := 1) (c := fun _ ↦ -Complex.I) measurable_const zero_le_one
      fun _ _ ↦ ?_)).mono (by rw [one_mul])
    simp

private theorem polarization_eq_zero {u v : FT → ℂ} {x : FT} (hu : u x = 0) (hv : v x = 0)
    (j : Fin 4) : weylLpPolarization u v j x = 0 := by
  fin_cases j
  · exact hu
  · exact hv
  · change u x + v x = 0
    rw [hu, hv, add_zero]
  · change u x + (-Complex.I) • v x = 0
    rw [hu, hv, smul_zero, add_zero]

section Main

variable {outer c' D' κ D δ c C₀ Λ Λ₀ K₁ : ℝ} {K : Set Space} {y₀ : Space} {p : ℕ}
  {P g χ χ₀ ζ σ : ℝ → ℝ} {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P} {hgc : Continuous g}
  {A A' : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
  {ε : ℕ → ℝ} {Bf : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {θ : ℕ → ℝ → Circle}

/-- Step 2 of the proof of Lemma 8.11. Let the members satisfy the bounds of the low system with
errors `ε k → 0`, let their metrics converge to the frozen metric `Bf`, and let the fast angle be `θ
= exp (i Θ)`. For every test of the low window the pairings of the polarizations of the signed
fields with the readouts of the row `(g, k ℓ) Ψ₀` add up in the limit to the pairing of the position
component. -/
theorem vanishCloseLowPrelimit_gram_of_data (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ)
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hε : Tendsto ε atTop (𝓝 0))
    (hA : VanishCloseLowActualMetric outer c' D' Bf phase A) (hc' : 0 < c') (hBf : ContDiff ℝ 6 Bf)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bf (q, y) v⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus) (hpm : ∀ k, Measurable (phase k))
    (hθ : ∀ k t, θ k t = Circle.exp (Θ k t)) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowActualSigned y₀
      (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
      (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k)
    VanishCloseLowPrelimit hO Bf phase H θ
      (fun k ↦ vanishCloseLowTwoPi (vanishCloseLowActualPosition y₀ (A k) (w k)))
      (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
      (vanishCloseLowGramReadout p hPc hgc f) f := by
  intro Y
  let x (k : ℕ) : FT → ℂ := vanishCloseLowActualPosition y₀ (A k) (w k)
  let f₀ : ℝ × Ray → ℝ := fun x ↦ f x.2
  let q (j : Fin 4) : ℝ × Ray → ℝ := vanishCloseLowGramFunction ρ f j
  have hf₀ : VanishCloseLowAngleFunction f₀ := vanishCloseLowAngleFunction_const hf hfs
  have hq (j : Fin 4) : VanishCloseLowAngleFunction (q j) := hR.angleFunction hf hfs j
  -- the geometry of the members
  have hgeo (k : ℕ) := (h k).geometry
  have hHm (k : ℕ) : Measurable (H k) :=
    (continuous_iff_continuousAt.2 fun t ↦ ((hgeo k).hasDerivAt_scale t).continuousAt).measurable
  have hΘm (k : ℕ) : Measurable (Θ k) :=
    (continuous_iff_continuousAt.2 fun t ↦ ((hgeo k).hasDerivAt_angle t).continuousAt).measurable
  obtain ⟨M, hM, hsym⟩ := exists_vanishCloseLowAngle_symbol hO hK hy₀ hKo D hκ hf₀
  obtain ⟨M₁, hM₁, hrow⟩ := hR.exists_symbols K y₀ D δ hκ
  obtain ⟨C, ε₀, hC₁, hε₀, hgram⟩ := exists_lowActual_position_gram_le (D := D) (δ := δ) (c := c)
    hK hy₀ hκ hp ho hP hg h₀ hN hC₀ hΛ₀ hχ hK₁ hC hR hM
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hε.eventually_le_const hε₀)
  have hk (k : ℕ) : ε (k + k₀) ≤ ε₀ := hk₀ _ (Nat.le_add_left _ _)
  have hε' : Tendsto (fun k ↦ ε (k + k₀)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat k₀).2 hε
  let a (k : ℕ) : Sym := vanishCloseLowAngleSymbol hO f₀ (phase k) (A k) (H k) (Θ k)
  have ha (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 M (a k) :=
    hsym (hgeo k).metric (hgeo k).elliptic (hgeo k).scale_pos (hHm k) (hΘm k) (hpm k) (hph k)
  let s (k : ℕ) (i j : Bool) : Sym := fun t y ξ ↦ a k t y ξ *
    ρ i (Θ k t, H k t * vanishCloseLowActualRoot (A k t y) ξ) *
      conj (ρ j (Θ k t, H k t * vanishCloseLowActualRoot (A k t y) ξ))
  have hs (k : ℕ) (i j : Bool) :
      VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (2 ^ 14 * (M * M₁) * M₁)) (s k i j) := by
    have h₁ := ((ha k).mul ((hrow (hgeo k)).1 i)).mul ((hrow (hgeo k)).1 j).conj_symbol
    simpa only [add_zero] using h₁
  have haσ (k : ℕ) (t : ℝ) (y ξ : Space) :
      a k t y ξ * σ (H k t * vanishCloseLowActualRoot (A k t y) ξ) = a k t y ξ := by
    have hκ₀ : 0 ≤ H k t * vanishCloseLowActualRoot (A k t y) ξ :=
      mul_nonneg ((hgeo k).scale_pos t).le
        (vanishCloseLowActualRoot_pos hκ ((hgeo k).elliptic t y) ξ).le
    rcases le_or_gt (H k t * vanishCloseLowActualRoot (A k t y) ξ) (1 / 8) with hle | hlt
    · rw [hR.one _ ⟨hκ₀, hle⟩, Complex.ofReal_one, mul_one]
    · have hz : a k t y ξ = 0 := (vanishCloseLowAngleProfile_spec hO hf₀).2.2 _ hlt
      rw [hz, zero_mul]
  have hG (k : ℕ) := hgram (hk k) (h (k + k₀))
  -- the fields of the tail
  have hYfree (i : Bool) : free_of_bounded_frequencies MFT fun k ↦ Y i (k + k₀) :=
    escape_of_le (fun k ↦ ((hG k).2.1 i).2.1) (fun k ↦ ((hG k).2.1 i).2.2) hε'
  have hxfree : free_of_bounded_frequencies MFT fun k ↦ x (k + k₀) :=
    escape_of_le (fun k ↦ (hG k).1.2.1) (fun k ↦ (hG k).1.2.2) hε'
  have hYneg (i : Bool) (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : Y i k (t, ξ) = 0 :=
    ((h k).eq_zero_of_neg hP hg (vanishCloseLowActualFrame p hPc hgc χ i) ht ξ).2
  have hxneg (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : x k (t, ξ) = 0 :=
    ((h k).eq_zero_of_neg hP hg (vanishCloseLowActualFrame p hPc hgc χ true) ht ξ).1
  let Pol (j : Fin 4) (k : ℕ) : FT → ℂ := weylLpPolarization (Y true k) (Y false k) j
  have hPol₀ (j : Fin 4) (k : ℕ) : Le 0 (Pol j (k + k₀)) (C + C) :=
    polarization_le ((hG k).2.1 true).2.1 ((hG k).2.1 false).2.1 j
  have hPolfree (j : Fin 4) : free_of_bounded_frequencies MFT fun k ↦ Pol j (k + k₀) := by
    refine escape_of_le (C := C + C) (hPol₀ j) (fun k ↦ ?_) hε'
    rw [add_mul]
    exact polarization_le ((hG k).2.1 true).2.2 ((hG k).2.1 false).2.2 j
  -- the pairings as quadratic forms
  have hA' : VanishCloseLowActualMetric outer c' D' Bf (fun k ↦ phase (k + k₀))
      fun k ↦ A (k + k₀) := {
    smooth k := hA.smooth _
    measurable k := hA.measurable _
    elliptic k := hA.elliptic _
    jets j hj k := hA.jets j hj _
    close j hj e he := (tendsto_add_atTop_nat k₀).eventually (hA.close j hj e he) }
  let N' (k : ℕ) (t : ℝ) : ℝ := max 1 (Real.log (1 / H k t))
  have hform {f : ℝ × Ray → ℝ} (hf : VanishCloseLowAngleFunction f) {M : ℝ} {u : ℕ → FT → ℂ}
      (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0) (hu : free_of_bounded_frequencies MFT u)
      (huM : ∀ k, Le 0 (u k) M) :=
    tendsto_vanishCloseLowAngle_form (ho := hO) (Θ := fun k ↦ Θ (k + k₀))
      (θ := fun k ↦ θ (k + k₀)) (H := fun k ↦ H (k + k₀)) hK hy₀ hKo hκ
      (fun k ↦ (hgeo (k + k₀)).metric) (fun k ↦ (hgeo (k + k₀)).elliptic) hA' hc' hBf hEll
      (fun k ↦ hph (k + k₀)) (fun k ↦ hpm (k + k₀)) (fun k ↦ (hgeo (k + k₀)).scale_pos)
      (fun k ↦ hHm (k + k₀)) (fun k ↦ hΘm (k + k₀)) (fun k ↦ hθ (k + k₀)) hf
      (fun k ↦ N' (k + k₀)) hu₀ hu huM
  have hfast (j : Fin 4) := hform (hq j) (u := fun k ↦ Pol j (k + k₀))
    (fun k t ht ξ ↦ polarization_eq_zero (hYneg true _ t ht ξ) (hYneg false _ t ht ξ) j)
    (hPolfree j) (hPol₀ j)
  have hslow := hform hf₀ (u := fun k ↦ x (k + k₀)) (fun k t ht ξ ↦ hxneg _ t ht ξ) hxfree
    fun k ↦ (hG k).1.2.1
  -- the matrix of the forms and the gram identity
  let E (j : Fin 4) (k : ℕ) : ℂ := ⟪Op y₀ (vanishCloseLowAngleSymbol hO (q j) (phase (k + k₀))
    (A (k + k₀)) (H (k + k₀)) (Θ (k + k₀))) (Pol j (k + k₀)), Pol j (k + k₀)⟫ₗ
  let E₀ (k : ℕ) : ℂ := ⟪Op y₀ (a (k + k₀)) (x (k + k₀)), x (k + k₀)⟫ₗ
  have hsum (k : ℕ) : ‖E₀ k - ∑ j, E j k‖ ≤ C * ε (k + k₀) := by
    have h₁ : ∑ j, E j k = ∑ i, ∑ j, ⟪Op y₀ (s (k + k₀) i j) (Y i (k + k₀)), Y j (k + k₀)⟫ₗ :=
      sum_lowActual_gram_polarization (Y := fun i ↦ Y i (k + k₀)) hK hy₀ (hs (k + k₀))
        (fun i ↦ ((hG k).2.1 i).1) (fun i ↦ ((hG k).2.1 i).2.1) fun j t y ξ ↦
          vanishCloseLowAngleSymbol_gram hO ρ f (phase (k + k₀)) (A (k + k₀)) (H (k + k₀))
            (Θ (k + k₀)) j t y ξ
    rw [h₁]
    exact (hG k).2.2 (a (k + k₀)) (ha (k + k₀)) (haσ (k + k₀))
  have hdiff : Tendsto (fun k ↦ (∑ j, E j k - E₀ k).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ (Complex.abs_re_le_norm _).trans ?_)
      (by simpa only [mul_zero] using hε'.const_mul C)
    rw [norm_sub_rev]
    exact hsum k
  have hlim : Tendsto (fun k ↦ (∑ j, vanishCloseLowFastPairing hO Bf phase H θ
      (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
        (vanishCloseLowAngleTest (q j)) j k) - vanishCloseLowSlowPairing hO Bf phase H
          (fun k ↦ vanishCloseLowTwoPi (x k)) (vanishCloseLowTest f) k) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat k₀).1 ?_
    have hall := ((tendsto_finsetSum Finset.univ fun j _ ↦ hfast j).sub hslow).add hdiff
    simp only [Finset.sum_const_zero, sub_zero, add_zero] at hall
    refine hall.congr fun k ↦ ?_
    have hpol (j : Fin 4) : weylLpPolarization (vanishCloseLowTwoPi (Y true (k + k₀)))
        (vanishCloseLowTwoPi (Y false (k + k₀))) j = vanishCloseLowTwoPi (Pol j (k + k₀)) :=
      weylLpPolarization_vanishCloseLowTwoPi _ _ j
    simp only [vanishCloseLowFastPairing, hpol, Finset.sum_sub_distrib, Complex.sub_re,
      Complex.re_sum]
    change _ - ∑ j, (E j k).re - (vanishCloseLowSlowPairing hO Bf phase H
      (fun k ↦ vanishCloseLowTwoPi (x k)) (vanishCloseLowTest f) (k + k₀) - (E₀ k).re) + _ = _
    ring
  intro e he
  refine ⟨fun j ↦ vanishCloseLowAngleTest (q j), vanishCloseLowTest f, fun j ↦ ?_,
    contDiff_vanishCloseLowTest hf, fun z hd hz ↦ ⟨fun j ↦ ?_, ?_⟩, fun z _ hz ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := vanishCloseLowAngleTest_spec (hq j)
    exact ⟨h₁, h₂, fun k _ ↦ h₃ k⟩
  · have hmag : 0 ≤ (vanishCloseLowLimitState z).1 10 := by
      have hbox : z.2.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := z.2.property
      exact div_nonneg hbox.2.2.2.1.1 (sub_nonneg.2 hz.2.le)
    beta_reduce
    rw [vanishCloseLowAngleTest_state (hq j) z hd hz,
      show q j _ = _ from hR.gramFunction_eq hf hfs j _ hmag, sub_self, abs_zero]
    exact he.le
  · rw [vanishCloseLowTest_eq hfs hd hz.2]
    have h₁ : (vanishCloseLowLimitState z).1 =
      graphJoinRayCoordinates graphJoinCompactMagnitude z.2.val := rfl
    rw [h₁, sub_self, abs_zero]
    exact he.le
  · beta_reduce
    rw [vanishCloseLowAngleTest_infinite (q j) hz, abs_zero]
    exact he.le
  · rw [vanishCloseLowTest_eq_zero f (by rw [hz]; norm_num), abs_zero]
    exact he.le
  · have h₁ := (tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually_le_const he
    exact h₁

end Main

end NLW
