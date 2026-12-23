module

public import NLW.Acoustic.VanishCloseLowActualEnergy
public import NLW.Acoustic.VanishCloseLowActualFiniteNorm

import all NLW.Acoustic.VanishCloseLowActualAssembly
import NLW.Acoustic.VanishCloseLowActualTested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy identity of the signed fields

Section 8.8, step 3 of the proof of Lemma 8.11. For the signed fields of one displacement, the
components in the frame `Ψ₀`, and a real test symbol `q` of order zero with support in `H λ_b ≤ 1 /
8`, the pairing with `∂_τ q + {G, q}`, where `G = ⟨b, ξ⟩ ∓ λ_b ν(H λ_b) / (H λ_b)` with the
characteristic exponent `ν`, and twice the real part of the pairings with the entries of the drift
matrix of the row cancel up to the small parameter of the displacement.

* `exists_lowActual_row_energy_le`: the energy identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {K : Set Space} {y₀ : Space} {C₀ Λ Λ₀ K₁ κ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}

/-- The generators of the signed fields are symbols of order one with bounded first derivatives. -/
theorem exists_lowActual_generator_jet (K : Set Space) (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ)
    (hζ : VanishCloseLowActualPeriodic Λ fun x ↦ (ζ x.2 : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ → VanishCloseLowActualDeriv K y₀ D A b →
      ∀ i, VanishCloseLowActualJet K y₀ 1 C (vanishCloseLowActualGenerator ζ i A b H θ) := by
  obtain ⟨M, hM, hj⟩ := exists_lowActual_jets K y₀ D δ hκ hζ
  refine ⟨M + 1 * M, by positivity, fun hA hD i ↦ ?_⟩
  obtain ⟨jd, -, -, jπ, -⟩ := hj hA hD
  have hsign : ‖-(lowSheetSign i : ℂ)‖ ≤ 1 := by
    cases i <;> simp [lowSheetSign]
  have h := jd.add (jπ.const_mul (c := fun _ ↦ -(lowSheetSign i : ℂ)) measurable_const fun _ ↦ hsign)
  refine (congrArg (VanishCloseLowActualJet K y₀ 1 _) (funext fun t ↦ funext fun y ↦
    funext fun ξ ↦ ?_)).mp h
  rw [vanishCloseLowActualGenerator, vanishCloseLowActualPhase]
  ring

/-- Section 8.8, Lemma 8.11. The energy identity of the signed fields of one displacement.
-/
theorem exists_lowActual_row_energy_le (D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    {hPc : Continuous P} {hgc : Continuous g} (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    {u v : Bool → Bool → ℝ × ℝ → ℂ} (hu : VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ}
      {q q' : Sym}, C * ε ≤ 1 →
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      VanishCloseLowActualDeriv K y₀ D A b → VanishCloseLowActualJet K y₀ 0 M q →
      VanishCloseLowActualSymbol K y₀ 0 M q' → (∀ t y ξ, conj (q t y ξ) = q t y ξ) →
      (∀ ξ, ContDiff ℝ 1 fun p : ℝ × Space ↦ q p.1 p.2 ξ) →
      (∀ t > 0, ∀ y ξ, HasDerivAt (fun r ↦ q r y ξ) (q' t y ξ) t) →
      (∀ t y ξ, 1 / 8 < H t * vanishCloseLowActualRoot (A t y) ξ → q t y ξ = 0) → ∀ i : Bool,
      let Y := fun j ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ j) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      let S := ∑ j, ⟪Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i j) (Y j), Y i⟫ₗ
      ‖⟪Op y₀ q' (Y i), Y i⟫ₗ + ⟪Op y₀ (vanishCloseLowActualPoisson
        (vanishCloseLowActualGenerator ζ i A b H θ) q) (Y i), Y i⟫ₗ + S + conj S‖ ≤ C * ε := by
  let Φ := vanishCloseLowActualFrame p hPc hgc χ
  have hF (i : Bool) (j : Fin 2) : VanishCloseLowActualPeriodic Λ (Φ i j) := hC.periodic_frame i j
  -- the constants
  obtain ⟨E₁, hE₁, hsize⟩ := exists_lowActual_size (Λ₁ := K₁) κ D δ c hK hy₀ hP hg hN hC₀ hχ
  have hE₀ := zero_le_one.trans hE₁
  obtain ⟨M₁, C₁, hM₁, hC₁, heq⟩ := VanishCloseLowActualPair.exists_equations (K := K) (y₀ := y₀)
    (D := D) (δ := δ) (p := p) hPc hgc hN hκ hE₀ hΛ₀
  obtain ⟨C₂, hC₂, hsig⟩ := exists_lowActual_signed_le (D := D) (δ := δ) hK hy₀ hN hκ hE₀ hΛ₀ hC
  obtain ⟨M₃, hM₃, hgen⟩ := exists_lowActual_generator_jet K y₀ D δ hκ hC.periodic_quotient
  obtain ⟨C₄, hC₄, htest⟩ := exists_lowActual_row_tested_le D δ c hK hy₀ hκ hp ho hP hg h₀ hN hC₀ hΛ₀
    hχ hK₁ hC hu hM
  obtain ⟨M₅, hM₅, hmat⟩ := exists_lowActual_matrix_symbol K y₀ D δ hκ hu.periodic_rate
    hu.periodic_rest hM
  obtain ⟨C₆, hC₆, henergy⟩ := exists_lowActual_energy_le hK hy₀ (M := M + M₃) (by positivity)
  obtain ⟨C₇, hC₇, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM₅
    (by norm_num) (by norm_num)
  let L := E₁ + C₄ + C₆ * (C₂ * E₁ * C₂) + 2 * (C₄ * C₂)
  have hL₁ : 0 ≤ C₆ * (C₂ * E₁ * C₂) := by positivity
  have hL₂ : 0 ≤ 2 * (C₄ * C₂) := by positivity
  refine ⟨L, by dsimp only [L]; linarith only [hE₁, hC₄, hL₁, hL₂], ?_⟩
  intro A A' b H θ B G W w ε q q' hε h hD hq hq' hqr hsm hd hqs i Y S
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hEε : E₁ * ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (by dsimp only [L]; linarith only [hC₄, hL₁, hL₂]) hε₀).trans hε
  have hCε : C₄ * ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (by dsimp only [L]; linarith only [hE₁, hL₁, hL₂]) hε₀).trans hε
  have hε₁ : ε ≤ 1 := (le_mul_of_one_le_left hε₀ hE₁).trans hEε
  have hA := h.geometry
  -- the rows
  obtain ⟨a₀, R, ha₀, -, hR⟩ := exists_vanishCloseLowActual_times h.compact h.start
  have hpair := h.pair (χ := χ₀) hK hy₀ hp ho hP hg h₀ hχ ha₀ hR
  have hS := hsize hε₁ h
  obtain ⟨hcm, hcM, heqs⟩ := heq hEε hA hpair hS
  have hY (j : Bool) := hsig hEε hA hpair hS j
  have hderiv := hpair.hasDerivAt_signed hA hK hy₀ hκ hC i hcm hcM
  obtain ⟨a, hYa, hFa⟩ := h.exists_signed_le hK hy₀ hκ hP hg hχ hC i hcm hcM
  let U := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w)
  let V := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)
  let F := vanishCloseLowActualRowForcing y₀ δ
    (vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ) i (Φ i) ζ
    A A' b H θ U V
    (vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
    (vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
  obtain ⟨M₈, hM₈, s₈⟩ := exists_lowActual_symbols K y₀ D δ hκ (hF i 0)
  obtain ⟨M₉, hM₉, s₉⟩ := exists_lowActual_symbols K y₀ D δ hκ (hF i 1)
  obtain ⟨M₁₀, hM₁₀, s₁₀⟩ := exists_lowActual_symbols K y₀ D δ hκ hC.periodic_quotient
  have hdecay : VanishCloseLowActualDecay (Y i) :=
    (VanishCloseLowActualDecay.op_slices hK hy₀ (s₈ hA).2.2.1 (by norm_num) heqs.measurable₁
      heqs.slices₁).add (.op_slices hK hy₀ (s₉ hA).2.2.2.1 (by norm_num) heqs.measurable₂
        heqs.slices₂)
  have hbounded : VanishCloseLowActualBounded F := by
    let T := M₁ + M₈ + M₉ + M₁₀
    have t₁ : M₁ ≤ T := by dsimp only [T]; linarith only [hM₈, hM₉, hM₁₀]
    have t₈ : M₈ ≤ T := by dsimp only [T]; linarith only [hM₁, hM₉, hM₁₀]
    have t₉ : M₉ ≤ T := by dsimp only [T]; linarith only [hM₁, hM₈, hM₁₀]
    have t₁₀ : M₁₀ ≤ T := by dsimp only [T]; linarith only [hM₁, hM₈, hM₉]
    have heqs' : VanishCloseLowActualEquations K y₀ T (C₁ * (E₁ * ε)) (vanishCloseLowActualDrift b)
        (vanishCloseLowActualSquare A)
        (vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ) U V
        (vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
        (vanishCloseLowActualError₁ y₀ p P g χ₀ A b H θ B G W c δ w)
        (vanishCloseLowActualError₂ y₀ p P g χ₀ A b H θ B G W c δ w) :=
      { heqs with
        drift := heqs.drift.mono t₁
        square := heqs.square.mono t₁
        coefficient_le := fun i t ↦ (heqs.coefficient_le i t).trans t₁ }
    exact heqs'.bounded_forcing hK hy₀ hpair.evolving₁.measurable' hpair.evolving₁.slices'
      hpair.evolving₂.measurable' hpair.evolving₂.slices' ((s₁₀ hA).2.2.1.mono t₁₀)
      ((s₈ hA).2.2.1.mono t₈) ((s₉ hA).2.2.2.1.mono t₉) ((s₈ hA).2.2.2.2.1.mono t₈)
      ((s₉ hA).2.2.2.2.2.mono t₉)
  have hE := henergy (hq.mono (le_add_of_nonneg_right hM₃)) (hq'.mono (le_add_of_nonneg_right hM₃))
    ((hgen hA hD i).mono (le_add_of_nonneg_left hM)) hqr (fun t y ξ ↦ by
      rw [generator_real, Complex.conj_ofReal]) hsm hd hderiv ha₀ (R := R) (fun t ht ξ ↦
      vanishCloseLowActualSigned_eq_zero (hpair.eq_zero₁ t ht) (hpair.eq_zero₂ t ht) ξ) hdecay
      hbounded hYa hFa (hY i).1 (hY i).2.1
  -- the tested forcing
  have hT := htest hCε h hD hq.symbol hqs i
  have hYi : Le (-0) (Y i) C₂ := by
    rw [neg_zero]
    exact (hY i).1
  have o (j : Bool) := hop (hmat hA hD hq.symbol i j) (hY j).1
  let e (x : FT) : ℂ := Op y₀ q F x - (Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i true)
    (Y true) x + Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i false) (Y false) x)
  have he : Le 0 e (C₄ * ε) := hT
  have hs : ⟪Op y₀ q F, Y i⟫ₗ = ⟪e, Y i⟫ₗ + S := by
    have h₁ : Op y₀ q F = fun x ↦ e x +
        (Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i true) (Y true) x +
          Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i false) (Y false) x) :=
      funext fun x ↦ (sub_add_cancel _ _).symm
    rw [h₁, vanishCloseLowActualInner_add_left he ((o true).add (o false)) hYi,
      vanishCloseLowActualInner_add_left (o true) (o false) hYi]
    exact congrArg (⟪e, Y i⟫ₗ + ·) (Fintype.sum_bool fun j ↦
      ⟪Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i j) (Y j), Y i⟫ₗ).symm
  have hn := norm_vanishCloseLowActualInner_le he hYi
  have h₂ : ⟪Op y₀ q' (Y i), Y i⟫ₗ + ⟪Op y₀ (vanishCloseLowActualPoisson
        (vanishCloseLowActualGenerator ζ i A b H θ) q) (Y i), Y i⟫ₗ + S + conj S =
      (⟪Op y₀ q' (Y i), Y i⟫ₗ + ⟪Op y₀ (vanishCloseLowActualPoisson
        (vanishCloseLowActualGenerator ζ i A b H θ) q) (Y i), Y i⟫ₗ + ⟪Op y₀ q F, Y i⟫ₗ +
          conj ⟪Op y₀ q F, Y i⟫ₗ) - (⟪e, Y i⟫ₗ + conj ⟪e, Y i⟫ₗ) := by
    rw [hs, map_add]
    ring
  rw [h₂]
  refine (norm_sub_le _ _).trans ((add_le_add hE ((norm_add_le _ _).trans
    (add_le_add hn ((Complex.norm_conj _).trans_le hn)))).trans ?_)
  have h₃ : 0 ≤ (E₁ + C₄) * ε := by positivity
  dsimp only [L]
  linarith only [h₃]

end NLW
