module

public import NLW.Acoustic.VanishCloseLowActualBounds
public import NLW.Acoustic.VanishCloseLowActualDamped
public import NLW.Acoustic.VanishCloseLowActualRadial
public import NLW.Acoustic.VanishCloseLowActualTestedForcing

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forcing of the signed rows on the band

Step 3 of the proof of Lemma 8.11. On frequencies `H λ ≤ 1 / 8` the forcing of the row of `Y_±` is
`∑ Op(C'_{± t}) Y_t` with the matrix `C' = Ψ₀⁻¹ C Ψ₀ + (r₁ - δ) k (∂_k Ψ₀⁻¹) Ψ₀`, up to a quantity
which is small in `L²`. This is stated for the signed fields of one displacement, after testing with
a symbol supported in the band, and with a constant uniform in all data.

* `exists_lowActual_matrix_symbol`: the matrix `C'` times a symbol is a symbol of order zero.
* `exists_lowActual_row_tested_le`: the forcing of the rows on the band.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

/-- The rate `r₁` is a symbol of order zero. -/
theorem exists_lowActual_transport_symbol (K : Set Space) (y₀ : Space) (D : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space},
      VanishCloseLowActualField K y₀ D A' → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      VanishCloseLowActualDeriv K y₀ D A b →
      VanishCloseLowActualSymbol K y₀ 0 C (vanishCloseLowActualTransport A A' b) := by
  obtain ⟨M₁, hM₁, hdrift⟩ := exists_lowActual_drift_jet K y₀ D
  obtain ⟨M₂, hM₂, hquad⟩ := exists_lowActual_quadratic_symbol K y₀ D
  obtain ⟨M₃, hM₃, hroot⟩ := exists_lowActual_root_jet K y₀ D hκ
  obtain ⟨M₄, hM₄, hinv⟩ := exists_lowActual_inverse_root_symbol K y₀ D hκ
  refine ⟨‖(1 / 2 : ℂ)‖ * (2 ^ 14 * (M₂ * (2 ^ 14 * (M₄ * M₄)))) +
    2 ^ 14 * (2 ^ 17 * (M₁ * M₃) * M₄), by positivity, fun {A A' b} hA' hE hD ↦ ?_⟩
  have hli := hinv hD.metric.field hE
  have h₁ := (((hquad hA').mul (hli.mul hli)).const_mul (c := fun _ ↦ (1 / 2 : ℂ))
    measurable_const fun _ ↦ le_rfl)
  rw [show (2 : ℝ) + (-1 + -1) = 0 by norm_num] at h₁
  have h₂ := ((hdrift hD.drift).poisson (hroot hD.metric hE)).mul hli
  rw [show (1 : ℝ) + 1 - 1 + -1 = 0 by norm_num] at h₂
  exact h₁.add h₂

variable {K : Set Space} {y₀ : Space} {C₀ Λ Λ₀ K₁ κ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}

/-- The matrix `C'` of the low system times a symbol of order zero is a symbol of order zero. -/
theorem exists_lowActual_matrix_symbol (K : Set Space) (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ)
    {u v : Bool → Bool → ℝ × ℝ → ℂ} (hu : ∀ i j, VanishCloseLowActualPeriodic Λ (u i j))
    (hv : ∀ i j, VanishCloseLowActualPeriodic Λ (v i j)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {q : Sym},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ → VanishCloseLowActualDeriv K y₀ D A b →
      VanishCloseLowActualSymbol K y₀ 0 M q → ∀ i j,
      VanishCloseLowActualSymbol K y₀ 0 C (vanishCloseLowActualMatrix q u v A A' b H θ i j) := by
  obtain ⟨T, hT, ht⟩ := exists_lowActual_transport_symbol K y₀ D hκ
  have h (i j : Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
      {H θ : ℝ → ℝ} {q : Sym}, VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      VanishCloseLowActualDeriv K y₀ D A b → VanishCloseLowActualSymbol K y₀ 0 M q →
      VanishCloseLowActualSymbol K y₀ 0 C (vanishCloseLowActualMatrix q u v A A' b H θ i j) := by
    obtain ⟨M₁, hM₁, h₁⟩ := exists_lowActual_symbols K y₀ D δ hκ (hu i j)
    obtain ⟨M₂, hM₂, h₂⟩ := exists_lowActual_symbols K y₀ D δ hκ (hv i j)
    refine ⟨2 ^ 14 * (M * (2 ^ 14 * (T * M₁) + M₂)), by positivity, fun {A A' b H θ q} hA hD hq ↦ ?_⟩
    have h₃ := ((ht hA.rate hA.elliptic hD).mul (h₁ hA).2.2.2.1)
    rw [zero_add] at h₃
    have h₄ := hq.mul (h₃.add (h₂ hA).2.2.2.1)
    rw [zero_add] at h₄
    exact h₄
  choose C hC₀ hC using h
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC₀ i j,
    fun {A A' b H θ q} hA hD hq i j ↦ (hC i j hA hD hq).mono ?_⟩
  exact (Finset.single_le_sum (f := fun j ↦ C i j) (fun j _ ↦ hC₀ i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, C i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC₀ i j) (Finset.mem_univ i))

/-- Step 3 of the proof of Lemma 8.11, on the band. For the signed fields `Y_±` of one displacement
and a symbol `q` of order zero supported in `H λ ≤ 1 / 8`, the forcing of the row tested by `q` is
`∑ Op(q C'_{± t}) Y_t` up to `C ε` in `L²`. -/
theorem exists_lowActual_row_tested_le (D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    {hPc : Continuous P} {hgc : Continuous g} (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    {u v : Bool → Bool → ℝ × ℝ → ℂ} (hu : VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ} {q : Sym},
      C * ε ≤ 1 → VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      VanishCloseLowActualDeriv K y₀ D A b → VanishCloseLowActualSymbol K y₀ 0 M q →
      (∀ t y ξ, 1 / 8 < H t * vanishCloseLowActualRoot (A t y) ξ → q t y ξ = 0) → ∀ i : Bool,
      let U := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w)
      let V := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)
      let U' := vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w)
      let V' := vanishCloseLowActualCarrierRate δ χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)
      let Φ := vanishCloseLowActualFrame p hPc hgc χ
      let cf := vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ
      Le 0 (fun x ↦ Op y₀ q (vanishCloseLowActualRowForcing y₀ δ cf i (Φ i) ζ A A' b H θ U V U' V') x -
        (Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i true)
            (vanishCloseLowActualSigned y₀ (Φ true) A H θ U V) x +
          Op y₀ (vanishCloseLowActualMatrix q u v A A' b H θ i false)
            (vanishCloseLowActualSigned y₀ (Φ false) A H θ U V) x)) (C * ε) := by
  let Φ := vanishCloseLowActualFrame p hPc hgc χ
  have hF (i : Bool) (j : Fin 2) : VanishCloseLowActualPeriodic Λ (Φ i j) := hC.periodic_frame i j
  -- the constants
  obtain ⟨E₁, hE₁, hsize⟩ := exists_lowActual_size (Λ₁ := K₁) κ D δ c hK hy₀ hP hg hN hC₀ hχ
  obtain ⟨M₁, C₁, hM₁, hC₁, heq⟩ := VanishCloseLowActualPair.exists_equations (K := K) (y₀ := y₀)
    (D := D) (δ := δ) (p := p) hPc hgc hN hκ (zero_le_one.trans hE₁) hΛ₀
  have hj (i : Bool) (j : Fin 2) := exists_lowActual_jets K y₀ D δ hκ (hF i j)
  choose M₂ hM₂ hjets using hj
  have hs (i : Bool) (j : Fin 2) := exists_lowActual_symbols K y₀ D δ hκ (hF i j)
  choose M₃ hM₃ hsym using hs
  obtain ⟨M₄, hM₄, hquot⟩ := exists_lowActual_jets K y₀ D δ hκ hC.periodic_quotient
  obtain ⟨M₅, hM₅, hmat⟩ := exists_lowActual_matrix_symbol K y₀ D δ hκ hu.periodic_rate
    hu.periodic_rest hM
  have hd (i : Bool) := exists_lowActual_damped_errors_le D δ c hK hy₀ hκ hP hg hN hC₀ hχ hK₁
    (hF i) hM
  choose C₂ hC₂ hdamp using hd
  let L := M + M₁ + ∑ i, ∑ j, M₂ i j + ∑ i, ∑ j, M₃ i j + M₄ + M₅
  have hS₂ : 0 ≤ ∑ i, ∑ j, M₂ i j := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM₂ i j
  have hS₃ : 0 ≤ ∑ i, ∑ j, M₃ i j := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM₃ i j
  have hL : L = M + M₁ + ∑ i, ∑ j, M₂ i j + ∑ i, ∑ j, M₃ i j + M₄ + M₅ := rfl
  have hle {f : Bool → Fin 2 → ℝ} (hf : ∀ i j, 0 ≤ f i j) (i : Bool) (j : Fin 2) :
      f i j ≤ ∑ i, ∑ j, f i j :=
    (Finset.single_le_sum (f := fun j ↦ f i j) (fun j _ ↦ hf i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j) (Finset.mem_univ i))
  have l₂ (i : Bool) (j : Fin 2) : M₂ i j ≤ L := by
    linarith only [hle hM₂ i j, hL, hM, hM₁, hS₃, hM₄, hM₅]
  have l₃ (i : Bool) (j : Fin 2) : M₃ i j ≤ L := by
    linarith only [hle hM₃ i j, hL, hM, hM₁, hS₂, hM₄, hM₅]
  have l₀ : M ≤ L := by linarith only [hL, hM₁, hS₂, hS₃, hM₄, hM₅]
  have l₁ : M₁ ≤ L := by linarith only [hL, hM, hS₂, hS₃, hM₄, hM₅]
  have l₄ : M₄ ≤ L := by linarith only [hL, hM, hM₁, hS₂, hS₃, hM₅]
  have l₅ : M₅ ≤ L := by linarith only [hL, hM, hM₁, hS₂, hS₃, hM₄]
  obtain ⟨C₃, hC₃, htest⟩ := exists_lowActual_tested_forcing_le hK hy₀ (M := L) (hM.trans l₀)
  have hC₂' : 0 ≤ ∑ i, C₂ i := Finset.sum_nonneg fun i _ ↦ hC₂ i
  have hX : 0 ≤ C₃ * (C₁ * E₁) := by positivity
  refine ⟨E₁ + C₃ * (C₁ * E₁) + 2 * ∑ i, C₂ i, by linarith only [hE₁, hX, hC₂'], ?_⟩
  intro A A' b H θ B G W w ε q hε h hD hq hqs i U V U' V' Φ' cf
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hEε : E₁ * ε ≤ 1 := by
    refine le_trans ?_ hε
    exact mul_le_mul_of_nonneg_right (by linarith only [hX, hC₂']) hε₀
  have hε₁ : ε ≤ 1 := (le_mul_of_one_le_left hε₀ hE₁).trans hEε
  have hA := h.geometry
  -- the rows
  obtain ⟨a₀, R, ha₀, -, hR⟩ := exists_vanishCloseLowActual_times h.compact h.start
  have hpair := h.pair (χ := χ₀) hK hy₀ hp ho hP hg h₀ hχ ha₀ hR
  obtain ⟨-, -, heqs⟩ := heq hEε hA hpair (hsize hε₁ h)
  have heqs' : VanishCloseLowActualEquations K y₀ L (C₁ * (E₁ * ε)) (vanishCloseLowActualDrift b)
      (vanishCloseLowActualSquare A) cf U V U' V'
        (vanishCloseLowActualError₁ y₀ p P g χ₀ A b H θ B G W c δ w)
        (vanishCloseLowActualError₂ y₀ p P g χ₀ A b H θ B G W c δ w) :=
    { heqs with
      drift := heqs.drift.mono l₁
      square := heqs.square.mono l₁
      coefficient_le := fun i t ↦ (heqs.coefficient_le i t).trans l₁ }
  obtain ⟨jd, -, jl, jq₁, -⟩ := hjets i 0 hA hD
  obtain ⟨-, -, -, -, jq₂⟩ := hjets i 1 hA hD
  obtain ⟨-, -, -, jπ, -⟩ := hquot hA hD
  obtain ⟨-, -, -, -, sr₁, -⟩ := hsym i 0 hA
  obtain ⟨-, -, -, -, -, sr₂⟩ := hsym i 1 hA
  have rl := hA.radial_square hκ
  have r₁ := hA.radial_entry₁ hκ (hF i 0)
  have r₂ := hA.radial_entry₂ hκ (hF i 1)
  have rπ := hA.radial_entry₁ hκ hC.periodic_quotient
  obtain ⟨d₁, d₂⟩ := hdamp i hε₁ h hD hq hqs
  have hsign : ‖(lowSheetSign i : ℂ)‖ ≤ 1 := by
    cases i <;> simp [lowSheetSign]
  have hmain := htest (g := vanishCloseLowActualMatrix q u v A A' b H θ i)
    (p₁ := fun j ↦ vanishCloseLowActualEntry₁ (Φ j 0) A H θ)
    (p₂ := fun j ↦ vanishCloseLowActualEntry₂ (Φ j 1) A H θ) hsign heqs'
    hpair.evolving₁.measurable' hpair.evolving₁.slices' hpair.evolving₂.measurable'
    hpair.evolving₂.slices' (jd.mono (l₂ i 0)) (jl.mono (l₂ i 0)) (jπ.mono l₄) (jq₁.mono (l₂ i 0))
    (jq₂.mono (l₂ i 1)) (sr₁.mono (l₃ i 0)) (sr₂.mono (l₃ i 1)) (rl.poisson r₁) (rl.poisson r₂)
    (r₁.poisson rπ) (r₂.poisson rπ) (hq.mono l₀)
    (fun j ↦ ⟨(hmat hA hD hq i j).mono l₅, (hsym j 0 hA).2.2.1.mono (l₃ j 0),
      (hsym j 1 hA).2.2.2.1.mono (l₃ j 1)⟩)
    (hA.tested_rate₁ hκ hF hu hqs i) (hA.tested_rate₂ hκ hF hu hqs i) d₁ d₂
  have h₂ : C₂ i ≤ ∑ i, C₂ i := Finset.single_le_sum (fun i _ ↦ hC₂ i) (Finset.mem_univ i)
  refine hmain.mono ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ hε₀
  have h₄ : 0 ≤ E₁ * ε := mul_nonneg (zero_le_one.trans hE₁) hε₀
  linarith only [h₃, h₄]

end NLW
