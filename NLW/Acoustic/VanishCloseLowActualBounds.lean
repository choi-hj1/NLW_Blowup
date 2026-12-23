module

public import NLW.Acoustic.VanishCloseLowActualPair

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-! # Estimates of the signed low fields

Lemma 8.7. The coefficients of the equations carry powers of the scale `H`, which is small. The
signed fields are bounded in `L²`, small with the weight `⟨ξ⟩⁻¹`, and their forcings are small with
this weight.

* `exists_lowActual_profile_le`: bounds of the profile.
* `VanishCloseLowActualPair.exists_equations`: the terms of the equations are small.
* `exists_lowActual_signed_le`: the estimates.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe

/-- The oscillator and its derivative are bounded. -/
theorem exists_lowActual_profile_le {P g : ℝ → ℝ} (hP : ∀ θ, HasDerivAt P (g θ) θ)
    (hg : Continuous g) (hanti : Function.Antiperiodic P Real.pi) :
    ∃ N : ℝ, ∀ x, |P x| ≤ N ∧ |g x| ≤ N := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
  have hganti : Function.Antiperiodic g Real.pi := fun x ↦ by
    have h₁ : HasDerivAt (fun x ↦ P (x + Real.pi)) (g (x + Real.pi)) x :=
      (hP (x + Real.pi)).comp_add_const x Real.pi
    have h₂ : HasDerivAt (fun x ↦ P (x + Real.pi)) (-g x) x := by
      rw [funext hanti]
      exact (hP x).neg
    exact h₁.unique h₂
  have hb {f : ℝ → ℝ} (hf : Continuous f) (ha : Function.Antiperiodic f Real.pi) :
      ∃ N : ℝ, ∀ x, |f x| ≤ N := by
    obtain ⟨N, hN⟩ := (ha.periodic_two_mul.compact_of_continuous (by positivity)
      hf).isBounded.exists_norm_le
    exact ⟨N, fun x ↦ hN _ (mem_range_self x)⟩
  obtain ⟨N₁, h₁⟩ := hb hPc hanti
  obtain ⟨N₂, h₂⟩ := hb hg hganti
  exact ⟨max N₁ N₂, fun x ↦ ⟨(h₁ x).trans (le_max_left _ _), (h₂ x).trans (le_max_right _ _)⟩⟩

section Coefficient

variable {P g : ℝ → ℝ} {α E N : ℝ} {H θ : ℝ → ℝ}

local notation "cf" => vanishCloseLowActualCoefficient P g α E H θ

theorem measurable_vanishCloseLowActualCoefficient (hP : Measurable P) (hg : Measurable g)
    (hH : Measurable H) (hθ : Measurable θ) (i : Fin 4) : Measurable (cf i) := by
  have hPθ := hP.comp hθ
  have hgθ := hg.comp hθ
  refine Measurable.ite measurableSet_Ioi (Complex.measurable_ofReal.comp ?_) measurable_const
  fin_cases i
  · exact ((hH.mul (hPθ.const_mul α)).mul hgθ).div_const E
  · exact ((hH.mul (hPθ.const_mul α)).pow_const 2).div_const E
  · exact (hgθ.pow_const 2).div_const E
  · exact ((hH.mul hgθ).mul (hPθ.const_mul α)).div_const E

/-- The powers of the scale in the coefficients. -/
theorem norm_vanishCloseLowActualCoefficient_le (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N)
    (hH : ∀ t, 0 < H t) (t : ℝ) :
    let M := ((1 + |α|) * N) ^ 2 * |E|⁻¹
    ‖cf 0 t‖ ≤ M * H t ∧ ‖cf 1 t‖ ≤ M * H t ^ 2 ∧ ‖cf 2 t‖ ≤ M ∧ ‖cf 3 t‖ ≤ M * H t := by
  intro M
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  have hα := abs_nonneg α
  have hM : 0 ≤ M := by positivity
  have hH₀ := (hH t).le
  let S := (1 + |α|) * N
  have hS : 0 ≤ S := by positivity
  have h₁ : |α * P (θ t)| ≤ S := by
    rw [abs_mul]
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_left (hN (θ t)).1 hα, hN₀]
  have h₂ : |g (θ t)| ≤ S := (hN (θ t)).2.trans (by dsimp only [S]; nlinarith only [hN₀, hα])
  have hprod {a b : ℝ} (ha : |a| ≤ S) (hb : |b| ≤ S) : |a * b| ≤ S ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hb (abs_nonneg _) hS
  have hE := inv_nonneg.2 (abs_nonneg E)
  by_cases ht : 0 < t
  · simp only [vanishCloseLowActualCoefficient, ite_eq_left ht, Complex.norm_real,
      Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc |H t * (α * P (θ t)) * g (θ t) / E| = |α * P (θ t) * g (θ t)| * |E|⁻¹ * H t := by
            rw [abs_div, mul_assoc (H t), abs_mul (H t), abs_of_nonneg hH₀, div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod h₁ h₂) hE) hH₀
    · calc |(H t * (α * P (θ t))) ^ 2 / E| = |α * P (θ t) * (α * P (θ t))| * |E|⁻¹ * H t ^ 2 := by
            rw [abs_div, mul_pow, abs_mul (H t ^ 2), abs_of_nonneg (sq_nonneg (H t)),
              div_eq_mul_inv, sq (α * P (θ t))]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod h₁ h₁) hE)
            (sq_nonneg _)
    · calc |g (θ t) ^ 2 / E| = |g (θ t) * g (θ t)| * |E|⁻¹ := by
            rw [abs_div, div_eq_mul_inv, sq]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hprod h₂ h₂) hE
    · calc |H t * g (θ t) * (α * P (θ t)) / E| = |g (θ t) * (α * P (θ t))| * |E|⁻¹ * H t := by
            rw [abs_div, mul_assoc (H t), abs_mul (H t), abs_of_nonneg hH₀, div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod h₂ h₁) hE) hH₀
  · simp only [vanishCloseLowActualCoefficient, ite_eq_right ht, norm_zero]
    exact ⟨by positivity, by positivity, hM, by positivity⟩

end Coefficient

section Estimates

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {p : ℕ} {P g : ℝ → ℝ} {hP : Continuous P}
  {hg : Continuous g} {χ ζ : ℝ → ℝ}

local notation "Φ" => vanishCloseLowActualFrame p hP hg χ
local notation "cf" =>
  vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g)

/-- The terms of the equations are small in the norms in which the errors of the products of
operators are estimated. -/
theorem VanishCloseLowActualPair.exists_equations (hP : Continuous P)
    (hg : Continuous g) {N B Λ₀ : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hΛ₀ : 0 ≤ Λ₀) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ {ε a₀ R : ℝ} {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
      {H θ : ℝ → ℝ} {U V U' V' e₁ e₂ : FT → ℂ}, ε ≤ 1 →
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      VanishCloseLowActualPair y₀ A b (cf H θ) a₀ R U V U' V' e₁ e₂ →
      VanishCloseLowActualSize B Λ₀ ε H U V e₁ e₂ →
      (∀ i, Measurable (cf H θ i)) ∧ (∀ i t, ‖cf H θ i t‖ ≤ M) ∧
      VanishCloseLowActualEquations K y₀ M (C * ε) (vanishCloseLowActualDrift b)
        (vanishCloseLowActualSquare A) (cf H θ) U V U' V' e₁ e₂ := by
  let α := oscillatorAlpha p
  let E := smallHillEnergy p P g
  let M₁ := ((1 + |α|) * N) ^ 2 * |E|⁻¹
  have hM₁ : 0 ≤ M₁ := by positivity
  have hper : VanishCloseLowActualPeriodic 0 fun _ ↦ 0 :=
    ⟨contDiff_const, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  obtain ⟨M₂, hM₂, hsym⟩ := exists_lowActual_symbols K y₀ D δ hκ hper
  refine ⟨M₁ + M₂, 1 + M₁ * B + M₁ * Λ₀ * B + M₁, by positivity, by positivity,
    fun {ε a₀ R A A' b H θ U V U' V' e₁ e₂} hε₁ hA h hS ↦ ?_⟩
  have hε : 0 ≤ ε := hS.small₁.nonneg
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  have hcm := measurable_vanishCloseLowActualCoefficient (α := α) (E := E) hP.measurable
    hg.measurable hHm hθm
  have hc (t : ℝ) := norm_vanishCloseLowActualCoefficient_le (α := α) (E := E) (θ := θ) hN
    hA.scale_pos t
  dsimp only at hc
  have hz (i : Fin 4) {t : ℝ} (ht : ¬ 0 < t) : cf H θ i t = 0 := ite_eq_right ht
  have c₀ (t : ℝ) : ‖cf H θ 0 t‖ ≤ M₁ * ε := by
    by_cases ht : 0 < t
    · exact (hc t).1.trans (mul_le_mul_of_nonneg_left (hS.scale t ht) hM₁)
    · rw [hz 0 ht, norm_zero]; positivity
  have c₃ (t : ℝ) : ‖cf H θ 3 t‖ ≤ M₁ * ε := by
    by_cases ht : 0 < t
    · exact (hc t).2.2.2.trans (mul_le_mul_of_nonneg_left (hS.scale t ht) hM₁)
    · rw [hz 3 ht, norm_zero]; positivity
  have c₁ (t : ℝ) : ‖cf H θ 1 t‖ ≤ M₁ * ε * H t := by
    have hH := (hA.scale_pos t).le
    by_cases ht : 0 < t
    · have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS.scale t ht) hM₁) hH
      rw [mul_assoc, ← sq] at h₁
      exact (hc t).2.1.trans h₁
    · rw [hz 1 ht, norm_zero]; positivity
  have hMε : M₁ * ε ≤ M₁ := mul_le_of_le_one_right hM₁ hε₁
  have hall (i : Fin 4) (t : ℝ) : ‖cf H θ i t‖ ≤ M₁ := by
    fin_cases i
    · exact (c₀ t).trans hMε
    · by_cases ht : 0 < t
      · refine (c₁ t).trans ((mul_le_of_le_one_right (by positivity) ?_).trans hMε)
        exact (hS.scale t ht).trans hε₁
      · exact (congrArg norm (hz 1 ht)).trans_le (norm_zero.trans_le hM₁)
    · exact (hc t).2.2.1
    · exact (c₃ t).trans hMε
  have hcU (i : Fin 4) {u : FT → ℂ} (hu : Measurable u) : Measurable fun x : FT ↦
      cf H θ i x.1 * u x := ((hcm i).comp measurable_fst).mul hu
  have b₁ : 0 ≤ M₁ * B := by positivity
  have b₂ : 0 ≤ M₁ * Λ₀ * B := by positivity
  have hC {r F : ℝ} {u : FT → ℂ} (hu : Le r u (F * ε)) (hF : F ≤ 1 + M₁ * B + M₁ * Λ₀ * B + M₁) :
      Le r u ((1 + M₁ * B + M₁ * Λ₀ * B + M₁) * ε) :=
    hu.mono (mul_le_mul_of_nonneg_right hF hε)
  have hone {r : ℝ} {u : FT → ℂ} (hu : Le r u ε) : Le r u ((1 + M₁ * B + M₁ * Λ₀ * B + M₁) * ε) :=
    hC (hu.mono (one_mul ε).ge) (by linarith only [b₁, b₂, hM₁])
  refine ⟨hcm, fun i t ↦ (hall i t).trans (le_add_of_nonneg_right hM₂),
    ⟨(hsym hA).1.mono (le_add_of_nonneg_left hM₁), (hsym hA).2.1.mono (le_add_of_nonneg_left hM₁),
      hcm, fun i t ↦ (hall i t).trans (le_add_of_nonneg_right hM₂), h.evolving₁.measurable,
      h.evolving₂.measurable, h.evolving₁.slices, h.evolving₂.slices, h.bounded₁, h.bounded₂,
      h.row₁, h.row₂, hone hS.small₁, hone hS.small₂, ?_, ?_, ?_, ?_, hone hS.error₁,
      hone hS.error₂⟩⟩
  · refine hC (F := M₁ * B) ((hS.bound₁.of_norm_le (hcU 0 h.evolving₁.measurable)
      (D := M₁ * ε) (by positivity) fun x ↦ ?_).mono (by linarith only)) (by linarith only [b₂, hM₁])
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (c₀ x.1)
      (mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos x.2).le _) (norm_nonneg _))
  · refine hC (F := M₁ * Λ₀ * B) ((hS.bound₂.of_norm_le (hcU 1 h.evolving₂.measurable)
      (D := M₁ * ε * Λ₀) (by positivity) fun x ↦ ?_).mono (by linarith only))
        (by linarith only [b₁, hM₁])
    rw [norm_mul, Real.rpow_one, Real.rpow_zero, one_mul]
    by_cases hx : V x = 0
    · rw [hx, norm_zero, mul_zero, mul_zero, mul_zero]
    · have hJ := (japaneseBracket_pos x.2).le
      calc J x.2 * (‖cf H θ 1 x.1‖ * ‖V x‖) ≤ J x.2 * (M₁ * ε * H x.1 * ‖V x‖) := by
            gcongr
            exact c₁ x.1
        _ = M₁ * ε * (H x.1 * J x.2) * ‖V x‖ := by ring
        _ ≤ M₁ * ε * Λ₀ * ‖V x‖ := by
            gcongr
            exact hS.frequency x.1 x.2 hx
  · refine hC (F := M₁) (hS.small₁.of_norm_le (hcU 2 h.evolving₁.measurable) hM₁ fun x ↦ ?_)
      (by linarith only [b₁, b₂])
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hall 2 x.1)
      (mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos x.2).le _) (norm_nonneg _))
  · refine hC (F := M₁ * B) ((hS.bound₂.of_norm_le (hcU 3 h.evolving₂.measurable)
      (D := M₁ * ε) (by positivity) fun x ↦ ?_).mono (by linarith only)) (by linarith only [b₂, hM₁])
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (c₃ x.1)
      (mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos x.2).le _) (norm_nonneg _))

/-- Lemmas 8.7 and 8.11. The signed fields are bounded in `L²` and small in the weaker norm, and
their forcings are small in the weaker norm. -/
theorem exists_lowActual_signed_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {N B Λ₀ : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hκ : 0 < κ) (hB : 0 ≤ B) (hΛ₀ : 0 ≤ Λ₀)
    (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε a₀ R : ℝ} {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
      {H θ : ℝ → ℝ} {U V U' V' e₁ e₂ : FT → ℂ}, ε ≤ 1 →
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      VanishCloseLowActualPair y₀ A b (cf H θ) a₀ R U V U' V' e₁ e₂ →
      VanishCloseLowActualSize B Λ₀ ε H U V e₁ e₂ → ∀ i,
      Le 0 (vanishCloseLowActualSigned y₀ (Φ i) A H θ U V) C ∧
      Le (-1) (vanishCloseLowActualSigned y₀ (Φ i) A H θ U V) (C * ε) ∧
      Le (-1) (vanishCloseLowActualRowForcing y₀ δ (cf H θ) i (Φ i) ζ A A' b H θ U V U' V')
        (C * ε) := by
  obtain ⟨M, C₀, hM, hC₀, heq⟩ := VanishCloseLowActualPair.exists_equations (K := K) (y₀ := y₀)
    (D := D) (δ := δ) (p := p) hP hg hN hκ hB hΛ₀
  choose M₁ hM₁ s₁ using fun x : Bool × Fin 2 ↦
    exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame x.1 x.2)
  obtain ⟨M₂, hM₂, s₂⟩ := exists_lowActual_symbols K y₀ D δ hκ hC.periodic_quotient
  have hle (i : Bool) (j : Fin 2) : M₁ (i, j) ≤ ∑ x, M₁ x :=
    Finset.single_le_sum (fun x _ ↦ hM₁ x) (Finset.mem_univ _)
  have hsum : 0 ≤ ∑ x, M₁ x := Finset.sum_nonneg fun x _ ↦ hM₁ x
  let N₁ := M + ∑ x, M₁ x + M₂
  have hN₁ : 0 ≤ N₁ := by positivity
  have n₁ (i : Bool) (j : Fin 2) : M₁ (i, j) ≤ N₁ :=
    (hle i j).trans (by dsimp only [N₁]; linarith only [hM, hM₂])
  have n₂ : M₂ ≤ N₁ := by dsimp only [N₁]; linarith only [hM, hsum]
  have n₃ : M ≤ N₁ := by dsimp only [N₁]; linarith only [hsum, hM₂]
  obtain ⟨F, hF₀, hF⟩ := exists_lowActual_forcing_le hK hy₀ hN₁
  obtain ⟨A₁, hA₁, a₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hN₁
    (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, a₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hN₁
    (by norm_num) (by norm_num)
  obtain ⟨A₃, hA₃, a₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := -1) (r' := 0) hN₁
    (by norm_num) (by norm_num)
  obtain ⟨A₄, hA₄, a₄⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := -1) (r' := -1) hN₁
    (by norm_num) (by norm_num)
  refine ⟨(A₁ * B + A₂ * B) + (A₃ + A₄) + F * C₀, by positivity,
    fun {ε a₀ R A A' b H θ U V U' V' e₁ e₂} hε₁ hA h hS i ↦ ?_⟩
  have hε : 0 ≤ ε := hS.small₁.nonneg
  have hq₁ := (s₁ (i, 0) hA).2.2.1.mono (n₁ i 0)
  have hr₁ := (s₁ (i, 0) hA).2.2.2.2.1.mono (n₁ i 0)
  have hq₂ := (s₁ (i, 1) hA).2.2.2.1.mono (n₁ i 1)
  have hr₂ := (s₁ (i, 1) hA).2.2.2.2.2.mono (n₁ i 1)
  have hπ := (s₂ hA).2.2.1.mono n₂
  have b₁ : 0 ≤ A₁ * B + A₂ * B := by positivity
  have b₂ : 0 ≤ F * C₀ := by positivity
  have b₃ : 0 ≤ A₃ + A₄ := by positivity
  refine ⟨((a₁ hq₁ hS.bound₁).add (a₂ hq₂ hS.bound₂)).mono (by linarith only [b₂, b₃]),
    ((a₃ hq₁ hS.small₁).add (a₄ hq₂ hS.small₂)).mono ?_, ?_⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [b₁, b₂]) hε
  · obtain ⟨-, -, he⟩ := heq hε₁ hA h hS
    have he' : VanishCloseLowActualEquations K y₀ N₁ (C₀ * ε) (vanishCloseLowActualDrift b)
        (vanishCloseLowActualSquare A) (cf H θ) U V U' V' e₁ e₂ :=
      { he with
        drift := he.drift.mono n₃
        square := he.square.mono n₃
        coefficient_le := fun i t ↦ (he.coefficient_le i t).trans n₃ }
    have hs : ‖((lowSheetSign i : ℝ) : ℂ)‖ ≤ 1 := by cases i <;> simp [lowSheetSign]
    refine (hF hs he' hπ hq₁ hq₂ hr₁ hr₂).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b₁, b₃]) hε

end Estimates

end NLW
