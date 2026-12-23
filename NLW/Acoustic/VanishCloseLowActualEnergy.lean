module

public import NLW.Acoustic.VanishCloseLowActualExpand
public import NLW.Acoustic.VanishCloseLowActualTotalDeriv

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy identity of a scalar row

Step 3 of the proof of Lemma 8.11. For a field with `(∂ₐ + i Op(G)) Y = F`, which vanishes outside a
compact interval of positive times, and for real symbols `q` and `G` of orders zero and one, the
pairing with `∂ₐ q + {G, q}` and twice the real part of the pairing of `Op(q) F` with `Y` cancel up
to the product of `‖⟨ξ⟩⁻¹ Y‖` and `‖Y‖`.

* `exists_lowActual_energy_le`: the energy identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {K : Set Space} {y₀ : Space}

private theorem inner_smul_left (c : ℂ) (u v : FT → ℂ) : ⟪fun x ↦ c * u x, v⟫ₗ = c * ⟪u, v⟫ₗ := by
  simp only [vanishCloseLowActualInner, mul_assoc]
  exact integral_const_mul _ _

private theorem inner_smul_right (c : ℂ) (u v : FT → ℂ) :
    ⟪u, fun x ↦ c * v x⟫ₗ = conj c * ⟪u, v⟫ₗ := by
  rw [← conj_vanishCloseLowActualInner, inner_smul_left, map_mul, conj_vanishCloseLowActualInner]

/-- The energy identity of a scalar row with a real generator. The norms `Le 1 Y a` and `Le 0 F b` only
have to be finite. -/
theorem exists_lowActual_energy_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q q' G : Sym} {Y F : FT → ℂ} {N ε a b a₀ R : ℝ},
      VanishCloseLowActualJet K y₀ 0 M q → VanishCloseLowActualSymbol K y₀ 0 M q' →
      VanishCloseLowActualJet K y₀ 1 M G → (∀ t y ξ, conj (q t y ξ) = q t y ξ) →
      (∀ t y ξ, conj (G t y ξ) = G t y ξ) → (∀ ξ, ContDiff ℝ 1 fun p : ℝ × Space ↦ q p.1 p.2 ξ) →
      (∀ t > 0, ∀ y ξ, HasDerivAt (fun r ↦ q r y ξ) (q' t y ξ) t) →
      (∀ t ξ, HasDerivAt (fun r ↦ Y (r, ξ)) (-Complex.I * Op y₀ G Y (t, ξ) + F (t, ξ)) t) →
      0 < a₀ → (∀ t, t ≤ a₀ ∨ R ≤ t → ∀ ξ, Y (t, ξ) = 0) →
      VanishCloseLowActualDecay Y → VanishCloseLowActualBounded F → Le 1 Y a → Le 0 F b →
      Le 0 Y N → Le (-1) Y ε →
      ‖⟪Op y₀ q' Y, Y⟫ₗ + ⟪Op y₀ (vanishCloseLowActualPoisson G q) Y, Y⟫ₗ + ⟪Op y₀ q F, Y⟫ₗ +
        conj ⟪Op y₀ q F, Y⟫ₗ‖ ≤ C * (ε * N) := by
  obtain ⟨C, hC, hcomm⟩ := exists_lowActual_jet_commutator_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := -1) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro q q' G Y F N ε a b a₀ R hq hq' hG hqr hGr hsm hd hY ha₀ hz dY bF hY₁ hF hY₀ hYε
  obtain ⟨C₁, -, h₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₂, -, h₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 1) (r' := 1) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₃, -, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  have hP : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 17 * (M * M)) (vanishCloseLowActualPoisson G q) := by
    have h := hG.poisson hq
    rwa [show (1 : ℝ) + 0 - 1 = 0 by norm_num] at h
  obtain ⟨C₄, -, h₄⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
    hP.nonneg (by norm_num) (by norm_num)
  have lG : Le 0 (Op y₀ G Y) (C₁ * a) := h₁ hG.symbol hY₁
  have lq : Le 1 (Op y₀ q Y) (C₂ * a) := h₂ hq.symbol hY₁
  have lqG : Le 0 (Op y₀ q (Op y₀ G Y)) (C₃ * (C₁ * a)) := h₃ hq.symbol lG
  have lGq : Le 0 (Op y₀ G (Op y₀ q Y)) (C₁ * (C₂ * a)) := h₁ hG.symbol lq
  have lqF : Le 0 (Op y₀ q F) (C₃ * b) := h₃ hq.symbol hF
  have lP : Le 0 (Op y₀ (vanishCloseLowActualPoisson G q) Y) (C₄ * N) := h₄ hP hY₀
  obtain ⟨_, -, hfam⟩ := exists_lowActual_family hK hy₀ (j := 1) hM
  have bG : VanishCloseLowActualBounded (Op y₀ G Y) :=
    dY.op (hfam _ hG.symbol) (by norm_num)
  let Y' (x : FT) : ℂ := -Complex.I * Op y₀ G Y x + F x
  have hY' : Le 0 Y' (1 * (C₁ * a) + b) :=
    (lG.mul (measurable_const (a := -Complex.I)) zero_le_one fun x _ ↦ by
      rw [norm_neg, Complex.norm_I]).add hF
  have htot := hq.symbol.integral_total_deriv hq' hK hy₀ hsm hd hY hY ha₀
    (fun t ht ξ ↦ ⟨hz t ht ξ, hz t ht ξ⟩) hY₀ hY' hY₀ hY'
  -- the derivative of the first field
  have e₁ : ⟪Op y₀ q Y', Y⟫ₗ = -Complex.I * ⟪Op y₀ q (Op y₀ G Y), Y⟫ₗ + ⟪Op y₀ q F, Y⟫ₗ := by
    have h (x : FT) : Op y₀ q Y' x = -Complex.I * Op y₀ q (Op y₀ G Y) x + Op y₀ q F x := by
      rw [← op_smul y₀ q (fun _ ↦ -Complex.I) (Op y₀ G Y) x]
      exact hq.symbol.op_add hK hy₀ (by norm_num) (bG.smul (c := fun _ ↦ -Complex.I) measurable_const)
        bF x
    rw [show Op y₀ q Y' = fun x ↦ -Complex.I * Op y₀ q (Op y₀ G Y) x + Op y₀ q F x from funext h,
      vanishCloseLowActualInner_add_left (r := 0) (lqG.mul (measurable_const (a := -Complex.I))
        zero_le_one fun x _ ↦ by rw [norm_neg, Complex.norm_I]) lqF (by rwa [neg_zero]),
      inner_smul_left]
  -- the derivative of the second field
  have sq {u v : FT → ℂ} {A B : ℝ} (hu : Le 0 u A) (hv : Le 0 v B) :
      ⟪Op y₀ q u, v⟫ₗ = ⟪u, Op y₀ q v⟫ₗ := by
    have h := hq.symbol.inner_op hK hy₀ hu hv
    simp only [hqr] at h
    exact h
  have sG {u v : FT → ℂ} {A B : ℝ} (hu : Le 1 u A) (hv : Le 1 v B) :
      ⟪Op y₀ G u, v⟫ₗ = ⟪u, Op y₀ G v⟫ₗ := by
    have h := hG.symbol.inner_op_one hK hy₀ hu hv
    simp only [hGr] at h
    exact h
  have e₂ : ⟪Op y₀ q Y, Y'⟫ₗ = Complex.I * ⟪Op y₀ G (Op y₀ q Y), Y⟫ₗ + conj ⟪Op y₀ q F, Y⟫ₗ := by
    have lq₀ : Le 0 (Op y₀ q Y) (C₂ * a) := lq.of_le zero_le_one
    rw [vanishCloseLowActualInner_add_right (r := 0) lq₀ (by
        rw [neg_zero]
        exact lG.mul (measurable_const (a := -Complex.I)) zero_le_one fun x _ ↦ by
          rw [norm_neg, Complex.norm_I]) (by rwa [neg_zero]), inner_smul_right, map_neg, Complex.conj_I,
      neg_neg, sq hY₀ hF, conj_vanishCloseLowActualInner, sG lq hY₁]
  -- the commutator
  let E (x : FT) : ℂ := Op y₀ q (Op y₀ G Y) x - Op y₀ G (Op y₀ q Y) x -
    Complex.I * Op y₀ (vanishCloseLowActualPoisson G q) Y x
  have hE : Le 0 E (C * ε) := hcomm hq hG dY hYε
  have hY₀' : Le (-0) Y N := by rwa [neg_zero]
  have e₃ : ⟪E, Y⟫ₗ = ⟪Op y₀ q (Op y₀ G Y), Y⟫ₗ - ⟪Op y₀ G (Op y₀ q Y), Y⟫ₗ -
      Complex.I * ⟪Op y₀ (vanishCloseLowActualPoisson G q) Y, Y⟫ₗ := by
    rw [vanishCloseLowActualInner_sub_left (r := 0) (lqG.sub lGq)
      (lP.mul (measurable_const (a := Complex.I)) zero_le_one fun x _ ↦ Complex.norm_I.le) hY₀',
      vanishCloseLowActualInner_sub_left (r := 0) lqG lGq hY₀', inner_smul_left]
  rw [e₁, e₂] at htot
  have e₄ : ⟪Op y₀ q' Y, Y⟫ₗ + ⟪Op y₀ (vanishCloseLowActualPoisson G q) Y, Y⟫ₗ + ⟪Op y₀ q F, Y⟫ₗ +
      conj ⟪Op y₀ q F, Y⟫ₗ = Complex.I * ⟪E, Y⟫ₗ := by
    rw [e₃]
    linear_combination htot + ⟪Op y₀ (vanishCloseLowActualPoisson G q) Y, Y⟫ₗ * Complex.I_mul_I
  rw [e₄, norm_mul, Complex.norm_I, one_mul]
  exact (norm_vanishCloseLowActualInner_le hE hY₀').trans_eq (by ring)

end NLW
