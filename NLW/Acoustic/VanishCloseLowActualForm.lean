module

public import NLW.Acoustic.VanishCloseLowActualFast
public import NLW.Acoustic.VanishCloseLowActualQuadratic
public import NLW.Acoustic.VanishCloseLowActualSlot
public import NLW.Acoustic.VanishCloseLowActualEntries

import all NLW.Acoustic.VanishCloseLowActualForcing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic forms with the symbol of a test of the fast angle

(8.8) and Lemma 8.11. The symbol of a test of the fast angle at the metric of the member has order
zero with bounds which depend on the class only. The pairing of the extraction differs from the real
part of the quadratic form of its operator by a sequence which tends to zero. The forms of the four
polarizations with the combinations of the entries of a matrix of symbols add up to the form of the
matrix.

* `vanishCloseLowAngleSymbol`, `exists_vanishCloseLowAngle_symbol`: the symbol.
* `tendsto_vanishCloseLowAngle_form`: the pairing as a quadratic form.
* `sum_lowActual_gram_polarization`: the four polarizations.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

/-- The symbol of a test of the fast angle at the metric `A` of the member. -/
@[expose] def vanishCloseLowAngleSymbol {outer : ℝ} (ho : 0 < outer) (f : ℝ × Ray → ℝ)
    (phase : ℝ → WeylPhaseAmbient) (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) : Sym :=
  fun t y η ↦ vanishCloseLowAngleProfile ho f ((Θ t, phase t), y, (J η)⁻¹ • η,
    H t * vanishCloseLowActualRoot (A t y) η)

section Symbol

variable {outer κ : ℝ} {ho : 0 < outer} {f : ℝ × Ray → ℝ} {K : Set Space} {y₀ : Space}

/-- The symbols have order zero, with a bound for all metrics of the class, all phases in the torus
and all angles. -/
theorem exists_vanishCloseLowAngle_symbol (ho : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (D : ℝ) (hκ : 0 < κ)
    (hf : VanishCloseLowAngleFunction f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {phase : ℝ → WeylPhaseAmbient} {A : ℝ → Space → Mat} {H Θ : ℝ → ℝ},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      (∀ t, 0 < H t) → Measurable H → Measurable Θ → Measurable phase →
      (∀ t, phase t ∈ weylPhaseTorus) →
      VanishCloseLowActualSymbol K y₀ 0 C (vanishCloseLowAngleSymbol ho f phase A H Θ) := by
  obtain ⟨hF, hFK, hFΛ⟩ := vanishCloseLowAngleProfile_spec ho hf
  obtain ⟨C, hC, h⟩ := exists_lowActual_slot_symbol hK hy₀ D (1 / 8) hκ
    (T := Icc (-Real.pi) Real.pi ×ˢ weylPhaseTorus) (isCompact_Icc.prod isCompact_weylPhaseTorus)
    hF (fun x hx ↦ hFK x fun h ↦ hx (hKo h)) hFΛ
  refine ⟨C, hC, fun {phase A H Θ} hA hell hH hHm hΘ hpm hp ↦ ?_⟩
  let w (t : ℝ) : ℝ × WeylPhaseAmbient := (Complex.arg (Circle.exp (Θ t)), phase t)
  have hexp : Continuous fun a : ℝ ↦ (Circle.exp a : ℂ) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  have hw : Measurable w :=
    (Complex.measurable_arg.comp (hexp.measurable.comp hΘ)).prodMk hpm
  have h₁ := h (A := A) (H := H) (φ := w) hA hell hH hHm hw fun t ↦
    ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hp t⟩
  have he : vanishCloseLowAngleSymbol ho f phase A H Θ = fun t y η ↦
      vanishCloseLowAngleProfile ho f (w t, y, (J η)⁻¹ • η,
        H t * vanishCloseLowActualRoot (A t y) η) := by
    funext t y η
    have h := hf.eq_of_exp (a := Complex.arg (Circle.exp (Θ t))) (b := Θ t)
      (Circle.exp_arg _) (vanishCloseLowRayPoint (phase t) y ((J η)⁻¹ • η)
        ((2 * Real.pi)⁻¹ * (H t * vanishCloseLowActualRoot (A t y) η)))
    simp only [vanishCloseLowAngleSymbol, vanishCloseLowAngleProfile, w, h]
  rw [he]
  exact h₁

/-- The symbol vanishes at the exterior point. -/
theorem vanishCloseLowAngleSymbol_exterior (hf : VanishCloseLowAngleFunction f)
    (hy : y₀ ∉ closedBall (0 : Space) (outer + 1)) (phase : ℝ → WeylPhaseAmbient)
    (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) (t : ℝ) (η : Space) :
    vanishCloseLowAngleSymbol ho f phase A H Θ t y₀ η = 0 :=
  (vanishCloseLowAngleProfile_spec ho hf).2.1 _ hy

end Symbol

section Form

variable {outer c D κ D' M : ℝ} {ho : 0 < outer} {f : ℝ × Ray → ℝ} {K : Set Space} {y₀ : Space}
  {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {A : ℕ → ℝ → Space → Mat} {H Θ : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → Circle}

/-- (8.8) and Lemma 8.11. For forward fields which are bounded in `L²` and escape bounded
frequencies, the pairing of the extraction with a test of the fast angle is, up to a sequence which
tends to zero, the real part of the quadratic form of the operator with the symbol of the test at
the metric of the member. -/
theorem tendsto_vanishCloseLowAngle_form (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ)
    (hAK : ∀ k, VanishCloseLowActualField K y₀ D' (A k))
    (hellA : ∀ k t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ)
    (hA : VanishCloseLowActualMetric outer c D B phase A) (hc : 0 < c) (hB : ContDiff ℝ 6 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hp : ∀ k t, phase k t ∈ weylPhaseTorus) (hpm : ∀ k, Measurable (phase k))
    (hH : ∀ k t, 0 < H k t) (hHm : ∀ k, Measurable (H k)) (hΘm : ∀ k, Measurable (Θ k))
    (hθ : ∀ k t, θ k t = Circle.exp (Θ k t)) (hf : VanishCloseLowAngleFunction f) (N : ℕ → ℝ → ℝ)
    {u : ℕ → FT → ℂ} (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0)
    (hu : free_of_bounded_frequencies MFT u) (huM : ∀ k, Le 0 (u k) M) :
    Tendsto (fun k ↦ evaluatedFastWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseLowAngleTest f) (θ k)
        (phase k) (H k) (N k) (vanishCloseLowTwoPi (u k)) -
      (⟪Op y₀ (vanishCloseLowAngleSymbol ho f (phase k) (A k) (H k) (Θ k)) (u k), u k⟫ₗ).re)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hsym⟩ := exists_vanishCloseLowAngle_symbol ho hK hy₀ hKo D' hκ hf
  obtain ⟨C', -, hfam⟩ := exists_lowActual_family hK hy₀ (j := 0) hC
  refine (tendsto_vanishCloseLowAngle_sub (ho := ho) hA hc hB hEll hp hpm hH hHm hΘm hθ hf N
    (fun k ↦ (huM k).measurable) hu₀ hu).congr fun k ↦ ?_
  have hs := hsym (hAK k) (hellA k) (hH k) (hHm k) (hΘm k) (hpm k) (hp k)
  have h := integral_midpoint_eq_vanishCloseLowActualInner (hfam _ hs) (huM k) (huM k)
  have he : (fun t ↦ vanishCloseLowActualAmp y₀
      (vanishCloseLowAngleSymbol ho f (phase k) (A k) (H k) (Θ k) t)) =
        fun t ↦ highSignedShiftAmplitude 0
          (vanishCloseLowAngleSymbol ho f (phase k) (A k) (H k) (Θ k) t) := by
    funext t
    have h₀ : vanishCloseLowAngleSymbol ho f (phase k) (A k) (H k) (Θ k) t y₀ = 0 :=
      funext fun η ↦ vanishCloseLowAngleSymbol_exterior hf (fun h ↦ hy₀ (hKo h)) _ _ _ _ _ _
    rw [vanishCloseLowActualAmp, h₀]
    simp only [Pi.zero_apply, sub_zero]
  rw [he] at h
  rw [vanishCloseLowActualSymbolOp, he, ← h]
  rfl

end Form

section Polarization

variable {K : Set Space} {y₀ : Space} {M N : ℝ} {s : Bool → Bool → Sym} {Y : Bool → FT → ℂ}

private theorem polarization_bounded (hYb : ∀ i, VanishCloseLowActualBounded (Y i))
    (hY : ∀ i, Le 0 (Y i) N) (j : Fin 4) :
    VanishCloseLowActualBounded (weylLpPolarization (Y true) (Y false) j) ∧
      ∃ N', Le 0 (weylLpPolarization (Y true) (Y false) j) N' := by
  have hc : Measurable fun _ : ℝ ↦ -Complex.I := measurable_const
  fin_cases j
  · exact ⟨hYb true, N, hY true⟩
  · exact ⟨hYb false, N, hY false⟩
  · exact ⟨(hYb true).add (hYb false), _, (hY true).add (hY false)⟩
  · refine ⟨(hYb true).add ((hYb false).smul hc), _, (hY true).add ((hY false).mul (D := 1)
      (c := fun _ ↦ -Complex.I) measurable_const zero_le_one fun _ _ ↦ ?_)⟩
    simp

/-- Lemma 8.11. The forms of the four polarizations with the entries of a matrix of symbols add up
to the form of the matrix in the two fields. -/
theorem sum_lowActual_gram_polarization (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hs : ∀ i j, VanishCloseLowActualSymbol K y₀ 0 M (s i j))
    (hYb : ∀ i, VanishCloseLowActualBounded (Y i)) (hY : ∀ i, Le 0 (Y i) N) {q : Fin 4 → Sym}
    (hq : ∀ j t y ξ, q j t y ξ = (if j = 0 then 1 else 0) * s true true t y ξ +
      (if j = 1 then 1 else 0) * s false false t y ξ + vanishCloseLowCross j * s true false t y ξ +
        conj (vanishCloseLowCross j) * s false true t y ξ) :
    ∑ j, ⟪Op y₀ (q j) (weylLpPolarization (Y true) (Y false) j),
        weylLpPolarization (Y true) (Y false) j⟫ₗ = ∑ i, ∑ j, ⟪Op y₀ (s i j) (Y i), Y j⟫ₗ := by
  let P := weylLpPolarization (Y true) (Y false)
  have hM : 0 ≤ M := (hs true true).nonneg
  obtain ⟨C₀, hC₀, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  have hterm (j : Fin 4) : ⟪Op y₀ (q j) (P j), P j⟫ₗ =
      (if j = 0 then 1 else 0) * ⟪Op y₀ (s true true) (P j), P j⟫ₗ +
      (if j = 1 then 1 else 0) * ⟪Op y₀ (s false false) (P j), P j⟫ₗ +
      vanishCloseLowCross j * ⟪Op y₀ (s true false) (P j), P j⟫ₗ +
      conj (vanishCloseLowCross j) * ⟪Op y₀ (s false true) (P j), P j⟫ₗ := by
    obtain ⟨hPb, N', hP⟩ := polarization_bounded hYb hY j
    have hsm (a : ℂ) (i i' : Bool) :
        VanishCloseLowActualSymbol K y₀ 0 (‖a‖ * M) fun t y ξ ↦ a * s i i' t y ξ :=
      (hs i i').const_mul (c := fun _ ↦ a) measurable_const fun _ ↦ le_rfl
    have h0 : |(0 : ℝ)| ≤ 8 := by norm_num
    have hqe : q j = fun t y ξ ↦ (if j = 0 then 1 else 0) * s true true t y ξ +
      (if j = 1 then 1 else 0) * s false false t y ξ + vanishCloseLowCross j * s true false t y ξ +
        conj (vanishCloseLowCross j) * s false true t y ξ := by
      funext t y ξ
      exact hq j t y ξ
    have hOp (x : FT) : Op y₀ (q j) (P j) x =
        (if j = 0 then 1 else 0) * Op y₀ (s true true) (P j) x +
        (if j = 1 then 1 else 0) * Op y₀ (s false false) (P j) x +
        vanishCloseLowCross j * Op y₀ (s true false) (P j) x +
        conj (vanishCloseLowCross j) * Op y₀ (s false true) (P j) x := by
      rw [hqe, op_amp_add (((hsm _ true true).add (hsm _ false false)).add (hsm _ true false))
        (hsm _ false true) hK hy₀ h0 h0 hPb, op_amp_add ((hsm _ true true).add (hsm _ false false))
        (hsm _ true false) hK hy₀ h0 h0 hPb, op_amp_add (hsm _ true true) (hsm _ false false) hK hy₀
        h0 h0 hPb, op_amp_smul (fun _ ↦ _), op_amp_smul (fun _ ↦ _), op_amp_smul (fun _ ↦ _),
        op_amp_smul (fun _ ↦ _)]
    have hi (i i' : Bool) : Integrable (fun x ↦ Op y₀ (s i i') (P j) x * conj (P j x))
        (Measure.prod (volume : Measure ℝ) volume) :=
      integrable_vanishCloseLowActualInner (hop (hs i i') hP) (by rwa [neg_zero])
    have e₁ := integral_add ((((hi true true).const_mul (if j = 0 then 1 else 0)).add
      ((hi false false).const_mul (if j = 1 then 1 else 0))).add
        ((hi true false).const_mul (vanishCloseLowCross j)))
          ((hi false true).const_mul (conj (vanishCloseLowCross j)))
    have e₂ := integral_add (((hi true true).const_mul (if j = 0 then 1 else 0)).add
      ((hi false false).const_mul (if j = 1 then 1 else 0)))
        ((hi true false).const_mul (vanishCloseLowCross j))
    have e₃ := integral_add ((hi true true).const_mul (if j = 0 then 1 else 0))
      ((hi false false).const_mul (if j = 1 then 1 else 0))
    simp only [Pi.add_apply] at e₁ e₂
    have he : ⟪Op y₀ (q j) (P j), P j⟫ₗ = ∫ x,
        ((if j = 0 then 1 else 0) * (Op y₀ (s true true) (P j) x * conj (P j x)) +
        (if j = 1 then 1 else 0) * (Op y₀ (s false false) (P j) x * conj (P j x)) +
        vanishCloseLowCross j * (Op y₀ (s true false) (P j) x * conj (P j x)) +
        conj (vanishCloseLowCross j) * (Op y₀ (s false true) (P j) x * conj (P j x)))
          ∂(Measure.prod (volume : Measure ℝ) volume) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hOp]
      ring
    rw [he, e₁, e₂, e₃, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  have h₁ := (sum_vanishCloseLowCross_inner (hs true false) hK hy₀ (hYb true) (hYb false) (hY true)
    (hY false)).1
  have h₂ := (sum_vanishCloseLowCross_inner (hs false true) hK hy₀ (hYb true) (hYb false) (hY true)
    (hY false)).2
  change ∑ j, ⟪Op y₀ (q j) (P j), P j⟫ₗ = _
  simp only [hterm, Finset.sum_add_distrib]
  rw [h₁, h₂]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fintype.sum_bool]
  change ⟪Op y₀ (s true true) (Y true), Y true⟫ₗ + ⟪Op y₀ (s false false) (Y false), Y false⟫ₗ +
    _ + _ = _
  ring

end Polarization

end NLW
