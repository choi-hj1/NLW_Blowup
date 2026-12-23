module

public import NLW.Acoustic.VanishCloseLowActualCurrentSmall
public import NLW.Scalar.WeylLpExtraction

import NLW.Acoustic.VanishCloseLowActualCurrentPolar
import NLW.Acoustic.VanishCloseLowActualCycle
import NLW.Acoustic.VanishCloseLowActualFormZero
import NLW.Acoustic.VanishCloseLowActualFree
import NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limit of the current of the displacements

Section 8.5 and step 4 of the proof of Lemma 8.11. Let the pairings of the polarizations of `⟨ξ⟩ ŵ`
and of a velocity `v` in the frozen metric converge to measures `μ_j`. Then the imaginary part of
the pairing of `v` with the position component `Op(λ) w`, tested in the low window, converges to the
integral of `⟨d, B d⟩ ^ (1 / 2)` against `(μ₃ - μ₀ - μ₁) / 2`.

* `tendsto_lowActual_current_pairing`: the convergence.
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
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {outer c' D' κ D N : ℝ} {K : Set Space} {y₀ : Space} {A : ℕ → ℝ → Space → Mat}
  {H : ℕ → ℝ → ℝ} {w : ℕ → CT → ℂ} {v : ℕ → FT → ℂ} {ε : ℕ → ℝ} {Bf : Metric₃}
  {phase : ℕ → ℝ → WeylPhaseAmbient}

private theorem polarization_facts {u v : FT → ℂ} {N ε : ℝ} (hu : Le 0 u N) (hu₁ : Le (-1) u ε)
    (hv : Le 0 v N) (hv₁ : Le (-1) v ε) (j : Fin 4) :
    Le 0 (weylLpPolarization u v j) (N + N) ∧ Le (-1) (weylLpPolarization u v j) (ε + ε) := by
  have hI : ∀ x : FT, v x ≠ 0 → ‖-Complex.I‖ ≤ 1 := fun _ _ ↦ by rw [norm_neg, Complex.norm_I]
  have h₁ {C : ℝ} (hC : 0 ≤ C) : 1 * C = C := one_mul C
  have hN := hu.nonneg
  have hε := hu₁.nonneg
  fin_cases j
  · exact ⟨hu.mono (le_add_of_nonneg_right hN), hu₁.mono (le_add_of_nonneg_right hε)⟩
  · exact ⟨hv.mono (le_add_of_nonneg_right hN), hv₁.mono (le_add_of_nonneg_right hε)⟩
  · exact ⟨hu.add hv, hu₁.add hv₁⟩
  · exact ⟨(hu.add (hv.mul (c := fun _ ↦ -Complex.I) measurable_const zero_le_one hI)).mono
        (by rw [one_mul]),
      (hu₁.add (hv₁.mul (c := fun _ ↦ -Complex.I) measurable_const zero_le_one hI)).mono
        (by rw [one_mul])⟩

/-- Step 4 of the proof of Lemma 8.11. Let the displacements `w k` be as in
`tendsto_lowActual_position_pairing`, and let `v k` be fields which vanish for nonpositive times,
are bounded in `L²` and tend to zero in the weight of order minus one. Let the pairings of the
first, second and fourth polarization of `⟨ξ⟩ ŵ` and `v` in the frozen metric converge to `μ 0`, `μ
1`, `μ 3`. Then the imaginary parts of the pairings of `v` with the position component converge. -/
theorem tendsto_lowActual_current_pairing (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ)
    (hAK : ∀ k, VanishCloseLowActualField K y₀ D (A k))
    (hellA : ∀ k t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ)
    (hA : VanishCloseLowActualMetric outer c' D' Bf phase A) (hc' : 0 < c') (hBf : ContDiff ℝ 6 Bf)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bf (q, y) v⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus) (hpm : ∀ k, Measurable (phase k))
    (hH : ∀ k t, 0 < H k t) (hHm : ∀ k, Measurable (H k)) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (hwc : ∀ k, HasCompactSupport (w k)) (hw₀ : ∀ k, ∀ x ∈ tsupport (w k), 0 < x.1)
    (hN : ∀ k, Le 1 (𝓟 (w k)) N) (hwε : ∀ k, Le 0 (𝓟 (w k)) (ε k)) (hε : Tendsto ε atTop (𝓝 0))
    (hvb : ∀ k, VanishCloseLowActualBounded (v k)) (hv₀ : ∀ k, ∀ t ≤ 0, ∀ ξ, v k (t, ξ) = 0)
    (hvN : ∀ k, Le 0 (v k) N) (hvε : ∀ k, Le (-1) (v k) (ε k))
    {μ : Fin 4 → Measure (Carrier outer)} [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j : Fin 4, j ≠ 2 → ∀ g : WeylTestAmbient → ℝ, ContDiff ℝ ∞ g →
      Tendsto (vanishCloseLowSlowPairing hO Bf phase H (fun k ↦ weylLpPolarization
        (rowsBracketField (w k)) (vanishCloseLowTwoPi (v k)) j) g) atTop
          (𝓝 (∫ x : Carrier outer, g x ∂μ j)))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    let I := fun j ↦ ∫ x : Carrier outer, vanishCloseLowTest f x *
      √⟪x.val.2.2.1, Bf (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ j
    Tendsto (fun k ↦ (⟪Op y₀ (vanishCloseLowAngleSymbol hO (fun x ↦ f x.2) (phase k) (A k) (H k)
      fun _ ↦ 0) (v k), vanishCloseLowActualPosition y₀ (A k) (w k)⟫ₗ).im) atTop
        (𝓝 ((I 3 - I 0 - I 1) / 2)) := by
  intro I
  have hN₀ : 0 ≤ N := (hN 0).nonneg
  obtain ⟨F, hF⟩ : ∃ F : ℝ, ∀ x, |f x| ≤ F := hf.continuous.bounded_above_of_compact_support hfc
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  let z (k : ℕ) : FT → ℂ := vanishCloseLowActualBracket (w k)
  have hz₀ (k : ℕ) (t : ℝ) (ht : t ≤ 0) (ξ : Space) : z k (t, ξ) = 0 := by
    change _ * 𝓟 (w k) (t, ξ) = 0
    rw [physicalCarrierAngularProfile_eq_zero (fun y ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ (hw₀ k _ hm).not_ge ht) ξ, mul_zero]
  have hz (k : ℕ) := lowActual_bracket_le (hw k) (hwc k) (hN k) (hwε k)
  -- the polarizations
  let P (j : Fin 4) (k : ℕ) : FT → ℂ := weylLpPolarization (z k) (v k) j
  have hP (j : Fin 4) (k : ℕ) :=
    polarization_facts (hz k).2.1 (hz k).2.2 (hvN k) (hvε k) j
  have hPfree (j : Fin 4) : free_of_bounded_frequencies MFT (P j) :=
    free_of_vanishCloseLowActualLe (fun k ↦ (hP j k).1) (fun k ↦ (hP j k).2)
      (by simpa only [add_zero] using hε.add hε)
  have hP₀ (j : Fin 4) (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : P j k (t, ξ) = 0 := by
    have h₁ := hz₀ k t ht.le ξ
    have h₂ := hv₀ k t ht.le ξ
    fin_cases j
    · exact h₁
    · exact h₂
    · exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)
    · change z k (t, ξ) + -Complex.I * v k (t, ξ) = 0
      rw [h₁, h₂, mul_zero, add_zero]
  -- the pairings as quadratic forms
  let a (f : Ray → ℝ) (k : ℕ) : Sym :=
    vanishCloseLowAngleSymbol hO (fun x ↦ f x.2) (phase k) (A k) (H k) fun _ ↦ 0
  have har (f : Ray → ℝ) (k : ℕ) (t : ℝ) (y ξ : Space) : conj (a f k t y ξ) = a f k t y ξ :=
    Complex.conj_ofReal _
  have hform {f : Ray → ℝ} (hf : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2) (j : Fin 4) :
      Tendsto (fun k ↦ vanishCloseLowSlowPairing hO Bf phase H (fun k ↦ weylLpPolarization
        (rowsBracketField (w k)) (vanishCloseLowTwoPi (v k)) j) (vanishCloseLowTest f) k -
          (⟪Op y₀ (a f k) (P j k), P j k⟫ₗ).re) atTop (𝓝 0) := by
    have h₁ : (fun k ↦ weylLpPolarization (rowsBracketField (w k)) (vanishCloseLowTwoPi (v k)) j) =
        fun k ↦ vanishCloseLowTwoPi (P j k) := funext fun k ↦ by
      rw [← vanishCloseLowTwoPi_bracket, weylLpPolarization_vanishCloseLowTwoPi]
    rw [h₁]
    exact tendsto_vanishCloseLowAngle_form (ho := hO) (Θ := fun _ _ ↦ 0)
      (θ := fun _ _ ↦ Circle.exp 0) hK hy₀ hKo hκ hAK hellA hA hc' hBf hEll hph hpm hH hHm
      (fun _ ↦ measurable_const) (fun _ _ ↦ rfl) hf (fun k t ↦ max 1 (Real.log (1 / H k t))) (hP₀ j)
      (hPfree j) fun k ↦ (hP j k).1
  have hangle {f : Ray → ℝ} (hf : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k, VanishCloseLowActualSymbol K y₀ 0 M (a f k) := by
    obtain ⟨M, hM, h⟩ := exists_vanishCloseLowAngle_symbol hO hK hy₀ hKo D hκ hf
    exact ⟨M, hM, fun k ↦ h (hAK k) (hellA k) (hH k) (hHm k) measurable_const (hpm k) (hph k)⟩
  have hf₀ := vanishCloseLowAngleFunction_const hf hfs
  obtain ⟨M, hM, ha⟩ := hangle hf₀
  obtain ⟨C, hC, hratio⟩ := exists_lowActual_velocity_ratio_le (D := D) hK hy₀ hκ hM
  have h₂ : Tendsto (fun k ↦ C * (ε k * N)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hε.mul_const N).const_mul C
  obtain ⟨M₁, hM₁, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₂, hM₂, -, hj⟩ := exists_lowActual_bracket_symbols K y₀
  let q (k : ℕ) : Sym := vanishCloseLowActualRatio (A k)
  have hq (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (M₁ * M₂)) (q k) := by
    have h := (hroot (hAK k) (hellA k)).mul hj
    rwa [add_neg_cancel] at h
  let s (k : ℕ) : Sym := fun t y ξ ↦ q k t y ξ * a f k t y ξ
  have hs (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (2 ^ 14 * (M₁ * M₂) * M)) (s k) := by
    have h := (hq k).mul (ha k)
    rwa [add_zero] at h
  -- the bound for each `e`
  let S : ℝ := (μ 3).real univ + (μ 0).real univ + (μ 1).real univ
  have hS : 0 ≤ S := by positivity
  let C₀ : ℝ := 4 + (2 * ((F * 3 + 1) * N) + 1) * N + F * S
  have hC₀ : 0 < C₀ := by positivity
  let T (k : ℕ) := (⟪Op y₀ (a f k) (v k), vanishCloseLowActualPosition y₀ (A k) (w k)⟫ₗ).im
  have hmain (e : ℝ) (he : 0 < e) : ∀ᶠ k in atTop, |T k - (I 3 - I 0 - I 1) / 2| ≤ C₀ * e := by
    obtain ⟨G, hG, hGe, -⟩ := ((continuous_vanishCloseLowRayQuad
      hBf.continuous).sqrt).exists_contDiff_approx ⊤ (ε := fun _ ↦ e) continuous_const fun _ ↦ he
    have hGe' (x : Ray) : |G x - √(vanishCloseLowRayQuad Bf x)| ≤ e := by
      rw [← Real.dist_eq]
      exact (hGe x).le
    have hfG : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2 * G x.2 :=
      vanishCloseLowAngleFunction_const (hf.mul hG) ((tsupport_mul_subset_left).trans hfs)
    obtain ⟨M', hM', hb⟩ := hangle (f := fun x ↦ f x * G x) hfG
    let b (k : ℕ) : Sym := a (fun x ↦ f x * G x) k
    have hd (k : ℕ) := (hs k).add ((hb k).const_mul (c := fun _ ↦ -1) measurable_const
      (D := 1) fun _ ↦ by simp)
    have h₃ := eventually_lowActual_op_le hK hy₀ hd (η := F * (3 * e) + e) (Λ := e⁻¹ + 1)
      (by positivity) ((eventually_lowActual_length_small (ho := hO) (H := H) hc' hκ hellA hEll hph hA
        hF he hGe').mono fun k hk t ht y ξ hξ ↦ (hk t ht y ξ hξ).trans (le_add_of_nonneg_right he.le))
      hvb hv₀ hvN hvε hε he
    have h₄ (j : Fin 4) := (tendsto_zero_iff_norm_tendsto_zero.1
      (hform (f := fun x ↦ f x * G x) hfG j)).eventually_le_const he
    have h₅ (j : Fin 4) (hj : j ≠ 2) := (tendsto_iff_norm_sub_tendsto_zero.1
      (hμ j hj _ (contDiff_vanishCloseLowTest (hf.mul hG)))).eventually_le_const he
    have h₆ (j : Fin 4) := abs_integral_vanishCloseLowTest_length_le hf hG hBf.continuous hF hGe' (μ j)
    obtain ⟨C₂, -, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
      (hs 0).nonneg (by norm_num) (by norm_num)
    obtain ⟨C₃, -, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
      (by norm_num) (by norm_num)
    have hz' (k : ℕ) : Le (-0) (z k) N := by rw [neg_zero]; exact (hz k).2.1
    have hsplit (k : ℕ) : ⟪Op y₀ (fun t y ξ ↦ s k t y ξ + -1 * b k t y ξ) (v k), z k⟫ₗ =
        ⟪Op y₀ (s k) (v k), z k⟫ₗ - ⟪Op y₀ (b k) (v k), z k⟫ₗ := by
      rw [← vanishCloseLowActualInner_sub_left (hop (hs k) (hvN k)) (hop' (hb k) (hvN k)) (hz' k)]
      refine congrArg (⟪·, z k⟫ₗ) (funext fun x ↦ ?_)
      have h₇ := vanishCloseLowActualOp_amp_add (hs k) ((hb k).const_mul (c := fun _ ↦ -1)
        measurable_const (D := 1) fun _ ↦ by simp) hK hy₀ (by norm_num) (by norm_num) (hvb k) x
      have h₈ := vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ -1) (b k) (v k) x
      refine (h₇.trans (congrArg (Op y₀ (s k) (v k) x + ·) h₈)).trans ?_
      change Op y₀ (s k) (v k) x + -1 * Op y₀ (b k) (v k) x =
        Op y₀ (s k) (v k) x - Op y₀ (b k) (v k) x
      ring
    filter_upwards [h₂.eventually_le_const he, h₃, h₄ 0, h₄ 1, h₄ 3, h₅ 0 (by decide),
      h₅ 1 (by decide), h₅ 3 (by decide)] with k e₂ e₃ u₀ u₁ u₃ v₀ v₁ v₃
    have r₂ := (Complex.abs_im_le_norm _).trans ((hratio (hAK k) (hellA k) (hw k) (hwc k) (hN k)
      (hwε k) (ha k) (hvb k) (hvN k) (hvε k)).trans e₂)
    have r₃ := (Complex.abs_im_le_norm _).trans (norm_vanishCloseLowActualInner_le e₃ (hz' k))
    have hpol := two_mul_im_vanishCloseLowActualInner hK hy₀ (hb k) (har (fun x ↦ f x * G x) k) (hz k).1 (hvb k)
      (hz k).2.1 (hvN k)
    change |(⟪Op y₀ (fun t y ξ ↦ s k t y ξ + -1 * b k t y ξ) (v k), z k⟫ₗ).im| ≤ _ at r₃
    rw [hsplit, Complex.sub_im] at r₃
    rw [Complex.sub_im] at r₂
    change |T k - (⟪Op y₀ (s k) (v k), z k⟫ₗ).im| ≤ e at r₂
    rw [Real.norm_eq_abs] at u₀ u₁ u₃ v₀ v₁ v₃
    change 2 * (⟪Op y₀ (b k) (v k), z k⟫ₗ).im = (⟪Op y₀ (b k) (P 3 k), P 3 k⟫ₗ).re -
      (⟪Op y₀ (b k) (P 0 k), P 0 k⟫ₗ).re - (⟪Op y₀ (b k) (P 1 k), P 1 k⟫ₗ).re at hpol
    have w₀ := h₆ 0
    have w₁ := h₆ 1
    have w₃ := h₆ 3
    have r₇ : (2 * ((F * (3 * e) + e) * N) + e) * N = (2 * ((F * 3 + 1) * N) + 1) * N * e := by ring
    rw [r₇] at r₃
    have hC : C₀ * e = 4 * e + (2 * ((F * 3 + 1) * N) + 1) * N * e +
        (F * e * (μ 3).real univ + F * e * (μ 0).real univ + F * e * (μ 1).real univ) := by
      dsimp only [C₀, S]
      ring
    have p₀ : 0 ≤ F * e * (μ 0).real univ := by positivity
    have p₁ : 0 ≤ F * e * (μ 1).real univ := by positivity
    have p₃ : 0 ≤ F * e * (μ 3).real univ := by positivity
    rw [hC]
    -- each of the three polarizations contributes a sum of three errors
    let Q (j : Fin 4) := (⟪Op y₀ (b k) (P j k), P j k⟫ₗ).re
    have hQ {j : Fin 4} {A₁ A₂ : ℝ} (h₁ : |A₁ - Q j| ≤ e) (h₂ : |A₁ - A₂| ≤ e)
        (h₃ : |A₂ - I j| ≤ F * e * (μ j).real univ) :
        |Q j - I j| ≤ 2 * e + F * e * (μ j).real univ := by
      rw [abs_le] at h₁ h₂ h₃ ⊢
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    have q₀ := abs_le.1 (hQ (j := 0) u₀ v₀ w₀)
    have q₁ := abs_le.1 (hQ (j := 1) u₁ v₁ w₁)
    have q₃ := abs_le.1 (hQ (j := 3) u₃ v₃ w₃)
    have hpol' : 2 * (⟪Op y₀ (b k) (v k), z k⟫ₗ).im = Q 3 - Q 0 - Q 1 := hpol
    rw [abs_le] at r₂ r₃ ⊢
    constructor <;>
      linarith only [r₂.1, r₂.2, r₃.1, r₃.2, q₀.1, q₀.2, q₁.1, q₁.2, q₃.1, q₃.2, hpol', p₀, p₁, p₃]
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  filter_upwards [hmain (η / (2 * C₀)) (by positivity)] with k hk
  rw [Real.dist_eq]
  refine hk.trans_lt ?_
  rw [show C₀ * (η / (2 * C₀)) = η / 2 by field_simp]
  exact half_lt_self hη

end NLW
