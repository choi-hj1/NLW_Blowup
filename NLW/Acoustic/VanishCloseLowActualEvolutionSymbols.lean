module

public import NLW.Acoustic.VanishCloseLowActualChartSymbol
public import NLW.Acoustic.VanishCloseLowActualEvolutionFunction
public import NLW.Acoustic.VanishCloseLowActualRowEnergy

import NLW.Acoustic.VanishCloseLowActualGramLimit
import NLW.Acoustic.VanishCloseHighFaceLimitChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the energy identity and of the evolution readouts

Section 8.8, step 3 of the proof of Lemma 8.11. For a member of the sequence the symbols of the
energy identity are compared with the symbols of the tests of the four polarizations. At high
frequencies the differences are bounded by functions of the compact chart. The bounds of the symbols
are uniform over the geometries with the given constants.

* `lowEvolutionCross`: the approximate symbol off the diagonal.
* `lowActual_evolution_symbols_le`: the differences at high frequencies.
* `exists_lowActual_evolution_symbols`: the uniform bounds.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

/-- The symbol of a test of the ray state in the actual metric. -/
@[expose] def lowRaySymbol {outer : ℝ} (ho : 0 < outer) (G : Ray → ℝ) (phase : ℝ → WeylPhaseAmbient)
    (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) : Sym :=
  vanishCloseLowAngleSymbol ho (fun x : ℝ × Ray ↦ G x.2) phase A H Θ

/-- The approximate symbol off the diagonal in the evolution of `|Y_s|²`. -/
@[expose] def lowEvolutionCross {outer : ℝ} (ho : 0 < outer) (s : Bool)
    (u v : Bool → Bool → ℝ × ℝ → ℂ) (f G₂ : Ray → ℝ) (phase : ℝ → WeylPhaseAmbient)
    (A : ℝ → Space → Mat) (H Θ : ℝ → ℝ) : Sym := fun t y ξ ↦
  lowRaySymbol ho G₂ phase A H Θ t y ξ * vanishCloseLowActualEntry₂ (u s !s) A H Θ t y ξ +
    lowRaySymbol ho f phase A H Θ t y ξ * vanishCloseLowActualEntry₂ (v s !s) A H Θ t y ξ

/-- The test of the energy identity along the phase. -/
@[expose] def lowEvolutionTest {outer : ℝ} (ho : 0 < outer) (f : Ray → ℝ)
    (phase : ℝ → WeylPhaseAmbient) (A : ℝ → Space → Mat) (H : ℝ → ℝ) : Sym :=
  vanishCloseLowActualSlot (lowTestSlot (graphSourceCutoff ho (lt_add_one outer)) f)
    (fun t ↦ graphJoinChartPhase (phase t)) A H

/-- The rate of the test along the phase, which rotates with frequencies `Ω`. -/
@[expose] def lowEvolutionRate {outer : ℝ} (ho : 0 < outer) (Ω : ℝ × ℝ) (δ : ℝ) (f : Ray → ℝ)
    (phase : ℝ → WeylPhaseAmbient) (A A' : ℝ → Space → Mat) (H : ℝ → ℝ) : Sym :=
  vanishCloseLowActualSlotRate δ (torusAngularVelocity Ω)
    (lowTestSlot (graphSourceCutoff ho (lt_add_one outer)) f)
      (fun t ↦ graphJoinChartPhase (phase t)) A A' H

/-- The chart of a frequency of length above one. -/
@[expose] def lowEvolutionChart (phase : ℝ → WeylPhaseAmbient) (A : ℝ → Space → Mat)
    (b : ℝ → Space → Space) (H : ℝ → ℝ) (t : ℝ) (y ξ : Space) : HighChart :=
  (highChartAt (lowChartMetric A) (lowChartDrift b) (graphJoinChartPhase (phase t)) (H t) (‖ξ‖ + 1) 0
    (J ξ) t (y, (J ξ)⁻¹ • ξ)).flat

variable {outer R κ D δ c : ℝ} {K : Set Space} {y₀ : Space} {p : ℕ} {P g χ ζ : ℝ → ℝ}
  {hP : Continuous P} {hg : Continuous g} {u v : Bool → Bool → ℝ × ℝ → ℂ} {f G₁ G₂ : Ray → ℝ}

section Member

variable {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
  {phase : ℝ → WeylPhaseAmbient}

/-- Section 8.8, Lemma 8.11. At frequencies of length above one the differences of the symbols of
the energy identity and of the approximate symbols are bounded by the functions `lowChartMain`,
`lowChartRate` and `lowChartValue` of the compact chart. -/
theorem lowActual_evolution_symbols_le (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols R)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K)
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hsym : ∀ t y i j, highEntry i j (A t y) = highEntry j i (A t y))
    (hb : Differentiable ℝ (lowChartDrift b)) (hu : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v)
    (hζ : Differentiable ℝ ζ) {t : ℝ} (hϑ : HasDerivAt (fun t ↦ graphJoinChartPhase (phase t))
      (torusAngularVelocity L.Ω (graphJoinChartPhase (phase t))) t) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₁ : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₂ : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {M : ℝ} (i : Bool)
    (hM : ∀ x, ‖u i (!i) x‖ ≤ M ∧ ‖v i (!i) x‖ ≤ M) (y : Space) {ξ : Space} (hξ : 1 < ‖ξ‖) :
    let q := lowEvolutionTest ho f phase A H
    let m := vanishCloseLowActualMatrix q u v A A' b H θ i
    let x := lowEvolutionChart phase A b H t y ξ
    let φ := graphSourceCutoff ho (lt_add_one outer)
    ‖(lowEvolutionRate ho L.Ω δ f phase A A' H t y ξ +
        vanishCloseLowActualPoisson (vanishCloseLowActualGenerator ζ i A b H θ) q t y ξ +
          (m i t y ξ + conj (m i t y ξ))) + -1 * lowRaySymbol ho G₁ phase A H θ t y ξ‖ ≤
      |lowChartMain L δ c (fun k ↦ lowSheetSign i * (ζ k + k * deriv ζ k)) φ f G₁ x| ∧
    ‖m (!i) t y ξ + -1 * lowEvolutionCross ho i u v f G₂ phase A H θ t y ξ‖ ≤
      (|lowChartRate φ f G₂ x| + |lowChartValue φ f x|) * M := by
  intro q m x φ
  obtain ⟨hφ, -, hφ₀, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  have hφK (y : Space) (hy : y ∉ K) : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hy (hKo (ball_subset_closedBall (hφ₀ h)))
  obtain ⟨e₁, e₂, e₃⟩ := lowActual_chart_symbols L h hκ hsym hb hζ hϑ rfl c hφ hφK hf hfs hG₁ hG₂ y hξ i
  let T := vanishCloseLowActualTransport A A' b t y ξ
  let k := H t * vanishCloseLowActualRoot (A t y) ξ
  have hT : T = ((highChartAt (lowChartMetric A) (lowChartDrift b) (graphJoinChartPhase (phase t))
      (H t) (‖ξ‖ + 1) 0 (J ξ) t (y, (J ξ)⁻¹ • ξ)).rate : ℂ) :=
    vanishCloseLowActualTransport_eq_rate h hκ hb _ _ _ _ _ _ _
  have hq : conj (q t y ξ) = q t y ξ := conj_lowTestSlot t y ξ
  have hk₀ : 0 ≤ k := mul_nonneg (h.scale_pos t).le
    (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).le
  -- the diagonal entry of the matrix
  have hdiag : m i t y ξ + conj (m i t y ξ) = (T - 2 * c) * q t y ξ := by
    rcases lt_or_ge (1 / 8) k with hk | hk
    · have hq₀ : q t y ξ = 0 := (lowTestSlot_function hφ hφK hf hfs).scale _ hk
      have hm : m i t y ξ = 0 := by
        change q t y ξ * _ = 0
        rw [hq₀, zero_mul]
      rw [hm, hq₀, map_zero, add_zero, mul_zero]
    · let r := (highChartAt (lowChartMetric A) (lowChartDrift b) (graphJoinChartPhase (phase t))
        (H t) (‖ξ‖ + 1) 0 (J ξ) t (y, (J ξ)⁻¹ • ξ)).rate
      have h₁ : m i t y ξ = q t y ξ * ((r : ℂ) * u i i (θ t, k) + v i i (θ t, k)) := by
        rw [← show T = (r : ℂ) from hT]
        rfl
      have h₂ := congrArg Complex.ofReal (hu.current i (θ t) k ⟨hk₀, hk⟩ r)
      have h₃ := Complex.add_conj ((r : ℂ) * u i i (θ t, k) + v i i (θ t, k))
      push_cast at h₂ h₃
      rw [h₁, map_mul, hq, show T = (r : ℂ) from hT]
      linear_combination q t y ξ * (h₃ + h₂)
  refine ⟨?_, ?_⟩
  · rw [hdiag]
    refine ((congrArg norm ?_).trans (Complex.norm_real _)).le
    refine Eq.trans ?_ e₁
    change _ + -1 * ((φ y * G₁ _ : ℝ) : ℂ) = _
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  · let X := vanishCloseLowRayPoint (phase t) y ((J ξ)⁻¹ • ξ) ((2 * Real.pi)⁻¹ * k)
    have h₁ : m (!i) t y ξ + -1 * lowEvolutionCross ho i u v f G₂ phase A H θ t y ξ =
        (T * q t y ξ - ((φ y * G₂ X : ℝ) : ℂ)) * u i (!i) (θ t, k) +
          (q t y ξ - ((φ y * f X : ℝ) : ℂ)) * v i (!i) (θ t, k) := by
      change q t y ξ * (T * u i (!i) (θ t, k) + v i (!i) (θ t, k)) +
        -1 * (((φ y * G₂ X : ℝ) : ℂ) * u i (!i) (θ t, k) +
          ((φ y * f X : ℝ) : ℂ) * v i (!i) (θ t, k)) = _
      ring
    rw [h₁, show T * q t y ξ - ((φ y * G₂ X : ℝ) : ℂ) = ((lowChartRate φ f G₂ x : ℝ) : ℂ) from e₂,
      show q t y ξ - ((φ y * f X : ℝ) : ℂ) = ((lowChartValue φ f x : ℝ) : ℂ) from e₃, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hM _).1 (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hM _).2 (abs_nonneg _)

end Member

/-- Uniform bounds of the symbols of the energy identity and of the approximate symbols. -/
theorem exists_lowActual_evolution_symbols (ho : 0 < outer) (Ω : ℝ × ℝ) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (D : ℝ) (hκ : 0 < κ) {Λ : ℝ}
    (hζ : VanishCloseLowActualPeriodic Λ fun x ↦ (ζ x.2 : ℂ))
    (hu : VanishCloseLowActualDriftCutoff p hP hg χ c δ u v) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (hG₁ : ContDiff ℝ ∞ G₁)
    (hG₁s : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (hG₂ : ContDiff ℝ ∞ G₂)
    (hG₂s : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {phase : ℝ → WeylPhaseAmbient}, VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      VanishCloseLowActualDeriv K y₀ D A b → Continuous phase →
      (∀ t, phase t ∈ weylPhaseTorus) → ∀ i : Bool,
      let q := lowEvolutionTest ho f phase A H
      VanishCloseLowActualJet K y₀ 0 M q ∧
        VanishCloseLowActualSymbol K y₀ 0 M (lowEvolutionRate ho Ω δ f phase A A' H) ∧
        VanishCloseLowActualSymbol K y₀ 0 M
          (vanishCloseLowActualPoisson (vanishCloseLowActualGenerator ζ i A b H θ) q) ∧
        (∀ j, VanishCloseLowActualSymbol K y₀ 0 M (vanishCloseLowActualMatrix q u v A A' b H θ i j)) ∧
        VanishCloseLowActualSymbol K y₀ 0 M (lowRaySymbol ho G₁ phase A H θ) ∧
        VanishCloseLowActualSymbol K y₀ 0 M (lowEvolutionCross ho i u v f G₂ phase A H θ) := by
  let φ := graphSourceCutoff ho (lt_add_one outer)
  obtain ⟨hφ, -, hφ₀, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  have hφK (y : Space) (hy : y ∉ K) : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hy (hKo (ball_subset_closedBall (hφ₀ h)))
  have hV : ContDiff ℝ ∞ (torusAngularVelocity Ω) :=
    ((contDiff_const.mul contDiff_fst.snd).prodMk (contDiff_const.mul contDiff_fst.fst)).prodMk
      ((contDiff_const.mul contDiff_snd.snd).prodMk (contDiff_const.mul contDiff_snd.fst))
  obtain ⟨M₁, hM₁, h₁⟩ := exists_lowActual_slot_jet hK hy₀ D δ hκ isCompact_torusPhaseSet
    (lowTestSlot_function hφ hφK hf hfs) hV
  obtain ⟨M₂, hM₂, h₂⟩ := exists_lowActual_generator_jet K y₀ D δ hκ hζ
  obtain ⟨M₃, hM₃, h₃⟩ := exists_lowActual_matrix_symbol K y₀ D δ hκ hu.periodic_rate hu.periodic_rest
    hM₁
  have hray {G : Ray → ℝ} (hG : ContDiff ℝ ∞ G)
      (hGs : tsupport G ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :=
    exists_vanishCloseLowAngle_symbol ho hK hy₀ hKo D hκ (vanishCloseLowAngleFunction_const hG hGs)
  obtain ⟨M₄, hM₄, h₄⟩ := hray hG₁ hG₁s
  obtain ⟨M₅, hM₅, h₅⟩ := hray hG₂ hG₂s
  obtain ⟨M₆, hM₆, h₆⟩ := hray hf hfs
  have hent (i : Bool) := exists_lowActual_symbols K y₀ D δ hκ (hu.periodic_rate i !i)
  have hent' (i : Bool) := exists_lowActual_symbols K y₀ D δ hκ (hu.periodic_rest i !i)
  choose N₁ hN₁ e₁ using hent
  choose N₂ hN₂ e₂ using hent'
  let C (i : Bool) : ℝ := 2 ^ 14 * (M₅ * N₁ i) + 2 ^ 14 * (M₆ * N₂ i)
  have hC (i : Bool) : 0 ≤ C i := by
    have := hN₁ i
    have := hN₂ i
    positivity
  have hC' (i : Bool) : C i ≤ C true + C false := by
    cases i
    · exact le_add_of_nonneg_left (hC _)
    · exact le_add_of_nonneg_right (hC _)
  have hC₀ : 0 ≤ C true + C false := add_nonneg (hC _) (hC _)
  have hP₀ : 0 ≤ 2 ^ 17 * (M₂ * M₁) := by positivity
  let M := M₁ + 2 ^ 17 * (M₂ * M₁) + M₃ + M₄ + (C true + C false)
  refine ⟨M, by positivity, ?_⟩
  intro A A' b H θ phase h hd hph hphm i q
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt_angle t).continuousAt).measurable
  have hchart : Continuous graphJoinChartPhase :=
    ((Complex.continuous_im.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_fst)).prodMk
      ((Complex.continuous_im.comp continuous_snd).prodMk (Complex.continuous_re.comp continuous_snd))
  obtain ⟨g₁, g₂⟩ := h₁ h hd.metric (hchart.comp hph).measurable
    fun t ↦ chartPhase_mem_torus (hphm t)
  have hS := h₄ h.metric h.elliptic h.scale_pos hHm hθm hph.measurable hphm
  have hS₂ := h₅ h.metric h.elliptic h.scale_pos hHm hθm hph.measurable hphm
  have hS₃ := h₆ h.metric h.elliptic h.scale_pos hHm hθm hph.measurable hphm
  have hcross : VanishCloseLowActualSymbol K y₀ 0 (C i) (lowEvolutionCross ho i u v f G₂ phase A H θ) := by
    have h₇ := (hS₂.mul (e₁ i h).2.2.2.1).add (hS₃.mul (e₂ i h).2.2.2.1)
    rw [add_zero] at h₇
    exact h₇
  have hpois := (h₂ h hd i).poisson g₁
  rw [show (1 : ℝ) + 0 - 1 = 0 by norm_num] at hpois
  refine ⟨g₁.mono ?_, g₂.mono ?_, hpois.mono ?_, fun j ↦ (h₃ h hd g₁.symbol i j).mono ?_, hS.mono ?_,
    hcross.mono ((hC' i).trans ?_)⟩ <;>
  · dsimp only [M]
    linarith only [hM₁, hM₃, hM₄, hP₀, hC₀]

end NLW
