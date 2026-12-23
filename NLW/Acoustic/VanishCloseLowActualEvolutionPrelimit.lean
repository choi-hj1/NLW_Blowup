module

public import NLW.Acoustic.VanishCloseLowActualEvolutionForms
public import NLW.Acoustic.VanishCloseLowActualForm
public import NLW.Acoustic.VanishCloseLowActualRow

import all NLW.Acoustic.VanishCloseLowActualAssembly
import all NLW.Acoustic.VanishCloseLowActualGramPrelimit
import NLW.Acoustic.VanishCloseHighFaceLimitChart
import NLW.Acoustic.VanishCloseLowPreSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale form of the evolution of one signed field

Step 3 of the proof of Lemma 8.11. For the members of the sequence the sum of the pairings of the
four polarizations of the signed fields with the readouts of the evolution of `|Y_±|²` tends to
zero. The sign is fixed: there is one identity for each of the two copies.

* `lowControl_eq`: the control `β'` of the signed ray in terms of the cutoff.
* `vanishCloseLowPrelimit_evolution_of_data`: the statement.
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
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

/-- On the low window the derivative of the Bloch phase is the derivative of `κ ζ(κ)`. -/
theorem lowControl_eq {p : ℕ} {P g χ ζ : ℝ → ℝ} {hP : Continuous P} {hg : Continuous g} {Λ : ℝ}
    (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 8)) :
    deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg)) κ = ζ κ + κ * deriv ζ κ := by
  have h₁ : smallBlochPhase (smallHillPeriodMatrix p hP hg) =ᶠ[𝓝 κ] fun x ↦ x * ζ x := by
    filter_upwards [hC.one κ hκ] with x hx
    rw [hC.quotient x (by rw [hx]; exact one_ne_zero), mul_small_bloch_phase_divided]
  have h₂ := (hasDerivAt_id κ).mul ((hC.smooth_quotient.differentiable (by simp) κ).hasDerivAt)
  rw [h₁.deriv_eq]
  refine (h₂.deriv).trans ?_
  rw [one_mul]
  rfl

/-- The state of a point of the finite face with a unit direction lies in the box, if its magnitude is
in the low window. -/
theorem lowLimitState_mem {outer : ℝ} {z : Circle × Carrier outer} (hd : ‖z.2.val.2.2.1‖ = 1)
    (hz : z.2 ∈ graphJoinFiniteLogFace outer) :
    0 ≤ (vanishCloseLowLimitState z).1 10 ∧ (2 * Real.pi * (vanishCloseLowLimitState z).1 10 ≤ 1 / 8 →
      (vanishCloseLowLimitState z).1 ∈ vanishCloseRayBox (outer + 1) 0 1) := by
  have hbox : z.2.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := z.2.property
  have h₀ : 0 ≤ (vanishCloseLowLimitState z).1 10 :=
    div_nonneg hbox.2.2.2.1.1 (sub_nonneg.2 hz.2.le)
  refine ⟨h₀, fun hle ↦ ⟨(graphJoinChartPhase z.2.val.1, z.2.val.2.1, (vanishCloseLowLimitState z).1 10,
    z.2.val.2.2.1), ⟨chartPhase_mem_torus hbox.1, hbox.2.1, ⟨h₀, ?_⟩,
      mem_sphere_zero_iff_norm.2 hd⟩, ?_⟩⟩
  · have h₁ : 1 * (vanishCloseLowLimitState z).1 10 ≤ 2 * Real.pi * (vanishCloseLowLimitState z).1 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi]) h₀
    linarith only [h₁, hle]
  · rw [← lowRayPoint_eq]
    simp only [vanishCloseLowLimitState, vanishCloseLowRayPoint, graphJoinRayCoordinates, hd, inv_one,
      one_mul]
    rfl

variable {outer R c' D' κ D δ c C₀ Λ Λ₀ K₁ : ℝ} {K : Set Space} {y₀ : Space} {p : ℕ}
  {P g χ χ₀ ζ σ : ℝ → ℝ} {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P} {hgc : Continuous g}
  {u v : Bool → Bool → ℝ × ℝ → ℂ}
  {A A' : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
  {ε : ℕ → ℝ} {Bf : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {θ : ℕ → ℝ → Circle}

/-- A continuous function which is periodic in the angle with bounded support is bounded. -/
private theorem exists_bound {Λ : ℝ} {F : ℝ × ℝ → ℂ} (hF : VanishCloseLowActualPeriodic Λ F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := hF.exists_profile
  refine ⟨M, hM, fun x ↦ ?_⟩
  have h₁ := (h (measurable_const (a := x.1))).bound 0 0 (by norm_num) x.2
  rwa [norm_iteratedFDeriv_zero] at h₁

/-- Step 3 of the proof of Lemma 8.11, before the limit. Let the members satisfy the bounds of the
low system with errors `ε k → 0` and with one derivative of the metrics and drifts, let the metrics
converge to the frozen metric `Bf`, let the metrics and drifts converge with one derivative,
uniformly for positive times, to the limiting symbols along the phases, let the phases rotate with
the limiting frequencies, and let the displacements be supported in the ball of radius `outer`. For
every test of the low window the pairings of the polarizations of the signed fields with the
readouts of the evolution of `|Y_s|²` add up to zero in the limit. -/
theorem vanishCloseLowPrelimit_evolution_of_data (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ)
    (hu : VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v)
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hd : ∀ k, VanishCloseLowActualDeriv K y₀ D (A k) (b k))
    (hε : Tendsto ε atTop (𝓝 0))
    (hsupp : ∀ k, ∀ x ∈ tsupport (w k), WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) outer)
    (hA : VanishCloseLowActualMetric outer c' D' Bf phase A) (hc' : 0 < c') (hBf : ContDiff ℝ 6 Bf)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bf (q, y) v⟫_ℝ)
    (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0)
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ∀ d ∈ sphere (0 : Space) 1, 0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus) (hphs : ∀ k, ContDiff ℝ ∞ (phase k))
    (hphd : ∀ k t, HasDerivAt (fun t ↦ graphJoinChartPhase (phase k t))
      (torusAngularVelocity L.Ω (graphJoinChartPhase (phase k t))) t)
    (hcoef : ∀ e > 0, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ‖highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) -
        highSymbolJet L δ (0, (graphJoinChartPhase (phase k t), y))‖ ≤ e)
    (hθ : ∀ k t, θ k t = Circle.exp (Θ k t)) (X : ℕ → FT → ℂ) (s : Bool) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowActualSigned y₀
      (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
      (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k)
    VanishCloseLowPrelimit hO Bf phase H θ X
      (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
      (vanishCloseLowEvolutionReadout L p hPc hgc δ c s f) 0 := by
  intro Y e he
  have hgeo (k : ℕ) := (h k).geometry
  have hHm (k : ℕ) : Measurable (H k) :=
    (continuous_iff_continuousAt.2 fun t ↦ ((hgeo k).hasDerivAt_scale t).continuousAt).measurable
  have hΘm (k : ℕ) : Measurable (Θ k) :=
    (continuous_iff_continuousAt.2 fun t ↦ ((hgeo k).hasDerivAt_angle t).continuousAt).measurable
  have hpm (k : ℕ) : Measurable (phase k) := (hphs k).continuous.measurable
  -- the bounds of the fields
  obtain ⟨C, ε₀, hC₁, hε₀, hgram⟩ := exists_lowActual_position_gram_le (D := D) (δ := δ) (c := c)
    hK hy₀ hκ hp ho hP hg h₀ hN hC₀ hΛ₀ hχ hK₁ hC hR le_rfl
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hε.eventually_le_const hε₀)
  have hε' : Tendsto (fun k ↦ ε (k + k₀)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat k₀).2 hε
  have hY (i : Bool) (k : ℕ) := (hgram (hk₀ (k + k₀) (Nat.le_add_left _ _)) (h (k + k₀))).2.1 i
  -- the approximations of the readouts
  obtain ⟨M₁, hM₁, hu₁⟩ := exists_bound (hu.periodic_rate s !s)
  obtain ⟨M₂, hM₂, hv₁⟩ := exists_bound (hu.periodic_rest s !s)
  let M := M₁ + M₂
  have hM : 0 ≤ M := add_nonneg hM₁ hM₂
  have hMuv (x : ℝ × ℝ) : ‖u s (!s) x‖ ≤ M ∧ ‖v s (!s) x‖ ≤ M :=
    ⟨(hu₁ x).trans (le_add_of_nonneg_right hM₂), (hv₁ x).trans (le_add_of_nonneg_left hM₁)⟩
  let η := e / (96 * ((M + 1) * (C ^ 2 + 1)))
  have hη : 0 < η := by positivity
  have hηe : 96 * (η * (M + 1)) * (C ^ 2 + 1) = e := by
    dsimp only [η]
    field_simp
  have hη₀ : 0 ≤ η * (M + 1) := by positivity
  let om : ℝ → ℝ := fun k ↦ lowSheetSign s * (ζ k + k * deriv ζ k)
  have hom : Continuous om := continuous_const.mul (hC.smooth_quotient.continuous.add
    (continuous_id.mul (hC.smooth_quotient.continuous_deriv (by simp))))
  have hbox := isCompact_vanishCloseRayBox (outer + 1) 0 1
  obtain ⟨hc₁, hc₂⟩ := continuousOn_lowRay (N := 1) hf hpos δ c hom
  obtain ⟨G₁, hG₁, hG₁s, a₁⟩ := exists_lowRay_approx hfc hfs hbox hc₁
    (fun x hx ↦ lowRayDiagonal_eq_zero L δ c om hx) hη
  obtain ⟨G₂, hG₂, hG₂s, a₂⟩ := exists_lowRay_approx hfc hfs hbox hc₂
    (fun x hx ↦ lowRayRate_eq_zero L hx) hη
  let q (j : Fin 4) : ℝ × Ray → ℝ := lowEvolutionFunction s u v f G₁ G₂ j
  have hq (j : Fin 4) : VanishCloseLowAngleFunction (q j) :=
    lowEvolutionFunction_angle hu hf hfs hG₁ hG₁s hG₂ hG₂s s j
  have hread (j : Fin 4) (z : Circle × Carrier outer) (hz₁ : ‖z.2.val.2.2.1‖ = 1)
      (hz : z.2 ∈ graphJoinFiniteLogFace outer) :
      |q j (vanishCloseLowAngle (vanishCloseLowLimitState z).2, (vanishCloseLowLimitState z).1) -
        vanishCloseLowEvolutionReadout L p hPc hgc δ c s f j (vanishCloseLowLimitState z)| ≤ e := by
    obtain ⟨hr₀, hr⟩ := lowLimitState_mem hz₁ hz
    rcases le_or_gt (1 / 8) (2 * Real.pi * (vanishCloseLowLimitState z).1 10) with hlt | hlt
    · rw [vanishCloseLowEvolutionReadout_eq_zero L p hPc hgc δ c s hfs j hlt,
        (hq j).support _ _ hlt, sub_zero, abs_zero]
      exact he.le
    · have hκ' : 2 * Real.pi * (vanishCloseLowLimitState z).1 10 ∈ Icc (0 : ℝ) (1 / 8) :=
        ⟨mul_nonneg Real.two_pi_pos.le hr₀, hlt.le⟩
      refine (lowEvolutionFunction_le (om := om) L hu hκ'
        (congrArg (lowSheetSign s * ·) (lowControl_eq hC hκ').symm)
        (a₁ _ (hr hlt.le)) (a₂ _ (hr hlt.le)) (hMuv _).1 j).trans ?_
      have h₁ : 0 ≤ η * (M + 1) * C ^ 2 := by positivity
      have h₂ : 0 ≤ η := hη.le
      linarith only [hηe, h₁, hη₀, h₂]
  -- the forms along the tail
  have hforms := eventually_lowActual_evolution_form_le (A := fun k ↦ A (k + k₀))
    (A' := fun k ↦ A' (k + k₀)) (b := fun k ↦ b (k + k₀)) (H := fun k ↦ H (k + k₀))
    (Θ := fun k ↦ Θ (k + k₀)) (B := fun k ↦ B (k + k₀)) (G := fun k ↦ G (k + k₀))
    (W := fun k ↦ W (k + k₀)) (w := fun k ↦ w (k + k₀)) (ε := fun k ↦ ε (k + k₀))
    (phase := fun k ↦ phase (k + k₀)) hO hK hy₀ hKo hκ hp ho hP hg h₀ hN hC₀ hΛ₀ hχ hK₁ hC hu
    (fun k ↦ h (k + k₀)) (fun k ↦ hd (k + k₀)) hε' (fun k ↦ hsupp (k + k₀)) L hp₀
    (fun θ hθ y hy ↦ hpos θ hθ y (closedBall_subset_closedBall (by linarith only) hy))
    (fun k ↦ hph (k + k₀)) (fun k ↦ hphd (k + k₀)) (fun k ↦ hphs (k + k₀))
    (fun e he ↦ (tendsto_add_atTop_nat k₀).eventually (hcoef e he)) hf hfs hG₁ hG₁s hG₂ hG₂s s hη
    (fun x hx ↦ a₁ x (lowRayBox_subset (by linarith only) hx))
    (fun x hx ↦ a₂ x (lowRayBox_subset (by linarith only) hx)) hMuv (N := C) (C := C)
    (fun j k ↦ hY j k) (e / 4) (by positivity)
  -- the pairings as quadratic forms
  have hA' : VanishCloseLowActualMetric outer c' D' Bf (fun k ↦ phase (k + k₀))
      fun k ↦ A (k + k₀) := {
    smooth k := hA.smooth _
    measurable k := hA.measurable _
    elliptic k := hA.elliptic _
    jets j hj k := hA.jets j hj _
    close j hj e he := (tendsto_add_atTop_nat k₀).eventually (hA.close j hj e he) }
  have hYfree (i : Bool) : free_of_bounded_frequencies MFT fun k ↦ Y i (k + k₀) :=
    escape_of_le (fun k ↦ (hY i k).2.1) (fun k ↦ (hY i k).2.2) hε'
  have hYneg (i : Bool) (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : Y i k (t, ξ) = 0 :=
    (h k).signed_eq_zero hP hg (vanishCloseLowActualFrame p hPc hgc χ i) ht.le ξ
  let Pol (j : Fin 4) (k : ℕ) : FT → ℂ := weylLpPolarization (Y true k) (Y false k) j
  have hPolfree (j : Fin 4) : free_of_bounded_frequencies MFT fun k ↦ Pol j (k + k₀) := by
    refine escape_of_le (C := C + C) (fun k ↦ polarization_le (hY true k).2.1 (hY false k).2.1 j)
      (fun k ↦ ?_) hε'
    rw [add_mul]
    exact polarization_le (hY true k).2.2 (hY false k).2.2 j
  let N' (k : ℕ) (t : ℝ) : ℝ := max 1 (Real.log (1 / H k t))
  have hfast (j : Fin 4) := tendsto_vanishCloseLowAngle_form (ho := hO) (Θ := fun k ↦ Θ (k + k₀))
    (θ := fun k ↦ θ (k + k₀)) (H := fun k ↦ H (k + k₀)) hK hy₀ hKo hκ
    (fun k ↦ (hgeo (k + k₀)).metric) (fun k ↦ (hgeo (k + k₀)).elliptic) hA' hc' hBf hEll
    (fun k ↦ hph (k + k₀)) (fun k ↦ hpm (k + k₀)) (fun k ↦ (hgeo (k + k₀)).scale_pos)
    (fun k ↦ hHm (k + k₀)) (fun k ↦ hΘm (k + k₀)) (fun k ↦ hθ (k + k₀)) (hq j)
    (fun k ↦ N' (k + k₀)) (u := fun k ↦ Pol j (k + k₀))
    (fun k t ht ξ ↦ polarization_eq_zero (hYneg true _ t ht ξ) (hYneg false _ t ht ξ) j)
    (hPolfree j) fun k ↦ polarization_le (hY true k).2.1 (hY false k).2.1 j
  let E (j : Fin 4) (k : ℕ) : ℂ := ⟪Op y₀ (vanishCloseLowAngleSymbol hO (q j) (phase (k + k₀))
    (A (k + k₀)) (H (k + k₀)) (Θ (k + k₀))) (Pol j (k + k₀)), Pol j (k + k₀)⟫ₗ
  obtain ⟨S, -, hsym⟩ := exists_lowActual_evolution_symbols (y₀ := y₀) hO L.Ω hK hy₀ hKo D hκ
    hC.periodic_quotient hu hf hfs hG₁ hG₁s hG₂ hG₂s
  let F (k : ℕ) : Bool → Bool → Sym := lowEvolutionForm s
    (lowRaySymbol hO G₁ (phase (k + k₀)) (A (k + k₀)) (H (k + k₀)) (Θ (k + k₀)))
    (lowEvolutionCross hO s u v f G₂ (phase (k + k₀)) (A (k + k₀)) (H (k + k₀)) (Θ (k + k₀)))
  have hsum (k : ℕ) : ∑ j, E j k =
      ∑ i, ∑ j, ⟪Op y₀ (F k i j) (Y i (k + k₀)), Y j (k + k₀)⟫ₗ := by
    obtain ⟨-, -, -, -, b₁, b₂⟩ := hsym (hgeo (k + k₀)) (hd (k + k₀)) (hphs (k + k₀)).continuous
      (hph (k + k₀)) s
    exact sum_lowActual_gram_polarization (Y := fun i ↦ Y i (k + k₀)) hK hy₀
      (fun i j ↦ lowEvolutionForm_symbol b₁ b₂ i j) (fun i ↦ (hY i k).1) (fun i ↦ (hY i k).2.1)
      fun j t y ξ ↦ vanishCloseLowAngleSymbol_evolution hO s u v f G₁ G₂ (phase (k + k₀)) (A (k + k₀))
        (H (k + k₀)) (Θ (k + k₀)) j t y ξ
  have hlim : ∀ᶠ k in atTop, |∑ j, vanishCloseLowFastPairing hO Bf phase H θ
      (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
        (vanishCloseLowAngleTest (q j)) j k| ≤ e := by
    have hall := tendsto_finsetSum Finset.univ fun j _ ↦ hfast j
    simp only [Finset.sum_const_zero] at hall
    have hall' := (tendsto_zero_iff_norm_tendsto_zero.1 hall).eventually_le_const
      (show 0 < e / 4 by positivity)
    have hshift : ∀ᶠ k in atTop, |∑ j, vanishCloseLowFastPairing hO Bf phase H θ
        (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
          (vanishCloseLowAngleTest (q j)) j (k + k₀)| ≤ e := by
      filter_upwards [hall', hforms] with k h₁ h₂
      have hpol (j : Fin 4) : weylLpPolarization (vanishCloseLowTwoPi (Y true (k + k₀)))
          (vanishCloseLowTwoPi (Y false (k + k₀))) j = vanishCloseLowTwoPi (Pol j (k + k₀)) :=
        weylLpPolarization_vanishCloseLowTwoPi _ _ j
      have h₃ : ‖∑ j, E j k‖ ≤ 24 * (η * (M + 1)) * C ^ 2 + e / 4 := (hsum k).symm ▸ h₂
      have h₄ := (Complex.abs_re_le_norm (∑ j, E j k)).trans h₃
      rw [Complex.re_sum] at h₄
      have h₅ : |∑ j, vanishCloseLowFastPairing hO Bf phase H θ
          (fun k ↦ vanishCloseLowTwoPi (Y true k)) (fun k ↦ vanishCloseLowTwoPi (Y false k))
            (vanishCloseLowAngleTest (q j)) j (k + k₀) - ∑ j, (E j k).re| ≤ e / 4 := by
        rw [← Finset.sum_sub_distrib]
        simp only [vanishCloseLowFastPairing, hpol]
        exact h₁
      have h₆ := abs_le.1 h₄
      have h₇ := abs_le.1 h₅
      have h₈ : 24 * (η * (M + 1)) * C ^ 2 ≤ e / 4 := by
        linarith only [hηe, hη₀]
      exact abs_le.2 ⟨by linarith only [h₆.1, h₇.1, h₈, he], by linarith only [h₆.2, h₇.2, h₈, he]⟩
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hshift
    refine eventually_atTop.2 ⟨k₁ + k₀, fun k hk ↦ ?_⟩
    have h₁ := hk₁ (k - k₀) (Nat.le_sub_of_add_le hk)
    rwa [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hk)] at h₁
  refine ⟨fun j ↦ vanishCloseLowAngleTest (q j), 0, fun j ↦ ?_, contDiff_const,
    fun z hz₁ hz ↦ ⟨fun j ↦ ?_, ?_⟩, fun z _ hz ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := vanishCloseLowAngleTest_spec (hq j)
    exact ⟨h₁, h₂, fun k _ ↦ h₃ k⟩
  · beta_reduce
    rw [vanishCloseLowAngleTest_state (hq j) z hz₁ hz]
    exact hread j z hz₁ hz
  · rw [Pi.zero_apply, Pi.zero_apply, sub_zero, abs_zero]
    exact he.le
  · beta_reduce
    rw [vanishCloseLowAngleTest_infinite (q j) hz, abs_zero]
    exact he.le
  · rw [Pi.zero_apply, abs_zero]
    exact he.le
  · filter_upwards [hlim] with k hk
    rw [vanishCloseLowSlowPairing_zero, sub_zero]
    exact hk

end NLW
