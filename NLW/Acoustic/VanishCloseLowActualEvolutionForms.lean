module

public import NLW.Acoustic.VanishCloseLowActualEvolutionSymbols
public import NLW.Acoustic.VanishCloseLowActualSequence

import NLW.Acoustic.VanishCloseLowActualFormZero
import NLW.Acoustic.VanishCloseLowActualLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limiting identity of one signed field along the sequence

Step 3 of the proof of Lemma 8.11. The sum of the four forms of the limiting identity of `|Y_s|²` is
small along the sequence, if the approximations of the diagonal part and of the rate are good. The
metrics and drifts of the members converge to the limiting symbols with one derivative; the fields
are supported in the ball of radius `outer`.

* `VanishCloseLowActualData.differentiable_drift`, `highEntry_symm`: the drift and the metric.
* `eventually_lowActual_evolution_form_le`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

section Data

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε : ℝ} {p : ℕ} {P g χ₀ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

theorem VanishCloseLowActualData.differentiable_drift
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) :
    Differentiable ℝ (lowChartDrift b) := by
  refine differentiable_euclidean.2 fun i ↦ ?_
  let e : FT ≃L[ℝ] CT := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  have h₁ : Differentiable ℝ (B i ∘ e) :=
    ((h.drift_smooth i).comp e.contDiff).differentiable (by simp)
  exact fun z ↦ (h₁ z).congr_of_eventuallyEq (.of_forall fun z ↦ (h.drift_eq i (e z)).symm)

theorem VanishCloseLowActualData.highEntry_symm
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) (t : ℝ) (y : Space)
    (i j : Fin 3) : highEntry i j (A t y) = highEntry j i (A t y) := by
  have h₁ (i j : Fin 3) : highEntry i j (A t y) = G i j (t, WithLp.ofLp y) := by
    rw [h.metric_eq i j (t, WithLp.ofLp y), highEntry]
    simp [EuclideanSpace.inner_single_left]
  rw [h₁, h₁, h.symmetric]

/-- The signed fields vanish at nonpositive times. -/
theorem VanishCloseLowActualData.signed_eq_zero (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε)
    (Φ : Fin 2 → ℝ × ℝ → ℂ) {t : ℝ} (ht : t ≤ 0) (ξ : Space) :
    vanishCloseLowActualSigned y₀ Φ A H θ
      (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
      (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)) (t, ξ) = 0 := by
  have hnot (y : Fin 3 → ℝ) : ((t, y) : CT) ∉ tsupport w := fun hm ↦ (h.start _ hm).not_ge ht
  obtain ⟨⟨-, hus⟩, -, hvs⟩ := h.amplitudes hP hg
  have hc {u : CT → ℂ} (hu : tsupport u ⊆ tsupport w) (ξ : Space) :
      vanishCloseLowActualCarrier χ₀ H u (t, ξ) = 0 := by
    rw [vanishCloseLowActualCarrier, physicalCarrierAngularProfile_eq_zero
      (fun y ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hnot y (hu hm)) ξ, mul_zero]
  rw [vanishCloseLowActualSigned, vanishCloseLowActualSymbolOp_eq_zero _ (hc hus),
    vanishCloseLowActualSymbolOp_eq_zero _ (hc hvs), add_zero]

end Data

theorem lowRayBox_subset {r r' lo hi : ℝ} (h : r ≤ r') :
    vanishCloseRayBox r lo hi ⊆ vanishCloseRayBox r' lo hi := fun _ hx ↦ by
  obtain ⟨h₁, h₂, h₃⟩ := mem_vanishCloseRayBox.1 hx
  exact mem_vanishCloseRayBox.2 ⟨h₁, closedBall_subset_closedBall h h₂, h₃⟩

variable {outer R κ D δ c C₀ Λ Λ₀ K₁ : ℝ} {K : Set Space} {y₀ : Space} {p : ℕ}
  {P g χ χ₀ ζ : ℝ → ℝ} {hPc : Continuous P} {hgc : Continuous g} {u v : Bool → Bool → ℝ × ℝ → ℂ}
  {A A' : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
  {ε : ℕ → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient} {f G₁ G₂ : Ray → ℝ}

/-- Step 3 of the proof of Lemma 8.11. Let the members satisfy the bounds of the low system with
errors `ε k → 0`, let their metrics and drifts converge with one derivative, uniformly for positive
times, to the limiting symbols along the phases, which rotate with the limiting frequencies, and let
the displacements be supported in the ball of radius `outer`. If the diagonal part and the rate of
the evolution of `|Y_i|²` are approximated within `η`, the four forms of the approximate identity
add up to at most `24 η (M + 1) N²`, up to a small error. Here `N` bounds the signed fields and `M`
bounds the entries of the matrix of the low system off the diagonal. -/
theorem eventually_lowActual_evolution_form_le (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) {N₀ : ℝ}
    (hN₀ : ∀ x, |P x| ≤ N₀ ∧ |g x| ≤ N₀) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hu : VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v)
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hd : ∀ k, VanishCloseLowActualDeriv K y₀ D (A k) (b k))
    (hε : Tendsto ε atTop (𝓝 0))
    (hsupp : ∀ k, ∀ x ∈ tsupport (w k), WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) outer)
    (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0)
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) outer, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus)
    (hphd : ∀ k t, HasDerivAt (fun t ↦ graphJoinChartPhase (phase k t))
      (torusAngularVelocity L.Ω (graphJoinChartPhase (phase k t))) t)
    (hphs : ∀ k, ContDiff ℝ ∞ (phase k))
    (hcoef : ∀ e > 0, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ‖highCoeffAt (lowChartMetric (A k)) (lowChartDrift (b k)) (t, y) -
        highSymbolJet L δ (0, (graphJoinChartPhase (phase k t), y))‖ ≤ e)
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₁ : ContDiff ℝ ∞ G₁) (hG₁s : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₂ : ContDiff ℝ ∞ G₂) (hG₂s : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (i : Bool) {η : ℝ} (hη : 0 < η)
    (h₁ : ∀ x ∈ vanishCloseRayBox outer 0 1, |G₁ x - lowRayDiagonal L δ c
      (fun k ↦ lowSheetSign i * (ζ k + k * deriv ζ k)) f x| ≤ η)
    (h₂ : ∀ x ∈ vanishCloseRayBox outer 0 1, |G₂ x - lowRayRate L f x| ≤ η) {M : ℝ}
    (hM : ∀ x, ‖u i (!i) x‖ ≤ M ∧ ‖v i (!i) x‖ ≤ M) {N C : ℝ} :
    let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowActualSigned y₀
      (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
      (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k)
    (∀ j k, VanishCloseLowActualBounded (Y j k) ∧ Le 0 (Y j k) N ∧ Le (-1) (Y j k) (C * ε k)) →
    ∀ e > 0, ∀ᶠ k in atTop, ‖∑ j, ∑ l, ⟪Op y₀ (lowEvolutionForm i
      (lowRaySymbol hO G₁ (phase k) (A k) (H k) (Θ k))
      (lowEvolutionCross hO i u v f G₂ (phase k) (A k) (H k) (Θ k)) j l) (Y j k), Y l k⟫ₗ‖ ≤
        24 * (η * (M + 1)) * N ^ 2 + e := by
  intro Y hY e he
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  let φ := graphSourceCutoff hO (lt_add_one outer)
  obtain ⟨hφ, -, hφ₀, hφ₂, hφ₁⟩ := graph_source_cutoff_spec hO (lt_add_one outer)
  have hgeo (k : ℕ) := (h k).geometry
  have hphc (k : ℕ) : Continuous (phase k) := (hphs k).continuous
  -- the symbols
  obtain ⟨S, hS, hsym⟩ := exists_lowActual_evolution_symbols (y₀ := y₀) hO L.Ω hK hy₀ hKo D hκ
    hC.periodic_quotient hu hf hfs hG₁ hG₁s hG₂ hG₂s
  obtain ⟨E, hE, henergy⟩ := exists_lowActual_row_energy_le D δ c hK hy₀ hκ hp ho hP hg h₀ hN₀ hC₀ hΛ₀
    hχ hK₁ hC hu hS
  let q (k : ℕ) : Sym := lowEvolutionTest hO f (phase k) (A k) (H k)
  let q' (k : ℕ) : Sym := lowEvolutionRate hO L.Ω δ f (phase k) (A k) (A' k) (H k)
  let po (k : ℕ) : Sym := vanishCloseLowActualPoisson
    (vanishCloseLowActualGenerator ζ i (A k) (b k) (H k) (Θ k)) (q k)
  let m (k : ℕ) : Bool → Sym := vanishCloseLowActualMatrix (q k) u v (A k) (A' k) (b k) (H k) (Θ k) i
  let g₁ (k : ℕ) : Sym := lowRaySymbol hO G₁ (phase k) (A k) (H k) (Θ k)
  let n (k : ℕ) : Sym := lowEvolutionCross hO i u v f G₂ (phase k) (A k) (H k) (Θ k)
  let d₁ (k : ℕ) : Sym := fun t y ξ ↦ (q' k t y ξ + po k t y ξ + (m k i t y ξ + conj (m k i t y ξ))) +
    -1 * g₁ k t y ξ
  let d₂ (k : ℕ) : Sym := fun t y ξ ↦ m k (!i) t y ξ + -1 * n k t y ξ
  have hs (k : ℕ) := hsym (hgeo k) (hd k) (hphc k) (hph k) i
  have hneg {s : Sym} (hs : VanishCloseLowActualSymbol K y₀ 0 S s) :
      VanishCloseLowActualSymbol K y₀ 0 (1 * S) fun t y ξ ↦ -1 * s t y ξ :=
    hs.const_mul (c := fun _ ↦ -1) measurable_const fun _ ↦ by simp
  have hd₁ (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (S + S + (S + S) + 1 * S) (d₁ k) := by
    obtain ⟨-, a₂, a₃, a₄, a₅, -⟩ := hs k
    exact ((a₂.add a₃).add ((a₄ i).add (a₄ i).conj_symbol)).add (hneg a₅)
  have hd₂ (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (S + 1 * S) (d₂ k) := by
    obtain ⟨-, -, -, a₄, -, a₆⟩ := hs k
    exact (a₄ !i).add (hneg a₆)
  -- the chart
  let η' := 4 * (η * (M + 1))
  have hη' : 0 < η' := by positivity
  let om : ℝ → ℝ := fun k ↦ lowSheetSign i * (ζ k + k * deriv ζ k)
  have hζ' : Continuous (deriv ζ) := hC.smooth_quotient.continuous_deriv (by simp)
  have hom : Continuous om :=
    continuous_const.mul (hC.smooth_quotient.continuous.add (continuous_id.mul hζ'))
  obtain ⟨c₁, c₂, c₃⟩ := continuousOn_lowChart L δ c hom hφ hf hG₁.continuous
  obtain ⟨-, c₂', -⟩ := continuousOn_lowChart L δ c hom hφ hf hG₂.continuous
  have hfr {x : HighChart} (hx : x ∈ lowFrozenCharts L δ outer) := lowChart_frozen_le L hp₀ δ c om hpos
    hφ hφ₂ hφ₁ hf hfs hη.le hG₁s hG₂s h₁ h₂ hx
  have hlt : η < 2 * η := by linarith only [hη]
  have hϑ (k : ℕ) (t : ℝ) : graphJoinChartPhase (phase k t) ∈ torusPhaseSet :=
    chartPhase_mem_torus (hph k t)
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.2 Real.two_pi_pos
  have hchart {Ψ : HighChart → ℝ} (hΨ : ContinuousOn Ψ (highChartRegular (2 * Real.pi)⁻¹))
      (hx : ∀ x ∈ lowFrozenCharts L δ outer, |Ψ x| ≤ η) :=
    eventually_lowActual_chart_lt (A := A) (b := b) (H := H)
      (ϑ := fun k t ↦ graphJoinChartPhase (phase k t)) hp₀ hO hpos (fun k ↦ (hgeo k).scale_pos) hϑ
      hcoef hpi hΨ (fun x h ↦ (hx x h).trans_lt hlt)
  obtain ⟨ρ₁, hρ₁, Λ₁, k₁⟩ := hchart c₁ fun x hx ↦ (hfr hx).1
  obtain ⟨ρ₂, hρ₂, Λ₂, k₂⟩ := hchart c₂' fun x hx ↦ (hfr hx).2.1
  obtain ⟨ρ₃, hρ₃, Λ₃, k₃⟩ := hchart c₃ fun x hx ↦ (hfr hx).2.2
  have hsle (k : ℕ) (t : ℝ) (y : Space) {ξ : Space} (hξ : 1 < ‖ξ‖) :=
    lowActual_evolution_symbols_le hO L hKo (hgeo k) hκ (h k).highEntry_symm (h k).differentiable_drift
      hu (hC.smooth_quotient.differentiable (by simp)) (hphd k t) hf hfs hG₁s hG₂s i hM y hξ
  have hsmall₁ : ∃ ρ > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (outer + ρ),
      ∀ ξ, Λ ≤ ‖ξ‖ → ‖d₁ k t y ξ‖ ≤ η' := by
    refine ⟨ρ₁, hρ₁, max 2 Λ₁, k₁.mono fun k hk t ht y hy ξ hξ ↦ ?_⟩
    have h₃ := (hsle k t y (one_lt_two.trans_le ((le_max_left _ _).trans hξ))).1
    refine h₃.trans ((hk t ht y hy ξ ((le_max_right _ _).trans hξ) _).le.trans ?_)
    have h₄ : 0 ≤ η * M := mul_nonneg hη.le hM₀
    dsimp only [η']
    linarith only [h₄, hη]
  have hsmall₂ : ∃ ρ > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t > 0, ∀ y ∈ closedBall (0 : Space) (outer + ρ),
      ∀ ξ, Λ ≤ ‖ξ‖ → ‖d₂ k t y ξ‖ ≤ η' := by
    refine ⟨min ρ₂ ρ₃, lt_min hρ₂ hρ₃, max 2 (max Λ₂ Λ₃), ?_⟩
    filter_upwards [k₂, k₃] with k hk hk' t ht y hy ξ hξ
    have h₃ := (hsle k t y (one_lt_two.trans_le ((le_max_left _ _).trans hξ))).2
    have hy₂ := closedBall_subset_closedBall (add_le_add_right (min_le_left ρ₂ ρ₃) outer) hy
    have hy₃ := closedBall_subset_closedBall (add_le_add_right (min_le_right ρ₂ ρ₃) outer) hy
    have h₄ := hk t ht y hy₂ ξ (((le_max_left _ _).trans (le_max_right _ _)).trans hξ) (‖ξ‖ + 1)
    have h₅ := hk' t ht y hy₃ ξ (((le_max_right _ _).trans (le_max_right _ _)).trans hξ) (‖ξ‖ + 1)
    refine h₃.trans ((mul_le_mul_of_nonneg_right (add_le_add h₄.le h₅.le) hM₀).trans ?_)
    dsimp only [η']
    linarith only [hη]
  -- the localization
  have hloc (j : Bool) (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : ∀ y ∉ K, φ y = 0)
      (hφ₁ : ∀ y ∈ closedBall (0 : Space) outer, φ y = 1) : ∃ C' : ℝ, ∀ k,
        Le 0 (fun x ↦ Op y₀ (fun _ y _ ↦ (φ y : ℂ)) (Y j k) x - Y j k x) (C' * (max C 1 * ε k)) := by
    obtain ⟨C', hC', h₃⟩ := exists_lowActual_localized_le D δ c hK hy₀ hκ hP hg hχ hC hφ hφK hφ₁
      (C₀ := C₀)
    refine ⟨C', fun k ↦ (h₃ (h k) (hsupp k) j).mono (mul_le_mul_of_nonneg_left ?_ hC')⟩
    exact le_mul_of_one_le_left ((h k).geometry.scale_pos 1 |>.le.trans ((h k).scale_le 1 one_pos))
      (le_max_right _ _)
  have hε₀ (k : ℕ) : 0 ≤ ε k :=
    ((hgeo k).scale_pos 1).le.trans ((h k).scale_le 1 one_pos)
  have hYe (j : Bool) (k : ℕ) : Le (-1) (Y j k) (max C 1 * ε k) :=
    (hY j k).2.2.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (hε₀ k))
  have hY₀ (j : Bool) (k : ℕ) (t : ℝ) (ht : t ≤ 0) (ξ : Space) : Y j k (t, ξ) = 0 :=
    (h k).signed_eq_zero hP hg (vanishCloseLowActualFrame p hPc hgc χ j) ht ξ
  have hlim : Tendsto (fun k ↦ max C 1 * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul (max C 1)
  have f₁ := eventually_lowActual_local_form_le hK hy₀ hO hKo hd₁ hη' hsmall₁ (fun k ↦ (hY i k).1)
    (hY₀ i) (fun k ↦ (hY i k).2.1) (hYe i) hlim (hloc i) (fun k ↦ (hY i k).2.1)
    (show 0 < e / 6 by positivity)
  have f₂ := eventually_lowActual_local_form_le hK hy₀ hO hKo hd₂ hη' hsmall₂ (fun k ↦ (hY (!i) k).1)
    (hY₀ !i) (fun k ↦ (hY (!i) k).2.1) (hYe !i) hlim (hloc !i) (fun k ↦ (hY i k).2.1)
    (show 0 < e / 6 by positivity)
  have hEε : Tendsto (fun k ↦ E * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul E
  filter_upwards [f₁, f₂, hEε.eventually_le_const one_pos,
    hEε.eventually_le_const (show 0 < e / 2 by positivity)] with k g₂ g₃ g₄ g₅
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hs k
  have hslot := lowTestSlot_function hφ (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    hy (hKo (ball_subset_closedBall (hφ₀ h)))) hf hfs
  have hchs : ContDiff ℝ ∞ fun t ↦ graphJoinChartPhase (phase k t) :=
    ((Complex.imCLM.contDiff.comp (hphs k).fst).prodMk (Complex.reCLM.contDiff.comp (hphs k).fst)).prodMk
      ((Complex.imCLM.contDiff.comp (hphs k).snd).prodMk (Complex.reCLM.contDiff.comp (hphs k).snd))
  have g₆ := henergy g₄ (h k) (hd k) a₁ a₂ conj_lowTestSlot
    (contDiff_vanishCloseLowActualSlot (hgeo k) hκ hslot.smooth hchs)
    (fun t _ y ξ ↦ hasDerivAt_vanishCloseLowActualSlot hκ (hgeo k) hslot.smooth (hphd k t) y ξ)
    (fun t y ξ hk ↦ hslot.scale _ hk) i
  have g₇ := norm_lowActual_evolution_le hK hy₀ a₂ a₃ a₄ a₅ a₆ (Y := fun j ↦ Y j k)
    (fun j ↦ (hY j k).1) (fun j ↦ (hY j k).2.1) i
  refine g₇.trans ((add_le_add (add_le_add (g₆.trans g₅) g₂)
    (mul_le_mul_of_nonneg_left g₃ two_pos.le)).trans_eq ?_)
  dsimp only [η']
  ring

end NLW
