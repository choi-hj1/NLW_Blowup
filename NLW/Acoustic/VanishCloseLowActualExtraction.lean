module

public import NLW.Acoustic.VanishCloseLowActualBasicRows
public import NLW.Acoustic.VanishCloseLowActualEvolutionPrelimit
public import NLW.Acoustic.VanishCloseLowActualGramPrelimit
public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishCloseLowActualOrthogonal

import all NLW.Acoustic.VanishCloseLowActualAssembly
import NLW.Acoustic.VanishCloseLowActualBasic
import NLW.Acoustic.VanishCloseLowActualFree
import NLW.Acoustic.VanishCloseLowActualBounds
import NLW.Acoustic.VanishCloseLowActualLocalize
import NLW.Acoustic.VanishCloseLowActualRatio
import NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The fast limits of the signed fields of the actual members

Lemma 8.7, Lemma 8.11 and (7.1). For the actual members the hypotheses of
`exists_nonempty_vanishCloseLowFast_of_actual_rows` hold: the rows, the localization, and the
finite-scale identities of `gram` and `evolution` are proved from the residual equation. Only the
slow pairings of the position component are assumed to converge.

* `exists_nonempty_vanishCloseLowFast_of_members`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- (8.17), Lemma 8.11 and (7.1), for the field `low` of `GraphJoinPlateauLowCopyFaceData`. For
exponents above a numerical bound and for the actual members the fast-angle limits of the two signed
fields exist, after finitely many members have been removed, and they reconstruct the limit of the
position component. The slow pairings of the position component are assumed to converge in a smooth
comparison metric. -/
theorem exists_nonempty_vanishCloseLowFast_of_members :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer r κ D δ c C₁ Λ K₁ N : ℝ} {K : Set Space} {y₀ : Space} {χ χ₀ ζ σ : ℝ → ℝ}
        {ρ : Bool → ℝ × ℝ → ℂ} {u v : Bool → Bool → ℝ × ℝ → ℂ} {phase : ℕ → ℝ → WeylPhaseAmbient}
        {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
        {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ}
        {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ} (hO : 0 < outer) (L : GraphJoinPlateauLimitSymbols outer),
        IsCompact K → y₀ ∉ K → closedBall (0 : Space) (outer + 1) ⊆ K → 0 < κ → 0 ≤ δ →
        1 ≤ K₁ → 1 / 4 ≤ K₁ * √(min 1 κ) → VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ₀ →
        (∀ a, χ₀ a ∈ Icc (0 : ℝ) 1) → VanishCloseLowActualCutoff p hPc hgc χ ζ Λ →
        VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ →
        VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v →
        VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w →
        (∀ θ ∈ torusPhaseSet, ∀ y v, 2 * κ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) →
        classTwoThreshold ≤ 2 * Real.pi * N →
        ∀ {κ' : ℝ} {Bc : Metric₃} {position : Measure (Carrier outer)}, IsFiniteMeasure position →
        0 < κ' → ContDiff ℝ ∞ Bc →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ) →
        let H := fun k ↦ carrierScale (h k) δ
        (∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
          Tendsto (vanishCloseLowSlowPairing hO Bc phase H (fun k ↦ vanishCloseLowTwoPi
            (vanishCloseLowActualPosition y₀ (A k) (w k))) q) atTop
              (𝓝 (∫ x : Carrier outer, q x ∂position))) →
        let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowTwoPi (vanishCloseLowActualSigned y₀
          (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
          (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k)
          (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k))
        ∃ (k₀ : ℕ) (μ : Fin 4 → Measure (Carrier outer))
          (F : VanishCloseGapFastExtraction hO (vanishCloseLowFrozenMetric L)
            (fun k ↦ phase (k + k₀)) (fun k ↦ H (k + k₀)) (fun k ↦ θ (k + k₀))
            (fun k ↦ Y true (k + k₀)) (fun k ↦ Y false (k + k₀)) μ)
          (F' : VanishCloseLowFast L p hPc hgc δ c N (vanishCloseFiniteMeasure outer
            (position.map (lowPreCarrierMap (vanishCloseLowFrozenMetric L) Bc)) fun _ ↦ 1)),
          ∀ j, F'.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨p₁, hmain⟩ := exists_nonempty_vanishCloseLowFast_of_actual_rows
  refine ⟨max 2 p₁, le_max_left _ _, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer r κ D δ c C₁ Λ K₁ N K y₀ χ χ₀ ζ σ ρ u v
    phase A A' b b' h Θ θ B G W w hO L hK hy₀ hKo hκ hδ hK₁ hK₂ hχ hχb hC hR hu M hEll hN κ' Bc
    position hfin hκ' hBc hEllc H hpos Y
  have hp₁ : 1 < p := (le_max_left _ _).trans hp
  have Q := M.displacements
  obtain ⟨Np, hNp⟩ := exists_lowActual_profile_le hP hgc hanti
  have hper : Function.Periodic g (2 * Real.pi) := by
    have h₁ : Function.Antiperiodic g Real.pi := fun x ↦ by
      have h₂ := (hP (x + Real.pi)).comp_add_const x Real.pi
      have h₃ : (fun y ↦ P (y + Real.pi)) = fun y ↦ -P y := funext hanti
      rw [h₃] at h₂
      exact h₂.unique (hP x).neg
    exact h₁.periodic_two_mul
  obtain ⟨E, k₀, Γ, F, R, hE, hrows⟩ := Q.exists_rows hO hκ hK hy₀ hκ hp₁ hodd hP hg h₀ hanti hδ hK₁
    hχ hχb hC
  obtain ⟨Q₁⟩ := hrows (vanishCloseLowFrozenMetric L) M.scales
  have hs : Tendsto (fun k ↦ k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  have M₀ := M.comp hs
  obtain ⟨C₀, ε, hC₀, hε, hdata⟩ := M₀.displacements.exists_data hK hp₁ hodd hP hg h₀.ne'
    Real.two_pi_pos hper hδ hK₁ hχ hχb
  have hell := vanishCloseLowFrozenMetric_elliptic hEll
  have hell₁ : ∀ q ∈ weylPhaseTorus, ∀ y v,
      κ * ‖v‖ ^ 2 ≤ ⟪v, vanishCloseLowFrozenMetric L (q, y) v⟫_ℝ := fun q hq y v ↦
    (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (sq_nonneg _)).trans (hell q hq y v)
  have hB₈ : ContDiff ℝ 8 (vanishCloseLowFrozenMetric L) :=
    contDiff_vanishCloseLowFrozenMetric M₀.symbolic.smooth
  have hB₆ : ContDiff ℝ 6 (vanishCloseLowFrozenMetric L) := hB₈.of_le (by norm_num)
  have hA := vanishCloseLowActualMetric_of_symbolic (outer := outer) M₀.symbolic
    M₀.displacements.geometry
  have hphm (k : ℕ) := (M₀.scales.phase_smooth k).continuous.measurable
  -- the position component
  let X (k : ℕ) : FT → ℂ := vanishCloseLowActualPosition y₀ (A (k + k₀)) (w (k + k₀))
  obtain ⟨C₂, hC₂, hX⟩ := exists_lowActual_position_bounds (D := D) hK hy₀ hκ
  have hXb (k : ℕ) := hX (hdata k).geometry.metric (hdata k).geometry.elliptic (hdata k).smooth
    (hdata k).compact (hdata k).displacement_bracket
      ((physicalCarrierAngularProfile_le (hdata k).smooth.continuous (hdata k).compact).mono
        (hdata k).displacement_small)
  have hXfree : free_of_bounded_frequencies MFT X :=
    free_of_vanishCloseLowActualLe (fun k ↦ (hXb k).2.1) (fun k ↦ (hXb k).2.2)
      (by simpa only [mul_zero] using hε.const_mul C₂)
  have hX₀ (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : X k (t, ξ) = 0 :=
    ((hdata k).eq_zero_of_neg hP hg (vanishCloseLowActualFrame p hPc hgc χ true) ht ξ).1
  have hΛ₀ : 0 ≤ 2 * K₁ := by linarith only [hK₁]
  have hposB : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ∀ d ∈ sphere (0 : Space) 1, 0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ := fun θ hθ y _ d hd ↦ by
    rw [M₀.symbolic.frozen, real_inner_comm]
    refine lt_of_lt_of_le ?_ (hEll θ hθ y d)
    rw [mem_sphere_zero_iff_norm.1 hd]
    positivity
  refine ⟨k₀, hmain ((le_max_right _ _).trans hp) hodd hP hg h₀ heven hanti (ho := hO) (Rb := r)
    (B₀ := ContinuousLinearMap.id ℝ Space) L δ c N hN hfin hκ hB₈
    (fun q y hy ↦ M₀.symbolic.exterior _ _ _ hy) hell hκ' hBc hEllc M₀.displacements.scale_pos
    M₀.displacements.tendsto_scale hδ hE M₀.scales hA hC.smooth_quotient hC.quotient_band Q₁
    (fun k ↦ measurable_vanishCloseLowTwoPi (hXb k).1.measurable)
    (fun k t ht ξ ↦ (congrArg (_ • ·) (hX₀ k t ht _)).trans (smul_zero _))
    (free_of_bounded_frequencies_vanishCloseLowTwoPi hXfree) (fun j k hk ↦ ?_)
    (fun q hq ↦ (hpos q hq).comp hs) (fun f hf hfc hfs ↦ ?_) fun s f hf hfc hfs ↦ ?_⟩
  · exact tendsto_lowActual_cut hO hK hy₀ hκ hP hg hχ hC hdata hε M₀.support j k hk
  · exact vanishCloseLowPrelimit_gram_of_data hO hK hy₀ hKo hκ hp₁ hodd hP hg h₀.ne' hNp hC₀ hΛ₀ hχ
      hK₂ hC hR hdata hε hA hκ hB₆ hell₁ M₀.scales.phase_mem hphm M₀.angle hf hfs
  · exact vanishCloseLowPrelimit_evolution_of_data hO hK hy₀ hKo hκ hp₁ hodd hP hg h₀.ne' hNp hC₀ hΛ₀
      hχ hK₂ hC hR hu hdata M₀.deriv hε M₀.support hA hκ hB₆ hell₁ L M₀.symbolic.frozen hposB
      M₀.scales.phase_mem M₀.scales.phase_smooth M₀.symbolic.hasDerivAt_phase
      (fun e he ↦ eventually_lowActual_coefficients_close M₀.symbolic (outer + 1) he) M₀.angle _ s hf
      hfc hfs

end NLW
