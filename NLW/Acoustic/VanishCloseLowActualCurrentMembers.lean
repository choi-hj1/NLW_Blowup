module

public import NLW.Acoustic.VanishCloseLowActualCurrentCopies
public import NLW.Acoustic.VanishCloseLowActualCurrentRow
public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishCloseLowActualSequence
public import NLW.Acoustic.VanishCloseLowPreRadian
public import NLW.Acoustic.VanishClosePositiveBasic

import NLW.Acoustic.VanishCloseLowActualBasicData
import NLW.Acoustic.VanishCloseLowActualCurrentIdentity
import NLW.Acoustic.VanishCloseLowActualCurrentLimit
import NLW.Acoustic.VanishCloseLowActualCurrentSequence
import NLW.Acoustic.VanishCloseLowActualFree
import NLW.Acoustic.VanishCloseLowActualGramPrelimit
import NLW.Acoustic.VanishCloseLowActualLocalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The current of the two copies

Step 4 of the proof of Lemma 8.11. For the actual members the limit of the pairing of the velocity
with the position component, multiplied by the length of the covector, is on the low window, away
from the frequency zero, the difference of the two copies: the matrix `Ψ₀` carries the current form
of the pair (velocity, displacement) into the form with signature `(1, -1)`.

* `VanishCloseLowActualMembers.integral_current_eq`: the statement.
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
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {R outer r κ D δ c C₁ Λ K₁ N : ℝ} {L : GraphJoinPlateauLimitSymbols R} {K : Set Space}
  {y₀ : Space} {p : ℕ} {P g χ χ₀ ζ σ₀ : ℝ → ℝ} {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P}
  {hgc : Continuous g} {phase : ℕ → ℝ → WeylPhaseAmbient} {A A' : ℕ → ℝ → Space → Mat}
  {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}

/-- Step 4 of the proof of Lemma 8.11. Let `μ j` be the slow limits in the frozen metric of the
polarizations of the field `⟨ξ⟩ ŵ` and of the velocity cut off at the frequencies `η / H`, and let
`F` be an extraction of the fast limits of the two signed fields. On the window `b₀ < k < k_-` the
imaginary part of the mixed limit, multiplied by the length of the covector, is the difference of
the two copies. The cutoff `η` is small with respect to `b₀` and to the bound `D` of the metric.
-/
theorem VanishCloseLowActualMembers.integral_current_eq (hO : 0 < outer) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hanti : Function.Antiperiodic P Real.pi) (hK₁ : 1 ≤ K₁)
    (hK₂ : 1 / 4 ≤ K₁ * √(min 1 κ)) (hχ : VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ₀)
    (hχb : ∀ a, χ₀ a ∈ Icc (0 : ℝ) 1) (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ₀ ρ) {e : ℝ → ℝ} {τ : Bool → ℝ × ℝ → ℂ} {b₀ η : ℝ}
    (hT : VanishCloseLowActualCurrentCutoff p hPc hgc χ ρ b₀ e τ) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hηb : η * (4 * Real.pi * √(1 + |D|)) ≤ b₀)
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w)
    (hEll : ∀ θ ∈ torusPhaseSet, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ)
    (hN : classTwoThreshold ≤ 2 * Real.pi * N) {μ : Fin 4 → Measure (Carrier outer)}
    [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j : Fin 4, j ≠ 2 → ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      Tendsto (vanishCloseLowSlowPairing hO (vanishCloseLowFrozenMetric L) phase
        (fun k ↦ carrierScale (h k) δ) (fun k ↦ weylLpPolarization (rowsBracketField (w k))
          (vanishClosePositiveTransport η (carrierScale (h k) δ) (B k) (w k)) j) q) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂μ j))) :
    let H := fun k ↦ carrierScale (h k) δ
    let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowTwoPi (vanishCloseLowActualSigned y₀
      (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
      (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k))
    ∀ {t : ℕ → ℕ}, Tendsto t atTop atTop → ∀ {μY : Fin 4 → Measure (Carrier outer)}
      (F : VanishCloseGapFastExtraction hO (vanishCloseLowFrozenMetric L) (fun k ↦ phase (t k))
        (fun k ↦ H (t k)) (fun k ↦ θ (t k)) (fun k ↦ Y true (t k)) (fun k ↦ Y false (t k)) μY)
      {f : Ray → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | b₀ < 2 * Real.pi * x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
      let I := fun j ↦ ∫ x : Carrier outer, vanishCloseLowTest f x *
        √⟪x.val.2.2.1, vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ j
      (I 3 - I 0 - I 1) / 2 =
        (∫ x, f x ∂vanishCloseLowCopies (fun j ↦ vanishCloseLowLimitMeasure N (F.ν j)) true) -
          ∫ x, f x ∂vanishCloseLowCopies (fun j ↦ vanishCloseLowLimitMeasure N (F.ν j)) false := by
  intro H Y t ht μY F f hf hfc hfs I
  have hfs' : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} := fun x hx ↦ (hfs hx).2
  have hf₀ := vanishCloseLowAngleFunction_const hf hfs'
  obtain ⟨Np, hNp⟩ := exists_lowActual_profile_le hP hgc hanti
  have hper : Function.Periodic g (2 * Real.pi) := by
    have h₁ : Function.Antiperiodic g Real.pi := fun x ↦ by
      have h₂ := (hP (x + Real.pi)).comp_add_const x Real.pi
      have h₃ : (fun y ↦ P (y + Real.pi)) = fun y ↦ -P y := funext hanti
      rw [h₃] at h₂
      exact h₂.unique (hP x).neg
    exact h₁.periodic_two_mul
  obtain ⟨C₀, ε, hC₀, hε, hdata⟩ := M.displacements.exists_data hK hp ho hP hg h₀ Real.two_pi_pos
    hper hδ hK₁ hχ hχb
  obtain ⟨Cv, ev, hev, hvel⟩ := M.displacements.exists_velocity hK hp ho hP hg h₀ hNp hδ hC₀ hη hη₁
    hdata hε
  obtain ⟨M₀, hM₀, hangle⟩ := exists_vanishCloseLowAngle_symbol hO hK hy₀ hKo D hκ hf₀
  have hΛ₀ : 0 ≤ 2 * K₁ := by linarith only [hK₁]
  obtain ⟨Cp, ε₁, hCp, hε₁, hpos⟩ := exists_lowActual_position_gram_le (D := D) (δ := δ) (c := c) hK
    hy₀ hκ hp ho hP hg h₀ hNp hC₀ hΛ₀ hχ hK₂ hC hR hM₀
  obtain ⟨Cf, ε₂, -, hε₂, hcur⟩ := exists_lowActual_current_form_le (D := D) (δ := δ) (c := c) hK hy₀
    hκ hp ho hP hg h₀ hNp hC₀ hΛ₀ hχ hK₂ hC hR hT hb₀ hM₀ hη hηb
  -- a common subsequence with small errors
  have hs₀ : Tendsto (fun n ↦ t (F.τ n)) atTop atTop := ht.comp F.strictMono.tendsto_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hε.comp hs₀).eventually_le_const (lt_min hε₁ hε₂))
  let s (n : ℕ) : ℕ := t (F.τ (n + n₀))
  have hs : Tendsto s atTop atTop := hs₀.comp (tendsto_add_atTop_nat n₀)
  have hεs (n : ℕ) : ε (s n) ≤ min ε₁ ε₂ := hn₀ _ (Nat.le_add_left _ _)
  have hεs' : Tendsto (fun n ↦ ε (s n)) atTop (𝓝 0) := hε.comp hs
  have M₁ := M.comp hs
  have hgeo (k : ℕ) := (hdata k).geometry
  have hHm (k : ℕ) : Measurable (H k) :=
    (continuous_iff_continuousAt.2 fun t ↦ ((hgeo k).hasDerivAt_scale t).continuousAt).measurable
  have hphm (k : ℕ) : Measurable (phase k) := (M.scales.phase_smooth k).continuous.measurable
  have hell := vanishCloseLowFrozenMetric_elliptic hEll
  have hB₆ : ContDiff ℝ 6 (vanishCloseLowFrozenMetric L) :=
    (contDiff_vanishCloseLowFrozenMetric M.symbolic.smooth).of_le (by norm_num)
  have hA := vanishCloseLowActualMetric_of_symbolic (outer := outer) M₁.symbolic
    M₁.displacements.geometry
  let a (k : ℕ) : Sym := vanishCloseLowAngleSymbol hO (fun x : ℝ × Ray ↦ f x.2) (phase k) (A k) (H k)
    fun _ ↦ 0
  have ha (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 M₀ (a k) :=
    hangle (hgeo k).metric (hgeo k).elliptic (hgeo k).scale_pos (hHm k) measurable_const (hphm k)
      (M.scales.phase_mem k)
  -- the limit of the pairing of the velocity with the position component
  let v (k : ℕ) : FT → ℂ := vanishCloseLowActualCutTransport η (H k) (B k) (w k)
  let S (k : ℕ) : ℝ := (⟪Op y₀ (a k) (v k), vanishCloseLowActualPosition y₀ (A k) (w k)⟫ₗ).im
  have hε₀ (k : ℕ) : 0 ≤ ε k := (hdata k).first_small.nonneg
  have hev₀ (k : ℕ) : 0 ≤ ev k := (hvel k).2.2.2.nonneg
  have h₁ : Tendsto (fun n ↦ S (s n)) atTop (𝓝 ((I 3 - I 0 - I 1) / 2)) :=
    tendsto_lowActual_current_pairing (N := max C₀ Cv) (ε := fun n ↦ ε (s n) + ev (s n)) hO hK hy₀
      hKo hκ (fun n ↦ (hgeo (s n)).metric) (fun n ↦ (hgeo (s n)).elliptic) hA hκ hB₆ hell
      (fun n ↦ M.scales.phase_mem (s n)) (fun n ↦ hphm (s n)) (fun n ↦ (hgeo (s n)).scale_pos)
      (fun n ↦ hHm (s n)) (fun n ↦ (hdata (s n)).smooth) (fun n ↦ (hdata (s n)).compact)
      (fun n ↦ (hdata (s n)).start)
      (fun n ↦ (hdata (s n)).displacement_bracket.mono (le_max_left _ _))
      (fun n ↦ ((physicalCarrierAngularProfile_le (hdata (s n)).smooth.continuous
        (hdata (s n)).compact).mono (hdata (s n)).displacement_small).mono
          (le_add_of_nonneg_right (hev₀ _)))
      (by simpa only [add_zero, Function.comp_apply] using hεs'.add (hev.comp hs))
      (fun n ↦ (hvel (s n)).1) (fun n ↦ (hvel (s n)).2.1)
      (fun n ↦ (hvel (s n)).2.2.1.mono (le_max_right _ _))
      (fun n ↦ (hvel (s n)).2.2.2.mono (le_add_of_nonneg_left (hε₀ _)))
      (fun j hj q hq ↦ by
        have h₂ : (fun k ↦ weylLpPolarization (rowsBracketField (w k))
            (vanishClosePositiveTransport η (carrierScale (h k) δ) (B k) (w k)) j) =
              fun k ↦ weylLpPolarization (rowsBracketField (w k)) (vanishCloseLowTwoPi (v k)) j :=
          funext fun k ↦ by rw [← vanishCloseLowTwoPi_cutTransport]
        have h₃ := hμ j hj q hq
        rw [h₂] at h₃
        exact h₃.comp hs) hf hfc hfs'
  -- the forms of the signed fields
  let Yf (i : Bool) (k : ℕ) : FT → ℂ := vanishCloseLowActualSigned y₀
    (vanishCloseLowActualFrame p hPc hgc χ i) (A k) (H k) (Θ k)
    (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k)
  let Q (i : Bool) (k : ℕ) : ℝ := (⟪Op y₀ (a k) (Yf i k), Yf i k⟫ₗ).re
  have h₂ : Tendsto (fun n ↦ Q true (s n) - Q false (s n)) atTop (𝓝 ((I 3 - I 0 - I 1) / 2)) := by
    refine tendsto_of_tendsto_of_dist h₁ (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hεs'.const_mul Cf))
    rw [Real.dist_eq]
    refine hcur ((hεs n).trans (min_le_right _ _)) (hdata (s n)) (a (s n)) (ha _)
      (fun _ _ _ ↦ Complex.conj_ofReal _) fun t y ξ hz ↦ ?_
    let k₁ := H (s n) t * vanishCloseLowActualRoot (A (s n) t y) ξ
    let X : Ray := vanishCloseLowRayPoint (phase (s n) t) y ((japaneseBracket ξ)⁻¹ • ξ)
      ((2 * Real.pi)⁻¹ * k₁)
    have hX : X ∈ tsupport f := by
      by_contra hX
      refine hz ?_
      have h₃ : f X = 0 := image_eq_zero_of_notMem_tsupport hX
      change ((graphSourceCutoff hO (lt_add_one outer) y * f X : ℝ) : ℂ) = 0
      rw [h₃, mul_zero, Complex.ofReal_zero]
    have h₄ : 2 * Real.pi * X 10 = k₁ := mul_inv_cancel_left₀ Real.two_pi_pos.ne' k₁
    have h₅ := hfs hX
    simp only [mem_ofPred_eq, h₄, classTwoThreshold] at h₅
    exact ⟨h₅.1.le, h₅.2.le⟩
  have hYb (i : Bool) (n : ℕ) := (hpos ((hεs n).trans (min_le_left _ _)) (hdata (s n))).2.1 i
  have hYneg (i : Bool) (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : Yf i k (t, ξ) = 0 :=
    ((hdata k).eq_zero_of_neg hP hg (vanishCloseLowActualFrame p hPc hgc χ i) ht ξ).2
  have hYzero (i : Bool) (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) :
      vanishCloseLowTwoPi (Yf i k) (t, ξ) = 0 := by
    change (√(((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹ • Yf i k (t, adjointAngularFrequency ξ) = 0
    rw [hYneg i k t ht, smul_zero]
  have hslow (i : Bool) : Tendsto (fun n ↦ Q i (s n)) atTop
      (𝓝 (∫ x, f x ∂vanishCloseLowCopies (fun j ↦ vanishCloseLowLimitMeasure N (F.ν j)) i)) := by
    have hc := F.integral_copies (k := fun n ↦ h (t n)) (δ := δ) (fun n ↦ M.displacements.scale_pos _)
      (M.displacements.tendsto_scale.comp ht) hδ
      (fun n t ht ξ ↦ hYzero true _ t ht ξ)
      (fun n t ht ξ ↦ hYzero false _ t ht ξ) hN hf hfs' i
    rw [hc]
    have h₃ := (F.tendsto_lowActualSlow (if i then 0 else 1) (contDiff_vanishCloseLowTest hf)).comp
      (tendsto_add_atTop_nat n₀)
    have h₄ := tendsto_vanishCloseLowAngle_form (ho := hO) (Θ := fun _ _ ↦ 0)
      (θ := fun _ _ ↦ Circle.exp 0) (H := fun n ↦ H (s n)) (u := fun n ↦ Yf i (s n)) hK hy₀ hKo hκ
      (fun n ↦ (hgeo (s n)).metric) (fun n ↦ (hgeo (s n)).elliptic) hA hκ hB₆ hell
      (fun n ↦ M.scales.phase_mem (s n)) (fun n ↦ hphm (s n)) (fun n ↦ (hgeo (s n)).scale_pos)
      (fun n ↦ hHm (s n)) (fun _ ↦ measurable_const) (fun _ _ ↦ rfl) hf₀
      (fun n a ↦ max 1 (Real.log (1 / H (s n) a))) (fun n ↦ hYneg i (s n))
      (free_of_vanishCloseLowActualLe (fun n ↦ (hYb i n).2.1) (fun n ↦ (hYb i n).2.2)
        (by simpa only [mul_zero] using hεs'.const_mul Cp)) fun n ↦ (hYb i n).2.1
    have h₅ := h₃.sub h₄
    rw [sub_zero] at h₅
    refine h₅.congr fun n ↦ ?_
    cases i <;> exact sub_sub_cancel _ _
  exact tendsto_nhds_unique h₂ ((hslow true).sub (hslow false))

end NLW
