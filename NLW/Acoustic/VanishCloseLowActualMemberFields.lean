module

public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.VanishCloseLowActualCurrentLimit
import NLW.Acoustic.VanishCloseLowActualBasicData
import NLW.Acoustic.VanishCloseLowActualBounds
import NLW.Acoustic.VanishCloseLowActualCurrentSequence
import NLW.Acoustic.VanishCloseLowActualCycle
import NLW.Acoustic.VanishCloseLowActualFree
import NLW.Acoustic.VanishCloseLowActualSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The basic pair of the actual members

Section 8.11 and Section 8.8, Lemma 8.11. For the actual members the field `⟨ξ⟩ ŵ` and the velocity
cut off at the frequencies `η / h`, and their polarizations, vanish at negative times, are bounded
in `L²` and leave every bounded set of frequencies.

* `exists_lowActual_cutoffProfile`: the cutoff functions.
* `VanishCloseLowActualMembers.basic_facts`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Mat" => (Space →L[ℝ] Space)
local notation "𝓟" => physicalCarrierAngularProfile

/-- For every level there is a cutoff profile with values in `[0, 1]`. -/
theorem exists_lowActual_cutoffProfile {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ χ : ℝ → ℝ, VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ ∧ ∀ a, χ a ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun a ↦ Real.smoothTransition (2 - a / K₁), ⟨Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const K₁)), fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
      fun a ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · have h : a / K₁ ≤ 1 := (div_le_one hK₁).2 ha
    exact Real.smoothTransition.one_of_one_le (by linarith only [h])
  · have h : 2 ≤ a / K₁ := (le_div_iff₀ hK₁).2 ha
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [h])

variable {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {outer r : ℝ} {K : Set Space} {y₀ : Space}
  {κ D δ c C₁ : ℝ} {p : ℕ} {P g : ℝ → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ}
  {w : ℕ → CT → ℂ}

/-- The polarizations of the pair `(⟨ξ⟩ ŵ, P₁ D w)` of the actual members are measurable, vanish at
negative times, are bounded in `L²` and leave every bounded set of frequencies. -/
theorem VanishCloseLowActualMembers.basic_facts (hK : IsCompact K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hanti : Function.Antiperiodic P Real.pi) (hδ : 0 ≤ δ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w)
    (j : Fin 4) :
    let X := fun k ↦ weylLpPolarization (rowsBracketField (w k))
      (vanishClosePositiveTransport η (carrierScale (h k) δ) (B k) (w k)) j
    (∀ k, Measurable (X k)) ∧ (∀ k t, t < 0 → ∀ ξ, X k (t, ξ) = 0) ∧
      free_of_bounded_frequencies MFT X := by
  intro X
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
  obtain ⟨Np, hNp⟩ := exists_lowActual_profile_le hP hgc hanti
  have hper : Function.Periodic g (2 * Real.pi) := by
    have h₁ : Function.Antiperiodic g Real.pi := fun x ↦ by
      have h₂ := (hP (x + Real.pi)).comp_add_const x Real.pi
      have h₃ : (fun y ↦ P (y + Real.pi)) = fun y ↦ -P y := funext hanti
      rw [h₃] at h₂
      exact h₂.unique (hP x).neg
    exact h₁.periodic_two_mul
  obtain ⟨χ, hχ, hχb⟩ := exists_lowActual_cutoffProfile one_pos
  obtain ⟨C₀, ε, hC₀, hε, hdata⟩ := M.displacements.exists_data hK hp ho hP hg h₀ Real.two_pi_pos
    hper hδ le_rfl hχ hχb
  obtain ⟨Cv, ev, hev, hvel⟩ := M.displacements.exists_velocity hK hp ho hP hg h₀ hNp hδ hC₀ hη hη₁
    hdata hε
  let z (k : ℕ) : FT → ℂ := vanishCloseLowActualBracket (w k)
  let v (k : ℕ) : FT → ℂ := vanishCloseLowActualCutTransport η (carrierScale (h k) δ) (B k) (w k)
  let Q (k : ℕ) : FT → ℂ := weylLpPolarization (z k) (v k) j
  have hX : X = fun k ↦ vanishCloseLowTwoPi (Q k) := funext fun k ↦ by
    dsimp only [X, Q, z, v]
    rw [← weylLpPolarization_vanishCloseLowTwoPi, vanishCloseLowTwoPi_cutTransport,
      vanishCloseLowTwoPi_bracket]
  have hz (k : ℕ) := lowActual_bracket_le (hdata k).smooth (hdata k).compact
    (hdata k).displacement_bracket ((physicalCarrierAngularProfile_le (hdata k).smooth.continuous
      (hdata k).compact).mono (hdata k).displacement_small)
  have hz₀ (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : z k (t, ξ) = 0 := by
    change _ * 𝓟 (w k) (t, ξ) = 0
    rw [physicalCarrierAngularProfile_eq_zero (fun y ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ lt_asymm ht ((hdata k).start _ hm)) ξ, mul_zero]
  have hm (k : ℕ) : Measurable (Q k) := by
    have h₁ := (hz k).1.measurable
    have h₂ := (hvel k).1.measurable
    dsimp only [Q]
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₁.add h₂
    · exact h₁.add (h₂.const_smul (-Complex.I))
  have hneg (k : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : Q k (t, ξ) = 0 := by
    have h₁ := hz₀ k t ht ξ
    have h₂ : v k (t, ξ) = 0 := (hvel k).2.1 t ht.le ξ
    dsimp only [Q]
    fin_cases j
    · exact h₁
    · exact h₂
    · exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)
    · change z k (t, ξ) + -Complex.I * v k (t, ξ) = 0
      rw [h₁, h₂, mul_zero, add_zero]
  have hsize (k : ℕ) := polarization_facts ((hz k).2.1.mono (le_max_left C₀ Cv))
    ((hz k).2.2.mono (le_add_of_nonneg_right (hvel k).2.2.2.nonneg))
    ((hvel k).2.2.1.mono (le_max_right C₀ Cv))
    ((hvel k).2.2.2.mono (le_add_of_nonneg_left (hz k).2.2.nonneg)) j
  rw [hX]
  refine ⟨fun k ↦ measurable_vanishCloseLowTwoPi (hm k), fun k t ht ξ ↦ ?_,
    free_of_bounded_frequencies_vanishCloseLowTwoPi (free_of_vanishCloseLowActualLe
      (fun k ↦ (hsize k).1) (fun k ↦ (hsize k).2) (by
        have h₁ := hε.add hev
        have h₂ := h₁.add h₁
        simpa only [add_zero] using h₂))⟩
  exact (congrArg (_ • ·) (hneg k t ht _)).trans (smul_zero _)

end NLW
