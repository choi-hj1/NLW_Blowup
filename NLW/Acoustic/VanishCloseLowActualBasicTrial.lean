module

public import NLW.Acoustic.FinalAssemblySequences

import NLW.Acoustic.VanishCloseAssembleFaceRestrict
import NLW.Acoustic.VanishCloseFixedRowsRealized
import NLW.Acoustic.VanishCloseLowActualAssemble
import NLW.Acoustic.VanishCloseLowActualDifference
import NLW.Acoustic.VanishCloseLowActualMemberFields
import NLW.Acoustic.VanishCloseLowActualShiftPair
import NLW.Acoustic.VanishCloseLowActualTrial
import NLW.Acoustic.VanishCloseLowLimitFace
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The low system for the basic sequences of the realized trial

Lemma 8.7, Lemma 8.11 and (7.1), and Section 8.11, Corollary 7.2. For the basic sequences of the
realized trial the limits of the low system exist for the position measure of every extraction, and
on the window `b < k / (2 π) < k_- / (2 π)` the difference of the two copies is the current of the
extraction, if the cutoff level of the velocity is small.

* `exists_finalAssemblyBasicLow_trial`: the input `FinalAssemblyBasicLow`, that is the field `low` of
  `VanishCloseAssembleBasicInputs`, for all exponents above a numerical bound.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

/-- Lemma 8.11, for the basic sequences of the realized trial. The tests are normalized in the
bracket norm, have vanishing residual and vanish in `L²`, and the scales tend to zero. The other
hypotheses are the realized trial data, the base inputs, the regularity and ellipticity of the
comparison metric, and that the exponent is odd and above a numerical bound. The radius `outer` of
the tests is arbitrary. -/
theorem exists_finalAssemblyBasicLow_trial :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
      [Measure.IsAddHaarMeasure (volume : Measure G)] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]
      [Measure.IsAddHaarMeasure (volume : Measure Y)] {p : ℕ}
      {δ h₀ a r R₀ ε w M t₀ b₀ μ₀ q outer radius c L₁ L₂ : ℝ} (ho : 0 < outer) {rate : ℝ × ℝ}
      {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
      {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
      p₀ ≤ p → Odd p → (hPc : Continuous P) → (hgc : Continuous g) →
      (hq : 0 < q) → (hqr : q < r) → (hrR : r ≤ R₀) → (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base) →
      (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P g corr wave
        t₀ h₀ b₀ μ₀) → 0 < w → 0 < κ → ContDiff ℝ ∞ Bcomp →
      (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) → ∀ {η : ℝ}, 0 < η →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
        ((z.1 • rate, acousticScale h δ z.1), z)
      let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
        (P ∘ graphTrialBallFastAngle eW)
        (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
          graphTrialClock rate h δ
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let U := weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)
      let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
      ∀ (h : ℕ → ℝ) (u : ℕ → U),
        (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
          IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
          (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
        FinalAssemblyBasicLow ho L Bcomp p hPc hgc δ c rate L₁ L₂ h (fun n ↦ levelCoordinateTest (u n))
          (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates) := by
  obtain ⟨p₀, hp₀, hmain⟩ := exists_lowActual_assemble
  refine ⟨p₀, hp₀, ?_⟩
  intro G Y _ _ _ _ _ _ _ _ _ _ _ _ p δ h₀ a r R₀ ε w M t₀ b₀ μ₀ q outer radius c L₁ L₂ ho rate eG eW base P g
    corr wave Bcomp κ hp hodd hPc hgc hq hqr hrR hA hData hw hκ hBc hell η hη ψ Φ B d W V U L h u hu hh₀ hres
    hl₂
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  obtain ⟨hP, hg, hP₀, heven, hanti⟩ : (∀ θ, HasDerivAt P (g θ) θ) ∧
      (∀ θ, HasDerivAt g (-(P θ ^ p)) θ) ∧ 0 < P 0 ∧ Function.Even P ∧ Antiperiodic P Real.pi := by
    rcases hData with ⟨-, -, h₁, -, h₂, h₃, h₄, h₅, -⟩
    exact ⟨h₂, h₃, h₁, h₄, h₅⟩
  have hp₁ : 1 < p := one_lt_two.trans_le (hp₀.trans hp)
  -- the coefficients and the residual
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  have hop (n : ℕ) := graph_join_realized_coordinate_operator
    (V := graphJoinPhysicalPotential (h n) δ (W (h n)) V) (hcoeff (h n) (hu n).1).2.1
    (hcoeff (h n) (hu n).1).2.2 (u n).property.1 c
  have hres' : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
      (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d (h n) i j ∘ levelPhysicalCoordinates)
      (graphJoinPhysicalPotential (h n) δ (W (h n)) V ∘ levelPhysicalCoordinates) c
        (levelCoordinateTest (u n)))) atTop (𝓝 0) :=
    hres.congr fun n ↦ congrArg scalarL2Norm (hop n).symm
  have hstart (n : ℕ) (x : CT) (hx : x ∈ tsupport (levelCoordinateTest (u n))) : t₀ + 2 * η < x.1 :=
    not_not.1 fun hn ↦ levelCoordinateTest_notMem_tsupport (u n) hn x.2 hx
  -- the members
  obtain ⟨K, y₀, κ₁, D, hK, hy₀, hKo, hκ₁, hEll, hmem⟩ :=
    exists_lowActual_trial_members hq hqr hrR hA hData hw hη outer (outer + 1)
  let β : ℝ := 2 * Real.pi * (1 / 100)
  have hβ : 0 < β := by positivity
  have hD : 0 < 4 * Real.pi * √(1 + |D|) := by positivity
  refine ⟨1 / 100, by norm_num, ?_, min 1 (β / (4 * Real.pi * √(1 + |D|))),
    lt_min one_pos (div_pos hβ hD), ?_⟩
  · unfold classTwoThreshold
    linarith only [Real.pi_lt_four]
  intro η' hη' ϑ μ p' m A N hN
  obtain ⟨E⟩ := A.extraction
  let σ (n : ℕ) : ℕ := ϑ (E.τ n)
  have hσ : Tendsto σ atTop atTop := (A.strictMono.comp E.strictMono).tendsto_atTop
  have hscale : Tendsto (fun n ↦ carrierScale (h (σ n)) δ (t₀ + 2 * η)) atTop (𝓝 0) := by
    have h₁ := (hh₀.comp hσ).mul_const (Real.exp (-δ * (t₀ + 2 * η)))
    rwa [zero_mul] at h₁
  have Q := (hmem c 1 (fun n ↦ h (σ n)) (fun _ ↦ t₀ + 2 * η) (fun n ↦ levelCoordinateTest (u (σ n)))
    (fun n ↦ (hu _).1) (fun _ ↦ le_rfl) hscale
    (fun n ↦ ⟨(hu _).2.2.1, (hu _).2.2.2.1, fun x hx ↦ ((hu _).2.2.2.2 x hx).2⟩) (fun n ↦ hstart _)
    (fun n ↦ (hu _).2.1.le) (hl₂.comp hσ) (hres'.comp hσ)).mono_radius
      (le_add_of_nonneg_right zero_le_one : outer ≤ outer + 1)
  have hη₁ : η' ≤ 1 := hη'.2.trans (min_le_left _ _)
  have hηβ : η' * (4 * Real.pi * √(1 + |D|)) ≤ β :=
    (le_div_iff₀ hD).1 (hη'.2.trans (min_le_right _ _))
  -- the slow limits
  have hfin (j : Fin 4) : IsFiniteMeasure (μ j) := by
    have := E.isFiniteMeasure j
    rw [← E.map_snd j]
    exact Measure.isFiniteMeasure_map _ _
  have hμ (j : Fin 4) (q' : WeylTestAmbient → ℝ) (hq' : ContDiff ℝ ∞ q') := (E.tendsto_slow j hq').congr
    fun n ↦ (vanishCloseLowSlowPairing_basic_shift ho Bcomp rate L₁ L₂ δ η' (s := fun _ ↦ 0)
      (a := fun _ ↦ t₀ + 2 * η) (c := fun _ ↦ t₀ + 2 * η) (fun _ ↦ (zero_add _).symm) (fun n ↦ h (σ n))
      (fun n i ↦ B (h (σ n)) i ∘ levelPhysicalCoordinates) (fun n ↦ levelCoordinateTest (u (σ n))) j q'
        n).symm
  have hunit (j : Fin 4) := ae_unit_direction_and_faces_of_forward (ho := ho) (B := Bcomp)
    Q.displacements.scale_pos Q.displacements.tendsto_scale hδ.le
    (Q.basic_facts hK hp₁ hodd hP hg hP₀.ne' hanti hδ.le hη'.1 hη₁ j).2.1 (hμ j)
  obtain ⟨F, hF⟩ := hmain hp hodd hP hg hP₀ heven hanti ho L hK hy₀ hKo hκ₁ hδ.le hEll hκ hBc hell hβ
    hη'.1 hη₁ hηβ hN Q hfin fun j _ ↦ hμ j
  -- the current
  have hsum (T : (Carrier outer) → Prop) (h₀ : ∀ᵐ x ∂μ 0, T x) (h₁ : ∀ᵐ x ∂μ 1, T x) :
      (∀ᵐ x ∂p', T x) ∧ ∀ᵐ x ∂m, T x := by
    have h : ∀ᵐ x ∂(p' + m), T x := by
      rw [A.sum]
      exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h₀, h₁⟩) _
    exact ae_add_measure_iff.mp h
  obtain ⟨hpd, hmd⟩ := hsum _ (hunit 0).1 (hunit 1).1
  obtain ⟨hpf, hmf⟩ := hsum _ (hunit 0).2 (hunit 1).2
  have := A.finite_plus
  have := A.finite_minus
  refine ⟨F, fun f hf hfc hfs ↦ ?_⟩
  exact (integral_lowActual_current_difference L hBc.continuous Q.symbolic.frozen Q.symbolic.smooth hfin
    hpd hpf hmd hmf A.difference hf fun x hx ↦ (hfs hx).2).trans (hF f hf hfc fun x hx ↦
      ⟨mul_lt_mul_of_pos_left (hfs hx).1 Real.two_pi_pos, (hfs hx).2⟩)

end NLW
