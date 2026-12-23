module

public import NLW.Acoustic.VanishCloseAssembleFaceTrialBalances

import NLW.Acoustic.VanishCloseFixedRowsFailure
import NLW.Acoustic.VanishCloseFixedRowsFailureSequence
import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite-scale transport identity for the failure sequences

(8.13), at finite scale, and Section 8.11: the tests of a failure sequence have large norm one,
vanishing residual and vanish in `L²`, so their gradients and velocities are bounded and their
forcings tend to zero.

* `GraphJoinFailureSequence.vanishCloseAssembleBalances_of_coefficients`: for converging coefficients.
* `vanishCloseAssembleBalances_failure_trial`: for the realized trial, with tests in a ball of any radius.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- (8.13), at finite scale, for a failure sequence with uniform energy bounds whose coefficients
converge to symbols `L` with the rates of the phase. The support radius `r` of the smooth
coefficients is arbitrary. -/
theorem vanishCloseAssembleBalances_of_coefficients (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hΩ : L.Ω = graphJoinTorusRate rate L₁ L₂) (r : ℝ) {r₀ : ℝ}
    (hco : AssembleCoefficients L r₀ (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ n)})
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0)
      (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0)) :
    VanishCloseAssembleBalances L r δ S.cStar (fun n ↦ carrierScale (S.k (S.σ n)) δ)
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (fun n ↦ S.v (S.σ n))
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) := by
  have hσ := S.strictMono.tendsto_atTop
  have hE (n : ℕ) := hF _ (S.mem n).1
  have hlarge (n : ℕ) : adjointLargeNorm (carrierScale (S.k n) δ) (S.v n) = 1 := (S.mem n).2.2.2
  obtain ⟨E, hE'⟩ := S.tendsto_residual.bddAbove_range
  have hR (n : ℕ) : scalarL2Norm ((F (S.h n)).operator δ 0 1 (S.k n) 0 S.cStar (S.v n)) ≤ max E 0 :=
    (hE' (mem_range_self n)).trans (le_max_left _ _)
  let K₁ := √((4 * (1 + (3 : ℝ) * J + c₁ ^ 2 + J) + 3 * J ^ 2 * ((3 : ℝ) + 1)) * (2 + max E 0))
  have hT (n : ℕ) : scalarL2Norm (scalarTransport ((F (S.h n)).B δ 0 1 (S.k n) 0) (S.v n)) ≤ K₁ :=
    scalarL2Norm_transport_le_of_large (F (S.h n)) hδ (hE n) hc₀ S.cStar_mem (S.k_pos n)
      (S.v_isAdjointTest n).1 (S.v_isAdjointTest n).2.1 (hlarge n) (le_max_right _ _) (hR n)
  have hbr (n : ℕ) : adjointBracketNorm (S.v n) ≤ 1 := by
    have h₁ := hlarge n
    unfold adjointLargeNorm at h₁
    linarith only [h₁, show 0 ≤ scalarL2Norm (scalarTimeDeriv (S.v n)) from scalarL2Norm_nonneg _,
      show 0 ≤ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n) from scalarL2Norm_nonneg _]
  have hk₀ := S.tendsto_k.comp hσ
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hk₀.eventually_le_const one_pos)
  have hshift : Tendsto (fun n ↦ n + m) atTop atTop := tendsto_add_atTop_nat m
  let ι (n : ℕ) : ℕ := S.σ (n + m)
  have hι : Tendsto ι atTop atTop := hσ.comp hshift
  have hH₀ (n : ℕ) (t : ℝ) : carrierScale (S.k n) δ t ≠ 0 := (mul_pos (S.k_pos n) (Real.exp_pos _)).ne'
  have hHc (n : ℕ) : Continuous (carrierScale (S.k n) δ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hV₀ (n : ℕ) : Continuous ((F (S.h n)).V₀ δ (S.k n)) :=
    (hE n).continuous_rapid.comp (continuous_const.div (continuous_const.mul (hHc n))
      fun t ↦ mul_ne_zero hδ.ne' (hH₀ n t))
  have hforce (n : ℕ) := continuous_rowsForcing (c := S.cStar) (W₀ := (F (S.h n)).W₀ δ 0 1 (S.k n) 0)
    (fun i ↦ (hE n).smooth_drift _ (S.k_pos n) 0 i) (fun i j ↦ (hE n).smooth_metric _ (S.k_pos n) 0 i j)
    (S.v_isAdjointTest n).1 (S.v_isAdjointTest n).2.1 (hHc n) (hH₀ n) (hV₀ n)
  have hle (n : ℕ) : scalarL2Norm (rowsForcing ((F (S.h n)).B δ 0 1 (S.k n) 0) ((F (S.h n)).b δ 0 1 (S.k n) 0)
      (carrierScale (S.k n) δ) ((F (S.h n)).V₀ δ (S.k n)) ((F (S.h n)).W₀ δ 0 1 (S.k n) 0) S.cStar (S.v n)) ≤
        scalarL2Norm ((F (S.h n)).operator δ 0 1 (S.k n) 0 S.cStar (S.v n)) +
          (J + S.cStar ^ 2) * scalarL2Norm (S.v n) :=
    scalarL2Norm_rowsForcing_le (hE n).nonneg ((hE n).continuous_slow _ (S.k_pos n) 0)
      (fun x _ ↦ (hE n).slow_bound _ (S.k_pos n) 0 x) (S.v_isAdjointTest n).1.continuous
      (S.v_isAdjointTest n).2.1 (hforce n).1 (hforce n).2
  have hF₀ : Tendsto (fun n ↦ scalarL2Norm (rowsForcing ((F (S.h (ι n))).B δ 0 1 (S.k (ι n)) 0)
      ((F (S.h (ι n))).b δ 0 1 (S.k (ι n)) 0) (carrierScale (S.k (ι n)) δ) ((F (S.h (ι n))).V₀ δ (S.k (ι n)))
      ((F (S.h (ι n))).W₀ δ 0 1 (S.k (ι n)) 0) S.cStar (S.v (ι n)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ scalarL2Norm_nonneg _) (fun n ↦ hle (ι n)) ?_
    have h₁ := (S.tendsto_residual.comp hι).add ((S.tendsto_l2.comp hι).const_mul (J + S.cStar ^ 2))
    rw [mul_zero, add_zero] at h₁
    exact h₁
  have hflow (n : ℕ) : AssembleFlow δ L.Ω (carrierScale (S.k (ι n)) δ)
      (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n))) := by
    rw [hΩ]
    exact assembleFlow_rebased (S.k (ι n)) δ rate L₁ L₂ (S.s (ι n))
  have hsupp (n : ℕ) (x : CT) (hx : x ∈ tsupport (S.v (ι n))) :
      0 ≤ x.1 ∧ x.1 ∈ {t : ℝ | 0 ≤ t ∧ a ≤ t + S.s (ι n)} := by
    have h₁ := ((S.v_isAdjointTest (ι n)).2.2 x hx).1.le
    have h₂ : a < x.1 + S.s (ι n) := by
      by_contra hn
      exact S.notMem_tsupport_fixedRows (ι n) hn x.2 hx
    exact ⟨h₁, h₁, h₂.le⟩
  have hsat (n : ℕ) : lpNorm (fun z : ST ↦ carrierR (carrierScale (S.k (ι n)) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport
        ((F (S.h (ι n))).B δ 0 1 (S.k (ι n)) 0) (S.v (ι n))) z) 2
          ((volume : Measure ℝ).prod volume) ≤ max 1 K₁ :=
    ((lpNorm_carrierR_velocity_le (H := carrierScale (S.k (ι n)) δ)
      (fun t ↦ mul_pos (S.k_pos (ι n)) (Real.exp_pos (-δ * t)))
      (fun i ↦ (hE (ι n)).smooth_drift _ (S.k_pos (ι n)) 0 i) (S.v_isAdjointTest (ι n)).1
      (S.v_isAdjointTest (ι n)).2.1).trans (hT (ι n))).trans (le_max_right 1 K₁)
  have key : VanishCloseAssembleBalances L r δ S.cStar (fun n ↦ carrierScale (S.k (ι n)) δ)
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n))) (fun n ↦ S.v (ι n))
      (fun n ↦ (F (S.h (ι n))).B δ 0 1 (S.k (ι n)) 0) :=
    fun {_} hG ↦ NLW.vanishCloseAssembleBalances_of_coefficients
      (S := fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (ι n)}) (g := fun n ↦ (F (S.h (ι n))).b δ 0 1 (S.k (ι n)) 0)
      (V₀ := fun n ↦ (F (S.h (ι n))).V₀ δ (S.k (ι n))) (W₀ := fun n ↦ (F (S.h (ι n))).W₀ δ 0 1 (S.k (ι n)) 0)
      (N := max 1 K₁) r hδ (fun n ↦ ⟨S.k_pos _, hm _ (Nat.le_add_left m n)⟩) (S.tendsto_k.comp hι) hflow
      (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t) (hco.comp hshift)
      (fun n ↦ (S.v_isAdjointTest (ι n)).1) (fun n ↦ (S.v_isAdjointTest (ι n)).2.1) hsupp
      (fun n ↦ hV₀ (ι n)) (fun n ↦ (hbr (ι n)).trans (le_max_left _ _)) hsat hF₀ hG
  exact fun {_} hG ↦ VanishCloseAssembleBalances.of_shift
    (H := fun n ↦ carrierScale (S.k (S.σ n)) δ)
    (θ := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (v := fun n ↦ S.v (S.σ n))
    (D := fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) m key hG

end GraphJoinFailureSequence

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r₁ R ε w M : ℝ} {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ q c₀ c₁ outer : ℝ} {ho : 0 < outer}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- (8.13), at finite scale, for the failure sequences of the realized trial with nonnegative
shifts. The radius `outer` of the tests and the support radius `r` of the smooth coefficients are
arbitrary. -/
theorem vanishCloseAssembleBalances_failure_trial (hq : 0 < q) (hqr : q < r₁) (hrR : r₁ ≤ R)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r₁ R ε w M P v corr wave
      t₀ h₀ b μ) (hw : 0 < w) (hc₀ : 0 ≤ c₀) {η : ℝ} (hη : 0 < η) (r : ℝ) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp F
        (fun h s a i j y ↦ d h i j (a + s, y)),
      VanishCloseAssembleBalances (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) r δ S.cStar
        (fun n ↦ carrierScale (S.k (S.σ n)) δ)
        (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (fun n ↦ S.v (S.σ n))
        (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) := by
  intro ψ Φ B d W V F S
  have hδ : 0 < δ := hA.2.2.1
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  have hh (n : ℕ) : S.h (S.σ n) ∈ Ioo (0 : ℝ) h₀ := (S.mem (S.σ n)).1
  have hco := assembleCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη
    (h := fun n ↦ S.h (S.σ n)) (s := fun n ↦ S.s (S.σ n)) hh
    (S.tendsto_k.comp S.strictMono.tendsto_atTop)
    (fun n i ↦ (hcoeff _ (hh n)).2.1 i) (fun n i j ↦ (hcoeff _ (hh n)).2.2 i j)
  have he (n : ℕ) := graphJoinFrozenProfiles_eq_fixedRows (s := S.s (S.σ n)) (hh n).1 hδ
    (B (S.h (S.σ n))) (d (S.h (S.σ n))) (W (S.h (S.σ n))) V
  have hD : (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) = fun n i x ↦
      B (S.h (S.σ n)) i (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).1
  have hd : (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0) = fun n i j x ↦
      d (S.h (S.σ n)) i j (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).2
  have hco' : AssembleCoefficients (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) r₁
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ {t | 0 ≤ t ∧ t₀ + 2 * η ≤ t + S.s (S.σ n)})
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0)
      (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0) := by
    rw [hD, hd]
    exact hco
  exact fun {_} hG ↦ S.vanishCloseAssembleBalances_of_coefficients hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) rfl r
    hco' hG

end Trial

end NLW
