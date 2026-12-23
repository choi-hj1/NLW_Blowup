module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.GraphJoinFrozenProfiles
public import NLW.Acoustic.VanishCloseAssembleFaceTrialCoefficients

import NLW.Acoustic.VanishCloseFixedRowsFailure
import NLW.Acoustic.VanishCloseFixedRowsFailureSequence
import NLW.Acoustic.VanishCloseFixedRowsRealized
import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.VanishCloseRowsEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale transport identity for the sequences of the realized trial

(8.13), at finite scale. The statement `VanishCloseAssembleBalances` holds for the basic sequences
of the realized trial; the failure sequences are in `VanishCloseAssembleFaceFailureBalances`.

* `assembleFlow_rebased`: the rebased phases follow the flow of the limiting rates.
* `vanishCloseAssembleBalances_of_basic`: basic sequences with converging coefficients.
* `vanishCloseAssembleBalances_basic_trial`: basic sequences of the realized trial.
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
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The scales `k e^{-δ t}` and the rebased phases follow the flow with the rates of the torus. -/
theorem assembleFlow_rebased (k δ : ℝ) (rate : ℝ × ℝ) (L₁ L₂ s : ℝ) :
    AssembleFlow δ (graphJoinTorusRate rate L₁ L₂) (carrierScale k δ)
      (graphJoinLargeRebasedPhase rate L₁ L₂ s) := by
  refine ⟨fun t ↦ ?_, fun t ↦ (graphJoinLargeRebasedPhase_flow rate L₁ L₂ s t).2⟩
  have h : HasDerivAt (fun a ↦ k * Real.exp (-δ * a)) (k * (Real.exp (-δ * t) * -δ)) t := by
    have h₁ : HasDerivAt (fun a ↦ -δ * a) (-δ) t :=
      ((hasDerivAt_id' t).const_mul (-δ)).congr_deriv (mul_one _)
    exact (h₁.exp).const_mul k
  exact h.congr_deriv (by rw [carrierScale]; ring)

/-- The scales are at most one from an index on, so the statement may be shifted. -/
theorem VanishCloseAssembleBalances.of_shift {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {r δ c : ℝ}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → WeylPhaseAmbient} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ} (m : ℕ)
    (h : VanishCloseAssembleBalances L r δ c (fun n ↦ H (n + m)) (fun n ↦ θ (n + m)) (fun n ↦ v (n + m))
      fun n ↦ D (n + m)) : VanishCloseAssembleBalances L r δ c H θ v D := fun {_} hG ↦ by
  obtain ⟨C, hC, hb⟩ := h hG
  refine ⟨C, hC, fun {_} h₀ h₁ {_ _} hP ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hb h₀ h₁ hP)
  refine eventually_atTop.mpr ⟨n₀ + m, fun n hn ↦ ?_⟩
  have h₂ := hn₀ (n - m) (by omega)
  dsimp only at h₂
  rwa [Nat.sub_add_cancel (by omega)] at h₂

/-- (8.13), at finite scale, for a basic sequence: the scales `h n` tend to zero, the coefficients
converge to symbols `L` with the rates of the phase, the tests have bracket norm at most one,
bounded saturated velocity, vanishing residual and vanish in `L²`. -/
theorem vanishCloseAssembleBalances_of_basic {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {rate : ℝ × ℝ}
    {L₁ L₂ : ℝ} (hΩ : L.Ω = graphJoinTorusRate rate L₁ L₂) (r : ℝ) {r₀ δ c J K : ℝ} (hδ : 0 < δ) (hJ : 0 ≤ J)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0)) {S : ℕ → Set ℝ}
    {D : ℕ → Fin 3 → CT → ℝ} {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : AssembleCoefficients L r₀ (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hc : ∀ n, HasCompactSupport (v n))
    (hvS : ∀ n, ∀ x ∈ tsupport (v n), 0 ≤ x.1 ∧ x.1 ∈ S n) (hbr : ∀ n, adjointBracketNorm (v n) ≤ 1)
    {V₀ : ℕ → ℝ → ℝ} (hV : ∀ n, Continuous (V₀ n)) {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n))
    (hWb : ∀ n x, |W₀ n x| ≤ J)
    (hsat : ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ K)
    (hres : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V₀ n x.1 + W₀ n x) c (v n))) atTop (𝓝 0))
    (hl₂ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0)) :
    VanishCloseAssembleBalances L r δ c (fun n ↦ carrierScale (h n) δ)
      (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) v D := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hh₀.eventually_le_const one_pos)
  have hshift : Tendsto (fun n ↦ n + m) atTop atTop := tendsto_add_atTop_nat m
  have hH₀ (n : ℕ) (t : ℝ) : carrierScale (h n) δ t ≠ 0 := (mul_pos (hh n) (Real.exp_pos _)).ne'
  have hHc (n : ℕ) : Continuous (carrierScale (h n) δ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hforce (n : ℕ) := continuous_rowsForcing (c := c) (W₀ := W₀ n) (hco.drift_smooth n)
    (hco.metric_smooth n) (hv n) (hc n) (hHc n) (hH₀ n) (hV n)
  have hle (n : ℕ) := scalarL2Norm_rowsForcing_le hJ (hWc n) (fun x _ ↦ hWb n x) (hv n).continuous (hc n)
    (hforce n).1 (hforce n).2
  have hlim := hres.add (hl₂.const_mul (J + c ^ 2))
  rw [mul_zero, add_zero] at hlim
  have hF : Tendsto (fun n ↦ scalarL2Norm (rowsForcing (D n) (g n) (carrierScale (h n) δ) (V₀ n) (W₀ n) c
      (v n))) atTop (𝓝 0) := squeeze_zero (fun n ↦ scalarL2Norm_nonneg _) hle hlim
  have hflow (n : ℕ) : AssembleFlow δ L.Ω (carrierScale (h (n + m)) δ)
      (graphJoinLargeRebasedPhase rate L₁ L₂ 0) := by
    rw [hΩ]
    exact assembleFlow_rebased (h (n + m)) δ rate L₁ L₂ 0
  have key : VanishCloseAssembleBalances L r δ c (fun n ↦ carrierScale (h (n + m)) δ)
      (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ v (n + m)) (fun n ↦ D (n + m)) :=
    fun {_} hG ↦ vanishCloseAssembleBalances_of_coefficients (S := fun n ↦ S (n + m))
      (g := fun n ↦ g (n + m)) (V₀ := fun n ↦ V₀ (n + m)) (W₀ := fun n ↦ W₀ (n + m)) (N := max 1 K) r hδ
      (fun n ↦ ⟨hh _, hm _ (Nat.le_add_left m n)⟩) (hh₀.comp hshift) hflow
      (fun _ t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 t) (hco.comp hshift) (fun n ↦ hv _)
      (fun n ↦ hc _) (fun n ↦ hvS _) (fun n ↦ hV _) (fun n ↦ (hbr _).trans (le_max_left _ _))
      (fun n ↦ (hsat _).trans (le_max_right _ _)) (hF.comp hshift) hG
  exact fun {_} hG ↦ VanishCloseAssembleBalances.of_shift (H := fun n ↦ carrierScale (h n) δ)
    (θ := fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (v := v) (D := D) m key hG

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r₁ R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ q : ℝ} (hq : 0 < q) (hqr : q < r₁) (hrR : r₁ ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r₁ R ε w M P g corr wave
    t₀ h₀ b μ)

include hq hqr hrR hA hData in
/-- (8.13), at finite scale: the balances for the basic sequences of the realized trial, whose tests
are normalized in the bracket norm, have vanishing residual and vanish in `L²`. The support radius
`r` of the smooth coefficients and the radius `outer` of the tests are arbitrary.
-/
theorem vanishCloseAssembleBalances_basic_trial (hp : 1 < p) (hodd : Odd p) (hw : 0 < w) {η : ℝ}
    (hη : 0 < η) {outer radius c : ℝ} (r : ℝ) (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)) :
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
    let V := fun t ↦ (p : ℝ) * P t ^ (p - 1)
    let U := weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)
    ∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      VanishCloseAssembleBalances (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) r δ c
        (fun n ↦ carrierScale (h n) δ) (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0)
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates) := by
  intro ψ Φ B d W V U h u hu hh₀ hres hl₂
  have hδ : 0 < δ := hA.2.2.1
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := radius) hp hodd rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  have hBs (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B (h n) i) := (hcoeff (h n) (hu n).1).2.1 i
  have hds (n : ℕ) (i j : Fin 3) : ContDiff ℝ ∞ (d (h n) i j) := (hcoeff (h n) (hu n).1).2.2 i j
  have hWe (n : ℕ) : (graphJoinFrozenProfiles δ (h n) (B (h n)) (d (h n)) (W (h n)) V).W₀
      δ 0 1 (h n) 0 = W (h n) ∘ levelPhysicalCoordinates :=
    funext (graph_join_frozen_profiles_match (B := B (h n)) (d := d (h n)) (W := W (h n)) (V := V)
      0 1 0 (hu n).1.1 hδ.ne').2.2.2
  have hWc (n : ℕ) : Continuous (W (h n) ∘ levelPhysicalCoordinates) :=
    hWe n ▸ (hcoeff (h n) (hu n).1).1.continuous_slow (h n) (hu n).1.1 0
  have hWb (n : ℕ) (x : CT) : |(W (h n) ∘ levelPhysicalCoordinates) x| ≤ J :=
    hWe n ▸ (hcoeff (h n) (hu n).1).1.slow_bound (h n) (hu n).1.1 0 x
  have hop (n : ℕ) := graph_join_realized_coordinate_operator
    (V := graphJoinPhysicalPotential (h n) δ (W (h n)) V) (hBs n) (hds n) (u n).property.1 c
  have hres' : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
      (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (fun i j ↦ d (h n) i j ∘ levelPhysicalCoordinates)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) +
        (W (h n) ∘ levelPhysicalCoordinates) x) c (levelCoordinateTest (u n)))) atTop (𝓝 0) :=
    hres.congr fun n ↦ congrArg scalarL2Norm (hop n).symm
  obtain ⟨K, hK⟩ := hres.bddAbove_range
  have hsat' : BddAbove (range fun n ↦ lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport
        (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u n))) z) 2 MST) := by
    refine IsBoundedUnder.bddAbove_range ⟨C * (1 + K), eventually_map.mpr ?_⟩
    filter_upwards [hh₀.eventually_lt_const hcap] with n hn
    exact (hsat (h n) (hu n).1 hn (u n)).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu n).2.1.le (hK (mem_range_self n))) hC.le)
  obtain ⟨K', hK'⟩ := hsat'
  have hk : Tendsto (fun n ↦ carrierScale (h n) δ 0) atTop (𝓝 0) := by
    simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hh₀
  have hr0 (x : CT) : adjointTimeRebase (0 : ℝ) x = x := Prod.ext (add_zero x.1) rfl
  have hco := assembleCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη (s := fun _ ↦ 0)
    (fun n ↦ (hu n).1) hk hBs hds
  simp only [hr0] at hco
  have hV₀ (n : ℕ) : Continuous fun t ↦ V (1 / (δ * carrierScale (h n) δ t)) :=
    hVc.comp (continuous_const.div (continuous_const.mul (scale_continuous (h n) δ))
      fun t ↦ (mul_pos hδ (mul_pos (hu n).1.1 (Real.exp_pos _))).ne')
  have hvS (n : ℕ) (x : CT) (hx : x ∈ tsupport (levelCoordinateTest (u n))) :
      0 ≤ x.1 ∧ x.1 ∈ {t : ℝ | 0 ≤ t ∧ t₀ + 2 * η ≤ t + 0} := by
    have h₁ := ((hu n).2.2.2.2 x hx).1.le
    have h₂ : t₀ + 2 * η < x.1 := by
      by_contra hn
      exact levelCoordinateTest_notMem_tsupport (u n) hn x.2 hx
    exact ⟨h₁, h₁, by rw [add_zero]; exact h₂.le⟩
  exact fun {_} hG ↦ vanishCloseAssembleBalances_of_basic (V₀ := fun n t ↦ V (1 / (δ * carrierScale (h n) δ t)))
    (W₀ := fun n ↦ W (h n) ∘ levelPhysicalCoordinates) rfl r hδ hJ (fun n ↦ (hu n).1.1) hh₀ hco
    (fun n ↦ (hu n).2.2.1) (fun n ↦ (hu n).2.2.2.1) hvS (fun n ↦ (hu n).2.1.le) hV₀ hWc hWb
    (fun n ↦ hK' (mem_range_self n)) hres' hl₂ hG

end Trial

end NLW
