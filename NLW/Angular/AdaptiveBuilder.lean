module

public import NLW.Angular.AdjustedIteration
public import NLW.Angular.HigherDecay

import NLW.Angular.AdaptiveSource
import NLW.Angular.AdjustedWordDecay
import NLW.Angular.RapidExtension

import NLW.Angular.HeatEstimates

/-! # Real heat insertions for the adaptive inward iteration

The real packet source at each stage determines the next ambient coefficient.
The first heat solve corrects the Laplacian trace, and the ordinary inverse
supplies the later coefficients. The ambient extensions preserve rapid jets
on the sphere and give bounded jets in the cutoff charts.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- The first heat rule transfers the exact filtered initial Laplacian trace
to the ambient coefficient selected by the iteration. -/
theorem inward_adjusted_heat_rule_initial_trace
    {a J D₁ : ℝ} {L : ℕ} {f : ℝ → Space → ℝ} {F : Space → ℝ}
    {G : InwardSmoothBackground a}
    (hF : ContDiff ℝ ∞ F) (hJ : 0 < J) (hD₁ : 0 < D₁)
    (hL : 2 ≤ (L : ℝ) * (D₁ / (2 * J)))
    (hG : inward_adjusted_heat_rule J D₁ F 0 f G) :
    ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
      (∀ y : UnitSphere, Uₐ y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
      ∀ y : UnitSphere,
        (J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ G.value (a, z)) y =
          F y - zonalIntegral
            (zonalSum L (fun l ↦ spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
            (fun z ↦ F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) y := by
  obtain ⟨Uₐ, hUₐ, htrace, hagree⟩ := hG
  refine ⟨Uₐ, hUₐ, htrace, fun y ↦ ?_⟩
  rw [funext (hagree a le_rfl), angularHeatAdjusted_at_base]
  exact inv_sq_mul_sphereLaplacian_angularHeatAdjustedTrace_initial hF hUₐ hJ hD₁ hL htrace y

/-- The first insertion inherits the uniform trace-error bounds at the base
time and at time one under the packet geometry and cell cancellation
conditions. These bounds hold for the actual coefficient selected by the rule. -/
theorem exists_inward_adjusted_heat_rule_trace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
      let D := ε ^ (-1 / 256 : ℝ)
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let a := 1 - ε ^ (1 / 8 : ℝ)
      120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {f : ℝ → Space → ℝ} {F : Space → ℝ} {G : InwardSmoothBackground a},
          ContDiff ℝ ∞ (Function.uncurry f) → ContDiff ℝ ∞ F →
          HasScaledSphereSourceDecay J a 1 f →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
          inward_adjusted_heat_rule J D₁ F 0 f G →
          ∀ (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
            (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ z : UnitSphere,
              |scaledSphereWord J v (fun y ↦ F (y : Space)) z| ≤ M) →
            (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 4 → ∀ t ≥ a, ∀ z : UnitSphere,
              |scaledSphereWord J v (fun y ↦ f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
            ∀ y : UnitSphere,
              let E := fun t ↦ scaledSphereWord J w
                (fun z ↦ F (z : Space) -
                  (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ G.value (t, x)) z) y
              |E a| ≤ C * M * ε ^ (1 / 256 : ℝ) ∧ |E 1| ≤ C * M * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_angularHeatAdjusted_trace_bound
  refine ⟨C, hC, ?_⟩
  intro ε J r hε hε₁ D D₁ a hD₁ hJ n hn p S hgeom f F G hf hF hdec hmean hG w M hM htarget hsource y
  obtain ⟨U, hU, hUeq, hagree⟩ := hG
  obtain ⟨V, hV, hVeq, _, _, htrace⟩ :=
    hbound (ε := ε) hε hε₁ hD₁ hJ hn hgeom hf hF hdec hmean
  have heq : angularHeatAdjusted J D₁ a f F U = angularHeatAdjusted J D₁ a f F V :=
    angularHeatAdjusted_congr_initial_extension hU hV (fun z ↦ (hUeq z).trans (hVeq z).symm)
  obtain ⟨_, _, _, ha₁, _⟩ := trace_scales_bounds hε hε₁
  dsimp only
  rw [funext (hagree a le_rfl), funext (hagree 1 ha₁), heq]
  exact htrace w hM htarget hsource y

/-- The trace-adjusted inverse of a smooth rapid source has a jointly smooth
ambient representative with rapid jets on the sphere. The same representative
restricts to a polynomially bounded profile in every cutoff chart. -/
theorem HasRapidTimeJets.exists_inwardSmoothBackground_angularHeatAdjusted
    {a J D₁ : ℝ} {f : ℝ → Space → ℝ} {F : Space → ℝ}
    (h : HasRapidTimeJets a (sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hF : ContDiff ℝ ∞ F)
    (hJ : 1 ≤ J) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ D₁ ^ 2) :
    ∃ G : InwardSmoothBackground a,
      inward_adjusted_heat_rule J D₁ F 0 f G ∧
      HasRapidTimeJets a (sphere 0 1) (fun z ↦ (G.value z : ℂ)) ∧
      ∀ {J' B C : ℝ} (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J'),
        HasPolynomialTimeGrowth (G.chart p hB hBC hCJ) := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h.hasScaledSphereSourceDecay hJ₀ ha zero_lt_one Complex.reCLM
  obtain ⟨Uₐ, hUₐ, htrace⟩ :=
    exists_contDiff_angularHeatInverse_initial_extension hf hJ₀ ha hb hdec
  obtain ⟨V, hV, hagree⟩ :=
    exists_contDiffOn_angularHeatAdjusted_joint_extension hf hF hUₐ
      hJ₀ ha hb zero_lt_one hb hdec
  obtain ⟨G, hG, hrapid, hgrowth⟩ := exists_inwardSmoothBackground_of_mixed_rotation_jet_decay
    ha hJ (zero_lt_one.trans_le hb) hV hagree
    (h.exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatAdjusted_le
      hf hF hUₐ hJ ha ha₁ hb htrace)
  exact ⟨G, ⟨Uₐ, hUₐ, htrace, hG⟩, hrapid, hgrowth⟩

/-- Build the heat insertion from the actual packet source of the current
stage. Only the earlier slow coefficients need rapid jets. The first insertion
uses the corrected trace and every later insertion uses the ordinary inverse. -/
theorem InwardAdaptiveStage.exists_adjusted_heat_insertion
    {ι : Type*} [Fintype ι] {N Λ n : ℕ} {a J D₁ r R B C ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ} {c : ℕ → ℝ}
    {p : ∀ k, InitialProfile a A (lam k)} {centers : ι → UnitSphere}
    {hB : 0 < B} {hBC : B < C} {hCJ : C < J} {Gb : ℕ → SlowProfile a}
    (S : InwardAdaptiveStage p centers hB hBC hCJ ℓ Gb n)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (hJ : 1 ≤ J) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ D₁ ^ 2)
    (hr : 0 < r) (hrR : r < R)
    (hslow : ∀ j < n, HasRapidTimeJets a (sphere 0 1) (fun z ↦ ((S.H j).value z : ℂ))) :
    ∃ (f : ℝ → Space → ℝ) (G : InwardSmoothBackground a),
      ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J a 1 f ∧
      (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) =
        InwardSmoothBackground.packetSource S.H A.P A.d Λ c ℓ S.F centers
          hr hrR hB hBC hCJ (n + 2) t y) ∧
      inward_adjusted_heat_rule J D₁ F n f G ∧ SolvesInwardSphericalHeat J f G ∧
      (∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) ∧
      HasRapidTimeJets a (sphere 0 1) (fun z ↦ (G.value z : ℂ)) := by
  obtain ⟨f, hf, hdec, hsource, hrapid⟩ :=
    S.exists_real_packet_source (c := c) ha zero_lt_one hr hrR hslow
  have hinsert : ∃ G : InwardSmoothBackground a,
      inward_adjusted_heat_rule J D₁ F n f G ∧
      HasRapidTimeJets a (sphere 0 1) (fun z ↦ (G.value z : ℂ)) ∧
      (∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) := by
    cases n with
    | zero =>
      obtain ⟨G, hG, hjets, hgrowth⟩ :=
        hrapid.exists_inwardSmoothBackground_angularHeatAdjusted hf hF hJ ha ha₁ hb
      exact ⟨G, hG, hjets, fun k ↦ hgrowth (centers k) hB hBC hCJ⟩
    | succ n =>
      obtain ⟨G, hG, hjets, hgrowth⟩ :=
        hrapid.exists_inwardSmoothBackground_angularHeatInverse hf ha hJ hb
      exact ⟨G, hG, hjets, fun k ↦ hgrowth (centers k) hB hBC hCJ⟩
  obtain ⟨G, hG, hjets, hgrowth⟩ := hinsert
  exact ⟨f, G, hf, hdec, hsource, hG,
    inward_adjusted_heat_rule_solves hF (zero_lt_one.trans_le hJ) ha hb zero_lt_one hb
      n f G hf hdec hG, hgrowth, hjets⟩

section Iteration

variable {ι : Type*} [Fintype ι] {N Λ : ℕ} {a J D₁ r R B C : ℝ}
variable {lam : ι → ℝ × ℝ → ℝ} {ℓ : ℝ} {c : ℕ → ℝ}
variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable (p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (lam k))
variable (centers : ι → UnitSphere)
variable (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)

local notation "A" => incidentLabels hN hΛ
local notation "D" => inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ
local notation "Gb" => radialPotentialCoeff a c ℓ
local notation "Stage" => InwardAdaptiveStage p centers hB hBC hCJ ℓ Gb
local notation "K" => fun (H : ℕ → InwardSmoothBackground a) k j ↦
  InwardSmoothBackground.chart (H j) (centers k) hB hBC hCJ
local notation "Source" => fun (H : ℕ → InwardSmoothBackground a) F ↦
  InwardSmoothBackground.packetSource H (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ
    F centers hr hrR hB hBC hCJ

/-- Run the inward iteration with the trace-adjusted first insertion and
the ordinary heat inverse thereafter. Every inserted coefficient has rapid
ambient jets on the sphere. The spherical source and heat equation persist to
the last stage, and the chart transitions preserve completed coefficients,
residuals, and velocities. -/
theorem exists_inward_adjusted_adaptive_iteration {M : ℕ}
    (F : Space → ℝ) (hF : ContDiff ℝ ∞ F)
    (hJ : 1 ≤ J) (ha₁ : a ≤ 1) (hb : 1 ≤ D₁ ^ 2)
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hquarter : ∀ k (m : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N m * incidentAmplitude N Λ (lam k) y *
        burgIntegral (angularDamping N Λ m) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hbase : ∀ k, resonantModes (A).P (A).d Λ
      (firstInwardForcing (A).P (A).d Λ (p k).F0 (p k).qIn) = 0) :
    ∃ stages : ∀ n, n ≤ M → Stage n,
      (∀ n (hn : n < M), InwardAdjustedStep hN hΛ hr hrR (s := 1) (inward_adjusted_heat_rule J D₁ F)
        (stages n hn.le) (stages (n + 1) (Nat.succ_le_of_lt hn))) ∧
      (∀ n (hn : n ≤ M), ∀ j < n,
        HasRapidTimeJets a (sphere 0 1) (fun z ↦ (((stages n hn).H j).value z : ℂ))) ∧
      (∀ n m (hnm : n ≤ m) (hm : m ≤ M),
        let S := stages n (hnm.trans hm)
        let T := stages m hm
        (∀ j < n, T.H j = S.H j) ∧ (∀ k j, j ≤ n → T.F k j = S.F k j) ∧
        ∀ k j, j ≤ n + 1 →
          profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
              profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
            profileVelocity D (T.F k) (K T.H k) Gb j =
              profileVelocity D (S.F k) (K S.H k) Gb j) ∧
      (∀ n (hn : n < M), ∀ (t : Ici a) (y : UnitSphere),
        let S := stages n hn.le
        let T := stages M le_rfl
        Source S.H S.F (n + 2) t y = Source T.H T.F (n + 2) t y) ∧
      (∀ n < M,
        let T := stages M le_rfl
        ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
          HasScaledSphereSourceDecay J a 1 f ∧
          (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source T.H T.F (n + 2) t y) ∧
          inward_adjusted_heat_rule J D₁ F n f (T.H n) ∧ SolvesInwardSphericalHeat J f (T.H n)) ∧
      (∀ k j, j ≤ 1 →
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb = 0) ∧
      ∀ k n, n < M → ∀ (z : profileDomain a) (q : WaveLattice),
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (T.F k) (K T.H k) Gb z q =
          if q = 0 then
            2 * (inwardJointHeatSource (n + 2) (profileVelocity D (T.F k) (K T.H k) Gb)
              (profileVelocity D 0 0 Gb) z -
              inwardChartHeatOperator (fun w ↦ (K T.H k n).representative w 0) z)
          else 0 := by
  refine exists_inward_adaptive_iteration_with_heat_rule hN hΛ p centers hr hrR hB hBC hCJ
    (inward_adjusted_heat_rule J D₁ F)
    (fun _ G ↦ HasRapidTimeJets a (sphere 0 1) (fun z ↦ (G.value z : ℂ)))
    (inward_adjusted_heat_rule_solves hF (zero_lt_one.trans_le hJ) ha hb zero_lt_one hb)
    hlam hcompact hquarter ha hc hrec hbase ?_
  intro n _ S hslow
  obtain ⟨f, G, hf, hdec, hsource, hG, _, hgrowth, hrapid⟩ :=
    S.exists_adjusted_heat_insertion hF hJ ha ha₁ hb hr hrR hslow
  exact ⟨f, G, hf, hdec, hsource, hG, hgrowth, hrapid⟩

end Iteration

end NLW
