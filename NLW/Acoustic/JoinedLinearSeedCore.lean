module

public import NLW.Acoustic.OuterDampingCoreOrder
import all NLW.Acoustic.BaseFamilySeedEstFirst
import NLW.Acoustic.BaseFamilySeedInputsField
import NLW.Radial.JoinedWeightedAveragePairing
import NLW.Radial.LogDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimates on the smooth core with uniform constants

Sections 5.1 and 6.1. The two theorems of this file are `exists_seedCoreEstimates_of_localEnergy`
and `exists_seedCoreEstimatesOrder_of_localEnergy` with the constant chosen before all spaces. For
the joined norms the spaces depend on `ε`, and the constant enters the budgets. The statements and
the proofs are otherwise the same. Both are conditional on bounds of local square integrals of the
fields and on the budgets for `B` and `Bo`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- Sections 5.1 and 6.1: the estimates on the smooth core from local weighted norms, with a
constant which depends only on the radius `r`. -/
theorem exists_joinedLinearSeed_coreEstimates {r : ℝ} (hr : 0 < r) : ∃ C ≥ (0 : ℝ),
    ∀ {S I Lo M G Gm Q V : Type} [Fintype S] {X E : S → Type}
      [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
      {ν : I → (i : S) → Measure (X i)} [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
      [NormedAddCommGroup M] [InnerProductSpace ℝ M] [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup Gm] [NormedSpace ℝ Gm] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
      [AddCommGroup V] [Module ℝ V] {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
      {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
      {L₁ L₂ α L K ε low ρ B Bo D D' : ℝ} {Ω : Angles} {P : Cover → ℝ}
      {val : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)},
      0 < α → 0 < L → α * L ≤ 1 / 2 → 1 / 2 ≤ low → low < K → α * L * (3 / 2 * K) ≤ 1 →
      Real.sinh (radialXi α L low) ≤ ρ → 0 ≤ D → 0 ≤ D' →
      (4+ ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ B → (4 + ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ Bo →
      (∀ v, ContDiff ℝ (trialWaveBallOrder 2 + 3 + 3 : ℕ) (graphTrialSeedLift (val v))) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∃ i, ∀ v,
        seedLocalJetEnergy (1 + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D * seedJoinedCenterNorm f.weight i (jet v)) ^ 2)) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∀ v,
        seedLocalJetEnergy (trialWaveBallOrder 2 + 3 + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D' * ‖f.mid (jet v)‖) ^ 2)) →
      (∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
        ContDiffAt ℝ 2 P (θ, κ, (y : Space))) →
      SeedCoreEstimates jet f α L K ε low ρ B Bo Ω P val := by
  obtain ⟨C, hC, hfirst⟩ := exists_seedHyperbolicJet_le_localEnergy 1 hr
  obtain ⟨C₂, hC₂, hhigh⟩ := exists_seedHyperbolicJet_le_localEnergy (trialWaveBallOrder 2 + 3) hr
  refine ⟨C, hC, fun {S I Lo M G Gm Q V} _ {X E} _ _ _ {μ ν} _ _ _ _ _ _ _ _ _ _ _ _ {jet f L₁ L₂ α L K ε low ρ B Bo D D' Ω P val} hα hL hαL hlow hlowK hcut hρ
    hD hD' hB hBo hsm hloc hmid hP ↦ ?_⟩
  have hlow₀ : 0 < low := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hlow
  have hm : 0 ≤ ‖ε⁻¹ • Ω‖ := norm_nonneg _
  have hs1 (v) : ContDiff ℝ 1 (graphTrialSeedLift (val v)) := (hsm v).of_le (by
    exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3 + 3))
  have hcn (i v) : 0 ≤ seedJoinedCenterNorm f.weight i (jet v) :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- The first derivative at a point in the localized norm of that point.
  have hjet (θ : Angles) (c : Space) (hc : ‖c‖ ≤ ρ) : ∃ i, ∀ v,
      ‖seedHyperbolicJet 1 (graphTrialSeedLift (val v)) θ c‖ ≤
        C * D * seedJoinedCenterNorm f.weight i (jet v) := by
    obtain ⟨i, hi⟩ := hloc θ c hc
    refine ⟨i, fun v ↦ ?_⟩
    rw [mul_assoc]
    exact hfirst _ ((hsm v).of_le (by
      exact_mod_cast (by omega : 1 + 3 ≤ trialWaveBallOrder 2 + 3 + 3))) θ c _
        (mul_nonneg hD (hcn i v)) (hi v) 1 le_rfl
  have hCD : 0 ≤ C * D := mul_nonneg hC hD
  refine ⟨fun v ↦ (hsm v).of_le (by exact_mod_cast Nat.le_add_right _ 3), ?_, ?_, ?_, hP⟩
  · obtain ⟨C₃, hC₃, hb⟩ := exists_iteratedFDeriv_le_seedHyperbolicJet
      (trialWaveBallOrder 2 + 3) ρ
    refine ⟨C₃ * ((trialWaveBallOrder 2 + 3 + 1 : ℕ) * (C₂ * D')), by positivity, fun v i hi z hz ↦ ?_⟩
    refine (hb _ ((hsm v).of_le (by exact_mod_cast Nat.le_add_right _ 3)) z.1 z.2 hz i hi).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃
    refine (Finset.sum_le_card_nsmul _ _ (C₂ * D' * ‖f.mid (jet v)‖) fun k hk ↦ ?_).trans_eq ?_
    · rw [mul_assoc]
      exact hhigh _ (hsm v) z.1 z.2 _ (mul_nonneg hD' (norm_nonneg _)) (hmid z.1 z.2 hz v) k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc _ (C₂ * D')]
  · refine ⟨(4 + ‖ε⁻¹ • Ω‖) * (C * D), by positivity, hB, fun θ x hx ↦ ?_⟩
    have hxρ : ‖x‖ ≤ ρ := hx.trans ((sinh_radialXi_lt hα hL hlow₀ hlowK).le.trans hρ)
    obtain ⟨i, hi⟩ := hjet θ x hxρ
    refine ⟨i, fun v ↦ ?_⟩
    intro corr
    obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ (f := val v)
      ((hs1 v).differentiable one_ne_zero (θ, x))
    obtain ⟨h1, h2⟩ := seedHyperbolicJet_one_bounds (θ := θ) (x := x) (hs1 v)
    have h0 := norm_nonneg (seedHyperbolicJet 1 (graphTrialSeedLift (val v)) θ x)
    have h3 := mul_le_mul_of_nonneg_left (hi v) (by positivity : 0 ≤ 4 + ‖ε⁻¹ • Ω‖)
    rw [← mul_assoc] at h3
    dsimp only at e1 e2
    constructor
    · rw [e1]
      refine (h1.trans ?_).trans h3
      exact le_mul_of_one_le_left h0 (by linarith only [hm])
    · rw [e2]
      refine ((h2 _).trans ?_).trans h3
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only) h0
  · refine ⟨(4 + ‖ε⁻¹ • Ω‖) * (C * D), by positivity, hBo, fun θ κ hκ y e he ↦ ?_⟩
    have hκ₀ : 0 < κ := hlow₀.trans hκ.1
    have hcutκ : α * L * κ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hκ.2.le (mul_pos hα hL).le).trans hcut
    have hsn : 0 ≤ Real.sinh (radialXi α L κ) := by
      rw [sinh_radialXi_eq hα hL hκ₀]
      exact div_nonneg (sub_nonneg.mpr hcutκ) (by positivity)
    have hxρ : ‖Real.sinh (radialXi α L κ) • (y : Space)‖ ≤ ρ := by
      have hy : ‖(y : Space)‖ = 1 := by rw [← he]; exact e.orthonormal.1 0
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg hsn]
      exact (sinh_radialXi_lt hα hL hlow₀ hκ.1).le.trans hρ
    obtain ⟨i, hi⟩ := hjet θ _ hxρ
    refine ⟨i, fun v ↦ (norm_acousticOuterFirst_seedInputsNullField_le hα hL hαL
      (hlow.trans hκ.1.le) hcutκ Ω (hs1 v) θ y e he).trans ?_⟩
    have h3 := mul_le_mul_of_nonneg_left (hi v) (by positivity : 0 ≤ 4 + ‖ε⁻¹ • Ω‖)
    rwa [← mul_assoc] at h3

/-- Section 6.1: the estimates on the smooth core through the order `k` from local weighted norms,
with a constant which depends only on the radius `r`. -/
theorem exists_joinedLinearSeed_coreEstimatesOrder {r : ℝ} (hr : 0 < r) : ∃ C ≥ (0 : ℝ),
    ∀ {k : ℕ}, dampingCoreOrder ≤ k → ∀ {S I Lo M G Gm Q V : Type} [Fintype S] {X E : S → Type}
      [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
      {ν : I → (i : S) → Measure (X i)} [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
      [NormedAddCommGroup M] [InnerProductSpace ℝ M] [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup Gm] [NormedSpace ℝ Gm] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
      [AddCommGroup V] [Module ℝ V] {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
      {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
      {α L K ε low ρ B Bo D D' : ℝ} {Ω : Angles} {P : Cover → ℝ}
      {val : V →ₗ[ℝ] (Torus × Space → ℝ)},
      0 < α → 0 < L → α * L ≤ 1 / 2 → 1 / 2 ≤ low → low < K → α * L * (3 / 2 * K) ≤ 1 →
      Real.sinh (radialXi α L low) ≤ ρ → 0 ≤ D → 0 ≤ D' →
      (4 + ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ B → (4 + ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ Bo →
      (∀ v, ContDiff ℝ (k + 3 : ℕ) (graphTrialSeedLift (val v))) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∃ i, ∀ v,
        seedLocalJetEnergy (1 + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D * seedJoinedCenterNorm f.weight i (jet v)) ^ 2)) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∀ v,
        seedLocalJetEnergy (k + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D' * ‖f.mid (jet v)‖) ^ 2)) →
      (∀ q : Cover, q.2.1 ∈ Ioo low K → q.2.2 ≠ 0 → ContDiffAt ℝ k P q) →
      (∀ i : Fin 2, ∀ q : Cover, P (q.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, q.2) = P q) →
      SeedCoreEstimatesOrder k jet f α L K ε low ρ B Bo Ω P val := by
  obtain ⟨C, hC, hcore⟩ := exists_joinedLinearSeed_coreEstimates hr
  refine ⟨C, hC, fun {k} hk {S I Lo M G Gm Q V} _ {X E} _ _ _ {μ ν} _ _ _ _ _ _ _ _ _ _ _ _ {jet f α L K ε low ρ B Bo D D' Ω P val} hα hL hαL hlow hlowK hcut hρ
    hD hD' hB hBo hsm hloc hmid hP hPper ↦ ?_⟩
  have hkN : trialWaveBallOrder 2 + 3 + 3 ≤ k + 3 := by
    unfold dampingCoreOrder at hk
    omega
  have hk2 : 2 ≤ k := by
    unfold dampingCoreOrder at hk
    omega
  refine
    { core := hcore hα hL hαL hlow hlowK hcut hρ hD hD' hB hBo
        (fun v ↦ (hsm v).of_le (by exact_mod_cast hkN)) hloc
        (fun θ c hc v ↦ (seedLocalJetEnergy_mono hkN _ θ c r).trans (hmid θ c hc v))
        (fun θ κ hκ y ↦ (hP (θ, κ, (y : Space)) hκ (norm_ne_zero_iff.mp (by
          rw [mem_sphere_zero_iff_norm.mp y.property]
          exact one_ne_zero))).of_le (by exact_mod_cast hk2))
      field_smooth := fun v ↦ (hsm v).of_le (by exact_mod_cast Nat.le_add_right k 3)
      sobolev := ?_
      approx_smooth := hP
      approx_periodic := hPper }
  obtain ⟨C₂, hC₂, hhigh⟩ := exists_seedHyperbolicJet_le_localEnergy k hr
  obtain ⟨C₃, hC₃, hb⟩ := exists_iteratedFDeriv_le_seedHyperbolicJet k ρ
  refine ⟨C₃ * ((k + 1 : ℕ) * (C₂ * D')), by positivity, fun v i hi z hz ↦ ?_⟩
  refine (hb _ ((hsm v).of_le (by exact_mod_cast Nat.le_add_right k 3)) z.1 z.2 hz i hi).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₃
  refine (Finset.sum_le_card_nsmul _ _ (C₂ * D' * ‖f.mid (jet v)‖) fun j hj ↦ ?_).trans_eq ?_
  · rw [mul_assoc]
    exact hhigh _ (hsm v) z.1 z.2 _ (mul_nonneg hD' (norm_nonneg _)) (hmid z.1 z.2 hz v) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc _ (C₂ * D')]

end NLW
