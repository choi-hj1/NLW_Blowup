module

public import NLW.Acoustic.BaseFamilySeedEstFirst
import NLW.Acoustic.BaseFamilySeedEstLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The estimates on the smooth core through a higher order

Section 5 and Section 6.1. The damping family of the outer solution loses a fixed number of
derivatives, because the finite system is solved for data of finite order. The estimates on the
smooth core are therefore needed through an order `k` which exceeds the order of the base family.
The order of the linear theory is a number fixed before all parameters, so any such `k` is allowed.
It only enters through the intermediate norm, with an arbitrary constant. The localized norms are
still used for the first derivatives only, and the budgets do not change.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- The order through which the smooth core is used for the damping family. It
exceeds the order `trialWaveBallOrder 2 + 3` of the base family by the loss
`134` of the finite system. -/
@[expose] def dampingCoreOrder : ℕ := trialWaveBallOrder 2 + 3 + 134

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1, the estimates on the smooth core of the solver through the order `k`. The first
field contains the estimates of `SeedCoreEstimates`, with the budgets from the localized norms. The
derivatives through the order `k` are bounded by the intermediate slots, with any constant. The
approximation `P` has `k` derivatives off the polar axis for `low < κ < K` and period one in the
angles. -/
structure SeedCoreEstimatesOrder (k : ℕ) (jet : V →ₗ[ℝ] SeedJoinedSlots E μ)
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
    (α L K ε low ρ B Bo : ℝ) (Ω : Angles) (P : Cover → ℝ)
    (val : V →ₗ[ℝ] (Torus × Space → ℝ)) : Prop where
  core : SeedCoreEstimates jet f α L K ε low ρ B Bo Ω P val
  field_smooth : ∀ v, ContDiff ℝ k (graphTrialSeedLift (val v))
  sobolev : ∃ C₀ ≥ (0 : ℝ), ∀ v, ∀ i ≤ k, ∀ z : Slow, ‖z.2‖ ≤ ρ →
    ‖iteratedFDeriv ℝ i (graphTrialSeedLift (val v)) z‖ ≤ C₀ * ‖f.mid (jet v)‖
  approx_smooth : ∀ q : Cover, q.2.1 ∈ Ioo low K → q.2.2 ≠ 0 → ContDiffAt ℝ k P q
  approx_periodic : ∀ i : Fin 2, ∀ q : Cover,
    P (q.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, q.2) = P q

/-- The local square integral increases with the number of derivatives. -/
theorem seedLocalJetEnergy_mono {n n' : ℕ} (h : n ≤ n') (f : Slow → ℝ) (θ : Angles) (c : Space)
    (r : ℝ) : seedLocalJetEnergy n f θ c r ≤ seedLocalJetEnergy n' f θ c r :=
  lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ h))

/-- Section 6.1: the estimates on the smooth core through the order `k` from local weighted norms.
This is `exists_seedCoreEstimates_of_localEnergy` with the square integrals of `k + 3` derivatives
in the intermediate norm. The constant `C` of the budgets depends only on `r`, not on `k`. -/
theorem exists_seedCoreEstimatesOrder_of_localEnergy {r : ℝ} (hr : 0 < r) : ∃ C ≥ (0 : ℝ),
    ∀ {k : ℕ}, dampingCoreOrder ≤ k → ∀ {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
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
  obtain ⟨C, hC, hcore⟩ := exists_seedCoreEstimates_of_localEnergy (S := S) (I := I) (Lo := Lo)
    (M := M) (G := G) (Gm := Gm) (Q := Q) (V := V) (E := E) (μ := μ) (ν := ν) hr
  refine ⟨C, hC, fun {k} hk {jet f α L K ε low ρ B Bo D D' Ω P val} hα hL hαL hlow hlowK hcut hρ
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
