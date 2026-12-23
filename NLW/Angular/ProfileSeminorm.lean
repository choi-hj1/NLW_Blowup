module

public import NLW.Angular.SlowProfileAlgebra
public import NLW.Angular.ProfileTail
public import NLW.Angular.IncidentPowers

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum

/-! # Weighted absolute sums of slow profile jets

The jets are taken jointly in slow time and the two spatial variables on the closed
slow domain. The convolution bound uses the same frequency weight on both inputs.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The weighted absolute sum of the joint slow jet of an ambient coefficient family. -/
@[expose] noncomputable def profileJetSeminorm (a : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (n j : ℕ) (z : ProfilePoint) : ℝ :=
  ∑' q, latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖

private theorem lattice_weight_nonneg (q : WaveLattice) : 0 ≤ latticeWeight q :=
  zero_le_one.trans (one_le_lattice_weight q)

/-- The weighted jet series of a rapid profile converges absolutely at each slow point. -/
theorem RapidProfile.summable_jet_seminorm {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    Summable (fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) := by
  simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using
    hf.summable_weighted_jet n j 0 0 hz

/-- A modewise bound with eight extra frequency weights controls the jet sum,
with the universal lattice summation factor. -/
theorem profileJetSeminorm_le_of_weighted_bound {a C : ℝ}
    {f : ProfilePoint → WaveLattice → ℂ} {n j : ℕ} {z : ProfilePoint}
    (hC : ∀ q, latticeWeight q ^ (j + 8) *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C) :
    profileJetSeminorm a f n j z ≤ C * profileJetLatticeConstant := by
  have h := summable_and_tsum_profile_weighted_jet_le_of_seminorm
    (a := a) (S := ∅) (f := f) (n := n) (j := j) (b := 0) (c := 0) (m := 0) (z := z)
    (r := 1) zero_lt_one (le_add_of_nonneg_right Metric.infDist_nonneg)
    (by simpa only [profileWeightedJet, profileSlowWeight, Nat.add_zero,
      pow_zero, one_mul, mul_one] using hC)
  simpa only [profileJetSeminorm, profileWeightedJet, profileSlowWeight,
    pow_zero, one_mul, mul_one, div_one] using h.2

/-- The rapid-profile jet sum is bounded by the stronger weighted supremum times
the universal summation factor. -/
theorem RapidProfile.jet_seminorm_le_weighted_sup {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    profileJetSeminorm a f n j z ≤
      (⨆ q, latticeWeight q ^ (j + 8) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) *
        profileJetLatticeConstant := by
  obtain ⟨C, hC⟩ := hf.2 n (j + 8) 0 0
  apply profileJetSeminorm_le_of_weighted_bound
  refine le_ciSup ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC z hz q

namespace SlowProfile

variable {a : ℝ}

/-- The weighted absolute sum of the joint slow jet of a bundled profile at a point. -/
@[expose] noncomputable def jetSeminorm (u : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) : ℝ :=
  profileJetSeminorm a u.representative n j z

/-- The jet seminorm can be evaluated with any ambient family agreeing on the domain. -/
theorem jetSeminorm_eq_of_representative (u : SlowProfile a)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : ∀ z : profileDomain a, ∀ q, f z q = u z q)
    (n j : ℕ) (z : profileDomain a) :
    u.jetSeminorm n j z = profileJetSeminorm a f n j z := by
  unfold jetSeminorm profileJetSeminorm
  exact tsum_congr fun q ↦ congrArg (fun D ↦ latticeWeight q ^ j * ‖D‖)
    (u.iteratedFDerivWithin_representative_eq f hf n z q)

/-- Every bundled profile has absolutely summable frequency-weighted jets at each point. -/
theorem summable_jetSeminorm (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    Summable (fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z‖) := by
  obtain ⟨f, hf, he⟩ := u.locallyRapid_representative z z.property
  refine (hf.summable_jet_seminorm n j z.property).congr fun q ↦ ?_
  rw [profile_jet_eq_of_eventuallyEq z.property he n q]

/-- Joint jet seminorms are nonnegative. -/
theorem jetSeminorm_nonneg (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    0 ≤ u.jetSeminorm n j z :=
  tsum_nonneg fun q ↦ mul_nonneg (pow_nonneg (lattice_weight_nonneg q) _) (norm_nonneg _)

/-- The jet seminorm satisfies the triangle inequality. -/
theorem jetSeminorm_add_le (u v : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (u + v).jetSeminorm n j z ≤ u.jetSeminorm n j z + v.jetSeminorm n j z := by
  unfold jetSeminorm profileJetSeminorm
  rw [← (u.summable_jetSeminorm n j z).tsum_add (v.summable_jetSeminorm n j z)]
  refine ((u + v).summable_jetSeminorm n j z).tsum_le_tsum (fun q ↦ ?_)
    ((u.summable_jetSeminorm n j z).add (v.summable_jetSeminorm n j z))
  rw [(u + v).iteratedFDerivWithin_representative_eq
    (fun y m ↦ u.representative y m + v.representative y m)
    (fun y m ↦ by rw [add_apply, representative_apply, representative_apply])]
  change latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n ((fun y ↦ u.representative y q) + fun y ↦ v.representative y q)
      (profileDomain a) z‖ ≤ _
  rw [iteratedFDerivWithin_add_apply
    ((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property |>.of_le (by simp))
    ((v.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property |>.of_le (by simp))
    (uniqueDiffOn_profile_domain a) z.property, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (lattice_weight_nonneg q) _)

/-- Rational scalar multiplication scales the jet seminorm by the absolute scalar. -/
theorem jetSeminorm_rat_smul (u : SlowProfile a) (r : ℚ) (n j : ℕ)
    (z : profileDomain a) :
    (r • u).jetSeminorm n j z = ‖(r : ℂ)‖ * u.jetSeminorm n j z := by
  unfold jetSeminorm profileJetSeminorm
  rw [← (u.summable_jetSeminorm n j z).tsum_mul_left]
  apply tsum_congr
  intro q
  rw [(r • u).iteratedFDerivWithin_representative_eq
    (fun y m ↦ (r : ℂ) * u.representative y m)
    (fun y m ↦ by rw [rat_smul_apply, representative_apply])]
  change latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n ((r : ℂ) • (fun y ↦ u.representative y q))
      (profileDomain a) z‖ = _
  rw [iteratedFDerivWithin_const_smul_apply
    ((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property |>.of_le (by simp))
    (uniqueDiffOn_profile_domain a) z.property, norm_smul, mul_left_comm]

/-- The zero profile has zero jet seminorm. -/
@[simp] theorem jetSeminorm_zero (n j : ℕ) (z : profileDomain a) :
    (0 : SlowProfile a).jetSeminorm n j z = 0 := by
  simpa using jetSeminorm_rat_smul (0 : SlowProfile a) 0 n j z

/-- At order zero the jet seminorm is the weighted mass of the profile slice. -/
theorem jetSeminorm_zero_order (u : SlowProfile a) (j : ℕ) (z : profileDomain a) :
    u.jetSeminorm 0 j z = (u z).weightedMass j := by
  unfold jetSeminorm profileJetSeminorm RapidSeries.weightedMass
  exact tsum_congr fun q ↦ by
    rw [norm_iteratedFDerivWithin_zero, u.representative_apply z q]

/-- Package the nonnegative norms of a jet as coefficients of a rapid series. -/
private noncomputable def jetNormSeries (u : SlowProfile a) (n : ℕ)
    (z : profileDomain a) : RapidSeries :=
  ⟨fun q ↦ (‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q)
      (profileDomain a) z‖ : ℂ),
    fun j ↦ by simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      u.summable_jetSeminorm n j z⟩

private theorem jetNormSeries_apply (u : SlowProfile a) (n : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    jetNormSeries u n z q =
      (‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z‖ : ℂ) :=
  rfl

private theorem weightedMass_jetNormSeries (u : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    (jetNormSeries u n z).weightedMass j = u.jetSeminorm n j z := by
  unfold RapidSeries.weightedMass jetSeminorm profileJetSeminorm
  simp only [jetNormSeries_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private theorem norm_mul_jet_le (u v : SlowProfile a) (n : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ (u * v).representative y q) (profileDomain a) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖(jetNormSeries u i z * jetNormSeries v (n - i) z) q‖ := by
  let F := u.representative
  let G := v.representative
  have hF := u.locallyRapid_representative
  have hG := v.locallyRapid_representative
  rw [(u * v).iteratedFDerivWithin_representative_eq (fun y ↦ latticeConv (F y) (G y))
    (fun y m ↦ by
      rw [mul_apply, ← funext (u.representative_apply y), ← funext (v.representative_apply y)])]
  rw [hF.iteratedFDerivWithin_conv hG n q z.property]
  let D (m : WaveLattice) := iteratedFDerivWithin ℝ n
    (fun y ↦ F y m * G y (q - m)) (profileDomain a) z
  let H (i : ℕ) (m : WaveLattice) :=
    ‖iteratedFDerivWithin ℝ i (fun y ↦ F y m) (profileDomain a) z‖ *
      ‖iteratedFDerivWithin ℝ (n - i) (fun y ↦ G y (q - m)) (profileDomain a) z‖
  have hD : Summable (fun m ↦ ‖D m‖) := hF.summable_norm_conv_jet hG n q z.property
  have hH (i : ℕ) : Summable (H i) := by
    simpa only [H, jetNormSeries_apply, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] using
        summable_norm_lattice_conv_term ((jetNormSeries u i z).rapid 0)
          ((jetNormSeries v (n - i) z).rapid 0) q
  have hrow (i : ℕ) :
      ‖(jetNormSeries u i z * jetNormSeries v (n - i) z) q‖ = ∑' m, H i m := by
    rw [RapidSeries.mul_apply, latticeConv]
    simp only [jetNormSeries_apply, ← Complex.ofReal_mul]
    change ‖∑' m, (H i m : ℂ)‖ = _
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL (m : WaveLattice) :
      ‖D m‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * H i m := by
    simpa only [D, H, mul_assoc] using norm_iteratedFDerivWithin_mul_le
      (hF.contDiffOn m) (hG.contDiffOn (q - m)) (uniqueDiffOn_profile_domain a)
      z.property (n := n) (by simp)
  have hterm (i : ℕ) : Summable (fun m ↦ (n.choose i : ℝ) * H i m) :=
    (hH i).mul_left _
  calc
    ‖∑' m, D m‖ ≤ ∑' m, ‖D m‖ := norm_tsum_le_tsum_norm hD
    _ ≤ ∑' m, ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * H i m :=
      hD.tsum_le_tsum hL (summable_sum fun i _ ↦ hterm i)
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hterm i)]
      simp only [(hH _).tsum_mul_left, hrow]

/-- The convolution jet obeys the binomial Leibniz bound in the same frequency weight,
with explicit coefficients independent of the profiles and the slow point. -/
theorem jetSeminorm_mul_le (u v : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (u * v).jetSeminorm n j z ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (u.jetSeminorm i j z * v.jetSeminorm (n - i) j z) := by
  let P (i : ℕ) := jetNormSeries u i z * jetNormSeries v (n - i) z
  have hterm (i : ℕ) :
      Summable (fun q ↦ (n.choose i : ℝ) * (latticeWeight q ^ j * ‖P i q‖)) :=
    ((P i).summable_weightedMass j).mul_left _
  calc
    _ ≤ ∑' q, ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (latticeWeight q ^ j * ‖P i q‖) := by
      refine ((u * v).summable_jetSeminorm n j z).tsum_le_tsum (fun q ↦ ?_)
        (summable_sum fun i _ ↦ hterm i)
      have h := mul_le_mul_of_nonneg_left (norm_mul_jet_le u v n z q)
        (pow_nonneg (lattice_weight_nonneg q) j)
      rw [Finset.mul_sum] at h
      simpa only [P, mul_left_comm] using h
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (P i).weightedMass j := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hterm i)]
      exact Finset.sum_congr rfl fun i _ ↦ ((P i).summable_weightedMass j).tsum_mul_left _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by
        simpa only [weightedMass_jetNormSeries] using
          RapidSeries.weightedMass_mul_le j (jetNormSeries u i z)
            (jetNormSeries v (n - i) z)) (Nat.cast_nonneg _)

/-- Bounds for all input orders through `n` give a uniform convolution bound
with constant `2 ^ n`. -/
theorem jetSeminorm_mul_le_of_le (u v : SlowProfile a) (n j : ℕ) (z : profileDomain a)
    {A B : ℝ} (hA : ∀ i ≤ n, u.jetSeminorm i j z ≤ A)
    (hB : ∀ i ≤ n, v.jetSeminorm i j z ≤ B) :
    (u * v).jetSeminorm n j z ≤ (2 : ℝ) ^ n * (A * B) := by
  have hA₀ := (u.jetSeminorm_nonneg 0 j z).trans (hA 0 (Nat.zero_le n))
  refine (u.jetSeminorm_mul_le v n j z).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (hB _ (Nat.sub_le n i)) (v.jetSeminorm_nonneg _ j z) hA₀)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

end SlowProfile

end NLW
