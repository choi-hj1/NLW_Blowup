module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.IncidentSplit
import NLW.Angular.JointSource
import NLW.Angular.OffIncidentSolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted rapidity of the inward recursion forcing

In each convolution, a rapidly decreasing factor pays for the time growth
of the other factors. Finite differences of logarithmic coefficients are
estimated by replacing one input at a time in the Cauchy products.
-/

public section

open Set Finset
open scoped BigOperators ContDiff

namespace NLW

noncomputable section

/-- The absolute Fourier sum of every weighted slow jet is continuous on the
closed time half-space. In particular, its initial-time value is the sum of
the within-jets evaluated on that boundary. -/
theorem RapidProfile.continuousOn_weighted_jet_sum {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (n j b c : ℕ) :
    ContinuousOn (fun z ↦ ∑' q,
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) (profileDomain a) := by
  obtain ⟨C, _, hC⟩ := hf.exists_jet_majorant n j b c
  have hw : Continuous (profileSlowWeight S b c) :=
    ((continuous_const.add (continuous_abs.comp continuous_fst)).pow b).mul
      ((continuous_const.add ((Metric.continuous_infDist_pt S).comp continuous_snd)).pow c)
  refine continuousOn_tsum (fun q ↦ ?_) (summable_inv_lattice_weight_pow_eight.mul_left C)
    (fun q z hz ↦ ?_)
  · exact (continuousOn_const.mul hw.continuousOn).mul
      (((hf.1 q).continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_profile_domain a)).norm)
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
      (zero_le_one.trans (one_le_profile_slow_weight S b c z))) (norm_nonneg _))]
    exact hC z hz q

/-- The weighted absolute jet sum is continuous from within the domain at each
point of the initial-time boundary. -/
theorem RapidProfile.continuousWithinAt_weighted_jet_sum {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (n j b c : ℕ) (y : ℝ × ℝ) :
    ContinuousWithinAt (fun z ↦ ∑' q,
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun w ↦ f w q) (profileDomain a) z‖) (profileDomain a) (a, y) :=
  hf.continuousOn_weighted_jet_sum n j b c (a, y) ⟨le_rfl, mem_univ _⟩

namespace SlowProfile

variable {a : ℝ} {S : Set (ℝ × ℝ)}

private abbrev jetNorm (u : SlowProfile a) (n : ℕ) (z : ProfilePoint) (q : WaveLattice) : ℝ :=
  ‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z‖

/-- Every finite collection of slow jets has arbitrary Fourier weights and a common
polynomial time bound uniform in the spatial chart. -/
@[expose] def HasPolynomialTimeGrowth (u : SlowProfile a) : Prop :=
  ∀ n j : ℕ, ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ i ≤ n, ∀ z ∈ profileDomain a, ∀ q,
    latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ i (fun y ↦ u.representative y q) (profileDomain a) z‖ ≤
      C * (1 + |z.1|) ^ p

private theorem rapid_of_agrees {f : ProfilePoint → WaveLattice → ℂ} {u : SlowProfile a}
    (hf : RapidProfile a S f) (h : ∀ (z : profileDomain a) q, u z q = f z q) :
    RapidProfile a S u.representative :=
  hf.congr fun z hz ↦ funext fun q ↦ (u.representative_apply ⟨z, hz⟩ q).trans (h ⟨z, hz⟩ q)

private theorem conv_jet_le (u v : SlowProfile a) (n j : ℕ)
    (U V : ProfilePoint → ℝ) (A B : ℕ → ℝ)
    (hA₀ : ∀ i, 0 ≤ A i)
    (hU : ∀ z ∈ profileDomain a, 0 ≤ U z) (hV : ∀ z ∈ profileDomain a, 0 ≤ V z)
    (hu : ∀ i ≤ n, ∀ z ∈ profileDomain a, ∀ q,
      (latticeWeight q ^ j * U z) * jetNorm u i z q ≤ A i * (latticeWeight q)⁻¹ ^ 8)
    (hv : ∀ i ≤ n, ∀ z ∈ profileDomain a, ∀ q,
      (latticeWeight q ^ j * V z) * jetNorm v i z q ≤ B i)
    (z : ProfilePoint) (hz : z ∈ profileDomain a) (q : WaveLattice) :
    (latticeWeight q ^ j * (U z * V z)) * jetNorm (u * v) n z q ≤
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (A i * B (n - i))) *
        (∑' m : WaveLattice, (latticeWeight m)⁻¹ ^ 8) := by
  let p (m : WaveLattice) := iteratedFDerivWithin ℝ n
    (fun y ↦ u.representative y m * v.representative y (q - m)) (profileDomain a) z
  let W := latticeWeight q ^ j * (U z * V z)
  let K := ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (A i * B (n - i))
  have hw (m : WaveLattice) : 0 ≤ latticeWeight m := zero_le_one.trans (one_le_lattice_weight m)
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (hw _) _) (mul_nonneg (hU z hz) (hV z hz))
  have hp : Summable (fun m ↦ ‖p m‖) :=
    u.locallyRapid_representative.summable_norm_conv_jet v.locallyRapid_representative n q hz
  have he := (u * v).iteratedFDerivWithin_representative_eq
    (fun y ↦ latticeConv (u.representative y) (v.representative y))
    (fun y m ↦ by rw [mul_apply, funext (u.representative_apply y), funext (v.representative_apply y)])
    n ⟨z, hz⟩ q
  change W * jetNorm (u * v) n z q ≤ K * _
  rw [show jetNorm (u * v) n z q = ‖∑' m, p m‖ from congrArg norm
    (he.trans (u.locallyRapid_representative.iteratedFDerivWithin_conv
      v.locallyRapid_representative n q hz))]
  calc
    _ ≤ W * ∑' m, ‖p m‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hp) hW
    _ = ∑' m, W * ‖p m‖ := (hp.tsum_mul_left W).symm
    _ ≤ ∑' m : WaveLattice, K * (latticeWeight m)⁻¹ ^ 8 := by
      apply (hp.mul_left W).tsum_le_tsum _ (summable_inv_lattice_weight_pow_eight.mul_left K)
      intro m
      have hweight : latticeWeight q ≤ latticeWeight m * latticeWeight (q - m) := by
        simpa only [add_comm m (q - m), sub_add_cancel] using lattice_weight_add_le_mul m (q - m)
      refine (mul_le_mul_of_nonneg_left
        (norm_iteratedFDerivWithin_mul_le (u.locallyRapid_representative.contDiffOn m)
          (v.locallyRapid_representative.contDiffOn (q - m))
          (uniqueDiffOn_profile_domain a) hz (by simp)) hW).trans ?_
      dsimp only [K]
      rw [mul_sum, sum_mul]
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      let F := jetNorm u i z m
      let G := jetNorm v (n - i) z (q - m)
      change W * ((n.choose i : ℝ) * F * G) ≤ _
      calc
        _ ≤ ((latticeWeight m * latticeWeight (q - m)) ^ j * (U z * V z)) *
            ((n.choose i : ℝ) * F * G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hw q) hweight j) (mul_nonneg (hU z hz) (hV z hz)))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        _ = (n.choose i : ℝ) * (((latticeWeight m ^ j * U z) * F) *
            ((latticeWeight (q - m) ^ j * V z) * G)) := by rw [mul_pow]; ac_rfl
        _ ≤ (n.choose i : ℝ) * ((A i * (latticeWeight m)⁻¹ ^ 8) * B (n - i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hu i hin z hz m)
            (hv (n - i) (Nat.sub_le ..) z hz (q - m))
            (mul_nonneg (mul_nonneg (pow_nonneg (hw _) _) (hV z hz)) (norm_nonneg _))
            (mul_nonneg (hA₀ i) (pow_nonneg (inv_nonneg.mpr (hw _)) _))) (Nat.cast_nonneg _)
        _ = _ := by ac_rfl
    _ = _ := summable_inv_lattice_weight_pow_eight.tsum_mul_left K

private theorem one_le_time (z : ProfilePoint) : 1 ≤ 1 + |z.1| :=
  le_add_of_nonneg_right (abs_nonneg _)

private theorem weight_shift (q : WaveLattice) (j : ℕ) :
    latticeWeight q ^ j = (latticeWeight q)⁻¹ ^ 8 * latticeWeight q ^ (j + 8) := by
  rw [pow_add, mul_left_comm, ← mul_pow,
    inv_mul_cancel₀ (zero_lt_one.trans_le (one_le_lattice_weight q)).ne', one_pow, mul_one]

/-- Multiplying a rapid profile by a polynomially growing profile retains all
spatial and time weights, as well as rapid decrease in the Fourier labels. -/
theorem rapid_mul_of_hasPolynomialTimeGrowth {u v : SlowProfile a}
    (hu : RapidProfile a S u.representative) (hv : HasPolynomialTimeGrowth v) :
    RapidProfile a S (u * v).representative := by
  refine ⟨(u * v).locallyRapid_representative.contDiffOn, ?_⟩
  intro n j b c
  obtain ⟨D, d, _, hD⟩ := hv n j
  choose A hA₀ hA using fun i ↦ hu.exists_jet_majorant i j (b + d) c
  let U (z : ProfilePoint) := profileSlowWeight S (b + d) c z
  let V (z : ProfilePoint) := ((1 + |z.1|) ^ d)⁻¹
  have hU z (_ : z ∈ profileDomain a) : 0 ≤ U z :=
    zero_le_one.trans (one_le_profile_slow_weight S (b + d) c z)
  have hpos (z : ProfilePoint) : 0 < (1 + |z.1|) ^ d :=
    pow_pos (zero_lt_one.trans_le (one_le_time z)) _
  have hV z (_ : z ∈ profileDomain a) : 0 ≤ V z := (inv_pos.mpr (hpos z)).le
  have hjet i (hi : i ≤ n) z (hz : z ∈ profileDomain a) q :
      (latticeWeight q ^ j * V z) * jetNorm v i z q ≤ D := by
    calc
      _ = V z * (latticeWeight q ^ j * jetNorm v i z q) := by ac_rfl
      _ ≤ V z * (D * (1 + |z.1|) ^ d) := mul_le_mul_of_nonneg_left (hD i hi z hz q) (hV z hz)
      _ = D := by dsimp only [V]; rw [mul_left_comm, inv_mul_cancel₀ (hpos z).ne', mul_one]
  refine ⟨(∑ i ∈ range (n + 1), (n.choose i : ℝ) * (A i * D)) *
    (∑' m : WaveLattice, (latticeWeight m)⁻¹ ^ 8), fun z hz q ↦ ?_⟩
  have h := conv_jet_le u v n j U V A (fun _ ↦ D) hA₀ hU hV
    (fun i _ ↦ hA i) hjet z hz q
  have he : U z * V z = profileSlowWeight S b c z := by
    simp only [U, V, profileSlowWeight, pow_add]
    calc
      _ = ((1 + |z.1|) ^ d * ((1 + |z.1|) ^ d)⁻¹) *
          ((1 + |z.1|) ^ b * (1 + Metric.infDist z.2 S) ^ c) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ (hpos z).ne', one_mul]
  rw [he] at h
  exact h

/-- The convolution of polynomially growing profiles still has polynomial growth
in time in every Fourier-weighted slow jet. -/
theorem HasPolynomialTimeGrowth.mul {u v : SlowProfile a}
    (hu : HasPolynomialTimeGrowth u) (hv : HasPolynomialTimeGrowth v) :
    HasPolynomialTimeGrowth (u * v) := by
  intro n j
  obtain ⟨C, p, hC₀, hC⟩ := hu n (j + 8)
  obtain ⟨D, r, hD₀, hD⟩ := hv n j
  let U (z : ProfilePoint) := ((1 + |z.1|) ^ p)⁻¹
  let V (z : ProfilePoint) := ((1 + |z.1|) ^ r)⁻¹
  have ht (k : ℕ) (z : ProfilePoint) : 0 < (1 + |z.1|) ^ k :=
    pow_pos (zero_lt_one.trans_le (one_le_time z)) _
  have hU z (_ : z ∈ profileDomain a) : 0 ≤ U z := (inv_pos.mpr (ht p z)).le
  have hV z (_ : z ∈ profileDomain a) : 0 ≤ V z := (inv_pos.mpr (ht r z)).le
  have h₁ i (hi : i ≤ n) z (hz : z ∈ profileDomain a) q :
      (latticeWeight q ^ j * U z) * jetNorm u i z q ≤ C * (latticeWeight q)⁻¹ ^ 8 := by
    calc
      _ = (latticeWeight q)⁻¹ ^ 8 * (U z * (latticeWeight q ^ (j + 8) * jetNorm u i z q)) := by
        rw [weight_shift q j]; ac_rfl
      _ ≤ (latticeWeight q)⁻¹ ^ 8 * (U z * (C * (1 + |z.1|) ^ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC i hi z hz q) (hU z hz))
          (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _)
      _ = (U z * (1 + |z.1|) ^ p) * (C * (latticeWeight q)⁻¹ ^ 8) := by ring
      _ = _ := by
        have hcancel : U z * (1 + |z.1|) ^ p = 1 := inv_mul_cancel₀ (ht p z).ne'
        rw [hcancel, one_mul]
  have h₂ i (hi : i ≤ n) z (hz : z ∈ profileDomain a) q :
      (latticeWeight q ^ j * V z) * jetNorm v i z q ≤ D := by
    calc
      _ = V z * (latticeWeight q ^ j * jetNorm v i z q) := by ac_rfl
      _ ≤ V z * (D * (1 + |z.1|) ^ r) := mul_le_mul_of_nonneg_left (hD i hi z hz q) (hV z hz)
      _ = _ := by dsimp only [V]; rw [mul_left_comm, inv_mul_cancel₀ (ht r z).ne', mul_one]
  let L := ∑' m : WaveLattice, (latticeWeight m)⁻¹ ^ 8
  have hL : 0 ≤ L := tsum_nonneg fun m ↦
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight m))) _
  refine ⟨2 ^ n * (C * D) * L, p + r, by positivity, fun i hi z hz q ↦ ?_⟩
  have h := conv_jet_le u v i j U V (fun _ ↦ C) (fun _ ↦ D) (fun _ ↦ hC₀) hU hV
    (fun k hk ↦ h₁ k (hk.trans hi)) (fun k hk ↦ h₂ k (hk.trans hi)) z hz q
  have hsum : (∑ k ∈ range (i + 1), (i.choose k : ℝ)) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [← sum_mul, hsum] at h
  calc
    _ = (1 + |z.1|) ^ (p + r) * ((latticeWeight q ^ j * (U z * V z)) *
        jetNorm (u * v) i z q) := by
      have he : (1 + |z.1|) ^ (p + r) * (U z * V z) = 1 := by
        rw [pow_add, show U z * V z = (((1 + |z.1|) ^ p) * ((1 + |z.1|) ^ r))⁻¹ by
          rw [mul_inv_rev]; exact mul_comm _ _, mul_inv_cancel₀ (mul_pos (ht p z) (ht r z)).ne']
      calc
        _ = latticeWeight q ^ j * (1 * jetNorm (u * v) i z q) := by rw [one_mul]
        _ = latticeWeight q ^ j * (((1 + |z.1|) ^ (p + r) * (U z * V z)) *
            jetNorm (u * v) i z q) := congrArg (fun x ↦ latticeWeight q ^ j *
              (x * jetNorm (u * v) i z q)) he.symm
        _ = _ := by ac_rfl
    _ ≤ (1 + |z.1|) ^ (p + r) * (2 ^ i * (C * D) * L) :=
      mul_le_mul_of_nonneg_left h (ht (p + r) z).le
    _ ≤ (1 + |z.1|) ^ (p + r) * (2 ^ n * (C * D) * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hC₀ hD₀)) hL)
        (ht (p + r) z).le
    _ = _ := mul_comm _ _

private theorem rapid_zero : RapidProfile a S (0 : SlowProfile a).representative :=
  rapid_of_agrees (RapidProfile.zero a S) zero_apply

private theorem rapid_add {u v : SlowProfile a}
    (hu : RapidProfile a S u.representative) (hv : RapidProfile a S v.representative) :
    RapidProfile a S (u + v).representative :=
  rapid_of_agrees (hu.add hv) fun z q ↦ by rw [add_apply, u.representative_apply, v.representative_apply]

private theorem sub_apply' (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private theorem rapid_sub {u v : SlowProfile a}
    (hu : RapidProfile a S u.representative) (hv : RapidProfile a S v.representative) :
    RapidProfile a S (u - v).representative :=
  rapid_of_agrees (hu.sub hv) fun z q ↦ by rw [sub_apply', u.representative_apply, v.representative_apply]

private theorem rapid_rat_mul (r : ℚ) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (algebraMap ℚ (SlowProfile a) r * u).representative := by
  rw [← Algebra.smul_def]
  exact rapid_of_agrees (hu.smul (r : ℂ)) fun z q ↦ by rw [rat_smul_apply, u.representative_apply]

private theorem rapid_kappa_mul {u : SlowProfile a} (hu : RapidProfile a S u.representative) :
    RapidProfile a S (kappa a * u).representative :=
  rapid_of_agrees hu.mul_time fun z q ↦ by
    rw [kappa, zeroMode_mul_apply, u.representative_apply]
    rfl

private theorem rapid_sum {ι : Type*} (I : Finset ι) (f : ι → SlowProfile a)
    (hf : ∀ i ∈ I, RapidProfile a S (f i).representative) :
    RapidProfile a S (∑ i ∈ I, f i).representative := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact rapid_zero
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact rapid_add (hf i (mem_insert_self _ _)) (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

/-- Rapid profiles in any spatial weight class have bounded Fourier-weighted slow jets. -/
theorem hasPolynomialTimeGrowth_of_rapid {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) : HasPolynomialTimeGrowth u := by
  intro n j
  choose C hC using fun i ↦ hu.2 i j 0 0
  refine ⟨∑ i ∈ range (n + 1), max (C i) 0, 0, sum_nonneg (fun _ _ ↦ le_max_right _ _),
    fun i hi z hz q ↦ ?_⟩
  simp only [pow_zero, mul_one]
  exact (by simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC i z hz q :
    latticeWeight q ^ j * jetNorm u i z q ≤ C i).trans
    ((le_max_left _ _).trans (single_le_sum (fun k _ ↦ le_max_right (C k) 0)
      (mem_range.mpr (Nat.lt_succ_of_le hi))))

private theorem growth_zeroMode (f : ProfilePoint → ℂ)
    (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (h : ∀ n : ℕ, ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ i ≤ n, ∀ z ∈ profileDomain a,
      ‖iteratedFDerivWithin ℝ i f (profileDomain a) z‖ ≤ C * (1 + |z.1|) ^ p) :
    HasPolynomialTimeGrowth (zeroMode f hf) := by
  intro n j
  obtain ⟨C, p, hC, h⟩ := h n
  refine ⟨C, p, hC, fun i hi z hz q ↦ ?_⟩
  rw [(zeroMode f hf).iteratedFDerivWithin_representative_eq (fun y m ↦ f y * latticeDelta m)
    (fun y m ↦ (zeroMode_apply f hf y m).symm) i ⟨z, hz⟩ q]
  by_cases hq : q = 0
  · subst q
    simpa [latticeDelta, latticeWeight] using h i hi z hz
  · simp only [latticeDelta, ite_eq_right hq, mul_zero, iteratedFDerivWithin_fun_zero, norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans (one_le_time z)) _)

/-- Polynomially growing profiles are closed under addition. -/
theorem HasPolynomialTimeGrowth.add {u v : SlowProfile a}
    (hu : HasPolynomialTimeGrowth u) (hv : HasPolynomialTimeGrowth v) :
    HasPolynomialTimeGrowth (u + v) := by
  intro n j
  obtain ⟨C, p, hC, hu⟩ := hu n j
  obtain ⟨D, r, hD, hv⟩ := hv n j
  refine ⟨C + D, max p r, add_nonneg hC hD, fun i hi z hz q ↦ ?_⟩
  rw [(u + v).iteratedFDerivWithin_representative_eq
    (fun y m ↦ u.representative y m + v.representative y m)
    (fun y m ↦ by rw [add_apply, u.representative_apply, v.representative_apply]) i ⟨z, hz⟩ q]
  change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ i
    ((fun y ↦ u.representative y q) + (fun y ↦ v.representative y q))
    (profileDomain a) z‖ ≤ _
  rw [iteratedFDerivWithin_add_apply
    ((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt hz |>.of_le (by simp))
    ((v.locallyRapid_representative.contDiffOn q).contDiffWithinAt hz |>.of_le (by simp))
    (uniqueDiffOn_profile_domain a) hz]
  calc
    _ ≤ latticeWeight q ^ j * (jetNorm u i z q + jetNorm v i z q) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity [one_le_lattice_weight q])
    _ ≤ C * (1 + |z.1|) ^ p + D * (1 + |z.1|) ^ r := by
      rw [mul_add]
      exact add_le_add (hu i hi z hz q) (hv i hi z hz q)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_time z) (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_time z) (le_max_right _ _)) hD)

private theorem growth_zero : HasPolynomialTimeGrowth (0 : SlowProfile a) :=
  hasPolynomialTimeGrowth_of_rapid (S := ∅) rapid_zero

private theorem growth_one : HasPolynomialTimeGrowth (1 : SlowProfile a) := by
  have he : (1 : SlowProfile a) = zeroMode (fun _ ↦ (1 : ℂ)) contDiffOn_const :=
    ext fun z q ↦ by rw [one_apply, zeroMode_apply, one_mul]
  rw [he]
  apply growth_zeroMode
  intro n
  refine ⟨1, 0, zero_le_one, fun i _ z _ ↦ ?_⟩
  cases i with
  | zero => simp only [norm_iteratedFDerivWithin_zero, norm_one, pow_zero, mul_one, le_refl]
  | succ i =>
    simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero, pow_zero, mul_one, zero_le_one]

/-- Multiplication by the slow time is allowed in the polynomial growth algebra. -/
theorem hasPolynomialTimeGrowth_kappa (a : ℝ) : HasPolynomialTimeGrowth (kappa a) := by
  unfold kappa
  apply growth_zeroMode
  let L : ProfilePoint →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  intro n
  refine ⟨1 + ‖L‖, 1, by positivity, fun i _ z hz ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ i (fun y ↦ L y) (profileDomain a) z‖ ≤ _
  have ht : 1 ≤ 1 + |z.1| := one_le_time z
  have hC : 1 ≤ 1 + ‖L‖ := le_add_of_nonneg_right (norm_nonneg _)
  simp only [pow_one]
  cases i with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    change ‖(z.1 : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left
      (zero_le_one.trans ht) hC)
  | succ i =>
    have hL (y : ProfilePoint) (hy : y ∈ profileDomain a) :
        fderivWithin ℝ (fun w ↦ L w) (profileDomain a) y = L :=
      L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_profile_domain a y hy)
    rw [← norm_iteratedFDerivWithin_fderivWithin (uniqueDiffOn_profile_domain a) hz,
      iteratedFDerivWithin_congr hL hz i]
    cases i with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right
        (zero_le_one.trans hC) ht)
    | succ i =>
      simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans ht)

private theorem growth_sum {ι : Type*} (I : Finset ι) (f : ι → SlowProfile a)
    (hf : ∀ i ∈ I, HasPolynomialTimeGrowth (f i)) :
    HasPolynomialTimeGrowth (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact growth_zero
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

/-- A finite convolution product is rapid whenever one designated factor is rapid
and the other factors have polynomial time growth. -/
theorem rapid_finset_prod_of_hasPolynomialTimeGrowth {ι : Type*}
    (I : Finset ι) (f : ι → SlowProfile a) {k : ι} (hk : k ∈ I)
    (hfast : RapidProfile a S (f k).representative)
    (hslow : ∀ j ∈ I, j ≠ k → HasPolynomialTimeGrowth (f j)) :
    RapidProfile a S (∏ j ∈ I, f j).representative := by
  classical
  have hprod (J : Finset ι) (hJ : ∀ j ∈ J, HasPolynomialTimeGrowth (f j)) :
      HasPolynomialTimeGrowth (∏ j ∈ J, f j) := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact growth_one
    | insert j J hj ih =>
      rw [Finset.prod_insert hj]
      exact (hJ j (mem_insert_self _ _)).mul (ih fun l hl ↦ hJ l (mem_insert_of_mem hl))
  rw [← mul_prod_erase I f hk]
  exact rapid_mul_of_hasPolynomialTimeGrowth hfast
    (hprod (I.erase k) fun j hj ↦ hslow j (mem_of_mem_erase hj) (ne_of_mem_erase hj))

/-- A coefficient of a finite Cauchy power uses only polynomially growing slow
profiles when its inputs up to that degree grow polynomially. -/
theorem hasPolynomialTimeGrowth_cauchyPowCoeff (R : ℕ → SlowProfile a) (l n : ℕ)
    (hR : ∀ j ≤ n, HasPolynomialTimeGrowth (R j)) :
    HasPolynomialTimeGrowth (cauchyPowCoeff R l n) := by
  induction l generalizing n with
  | zero =>
    rw [cauchyPowCoeff_zero]
    split
    · exact growth_one
    · exact growth_zero
  | succ l ih =>
    rw [cauchyPowCoeff_succ]
    exact growth_sum _ _ fun j hj ↦ (hR j (Nat.le_of_lt_succ (mem_range.mp hj))).mul
      (ih (n - j) (fun k hk ↦ hR k (hk.trans (Nat.sub_le ..))))

/-- Telescoping the Cauchy products leaves a rapid factor in every term of the
difference of two coefficients. -/
theorem rapid_cauchyPowCoeff_sub (R B : ℕ → SlowProfile a) (l n : ℕ)
    (hR : ∀ j ≤ n, HasPolynomialTimeGrowth (R j))
    (hB : ∀ j ≤ n, HasPolynomialTimeGrowth (B j))
    (hfast : ∀ j ≤ n, RapidProfile a S (R j - B j).representative) :
    RapidProfile a S (cauchyPowCoeff R l n - cauchyPowCoeff B l n).representative := by
  induction l generalizing n with
  | zero =>
    rw [cauchyPowCoeff_zero, cauchyPowCoeff_zero, sub_self]
    exact rapid_zero
  | succ l ih =>
    rw [cauchyPowCoeff_succ, cauchyPowCoeff_succ, ← sum_sub_distrib]
    apply rapid_sum
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hsub : R j * cauchyPowCoeff R l (n - j) - B j * cauchyPowCoeff B l (n - j) =
        (R j - B j) * cauchyPowCoeff R l (n - j) +
          (cauchyPowCoeff R l (n - j) - cauchyPowCoeff B l (n - j)) * B j := by ring
    rw [hsub]
    exact rapid_add
      (rapid_mul_of_hasPolynomialTimeGrowth (hfast j hjn)
        (hasPolynomialTimeGrowth_cauchyPowCoeff R l (n - j)
          (fun k hk ↦ hR k (hk.trans (Nat.sub_le ..)))))
      (rapid_mul_of_hasPolynomialTimeGrowth
        (ih (n - j) (fun k hk ↦ hR k (hk.trans (Nat.sub_le ..)))
          (fun k hk ↦ hB k (hk.trans (Nat.sub_le ..)))
          (fun k hk ↦ hfast k (hk.trans (Nat.sub_le ..)))) (hB j hjn))

/-- For a fixed degree of the inward logarithm, replacing a polynomially growing
background by a rapidly decreasing perturbation of it produces a rapid difference. -/
theorem rapid_logCoeff_sub (R B : ℕ → SlowProfile a) (n : ℕ)
    (hR : ∀ j ≤ n, HasPolynomialTimeGrowth (R j))
    (hB : ∀ j ≤ n, HasPolynomialTimeGrowth (B j))
    (hfast : ∀ j ≤ n, RapidProfile a S (R j - B j).representative) :
    RapidProfile a S (logCoeff (kappa a) R n - logCoeff (kappa a) B n).representative := by
  unfold logCoeff
  rw [← sum_sub_distrib]
  apply rapid_sum
  intro l _
  rw [← mul_sub]
  exact rapid_rat_mul _ (rapid_cauchyPowCoeff_sub _ _ l n
    (fun j hj ↦ (hasPolynomialTimeGrowth_kappa a).mul (hR j hj))
    (fun j hj ↦ (hasPolynomialTimeGrowth_kappa a).mul (hB j hj))
    (fun j hj ↦ by rw [← mul_sub]; exact rapid_kappa_mul (hfast j hj)))

/-- For velocity sequences with zero constant term, the logarithmic difference
at degree `n` only needs jet estimates at indices strictly below `n`. -/
theorem rapid_logCoeff_sub_of_lt (R B : ℕ → SlowProfile a) (n : ℕ)
    (hR₀ : R 0 = 0) (hB₀ : B 0 = 0)
    (hR : ∀ j < n, HasPolynomialTimeGrowth (R j))
    (hB : ∀ j < n, HasPolynomialTimeGrowth (B j))
    (hfast : ∀ j < n, RapidProfile a S (R j - B j).representative) :
    RapidProfile a S (logCoeff (kappa a) R n - logCoeff (kappa a) B n).representative := by
  rw [logCoeff_eq_truncate _ _ hR₀, logCoeff_eq_truncate _ _ hB₀]
  apply rapid_logCoeff_sub
  · intro j _
    unfold truncateProfile
    split
    · exact hR j (by assumption)
    · exact growth_zero
  · intro j _
    unfold truncateProfile
    split
    · exact hB j (by assumption)
    · exact growth_zero
  · intro j _
    by_cases hj : j < n
    · simpa only [truncateProfile, ite_eq_left hj] using hfast j hj
    · simpa only [truncateProfile, ite_eq_right hj, sub_zero] using (rapid_zero (a := a) (S := S))

/-- Every within-jet of a rapid slow profile is continuous up to the initial
time, with the value given by the derivative within the same closed half-space. -/
theorem continuousWithinAt_rapid_jet {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (n : ℕ) (q : WaveLattice) (y : ℝ × ℝ) :
    ContinuousWithinAt (iteratedFDerivWithin ℝ n (fun z ↦ u.representative z q)
      (profileDomain a)) (profileDomain a) (a, y) :=
  (hu.1 q).continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_profile_domain a)
    (a, y) (show (a, y) ∈ profileDomain a from ⟨le_rfl, mem_univ _⟩)

private theorem rapid_directional (v : ProfilePoint) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (directionalDerivation v u).representative :=
  rapid_of_agrees (hu.directional_derivative v) (directionalDerivation_apply v u)

private theorem rapid_fast (d : ℕ) (v : ℝ × ℝ) (w : ℝ) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (fastDirectionalDerivation d v w u).representative := by
  apply rapid_of_agrees (hu.mul_multiplier (B := |v.1| + |v.2| + |w / (d : ℝ)|)
    (k := 1) fun q ↦ by simpa only [pow_one] using norm_lattice_char_derivative_multiplier_le d v w q)
  intro z q
  rw [fastDirectionalDerivation_apply, representative_apply]

private theorem rapid_two_mul {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (2 * u).representative := by
  rw [two_mul]
  exact rapid_add hu hu

private theorem rapid_profileVelocity (P d Λ : ℕ) (F : ℕ → SlowProfile a) (n : ℕ)
    (hF : ∀ j < n, RapidProfile a S (F j).representative) :
    RapidProfile a S (profileVelocity (inwardProfileOperators a P d Λ) F 0 0 n).representative := by
  simp only [profileVelocity, profilePotential, Pi.zero_apply, zero_add, inwardProfileOperators,
    Derivation.coeFn_coe, fastAxialDerivation, kappaDerivation]
  apply rapid_add
  · split
    · rename_i h
      exact rapid_two_mul (rapid_fast _ _ _ (hF _ (by omega)))
    · exact rapid_zero
  · split
    · rename_i h
      exact rapid_two_mul (rapid_directional _ (hF _ (by omega)))
    · exact rapid_zero

private theorem profileVelocity_eq_add_oscillatory (D : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (n : ℕ) :
    profileVelocity D F H Gb n = profileVelocity D 0 H Gb n + profileVelocity D F 0 0 n := by
  unfold profileVelocity profilePotential
  by_cases h₁ : 1 ≤ n <;> by_cases h₂ : 2 ≤ n <;>
    simp only [h₁, h₂, ite_true, ite_false, Pi.zero_apply, map_zero, mul_zero,
      zero_add, add_zero, map_add] <;> ring

private def JointOnly (u : SlowProfile a) : Prop :=
  ∀ (z : profileDomain a) q, q ≠ 0 → u z q = 0

private theorem joint_zero : JointOnly (0 : SlowProfile a) := fun z q _ ↦ zero_apply z q

private theorem joint_add {u v : SlowProfile a} (hu : JointOnly u) (hv : JointOnly v) :
    JointOnly (u + v) :=
  fun z q hq ↦ by rw [add_apply, hu z q hq, hv z q hq, add_zero]

private theorem joint_sub {u v : SlowProfile a} (hu : JointOnly u) (hv : JointOnly v) :
    JointOnly (u - v) :=
  fun z q hq ↦ by rw [sub_apply', hu z q hq, hv z q hq, sub_zero]

private theorem joint_mul {u v : SlowProfile a} (hu : JointOnly u) (hv : JointOnly v) :
    JointOnly (u * v) := by
  intro z q hq
  rw [mul_apply, latticeConv, tsum_eq_single (0 : WaveLattice)]
  · rw [sub_zero, hv z q hq, mul_zero]
  · intro m hm
    rw [hu z m hm, zero_mul]

private theorem joint_rat (r : ℚ) : JointOnly (algebraMap ℚ (SlowProfile a) r) :=
  fun z q hq ↦ by rw [algebraMap_apply, latticeDelta, ite_eq_right hq, mul_zero]

private theorem joint_two_mul {u : SlowProfile a} (hu : JointOnly u) : JointOnly (2 * u) := by
  rw [two_mul]
  exact joint_add hu hu

private theorem joint_sum {ι : Type*} (I : Finset ι) (f : ι → SlowProfile a)
    (hf : ∀ i ∈ I, JointOnly (f i)) : JointOnly (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact joint_zero
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact joint_add (hf i (mem_insert_self _ _)) (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

private theorem joint_directional (v : ProfilePoint) {u : SlowProfile a} (hu : JointOnly u) :
    JointOnly (directionalDerivation v u) :=
  fun z q hq ↦ u.directionalDerivation_apply_eq_zero v q (fun w ↦ hu w q hq) z

private theorem joint_fast (d : ℕ) (v : ℝ × ℝ) (w : ℝ) {u : SlowProfile a} (hu : JointOnly u) :
    JointOnly (fastDirectionalDerivation d v w u) :=
  fun z q hq ↦ by rw [fastDirectionalDerivation_apply, hu z q hq, mul_zero]

private theorem joint_logCoeff (R : ℕ → SlowProfile a) (n : ℕ)
    (hR : ∀ j ≤ n, JointOnly (R j)) : JointOnly (logCoeff (kappa a) R n) := by
  have hκ : JointOnly (kappa a) :=
    fun z q hq ↦ by rw [kappa_apply, latticeDelta, ite_eq_right hq, mul_zero]
  have hc (l n : ℕ) (h : ∀ j ≤ n, JointOnly (R j)) :
      JointOnly (cauchyPowCoeff (fun j ↦ kappa a * R j) l n) := by
    induction l generalizing n with
    | zero =>
      rw [cauchyPowCoeff_zero]
      split
      · exact fun z q hq ↦ by rw [one_apply, latticeDelta, ite_eq_right hq]
      · exact joint_zero
    | succ l ih =>
      rw [cauchyPowCoeff_succ]
      exact joint_sum _ _ fun j hj ↦ joint_mul
        (joint_mul hκ (h j (Nat.le_of_lt_succ (mem_range.mp hj))))
        (ih (n - j) fun k hk ↦ h k (hk.trans (Nat.sub_le ..)))
  unfold logCoeff
  exact joint_sum _ _ fun l _ ↦ joint_mul (joint_rat _) (hc l n hR)

private theorem joint_logCoeff_of_lt (R : ℕ → SlowProfile a) (n : ℕ)
    (hR₀ : R 0 = 0) (hR : ∀ j < n, JointOnly (R j)) :
    JointOnly (logCoeff (kappa a) R n) := by
  rw [logCoeff_eq_truncate _ _ hR₀]
  apply joint_logCoeff
  intro j _
  unfold truncateProfile
  split
  · exact hR j (by assumption)
  · exact joint_zero

private theorem joint_profileVelocity (P d Λ : ℕ) (H Gb : ℕ → SlowProfile a) (n : ℕ)
    (hH : ∀ j ≤ n - 2, JointOnly (H j)) (hGb : ∀ j ≤ n - 2, JointOnly (Gb j)) :
    JointOnly (profileVelocity (inwardProfileOperators a P d Λ) 0 H Gb n) := by
  simp only [profileVelocity, profilePotential, Pi.zero_apply, add_zero, inwardProfileOperators,
    Derivation.coeFn_coe, fastAxialDerivation, kappaDerivation, map_zero, mul_zero, ite_self, zero_add]
  split
  · exact joint_two_mul (joint_directional _ (joint_add (hGb _ le_rfl) (hH _ le_rfl)))
  · exact joint_zero

private theorem joint_profileResidual (P d Λ : ℕ) (ℓ : ℝ) (n : ℕ)
    (H Gb : ℕ → SlowProfile a) (hH : ∀ j ≤ n - 2, JointOnly (H j)) (hGb : ∀ j ≤ n - 2, JointOnly (Gb j)) :
    JointOnly (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) n 0 H Gb) := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D 0 H Gb
  have hR (j : ℕ) (hj : j ≤ n) : JointOnly (R j) :=
    joint_profileVelocity P d Λ H Gb j
      (fun k hk ↦ hH k (hk.trans (Nat.sub_le_sub_right hj 2)))
      (fun k hk ↦ hGb k (hk.trans (Nat.sub_le_sub_right hj 2)))
  have hR₀ : R 0 = 0 := by simp [R, profileVelocity]
  have hL : JointOnly (profileLaplacian D (profilePotential 0 H Gb (n - 2))) := by
    have h : JointOnly (profilePotential 0 H Gb (n - 2)) := by
      simpa only [profilePotential, Pi.zero_apply, add_zero] using joint_add (hGb (n - 2) le_rfl) (hH (n - 2) le_rfl)
    exact joint_add (joint_directional _ (joint_directional _ h))
      (joint_directional _ (joint_directional _ h))
  have hT : JointOnly (D.slow (logCoeff (kappa a) R n)) :=
    joint_directional _ (joint_logCoeff_of_lt R n hR₀ fun j hj ↦ hR j hj.le)
  have hT' : JointOnly (D.fast (logCoeff (kappa a) R (n + 1))) :=
    joint_fast _ _ _ (joint_logCoeff_of_lt R (n + 1) hR₀ fun j hj ↦ hR j (by omega))
  have hℓ : JointOnly (ell a ℓ) :=
    fun z q hq ↦ by rw [ell_apply, latticeDelta, ite_eq_right hq, mul_zero]
  unfold profileResidualCoeff
  simp only [Pi.zero_apply, profilePrincipal, profileMixed, map_zero, mul_zero, add_zero,
    ite_self, zero_add]
  refine joint_add (joint_sub (joint_add (joint_add ?_ hT) hT') (hR n le_rfl)) ?_
  · split
    · exact joint_mul (joint_rat _) hL
    · exact joint_zero
  · split
    · exact joint_two_mul hℓ
    · exact joint_zero

private theorem projected_eq_mask_sub (T : Set WaveLattice) (hT : 0 ∉ T)
    (u b : SlowProfile a) (hb : JointOnly b) :
    mask T u = mask T (u - b) := by
  apply ext
  intro z q
  by_cases hq : q ∈ T
  · have hq₀ : q ≠ 0 := fun he ↦ hT (he ▸ hq)
    rw [mask_apply, mask_apply, indicator_of_mem hq, indicator_of_mem hq,
      sub_apply', hb z q hq₀, sub_zero]
  · rw [mask_apply, mask_apply, indicator_of_notMem hq, indicator_of_notMem hq]

/-- With a jointly supported background, the nonzero modes of a fixed inward
logarithmic coefficient come from the rapid perturbation. -/
theorem rapid_mask_logCoeff (T : Set WaveLattice) (hT : 0 ∉ T) (R B : ℕ → SlowProfile a)
    (n : ℕ) (hB : ∀ j ≤ n, HasPolynomialTimeGrowth (B j))
    (hB₀ : ∀ j ≤ n, ∀ (z : profileDomain a) q, q ≠ 0 → B j z q = 0)
    (hfast : ∀ j ≤ n, RapidProfile a S (R j - B j).representative) :
    RapidProfile a S (mask T (logCoeff (kappa a) R n)).representative := by
  have hR j (hj : j ≤ n) : HasPolynomialTimeGrowth (R j) := by
    have h := (hB j hj).add (hasPolynomialTimeGrowth_of_rapid (hfast j hj))
    rwa [add_sub_cancel] at h
  rw [projected_eq_mask_sub T hT _ _ (joint_logCoeff B n hB₀)]
  exact rapid_mask (rapid_logCoeff_sub R B n hR hB hfast) T

/-- Within differentiation preserves polynomial time growth, with estimates at
one higher jet order. -/
theorem HasPolynomialTimeGrowth.directionalDerivation {u : SlowProfile a}
    (hu : HasPolynomialTimeGrowth u) (v : ProfilePoint) :
    HasPolynomialTimeGrowth (SlowProfile.directionalDerivation v u) := by
  intro n j
  obtain ⟨C, p, hC, hu⟩ := hu (n + 1) j
  refine ⟨‖v‖ * C, p, mul_nonneg (norm_nonneg _) hC, fun i hi z hz q ↦ ?_⟩
  rw [(SlowProfile.directionalDerivation v u).iteratedFDerivWithin_representative_eq
    (fun y m ↦ fderivWithin ℝ (fun w ↦ u.representative w m) (profileDomain a) y v)
    (fun y m ↦ (directionalDerivation_apply v u y m).symm) i ⟨z, hz⟩ q]
  have hs := uniqueDiffOn_profile_domain a
  have hD := ((contDiffOn_succ_iff_fderivWithin (n := ∞) hs).mp
    (u.locallyRapid_representative.contDiffOn q)).2.2
  have hj := norm_iteratedFDerivWithin_clm_apply_const (c := v)
    (hD.contDiffWithinAt hz) hs hz (n := i) (by simp)
  rw [norm_iteratedFDerivWithin_fderivWithin hs hz] at hj
  refine (mul_le_mul_of_nonneg_left hj (by positivity [one_le_lattice_weight q])).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu (i + 1) (Nat.succ_le_succ hi) z hz q) (norm_nonneg _)

private theorem growth_profileVelocity_background (P d Λ : ℕ) (H Gb : ℕ → SlowProfile a)
    (n : ℕ) (hH : ∀ j ≤ n - 2, HasPolynomialTimeGrowth (H j))
    (hGb : ∀ j ≤ n - 2, HasPolynomialTimeGrowth (Gb j)) :
    HasPolynomialTimeGrowth (profileVelocity (inwardProfileOperators a P d Λ) 0 H Gb n) := by
  simp only [profileVelocity, profilePotential, Pi.zero_apply, add_zero, inwardProfileOperators,
    Derivation.coeFn_coe, kappaDerivation, map_zero, mul_zero, ite_self, zero_add]
  split
  · rw [two_mul]
    have h := ((hGb (n - 2) le_rfl).add (hH (n - 2) le_rfl)).directionalDerivation (1, 0, 0)
    exact h.add h
  · exact growth_zero

private theorem rapid_principal (P d Λ : ℕ) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (profilePrincipal (inwardProfileOperators a P d Λ) u).representative := by
  simp only [profilePrincipal, inwardProfileOperators, Derivation.coeFn_coe, fastTemporalDerivation,
    fastAxialDerivation, fastSpatialDerivation₁, fastSpatialDerivation₂]
  exact rapid_add (rapid_two_mul (rapid_fast _ _ _ (rapid_fast _ _ _ hu)))
    (rapid_rat_mul _ (rapid_add (rapid_fast _ _ _ (rapid_fast _ _ _ hu))
      (rapid_fast _ _ _ (rapid_fast _ _ _ hu))))

private theorem rapid_mixed (P d Λ : ℕ) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (profileMixed (inwardProfileOperators a P d Λ) u).representative := by
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe, fastTemporalDerivation,
    fastSpatialDerivation₁, fastSpatialDerivation₂, kappaDerivation, spatialDerivation₁, spatialDerivation₂]
  exact rapid_add (rapid_add (rapid_two_mul (rapid_fast _ _ _ (rapid_directional _ hu)))
    (rapid_fast _ _ _ (rapid_directional _ hu))) (rapid_fast _ _ _ (rapid_directional _ hu))

private theorem rapid_laplacian (P d Λ : ℕ) {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (profileLaplacian (inwardProfileOperators a P d Λ) u).representative :=
  rapid_add (rapid_directional _ (rapid_directional _ hu))
    (rapid_directional _ (rapid_directional _ hu))

private theorem profileResidualCoeff_sub_joint_background (D : ProfileOperators (SlowProfile a))
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) :
    let R := profileVelocity D F H Gb
    let B := profileVelocity D 0 H Gb
    profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb -
        profileResidualCoeff D (kappa a) (ell a ℓ) i 0 H Gb =
      profilePrincipal D (F i) + profileMixed D (F (i - 1)) +
      algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * profileLaplacian D (F (i - 2)) +
      D.slow (logCoeff (kappa a) R i - logCoeff (kappa a) B i) +
      D.fast (logCoeff (kappa a) R (i + 1) - logCoeff (kappa a) B (i + 1)) -
      profileVelocity D F 0 0 i := by
  have hL : profileLaplacian D (profilePotential F H Gb (i - 2)) =
      profileLaplacian D (profilePotential 0 H Gb (i - 2)) + profileLaplacian D (F (i - 2)) := by
    simp only [profileLaplacian, profilePotential, Pi.zero_apply, add_zero, map_add]
    ring
  dsimp only
  unfold profileResidualCoeff
  rw [hL, map_sub, map_sub, profileVelocity_eq_add_oscillatory D F H Gb i]
  simp only [ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega), Pi.zero_apply]
  simp only [profilePrincipal, profileMixed, map_zero, mul_zero, add_zero]
  ring

/-- The order-`i` inward residual on any set of nonzero wave labels is rapid.
Here `F` is the available oscillatory potential, and the slow correction `H`
and radial background `Gb` are joint modes whose slow jets grow polynomially. -/
theorem rapid_mask_inward_profileResidualCoeff (P d Λ : ℕ) (ℓ : ℝ)
    (T : Set WaveLattice) (hT : 0 ∉ T) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j ≤ i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hGb₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → Gb j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) (hGb : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (Gb j)) :
    RapidProfile a S (mask T (profileResidualCoeff (inwardProfileOperators a P d Λ)
      (kappa a) (ell a ℓ) i F H Gb)).representative := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D F H Gb
  let B := profileVelocity D 0 H Gb
  have hR₀ : R 0 = 0 := by simp [R, profileVelocity]
  have hB₀ : B 0 = 0 := by simp [B, profileVelocity]
  have hB j (hj : j ≤ i) : HasPolynomialTimeGrowth (B j) :=
    growth_profileVelocity_background P d Λ H Gb j
      (fun k hk ↦ hH k (hk.trans (Nat.sub_le_sub_right hj 2)))
      (fun k hk ↦ hGb k (hk.trans (Nat.sub_le_sub_right hj 2)))
  have hosc j (hj : j ≤ i) :
      RapidProfile a S (profileVelocity D F 0 0 j).representative :=
    rapid_profileVelocity P d Λ F j (fun k hk ↦ hF k (by omega))
  have hfast j (hj : j ≤ i) : RapidProfile a S (R j - B j).representative := by
    change RapidProfile a S (profileVelocity D F H Gb j - B j).representative
    rw [profileVelocity_eq_add_oscillatory, add_sub_cancel_left]
    exact hosc j hj
  have hR j (hj : j ≤ i) : HasPolynomialTimeGrowth (R j) := by
    have h := (hB j hj).add (hasPolynomialTimeGrowth_of_rapid (hfast j hj))
    rwa [add_sub_cancel] at h
  have hTi := rapid_logCoeff_sub_of_lt R B i hR₀ hB₀
    (fun j hj ↦ hR j hj.le) (fun j hj ↦ hB j hj.le) (fun j hj ↦ hfast j hj.le)
  have hTi' := rapid_logCoeff_sub_of_lt R B (i + 1) hR₀ hB₀
    (fun j hj ↦ hR j (by omega)) (fun j hj ↦ hB j (by omega)) (fun j hj ↦ hfast j (by omega))
  rw [projected_eq_mask_sub T hT _ _ (joint_profileResidual P d Λ ℓ i H Gb hH₀ hGb₀)]
  apply rapid_mask _ T
  rw [profileResidualCoeff_sub_joint_background _ ℓ F H Gb hi]
  exact rapid_sub (rapid_add (rapid_add (rapid_add (rapid_add
    (rapid_principal P d Λ (hF i le_rfl))
    (rapid_mixed P d Λ (hF _ (Nat.sub_le ..))))
    (rapid_rat_mul _ (rapid_laplacian P d Λ (hF _ (Nat.sub_le ..)))))
    (rapid_directional (1, 0, 0) hTi)) (rapid_fast d 0 1 hTi')) (hosc i (by omega))

/-- On resonant labels, the order-`i` residual depends only on the oscillatory
potentials below order `i`. Its weighted jets are rapid on any such projection
excluding the joint constant. -/
theorem rapid_mask_known_inward_resonant_residual (P d Λ : ℕ) (ℓ : ℝ)
    (T : Set WaveLattice) (hT₀ : 0 ∉ T)
    (hT : ∀ q ∈ T, latticeInwardSymbol P d Λ q = 0)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hGb₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → Gb j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) (hGb : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (Gb j)) :
    RapidProfile a S (mask T (profileResidualCoeff (inwardProfileOperators a P d Λ)
      (kappa a) (ell a ℓ) i F H Gb)).representative := by
  let D := inwardProfileOperators a P d Λ
  let E (G : ℕ → SlowProfile a) := profileResidualCoeff D (kappa a) (ell a ℓ) i G H Gb
  have he : mask T (E F) = mask T (E (truncateProfile i F)) := by
    apply ext
    intro z q
    by_cases hq : q ∈ T
    · rw [mask_apply, mask_apply, indicator_of_mem hq, indicator_of_mem hq]
      have h := profileResidualCoeff_sub_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (F' := F) (F := truncateProfile i F) (i := i)
        (fun j hj ↦ by rw [truncateProfile, ite_eq_left hj])
      have heval := congrArg (fun w : SlowProfile a ↦ w z q) h
      rw [sub_apply', inward_profile_principal_apply, hT q hq, Complex.ofReal_zero, zero_mul] at heval
      exact sub_eq_zero.mp heval
    · rw [mask_apply, mask_apply, indicator_of_notMem hq, indicator_of_notMem hq]
  change RapidProfile a S (mask T (E F)).representative
  rw [he]
  apply rapid_mask_inward_profileResidualCoeff P d Λ ℓ T hT₀ _ H Gb hi _ hH₀ hGb₀ hH hGb
  intro j _
  unfold truncateProfile
  split
  · exact hF j (by assumption)
  · exact rapid_zero

/-- The normalized right side of the characteristic equation is rapid after
multiplying the nonzero angular resonant projection by the squared speed. -/
theorem rapid_normalized_inward_resonant_forcing (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hGb₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → Gb j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) (hGb : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (Gb j)) :
    let T := {q : WaveLattice | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
    let E := profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb
    RapidProfile a S (fun z q ↦ (planarNormSq (latticeVelocity Λ q.1) : ℂ) *
      (mask T E).representative z q) := by
  dsimp only
  let T := {q : WaveLattice | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
  have hT₀ : 0 ∉ T := fun h ↦ h.1 rfl
  exact (rapid_mask_known_inward_resonant_residual P d Λ ℓ T hT₀
    (fun _ h ↦ h.2) F H Gb hi hF hH₀ hGb₀ hH hGb).mul_lattice_damping Λ

private theorem growth_ell (a r : ℝ) : HasPolynomialTimeGrowth (ell a r) := by
  unfold ell
  apply growth_zeroMode
  intro n
  refine ⟨‖(r : ℂ)‖, 0, norm_nonneg _, fun i _ z _ ↦ ?_⟩
  cases i with
  | zero => simp only [norm_iteratedFDerivWithin_zero, pow_zero, mul_one, le_refl]
  | succ i =>
    simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero, pow_zero, mul_one, norm_nonneg]

private theorem growth_kappa_pow (a : ℝ) (p : ℕ) : HasPolynomialTimeGrowth (kappa a ^ p) := by
  induction p with
  | zero => rw [pow_zero]; exact growth_one
  | succ p ih => rw [pow_succ]; exact ih.mul (hasPolynomialTimeGrowth_kappa a)

private theorem kappa_pow_apply' (p : ℕ) (z : profileDomain a) (q : WaveLattice) :
    (kappa a ^ p) z q = (z.val.1 : ℂ) ^ p * latticeDelta q := by
  induction p with
  | zero => rw [pow_zero, pow_zero, one_apply, one_mul]
  | succ p ih =>
    rw [pow_succ' (kappa a), kappa, zeroMode_mul_apply]
    change (z.val.1 : ℂ) * ((kappa a ^ p) z q) = _
    rw [ih, pow_succ', mul_assoc]

/-- The actual radial Taylor potential contributes only a polynomial in slow
time to the jet bounds, at every fixed order. -/
theorem hasPolynomialTimeGrowth_radialPotentialCoeff (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ) :
    HasPolynomialTimeGrowth (radialPotentialCoeff a c ℓ n) := by
  by_cases hn : n % 2 = 0
  · let p := n / 2 + 1
    let C := c p * ℓ ^ p / (2 * (p : ℝ))
    have he : radialPotentialCoeff a c ℓ n =
        ell a C * (kappa a ^ p + ell a (-1)) := by
      apply ext
      intro z q
      rw [radialPotentialCoeff_apply, radialProfilePotentialCoeff, ite_eq_left hn,
        ell, zeroMode_mul_apply, add_apply, kappa_pow_apply', ell_apply]
      simp only [p, C, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [he]
    exact (growth_ell a C).mul ((growth_kappa_pow a p).add (growth_ell a (-1)))
  · have he : radialPotentialCoeff a c ℓ n = 0 := ext fun z q ↦ by
      rw [radialPotentialCoeff_apply, radialProfilePotentialCoeff, ite_eq_right hn,
        Complex.ofReal_zero, zero_mul, zero_apply]
    rw [he]
    exact growth_zero

/-- The exact off-incident residual projection is rapid for the radial Taylor
background. This supplies the source premise of the off-incident solve. -/
theorem rapid_offIncident_known_residual {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (ℓ : ℝ) (F H : ℕ → SlowProfile a) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) :
    RapidProfile a S (mask labels.offIncidentResonances
      (profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
        (kappa a) (ell a ℓ) i F H (radialPotentialCoeff a c ℓ))).representative := by
  have hT₀ : 0 ∉ labels.offIncidentResonances := fun h ↦ h.1.1 rfl
  exact rapid_mask_known_inward_resonant_residual labels.P labels.d Λ ℓ _ hT₀
    (fun _ h ↦ h.1.2) F H _ hi hF hH₀
    (fun j _ z q hq ↦ by rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero])
    hH (fun j _ ↦ hasPolynomialTimeGrowth_radialPotentialCoeff a c ℓ j)

end SlowProfile

end

end NLW
