module

public import NLW.Angular.ProfileJets
public import NLW.Angular.Determinant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exterior tails of rapid Fourier profiles

The chart radii are Euclidean. The profile weight uses the distance for the
product max norm, so the Euclidean gap is divided by `√2`.
-/

public section

open Set Filter
open scoped Topology

namespace NLW

private theorem norm_toLp_two_real_pair (x : ℝ × ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (planarNormSq x) := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs, planarNormSq]

private theorem sqrt_planarNormSq_le_sqrt_two_mul_norm (x : ℝ × ℝ) :
    Real.sqrt (planarNormSq x) ≤ Real.sqrt 2 * ‖x‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), planarNormSq, two_mul]
  exact add_le_add
    (by simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg x.1) (norm_fst_le x) 2)
    (by simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg x.2) (norm_snd_le x) 2)

/-- A Euclidean disk of radius `2D` is separated from the exterior of the
Euclidean disk of radius `3D` by max-norm distance at least `D / √2`.
The set is nonempty because Mathlib's distance to the empty set is zero. -/
theorem div_sqrt_two_le_infDist_of_planar_radius {S : Set (ℝ × ℝ)}
    {D : ℝ} {y : ℝ × ℝ} (hS : S.Nonempty)
    (hinner : ∀ x ∈ S, Real.sqrt (planarNormSq x) ≤ 2 * D)
    (houter : 3 * D ≤ Real.sqrt (planarNormSq y)) :
    D / Real.sqrt 2 ≤ Metric.infDist y S := by
  apply (Metric.le_infDist hS).2
  intro x hx
  have htri := norm_le_norm_add_norm_sub' (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [← WithLp.toLp_sub, norm_toLp_two_real_pair, norm_toLp_two_real_pair,
    norm_toLp_two_real_pair] at htri
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), dist_eq_norm, mul_comm]
  linarith only [hinner x hx, houter, htri, sqrt_planarNormSq_le_sqrt_two_mul_norm (y - x)]

/-- The contribution of one mode to a weighted absolute slow-jet sum. -/
@[expose] noncomputable def profileWeightedJet (a : ℝ) (S : Set (ℝ × ℝ))
    (f : ProfilePoint → WaveLattice → ℂ) (n j b c : ℕ) (z : ProfilePoint)
    (q : WaveLattice) : ℝ :=
  (latticeWeight q ^ j * profileSlowWeight S b c z) *
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖

/-- The universal lattice summation factor for a loss of eight frequency weights. -/
@[expose] noncomputable def profileJetLatticeConstant : ℝ :=
  ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8

private theorem profile_jet_lattice_constant_nonneg : 0 ≤ profileJetLatticeConstant :=
  tsum_nonneg fun q ↦ pow_nonneg
    (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _

private theorem profile_weighted_jet_nonneg (a : ℝ) (S : Set (ℝ × ℝ))
    (f : ProfilePoint → WaveLattice → ℂ) (n j b c : ℕ) (z : ProfilePoint)
    (q : WaveLattice) : 0 ≤ profileWeightedJet a S f n j b c z q :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))) (norm_nonneg _)

/-- A stronger pointwise jet seminorm controls the corresponding absolute sum.
Eight frequency weights pay for summation and the extra spatial weights give
the factor `r⁻ᵐ`. The input can be supplied by a quantitative estimate on a family. -/
theorem summable_and_tsum_profile_weighted_jet_le_of_seminorm
    {a C r : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {n j b c m : ℕ} {z : ProfilePoint} (hr : 0 < r)
    (hgap : r ≤ 1 + Metric.infDist z.2 S)
    (hC : ∀ q, profileWeightedJet a S f n (j + 8) b (c + m) z q ≤ C) :
    Summable (profileWeightedJet a S f n j b c z) ∧
      (∑' q, profileWeightedJet a S f n j b c z q) ≤
        C * profileJetLatticeConstant / r ^ m := by
  have hpoint (q : WaveLattice) :
      profileWeightedJet a S f n j b c z q ≤
        (C / r ^ m) * (latticeWeight q)⁻¹ ^ 8 := by
    have hw : 0 < latticeWeight q := zero_lt_one.trans_le (one_le_lattice_weight q)
    have hden : 0 < r ^ m * latticeWeight q ^ 8 := mul_pos (pow_pos hr _) (pow_pos hw _)
    rw [inv_pow, ← div_eq_mul_inv, div_div]
    apply (le_div_iff₀ hden).2
    calc
      _ ≤ profileWeightedJet a S f n j b c z q *
          ((1 + Metric.infDist z.2 S) ^ m * latticeWeight q ^ 8) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hgap _) (pow_nonneg hw.le _))
          (profile_weighted_jet_nonneg a S f n j b c z q)
      _ = profileWeightedJet a S f n (j + 8) b (c + m) z q := by
        simp only [profileWeightedJet, profileSlowWeight, pow_add]
        ring
      _ ≤ C := hC q
  have hmajor := summable_inv_lattice_weight_pow_eight.mul_left (C / r ^ m)
  have hs := hmajor.of_nonneg_of_le (profile_weighted_jet_nonneg a S f n j b c z) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [summable_inv_lattice_weight_pow_eight.tsum_mul_left, profileJetLatticeConstant]
  ring

/-- Outside radius `3D`, a bound for the stronger seminorm gives an explicit
bound for the absolute jet sum with any prescribed inverse power of `D`. -/
theorem summable_and_tsum_profile_weighted_jet_le_of_planar_radius
    {a C D : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {n j b c m : ℕ} {z : ProfilePoint} (hD : 0 < D) (hS : S.Nonempty)
    (hinner : ∀ x ∈ S, Real.sqrt (planarNormSq x) ≤ 2 * D)
    (houter : 3 * D ≤ Real.sqrt (planarNormSq z.2))
    (hC : ∀ q, profileWeightedJet a S f n (j + 8) b (c + m) z q ≤ C) :
    Summable (profileWeightedJet a S f n j b c z) ∧
      (∑' q, profileWeightedJet a S f n j b c z q) ≤
        C * profileJetLatticeConstant * (Real.sqrt 2) ^ m / D ^ m := by
  have h := summable_and_tsum_profile_weighted_jet_le_of_seminorm
    (div_pos hD (Real.sqrt_pos.2 (by norm_num)))
    ((div_sqrt_two_le_infDist_of_planar_radius hS hinner houter).trans
      (le_add_of_nonneg_left zero_le_one)) hC
  rw [div_pow, div_div_eq_mul_div] at h
  exact h

/-- For a fixed rapid profile, all weighted jet sums decay uniformly in the
exterior region. The uniform coefficient comes from the stronger seminorm. -/
theorem RapidProfile.exists_tsum_weighted_jet_le_of_planar_radius
    {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) (hS : S.Nonempty) (n j b c m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ D > (0 : ℝ), (∀ x ∈ S, Real.sqrt (planarNormSq x) ≤ 2 * D) →
      ∀ z ∈ profileDomain a, 3 * D ≤ Real.sqrt (planarNormSq z.2) →
      Summable (profileWeightedJet a S f n j b c z) ∧
        (∑' q, profileWeightedJet a S f n j b c z q) ≤ C / D ^ m := by
  obtain ⟨B, hB⟩ := hf.2 n (j + 8) b (c + m)
  refine ⟨max B 0 * profileJetLatticeConstant * (Real.sqrt 2) ^ m,
    mul_nonneg (mul_nonneg (le_max_right _ _) profile_jet_lattice_constant_nonneg)
      (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro D hD hinner z hz houter
  exact summable_and_tsum_profile_weighted_jet_le_of_planar_radius hD hS hinner houter
    (fun q ↦ (hB z hz q).trans (le_max_left _ _))

/-- At the chart scale `D = ε^(-1/256)`, a source seminorm of size `C * D^L`
gives order `ε^A` even after an additional loss `D^P`, provided the extra
spatial weight is at least `256 * A + L + P`. -/
theorem summable_and_tsum_profile_weighted_jet_le_rpow
    {a ε C L P A : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {n j b c m : ℕ} {z : ProfilePoint}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC₀ : 0 ≤ C) (hm : 256 * A + L + P ≤ (m : ℝ))
    (hS : S.Nonempty) :
    let D := ε ^ (-1 / 256 : ℝ)
    (∀ x ∈ S, Real.sqrt (planarNormSq x) ≤ 2 * D) →
    3 * D ≤ Real.sqrt (planarNormSq z.2) →
    (∀ q, profileWeightedJet a S f n (j + 8) b (c + m) z q ≤ C * D ^ L) →
    Summable (profileWeightedJet a S f n j b c z) ∧
      D ^ P * (∑' q, profileWeightedJet a S f n j b c z q) ≤
        (C * profileJetLatticeConstant * (Real.sqrt 2) ^ m) * ε ^ A := by
  intro D hinner houter hC
  have hD : 0 < D := Real.rpow_pos_of_pos hε _
  obtain ⟨hs, ht⟩ :=
    summable_and_tsum_profile_weighted_jet_le_of_planar_radius hD hS hinner houter hC
  refine ⟨hs, (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hD.le _)).trans ?_⟩
  have hpow : D ^ P * D ^ L / D ^ m ≤ ε ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD, ← Real.rpow_sub hD]
    change (ε ^ (-1 / 256 : ℝ)) ^ (P + L - (m : ℝ)) ≤ _
    rw [← Real.rpow_mul hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hm])
  calc
    _ = (C * profileJetLatticeConstant * (Real.sqrt 2) ^ m) *
        (D ^ P * D ^ L / D ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (mul_nonneg hC₀ profile_jet_lattice_constant_nonneg)
        (pow_nonneg (Real.sqrt_nonneg _) _))

/-- Uniform exterior decay to every algebraic order for families with polynomial
seminorm bounds. The seminorm constant may vary with the derivative and weight
orders. At the chosen orders it is shared by all scales, times, and chart points. -/
theorem exists_uniform_tsum_profile_weighted_jet_le_rpow
    {L P : ℝ} {a : ℝ → ℝ} {S : ℝ → Set (ℝ × ℝ)}
    {f : ℝ → ProfilePoint → WaveLattice → ℂ}
    (n j b c : ℕ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (S ε).Nonempty ∧
      ∀ x ∈ S ε, Real.sqrt (planarNormSq x) ≤ 2 * ε ^ (-1 / 256 : ℝ))
    (hseminorm : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ z ∈ profileDomain (a ε), ∀ q,
        profileWeightedJet (a ε) (S ε) (f ε) n (j + 8) b (c + m) z q ≤
          C * (ε ^ (-1 / 256 : ℝ)) ^ L) (A : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ profileDomain (a ε),
      let D := ε ^ (-1 / 256 : ℝ)
      3 * D ≤ Real.sqrt (planarNormSq z.2) →
      Summable (profileWeightedJet (a ε) (S ε) (f ε) n j b c z) ∧
        D ^ P * (∑' q, profileWeightedJet (a ε) (S ε) (f ε) n j b c z q) ≤ K * ε ^ A := by
  obtain ⟨m, hm⟩ := exists_nat_ge (256 * A + L + P)
  obtain ⟨C, hC₀, hC⟩ := hseminorm m
  refine ⟨C * profileJetLatticeConstant * (Real.sqrt 2) ^ m,
    mul_nonneg (mul_nonneg hC₀ profile_jet_lattice_constant_nonneg)
      (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hS, hC] with ε hε hsupport hbound
  intro z hz D houter
  exact summable_and_tsum_profile_weighted_jet_le_rpow hε.1 hε.2 hC₀ hm hsupport.1
    hsupport.2 houter (hbound z hz)

end NLW
