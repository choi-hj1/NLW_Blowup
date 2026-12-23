module

public import NLW.Angular.ResonantKnown
public import NLW.Angular.InwardScaleProducts

import NLW.Angular.InwardLogFast
import NLW.Angular.InwardFactorBounds
import NLW.Angular.JointSource
import NLW.Angular.ProfileLinearBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale-one jet bounds for the known inward resonant residual

The angular resonance projection kills the principal term, joint linear terms,
and the contribution of the axial update. The logarithmic terms retain all
products containing the preceding nonresonant potential.
-/

public section

namespace NLW

open SlowProfile Set

noncomputable section

variable {a : ℝ} {P d Λ : ℕ}

private theorem sub_apply_here (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private theorem directional_congr {u w : SlowProfile a} (v : ProfilePoint) (q : WaveLattice)
    (he : ∀ y : profileDomain a, u y q = w y q) (z : profileDomain a) :
    directionalDerivation v u z q = directionalDerivation v w z q := by
  rw [u.directionalDerivation_apply_of_coefficient_eq v q (fun y ↦ w.representative y q)
    (fun y ↦ (w.representative_apply y q).trans (he y).symm) z, directionalDerivation_apply]

private theorem mask_directional_apply (T : Set WaveLattice) (v : ProfilePoint)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v (mask T u) z q =
      T.indicator (directionalDerivation v u z : WaveLattice → ℂ) q := by
  by_cases hq : q ∈ T
  · rw [indicator_of_mem hq]
    exact directional_congr v q
      (fun y ↦ (mask_apply T u y q).trans (indicator_of_mem hq _)) z
  · rw [indicator_of_notMem hq]
    exact (mask T u).directionalDerivation_apply_eq_zero v q
      (fun y ↦ (mask_apply T u y q).trans (indicator_of_notMem hq _)) z

/-- On the nonzero angular resonances the actual updated residual is the sum of
the two masked logarithmic derivatives and the projected linear terms from the
lower oscillatory potentials. -/
theorem inward_known_resonant_residual_eq_masked_terms
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (c : ℕ → ℝ)
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hH : ∀ (y : profileDomain a) q, q ≠ 0 → H (i - 2) y q = 0) :
    let O := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let T : Set WaveLattice := {q | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
    let L := logCoeff (kappa a) (profileVelocity O F H Gb)
    inwardKnownResonantResidual P d Λ ℓ c i F H =
      mask T (profileMixed O (F (i - 1)) +
        algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * profileLaplacian O (F (i - 2)) -
        inwardVelocityFactor O F H Gb i .fast) +
      kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1))) := by
  intro O Gb T L
  apply SlowProfile.ext
  intro z q
  rw [inward_known_resonant_residual_apply]
  have hk : kappaDerivation a (mask T (L i)) z q =
      T.indicator (kappaDerivation a (L i) z : WaveLattice → ℂ) q :=
    mask_directional_apply T (1, 0, 0) _ z q
  simp only [SlowProfile.add_apply, mask_apply, hk]
  by_cases hq : q ∈ T
  · have hres : q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0 := hq
    have hq₀ : q ≠ 0 := fun he ↦ hres.1 (congrArg Prod.fst he)
    rw [ite_eq_left hres,
      inward_residual_axialPotentialUpdate_apply_of_angular_resonance hP hd ℓ F H Gb hi
        hIncident z hres.1 hres.2, indicator_of_mem hq, indicator_of_mem hq]
    have hfast : fastAxialDerivation d (mask T (L (i + 1))) z q =
        fastAxialDerivation d (L (i + 1)) z q := by
      rw [fastAxialDerivation_apply, fastAxialDerivation_apply, mask_apply, indicator_of_mem hq]
    rw [hfast]
    have hpot (y : profileDomain a) :
        profilePotential F H Gb (i - 2) y q = F (i - 2) y q := by
      simp only [profilePotential, SlowProfile.add_apply, Gb, radialPotentialCoeff_apply,
        latticeDelta, ite_eq_right hq₀, mul_zero, hH y q hq₀, add_zero, zero_add]
    have hderiv (v : ProfilePoint) (y : profileDomain a) :
        directionalDerivation v (profilePotential F H Gb (i - 2)) y q =
          directionalDerivation v (F (i - 2)) y q :=
      directional_congr v q hpot y
    have hlap : profileLaplacian O (profilePotential F H Gb (i - 2)) z q =
        profileLaplacian O (F (i - 2)) z q := by
      simp only [O, profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe,
        spatialDerivation₁, spatialDerivation₂, SlowProfile.add_apply]
      rw [directional_congr _ q (hderiv (0, 1, 0)) z,
        directional_congr _ q (hderiv (0, 0, 1)) z]
    have hvel : profileVelocity O F H Gb i z q =
        inwardVelocityFactor O F H Gb i .fast z q := by
      simp only [inwardVelocityFactor, profileVelocity, ite_eq_left hi, O, inwardProfileOperators,
        Derivation.coeFn_coe, SlowProfile.add_apply, two_mul, profilePotential, Pi.zero_apply,
        zero_add, kappaDerivation]
      rw [show directionalDerivation (1, 0, 0) (Gb (i - 2) + H (i - 2) + F (i - 2)) z q =
        directionalDerivation (1, 0, 0) (F (i - 2)) z q from hderiv (1, 0, 0) z]
    have he : (if i = 2 then 2 * ell a ℓ else 0 : SlowProfile a) z q = 0 := by
      split
      · simp only [two_mul, SlowProfile.add_apply, ell_apply, latticeDelta,
          ite_eq_right hq₀, mul_zero, add_zero]
      · exact SlowProfile.zero_apply z q
    have hp : profilePrincipal O (F i) z q = 0 := by
      change profilePrincipal (inwardProfileOperators a P d Λ) (F i) z q = 0
      rw [inward_profile_principal_apply, hres.2, Complex.ofReal_zero, zero_mul]
    change profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb z q = _
    simp only [profileResidualCoeff, ite_eq_left (show 1 ≤ i by omega), ite_eq_left hi,
      SlowProfile.add_apply, sub_apply_here, hp, zero_add, he, add_zero, hvel]
    rw [← Algebra.smul_def, ← Algebra.smul_def, rat_smul_apply, rat_smul_apply, hlap]
    change (_ + _ + kappaDerivation a (L i) z q + fastAxialDerivation d (L (i + 1)) z q -
      _) = _
    ring
  · have hres : ¬ (q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0) := hq
    rw [ite_eq_right hres, indicator_of_notMem hq, indicator_of_notMem hq,
      fastAxialDerivation_apply, mask_apply, indicator_of_notMem hq, mul_zero, add_zero, add_zero]

end

private theorem div_pow_le_of_le {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x)
    {b B : ℕ} (hb : b ≤ B) : A / x ^ B ≤ A / x ^ b :=
  div_le_div_of_nonneg_left hA (pow_pos (zero_lt_one.trans_le hx) _) (pow_le_pow_right₀ hx hb)

private theorem log_budget_nonneg (i n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget i n C := by
  unfold inwardLogBudget
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Every fixed slow jet and lattice weight of the known resonant residual has
scale-one decay and costs at most `D₁ ^ (8 * (i - 1))`. The lower potentials include
the available degree-`i-1` coefficient. In the recursion this coefficient is the
nonresonant projection. Both logarithmic terms use that coefficient whenever it
occurs at the required degree. -/
theorem jetSeminorm_inwardKnownResonantResidual_le
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (c : ℕ → ℝ)
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hH₀ : ∀ m ≤ i - 2, ∀ (y : profileDomain a) q, q ≠ 0 → H m y q = 0)
    (n j b : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D₁ CF CH CG : ℝ} (hD₁ : 1 ≤ D₁) (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG)
    (hF : ∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 2,
      (F m).jetSeminorm k w z ≤ CF * D₁ ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + b))
    (hH : ∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 1,
      (H m).jetSeminorm k w z ≤ CH * D₁ ^ (8 * m + 2) /
        (1 + z.val.1 / D₁ ^ 2) ^ (2 * (i + 1) + b))
    (hGb : ∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 1,
      (radialVelocityCoeff a c ℓ m).jetSeminorm k w z ≤ CG * (1 + z.val.1) ^ m) :
    let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + CG
    (inwardKnownResonantResidual P d Λ ℓ c i F H).jetSeminorm n j z ≤
      (((2 * |(P : ℝ)⁻¹| + 2 * |(Λ : ℝ) / (P : ℝ)| + 1 +
          2 * (|(d : ℝ)⁻¹| + 1)) * CF) +
        inwardLogBudget i (n + 1) C + |(d : ℝ)⁻¹| * inwardLogBudget (i + 1) n C) *
      (D₁ ^ (8 * (i - 1)) / (1 + z.val.1) ^ b) := by
  intro C
  let O := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let T : Set WaveLattice := {q | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  let W := D₁ ^ (8 * (i - 1)) / (1 + z.val.1) ^ b
  have hT : 0 ∉ T := fun he ↦ he.1 rfl
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD₀ : 0 ≤ D₁ := zero_le_one.trans hD₁
  have ht : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  have htD : 1 ≤ 1 + z.val.1 / D₁ ^ 2 :=
    le_add_of_nonneg_right (div_nonneg hz (sq_nonneg _))
  have hlog (u : ℕ) (hu : u ≤ i + 1) (k : ℕ) (hk : k ≤ n + 1) (w : ℕ) (hw : w ≤ j + 1) :
      (mask T (L u)).jetSeminorm k w z ≤ inwardLogBudget u k C * W := by
    let H' := truncateProfile (i - 1) H
    have hH' (m : ℕ) (hm : m ≤ i - 2) : H' m = H m := by
      change truncateProfile (i - 1) H m = H m
      rw [truncateProfile, ite_eq_left (by omega : m < i - 1)]
    have hH'₀ (m : ℕ) (y : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : H' m y q = 0 := by
      by_cases hm : m < i - 1
      · rw [hH' m (by omega), hH₀ m (by omega) y q hq]
      · change (truncateProfile (i - 1) H m) y q = 0
        rw [truncateProfile, ite_eq_right hm, SlowProfile.zero_apply]
    have hL : L u = logCoeff (kappa a) (profileVelocity O F H' Gb) u := by
      apply logCoeff_eq_of_agree_below (kappa a) (by simp [profileVelocity]) (by simp [profileVelocity])
      intro m hm
      unfold profileVelocity
      by_cases h₂ : 2 ≤ m
      · simp only [ite_eq_left h₂, profilePotential, hH' (m - 2) (by omega)]
      · simp only [ite_eq_right h₂]
    obtain ⟨hf, hs, _⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F H' 0
      u k w b z hz hD₁ hCF hCH (CG := CG / 2) (by positivity)
      (fun m hm r hr p hp ↦ (hF m (by omega) r (by omega) p (by omega)).trans
        (div_pow_le_of_le (by positivity) ht (by omega)))
      (fun m hm r hr ↦ (hH' m (by omega)).symm ▸
        (hH m (by omega) r (by omega) w hw).trans
          (div_pow_le_of_le (by positivity) htD (by omega)))
      (fun m _ r _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; positivity)
    have hCeq : 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * (CG / 2) = C := by
      dsimp only [C]
      ring
    simp only [hCeq] at hf hs
    have hg (m : ℕ) (hm : m < u) (r : ℕ) (hr : r ≤ k) :
        (inwardVelocityFactor O F H Gb m .radial).jetSeminorm r w z ≤
          C * (1 + z.val.1) ^ (m - 2) := by
      by_cases h₂ : 2 ≤ m
      · simp only [O, Gb, inwardVelocityFactor, profileVelocity, Pi.zero_apply, map_zero, mul_zero,
          ite_self, zero_add, profilePotential, add_zero, ite_eq_left h₂, inwardProfileOperators,
          Derivation.coeFn_coe, two_mul_kappaDerivation_radialPotentialCoeff]
        refine (hGb (m - 2) (by omega) r (hr.trans hk) w hw).trans ?_
        have hCGC : CG ≤ C := by
          dsimp only [C]
          exact le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_right hCGC (pow_nonneg (zero_le_one.trans ht) _)
      · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ m .radial (by
          simpa only [InwardFactor.minOrder] using Nat.lt_of_not_ge h₂), jetSeminorm_zero]
        positivity
    rw [hL]
    refine (jetSeminorm_mask_inward_logCoeff_le T hT O F H' Gb u k w b z hz hD₁ hC hf hs hg
      (inwardVelocityFactor_apply_eq_zero_of_radialPotential P d Λ F H' c ℓ hH'₀)).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hD₁ (by omega)) (pow_nonneg (zero_le_one.trans ht) _))
      (log_budget_nonneg u k hC)
  have hprev (m : ℕ) (hm : m < i) (k : ℕ) (hk : k ≤ n + 2) (w : ℕ) (hw : w ≤ j + 2) :
      (F m).jetSeminorm k w z ≤ CF * W := by
    refine (hF m hm k hk w hw).trans ((div_pow_le_of_le (by positivity) ht
      (by omega : b ≤ 2 * (i + 1) + b)).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD₁ (by omega)) hCF) (pow_nonneg (zero_le_one.trans ht) _)
  have hmix := (jetSeminorm_inward_profileMixed_le P d Λ (F (i - 1)) n j z).trans
    (mul_le_mul_of_nonneg_left (hprev (i - 1) (by omega) (n + 1) (by omega) (j + 1) (by omega))
      (by positivity))
  have hlap := (jetSeminorm_inward_half_profileLaplacian_le P d Λ (F (i - 2)) n j z).trans
    (hprev (i - 2) (by omega) (n + 2) le_rfl j (by omega))
  have hvel : (inwardVelocityFactor O F H Gb i .fast).jetSeminorm n j z ≤
      (2 * (|(d : ℝ)⁻¹| + 1) * CF) * W := by
    refine (jetSeminorm_inwardVelocityFactor_fast_le P d Λ F H Gb (by omega : 1 ≤ i) n j z).trans ?_
    rw [ite_eq_left hi]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hprev (i - 1) (by omega) n (by omega) (j + 1) (by omega))
        (abs_nonneg _))
      (hprev (i - 2) (by omega) (n + 1) (by omega) j (by omega))) zero_le_two).trans_eq ?_
    ring
  have hκ := (jetSeminorm_kappaDerivation_le (mask T (L i)) n j z).trans
    (hlog i (by omega) (n + 1) le_rfl j (by omega))
  have hx := (jetSeminorm_fastAxialDerivation_le d (mask T (L (i + 1))) n j z).trans
    (mul_le_mul_of_nonneg_left (hlog (i + 1) le_rfl n (by omega) (j + 1) le_rfl) (abs_nonneg _))
  rw [inward_known_resonant_residual_eq_masked_terms hP hd ℓ c F H hi hIncident (hH₀ (i - 2) le_rfl)]
  change (mask T (_ + _ - inwardVelocityFactor O F H Gb i .fast) +
    kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1)))).jetSeminorm n j z ≤ _
  let M := profileMixed O (F (i - 1))
  let K := algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * profileLaplacian O (F (i - 2))
  have hlin := jetSeminorm_mask_le T (M + K - inwardVelocityFactor O F H Gb i .fast) n j z
  rw [sub_eq_add_neg] at hlin
  have hneg (u : SlowProfile a) : (-u).jetSeminorm n j z = u.jetSeminorm n j z := by
    rw [show -u = (-1 : ℚ) • u by simp, jetSeminorm_rat_smul]
    simp
  have hpair := (jetSeminorm_add_le _ _ n j z).trans (add_le_add hmix hlap)
  have hlin' := (jetSeminorm_add_le (M + K) (-inwardVelocityFactor O F H Gb i .fast) n j z)
  rw [hneg] at hlin'
  have hlin'' := hlin.trans (hlin'.trans (add_le_add hpair hvel))
  rw [sub_eq_add_neg]
  refine (jetSeminorm_add_le _ _ n j z).trans
    ((add_le_add ((jetSeminorm_add_le _ _ n j z).trans (add_le_add hlin'' hκ)) hx).trans_eq ?_)
  ring

private theorem kappa_pow_apply_here (p : ℕ) (z : profileDomain a) (q : WaveLattice) :
    (kappa a ^ p) z q = (z.val.1 : ℂ) ^ p * latticeDelta q := by
  induction p with
  | zero => rw [pow_zero, pow_zero, SlowProfile.one_apply, one_mul]
  | succ p ih =>
    rw [pow_succ' (kappa a), kappa, zeroMode_mul_apply]
    change (z.val.1 : ℂ) * ((kappa a ^ p) z q) = _
    rw [ih, pow_succ', mul_assoc]

private theorem kappa_pow_jet_le (p k j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (kappa a ^ p).jetSeminorm k j z ≤ (p : ℝ) ^ k * (1 + z.val.1) ^ p := by
  induction p generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, mul_one]
    cases k with
    | zero => rw [pow_zero, jetSeminorm_one_zero]
    | succ k => rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
  | succ p ih =>
    rw [pow_succ (kappa a)]
    refine (jetSeminorm_mul_le_of_pow_le _ _ k j z (Nat.cast_nonneg p)
      (fun r _ ↦ ih r) (Y := 1) (fun r _ ↦ by
        simpa only [one_pow, one_mul] using jetSeminorm_kappa_le r j z hz)).trans_eq ?_
    rw [Nat.cast_succ, pow_succ (1 + z.val.1)]

/-- The exact radial velocity jets grow at most polynomially in slow time,
uniformly in the chart and its starting time. -/
theorem jetSeminorm_radialVelocityCoeff_poly_le (c : ℕ → ℝ) (ℓ : ℝ) (m n j : ℕ)
    (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (radialVelocityCoeff a c ℓ m).jetSeminorm n j z ≤
      |c (m / 2 + 1) * ℓ ^ (m / 2 + 1)| * (1 + (m / 2 : ℕ) : ℝ) ^ n *
        (1 + z.val.1) ^ m := by
  let A := c (m / 2 + 1) * ℓ ^ (m / 2 + 1)
  by_cases hm : m % 2 = 0
  · have he : radialVelocityCoeff a c ℓ m = ell a A * kappa a ^ (m / 2) := by
      apply SlowProfile.ext
      intro y q
      rw [radialVelocityCoeff_apply, ite_eq_left hm, ell, zeroMode_mul_apply, kappa_pow_apply_here]
      simp only [A, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [he]
    refine (jetSeminorm_mul_le_of_pow_le _ _ n j z (X := 1) (by norm_num)
      (fun k _ ↦ by simpa only [one_pow, one_mul] using jetSeminorm_ell_le A k j z)
      (fun k _ ↦ kappa_pow_jet_le (m / 2) k j z hz)).trans ?_
    calc
      _ = |A| * (1 + (m / 2 : ℕ) : ℝ) ^ n * (1 + z.val.1) ^ (m / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right hz) (by omega)) (by positivity)
  · have he : radialVelocityCoeff a c ℓ m = 0 := by
      apply SlowProfile.ext
      intro y q
      rw [radialVelocityCoeff_apply, ite_eq_right hm, Complex.ofReal_zero, zero_mul,
        SlowProfile.zero_apply]
    rw [he, jetSeminorm_zero]
    positivity

/-- Uniform lower-order jet bounds yield the known resonant estimate for the
actual input to the successor step. The preceding potential is replaced by its
nonresonant mask before the axial update. The bound is uniform in the chart,
the starting time, and `D₁`, for fixed order, jet weights, and radial data. -/
theorem exists_uniform_jetSeminorm_inwardKnownResonantResidual
    {ι : Type*} {a D₁ : ι → ℝ} (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (c : ℕ → ℝ)
    (F H : ∀ t, ℕ → SlowProfile (a t)) {i : ℕ} (hi : 2 ≤ i)
    (ha : ∀ t, 0 ≤ a t) (hD₁ : ∀ t, 1 ≤ D₁ t)
    (hIncident : ∀ t, profilePrincipal (inwardProfileOperators (a t) P d Λ) (F t 0) = 0)
    (hH₀ : ∀ t m, m ≤ i - 2 → ∀ (y : profileDomain (a t)) q, q ≠ 0 → H t m y q = 0)
    (n j b : ℕ) {CF CH : ℝ} (hCF : 0 ≤ CF) (hCH : 0 ≤ CH)
    (hF : ∀ t (z : profileDomain (a t)), ∀ m < i - 1, ∀ k ≤ n + 2, ∀ w ≤ j + 2,
      (F t m).jetSeminorm k w z ≤ CF * (D₁ t) ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + b))
    (hN : ∀ t (z : profileDomain (a t)), ∀ k ≤ n + 2, ∀ w ≤ j + 2,
      (nonresonantModes P d Λ (F t (i - 1))).jetSeminorm k w z ≤
        CF * (D₁ t) ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * (i + 1) + b))
    (hH : ∀ t (z : profileDomain (a t)), ∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 1,
      (H t m).jetSeminorm k w z ≤ CH * (D₁ t) ^ (8 * m + 2) /
        (1 + z.val.1 / (D₁ t) ^ 2) ^ (2 * (i + 1) + b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (z : profileDomain (a t)),
      (inwardKnownResonantResidual P d Λ ℓ c i
        (Function.update (F t) (i - 1) (nonresonantModes P d Λ (F t (i - 1)))) (H t)).jetSeminorm n j z ≤
        C * ((D₁ t) ^ (8 * (i - 1)) / (1 + z.val.1) ^ b) := by
  let R (m : ℕ) : ℝ := |c (m / 2 + 1) * ℓ ^ (m / 2 + 1)| * (1 + (m / 2 : ℕ) : ℝ) ^ (n + 1)
  let CG := ∑ m ∈ Finset.range (i - 1), R m
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun m _ ↦ by dsimp only [R]; positivity
  let B := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + CG
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL := log_budget_nonneg i (n + 1) hB
  have hL' := log_budget_nonneg (i + 1) n hB
  refine ⟨((2 * |(P : ℝ)⁻¹| + 2 * |(Λ : ℝ) / (P : ℝ)| + 1 +
      2 * (|(d : ℝ)⁻¹| + 1)) * CF) +
      inwardLogBudget i (n + 1) B + |(d : ℝ)⁻¹| * inwardLogBudget (i + 1) n B,
    by positivity, ?_⟩
  intro t z
  let G := Function.update (F t) (i - 1) (nonresonantModes P d Λ (F t (i - 1)))
  have hz : 0 ≤ z.val.1 := (ha t).trans z.property.1
  have hG₀ : profilePrincipal (inwardProfileOperators (a t) P d Λ) (G 0) = 0 := by
    simp only [G, Function.update_of_ne (by omega : 0 ≠ i - 1), hIncident]
  have hG (m : ℕ) (hm : m < i) (k : ℕ) (hk : k ≤ n + 2) (w : ℕ) (hw : w ≤ j + 2) :
      (G m).jetSeminorm k w z ≤ CF * (D₁ t) ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + b) := by
    by_cases he : m = i - 1
    · subst m
      simpa only [G, Function.update_self] using hN t z k hk w hw
    · simpa only [G, Function.update_of_ne he] using hF t z m (by omega) k hk w hw
  have hg (m : ℕ) (hm : m ≤ i - 2) (k : ℕ) (hk : k ≤ n + 1) (w : ℕ) :
      (radialVelocityCoeff (a t) c ℓ m).jetSeminorm k w z ≤ CG * (1 + z.val.1) ^ m := by
    refine (jetSeminorm_radialVelocityCoeff_poly_le c ℓ m k w z hz).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ R m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (le_add_of_nonneg_right (Nat.cast_nonneg _)) hk) (abs_nonneg _)
      _ ≤ CG := Finset.single_le_sum (f := R)
        (fun m _ ↦ by dsimp only [R]; positivity) (Finset.mem_range.mpr (by omega))
  exact jetSeminorm_inwardKnownResonantResidual_le hP hd ℓ c G (H t) hi hG₀ (hH₀ t)
    n j b z hz (hD₁ t) hCF hCH hCG hG (hH t z) (fun m hm k hk w _ ↦ hg m hm k hk w)

end NLW
