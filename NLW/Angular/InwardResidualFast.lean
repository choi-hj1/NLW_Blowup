module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.InwardFactorBounds
import NLW.Angular.InwardLogFast
import NLW.Angular.JetMultipliers
import NLW.Angular.JointSource
import NLW.Angular.ProfileLinearBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonzero-pair jets of the inward residual

After the slow and resonant corrections at degree `i` have been inserted,
the part of the residual independent of `F i` determines the next
nonresonant potential coefficient. Its jet bound has scale cost
`D₁^(8(i-1))` and arbitrary unit-scale decay.
-/

public section

namespace NLW

open SlowProfile Set

variable {a : ℝ}

private theorem sub_apply_coeff (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private theorem directional_mask_apply (T : Set WaveLattice) (v : ProfilePoint)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v (mask T u) z q = mask T (directionalDerivation v u) z q := by
  by_cases hq : q ∈ T
  · rw [mask_apply, indicator_of_mem hq]
    rw [(mask T u).directionalDerivation_apply_of_coefficient_eq v q
      (fun x ↦ u.representative x q) (fun x ↦ by
        rw [representative_apply, mask_apply, indicator_of_mem hq]), directionalDerivation_apply]
  · rw [mask_apply, indicator_of_notMem hq]
    exact (mask T u).directionalDerivation_apply_eq_zero v q
      (fun y ↦ by rw [mask_apply, indicator_of_notMem hq]) z

private theorem axial_mask_apply (T : Set WaveLattice) (d : ℕ)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    fastAxialDerivation d (mask T u) z q = mask T (fastAxialDerivation d u) z q := by
  by_cases hq : q ∈ T
  · rw [mask_apply, indicator_of_mem hq, fastAxialDerivation_apply,
      mask_apply, indicator_of_mem hq, ← fastAxialDerivation_apply]
  · rw [mask_apply, indicator_of_notMem hq, fastAxialDerivation_apply,
      mask_apply, indicator_of_notMem hq, mul_zero]

private theorem laplacian_apply_eq_zero (P d Λ : ℕ) (u : SlowProfile a)
    (q : WaveLattice) (hu : ∀ y : profileDomain a, u y q = 0) (z : profileDomain a) :
    profileLaplacian (inwardProfileOperators a P d Λ) u z q = 0 := by
  simp only [profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe,
    spatialDerivation₁, spatialDerivation₂, SlowProfile.add_apply]
  rw [(directionalDerivation (0, 1, 0) u).directionalDerivation_apply_eq_zero (0, 1, 0) q
    (u.directionalDerivation_apply_eq_zero _ q hu) z,
    (directionalDerivation (0, 0, 1) u).directionalDerivation_apply_eq_zero (0, 0, 1) q
      (u.directionalDerivation_apply_eq_zero _ q hu) z, add_zero]

private theorem mask_inward_residual_eq (T : Set WaveLattice) (hT : 0 ∉ T)
    (P d Λ : ℕ) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hH : ∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0)
    (hGb : ∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) :
    let O := inwardProfileOperators a P d Λ
    let L := logCoeff (kappa a) (profileVelocity O F H Gb)
    mask T (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb - profilePrincipal O (F i)) =
      mask T (profileMixed O (F (i - 1)) +
        algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * profileLaplacian O (F (i - 2))) +
      kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1))) -
      mask T (inwardVelocityFactor O F H Gb i .fast) := by
  intro O L
  have hLap : profileLaplacian O (profilePotential F H Gb (i - 2)) =
      profileLaplacian O (Gb (i - 2) + H (i - 2)) + profileLaplacian O (F (i - 2)) := by
    simp only [profileLaplacian, profilePotential, map_add]
    ac_rfl
  have hvel : profileVelocity O F H Gb i =
      inwardVelocityFactor O F H Gb i .fast + inwardVelocityFactor O F H Gb i .slow +
        inwardVelocityFactor O F H Gb i .radial := by
    simp only [inwardVelocityFactor, profileVelocity, profilePotential, Pi.zero_apply,
      ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega), map_add, map_zero,
      add_zero, zero_add, mul_zero, mul_add]
    ac_rfl
  apply SlowProfile.ext
  intro z q
  rw [sub_apply_coeff, SlowProfile.add_apply, SlowProfile.add_apply]
  have hk : kappaDerivation a (mask T (L i)) z q = mask T (kappaDerivation a (L i)) z q :=
    directional_mask_apply T (1, 0, 0) (L i) z q
  rw [hk, axial_mask_apply]
  by_cases hq : q ∈ T
  · have hq₀ : q ≠ 0 := fun h ↦ hT (h ▸ hq)
    have hLap₀ : profileLaplacian O (Gb (i - 2) + H (i - 2)) z q = 0 :=
      laplacian_apply_eq_zero P d Λ _ q (fun y ↦ by
        rw [SlowProfile.add_apply, hGb _ y q hq₀, hH _ y q hq₀, add_zero]) z
    have hv := inwardVelocityFactor_apply_eq_zero_of_no_fast P d Λ F H Gb hH hGb
    have hvelq : profileVelocity O F H Gb i z q =
        inwardVelocityFactor O F H Gb i .fast z q := by
      rw [hvel, SlowProfile.add_apply, SlowProfile.add_apply,
        hv i .slow (by decide) z q hq₀, hv i .radial (by decide) z q hq₀, add_zero, add_zero]
    have hforce : (if i = 2 then 2 * ell a ℓ else 0) z q = 0 := by
      split
      · rw [two_mul, SlowProfile.add_apply, ell_apply, latticeDelta, ite_eq_right hq₀,
          mul_zero, add_zero]
      · exact SlowProfile.zero_apply z q
    simp only [mask_apply, indicator_of_mem hq]
    unfold profileResidualCoeff
    simp only [ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega), hLap,
      ← Algebra.smul_def, SlowProfile.rat_smul_apply, SlowProfile.add_apply, sub_apply_coeff,
      hLap₀, hvelq, hforce, zero_add, add_zero]
    change _ + kappaDerivation a (L i) z q + fastAxialDerivation d (L (i + 1)) z q - _ - _ = _
    ring
  · simp only [mask_apply, indicator_of_notMem hq, add_zero, sub_zero]

private theorem inward_log_budget_nonneg (u n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget u n C := by
  unfold inwardLogBudget
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem scale_decay_le {D t : ℝ} (hD : 1 ≤ D) (ht : 1 ≤ t)
    {p q h H : ℕ} (hp : p ≤ q) (hh : h ≤ H) :
    D ^ p / t ^ H ≤ D ^ q / t ^ h := by
  calc
    _ ≤ D ^ q / t ^ H := div_le_div_of_nonneg_right (pow_le_pow_right₀ hD hp)
      (pow_nonneg (zero_le_one.trans ht) _)
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg (zero_le_one.trans hD) _)
      (pow_pos (zero_lt_one.trans_le ht) _) (pow_le_pow_right₀ ht hh)

private theorem jetSeminorm_neg_eq (v : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (-v).jetSeminorm n j z = v.jetSeminorm n j z := by
  rw [show -v = (-1 : ℚ) • v by simp, jetSeminorm_rat_smul]
  norm_num

/-- The nonzero-pair residual at degree `i ≥ 2`, with the principal term
`𝒜 Fᵢ` removed, has arbitrary unit-scale decay and scale cost
`D^(8*(i-1))`. The two logarithmic terms have respective scale costs
`D^(8*(i-2))` and `D^(8*(i-1))`. The input powers are the potential
bounds at degrees below `i` for `F` and through degree `i-2` for `H`.
One budget works for all slow points, scales, and nonzero-pair masks. -/
theorem jetSeminorm_mask_inward_residual_le (P d Λ i n j h : ℕ) (hi : 2 ≤ i)
    {CF CH CG : ℝ} (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : Set WaveLattice), 0 ∉ T → ∀ (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
        (z : profileDomain a), 0 ≤ z.val.1 → ∀ D : ℝ, 1 ≤ D →
      (∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0) →
      (∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) →
      (∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 2,
        (F m).jetSeminorm k w z ≤ CF * D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 1,
        (H m).jetSeminorm k w z ≤ CH * D ^ (8 * m + 2) /
          (1 + z.val.1 / D ^ 2) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 1,
        (Gb m).jetSeminorm (k + 1) w z ≤ CG * (1 + z.val.1) ^ m) →
      let O := inwardProfileOperators a P d Λ
      (mask T (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb -
        profilePrincipal O (F i))).jetSeminorm n j z ≤
          K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h) := by
  let A := |(d : ℝ)⁻¹|
  let M := 2 * |(P : ℝ)⁻¹| + 2 * |(Λ : ℝ) / (P : ℝ)|
  let C := 2 * (A + 1) * CF + 2 * CH + 2 * CG
  have hA : 0 ≤ A := abs_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb₁ := inward_log_budget_nonneg i (n + 1) hC
  have hb₂ := inward_log_budget_nonneg (i + 1) n hC
  refine ⟨(M + 1) * CF + inwardLogBudget i (n + 1) C +
    A * inwardLogBudget (i + 1) n C + 2 * (A + 1) * CF, by positivity, ?_⟩
  intro T hT ℓ F H Gb z hz D hD hH₀ hGb₀ hF hH hGb O
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  let B := D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h
  have ht : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  have htD : 1 ≤ 1 + z.val.1 / D ^ 2 := le_add_of_nonneg_right (by positivity)
  have hfj (m : ℕ) (hm : m ≤ i - 1) (k : ℕ) (hk : k ≤ n + 2)
      (w : ℕ) (hw : w ≤ j + 2) : (F m).jetSeminorm k w z ≤ CF * B := by
    refine (hF m (by omega) k hk w hw).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (scale_decay_le hD ht (by omega) (by omega)) hCF
  obtain ⟨hf₁, hh₁, hg₁⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F H Gb
    i (n + 1) j h z hz hD hCF hCH hCG
    (fun m hm k hk w hw ↦ (hF m (by omega) k (by omega) w (by omega)).trans (by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (scale_decay_le hD ht le_rfl (by omega)) hCF))
    (fun m hm k hk ↦ (hH m (by omega) k (by omega) j (by omega)).trans (by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (scale_decay_le hD htD le_rfl (by omega)) hCH))
    (fun m hm k hk ↦ hGb m (by omega) k hk j (by omega))
  obtain ⟨hf₂, hh₂, hg₂⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F H Gb
    (i + 1) n (j + 1) h z hz hD hCF hCH hCG
    (fun m hm k hk w hw ↦ hF m (by omega) k (by omega) w hw)
    (fun m hm k hk ↦ hH m (by omega) k (by omega) _ le_rfl)
    (fun m hm k hk ↦ hGb m (by omega) k (by omega) _ le_rfl)
  have hs := inwardVelocityFactor_apply_eq_zero_of_no_fast P d Λ F H Gb hH₀ hGb₀
  have hκ := (jetSeminorm_kappaDerivation_le (mask T (L i)) n j z).trans
    (jetSeminorm_mask_inward_logCoeff_le T hT O F H Gb i (n + 1) j h z hz
      hD hC hf₁ hh₁ hg₁ hs)
  have hκ' : (kappaDerivation a (mask T (L i))).jetSeminorm n j z ≤
      inwardLogBudget i (n + 1) C * B :=
    hκ.trans (mul_le_mul_of_nonneg_left (scale_decay_le hD ht (by omega) le_rfl) hb₁)
  have hx := (jetSeminorm_fastAxialDerivation_le d (mask T (L (i + 1))) n j z).trans
    (mul_le_mul_of_nonneg_left
      (jetSeminorm_mask_inward_logCoeff_le T hT O F H Gb (i + 1) n (j + 1) h z hz
        hD hC hf₂ hh₂ hg₂ hs) hA)
  have hx' : (fastAxialDerivation d (mask T (L (i + 1)))).jetSeminorm n j z ≤
      (A * inwardLogBudget (i + 1) n C) * B := by
    simpa only [show i + 1 - 2 = i - 1 by omega, mul_assoc] using hx
  have hm : (profileMixed O (F (i - 1))).jetSeminorm n j z ≤ M * (CF * B) :=
    (jetSeminorm_inward_profileMixed_le P d Λ (F (i - 1)) n j z).trans
      (mul_le_mul_of_nonneg_left (hfj _ le_rfl _ (by omega) _ (by omega)) hM)
  have hl := (jetSeminorm_inward_half_profileLaplacian_le P d Λ (F (i - 2)) n j z).trans
    (hfj _ (by omega) _ le_rfl _ (by omega))
  have hv : (inwardVelocityFactor O F H Gb i .fast).jetSeminorm n j z ≤
      2 * (A * (CF * B) + CF * B) := by
    refine (jetSeminorm_inwardVelocityFactor_fast_le P d Λ F H Gb
      (show 1 ≤ i by omega) n j z).trans ?_
    rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hfj _ le_rfl _ (by omega) _ (by omega)) hA)
      (hfj _ (by omega) _ (by omega) _ (by omega))) zero_le_two
  rw [mask_inward_residual_eq T hT P d Λ ℓ F H Gb hi hH₀ hGb₀, sub_eq_add_neg]
  refine (jetSeminorm_add_le _ _ n j z).trans ?_
  rw [jetSeminorm_neg_eq]
  refine (add_le_add ((jetSeminorm_add_le _ _ n j z).trans (add_le_add
    ((jetSeminorm_add_le _ _ n j z).trans (add_le_add
      ((jetSeminorm_mask_le T _ n j z).trans ((jetSeminorm_add_le _ _ n j z).trans
        (add_le_add hm hl))) hκ')) hx'))
    ((jetSeminorm_mask_le T _ n j z).trans hv)).trans_eq ?_
  change _ = _ * B
  ring

/-- Negative division by the inward symbol gives the next nonresonant
potential. It solves the projected equation and retains the scale cost
`D^(8*(i-1))`, with two additional input lattice weights. -/
theorem jetSeminorm_inward_nonresonant_correction_le (P d Λ i n j h : ℕ)
    (hP : 0 < P) (hd : 0 < d) (hi : 2 ≤ i)
    {CF CH CG : ℝ} (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) (z : profileDomain a), 0 ≤ z.val.1 →
        ∀ D : ℝ, 1 ≤ D →
      (∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0) →
      (∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) →
      (∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 4,
        (F m).jetSeminorm k w z ≤ CF * D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 3,
        (H m).jetSeminorm k w z ≤ CH * D ^ (8 * m + 2) /
          (1 + z.val.1 / D ^ 2) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 3,
        (Gb m).jetSeminorm (k + 1) w z ≤ CG * (1 + z.val.1) ^ m) →
      let O := inwardProfileOperators a P d Λ
      let E := profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb - profilePrincipal O (F i)
      let U := divInwardSymbol P d Λ hP hd (-E)
      profilePrincipal O U = nonresonantModes P d Λ (-E) ∧
        U.jetSeminorm n j z ≤ K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h) := by
  obtain ⟨K, hK, hres⟩ := jetSeminorm_mask_inward_residual_le (a := a)
    P d Λ i n (j + 2) h hi hCF hCH hCG
  let Q := (2 * (d : ℝ) * (P : ℝ) ^ 2) * (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨Q * K, mul_nonneg hQ hK, ?_⟩
  intro ℓ F H Gb z hz D hD hH₀ hGb₀ hF hH hGb O E U
  let T : Set WaveLattice := {q | latticeInwardSymbol P d Λ q ≠ 0}
  have hT : 0 ∉ T := by simp [T, latticeInwardSymbol, planarNormSq, quadValue]
  have hE : (mask T E).jetSeminorm n (j + 2) z ≤
      K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h) :=
    hres T hT ℓ F H Gb z hz D hD hH₀ hGb₀ hF hH hGb
  have hU : U = divInwardSymbol P d Λ hP hd (-mask T E) := by
    apply SlowProfile.ext
    intro y q
    change divInwardSymbol P d Λ hP hd (-E) y q = _
    by_cases hq : q ∈ T
    · have hmask : mask T E y q = E y q := by rw [mask_apply, indicator_of_mem hq]
      simp only [divInwardSymbol_apply, ← zero_sub, sub_apply_coeff, hmask]
    · have hq₀ : latticeInwardSymbol P d Λ q = 0 := not_not.mp hq
      rw [divInwardSymbol_apply_of_resonant P d Λ hP hd _ y hq₀,
        divInwardSymbol_apply_of_resonant P d Λ hP hd _ y hq₀]
  refine ⟨inward_profile_principal_div P d Λ hP hd (-E), ?_⟩
  rw [hU]
  refine (jetSeminorm_divInwardSymbol_le P d Λ hP hd _ n j z).trans ?_
  rw [jetSeminorm_neg_eq]
  exact (mul_le_mul_of_nonneg_left hE hQ).trans_eq (mul_assoc _ _ _).symm

end NLW
