module

public import NLW.Angular.InwardResonanceTransport
public import NLW.Angular.InwardResidualFast

import NLW.Angular.InwardFactorBounds
import NLW.Angular.InwardResonanceStep
import NLW.Angular.InwardResidualHeat
import NLW.Angular.InwardLogFast
import NLW.Angular.JetMultipliers
import NLW.Angular.ProfileLinearBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial decay in the higher inward steps

The nonzero-mode residual keeps a spatial decay factor from a fast input.
The slow spherical background enters only through its spatially uniform jets.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

open Finset SlowProfile

variable {a : ℝ}

private theorem sector_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j : ℕ) (z : profileDomain a)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (keep : ∀ l, (Fin l → InwardFactor) → Prop)
    (hprod : ∀ l ∈ Ico 2 (u + 1), ∀ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∀ c, (∀ v, (c v).minOrder ≤ d v) → keep l c →
      (kappa a ^ l * ∏ v, inwardVelocityFactor O F H Gb (d v) (c v)).jetSeminorm n j z ≤
        ((2 * (l : ℝ)) ^ n * C ^ l) * B) :
    (inwardLogSector O (kappa a) F H Gb u keep).jetSeminorm n j z ≤ inwardLogBudget u n C * B := by
  classical
  rw [inwardLogSector, inwardLogBudget, sum_mul]
  refine (jetSeminorm_sum_rat_smul_le_of_le _ _ _ n j z
    (fun l ↦ ∑ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∑ c ∈ (univ : Finset (Fin l → InwardFactor)).filter
        (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ keep l c), ((2 * (l : ℝ)) ^ n * C ^ l) * B) ?_).trans ?_
  · intro l hl
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_le_sum
    intro d hd
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_le_sum
    intro c hc
    obtain ⟨_, hv, hk⟩ := mem_filter.mp hc
    exact hprod l hl d hd c hv hk
  · apply sum_le_sum
    intro l _
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ _d ∈ Finset.Nat.antidiagonalTuple l u,
          ∑ _c : Fin l → InwardFactor, (2 * (l : ℝ)) ^ n * (C ^ l * B) := by
        apply sum_le_sum
        intro d _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

private theorem slot_lt_degree {l u : ℕ} {d : Fin l → ℕ}
    (hl : 2 ≤ l) (hd : ∑ v, d v = u) (hpos : ∀ v, 1 ≤ d v) (v : Fin l) : d v < u := by
  have hone : 1 < Fintype.card (Fin l) := by rw [Fintype.card_fin]; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hone v
  have hsum : d w ≤ ∑ x ∈ univ.erase v, d x :=
    single_le_sum (fun x _ ↦ Nat.zero_le (d x)) (mem_erase.mpr ⟨hw, mem_univ w⟩)
  have he := sum_erase_add univ d (mem_univ v)
  have hwp := hpos w
  omega

private theorem decay_le {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) {b d : ℕ} (h : b ≤ d) :
    A / X ^ d ≤ A / X ^ b :=
  div_le_div_of_nonneg_left hA (pow_pos (zero_lt_one.trans_le hX) _) (pow_le_pow_right₀ hX h)

private theorem weighted_fast_sector_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C η : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hfast : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k j z ≤
        (C * η) * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h))
    (hslow : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤ C * D ^ (8 * (i - 2) + 2))
    (hrad : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤ C * (1 + z.val.1) ^ (i - 2)) :
    (inwardLogSector O (kappa a) F H Gb u
        (fun _ c ↦ ∃ v, c v = .fast)).jetSeminorm n j z ≤
      inwardLogBudget u n C * (η * D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hX : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  apply sector_le O F H Gb u n j z hC (by positivity)
  intro l hl d hd c hc hkeep
  obtain ⟨v₀, hv₀⟩ := hkeep
  let p (v : Fin l) := if c v = .radial then d v - 2 else 0
  have hs := Finset.Nat.mem_antidiagonalTuple.mp hd
  have hd₁ (v : Fin l) : 1 ≤ d v :=
    (by cases c v <;> decide : 1 ≤ (c v).minOrder).trans (hc v)
  have hdu (v : Fin l) : d v < u := slot_lt_degree (mem_Ico.mp hl).1 hs hd₁ v
  have hp : (∑ v, p v) ≤ u := by
    rw [← hs]
    exact sum_le_sum fun v _ ↦ by dsimp [p]; split <;> omega
  let A (v : Fin l) : ℝ := if v = v₀ then C * η else C
  have hA : (∏ v : Fin l, A v) = C ^ l * η := by
    have he : A = fun v ↦ C * (if v = v₀ then η else 1) := by
      funext v
      by_cases hv : v = v₀ <;> simp [A, hv]
    rw [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [prod_eq_single v₀]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  have hbound := jetSeminorm_incident_fast_prod_le univ
    (fun v ↦ inwardVelocityFactor O F H Gb (d v) (c v)) n j h z hz A
    hD d p (fun v _ ↦ hd₁ v) (mem_univ v₀) ?_
  · simp only [card_univ, Fintype.card_fin, hA, hs] at hbound
    refine hbound.trans ?_
    simp only [mul_div_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ hD (by have := (mem_Ico.mp hl).1; omega)
  · intro v _ k hk
    cases hv : c v with
    | fast =>
      have hdec : (if v = v₀ then (univ : Finset (Fin l)).card + (∑ w, p w) + h else 0) ≤ 2 * u + h := by
        rw [card_univ, Fintype.card_fin]
        have := (mem_Ico.mp hl).2
        split <;> omega
      simp only [hv, p, reduceCtorEq, ite_false, pow_zero, mul_one]
      refine ((hfast _ (hdu v) k hk).trans (decay_le (by positivity) hX hdec)).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases he : v = v₀
      · simp only [A, ite_eq_left he, le_refl]
      · simp only [A, ite_eq_right he]
        exact mul_le_of_le_one_right hC hη₁
    | slow =>
      have hne : v ≠ v₀ := fun he ↦ by rw [he, hv₀] at hv; cases hv
      simp only [A, hv, p, reduceCtorEq, ite_false, ite_eq_right hne, pow_zero, mul_one, div_one]
      refine (hslow _ (hdu v) k hk).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hD ?_) hC)
      have hv₂ : 2 ≤ d v := by simpa only [hv, InwardFactor.minOrder] using hc v
      omega
    | radial =>
      have hne : v ≠ v₀ := fun he ↦ by rw [he, hv₀] at hv; cases hv
      simp only [A, hv, p, ite_true, ite_eq_right hne, pow_zero, div_one]
      refine (hrad _ (hdu v) k hk).trans ?_
      calc
        _ = C * 1 * (1 + z.val.1) ^ (d v - 2) := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hD) hC) (by positivity)

open Set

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

/-- A small factor in the fast potential jets passes through the nonzero-mode
residual at every joint jet and lattice weight. The slow inputs require only
spatially uniform bounds. -/
theorem jetSeminorm_mask_inward_residual_le_of_fast_small (P d Λ i n j h : ℕ) (hi : 2 ≤ i)
    {CF CH CG : ℝ} (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a : ℝ} (T : Set WaveLattice), 0 ∉ T → ∀ (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
        (z : profileDomain a), 0 ≤ z.val.1 → ∀ D : ℝ, 1 ≤ D → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0) →
      (∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) →
      (∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 2,
        (F m).jetSeminorm k w z ≤ (CF * η) * D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 1,
        (H m).jetSeminorm k w z ≤ CH * D ^ (8 * m + 2) /
          (1 + z.val.1 / D ^ 2) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 1,
        (Gb m).jetSeminorm (k + 1) w z ≤ CG * (1 + z.val.1) ^ m) →
      let O := inwardProfileOperators a P d Λ
      (mask T (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb -
        profilePrincipal O (F i))).jetSeminorm n j z ≤
          K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h * η) := by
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
  intro a T hT ℓ F H Gb z hz D hD η hη hη₁ hH₀ hGb₀ hF hH hGb O
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  let B := D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h * η
  have ht : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  have htD : 1 ≤ 1 + z.val.1 / D ^ 2 := le_add_of_nonneg_right (by positivity)
  have hfj (m : ℕ) (hm : m ≤ i - 1) (k : ℕ) (hk : k ≤ n + 2)
      (w : ℕ) (hw : w ≤ j + 2) : (F m).jetSeminorm k w z ≤ CF * B := by
    refine (hF m (by omega) k hk w hw).trans ?_
    calc
      _ = CF * (D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + h) * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (scale_decay_le hD ht (by omega) (by omega)) hη) hCF
  have hlog (u k w : ℕ) (hu : u ≤ i + 1) (hk : k ≤ n + 1)
      (hw : w ≤ j + 1) :
      (mask T (L u)).jetSeminorm k w z ≤ inwardLogBudget u k C * B := by
    obtain ⟨hf, _, _⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F 0 0
      u k w h z hz hD (mul_nonneg hCF hη) (le_refl 0) (le_refl 0)
      (fun m hm l hl r hr ↦ (hF m (by omega) l (by omega) r (by omega)).trans
        (decay_le (by positivity) ht (by omega)))
      (fun _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
      (fun _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
    obtain ⟨_, hs, hg⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ 0 H Gb
      u k w h z hz hD (le_refl 0) hCH hCG
      (fun _ _ _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
      (fun m hm l hl ↦ (hH m (by omega) l (by omega) w hw).trans
        (decay_le (by positivity) htD (by omega)))
      (fun m hm l hl ↦ hGb m (by omega) l (by omega) w hw)
    have hslowC : 2 * (A + 1) * (0 : ℝ) + 2 * CH + 2 * CG ≤ C := by
      dsimp only [C]
      nlinarith only [show 0 ≤ 2 * (A + 1) * CF by positivity]
    have hfastC : 2 * (A + 1) * (CF * η) + 2 * (0 : ℝ) + 2 * 0 ≤ C * η := by
      calc
        _ = (2 * (A + 1) * CF) * η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith only [hCH, hCG]) hη
    rw [mask_inward_logCoeff_eq_fast_sector T hT O F H Gb u
      (inwardVelocityFactor_apply_eq_zero_of_no_fast P d Λ F H Gb hH₀ hGb₀)]
    refine (jetSeminorm_mask_le _ _ _ _ _).trans
      ((weighted_fast_sector_le O F H Gb u k w h z hz hD hC hη hη₁ ?_ ?_ ?_).trans ?_)
    · intro m hm l hl
      exact (hf m hm l hl).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfastC (by positivity)) (by positivity))
    · intro m hm l hl
      exact (hs m hm l hl).trans ((div_le_self (by positivity) (one_le_pow₀ htD)).trans
        (mul_le_mul_of_nonneg_right hslowC (by positivity)))
    · intro m hm l hl
      exact (hg m hm l hl).trans (mul_le_mul_of_nonneg_right hslowC (by positivity))
    · apply mul_le_mul_of_nonneg_left _ (inward_log_budget_nonneg _ _ hC)
      rw [show B = η * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h) by dsimp [B]; ring,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) (by positivity)) hη
  have hκ' := (jetSeminorm_kappaDerivation_le (mask T (L i)) n j z).trans
    (hlog i (n + 1) j (by omega) le_rfl (by omega))
  have hx' := (jetSeminorm_fastAxialDerivation_le d (mask T (L (i + 1))) n j z).trans
    (mul_le_mul_of_nonneg_left
      (hlog (i + 1) n (j + 1) le_rfl (by omega) le_rfl) hA)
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

/-- The actual nonresonant division preserves a small factor in the earlier
fast potential jets. In particular, taking the factor to be an inverse power
of the distance weight gives the corresponding estimate off the packet core. -/
theorem jetSeminorm_inward_nonresonant_correction_le_of_fast_small (P d Λ i n j h : ℕ)
    (hP : 0 < P) (hd : 0 < d) (hi : 2 ≤ i)
    {CF CH CG : ℝ} (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a : ℝ} (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) (z : profileDomain a), 0 ≤ z.val.1 →
        ∀ D : ℝ, 1 ≤ D → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0) →
      (∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) →
      (∀ m < i, ∀ k ≤ n + 2, ∀ w ≤ j + 4,
        (F m).jetSeminorm k w z ≤ (CF * η) * D ^ (8 * m) / (1 + z.val.1) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 2, ∀ w ≤ j + 3,
        (H m).jetSeminorm k w z ≤ CH * D ^ (8 * m + 2) /
          (1 + z.val.1 / D ^ 2) ^ (2 * (i + 1) + h)) →
      (∀ m ≤ i - 2, ∀ k ≤ n + 1, ∀ w ≤ j + 3,
        (Gb m).jetSeminorm (k + 1) w z ≤ CG * (1 + z.val.1) ^ m) →
      let O := inwardProfileOperators a P d Λ
      let E := profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb - profilePrincipal O (F i)
      let U := divInwardSymbol P d Λ hP hd (-E)
      profilePrincipal O U = nonresonantModes P d Λ (-E) ∧
        U.jetSeminorm n j z ≤ K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h * η) := by
  obtain ⟨K, hK, hres⟩ := jetSeminorm_mask_inward_residual_le_of_fast_small
    P d Λ i n (j + 2) h hi hCF hCH hCG
  let Q := (2 * (d : ℝ) * (P : ℝ) ^ 2) * (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨Q * K, mul_nonneg hQ hK, ?_⟩
  intro a ℓ F H Gb z hz D hD η hη hη₁ hH₀ hGb₀ hF hH hGb O E U
  let T : Set WaveLattice := {q | latticeInwardSymbol P d Λ q ≠ 0}
  have hT : 0 ∉ T := by simp [T, latticeInwardSymbol, planarNormSq, quadValue]
  have hE : (mask T E).jetSeminorm n (j + 2) z ≤
      K * (D ^ (8 * (i - 1)) / (1 + z.val.1) ^ h * η) :=
    hres T hT ℓ F H Gb z hz D hD η hη hη₁ hH₀ hGb₀ hF hH hGb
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

private theorem radial_potential_succ_jet_le (c : ℕ → ℝ) (ℓ : ℝ) (m k w : ℕ)
    {a : ℝ} (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (radialPotentialCoeff a c ℓ m).jetSeminorm (k + 1) w z ≤
      (|c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2| * ((m / 2).descFactorial k : ℝ)) *
        (1 + z.val.1) ^ m := by
  let f := radialProfilePotentialCoeff c ℓ m
  let pr := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hf := contDiff_radialProfilePotentialCoeff c ℓ m
  rw [radialPotentialCoeff, kappaZeroMode, jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin]
  change ‖iteratedFDerivWithin ℝ (k + 1) (Complex.ofRealLI ∘ (f ∘ pr)) _ z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left
    ((hf.comp pr.contDiff).contDiffOn z z.property) (uniqueDiffOn_profile_domain a) z.property (by simp)]
  have hdom : pr ⁻¹' Ici a = profileDomain a := by
    ext x
    simp [profileDomain, pr]
  have hcomp := pr.iteratedFDerivWithin_comp_right (x := z.val) (i := k + 1)
    hf.contDiffOn (uniqueDiffOn_Ici a) (hdom.symm ▸ uniqueDiffOn_profile_domain a)
    z.property.1 (by simp)
  rw [hdom] at hcomp
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpr : ‖pr‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact norm_fst_le y
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hpr)).trans ?_
  change ‖iteratedFDerivWithin ℝ (k + 1) f (Ici a) z.val.1‖ ≤ _
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_succ']
  have he (t : ℝ) (ht : t ∈ Ici a) : derivWithin f (Ici a) t =
      if m % 2 = 0 then (c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2) * t ^ (m / 2) else 0 := by
    rw [(hasDerivAt_radialProfilePotentialCoeff c ℓ m t).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici a) t ht)]
    split <;> ring
  rw [iteratedDerivWithin_congr he z.property.1]
  by_cases hm : m % 2 = 0
  · simp only [ite_eq_left hm]
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_pow z.property.1
      (uniqueDiffOn_Ici a), Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤
        ((m / 2).descFactorial k : ℝ) * z.val.1 ^ (m / 2 - k)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hz (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity)
  · simp only [ite_eq_right hm]
    change ‖iteratedDerivWithin k (0 : ℝ → ℝ) (Ici a) z.val.1‖ ≤ _
    rw [iteratedDerivWithin_const_zero, norm_zero]
    positivity

private theorem exists_radial_succ_jet_budget (c : ℕ → ℝ) (ℓ : ℝ) (i n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (z : profileDomain a), 0 ≤ z.val.1 →
      ∀ m ≤ i, ∀ k ≤ n, ∀ w,
        (radialPotentialCoeff a c ℓ m).jetSeminorm (k + 1) w z ≤ C * (1 + z.val.1) ^ m := by
  let B (m : ℕ) := |c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2| * (1 + (m / 2 : ℕ) : ℝ) ^ n
  have hB (m : ℕ) : 0 ≤ B m := by dsimp only [B]; positivity
  refine ⟨∑ m ∈ Finset.range (i + 1), B m, Finset.sum_nonneg fun m _ ↦ hB m, ?_⟩
  intro a z hz m hm k hk w
  refine (radial_potential_succ_jet_le c ℓ m k w z hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans
    (Finset.single_le_sum (fun m _ ↦ hB m) (Finset.mem_range.mpr (by omega)))
  have hdesc : ((m / 2).descFactorial k : ℝ) ≤ ((m / 2 : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow (m / 2) k
  exact hdesc.trans ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk))

private theorem radial_potential_joint_zero (c : ℕ → ℝ) (ℓ : ℝ)
    (m : ℕ) (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) :
    radialPotentialCoeff a c ℓ m z q = 0 := by
  rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]

private theorem fast_small_of_weighted_jet {S : Set (ℝ × ℝ)} {b s : ℕ}
    {z : profileDomain a} (hz : 0 ≤ z.val.1) {X C : ℝ}
    (h : profileSlowWeight S b s z * X ≤ C) :
    X ≤ C / (1 + z.val.1) ^ b * ((1 + Metric.infDist z.val.2 S) ^ s)⁻¹ := by
  have ht : 0 < (1 + z.val.1) ^ b := by positivity
  have hs : 0 < (1 + Metric.infDist z.val.2 S) ^ s :=
    pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right Metric.infDist_nonneg)) _
  rw [profileSlowWeight, abs_of_nonneg hz] at h
  rw [← div_eq_mul_inv, div_div]
  exact (le_div_iff₀ (mul_pos ht hs)).2 (by rwa [mul_comm])

private theorem weighted_jet_of_fast_small {S : Set (ℝ × ℝ)} {b s : ℕ}
    {z : profileDomain a} (hz : 0 ≤ z.val.1) {X C K : ℝ}
    (h : X ≤ K * (C / (1 + z.val.1) ^ b * ((1 + Metric.infDist z.val.2 S) ^ s)⁻¹)) :
    profileSlowWeight S b s z * X ≤ K * C := by
  have ht : 0 < (1 + z.val.1) ^ b := by positivity
  have hs : 0 < (1 + Metric.infDist z.val.2 S) ^ s :=
    pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right Metric.infDist_nonneg)) _
  rw [profileSlowWeight, abs_of_nonneg hz, mul_comm]
  apply (le_div_iff₀ (mul_pos ht hs)).1
  rw [← div_div, mul_div_assoc]
  simpa only [div_eq_mul_inv, mul_assoc] using h

/-- Every nonzero-mode mask of the higher-order residual, with the principal
term removed, inherits polynomial distance decay from the earlier fast
potentials. The reference set can be the union of the packet cores. -/
theorem exists_uniform_weighted_jetSeminorm_mask_inward_residual
    {ι : Type*} {a D : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {P d Λ i : ℕ} (hi : 2 ≤ i)
    (ha : ∀ u, 0 ≤ a u) (hD : ∀ u, 1 ≤ D u)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ∀ u, ℕ → SlowProfile (a u))
    (hH₀ : ∀ u m (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0)
    (hF : ∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (F u m).jetSeminorm k w z ≤ C * D u ^ (8 * m))
    (hH : ∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j, (H u m).jetSeminorm k w z ≤
        C * D u ^ (8 * m + 2) / (1 + z.val.1 / D u ^ 2) ^ b)
    (n j b s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : Set WaveLattice), 0 ∉ T → ∀ u (z : profileDomain (a u)),
      let O := inwardProfileOperators (a u) P d Λ
      let Gb := radialPotentialCoeff (a u) c ℓ
      profileSlowWeight (S u) b s z *
        (mask T (profileResidualCoeff O (kappa (a u)) (ell (a u) ℓ) i (F u) (H u) Gb -
          profilePrincipal O (F u i))).jetSeminorm n j z ≤ K * D u ^ (8 * (i - 1)) := by
  obtain ⟨CF, hCF, hFb⟩ := hF (n + 2) (j + 2) (2 * (i + 1) + b) s
  obtain ⟨CH, hCH, hHb⟩ := hH (n + 2) (j + 1) (2 * (i + 1) + b)
  obtain ⟨CG, hCG, hGb⟩ := exists_radial_succ_jet_budget c ℓ (i - 2) (n + 1)
  obtain ⟨K, hK, hres⟩ :=
    jetSeminorm_mask_inward_residual_le_of_fast_small P d Λ i n j b hi hCF hCH hCG
  refine ⟨K, hK, fun T hT u z ↦ ?_⟩
  have hz := (ha u).trans z.property.1
  let η := ((1 + Metric.infDist z.val.2 (S u)) ^ s)⁻¹
  have hη : 0 ≤ η := inv_nonneg.mpr
    (pow_nonneg (add_nonneg zero_le_one Metric.infDist_nonneg) _)
  have hη₁ : η ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right Metric.infDist_nonneg))
  apply weighted_jet_of_fast_small hz
  refine hres T hT ℓ (F u) (H u) (radialPotentialCoeff (a u) c ℓ) z hz (D u) (hD u)
    η hη hη₁ (hH₀ u) (radial_potential_joint_zero c ℓ) ?_ (hHb u z) (fun m hm k hk w _ ↦ hGb z hz m hm k hk w)
  intro m hm k hk w hw
  exact (fast_small_of_weighted_jet hz (hFb u z m hm k hk w hw)).trans_eq (by
    change _ * η = _
    ring)

/-- The actual order-`i` principal update satisfies the same polynomial
distance estimate when the input at degree `i` is zero. The earlier inputs
can include the corrected predecessor. The two extra lattice weights pay for
division by the nonresonant symbol. -/
theorem exists_uniform_spatial_jetSeminorm_inward_principal_update
    {ι : Type*} {a D : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {P d Λ i : ℕ}
    (hP : 0 < P) (hd : 0 < d) (hi : 2 ≤ i)
    (ha : ∀ u, 0 ≤ a u) (hD : ∀ u, 1 ≤ D u)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ∀ u, ℕ → SlowProfile (a u))
    (hFi : ∀ u, F u i = 0)
    (hH₀ : ∀ u m (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0)
    (hF : ∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (F u m).jetSeminorm k w z ≤ C * D u ^ (8 * m))
    (hH : ∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j, (H u m).jetSeminorm k w z ≤
        C * D u ^ (8 * m + 2) / (1 + z.val.1 / D u ^ 2) ^ b)
    (n j b s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b s z *
        (inwardPrincipalUpdate P d Λ hP hd ℓ i (F u) (H u)
          (radialPotentialCoeff (a u) c ℓ) i).jetSeminorm n j z ≤ K * D u ^ (8 * (i - 1)) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_weighted_jetSeminorm_mask_inward_residual
    (P := P) (d := d) (Λ := Λ) hi ha hD ℓ c F H hH₀ hF hH n (j + 2) b s
  let Q := (2 * (d : ℝ) * (P : ℝ) ^ 2) * (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let T : Set WaveLattice := {q | latticeInwardSymbol P d Λ q ≠ 0}
  have hT : 0 ∉ T := by simp [T, latticeInwardSymbol, planarNormSq, quadValue]
  refine ⟨Q * K, mul_nonneg hQ hK, fun u z ↦ ?_⟩
  let O := inwardProfileOperators (a u) P d Λ
  let Gb := radialPotentialCoeff (a u) c ℓ
  let E := profileResidualCoeff O (kappa (a u)) (ell (a u) ℓ) i (F u) (H u) Gb
  have hp : profilePrincipal O (F u i) = 0 := by
    rw [hFi]
    simp [profilePrincipal]
  have hE : profileSlowWeight (S u) b s z * (mask T E).jetSeminorm n (j + 2) z ≤
      K * D u ^ (8 * (i - 1)) := by
    have he := hbound T hT u z
    change profileSlowWeight (S u) b s z *
      (mask T (E - profilePrincipal O (F u i))).jetSeminorm n (j + 2) z ≤ _ at he
    rwa [hp, sub_zero] at he
  have hdiv : divInwardSymbol P d Λ hP hd (-E) = divInwardSymbol P d Λ hP hd (-mask T E) := by
    apply SlowProfile.ext
    intro x q
    by_cases hq : q ∈ T
    · have hm : mask T E x q = E x q := by rw [mask_apply, indicator_of_mem hq]
      simp only [divInwardSymbol_apply, ← zero_sub, sub_apply_coeff, hm]
    · have hq₀ : latticeInwardSymbol P d Λ q = 0 := not_not.mp hq
      rw [divInwardSymbol_apply_of_resonant P d Λ hP hd _ x hq₀,
        divInwardSymbol_apply_of_resonant P d Λ hP hd _ x hq₀]
  rw [inwardPrincipalUpdate_self, hFi, zero_add, inwardPrincipalCorrection]
  change profileSlowWeight (S u) b s z *
    (divInwardSymbol P d Λ hP hd (-E)).jetSeminorm n j z ≤ _
  rw [hdiv]
  refine (mul_le_mul_of_nonneg_left (jetSeminorm_divInwardSymbol_le P d Λ hP hd _ n j z)
    (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans ?_
  rw [jetSeminorm_neg_eq]
  calc
    _ = Q * (profileSlowWeight (S u) b s z * (mask T E).jetSeminorm n (j + 2) z) := by
      dsimp only [Q]
      ring
    _ ≤ Q * (K * D u ^ (8 * (i - 1))) := mul_le_mul_of_nonneg_left hE hQ
    _ = _ := (mul_assoc _ _ _).symm

private theorem mask_residual_sub_principal_eq_of_resonant
    {P d Λ i : ℕ} {T : Set WaveLattice}
    (hT : ∀ q ∈ T, latticeInwardSymbol P d Λ q = 0)
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) :
    let O := inwardProfileOperators a P d Λ
    let E := profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb
    mask T (E - profilePrincipal O (F i)) = mask T E := by
  intro O E
  apply SlowProfile.ext
  intro z q
  by_cases hq : q ∈ T
  · rw [mask_apply, indicator_of_mem hq, mask_apply, indicator_of_mem hq, sub_apply_coeff]
    change _ - profilePrincipal (inwardProfileOperators a P d Λ) (F i) z q = _
    rw [inward_profile_principal_apply, hT q hq, Complex.ofReal_zero, zero_mul, sub_zero]
  · rw [mask_apply, indicator_of_notMem hq, mask_apply, indicator_of_notMem hq]

/-- Uniform spatial and time decay of the earlier fast potentials propagates
to both actual corrections at degree `i - 1`. The reference set can contain
every packet core. The spherical heat profile enters through joint-zero
support and spatially uniform jets at its own time scale. -/
theorem exists_uniform_spatial_jetSeminorm_inward_fast_corrections
    {ι : Type*} {a D : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {N Λ i : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (hi : 2 ≤ i)
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD : ∀ u, 1 ≤ D u)
    {lam : ι → ℝ × ℝ → ℝ} (hlam : ∀ u, ContDiff ℝ ∞ (lam u))
    (hcompact : ∀ u, HasCompactSupport (lam u)) (B : ℕ → ℝ)
    (hAmp : ∀ u n y, ‖iteratedFDeriv ℝ n (incidentAmplitude N Λ (lam u)) y‖ ≤ B n)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardResonantKnownResidual A ℓ i (F u) (H u) (Gb u)
    (∀ u (z : profileDomain (a u)) q, q.1 = 0 → F u 0 z q = 0) →
    (∀ u, profilePrincipal (inwardProfileOperators (a u) A.P A.d Λ) (F u 0) = 0) →
    (∀ u m (z : profileDomain (a u)) q, q ≠ 0 → H u m z q = 0) →
    (∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m < i, ∀ k ≤ n, ∀ w ≤ j, profileSlowWeight (S u) b s z *
        (F u m).jetSeminorm k w z ≤ C * D u ^ (8 * m)) →
    (∀ n j b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      ∀ m ≤ i - 2, ∀ k ≤ n, ∀ w ≤ j, (H u m).jetSeminorm k w z ≤
        C * D u ^ (8 * m + 2) / (1 + z.val.1 / D u ^ 2) ^ b) →
    ∃ hR : ∀ u, RapidProfile (a u) (S u) (R u).representative,
      ∀ n j b s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ u (z : profileDomain (a u)),
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u)
        let F' := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u) U
        profileSlowWeight (S u) b s z *
          (Fa u (i - 1) - F u (i - 1)).jetSeminorm n j z ≤ K * D u ^ (8 * (i - 1)) ∧
        profileSlowWeight (S u) b s z *
          (F' (i - 1) - Fa u (i - 1)).jetSeminorm n j z ≤ K * D u ^ (8 * (i - 1)) := by
  intro A Gb Fa R hAngular hIncident hH₀ hF hH
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  have hres := exists_uniform_weighted_jetSeminorm_mask_inward_residual
    (P := A.P) (d := A.d) (Λ := Λ) hi ha₀ hD ℓ c F H hH₀ hF hH
  let T : Set WaveLattice := {q | q.1 ≠ 0 ∧ latticeInwardSymbol A.P A.d Λ q = 0}
  have hT : (0 : WaveLattice) ∉ T := fun h ↦ h.1 rfl
  have hsrc (n j b s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b s z *
        (inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)).jetSeminorm n j z ≤
          C * D u ^ (8 * (i - 1)) := by
    obtain ⟨K, hK, hbound⟩ := hres n j b s
    refine ⟨K, hK, fun u z ↦ ?_⟩
    let O := inwardProfileOperators (a u) A.P A.d Λ
    let E := profileResidualCoeff O (kappa (a u)) (ell (a u) ℓ) i (F u) (H u) (Gb u)
    have he : inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u) = mask T E := by
      apply SlowProfile.ext
      intro x q
      rw [inward_known_resonant_residual_apply, mask_apply]
      by_cases hq : q.1 ≠ 0 ∧ latticeInwardSymbol A.P A.d Λ q = 0
      · rw [ite_eq_left hq, indicator_of_mem (show q ∈ T from hq),
          inward_residual_axialPotentialUpdate_apply_of_angular_resonance A.P_pos A.d_pos
            ℓ (F u) (H u) (Gb u) hi (hIncident u) x hq.1 hq.2]
      · rw [ite_eq_right hq, indicator_of_notMem (show q ∉ T from hq)]
    rw [he, ← mask_residual_sub_principal_eq_of_resonant
      (fun q (hq : q ∈ T) ↦ hq.2) ℓ (F u) (H u) (Gb u)]
    exact hbound T hT u z
  obtain ⟨hR, _, hTransport⟩ :=
    exists_uniform_weighted_jetSeminorm_inward_resonant_correction
      hN hΛ ha hD hlam hcompact B hAmp hquarter ℓ c hi F H hsrc
  refine ⟨hR, fun n j b s ↦ ?_⟩
  obtain ⟨KR, hKR, hRbound⟩ := hTransport n j b s
  obtain ⟨KA, hKA, hAbound⟩ := hres n (j + 1) b s
  let L := (A.d : ℝ) / 2 * KA
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L + KR, add_nonneg hL hKR, fun u z ↦ ?_⟩
  have hpow : 0 ≤ D u ^ (8 * (i - 1)) := pow_nonneg (zero_le_one.trans (hD u)) _
  constructor
  · let O := inwardProfileOperators (a u) A.P A.d Λ
    let V := mask meanOscillationModes
      (profileResidualCoeff O (kappa (a u)) (ell (a u) ℓ) i (F u) (H u) (Gb u))
    have hmask : (0 : WaveLattice) ∉ meanOscillationModes := fun h ↦ h.2 rfl
    have hsymbol (q : WaveLattice) (hq : q ∈ meanOscillationModes) :
        latticeInwardSymbol A.P A.d Λ q = 0 := by
      have hq₁ : q.1 = 0 := hq.1
      simp [latticeInwardSymbol, hq₁, planarNormSq, quadValue]
    have hv : profileSlowWeight (S u) b s z * V.jetSeminorm n (j + 1) z ≤
        KA * D u ^ (8 * (i - 1)) := by
      dsimp only [V, O]
      rw [← mask_residual_sub_principal_eq_of_resonant hsymbol ℓ (F u) (H u) (Gb u)]
      exact hAbound meanOscillationModes hmask u z
    change profileSlowWeight (S u) b s z *
      (inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
        (i - 1) - F u (i - 1)).jetSeminorm n j z ≤ _
    rw [inwardAxialPotentialUpdate_eq_add_axial_residual_primitive A.P_pos A.d_pos
      ℓ (F u) (H u) (Gb u) hi (hAngular u) (hIncident u) (hH₀ u _) (radial_potential_joint_zero c ℓ _),
      add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (jetSeminorm_radialPrimitive_le A.d V n j z)
      (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans ?_
    rw [mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKR) hpow)
  · exact (hRbound u z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) hpow)

end NLW
