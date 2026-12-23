module

public import NLW.Angular.JointSuccessor
public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.SlowProfileRadial

public import NLW.Angular.InwardFirstHeatBounds
public import NLW.Angular.UniformPullback

import NLW.Angular.JointJetBound
import NLW.Angular.UniformForcedIncident
import NLW.Angular.UniformOffIncident
import NLW.Angular.JetProducts
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Ring

/-! # The first inward correction on the initial slab

The projected second equation uses the time derivative of the first heat
potential. Its undifferentiated heat potential enters through a joint
Laplacian, which disappears on every nonzero pair.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ}

private theorem cauchyPowCoeff_diagonal {A : Type*} [Semiring A] (R : ℕ → A)
    (hR : R 0 = 0) (n : ℕ) : cauchyPowCoeff R n n = R 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cauchyPowCoeff_succ,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)),
      show n + 1 - 1 = n by omega, ih, pow_succ']
    intro j hj hne
    have hjbound := Finset.mem_range.mp hj
    by_cases hz : j = 0
    · rw [hz, hR, zero_mul]
    · rw [cauchyPowCoeff_eq_zero_of_lt hR (by omega : n + 1 - j < n), mul_zero]

/-- The cubic logarithmic coefficient consists of the first–second velocity
coupling and the pure incident cubic. -/
theorem logCoeff_three {A : Type*} [CommRing A] [Algebra ℚ A]
    (κ : A) (R : ℕ → A) (hR : R 0 = 0) :
    logCoeff κ R 3 = κ ^ 2 * R 1 * R 2 -
      algebraMap ℚ A (1 / 3 : ℚ) * (κ * R 1) ^ 3 := by
  have hI : Finset.Ico 2 4 = ({2, 3} : Finset ℕ) := by decide
  have hκ : (fun j ↦ κ * R j) 0 = 0 := by
    change κ * R 0 = 0
    rw [hR, mul_zero]
  have hhalf : algebraMap ℚ A (1 / 2 : ℚ) + algebraMap ℚ A (1 / 2 : ℚ) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  have hquad := cauchyPowCoeff_two_succ (R := fun j ↦ κ * R j) hκ (show 2 ≤ 2 by decide)
  rw [Finset.Ico_eq_empty (Nat.lt_irrefl 2), Finset.sum_empty, add_zero] at hquad
  rw [logCoeff, hI, Finset.sum_insert (by decide : (2 : ℕ) ∉ {3}), Finset.sum_singleton,
    hquad, cauchyPowCoeff_diagonal _ hκ]
  norm_num
  calc
    _ = (algebraMap ℚ A (1 / 2 : ℚ) + algebraMap ℚ A (1 / 2 : ℚ)) *
        (κ ^ 2 * R 1 * R 2) - algebraMap ℚ A (1 / 3 : ℚ) * (κ * R 1) ^ 3 := by ring
    _ = _ := by rw [hhalf, one_mul]

/-- The second residual after removing the order-two principal term and the
purely joint linear terms. The arguments are the leading potential, the
available first potential, and the sum of the radial and heat time derivatives. -/
@[expose] def inwardSecondNonjointExpression (P d Λ : ℕ) (f v h : SlowProfile a) :
    SlowProfile a :=
  let D := inwardProfileOperators a P d Λ
  let q := 2 * D.fast f
  let r := 2 * D.fast v + 2 * D.slow f
  profileMixed D v +
    (1 / 2 : ℚ) • profileLaplacian D f +
    D.slow ((1 / 2 : ℚ) • (kappa a * q) ^ 2) +
    D.fast (kappa a ^ 2 * q * (r + 2 * h) - (1 / 3 : ℚ) • (kappa a * q) ^ 3) - r

private theorem profile_sub_apply (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private theorem two_mul_apply' (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (2 * u) z q = 2 * u z q := by rw [two_mul, add_apply, two_mul]

/-- On each nonzero pair, the actual second residual is the principal term plus
the explicit expression. In particular the heat coefficient enters only
through its κ derivative, even when its spatial derivatives are large. -/
theorem inward_profileResidualCoeff_two_apply_of_ne_zero
    (P d Λ : ℕ) (ℓ : ℝ) (F H : ℕ → SlowProfile a) (c : ℕ → ℝ)
    (hH : ∀ (z : profileDomain a) q, q ≠ 0 → H 0 z q = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q ≠ 0) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    profileResidualCoeff D (kappa a) (ell a ℓ) 2 F H Gb z q =
      profilePrincipal D (F 2) z q +
        inwardSecondNonjointExpression P d Λ (F 0) (F 1)
          (D.slow (Gb 0 + H 0)) z q := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let R := profileVelocity D F H Gb
  let b := Gb 0 + H 0
  have hb (y : profileDomain a) : b y q = 0 := by
    simp only [b, Gb, add_apply, radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq,
      mul_zero, hH y q hq, add_zero]
  have hs : D.slow b z q = 0 :=
    directionalDerivation_apply_eq_zero _ hb z
  have hL : profileLaplacian D b z q = 0 := by
    change (D.space₁ (D.space₁ b) + D.space₂ (D.space₂ b)) z q = 0
    rw [add_apply]
    change spatialDerivation₁ a (spatialDerivation₁ a b) z q +
      spatialDerivation₂ a (spatialDerivation₂ a b) z q = 0
    rw [show spatialDerivation₁ a (spatialDerivation₁ a b) z q = 0 from
          directionalDerivation_apply_eq_zero _
            (fun y ↦ directionalDerivation_apply_eq_zero _ hb y) z,
        show spatialDerivation₂ a (spatialDerivation₂ a b) z q = 0 from
          directionalDerivation_apply_eq_zero _
            (fun y ↦ directionalDerivation_apply_eq_zero _ hb y) z, add_zero]
  have hR : R 2 = (2 * D.fast (F 1) + 2 * D.slow (F 0)) + 2 * D.slow b := by
    simp only [R, profileVelocity, profilePotential, show 1 ≤ 2 by decide, le_refl,
      ite_true, Nat.reduceSub, b, map_add]
    ring
  have hP : profileLaplacian D (profilePotential F H Gb (2 - 2)) =
      profileLaplacian D b + profileLaplacian D (F 0) := by
    simp only [show 2 - 2 = 0 by decide, profilePotential, b, profileLaplacian, map_add]
    abel
  have hzero : R 0 = 0 := by simp [R, profileVelocity]
  change profileResidualCoeff D (kappa a) (ell a ℓ) 2 F H Gb z q = _
  unfold profileResidualCoeff
  simp only [show 1 ≤ 2 by decide, le_refl, ite_true, Nat.reduceSub] at hP ⊢
  rw [hP]
  change (profilePrincipal D (F 2) + profileMixed D (F 1) + _ +
    D.slow (logCoeff (kappa a) R 2) + D.fast (logCoeff (kappa a) R 3) -
    R 2 + 2 * ell a ℓ) z q = _
  rw [logCoeff_two _ _ hzero, logCoeff_three _ _ hzero, hR]
  simp only [R, profileVelocity_one, ← Algebra.smul_def, smul_add, inwardSecondNonjointExpression]
  have he : (ell a ℓ) z q = 0 := by
    rw [ell_apply, latticeDelta, ite_eq_right hq, mul_zero]
  simp only [SlowProfile.add_apply, profile_sub_apply, rat_smul_apply, two_mul_apply',
    hL, hs, he, mul_zero, zero_add, add_zero]
  ring

private def JetGrowth {ι : Type*} {a : ι → ℝ} (u : ∀ i, SlowProfile (a i)) (b : ℤ) : Prop :=
  ∀ n j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
    (u i).jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ b

namespace JetGrowth

variable {ι : Type*} {a : ι → ℝ} {u v w : ∀ i, SlowProfile (a i)} {b c : ℤ}

private theorem add (hu : JetGrowth u b) (hv : JetGrowth v b) :
    JetGrowth (fun i ↦ u i + v i) b := by
  intro n j
  obtain ⟨A, hA, hu⟩ := hu n j
  obtain ⟨B, hB, hv⟩ := hv n j
  exact ⟨A + B, add_nonneg hA hB, fun i z ↦
    ((u i).jetSeminorm_add_le (v i) n j z).trans
      ((add_le_add (hu i z) (hv i z)).trans_eq (add_mul ..).symm)⟩

private theorem of_le (hu : JetGrowth u b) {K : ℝ} (hK : 0 ≤ K) (l m : ℕ)
    (hw : ∀ i n j (z : profileDomain (a i)),
      (w i).jetSeminorm n j z ≤ K * (u i).jetSeminorm (n + l) (j + m) z) :
    JetGrowth w b := by
  intro n j
  obtain ⟨A, hA, hu⟩ := hu (n + l) (j + m)
  exact ⟨K * A, mul_nonneg hK hA, fun i z ↦
    (hw i n j z).trans ((mul_le_mul_of_nonneg_left (hu i z) hK).trans_eq (mul_assoc ..).symm)⟩

private theorem rat_smul (hu : JetGrowth u b) (r : ℚ) : JetGrowth (fun i ↦ r • u i) b :=
  hu.of_le (norm_nonneg (r : ℂ)) 0 0 (fun i n j z ↦ by
    simpa only [Nat.add_zero, jetSeminorm_rat_smul] using
      (le_refl (‖(r : ℂ)‖ * (u i).jetSeminorm n j z)))

private theorem two_mul (hu : JetGrowth u b) : JetGrowth (fun i ↦ 2 * u i) b := by
  simpa only [_root_.two_mul] using hu.add hu

private theorem sub (hu : JetGrowth u b) (hv : JetGrowth v b) :
    JetGrowth (fun i ↦ u i - v i) b := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using hu.add (hv.rat_smul (-1))

private theorem mul (hu : JetGrowth u b) (hv : JetGrowth v c) :
    JetGrowth (fun i ↦ u i * v i) (b + c) := by
  intro n j
  choose A hA hUA using fun k : ℕ ↦ hu k j
  choose B hB hVB using fun k : ℕ ↦ hv k j
  let X := ∑ k ∈ Finset.range (n + 1), A k
  let Y := ∑ k ∈ Finset.range (n + 1), B k
  have hX : 0 ≤ X := Finset.sum_nonneg (fun k _ ↦ hA k)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun k _ ↦ hB k)
  refine ⟨(2 : ℝ) ^ n * (X * Y), by positivity, fun i z ↦ ?_⟩
  let t := 1 + |z.val.1|
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hU (k : ℕ) (hk : k ≤ n) : (u i).jetSeminorm k j z ≤ X * t ^ b :=
    (hUA k i z).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hA r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (zpow_nonneg ht.le _))
  have hV (k : ℕ) (hk : k ≤ n) : (v i).jetSeminorm k j z ≤ Y * t ^ c :=
    (hVB k i z).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hB r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (zpow_nonneg ht.le _))
  refine (jetSeminorm_mul_le_of_le (u i) (v i) n j z hU hV).trans_eq ?_
  change _ = (2 : ℝ) ^ n * (X * Y) * t ^ (b + c)
  rw [zpow_add₀ ht.ne']
  ring

private theorem time (ha : ∀ i, 0 ≤ a i) : JetGrowth (fun i ↦ kappa (a i)) 1 := by
  intro n j
  refine ⟨1, zero_le_one, fun i z ↦ ?_⟩
  have hz := (ha i).trans z.property.1
  simpa only [zpow_one, one_mul, abs_of_nonneg hz] using jetSeminorm_kappa_le n j z hz

private theorem pow_time (ha : ∀ i, 0 ≤ a i) (l : ℕ) :
    JetGrowth (fun i ↦ kappa (a i) ^ l) (l : ℤ) := by
  induction l with
  | zero =>
    intro n j
    refine ⟨1, zero_le_one, fun i z ↦ ?_⟩
    cases n with
    | zero => simp
    | succ n => simp [jetSeminorm_one_of_ne]
  | succ l ih =>
    simpa only [pow_succ, Int.natCast_succ] using ih.mul (time ha)

private theorem fast (hu : JetGrowth u b) (d : ℕ) :
    JetGrowth (fun i ↦ fastAxialDerivation d (u i)) b :=
  hu.of_le (abs_nonneg ((d : ℝ)⁻¹)) 0 1
    (fun i n j z ↦ by simpa only [Nat.add_zero] using
      jetSeminorm_fastAxialDerivation_le d (u i) n j z)

private theorem slow (hu : JetGrowth u b) :
    JetGrowth (fun i ↦ kappaDerivation (a i) (u i)) b :=
  hu.of_le zero_le_one 1 0 (fun i n j z ↦ by
    simpa only [Nat.add_zero, one_mul] using jetSeminorm_kappaDerivation_le (u i) n j z)

private theorem space₁ (hu : JetGrowth u b) :
    JetGrowth (fun i ↦ spatialDerivation₁ (a i) (u i)) b :=
  hu.of_le zero_le_one 1 0 (fun i n j z ↦ by
    simpa only [Nat.add_zero, one_mul] using jetSeminorm_spatialDerivation₁_le (u i) n j z)

private theorem space₂ (hu : JetGrowth u b) :
    JetGrowth (fun i ↦ spatialDerivation₂ (a i) (u i)) b :=
  hu.of_le zero_le_one 1 0 (fun i n j z ↦ by
    simpa only [Nat.add_zero, one_mul] using jetSeminorm_spatialDerivation₂_le (u i) n j z)

private theorem mixed (hu : JetGrowth u b) (P d Λ : ℕ) :
    JetGrowth (fun i ↦ profileMixed (inwardProfileOperators (a i) P d Λ) (u i)) b := by
  have ht : JetGrowth (fun i ↦ fastTemporalDerivation P (kappaDerivation (a i) (u i))) b :=
    hu.slow.of_le (abs_nonneg ((P : ℝ)⁻¹)) 0 1 (fun i n j z ↦ by
      simpa only [Nat.add_zero] using jetSeminorm_fastTemporalDerivation_le P _ n j z)
  have hx : JetGrowth (fun i ↦ fastSpatialDerivation₁ P Λ (spatialDerivation₁ (a i) (u i))) b :=
    hu.space₁.of_le (abs_nonneg ((Λ : ℝ) / (P : ℝ))) 0 1 (fun i n j z ↦ by
      simpa only [Nat.add_zero] using jetSeminorm_fastSpatialDerivation₁_le P Λ _ n j z)
  have hy : JetGrowth (fun i ↦ fastSpatialDerivation₂ P Λ (spatialDerivation₂ (a i) (u i))) b :=
    hu.space₂.of_le (abs_nonneg ((Λ : ℝ) / (P : ℝ))) 0 1 (fun i n j z ↦ by
      simpa only [Nat.add_zero] using jetSeminorm_fastSpatialDerivation₂_le P Λ _ n j z)
  exact (ht.two_mul.add hx).add hy

private theorem laplacian (hu : JetGrowth u b) (P d Λ : ℕ) :
    JetGrowth (fun i ↦ profileLaplacian (inwardProfileOperators (a i) P d Λ) (u i)) b :=
  hu.space₁.space₁.add hu.space₂.space₂

private theorem mask (hu : JetGrowth u b) (T : Set WaveLattice) :
    JetGrowth (fun i ↦ SlowProfile.mask T (u i)) b :=
  hu.of_le zero_le_one 0 0 (fun i n j z ↦ by
    simpa only [Nat.add_zero, one_mul] using jetSeminorm_mask_le T (u i) n j z)

private theorem primitive (hu : JetGrowth u b) (d : ℕ) :
    JetGrowth (fun i ↦ radialPrimitive d (u i)) b :=
  hu.of_le (by positivity : 0 ≤ (d : ℝ) / 2) 0 1 (fun i n j z ↦ by
    simpa only [Nat.add_zero] using jetSeminorm_radialPrimitive_le d (u i) n j z)

end JetGrowth

private theorem first_nonresonant_growth {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    {labels : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ i, InitialProfile (a i) labels (lam i)) (ha : ∀ i, 0 ≤ a i)
    (hF : ∀ b : ℕ, JetGrowth (fun i ↦ (p i).F0) (-(b : ℤ)))
    (hQ : ∀ b : ℕ, JetGrowth (fun i ↦ (p i).qIn) (-(b : ℤ))) (b : ℕ) :
    JetGrowth (fun i ↦ (p i).F1Nonresonant) (-(b : ℤ)) := by
  have hp := ((JetGrowth.pow_time ha 2).mul (hQ (b + 2))).mul ((hQ 0).fast labels.d)
  rw [show ((2 : ℕ) : ℤ) + (-((b + 2 : ℕ) : ℤ)) + (-(↑(0 : ℕ) : ℤ)) = -(b : ℤ) by omega] at hp
  have hs : JetGrowth (fun i ↦ firstInwardForcing labels.P labels.d Λ (p i).F0 (p i).qIn)
      (-(b : ℤ)) :=
    (((hF b).mixed labels.P labels.d Λ).sub (hQ b)).add hp
  have hn : JetGrowth (fun i ↦ -firstInwardForcing labels.P labels.d Λ (p i).F0 (p i).qIn)
      (-(b : ℤ)) := by
    simpa only [neg_smul, one_smul] using hs.rat_smul (-1)
  exact hn.of_le (by positivity : 0 ≤
    (2 * (labels.d : ℝ) * (labels.P : ℝ) ^ 2) *
      (4 * (labels.P : ℝ) + 2 * (labels.d : ℝ) * (Λ : ℝ) ^ 2)) 0 2 (fun i n j z ↦ by
    simpa only [Nat.add_zero, InitialProfile.F1Nonresonant] using
      jetSeminorm_divInwardSymbol_le labels.P labels.d Λ labels.P_pos labels.d_pos _ n j z)

/-- Uniform weighted jets of the incident potential give the corresponding
bounds for the incident velocity by one fast axial differentiation. -/
theorem exists_uniform_jetSeminorm_qIn_of_F0 {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    {labels : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ i, InitialProfile (a i) labels (lam i))
    (hF : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).F0.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (b n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)) := by
  have h : JetGrowth (fun i ↦ (p i).F0) (-(b : ℤ)) := hF b
  simpa only [InitialProfile.two_mul_fastAxialDerivation_F0] using
    ((h.fast labels.d).two_mul) n j

/-- Uniform incident jets give uniform jets of the canonical first
nonresonant potential, with every fixed time decay and lattice weight. -/
theorem exists_uniform_jetSeminorm_F1Nonresonant {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    {labels : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ i, InitialProfile (a i) labels (lam i)) (ha : ∀ i, 0 ≤ a i)
    (hF : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).F0.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (hQ : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (b n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).F1Nonresonant.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)) :=
  first_nonresonant_growth p ha hF hQ b n j

private theorem JetGrowth.first_coupling {ι : Type*} {a : ι → ℝ}
    {q r : ∀ i, SlowProfile (a i)} (ha : ∀ i, 0 ≤ a i) (b : ℕ)
    (hq : JetGrowth q (-((b + 2 : ℕ) : ℤ))) (hr : JetGrowth r 0) :
    JetGrowth (fun i ↦ kappa (a i) ^ 2 * q i * r i) (-(b : ℤ)) := by
  have h := ((JetGrowth.pow_time ha 2).mul hq).mul hr
  rwa [show ((2 : ℕ) : ℤ) + (-((b + 2 : ℕ) : ℤ)) + 0 = -(b : ℤ) by omega] at h

private theorem JetGrowth.quadratic_cubic {ι : Type*} {a : ι → ℝ}
    {q : ∀ i, SlowProfile (a i)} (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ b : ℕ, JetGrowth q (-(b : ℤ))) (b : ℕ) :
    JetGrowth (fun i ↦ (kappa (a i) * q i) ^ 2) (-(b : ℤ)) ∧
      JetGrowth (fun i ↦ (kappa (a i) * q i) ^ 3) (-(b : ℤ)) := by
  have h (l : ℕ) :
      JetGrowth (fun i ↦ kappa (a i) * q i) (-(l : ℤ)) := by
    have h := (JetGrowth.time ha).mul (hq (l + 1))
    rwa [show (1 : ℤ) + (-((l + 1 : ℕ) : ℤ)) = -(l : ℤ) by omega] at h
  have h₀ : JetGrowth (fun i ↦ kappa (a i) * q i) 0 := by
    simpa only [Int.natCast_zero, neg_zero] using h 0
  have h₂ : JetGrowth (fun i ↦ (kappa (a i) * q i) ^ 2) (-(b : ℤ)) := by
    simpa only [pow_two, add_zero] using (h b).mul h₀
  exact ⟨h₂, by simpa only [pow_succ _ 2, add_zero] using h₂.mul h₀⟩

private theorem second_expression_growth {ι : Type*} {a : ι → ℝ}
    {f v h : ∀ i, SlowProfile (a i)} (P d Λ : ℕ) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ b : ℕ, JetGrowth f (-(b : ℤ)))
    (hv : ∀ b : ℕ, JetGrowth v (-(b : ℤ))) (hh : JetGrowth h 0) (b : ℕ) :
    JetGrowth (fun i ↦ inwardSecondNonjointExpression P d Λ (f i) (v i) (h i)) (-(b : ℤ)) := by
  let q := fun i ↦ 2 * fastAxialDerivation d (f i)
  let r := fun i ↦ 2 * fastAxialDerivation d (v i) + 2 * kappaDerivation (a i) (f i)
  have hq (l : ℕ) : JetGrowth q (-(l : ℤ)) := ((hf l).fast d).two_mul
  have hr (l : ℕ) : JetGrowth r (-(l : ℤ)) :=
    (((hv l).fast d).two_mul).add (hf l).slow.two_mul
  have hr₀ : JetGrowth r 0 := by simpa only [Int.natCast_zero, neg_zero] using hr 0
  obtain ⟨h₂, h₃⟩ := JetGrowth.quadratic_cubic ha hq b
  have hc := JetGrowth.first_coupling ha b (hq (b + 2)) (hr₀.add hh.two_mul)
  exact (((((hv b).mixed P d Λ).add (((hf b).laplacian P d Λ).rat_smul (1 / 2))).add
    (h₂.rat_smul (1 / 2)).slow).add ((hc.sub (h₃.rat_smul (1 / 3))).fast d)).sub (hr b)

private theorem radial_time_growth {ι : Type*} {a : ι → ℝ} (c : ℕ → ℝ) (ℓ : ℝ) :
    JetGrowth (fun i ↦ kappaDerivation (a i) (radialPotentialCoeff (a i) c ℓ 0)) 0 := by
  intro n j
  let r : ℂ := (↑(c 1 * ℓ / 2 : ℝ) : ℂ)
  refine ⟨‖r‖, norm_nonneg r, fun i z ↦ ?_⟩
  rw [jetSeminorm_eq_of_representative _ (fun _ q ↦ r * latticeDelta q)
    (fun y q ↦ by
      rw [kappaDerivation_radialPotentialCoeff_apply]
      norm_num [r])]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hw : latticeWeight (0 : WaveLattice) = 1 := by norm_num [latticeWeight, quadHeight]
    cases n with
    | zero => simp [hw, latticeDelta]
    | succ n => simp [hw, iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _)]
  · intro q hq
    simp only [latticeDelta, ite_eq_right hq, mul_zero]
    change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

/-- The order-two forcing after removal of the principal term has uniform
weighted jets on all nonzero pairs. This form applies before insertion of the
axial and angular resonant potentials. -/
theorem exists_uniform_jetSeminorm_inward_nonjoint_forcing_two
    {ι : Type*} {a : ι → ℝ} {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {lam : ι → ℝ × ℝ → ℝ} (p : ∀ i, InitialProfile (a i) labels (lam i))
    (F H : ∀ i, ℕ → SlowProfile (a i)) (c : ℕ → ℝ) (ℓ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hF₀ : ∀ i, F i 0 = (p i).F0) (hF₁ : ∀ i, F i 1 = (p i).F1Nonresonant)
    (hJoint : ∀ i (z : profileDomain (a i)) q, q ≠ 0 → H i 0 z q = 0)
    (hQ : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (hHeat : ∀ n j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (kappaDerivation (a i) (H i 0)).jetSeminorm n j z ≤ C)
    (b n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      let D := inwardProfileOperators (a i) labels.P labels.d Λ
      (mask {q | q ≠ 0} (profileResidualCoeff D (kappa (a i)) (ell (a i) ℓ) 2
        (F i) (H i) (radialPotentialCoeff (a i) c ℓ) -
        profilePrincipal D (F i 2))).jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)) := by
  have hF (l : ℕ) : JetGrowth (fun i ↦ (p i).F0) (-(l : ℤ)) := by
    have hq : JetGrowth (fun i ↦ (p i).qIn) (-(l : ℤ)) := hQ l
    simpa only [InitialProfile.F0_eq] using hq.primitive labels.d
  have hHeat' : JetGrowth (fun i ↦ kappaDerivation (a i) (H i 0)) 0 := by
    simpa only [JetGrowth, zpow_zero, mul_one] using hHeat
  have hs := second_expression_growth labels.P labels.d Λ ha hF
    (first_nonresonant_growth p ha hF hQ) ((radial_time_growth c ℓ).add hHeat') b
  obtain ⟨C, hC, hbound⟩ := hs.mask {q | q ≠ 0} n j
  refine ⟨C, hC, fun i z ↦ ?_⟩
  dsimp only
  convert hbound i z using 1
  congr 1
  apply SlowProfile.ext
  intro y q
  by_cases hq : q ≠ 0
  · rw [mask_apply, mask_apply, indicator_of_mem hq, indicator_of_mem hq, profile_sub_apply,
      inward_profileResidualCoeff_two_apply_of_ne_zero labels.P labels.d Λ ℓ
        (F i) (H i) c (hJoint i) y hq, add_sub_cancel_left, hF₀, hF₁]
    change inwardSecondNonjointExpression _ _ _ _ _ (kappaDerivation (a i)
      (radialPotentialCoeff (a i) c ℓ 0 + H i 0)) y q = _
    rw [map_add]
  · rw [mask_apply, mask_apply, indicator_of_notMem hq, indicator_of_notMem hq]

/-- Every fixed jet of the actual order-two residual on nonzero resonances
has a common bound. The first potential supplied to this step is the canonical
nonresonant correction. The only heat jets required are those of its time
derivative. The axial update does not change the source on these labels. -/
theorem exists_uniform_jetSeminorm_inwardKnownResonantResidual_two
    {ι : Type*} {a : ι → ℝ} {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {lam : ι → ℝ × ℝ → ℝ} (p : ∀ i, InitialProfile (a i) labels (lam i))
    (F H : ∀ i, ℕ → SlowProfile (a i)) (c : ℕ → ℝ) (ℓ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hF₀ : ∀ i, F i 0 = (p i).F0) (hF₁ : ∀ i, F i 1 = (p i).F1Nonresonant)
    (hJoint : ∀ i (z : profileDomain (a i)) q, q ≠ 0 → H i 0 z q = 0)
    (hQ : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (hHeat : ∀ n j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (kappaDerivation (a i) (H i 0)).jetSeminorm n j z ≤ C)
    (b n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (inwardKnownResonantResidual labels.P labels.d Λ ℓ c 2 (F i) (H i)).jetSeminorm n j z ≤
        C * (1 + |z.val.1|) ^ (-(b : ℤ)) := by
  have hF (l : ℕ) : JetGrowth (fun i ↦ (p i).F0) (-(l : ℤ)) := by
    have hq : JetGrowth (fun i ↦ (p i).qIn) (-(l : ℤ)) := hQ l
    simpa only [InitialProfile.F0_eq] using hq.primitive labels.d
  have hHeat' : JetGrowth (fun i ↦ kappaDerivation (a i) (H i 0)) 0 := by
    simpa only [JetGrowth, zpow_zero, mul_one] using hHeat
  have hs := second_expression_growth labels.P labels.d Λ ha hF
    (first_nonresonant_growth p ha hF hQ) ((radial_time_growth c ℓ).add hHeat') b
  let T : Set WaveLattice := {q | q.1 ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ q = 0}
  have hEq (i : ι) :
      inwardKnownResonantResidual labels.P labels.d Λ ℓ c 2 (F i) (H i) =
        mask T (inwardSecondNonjointExpression labels.P labels.d Λ (p i).F0 (p i).F1Nonresonant
          (kappaDerivation (a i) (radialPotentialCoeff (a i) c ℓ 0) +
            kappaDerivation (a i) (H i 0))) := by
    apply SlowProfile.ext
    intro z q
    rw [inward_known_resonant_residual_apply, mask_apply]
    by_cases hq : q ∈ T
    · have hq' : q.1 ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ q = 0 := hq
      rw [ite_eq_left hq', indicator_of_mem hq]
      have hprincipal : profilePrincipal (inwardProfileOperators (a i) labels.P labels.d Λ)
          (F i 0) = 0 := by rw [hF₀]; exact (p i).profilePrincipal_F0_eq_zero
      rw [inward_residual_axialPotentialUpdate_apply_of_angular_resonance labels.P_pos labels.d_pos
        ℓ (F i) (H i) _ (by decide : 2 ≤ 2) hprincipal z hq'.1 hq'.2]
      have h0 : q ≠ 0 := fun he ↦ hq'.1 (congrArg Prod.fst he)
      rw [inward_profileResidualCoeff_two_apply_of_ne_zero labels.P labels.d Λ ℓ (F i) (H i) c (hJoint i) z h0,
        inward_profile_principal_apply, hq'.2, Complex.ofReal_zero, zero_mul, zero_add, hF₀, hF₁]
      change inwardSecondNonjointExpression _ _ _ _ _ (kappaDerivation (a i)
        (radialPotentialCoeff (a i) c ℓ 0 + H i 0)) z q = _
      rw [map_add]
    · have hq' : ¬ (q.1 ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ q = 0) := hq
      rw [ite_eq_right hq', indicator_of_notMem hq]
  obtain ⟨C, hC, hbound⟩ := hs.mask T n j
  exact ⟨C, hC, fun i z ↦ (hEq i).symm ▸ hbound i z⟩

private theorem axial_growth {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    (labels : IncidentLabels N Λ) {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ i, InitialProfile (a i) labels (lam i))
    (F H : ∀ i, ℕ → SlowProfile (a i)) (c : ℕ → ℝ) (ℓ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hF₀ : ∀ i, F i 0 = (p i).F0) (hF₁ : ∀ i, F i 1 = (p i).F1Nonresonant)
    (hJoint : ∀ i (z : profileDomain (a i)) q, q ≠ 0 → H i 0 z q = 0)
    (hQ : ∀ b : ℕ, JetGrowth (fun i ↦ (p i).qIn) (-(b : ℤ))) (b : ℕ) :
    JetGrowth (fun i ↦ inwardAxialPotentialUpdate labels.P labels.d Λ 2
      (F i) (H i) (radialPotentialCoeff (a i) c ℓ) 1) (-(b : ℤ)) := by
  let P := labels.P
  let d := labels.d
  let q := fun i ↦ (p i).qIn
  let f := fun i ↦ (p i).F0
  let v := fun i ↦ (p i).F1Nonresonant
  let D := fun i ↦ inwardProfileOperators (a i) P d Λ
  let Gb := fun i ↦ radialPotentialCoeff (a i) c ℓ
  let R := fun i ↦ profileVelocity (D i) (F i) (H i) (Gb i)
  let W := fun i ↦ nonresonantModes P d Λ (2 * (D i).fast (v i) + 2 * (D i).slow (f i))
  have hf (l : ℕ) : JetGrowth f (-(l : ℤ)) := by
    simpa only [f, InitialProfile.F0_eq] using (hQ l).primitive d
  have hv := first_nonresonant_growth p ha hf hQ
  have hw : JetGrowth W 0 := by
    have h := (((hv 0).fast d).two_mul.add (hf 0).slow.two_mul).mask
      {m | latticeInwardSymbol P d Λ m ≠ 0}
    have hEq : (fun i ↦ mask {m | latticeInwardSymbol P d Λ m ≠ 0}
        (2 * (D i).fast (v i) + 2 * (D i).slow (f i))) = W := by
      funext i
      apply SlowProfile.ext
      intro z m
      change _ = nonresonantModes P d Λ (2 * (D i).fast (v i) + 2 * (D i).slow (f i)) z m
      rw [nonresonantModes_apply, mask_apply]
    rw [← hEq]
    change JetGrowth (fun i ↦ mask {m | latticeInwardSymbol P d Λ m ≠ 0}
      (2 * fastAxialDerivation d ((p i).F1Nonresonant) + 2 * kappaDerivation (a i) (f i))) 0
    simpa only [Int.natCast_zero, neg_zero] using h
  have hV (i : ι) : nonresonantModes P d Λ (v i) = v i := by
    apply SlowProfile.ext
    intro z m
    rw [nonresonantModes_apply]
    by_cases hm : latticeInwardSymbol P d Λ m = 0
    · rw [indicator_of_notMem (show m ∉ {l | latticeInwardSymbol P d Λ l ≠ 0} from
        fun he ↦ he hm)]
      exact ((p i).F1Nonresonant_apply_of_resonant z hm).symm
    · exact indicator_of_mem hm _
  have hW (i : ι) : nonresonantModes P d Λ (R i 2) = W i := by
    have hGb (z : profileDomain (a i)) m (hm : m ≠ 0) : Gb i 0 z m = 0 := by
      simp only [Gb, radialPotentialCoeff_apply, latticeDelta, ite_eq_right hm, mul_zero]
    dsimp only [R]
    rw [inward_nonresonant_velocity_eq (F i) (H i) (Gb i) (by decide : 2 ≤ 2)
      (hJoint i) hGb]
    change nonresonantModes P d Λ (2 * (D i).fast (nonresonantModes P d Λ (F i 1)) +
      2 * kappaDerivation (a i) (F i 0)) = W i
    rw [hF₀, hF₁, hV]
    rfl
  have hR₁ (i : ι) : R i 1 = q i := by
    dsimp only [R]
    rw [profileVelocity_one, hF₀]
    exact (p i).two_mul_fastAxialDerivation_F0
  have hT₀ (i : ι) : truncateProfile 2 (R i) 0 = 0 := by
    simp [truncateProfile, R, profileVelocity]
  obtain ⟨h₂, h₃⟩ := JetGrowth.quadratic_cubic ha hQ b
  have hCouple := JetGrowth.first_coupling ha b (hQ (b + 2)) hw
  have hCubic : JetGrowth (fun i ↦ (-( (1 / 3 : ℚ) • (kappa (a i) * q i) ^ 3))) (-(b : ℤ)) := by
    simpa only [neg_smul] using h₃.rat_smul (-(1 / 3))
  have hSource := (((h₂.rat_smul (1 / 2)).slow.add
    ((hCubic.add hCouple).fast d)).add
      ((hf b).laplacian P d Λ |>.rat_smul (1 / 2))).mask meanOscillationModes
  have hAx := ((hSource.sub (hf b).slow.two_mul).mask meanOscillationModes).primitive d
  have hkeep := (hv b).mask meanOscillationModesᶜ
  apply (hkeep.add hAx).of_le zero_le_one 0 0
  intro i n j z
  rw [Nat.add_zero, Nat.add_zero, one_mul]
  apply le_of_eq
  congr 1
  change inwardAxialPotentialUpdate P d Λ 2 (F i) (H i) (Gb i) 1 = _
  unfold inwardAxialPotentialUpdate
  rw [show 2 - 1 = 1 by decide, Function.update_self, show 2 - 2 = 0 by decide, hF₀, hF₁]
  change mask meanOscillationModesᶜ (v i) +
      axialMeanPotential P d Λ 2 (R i) (nonresonantModes P d Λ (R i 2)) (f i) = _
  rw [hW]
  congr 1
  apply SlowProfile.ext
  intro z m
  rw [axial_mean_potential_apply, radialPrimitive_apply, latticeRadialPrimitive, mask_apply]
  by_cases hm : m ∈ meanOscillationModes
  · rw [indicator_of_mem hm, meanOscillation, latticeRadialPrimitive, mean_oscillation_rhs_apply_of_mem hm]
    have hs := axial_mean_velocity_source_apply (P := P) (d := d) (Λ := Λ) 2 (R i) (W i) (f i) z hm
    dsimp only at hs
    have h1 : truncateProfile 2 (R i) 1 = q i := hR₁ i
    have h2 : truncateProfile 2 (R i) 2 = 0 := by simp [truncateProfile]
    rw [logCoeff_two _ _ (hT₀ i), logCoeff_three _ _ (hT₀ i), h1, h2,
      mul_zero, zero_sub, ← Algebra.smul_def, ← Algebra.smul_def, hR₁] at hs
    congr 1
    rw [hs, profile_sub_apply, two_mul_apply', mask_apply, indicator_of_mem hm, SlowProfile.add_apply, SlowProfile.add_apply,
      map_add, SlowProfile.add_apply, rat_smul_apply]
    simp only [q, inwardProfileOperators, Derivation.coeFn_coe]
    ring
  · rw [indicator_of_notMem hm, mean_oscillation_apply_of_notMem _ _ _ hm, zero_div]


/-- The actual axial update at order two is uniformly bounded in every fixed
jet. Both the heat and radial potentials drop out before transport. -/
theorem exists_uniform_jetSeminorm_inwardAxialPotentialUpdate_two
    {ι : Type*} {a : ι → ℝ} {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {lam : ι → ℝ × ℝ → ℝ} (p : ∀ i, InitialProfile (a i) labels (lam i))
    (F H : ∀ i, ℕ → SlowProfile (a i)) (c : ℕ → ℝ) (ℓ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hF₀ : ∀ i, F i 0 = (p i).F0) (hF₁ : ∀ i, F i 1 = (p i).F1Nonresonant)
    (hJoint : ∀ i (z : profileDomain (a i)) q, q ≠ 0 → H i 0 z q = 0)
    (hQ : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (b n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (inwardAxialPotentialUpdate labels.P labels.d Λ 2 (F i) (H i)
        (radialPotentialCoeff (a i) c ℓ) 1).jetSeminorm n j z ≤
      C * (1 + |z.val.1|) ^ (-(b : ℤ)) :=
  axial_growth labels p F H c ℓ ha hF₀ hF₁ hJoint hQ b n j

private theorem slowWeight_univ (b c : ℕ) (z : ProfilePoint) :
    profileSlowWeight univ b c z = (1 + |z.1|) ^ b := by
  rw [profileSlowWeight, Metric.infDist_zero_of_mem (mem_univ z.2), add_zero, one_pow, mul_one]

private theorem weighted_le_of_growth {ι : Type*} {a : ι → ℝ} {u : ∀ i, SlowProfile (a i)}
    (b n j : ℕ) (h : JetGrowth u (-(b : ℤ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)) c,
      profileSlowWeight univ b c z * (u i).jetSeminorm n j z ≤ C := by
  obtain ⟨C, hC, h⟩ := h n j
  refine ⟨C, hC, fun i z c ↦ ?_⟩
  rw [slowWeight_univ]
  have hbase : 0 < 1 + |z.val.1| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h i z) (pow_nonneg hbase.le _)).trans_eq ?_
  rw [zpow_neg, zpow_natCast, mul_left_comm, mul_inv_cancel₀ (pow_pos hbase _).ne', mul_one]

private theorem rapid_univ_of_jetGrowth {ι : Type*} {a : ι → ℝ} {u : ∀ i, SlowProfile (a i)}
    (h : ∀ b : ℕ, JetGrowth u (-(b : ℤ))) (i : ι) :
    RapidProfile (a i) univ (u i).representative := by
  refine ⟨(u i).locallyRapid_representative.contDiffOn, ?_⟩
  intro n j b c
  obtain ⟨C, _, hC⟩ := weighted_le_of_growth b n j (h b)
  refine ⟨C, fun z hz q ↦ ?_⟩
  let y : profileDomain (a i) := ⟨z, hz⟩
  rw [mul_right_comm]
  have hterm := ((u i).summable_jetSeminorm n j y).le_tsum q (fun m _ ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right hterm
    (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans (by
    change (u i).jetSeminorm n j y * profileSlowWeight univ b c z ≤ C
    rw [mul_comm]
    exact hC i y c)

private theorem incidentLineSolution_congr_on_slab {N Λ : ℕ} (A : IncidentLabels N Λ)
    (k : AngularIndex N) {a φ : ℝ} {lam : ℝ × ℝ → ℝ}
    {f g : ProfilePoint → WaveLattice → ℂ} (he : EqOn f g (profileDomain a)) :
    EqOn (A.incidentLineSolution k a φ lam f) (A.incidentLineSolution k a φ lam g)
      (profileDomain a) := by
  intro z hz
  rw [A.incidentLineSolution_eq_covered k, A.incidentLineSolution_eq_covered k]
  unfold coveredLineCoefficients
  refine congrArg (lineWaveCoefficients (A.primitiveGenerator k)) (funext fun θ ↦ ?_)
  apply congrArg Complex.ofReal
  simp only [IncidentLabels.incidentLineWave, forcedBurgWave, forcedBurgCharacteristic, dampedIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1] at ht
  have hslow (x : ℝ × (ℝ × ℝ) × ℝ) (hx : a ≤ x.1) :
      lineForcing (A.primitiveGenerator k) (A.primitiveMultiplicity k) φ
        (A.incidentLineSource k f) x =
      lineForcing (A.primitiveGenerator k) (A.primitiveMultiplicity k) φ
        (A.incidentLineSource k g) x := by
    unfold lineForcing IncidentLabels.incidentLineSource
    rw [he (show (x.1, x.2.1) ∈ profileDomain a from ⟨hx, mem_univ _⟩)]
  let ell := burgCharacteristicLabel (angularDamping N Λ k) (angularTemporal N k)
    (incidentVelocity N Λ k) (incidentAmplitude N Λ lam)
    (z.1, z.2, (A.primitiveMultiplicity k : ℝ) * θ + φ)
  exact congrArg (fun v ↦ Real.exp (-angularDamping N Λ k * (z.1 - t)) *
      (burgJacobian (angularDamping N Λ k) (angularTemporal N k)
        (incidentAmplitude N Λ lam ell.1) ell.2 t * v))
    (hslow (burgCharacteristic (angularDamping N Λ k) (angularTemporal N k)
      (incidentAmplitude N Λ lam ell.1) (incidentVelocity N Λ k) ell.1 ell.2 t) ht.1)

private theorem uniform_transport_velocity {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1) (ha₀ : ∀ i, 0 ≤ a i)
    (hlam : ∀ i, ContDiff ℝ ∞ (lam i)) (hcompact : ∀ i, HasCompactSupport (lam i))
    (B : ℕ → ℝ)
    (hAmp : ∀ i k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam i)) y‖ ≤ B k)
    (hquarter : ∀ i (k : AngularIndex N), ∀ t ∈ Ici (a i), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam i) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (R : ∀ i, SlowProfile (a i)) (hR : ∀ i, RapidProfile (a i) univ (R i).representative)
    (hb : ∀ b : ℕ, JetGrowth R (-(b : ℤ))) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)), z.val.1 ≤ 2 →
      (IncidentLabels.incidentTransportVelocity hN hΛ (hlam i) (hcompact i) (hquarter i)
        (ha₀ i) (hR i)).jetSeminorm n j z ≤ C := by
  let A := incidentLabels hN hΛ
  let U := fun i ↦ IncidentLabels.incidentTransportVelocity hN hΛ (hlam i) (hcompact i)
    (hquarter i) (ha₀ i) (hR i)
  have hΛ₀ : 0 < Λ := (by decide : 0 < 4).trans_le hΛ
  have hneg (b : ℕ) : JetGrowth (fun i ↦ -R i) (-(b : ℤ)) := by
    simpa only [neg_smul, one_smul] using (hb b).rat_smul (-1)
  choose C hC hCi using fun b n j : ℕ ↦ weighted_le_of_growth b n j (hneg b)
  let M (k b _ : ℕ) := ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1), C b r s
  have hM (n j b : ℕ) : C b n j ≤ M (n + j) b 0 :=
    (Finset.single_le_sum (fun r _ ↦ hC b n r)
      (Finset.mem_range.mpr (by omega : j < n + j + 1))).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg (fun s _ ↦ hC b r s))
        (Finset.mem_range.mpr (by omega : n < n + j + 1)))
  obtain ⟨K, hK, hline⟩ := A.exists_uniform_weighted_jet_seminorm_incidentLineSolution_le hN hΛ₀ B M
  have hLineBound (i : ι) (k : AngularIndex N) :=
    hline (-R i) k (angularOffset N k) (ha i) (zero_lt_one : (0 : ℝ) < 1)
      (hlam i) (hAmp i) (hquarter i k) (S := univ)
      (fun r s b c z ↦ (hCi b r s i z c).trans (by
        simpa only [M, mul_one] using hM r s b))
  let L := fun i k ↦ A.incidentLineSlowProfile k (hLineBound i k).choose
  let Dm := fun q : WaveLattice ↦ (planarNormSq (latticeVelocity Λ q.1) : ℂ)
  have hDm (q : WaveLattice) : ‖Dm q‖ ≤ ((Λ : ℝ) / 2) ^ 2 * latticeWeight q ^ 4 := by
    rw [show Dm q = (planarNormSq (latticeVelocity Λ q.1) : ℂ) from rfl, Complex.norm_of_nonneg]
    · exact planar_norm_sq_lattice_velocity_le Λ q
    · unfold planarNormSq
      positivity
  let Rd := fun i ↦ multiplierLinearMap Dm hDm (R i)
  have hRd : JetGrowth Rd 0 := by
    have hR₀ : JetGrowth R 0 := by simpa only [Int.natCast_zero, neg_zero] using hb 0
    exact hR₀.of_le (sq_nonneg _) 0 4 (fun i n j z ↦ by
      simpa only [Nat.add_zero] using jetSeminorm_multiplierLinearMap_le (R i) Dm hDm n j z)
  let hd := fun i ↦ (hR i).mul_lattice_damping Λ
  let V := fun i ↦ A.offIncidentVelocity (ha₀ i) (hd i)
  obtain ⟨Kv, hKv, hv⟩ :=
    IncidentLabels.exists_uniform_weighted_jet_seminorm_off_incident_velocity_le hΛ₀ n j 0 0
  choose C' hC' hRd' using fun k : ℕ ↦ hRd k (j + 8 + 4 * n + 2 * 0)
  let Mv := ∑ k ∈ Finset.range (n + 1), C' k
  have hMv : 0 ≤ Mv := Finset.sum_nonneg fun k _ ↦ hC' k
  have he (i : ι) (k l : ℕ) (z : profileDomain (a i)) :
      (Rd i).jetSeminorm k l z =
        profileJetSeminorm (a i) (fun w q ↦ Dm q * (R i).representative w q) k l z :=
    jetSeminorm_eq_of_representative (Rd i) _ (fun y q ↦ by
      rw [show Rd i = multiplierLinearMap Dm hDm (R i) from rfl, multiplierLinearMap_apply,
        representative_apply]) k l z
  have hvel (i : ι) (z : profileDomain (a i)) (hz : z.val.1 ≤ 2) :
      (V i).jetSeminorm n j z ≤ Kv * Mv := by
    have h := hv A (e := fun _ ↦ 2) (L := fun _ ↦ 1) ha₀ hd hMv (fun _ ↦ le_rfl)
      (fun i k hk z _ ↦ by
        rw [slowWeight_univ, pow_zero, one_mul, mul_one, ← he]
        exact (by simpa only [zpow_zero, mul_one] using hRd' k i z :
          (Rd i).jetSeminorm k (j + 8 + 4 * n + 2 * 0) z ≤ C' k).trans
          (Finset.single_le_sum (fun l _ ↦ hC' l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
      i n le_rfl z hz
    simpa only [slowWeight_univ, pow_zero, one_mul, mul_one] using h
  have hU (i : ι) : U i = V i + ∑ k, L i k := by
    apply SlowProfile.ext
    intro z q
    rw [show U i = _ from rfl, IncidentLabels.incident_transport_velocity_apply,
      add_apply]
    congr 1
    change ∑ k, A.incidentLineSolution k (a i) (angularOffset N k) (lam i)
      (fun w m ↦ -(R i).representative w m) z q = eval z (∑ k, L i k) q
    let φ : RapidSeries →+ ℂ :=
      { toFun := fun r ↦ r q
        map_zero' := RapidSeries.zero_apply q
        map_add' := fun r s ↦ RapidSeries.add_apply r s q }
    change _ = φ (eval z (∑ k, L i k))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _ = eval z (L i k) q
    rw [eval_apply, show L i k = _ from rfl, A.incidentLineSlowProfile_apply]
    have hEq : EqOn (fun w m ↦ -(R i).representative w m) (-R i).representative
        (profileDomain (a i)) := by
      intro w hw
      funext m
      change -(R i).representative w m = (-R i).representative w m
      rw [(R i).representative_apply ⟨w, hw⟩, (-R i).representative_apply ⟨w, hw⟩]
      rfl
    exact congrFun (incidentLineSolution_congr_on_slab A k hEq z.property) q
  refine ⟨Kv * Mv + ∑ _k : AngularIndex N, K n j 0 0 * ((Λ : ℝ) ^ 2 * 1),
    add_nonneg (mul_nonneg hKv hMv) (Finset.sum_nonneg (fun _ _ ↦
      mul_nonneg (hK n j 0 0) (by positivity))), fun i z hz ↦ ?_⟩
  change (U i).jetSeminorm n j z ≤ _
  rw [hU]
  refine (jetSeminorm_add_le _ _ n j z).trans (add_le_add (hvel i z hz) ?_)
  refine (jetSeminorm_sum_le Finset.univ (L i) n j z).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  simpa only [slowWeight_univ, pow_zero, one_mul] using (hLineBound i k).choose_spec n j 0 0 z

/-- The actual order-two successor gives a common bound for every fixed jet of
the complete first inward potential on the closed initial slab. The input is
the incident wave and the first heat time derivative, together with the quarter
strip and the common amplitude regularity. The axial and angular resonant
components use the existing zero-data formulas. -/
theorem exists_uniform_jetSeminorm_inward_first_order
    {ι : Type*} {a : ι → ℝ} {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {lam : ι → ℝ × ℝ → ℝ} (p : ∀ i, InitialProfile (a i) (incidentLabels hN hΛ) (lam i))
    (F H : ∀ i, ℕ → SlowProfile (a i)) (c : ℕ → ℝ) (ℓ : ℝ)
    (ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1)
    (hlam : ∀ i, ContDiff ℝ ∞ (lam i)) (hcompact : ∀ i, HasCompactSupport (lam i))
    (B : ℕ → ℝ)
    (hAmp : ∀ i k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam i)) y‖ ≤ B k)
    (hquarter : ∀ i (k : AngularIndex N), ∀ t ∈ Ici (a i), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam i) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (hF₀ : ∀ i, F i 0 = (p i).F0) (hF₁ : ∀ i, F i 1 = (p i).F1Nonresonant)
    (hJoint : ∀ i (z : profileDomain (a i)) q, q ≠ 0 → H i 0 z q = 0)
    (hQ : ∀ b n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(b : ℤ)))
    (hHeat : ∀ n j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (kappaDerivation (a i) (H i 0)).jetSeminorm n j z ≤ C) :
    let A := incidentLabels hN hΛ
    let Gb := fun i ↦ radialPotentialCoeff (a i) c ℓ
    let Fa := fun i ↦ inwardAxialPotentialUpdate A.P A.d Λ 2 (F i) (H i) (Gb i)
    let R := fun i ↦ inwardResonantKnownResidual A ℓ 2 (F i) (H i) (Gb i)
    ∃ hR : ∀ i, RapidProfile (a i) univ (R i).representative,
      ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)), z.val.1 ≤ 2 →
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam i) (hcompact i)
          (hquarter i) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i).1) (hR i)
        (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fa i) (H i) (Gb i) U
          1).jetSeminorm n j z ≤ C := by
  let A := incidentLabels hN hΛ
  let Gb := fun i ↦ radialPotentialCoeff (a i) c ℓ
  let Fa := fun i ↦ inwardAxialPotentialUpdate A.P A.d Λ 2 (F i) (H i) (Gb i)
  let R := fun i ↦ inwardResonantKnownResidual A ℓ 2 (F i) (H i) (Gb i)
  let ha₀ (i : ι) : 0 ≤ a i := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i).1
  have hRb (b : ℕ) : JetGrowth R (-(b : ℤ)) := by
    intro n j
    simpa only [R, Gb, inwardResonantKnownResidual_eq_inwardKnownResonantResidual] using
      exists_uniform_jetSeminorm_inwardKnownResonantResidual_two A p F H c ℓ ha₀ hF₀ hF₁
        hJoint hQ hHeat b n j
  let hR := rapid_univ_of_jetGrowth hRb
  refine ⟨hR, fun n j ↦ ?_⟩
  obtain ⟨C, hC, hV⟩ :=
    uniform_transport_velocity hN hΛ ha ha₀ hlam hcompact B hAmp hquarter R hR hRb n (j + 1)
  have hAb : JetGrowth (fun i ↦ Fa i 1) 0 := by
    simpa only [Int.natCast_zero, neg_zero] using axial_growth A p F H c ℓ ha₀ hF₀ hF₁ hJoint hQ 0
  obtain ⟨K, hK, hA⟩ := hAb n j
  refine ⟨K + (A.d : ℝ) / 2 * C, add_nonneg hK (mul_nonneg (by positivity) hC), ?_⟩
  intro i z hz
  let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam i) (hcompact i)
    (hquarter i) (ha₀ i) (hR i)
  change (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 (Fa i) (H i) (Gb i) U
    1).jetSeminorm n j z ≤ _
  rw [inwardResonantSuccessor, inwardPrincipalUpdate_of_ne _ _ _ _ _ _ (by decide : 1 ≠ 2),
    inwardResonantPotentialUpdate, show 2 - 1 = 1 by decide, Function.update_self]
  refine (jetSeminorm_add_le _ _ n j z).trans (add_le_add ?_ ?_)
  · simpa only [zpow_zero, mul_one] using hA i z
  · exact (jetSeminorm_radialPrimitive_le A.d _ n j z).trans
      (mul_le_mul_of_nonneg_left (hV i z hz) (by positivity))

private theorem kappaDerivation_zeroMode_jet_eq
    (f : ProfilePoint → ℂ) (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (n j : ℕ) (z : profileDomain a) :
    (kappaDerivation a (zeroMode f hf)).jetSeminorm n j z =
      ‖iteratedFDerivWithin ℝ n
        (fun w : ProfilePoint ↦ fderivWithin ℝ f (profileDomain a) w (1, 0, 0))
        (profileDomain a) z‖ := by
  rw [kappaDerivation]
  rw [jetSeminorm_eq_of_representative _
    (fun w q ↦ fderivWithin ℝ f (profileDomain a) w (1, 0, 0) * latticeDelta q)
    (fun y q ↦ (directionalDerivation_zeroMode_apply (1, 0, 0) f hf y q).symm)]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hw : latticeWeight (0 : WaveLattice) = 1 := by norm_num [latticeWeight, quadHeight]
    simp only [hw, latticeDelta, ite_true, mul_one, one_pow, one_mul]
  · intro q hq
    simp only [latticeDelta, ite_eq_right hq, mul_zero]
    change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

/-- Positive time jets from the first inward spherical heat estimate control
the time derivative of the actual tapered chart potential in every joint
slow jet seminorm. The order-zero spherical heat bound is unnecessary. The
input rotation estimates are the positive-time-order, time-weight-zero
part of the first inward heat bounds. -/
theorem exists_uniform_jetSeminorm_kappaDerivation_first_heat_chart
    (B : ℕ → ℕ → ℝ) (hB : ∀ n m, 0 ≤ B n m) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type*} {a J D : ι → ℝ} (p : ι → UnitSphere)
        (hD : ∀ i, 1 ≤ D i) (hJ : ∀ i, 12 * D i ≤ J i)
        (u : ι → ℝ → UnitSphere → ℝ) (G : ι → ℝ × Space → ℝ)
        (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (Ici (a i) ×ˢ (univ : Set Space)))
        (_ : ∀ i t, a i ≤ t → ∀ x : UnitSphere, G i (t, x) = u i t x)
        (_ : ∀ i n m (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ t ≥ a i, ∀ x : UnitSphere,
          |scaledSphereWord (J i) w (fun y ↦ iteratedDerivWithin (m + 1)
            (fun s ↦ u i s y) (Ici (a i)) t) x| ≤ B n m),
        let f := fun i ↦ inwardChartSlowPotential (p i) (J i) (B := 5 * D i) (C := 6 * D i)
          (by have := hD i; positivity) (by linarith [hD i]) (fun q ↦ (G i q : ℂ))
        let hf := fun i ↦ contDiffOn_inwardChartSlowPotential (p i)
          (by have := hD i; positivity : 0 < 5 * D i) (by linarith [hD i] : 5 * D i < 6 * D i)
          (by linarith [hD i, hJ i] : 6 * D i < J i)
          (Complex.ofRealCLM.contDiff.comp_contDiffOn (hG i))
        ∀ i (z : profileDomain (a i)),
          (kappaDerivation (a i) (zeroMode (f i) (hf i))).jetSeminorm n j z ≤ C := by
  choose K hK hBound using exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardChartSlowPotential_le
  let M := ∑ k ∈ Finset.range (n + 1), K k * B k (n - k)
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hK k) (hB k _)
  refine ⟨(2 : ℝ) ^ n * M, mul_nonneg (pow_nonneg (by norm_num) _) hM, ?_⟩
  intro ι a J D p hD hJ u G hG he hheat
  dsimp only
  intro i z
  let f := inwardChartSlowPotential (p i) (J i) (B := 5 * D i) (C := 6 * D i)
    (by have := hD i; positivity) (by linarith [hD i]) (fun q ↦ (G i q : ℂ))
  let g := fun w : ProfilePoint ↦ fderivWithin ℝ f (profileDomain (a i)) w (1, 0, 0)
  have hf : ContDiffOn ℝ ∞ f (profileDomain (a i)) :=
    contDiffOn_inwardChartSlowPotential (p i) (by have := hD i; positivity)
      (by linarith [hD i]) (by linarith [hD i, hJ i])
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hG i))
  change (kappaDerivation (a i) (zeroMode f hf)).jetSeminorm n j z ≤ _
  rw [kappaDerivation_zeroMode_jet_eq f hf n j z]
  change ‖iteratedFDerivWithin ℝ n g (profileDomain (a i)) z‖ ≤ _
  have hg : ContDiffOn ℝ ∞ g (profileDomain (a i)) :=
    (hf.fderivWithin (uniqueDiffOn_profile_domain _) (by simp)).clm_apply contDiffOn_const
  let t := z.val.1
  let y := z.val.2
  have htz : a i ≤ t := z.property.1
  change ‖iteratedFDerivWithin ℝ n g (profileDomain (a i)) (t, y)‖ ≤ _
  apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ htz (mem_univ y) n hg hM
  intro m k hmk
  have hline (x : ℝ × ℝ) : EqOn (fun s ↦ g (s, x))
      (derivWithin (fun s ↦ f (s, x)) (Ici (a i))) (Ici (a i)) := by
    intro s hs
    have hd := ((hf.differentiableOn (by simp)) (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ (r, x)) (1, 0, 0) (Ici (a i)) s :=
      (hasDerivAt_id' s).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have hmap : MapsTo (fun r : ℝ ↦ (r, x)) (Ici (a i)) (profileDomain (a i)) :=
      fun _ hr ↦ ⟨hr, mem_univ x⟩
    exact ((hd.comp_hasDerivWithinAt s hlin hmap).derivWithin
      (uniqueDiffOn_Ici _ s hs)).symm
  have hjet (x : ℝ × ℝ) :
      iteratedDerivWithin m (fun s ↦ g (s, x)) (Ici (a i)) t =
        iteratedDerivWithin (m + 1) (fun s ↦ f (s, x)) (Ici (a i)) t := by
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr (hline x) htz
  simp only [hjet]
  have hsup : scaledSphereWordSup (J i) k (fun x ↦ iteratedDerivWithin (m + 1)
      (fun s ↦ u i s x) (Ici (a i)) t) (sphereNormalize (frameChart (p i) (J i) y)) ≤ B k m := by
    apply csSup_le
    · exact ⟨_, [], Nat.zero_le _, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hheat i k m w hw t htz _
  refine (hBound k (p i) (hD i) (hJ i) (hG i) (he i) (m + 1) t htz y).trans ?_
  apply (mul_le_mul_of_nonneg_left hsup (hK k)).trans
  rw [show m = n - k by omega]
  exact Finset.single_le_sum (fun r _ ↦ mul_nonneg (hK r) (hB r _))
    (Finset.mem_range.mpr (by omega))

open MeasureTheory in
/-- The physical first inward heat solution supplies uniform jet bounds for
its chart time derivative. The constants precede the small parameter, chart
geometry, and physical data. The initial extension and the ambient chart
extension describe the same trace-adjusted spherical solution. -/
theorem exists_inward_first_heat_chart_derivative_bounds {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∃ C : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ C n j) ∧
      ∀ {ε J d c : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d → 1 ≤ c →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        d ≤ D → 120 * D ≤ D₁ → D₁ ≤ J → a₀ ≤ a →
        ∀ {n : ℕ}, 0 < n →
          ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
            AngularPacketGeometry (D / J) (d / J) p S →
              ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam F : Space → ℝ},
                ContDiff ℝ ∞ lam → ContDiff ℝ ∞ F →
                (∀ x, lam x ∈ Icc 0 1) →
                (∀ x, (∀ i, ∀ q ∈ S i, d / 10 ≤ dist x (J • (q : Space))) → lam x = 0) →
                (∀ i, (∫ x : PhysicalSphere J in
                  angularCell (fun k => sphereDilation (zero_lt_one.trans_le hJ) (p k)) i,
                    F (x : Space) ∂physicalSphereProb (zero_lt_one.trans_le hJ)) = 0) →
                (∀ (m : ℕ) (x : Space),
                  ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (d⁻¹) ^ m ∧
                  ‖iteratedFDeriv ℝ m (fun y => c * F y) x‖ ≤ B m * (d⁻¹) ^ m) →
                let f := globalFirstHeatSource N Λ p (fun i ↦ frameChartEnvelope (p i) J D lam) hJ hD
                ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
                  (∀ y : UnitSphere, Uₐ (y : Space) =
                    angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
                  ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
                    (∀ t ≥ a, ∀ y : UnitSphere,
                      G (t, y) = angularHeatAdjusted J D₁ a f (fun z ↦ F (J • z)) Uₐ t y) ∧
                    ∀ k : Fin n, ∀ l j (z : profileDomain a),
                      let v := inwardChartSlowPotential (p k) J (B := 5 * D) (C := 6 * D)
                        (by positivity) (by linarith) (fun q ↦ (G q : ℂ))
                      ∀ hv : ContDiffOn ℝ ∞ v (profileDomain a),
                        (kappaDerivation a (zeroMode v hv)).jetSeminorm l j z ≤ C l j := by
  obtain ⟨a₀, ha₀, ha₀', _, _, _, _, _, _, Cjet, hCjet, hdata⟩ :=
    exists_inward_first_heat_bounds hN hΛ B hB
  choose C hC hchart using fun l j ↦
    exists_uniform_jetSeminorm_kappaDerivation_first_heat_chart
      (fun k m ↦ Cjet k (m + 1) 0) (fun k m ↦ hCjet k (m + 1) 0) l j
  refine ⟨a₀, ha₀, ha₀', C, hC, ?_⟩
  intro ε J d c hε hε₁ hd hc D D₁ a hdD hDD₁ hD₁J ha₀a n hn p S hgeom hJ hD lam F
    hlam hF hrange hfar hmean hphysical f
  obtain ⟨_, _, Uₐ, hUₐ, hinit, _, ⟨G, hG, he⟩, _, _, _, hjet, _⟩ :=
    hdata hε hε₁ hd hc hdD hDD₁ hD₁J ha₀a hn hgeom hJ hD hlam hF hrange hfar hmean hphysical
  refine ⟨Uₐ, hUₐ, hinit, G, hG, he, ?_⟩
  intro k l j z v hv
  have hscale : 12 * D ≤ J := by linarith
  let u := angularHeatAdjusted J D₁ a f (fun z ↦ F (J • z)) Uₐ
  have htime (L m : ℕ) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L)
      (t : ℝ) (ht : a ≤ t) (x : UnitSphere) :
      |scaledSphereWord J w (fun y ↦ iteratedDerivWithin (m + 1) (fun s ↦ u s y)
        (Ici a) t) x| ≤ Cjet L (m + 1) 0 := by
    simpa only [u, Nat.add_one_ne_zero, ite_false, pow_zero, inv_one, mul_one] using
      hjet L (m + 1) 0 w hw t ht x
  exact hchart l j (a := fun _ : Fin n ↦ a) (J := fun _ ↦ J) (D := fun _ ↦ D) p
    (fun _ ↦ hD) (fun _ ↦ hscale) (fun _ ↦ u) (fun _ ↦ G) (fun _ ↦ hG)
    (fun _ ↦ he) (fun _ ↦ htime) k z

end

end NLW
