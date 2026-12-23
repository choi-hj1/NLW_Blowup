module

public import NLW.Angular.InwardScaleProducts
public import NLW.Angular.JetMultipliers
public import NLW.Angular.InwardProfileOperators

import NLW.Angular.JointSource
import Mathlib.Tactic.Positivity

/-! # Unit-scale decay for the nonzero inward logarithmic modes -/

public section

open Finset Set

namespace NLW
namespace SlowProfile

variable {a : ℝ}

/-- The subalgebra of profiles supported at the joint zero lattice label. -/
private def jointZeroAlgebra (a : ℝ) : Subalgebra ℚ (SlowProfile a) where
  carrier := {f | ∀ (z : profileDomain a) q, q ≠ 0 → f z q = 0}
  mul_mem' := by
    intro f g hf hg z q hq
    rw [SlowProfile.mul_apply, latticeConv, tsum_eq_single (0 : WaveLattice)]
    · rw [sub_zero, hg z q hq, mul_zero]
    · intro r hr
      rw [hf z r hr, zero_mul]
  add_mem' := by
    intro f g hf hg z q hq
    rw [SlowProfile.add_apply, hf z q hq, hg z q hq, add_zero]
  algebraMap_mem' := by
    intro r z q hq
    rw [SlowProfile.algebraMap_apply, latticeDelta, ite_eq_right hq, mul_zero]

private theorem kappa_mem_jointZeroAlgebra : kappa a ∈ jointZeroAlgebra a := by
  intro z q hq
  rw [kappa_apply, latticeDelta, ite_eq_right hq, mul_zero]

private theorem mask_eq_zero_of_mem_jointZeroAlgebra (T : Set WaveLattice) (hT : 0 ∉ T)
    {f : SlowProfile a} (hf : f ∈ jointZeroAlgebra a) : mask T f = 0 := by
  apply SlowProfile.ext
  intro z q
  by_cases hq : q ∈ T
  · rw [mask_apply, indicator_of_mem hq, SlowProfile.zero_apply]
    exact hf z q (fun he ↦ hT (he ▸ hq))
  · rw [mask_apply, indicator_of_notMem hq, SlowProfile.zero_apply]

/-- The product in a logarithmic monomial with no fast factor has only the
joint zero label, including after multiplication by the power of `κ`. -/
theorem inward_logMonomial_apply_eq_zero_of_no_fast (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) {l : ℕ} (d : Fin l → ℕ) (c : Fin l → InwardFactor)
    (hnf : ∀ v, c v ≠ .fast)
    (hs : ∀ i b, b ≠ .fast → ∀ (z : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b z q = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q ≠ 0) :
    (kappa a ^ l * ∏ v, inwardVelocityFactor O F H Gb (d v) (c v)) z q = 0 := by
  have hm : kappa a ^ l * ∏ v, inwardVelocityFactor O F H Gb (d v) (c v) ∈
      jointZeroAlgebra a :=
    (jointZeroAlgebra a).mul_mem (pow_mem kappa_mem_jointZeroAlgebra l)
      ((jointZeroAlgebra a).prod_mem fun v _ ↦ hs (d v) (c v) (hnf v))
  exact hm z q hq

/-- A mode mask omitting the joint constant kills the radial logarithmic coefficient. -/
theorem mask_inward_radial_logCoeff_eq_zero (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (Gb : ℕ → SlowProfile a) (u : ℕ)
    (hrad : ∀ i (z : profileDomain a) q, q ≠ 0 → profileVelocity O 0 0 Gb i z q = 0) :
    mask T (logCoeff (kappa a) (profileVelocity O 0 0 Gb) u) = 0 := by
  apply mask_eq_zero_of_mem_jointZeroAlgebra T hT
  unfold logCoeff
  refine (jointZeroAlgebra a).sum_mem fun l _ ↦
    (jointZeroAlgebra a).mul_mem ((jointZeroAlgebra a).algebraMap_mem _) ?_
  rw [cauchyPowCoeff_eq_sum_antidiagonalTuple]
  exact (jointZeroAlgebra a).sum_mem fun d _ ↦ (jointZeroAlgebra a).prod_mem fun v _ ↦
    (jointZeroAlgebra a).mul_mem kappa_mem_jointZeroAlgebra (hrad (d v))

private theorem mask_inward_sector_eq_zero_of_no_fast (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a) (u : ℕ)
    (keep : ∀ l, (Fin l → InwardFactor) → Prop)
    (hkeep : ∀ l c, keep l c → ∀ v, c v ≠ .fast)
    (hs : ∀ i b, b ≠ .fast → ∀ (z : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b z q = 0) :
    mask T (inwardLogSector O (kappa a) F H Gb u keep) = 0 := by
  classical
  apply mask_eq_zero_of_mem_jointZeroAlgebra T hT
  unfold inwardLogSector
  refine (jointZeroAlgebra a).sum_mem fun l _ ↦ ?_
  rw [Algebra.smul_def]
  refine (jointZeroAlgebra a).mul_mem ((jointZeroAlgebra a).algebraMap_mem _)
    ((jointZeroAlgebra a).sum_mem fun d _ ↦ (jointZeroAlgebra a).sum_mem fun c hc ↦ ?_)
  exact fun z q hq ↦ inward_logMonomial_apply_eq_zero_of_no_fast O F H Gb d c
    (hkeep l c (mem_filter.mp hc).2.2) hs z hq

/-- A mode mask omitting the joint constant kills the entire sector with no
fast factor and at least one slow factor. -/
theorem mask_inward_slow_sector_eq_zero (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a) (u : ℕ)
    (hs : ∀ i b, b ≠ .fast → ∀ (z : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b z q = 0) :
    mask T (inwardLogSector O (kappa a) F H Gb u
      (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow)) = 0 :=
  mask_inward_sector_eq_zero_of_no_fast T hT O F H Gb u _ (fun _ _ hc ↦ hc.1) hs

/-- Every nonzero mode of the full inward logarithmic coefficient is the
corresponding mode of the sector containing a fast velocity factor. -/
theorem mask_inward_logCoeff_eq_fast_sector (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a) (u : ℕ)
    (hs : ∀ i b, b ≠ .fast → ∀ (z : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b z q = 0) :
    mask T (logCoeff (kappa a) (profileVelocity O F H Gb) u) =
      mask T (inwardLogSector O (kappa a) F H Gb u (fun _ c ↦ ∃ v, c v = .fast)) := by
  have hrad := mask_inward_radial_logCoeff_eq_zero T hT O Gb u
    (fun i ↦ hs i .radial (by decide))
  have hslow := mask_inward_slow_sector_eq_zero T hT O F H Gb u hs
  have heq := sub_eq_iff_eq_add.mp (inward_logCoeff_sub_radial_eq_sectors O (kappa a) F H Gb u)
  apply SlowProfile.ext
  intro z q
  by_cases hq : q ∈ T
  · have hradq := congrArg (fun f : SlowProfile a ↦ f z q) hrad
    have hslowq := congrArg (fun f : SlowProfile a ↦ f z q) hslow
    simp only [mask_apply, indicator_of_mem hq, SlowProfile.zero_apply] at hradq hslowq
    rw [heq, mask_apply, mask_apply, indicator_of_mem hq, indicator_of_mem hq,
      SlowProfile.add_apply, SlowProfile.add_apply, hradq, hslowq, add_zero, add_zero]
  · rw [mask_apply, mask_apply, indicator_of_notMem hq, indicator_of_notMem hq]

/-- The projected inward logarithmic coefficient has unit-scale decay at every
finite slow jet order. The mask can retain all nonzero labels or a subset. -/
theorem jetSeminorm_mask_inward_logCoeff_le (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a)
    (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hfast : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h))
    (hslow : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hrad : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤
        C * (1 + z.val.1) ^ (i - 2))
    (hs : ∀ i b, b ≠ .fast → ∀ (y : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b y q = 0) :
    (mask T (logCoeff (kappa a) (profileVelocity O F H Gb) u)).jetSeminorm n j z ≤
      inwardLogBudget u n C * (D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hden : 1 ≤ (1 + z.val.1 / D ^ 2) ^ (2 * u + h) :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [mask_inward_logCoeff_eq_fast_sector T hT O F H Gb u hs]
  refine (jetSeminorm_mask_le T _ n j z).trans
    (jetSeminorm_inward_fast_sector_le O F H Gb u n j h z hz hD hC hfast ?_ hrad)
  exact fun i hi k hk ↦ (hslow i hi k hk).trans (div_le_self (by positivity) hden)

private theorem inwardVelocity_slow_apply_eq_zero (P d Λ : ℕ)
    (H Gb : ℕ → SlowProfile a) (i : ℕ) (z : profileDomain a) (q : WaveLattice)
    (hH : ∀ y : profileDomain a, H (i - 2) y q = 0)
    (hGb : ∀ y : profileDomain a, Gb (i - 2) y q = 0) :
    profileVelocity (inwardProfileOperators a P d Λ) 0 H Gb i z q = 0 := by
  have hsum (y : profileDomain a) : (Gb (i - 2) + H (i - 2)) y q = 0 := by
    rw [SlowProfile.add_apply, hGb y, hH y, add_zero]
  have hd := (Gb (i - 2) + H (i - 2)).directionalDerivation_apply_eq_zero
    (1, 0, 0) q hsum z
  simp only [profileVelocity, profilePotential, Pi.zero_apply, map_zero, mul_zero,
    ite_self, zero_add, add_zero, inwardProfileOperators, Derivation.coeFn_coe, kappaDerivation]
  split
  · rw [two_mul, SlowProfile.add_apply, hd, add_zero]
  · exact SlowProfile.zero_apply z q

/-- For the flat inward operators, support at the joint zero mode of the slow
potential and the background implies the same support for their velocity factors. -/
theorem inwardVelocityFactor_apply_eq_zero_of_no_fast (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a)
    (hH : ∀ i (z : profileDomain a) q, q ≠ 0 → H i z q = 0)
    (hGb : ∀ i (z : profileDomain a) q, q ≠ 0 → Gb i z q = 0)
    (i : ℕ) (b : InwardFactor) (hb : b ≠ .fast) (z : profileDomain a)
    (q : WaveLattice) (hq : q ≠ 0) :
    inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb i b z q = 0 := by
  cases b with
  | fast => exact (hb rfl).elim
  | slow =>
    exact inwardVelocity_slow_apply_eq_zero P d Λ H 0 i z q
      (fun y ↦ hH _ y q hq) (fun y ↦ SlowProfile.zero_apply y q)
  | radial =>
    exact inwardVelocity_slow_apply_eq_zero P d Λ 0 Gb i z q
      (fun y ↦ SlowProfile.zero_apply y q) (fun y ↦ hGb _ y q hq)

/-- For the normalized radial background in the inward construction, support
of the slow potential alone implies joint zero support of every nonfast factor. -/
theorem inwardVelocityFactor_apply_eq_zero_of_radialPotential (P d Λ : ℕ)
    (F H : ℕ → SlowProfile a) (c : ℕ → ℝ) (ℓ : ℝ)
    (hH : ∀ i (z : profileDomain a) q, q ≠ 0 → H i z q = 0)
    (i : ℕ) (b : InwardFactor) (hb : b ≠ .fast) (z : profileDomain a)
    (q : WaveLattice) (hq : q ≠ 0) :
    inwardVelocityFactor (inwardProfileOperators a P d Λ) F H (radialPotentialCoeff a c ℓ)
      i b z q = 0 :=
  inwardVelocityFactor_apply_eq_zero_of_no_fast P d Λ F H (radialPotentialCoeff a c ℓ)
    hH (fun j y m hm ↦ by
      rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hm, mul_zero]) i b hb z q hq

/-- Applying `r` slow κ derivatives and `s` fast axial derivatives costs
`r` slow jet orders and `s` lattice weights. -/
theorem jetSeminorm_iterate_kappa_fastAxialDerivation_le (d r s : ℕ) (f : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (((kappaDerivation a)^[r]) (((fastAxialDerivation d)^[s]) f)).jetSeminorm n j z ≤
      |(d : ℝ)⁻¹| ^ s * f.jetSeminorm (n + r) (j + s) z := by
  induction r generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    induction s generalizing j with
    | zero => simp only [Function.iterate_zero_apply, Nat.add_zero, pow_zero, one_mul, le_refl]
    | succ s ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      refine (jetSeminorm_fastAxialDerivation_le d _ n j z).trans ?_
      rw [mul_assoc, show j + (s + 1) = j + 1 + s by omega]
      exact mul_le_mul_of_nonneg_left (ih (j + 1)) (abs_nonneg _)
  | succ r ih =>
    rw [Function.iterate_succ_apply', show n + (r + 1) = n + 1 + r by omega]
    exact (jetSeminorm_kappaDerivation_le _ n j z).trans (ih (n + 1))

/-- The unit-scale bound for the projected coefficient persists after any
fixed number of slow κ and fast axial derivatives, with the corresponding
jet and lattice weight shifts in the factor estimates. -/
theorem jetSeminorm_mask_inward_logCoeff_derivatives_le (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a)
    (u n j h d r s : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hfast : ∀ i < u, ∀ k ≤ n + r,
      (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k (j + s) z ≤
        C * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h))
    (hslow : ∀ i < u, ∀ k ≤ n + r,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k (j + s) z ≤
        C * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hrad : ∀ i < u, ∀ k ≤ n + r,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k (j + s) z ≤
        C * (1 + z.val.1) ^ (i - 2))
    (hs : ∀ i b, b ≠ .fast → ∀ (y : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b y q = 0) :
    (((kappaDerivation a)^[r]) (((fastAxialDerivation d)^[s])
      (mask T (logCoeff (kappa a) (profileVelocity O F H Gb) u)))).jetSeminorm n j z ≤
      |(d : ℝ)⁻¹| ^ s * (inwardLogBudget u (n + r) C *
        (D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h)) :=
  (jetSeminorm_iterate_kappa_fastAxialDerivation_le d r s _ n j z).trans
    (mul_le_mul_of_nonneg_left
      (jetSeminorm_mask_inward_logCoeff_le T hT O F H Gb u (n + r) (j + s) h z hz
        hD hC hfast hslow hrad hs) (pow_nonneg (abs_nonneg _) _))

end SlowProfile
end NLW
