module

public import NLW.Angular.LayerCompactAlgebra
public import NLW.Angular.LayerUniform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.LayerUniformTaylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # Evaluation of finite departure-layer expansions

Finite truncations of the slow profiles of Section 4.2 retain their inward and compact jet bounds
under evaluation and differentiation in the formal variable. The coefficient bounds in
`LayerCompactExpansion` apply to both profile sequences.
-/

public section

open scoped BigOperators

namespace NLW

open SlowProfile

noncomputable section

variable {a₀ : ℝ}

/-- Scale all Fourier coefficients of a slow profile by a real constant. -/
@[expose] def layerProfileScale (c : ℝ) (u : SlowProfile a₀) : SlowProfile a₀ :=
  SlowProfile.ell a₀ c * u

/-- Real scaling acts coefficientwise at every slow point. -/
@[simp] theorem layerProfileScale_apply (c : ℝ) (u : SlowProfile a₀)
    (x : profileDomain a₀) (q : WaveLattice) :
    layerProfileScale c u x q = (c : ℂ) * u x q :=
  SlowProfile.zeroMode_mul_apply _ _ _ _ _

/-- Real scaling multiplies each weighted slow jet seminorm by the absolute scalar. -/
theorem jetSeminorm_layerProfileScale (c : ℝ) (u : SlowProfile a₀) (n k : ℕ)
    (x : profileDomain a₀) :
    (layerProfileScale c u).jetSeminorm n k x = |c| * u.jetSeminorm n k x := by
  unfold SlowProfile.jetSeminorm profileJetSeminorm
  rw [← (u.summable_jetSeminorm n k x).tsum_mul_left]
  apply tsum_congr
  intro q
  rw [(layerProfileScale c u).iteratedFDerivWithin_representative_eq
    (fun y m ↦ (c : ℂ) * u.representative y m)
    (fun y m ↦ by rw [layerProfileScale_apply, representative_apply])]
  change latticeWeight q ^ k *
    ‖iteratedFDerivWithin ℝ n ((c : ℂ) • (fun y ↦ u.representative y q))
      (profileDomain a₀) x‖ = _
  rw [iteratedFDerivWithin_const_smul_apply
    ((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt x.property |>.of_le (by simp))
    (uniqueDiffOn_profile_domain a₀) x.property, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_left_comm]

private theorem slowProfile_sum_apply {κ : Type} (s : Finset κ) (u : κ → SlowProfile a₀)
    (x : profileDomain a₀) (q : WaveLattice) :
    (∑ j ∈ s, u j) x q = ∑ j ∈ s, u j x q := by
  let e : SlowProfile a₀ →+ ℂ :=
    { toFun := fun v ↦ v x q, map_zero' := SlowProfile.zero_apply _ _,
      map_add' := fun _ _ ↦ SlowProfile.add_apply _ _ _ _ }
  exact map_sum e u s

/-- The degree-N profile truncation, with d formal derivatives taken
before evaluation at z. Taking d = 0 gives the ordinary truncation. -/
@[expose] def layerProfileTruncation (N : ℕ) (u : ℕ → SlowProfile a₀) (d : ℕ)
    (z : ℝ) : SlowProfile a₀ :=
  ∑ j ∈ Finset.range (N + 1), layerProfileScale ((j.descFactorial d : ℝ) * z ^ (j - d)) (u j)

/-- The truncation evaluates to the usual falling-factorial formula on each Fourier mode. -/
theorem layerProfileTruncation_apply (N : ℕ) (u : ℕ → SlowProfile a₀) (d : ℕ)
    (z : ℝ) (x : profileDomain a₀) (q : WaveLattice) :
    layerProfileTruncation N u d z x q =
      ∑ j ∈ Finset.range (N + 1), (((j.descFactorial d : ℝ) * z ^ (j - d) : ℝ) : ℂ) * u j x q := by
  simp only [layerProfileTruncation, slowProfile_sum_apply, layerProfileScale_apply]

/-- At derivative order zero, the truncation is the sum of the original monomials. -/
theorem layerProfileTruncation_zero_order (N : ℕ) (u : ℕ → SlowProfile a₀) (z : ℝ) :
    layerProfileTruncation N u 0 z =
      ∑ j ∈ Finset.range (N + 1), layerProfileScale (z ^ j) (u j) := by
  simp only [layerProfileTruncation, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]

/-- One real derivative in the formal variable advances the derivative order,
at every slow point and Fourier mode. -/
theorem hasDerivAt_layerProfileTruncation (N : ℕ) (u : ℕ → SlowProfile a₀) (d : ℕ)
    (z : ℝ) (x : profileDomain a₀) (q : WaveLattice) :
    HasDerivAt (fun t ↦ layerProfileTruncation N u d t x q)
      (layerProfileTruncation N u (d + 1) z x q) z := by
  simp only [layerProfileTruncation_apply]
  apply HasDerivAt.fun_sum
  intro j _
  have hp := ((hasDerivAt_pow (j - d) z).const_mul (j.descFactorial d : ℝ)).smul_const (u j x q)
  simpa only [Complex.real_smul, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.sub_sub, mul_left_comm, mul_assoc] using hp

/-- Formal differentiation agrees with the iterated real derivative of each Fourier mode. -/
theorem iteratedDeriv_layerProfileTruncation (N : ℕ) (u : ℕ → SlowProfile a₀) (d : ℕ)
    (z : ℝ) (x : profileDomain a₀) (q : WaveLattice) :
    iteratedDeriv d (fun t ↦ layerProfileTruncation N u 0 t x q) z =
      layerProfileTruncation N u d z x q := by
  induction d generalizing z with
  | zero => rw [iteratedDeriv_zero]
  | succ d ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_layerProfileTruncation N u d z x q).deriv

variable {ι : Type} {a : ι → ℝ} {w : ι → ProfilePoint → ℝ} {R : ℝ}
variable {u : ℕ → ∀ i, SlowProfile (a i)}

private theorem layerProfileSum_bounds {β : Type} (s : Finset ℕ) (c : β → ℕ → ℝ)
    (D : ℕ → ℝ) (hc : ∀ b j, j ∈ s → |c b j| ≤ D j)
    (hD : ∀ j ∈ s, 0 ≤ D j)
    (hu : ∀ j ∈ s, LayerUniformBound a w (u j))
    (huc : ∀ j ∈ s, LayerCompactBound a R (u j))
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound (fun b : β × ι ↦ a b.2) (fun b ↦ w b.2)
        (fun b ↦ ∑ j ∈ s, layerProfileScale (c b.1 j) (u j b.2)) ∧
    LayerCompactBound (fun b : β × ι ↦ a b.2) R
        (fun b ↦ ∑ j ∈ s, layerProfileScale (c b.1 j) (u j b.2)) := by
  have hle (j : ℕ) (hj : j ∈ s) (b : β × ι) (n k : ℕ) (x : profileDomain (a b.2)) :
      (layerProfileScale (c b.1 j) (u j b.2)).jetSeminorm n k x ≤
        D j * (u j b.2).jetSeminorm n k x := by
    rw [jetSeminorm_layerProfileScale]
    exact mul_le_mul_of_nonneg_right (hc b.1 j hj) (jetSeminorm_nonneg _ _ _ _)
  have hLift j (hj : j ∈ s) :
      LayerUniformBound (fun b : β × ι ↦ a b.2) (fun b ↦ w b.2) (fun b ↦ u j b.2) := by
    intro n k
    obtain ⟨C, hC, p, h⟩ := hu j hj n k
    exact ⟨C, hC, p, fun b ↦ h b.2⟩
  have hLiftC j (hj : j ∈ s) :
      LayerCompactBound (fun b : β × ι ↦ a b.2) R (fun b ↦ u j b.2) := by
    intro n k
    obtain ⟨C, hC, h⟩ := huc j hj n k
    exact ⟨C, hC, fun b ↦ h b.2⟩
  constructor
  · refine LayerUniformBound.sum s (fun j hj ↦ ?_) (fun b ↦ hw b.2)
    exact (hLift j hj).of_jetSeminorm_le id id (fun _ _ ↦ D j) (fun _ _ ↦ hD j hj)
      (fun n k b x _ ↦ hle j hj b n k x)
  · refine LayerCompactBound.sum s (fun j hj ↦ ?_)
    exact (hLiftC j hj).of_jetSeminorm_le id id (fun _ _ ↦ D j) (fun _ _ ↦ hD j hj)
      (fun n k b x _ ↦ hle j hj b n k x)

private theorem abs_descFactorial_mul_pow_le (j d p : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |(j.descFactorial d : ℝ) * z ^ p| ≤ (j.descFactorial d : ℝ) := by
  have hj : 0 ≤ (j.descFactorial d : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg (mul_nonneg hj (pow_nonneg hz.1 _))]
  exact mul_le_of_le_one_right hj (pow_le_one₀ hz.1 hz.2)

/-- Each formal derivative of the truncation has inward and compact jet bounds
uniformly in the original family and in 0 ≤ z ≤ 1, hence in 0 ≤ z ≤ ε ≤ 1. -/
theorem layerProfileTruncation_uniform_bounds (N d : ℕ)
    (hu : ∀ j ≤ N, LayerUniformBound a w (u j))
    (huc : ∀ j ≤ N, LayerCompactBound a R (u j))
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound (fun b : Set.Icc (0 : ℝ) 1 × ι ↦ a b.2) (fun b ↦ w b.2)
        (fun b ↦ layerProfileTruncation N (fun j ↦ u j b.2) d b.1) ∧
    LayerCompactBound (fun b : Set.Icc (0 : ℝ) 1 × ι ↦ a b.2) R
        (fun b ↦ layerProfileTruncation N (fun j ↦ u j b.2) d b.1) :=
  layerProfileSum_bounds (Finset.range (N + 1))
    (fun z : Set.Icc (0 : ℝ) 1 ↦ fun j ↦ (j.descFactorial d : ℝ) * (z : ℝ) ^ (j - d))
    (fun j ↦ (j.descFactorial d : ℝ))
    (fun z j _ ↦ abs_descFactorial_mul_pow_le j d _ z.property)
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun j hj ↦ hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (fun j hj ↦ huc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hw

/-- The truncation difference factors as the first possible power of the formal
variable times a polynomial supported in the omitted degrees. -/
theorem layerProfileTruncation_sub_eq (u : ℕ → SlowProfile a₀)
    {m N : ℕ} (hm : m ≤ N) (d : ℕ) (z : ℝ) :
    layerProfileTruncation N u d z - layerProfileTruncation m u d z =
      layerProfileScale (z ^ (m + 1 - d))
        (∑ j ∈ Finset.range (N + 1) \ Finset.range (m + 1),
          layerProfileScale ((j.descFactorial d : ℝ) * z ^ (j - d - (m + 1 - d))) (u j)) := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ hm)
  unfold layerProfileTruncation
  rw [← Finset.sum_sdiff hsub (f := fun j ↦
    layerProfileScale ((j.descFactorial d : ℝ) * z ^ (j - d)) (u j)), add_sub_cancel_right]
  ext x q
  simp only [layerProfileScale_apply, slowProfile_sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : m + 1 ≤ j := Nat.le_of_not_gt (fun h ↦
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h))
  have he : m + 1 - d + (j - d - (m + 1 - d)) = j - d := by omega
  have hp : z ^ (j - d) = z ^ (m + 1 - d) * z ^ (j - d - (m + 1 - d)) :=
    (congrArg (fun l : ℕ ↦ z ^ l) he.symm).trans (pow_add _ _ _)
  rw [hp]
  push_cast
  ring

/-- The order-N and order-m truncations of a single coefficient sequence
differ by at most ε^(m+1-d) times fixed inward and compact envelopes after
d formal derivatives. The constants are independent of the family index,
the slow point, and 0 ≤ z ≤ ε ≤ 1. -/
theorem layerProfileTruncation_sub_jet_bounds {m N : ℕ} (hm : m ≤ N) (d n k : ℕ)
    (hu : ∀ j ≤ N, LayerUniformBound a w (u j))
    (huc : ∀ j ≤ N, LayerCompactBound a R (u j))
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ p : ℕ,
      ∀ (i : ι) (x : profileDomain (a i)) {z ε : ℝ}, 0 ≤ z → z ≤ ε → ε ≤ 1 →
        let J := (layerProfileTruncation N (fun j ↦ u j i) d z -
          layerProfileTruncation m (fun j ↦ u j i) d z).jetSeminorm n k x
        (x.val.1 ≤ 0 → J ≤ ε ^ (m + 1 - d) * (C * (1 + |x.val.1|) ^ p * w i x.val)) ∧
        (x.val.1 ∈ Set.Icc 0 R → J ≤ ε ^ (m + 1 - d) * D) := by
  let s := Finset.range (N + 1) \ Finset.range (m + 1)
  have hs : ∀ j ∈ s, j ≤ N := fun j hj ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
  obtain ⟨hin, hcomp⟩ := layerProfileSum_bounds (u := u) s
    (fun z : Set.Icc (0 : ℝ) 1 ↦ fun j ↦ (j.descFactorial d : ℝ) * (z : ℝ) ^ (j - d - (m + 1 - d)))
    (fun j ↦ (j.descFactorial d : ℝ))
    (fun z j _ ↦ abs_descFactorial_mul_pow_le j d _ z.property)
    (fun j _ ↦ Nat.cast_nonneg _) (fun j hj ↦ hu j (hs j hj)) (fun j hj ↦ huc j (hs j hj)) hw
  obtain ⟨C, hC, p, hcin⟩ := hin n k
  obtain ⟨D, hD, hccomp⟩ := hcomp n k
  refine ⟨C, D, hC, hD, p, fun i x z ε hz hze hε ↦ ?_⟩
  dsimp only
  rw [layerProfileTruncation_sub_eq _ hm, jetSeminorm_layerProfileScale,
    abs_of_nonneg (pow_nonneg hz _)]
  let b : Set.Icc (0 : ℝ) 1 × ι := (⟨z, hz, hze.trans hε⟩, i)
  have hpow : z ^ (m + 1 - d) ≤ ε ^ (m + 1 - d) := pow_le_pow_left₀ hz hze _
  constructor
  · intro hx
    exact mul_le_mul hpow (hcin b x hx) (jetSeminorm_nonneg _ _ _ _)
      (pow_nonneg (hz.trans hze) _)
  · intro hx
    exact mul_le_mul hpow (hccomp b x hx) (jetSeminorm_nonneg _ _ _ _)
      (pow_nonneg (hz.trans hze) _)

/-- The undifferentiated truncation tail is of order `ε^(m+1)` in the
exponential inward weight of the normalized layer coefficients and in the
unweighted compact jets. Applies to either the velocity or the potential
coefficient family of the finite normalized expansion. -/
theorem layerProfileTruncation_sub_inward_jet_bounds {m N : ℕ} (hm : m ≤ N) (n k : ℕ)
    (Γ : ι → ℝ × ℝ → ℝ)
    (hu : ∀ j ≤ N, LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) (u j))
    (huc : ∀ j ≤ N, LayerCompactBound a R (u j)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ p : ℕ,
      ∀ (i : ι) (x : profileDomain (a i)) {z ε : ℝ}, 0 ≤ z → z ≤ ε → ε ≤ 1 →
        let J := (layerProfileTruncation N (fun j ↦ u j i) 0 z -
          layerProfileTruncation m (fun j ↦ u j i) 0 z).jetSeminorm n k x
        (x.val.1 ≤ 0 → J ≤ ε ^ (m + 1) *
          (C * (1 + |x.val.1|) ^ p * Real.exp (x.val.1 / Γ i x.val.2))) ∧
        (x.val.1 ∈ Set.Icc 0 R → J ≤ ε ^ (m + 1) * D) := by
  simpa only [Nat.sub_zero] using
    layerProfileTruncation_sub_jet_bounds hm 0 n k hu huc (fun _ _ _ ↦ (Real.exp_pos _).le)

end

end NLW
