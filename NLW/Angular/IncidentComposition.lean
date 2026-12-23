module

public import NLW.Angular.IncidentJets
public import NLW.Angular.IncidentDamping

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of damped incident characteristic compositions -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- All profile jets are bounded on the half-width strip, uniformly for the whole
real angle axis. -/
theorem exists_bound_iteratedFDeriv_burgCosProfile_half :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t z : ℝ, |t| ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ m burgCosProfile (t, z)‖ ≤ C := by
  intro m
  let K := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (iteratedFDeriv ℝ m burgCosProfile) K := by
    intro p hp
    have ht : |p.1| ≤ 1 / 2 := abs_le.mpr hp.1
    have hsmooth := contDiffAt_burgCosProfile (ht.trans_lt (by norm_num))
    exact (hsmooth.differentiableAt_iteratedFDeriv (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t z ht
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let k := toIcoDiv hp 0 z
  let z₀ := z - k • (2 * Real.pi)
  have hz₀ : z₀ ∈ Icc 0 (2 * Real.pi) :=
    Ico_subset_Icc_self (by simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hp 0 z)
  have hshift := iteratedFDeriv_burgCosProfile_add_int_mul m (p := (t, z₀))
    (ht.trans_lt (by norm_num)) k
  have heq : (t, z₀) + (0, (k : ℝ) * (2 * Real.pi)) = (t, z) := by
    simp only [Prod.mk_add_mk, add_zero, z₀, zsmul_eq_mul, sub_add_cancel]
  rw [heq] at hshift
  rw [hshift]
  exact (hC (t, z₀) ⟨abs_le.mp ht, hz₀⟩).trans (le_max_right _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded positive-order jets of the two arguments give bounded jets of the profile
composition on any set where the first argument stays in the half-width strip. -/
theorem exists_bound_iteratedFDeriv_burgCosProfile_comp
    {s : Set E} {u θ : E → ℝ} (hu : ContDiff ℝ ∞ u) (hθ : ContDiff ℝ ∞ θ)
    (hstrip : ∀ x ∈ s, |u x| ≤ 1 / 2)
    (huJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i u x‖ ≤ C)
    (hθJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i θ x‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ m (fun y => burgCosProfile (u y, θ y)) x‖ ≤ C := by
  intro m
  choose B hB hprofile using exists_bound_iteratedFDeriv_burgCosProfile_half
  choose U hU hUJet using fun i => huJet (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  choose A hA hAJet using fun i => hθJet (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  let C := ∑ i ∈ Finset.range (m + 1), B i
  let D := 1 + ∑ i ∈ Finset.range m, (U i + A i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  have hD : 1 ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => add_nonneg (hU i) (hA i))
  refine ⟨(m.factorial : ℝ) * C * D ^ m,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hD) _), ?_⟩
  intro x hx
  let f : E → ℝ × ℝ := fun y => (u y, θ y)
  have hf : ContDiff ℝ ∞ f := hu.prodMk hθ
  let T : Set (ℝ × ℝ) := {p | |p.1| < 1}
  have hT : IsOpen T := isOpen_lt continuous_fst.abs continuous_const
  have hg : ContDiffOn ℝ ∞ burgCosProfile T :=
    fun p hp => (contDiffAt_burgCosProfile hp).contDiffWithinAt
  have hxT : f x ∈ T := (hstrip x hx).trans_lt (by norm_num)
  have hpre : IsOpen (f ⁻¹' T) := hT.preimage hf.continuous
  have hcomp := norm_iteratedFDerivWithin_comp_le hg (hf.contDiffOn (s := f ⁻¹' T))
    (n := m) (by simp) hT.uniqueDiffOn hpre.uniqueDiffOn (mapsTo_preimage f T)
    (show x ∈ f ⁻¹' T from hxT) (C := C) (D := D)
  rw [iteratedFDerivWithin_of_isOpen m hpre hxT] at hcomp
  apply hcomp
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hT hxT]
    exact (hprofile i (u x) (θ x) (hstrip x hx)).trans
      (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range_succ_iff.mpr hi))
  · intro i hi₀ hi
    rw [iteratedFDerivWithin_of_isOpen i hpre hxT]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi₀)
    change ‖iteratedFDeriv ℝ (j + 1) (fun y => (u y, θ y)) x‖ ≤ D ^ (j + 1)
    rw [iteratedFDeriv_prodMk hu.contDiffAt hθ.contDiffAt (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    have hsum : U j + A j ≤ ∑ k ∈ Finset.range m, (U k + A k) :=
      Finset.single_le_sum (fun k _ => add_nonneg (hU k) (hA k))
        (Finset.mem_range.mpr (Nat.lt_of_succ_le hi))
    have hUD : U j + A j ≤ D :=
      hsum.trans (le_add_of_nonneg_left zero_le_one)
    refine (max_le (c := D) ?_ ?_).trans ?_
    · exact (hUJet j x hx).trans ((le_add_of_nonneg_right (hA j)).trans hUD)
    · exact (hAJet j x hx).trans ((le_add_of_nonneg_left (hU j)).trans hUD)
    · rw [pow_succ]
      exact le_mul_of_one_le_left (zero_le_one.trans hD) (one_le_pow₀ hD)

/-- The higher product rule preserves a common nonnegative weight on one factor's
jets when the other factor has bounded jets. Smoothness is needed on an open
neighborhood of the set of estimates. -/
theorem exists_bound_iteratedFDeriv_mul_of_weight
    {s U : Set E} {a g w : E → ℝ} (hU : IsOpen U) (hs : s ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (hg : ContDiffOn ℝ ∞ g U)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (haJet : ∀ i : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s, ‖iteratedFDeriv ℝ i a x‖ ≤ C * w x)
    (hgJet : ∀ i : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s, ‖iteratedFDeriv ℝ i g x‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ m (fun y => a y * g y) x‖ ≤ C * w x := by
  intro m
  choose A hA hAJet using haJet
  choose B hB hBJet using hgJet
  let C := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)
  refine ⟨C, Finset.sum_nonneg (fun i _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (m - i))), ?_⟩
  intro x hx
  have h := norm_iteratedFDerivWithin_mul_le ha hg hU.uniqueDiffOn (hs hx) (n := m) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hs hx)] at h
  refine h.trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (m.choose i : ℝ) * (A i * w x) * B (m - i) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hAJet i x hx) (Nat.cast_nonneg _))
        (hBJet (m - i) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (hw x hx)))
    _ = _ := by ring

/-- The product of an exponentially decaying amplitude and the composed profile
has exponentially decaying mixed jets of every order, with the same rate.
The estimate only uses the radial function on the set of estimates. -/
theorem exists_bound_iteratedFDeriv_incident_comp
    {s : Set E} {a u θ t : E → ℝ} {b : ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (hθ : ContDiff ℝ ∞ θ)
    (hstrip : ∀ x ∈ s, |u x| ≤ 1 / 2)
    (haJet : ∀ i : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i a x‖ ≤ C * Real.exp (-b * (t x - 1)))
    (huJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i u x‖ ≤ C)
    (hθJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i θ x‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ m (fun y => a y * burgCosProfile (u y, θ y)) x‖ ≤
        C * Real.exp (-b * (t x - 1)) := by
  let U := {y | |u y| < 1}
  have hU : IsOpen U := isOpen_lt hu.continuous.abs continuous_const
  have hs : s ⊆ U := fun x hx => (hstrip x hx).trans_lt (by norm_num)
  have hg : ContDiffOn ℝ ∞ (fun y => burgCosProfile (u y, θ y)) U := by
    intro y hy
    exact ((contDiffAt_burgCosProfile (p := (u y, θ y)) hy).comp y
      (hu.prodMk hθ).contDiffAt).contDiffWithinAt
  exact exists_bound_iteratedFDeriv_mul_of_weight hU hs ha.contDiffOn hg
    (fun _ _ => (Real.exp_pos _).le) haJet
    (exists_bound_iteratedFDeriv_burgCosProfile_comp hu hθ hstrip huJet hθJet)

/-- Radial exponential damping pulled back by a continuous linear functional
has an explicit norm bound in every mixed derivative order. -/
theorem norm_iteratedFDeriv_incident_exp_comp_le (t : E →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y => Real.exp (-b * (t y - 1))) x‖ ≤
      (b ^ m * ‖t‖ ^ m) * Real.exp (-b * (t x - 1)) := by
  let d : ℝ → ℝ := fun r => Real.exp (-b * (r - 1))
  have hd : ContDiff ℝ ∞ d := by
    dsimp only [d]
    fun_prop
  change ‖iteratedFDeriv ℝ m (d ∘ t) x‖ ≤ _
  rw [t.iteratedFDeriv_comp_right hd x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m d (t x)‖ * ‖t‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ m d (t x)).norm_compContinuousLinearMap_le (fun _ => t)
    _ = _ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        abs_iteratedDeriv_incident_exp hb]
      ring

/-- A bounded-jet envelope times actual radial exponential damping gives the
weighted amplitude required by the incident composition estimate on the radial slab.
The angular argument may include any continuous linear phase of the domain variables. -/
theorem exists_bound_iteratedFDeriv_damped_incident_comp
    (t : E →L[ℝ] ℝ) (κ₀ : ℝ) {b : ℝ} (hb : 0 < b) {a u θ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (hθ : ContDiff ℝ ∞ θ)
    (hstrip : ∀ x, κ₀ ≤ t x → |u x| ≤ 1 / 2)
    (haJet : ∀ i : ℕ, ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ i a x‖ ≤ C)
    (huJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ i u x‖ ≤ C)
    (hθJet : ∀ i : ℕ, 1 ≤ i → ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ i θ x‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ m
        (fun y => (Real.exp (-b * (t y - 1)) * a y) * burgCosProfile (u y, θ y)) x‖ ≤
        C * Real.exp (-b * (t x - 1)) := by
  let s : Set E := {x | κ₀ ≤ t x}
  let d : E → ℝ := fun y => Real.exp (-b * (t y - 1))
  have hd : ContDiff ℝ ∞ d := by
    dsimp only [d]
    fun_prop
  have hdJet (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x ∈ s, ‖iteratedFDeriv ℝ i d x‖ ≤ C * d x :=
    ⟨b ^ i * ‖t‖ ^ i, mul_nonneg (pow_nonneg hb.le _) (pow_nonneg (norm_nonneg _) _),
      fun x _ => norm_iteratedFDeriv_incident_exp_comp_le t hb i x⟩
  have haDecay := exists_bound_iteratedFDeriv_mul_of_weight (s := s) isOpen_univ
    (subset_univ s) hd.contDiffOn ha.contDiffOn (fun _ _ => (Real.exp_pos _).le) hdJet haJet
  exact exists_bound_iteratedFDeriv_incident_comp (hd.mul ha) hu hθ hstrip haDecay huJet hθJet

/-- Every jet of the radial displacement primitive pulled back by a continuous
linear functional is bounded on each lower-bounded radial slab. -/
theorem exists_bound_iteratedFDeriv_burgIntegral_comp
    (t : E →L[ℝ] ℝ) (κ₀ : ℝ) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ m (fun y => burgIntegral b (t y)) x‖ ≤ C := by
  have hd := contDiff_burgIntegral b
  obtain ⟨C₁, hC₁, hright⟩ := exists_bound_iteratedDeriv_burgIntegral hb m
  obtain ⟨C₂, hleft⟩ := (isCompact_Icc (a := κ₀) (b := (1 : ℝ))).exists_bound_of_continuousOn
    (hd.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
  refine ⟨max C₁ C₂ * ‖t‖ ^ m,
    mul_nonneg (hC₁.trans (le_max_left _ _)) (pow_nonneg (norm_nonneg _) _), ?_⟩
  intro x hx
  change ‖iteratedFDeriv ℝ m (burgIntegral b ∘ t) x‖ ≤ _
  rw [t.iteratedFDeriv_comp_right hd x (by simp)]
  have hbase : ‖iteratedFDeriv ℝ m (burgIntegral b) (t x)‖ ≤ max C₁ C₂ := by
    by_cases h : 1 ≤ t x
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (hright (t x) h).trans (le_max_left _ _)
    · exact (hleft (t x) ⟨hx, (lt_of_not_ge h).le⟩).trans (le_max_right _ _)
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (burgIntegral b) (t x)‖ * ‖t‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ m (burgIntegral b) (t x)).norm_compContinuousLinearMap_le (fun _ => t)
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase (pow_nonneg (norm_nonneg _) _)

/-- An affine real phase has bounded jets at every positive order, with a common
bound given by the norm of its linear part. -/
theorem norm_iteratedFDeriv_affine_phase_le (L : E →L[ℝ] ℝ) (c : ℝ)
    {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => L y + c) x‖ ≤ ‖L‖ := by
  rw [iteratedFDeriv_add_const_apply hi c]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [← norm_iteratedFDeriv_fderiv]
  have hL : fderiv ℝ (fun y => L y) = fun _ => L := funext fun _ => L.fderiv
  rw [hL]
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _

/-- The damped characteristic formula with radial displacement `burgIntegral`
and an affine phase has exponentially decaying mixed jets on the radial slab.
The input envelope can already be expressed in the transported spatial variables. -/
theorem exists_bound_iteratedFDeriv_incident_characteristic
    (t L : E →L[ℝ] ℝ) (κ₀ n c : ℝ) {b : ℝ} (hb : 0 < b) {a : E → ℝ}
    (ha : ContDiff ℝ ∞ a)
    (hstrip : ∀ x, κ₀ ≤ t x → |n * a x * burgIntegral b (t x)| ≤ 1 / 2)
    (haJet : ∀ i : ℕ, ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ i a x‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x, κ₀ ≤ t x →
      ‖iteratedFDeriv ℝ m (fun y => (Real.exp (-b * (t y - 1)) * a y) *
        burgCosProfile (n * a y * burgIntegral b (t y), L y + c)) x‖ ≤
          C * Real.exp (-b * (t x - 1)) := by
  let s : Set E := {x | κ₀ ≤ t x}
  let J : E → ℝ := fun y => burgIntegral b (t y)
  have hJ : ContDiff ℝ ∞ J := (contDiff_burgIntegral b).comp t.contDiff
  have hna : ContDiff ℝ ∞ (fun y => n * a y) := contDiff_const.mul ha
  have hnaJet (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i (fun y => n * a y) x‖ ≤ C * (fun _ => (1 : ℝ)) x := by
    obtain ⟨C, hC, hbound⟩ := haJet i
    refine ⟨‖n‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
    intro x hx
    change ‖iteratedFDeriv ℝ i (fun y => n • a y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (ha.contDiffAt.of_le (by simp)), norm_smul, mul_one]
    exact mul_le_mul_of_nonneg_left (hbound x hx) (norm_nonneg _)
  have huJet := exists_bound_iteratedFDeriv_mul_of_weight (s := s) isOpen_univ
    (subset_univ s) hna.contDiffOn hJ.contDiffOn (fun _ _ => zero_le_one) hnaJet
    (exists_bound_iteratedFDeriv_burgIntegral_comp t κ₀ hb)
  have hθ : ContDiff ℝ ∞ (fun y => L y + c) := L.contDiff.add contDiff_const
  apply exists_bound_iteratedFDeriv_damped_incident_comp t κ₀ hb ha (hna.mul hJ) hθ hstrip haJet
  · intro i _
    obtain ⟨C, hC, hbound⟩ := huJet i
    exact ⟨C, hC, fun x hx => by simpa only [mul_one] using hbound x hx⟩
  · intro i hi
    exact ⟨‖L‖, norm_nonneg _, fun x _ => norm_iteratedFDeriv_affine_phase_le L c hi x⟩

end NLW
