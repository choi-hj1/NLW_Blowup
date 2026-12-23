module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.FourierTransform
public import NLW.Scalar.ShiftWeight

import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.FourierField
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical coefficient data for the join in cycles coordinates

Compact remainders give absolute Fourier moments through the low jet range and
polynomially small high-shift tails from the full spatial jet bounds.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff SchwartzMap Topology

local notation "lam" => japaneseBracket

/-- The Fourier density of the compact remainder, with the normalization
from a spatial differential symbol of degree `d`. The frequency is in cycles. -/
@[expose] noncomputable def joinCycleDensity (d : ℕ) (U : ℝ → Space → ℂ)
    (b : ℝ → ℂ) (a : ℝ) (z : Space) : ℂ :=
  (2 * Real.pi : ℝ) ^ d • 𝓕 (fun x ↦ U a x - b a) z

/-- Joint measurability of the physical data gives joint measurability of the
cycles density. -/
theorem measurable_joinCycleDensity (d : ℕ) {U : ℝ → Space → ℂ} {b : ℝ → ℂ}
    (hU : Measurable (Function.uncurry U)) (hb : Measurable b) :
    Measurable (Function.uncurry (joinCycleDensity d U b)) :=
  (measurable_fourier_spatial_slices (u := fun a x ↦ U a x - b a)
    (hU.sub (hb.comp measurable_fst))).const_smul ((2 * Real.pi : ℝ) ^ d)

private theorem join_tsupport_sub_const {U : Space → ℂ} {b : ℂ} {K : Set Space}
    (hK : IsCompact K) (hout : ∀ x ∉ K, U x = b) :
    tsupport (fun x ↦ U x - b) ⊆ K :=
  closure_minimal (fun x hx ↦ by
    by_contra hn
    exact hx (sub_eq_zero.mpr (hout x hn))) hK.isClosed

private theorem join_norm_sub_const_le {U : Space → ℂ} {b : ℂ} {K : Set Space}
    (hK : IsCompact K) (hout : ∀ x ∉ K, U x = b) {B : ℝ} (hB : ∀ x, ‖U x‖ ≤ B)
    (x : Space) : ‖U x - b‖ ≤ 2 * B := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra! he
    exact hK.ne_univ (eq_univ_of_forall he)
  have hb : ‖b‖ ≤ B := hout y hy ▸ hB y
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hB x) hb)

private theorem join_cycle_pow_mul_norm_fourier_le {K : Set Space} (hK : IsCompact K)
    (n : ℕ) {f : Space → ℂ} (hf : ContDiff ℝ n f) (hs : tsupport f ⊆ K)
    {B : ℝ} (hj : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (z : Space) :
    lam z ^ n * ‖𝓕 f z‖ ≤
      (2 ^ n * (1 + 2 ^ n) * ((n + 1 : ℕ) : ℝ) * volume.real K) * B := by
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  have hi (j : ℕ) (hj' : j ≤ n) : Integrable (iteratedFDeriv ℝ j f) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hj') : Continuous (iteratedFDeriv ℝ j f)).integrable_of_hasCompactSupport (hcs.iteratedFDeriv j)
  have hL (j : ℕ) (hj' : j ≤ n) : (∫ x, ‖iteratedFDeriv ℝ j f x‖) ≤ volume.real K * B := by
    have hz (x : Space) (hx : x ∉ K) : ‖iteratedFDeriv ℝ j f x‖ = 0 := by
      by_contra h
      exact hx (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j
        (show x ∈ Function.support (iteratedFDeriv ℝ j f) from
          fun he ↦ h (by rw [he, norm_zero]))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have he := setIntegral_mono_on (hi j hj').norm.integrableOn
      (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
      (fun x _ ↦ hj j hj' x)
    simpa only [setIntegral_const, smul_eq_mul] using he
  let D := ∑ j ∈ Finset.range (n + 1), ∫ x, ‖iteratedFDeriv ℝ j f x‖
  have hD : D ≤ ((n + 1 : ℕ) : ℝ) * (volume.real K * B) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n + 1), volume.real K * B :=
        Finset.sum_le_sum fun j hj' ↦ hL j (Nat.le_of_lt_succ (Finset.mem_range.mp hj'))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h0 : ‖𝓕 f z‖ ≤ D :=
    (Real.norm_fourier_le_integral_norm f z).trans <| calc
      (∫ x, ‖f x‖) = ∫ x, ‖iteratedFDeriv ℝ 0 f x‖ := by
        simp only [norm_iteratedFDeriv_zero]
      _ ≤ D := Finset.single_le_sum (f := fun j ↦ ∫ x, ‖iteratedFDeriv ℝ j f x‖)
        (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hw (k j : ℕ) (hk : (k : ℕ∞) ≤ 0) (hj' : (j : ℕ∞) ≤ n) :
      Integrable (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖) := by
    have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
    subst k
    simpa only [pow_zero, one_mul] using (hi j (by exact_mod_cast hj')).norm
  have hn := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := 0) (k := 0) (n := n) hf hw (by simp) (by rfl) z
  simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, Finset.range_one,
    Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply,
    norm_iteratedFDeriv_zero, mul_zero] at hn
  have hbr : lam z ^ n ≤ 2 ^ n * (1 + ‖z‖ ^ n) := by
    have hz := sqrt_one_add_norm_sq_le z
    rcases le_or_gt ‖z‖ 1 with hz₁ | hz₁
    · exact (pow_le_pow_left₀ (japaneseBracket_pos z).le
        (hz.trans (by linarith only [hz₁] : 1 + ‖z‖ ≤ 2)) n).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · have hh := pow_le_pow_left₀ (japaneseBracket_pos z).le
        (hz.trans (by linarith only [hz₁] : 1 + ‖z‖ ≤ 2 * ‖z‖)) n
      rw [mul_pow] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (by positivity))
  calc
    _ ≤ (2 ^ n * (1 + ‖z‖ ^ n)) * ‖𝓕 f z‖ := mul_le_mul_of_nonneg_right hbr (norm_nonneg _)
    _ = 2 ^ n * (‖𝓕 f z‖ + ‖z‖ ^ n * ‖𝓕 f z‖) := by ring
    _ ≤ 2 ^ n * (D + 2 ^ n * D) := mul_le_mul_of_nonneg_left (add_le_add h0 hn) (by positivity)
    _ = (2 ^ n * (1 + 2 ^ n)) * D := by ring
    _ ≤ (2 ^ n * (1 + 2 ^ n)) * (((n + 1 : ℕ) : ℝ) * (volume.real K * B)) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

/-- Spatial derivatives through order `n` of a physical coefficient constant
off a common compact set control its cycles density pointwise with decay of
order `n`. The bound is linear in the spatial jet bound. -/
theorem exists_joinCycleDensity_pointwise_le {K : Set Space} (hK : IsCompact K) (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {a B : ℝ}, 0 ≤ B →
      ContDiff ℝ n (U a) → (∀ x ∉ K, U a x = b a) →
      (∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (U a) x‖ ≤ B) →
      ∀ z, ‖joinCycleDensity d U b a z‖ ≤ C * B * lam z ^ (-(n : ℤ)) := by
  let D : ℝ := 2 ^ n * (1 + 2 ^ n) * ((n + 1 : ℕ) : ℝ) * volume.real K
  let S : ℝ := (2 * Real.pi) ^ d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨S * D * 2, by positivity, ?_⟩
  intro U b a B hB hU hout hj z
  let f : Space → ℂ := fun x ↦ U a x - b a
  have hjet (j : ℕ) (hj' : j ≤ n) (x : Space) : ‖iteratedFDeriv ℝ j f x‖ ≤ 2 * B := by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact join_norm_sub_const_le hK hout
        (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hj 0 hj' x) x
    | succ j =>
      change ‖iteratedFDeriv ℝ (j + 1) (fun x ↦ U a x - b a) x‖ ≤ 2 * B
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_pos j) (b a), two_mul]
      exact (hj _ hj' x).trans (le_add_of_nonneg_right hB)
  have h := join_cycle_pow_mul_norm_fourier_le hK n (hU.sub contDiff_const)
    (join_tsupport_sub_const hK hout) hjet z
  rw [joinCycleDensity, norm_smul, Real.norm_of_nonneg hS, zpow_neg, zpow_natCast]
  apply (le_mul_inv_iff₀ (pow_pos (japaneseBracket_pos z) n)).2
  calc
    _ = S * (lam z ^ n * ‖𝓕 f z‖) := by ring
    _ ≤ S * (D * (2 * B)) := mul_le_mul_of_nonneg_left h hS
    _ = _ := by ring

/-- The full scale-dependent spatial jet estimates give the decay input of
the far joining bound, at the same cycles frequency as the coefficient density. -/
theorem exists_joinCycleDensity_decay {K : Set Space} (hK : IsCompact K) (d : ℕ)
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {H : ℝ → ℝ} {T : Set ℝ} {J : ℕ → ℝ}
    (hU : ∀ a ∈ T, ContDiff ℝ ∞ (U a))
    (hout : ∀ a ∈ T, ∀ x ∉ K, U a x = b a)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (hJ : ∀ n, 0 ≤ J n)
    (hj : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (U a) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2))) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n a, a ∈ T → ∀ z,
      ‖joinCycleDensity d U b a z‖ ≤ C n * H a ^ (-((n : ℝ) / 2)) * lam z ^ (-(n : ℤ)) := by
  choose D hD hbound using fun n ↦ exists_joinCycleDensity_pointwise_le hK d n
  let M (n : ℕ) := ∑ j ∈ Finset.range (n + 1), J j
  have hM (n : ℕ) : 0 ≤ M n := Finset.sum_nonneg fun j _ ↦ hJ j
  refine ⟨fun n ↦ D n * M n, fun n ↦ mul_nonneg (hD n) (hM n), ?_⟩
  intro n a ha z
  have hpow := hbound n (a := a) (U := U) (b := b) (B := M n * H a ^ (-((n : ℝ) / 2)))
    (mul_nonneg (hM n) (Real.rpow_nonneg (hH a ha).1.le _))
    ((hU a ha).of_le (by simp)) (hout a ha) (fun j hjn x ↦ ?_) z
  · simpa only [mul_assoc] using hpow
  · have hJM : J j ≤ M n :=
      Finset.single_le_sum (fun i _ ↦ hJ i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
    have hpowle : H a ^ (-((j : ℝ) / 2)) ≤ H a ^ (-((n : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
        (by linarith only [show (j : ℝ) ≤ n by exact_mod_cast hjn])
    exact (hj a ha j x).trans
      (mul_le_mul hJM hpowle (Real.rpow_nonneg (hH a ha).1.le _) (hM n))


private theorem join_cycle_moment_le_of_pointwise {c : Space → ℂ} (hc : Measurable c)
    (k : ℕ) {A : ℝ} (h : ∀ z, ‖c z‖ ≤ A * lam z ^ (-((k + 4 : ℕ) : ℤ))) :
    Integrable (fun z ↦ lam z ^ k * ‖c z‖) ∧
      (∫ z, lam z ^ k * ‖c z‖) ≤ A * ∫ z : Space, lam z ^ (-4 : ℤ) := by
  have hI := integrable_japaneseBracket_neg_four.const_mul A
  have hpos (z : Space) : 0 ≤ lam z ^ k * ‖c z‖ :=
    mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hle (z : Space) : lam z ^ k * ‖c z‖ ≤ A * lam z ^ (-4 : ℤ) := by
    calc
      _ ≤ lam z ^ k * (A * lam z ^ (-((k + 4 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left (h z) (pow_nonneg (japaneseBracket_pos z).le _)
      _ = _ := by
        rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
        congr 2
        omega
  have hi : Integrable (fun z ↦ lam z ^ k * ‖c z‖) :=
    hI.mono' ((lipschitzWith_japaneseBracket.continuous.pow k).measurable.mul
      hc.norm).aestronglyMeasurable
      (.of_forall fun z ↦ (Real.norm_of_nonneg (hpos z)).trans_le (hle z))
  exact ⟨hi, (integral_mono hi hI hle).trans_eq (integral_const_mul _ _)⟩

private theorem continuous_joinCycleDensity_slice {K : Set Space} (hK : IsCompact K)
    (d : ℕ) {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {a : ℝ} (hU : Continuous (U a))
    (hout : ∀ x ∉ K, U a x = b a) :
    Continuous (joinCycleDensity d U b a) := by
  have hs := join_tsupport_sub_const hK hout
  have hi : Integrable (fun x ↦ U a x - b a) :=
    (hU.sub continuous_const).integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure hs)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi).const_smul ((2 * Real.pi : ℝ) ^ d)

/-- Fourier inversion of the order-zero density reconstructs the physical
coefficient after adding back its exterior constant. -/
theorem joinCycleDensity_zero_fourierInv_add_const {K : Set Space} (hK : IsCompact K)
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {a : ℝ}
    (hU : ContDiff ℝ ∞ (U a)) (hout : ∀ x ∉ K, U a x = b a) (x : Space) :
    𝓕⁻ (joinCycleDensity 0 U b a) x + b a = U a x := by
  let f : Space → ℂ := fun y ↦ U a y - b a
  have hs : HasCompactSupport f :=
    hK.of_isClosed_subset isClosed_closure (join_tsupport_sub_const hK hout)
  let F := hs.toSchwartzMap (hU.sub contDiff_const)
  have hF : joinCycleDensity 0 U b a = ((𝓕 F : 𝓢(Space, ℂ)) : Space → ℂ) := by
    funext z
    rw [joinCycleDensity, pow_zero, one_smul]
    rfl
  rw [hF, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  exact sub_add_cancel (U a x) (b a)

/-- Complexification preserves the spatial jet norms of a real physical
coefficient, so the cycles estimates use the same jet bounds. -/
theorem norm_iteratedFDeriv_complex_ofReal {f : Space → ℝ} {m : ℕ∞ω}
    (hf : ContDiff ℝ m f) {n : ℕ} (hn : (n : ℕ∞ω) ≤ m) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (f y : ℂ)) x‖ = ‖iteratedFDeriv ℝ n f x‖ :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt hn

/-- Uniformly bounded physical jets through order twenty bound all cycles
moments through order sixteen. This includes the unbracketed first moment
used by the near join and the bracketed fifth moment used by the truncation
bracket. One bound works for all these orders on the given compact support. -/
theorem exists_joinCycleDensity_uniform_moments {K : Set Space} (hK : IsCompact K) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {a B : ℝ}, 0 ≤ B →
      ContDiff ℝ 20 (U a) → (∀ x ∉ K, U a x = b a) →
      (∀ j ≤ 20, ∀ x, ‖iteratedFDeriv ℝ j (U a) x‖ ≤ B) →
      ∀ k ≤ 16,
        (Integrable (fun z ↦ lam z ^ k * ‖joinCycleDensity d U b a z‖) ∧
          (∫ z, lam z ^ k * ‖joinCycleDensity d U b a z‖) ≤ C * B) ∧
        (Integrable (fun z ↦ ‖z‖ ^ k * ‖joinCycleDensity d U b a z‖) ∧
          (∫ z, ‖z‖ ^ k * ‖joinCycleDensity d U b a z‖) ≤ C * B) := by
  obtain ⟨D, hD, hdec⟩ := exists_joinCycleDensity_pointwise_le hK d 20
  let I : ℝ := ∫ z : Space, lam z ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  refine ⟨D * I, mul_nonneg hD hI, ?_⟩
  intro U b a B hB hU hout hj k hk
  have hc := continuous_joinCycleDensity_slice hK d hU.continuous hout
  have hdec' (z : Space) :
      ‖joinCycleDensity d U b a z‖ ≤ D * B * lam z ^ (-((k + 4 : ℕ) : ℤ)) :=
    (hdec hB hU hout hj z).trans (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by omega)) (mul_nonneg hD hB))
  obtain ⟨hi, hle⟩ := join_cycle_moment_le_of_pointwise hc.measurable k hdec'
  have hle' : (∫ z, lam z ^ k * ‖joinCycleDensity d U b a z‖) ≤ (D * I) * B :=
    hle.trans_eq (by change D * B * I = (D * I) * B; ring)
  have hcmp (z : Space) :
      ‖z‖ ^ k * ‖joinCycleDensity d U b a z‖ ≤ lam z ^ k * ‖joinCycleDensity d U b a z‖ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket z) _) (norm_nonneg _)
  have hir : Integrable (fun z ↦ ‖z‖ ^ k * ‖joinCycleDensity d U b a z‖) :=
    hi.mono' ((continuous_norm.pow k).mul hc.norm).aestronglyMeasurable
      (.of_forall fun z ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hcmp z))
  exact ⟨⟨hi, hle'⟩, hir, (integral_mono hir hi hcmp).trans hle'⟩

/-- The full spatial jet bounds give moments of every natural order, with a
loss of `H^(-(k+4)/2)` in the moment of order `k`. -/
theorem exists_joinCycleDensity_growing_moments {K : Set Space} (hK : IsCompact K) (d : ℕ)
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {H : ℝ → ℝ} {T : Set ℝ} {J : ℕ → ℝ}
    (hU : ∀ a ∈ T, ContDiff ℝ ∞ (U a))
    (hout : ∀ a ∈ T, ∀ x ∉ K, U a x = b a)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (hJ : ∀ n, 0 ≤ J n)
    (hj : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (U a) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2))) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ k a, a ∈ T →
      Integrable (fun z ↦ lam z ^ k * ‖joinCycleDensity d U b a z‖) ∧
      (∫ z, lam z ^ k * ‖joinCycleDensity d U b a z‖) ≤
        C k * H a ^ (-(((k + 4 : ℕ) : ℝ) / 2)) := by
  obtain ⟨D, hD, hdec⟩ := exists_joinCycleDensity_decay hK d hU hout hH hJ hj
  let I : ℝ := ∫ z : Space, lam z ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  refine ⟨fun k ↦ D (k + 4) * I, fun k ↦ mul_nonneg (hD _) hI, ?_⟩
  intro k a ha
  have hc := continuous_joinCycleDensity_slice hK d (hU a ha).continuous (hout a ha)
  obtain ⟨hi, hle⟩ := join_cycle_moment_le_of_pointwise hc.measurable k (hdec (k + 4) a ha)
  refine ⟨hi, hle.trans_eq ?_⟩
  change D (k + 4) * H a ^ (-(((k + 4 : ℕ) : ℝ) / 2)) * I = _
  rw [mul_right_comm]

/-- A higher full moment bounds a lower moment above any fixed multiple of
the inverse fourth power of the scale. The cutoff is on the cycles shift. -/
theorem join_cycle_tail_le {H c₀ : ℝ} (hH : 0 < H) (hc₀ : 0 < c₀)
    {c : Space → ℂ} {k n : ℕ}
    (hk : Integrable (fun z ↦ lam z ^ k * ‖c z‖))
    (hkn : Integrable (fun z ↦ lam z ^ (k + n) * ‖c z‖)) :
    (∫ z in {z : Space | c₀ * (H ^ 4)⁻¹ ≤ ‖z‖}, lam z ^ k * ‖c z‖) ≤
      (c₀⁻¹ * H ^ 4) ^ n * ∫ z, lam z ^ (k + n) * ‖c z‖ := by
  let A : Set Space := {z | c₀ * (H ^ 4)⁻¹ ≤ ‖z‖}
  let B := c₀⁻¹ * H ^ 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  calc
    _ ≤ ∫ z in A, B ^ n * (lam z ^ (k + n) * ‖c z‖) := by
      apply setIntegral_mono_on hk.integrableOn (hkn.const_mul _).integrableOn hA
      intro z hz
      have hz' : c₀ * (H ^ 4)⁻¹ ≤ lam z := (show _ ≤ ‖z‖ from hz).trans (norm_le_japaneseBracket z)
      have hone : 1 ≤ B * lam z := by
        have h := mul_le_mul_of_nonneg_left hz' hB
        rw [show B * (c₀ * (H ^ 4)⁻¹) = 1 by dsimp [B]; field_simp] at h
        exact h
      calc
        _ ≤ (lam z ^ k * ‖c z‖) * (B * lam z) ^ n :=
          le_mul_of_one_le_right
            (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))
            (one_le_pow₀ hone)
        _ = _ := by rw [mul_pow, pow_add]; ring
    _ ≤ ∫ z, B ^ n * (lam z ^ (k + n) * ‖c z‖) :=
      setIntegral_le_integral (hkn.const_mul _)
        (.of_forall fun z ↦ mul_nonneg (pow_nonneg hB _)
          (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

/-- For each fixed moment order, target power and positive cutoff multiple,
there is a scale threshold for every active count. Below it, the tail
absorbs the active-count weight and leaves the prescribed power of `H`. -/
theorem exists_joinCycleDensity_tail_delay {K : Set Space} (hK : IsCompact K) (d : ℕ)
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {H : ℝ → ℝ} {T : Set ℝ} {J : ℕ → ℝ}
    (hU : ∀ a ∈ T, ContDiff ℝ ∞ (U a))
    (hout : ∀ a ∈ T, ∀ x ∉ K, U a x = b a)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (hJ : ∀ n, 0 ≤ J n)
    (hj : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (U a) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2)))
    (k R : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a ∈ T, ∀ i : ℕ, H a ≤ ε i →
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c₀ * (H a ^ 4)⁻¹ ≤ ‖z‖},
            lam z ^ k * ‖joinCycleDensity d U b a z‖) ≤ H a ^ R := by
  obtain ⟨C, hC, hm⟩ := exists_joinCycleDensity_growing_moments hK d hU hout hH hJ hj
  let n (i : ℕ) := k + R + i + 2
  let D (i : ℕ) := c₀⁻¹ ^ n i * C (k + n i)
  let ε (i : ℕ) := (max 1 (D i))⁻¹
  have hmax (i : ℕ) : 0 < max 1 (D i) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε, fun i ↦ ⟨inv_pos.mpr (hmax i), (inv_le_one₀ (hmax i)).2 (le_max_left _ _)⟩, ?_⟩
  intro a ha i hsmall
  have hp := (hH a ha).1
  let E : ℝ := 4 * (n i : ℝ) - ((k + n i + 4 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - R
  have hE : 1 ≤ E := by
    dsimp [E, n]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) R,
      Nat.cast_nonneg (α := ℝ) i]
  have hD : 0 ≤ D i := mul_nonneg (pow_nonneg (inv_nonneg.mpr hc₀.le) _) (hC _)
  have hpay : D i * H a ^ E ≤ 1 := by
    calc
      _ ≤ D i * H a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hp.le (hH a ha).2 hE) hD
      _ ≤ max 1 (D i) * H a := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ max 1 (D i) * ε i := mul_le_mul_of_nonneg_left hsmall (hmax i).le
      _ = 1 := mul_inv_cancel₀ (hmax i).ne'
  have ht := join_cycle_tail_le (n := n i) hp hc₀ (hm k a ha).1 (hm (k + n i) a ha).1
  calc
    _ ≤ H a ^ (-((i : ℝ) / 32)) *
        ((c₀⁻¹ * H a ^ 4) ^ n i *
          (C (k + n i) * H a ^ (-(((k + n i + 4 : ℕ) : ℝ) / 2)))) :=
      mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_left (hm _ a ha).2 (by positivity)))
        (Real.rpow_nonneg hp.le _)
    _ = (D i * H a ^ E) * H a ^ R := by
      dsimp only [D, E]
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (H a) (4 * n i),
        Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast (H a) R]
      rw [show (4 * (n i : ℝ) - ((k + n i + 4 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - (R : ℝ)) =
        (-((i : ℝ) / 32) + 4 * (n i : ℝ) + -(((k + n i + 4 : ℕ) : ℝ) / 2)) - R by ring,
        Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_add hp]
      field_simp [(Real.rpow_pos_of_pos hp (R : ℝ)).ne']
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpay (pow_nonneg hp.le R)

/-- When the scale tends to zero, the tail estimates hold from a selectable
start time for each active count. Each start time can be required to lie
above a prescribed lower bound. -/
theorem exists_joinCycleDensity_stage_delays {K : Set Space} (hK : IsCompact K) (d : ℕ)
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {H : ℝ → ℝ} {T : Set ℝ} {J : ℕ → ℝ}
    (hU : ∀ a ∈ T, ContDiff ℝ ∞ (U a))
    (hout : ∀ a ∈ T, ∀ x ∉ K, U a x = b a)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) (hlim : Tendsto H atTop (𝓝 0))
    (hJ : ∀ n, 0 ≤ J n)
    (hj : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (U a) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2)))
    (k R : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) (A₀ : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∀ i, A₀ i ≤ A i) ∧
      ∀ a ∈ T, ∀ i : ℕ, A i ≤ a →
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c₀ * (H a ^ 4)⁻¹ ≤ ‖z‖},
            lam z ^ k * ‖joinCycleDensity d U b a z‖) ≤ H a ^ R := by
  obtain ⟨ε, hε, htail⟩ := exists_joinCycleDensity_tail_delay hK d hU hout hH hJ hj k R hc₀
  choose A hA using fun i ↦ eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε i) (hε i).1)
  refine ⟨fun i ↦ max (A₀ i) (A i), fun i ↦ le_max_left _ _, ?_⟩
  intro a ha i hstart
  exact htail a ha i (hA i a ((le_max_right _ _).trans hstart)).le

end NLW
