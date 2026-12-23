module

public import NLW.Scalar.BackwardCapSystem
public import NLW.Scalar.BackwardEnergyUniform
public import NLW.Scalar.WaveFormLowerForcing

import all NLW.Scalar.BackwardTestIntegral
import NLW.Scalar.BackwardEnergy
import Mathlib.Tactic.NormNum

/-! # Backward integral estimate with two cap orders

The leading commutator constants enter the exponential rate. The preceding
cap order enters only as an additive source, so its coefficient may grow with
inverse scale without changing that rate.
-/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "κ" => (2 * Real.pi)
local notation "i₀" => (ContinuousLinearMap.restrictScalars ℝ (backwardBesselLower 1))

noncomputable local instance capIntegralRealInner : InnerProductSpace ℝ L² :=
  InnerProductSpace.rclikeToReal ℂ L²

/-- The scalar slice in the capped displacement and shifted velocity charts. -/
@[expose] noncomputable def backwardCapSliceNorm (P : Op) (Z W : ℝ → L²) (t : ℝ) : ℝ :=
  ‖backwardBesselLower 1 (P (Z t))‖ + ‖backwardBesselLower 1 (P (W t))‖

/-- The common prefactor and exponential rate only use uniform coefficient
bounds and the leading commutator constants. -/
@[expose] noncomputable def backwardCapIntegralConstant (b c R Lβ Lg : ℝ) : ℝ :=
  max (c + 1) (waveFormGrowthRate i₀ c (18 * κ ^ 2 * R) (18 * κ ^ 2 * R)
    (135 * κ ^ 3 * R ^ 2) (backwardCapLeadingRemainderBound b Lβ Lg) / 2)

/-- The preceding capped energy has this multiplier inside the scalar integral. -/
@[expose] noncomputable def backwardCapIntegralLowerWeight (c R Hβ Hg : ℝ) : ℝ :=
  (‖i₀‖ + (18 * κ ^ 2 * R) * c + 1) * backwardCapLowerRemainderBound Hβ Hg

/-- This constant is positive by its prefactor term. -/
theorem backwardCapIntegralConstant_pos {b c R Lβ Lg : ℝ} (hc : 0 ≤ c) :
    0 < backwardCapIntegralConstant b c R Lβ Lg :=
  (show 0 < c + 1 by positivity).trans_le (le_max_left _ _)

/-- The successor capped estimate from uniform form and leading commutator
bounds. The lower commutator constants multiply an arbitrary continuous
nonnegative scalar weight on the tail. Neither the estimate nor its rate
depends on the operator norms of the caps or the location of terminal support. -/
theorem backwardCapSliceNorm_le_integral
    (P Q : Op)
    (hPlower : Function.Commute P (backwardBesselLower 1))
    (hQlower : Function.Commute Q (backwardBesselLower 1))
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {a c R ell Lβ Hβ Lg Hg : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hLβ : 0 ≤ Lβ) (hHβ : 0 ≤ Hβ) (hLg : 0 ≤ Lg) (hHg : 0 ≤ Hg)
    (q : ℝ → ℝ) (hqc : Continuous q) (hq₀ : ∀ t ∈ Ioi a, 0 ≤ q t)
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constant t‖ ≤ R ∧ backwardBesselMoment 1 ((g i k).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i k).profileDeriv t) ≤ R)
    (hβcomm : ∀ t ∈ Ioi a, ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator P (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound P Q Lβ (Hβ * q t) x)
    (hgcomm : ∀ t ∈ Ioi a, ∀ i k x,
      ‖backwardCapCommutator P (backwardBesselCoefficient 1 0 ((g i k).profile t)) x‖ ≤
        backwardCapInputBound P Q Lg (Hg * q t) x)
    (hreal : ∀ t ∈ Ioi a, ∀ i x,
      (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0)
    (hconst : ∀ t ∈ Ioi a, ∀ i k, ((g i k).constant t).im = 0)
    {G : ℝ → Space → Fin 3 → Fin 3 → ℝ}
    (hG : ∀ t ∈ Ioi a, ∀ x i k, (G t x i k : ℂ) =
      backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x)
    (hsymm : ∀ t ∈ Ioi a, ∀ x i k, G t x i k = G t x k i)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ k, G t x i k * (η i * η k))
    {Z Zt Ztt F : ℝ → L²}
    (hZc : Continuous Z) (hZtc : Continuous Zt) (hFc : Continuous F)
    (hZs : HasCompactSupport Z) (hZts : HasCompactSupport Zt) (hFs : HasCompactSupport F)
    (hZ : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s)) (Zt t) t)
    (hZt : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Zt s)) (Ztt t) t)
    (hsource : ∀ t ∈ Ioi a, backwardTestSource 1 b β g Z Zt (Ztt t) t = F t)
    {t : ℝ} (ht : t ∈ Ioi a) :
    let W := backwardTestVelocityLift 1 b β Z Zt
    let C := backwardCapIntegralConstant b c R Lβ Lg
    let D := backwardCapIntegralLowerWeight c R Hβ Hg
    backwardCapSliceNorm P Z W t ≤ C *
      ∫ s in Ioi t, Real.exp (C * (s - t)) * (‖P (F s)‖ + D * (q s * backwardCapSliceNorm Q Z W s)) := by
  let W := backwardTestVelocityLift 1 b β Z Zt
  let u (s : ℝ) := backwardBesselLower 1 (P (Z s))
  let v (s : ℝ) := backwardBesselLower 1 (P (W s))
  let A := backwardBesselEnergyForm g
  let T (s : ℝ) := ((backwardBesselDrift 1 (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s)).restrictScalars ℝ).toLinearMap
  let Tu (s : ℝ) := backwardBesselDrift 2 (fun i ↦ (β i).constant s) (fun i ↦ (β i).profile s) (P (Z s))
  let M (s : ℝ) := backwardBesselDivergence 2 (fun i k ↦ (g i k).constant s)
    (fun i k ↦ (g i k).profile s) (P (Z s))
  let r (s : ℝ) := backwardCapDisplacementRemainder P b (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s) (Z s)
  let r₂ (s : ℝ) := backwardCapVelocityRemainder P b (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s) (fun i k ↦ (g i k).constant s)
    (fun i k ↦ (g i k).profile s) (Z s) (W s)
  let Λ := 18 * κ ^ 2 * R
  let K := 135 * κ ^ 3 * R ^ 2
  let R₀ := backwardCapLeadingRemainderBound b Lβ Lg
  let R₁ := backwardCapLowerRemainderBound Hβ Hg
  let f (s : ℝ) := R₁ * (q s * backwardCapSliceNorm Q Z W s)
  let C := backwardCapIntegralConstant b c R Lβ Lg
  let rate := waveFormGrowthRate i₀ c Λ Λ K R₀ / 2
  let S (s : ℝ) := ‖P (F s)‖ + backwardCapIntegralLowerWeight c R Hβ Hg *
    (q s * backwardCapSliceNorm Q Z W s)
  have hconst' (s : ℝ) (hs : s ∈ Ioi a) (i k : Fin 3) :
      (((g i k).constant s).re : ℂ) = (g i k).constant s := by
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hconst s hs i k).symm)
  have hG' (s : ℝ) (hs : s ∈ Ioi a) (x : Space) (i k : Fin 3) :
      (G s x i k : ℂ) = backwardBesselPhysicalCoefficient (((g i k).constant s).re : ℂ)
        ((g i k).profile s) x := by rw [hconst' s hs i k, hG s hs x i k]
  have hung := backwardBesselEnergy_uniform_on_tail β g hR hβ hg hgt hreal hG' hsymm
  have hnonneg (s : ℝ) (hs : s ∈ Ioi a) : 0 ≤ A s (u s) (u s) := by
    rw [backwardBesselEnergyForm_apply]
    exact backwardBesselForm_nonneg (hG' s hs)
      (fun x η ↦ (mul_nonneg hell.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (helliptic s hs x η)) _
  have hEll (s : ℝ) (hs : s ∈ Ioi a) :
      ‖u s‖ ^ 2 ≤ c ^ 2 * (‖i₀ (u s)‖ ^ 2 + A s (u s) (u s)) := by
    have h := backwardBesselForm_coercive (hG' s hs) (helliptic s hs) (u s)
    rw [← backwardBesselEnergyForm_apply] at h
    calc
      _ ≤ (c ^ 2 * min 1 (ell * κ ^ 2)) * ‖u s‖ ^ 2 :=
        (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hcoerc (sq_nonneg _))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsys (s : ℝ) (hs : s ∈ Ioi a) :
      HasDerivAt u (P (W s) - Tu s + r s) s ∧
        HasDerivAt v (-T s (P (W s)) - M s + r₂ s + P (F s)) s := by
    have hu := hasDerivAt_backwardTestDisplacement 1 b β (hZ s hs)
    have hv := hasDerivAt_backwardTestVelocityLift 1 b β g (hZ s hs) (hZt s hs) (hsource s hs)
    rw [show (1 : ℤ) + 1 = 2 by decide] at hu hv
    exact hasDerivAt_backwardCapEnergy_system P hPlower b β g hu hv
  have hrem (s : ℝ) (hs : s ∈ Ioi a) :
      ‖r s‖ ≤ R₀ * (‖u s‖ + ‖v s‖) + f s ∧ ‖r₂ s‖ ≤ R₀ * (‖u s‖ + ‖v s‖) + f s := by
    have h := norm_backwardCapEnergy_remainders P Q hPlower hQlower hP hQ b
      (fun i ↦ (β i).constant s) (fun i ↦ (β i).profile s) (fun i k ↦ (g i k).constant s)
      (fun i k ↦ (g i k).profile s) hLβ (mul_nonneg hHβ (hq₀ s hs))
      hLg (mul_nonneg hHg (hq₀ s hs)) (hβcomm s hs) (hgcomm s hs) (Z s) (W s)
    have heq : backwardCapLowerRemainderBound (Hβ * q s) (Hg * q s) =
        R₁ * q s := by
      dsimp only [R₁, backwardCapLowerRemainderBound]
      ring
    simpa only [r, r₂, u, v, R₀, f, backwardCapSliceNorm, heq, mul_assoc] using h
  have hWc : Continuous W := hZtc.add
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_backwardBesselDriftShift 2 (-b) β s).continuousAt).clm_apply hZc)
  have hScont : Continuous S :=
    ((P.continuous.comp hFc).norm).add ((hqc.mul
      (((backwardBesselLower 1).continuous.comp (Q.continuous.comp hZc)).norm.add
        ((backwardBesselLower 1).continuous.comp (Q.continuous.comp hWc)).norm)).const_mul _)
  obtain ⟨τ, hτ, hzero⟩ := test_compact_right_end hZs hZts hFs t
  have huτ : u τ = 0 := by simp only [u, (hzero τ le_rfl).1, map_zero]
  have hvτ : v τ = 0 := by
    simp only [v, W, backwardTestVelocityLift, (hzero τ le_rfl).1, (hzero τ le_rfl).2.1, map_zero, add_zero]
  obtain ⟨D, hD⟩ := exists_hasDerivAt_waveFormEnergy_sq_abs_le_lower_forcing (i := i₀) (A := A)
    (u := u) (v := v) (a := t) (b := τ) (T := T) (Tu := Tu) (w := fun s ↦ P (W s))
    (m := M) (r := r) (r₂ := r₂) (g := fun s ↦ P (F s))
    (f := f) (d := fun s ↦ backwardBesselEnergyFormDeriv g s (u s) (u s))
    (c := c) (Λ := Λ) (L := Λ) (K := K) (R := R₀)
    hc (by dsimp [Λ]; positivity) (by dsimp [K]; positivity)
    (by dsimp [R₀, backwardCapLeadingRemainderBound]; positivity)
    (continuous_backwardBesselEnergyForm g).continuousOn
    (fun s hs ↦ hnonneg s (ht.trans_le hs.1)) (fun s hs ↦ hEll s (ht.trans_le hs.1))
    (fun s hs ↦ (hung s (ht.trans hs.1)).1)
    (fun s _ ↦ hasDerivAt_backwardBesselEnergyForm_apply g s (u s) (u s))
    (fun s hs ↦ (hung s (ht.trans hs.1)).2.1 (u s))
    (fun s hs ↦ (hung s (ht.trans hs.1)).2.2 (P (Z s)))
    (fun s hs x y ↦ by
      show A s x y = A s y x
      simp only [A, backwardBesselEnergyForm_apply]
      exact backwardBesselForm_symm (hG' s (ht.trans hs.1)) (hsymm s (ht.trans hs.1)) x y)
    (fun s hs x y ↦ backwardBesselDrift_order_one_skew _ _ (hreal s (ht.trans hs.1)) x y)
    (fun s _ ↦ rfl)
    (fun s _ ↦ backwardBesselDrift_order_two_lift _ _ (P (Z s)))
    (fun s hs y ↦ by
      show _ = backwardBesselEnergyForm g s (u s) y
      rw [backwardBesselEnergyForm_apply]
      have heq : (fun i k ↦ (((g i k).constant s).re : ℂ)) = fun i k ↦ (g i k).constant s := by
        funext i k
        exact hconst' s (ht.trans hs.1) i k
      rw [← backwardBesselDivergence_order_two_pair (hG' s (ht.trans hs.1))
        (hsymm s (ht.trans hs.1)), heq]
      rfl)
    (fun s hs ↦ (hrem s (ht.trans hs.1)).1) (fun s hs ↦ (hrem s (ht.trans hs.1)).2)
    (fun s hs ↦ (hsys s (ht.trans hs.1)).1) (fun s hs ↦ (hsys s (ht.trans hs.1)).2)
  let e (s : ℝ) := waveFormEnergy i₀ (A s) (u s) (v s)
  have econt : ContinuousOn e (Icc t τ) :=
    continuousOn_waveFormEnergy (continuous_backwardBesselEnergyForm g).continuousOn
      ((backwardBesselLower 1).continuous.comp (P.continuous.comp hZc)).continuousOn
      ((backwardBesselLower 1).continuous.comp (P.continuous.comp hWc)).continuousOn
  have hS₀ (s : ℝ) (hs : s ∈ Ioi a) : 0 ≤ S s := by
    have hq := hq₀ s hs
    dsimp only [S, backwardCapIntegralLowerWeight, backwardCapLowerRemainderBound, backwardCapSliceNorm]
    positivity
  have hS_eq (s : ℝ) : (‖i₀‖ + Λ * c + 1) * f s + ‖P (F s)‖ = S s := by
    dsimp only [f, S, backwardCapIntegralLowerWeight, Λ, R₁]
    ring
  have hterminal : e τ = 0 := by
    change waveFormEnergy i₀ (A τ) (u τ) (v τ) = 0
    simp only [huτ, hvτ, waveFormEnergy, waveFormSquaredEnergy, map_zero, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
  have he := backward_energy_gronwall_zero_extension le_rfl econt
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun s hs ↦ hS₀ s (ht.trans hs.1)) (hScont.intervalIntegrable t τ)
    hterminal (fun s hs ↦ (hD s hs).1)
    (fun s hs ↦ by rw [← hS_eq]; exact (hD s hs).2)
  rw [indicator_of_mem (mem_Iic.mpr hτ.le)] at he
  have hSind : (Iic τ).indicator S = S := by
    funext s
    by_cases hs : s ≤ τ
    · exact indicator_of_mem hs _
    · obtain ⟨h1, h2, h3⟩ := hzero s (le_of_not_ge hs)
      rw [indicator_of_notMem (show s ∉ Iic τ from hs)]
      simp only [S, h3, map_zero, norm_zero,
        backwardCapSliceNorm, h1, W, backwardTestVelocityLift, h2, add_zero, mul_zero]
  rw [hSind] at he
  have hInt (k : ℝ) : Integrable (fun s ↦ Real.exp (k * (s - t)) * S s) := by
    have hcont : Continuous (fun s ↦ Real.exp (k * (s - t)) * S s) :=
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul k)).mul hScont
    apply hcont.integrable_of_hasCompactSupport
    have hK : IsCompact (tsupport Z ∪ tsupport Zt ∪ tsupport F) := (hZs.union hZts).union hFs
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro s hs
    by_contra hn
    have h1 := image_eq_zero_of_notMem_tsupport (f := Z) (fun h ↦ hn (Or.inl (Or.inl h)))
    have h2 := image_eq_zero_of_notMem_tsupport (f := Zt) (fun h ↦ hn (Or.inl (Or.inr h)))
    have h3 := image_eq_zero_of_notMem_tsupport (f := F) (fun h ↦ hn (Or.inr h))
    exact hs (by simp only [S, h3, map_zero, norm_zero, backwardCapSliceNorm, h1, W,
      backwardTestVelocityLift, h2, add_zero, mul_zero])
  have hkernel : ∫ s in Ioi t, Real.exp (rate * (s - t)) * S s ≤
      ∫ s in Ioi t, Real.exp (C * (s - t)) * S s := by
    apply integral_mono_ae (hInt rate).integrableOn (hInt C).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hs.le))) (hS₀ s (ht.trans hs))
  obtain ⟨hu, hv⟩ := test_energy_components hc (hnonneg t ht) (hEll t ht)
  have hslice : backwardCapSliceNorm P Z W t ≤ C * e t := by
    change ‖u t‖ + ‖v t‖ ≤ _
    calc
      _ ≤ c * e t + e t := add_le_add hu hv
      _ = (c + 1) * e t := by rw [add_mul, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact hslice.trans (mul_le_mul_of_nonneg_left (he.trans hkernel)
    (backwardCapIntegralConstant_pos hc).le)

private theorem norm_cap_lower_le (P : Op)
    (hP : Function.Commute P (backwardBesselLower 1)) (x : L²) :
    ‖P (backwardBesselLower 1 x)‖ ≤ ‖P x‖ := by
  rw [hP x]
  exact ((backwardBesselLower 1).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (norm_backwardBesselLower_le 1) (norm_nonneg _)).trans_eq (one_mul _))

/-- The unshifted time derivative is recovered on the current slice. The
leading coefficient uses the shifted transport norm and the leading drift
commutator constant, while the lower commutator costs the preceding capped slice. -/
theorem norm_backwardCap_unshifted_slice_le (P Q : Op)
    (hPlower : Function.Commute P (backwardBesselLower 1))
    (hQlower : Function.Commute Q (backwardBesselLower 1))
    (hP : ∀ i, Function.Commute P (backwardBesselDeriv i))
    (hQ : ∀ i, Function.Commute Q (backwardBesselDeriv i))
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily) (Z Zt : ℝ → L²) (t : ℝ)
    {L H S : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hshift : ‖backwardBesselDriftShift 1 (-b) β t‖ ≤ S)
    (hcomm : ∀ s : ℤ, 0 ≤ s → s ≤ 1 → ∀ i x,
      ‖backwardCapCommutator P (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound P Q L H x) :
    let W := backwardTestVelocityLift 1 b β Z Zt
    ‖backwardBesselLower 1 (P (Z t))‖ + ‖backwardBesselLower 1 (P (Zt t))‖ ≤
      (1 + S + 3 * κ * L) * backwardCapSliceNorm P Z W t +
        (3 * κ * H) * backwardCapSliceNorm Q Z W t := by
  dsimp only
  let W := backwardTestVelocityLift 1 b β Z Zt
  let u := backwardBesselLower 1 (P (Z t))
  let v := backwardBesselLower 1 (P (W t))
  let T := backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
  let A := backwardBesselDriftShift 1 (-b) β t
  have hrec : backwardBesselLower 1 (P (Zt t)) =
      v - A u + backwardCapCommutator P T (backwardBesselLower 1 (Z t)) := by
    rw [← hPlower (Zt t), test_recovery 1 b β Z Zt t, map_sub,
      hPlower (W t), backwardCapCommutator_apply]
    simp only [u, v, W, A, T, backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, ← hPlower (Z t)]
    rw [hPlower (backwardBesselLower 1 (Z t))]
    abel
  have hA : ‖A u‖ ≤ S * ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hshift (norm_nonneg _))
  have hT : ‖backwardCapCommutator P T (backwardBesselLower 1 (Z t))‖ ≤
      (3 * κ) * (L * ‖u‖ + H * ‖backwardBesselLower 1 (Q (Z t))‖) := by
    refine (norm_backwardCapCommutator_drift_le P Q hP hQ hL hH 1 _ _
      (hcomm 0 (by norm_num) (by norm_num)) (hcomm 1 (by norm_num) (by norm_num))
      (backwardBesselLower 1 (Z t))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold backwardCapInputBound
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((norm_cap_lower_le P hPlower _).trans_eq
        (congrArg norm (hPlower (Z t)))) hL)
      (mul_le_mul_of_nonneg_left ((norm_cap_lower_le Q hQlower _).trans_eq
        (congrArg norm (hQlower (Z t)))) hH)
  have hS : 0 ≤ S := (norm_nonneg _).trans hshift
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  rw [hrec]
  change ‖u‖ + ‖v - A u + backwardCapCommutator P T (backwardBesselLower 1 (Z t))‖ ≤ _
  calc
    _ ≤ ‖u‖ + ((‖v‖ + S * ‖u‖) +
        (3 * κ) * (L * ‖u‖ + H * ‖backwardBesselLower 1 (Q (Z t))‖)) :=
      add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl hA)) hT))
    _ = (1 + S + 3 * κ * L) * ‖u‖ + ‖v‖ +
        (3 * κ * H) * ‖backwardBesselLower 1 (Q (Z t))‖ := by ring
    _ ≤ _ := by
      unfold backwardCapSliceNorm
      rw [mul_add]
      exact add_le_add (add_le_add le_rfl
        ((one_mul ‖v‖).symm.trans_le (mul_le_mul_of_nonneg_right
          (show 1 ≤ 1 + S + 3 * κ * L from le_add_of_nonneg_right (by positivity) |>.trans
            (le_add_of_nonneg_right (by positivity))) hv)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))

end NLW
