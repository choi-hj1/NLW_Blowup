module

public import NLW.Scalar.BackwardCapInduction
public import NLW.Scalar.BackwardCapRecovery
public import NLW.Scalar.BackwardCapEnergyProfile
public import NLW.Scalar.BackwardTestRealization

import all NLW.Scalar.BackwardBesselUniqueness
import Mathlib.Tactic.Ring

/-! # Unshifted norms of capped wave tests

After the shifted capped induction, the physical time derivative is recovered
at the same cap radius. One source weight controls the two output norms.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ContDiff Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ST" => ℝ × Space
local notation "κ" => (2 * Real.pi)
local notation "J" => backwardBesselLower 1

private theorem cap_norm_le_of_ae {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hle : ∀ᵐ t ∂μ, ‖f t‖ ≤ g t) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ lpNorm g 2 μ :=
  ⟨hg.mono' hf hle, ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf hle)⟩

/-- One source exponent and constant give the sum of capped displacement and
physical time-derivative norms, uniformly in the cap radius and test curves. -/
theorem exists_weighted_backwardCap_unshifted_le
    {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hscale : ∀ t ∈ Ioi a, sourceScheduleScale h δ t ≤ 1)
    (k : ℕ) (A b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {c R ell : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constant t‖ ≤ R ∧ backwardBesselMoment 1 ((g i j).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i j).profileDeriv t) ≤ R)
    (hreal : ∀ t ∈ Ioi a, ∀ i x,
      (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0)
    (hconst : ∀ t ∈ Ioi a, ∀ i j, ((g i j).constant t).im = 0)
    {G : ℝ → Space → Fin 3 → Fin 3 → ℝ}
    (hG : ∀ t ∈ Ioi a, ∀ x i j, (G t x i j : ℂ) =
      backwardBesselPhysicalCoefficient ((g i j).constant t) ((g i j).profile t) x)
    (hsymm : ∀ t ∈ Ioi a, ∀ x i j, G t x i j = G t x j i)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, G t x i j * (η i * η j))
    (Lβ Hβ Lg Hg K : ℕ → ℝ)
    (hLβ : ∀ i, 0 ≤ Lβ i) (hHβ : ∀ i, 0 ≤ Hβ i)
    (hLg : ∀ i, 0 ≤ Lg i) (hHg : ∀ i, 0 ≤ Hg i)
    (hβcomm : ∀ ρ ≥ 1, ∀ j < k, ∀ t ∈ Ioi a, ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lβ j) (Hβ j * sourceScheduleScale h δ t ^ (-K j)) x)
    (hgcomm : ∀ ρ ≥ 1, ∀ j < k, ∀ t ∈ Ioi a, ∀ i l x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient 1 0 ((g i l).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lg j) (Hg j * sourceScheduleScale h δ t ^ (-K j)) x) :
    ∃ A' : ℝ, A ≤ A' ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ ρ ≥ 1, ∀ (Z Zt Ztt F : ℝ → L²),
        Continuous Z → Continuous Zt → Continuous F →
        HasCompactSupport Z → HasCompactSupport Zt → HasCompactSupport F →
        (∀ t ∈ Ioi a, HasDerivAt (fun s ↦ J (Z s)) (Zt t) t) →
        (∀ t ∈ Ioi a, HasDerivAt (fun s ↦ J (Zt s)) (Ztt t) t) →
        (∀ t ∈ Ioi a, backwardTestSource 1 b β g Z Zt (Ztt t) t = F t) →
        let P := backwardCapMap ρ k
        let X := fun t ↦ sourceScheduleScale h δ t ^ (-A) * ‖P (J (Z t))‖
        let V := fun t ↦ sourceScheduleScale h δ t ^ (-A) * ‖P (J (Zt t))‖
        let F' := fun t ↦ sourceScheduleScale h δ t ^ (-A') * ‖P (F t)‖
        let μ := (volume : Measure ℝ).restrict (Ioi a)
        (MemLp X 2 μ ∧ MemLp V 2 μ) ∧ lpNorm X 2 μ + lpNorm V 2 μ ≤ M * lpNorm F' 2 μ := by
  let A₀ := A + max 0 (K (k - 1))
  have hA : A ≤ A₀ := le_add_of_nonneg_right (le_max_left _ _)
  obtain ⟨A', hA', M, hM, hind⟩ := exists_weighted_backwardCapSliceNorm_le hh hδ hscale k A₀
    b β g hc hR hell hcoerc hβ hg hgt hreal hconst hG hsymm helliptic
    Lβ Hβ Lg Hg K hLβ hHβ hLg hHg hβcomm hgcomm
  let L := 1 + 15 * κ * R + |b| + 3 * κ * Lβ (k - 1)
  let D := 3 * κ * Hβ (k - 1)
  have hLp := hLβ (k - 1)
  have hDp := hHβ (k - 1)
  have hL₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨A', hA.trans hA', (1 + L + D) * M, mul_nonneg (by positivity) hM, ?_⟩
  intro ρ hρ Z Zt Ztt F hZc hZtc hFc hZs hZts hFs hZ hZt hsource
  let μ := (volume : Measure ℝ).restrict (Ioi a)
  let H := sourceScheduleScale h δ
  let P (i : ℕ) := backwardCapMap ρ i
  let W := backwardTestVelocityLift 1 b β Z Zt
  let E (p : ℝ) (i : ℕ) (t : ℝ) :=
    H t ^ (-p) * (‖P i (J (Z t))‖ + ‖P i (J (W t))‖)
  let X (p : ℝ) (i : ℕ) (t : ℝ) := H t ^ (-p) * ‖P i (J (Z t))‖
  let V (t : ℝ) := H t ^ (-A) * ‖P k (J (Zt t))‖
  let S := lpNorm (fun t ↦ H t ^ (-A') * ‖P k (F t)‖) 2 μ
  have hS : 0 ≤ S := lpNorm_nonneg
  have hpos (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hH : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hweight (p : ℝ) : Continuous (fun t ↦ H t ^ (-p)) :=
    hH.rpow_const (fun t ↦ Or.inl (hpos t).ne')
  have he₀ (i : ℕ) (hik : i ≤ k) : MemLp (E A₀ i) 2 μ ∧ lpNorm (E A₀ i) 2 μ ≤ M * S := by
    have h := hind ρ hρ Z Zt Ztt F hZc hZtc hFc hZs hZts hFs hZ hZt hsource i hik
    simpa only [E, W, H, P, S, μ, backwardCapSliceNorm, (backwardCapMap_commute_lower ρ i 1).eq] using h
  have hWc : Continuous W := hZtc.add
    ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_backwardBesselDriftShift 2 (-b) β t).continuousAt).clm_apply hZc)
  have hEc (p : ℝ) (i : ℕ) : Continuous (E p i) :=
    (hweight p).mul ((((P i).continuous.comp ((backwardBesselLower 1).continuous.comp hZc)).norm).add
      (((P i).continuous.comp ((backwardBesselLower 1).continuous.comp hWc)).norm))
  have hXc (p : ℝ) (i : ℕ) : Continuous (X p i) :=
    (hweight p).mul (((P i).continuous.comp ((backwardBesselLower 1).continuous.comp hZc)).norm)
  have hVc : Continuous V := (hweight A).mul (((P k).continuous.comp ((backwardBesselLower 1).continuous.comp hZtc)).norm)
  have he (p : ℝ) (i : ℕ) (hpa : p ≤ A₀) (hik : i ≤ k) :
      MemLp (E p i) 2 μ ∧ lpNorm (E p i) 2 μ ≤ M * S := by
    have hdom : ∀ᵐ t ∂μ, ‖E p i t‖ ≤ E A₀ i t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnonneg := add_nonneg (norm_nonneg (P i (J (Z t)))) (norm_nonneg (P i (J (W t))))
      have hpow := Real.rpow_le_rpow_of_exponent_ge (hpos t) (hscale t ht) (neg_le_neg hpa)
      simpa only [E, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hpos t).le _) hnonneg)] using
        mul_le_mul_of_nonneg_right hpow hnonneg
    obtain ⟨hm, hn⟩ := cap_norm_le_of_ae (hEc p i).aestronglyMeasurable (he₀ i hik).1 hdom
    exact ⟨hm, hn.trans (he₀ i hik).2⟩
  have hx (p : ℝ) (i : ℕ) (hpa : p ≤ A₀) (hik : i ≤ k) :
      MemLp (X p i) 2 μ ∧ lpNorm (X p i) 2 μ ≤ M * S := by
    have hdom : ∀ᵐ t ∂μ, ‖X p i t‖ ≤ E p i t := .of_forall fun t ↦ by
      have hnonneg := Real.rpow_nonneg (hpos t).le (-p)
      simp only [X, E, Real.norm_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hnonneg
    obtain ⟨hm, hn⟩ := cap_norm_le_of_ae (hXc p i).aestronglyMeasurable (he p i hpa hik).1 hdom
    exact ⟨hm, hn.trans (he p i hpa hik).2⟩
  have hv : MemLp V 2 μ ∧ lpNorm V 2 μ ≤ (L + D) * (M * S) := by
    have hHpos : ∀ᵐ t ∂μ, 0 < H t := Eventually.of_forall hpos
    have hU : ∀ᵐ _t ∂μ, 0 ≤ (1 : ℝ) := Eventually.of_forall fun _ ↦ zero_le_one
    have hβae : ∀ᵐ t ∂μ, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R :=
      (ae_restrict_mem measurableSet_Ioi).mono hβ
    cases k with
    | zero =>
      have hshift : MemLp (fun t ↦ H t ^ (-A) * (‖J (Z t)‖ + ‖J (W t)‖)) 2 μ := by
        simpa only [E, P, backwardCapMap_zero, ContinuousLinearMap.id_apply] using (he A 0 hA le_rfl).1
      have h := memLp_lpNorm_backwardCap_physicalVelocity_zero (H := H) (U := fun _ ↦ 1) (A := A)
        ρ b β Z Zt hR hHpos hU hβae
      have hh' := h (by simpa only [one_mul, V, P] using hVc.aestronglyMeasurable)
        (by simpa only [one_mul, W] using hshift)
      have hnorm : lpNorm V 2 μ ≤ (1 + 15 * κ * R + |b|) * lpNorm (E A 0) 2 μ := by
        simpa only [one_mul, V, E, P, W, backwardCapMap_zero, ContinuousLinearMap.id_apply] using hh'.2
      refine ⟨by simpa only [one_mul, V, P] using hh'.1, hnorm.trans ?_⟩
      refine (mul_le_mul_of_nonneg_left (he A 0 hA le_rfl).2 (by positivity)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hS)
      dsimp only [L,D]
      exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hLp)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) hDp))
    | succ j =>
      have hprev : A + K j ≤ A₀ := by
        dsimp only [A₀]
        rw [Nat.succ_sub_one]
        exact add_le_add le_rfl (le_max_right _ _)
      have hcomm : ∀ᵐ t ∂μ, ∀ s : ℤ, 1 ≤ s → s ≤ 2 → ∀ i x,
          ‖backwardCapCommutator (P (j + 1)) (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
            backwardCapInputBound (P (j + 1)) (P j) (Lβ j) (Hβ j * H t ^ (-K j)) x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        intro s hs h₂ i x
        exact hβcomm ρ hρ j (Nat.lt_succ_self _) t ht s (zero_le_one.trans hs) h₂ i x
      have h := memLp_lpNorm_backwardCap_physicalVelocity_succ (H := H) (U := fun _ ↦ 1) (A := A)
        (d := K j) ρ b j β Z Zt hR (hLβ j) (hHβ j) hHpos hU hβae hcomm
      have hh' := h (by simpa only [one_mul, V, P] using hVc.aestronglyMeasurable)
        (by simpa only [one_mul, E, P, W] using (he A (j + 1) hA le_rfl).1)
        (by simpa only [one_mul, X, P] using (hx (A + K j) j hprev (Nat.le_succ j)).1)
      have hn : lpNorm V 2 μ ≤ L * lpNorm (E A (j + 1)) 2 μ + D * lpNorm (X (A + K j) j) 2 μ := by
        simpa only [one_mul, V, E, X, P, W, L, D, Nat.succ_sub_one] using hh'.2
      refine ⟨by simpa only [one_mul, V, P] using hh'.1, hn.trans ?_⟩
      calc
        _ ≤ L * (M * S) + D * (M * S) :=
          add_le_add (mul_le_mul_of_nonneg_left (he A (j + 1) hA le_rfl).2 hL₀)
            (mul_le_mul_of_nonneg_left (hx (A + K j) j hprev (Nat.le_succ j)).2 hD₀)
        _ = _ := (add_mul L D (M * S)).symm
  obtain ⟨hm, hn⟩ := hx A k hA le_rfl
  refine ⟨⟨hm, hv.1⟩, ?_⟩
  exact (add_le_add hn hv.2).trans_eq (by ring)

/-- One capped source norm controls the physical displacement and time-derivative
norms jointly in spacetime. The constant and source exponent are independent of
the cap radius and test function. -/
theorem exists_weighted_backwardCapWaveTest_le
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i l, ContDiff ℝ ∞ (d i l))
    {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hscale : ∀ t ∈ Ioi a, sourceScheduleScale h δ t ≤ 1)
    (k : ℕ) (A b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {c R ell : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constant t‖ ≤ R ∧ backwardBesselMoment 1 ((g i j).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i j).profileDeriv t) ≤ R)
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ t i l x, backwardBesselPhysicalCoefficient ((g i l).constant t) ((g i l).profile t) x =
      (d i l (t, x) : ℂ))
    (hsymm : ∀ t ∈ Ioi a, ∀ x i l, d i l (t, x) = d l i (t, x))
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ l, d i l (t, x) * (η i * η l))
    (Lβ Hβ Lg Hg K : ℕ → ℝ)
    (hLβ : ∀ i, 0 ≤ Lβ i) (hHβ : ∀ i, 0 ≤ Hβ i)
    (hLg : ∀ i, 0 ≤ Lg i) (hHg : ∀ i, 0 ≤ Hg i)
    (hβcomm : ∀ ρ ≥ 1, ∀ j < k, ∀ t ∈ Ioi a, ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lβ j) (Hβ j * sourceScheduleScale h δ t ^ (-K j)) x)
    (hgcomm : ∀ ρ ≥ 1, ∀ j < k, ∀ t ∈ Ioi a, ∀ i l x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient 1 0 ((g i l).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lg j) (Hg j * sourceScheduleScale h δ t ^ (-K j)) x) :
    ∃ A' : ℝ, A ≤ A' ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ ρ ≥ 1, ∀ z : backwardWaveTestSpace,
        let U (p t : ℝ) := sourceScheduleScale h δ t ^ (-p)
        let X := fun q ↦ backwardCappedWeight (U A) 1 k ρ q • backwardWaveSpatialFourier z q
        let V := fun q ↦ backwardCappedWeight (U A) 0 k ρ q •
          backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q
        let S := fun q ↦ backwardCappedWeight (U A') 0 k ρ q • backwardWaveSpatialFourier
          (backwardTestWave B (backwardHalfDivergenceShift B b) d z) q
        let μ := backwardSourceMeasure a
        (MemLp X 2 μ ∧ MemLp V 2 μ) ∧ lpNorm X 2 μ + lpNorm V 2 μ ≤ M * lpNorm S 2 μ := by
  have hreal (t : ℝ) (i : Fin 3) (x : Space) :
      (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0 := by
    rw [hmatch, Complex.ofReal_im]
  have hconst (t : ℝ) (i l : Fin 3) : ((g i l).constant t).im = 0 := by
    have hrealConstant := real_constant_of_real_coefficient ((g i l).constant t) ((g i l).profile t)
      (fun x ↦ by rw [hmetric, Complex.ofReal_im])
    exact (congrArg Complex.im hrealConstant.symm).trans (Complex.ofReal_im _)
  obtain ⟨A', hA', M, hM, hbound⟩ := exists_weighted_backwardCap_unshifted_le
    hh hδ hscale k A b β g hc hR hell hcoerc hβ hg hgt
    (fun t _ ↦ hreal t) (fun t _ ↦ hconst t)
    (G := fun t x i l ↦ d i l (t, x)) (fun t _ x i l ↦ (hmetric t i l x).symm)
    hsymm helliptic Lβ Hβ Lg Hg K hLβ hHβ hLg hHg hβcomm hgcomm
  refine ⟨A', hA', M, hM, ?_⟩
  intro ρ hρ z
  let hz : ContDiff ℝ ∞ (z : ST → ℂ) := z.property.1
  let hzc : HasCompactSupport (z : ST → ℂ) := z.property.2
  let hzt := contDiff_backwardTestTimeDeriv hz
  let hztc := hasCompactSupport_backwardTestTimeDeriv hzc
  let hztt := contDiff_backwardTestTimeDeriv hzt
  let hzttc := hasCompactSupport_backwardTestTimeDeriv hztc
  let hF := contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB b) hd hz
  let hFc := hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B b) d hzc
  let Z := backwardTestCoordinates 2 hz hzc
  let Zt := backwardTestCoordinates 1 hzt hztc
  let Ztt := backwardTestCoordinates 0 hztt hzttc
  let F := backwardTestCoordinates 0 hF hFc
  have hZ (t : ℝ) : HasDerivAt (fun u ↦ J (Z u)) (Zt t) t := by
    simpa only [Z, Zt, Nat.cast_one, Int.reduceSub] using
      hasDerivAt_backwardBesselLower_testCoordinates 2 1 hz hzc t
  have hZt (t : ℝ) : HasDerivAt (fun u ↦ J (Zt u)) (Ztt t) t := by
    simpa only [Zt, Ztt, Nat.cast_one, Int.reduceSub] using
      hasDerivAt_backwardBesselLower_testCoordinates 1 1 hzt hztc t
  have hsource (t : ℝ) : backwardTestSource 1 b β g Z Zt (Ztt t) t = F t :=
    backwardTestSource_eq_testCoordinates_wave hB hd hz hzc 1 b t β g
      (hmatch t) (hmatchDeriv t) (hmetric t)
  obtain ⟨⟨hmX, hmV⟩, hn⟩ := hbound ρ hρ Z Zt Ztt F
    (continuous_backwardTestCoordinates 2 hz hzc)
    (continuous_backwardTestCoordinates 1 hzt hztc)
    (continuous_backwardTestCoordinates 0 hF hFc)
    (hasCompactSupport_backwardTestCoordinates 2 hz hzc)
    (hasCompactSupport_backwardTestCoordinates 1 hzt hztc)
    (hasCompactSupport_backwardTestCoordinates 0 hF hFc)
    (fun t _ ↦ hZ t) (fun t _ ↦ hZt t) (fun t _ ↦ hsource t)
  let U (p t : ℝ) := sourceScheduleScale h δ t ^ (-p)
  let μ := (volume : Measure ℝ).restrict (Ioi a)
  have hscalePos (t : ℝ) : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
  have hUc (p : ℝ) : Continuous (U p) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
      (fun t ↦ Or.inl (hscalePos t).ne')
  have hU₀ (p : ℝ) : ∀ᵐ t ∂μ, 0 ≤ U p t :=
    Eventually.of_forall fun t ↦ Real.rpow_nonneg (hscalePos t).le _
  obtain ⟨hmXjoint, hnX⟩ := memLp_lpNorm_backwardCappedWeight_of_lowered_time hz hzc
    (hUc A).measurable (hU₀ A) ρ k 1 hmX
  obtain ⟨hmVjoint, hnV⟩ := memLp_lpNorm_backwardCappedWeight_of_lowered_time hzt hztc
    (hUc A).measurable (hU₀ A) ρ k 0 hmV
  have hFtime : MemLp (fun t ↦ U A' t * ‖backwardCapMap ρ k (F t)‖) 2 μ := by
    have hcF := continuous_backwardTestCoordinates 0 hF hFc
    have hsF := hasCompactSupport_backwardTestCoordinates 0 hF hFc
    have hcCap := ((backwardCapMap ρ k).continuous.comp hcF).norm
    have hsCap : HasCompactSupport (fun t ↦ ‖backwardCapMap ρ k (F t)‖) := by
      refine hsF.mono ?_
      intro t ht he
      change F t = 0 at he
      exact ht (by simp [he])
    exact ((hUc A').mul hcCap).memLp_of_hasCompactSupport
      (hsCap.mul_left (f := U A'))
  obtain ⟨_, hnF⟩ := (backwardCappedWeight_wave_time_joint hB hd b hz hzc
    (hUc A').measurable (hU₀ A') ρ k).1 hFtime
  dsimp only at hnX hnV hnF ⊢
  change (MemLp _ _ _ ∧ MemLp (fun q ↦ _ • backwardWaveSpatialFourier (backwardTestTimeDeriv z) q) _ _) ∧
    _ + lpNorm (fun q ↦ _ • backwardWaveSpatialFourier (backwardTestTimeDeriv z) q) _ _ ≤ _
  exact ⟨⟨hmXjoint, hmVjoint⟩, by rw [hnX, hnV, hnF]; exact hn⟩

end NLW
