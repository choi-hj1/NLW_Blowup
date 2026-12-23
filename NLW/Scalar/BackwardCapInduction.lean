module

public import NLW.Scalar.BackwardCapIntegral
public import NLW.Scalar.BackwardCap
public import NLW.Scalar.BackwardGainInduction

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted induction for capped test energies

The cap radius is fixed only after the weight and constant have been chosen.
The preceding capped energy pays for the higher coefficient moments.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "κ" => (2 * Real.pi)

private theorem induction_cap_zero (ρ : ℝ) :
    backwardCapMap ρ 0 = ContinuousLinearMap.id ℂ L² := by
  ext1 u
  apply Lp.ext
  filter_upwards [backwardCapMap_ae ρ 0 u] with ξ hξ
  simpa only [ContinuousLinearMap.id_apply, backwardCap, pow_zero, Complex.ofReal_one, one_mul] using hξ

private theorem norm_induction_cap_mono {ρ : ℝ} (hρ : 1 ≤ ρ) {i k : ℕ}
    (hik : i ≤ k) (x : L²) : ‖backwardCapMap ρ i x‖ ≤ ‖backwardCapMap ρ k x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [backwardCapMap_ae ρ i x, backwardCapMap_ae ρ k x] with ξ hi hk
  rw [hi, hk, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (one_le_backwardCap hρ i ξ)),
    Real.norm_of_nonneg (zero_le_one.trans (one_le_backwardCap hρ k ξ))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_min (one_le_japaneseBracket ξ) hρ) hik) (norm_nonneg _)

private theorem cap_induction_velocity_hasCompactSupport (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) {Z Zt : ℝ → L²}
    (hZ : HasCompactSupport Z) (hZt : HasCompactSupport Zt) :
    HasCompactSupport (backwardTestVelocityLift 1 b β Z Zt) := by
  apply HasCompactSupport.of_support_subset_isCompact (hZ.union hZt)
  intro t ht
  by_contra h
  have hz : Z t = 0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ h (Or.inl hs))
  have hzt : Zt t = 0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ h (Or.inr hs))
  exact ht (by simp only [backwardTestVelocityLift, hz, hzt, map_zero, add_zero])

/-- A single right-hand exponent and constant control every capped shifted
energy through order `k`, using the source at cap order `k`. The choices are
independent of the cap radius, the input curves and their terminal supports. -/
theorem exists_weighted_backwardCapSliceNorm_le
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
        (∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s)) (Zt t) t) →
        (∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Zt s)) (Ztt t) t) →
        (∀ t ∈ Ioi a, backwardTestSource 1 b β g Z Zt (Ztt t) t = F t) →
        ∀ i ≤ k,
          let W := backwardTestVelocityLift 1 b β Z Zt
          let E := fun t ↦ sourceScheduleScale h δ t ^ (-A) *
            backwardCapSliceNorm (backwardCapMap ρ i) Z W t
          let G := fun t ↦ sourceScheduleScale h δ t ^ (-A') * ‖backwardCapMap ρ k (F t)‖
          MemLp E 2 (volume.restrict (Ioi a)) ∧
            lpNorm E 2 (volume.restrict (Ioi a)) ≤ M * lpNorm G 2 (volume.restrict (Ioi a)) := by
  classical
  let scale := sourceScheduleScale h δ
  let μ := (volume : Measure ℝ).restrict (Ioi a)
  let C : ℕ → ℝ
    | 0 => backwardCapIntegralConstant b c R 0 0
    | j + 1 => backwardCapIntegralConstant b c R (Lβ j) (Lg j)
  let D (j : ℕ) := backwardCapIntegralLowerWeight c R (Hβ j) (Hg j)
  let K' : ℕ → ℝ
    | 0 => 0
    | j + 1 => max (K j) (D j)
  have hC (i : ℕ) : 0 ≤ C i := by cases i <;> exact (backwardCapIntegralConstant_pos hc).le
  have hD (j : ℕ) : 0 ≤ D j := by
    have h1 := hHβ j
    have h2 := hHg j
    dsimp only [D, backwardCapIntegralLowerWeight, backwardCapLowerRemainderBound]
    positivity
  have hK' (i : ℕ) : 0 ≤ K' i := by
    cases i with
    | zero => exact le_rfl
    | succ j => exact (hD j).trans (le_max_right _ _)
  have hspos (t : ℝ) : 0 < scale t := mul_pos hh (Real.exp_pos _)
  have hsc : Continuous scale :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hq (p : ℝ) : Continuous (fun t ↦ scale t ^ (-p)) :=
    hsc.rpow_const (fun t ↦ Or.inl (hspos t).ne')
  choose weight hweight gain hgain hind using
    fun i : Fin (k + 1) ↦ weighted_backward_scalar_slice_induction (b := a) hh hδ C K' hC hK' i A
  let A' := A + ∑ i : Fin (k + 1), (weight i - A)
  let M := ((k + 1 : ℕ) : ℝ) * ∑ i : Fin (k + 1), gain i
  have hA' : A ≤ A' :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hweight i))
  have hA'_bound (i : Fin (k + 1)) : weight i ≤ A' := by
    have hi := Finset.single_le_sum
      (f := fun j : Fin (k + 1) ↦ weight j - A)
      (fun j _ ↦ sub_nonneg.mpr (hweight j)) (Finset.mem_univ i)
    calc
      weight i = A + (weight i - A) := by ring
      _ ≤ A' := add_le_add le_rfl hi
  refine ⟨A', hA', M, mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hgain i), ?_⟩
  intro ρ hρ Z Zt Ztt F hZc hZtc hFc hZs hZts hFs hZ hZt hsource i hik
  let I : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hik⟩
  let P (j : ℕ) := backwardCapMap ρ j
  let W := backwardTestVelocityLift 1 b β Z Zt
  let E (j : ℕ) := backwardCapSliceNorm (P j) Z W
  let f (j : ℕ) (t : ℝ) := ‖P j (F t)‖
  have hWc : Continuous W := hZtc.add
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_backwardBesselDriftShift 2 (-b) β s).continuousAt).clm_apply hZc)
  have hWs := cap_induction_velocity_hasCompactSupport b β hZs hZts
  have hEc (j : ℕ) : Continuous (E j) :=
    (((backwardBesselLower 1).continuous.comp ((P j).continuous.comp hZc)).norm.add
      ((backwardBesselLower 1).continuous.comp ((P j).continuous.comp hWc)).norm)
  have hEs (j : ℕ) : HasCompactSupport (E j) :=
    (hZs.comp_left (g := fun x ↦ ‖backwardBesselLower 1 (P j x)‖)
      (by simp only [map_zero, norm_zero])).add
    (hWs.comp_left (g := fun x ↦ ‖backwardBesselLower 1 (P j x)‖)
      (by simp only [map_zero, norm_zero]))
  have hfc (j : ℕ) : Continuous (f j) := ((P j).continuous.comp hFc).norm
  have hfs (j : ℕ) : HasCompactSupport (f j) :=
    hFs.comp_left (g := fun x ↦ ‖P j x‖) (by simp only [map_zero, norm_zero])
  have hfmem (p : ℝ) (j : ℕ) : MemLp (fun t ↦ scale t ^ (-p) * f j t) 2 μ :=
    ((hq p).mul (hfc j)).memLp_of_hasCompactSupport ((hfs j).mul_left (f := fun t ↦ scale t ^ (-p)))
  have hbase : ∀ᵐ t ∂μ, E 0 t ≤ C 0 * ∫ s in Ioi t, Real.exp (C 0 * (s - t)) * f 0 s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hβ₀ (s : ℝ) (_ : s ∈ Ioi a) (m : ℤ) (_ : 0 ≤ m) (_ : m ≤ 2) (i : Fin 3) (x : L²) :
      ‖backwardCapCommutator (P 0) (backwardBesselCoefficient m 0 ((β i).profile s)) x‖ ≤
        backwardCapInputBound (P 0) (P 0) 0 (0 * (fun _ : ℝ ↦ (0 : ℝ)) s) x := by
      simp only [P, induction_cap_zero, backwardCapCommutator_apply, ContinuousLinearMap.id_apply,
        sub_self, norm_zero, backwardCapInputBound, zero_mul, add_zero, le_refl]
    have hg₀ (s : ℝ) (_ : s ∈ Ioi a) (i j : Fin 3) (x : L²) :
      ‖backwardCapCommutator (P 0) (backwardBesselCoefficient 1 0 ((g i j).profile s)) x‖ ≤
        backwardCapInputBound (P 0) (P 0) 0 (0 * (fun _ : ℝ ↦ (0 : ℝ)) s) x := by
      simp only [P, induction_cap_zero, backwardCapCommutator_apply, ContinuousLinearMap.id_apply,
        sub_self, norm_zero, backwardCapInputBound, zero_mul, add_zero, le_refl]
    simpa only [C, E, f, W, mul_zero, zero_mul, add_zero] using backwardCapSliceNorm_le_integral
      (P 0) (P 0) (backwardCapMap_commute_lower ρ 0 1) (backwardCapMap_commute_lower ρ 0 1)
      (backwardCapMap_commute_deriv ρ 0) (backwardCapMap_commute_deriv ρ 0)
      b β g hc hR hell hcoerc le_rfl le_rfl le_rfl le_rfl (fun _ ↦ 0) continuous_const
      (fun _ _ ↦ le_rfl) hβ hg hgt hβ₀ hg₀ hreal hconst hG hsymm helliptic hZc hZtc hFc
      hZs hZts hFs hZ hZt hsource ht
  have hstep (j : ℕ) (hjk : j < k) : ∀ᵐ t ∂μ, E (j + 1) t ≤
      C (j + 1) * (∫ s in Ioi t, Real.exp (C (j + 1) * (s - t)) *
        (f (j + 1) s + K' (j + 1) * (scale s ^ (-K' (j + 1)) * E j s))) +
        C (j + 1) * (scale t ^ (-K' (j + 1)) * E j t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let q (s : ℝ) := scale s ^ (-K' (j + 1))
    have hq₀ (s : ℝ) (_ : s ∈ Ioi a) : 0 ≤ q s := Real.rpow_nonneg (hspos s).le _
    have hqle (s : ℝ) (hs : s ∈ Ioi a) : scale s ^ (-K j) ≤ q s :=
      Real.rpow_le_rpow_of_exponent_ge (hspos s) (hscale s hs) (neg_le_neg (le_max_left _ _))
    have hbound (L H : ℝ) (hH : 0 ≤ H) (s : ℝ) (hs : s ∈ Ioi a) (x : L²) :
        backwardCapInputBound (P (j + 1)) (P j) L (H * scale s ^ (-K j)) x ≤
          backwardCapInputBound (P (j + 1)) (P j) L (H * q s) x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqle s hs) hH) (norm_nonneg _))
    have hb (s : ℝ) (hs : s ∈ Ioi a) (m : ℤ) (hm₀ : 0 ≤ m) (hm₂ : m ≤ 2) (i : Fin 3) (x : L²) :=
      (hβcomm ρ hρ j hjk s hs m hm₀ hm₂ i x).trans (hbound (Lβ j) (Hβ j) (hHβ j) s hs x)
    have hg' (s : ℝ) (hs : s ∈ Ioi a) (i l : Fin 3) (x : L²) :=
      (hgcomm ρ hρ j hjk s hs i l x).trans (hbound (Lg j) (Hg j) (hHg j) s hs x)
    have hstep' := backwardCapSliceNorm_le_integral (P (j + 1)) (P j)
      (backwardCapMap_commute_lower ρ (j + 1) 1) (backwardCapMap_commute_lower ρ j 1)
      (backwardCapMap_commute_deriv ρ (j + 1)) (backwardCapMap_commute_deriv ρ j)
      b β g hc hR hell hcoerc (hLβ j) (hHβ j) (hLg j) (hHg j) q (hq _) hq₀
      hβ hg hgt hb hg' hreal hconst hG hsymm helliptic hZc hZtc hFc
      hZs hZts hFs hZ hZt hsource ht
    change E (j + 1) t ≤ C (j + 1) * ∫ s in Ioi t, Real.exp (C (j + 1) * (s - t)) *
      (f (j + 1) s + D j * (q s * E j s)) at hstep'
    have hI (M : ℝ) : Integrable (fun s ↦ Real.exp (C (j + 1) * (s - t)) *
        (f (j + 1) s + M * (q s * E j s))) := by
      have hc' : Continuous (fun s ↦ Real.exp (C (j + 1) * (s - t))) :=
        Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul _)
      exact (hc'.mul ((hfc (j + 1)).add (((hq _).mul (hEc j)).const_mul M))).integrable_of_hasCompactSupport
        (((hfs (j + 1)).add (((hEs j).mul_left (f := q)).mul_left (f := fun _ ↦ M))).mul_left)
    have hcomp : ∫ s in Ioi t, Real.exp (C (j + 1) * (s - t)) *
        (f (j + 1) s + D j * (q s * E j s)) ≤
        ∫ s in Ioi t, Real.exp (C (j + 1) * (s - t)) * (f (j + 1) s + K' (j + 1) * (q s * E j s)) := by
      apply integral_mono_ae (hI (D j)).integrableOn (hI (K' (j + 1))).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (hq₀ s (ht.trans hs)) (add_nonneg (norm_nonneg _) (norm_nonneg _))))) (Real.exp_pos _).le
    exact (hstep'.trans (mul_le_mul_of_nonneg_left hcomp (hC (j + 1)))).trans
      (le_add_of_nonneg_right (mul_nonneg (hC (j + 1)) (mul_nonneg (hq₀ t ht)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
  obtain ⟨hm, hn⟩ := hind I E f
    (fun j _ ↦ (hEc j).aestronglyMeasurable)
    (fun j _ ↦ (hfc j).aestronglyMeasurable)
    (fun _ _ _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ _ _ _ ↦ norm_nonneg _)
    (fun j _ ↦ hfmem (weight I) j) hbase (fun j hj ↦ hstep j (hj.trans_le hik))
  refine ⟨hm, hn.trans ?_⟩
  have htop (j : ℕ) (hj : j ≤ k) :
      lpNorm (fun t ↦ scale t ^ (-A') * f j t) 2 μ ≤ lpNorm (fun t ↦ scale t ^ (-A') * f k t) 2 μ := by
    apply lpNorm_mono_real (hfmem A' k)
    intro t
    have hnonneg : 0 ≤ scale t ^ (-A') := Real.rpow_nonneg (hspos t).le _
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_induction_cap_mono hρ hj _) hnonneg
  have hsmall : scale a ≤ 1 := by
    have ht : Tendsto scale (𝓝[>] a) (𝓝 (scale a)) := hsc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin hscale)
  have hsourceBound (j : ℕ) (hj : j ≤ k) :
      lpNorm (fun t ↦ scale t ^ (-weight I) * f j t) 2 μ ≤
        lpNorm (fun t ↦ scale t ^ (-A') * f k t) 2 μ := by
    have hcmp := lpNorm_sourceScheduleScale_inv_rpow_of_le (b := a) hh hδ.le
      (hA'_bound I) (hfc j).aestronglyMeasurable (hfmem A' j)
    exact hcmp.trans ((mul_le_of_le_one_left lpNorm_nonneg
      (Real.rpow_le_one (hspos a).le hsmall (sub_nonneg.mpr (hA'_bound I)))).trans (htop j hj))
  have hsum : (∑ j ∈ Finset.range (i + 1),
      lpNorm (fun t ↦ scale t ^ (-weight I) * f j t) 2 μ) ≤
      (i + 1 : ℕ) * lpNorm (fun t ↦ scale t ^ (-A') * f k t) 2 μ := by
    exact (Finset.sum_le_sum fun j hj ↦ hsourceBound j
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hik)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hM : gain I ≤ ∑ j : Fin (k + 1), gain j :=
    Finset.single_le_sum (fun j _ ↦ hgain j) (Finset.mem_univ I)
  calc
    _ ≤ gain I * ((i + 1 : ℕ) * lpNorm (fun t ↦ scale t ^ (-A') * f k t) 2 μ) :=
      mul_le_mul_of_nonneg_left hsum (hgain I)
    _ ≤ (∑ j : Fin (k + 1), gain j) * (((k + 1 : ℕ) : ℝ) *
        lpNorm (fun t ↦ scale t ^ (-A') * f k t) 2 μ) := by
      exact mul_le_mul hM (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hik) lpNorm_nonneg)
        (mul_nonneg (Nat.cast_nonneg _) lpNorm_nonneg) (Finset.sum_nonneg fun j _ ↦ hgain j)
    _ = _ := by dsimp only [M, f, P]; ring

end NLW
