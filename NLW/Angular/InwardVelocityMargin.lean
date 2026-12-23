module

public import NLW.Angular.InwardGraphJetBudget

import all NLW.Angular.InwardSpherePatch
import NLW.Radial.Principal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The closed-slab inward velocity margin -/

public section

open Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace NLW

open SlowProfile InwardSequenceStage

private theorem coefficient_value_and_radial_deriv {a : ℝ} (F : SlowProfile a)
    (hF : RapidProfile a univ F.representative) (d : ℕ) (p : UnitSphere) (J ρ ε : ℝ)
    (hε : 0 < ε) (t : ℝ) (ht : a ≤ t) (v : Space) (θ : ℝ × ℝ) :
    let f := fun s ↦ inwardSphereFastCoefficient F d p J ρ ε (s, v, θ)
    let z : profileDomain a := ⟨(t, frameProjection p (J • v)), ht, mem_univ _⟩
    |f t| ≤ F.jetSeminorm 0 0 z ∧
      |derivWithin f (Ici a) t| ≤ (1 + ε⁻¹) * (3 * F.jetSeminorm 0 1 z + F.jetSeminorm 1 0 z) := by
  intro f z
  let y := frameProjection p (J • v)
  let s : Set SphereTracePoint := (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ
  let w : SphereTracePoint := ((t, (t - 1) / ε), y, θ + ρ • y)
  let G : SphereTracePoint → ℝ := fun u ↦
    (latticeReconstruct d (F.representative (u.1.1, u.2.1)) u.2.2 u.1.2).re
  have hw : w ∈ s := ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have hu : UniqueDiffOn ℝ s := ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  obtain ⟨_, hG⟩ := hF.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch d
  have h₀ := hG 0 w hw
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, Finset.sum_range_one] at h₀
  have h₁ := hG 1 w hw
  rw [norm_iteratedFDerivWithin_one _ (hu w hw)] at h₁
  have hnorm : ‖fderivWithin ℝ G s w‖ ≤ 3 * F.jetSeminorm 0 1 z + F.jetSeminorm 1 0 z := by
    convert h₁ using 1
    simp [Finset.sum_range_succ, w, y, z, SlowProfile.jetSeminorm]
  refine ⟨?_, ?_⟩
  · simpa [f, G, w, y, z, inwardSphereFastCoefficient, SlowProfile.jetSeminorm] using h₀
  have hsm := (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    F hF d p J ρ ε).1
  have he := inwardSphereVelocity_fastCoefficient F hF d p J ρ ε (t, v, θ)
    (show (t, v, θ) ∈ inwardSphereDomain a from ⟨ht, mem_univ _⟩)
  rw [inwardSphereVelocity_eq_derivWithin (hsm.differentiableOn (by simp))
    (show (t, v, θ) ∈ inwardSphereDomain a from ⟨ht, mem_univ _⟩)] at he
  change 2 * derivWithin f (Ici a) t =
    2 * fderivWithin ℝ G s w ((1, ε⁻¹), 0) at he
  have hd : derivWithin f (Ici a) t = fderivWithin ℝ G s w ((1, ε⁻¹), 0) := by
    linarith only [he]
  let L := fderivWithin ℝ G s w
  have hsplit : (((1, ε⁻¹), 0) : SphereTracePoint) =
      ((1, 0), 0) + ε⁻¹ • (((0, 1), 0) : SphereTracePoint) := by simp
  rw [hd, hsplit, map_add, map_smul, smul_eq_mul]
  have hslow : |L (((1, 0), 0) : SphereTracePoint)| ≤ ‖L‖ := by
    simpa [Real.norm_eq_abs, Prod.norm_def] using L.le_opNorm (((1, 0), 0) : SphereTracePoint)
  have hax : |L (((0, 1), 0) : SphereTracePoint)| ≤ ‖L‖ := by
    simpa [Real.norm_eq_abs, Prod.norm_def] using L.le_opNorm (((0, 1), 0) : SphereTracePoint)
  change |L ((1, 0), 0) + ε⁻¹ * L ((0, 1), 0)| ≤ _
  calc
    _ ≤ |L ((1, 0), 0)| + ε⁻¹ * |L ((0, 1), 0)| := by
      simpa only [abs_mul, abs_of_pos (inv_pos.mpr hε)] using
        abs_add_le (L ((1, 0), 0)) (ε⁻¹ * L ((0, 1), 0))
    _ ≤ ‖L‖ + ε⁻¹ * ‖L‖ :=
      add_le_add hslow (mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr hε.le))
    _ ≤ _ := by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)

private theorem differentiableWithinAt_radial_slice {a t : ℝ} {G : InwardSpherePoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardSphereDomain a)) (ht : a ≤ t) (v : Space) (θ : ℝ × ℝ) :
    DifferentiableWithinAt ℝ (fun s ↦ G (s, v, θ)) (Ici a) t :=
  ((hG.differentiableOn (by simp) (t, v, θ) ⟨ht, mem_univ _⟩).comp t
    ((differentiableWithinAt_id).prodMk (differentiableWithinAt_const _))
    (show MapsTo (fun s : ℝ ↦ (s, v, θ)) (Ici a) (inwardSphereDomain a) from
      fun _ hs ↦ ⟨hs, mem_univ _⟩))

private theorem abs_sum_and_derivWithin_sum_le {a t ε Q B C : ℝ} {n : ℕ}
    (ht : a ≤ t) (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hQ₁ : ε * Q ≤ 1)
    (f : ℕ → ℝ → ℝ)
    (hd : ∀ j ∈ Finset.range n, DifferentiableWithinAt ℝ (f j) (Ici a) t)
    (hb : ∀ j ∈ Finset.range n, |f j t| ≤ B * Q ^ j)
    (hc : ∀ j ∈ Finset.range n, |derivWithin (f j) (Ici a) t| ≤ C * Q ^ j)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let g := fun s ↦ ∑ j ∈ Finset.range n, ε ^ (j + 2) * f j s
    |g t| ≤ n * (ε ^ 2 * B) ∧ |derivWithin g (Ici a) t| ≤ n * (ε ^ 2 * C) := by
  intro g
  have hsum (u : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V)
      (hu : ∀ j ∈ Finset.range n, |u j| ≤ V * Q ^ j) :
      |∑ j ∈ Finset.range n, ε ^ (j + 2) * u j| ≤ n * (ε ^ 2 * V) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ε ^ 2 * V := Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε _)]
        calc
          _ ≤ ε ^ (j + 2) * (V * Q ^ j) :=
            mul_le_mul_of_nonneg_left (hu j hj) (pow_nonneg hε _)
          _ = (ε * Q) ^ j * (ε ^ 2 * V) := by rw [pow_add, mul_pow]; ring
          _ ≤ ε ^ 2 * V := mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hV)
            (pow_le_one₀ (mul_nonneg hε hQ) hQ₁)
      _ = _ := by simp
  refine ⟨hsum (fun j ↦ f j t) B hB hb, ?_⟩
  have hg : HasDerivWithinAt g
      (∑ j ∈ Finset.range n, ε ^ (j + 2) * derivWithin (f j) (Ici a) t) (Ici a) t :=
    HasDerivWithinAt.fun_sum fun j hj ↦ ((hd j hj).hasDerivWithinAt).const_mul _
  rw [hg.derivWithin (uniqueDiffOn_Ici a t ht)]
  exact hsum (fun j ↦ derivWithin (f j) (Ici a) t) C hC hc

/-- Value and radial derivative bounds for the patched correction with the
first radial weight. The constant depends on the order and coefficient
budgets, uniformly in the number of packets. -/
theorem InwardSequenceStage.abs_sphereCorrection_and_radial_deriv_le
    {N Λ : ℕ} {a aStar J D d ε Cf Cs : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a) (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    (hf : ∀ k j, j ≤ r + 2 → ∀ l ≤ 1, ∀ w ≤ 1, ∀ z : profileDomain a,
      profileSlowWeight (tsupport (P.envelope k)) 1 0 z *
        (S.fast () k j).jetSeminorm l w z ≤ Cf * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j))
    (hs : ∀ j ≤ r, ∀ m ≤ 1, ∀ t ≥ a, ∀ x : UnitSphere,
      |iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t| ≤
        Cs * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) / (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2))
    {t : ℝ} (ht : a ≤ t) (x : UnitSphere) (θ : ℝ × ℝ) :
    let U := fun s ↦ S.sphereCorrection P A r ε (s, (x : Space), θ)
    let C := (r + 1 : ℝ) * Cs + 8 * (r + 3 : ℝ) * Cf
    let W := 1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2
    |U t| ≤ C * ε / W ∧ |derivWithin U (Ici a) t| ≤ C * ε / W := by
  intro U C W
  let D₁ := ε ^ (-1 / 128 : ℝ)
  let Q := D₁ ^ 8
  have ht₀ := ha.trans ht
  have hD₁ : 1 ≤ D₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₁pos : 0 < D₁ := zero_lt_one.trans_le hD₁
  have hW : 0 < W := by dsimp [W]; positivity
  have hWle : W ≤ 1 + t := by
    change 1 + t / D₁ ^ 2 ≤ 1 + t
    exact add_le_add_right (div_le_self ht₀ (one_le_pow₀ hD₁)) _
  have hQ : 0 ≤ Q := by positivity
  have hQ₁ : ε * Q ≤ 1 := by
    dsimp only [Q, D₁]
    conv_lhs => enter [1]; rw [← Real.rpow_one ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    exact Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hDε : ε ^ 2 * D₁ ^ 2 ≤ ε := by
    dsimp only [D₁]
    conv_rhs => rw [← Real.rpow_one ε]
    rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hf' (k j) (hj : j ≤ r + 2) (l w : ℕ) (hl : l ≤ 1) (hw : w ≤ 1)
      (z : profileDomain a) (hz : z.val.1 = t) :
      (S.fast () k j).jetSeminorm l w z ≤ (Cf / W) * Q ^ j := by
    have h := hf k j hj l hl w hw z
    rw [profileSlowWeight, pow_zero, mul_one, pow_one, hz, abs_of_nonneg ht₀, pow_mul] at h
    have hwgt := (mul_le_mul_of_nonneg_right hWle
      ((S.fast () k j).jetSeminorm_nonneg l w z)).trans h
    calc
      _ ≤ (Cf * Q ^ j) / W := (le_div_iff₀ hW).2 (by rwa [mul_comm])
      _ = _ := by ring
  let H := fun s ↦ S.sphereSlow P r ε (s, (x : Space), θ)
  have hHs : DifferentiableWithinAt ℝ H (Ici a) t :=
    differentiableWithinAt_radial_slice (S.contDiffOn_sphereSlow P r ε) ht _ _
  let B := (r + 1 : ℝ) * Cs * ε / W
  let E := 8 * (r + 3 : ℝ) * Cf * ε / W
  have hB : 0 ≤ B := by positivity
  have hE : 0 ≤ E := by positivity
  have hH : |H t| ≤ B ∧ |derivWithin H (Ici a) t| ≤ B := by
    let f := fun j s ↦ (S.slow () j).value (s, (x : Space))
    have hds (j : ℕ) : DifferentiableWithinAt ℝ (f j) (Ici a) t :=
      (((S.slow () j).smooth.differentiableOn (by simp) (t, (x : Space)) ⟨ht, mem_univ _⟩).comp t
        (differentiableWithinAt_id.prodMk (differentiableWithinAt_const _))
        (show MapsTo (fun s : ℝ ↦ (s, (x : Space))) (Ici a) (Ici a ×ˢ univ) from
          fun _ h ↦ ⟨h, mem_univ _⟩))
    have hb (j : ℕ) (hj : j ∈ Finset.range (r + 1)) (m : ℕ) (hm : m ≤ 1) :
        |iteratedDerivWithin m (f j) (Ici a) t| ≤ (Cs * D₁ ^ 2 / W) * Q ^ j := by
      refine (hs j (Finset.mem_range_succ_iff.mp hj) m hm t ht x).trans_eq ?_
      change Cs * D₁ ^ (8 * j + 2) / W = _
      rw [pow_add, pow_mul]
      ring
    have h := abs_sum_and_derivWithin_sum_le ht hε.le hQ hQ₁ f (fun j _ ↦ hds j)
      (fun j hj ↦ by simpa only [iteratedDerivWithin_zero] using hb j hj 0 (by decide))
      (fun j hj ↦ by simpa only [iteratedDerivWithin_one] using hb j hj 1 le_rfl)
      (by positivity) (by positivity)
    have hbound : (↑(r + 1) : ℝ) * (ε ^ 2 * (Cs * D₁ ^ 2 / W)) ≤ B := by
      calc
        _ = ((r + 1 : ℝ) * Cs / W) * (ε ^ 2 * D₁ ^ 2) := by push_cast; ring
        _ ≤ ((r + 1 : ℝ) * Cs / W) * ε := mul_le_mul_of_nonneg_left hDε (by positivity)
        _ = B := by dsimp [B]; ring
    exact ⟨h.1.trans hbound, h.2.trans hbound⟩
  have hpatch (k : Fin P.count) :
      let f := fun s ↦ S.sphereTaperedFast P A r ε k (s, (x : Space), θ)
      |f t| ≤ E ∧ |derivWithin f (Ici a) t| ≤ E := by
    intro f
    let g := fun s ↦ S.sphereChartFast P A r ε k (s, (x : Space), θ)
    let v := (x : Space)
    let χ := radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space))
    let z : profileDomain a := ⟨(t, frameProjection (P.centers k) (J • v)), ht, mem_univ _⟩
    let g₀ j := fun s ↦ inwardSphereFastCoefficient (S.fast () k j) A.d (P.centers k)
      J ((Λ : ℝ) / A.P / ε) ε (s, v, θ)
    have hds (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :
        DifferentiableWithinAt ℝ (g₀ j) (Ici a) t :=
      differentiableWithinAt_radial_slice
        (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _
          (hF k j (Finset.mem_range_succ_iff.mp hj)) _ _ _ _ _).1 ht _ _
    have hb (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :=
      coefficient_value_and_radial_deriv _ (hF k j (Finset.mem_range_succ_iff.mp hj))
        A.d (P.centers k) J ((Λ : ℝ) / A.P / ε) ε hε t ht v θ
    have h := abs_sum_and_derivWithin_sum_le ht hε.le hQ hQ₁ g₀ hds
      (fun j hj ↦ (hb j hj).1.trans (hf' k j (Finset.mem_range_succ_iff.mp hj)
        0 0 (by decide) (by decide) z rfl))
      (C := (1 + ε⁻¹) * (4 * (Cf / W))) (fun j hj ↦ by
        have hj' := Finset.mem_range_succ_iff.mp hj
        refine (hb j hj).2.trans ?_
        calc
          _ ≤ (1 + ε⁻¹) * (3 * ((Cf / W) * Q ^ j) + (Cf / W) * Q ^ j) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (hf' k j hj' 0 1 (by decide) le_rfl z rfl)
                (by norm_num)) (hf' k j hj' 1 0 le_rfl (by decide) z rfl)) (by positivity)
          _ = _ := by ring) (by positivity) (by positivity)
    have hε₂ : ε ^ 2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hε.le]
    have hεinv : ε ^ 2 * (1 + ε⁻¹) ≤ 2 * ε := by
      calc
        _ = ε ^ 2 + ε := by field_simp [hε.ne']
        _ ≤ _ := by linarith only [hε₂]
    have h₀ : |g t| ≤ E := h.1.trans (by
      push_cast
      dsimp only [E]
      calc
        _ = ((r + 3 : ℝ) * (Cf / W)) * ε ^ 2 := by ring
        _ ≤ ((r + 3 : ℝ) * (Cf / W)) * ε := mul_le_mul_of_nonneg_left hε₂ (by positivity)
        _ ≤ 8 * (((r + 3 : ℝ) * (Cf / W)) * ε) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring)
    have h₁ : |derivWithin g (Ici a) t| ≤ E := h.2.trans (by
      push_cast
      dsimp only [E]
      calc
        _ = ((r + 3 : ℝ) * (4 * (Cf / W))) * (ε ^ 2 * (1 + ε⁻¹)) := by ring
        _ ≤ ((r + 3 : ℝ) * (4 * (Cf / W))) * (2 * ε) :=
          mul_le_mul_of_nonneg_left hεinv (by positivity)
        _ = _ := by ring)
    have hg := differentiableWithinAt_radial_slice
      (S.contDiffOn_sphereChartFast P A r ε k (hF k)) ht v θ
    have hχ := radialCutoff_mem_Icc P.taper_pos P.taper_lt (v - (P.centers k : Space))
    have hχ' : |χ| ≤ 1 := (abs_of_nonneg hχ.1).trans_le hχ.2
    change |χ * g t| ≤ E ∧ |derivWithin (fun s ↦ χ * g s) (Ici a) t| ≤ E
    rw [derivWithin_const_mul χ hg, abs_mul, abs_mul]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hχ').trans h₀,
      (mul_le_of_le_one_left (abs_nonneg _) hχ').trans h₁⟩
  have hBE : B + E = C * ε / W := by dsimp [B, E, C]; ring
  rw [← hBE]
  by_cases hk : ∃ k : Fin P.count, dist (x : Space) (P.centers k : Space) ≤ 4 * D / J
  · obtain ⟨k, hk⟩ := hk
    let f := fun s ↦ S.sphereTaperedFast P A r ε k (s, (x : Space), θ)
    have he (s : ℝ) : U s = H s + f s :=
      (S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε k (s, (x : Space), θ) hk).eq_of_nhds
    have hd := differentiableWithinAt_radial_slice
      (S.contDiffOn_sphereTaperedFast P A r ε k (hF k)) ht (x : Space) θ
    rw [he t, derivWithin_congr (fun s _ ↦ he s) (he t),
      derivWithin_fun_add hHs hd]
    exact ⟨(abs_add_le _ _).trans (add_le_add hH.1 (hpatch k).1),
      (abs_add_le _ _).trans (add_le_add hH.2 (hpatch k).2)⟩
  · have he (s : ℝ) : U s = H s :=
      S.sphereCorrection_eq_sphereSlow P A r ε (s, (x : Space), θ)
        (fun k ↦ le_of_not_ge (fun h ↦ hk ⟨k, h⟩))
    rw [he t, derivWithin_congr (fun s _ ↦ he s) (he t)]
    exact ⟨hH.1.trans (le_add_of_nonneg_right hE), hH.2.trans (le_add_of_nonneg_right hE)⟩

private theorem exists_bound_deriv_inwardRadialCutoff :
    ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2), |deriv inwardRadialCutoff u| ≤ B := by
  have hc : Continuous (fun u ↦ |deriv inwardRadialCutoff u|) :=
    (contDiff_inwardRadialCutoff.continuous_deriv (by simp)).abs
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hc.continuousOn
  exact ⟨_, abs_nonneg _, fun _ hv ↦ hmax hv⟩

private theorem deriv_inwardRadialCutoff_eq_zero_of_notMem {u : ℝ}
    (hu : u ∉ Icc (1 / 4 : ℝ) (1 / 2)) : deriv inwardRadialCutoff u = 0 := by
  rcases not_and_or.mp hu with hlo | hhi
  · have he : inwardRadialCutoff =ᶠ[𝓝 u] (fun _ ↦ 1) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hlo)] with v hv
      exact inwardRadialCutoff_eq_one hv.le
    rw [he.deriv_eq, deriv_const]
  · have he : inwardRadialCutoff =ᶠ[𝓝 u] (fun _ ↦ 0) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hhi)] with v hv
      exact inwardRadialCutoff_eq_zero hv.le
    rw [he.deriv_eq, deriv_const]

/-- On the closed radial slab, the weighted difference between the tapered
physical velocity and the radial background is bounded by a uniform
multiple of epsilon to the three-quarter power. -/
theorem InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le (M : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {N Λ : ℕ} {a aStar J D d ε Cf Cs : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
      {r : ℕ} (Gb : ℝ → ℝ), r ≤ M → 0 < ε → ε ≤ 1 → 0 ≤ a → 0 ≤ Cf → 0 ≤ Cs →
      ContDiffOn ℝ ∞ Gb (Ici a) →
      (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
      (∀ k j, j ≤ r + 2 → ∀ l ≤ 1, ∀ w ≤ 1, ∀ z : profileDomain a,
        profileSlowWeight (tsupport (P.envelope k)) 1 0 z *
          (S.fast () k j).jetSeminorm l w z ≤ Cf * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)) →
      (∀ j ≤ r, ∀ m ≤ 1, ∀ t ≥ a, ∀ x : UnitSphere,
        |iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t| ≤
          Cs * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) / (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2)) →
      ∀ t ∈ Icc a (2 * radialCut ε), ∀ (x : UnitSphere) (θ : ℝ × ℝ),
        |t * (S.physicalVelocity P A r ε (radialCut ε) Gb (t, J • (x : Space), θ) -
          2 * derivWithin Gb (Ici a) t)| ≤ B * (Cf + Cs) * ε ^ (3 / 4 : ℝ) := by
  obtain ⟨Bcut, hBcut, hcut⟩ := exists_bound_deriv_inwardRadialCutoff
  refine ⟨(4 + 4 * Bcut) * (8 * (M + 3 : ℝ)), by positivity, ?_⟩
  intro N Λ a aStar J D d ε Cf Cs P S A r Gb hr hε hε₁ ha hCf hCs hGb hF hf hs t ht x θ
  let K := radialCut ε
  let D₁ := ε ^ (-1 / 128 : ℝ)
  let W := 1 + t / D₁ ^ 2
  let C := (r + 1 : ℝ) * Cs + 8 * (r + 3 : ℝ) * Cf
  let G := S.sphereCorrection P A r ε
  let U := fun s ↦ G (s, (x : Space), θ)
  have hC : 0 ≤ C := by positivity
  have ht₀ : 0 ≤ t := ha.trans ht.1
  have hK : 0 < K := Real.rpow_pos_of_pos hε _
  have hK₁ : 1 ≤ K :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₁ : 0 < D₁ := Real.rpow_pos_of_pos hε _
  have hD₁K : D₁ ^ 2 ≤ K := by
    dsimp only [D₁, K, radialCut]
    rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hW : 1 ≤ W := by dsimp [W]; exact le_add_of_nonneg_right (by positivity)
  have hweight (hu : |U t| ≤ C * ε / W) (htlo : K / 4 ≤ t) :
      |U t| ≤ C * ε * (4 * (D₁ ^ 2 / K)) := by
    have hWpos : 0 < W := zero_lt_one.trans_le hW
    have hWD : K / 4 / D₁ ^ 2 ≤ W :=
      (div_le_div_of_nonneg_right htlo (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
    have hinv := (inv_le_inv₀ hWpos (by positivity : 0 < K / 4 / D₁ ^ 2)).2 hWD
    rw [inv_div, div_div_eq_mul_div] at hinv
    calc
      _ ≤ C * ε / W := hu
      _ = C * ε * W⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C * ε * (D₁ ^ 2 * 4 / K) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hG : ContDiffOn ℝ ∞ G (inwardSphereDomain a) :=
    (S.contDiffOn_sphereSlow P r ε).add (ContDiffOn.sum fun k _ ↦
      S.contDiffOn_sphereTaperedFast P A r ε k (hF k))
  obtain ⟨hU, hU'⟩ := S.abs_sphereCorrection_and_radial_deriv_le P A r hε hε₁ ha
    hCf hCs hF hf hs ht.1 x θ
  have hχ : |inwardRadialCutoff (t / K)| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hder : |t * (inwardRadialCutoff (t / K) * (2 * derivWithin U (Ici a) t))| ≤
      4 * (K * (C * ε)) := by
    rw [abs_mul, abs_of_nonneg ht₀, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hU'' : |derivWithin U (Ici a) t| ≤ C * ε :=
      hU'.trans (div_le_self (by positivity) hW)
    calc
      _ ≤ (2 * K) * (1 * (2 * (C * ε))) :=
        mul_le_mul ht.2 (mul_le_mul hχ (mul_le_mul_of_nonneg_left hU'' (by norm_num))
          (by positivity) zero_le_one) (by positivity) (by positivity)
      _ = _ := by ring
  have htail : |t * (2 * (deriv inwardRadialCutoff (t / K) / K) * U t)| ≤
      4 * Bcut * (C * ε) := by
    by_cases hm : t / K ∈ Icc (1 / 4 : ℝ) (1 / 2)
    · have htlo : K / 4 ≤ t := by
        have h := (le_div_iff₀ hK).1 hm.1
        linarith only [h]
      have hD : D₁ ^ 2 / K ≤ 1 := (div_le_one hK).mpr hD₁K
      have hU'' := (hweight hU htlo).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ C * ε))
      rw [show t * (2 * (deriv inwardRadialCutoff (t / K) / K) * U t) =
        (2 * (t / K)) * (deriv inwardRadialCutoff (t / K) * U t) by ring,
        abs_mul (2 * (t / K)) _, abs_mul (deriv inwardRadialCutoff (t / K)) _,
        abs_of_nonneg (show 0 ≤ 2 * (t / K) by positivity)]
      calc
        _ ≤ 1 * (Bcut * (C * ε * (4 * 1))) :=
          mul_le_mul (by linarith only [hm.2])
            (mul_le_mul (hcut _ hm) hU'' (abs_nonneg _) hBcut) (by positivity) zero_le_one
        _ = _ := by ring
    · rw [deriv_inwardRadialCutoff_eq_zero_of_notMem hm, zero_div, mul_zero, zero_mul, mul_zero, abs_zero]
      positivity
  have hCbound : C ≤ (8 * (M + 3 : ℝ)) * (Cf + Cs) := by
    have hr' : (r : ℝ) ≤ M := Nat.cast_le.mpr hr
    dsimp only [C]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rw [mul_add (8 * (M + 3 : ℝ)) Cf Cs,
      add_comm (8 * (M + 3 : ℝ) * Cf) (8 * (M + 3 : ℝ) * Cs)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by linarith only [hr', hM]) hCs)
      (mul_le_mul_of_nonneg_right (by linarith only [hr']) hCf)
  have hKε : K * ε ≤ ε ^ (3 / 4 : ℝ) := by
    dsimp only [K, radialCut]
    conv_lhs => enter [2]; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  rw [S.physicalVelocity_smul P A r ε K hGb hF ht.1 x θ,
    inwardGraphRadial_tapered hGb hG ht.1,
    inwardGraphRadial_eq_derivWithin hG ht.1]
  calc
    _ = |t * (inwardRadialCutoff (t / K) * (2 * derivWithin U (Ici a) t)) +
      t * (2 * (deriv inwardRadialCutoff (t / K) / K) * U t)| := by congr 1; ring
    _ ≤ 4 * (K * (C * ε)) + 4 * Bcut * (C * ε) :=
      (abs_add_le _ _).trans (add_le_add hder htail)
    _ ≤ 4 * (K * (C * ε)) + 4 * Bcut * (K * (C * ε)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (show 0 ≤ C * ε by positivity) hK₁)
        (show 0 ≤ 4 * Bcut by positivity))
    _ = (4 + 4 * Bcut) * C * (K * ε) := by ring
    _ ≤ _ := by
      rw [mul_assoc (4 + 4 * Bcut) (8 * (M + 3 : ℝ))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCbound (by positivity))
        hKε (by positivity) (by positivity)

/-- A differentiable phase profile which agrees with the physical potential
on the closed radial slice has the same radial velocity at every point of
that slice, including the starting radius. -/
theorem InwardSequenceStage.phaseGraphRadial_eq_physicalVelocity
    {N Λ : ℕ} {a aStar J D d ε K τ t : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    (ht : a ≤ t) (x : UnitSphere) (Ω : ℝ × ℝ)
    {V : (ℝ × ℝ) × ℝ × Space → ℝ} (hV : ContDiff ℝ 1 V)
    (he : ∀ s ≥ a, V ((τ / ε) • Ω, s, (x : Space)) =
      S.physicalPotential P A r ε K Gb (s, J • (x : Space), (τ / ε) • Ω)) :
    phaseGraphRadial (inwardPhaseGraph Ω ε V) (τ, t, (x : Space)) =
      S.physicalVelocity P A r ε K Gb (t, J • (x : Space), (τ / ε) • Ω) := by
  let θ := (τ / ε) • Ω
  have hline : HasDerivAt (fun s : ℝ ↦ (θ, s, (x : Space)))
      ((0, 1, 0) : (ℝ × ℝ) × ℝ × Space) t :=
    (hasDerivAt_const t θ).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x : Space)))
  have hdiff := (hV.differentiable (by simp) (θ, t, (x : Space))).hasFDerivAt
  have hd := (hdiff.comp_hasDerivAt t hline).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a t ht)
  rw [phaseGraphRadial_inwardPhaseGraph Ω ε hV, physicalVelocity,
    inwardGraphRadial_eq_derivWithin (S.contDiffOn_physicalPotential P A r ε K hGb hF) ht]
  exact congrArg (2 * ·) (hd.symm.trans (derivWithin_congr (fun s hs ↦ he s hs) (he t ht)))

/-- The canonical physical-scale histories have a common closed-slab velocity
margin on a tail of their original parameter interval. The radial profiles
use the very same odd exponents as the packet radii. -/
theorem exists_uniform_inward_singleton_histories_physical_velocity_margin
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) {d : ℝ} (hd : 1 ≤ d) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let L := fun u => ε u ^ 2 * ℓ
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      let K := fun u => radialCut (ε u)
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u => 2 / ((exponent u : ℝ) - 1)
        let J := fun u => nullSphereRadius (α u * L u)
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
          (v : I → ℝ → ℝ),
          (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
            |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2) ∧
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u)
            (fun _ => ε u ^ (-1 / 128 : ℝ)) hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          (∀ u, ContDiff ℝ ∞ (v u) ∧ ∀ t > (0 : ℝ),
            0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
            ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
              2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t) ∧
            (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
          ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ),
            ∀ u, ε u < η → ∀ r ≤ M, ∀ t ∈ Icc (a u) (2 * K u),
              ∀ (x : UnitSphere) (θ : ℝ × ℝ),
              let Gb := inwardRadialPotential (α u) (L u) (v u)
              let Rb := radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) t)
              let R := (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                (t, J u • (x : Space), θ)
              |t * (R - Rb)| ≤ C * ε u ^ (3 / 4 : ℝ) ∧
              1 / (2 * t) ≤ R ∧ R ≤ 258 / t ∧
              0 < R ∧ |R⁻¹| ≤ 2 * t ∧ (4 * K u)⁻¹ ≤ R ∧
              (∀ (B τ : ℝ) (Ω : ℝ × ℝ) (V : (ℝ × ℝ) × ℝ × Space → ℝ),
                4 * K u ≤ B → ContDiff ℝ 1 V →
                (∀ s ≥ a u, V ((τ / ε u) • Ω, s, (x : Space)) =
                  (S u r).physicalPotential (P u) A r (ε u) (K u) Gb
                    (s, J u • (x : Space), (τ / ε u) • Ω)) →
                B⁻¹ ≤ phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)))) := by
  intro hN₀ A
  obtain ⟨aStar, c, ε₀, hε₀, _, _, hℓ, hc₀, hc₁, _, exponent, _, hscales,
    P, p, _, S, _, _, _, _, hist, _, hbounds, _⟩ :=
    exists_uniform_inward_singleton_histories_physical_scale hN hΛ M d hd
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let L := fun u : I ↦ ε u ^ 2 * ℓ
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  have hα (u : I) : 0 < α u := (hscales u).2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
    have hden : 0 < (exponent u : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv hvOdd hvZero hvDerivZero hvField hvBounds using fun u : I ↦
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  have hvEq (u : I) (t : ℝ) (ht : 0 < t) :=
    (hvBounds u t ht).2.2.1
  refine ⟨aStar, c, ε₀, hε₀, hℓ, hc₀, hc₁, exponent, P, p, S, v,
    fun u ↦ ⟨(hscales u).1, (hscales u).2.1, (hscales u).2.2.2.2.1⟩,
    hist, fun u ↦ ⟨hv u, fun t ht ↦ ?_⟩, ?_⟩
  · obtain ⟨hpos, hlt, heq, hder, _, hcmp⟩ := hvBounds u t ht
    exact ⟨hpos, hlt, hder, heq, hcmp⟩
  obtain ⟨C₀, hC₀, hmargin⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le M
  obtain ⟨C₁, hC₁, hfast, hslow⟩ := hbounds 1 1 1 0
  let C := C₀ * (C₁ + C₁)
  have hC : 0 ≤ C := by positivity
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (3 / 4 : ℝ) < 1 / 2 := by
    have htend : Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc := (continuous_const (y := C)).mul
        (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 4 by norm_num))
      have hct := hc.continuousAt (x := (0 : ℝ))
      change Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (3 / 4 : ℝ))) at hct
      simpa only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), mul_zero] using hct
    exact (htend.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨η, hη, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨C, hC, η, hη, ?_⟩
  intro u hu r hr t ht x θ Gb Rb R
  have hε : 0 < ε u := u.property.1
  have hε₁ : ε u ≤ 1 := (hscales u).2.2.2.2.2.1
  have ha : 1 / 2 ≤ a u := (hscales u).2.2.2.2.2.2.2.2.2.1.1
  have ha₀ : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans ht.1)
  have hK : 0 < radialCut (ε u) := Real.rpow_pos_of_pos hε _
  have hL : 0 < L u := mul_pos (pow_pos hε _) hℓ
  have hround := (hscales u).2.2.2.2.1
  have hGb : ContDiffOn ℝ ∞ Gb (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) hL (hv u)).mono
      (fun s hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans hs))
  have hF k j (hj : j ≤ r + 2) :=
    ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha₀ k hj
  have hRb : 2 * derivWithin Gb (Ici (a u)) t = Rb := by
    rw [(hasDerivAt_inwardRadialPotential (hα u) hL (hv u) ht₀).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici (a u) t ht.1)]
    change 2 * (Rb / 2) = Rb
    ring
  let vel (θ' : ℝ × ℝ) :=
    (S u r).physicalVelocity (P u) A r (ε u) (radialCut (ε u)) Gb
      (t, nullSphereRadius (α u * L u) • (x : Space), θ')
  have hest (θ' : ℝ × ℝ) : |t * (vel θ' - Rb)| ≤ C * ε u ^ (3 / 4 : ℝ) := by
    rw [← hRb]
    exact hmargin (P u) (S u r) A Gb hr hε hε₁ ha₀ hC₁ hC₁ hGb hF
      (fun k j hj l hl w hw z ↦ hfast r hr u k j hj l hl w hw z)
      (fun j hj m hm s hs y ↦ by
        simpa only [scaledSphereWord, pow_one] using
          hslow r hr u j hj m [] (by simpa only [List.length_nil, add_zero] using hm) s hs y)
      t ht x θ'
  have hp := (htail (show ε u ∈ Ioo 0 η from ⟨hε, hu⟩)).2 (α u) (hα u) (hαhalf u)
    hround (abs_log_rounded_radial_scale_sub_inv_le (hα u) (hαhalf u) hL hround) (v u)
    (fun s hs ↦ ⟨(hv u).differentiable (by simp) s, (hvBounds u s hs).1,
      (hvBounds u s hs).2.1, (hvBounds u s hs).2.2.2.1, hvEq u s hs⟩)
    (fun s hs ↦ (hvBounds u s hs).2.2.2.2.2) t
    ⟨ha.trans ht.1, ht.2.trans (by linarith only [hK])⟩
  have hRbLo : 1 < t * Rb := hp.2.1
  have hRbHi : t * Rb ≤ 257 := hp.2.2.1
  have hsm : C * ε u ^ (3 / 4 : ℝ) ≤ 1 / 2 := (htail ⟨hε, hu⟩).1.le
  have hlow (θ' : ℝ × ℝ) : 1 / (2 * t) ≤ vel θ' := by
    have herr := (abs_le.mp ((hest θ').trans hsm)).1
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    rw [show vel θ' * (2 * t) = 2 * (t * vel θ') by ring]
    rw [mul_sub] at herr
    linarith only [hRbLo, herr]
  have hhigh : R ≤ 258 / t := by
    have herr := (abs_le.mp ((hest θ).trans hsm)).2
    change vel θ ≤ 258 / t
    apply (le_div_iff₀ ht₀).2
    linarith only [hRbHi, herr, mul_sub t (vel θ) Rb, mul_comm t (vel θ)]
  have hpos : 0 < R := (by positivity : 0 < 1 / (2 * t)).trans_le (hlow θ)
  have hunif (θ' : ℝ × ℝ) : (4 * radialCut (ε u))⁻¹ ≤ vel θ' := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * t)
      (by linarith only [ht.2])).trans (hlow θ')
  refine ⟨hest θ, hlow θ, hhigh, hpos, ?_, hunif θ, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hpos)]
    simpa only [one_div, inv_inv] using
      (inv_le_inv₀ hpos (by positivity : 0 < 1 / (2 * t))).2 (hlow θ)
  · intro B τ Ω V hB hV he
    rw [(S u r).phaseGraphRadial_eq_physicalVelocity (P u) A r hGb hF ht.1 x Ω hV he]
    exact ((inv_le_inv₀ (lt_of_lt_of_le (by positivity : 0 < 4 * radialCut (ε u)) hB)
      (by positivity)).2 hB).trans (hunif ((τ / ε u) • Ω))

end NLW
