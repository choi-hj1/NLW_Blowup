module

public import NLW.Angular.LayerRoot
public import NLW.Angular.LayerTaper

import NLW.Angular.LayerRootJets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Left taper for the interior approximation

The margin in the logarithmic radius of Corollary 4.4 absorbs a fixed power loss in the small
parameter and any fixed polynomial loss in its logarithm. The leading layer potential supplies an
explicit application of the taper and its differentiated velocity estimate.
-/

public section

open scoped ContDiff

namespace NLW

private theorem one_add_log_inv_pow_le (q : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (1 + Real.log ε⁻¹) ^ q ≤ ((q.factorial : ℝ) * Real.exp 1) * ε ^ (-1 : ℝ) := by
  have ht : 0 ≤ 1 + Real.log ε⁻¹ :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_inv₀ hε).2 hε₁))
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  calc
    _ ≤ Real.exp (1 + Real.log ε⁻¹) * q.factorial :=
      (div_le_iff₀ hfac).1 (Real.pow_div_factorial_le_exp _ ht q)
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε), Real.rpow_neg_eq_inv_rpow, Real.rpow_one]
      ring

private theorem log_loss_mul_le (q : ℕ) {ε l A D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hA : 0 ≤ A) (h : A ≤ D * ε ^ (l + 1)) :
    (1 + Real.log ε⁻¹) ^ q * A ≤ ((q.factorial : ℝ) * Real.exp 1) * D * ε ^ l := by
  have hK : 0 ≤ (q.factorial : ℝ) * Real.exp 1 := by positivity
  calc
    _ ≤ (((q.factorial : ℝ) * Real.exp 1) * ε ^ (-1 : ℝ)) * (D * ε ^ (l + 1)) :=
      mul_le_mul (one_add_log_inv_pow_le q hε hε₁) h hA
        (mul_nonneg hK (Real.rpow_nonneg hε.le _))
    _ = ((q.factorial : ℝ) * Real.exp 1) * D * (ε ^ (-1 : ℝ) * ε ^ (l + 1)) := by ring
    _ = _ := by rw [← Real.rpow_add hε, show -1 + (l + 1) = l by ring]

/-- On the entire left interior, the exponential tail pays for both a radial
polynomial and a logarithmic polynomial, as well as the loss `ε ^ (-m)`.
The threshold on `ε` places the outer edge of the taper at nonpositive radius.
The constant is uniform for all positive `Γ ≤ Γmax`. -/
theorem exists_bound_layer_interior_tail (p m l M Γmax : ℝ) (q : ℕ)
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hmargin : m + l + 10 < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r : ℝ}, 0 < ε → ε ≤ Real.exp (-3 / M) →
      0 < Γ → Γ ≤ Γmax → r ≤ -M * Real.log ε⁻¹ + 3 →
      (1 + Real.log ε⁻¹) ^ q *
        (ε ^ (-m) * ((1 + |r|) ^ p * Real.exp (r / Γ))) ≤ C * ε ^ l := by
  obtain ⟨K, hK, htail⟩ :=
    exists_bound_layer_tail p m (l + 1) M Γmax 3 hM hΓmax (by linarith only [hmargin])
  refine ⟨((q.factorial : ℝ) * Real.exp 1) * K, by positivity, ?_⟩
  intro ε Γ r hε hsmall hΓ hΓle hr
  have hε₁ := hsmall.trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_three) hM.le))
  have hleft := layerTaper_endpoint_nonpos hε hM hsmall
  exact log_loss_mul_le q hε hε₁ (by positivity)
    (htail hε hε₁ hΓ hΓle (hr.trans hleft) hr)

/-- The cutoff of Corollary 4.4 and the velocity recovered by radial differentiation preserve the
desired smallness through order `N` after fixed power and logarithmic losses. The input jets of the
potential are needed on the left of the cutoff, through order `N+1`. The coefficient `b` represents
`2 / d_B`, with its radial jet bound recorded separately. -/
theorem exists_bound_iteratedDeriv_layer_interior (N q : ℕ) (p m l M Γmax : ℝ)
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hmargin : m + l + 10 < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r H J : ℝ} {f b : ℝ → ℝ},
      0 < ε → ε ≤ Real.exp (-3 / M) → 0 < Γ → Γ ≤ Γmax → 0 ≤ H → 0 ≤ J →
      ContDiffAt ℝ ∞ f r → ContDiffAt ℝ N b r →
      (r ≤ -M * Real.log ε⁻¹ + 3 → ∀ k ≤ N + 1,
        |iteratedDeriv k f r| ≤ H * ((1 + |r|) ^ p * Real.exp (r / Γ))) →
      (∀ k ≤ N, |iteratedDeriv k b r| ≤ J) →
      ∀ n ≤ N,
        (1 + Real.log ε⁻¹) ^ q * (ε ^ (-m) *
          |iteratedDeriv n (fun t => layerTaper (-M * Real.log ε⁻¹) t * f t) r|) ≤
            C * H * ε ^ l ∧
        (1 + Real.log ε⁻¹) ^ q * (ε ^ (-m) *
          |iteratedDeriv n (fun t => b t *
            deriv (fun u => layerTaper (-M * Real.log ε⁻¹) u * f u) t) r|) ≤
            C * J * H * ε ^ l := by
  have hslack : m + (l + 1) < M / Γmax := by linarith only [hmargin]
  obtain ⟨P, hP, hpotential⟩ :=
    exists_bound_iteratedDeriv_layerTaper_mul N p m (l + 1) M Γmax hM hΓmax hslack
  obtain ⟨V, hV, hvelocity⟩ :=
    exists_bound_iteratedDeriv_layerTaper_velocity N p m (l + 1) M Γmax hM hΓmax hslack
  let K := (q.factorial : ℝ) * Real.exp 1
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K * max P V, mul_nonneg hK (hP.trans (le_max_left _ _)), ?_⟩
  intro ε Γ r H J f b hε hsmall hΓ hΓle hH hJ hf hb hfjet hbjet n hn
  have hε₁ := hsmall.trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_three) hM.le))
  have hleft := layerTaper_endpoint_nonpos hε hM hsmall
  have hp := hpotential hε hε₁ hΓ hΓle hH hleft hf
    (fun hr k hk => hfjet hr k (hk.trans (Nat.le_succ N))) n hn
  have hv := hvelocity hε hε₁ hΓ hΓle hH hJ hleft hf hb hfjet hbjet n hn
  constructor
  · refine (log_loss_mul_le q hε hε₁ (by positivity) hp).trans ?_
    calc
      K * (P * H) * ε ^ l = K * P * H * ε ^ l := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hK) hH) (Real.rpow_nonneg hε.le _)
  · refine (log_loss_mul_le q hε hε₁ (by positivity) hv).trans ?_
    calc
      K * (V * J * H) * ε ^ l = K * V * J * H * ε ^ l := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) hJ) hH)
          (Real.rpow_nonneg hε.le _)

private theorem iteratedDeriv_layerPrimitive_eq {Γ : ℝ} (hΓ : 0 < Γ) (n : ℕ) (r : ℝ) :
    iteratedDeriv n (layerPrimitive Γ) r =
      iteratedFDeriv ℝ n (fun z : ℝ × ℝ => layerPrimitive z.1 z.2) (Γ, r)
        (fun _ => (0, 1)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  let F : ℝ × ℝ → ℝ := fun z => layerPrimitive z.1 z.2
  let g : ℝ × ℝ → ℝ := fun z => F ((Γ, 0) + z)
  let S : Set (ℝ × ℝ) := {z | 0 < Γ + z.1}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_const.add continuous_fst)
  have hg : ContDiffOn ℝ (n : ℕ∞ω) g S := by
    intro z hz
    have hf : ContDiffAt ℝ (n : ℕ∞ω) F ((Γ, 0) + z) :=
      contDiffAt_layer_primitive hz
    exact (hf.comp z (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hpre : L ⁻¹' S = Set.univ := by
    ext t
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, L, ContinuousLinearMap.inr_apply,
      add_zero, hΓ, Set.mem_univ]
  have hr : L r ∈ S := by
    rw [← Set.mem_preimage, hpre]
    exact Set.mem_univ _
  have hcomp := L.iteratedFDerivWithin_comp_right hg hS.uniqueDiffOn
    (hpre ▸ uniqueDiffOn_univ) hr (i := n) le_rfl
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen n hS hr] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have heq : layerPrimitive Γ = g ∘ L := by
    funext t
    change layerPrimitive Γ t = layerPrimitive (Γ + 0) (0 + t)
    rw [add_zero, zero_add]
  rw [heq, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n (fun z => F ((Γ, 0) + z)) (0, r) (fun _ => (0, 1)) = _
  rw [iteratedFDeriv_comp_add_left, Prod.mk_add_mk, add_zero, zero_add]

/-- The actual leading potential `h₀` has a common radial tail bound
for every derivative through any fixed finite order. -/
theorem exists_bound_iteratedDeriv_layerPrimitive (N : ℕ) {Γmin Γmax : ℝ} (hmin : 0 < Γmin) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ p : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      ∀ k ≤ N, |iteratedDeriv k (layerPrimitive Γ) r| ≤
        H * ((1 + |r|) ^ p * Real.exp (r / Γ)) := by
  have hbound (k : ℕ) := iteratedFDeriv_layer_primitive_left_bound
    (Γmax := Γmax) hmin k (fun _ => (0, 1))
  choose A hA p hp using hbound
  let s := Finset.range (N + 1)
  let H := ∑ k ∈ s, A k
  let d := s.sup p
  refine ⟨H, Finset.sum_nonneg (fun k _ => (hA k).le), d, ?_⟩
  intro Γ r hlo hhi hr k hk
  have hs : k ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hAk : A k ≤ H := Finset.single_le_sum (fun i _ => (hA i).le) hs
  have hpk : p k ≤ d := Finset.le_sup hs
  rw [iteratedDeriv_layerPrimitive_eq (hmin.trans_le hlo)]
  calc
    _ ≤ A k * (1 + |r|) ^ p k * Real.exp (r / Γ) := hp k Γ r hlo hhi hr
    _ ≤ H * (1 + |r|) ^ d * Real.exp (r / Γ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have hpow := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg r)) hpk
      exact mul_le_mul hAk hpow (by positivity) ((hA k).le.trans hAk)
    _ = _ := by rw [mul_assoc]

/-- The cutoff estimate for the leading layer potential and its associated
velocity, using the actual inward jet bounds of the logarithmic profile.
The velocity allows the normalized graph coefficient `2 / d_B`. -/
theorem exists_bound_iteratedDeriv_layer_interior_leading (N q : ℕ) (m l M Γmin Γmax : ℝ)
    (hM : 0 < M) (hmin : 0 < Γmin) (hmax : Γmin ≤ Γmax) (hmargin : m + l + 10 < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r J : ℝ} {b : ℝ → ℝ},
      0 < ε → ε ≤ Real.exp (-3 / M) → Γmin ≤ Γ → Γ ≤ Γmax → 0 ≤ J →
      ContDiffAt ℝ N b r → (∀ k ≤ N, |iteratedDeriv k b r| ≤ J) → ∀ n ≤ N,
        (1 + Real.log ε⁻¹) ^ q * (ε ^ (-m) *
          |iteratedDeriv n (fun t => layerTaper (-M * Real.log ε⁻¹) t * layerPrimitive Γ t) r|) ≤
            C * ε ^ l ∧
        (1 + Real.log ε⁻¹) ^ q * (ε ^ (-m) *
          |iteratedDeriv n (fun t => b t *
            deriv (fun u => layerTaper (-M * Real.log ε⁻¹) u * layerPrimitive Γ u) t) r|) ≤
            C * J * ε ^ l := by
  obtain ⟨H, hH, p, hjet⟩ := exists_bound_iteratedDeriv_layerPrimitive (N + 1)
    (Γmax := Γmax) hmin
  obtain ⟨K, hK, htaper⟩ :=
    exists_bound_iteratedDeriv_layer_interior N q p m l M Γmax hM (hmin.trans_le hmax) hmargin
  refine ⟨K * H, mul_nonneg hK hH, ?_⟩
  intro ε Γ r J b hε hsmall hlo hhi hJ hb hbjet n hn
  have hΓ := hmin.trans_le hlo
  have hf : ContDiffAt ℝ ∞ (layerPrimitive Γ) r :=
    (contDiffAt_layer_primitive hΓ).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hleft := layerTaper_endpoint_nonpos hε hM hsmall
  have ⟨hp, hv⟩ := htaper hε hsmall hΓ hhi hH hJ hf hb
    (fun hr k hk => by
      rw [Real.rpow_natCast]
      exact hjet Γ r hlo hhi (hr.trans hleft) k hk) hbjet n hn
  exact ⟨hp, hv.trans_eq (by rw [mul_right_comm K J H])⟩

end NLW

end
