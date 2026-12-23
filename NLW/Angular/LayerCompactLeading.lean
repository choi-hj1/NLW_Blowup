module

public import NLW.Angular.LayerProfileRoot
public import NLW.Angular.ProfileSeminorm

import all NLW.Angular.LayerLeadingDecay
import NLW.Angular.LayerRootJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Order.Compact

/-! # Uniform leading-layer jets on the bounded positive interval

Compactness in the coefficient and radial variables bounds the outer
derivatives. Uniform bounds on the derivatives of the slow coefficient
then control the pullback to the profile domain.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW.SlowProfile

private theorem compact_outer_norm_bound {lo hi R : ℝ} (hlo : 0 < lo)
    {g : ℝ × ℝ → ℝ} (hg : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ g p) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ p ∈ Icc lo hi ×ˢ Icc 0 R,
      ‖iteratedFDeriv ℝ j g p‖ ≤ C := by
  let K : Set (ℝ × ℝ) := Icc lo hi ×ˢ Icc 0 R
  let F : ℝ × ℝ → ℝ := fun p ↦ ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j g p‖
  have hF : ContinuousOn F K := by
    refine continuousOn_finsetSum _ ?_
    intro j _
    exact fun p hp ↦ ((hg p (hlo.trans_le hp.1.1)).continuousAt_iteratedFDeriv
      (by simp : (j : ℕ∞ω) ≤ ∞)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image hF
  refine ⟨max C 0, le_max_right _ _, fun j hj p hp ↦ ?_⟩
  have hsum : ‖iteratedFDeriv ℝ j g p‖ ≤ F p :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (iteratedFDeriv ℝ k g p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact hsum.trans ((hC (mem_image_of_mem F hp)).trans (le_max_left _ _))

variable {ι : Type} (Γ : ι → ℝ × ℝ → ℝ)
  (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {lo hi : ℝ} (hlo : 0 < lo)
  (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi)
  (B : ℕ → ℝ) (hB : ∀ j, 1 ≤ j → ∀ i y, ‖iteratedFDeriv ℝ j (Γ i) y‖ ≤ B j)

include hΓ hlo hbox B hB in
private theorem compact_pullback_norm_bound {g : ℝ × ℝ → ℝ}
    (hg : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ g p) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : ProfilePoint), 0 ≤ z.1 → z.1 ≤ R →
      ‖iteratedFDeriv ℝ n (fun x : ProfilePoint ↦ g (Γ i x.2, x.1)) z‖ ≤ C := by
  obtain ⟨C, hC, H⟩ := compact_outer_norm_bound (hi := hi) (R := R) hlo hg n
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |B j|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨(n.factorial : ℝ) * C * D ^ n,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hD) _),
    fun i z hz hR ↦ ?_⟩
  let T : ProfilePoint → ℝ × ℝ := fun x ↦ (Γ i x.2, x.1)
  let P : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (0 : ℝ)
  have hP : IsOpen P := isOpen_Ioi.preimage continuous_fst
  have hT : ContDiff ℝ ∞ T := ((hΓ i).comp contDiff_snd).prodMk contDiff_fst
  have hmap : range T ⊆ P := by
    rintro _ ⟨x, rfl⟩
    exact hlo.trans_le (hbox i x.2).1
  have hs : ContDiffOn ℝ ∞ g P := fun p hp ↦ (hg p hp).contDiffWithinAt
  change ‖iteratedFDeriv ℝ n (g ∘ T) z‖ ≤ _
  refine norm_iteratedFDeriv_comp_le' hmap hP.uniqueDiffOn hs hT (by simp) z
    (C := C) (D := D) (fun j hj ↦ ?_) (fun j hj hjn ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen j hP (hmap (mem_range_self z))]
    exact H j hj (T z) ⟨hbox i z.2, hz, hR⟩
  · change ‖iteratedFDeriv ℝ j
      (fun x : ProfilePoint ↦ ((Γ i ∘ Prod.snd) x, x.1)) z‖ ≤ D ^ j
    rw [iteratedFDeriv_prodMk ((hΓ i).comp contDiff_snd).contDiffAt
      contDiff_fst.contDiffAt (by simp)]
    refine (ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hD)
      (fun v ↦ ?_)).trans ?_
    · rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
      refine ⟨?_, ?_⟩
      · have hBj : B j ≤ D :=
          (le_abs_self _).trans ((Finset.single_le_sum (f := fun k ↦ |B k|)
            (fun k _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).trans
            (le_add_of_nonneg_left zero_le_one))
        exact (ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((norm_iteratedFDeriv_snd_comp_le (hΓ i) z j).trans
              ((hB j hj i z.2).trans hBj))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      · exact (ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_fst_le z hj).trans hD)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    · simpa only [pow_one] using pow_le_pow_right₀ hD hj

include B hB

/-- The leading velocity has uniformly bounded slow jet seminorms on `[0, R]`,
with constants independent of the lower endpoints of the profile domains. -/
theorem exists_uniform_jetSeminorm_layerProfileU₀_le_on_Icc (R : ℝ) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (a : ℝ) (x : profileDomain a), 0 ≤ x.val.1 → x.val.1 ≤ R →
      (layerProfileU₀ a (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).jetSeminorm n j x ≤ C := by
  obtain ⟨C, hC, H⟩ := compact_pullback_norm_bound Γ hΓ hlo hbox B hB
    (fun p hp ↦ contDiffAt_layer_root (r := p.2) hp) R n
  refine ⟨C, hC, fun i a x hx hR ↦ ?_⟩
  rw [layerProfileU₀, jetSeminorm_zeroMode_ambient
    (contDiff_layerProfileRoot (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1))]
  exact H i x.val hx hR

/-- The inward-normalized leading potential has uniformly bounded slow jet
seminorms on `[0, R]`, independently of the lower endpoints of the domains. -/
theorem exists_uniform_jetSeminorm_layerProfileH₀_le_on_Icc (R : ℝ) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (a : ℝ) (x : profileDomain a), 0 ≤ x.val.1 → x.val.1 ≤ R →
      (layerProfileH₀ a (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).jetSeminorm n j x ≤ C := by
  obtain ⟨C, hC, H⟩ := compact_pullback_norm_bound Γ hΓ hlo hbox B hB
    (fun p hp ↦ contDiffAt_layer_primitive (r := p.2) hp) R n
  refine ⟨C, hC, fun i a x hx hR ↦ ?_⟩
  rw [layerProfileH₀, jetSeminorm_zeroMode_ambient
    (contDiff_layerProfilePrimitive (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1))]
  exact H i x.val hx hR

end NLW.SlowProfile
