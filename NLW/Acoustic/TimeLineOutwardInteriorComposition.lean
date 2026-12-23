module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Uniform smallness of a smooth composition in `Cⁿ`

Theorem 3(ii): the coefficient changes are small with their derivatives by the smooth dependence on
the graph derivatives. This module proves the underlying estimate: for a smooth map `G` on an open
set and a compact set `K` in its domain, `G ∘ f - G ∘ g` is small in `Cⁿ` as soon as `f - g` is
small in `C^{n+1}`, `g` takes values in `K` and has bounded derivatives. The bounds are uniform over
the open domain of `f` and `g`, which need not be bounded.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

/-- Theorem 3(ii): smooth dependence of the coefficients on the graph derivatives, uniformly over an
unbounded domain. -/
theorem exists_timeLineOutwardInterior_comp_close
    {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : E → F} {W : Set E} (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (n : ℕ) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ Ω : Set X, IsOpen Ω → ∀ f g : X → E,
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f Ω →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g Ω →
      (∀ x ∈ Ω, g x ∈ K) →
      (∀ j ≤ n + 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j g x‖ ≤ M) →
      (∀ j ≤ n + 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (fun y ↦ f y - g y) x‖ ≤ ε) →
      ∀ x ∈ Ω, f x ∈ W ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y ↦ G (f y) - G (g y)) x‖ ≤ η := by
  classical
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK' : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hbound : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ y ∈ Metric.cthickening r K, ‖iteratedFDerivWithin ℝ i G W y‖ ≤ c := by
    intro i
    have hc : ContinuousOn (iteratedFDerivWithin ℝ i G W) (Metric.cthickening r K) :=
      (hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hW.uniqueDiffOn).mono hrW
    obtain ⟨c, hc⟩ := hK'.exists_bound_of_continuousOn hc
    exact ⟨max c 0, le_max_right _ _, fun y hy ↦ (hc y hy).trans (le_max_left _ _)⟩
  choose c hc0 hc using hbound
  set CG : ℝ := ∑ i ∈ Finset.range (n + 2), c i with hCG
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun i _ ↦ hc0 i
  set B : ℝ := max M 0 + 2 ^ (n + 1) * max r 1 with hB
  set D : ℝ := max B 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hr1 : (1 : ℝ) ≤ max r 1 := le_max_right _ _
  set Λ : ℝ := (n + 1).factorial * CG * D ^ (n + 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set ε : ℝ := min (r / 2) (η / (Λ + 1)) with hε
  have hε0 : 0 < ε := lt_min (half_pos hr) (div_pos hη (by linarith))
  have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨ε, hε0, fun Ω hΩ f g hf hg hgK hgM hfg ↦ ?_⟩
  set k : X → E := fun x ↦ ε⁻¹ • (f x - g x) with hk
  have hkcd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) k Ω := (hf.sub hg).const_smul _
  have hkbound : ∀ j ≤ n + 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j k x‖ ≤ 1 := by
    intro j hj x hx
    have hcd : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y ↦ f y - g y) x :=
      ((hf.sub hg).contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
    have h : iteratedFDeriv ℝ j k x = ε⁻¹ • iteratedFDeriv ℝ j (fun y ↦ f y - g y) x :=
      iteratedFDeriv_const_smul_apply' hcd
    rw [h, norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, inv_mul_le_one₀ hε0]
    exact hfg j hj x hx
  set S : Set (ℝ × X) := Ioo (-r) r ×ˢ Ω with hS
  have hSo : IsOpen S := isOpen_Ioo.prod hΩ
  set u : ℝ × X → E := fun p ↦ g p.2 + p.1 • k p.2 with hu
  have hsnd : MapsTo (Prod.snd : ℝ × X → X) S Ω := fun p hp ↦ hp.2
  have hgs : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × X ↦ g p.2) S :=
    hg.comp contDiffOn_snd hsnd
  have hks : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × X ↦ k p.2) S :=
    hkcd.comp contDiffOn_snd hsnd
  have hfst : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × X ↦ p.1) S := contDiffOn_fst
  have hucd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u S := hgs.add (hfst.smul hks)
  have huW : MapsTo u S W := by
    intro p hp
    apply hrW
    refine Metric.mem_cthickening_of_dist_le (u p) (g p.2) r K (hgK _ hp.2) ?_
    have hk1 : ‖k p.2‖ ≤ 1 := by
      simpa using hkbound 0 (Nat.zero_le _) p.2 hp.2
    have hs : ‖p.1‖ ≤ r := by
      rw [Real.norm_eq_abs]; exact (abs_lt.mpr hp.1).le
    rw [dist_eq_norm, show u p - g p.2 = p.1 • k p.2 from add_sub_cancel_left _ _, norm_smul]
    exact (mul_le_mul hs hk1 (norm_nonneg _) hr.le).trans_eq (mul_one r)
  have hsnd_bound : ∀ (h : X → E), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h Ω →
      ∀ i ≤ n + 1, ∀ p ∈ S, ∀ b : ℝ, ‖iteratedFDeriv ℝ i h p.2‖ ≤ b →
      ‖iteratedFDerivWithin ℝ i (fun q : ℝ × X ↦ h q.2) S p‖ ≤ b := by
    intro h hh i hi p hp b hb
    have hcomp : (fun q : ℝ × X ↦ h q.2) = h ∘ (ContinuousLinearMap.snd ℝ ℝ X) := rfl
    have hpre : (ContinuousLinearMap.snd ℝ ℝ X) ⁻¹' Ω = univ ×ˢ Ω := by
      ext q; simp
    have hpo : IsOpen ((univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hΩ
    have hpS : p ∈ (univ : Set ℝ) ×ˢ Ω := ⟨mem_univ _, hp.2⟩
    rw [iteratedFDerivWithin_of_isOpen i hSo hp, ← iteratedFDerivWithin_of_isOpen i hpo hpS,
      hcomp, ← hpre, (ContinuousLinearMap.snd ℝ ℝ X).iteratedFDerivWithin_comp_right hh
        hΩ.uniqueDiffOn (hpre ▸ hpo.uniqueDiffOn) hp.2 (by exact_mod_cast hi),
      ]
    change ‖(iteratedFDerivWithin ℝ i h Ω p.2).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ X)‖ ≤ b
    rw [iteratedFDerivWithin_of_isOpen i hΩ hp.2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ ℝ X‖) ≤ 1 :=
      by
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          (fun q ↦ by
            change ‖q.2‖ ≤ 1 * ‖q‖
            rw [one_mul]; exact norm_snd_le q))
    exact (mul_le_mul hb hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      ((norm_nonneg _).trans hb)).trans_eq (mul_one b)
  have hfst_bound : ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ i (fun q : ℝ × X ↦ q.1) S p‖ ≤ max r 1 := by
    intro i p hp
    rw [iteratedFDerivWithin_of_isOpen i hSo hp]
    have hcomp : (fun q : ℝ × X ↦ q.1) = ⇑(ContinuousLinearMap.fst ℝ ℝ X) := rfl
    match i with
    | 0 =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (abs_lt.mpr hp.1).le.trans (le_max_left _ _)
    | 1 =>
      rw [norm_iteratedFDeriv_one, hcomp, ContinuousLinearMap.fderiv]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun q ↦ by
          change ‖q.1‖ ≤ 1 * ‖q‖
          rw [one_mul]; exact norm_fst_le q)).trans hr1
    | i + 2 =>
      have h1 : fderiv ℝ (fun q : ℝ × X ↦ q.1) = fun _ ↦ ContinuousLinearMap.fst ℝ ℝ X := by
        funext q
        rw [hcomp, ContinuousLinearMap.fderiv]
      rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
      simp
  have hubound : ∀ i ≤ n + 1, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ i u S p‖ ≤ B := by
    intro i hi p hp
    have hi' : (i : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
    have hadd : iteratedFDerivWithin ℝ i u S p =
        iteratedFDerivWithin ℝ i (fun q : ℝ × X ↦ g q.2) S p +
          iteratedFDerivWithin ℝ i (fun q : ℝ × X ↦ q.1 • k q.2) S p :=
      iteratedFDerivWithin_add_apply ((hgs p hp).of_le hi') (((hfst.smul hks) p hp).of_le hi')
        hSo.uniqueDiffOn hp
    rw [hadd, hB]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hsnd_bound g hg i hi p hp _ ((hgM i hi p.2 hp.2).trans (le_max_left _ _))
    · refine (norm_iteratedFDerivWithin_smul_le hfst hks hSo.uniqueDiffOn hp hi').trans ?_
      calc (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) *
              ‖iteratedFDerivWithin ℝ m (fun q : ℝ × X ↦ q.1) S p‖ *
              ‖iteratedFDerivWithin ℝ (i - m) (fun q : ℝ × X ↦ k q.2) S p‖)
          ≤ ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * max r 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have h2 := hsnd_bound k hkcd (i - m) ((Nat.sub_le _ _).trans hi) p hp 1
              (hkbound _ ((Nat.sub_le _ _).trans hi) _ hp.2)
            refine (mul_le_mul (mul_le_mul_of_nonneg_left (hfst_bound m p hp) (by positivity)) h2
              (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        _ = 2 ^ i * max r 1 := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose i
        _ ≤ 2 ^ (n + 1) * max r 1 := by
            gcongr
            norm_num
  set Ψ : ℝ × X → F := G ∘ u with hΨ
  have hΨcd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Ψ S :=
    (hG.of_le (by exact_mod_cast le_top)).comp hucd huW
  have hΨbound : ∀ m ≤ n + 1, ∀ p ∈ S, ‖iteratedFDeriv ℝ m Ψ p‖ ≤ Λ := by
    intro m hm p hp
    rw [← iteratedFDerivWithin_of_isOpen m hSo hp]
    have hmem : u p ∈ Metric.cthickening r K := by
      refine Metric.mem_cthickening_of_dist_le (u p) (g p.2) r K (hgK _ hp.2) ?_
      have hk1 : ‖k p.2‖ ≤ 1 := by simpa using hkbound 0 (Nat.zero_le _) p.2 hp.2
      have hs : ‖p.1‖ ≤ r := by
        rw [Real.norm_eq_abs]; exact (abs_lt.mpr hp.1).le
      rw [dist_eq_norm, show u p - g p.2 = p.1 • k p.2 from add_sub_cancel_left _ _, norm_smul]
      exact (mul_le_mul hs hk1 (norm_nonneg _) hr.le).trans_eq (mul_one r)
    have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := G) (f := u) (n := m)
      (s := S) (t := W) (x := p) (N := ((n + 1 : ℕ) : WithTop ℕ∞)) (C := CG) (D := D)
      (hG.of_le (by exact_mod_cast le_top)) hucd (by exact_mod_cast hm) hW.uniqueDiffOn
      hSo.uniqueDiffOn huW hp
      (fun i hi ↦ (hc i (u p) hmem).trans (Finset.single_le_sum (f := c) (fun i _ ↦ hc0 i)
        (Finset.mem_range.mpr (by omega))))
      (fun i hi1 hi ↦ (hubound i (hi.trans hm) p hp).trans
        ((le_max_left B 1).trans (le_self_pow₀ hD1 (by omega))))
    refine h.trans ?_
    rw [hΛ]
    gcongr
  intro x hx
  have h0S : ((0 : ℝ), x) ∈ S := ⟨⟨neg_lt_zero.mpr hr, hr⟩, hx⟩
  have hεS : (ε, x) ∈ S := ⟨⟨(neg_lt_zero.mpr hr).trans hε0, hεr⟩, hx⟩
  have hfu : ∀ y, u (ε, y) = f y := fun y ↦ by
    simp only [hu, hk, smul_inv_smul₀ hε0.ne']
    abel
  have hgu : ∀ y, u (0, y) = g y := fun y ↦ by simp [hu]
  refine ⟨hfu x ▸ huW hεS, fun j hj ↦ ?_⟩
  have hj1 : j ≤ n + 1 := hj.trans (Nat.le_succ n)
  have hj' : (j : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj1
  have hsection : ∀ s ∈ Ioo (-r) r, ContDiffAt ℝ (j : WithTop ℕ∞) (fun y ↦ Ψ (s, y)) x ∧
      iteratedFDeriv ℝ j (fun y ↦ Ψ (s, y)) x =
        (iteratedFDeriv ℝ j Ψ (s, x)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ X) := by
    intro s hs
    have hsx : (s, x) ∈ S := ⟨hs, hx⟩
    refine ⟨((hΨcd.contDiffAt (hSo.mem_nhds hsx)).of_le hj').comp x
      (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
    set T : Set (ℝ × X) := (fun q ↦ (s, (0 : X)) + q) ⁻¹' S with hT
    have hTo : IsOpen T := hSo.preimage (continuous_const.add continuous_id)
    have hpre : (ContinuousLinearMap.inr ℝ ℝ X) ⁻¹' T = Ω := by
      ext y
      simp [hT, hS, hs.1, hs.2]
    have hxT : (ContinuousLinearMap.inr ℝ ℝ X) x ∈ T := by
      have : x ∈ (ContinuousLinearMap.inr ℝ ℝ X) ⁻¹' T := hpre.symm ▸ hx
      exact this
    have hfT : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ Ψ ((s, (0 : X)) + q)) T :=
      hΨcd.comp (contDiffOn_const.add contDiffOn_id) (fun q hq ↦ hq)
    have hcomp : (fun y ↦ Ψ (s, y)) =
        (fun q ↦ Ψ ((s, (0 : X)) + q)) ∘ (ContinuousLinearMap.inr ℝ ℝ X) := by
      funext y
      simp
    have h := (ContinuousLinearMap.inr ℝ ℝ X).iteratedFDerivWithin_comp_right hfT
      hTo.uniqueDiffOn (hpre.symm ▸ hΩ.uniqueDiffOn) hxT (i := j) hj'
    rw [hpre, ← hcomp, iteratedFDerivWithin_of_isOpen j hΩ hx,
      iteratedFDerivWithin_of_isOpen j hTo hxT, iteratedFDeriv_comp_add_left] at h
    rw [h]
    congr 2
    simp
  have h0I : (0 : ℝ) ∈ Ioo (-r) r := h0S.1
  have hεI : ε ∈ Ioo (-r) r := hεS.1
  have heq : (fun y ↦ G (f y) - G (g y)) = (fun y ↦ Ψ (ε, y)) - fun y ↦ Ψ (0, y) := by
    funext y
    simp only [Pi.sub_apply, hΨ, Function.comp_apply, hfu, hgu]
  rw [heq, iteratedFDeriv_sub_apply (hsection ε hεI).1 (hsection 0 h0I).1,
    (hsection ε hεI).2, (hsection 0 h0I).2]
  have hmvt : ‖iteratedFDeriv ℝ j Ψ (ε, x) - iteratedFDeriv ℝ j Ψ (0, x)‖ ≤ Λ * ε := by
    have hseg : segment ℝ ((0 : ℝ), x) (ε, x) ⊆ S := by
      rintro p ⟨a, b, ha, hb, hab, rfl⟩
      have h2 : (a • ((0 : ℝ), x) + b • (ε, x)).2 = x := by
        simp [← add_smul, hab]
      have h1 : (a • ((0 : ℝ), x) + b • (ε, x)).1 = b * ε := by simp
      refine ⟨?_, by rw [h2]; exact hx⟩
      rw [h1]
      have hb1 : b ≤ 1 := by linarith
      refine ⟨(neg_lt_zero.mpr hr).trans_le (mul_nonneg hb hε0.le), ?_⟩
      exact (mul_le_of_le_one_left hε0.le hb1).trans_lt hεr
    have h := (convex_segment ((0 : ℝ), x) (ε, x)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := iteratedFDeriv ℝ j Ψ) (C := Λ)
      (fun p hp ↦ (hΨcd.contDiffAt (hSo.mem_nhds (hseg hp))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_of_le hj))
      (fun p hp ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hΨbound (j + 1) (Nat.succ_le_succ hj) p (hseg hp))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    refine h.trans_eq ?_
    congr 1
    rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_def, norm_zero,
      Real.norm_of_nonneg hε0.le, max_eq_left hε0.le]
  have hsubcomp : (iteratedFDeriv ℝ j Ψ (ε, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ X) -
      (iteratedFDeriv ℝ j Ψ (0, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ X) =
      (iteratedFDeriv ℝ j Ψ (ε, x) - iteratedFDeriv ℝ j Ψ (0, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ X) := by
    ext m
    simp
  rw [hsubcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ X‖) ≤ 1 :=
    by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)
  refine (mul_le_mul hmvt hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg hΛ0 hε0.le)).trans ?_
  rw [mul_one]
  have h1 : ε ≤ η / (Λ + 1) := min_le_right _ _
  rw [le_div_iff₀ (by linarith)] at h1
  linarith

end NLW
