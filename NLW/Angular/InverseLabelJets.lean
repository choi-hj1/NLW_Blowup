module

public import NLW.Angular.ForcedWave

import NLW.Angular.IncidentComposition
import NLW.Angular.LabelComposition
import NLW.Angular.LabelInverse
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.NormNum

/-! # Uniform jets of the time-preserving Burgers inverse label

The spatial foot is affine. The positive-order angular jets are controlled by
the ordered-partition composition formula on the noncrossing strip.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

private abbrev LabelDomain := ℝ × (ℝ × ℝ) × ℝ

private theorem norm_iteratedFDeriv_affine_label_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : LabelDomain →L[ℝ] F) (c : F) {m : ℕ} (hm : 0 < m) (p : LabelDomain) :
    ‖iteratedFDeriv ℝ m (fun q => L q + c) p‖ ≤ ‖L‖ := by
  rw [iteratedFDeriv_add_const_apply hm c]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [← norm_iteratedFDeriv_fderiv]
  have hL : fderiv ℝ (fun q => L q) = fun _ => L := funext fun _ => L.fderiv
  rw [hL]
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- The time-preserving inverse characteristic label is smooth on the closed time slab
when the angular displacement parameter stays in the open noncrossing strip. -/
theorem contDiffOn_burgCharacteristicLabel_with_time
    {b n κ₀ : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hsmall : ∀ p : ℝ × (ℝ × ℝ) × ℝ, κ₀ ≤ p.1 →
      |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × ℝ => (p.1, burgCharacteristicLabel b n v a p))
      (Ici κ₀ ×ˢ univ) := by
  intro p hp
  let foot := fun q : LabelDomain => q.2.1 - (q.1 - 1) • v
  have hfoot : ContDiffAt ℝ ∞ foot p := by
    dsimp only [foot]
    fun_prop
  have harg : ContDiffAt ℝ ∞ (fun q : LabelDomain =>
      (n * a (foot q) * burgIntegral b q.1, q.2.2)) p :=
    ((contDiffAt_const.mul (ha.contDiffAt.comp p hfoot)).mul
      ((contDiff_burgIntegral b).contDiffAt.comp p contDiffAt_fst)).prodMk contDiffAt_snd.snd
  have hangle := (cont_diff_at_burg_inverse (hsmall p hp.1)).comp p harg
  exact (contDiffAt_fst.prodMk (hfoot.prodMk hangle)).contDiffWithinAt

/-- All positive-order within Fréchet derivatives of the time-preserving inverse
characteristic label are uniformly bounded on the closed time slab. The amplitude
has bounded jets globally and the angular displacement parameter stays in the quarter strip. -/
theorem exists_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time
    {b n κ₀ : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ} (hb : 0 < b)
    (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ i : ℕ, ∃ A ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ i a y‖ ≤ A)
    (hsmall : ∀ p : ℝ × (ℝ × ℝ) × ℝ, κ₀ ≤ p.1 →
      |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| ≤ 1 / 4) :
    ∀ m : ℕ, 0 < m → ∃ C ≥ (0 : ℝ), ∀ p ∈ Ici κ₀ ×ˢ univ,
      ‖iteratedFDerivWithin ℝ m
        (fun q : ℝ × (ℝ × ℝ) × ℝ => (q.1, burgCharacteristicLabel b n v a q))
        (Ici κ₀ ×ˢ univ) p‖ ≤ C := by
  let D : Set LabelDomain := Ici κ₀ ×ˢ univ
  let t := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)
  let spaceAngle := ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ)
  let θ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp spaceAngle
  let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp spaceAngle - t.smulRight v
  let foot : LabelDomain → ℝ × ℝ := fun p => L p + v
  have hfootEq (p : LabelDomain) : foot p = p.2.1 - (p.1 - 1) • v := by
    change p.2.1 - p.1 • v + v = p.2.1 - (p.1 - 1) • v
    rw [sub_smul, one_smul]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    ac_rfl
  let amp : LabelDomain → ℝ := fun p => n * a (foot p)
  let J : LabelDomain → ℝ := fun p => burgIntegral b (t p)
  let u : LabelDomain → ℝ := fun p => amp p * J p
  let arg : LabelDomain → ℝ × ℝ := fun p => (u p, θ p)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Ici κ₀).prod uniqueDiffOn_univ
  have hfoot : ContDiff ℝ ∞ foot := L.contDiff.add contDiff_const
  have hamp : ContDiff ℝ ∞ amp := contDiff_const.mul (ha.comp hfoot)
  have hJ : ContDiff ℝ ∞ J := (contDiff_burgIntegral b).comp t.contDiff
  have hu : ContDiff ℝ ∞ u := hamp.mul hJ
  have harg : ContDiff ℝ ∞ arg := hu.prodMk θ.contDiff
  have hampJet (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ p ∈ D,
      ‖iteratedFDeriv ℝ i amp p‖ ≤ A * (fun _ => (1 : ℝ)) p := by
    let f : ℝ × ℝ → ℝ := fun z => n * a (z + v)
    have hshift : ContDiff ℝ ∞ (fun z => a (z + v)) :=
      ha.comp (contDiff_id.add contDiff_const)
    have hf : ContDiff ℝ ∞ f := contDiff_const.mul hshift
    obtain ⟨A, hA, hbound⟩ := haJet i
    refine ⟨(‖n‖ * A) * ‖L‖ ^ i, by positivity, ?_⟩
    intro p _
    change ‖iteratedFDeriv ℝ i (f ∘ L) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hf p (by simp), mul_one]
    have hfNorm : ‖iteratedFDeriv ℝ i f (L p)‖ ≤ ‖n‖ * A := by
      change ‖iteratedFDeriv ℝ i (fun z => n • a (z + v)) (L p)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hshift.contDiffAt.of_le (by simp)),
        iteratedFDeriv_comp_add_right, norm_smul]
      exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
    refine ((iteratedFDeriv ℝ i f (L p)).norm_compContinuousLinearMap_le
      (fun _ => L)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hfNorm (pow_nonneg (norm_nonneg _) _)
  have hJJet (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ p ∈ D, ‖iteratedFDeriv ℝ i J p‖ ≤ A := by
    obtain ⟨A, hA, hbound⟩ := exists_bound_iteratedFDeriv_burgIntegral_comp t κ₀ hb i
    exact ⟨A, hA, fun p hp => hbound p hp.1⟩
  have huJet := exists_bound_iteratedFDeriv_mul_of_weight (s := D) isOpen_univ
    (subset_univ D) hamp.contDiffOn hJ.contDiffOn (fun _ _ => zero_le_one) hampJet hJJet
  have hargJet (i : ℕ) (hi : 0 < i) : ∃ A ≥ (0 : ℝ), ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ i arg D p‖ ≤ A := by
    obtain ⟨A, hA, hbound⟩ := huJet i
    refine ⟨max A ‖θ‖, hA.trans (le_max_left _ _), fun p hp => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hD (harg.contDiffAt.of_le (by simp)) hp]
    change ‖iteratedFDeriv ℝ i (fun q => (u q, θ q)) p‖ ≤ _
    rw [iteratedFDeriv_prodMk hu.contDiffAt θ.contDiff.contDiffAt (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    refine max_le_max (by simpa only [mul_one] using hbound p hp) ?_
    simpa only [add_zero] using norm_iteratedFDeriv_affine_label_le θ 0 hi p
  let T : Set (ℝ × ℝ) := {z | |z.1| < 1}
  have hT : IsOpen T := isOpen_lt continuous_fst.abs continuous_const
  have hinv : ContDiffOn ℝ ∞ burgInverse T :=
    fun _ hz => (cont_diff_at_burg_inverse hz).contDiffWithinAt
  have hquarter (p : LabelDomain) (hp : p ∈ D) : |(arg p).1| ≤ 1 / 4 := by
    change |n * a (foot p) * burgIntegral b p.1| ≤ 1 / 4
    rw [hfootEq]
    exact hsmall p hp.1
  have hmap : MapsTo arg D T := fun p hp => (hquarter p hp).trans_lt (by norm_num)
  let angle := burgInverse ∘ arg
  have hangle : ContDiffOn ℝ ∞ angle D := hinv.comp harg.contDiffOn hmap
  intro m hm
  choose A hA hAbound using exists_bound_iteratedFDeriv_burg_inverse
  choose B hB hBbound using hargJet
  let C := ∑ c : OrderedFinpartition m, A c.length (c.length_pos hm) *
    ∏ j : Fin c.length, B (c.partSize j) (c.partSize_pos j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun c _ =>
    mul_nonneg (hA _ _) (Finset.prod_nonneg fun j _ => hB _ _)
  have hangleJet (p : LabelDomain) (hp : p ∈ D) :
      ‖iteratedFDerivWithin ℝ m angle D p‖ ≤ C := by
    refine (norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
      ((hinv _ (hmap hp)).of_le (by simp)) ((harg.contDiffOn p hp).of_le (by simp))
      hT.uniqueDiffOn hD hp hmap).trans ?_
    refine Finset.sum_le_sum fun c _ => mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hA _ _)
    · rw [iteratedFDerivWithin_of_isOpen _ hT (hmap hp)]
      exact hAbound _ _ _ (hquarter p hp)
    · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => hBbound _ _ p hp)
  refine ⟨max ‖t‖ (max ‖L‖ C), (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro p hp
  have hlabel : (fun q : LabelDomain => (q.1, burgCharacteristicLabel b n v a q)) =
      fun q => (t q, (foot q, angle q)) := by
    funext q
    simp only [burgCharacteristicLabel, angle, Function.comp_apply, arg, u, amp, J, hfootEq]
    rfl
  have ht : ContDiff ℝ ∞ (fun q => t q) := t.contDiff
  rw [hlabel, iteratedFDerivWithin_prodMk ht.contDiffWithinAt
    ((hfoot.contDiffOn p hp).prodMk (hangle p hp)) hD hp (by simp),
    iteratedFDerivWithin_prodMk (hfoot.contDiffOn p hp) (hangle p hp) hD hp (by simp),
    ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  have htJet : ‖iteratedFDerivWithin ℝ m (fun q => t q) D p‖ ≤ ‖t‖ := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hD (ht.contDiffAt.of_le (by simp)) hp]
    simpa only [add_zero] using norm_iteratedFDeriv_affine_label_le t 0 hm p
  have hfootJet : ‖iteratedFDerivWithin ℝ m foot D p‖ ≤ ‖L‖ := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hD (hfoot.contDiffAt.of_le (by simp)) hp]
    exact norm_iteratedFDeriv_affine_label_le L v hm p
  exact max_le_max htJet (max_le_max hfootJet (hangleJet p hp))

end NLW
