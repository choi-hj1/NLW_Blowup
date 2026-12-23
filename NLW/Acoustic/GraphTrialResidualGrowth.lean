module

public import NLW.Acoustic.GraphTrialClockPullback

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Spatial derivative growth of the smoothed graph residual -/

public section

namespace NLW

open Set Function Filter ContinuousLinearMap
open scoped ContDiff BigOperators RealInnerProductSpace Topology

section Bounds

variable {I X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A family of smooth germs with a fixed number of uniformly bounded input
derivatives. Only orders above that number carry a scale cost. -/
private def InputJets (ρ : I → ℝ) (x : I → X) (k : ℕ) (f : I → X → Y) : Prop :=
  (∀ i, ContDiffAt ℝ ∞ (f i) (x i)) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ‖iteratedFDeriv ℝ n (f i) (x i)‖ ≤ C * ρ i ^ (n - k)

namespace InputJets

variable {ρ : I → ℝ} {x : I → X} {k : ℕ} {f : I → X → Y} {g : I → X → Z}

private theorem weaken {l : ℕ} (hf : InputJets ρ x k f) (hρ : ∀ i, 1 ≤ ρ i)
    (hl : l ≤ k) : InputJets ρ x l f := by
  refine ⟨hf.1, fun n ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 n
  exact ⟨C, hC, fun i ↦ (h i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ i) (by omega)) hC)⟩

private theorem diff (hf : InputJets ρ x (k + 1) f) :
    InputJets ρ x k (fun i ↦ fderiv ℝ (f i)) := by
  refine ⟨fun i ↦ (hf.1 i).fderiv_right (by simp), fun n ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 (n + 1)
  exact ⟨C, hC, fun i ↦ by
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Nat.add_sub_add_right] using h i⟩

private theorem const {c : I → Y} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B)
    (hρ : ∀ i, 0 ≤ ρ i) : InputJets ρ x k (fun i _ ↦ c i) := by
  refine ⟨fun _ ↦ contDiffAt_const, fun n ↦ ⟨B, hB, fun i ↦ ?_⟩⟩
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hc i
  | succ n =>
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
    exact mul_nonneg hB (pow_nonneg (hρ i) _)

private theorem fixed (hρ : ∀ i, 0 ≤ ρ i) (w : Y) :
    InputJets ρ x k (fun _ _ ↦ w) :=
  const (norm_nonneg w) (fun _ ↦ le_rfl) hρ

private theorem map (hf : InputJets ρ x k f) (L : Y →L[ℝ] Z) :
    InputJets ρ x k (fun i ↦ L ∘ f i) := by
  refine ⟨fun i ↦ L.contDiff.contDiffAt.comp _ (hf.1 i), fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 n
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun i ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_left (hf.1 i) (by simp), mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg L))

private theorem bilinear (hf : InputJets ρ x k f) (hg : InputJets ρ x k g)
    (hρ : ∀ i, 1 ≤ ρ i) (B : Y →L[ℝ] Z →L[ℝ] W) :
    InputJets ρ x k (fun i y ↦ B (f i y) (g i y)) := by
  classical
  choose A hA ha using hf.2
  choose C hC hc using hg.2
  refine ⟨fun i ↦ B.isBoundedBilinearMap.contDiff.contDiffAt.comp _ ((hf.1 i).prodMk (hg.1 i)),
    fun n ↦ ?_⟩
  let D := fun j : ℕ ↦ (n.choose j : ℝ) * A j * C (n - j)
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (n + 1), D j,
    mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j)) (hC (n - j))),
    fun i ↦ ?_⟩
  obtain ⟨s₀, hs₀, hfs₀⟩ := (hf.1 i).contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t₀, ht₀, hgs₀⟩ := (hg.1 i).contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨s, hss, hs, hi⟩ := mem_nhds_iff.mp hs₀
  obtain ⟨t, htt, ht, hit⟩ := mem_nhds_iff.mp ht₀
  have hfs := hfs₀.mono hss
  have hgs := hgs₀.mono htt
  have hu := hs.inter ht
  have hx : x i ∈ s ∩ t := ⟨hi, hit⟩
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono inter_subset_left) (hgs.mono inter_subset_right) hu.uniqueDiffOn hx
    (n := n) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hu hx] at h
  refine h.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (n.choose j : ℝ) * (A j * ρ i ^ (j - k)) *
        (C (n - j) * ρ i ^ (n - j - k)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (ha j i) (Nat.cast_nonneg _)) (hc (n - j) i)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hA j) (pow_nonneg (zero_le_one.trans (hρ i)) _)))
    _ = D j * ρ i ^ ((j - k) + (n - j - k)) := by rw [pow_add]; dsimp [D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ i) (by omega))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j)) (hC (n - j)))

private theorem applyCLM {f : I → X → Y →L[ℝ] Z} {g : I → X → Y}
    (hf : InputJets ρ x k f) (hg : InputJets ρ x k g) (hρ : ∀ i, 1 ≤ ρ i) :
    InputJets ρ x k (fun i y ↦ f i y (g i y)) :=
  hf.bilinear hg hρ (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ Z))

private theorem prod (hf : InputJets ρ x k f) (hg : InputJets ρ x k g) (hρ : ∀ i, 0 ≤ ρ i) :
    InputJets ρ x k (fun i y ↦ (f i y, g i y)) := by
  refine ⟨fun i ↦ (hf.1 i).prodMk (hg.1 i), fun n ↦ ?_⟩
  obtain ⟨A, hA, ha⟩ := hf.2 n
  obtain ⟨B, hB, hb⟩ := hg.2 n
  refine ⟨max A B, hA.trans (le_max_left _ _), fun i ↦ ?_⟩
  rw [iteratedFDeriv_prodMk (hf.1 i) (hg.1 i) (by simp), ContinuousMultilinearMap.opNorm_prod,
    max_mul_of_nonneg _ _ (pow_nonneg (hρ i) _)]
  exact max_le_max (ha i) (hb i)

private theorem comp_zero (hf : InputJets ρ x 0 f) (hρ : ∀ i, 1 ≤ ρ i)
    {u : Y → Z} {s K : Set Y} (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hu : ContDiffOn ℝ ∞ u s) (hfK : ∀ i, f i (x i) ∈ K) :
    InputJets ρ x 0 (fun i ↦ u ∘ f i) := by
  classical
  have hb (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j u s y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image
      ((hu.continuousOn_iteratedFDerivWithin (by simp : (j : ℕ∞ω) ≤ ∞) hs.uniqueDiffOn).norm.mono hKs)
    exact ⟨max 0 B, le_max_left _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hb using hb
  choose A hA ha using hf.2
  refine ⟨fun i ↦ (hu.contDiffAt (hs.mem_nhds (hKs (hfK i)))).comp _ (hf.1 i), fun n ↦ ?_⟩
  let C := ∑ j ∈ Finset.range (n + 1), B j
  let D := 1 + ∑ j ∈ Finset.range (n + 1), A j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hB j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hA j)
  refine ⟨n.factorial * C * D ^ n, by positivity, fun i ↦ ?_⟩
  have hfi : ContDiffAt ℝ ∞ (f i) (x i) := hf.1 i
  obtain ⟨t₀, ht₀, hft₀⟩ := hfi.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, htt, ht, hxt⟩ := mem_nhds_iff.mp ht₀
  have hft := hft₀.mono htt
  let v := t ∩ (f i) ⁻¹' s
  have hv : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    exact fun y hy ↦ inter_mem (ht.mem_nhds hy.1)
      ((hft.continuousOn.continuousAt (ht.mem_nhds hy.1)).preimage_mem_nhds (hs.mem_nhds hy.2))
  have hxv : x i ∈ v := ⟨hxt, hKs (hfK i)⟩
  have h := norm_iteratedFDerivWithin_comp_le (hu.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    (hft.mono inter_subset_left) (n := n) le_rfl hs.uniqueDiffOn hv.uniqueDiffOn (fun _ hy ↦ hy.2) hxv
    (C := C) (D := D * ρ i)
    (fun j hj ↦ (hb j _ (hfK i)).trans
      (Finset.single_le_sum (fun l _ ↦ hB l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) (by
      intro j hj hjn
      rw [iteratedFDerivWithin_of_isOpen _ hv hxv, mul_pow]
      refine (ha j i).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (hρ i)) _))
      calc
        A j ≤ ∑ l ∈ Finset.range (n + 1), A l :=
          Finset.single_le_sum (fun l _ ↦ hA l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
        _ ≤ D := le_add_of_nonneg_left zero_le_one
        _ ≤ D ^ j := by simpa only [pow_one] using pow_le_pow_right₀ hD hj)
  change ‖iteratedFDerivWithin ℝ n (u ∘ f i) v (x i)‖ ≤ _ at h
  rw [iteratedFDerivWithin_of_isOpen _ hv hxv] at h
  simpa only [mul_pow, Nat.sub_zero, mul_assoc] using h

private theorem comp {f : I → X → ℝ} {u : ℝ → Z} {s K : Set ℝ} (hf : InputJets ρ x k f)
    (hρ : ∀ i, 1 ≤ ρ i) (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hu : ContDiffOn ℝ ∞ u s) (hfK : ∀ i, f i (x i) ∈ K) :
    InputJets ρ x k (fun i ↦ u ∘ f i) := by
  induction k generalizing Z with
  | zero => exact hf.comp_zero hρ hs hK hKs hu hfK
  | succ k ih =>
    have hsmooth (i : I) := (hu.contDiffAt (hs.mem_nhds (hKs (hfK i)))).comp _ (hf.1 i)
    have hd := ih (hf.weaken hρ (Nat.le_succ k))
      (hu.fderiv_of_isOpen (m := ∞) hs (by simp))
    have hb := (hd.bilinear hf.diff hρ (ContinuousLinearMap.compL ℝ X ℝ Z))
    refine ⟨hsmooth, fun n ↦ ?_⟩
    cases n with
    | zero =>
      obtain ⟨C, hC, hc⟩ := (hf.weaken hρ (Nat.zero_le _)).comp_zero hρ hs hK hKs hu hfK |>.2 0
      exact ⟨C, hC, fun i ↦ by simpa only [Nat.zero_sub] using hc i⟩
    | succ n =>
      obtain ⟨C, hC, hc⟩ := hb.2 n
      refine ⟨C, hC, fun i ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (u ∘ f i) =ᶠ[𝓝 (x i)]
          (fun y ↦ (fderiv ℝ u (f i y)).comp (fderiv ℝ (f i) y)) := by
        have hfi := (hf.1 i).continuousAt.preimage_mem_nhds (hs.mem_nhds (hKs (hfK i)))
        have hOne : ContDiffAt ℝ 1 (f i) (x i) := (hf.1 i).of_le (by simp)
        filter_upwards [hfi, hOne.eventually (by simp)] with y hy hfy
        exact fderiv_comp y ((hu.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp))
          (hfy.differentiableAt (by simp))
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      simpa only [Nat.add_sub_add_right, Function.comp_apply, ContinuousLinearMap.compL_apply]
        using hc i

private theorem of_eventuallyEq {f' : I → X → Y} (hf : InputJets ρ x k f)
    (he : ∀ i, f' i =ᶠ[𝓝 (x i)] f i) : InputJets ρ x k f' := by
  refine ⟨fun i ↦ (hf.1 i).congr_of_eventuallyEq (he i), fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 n
  exact ⟨C, hC, fun i ↦ by rw [((he i).iteratedFDeriv ℝ n).eq_of_nhds]; exact hc i⟩

private theorem affine {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {y : I → D} {L : D →L[ℝ] X} {b : I → X}
    (hf : InputJets ρ (fun i ↦ b i + L (y i)) k f) :
    InputJets ρ y k (fun i d ↦ f i (b i + L d)) := by
  refine ⟨fun i ↦ (hf.1 i).comp (y i)
    (f := fun z ↦ b i + L z) (contDiffAt_const.add L.contDiff.contDiffAt), fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hf.2 n
  refine ⟨C * ‖L‖ ^ n, by positivity, fun i ↦ ?_⟩
  let F : X → Y := fun z ↦ f i (b i + z)
  have hF : ContDiffAt ℝ ∞ F (L (y i)) :=
    (hf.1 i).comp _ (contDiffAt_const.add contDiffAt_id)
  change ‖iteratedFDeriv ℝ n (F ∘ L) (y i)‖ ≤ _
  obtain ⟨s₀, hs₀, hfs₀⟩ := hF.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨s, hss, hs, hxs⟩ := mem_nhds_iff.mp hs₀
  have ht : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfs₀.mono hss) hs.uniqueDiffOn
    ht.uniqueDiffOn (x := y i) hxs (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ht hxs, iteratedFDerivWithin_of_isOpen _ hs hxs] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ n (fun z ↦ f i (b i + z)) (L (y i))‖ * ‖L‖ ^ n ≤ _
  rw [iteratedFDeriv_comp_add_left]
  exact (mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

private theorem affineMap (hρ : ∀ i, 1 ≤ ρ i) (L : X →L[ℝ] Y) (b : I → Y) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i, ‖b i + L (x i)‖ ≤ B) :
    InputJets ρ x k (fun i z ↦ b i + L z) := by
  refine ⟨fun _ ↦ contDiffAt_const.add L.contDiff.contDiffAt, fun n ↦ ?_⟩
  have hd (i : I) : fderiv ℝ (fun z ↦ b i + L z) = fun _ ↦ L :=
    funext fun z ↦ (L.hasFDerivAt.const_add (b i)).fderiv
  cases n with
  | zero =>
    exact ⟨B, hB, fun i ↦ by
      simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hb i⟩
  | succ n =>
    refine ⟨‖L‖, norm_nonneg _, fun i ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (hρ i))
    | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (hρ i)) _)

private theorem smoothReal {f : I → X → ℝ} (hf : InputJets ρ x k f) (hρ : ∀ i, 1 ≤ ρ i)
    {u : ℝ → Z} {s : Set ℝ} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    {b : ℝ} (hb : ∀ i, b ≤ f i (x i))
    (hI : ∀ B : ℝ, Icc b B ⊆ s) : InputJets ρ x k (fun i ↦ u ∘ f i) := by
  obtain ⟨B, _, hB⟩ := hf.2 0
  have hhi i : f i (x i) ≤ B := by
    have hi := hB i
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans hi
  exact hf.comp hρ hs isCompact_Icc (hI B) hu (fun i ↦ ⟨hb i, hhi i⟩)

private theorem realComp {f : I → X → ℝ} (hf : InputJets ρ x k f) (hρ : ∀ i, 1 ≤ ρ i)
    {u : ℝ → Z} (hu : ContDiff ℝ ∞ u) : InputJets ρ x k (fun i ↦ u ∘ f i) := by
  obtain ⟨B, _, hB⟩ := hf.2 0
  apply hf.smoothReal hρ isOpen_univ hu.contDiffOn (b := -B) _ (fun _ ↦ subset_univ _)
  intro i
  have hi := hB i
  rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at hi
  exact (abs_le.mp hi).1

private theorem rpow {f : I → X → ℝ} (hf : InputJets ρ x k f) (hρ : ∀ i, 1 ≤ ρ i)
    {b : ℝ} (hb : 0 < b) (hfB : ∀ i, b ≤ f i (x i)) (e : ℝ) :
    InputJets ρ x k (fun i z ↦ f i z ^ e) :=
  hf.smoothReal hρ isOpen_Ioi
    (fun _ ht ↦ (contDiffAt_id.rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt)
    hfB (fun _ _ ht ↦ hb.trans_le ht.1)

private theorem inv {f : I → X → ℝ} (hf : InputJets ρ x k f) (hρ : ∀ i, 1 ≤ ρ i)
    {b : ℝ} (hb : 0 < b) (hfB : ∀ i, b ≤ f i (x i)) :
    InputJets ρ x k (fun i z ↦ (f i z)⁻¹) := by
  simpa only [Real.rpow_neg_one] using hf.rpow hρ hb hfB (-1)

private theorem add {g : I → X → Y} (hf : InputJets ρ x k f) (hg : InputJets ρ x k g)
    (hρ : ∀ i, 1 ≤ ρ i) : InputJets ρ x k (fun i z ↦ f i z + g i z) :=
  (hf.prod hg (fun i ↦ zero_le_one.trans (hρ i))).map
    ((ContinuousLinearMap.fst ℝ Y Y) + ContinuousLinearMap.snd ℝ Y Y)

private theorem sub {g : I → X → Y} (hf : InputJets ρ x k f) (hg : InputJets ρ x k g)
    (hρ : ∀ i, 1 ≤ ρ i) : InputJets ρ x k (fun i z ↦ f i z - g i z) :=
  (hf.prod hg (fun i ↦ zero_le_one.trans (hρ i))).map
    ((ContinuousLinearMap.fst ℝ Y Y) - ContinuousLinearMap.snd ℝ Y Y)

private theorem mul {f g : I → X → ℝ} (hf : InputJets ρ x k f) (hg : InputJets ρ x k g)
    (hρ : ∀ i, 1 ≤ ρ i) : InputJets ρ x k (fun i z ↦ f i z * g i z) :=
  hf.bilinear hg hρ (ContinuousLinearMap.mul ℝ ℝ)

private theorem smul {f : I → X → ℝ} {g : I → X → Y}
    (hf : InputJets ρ x k f) (hg : InputJets ρ x k g)
    (hρ : ∀ i, 1 ≤ ρ i) : InputJets ρ x k (fun i z ↦ f i z • g i z) :=
  hf.bilinear hg hρ (ContinuousLinearMap.lsmul ℝ ℝ)

private theorem sum {J : Type*} (s : Finset J) {f : J → I → X → Y}
    (hf : ∀ j ∈ s, InputJets ρ x k (f j)) (hρ : ∀ i, 1 ≤ ρ i) :
    InputJets ρ x k (fun i z ↦ ∑ j ∈ s, f j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (const (c := fun _ : I ↦ (0 : Y)) (x := x) (k := k) le_rfl
        (fun _ ↦ by rw [norm_zero]) (fun i ↦ zero_le_one.trans (hρ i)))
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih (fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))) hρ

end InputJets
end Bounds

section Smoothing

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

private theorem scaleWeight_ge_one {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) :
    1 ≤ H ^ (-1 / 2 : ℝ) := by
  rw [← Real.rpow_zero H]
  exact Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (by norm_num)

private theorem scaleWeight_pow {H : ℝ} (hH : 0 < H) (n : ℕ) :
    (H ^ (-1 / 2 : ℝ)) ^ n = H ^ (-(n : ℝ) / 2) := by
  rw [← Real.rpow_mul_natCast hH.le]
  congr 1
  ring

private theorem contDiffOn_log_iterate {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) :
    ContDiffOn ℝ ∞ ((trialLogDerivative^[j]) f) (Ioi 0) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_id.contDiffOn.mul (ih.deriv_of_isOpen isOpen_Ioi (by simp))

private theorem iteratedDeriv_exp_trialLog {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s ↦ f (Real.exp s)) t = (trialLogDerivative^[j]) f (Real.exp t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', trialLogDerivative]
    have hd := ((contDiffOn_log_iterate hf j).contDiffAt
      (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by simp)
    rw [show deriv (fun s ↦ (trialLogDerivative^[j]) f (Real.exp s)) t = _ from
      (hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv]
    ring

omit [FiniteDimensional ℝ G] [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)] in
private theorem inputJets_log {I : Type*} {H : I → ℝ} {y : I → G}
    (hH : ∀ i, H i ∈ Ioc (0 : ℝ) 1) (k : ℕ) {F : ℝ → G → ℝ}
    (hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × G ↦ F z.1 z.2) (Ioi 0 ×ˢ univ))
    (hbound : ∀ j m : ℕ, ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z,
      ‖iteratedFDeriv ℝ m (fun x ↦ (trialLogDerivative^[j]) (fun s ↦ F s x) h) z‖ ≤
        C * h ^ (-((m - k : ℕ) : ℝ) / 2)) :
    InputJets (fun i ↦ H i ^ (-1 / 2 : ℝ)) (fun i ↦ (Real.log (H i), y i)) k
      (fun _ z ↦ F (Real.exp z.1) z.2) := by
  classical
  let Flog := fun z : ℝ × G ↦ F (Real.exp z.1) z.2
  have hlog : ContDiff ℝ ∞ Flog := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hsmooth.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (Real.exp z.1, z.2) ∈ Ioi 0 ×ˢ univ from ⟨Real.exp_pos _, mem_univ _⟩))).comp
      (f := fun q : ℝ × G ↦ (Real.exp q.1, q.2)) z
      (contDiffAt_fst.exp.prodMk contDiffAt_snd)
  have hslice (z : G) : ContDiffOn ℝ ∞ (fun t ↦ F t z) (Ioi 0) :=
    hsmooth.comp (f := fun t : ℝ ↦ (t, z)) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  choose C hC hc using hbound
  refine ⟨fun _ ↦ hlog.contDiffAt, fun n ↦ ?_⟩
  let B := ∑ j ∈ Finset.range (n + 1), C j (n - j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hC j _
  refine ⟨2 ^ n * B, by positivity, fun i ↦ ?_⟩
  rw [mul_assoc]
  apply norm_iteratedFDeriv_logScale_prod_le hlog
    (mul_nonneg hB (pow_nonneg (Real.rpow_nonneg (hH i).1.le _) _))
  intro j m hjm
  have hj : j ≤ n := by omega
  have hm : m ≤ n := by omega
  have hnm : n - j = m := by omega
  simp_rw [show ∀ z : G, iteratedDeriv j (fun t ↦ Flog (t, z)) (Real.log (H i)) =
      (trialLogDerivative^[j]) (fun s ↦ F s z) (H i) from fun z ↦
    (iteratedDeriv_exp_trialLog (hslice z) j _).trans
      (congrArg _ (Real.exp_log (hH i).1))]
  have hcm := hc j m _ (hH i) (y i)
  rw [← scaleWeight_pow (hH i).1] at hcm
  refine hcm.trans ?_
  apply mul_le_mul
  · rw [← hnm]
    exact Finset.single_le_sum (fun j _ ↦ hC j _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · exact pow_le_pow_right₀ (scaleWeight_ge_one (hH i)) (by omega)
  · exact pow_nonneg (Real.rpow_nonneg (hH i).1.le _) _
  · exact hB

private theorem inputJets_graph {I : Type*} {H : I → ℝ} {y : I → G}
    (hH : ∀ i, H i ∈ Ioc (0 : ℝ) 1) (k : ℕ) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ k (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ k, ∃ B : ℝ, ∀ z,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) z‖ ≤ B) :
    InputJets (fun i ↦ H i ^ (-1 / 2 : ℝ)) (fun i ↦ (Real.log (H i), y i)) k
      (fun _ z ↦ trialSmoothedGraph base corr (Real.exp z.1) z.2) := by
  apply inputJets_log hH k (contDiffOn_trialSmoothedSum _ _ _ fun i hi ↦ (hf i hi).continuous)
  intro j m
  have hm : m - min m k + min m k = m := Nat.sub_add_cancel (min_le_left _ _)
  obtain ⟨C, hC, hc⟩ := exists_trialSmoothedSum_growth_bound
    (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr) j (m - min m k) (min m k)
    (fun i hi ↦ (hf i hi).of_le (by exact_mod_cast min_le_right m k))
    (fun i hi ↦ hbd i hi _ (min_le_right _ _))
  have he : m - min m k = m - k := by omega
  rw [hm, he] at hc
  exact ⟨C, hC, hc⟩

private theorem inputJets_waveQuotient {I : Type*} {H : I → ℝ} {y : I → G}
    (hH : ∀ i, H i ∈ Ioc (0 : ℝ) 1) (k : ℕ) {wave : ℕ → G → ℝ}
    (hf : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ k (wave i))
    (hbd : ∀ i ∈ Finset.Icc 2 200, ∀ l ≤ k, ∃ B : ℝ, ∀ z,
      ‖iteratedFDeriv ℝ l (wave i) z‖ ≤ B) :
    InputJets (fun i ↦ H i ^ (-1 / 2 : ℝ)) (fun i ↦ (Real.log (H i), y i)) k
      (fun _ z ↦ trialSmoothedWaveQuotient wave (Real.exp z.1) z.2) := by
  apply inputJets_log hH k (contDiffOn_trialSmoothedSum _ _ _ fun i hi ↦ (hf i hi).continuous)
  intro j m
  have hm : m - min m k + min m k = m := Nat.sub_add_cancel (min_le_left _ _)
  obtain ⟨C, hC, hc⟩ := exists_trialSmoothedWaveQuotient_bound wave j (m - min m k) (min m k)
    (fun i hi ↦ (hf i hi).of_le (by exact_mod_cast min_le_right m k))
    (fun i hi ↦ hbd i hi _ (min_le_right _ _))
  have he : m - min m k = m - k := by omega
  rw [hm, he] at hc
  exact ⟨C, hC, hc⟩

end Smoothing

section Normalization

local notation "ST" => ℝ × Space
local notation "Log" E => ℝ × (E × ℝ × ST)
local notation "Clock" E => (E × ℝ × ℝ) × ST

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def logClock (H : ℝ) (q : Log E) : Clock E :=
  ((q.2.1, H * Real.exp q.1, q.2.2.1), q.2.2.2)

private noncomputable def normalizedVec (a : ℝ) (g : ST → ℝ) (v z : ST) : ST :=
  Real.exp (-a) • graphPhysicalVector g v z

private noncomputable def normalizedMass (a : ℝ) (g : ST → ℝ) (z : ST) : ℝ :=
  Real.exp (-a) * physicalGraphMass g z

private noncomputable def normalizedAmplitude (p : ℕ) (a δ : ℝ) (g : ST → ℝ) (z : ST) : ℝ :=
  (normalizedMass a g z * Real.exp (δ * (z.1 - a))) ^ (2 / ((p : ℝ) - 1))

private noncomputable def logDirection (rate : E) (a δ H : ℝ) (g : ST → ℝ) (v : ST)
    (q : Log E) : Log E :=
  let u := normalizedVec a g v q.2.2.2
  let s := H * Real.exp q.1
  (-δ * s * u.1, (s • (u.1 • rate), u.1, s • u))

private noncomputable def logD (rate : E) (a δ H : ℝ) (g : ST → ℝ) (v : ST)
    (F : (Log E) → ℝ) (q : Log E) : ℝ :=
  fderiv ℝ F q (logDirection rate a δ H g v q)

private theorem logClock_smooth (H : ℝ) : ContDiff ℝ ∞ (logClock (E := E) H) :=
  (contDiff_snd.fst.prodMk
    ((contDiff_const.mul contDiff_fst.exp).prodMk contDiff_snd.snd.fst)).prodMk contDiff_snd.snd.snd

private theorem logClock_dir (rate : E) (a δ H : ℝ) (g : ST → ℝ) (v : ST) (q : Log E) :
    fderiv ℝ (logClock H) q (logDirection rate a δ H g v q) =
      Real.exp (-a) • graphTrialScaledVector rate δ g v (logClock H q) := by
  let A := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  let B := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  let C := (hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q B
  let D := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q B).prodMk
    ((A.exp.const_mul H).prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2.2)).comp q C))
  have hd := (D.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2.2)).comp q C)).fderiv
  change fderiv ℝ (logClock H) q = _ at hd
  rw [hd]
  let u := graphPhysicalVector g v q.2.2.2
  let s := H * Real.exp q.1
  let d := Real.exp (-a)
  change ((s • ((d * u.1) • rate), H * (Real.exp q.1 * (-δ * s * (d * u.1))), d * u.1),
    s • (d • u)) = ((d • (s • (u.1 • rate)), d * (s * (-δ * s * u.1)), d * u.1),
    d • (s • u))
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (smul_comm s d u)
  · change s • ((d * u.1) • rate) = d • (s • (u.1 • rate))
    unfold s
    simp only [← mul_smul]
    congr 1
    ring
  · dsimp [s]
    ring

private theorem logD_chain {rate : E} {a δ H : ℝ} {g : ST → ℝ} {v : ST} {U : (Clock E) → ℝ} {q : Log E}
    (hU : DifferentiableAt ℝ U (logClock H q)) :
    logD rate a δ H g v (U ∘ logClock H) q =
      Real.exp (-a) * graphTrialScaledDerivative rate δ g v U (logClock H q) := by
  rw [logD, fderiv_comp q hU ((logClock_smooth H).differentiable (by simp) q),
    ContinuousLinearMap.comp_apply, logClock_dir, map_smul]
  rfl

private theorem logD_const_mul (rate : E) (a δ H : ℝ) (g : ST → ℝ) (v : ST)
    (c : ℝ) (F : (Log E) → ℝ) :
    logD rate a δ H g v (fun q ↦ c * F q) = fun q ↦ c * logD rate a δ H g v F q := by
  funext q
  change fderiv ℝ (c • F) q _ = _
  rw [fderiv_const_smul_field]
  rfl

private theorem logD_congr {F U : (Log E) → ℝ} {q : Log E}
    (he : F =ᶠ[𝓝 q] U) (rate : E) (a δ H : ℝ) (g : ST → ℝ) (v : ST) :
    logD rate a δ H g v F q = logD rate a δ H g v U q := by
  unfold logD
  rw [he.fderiv_eq]

private theorem normalizedMass_eq (a : ℝ) (g : ST → ℝ) (z : ST) :
    normalizedMass a g z = Real.exp (z.1 - a + g z) *
      (Real.sqrt (physicalGraphRadicand g z) / phaseGraphSlope 1 g z) := by
  rw [normalizedMass, physicalGraphMass, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem normalizedVec_eq (a : ℝ) (g : ST → ℝ) (v z : ST) :
    normalizedVec a g v z =
      let w := v.2 + v.1 • z.2
      let e := Real.exp (z.1 - a + g z)
      (e * (v.1 - fderiv ℝ g z (0, w)) * (phaseGraphSlope 1 g z)⁻¹, e • w) := by
  simp only [normalizedVec, graphPhysicalVector, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv,
    mul_inv_rev, ← Real.exp_neg, neg_neg, smul_smul]
  rw [← Real.exp_add]
  have he : -a + (z.1 + g z) = z.1 - a + g z := by ring
  rw [he]
  congr 1
  rw [← he, Real.exp_add (-a) (z.1 + g z)]
  ring

private theorem amplitude_eq_normalized (p : ℕ) (a δ : ℝ) {h : ℝ} (hh : 0 < h)
    (g : ST → ℝ) (z : ST) (hm : 0 ≤ normalizedMass a g z) :
    graphTrialAmplitude p g h δ z =
      (Real.exp ((1 + δ) * a) / h) ^ (2 / ((p : ℝ) - 1)) *
        normalizedAmplitude p a δ g z := by
  rw [graphTrialAmplitude, normalizedAmplitude, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [normalizedMass, acousticScale]
  have he : (1 + δ) * a + -a + δ * (z.1 - a) = δ * z.1 := by ring
  rw [div_eq_mul_inv, mul_inv_rev, ← Real.exp_neg]
  have he' : -( -δ * z.1) = δ * z.1 := by ring
  rw [he', ← he, Real.exp_add, Real.exp_add]
  simp only [div_eq_mul_inv]
  ring

private noncomputable def logResidual (p : ℕ) (rate : E) (a δ H : ℝ) (g : ST → ℝ)
    (P : (Log E) → ℝ) (q : Log E) : ℝ :=
  let U := fun r : Log E ↦ normalizedAmplitude p a δ g r.2.2.2 * P r
  let D := logD rate a δ H g
  let z := q.2.2.2
  graphWaveTrace (fun v ↦ D v (D v U) q +
    δ * (H * Real.exp q.1) * (normalizedVec a g v z).1 * D v U q) /
      (normalizedMass a g z ^ 2 * normalizedAmplitude p a δ g z) + P q ^ p

private theorem logResidual_eq (p : ℕ) (rate : E) (a δ H : ℝ) {h : ℝ} (hh : 0 < h)
    {g : ST → ℝ} {V : (Clock E) → ℝ} {q : Log E} (hg : ContDiffAt ℝ ∞ g q.2.2.2)
    (hs : 0 < phaseGraphSlope 1 g q.2.2.2) (hr : 0 < physicalGraphRadicand g q.2.2.2)
    (hV : ContDiffAt ℝ ∞ V (logClock H q)) :
    logResidual p rate a δ H g (V ∘ logClock H) q =
      graphTrialClockResidual p rate h δ g V (logClock H q) := by
  let A := graphTrialAmplitude p g h δ
  let U := fun r : Clock E ↦ A r.2 * V r
  let F := fun r : Log E ↦ normalizedAmplitude p a δ g r.2.2.2 * V (logClock H r)
  let c := (Real.exp ((1 + δ) * a) / h) ^ (2 / ((p : ℝ) - 1))
  let d := Real.exp (-a)
  let K := logClock (E := E) H
  let z := q.2.2.2
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hh) _
  have hd : 0 < d := Real.exp_pos _
  have hm : 0 < physicalGraphMass g z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hs)
  have hApos : 0 < A z := Real.rpow_pos_of_pos (div_pos hm (mul_pos hh (Real.exp_pos _))) _
  have hnorm : A z = c * normalizedAmplitude p a δ g z :=
    amplitude_eq_normalized p a δ hh g z (mul_pos hd hm).le
  have hF : F =ᶠ[𝓝 q] (fun r ↦ c⁻¹ * (U ∘ K) r) := by
    have hnear : ∀ᶠ y in 𝓝 z, 0 < phaseGraphSlope 1 g y ∧ 0 < physicalGraphRadicand g y :=
      ((contDiffAt_physical_graph_slope hg).continuousAt.eventually (lt_mem_nhds hs)).and
        ((contDiffAt_physicalGraphRadicand hg).continuousAt.eventually (lt_mem_nhds hr))
    have hzcont : ContinuousAt (fun r : Log E ↦ r.2.2.2) q :=
      continuous_snd.snd.snd.continuousAt
    filter_upwards [hzcont.eventually hnear] with r hr
    have hm' : 0 ≤ normalizedMass a g r.2.2.2 :=
      mul_nonneg hd.le (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.sqrt_nonneg _) hr.1.le))
    change _ = c⁻¹ * (A r.2.2.2 * V (K r))
    rw [show A r.2.2.2 = c * normalizedAmplitude p a δ g r.2.2.2 from
      amplitude_eq_normalized p a δ hh g r.2.2.2 hm',
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hM := (contDiffAt_physicalGraphMass_sigma p hg hr hs).1
  have hA : ContDiffAt ℝ ∞ A z :=
    (hM.div (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst).exp)
      (mul_pos hh (Real.exp_pos _)).ne').rpow_const_of_ne
      (div_pos hm (mul_pos hh (Real.exp_pos _))).ne'
  have hU : ContDiffAt ℝ ∞ U (K q) := (hA.comp (f := Prod.snd) (K q) contDiffAt_snd).mul hV
  have hscaled (v : ST) :
      ContDiffAt ℝ ∞ (graphTrialScaledDerivative rate δ g v U) (K q) := by
    have hu := (contDiffAt_graphPhysicalVector hg hs.ne' v).comp (K q) contDiffAt_snd
    have hS : ContDiffAt ℝ ∞ (fun r : Clock E ↦ r.1.2.1) (K q) := contDiffAt_fst.snd.fst
    have hT : ContDiffAt ℝ ∞ (fun r : Clock E ↦ (graphPhysicalVector g v r.2).1) (K q) :=
      contDiffAt_fst.comp _ hu
    have hD : ContDiffAt ℝ ∞ (graphTrialScaledVector rate δ g v) (K q) :=
      ((hS.smul (hT.smul contDiffAt_const)).prodMk
        ((hS.mul ((contDiffAt_const.mul hS).mul hT)).prodMk hT)).prodMk (hS.smul hu)
    exact (hU.fderiv_right (by simp)).clm_apply hD
  have hfirst (v : ST) : logD rate a δ H g v F =ᶠ[𝓝 q]
      (fun r ↦ (c⁻¹ * d) * graphTrialScaledDerivative rate δ g v U (K r)) := by
    have hOne : ContDiffAt ℝ 1 U (K q) := hU.of_le (by simp)
    filter_upwards [hF.eventuallyEq_nhds, (logClock_smooth H).continuous.continuousAt.eventually
      (hOne.eventually (by simp))] with r he hr
    rw [logD_congr he rate a δ H g v, logD_const_mul]
    change c⁻¹ * logD rate a δ H g v (U ∘ logClock H) r = _
    rw [logD_chain (hr.differentiableAt (by simp)), mul_assoc]
  have hsecond (v : ST) :
      logD rate a δ H g v (logD rate a δ H g v F) q =
        (c⁻¹ * d ^ 2) * graphTrialScaledDerivative rate δ g v
          (graphTrialScaledDerivative rate δ g v U) (K q) := by
    rw [logD_congr (hfirst v) rate a δ H g v, logD_const_mul]
    change (c⁻¹ * d) * logD rate a δ H g v
      (graphTrialScaledDerivative rate δ g v U ∘ logClock H) q = _
    rw [logD_chain ((hscaled v).differentiableAt (by simp))]
    change (c⁻¹ * d) * (d * _) = _
    ring
  let T : ST → ℝ := fun v ↦
    graphTrialScaledDerivative rate δ g v (graphTrialScaledDerivative rate δ g v U) (K q) +
      δ * (H * Real.exp q.1) * (graphPhysicalVector g v z).1 *
        graphTrialScaledDerivative rate δ g v U (K q)
  have hterm : (fun v ↦ logD rate a δ H g v (logD rate a δ H g v F) q +
      δ * (H * Real.exp q.1) * (normalizedVec a g v z).1 * logD rate a δ H g v F q) =
      (c⁻¹ * d ^ 2) • T := by
    funext v
    rw [hsecond v, (hfirst v).eq_of_nhds]
    change _ + δ * (H * Real.exp q.1) * (d * (graphPhysicalVector g v z).1) * _ = _
    simp only [Pi.smul_apply, smul_eq_mul, T]
    ring
  change graphWaveTrace (fun v ↦ logD rate a δ H g v (logD rate a δ H g v F) q +
      δ * (H * Real.exp q.1) * (normalizedVec a g v z).1 * logD rate a δ H g v F q) /
      (normalizedMass a g z ^ 2 * normalizedAmplitude p a δ g z) + V (K q) ^ p = graphWaveTrace T / (physicalGraphMass g z ^ 2 * A z) + V (K q) ^ p
  have htrace := congrArg graphWaveTrace hterm
  rw [map_smul] at htrace
  change _ = (c⁻¹ * d ^ 2) * graphWaveTrace T at htrace
  rw [htrace, show normalizedMass a g z = d * physicalGraphMass g z from rfl,
    show normalizedAmplitude p a δ g z = A z / c from (eq_div_iff hc.ne').mpr (by rw [hnorm]; ring)]
  congr 1
  field_simp [hc.ne', hd.ne', hm.ne', hApos.ne']

private theorem inputJets_spacetimeLift {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ρ : I → ℝ} {q : I → Log E} {f : I → ST → Y} {k : ℕ}
    (hf : InputJets ρ (fun i ↦ (q i).2.2.2) k f) :
    InputJets ρ q k (fun i r ↦ f i r.2.2.2) := by
  let J := (ContinuousLinearMap.snd ℝ ℝ ST).comp
    ((ContinuousLinearMap.snd ℝ E (ℝ × ST)).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ × ST)))
  have hJ (r : Log E) : J r = r.2.2.2 := rfl
  have hf' : InputJets ρ (fun i ↦ 0 + J (q i)) k f := by
    simp only [zero_add, hJ]
    exact hf
  simpa only [zero_add, hJ] using hf'.affine

private theorem inputJets_logResidual {I : Type*} {ρ H : I → ℝ}
    (hρ : ∀ i, 1 ≤ ρ i) (hH : ∀ i, H i ∈ Ioc 0 1)
    {q : I → Log E} (hq : ∀ i, (q i).1 = 0)
    {g : I → ST → ℝ} {P : I → (Log E) → ℝ}
    (hg : InputJets ρ (fun i ↦ (q i).2.2.2) 3 g) (hP : InputJets ρ q 2 P)
    {R b c : ℝ} (hR : 0 ≤ R) (hX : ∀ i, ‖(q i).2.2.2.2‖ ≤ R)
    (hb : 0 < b) (hc : 0 < c)
    (hs : ∀ i, b ≤ phaseGraphSlope 1 (g i) (q i).2.2.2)
    (hr : ∀ i, c ≤ physicalGraphRadicand (g i) (q i).2.2.2)
    {p : ℕ} (hp : 1 < p) (rate : E) (δ : ℝ) :
    InputJets ρ q 0 (fun i ↦ logResidual p rate (q i).2.2.2.1 δ (H i) (g i) (P i)) := by
  let z : I → ST := fun i ↦ (q i).2.2.2
  let a : I → ℝ := fun i ↦ (z i).1
  have hρ₀ i := zero_le_one.trans (hρ i)
  have ht : InputJets ρ z 2 (fun i y ↦ y.1 - a i) := by
    apply (InputJets.affineMap (x := z) (k := 2) hρ (ContinuousLinearMap.fst ℝ ℝ Space)
        (fun i ↦ -a i) (B := 0) le_rfl (fun i ↦ by simp [a])).of_eventuallyEq
    intro i
    filter_upwards with y
    change y.1 - a i = -a i + y.1
    ring
  have hy : InputJets ρ z 2 (fun _ y ↦ y.2) := by
    apply (InputJets.affineMap (x := z) (k := 2) hρ (ContinuousLinearMap.snd ℝ ℝ Space)
      (fun _ ↦ 0) hR (fun i ↦ by change ‖0 + (z i).2‖ ≤ R; rw [zero_add]; exact hX i)).of_eventuallyEq
    intro i
    filter_upwards with y
    change y.2 = 0 + y.2
    rw [zero_add]
  have hslope : InputJets ρ z 2 (fun i ↦ phaseGraphSlope 1 (g i)) := by
    apply ((InputJets.fixed hρ₀ (1 : ℝ)).add
      (hg.diff.applyCLM (InputJets.fixed hρ₀ ((1, 0) : ST)) hρ) hρ).of_eventuallyEq
    intro i
    filter_upwards with y
    rw [phaseGraphSlope, one_mul]
  have hsInv := hslope.inv hρ hb hs
  let L := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Space ST ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space))
  have hgrad : InputJets ρ z 2 (fun i y ↦ gradient (fun x ↦ g i (y.1, x)) y.2) := by
    apply (hg.diff.map L).of_eventuallyEq
    intro i
    have hsmooth : ContDiffAt ℝ 1 (g i) (z i) := (hg.1 i).of_le (by simp)
    filter_upwards [hsmooth.eventually (by simp)] with y hgy
    have hslice : fderiv ℝ (fun x ↦ g i (y.1, x)) y.2 =
        (fderiv ℝ (g i) y).comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
      ((hgy.differentiableAt (by simp)).hasFDerivAt.comp y.2
        ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2))).fderiv
    rw [gradient, hslice]
    rfl
  have hinner := hgrad.bilinear hy hρ (innerSL ℝ)
  have hself := hgrad.bilinear hgrad hρ (innerSL ℝ)
  have hgap := (InputJets.fixed hρ₀ (1 : ℝ)).sub hinner hρ
  have hrad : InputJets ρ z 2 (fun i ↦ physicalGraphRadicand (g i)) := by
    apply ((hgap.mul hgap hρ).sub hself hρ).of_eventuallyEq
    intro i
    filter_upwards with y
    unfold physicalGraphRadicand
    dsimp only
    rw [← real_inner_self_eq_norm_sq, pow_two]
    rfl
  have hsqrt : InputJets ρ z 2 (fun i y ↦ Real.sqrt (physicalGraphRadicand (g i) y)) := by
    simpa only [Real.sqrt_eq_rpow] using hrad.rpow hρ hc hr (1 / 2)
  have hExp := (ht.add (hg.weaken hρ (by decide)) hρ).realComp hρ Real.contDiff_exp
  have hMass : InputJets ρ z 2 (fun i ↦ normalizedMass (a i) (g i)) := by
    apply (hExp.mul (hsqrt.mul hsInv hρ) hρ).of_eventuallyEq
    intro i
    filter_upwards with y
    rw [normalizedMass_eq, div_eq_mul_inv]
    rfl
  obtain ⟨B, hB, hExpBd⟩ := hg.2 0
  obtain ⟨S, hS, hSBd⟩ := hslope.2 0
  have hExpLo (i : I) : Real.exp (-B) ≤ Real.exp ((z i).1 - a i + g i (z i)) := by
    have hi := hExpBd i
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at hi
    simpa only [a, sub_self, zero_add] using Real.exp_le_exp.mpr (abs_le.mp hi).1
  have hSHi (i : I) : phaseGraphSlope 1 (g i) (z i) ≤ S + 1 := by
    have hi := hSBd i
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans (hi.trans (le_add_of_nonneg_right zero_le_one))
  let m₀ := Real.exp (-B) * (Real.sqrt c / (S + 1))
  have hm₀ : 0 < m₀ := mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hc) (by positivity))
  have hm (i : I) : m₀ ≤ normalizedMass (a i) (g i) (z i) := by
    rw [normalizedMass_eq]
    refine mul_le_mul (hExpLo i) ?_ (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      (Real.exp_pos _).le
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (hb.trans_le (hs i)) (hSHi i)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hr i)) (hb.trans_le (hs i)).le)
  have hδExp := ((InputJets.fixed hρ₀ δ).mul ht hρ).realComp hρ Real.contDiff_exp
  have hbaseA := hMass.mul hδExp hρ
  have hloA (i : I) : m₀ ≤ normalizedMass (a i) (g i) (z i) *
      Real.exp (δ * ((z i).1 - a i)) := by
    simpa only [a, sub_self, mul_zero, Real.exp_zero, mul_one] using hm i
  have hA : InputJets ρ z 2 (fun i ↦ normalizedAmplitude p (a i) δ (g i)) :=
    hbaseA.rpow hρ hm₀ hloA _
  have hAi : InputJets ρ z 2 (fun i y ↦ (normalizedAmplitude p (a i) δ (g i) y)⁻¹) := by
    -- The inverse is taken on a compact positive range at each center.
    apply hA.inv hρ (Real.rpow_pos_of_pos hm₀ _)
    intro i
    have hp' : 0 ≤ 2 / ((p : ℝ) - 1) :=
      div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt hp)))
    exact Real.rpow_le_rpow hm₀.le (hloA i) hp'
  have hMi := hMass.inv hρ hm₀ hm
  have hLambda : InputJets ρ q 2 (fun _ r ↦ r.1) := by
    apply (InputJets.affineMap (x := q) (k := 2) hρ
      (ContinuousLinearMap.fst ℝ ℝ (E × ℝ × ST)) (fun _ ↦ 0) (B := 0) le_rfl
      (fun i ↦ by change ‖0 + (q i).1‖ ≤ 0; simp [hq i])).of_eventuallyEq
    intro i
    filter_upwards with y
    change y.1 = 0 + y.1
    rw [zero_add]
  have hscale : InputJets ρ q 2 (fun i r ↦ H i * Real.exp r.1) :=
    (InputJets.const zero_le_one (fun i ↦ by simpa only [Real.norm_of_nonneg (hH i).1.le]
      using (hH i).2) hρ₀).mul (hLambda.realComp hρ Real.contDiff_exp) hρ
  have hU := (inputJets_spacetimeLift hA).mul hP hρ
  have hvec (v : ST) : InputJets ρ z 2 (fun i ↦ normalizedVec (a i) (g i) v) := by
    have hw := (InputJets.fixed hρ₀ v.2).add ((InputJets.fixed hρ₀ v.1).smul hy hρ) hρ
    have hd := hg.diff.applyCLM ((InputJets.fixed hρ₀ (0 : ℝ)).prod hw hρ₀) hρ
    have hnum := (InputJets.fixed hρ₀ v.1).sub hd hρ
    apply (((hExp.mul hnum hρ).mul hsInv hρ).prod (hExp.smul hw hρ) hρ₀).of_eventuallyEq
    intro i
    filter_upwards with y
    rw [normalizedVec_eq]
    rfl
  have hdir (v : ST) : InputJets ρ q 2
      (fun i ↦ logDirection rate (a i) δ (H i) (g i) v) := by
    have hu := inputJets_spacetimeLift (hvec v)
    have ht := hu.map (ContinuousLinearMap.fst ℝ ℝ Space)
    exact (((InputJets.fixed hρ₀ (-δ)).mul hscale hρ).mul ht hρ).prod
      ((hscale.smul (ht.smul (InputJets.fixed hρ₀ rate) hρ) hρ).prod
        (ht.prod (hscale.smul hu hρ) hρ₀) hρ₀) hρ₀
  have hterm (v : ST) : InputJets ρ q 0
      (fun i r ↦ logD rate (a i) δ (H i) (g i) v
        (logD rate (a i) δ (H i) (g i) v
          (fun w ↦ normalizedAmplitude p (a i) δ (g i) w.2.2.2 * P i w)) r +
        δ * (H i * Real.exp r.1) * (normalizedVec (a i) (g i) v r.2.2.2).1 *
          logD rate (a i) δ (H i) (g i) v
            (fun w ↦ normalizedAmplitude p (a i) δ (g i) w.2.2.2 * P i w) r) := by
    have h₁ := hU.diff.applyCLM ((hdir v).weaken hρ (by decide)) hρ
    have h₂ := h₁.diff.applyCLM ((hdir v).weaken hρ (by decide)) hρ
    have ht := (inputJets_spacetimeLift (hvec v)).map (ContinuousLinearMap.fst ℝ ℝ Space)
    have hcoeff := ((InputJets.fixed hρ₀ δ).mul hscale hρ).mul ht hρ
    exact h₂.add ((hcoeff.weaken hρ (by decide)).mul (h₁.weaken hρ (by decide)) hρ) hρ
  have htrace := (hterm (1, 0)).sub
    (InputJets.sum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      hterm (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) hρ) hρ
  have hpow := (hP.realComp hρ (contDiff_id.pow p)).weaken hρ (by decide : 0 ≤ 2)
  have hMi' := (inputJets_spacetimeLift hMi).weaken hρ (by decide : 0 ≤ 2)
  have hAi' := (inputJets_spacetimeLift hAi).weaken hρ (by decide : 0 ≤ 2)
  apply ((htrace.mul (hAi'.mul (hMi'.mul hMi' hρ) hρ) hρ).add hpow hρ).of_eventuallyEq
  intro i
  filter_upwards with r
  simp only [logResidual, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, div_eq_mul_inv,
    mul_inv_rev, pow_two, Function.comp_apply, id_eq, a, z]

end Normalization

section IndependentResidual

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

local notation "ST" => ℝ × Space
local notation "Clock" E => (E × ℝ × ℝ) × ST
local notation "Log" E => ℝ × (E × ℝ × ST)

/-- The degree-199 graph with independent slow angles and scale. -/
@[expose] noncomputable def graphTrialIndependentSmoothedGraph (L : E × ST →L[ℝ] G)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (r : (E × ℝ) × ST) : ℝ :=
  trialSmoothedGraph base corr r.1.2 (L (r.1.1, r.2))

/-- The degree-200 profile is smooth at each positive scale, with its angles
and spatial coordinates kept as independent arguments. -/
theorem contDiffAt_graphTrialSmoothedProfile_of_pos (Q : (E × ℝ) × ST →L[ℝ] W)
    {P : W → ℝ} {wave : ℕ → W → ℝ} (hP : ContDiff ℝ ∞ P)
    (hwave : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i))
    {q : Clock E} (hq : 0 < q.1.2.1) :
    ContDiffAt ℝ ∞ (graphTrialSmoothedProfile Q P wave) q := by
  let arg := fun r : Clock E ↦ Q ((r.1.1, r.1.2.2), r.2)
  have ha : ContDiff ℝ ∞ arg :=
    Q.contDiff.comp ((contDiff_fst.fst.prodMk contDiff_fst.snd.snd).prodMk contDiff_snd)
  have hf := contDiffOn_trialSmoothedSum (Finset.Icc 2 200) id wave hwave
  have hs : ContDiffAt ℝ ∞ (fun r : Clock E ↦
      trialSmoothedSum (Finset.Icc 2 200) id wave r.1.2.1 (arg r)) q :=
    (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (q.1.2.1, arg q) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hq, mem_univ _⟩))).comp
      (f := fun r : Clock E ↦ (r.1.2.1, arg r)) q (contDiffAt_fst.snd.fst.prodMk ha.contDiffAt)
  exact (hP.comp ha).contDiffAt.add hs

private theorem contDiffAt_clockResidual {p : ℕ} {rate : E} {h δ : ℝ} (hh : 0 < h)
    {g : ST → ℝ} {V : (Clock E) → ℝ} {q : Clock E}
    (hg : ContDiffAt ℝ ∞ g q.2) (hs : 0 < phaseGraphSlope 1 g q.2)
    (hr : 0 < physicalGraphRadicand g q.2) (hV : ContDiffAt ℝ ∞ V q) :
    ContDiffAt ℝ ∞ (graphTrialClockResidual p rate h δ g V) q := by
  let A := graphTrialAmplitude p g h δ
  let U := fun r : Clock E ↦ A r.2 * V r
  let D := graphTrialScaledDerivative rate δ g
  have hm := (contDiffAt_physicalGraphMass_sigma p hg hr hs).1
  have hmp : 0 < physicalGraphMass g q.2 :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hs)
  have hHp : 0 < acousticScale h δ q.2.1 := mul_pos hh (Real.exp_pos _)
  have hquot : ContDiffAt ℝ ∞ (fun z : ST ↦
      physicalGraphMass g z / acousticScale h δ z.1) q.2 :=
    hm.div (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst).exp) hHp.ne'
  have hA : ContDiffAt ℝ ∞ A q.2 := hquot.rpow_const_of_ne (div_pos hmp hHp).ne'
  have hAp : 0 < A q.2 := Real.rpow_pos_of_pos (div_pos hmp hHp) _
  have hA' : ContDiffAt ℝ ∞ (fun r : Clock E ↦ A r.2) q := hA.comp (f := Prod.snd) q contDiffAt_snd
  have hU : ContDiffAt ℝ ∞ U q := hA'.mul hV
  have hH : ContDiffAt ℝ ∞ (fun r : Clock E ↦ r.1.2.1) q := contDiffAt_fst.snd.fst
  have hv (v : ST) : ContDiffAt ℝ ∞ (fun r : Clock E ↦ graphPhysicalVector g v r.2) q :=
    (contDiffAt_graphPhysicalVector hg hs.ne' v).comp (f := Prod.snd) q contDiffAt_snd
  have hscaled (v : ST) {F : (Clock E) → ℝ} (hF : ContDiffAt ℝ ∞ F q) :
      ContDiffAt ℝ ∞ (D v F) q := by
    have ht := contDiffAt_fst.comp q (hv v)
    have hvec : ContDiffAt ℝ ∞ (graphTrialScaledVector rate δ g v) q :=
      ((hH.smul (ht.smul contDiffAt_const)).prodMk
        ((hH.mul ((contDiffAt_const.mul hH).mul ht)).prodMk ht)).prodMk (hH.smul (hv v))
    exact (hF.fderiv_right (by simp)).clm_apply hvec
  have ht (v : ST) : ContDiffAt ℝ ∞ (fun r : Clock E ↦ D v (D v U) r +
      δ * r.1.2.1 * (graphPhysicalVector g v r.2).1 * D v U r) q :=
    (hscaled v (hscaled v hU)).add (((contDiffAt_const.mul hH).mul
      (contDiffAt_fst.comp q (hv v))).mul (hscaled v hU))
  have hw : ContDiffAt ℝ ∞ (fun r : Clock E ↦ graphWaveTrace (fun v ↦ D v (D v U) r +
      δ * r.1.2.1 * (graphPhysicalVector g v r.2).1 * D v U r)) q :=
    (ht (1, 0)).sub (ContDiffAt.sum fun i _ ↦ ht (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hm' : ContDiffAt ℝ ∞ (fun r : Clock E ↦ physicalGraphMass g r.2) q :=
    hm.comp (f := Prod.snd) q contDiffAt_snd
  exact (hw.div ((hm'.pow 2).mul hA') (mul_pos (pow_pos hmp 2) hAp).ne').add (hV.pow p)

/-- At every positive independent scale, the spatial slice of the smoothed
residual is smooth wherever the anchored graph has positive slope and radicand. -/
theorem contDiffAt_graphTrialIndependentSmoothedResidual_spatial
    {p : ℕ} (rate : E) {h δ : ℝ} (hh : 0 < h)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : Continuous base) (hcorr : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i))
    (hP : ContDiff ℝ ∞ P) (hwave : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i))
    {H a θ : ℝ} {η : E} {x : Space} (hH : 0 < H) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let g := graphTrialAnchoredGraph rate δ Ψ ((η, H, θ), (a, x))
    0 < phaseGraphSlope 1 g (a, x) → 0 < physicalGraphRadicand g (a, x) →
    ContDiffAt ℝ ∞ (fun y ↦ graphTrialIndependentResidual p rate h δ Ψ V
      ((η, H, θ), (a, y))) x := by
  dsimp only
  intro hs hr
  let Ψ := graphTrialIndependentSmoothedGraph L base corr
  let V := graphTrialSmoothedProfile Q P wave
  let g := graphTrialAnchoredGraph rate δ Ψ ((η, H, θ), (a, x))
  let A := fun z : ST ↦ (H * Real.exp (-δ * (z.1 - a)),
    L (η + (z.1 - a) • rate, z))
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.mul (contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp).prodMk
      (L.contDiff.comp ((contDiff_const.add ((contDiff_fst.sub contDiff_const).smul
        contDiff_const)).prodMk contDiff_id))
  have hsum := contDiffOn_trialSmoothedSum (insert 0 (Finset.Icc 2 199)) id
    (trialGraphCoefficient base corr) (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [trialGraphCoefficient, ite_true] using hbase
      · have hne : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hne] using hcorr i hi)
  have hA_mem : A (a, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set G) :=
    ⟨mul_pos hH (Real.exp_pos _), mem_univ _⟩
  have hg' := (hsum.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hA_mem)).comp
    (f := A) (a, x) hA.contDiffAt
  have hg : ContDiffAt ℝ ∞ g (a, x) := hg'
  have hV := contDiffAt_graphTrialSmoothedProfile_of_pos Q hP hwave
    (q := ((η, H, θ), (a, x))) hH
  let χ := fun y : Space ↦ ((η, H, θ), (a, y))
  have hχ : ContDiffAt ℝ ∞ χ x :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  change ContDiffAt ℝ ∞ (graphTrialClockResidual p rate h δ g V ∘ χ) x
  exact (contDiffAt_clockResidual (p := p) (rate := rate) (δ := δ) (q := χ x)
    (g := g) (V := V) hh hg hs hr hV).comp (f := χ) x hχ

/-- The actual smoothed independent residual obeys an all-order spatial bound.
Three input graph derivatives and two input profile derivatives are reserved
for the differential operator. The constant for each spatial order is
uniform in the slow angle, fast angle, time, and positive scale on the
cylinder with the prescribed margins. -/
theorem exists_graphTrialIndependentSmoothedResidual_spatial_bounds
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ R b w m : ℝ} (hh : 0 < h)
    (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ a > t₀, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ graphTrialIndependentResidual p rate h δ Ψ V
        ((η, H, θ), (a, y))) (Metric.ball 0 R)) ∧
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ a > t₀, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ, ∀ j : ℕ,
        ∀ x ∈ Metric.ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ graphTrialIndependentResidual p rate h δ Ψ V
          ((η, H, θ), (a, y))) x‖ ≤ C j * H ^ (-(j : ℝ) / 2) := by
  dsimp only
  intro hs hr
  let Ψ := graphTrialIndependentSmoothedGraph L base corr
  let V := graphTrialSmoothedProfile Q P wave
  let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
  let I := ↥Ω
  let H : I → ℝ := fun i ↦ i.val.1.2.1
  let q : I → Log E := fun i ↦ (0, i.val.1.1, i.val.1.2.2, i.val.2)
  let z : I → ST := fun i ↦ i.val.2
  let a : I → ℝ := fun i ↦ (z i).1
  let ρ : I → ℝ := fun i ↦ H i ^ (-1 / 2 : ℝ)
  let g : I → ST → ℝ := fun i ↦ graphTrialAnchoredGraph rate δ Ψ i.val
  have hH (i : I) : H i ∈ Ioc (0 : ℝ) 1 := ⟨i.property.2.1.1, i.property.2.1.2.trans hb⟩
  have hρ i := scaleWeight_ge_one (hH i)
  let Lg : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let bg : I → ℝ × G := fun i ↦
    (Real.log (H i) + δ * a i, L (i.val.1.1 - a i • rate, 0))
  have hg0 : InputJets ρ (fun i ↦ bg i + Lg (z i)) 3
      (fun _ r ↦ trialSmoothedGraph base corr (Real.exp r.1) r.2) := by
    have he (i : I) : (bg i + Lg (z i)).1 = Real.log (H i) := by
      change Real.log (H i) + δ * a i + -δ * a i = _
      ring
    convert inputJets_graph hH 3 (y := fun i ↦ (bg i + Lg (z i)).2) (base := base) (corr := corr)
      (fun j hj ↦ ?_) (fun j hj k hk ↦ ?_) using 1
    · exact funext fun i ↦ Prod.ext (he i) rfl
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbase
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorr j hj
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbaseBd k hk
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorrBd j hj k hk
  have hg : InputJets ρ z 3 g := by
    apply hg0.affine.of_eventuallyEq
    intro i
    filter_upwards with y
    have he₁ : Real.log (H i) + δ * a i + -δ * y.1 =
        Real.log (H i) + -δ * (y.1 - a i) := by ring
    have he₂ : i.val.1.1 - a i • rate + y.1 • rate =
        i.val.1.1 + (y.1 - a i) • rate := by rw [sub_smul]; abel
    have heL : (bg i + Lg y).2 = L (i.val.1.1 + (y.1 - a i) • rate, y) := by
      change L (i.val.1.1 - a i • rate, 0) + L (y.1 • rate, y) = _
      rw [← map_add, Prod.mk_add_mk, zero_add, he₂]
    change trialSmoothedGraph base corr (H i * Real.exp (-δ * (y.1 - a i))) _ =
      trialSmoothedGraph base corr (Real.exp (Real.log (H i) + δ * a i + -δ * y.1)) (bg i + Lg y).2
    rw [he₁, Real.exp_add, Real.exp_log (hH i).1, heL]
  let Larg : (Log E) →L[ℝ] W :=
    let S := ContinuousLinearMap.snd ℝ ℝ (E × ℝ × ST)
    let T := (ContinuousLinearMap.snd ℝ E (ℝ × ST)).comp S
    Q.comp ((((ContinuousLinearMap.fst ℝ E (ℝ × ST)).comp S).prod
      ((ContinuousLinearMap.fst ℝ ℝ ST).comp T)).prod ((ContinuousLinearMap.snd ℝ ℝ ST).comp T))
  let Lv : (Log E) →L[ℝ] ℝ × W := (ContinuousLinearMap.fst ℝ ℝ (E × ℝ × ST)).prod Larg
  let bv : I → ℝ × W := fun i ↦ (Real.log (H i), 0)
  have hQ0 : InputJets ρ (fun i ↦ bv i + Lv (q i)) 2
      (fun _ r ↦ trialSmoothedWaveQuotient wave (Real.exp r.1) r.2) := by
    have he (i : I) : (bv i + Lv (q i)).1 = Real.log (H i) := by
      change Real.log (H i) + 0 = _
      rw [add_zero]
    convert inputJets_waveQuotient hH 2 (y := fun i ↦ (bv i + Lv (q i)).2) hwave hwaveBd using 1
    exact funext fun i ↦ Prod.ext (he i) rfl
  have hQ : InputJets ρ q 2 (fun i r ↦
      trialSmoothedWaveQuotient wave (H i * Real.exp r.1) (Larg r)) := by
    apply hQ0.affine.of_eventuallyEq
    intro i
    filter_upwards with r
    change trialSmoothedWaveQuotient wave _ _ =
      trialSmoothedWaveQuotient wave (Real.exp (Real.log (H i) + r.1)) (0 + Larg r)
    rw [Real.exp_add, Real.exp_log (hH i).1, zero_add]
  have hP0 : InputJets ρ (fun i ↦ (0 : W) + Larg (q i)) 2 (fun _ ↦ P) := by
    refine ⟨fun _ ↦ hP.contDiffAt, fun n ↦ ?_⟩
    obtain ⟨B, hB⟩ := hPBd n
    refine ⟨max 0 B, le_max_left _ _, fun i ↦ (hB _).trans ?_⟩
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) (one_le_pow₀ (hρ i)))
  have hPlead : InputJets ρ q 2 (fun _ r ↦ P (Larg r)) := by
    simpa only [zero_add] using hP0.affine
  have hLambda : InputJets ρ q 2 (fun _ r ↦ r.1) := by
    apply (InputJets.affineMap (x := q) (k := 2) hρ
      (ContinuousLinearMap.fst ℝ ℝ (E × ℝ × ST)) (fun _ ↦ 0) (B := 0) le_rfl
      (fun i ↦ by change ‖(0 : ℝ) + 0‖ ≤ 0; simp)).of_eventuallyEq
    intro i
    filter_upwards with y
    change y.1 = 0 + y.1
    rw [zero_add]
  have hscale : InputJets ρ q 2 (fun i r ↦ H i * Real.exp r.1) :=
    (InputJets.const zero_le_one (fun i ↦ by simpa only [Real.norm_of_nonneg (hH i).1.le]
      using (hH i).2) (fun i ↦ zero_le_one.trans (hρ i))).mul
      (hLambda.realComp hρ Real.contDiff_exp) hρ
  have hprofile : InputJets ρ q 2 (fun i ↦ V ∘ logClock (H i)) := by
    apply (hPlead.add ((hscale.mul hscale hρ).mul hQ hρ) hρ).of_eventuallyEq
    intro i
    filter_upwards with r
    let s := H i * Real.exp r.1
    have hs : s ≠ 0 := (mul_pos (hH i).1 (Real.exp_pos _)).ne'
    have he := (div_eq_iff (pow_ne_zero 2 hs)).mp
      (trialSmoothedWave_sub_div P wave (mul_pos (hH i).1 (Real.exp_pos _)) (Larg r))
    change trialSmoothedWave P wave s (Larg r) =
      P (Larg r) + s * s * trialSmoothedWaveQuotient wave s (Larg r)
    rw [pow_two] at he
    linarith only [he]
  have hrj := inputJets_logResidual hρ hH (q := q) (fun _ ↦ rfl) hg hprofile hR
    (fun i ↦ le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using i.property.2.2))
    hw hm (fun i ↦ hs i.val i.property) (fun i ↦ hr i.val i.property) hp rate δ
  let Li : Space →L[ℝ] Log E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × ℝ × ST)).comp
      ((ContinuousLinearMap.inr ℝ E (ℝ × ST)).comp
        ((ContinuousLinearMap.inr ℝ ℝ ST).comp (ContinuousLinearMap.inr ℝ ℝ Space)))
  let bi : I → Log E := fun i ↦ (0, i.val.1.1, i.val.1.2.2, (a i, 0))
  let x : I → Space := fun i ↦ i.val.2.2
  have hqeq (i : I) : bi i + Li (x i) = q i := by
    change (0 + 0, i.val.1.1 + 0, i.val.1.2.2 + 0, a i + 0, (0 : Space) + x i) = _
    simp only [add_zero, zero_add]
    rfl
  have hrj' : InputJets ρ (fun i ↦ bi i + Li (x i)) 0
      (fun i ↦ logResidual p rate (a i) δ (H i) (g i) (V ∘ logClock (H i))) := by
    simpa only [hqeq] using hrj
  have hfinal : InputJets ρ x 0 (fun i y ↦
      graphTrialIndependentResidual p rate h δ Ψ V ((i.val.1.1, H i, i.val.1.2.2), (a i, y))) := by
    apply hrj'.affine.of_eventuallyEq
    intro i
    filter_upwards [Metric.isOpen_ball.mem_nhds i.property.2.2] with y hy
    let j : I := ⟨((i.val.1.1, H i, i.val.1.2.2), (a i, y)),
      i.property.1, i.property.2.1, hy⟩
    have hgj : g j = g i := rfl
    have hj : bi i + Li y = q j := hqeq j
    have hK : logClock (H i) (q j) = j.val := by
      change ((i.val.1.1, H i * Real.exp 0, i.val.1.2.2), (a i, y)) = _
      rw [Real.exp_zero, mul_one]
    have hv := contDiffAt_graphTrialSmoothedProfile_of_pos Q hP
      (fun i hi ↦ (hwave i hi).continuous) (q := j.val) (hH j).1
    rw [hj]
    have hge : ContDiffAt ℝ ∞ (g i) (q j).2.2.2 := by rw [← hgj]; exact hg.1 j
    have hwj : 0 < phaseGraphSlope 1 (g i) (q j).2.2.2 := by
      rw [← hgj]
      exact hw.trans_le (hs j.val j.property)
    have hmj : 0 < physicalGraphRadicand (g i) (q j).2.2.2 := by
      rw [← hgj]
      exact hm.trans_le (hr j.val j.property)
    have he := logResidual_eq p rate (a i) δ (H i) hh hge hwj hmj (by rw [hK]; exact hv)
    rw [hK] at he
    exact he.symm
  choose C hC hCbd using hfinal.2
  constructor
  · intro a₀ ha H₀ hH₀ η θ x₀ hx
    exact (hfinal.1 ⟨((η, H₀, θ), (a₀, x₀)), ha, hH₀, hx⟩).contDiffWithinAt
  · refine ⟨C, hC, fun a₀ ha H₀ hH₀ η θ j x₀ hx ↦ ?_⟩
    have h := hCbd j ⟨((η, H₀, θ), (a₀, x₀)), ha, hH₀, hx⟩
    simpa only [ρ, H, Nat.sub_zero, scaleWeight_pow hH₀.1] using h

private theorem clockResidual_congr_graph (p : ℕ) (rate : E) (h δ : ℝ)
    {g g' : ST → ℝ} {q : Clock E} (he : g =ᶠ[𝓝 q.2] g') (V : (Clock E) → ℝ) :
    graphTrialClockResidual p rate h δ g V q = graphTrialClockResidual p rate h δ g' V q := by
  have hs : phaseGraphSlope 1 g =ᶠ[𝓝 q.2] phaseGraphSlope 1 g' := by
    filter_upwards [he.eventuallyEq_nhds] with z hz
    unfold phaseGraphSlope
    rw [hz.fderiv_eq]
  have hrad : physicalGraphRadicand g =ᶠ[𝓝 q.2] physicalGraphRadicand g' := by
    filter_upwards [he.eventuallyEq_nhds] with z hz
    have hx : ContinuousAt (fun y : Space ↦ (z.1, y)) z.2 :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hd : fderiv ℝ (fun y ↦ g (z.1, y)) z.2 = fderiv ℝ (fun y ↦ g' (z.1, y)) z.2 :=
      (hz.comp_tendsto hx).fderiv_eq (𝕜 := ℝ)
    unfold physicalGraphRadicand gradient
    rw [hd]
  have hm : physicalGraphMass g =ᶠ[𝓝 q.2] physicalGraphMass g' := by
    filter_upwards [he, hs, hrad] with z hz hs hr
    rw [physicalGraphMass, physicalGraphMass, hz, hs, hr]
  have hu : (fun r : Clock E ↦ graphTrialAmplitude p g h δ r.2 * V r) =ᶠ[𝓝 q]
      (fun r : Clock E ↦ graphTrialAmplitude p g' h δ r.2 * V r) := by
    filter_upwards [hm.comp_tendsto continuous_snd.continuousAt] with r hr
    change physicalGraphMass g r.2 = physicalGraphMass g' r.2 at hr
    simp only [graphTrialAmplitude, hr]
  have hv (v : ST) : graphPhysicalVector g v =ᶠ[𝓝 q.2] graphPhysicalVector g' v := by
    filter_upwards [he, hs, he.eventuallyEq_nhds] with z hz hs hd
    unfold graphPhysicalVector
    rw [hz, hd.fderiv_eq, hs]
  have hD (v : ST) {U U' : (Clock E) → ℝ} (hU : U =ᶠ[𝓝 q] U') :
      graphTrialScaledDerivative rate δ g v U =ᶠ[𝓝 q]
        graphTrialScaledDerivative rate δ g' v U' := by
    filter_upwards [(hv v).comp_tendsto continuous_snd.continuousAt, hU.eventuallyEq_nhds]
      with r hvr hur
    change graphPhysicalVector g v r.2 = graphPhysicalVector g' v r.2 at hvr
    unfold graphTrialScaledDerivative graphTrialScaledVector
    rw [hur.fderiv_eq, hvr]
  unfold graphTrialClockResidual
  dsimp only
  have hn (v : ST) :
      graphTrialScaledDerivative rate δ g v
        (graphTrialScaledDerivative rate δ g v
          (fun r ↦ graphTrialAmplitude p g h δ r.2 * V r)) q +
        δ * q.1.2.1 * (graphPhysicalVector g v q.2).1 *
          graphTrialScaledDerivative rate δ g v
            (fun r ↦ graphTrialAmplitude p g h δ r.2 * V r) q =
      graphTrialScaledDerivative rate δ g' v
        (graphTrialScaledDerivative rate δ g' v
          (fun r ↦ graphTrialAmplitude p g' h δ r.2 * V r)) q +
        δ * q.1.2.1 * (graphPhysicalVector g' v q.2).1 *
          graphTrialScaledDerivative rate δ g' v
            (fun r ↦ graphTrialAmplitude p g' h δ r.2 * V r) q := by
    rw [(hD v (hD v hu)).eq_of_nhds, (hD v hu).eq_of_nhds, (hv v).eq_of_nhds]
  rw [funext hn, graphTrialAmplitude, graphTrialAmplitude, hm.eq_of_nhds]

/-- At the evaluated clocks and positive graph time, the independent smoothed
residual agrees with the lifted residual for the patched trial graph. -/
theorem graphTrialIndependentSmoothedResidual_at_clock
    {p : ℕ} (rate : E) {h δ : ℝ} (hh : 0 < h)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ ∞ base) (hP : ContDiff ℝ ∞ P)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i))
    (hwave : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i))
    {z : ST} (hz : 0 < z.1) :
    let ψ := graphTrialSmoothedOrbit (L.comp (graphTrialSlowArgument rate)) base corr
    let g := graphTrialPatched h δ (base ∘ L.comp (graphTrialSlowArgument rate)) ψ
    let V := graphTrialSmoothedProfile Q P wave
    0 < phaseGraphSlope 1 g z → 0 < physicalGraphRadicand g z →
    graphTrialIndependentResidual p rate h δ (graphTrialIndependentSmoothedGraph L base corr)
      V (graphTrialClock rate h δ z) =
      graphTrialResidual p δ ψ (fun θ q ↦ V (graphTrialProfileOrbit rate θ q))
        (acousticFastPhase h δ z.1) (graphTrialClockRestriction h δ z) := by
  dsimp only
  intro hs hr
  let ψ := graphTrialSmoothedOrbit (L.comp (graphTrialSlowArgument rate)) base corr
  let g := graphTrialPatched h δ (base ∘ L.comp (graphTrialSlowArgument rate)) ψ
  let V := graphTrialSmoothedProfile Q P wave
  let Ψ := graphTrialIndependentSmoothedGraph L base corr
  have he : graphTrialAnchoredGraph rate δ Ψ (graphTrialClock rate h δ z) =ᶠ[𝓝 z] g := by
    rw [graphTrialAnchoredGraph_at_clock]
    have ht : ∀ᶠ y : ST in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
    filter_upwards [ht] with y hy
    unfold g graphTrialPatched
    rw [trialGraphPerturbation_eq_self _ hy.le]
    change ψ (graphTrialClockRestriction h δ y) =
      base (L (y.1 • rate, y)) + (ψ (graphTrialClockRestriction h δ y) - base (L (y.1 • rate, y)))
    rw [add_sub_cancel]
  exact (clockResidual_congr_graph p rate h δ he V).trans
    (graphTrialSmoothedResidual_eq_clockResidual rate hh L Q hbase hP hcorr hwave hz.le hs hr).symm

end IndependentResidual

end NLW
