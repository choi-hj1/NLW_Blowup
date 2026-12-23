module

public import NLW.Angular.DampedTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NLW.Angular.ForcedBoundary
import NLW.Angular.TransportDecay
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Within jets of a damped integral with fixed labels

Label differentiation commutes with the integral. The time derivative satisfies the
scalar damped equation, which controls the remaining directions of each joint jet.
-/

public section

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate a source in time with exponential damping while holding its label fixed. -/
@[expose] noncomputable def labelDampedIntegral (b a : ℝ) (g : ℝ × E → ℝ)
    (p : ℝ × E) : ℝ :=
  dampedIntegral b a (fun s ↦ g (s, p.2)) p.1

private theorem label_uniqueDiffOn (a : ℝ) :
    UniqueDiffOn ℝ (Ici a ×ˢ (univ : Set E)) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

variable {a b : ℝ} {g : ℝ × E → ℝ}

/-- Within smoothness of the source gives within smoothness of its damped integral. -/
theorem contDiffOn_labelDampedIntegral (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) :
    ContDiffOn ℝ ∞ (labelDampedIntegral b a g) (Ici a ×ˢ univ) :=
  contDiffOn_dampedIntegral_with_labels (convex_Ici a) (uniqueDiffOn_Ici a) le_rfl hg

private theorem hasFDerivAt_label_slice {f : ℝ × E → ℝ}
    (hf : DifferentiableOn ℝ f (Ici a ×ˢ univ)) {t : ℝ} (ht : a ≤ t) (z : E) :
    HasFDerivAt (fun y ↦ f (t, y))
      ((fderivWithin ℝ f (Ici a ×ˢ univ) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) z :=
  (hf (t, z) ⟨ht, mem_univ _⟩).hasFDerivWithinAt.comp_hasFDerivAt z
    (hasFDerivAt_prodMk_right t z) (Filter.Eventually.of_forall fun _ ↦ ⟨ht, mem_univ _⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem label_rescale (b a : ℝ) (f : ℝ × E → ℝ) (t : ℝ) (z : E) :
    labelDampedIntegral b a f (t, z) =
      (t - a) * ∫ r in (0 : ℝ)..1,
        Real.exp (-b * (t - (a + (t - a) * r))) * f (a + (t - a) * r, z) := by
  unfold labelDampedIntegral dampedIntegral
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun s ↦ Real.exp (-b * (t - s)) * f (s, z)) (t - a) a).symm

/-- A within derivative in a constant label direction commutes with the damped integral. -/
theorem fderivWithin_labelDampedIntegral_label
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) (w : E) :
    EqOn (fun p ↦ fderivWithin ℝ (labelDampedIntegral b a g) (Ici a ×ˢ univ) p (0, w))
      (labelDampedIntegral b a (fun p ↦ fderivWithin ℝ g (Ici a ×ˢ univ) p (0, w)))
      (Ici a ×ˢ univ) := by
  rintro ⟨t, z⟩ hp
  let σ (r : ℝ) := a + (t - a) * r
  let P (q : E × ℝ) : ℝ × E := (σ q.2, q.1)
  let K (r : ℝ) := Real.exp (-b * (t - σ r))
  let F (y : E) (r : ℝ) := K r * g (P (y, r))
  let D (y : E) (r : ℝ) := K r •
    (fderivWithin ℝ g (Ici a ×ˢ univ) (P (y, r))).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have ht : a ≤ t := hp.1
  have hσ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : a ≤ σ r :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) hr.1)
  have hP : Continuous P := by
    dsimp only [P, σ]
    fun_prop
  have hK : Continuous K := by
    dsimp only [K, σ]
    fun_prop
  have hmap : MapsTo P (univ ×ˢ Icc (0 : ℝ) 1) (Ici a ×ˢ univ) :=
    fun q hq ↦ ⟨hσ q.2 hq.2, mem_univ _⟩
  have hK' := (hK.comp (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))).continuousOn
    (s := univ ×ˢ Icc (0 : ℝ) 1)
  have hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc (0 : ℝ) 1) :=
    hK'.mul (hg.continuousOn.comp hP.continuousOn hmap)
  have hfd := (hg.fderivWithin (m := 0) (label_uniqueDiffOn a) (by simp)).continuousOn
  have hD : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc (0 : ℝ) 1) :=
    hK'.smul ((hfd.comp hP.continuousOn hmap).clm_comp continuousOn_const)
  have hi := hasFDerivWithinAt_unit_intervalIntegral convex_univ hF hD
    (fun y _ r hr ↦ ((hasFDerivAt_label_slice (hg.differentiableOn (by simp))
      (hσ r hr) y).const_mul (K r)).hasFDerivWithinAt) (mem_univ z)
  have hsolution : HasFDerivAt (fun y ↦ labelDampedIntegral b a g (t, y))
      ((t - a) • ∫ r in (0 : ℝ)..1, D z r) z := by
    simpa only [label_rescale, F, K, P, σ] using
      (hasFDerivWithinAt_univ.mp hi).const_mul (t - a)
  have hslice := hasFDerivAt_label_slice
    ((contDiffOn_labelDampedIntegral (b := b) hg).differentiableOn (by simp)) ht z
  have hDi : IntervalIntegrable (D z) volume (0 : ℝ) 1 :=
    (hD.uncurry_left z (mem_univ _)).intervalIntegrable_of_Icc zero_le_one
  have heval := congrArg (fun A : E →L[ℝ] ℝ ↦ A w) (hslice.fderiv.symm.trans hsolution.fderiv)
  change fderivWithin ℝ (labelDampedIntegral b a g) (Ici a ×ˢ univ) (t, z) (0, w) =
    (t - a) * (∫ r in (0 : ℝ)..1, D z r) w at heval
  change fderivWithin ℝ (labelDampedIntegral b a g) (Ici a ×ˢ univ) (t, z) (0, w) = _
  rw [heval, ContinuousLinearMap.intervalIntegral_apply hDi, label_rescale]
  rfl

/-- The within time derivative at fixed label equals the source minus the damping term. -/
theorem fderivWithin_labelDampedIntegral_time
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) :
    EqOn (fun p ↦ fderivWithin ℝ (labelDampedIntegral b a g) (Ici a ×ˢ univ) p (1, 0))
      (fun p ↦ g p - b * labelDampedIntegral b a g p) (Ici a ×ˢ univ) := by
  rintro ⟨t, z⟩ hp
  have ht : a ≤ t := hp.1
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, z)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hcomp := ((contDiffOn_labelDampedIntegral (b := b) hg).differentiableOn
    (by simp) (t, z) hp).hasFDerivWithinAt.comp_hasDerivWithinAt t
      hpath.hasDerivWithinAt (show MapsTo (fun s : ℝ ↦ (s, z)) (Ici a) (Ici a ×ˢ univ)
        from fun _ hs ↦ ⟨hs, mem_univ _⟩)
  have hslice : ContinuousOn (fun s ↦ g (s, z)) (Ici a) :=
    hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs ↦ ⟨hs, mem_univ _⟩)
  exact (hcomp.derivWithin (uniqueDiffOn_Ici a t ht)).symm.trans
    ((hasDerivWithinAt_dampedIntegral_Ici (b := b) ht hslice).derivWithin
      (uniqueDiffOn_Ici a t ht))

private theorem abs_shift_weight_le (x a : ℝ) (j : ℕ) :
    (1 + |x + a|) ^ j ≤ (1 + |a|) ^ j * (1 + |x|) ^ j := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [abs_add_le x a, mul_nonneg (abs_nonneg a) (abs_nonneg x)]

private theorem exists_weighted_labelDampedIntegral_bound (a : ℝ) {b : ℝ}
    (hb : 0 < b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {W M t : ℝ},
      ContinuousOn f (Ici a) → a ≤ t → 0 ≤ W → 0 ≤ M →
      (∀ s ∈ Ici a, (W * (1 + |s|) ^ j) * ‖f s‖ ≤ M) →
      (W * (1 + |t|) ^ j) * ‖dampedIntegral b a f t‖ ≤ C * M := by
  obtain ⟨K, hK, hKbound⟩ := exists_nonneg_abs_dampedIntegral_mul_pow_le hb j
  let A := (1 + |a|) ^ j
  have hA : 0 ≤ A := by positivity
  refine ⟨A * (K * A), by positivity, ?_⟩
  intro f W M t hf ht hW hM hsource
  let F (s : ℝ) := W * f (max a (s + a))
  have hF : Continuous F := by
    exact continuous_const.mul (continuousOn_univ.mp (hf.comp
      (continuous_const.max (continuous_id.add continuous_const)).continuousOn
      (fun _ _ ↦ le_max_left _ _)))
  have hshift (s : ℝ) (hs : 0 ≤ s) : F s = W * f (s + a) := by
    dsimp only [F]
    rw [max_eq_right (by linarith only [hs])]
  have hsource' (s : ℝ) (hs : s ∈ Icc 0 (t - a)) :
      |F s| * (1 + s) ^ j ≤ A * M := by
    have hs₀ : 0 ≤ s := hs.1
    have hsa : a ≤ s + a := by linarith only [hs₀]
    have hcompare := abs_shift_weight_le (s + a) (-a) j
    rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hs₀] at hcompare
    rw [hshift s hs₀, abs_mul, abs_of_nonneg hW]
    calc
      _ ≤ (W * |f (s + a)|) * (A * (1 + |s + a|) ^ j) :=
        mul_le_mul_of_nonneg_left hcompare (mul_nonneg hW (abs_nonneg _))
      _ = A * ((W * (1 + |s + a|) ^ j) * ‖f (s + a)‖) := by
        rw [Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsource (s + a) hsa) hA
  have heq : dampedIntegral b 0 F (t - a) = W * dampedIntegral b a f t := by
    unfold dampedIntegral
    rw [← intervalIntegral.integral_const_mul,
      ← show (0 : ℝ) + a = a from zero_add a,
      ← show t - a + a = t from sub_add_cancel t a,
      ← intervalIntegral.integral_comp_add_right]
    simp only [zero_add, sub_add_cancel]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (sub_nonneg.mpr ht)] at hs
    dsimp only
    rw [hshift s hs.1, show t - a - s = t - (s + a) by ring]
    ring
  have hbound := hKbound (b := b) (g := F) (a := 0) (x := t - a) le_rfl
    (sub_nonneg.mpr ht) le_rfl (mul_nonneg hA hM) hF hsource'
  have hcompare := abs_shift_weight_le (t - a) a j
  rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr ht)] at hcompare
  rw [heq, abs_mul, abs_of_nonneg hW] at hbound
  rw [Real.norm_eq_abs]
  calc
    _ = (W * |dampedIntegral b a f t|) * (1 + |t|) ^ j := by ring
    _ ≤ (W * |dampedIntegral b a f t|) * (A * (1 + (t - a)) ^ j) :=
      mul_le_mul_of_nonneg_left hcompare (mul_nonneg hW (abs_nonneg _))
    _ = A * ((W * |dampedIntegral b a f t|) * (1 + (t - a)) ^ j) := by ring
    _ ≤ A * (K * (A * M)) := mul_le_mul_of_nonneg_left hbound hA
    _ = _ := by ring

private theorem label_jet_direction {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    {n : ℕ} (v : ℝ × E) (m : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q v)
        (Ici a ×ˢ univ) p m =
      iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p (Fin.snoc m v) := by
  rw [iteratedFDerivWithin_clm_apply_const_apply (label_uniqueDiffOn a)
    (hf.fderivWithin (m := ∞) (label_uniqueDiffOn a) (by simp)) (by simp) hp,
    iteratedFDerivWithin_succ_apply_right (label_uniqueDiffOn a) hp,
    Fin.init_snoc, Fin.snoc_last]

private theorem norm_label_jet_direction_le {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    (n : ℕ) (v : ℝ × E) :
    ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q v)
        (Ici a ×ˢ univ) p‖ ≤
      ‖iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p‖ * ‖v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro m
  rw [label_jet_direction hf hp]
  refine (ContinuousMultilinearMap.le_opNorm
    (iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p) (Fin.snoc m v)).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

private theorem label_jet_snoc_split {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    {n : ℕ} (v : ℝ × E) (m : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p (Fin.snoc m v) =
      v.1 * iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q (1, 0))
        (Ici a ×ˢ univ) p m +
      iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q (0, v.2))
        (Ici a ×ˢ univ) p m := by
  rw [label_jet_direction hf hp, label_jet_direction hf hp]
  let L := (iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p).toMultilinearMap
  change L (Fin.snoc m v) = v.1 * L (Fin.snoc m (1, 0)) + L (Fin.snoc m (0, v.2))
  have hv : v = v.1 • (1, (0 : E)) + (0, v.2) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  conv_lhs => rw [hv]
  rw [L.snoc_add, L.snoc_smul, RingHom.id_apply, smul_eq_mul]

/-- Up to order `n`, source jet bounds with a common constant control the integral jet
of order `n`. The constant is independent of the source and the nonnegative label weight. -/
theorem exists_norm_iteratedFDerivWithin_labelDampedIntegral_le (a : ℝ) {b : ℝ}
    (hb : 0 < b) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ × E → ℝ} {W : E → ℝ} {M : ℝ},
      ContDiffOn ℝ ∞ g (Ici a ×ˢ univ) → (∀ z, 0 ≤ W z) → 0 ≤ M →
      (∀ k ≤ n, ∀ p ∈ Ici a ×ˢ univ,
        (W p.2 * (1 + |p.1|) ^ j) * ‖iteratedFDerivWithin ℝ k g (Ici a ×ˢ univ) p‖ ≤ M) →
      ∀ p ∈ Ici a ×ˢ univ,
        (W p.2 * (1 + |p.1|) ^ j) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p‖ ≤ C * M := by
  induction n with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_weighted_labelDampedIntegral_bound a hb j
    refine ⟨C, hC, ?_⟩
    rintro g W M hg hW hM hs ⟨t, z⟩ hp
    have hcont : ContinuousOn (fun s ↦ g (s, z)) (Ici a) :=
      hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, mem_univ _⟩)
    rw [norm_iteratedFDerivWithin_zero]
    exact h hcont hp.1 (hW z) hM (fun s hz ↦ by
      simpa only [norm_iteratedFDerivWithin_zero] using hs 0 le_rfl (s, z) ⟨hz, mem_univ _⟩)
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨1 + |b| * C + C, by positivity, ?_⟩
    intro g W M hg hW hM hs p hp
    let S : Set (ℝ × E) := Ici a ×ˢ univ
    let U := labelDampedIntegral b a g
    let weight := W p.2 * (1 + |p.1|) ^ j
    have hweight : 0 ≤ weight := mul_nonneg (hW _) (by positivity)
    have hU : ContDiffOn ℝ ∞ U S := contDiffOn_labelDampedIntegral hg
    have hUn : weight * ‖iteratedFDerivWithin ℝ n U S p‖ ≤ C * M :=
      h hg hW hM (fun k hk ↦ hs k (Nat.le.step hk)) p hp
    have hgn : weight * ‖iteratedFDerivWithin ℝ n g S p‖ ≤ M :=
      hs n (Nat.le_succ _) p hp
    let T (q : ℝ × E) := fderivWithin ℝ U S q (1, 0)
    have hT : weight * ‖iteratedFDerivWithin ℝ n T S p‖ ≤ (1 + |b| * C) * M := by
      have heq : EqOn T (g - b • U) S := fderivWithin_labelDampedIntegral_time hg
      have hbn : ContDiffOn ℝ ∞ (b • U) S := hU.const_smul b
      rw [iteratedFDerivWithin_congr heq hp,
        iteratedFDerivWithin_sub_apply ((hg.of_le (by simp)).contDiffWithinAt hp)
          ((hbn.of_le (by simp)).contDiffWithinAt hp) (label_uniqueDiffOn a) hp,
        iteratedFDerivWithin_const_smul_apply ((hU.of_le (by simp)).contDiffWithinAt hp)
          (label_uniqueDiffOn a) hp]
      calc
        _ ≤ weight * (‖iteratedFDerivWithin ℝ n g S p‖ +
            ‖b • iteratedFDerivWithin ℝ n U S p‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hweight
        _ = weight * ‖iteratedFDerivWithin ℝ n g S p‖ +
            |b| * (weight * ‖iteratedFDerivWithin ℝ n U S p‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
        _ ≤ M + |b| * (C * M) :=
          add_le_add hgn (mul_le_mul_of_nonneg_left hUn (abs_nonneg b))
        _ = _ := by ring
    have hZ (w : E) : weight * ‖iteratedFDerivWithin ℝ n
        (fun q ↦ fderivWithin ℝ U S q (0, w)) S p‖ ≤ C * (M * ‖w‖) := by
      let G (q : ℝ × E) := fderivWithin ℝ g S q (0, w)
      have hG : ContDiffOn ℝ ∞ G S :=
        (hg.fderivWithin (label_uniqueDiffOn a) (by simp)).clm_apply contDiffOn_const
      rw [iteratedFDerivWithin_congr (fderivWithin_labelDampedIntegral_label hg w) hp]
      refine h hG hW (mul_nonneg hM (norm_nonneg _)) (fun k hk q hq ↦ ?_) p hp
      have hw : ‖((0, w) : ℝ × E)‖ = ‖w‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      calc
        _ ≤ (W q.2 * (1 + |q.1|) ^ j) *
            (‖iteratedFDerivWithin ℝ (k + 1) g S q‖ * ‖((0, w) : ℝ × E)‖) :=
          mul_le_mul_of_nonneg_left (norm_label_jet_direction_le hg hq k (0, w))
            (mul_nonneg (hW _) (by positivity))
        _ = ((W q.2 * (1 + |q.1|) ^ j) *
            ‖iteratedFDerivWithin ℝ (k + 1) g S q‖) * ‖w‖ := by simp only [hw, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hs _ (Nat.succ_le_succ hk) q hq) (norm_nonneg _)
    change weight * ‖iteratedFDerivWithin ℝ (n + 1) U S p‖ ≤ _
    rw [← Real.norm_of_nonneg hweight, ← norm_smul]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    let m := Fin.init v
    let w := v (Fin.last n)
    have hv : Fin.snoc m w = v := Fin.snoc_init_self v
    have hprod : (∏ i, ‖v i‖) = (∏ i, ‖m i‖) * ‖w‖ := Fin.prod_univ_castSucc _
    have hprod₀ : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i)
    have heval {f : ℝ × E → ℝ} {B : ℝ}
        (hB : weight * ‖iteratedFDerivWithin ℝ n f S p‖ ≤ B) :
        weight * ‖iteratedFDerivWithin ℝ n f S p m‖ ≤ B * ∏ i, ‖m i‖ :=
      ((mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ m) hweight).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hB hprod₀)
    have hsplit := label_jet_snoc_split hU hp w m
    rw [hv] at hsplit
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hweight,
      hsplit, hprod]
    calc
      _ ≤ weight * (‖w.1 * iteratedFDerivWithin ℝ n T S p m‖ +
          ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ U S q (0, w.2)) S p m‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hweight
      _ = ‖w.1‖ * (weight * ‖iteratedFDerivWithin ℝ n T S p m‖) +
          weight * ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ U S q (0, w.2)) S p m‖ := by
        rw [norm_mul]
        ring
      _ ≤ ‖w‖ * (((1 + |b| * C) * M) * ∏ i, ‖m i‖) +
          (C * (M * ‖w‖)) * ∏ i, ‖m i‖ := by
        apply add_le_add
        · exact mul_le_mul (norm_fst_le w) (heval hT) (mul_nonneg hweight (norm_nonneg _))
            (norm_nonneg _)
        · exact (heval (hZ w.2)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_snd_le w) hM) hC) hprod₀)
      _ = _ := by ring

/-- Damped integration preserves rapid polynomial time decay of every joint within
derivative, with the same nonnegative weight at each label, including on the initial slice. -/
theorem rapid_labelDampedIntegral {W : E → ℝ} (hb : 0 < b)
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) (hW : ∀ z, 0 ≤ W z)
    (hsource : ∀ n j : ℕ, ∃ M : ℝ, ∀ p ∈ Ici a ×ˢ univ,
      (W p.2 * (1 + |p.1|) ^ j) * ‖iteratedFDerivWithin ℝ n g (Ici a ×ˢ univ) p‖ ≤ M) :
    ContDiffOn ℝ ∞ (labelDampedIntegral b a g) (Ici a ×ˢ univ) ∧
      ∀ n j : ℕ, ∃ C : ℝ, ∀ p ∈ Ici a ×ˢ univ,
        (W p.2 * (1 + |p.1|) ^ j) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p‖ ≤ C := by
  refine ⟨contDiffOn_labelDampedIntegral hg, fun n j ↦ ?_⟩
  have hfinite (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m, ∀ p ∈ Ici a ×ˢ univ,
      (W p.2 * (1 + |p.1|) ^ j) * ‖iteratedFDerivWithin ℝ k g (Ici a ×ˢ univ) p‖ ≤ M := by
    induction m with
    | zero =>
      obtain ⟨M, hM⟩ := hsource 0 j
      refine ⟨max 0 M, le_max_left _ _, fun k hk p hp ↦ ?_⟩
      have hk₀ := Nat.eq_zero_of_le_zero hk
      rw [hk₀]
      exact (hM p hp).trans (le_max_right _ _)
    | succ m ih =>
      obtain ⟨B, hB₀, hB⟩ := ih
      obtain ⟨M, hM⟩ := hsource (m + 1) j
      refine ⟨max B M, hB₀.trans (le_max_left _ _), fun k hk p hp ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact (hM p hp).trans (le_max_right _ _)
      · exact (hB k (Nat.le_of_lt_succ hk) p hp).trans (le_max_left _ _)
  obtain ⟨M, hM, hbound⟩ := hfinite n
  obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDerivWithin_labelDampedIntegral_le (E := E) a hb j n
  exact ⟨C * M, hC hg hW hM hbound⟩

end NLW
