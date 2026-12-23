module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import NLW.Angular.LayerTaper
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed trace estimates for moving departure graphs

A short radial displacement preserves its small factor under mixed differentiation
in the graph parameters. The estimate uses ambient radial derivatives on the
segments swept out by the graphs.
-/

public section

open Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_mixed_jet_mul_le {s : Set E} {x : E} {f g : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (n : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfa : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ A)
    (hgb : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y * g y) s x‖ ≤ 2 ^ n * (A * B) := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (n := n) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range_succ_iff.mp hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfa i hi') (hgb (n - i) (Nat.sub_le _ _)) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num

private theorem norm_mixed_jet_graph_le {s : Set E} {x : E} {a : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (ha : ContDiffOn ℝ ∞ a s)
    {j : ℕ} (hj : 1 ≤ j) {D : ℝ} (hD : 1 ≤ D)
    (haD : ‖iteratedFDerivWithin ℝ j a s x‖ ≤ D) :
    ‖iteratedFDerivWithin ℝ j (fun y ↦ (a y, y)) s x‖ ≤ D ^ j := by
  have hid : ‖iteratedFDerivWithin ℝ j (id : E → E) s x‖ ≤ 1 := by
    calc
      _ = ‖iteratedFDeriv ℝ j (id : E → E) x‖ :=
        congrArg norm (iteratedFDerivWithin_eq_iteratedFDeriv hs contDiff_id.contDiffAt hx)
      _ ≤ 1 := by
        change ‖iteratedFDeriv ℝ j (ContinuousLinearMap.id ℝ E) x‖ ≤ 1
        rcases eq_or_lt_of_le hj with he | he
        · rw [← he, norm_iteratedFDeriv_one, (ContinuousLinearMap.id ℝ E).fderiv]
          exact ContinuousLinearMap.norm_id_le
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 + 1 := ⟨j - 2, by omega⟩
          rw [← norm_iteratedFDeriv_fderiv]
          have hd : fderiv ℝ (ContinuousLinearMap.id ℝ E) =
              fun _ : E ↦ ContinuousLinearMap.id ℝ E :=
            funext fun _ ↦ (ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv
          rw [hd, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          exact zero_le_one
  have h := iteratedFDerivWithin_prodMk (ha x hx)
    (contDiff_id.contDiffWithinAt : ContDiffWithinAt ℝ ∞ (id : E → E) s x) hs hx
    (i := j) (by simp)
  rw [show (fun y : E ↦ (a y, y)) = (fun y ↦ (a y, id y)) from rfl, h,
    ContinuousMultilinearMap.opNorm_prod]
  exact (max_le haD (hid.trans hD)).trans (le_self_pow₀ hD (by omega))

private theorem norm_mixed_jet_segment_le {s : Set E} {x : E} {a b : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    {t K : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ)
    (haK : ‖iteratedFDerivWithin ℝ j a s x‖ ≤ K)
    (hbK : ‖iteratedFDerivWithin ℝ j b s x‖ ≤ K) :
    ‖iteratedFDerivWithin ℝ j (fun y ↦ (1 - t) * a y + t * b y) s x‖ ≤ K := by
  have ha' := (ha x hx).of_le (show (j : ℕ∞ω) ≤ ∞ by simp)
  have hb' := (hb x hx).of_le (show (j : ℕ∞ω) ≤ ∞ by simp)
  have h := fun_iteratedFDerivWithin_add_apply (ha'.const_smul (1 - t)) (hb'.const_smul t) hs hx
  change ‖iteratedFDerivWithin ℝ j (fun y ↦ (1 - t) • a y + t • b y) s x‖ ≤ K
  rw [h]
  change ‖iteratedFDerivWithin ℝ j ((1 - t) • a) s x +
    iteratedFDerivWithin ℝ j (t • b) s x‖ ≤ K
  rw [iteratedFDerivWithin_const_smul_apply ha' hs hx,
    iteratedFDerivWithin_const_smul_apply hb' hs hx]
  calc
    _ ≤ ‖(1 - t) • iteratedFDerivWithin ℝ j a s x‖ +
        ‖t • iteratedFDerivWithin ℝ j b s x‖ := norm_add_le _ _
    _ ≤ (1 - t) * K + t * K := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left haK (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hbK ht.1)
    _ = K := by ring

private theorem moving_trace_sub_eq_integral {T : Set (ℝ × E)} (hT : IsOpen T)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F T) (y : E) (a b : ℝ)
    (hmap : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) * a + t * b, y) ∈ T) :
    F (b, y) - F (a, y) = (b - a) * ∫ t in (0 : ℝ)..1,
      fderiv ℝ F ((1 - t) * a + t * b, y) (1, 0) := by
  let q (t : ℝ) := ((1 - t) * a + t * b, y)
  have hd (t : ℝ) : HasDerivAt q (b - a, 0) t := by
    have ha := ((hasDerivAt_id t).const_sub 1).mul_const a
    have hb := (hasDerivAt_id t).mul_const b
    simpa only [q, id_eq, neg_one_mul, one_mul, sub_eq_add_neg, add_comm, Pi.add_apply]
      using (ha.add hb).prodMk (hasDerivAt_const t y)
  have hdt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ q) ((b - a) * fderiv ℝ F (q t) (1, 0)) t := by
    have h := ((hF.contDiffAt (hT.mem_nhds (hmap t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
    have hv : ((b - a, 0) : ℝ × E) = (b - a) • ((1, 0) : ℝ × E) := by simp
    rwa [hv, map_smul, smul_eq_mul] at h
  have hcont : ContinuousOn (fun t ↦ (b - a) * fderiv ℝ F (q t) (1, 0))
      (Icc (0 : ℝ) 1) := by
    apply continuousOn_const.mul
    have hJ : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ F z (1, 0)) T := by
      intro z hz
      exact (((hF.contDiffAt (hT.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    exact hJ.continuousOn.comp (by unfold q; fun_prop) hmap
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hdt t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hcont)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [Function.comp_apply, q, sub_self, zero_mul, one_mul, zero_add, sub_zero,
    add_zero] using hi.symm

/-- Mixed jet estimate for the change of a radial profile between two graphs.
The displacement budget B applies to the jets of the graph difference.
K bounds the graph jets, and M bounds the ambient radial derivative jets
along the interpolating segment. A small B stays as an explicit factor. -/
theorem norm_iteratedFDerivWithin_moving_trace_sub_le
    {s : Set E} {T : Set (ℝ × E)} (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (hT : IsOpen T) {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F T)
    {a b : E → ℝ} (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hmap : ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) * a y + t * b y, y) ∈ T)
    (n : ℕ) {x : E} (hx : x ∈ s) {K B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (haK : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j a s x‖ ≤ K)
    (hbK : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j b s x‖ ≤ K)
    (hdisp : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (fun y ↦ b y - a y) s x‖ ≤ B)
    (hjet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ F z (1, 0))
        ((1 - t) * a x + t * b x, x)‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ F (b y, y) - F (a y, y)) s x‖ ≤
      2 ^ n * (B * (n.factorial * M * (max 1 K) ^ n)) := by
  let J (z : ℝ × E) := fderiv ℝ F z (1, 0)
  let q (y : E) (t : ℝ) := ((1 - t) * a y + t * b y, y)
  have hJ : ContDiffOn ℝ ∞ J T := by
    intro z hz
    have hz' := hF.contDiffAt (hT.mem_nhds hz)
    exact ((hz'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ (Function.uncurry q) (s ×ˢ Icc (0 : ℝ) 1) := by
    have h₁ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ a p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      ha.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    have h₂ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ b p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      hb.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    exact (((contDiffOn_const.sub contDiff_snd.contDiffOn).mul h₁).add
      (contDiff_snd.contDiffOn.mul h₂)).prodMk contDiff_fst.contDiffOn
  let I (y : E) (t : ℝ) := J (q y t)
  have hI : ContDiffOn ℝ ∞ (Function.uncurry I) (s ×ˢ Icc (0 : ℝ) 1) :=
    hJ.comp hq (fun p hp ↦ hmap p.1 hp.1 p.2 hp.2)
  have heq (y : E) (hy : y ∈ s) :
      F (b y, y) - F (a y, y) = (b y - a y) * ∫ t in (0 : ℝ)..1, I y t :=
    moving_trace_sub_eq_integral hT hF y (a y) (b y) (hmap y hy)
  rw [iteratedFDerivWithin_congr heq hx n]
  apply norm_mixed_jet_mul_le hs' hx (hb.sub ha) (contDiffOn_unit_intervalIntegral hs hs' hI) n hB hdisp
  intro j hj
  rw [iteratedFDerivWithin_unit_intervalIntegral hs hs' hI j hx]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDerivWithin ℝ j (I · t) s x‖ ≤
        j.factorial * M * (max 1 K) ^ j := by
    have hq' : ContDiffOn ℝ ∞ (fun y ↦ q y t) s :=
      ((ha.const_smul (1 - t)).add (hb.const_smul t)).prodMk contDiff_id.contDiffOn
    apply norm_iteratedFDerivWithin_comp_le hJ hq' (by simp) hT.uniqueDiffOn hs'
      (fun y hy ↦ hmap y hy t ht) hx
    · intro k hk
      rw [iteratedFDerivWithin_of_isOpen k hT (hmap x hx t ht)]
      exact hjet t ht k (hk.trans hj)
    · intro k hk hkj
      exact norm_mixed_jet_graph_le hs' hx ((ha.const_smul (1 - t)).add (hb.const_smul t))
        hk (le_max_left _ _)
        ((norm_mixed_jet_segment_le hs' hx ha hb ht k
          (haK k (hkj.trans hj)) (hbK k (hkj.trans hj))).trans (le_max_right _ _))
  have hnfac : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (n.factorial : ℝ) * M * (max 1 K) ^ n)
    (f := fun t ↦ iteratedFDerivWithin ℝ j (I · t) s x)
    (fun t ht ↦ (hbound t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hnfac hM)
        (pow_le_pow_right₀ (le_max_left _ _) hj) (by positivity) (by positivity)))
  simpa only [sub_zero, abs_one, mul_one] using hint

/-- Mixed Taylor remainder between moving graphs, after subtracting the radial
slope at the fixed section zero. For graph jets of size K and displacement
jets of size B, the error retains both small factors B and K. In the scaled
axial coordinate a displacement of order epsilon in both graphs therefore
gives an order-two remainder times the ambient second radial derivative budget. -/
theorem norm_iteratedFDerivWithin_moving_trace_sub_slope_le
    {s : Set E} {T : Set (ℝ × E)} (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (hT : IsOpen T) (hTc : Convex ℝ T) {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F T)
    {a b : E → ℝ} (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hzero : ∀ y ∈ s, (0, y) ∈ T)
    (haT : ∀ y ∈ s, (a y, y) ∈ T) (hbT : ∀ y ∈ s, (b y, y) ∈ T)
    (n : ℕ) {x : E} (hx : x ∈ s) {K B M : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (haK : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j a s x‖ ≤ K)
    (hbK : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j b s x‖ ≤ K)
    (hdisp : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (fun y ↦ b y - a y) s x‖ ≤ B)
    (hjet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ F w (1, 0)) z (1, 0))
        (u * ((1 - t) * a x + t * b x), x)‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦
      F (b y, y) - F (a y, y) - (b y - a y) * fderiv ℝ F (0, y) (1, 0)) s x‖ ≤
      2 ^ n * (B * (2 ^ n * (K * (n.factorial * M * (max 1 K) ^ n)))) := by
  let J (z : ℝ × E) := fderiv ℝ F z (1, 0)
  let c (t : ℝ) (y : E) := (1 - t) * a y + t * b y
  let I (y : E) (t : ℝ) := J (c t y, y) - J (0, y)
  have hconv (y : E) {u v t : ℝ} (hu : (u, y) ∈ T) (hv : (v, y) ∈ T)
      (ht : t ∈ Icc (0 : ℝ) 1) : ((1 - t) * u + t * v, y) ∈ T := by
    have h := hTc hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_smul, sub_add_cancel,
      one_smul] using h
  have hcT (y : E) (hy : y ∈ s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (c t y, y) ∈ T := hconv y (haT y hy) (hbT y hy) ht
  have hJ : ContDiffOn ℝ ∞ J T := by
    intro z hz
    exact (((hF.contDiffAt (hT.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hI : ContDiffOn ℝ ∞ (Function.uncurry I) (s ×ˢ Icc (0 : ℝ) 1) := by
    have h₁ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ a p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      ha.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    have h₂ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ b p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      hb.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    refine (hJ.comp ((((contDiffOn_const.sub contDiff_snd.contDiffOn).mul h₁).add
      (contDiff_snd.contDiffOn.mul h₂)).prodMk contDiff_fst.contDiffOn)
      (fun p hp ↦ hcT p.1 hp.1 p.2 hp.2)).sub ?_
    exact hJ.comp (contDiffOn_const.prodMk contDiff_fst.contDiffOn) (fun p hp ↦ hzero p.1 hp.1)
  have heq (y : E) (hy : y ∈ s) :
      F (b y, y) - F (a y, y) - (b y - a y) * J (0, y) =
        (b y - a y) * ∫ t in (0 : ℝ)..1, I y t := by
    have hcont : ContinuousOn (fun t ↦ J (c t y, y)) (Icc (0 : ℝ) 1) :=
      hJ.continuousOn.comp (by unfold c; fun_prop) (hcT y hy)
    have hin : IntervalIntegrable (fun t ↦ J (c t y, y)) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one hcont
    rw [moving_trace_sub_eq_integral hT hF y (a y) (b y) (hcT y hy)]
    change _ = (b y - a y) * ∫ t in (0 : ℝ)..1, (J (c t y, y) - J (0, y))
    rw [intervalIntegral.integral_sub hin intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, mul_sub]
  change ‖iteratedFDerivWithin ℝ n (fun y ↦
    F (b y, y) - F (a y, y) - (b y - a y) * J (0, y)) s x‖ ≤ _
  rw [iteratedFDerivWithin_congr heq hx n]
  apply norm_mixed_jet_mul_le hs' hx (hb.sub ha) (contDiffOn_unit_intervalIntegral hs hs' hI) n hB hdisp
  intro j hj
  rw [iteratedFDerivWithin_unit_intervalIntegral hs hs' hI j hx]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDerivWithin ℝ j (I · t) s x‖ ≤
        2 ^ j * (K * (j.factorial * M * (max 1 K) ^ j)) := by
    have hc : ContDiffOn ℝ ∞ (c t) s :=
      ((contDiffOn_const.mul ha).add (contDiffOn_const.mul hb))
    have hcK (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i (c t) s x‖ ≤ K :=
      norm_mixed_jet_segment_le hs' hx ha hb ht i (haK i (hi.trans hj)) (hbK i (hi.trans hj))
    have h0K (i : ℕ) (_ : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i (fun _ : E ↦ (0 : ℝ)) s x‖ ≤ K := by
      cases i with
      | zero => simpa only [norm_iteratedFDerivWithin_zero, norm_zero] using hK
      | succ i => simpa only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero] using hK
    exact norm_iteratedFDerivWithin_moving_trace_sub_le hs hs' hT hJ contDiffOn_const hc
      (fun y hy u hu ↦ hconv y (hzero y hy) (hcT y hy t ht) hu) j hx hK hM h0K hcK
      (fun i hi ↦ by simpa only [sub_zero] using hcK i hi)
      (fun u hu i hi ↦ by
        simpa only [mul_zero, zero_add, c] using (hjet t ht u hu i (hi.trans hj)))
  have hnfac : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (2 : ℝ) ^ n * (K * (n.factorial * M * (max 1 K) ^ n)))
    (f := fun t ↦ iteratedFDerivWithin ℝ j (I · t) s x)
    (fun t ht ↦ (hbound t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht))).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right hnfac hM)
            (pow_le_pow_right₀ (le_max_left _ _) hj) (by positivity) (by positivity)) hK)
        (by positivity) (by positivity)))
  simpa only [sub_zero, abs_one, mul_one] using hint

/-- Pull a layer potential back through a local radial inverse and compute
its physical velocity. The same identity applies to the untapered profile
and to a profile multiplied by either radial taper. -/
theorem layer_graph_velocity_eq_of_local_inverse
    {b ρ G h : ℝ → ℝ} {κ ε dB : ℝ}
    (hε : ε ≠ 0) (hdB : dB ≠ 0)
    (hb : HasDerivAt b (-(ε ^ 2) * dB) (ρ κ))
    (hρ : DifferentiableAt ℝ ρ κ) (hinv : b ∘ ρ =ᶠ[nhds κ] id)
    (hG : DifferentiableAt ℝ G κ) (hh : DifferentiableAt ℝ h (ρ κ)) :
    2 * deriv (fun k ↦ G k + ε ^ 4 * h (ρ k)) κ =
      2 * deriv G κ - ε ^ 2 * (2 * deriv h (ρ κ) / dB) := by
  have hchain := (hb.comp κ hρ.hasDerivAt).congr_of_eventuallyEq hinv.symm
  have hproduct : (-(ε ^ 2) * dB) * deriv ρ κ = 1 := by
    rw [← hchain.deriv, deriv_id]
  have hρ' : deriv ρ κ = (-(ε ^ 2) * dB)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hε)) hdB)).2
      ((mul_comm _ _).trans hproduct)
  have hp : HasDerivAt (fun k ↦ G k + ε ^ 4 * h (ρ k))
      (deriv G κ + ε ^ 4 * (deriv h (ρ κ) * deriv ρ κ)) κ :=
    hG.hasDerivAt.fun_add ((hh.hasDerivAt.comp κ hρ.hasDerivAt).const_mul (ε ^ 4))
  rw [hp.deriv, hρ']
  field_simp
  ring

/-- On the open region before the second taper begins, the two physical
potentials agree locally. In particular every local differential expression
computed from the potentials agrees there. -/
theorem eventuallyEq_layer_interior_potential
    {ρ G h : ℝ → ℝ} {κ ε r₁ : ℝ} (hρ : ContinuousAt ρ κ) (hleft : ρ κ < r₁ + 1) :
    (fun k ↦ G k + ε ^ 4 * (layerTaper r₁ (ρ k) * h (ρ k))) =ᶠ[nhds κ]
      (fun k ↦ G k + ε ^ 4 * h (ρ k)) := by
  have hn : ∀ᶠ k in nhds κ, ρ k < r₁ + 1 :=
    hρ.eventually (gt_mem_nhds hleft)
  filter_upwards [hn] with k hk
  rw [layerTaper_eq_one hk.le, one_mul]

end NLW
