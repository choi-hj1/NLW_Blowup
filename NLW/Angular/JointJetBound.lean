module

public import NLW.Angular.HigherDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Ring

/-! # Joint jets from mixed time and space derivatives

Time derivatives use the closed half-line. The space derivatives are ambient,
and the estimates can be restricted to a subset such as the unit sphere.
-/

public section

open Set
open scoped ContDiff BigOperators

namespace NLW

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ℝ} {U : Set E}

private abbrev timeJet (a : ℝ) (m : ℕ) (f : ℝ × E → F) (q : ℝ × E) : F :=
  iteratedDerivWithin m (fun r ↦ f (r, q.2)) (Ici a) q.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem timeJet_zero (f : ℝ × E → F) : timeJet a 0 f = f := by
  funext q
  simp only [timeJet, iteratedDerivWithin_zero, Prod.eta]

private abbrev slabDirection (a : ℝ) (U : Set E) (v : ℝ × E)
    (f : ℝ × E → F) (q : ℝ × E) : F :=
  fderivWithin ℝ f (Ici a ×ˢ U) q v

private theorem contDiffOn_slabDirection (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U)) (v : ℝ × E) :
    ContDiffOn ℝ ∞ (slabDirection a U v f) (Ici a ×ˢ U) :=
  ((contDiffOn_infty_iff_fderivWithin
    ((uniqueDiffOn_Ici a).prod hU.uniqueDiffOn)).mp hf).2.clm_apply contDiffOn_const

private theorem timeJet_succ_eq_slabDirection {f : ℝ × E → F} {m : ℕ}
    (hf : ContDiffOn ℝ ∞ (timeJet a m f) (Ici a ×ˢ U))
    {q : ℝ × E} (hq : q ∈ Ici a ×ˢ U) :
    timeJet a (m + 1) f q = slabDirection a U (1, 0) (timeJet a m f) q := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, q.2)) (1, 0) (Ici a) q.1 :=
    (hasDerivAt_id' q.1).hasDerivWithinAt.prodMk (hasDerivWithinAt_const q.1 (Ici a) q.2)
  have hmap : MapsTo (fun t : ℝ ↦ (t, q.2)) (Ici a) (Ici a ×ˢ U) :=
    fun _ ht ↦ ⟨ht, hq.2⟩
  have hd := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hc := hd.comp_hasDerivWithinAt_of_eq q.1 hline hmap (Prod.eta q)
  simpa only [timeJet, slabDirection, Function.comp_def, Prod.fst, Prod.snd,
    iteratedDerivWithin_succ] using hc.derivWithin (uniqueDiffOn_Ici a q.1 hq.1)

private theorem contDiffOn_timeJet (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U)) (m : ℕ) :
    ContDiffOn ℝ ∞ (timeJet a m f) (Ici a ×ˢ U) := by
  induction m with
  | zero => simpa only [timeJet_zero] using hf
  | succ m ih =>
    exact (contDiffOn_slabDirection hU ih (1, 0)).congr
      (fun _ hq ↦ timeJet_succ_eq_slabDirection ih hq)

private theorem slabDirection_comm (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U)) (v w : ℝ × E)
    {q : ℝ × E} (hq : q ∈ Ici a ×ˢ U) :
    slabDirection a U v (slabDirection a U w f) q =
      slabDirection a U w (slabDirection a U v f) q := by
  have hs := (uniqueDiffOn_Ici a).prod hU.uniqueDiffOn
  have hcl : q ∈ closure (interior (Ici a ×ˢ U)) := by
    rw [interior_prod_eq, interior_Ici, hU.interior_eq, closure_prod_eq, closure_Ioi]
    exact ⟨hq.1, subset_closure hq.2⟩
  have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
  have heval (u r : ℝ × E) :
      slabDirection a U u (slabDirection a U r f) q =
        fderivWithin ℝ (fderivWithin ℝ f (Ici a ×ˢ U)) (Ici a ×ˢ U) q u r := by
    let L := ContinuousLinearMap.apply ℝ F r
    have hd := (hD.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have h := (L.hasFDerivAt.comp_hasFDerivWithinAt q hd).fderivWithin (hs q hq)
    exact congrArg (fun A : (ℝ × E) →L[ℝ] F ↦ A u) h
  rw [heval, heval]
  exact (hf q hq).isSymmSndFDerivWithinAt (by simp) hs hcl hq v w

private theorem timeJet_slabDirection (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U)) (v : ℝ × E) (m : ℕ) :
    EqOn (timeJet a m (slabDirection a U v f))
      (slabDirection a U v (timeJet a m f)) (Ici a ×ˢ U) := by
  induction m with
  | zero => simpa only [timeJet_zero] using
      (eqOn_refl (slabDirection a U v f) (Ici a ×ˢ U))
  | succ m ih =>
    intro q hq
    rw [timeJet_succ_eq_slabDirection (contDiffOn_timeJet hU (contDiffOn_slabDirection hU hf v) m)
      hq]
    change fderivWithin ℝ (timeJet a m (slabDirection a U v f)) (Ici a ×ˢ U) q (1, 0) = _
    rw [fderivWithin_congr' ih hq]
    change slabDirection a U (1, 0) (slabDirection a U v (timeJet a m f)) q =
      slabDirection a U v (timeJet a (m + 1) f) q
    rw [slabDirection_comm hU (contDiffOn_timeJet hU hf m) _ _ hq]
    exact congrArg (fun L : (ℝ × E) →L[ℝ] F ↦ L v)
      (fderivWithin_congr' (fun _ hz ↦
        (timeJet_succ_eq_slabDirection (contDiffOn_timeJet hU hf m) hz).symm) hq)

private theorem slabDirection_space (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U))
    {t : ℝ} (ht : a ≤ t) {x : E} (hx : x ∈ U) (v : E) :
    slabDirection a U (0, v) f (t, x) = fderiv ℝ (fun y ↦ f (t, y)) x v := by
  have hline := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have hmap : MapsTo (fun y : E ↦ (t, y)) U (Ici a ×ˢ U) := fun _ hy ↦ ⟨ht, hy⟩
  have hd := (hf.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have h := (hd.comp x hline.hasFDerivWithinAt hmap).hasFDerivAt (hU.mem_nhds hx)
  exact (congrArg (fun L : E →L[ℝ] F ↦ L v) h.fderiv).symm

private theorem norm_iteratedFDerivWithin_direction_le (s : Set E) (hs : UniqueDiffOn ℝ s)
    {x : E} (hx : x ∈ s) {f : E → F} (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) (v : E) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ fderivWithin ℝ f s y v) s x‖ ≤
      ‖iteratedFDerivWithin ℝ (n + 1) f s x‖ * ‖v‖ := by
  have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hx]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [iteratedFDerivWithin_clm_apply_const_apply hs hD (by simp) hx]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)

private theorem norm_mixedJet_spaceDirection_le (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U))
    {t : ℝ} (ht : a ≤ t) {x : E} (hx : x ∈ U) (m n : ℕ) (v : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ timeJet a m (slabDirection a U (0, v) f) (t, y)) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ timeJet a m f (t, y)) x‖ * ‖v‖ := by
  let g : E → F := fun y ↦ timeJet a m f (t, y)
  have hg : ContDiffOn ℝ ∞ g U := (contDiffOn_timeJet hU hf m).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ ⟨ht, hy⟩)
  rw [← iteratedFDerivWithin_of_isOpen n hU hx, ← iteratedFDerivWithin_of_isOpen (n + 1) hU hx]
  have he : EqOn (fun y ↦ timeJet a m (slabDirection a U (0, v) f) (t, y))
      (fun y ↦ fderivWithin ℝ g U y v) U := by
    intro y hy
    change timeJet a m (slabDirection a U (0, v) f) (t, y) = fderivWithin ℝ g U y v
    rw [timeJet_slabDirection hU hf (0, v) m (show (t, y) ∈ Ici a ×ˢ U from ⟨ht, hy⟩),
      slabDirection_space hU (contDiffOn_timeJet hU hf m) ht hy,
      fderivWithin_of_isOpen hU hy]
  rw [iteratedFDerivWithin_congr he hx n]
  exact norm_iteratedFDerivWithin_direction_le U hU.uniqueDiffOn hx hg n v

private theorem mixedJet_timeDirection (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U))
    {t : ℝ} (ht : a ≤ t) {x : E} (hx : x ∈ U) (m n : ℕ) :
    iteratedFDeriv ℝ n (fun y ↦ timeJet a m (slabDirection a U (1, 0) f) (t, y)) x =
      iteratedFDeriv ℝ n (fun y ↦ timeJet a (m + 1) f (t, y)) x := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hx, ← iteratedFDerivWithin_of_isOpen n hU hx]
  apply iteratedFDerivWithin_congr _ hx n
  intro y hy
  have hq : (t, y) ∈ Ici a ×ˢ U := ⟨ht, hy⟩
  exact (timeJet_slabDirection hU hf (1, 0) m hq).trans
    (timeJet_succ_eq_slabDirection (contDiffOn_timeJet hU hf m) hq).symm

/-- A common bound on the mixed jets of total order N bounds the joint jet by
2 ^ N times that bound, including at the closed time endpoint. -/
theorem norm_iteratedFDerivWithin_slab_le_of_mixed
    (hU : IsOpen U) {t : ℝ} (ht : a ≤ t) {x : E} (hx : x ∈ U)
    (N : ℕ) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U)) {B : ℝ} (hB : 0 ≤ B)
    (hmixed : ∀ m n : ℕ, m + n = N →
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun r ↦ f (r, y)) (Ici a) t) x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ N f (Ici a ×ˢ U) (t, x)‖ ≤ (2 : ℝ) ^ N * B := by
  have hs := (uniqueDiffOn_Ici a).prod hU.uniqueDiffOn
  have hq : (t, x) ∈ Ici a ×ˢ U := ⟨ht, hx⟩
  induction N generalizing f B with
  | zero =>
    simpa only [norm_iteratedFDerivWithin_zero, norm_iteratedFDeriv_zero, iteratedDerivWithin_zero,
      pow_zero, one_mul] using hmixed 0 0 rfl
  | succ N ih =>
    have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
    rw [← norm_iteratedFDerivWithin_fderivWithin hs hq]
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (pow_nonneg (by norm_num) _) hB)
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hB)
        (Finset.prod_nonneg fun i _ ↦ norm_nonneg (w i)))
    intro v
    rw [← iteratedFDerivWithin_clm_apply_const_apply hs hD (by simp) hq]
    have hv : v.1 • ((1, 0) : ℝ × E) + (0, v.2) = v := by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero,
        zero_add, Prod.eta]
    have he : (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ U) q v) =
        fun q ↦ v.1 • slabDirection a U (1, 0) f q + slabDirection a U (0, v.2) f q := by
      funext q
      conv_lhs => rw [← hv, map_add, map_smul]
    have htime := contDiffOn_slabDirection hU hf (1, 0)
    have hspace := contDiffOn_slabDirection hU hf (0, v.2)
    rw [he, fun_iteratedFDerivWithin_add_apply
      (((htime.const_smul v.1) _ hq).of_le (by simp)) ((hspace _ hq).of_le (by simp)) hs hq,
      show (fun q ↦ v.1 • slabDirection a U (1, 0) f q) =
        v.1 • slabDirection a U (1, 0) f from rfl,
      iteratedFDerivWithin_const_smul_apply ((htime _ hq).of_le (by simp)) hs hq]
    have htbound := ih htime hB (fun m n hmn ↦ by
      change ‖iteratedFDeriv ℝ n (fun y ↦ timeJet a m (slabDirection a U (1, 0) f) (t, y)) x‖ ≤ B
      rw [mixedJet_timeDirection hU hf ht hx]
      exact hmixed (m + 1) n (by omega))
    have hxbound := ih hspace (mul_nonneg hB (norm_nonneg v.2)) (fun m n hmn ↦
      (norm_mixedJet_spaceDirection_le hU hf ht hx m n v.2).trans
        (mul_le_mul_of_nonneg_right (hmixed m (n + 1) (by omega)) (norm_nonneg _)))
    simp only [add_apply, smul_apply]
    have hP : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (w i)
    have hC : 0 ≤ (2 : ℝ) ^ N * B := mul_nonneg (pow_nonneg (by norm_num) _) hB
    calc
      _ ≤ ‖v.1‖ * (((2 : ℝ) ^ N * B) * ∏ i, ‖w i‖) +
          ((2 : ℝ) ^ N * (B * ‖v.2‖)) * ∏ i, ‖w i‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (ContinuousMultilinearMap.le_of_opNorm_le htbound _) (norm_nonneg _)
        · exact ContinuousMultilinearMap.le_of_opNorm_le hxbound _
      _ = ((2 : ℝ) ^ N * B * ∏ i, ‖w i‖) * (‖v.1‖ + ‖v.2‖) := by ring
      _ ≤ ((2 : ℝ) ^ N * B * ∏ i, ‖w i‖) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by rw [two_mul]; exact add_le_add (norm_fst_le v) (norm_snd_le v))
          (mul_nonneg hC hP)
      _ = _ := by rw [pow_succ]; ring

/-- Weighted mixed estimates on a spatial observation set give weighted joint
estimates on the same set with the same weight. Only the constants at the
specified total order enter the explicit joint bound. -/
theorem norm_iteratedFDerivWithin_slab_le_of_mixed_weighted
    (hU : IsOpen U) {S : Set E} (hS : S ⊆ U) {W : ℝ → ℝ} (hW : ∀ t ≥ a, 0 ≤ W t)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ U))
    (C : ℕ → ℕ → ℝ) (hC : ∀ m n, 0 ≤ C m n)
    (hmixed : ∀ (m n : ℕ) t, a ≤ t → ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun r ↦ f (r, y)) (Ici a) t) x‖ ≤
        C m n * W t)
    (N : ℕ) {t : ℝ} (ht : a ≤ t) {x : E} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ N f (Ici a ×ˢ U) (t, x)‖ ≤
      ((2 : ℝ) ^ N * ∑ m ∈ Finset.range (N + 1), C m (N - m)) * W t := by
  rw [mul_assoc]
  apply norm_iteratedFDerivWithin_slab_le_of_mixed hU ht (hS hx) N hf
    (mul_nonneg (Finset.sum_nonneg fun m _ ↦ hC m _) (hW t ht))
  intro m n hmn
  refine (hmixed m n t ht x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW t ht))
  have hn : N - m = n := by omega
  rw [← hn]
  exact Finset.single_le_sum (fun j _ ↦ hC j _) (Finset.mem_range.mpr (by omega))

/-- Separate weighted estimates of every mixed jet give the joint time-jet
bound on any observation set in the full closed slab. -/
theorem HasTimeJetBound.of_mixed {S : Set E} {W : ℝ → ℝ} {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E))) (hW : ∀ t ≥ a, 0 ≤ W t)
    (hmixed : ∀ m n : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ a, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun r ↦ f (r, y)) (Ici a) t) x‖ ≤
        C * W t) :
    HasTimeJetBound a S W f := by
  choose C hC hb using hmixed
  refine ⟨hf, fun N ↦ ⟨(2 : ℝ) ^ N * ∑ m ∈ Finset.range (N + 1), C m (N - m), ?_, ?_⟩⟩
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun m _ ↦ hC m _)
  · intro t ht x hx
    exact norm_iteratedFDerivWithin_slab_le_of_mixed_weighted isOpen_univ
      (subset_univ S) hW hf C hC hb N ht hx

/-- Mixed rapid bounds give joint rapid time jets on the same observation set,
in particular on the unit sphere, for every integer time weight. -/
theorem HasRapidTimeJets.of_mixed {S : Set E} {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E)))
    (hmixed : ∀ (b : ℤ) (m n : ℕ), ∃ C ≥ (0 : ℝ), ∀ t ≥ a, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun r ↦ f (r, y)) (Ici a) t) x‖ ≤
        C * (1 + |t|) ^ b) :
    HasRapidTimeJets a S f :=
  fun b ↦ HasTimeJetBound.of_mixed hf
    (fun t _ ↦ zpow_nonneg (add_nonneg zero_le_one (abs_nonneg t)) b) (hmixed b)

/-- A real-valued smooth extension with rapid mixed jets has rapid joint jets
after inclusion into the complex numbers. -/
theorem HasRapidTimeJets.of_mixed_real {S : Set E} {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E)))
    (hmixed : ∀ (b : ℤ) (m n : ℕ), ∃ C ≥ (0 : ℝ), ∀ t ≥ a, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun r ↦ f (r, y)) (Ici a) t) x‖ ≤
        C * (1 + |t|) ^ b) :
    HasRapidTimeJets a S (fun q ↦ (f q : ℂ)) := by
  intro b
  choose C hC hb using hmixed b
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hf, fun N ↦
    ⟨(2 : ℝ) ^ N * ∑ m ∈ Finset.range (N + 1), C m (N - m), ?_, ?_⟩⟩
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun m _ ↦ hC m _)
  · intro t ht x hx
    have hs := (uniqueDiffOn_Ici a).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set E))
    have hq : (t, x) ∈ Ici a ×ˢ (univ : Set E) := ⟨ht, mem_univ _⟩
    change ‖iteratedFDerivWithin ℝ N (Complex.ofRealLI ∘ f) _ (t, x)‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hf _ hq) hs hq (by simp)]
    exact norm_iteratedFDerivWithin_slab_le_of_mixed_weighted isOpen_univ (subset_univ S)
      (fun r _ ↦ zpow_nonneg (add_nonneg zero_le_one (abs_nonneg r)) b) hf C hC hb N ht hx

end

end NLW
