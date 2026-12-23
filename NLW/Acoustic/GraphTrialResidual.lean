module

public import NLW.Acoustic.GraphScalarEquation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Taylor cancellation and clock evaluation of graph trial residuals -/

public section

namespace NLW

open Set Function Filter
open scoped ContDiff BigOperators

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The scale derivative used for slow jets before the clocks are evaluated. -/
@[expose] noncomputable def trialScaleDerivative (f : ℝ → F) (H : ℝ) : F :=
  H • deriv f H

/-- A uniformly bounded next derivative controls a Taylor remainder with zero jet. -/
theorem norm_le_pow_succ_of_zero_taylor_jet {f : ℝ → F} {n : ℕ} {b D H : ℝ}
    (hb : 0 < b) (hH : H ∈ Icc 0 b) (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hz : ∀ j ≤ n, iteratedDeriv j f 0 = 0)
    (hD : ∀ t ∈ Icc 0 b, ‖iteratedDeriv (n + 1) f t‖ ≤ D) :
    ‖f H‖ ≤ D * H ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have hu := uniqueDiffOn_Icc hb
  have htail : taylorWithinEval f n (Icc 0 b) 0 H = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.of_le (by exact_mod_cast hj'.trans (Nat.le_succ n))).contDiffAt
      (left_mem_Icc.mpr hb.le), hz _ hj', smul_zero]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖iteratedDerivWithin (n + 1) f (Icc 0 b) t‖ ≤ D := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt ht]
    exact hD _ ht
  simpa only [htail, sub_zero] using
    taylor_mean_remainder_bound (n := n) hf.contDiffOn hH hbound

private theorem contDiff_trialScaleDerivative {f : ℝ → F} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ m (trialScaleDerivative f) :=
  contDiff_id.smul (ContDiff.deriv' (by simpa only [Nat.cast_add, Nat.cast_one] using hf))

private theorem iteratedDeriv_trialScaleDerivative {f : ℝ → F} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (H : ℝ) :
    iteratedDeriv m (trialScaleDerivative f) H =
      H • iteratedDeriv (m + 1) f H + (m : ℝ) • iteratedDeriv m f H := by
  induction m generalizing H with
  | zero => simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one, Nat.cast_zero,
      zero_smul, add_zero, trialScaleDerivative]
  | succ m ih =>
    have hm : ContDiff ℝ (m + 1 : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))
    have h₁ := hf.differentiable_iteratedDeriv (m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
    have h₂ := hm.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
    rw [iteratedDeriv_succ, funext (ih hm)]
    have hd := (((hasDerivAt_id' H).smul (h₁ H).hasDerivAt).add
      ((h₂ H).hasDerivAt.const_smul (m : ℝ))).deriv
    change deriv ((fun x : ℝ => x) • iteratedDeriv (m + 1) f + (m : ℝ) • iteratedDeriv m f) H = _
    rw [hd, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    simp only [one_smul, Nat.cast_succ]
    rw [add_smul, one_smul]
    abel

/-- Vanishing scale jets survive repeated Euler derivatives. The estimate is
uniform in additional parameters, including angle and space derivatives, when
the bounds on the ordinary scale derivatives are uniform. -/
theorem norm_iterate_trialScaleDerivative_le_of_zero_taylor_jet {ι : Type*}
    {f : ι → ℝ → F} {n k : ℕ} {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hf : ∀ i, ContDiff ℝ (n + 1 + k : ℕ) (f i))
    (hz : ∀ i j, j ≤ n → iteratedDeriv j (f i) 0 = 0)
    (hD : ∀ j ≤ n + 1 + k, ∃ D ≥ (0 : ℝ), ∀ i, ∀ t ∈ Icc 0 b,
      ‖iteratedDeriv j (f i) t‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ H ∈ Icc 0 b, ‖(trialScaleDerivative^[k]) (f i) H‖ ≤
      C * H ^ (n + 1) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨D, hD₀, hD⟩ := hD (n + 1) (by omega)
    refine ⟨D / (Nat.factorial n : ℝ), div_nonneg hD₀ (Nat.cast_nonneg _), fun i H hH ↦ ?_⟩
    rw [Function.iterate_zero_apply, div_mul_eq_mul_div]
    exact norm_le_pow_succ_of_zero_taylor_jet hb hH (hf i) (hz i) (hD i)
  | succ k ih =>
    have hs (i : ι) : ContDiff ℝ (n + 1 + k : ℕ) (trialScaleDerivative (f i)) :=
      contDiff_trialScaleDerivative (hf i)
    have hj (i : ι) (j : ℕ) (hj : j ≤ n + 1 + k) (t : ℝ) :=
      iteratedDeriv_trialScaleDerivative ((hf i).of_le (by exact_mod_cast Nat.succ_le_succ hj)) t
    rw [Function.iterate_succ]
    apply ih hs
    · intro i j hj'
      rw [hj i j (by omega), zero_smul, hz i j hj', smul_zero, add_zero]
    · intro j hj'
      obtain ⟨A, hA, hAb⟩ := hD (j + 1) (by omega)
      obtain ⟨B, hB, hBb⟩ := hD j (by omega)
      refine ⟨A + (j : ℝ) * B, add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) hB),
        fun i t ht ↦ ?_⟩
      rw [hj i j hj']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_left (hAb i t ht) ht.1).trans
          (mul_le_of_le_one_left hA (ht.2.trans hb₁))
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul_of_nonneg_left (hBb i t ht) (Nat.cast_nonneg j)

omit [NormedSpace ℝ F] in
/-- An error of order 400 preserves order 201 in the same norm.
The result applies directly to each slow mixed derivative tensor. -/
theorem norm_le_pow_201_of_smoothing {f g : F} {H A B : ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hB : 0 ≤ B)
    (hf : ‖f‖ ≤ A * H ^ (201 : ℕ)) (herr : ‖g - f‖ ≤ B * H ^ (400 : ℕ)) :
    ‖g‖ ≤ (A + B) * H ^ (201 : ℕ) := by
  calc
    ‖g‖ = ‖f + (g - f)‖ := by congr 1; abel
    _ ≤ ‖f‖ + ‖g - f‖ := norm_add_le _ _
    _ ≤ A * H ^ (201 : ℕ) + B * H ^ (201 : ℕ) :=
      add_le_add hf (herr.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hH hH₁ (by decide)) hB))
    _ = _ := (add_mul _ _ _).symm

/-- A uniform derivative bound on the segment between the original and smoothed
input jets transfers the smoothing error through a nonlinear residual jet map. -/
theorem norm_trial_jet_map_sub_le_pow_400 {J : Type*} [NormedAddCommGroup J]
    [NormedSpace ℝ J] {G : J → F} {u v : J} {H B L : ℝ}
    (hL : 0 ≤ L) (herr : ‖v - u‖ ≤ B * H ^ (400 : ℕ))
    (hdiff : ∀ w ∈ segment ℝ u v, DifferentiableAt ℝ G w)
    (hbound : ∀ w ∈ segment ℝ u v, ‖fderiv ℝ G w‖ ≤ L) :
    ‖G v - G u‖ ≤ (L * B) * H ^ (400 : ℕ) := by
  calc
    ‖G v - G u‖ ≤ L * ‖v - u‖ :=
      (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
        (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
    _ ≤ (L * B) * H ^ (400 : ℕ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left herr hL

section Mixed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def trialPartial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : Y) (f : Y → F) (z : Y) : F :=
  fderiv ℝ f z v

private theorem contDiff_trialPartial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : ℕ} {f : Y → F} (hf : ContDiff ℝ (j + 1 : ℕ) f) (v : Y) :
    ContDiff ℝ j (trialPartial v f) :=
  (hf.fderiv_right (by simp only [Nat.cast_add, Nat.cast_one, le_refl])).clm_apply contDiff_const

private theorem contDiff_iterate_trialPartial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j m : ℕ} {f : Y → F} (hf : ContDiff ℝ (m + j : ℕ) f) (v : Y) :
    ContDiff ℝ m ((trialPartial v)^[j] f) := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiff_trialPartial hf v)

private theorem trialPartial_comm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → F} (hf : ContDiff ℝ 2 f) (v w : Y) :
    trialPartial v (trialPartial w f) = trialPartial w (trialPartial v f) := by
  funext z
  have hd := (hf.fderiv_right (show 1 + 1 ≤ (2 : ℕ∞ω) by decide)).differentiable
    (by decide : (1 : ℕ∞ω) ≠ 0) z
  have he (u : Y) :
      fderiv ℝ (trialPartial u f) z =
        (ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ f) z) :=
    (ContinuousLinearMap.apply ℝ F u).fderiv_comp_left hd
  unfold trialPartial at *
  rw [he w, he v]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem trialPartial_iterate_comm {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : ℕ} {f : Y → F}
    (hf : ContDiff ℝ (1 + j : ℕ) f) (v w : Y) :
    (trialPartial v)^[j] (trialPartial w f) =
      trialPartial w ((trialPartial v)^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hsub : ContDiff ℝ (1 + j : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ (1 + j))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := trialPartial v) (x := f),
      ih hsub]
    apply trialPartial_comm
    have hc : ContDiff ℝ (2 : ℕ) ((trialPartial v)^[j] f) :=
      contDiff_iterate_trialPartial (by
        rw [show 2 + j = 1 + (j + 1) by omega]
        exact hf) v
    exact hc

private theorem trialPartial_space_slice {f : X × ℝ → F} {x : X} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x, t)) (v : X) :
    fderiv ℝ (fun y ↦ f (y, t)) x v = trialPartial (v, 0) f (x, t) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun L : X →L[ℝ] F ↦ L v) (hf.hasFDerivAt.comp x h).fderiv

private theorem iteratedDeriv_trial_scale_slice {f : X × ℝ → F} {j : ℕ}
    (hf : ContDiff ℝ j f) (x : X) (t : ℝ) :
    iteratedDeriv j (fun r ↦ f (x, r)) t =
      (trialPartial ((0, 1) : X × ℝ))^[j] f (x, t) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have he : deriv (fun r ↦ f (x, r)) = fun r ↦ trialPartial (0, 1) f (x, r) := by
      funext r
      have h := (hasFDerivAt_const x r).prodMk (hasFDerivAt_id (𝕜 := ℝ) r)
      have hd := (hf.differentiable (by simp : ((j + 1 : ℕ) : ℕ∞ω) ≠ 0) (x, r)).hasFDerivAt
      rw [← fderiv_apply_one_eq_deriv]
      change (fderiv ℝ (f ∘ Prod.mk x) r) 1 = _
      rw [(hd.comp r h).fderiv]
      rfl
    rw [iteratedDeriv_succ', he, Function.iterate_succ_apply]
    exact ih (contDiff_trialPartial hf _)

private theorem iteratedDeriv_comp_trial_clm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {j : ℕ} {f : ℝ → F} (hf : ContDiff ℝ j f) (L : F →L[ℝ] G) (t : ℝ) :
    iteratedDeriv j (L ∘ f) t = L (iteratedDeriv j f t) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

private theorem contDiff_trial_space_jets {f : X × ℝ → F} {m j : ℕ}
    (hf : ContDiff ℝ (j + m : ℕ) f) :
    ContDiff ℝ j (fun q : X × ℝ ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, q.2)) q.1) := by
  let L : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin m ↦ L)
  have hm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_add_left m j)
  have he (q : X × ℝ) :
      iteratedFDeriv ℝ m (fun y ↦ f (y, q.2)) q.1 = A (iteratedFDeriv ℝ m f q) := by
    let g := fun u : X × ℝ ↦ f (u + (0, q.2))
    have hg : ContDiff ℝ m g := hm.comp (contDiff_id.add contDiff_const)
    have hfun : (fun y ↦ f (y, q.2)) = g ∘ L := by
      funext y
      simp [g, L]
    rw [hfun, L.iteratedFDeriv_comp_right hg q.1 le_rfl]
    change (iteratedFDeriv ℝ m (fun u ↦ f (u + (0, q.2))) (L q.1)).compContinuousLinearMap
      (fun _ ↦ L) = _
    rw [iteratedFDeriv_comp_add_right]
    simp only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    rfl
  simp_rw [he]
  exact A.contDiff.comp (hf.iteratedFDeriv_right (by simp only [Nat.cast_add, le_refl]))

/-- If an ordinary scale jet vanishes on an open set of slow variables, its
mixed jet with any available slow derivative also vanishes there. -/
theorem iteratedDeriv_iteratedFDeriv_trial_zero {f : X × ℝ → F} {s : Set X}
    (hs : IsOpen s) {m j : ℕ} (hf : ContDiff ℝ (m + j : ℕ) f)
    (hz : ∀ x ∈ s, iteratedDeriv j (fun t ↦ f (x, t)) 0 = 0) {x : X} (hx : x ∈ s) :
    iteratedDeriv j (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x) 0 = 0 := by
  induction m generalizing f with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hc : ContDiff ℝ j (fun t ↦ f (x, t)) :=
      (show ContDiff ℝ j f by simpa only [Nat.zero_add] using hf).comp
        (contDiff_const.prodMk contDiff_id)
    simp_rw [iteratedFDeriv_zero_eq_comp]
    change iteratedDeriv j (L ∘ fun t ↦ f (x, t)) 0 = 0
    rw [iteratedDeriv_comp_trial_clm hc, hz x hx, map_zero]
  | succ m ih =>
    ext v
    let w : X := v (Fin.last m)
    let g := trialPartial (w, 0) f
    have hg : ContDiff ℝ (m + j : ℕ) g :=
      contDiff_trialPartial (by simpa only [Nat.add_right_comm] using hf) _
    have hfj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_add_left j (m + 1))
    have hfj₁ : ContDiff ℝ (1 + j : ℕ) f := hf.of_le (by exact_mod_cast (show 1 + j ≤ m + 1 + j by omega))
    have hzero (y : X) (hy : y ∈ s) : iteratedDeriv j (fun t ↦ g (y, t)) 0 = 0 := by
      have hgj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast Nat.le_add_left j m)
      rw [iteratedDeriv_trial_scale_slice hgj, trialPartial_iterate_comm hfj₁]
      let f₁ := (trialPartial ((0, 1) : X × ℝ))^[j] f
      have hc : ContDiff ℝ 1 f₁ := contDiff_iterate_trialPartial hfj₁ _
      change trialPartial (w, 0) f₁ (y, 0) = _
      rw [← trialPartial_space_slice (hc.differentiable (by decide) (y, 0))]
      have he : (fun z ↦ f₁ (z, 0)) =ᶠ[nhds y] (fun _ ↦ (0 : F)) :=
        Filter.Eventually.mono (hs.mem_nhds hy) fun z hz' ↦
          (iteratedDeriv_trial_scale_slice hfj z 0).symm.trans (hz z hz')
      rw [he.fderiv_eq]
      exact congrArg (fun L : X →L[ℝ] F ↦ L w) (hasFDerivAt_const (0 : F) y).fderiv
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ X) F v
    let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ X) F (Fin.init v)
    have hfe : ContDiff ℝ j (fun t ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ f (y, t)) x) :=
      (contDiff_trial_space_jets (by simpa only [Nat.add_comm] using hf)).comp
        (contDiff_const.prodMk contDiff_id)
    have hge : ContDiff ℝ j (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ g (y, t)) x) :=
      (contDiff_trial_space_jets (by simpa only [Nat.add_comm] using hg)).comp
        (contDiff_const.prodMk contDiff_id)
    have he : (L ∘ fun t ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ f (y, t)) x) =
        (M ∘ fun t ↦ iteratedFDeriv ℝ m (fun y ↦ g (y, t)) x) := by
      funext t
      have hfM : ContDiff ℝ (m + 1 : ℕ) f :=
        hf.of_le (by exact_mod_cast (Nat.le_add_right (m + 1) j))
      have hm : ContDiff ℝ (m + 1 : ℕ) (fun y ↦ f (y, t)) :=
        hfM.comp (contDiff_id.prodMk contDiff_const)
      have hfder : ContDiff ℝ m (fderiv ℝ (fun y ↦ f (y, t))) :=
        hm.fderiv_right (by simp only [Nat.cast_add, Nat.cast_one, le_refl])
      let N := ContinuousLinearMap.apply ℝ F w
      have hn : (N ∘ fderiv ℝ (fun y ↦ f (y, t))) = fun y ↦ g (y, t) := by
        funext y
        exact trialPartial_space_slice ((hf.differentiable (by simp) (y, t))) w
      change iteratedFDeriv ℝ (m + 1) (fun y ↦ f (y, t)) x v =
        iteratedFDeriv ℝ m (fun y ↦ g (y, t)) x (Fin.init v)
      rw [iteratedFDeriv_succ_apply_right, ← hn,
        N.iteratedFDeriv_comp_left hfder.contDiffAt le_rfl]
      rfl
    change L (iteratedDeriv j (fun t ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ f (y, t)) x) 0) = 0
    rw [← iteratedDeriv_comp_trial_clm hfe, he, iteratedDeriv_comp_trial_clm hge,
      ih hg hzero, map_zero]

/-- Taylor cancellation through order 200 implies order 201 for mixed slow
angle and spatial derivatives, including repeated scale Euler derivatives. -/
theorem exists_mixed_trial_residual_bound {f : X × ℝ → F} {s : Set X} (hs : IsOpen s)
    {m k : ℕ} {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hf : ContDiff ℝ (m + (201 + k) : ℕ) f)
    (hz : ∀ x ∈ s, ∀ j ≤ 200, iteratedDeriv j (fun t ↦ f (x, t)) 0 = 0)
    (hD : ∀ j ≤ 201 + k, ∃ D ≥ (0 : ℝ), ∀ x ∈ s, ∀ t ∈ Icc 0 b,
      ‖iteratedDeriv j (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x) t‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ s, ∀ H ∈ Icc 0 b,
      ‖(trialScaleDerivative^[k]) (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x) H‖ ≤
        C * H ^ (201 : ℕ) := by
  let g (x : s) (t : ℝ) := iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x
  have hg (x : s) : ContDiff ℝ (201 + k : ℕ) (g x) :=
    (contDiff_trial_space_jets (by simpa only [Nat.add_comm] using hf)).comp
      (contDiff_const.prodMk contDiff_id)
  have hg0 (x : s) (j : ℕ) (hj : j ≤ 200) : iteratedDeriv j (g x) 0 = 0 :=
    iteratedDeriv_iteratedFDeriv_trial_zero hs (hf.of_le (by exact_mod_cast (show m + j ≤ m + (201 + k) by omega))) (fun y hy ↦ hz y hy j hj) x.property
  obtain ⟨C, hC, hCB⟩ := norm_iterate_trialScaleDerivative_le_of_zero_taylor_jet
    (f := g) (n := 200) hb hb₁ hg hg0
    (fun j hj ↦ by
      obtain ⟨D, hD₀, hDb⟩ := hD j hj
      exact ⟨D, hD₀, fun x t ht ↦ hDb x x.property t ht⟩)
  exact ⟨C, hC, fun x hx ↦ hCB ⟨x, hx⟩⟩

/-- A smoothing error of order 400 in the mixed jets preserves the Taylor
estimate of order 201 through the same slow and scale derivative orders. -/
theorem exists_mixed_smoothed_trial_residual_bound
    {f g : X × ℝ → F} {s : Set X} (hs : IsOpen s) {m k : ℕ} {b : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hf : ContDiff ℝ (m + (201 + k) : ℕ) f)
    (hz : ∀ x ∈ s, ∀ j ≤ 200, iteratedDeriv j (fun t ↦ f (x, t)) 0 = 0)
    (hD : ∀ j ≤ 201 + k, ∃ D ≥ (0 : ℝ), ∀ x ∈ s, ∀ t ∈ Icc 0 b,
      ‖iteratedDeriv j (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x) t‖ ≤ D)
    {B : ℝ} (hB : 0 ≤ B)
    (herr : ∀ x ∈ s, ∀ H ∈ Ioc 0 b,
      ‖(trialScaleDerivative^[k]) (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ g (y, t)) x) H -
        (trialScaleDerivative^[k]) (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ f (y, t)) x) H‖ ≤
        B * H ^ (400 : ℕ)) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ s, ∀ H ∈ Ioc 0 b,
      ‖(trialScaleDerivative^[k]) (fun t ↦ iteratedFDeriv ℝ m (fun y ↦ g (y, t)) x) H‖ ≤
        C * H ^ (201 : ℕ) := by
  obtain ⟨A, hA, hAb⟩ := exists_mixed_trial_residual_bound hs hb hb₁ hf hz hD
  exact ⟨A + B, add_nonneg hA hB, fun x hx H hH ↦
    norm_le_pow_201_of_smoothing hH.1.le (hH.2.trans hb₁) hB
      (hAb x hx H ⟨hH.1.le, hH.2⟩) (herr x hx H hH)⟩

end Mixed

end Taylor


section Clocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "ST" => ℝ × Space
local notation "ClockState" => E × ℝ × ℝ
local notation "Extended" => ClockState × ST

/-- Evaluate the linear slow angles, the exponential scale and the fast phase
at the graph time. The spatial variable is passed through unchanged. -/
@[expose] noncomputable def graphTrialClock (Ωrate : E) (h δ : ℝ) (z : ST) : Extended :=
  ((z.1 • Ωrate, acousticScale h δ z.1, acousticFastPhase h δ z.1), z)

/-- The graph direction lifted to the independent clock variables and
multiplied by the scale. This vector has no inverse powers of the scale. -/
@[expose] noncomputable def graphTrialScaledVector (Ωrate : E) (δ : ℝ) (ψ : ST → ℝ)
    (v : ST) (q : Extended) : Extended :=
  let u := graphPhysicalVector ψ v q.2
  let H := q.1.2.1
  ((H • (u.1 • Ωrate), H * (-δ * H * u.1), u.1), H • u)

private theorem hasDerivAt_trial_scale (h δ a : ℝ) :
    HasDerivAt (acousticScale h δ) (-δ * acousticScale h δ a) a := by
  convert (((hasDerivAt_id' a).const_mul (-δ)).exp.const_mul h) using 1
  · funext r
    rw [acousticScale]
  · rw [acousticScale]
    ring

private theorem fderiv_graphTrialClock (Ωrate : E) {h δ : ℝ} (hh : 0 < h) (z u : ST) :
    fderiv ℝ (graphTrialClock Ωrate h δ) z u =
      ((u.1 • Ωrate, (-δ * acousticScale h δ z.1) * u.1,
        (acousticScale h δ z.1)⁻¹ * u.1), u) := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hΩrate := hf.smul_const Ωrate
  have hH := (hasDerivAt_trial_scale h δ z.1).comp_hasFDerivAt z hf
  have hθ := (hasDerivAt_acoustic_fast_phase (δ := δ) hh z.1).comp_hasFDerivAt z hf
  have hd := (hΩrate.prodMk (hH.prodMk hθ)).prodMk (hasFDerivAt_id z)
  exact congrArg (fun L : ST →L[ℝ] Extended ↦ L u) hd.fderiv

private theorem differentiableAt_graphTrialClock (Ωrate : E) {h δ : ℝ} (hh : 0 < h) (z : ST) :
    DifferentiableAt ℝ (graphTrialClock Ωrate h δ) z := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  exact ((((hf.smul_const Ωrate).prodMk
    (((hasDerivAt_trial_scale h δ z.1).comp_hasFDerivAt z hf).prodMk
      ((hasDerivAt_acoustic_fast_phase (δ := δ) hh z.1).comp_hasFDerivAt z hf))).prodMk
    (hasFDerivAt_id z)).differentiableAt)

/-- The lifted scaled directional derivative at the evaluated clocks is
the physical directional derivative multiplied by the current scale. -/
theorem graphTrial_scaled_directional_chain (Ωrate : E) {h δ : ℝ} (hh : 0 < h)
    (ψ : ST → ℝ) (v z : ST) {U : Extended → ℝ}
    (hU : DifferentiableAt ℝ U (graphTrialClock Ωrate h δ z)) :
    fderiv ℝ U (graphTrialClock Ωrate h δ z)
        (graphTrialScaledVector Ωrate δ ψ v (graphTrialClock Ωrate h δ z)) =
      acousticScale h δ z.1 * graphPhysicalDerivative ψ v (U ∘ graphTrialClock Ωrate h δ) z := by
  let H := acousticScale h δ z.1
  let u := graphPhysicalVector ψ v z
  have hH : H ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  rw [graphPhysicalDerivative, fderiv_comp z hU (differentiableAt_graphTrialClock Ωrate hh z)]
  change _ = H * fderiv ℝ U (graphTrialClock Ωrate h δ z)
    (fderiv ℝ (graphTrialClock Ωrate h δ) z u)
  rw [← smul_eq_mul, ← map_smul, fderiv_graphTrialClock Ωrate hh]
  congr 1
  change ((H • (u.1 • Ωrate), H * (-δ * H * u.1), u.1), H • u) =
    ((H • (u.1 • Ωrate), H * ((-δ * H) * u.1), H * (H⁻¹ * u.1)), H • u)
  rw [← mul_assoc H H⁻¹, mul_inv_cancel₀ hH, one_mul]

/-- A Cartesian directional derivative with the independent clock variables
and one factor of the scale included. -/
@[expose] noncomputable def graphTrialScaledDerivative (Ωrate : E) (δ : ℝ) (ψ : ST → ℝ)
    (v : ST) (U : Extended → ℝ) (q : Extended) : ℝ :=
  fderiv ℝ U q (graphTrialScaledVector Ωrate δ ψ v q)

/-- Two scaled directional derivatives produce the scaled physical second
derivative and the correction from differentiating the scale in the first. -/
theorem graphTrial_scaled_second_chain (Ωrate : E) {h δ : ℝ} (hh : 0 < h)
    {ψ : ST → ℝ} (v : ST) {U : Extended → ℝ} {Ω : Set ST} (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hs : ∀ z ∈ Ω, phaseGraphSlope 1 ψ z ≠ 0)
    (hU : ∀ z ∈ Ω, ContDiffAt ℝ ∞ U (graphTrialClock Ωrate h δ z)) {z : ST} (hz : z ∈ Ω) :
    let D := graphTrialScaledDerivative Ωrate δ ψ v
    let q := graphTrialClock Ωrate h δ z
    let H := acousticScale h δ z.1
    D (D U) q + δ * H * (graphPhysicalVector ψ v z).1 * D U q =
      H ^ 2 * graphPhysicalDerivative ψ v
        (graphPhysicalDerivative ψ v (U ∘ graphTrialClock Ωrate h δ)) z := by
  dsimp only
  let C := graphTrialClock Ωrate h δ
  let D := graphTrialScaledDerivative Ωrate δ ψ v
  let W := graphPhysicalDerivative ψ v (U ∘ C)
  let H : ST → ℝ := fun r ↦ acousticScale h δ r.1
  have hDC (r : ST) (hr : r ∈ Ω) : D U (C r) = H r * W r :=
    graphTrial_scaled_directional_chain Ωrate hh ψ v r ((hU r hr).differentiableAt (by simp))
  have hD : DifferentiableAt ℝ (D U) (C z) := by
    have hz' : ContDiffAt ℝ ∞ (graphPhysicalVector ψ v) z :=
      contDiffAt_graphPhysicalVector (hψ.contDiffAt (hΩ.mem_nhds hz)) (hs z hz) v
    have hvec : ContDiffAt ℝ ∞ (graphTrialScaledVector Ωrate δ ψ v) (C z) := by
      unfold graphTrialScaledVector
      have hu := hz'.comp (C z) (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd (C z))
      have hq : ContDiffAt ℝ ∞ (fun q : Extended ↦ q.1.2.1) (C z) :=
        contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)
      exact ((hq.smul ((contDiffAt_fst.comp _ hu).smul contDiffAt_const)).prodMk
        ((hq.mul ((contDiffAt_const.mul hq).mul (contDiffAt_fst.comp _ hu))).prodMk
          (contDiffAt_fst.comp _ hu))).prodMk (hq.smul hu)
    exact (((hU z hz).fderiv_right (by simp)).clm_apply hvec).differentiableAt (by simp)
  have heq : (D U ∘ C) =ᶠ[nhds z] (H * W) := Filter.Eventually.mono (hΩ.mem_nhds hz) hDC
  have hHd := (hasDerivAt_trial_scale h δ z.1).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hHC : DifferentiableAt ℝ H z := hHd.differentiableAt
  have hWC : DifferentiableAt ℝ W z := by
    have hc : DifferentiableAt ℝ C z := differentiableAt_graphTrialClock Ωrate hh z
    have hHne : ∀ r, H r ≠ 0 := fun r ↦ (mul_pos hh (Real.exp_pos (-δ * r.1))).ne'
    have hdprod : DifferentiableAt ℝ (H * W) z :=
      (hD.comp z hc).congr_of_eventuallyEq heq.symm
    have hprod := hdprod.mul (hHC.inv (hHne z))
    apply hprod.congr_of_eventuallyEq
    filter_upwards with r
    change W r = H r * W r * (H r)⁻¹
    rw [← div_eq_mul_inv, mul_div_cancel_left₀ _ (hHne r)]
  have houter := graphTrial_scaled_directional_chain Ωrate hh ψ v z hD
  change D (D U) (C z) + δ * H z * (graphPhysicalVector ψ v z).1 * D U (C z) =
    H z ^ 2 * graphPhysicalDerivative ψ v W z
  rw [show D (D U) (C z) = H z * graphPhysicalDerivative ψ v (D U ∘ C) z from houter, hDC z hz]
  unfold graphPhysicalDerivative
  rw [heq.fderiv_eq]
  rw [show fderiv ℝ (H * W) z = _ from (hHC.hasFDerivAt.mul hWC.hasFDerivAt).fderiv]
  rw [show fderiv ℝ H z = _ from hHd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change H z * (H z * fderiv ℝ W z (graphPhysicalVector ψ v z) +
    W z * ((-δ * H z) * (graphPhysicalVector ψ v z).1)) + _ = _
  ring

/-- The normalized graph residual with the clock values kept as independent
arguments. Each Cartesian direction uses the twice-scaled derivative and the
correction for differentiating its scale. -/
@[expose] noncomputable def graphTrialClockResidual (p : ℕ) (rate : E) (h δ : ℝ)
    (ψ : ST → ℝ) (V : Extended → ℝ) (q : Extended) : ℝ :=
  let A := graphTrialAmplitude p ψ h δ
  let U := fun r : Extended ↦ A r.2 * V r
  let H := q.1.2.1
  let scaled := fun v ↦ graphTrialScaledDerivative rate δ ψ v
  graphWaveTrace (fun v ↦ scaled v (scaled v U) q +
    δ * H * (graphPhysicalVector ψ v q.2).1 * scaled v U q) /
      (physicalGraphMass ψ q.2 ^ 2 * A q.2) + V q ^ p

private theorem graphTrialAmplitude_power {p : ℕ} (hp : 1 < p) {ψ : ST → ℝ}
    {h δ : ℝ} {z : ST} (hm : 0 < physicalGraphMass ψ z)
    (hH : 0 < acousticScale h δ z.1) :
    0 < graphTrialAmplitude p ψ h δ z ∧
    graphTrialAmplitude p ψ h δ z ^ p = graphTrialAmplitude p ψ h δ z *
      (physicalGraphMass ψ z ^ 2 / acousticScale h δ z.1 ^ 2) := by
  have heq : graphTrialAmplitude p ψ h δ z =
      (physicalGraphMass ψ z ^ 2 / acousticScale h δ z.1 ^ 2) ^
        (1 / ((p : ℝ) - 1)) := by
    rw [graphTrialAmplitude, ← div_pow, ← Real.rpow_two,
      ← Real.rpow_mul (div_nonneg hm.le hH.le)]
    congr 1
    ring
  obtain ⟨hA, hpow, _⟩ := timelike_amplitude_powers hp
    (div_pos (pow_pos hm 2) (pow_pos hH 2)) heq
  refine ⟨hA, ?_⟩
  let A := graphTrialAmplitude p ψ h δ z
  change A ^ p = A * _
  calc
    A ^ p = A ^ ((p - 1) + 1) := congrArg (fun j : ℕ ↦ A ^ j)
      (Nat.sub_add_cancel (Nat.le_of_lt hp)).symm
    _ = _ := by rw [pow_succ', hpow]

/-- Evaluating the clocks in the normalized residual and multiplying by the
signed density factor gives the canonical graph correction source. -/
theorem graphCorrectionTrialSource_eq_clockResidual
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ : ℝ} (hh : 0 < h)
    {ψ : ST → ℝ} {V : Extended → ℝ} {Ω : Set ST} (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hrad : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    (hs : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V (graphTrialClock rate h δ z)) {z : ST} (hz : z ∈ Ω) :
    graphCorrectionTrialSource p ψ h δ (V ∘ graphTrialClock rate h δ) z =
      -(acousticScale h δ z.1 ^ 2)⁻¹ *
        (physicalGraphSigma p ψ z ^ (1 / 2 : ℝ) *
          graphTrialClockResidual p rate h δ ψ V (graphTrialClock rate h δ z)) := by
  let C := graphTrialClock rate h δ
  let A := graphTrialAmplitude p ψ h δ
  let U := fun q : Extended ↦ A q.2 * V q
  let H := acousticScale h δ z.1
  let m := physicalGraphMass ψ z
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hm : 0 < m := mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hrad z hz)) (hs z hz))
  have hU (r : ST) (hr : r ∈ Ω) : ContDiffAt ℝ ∞ U (C r) := by
    have hhr : 0 < acousticScale h δ r.1 := mul_pos hh (Real.exp_pos _)
    have hmr : 0 < physicalGraphMass ψ r :=
      mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hrad r hr)) (hs r hr))
    have hmC := (contDiffAt_physicalGraphMass_sigma p (hψ.contDiffAt (hΩ.mem_nhds hr))
      (hrad r hr) (hs r hr)).1
    have hHC : ContDiffAt ℝ ∞ (fun w : ST ↦ acousticScale h δ w.1) r :=
      contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp)
    have hA : ContDiffAt ℝ ∞ A r :=
      (hmC.div hHC hhr.ne').rpow_const_of_ne (div_pos hmr hhr).ne'
    exact (hA.comp (C r) contDiffAt_snd).mul (hV r hr)
  have hsecond (v : ST) : graphTrialScaledDerivative rate δ ψ v
      (graphTrialScaledDerivative rate δ ψ v U) (C z) +
        δ * H * (graphPhysicalVector ψ v z).1 * graphTrialScaledDerivative rate δ ψ v U (C z) =
      H ^ 2 * graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v (U ∘ C)) z :=
    graphTrial_scaled_second_chain rate hh v hΩ hψ (fun r hr ↦ (hs r hr).ne') hU hz
  have hres : graphTrialClockResidual p rate h δ ψ V (C z) =
      (H ^ 2 * graphWaveOperator ψ (U ∘ C) z) / (m ^ 2 * A z) + V (C z) ^ p := by
    unfold graphTrialClockResidual
    change graphWaveTrace (fun v ↦ graphTrialScaledDerivative rate δ ψ v
        (graphTrialScaledDerivative rate δ ψ v U) (C z) +
        δ * H * (graphPhysicalVector ψ v z).1 *
          graphTrialScaledDerivative rate δ ψ v U (C z)) /
      (m ^ 2 * A z) + V (C z) ^ p = _
    simp_rw [hsecond]
    rw [show (fun v ↦ H ^ 2 * graphPhysicalDerivative ψ v
        (graphPhysicalDerivative ψ v (U ∘ C)) z) =
      H ^ 2 • (fun v ↦ graphPhysicalDerivative ψ v
        (graphPhysicalDerivative ψ v (U ∘ C)) z) from rfl, map_smul]
    rfl
  obtain ⟨hA, hApow⟩ := graphTrialAmplitude_power hp hm hH
  unfold graphCorrectionTrialSource
  change -(physicalGraphSigma p ψ z ^ (1 / 2 : ℝ) * (H ^ 2)⁻¹ *
    (H ^ 2 / (m ^ 2 * A z) *
      (graphWaveOperator ψ (U ∘ C) z + (A z * V (C z)) ^ p))) = _
  change A z ^ p = A z * (m ^ 2 / H ^ 2) at hApow
  rw [hres, mul_pow, hApow]
  have halg (H m A S W V : ℝ) (hh : H ≠ 0) (hm : m ≠ 0) (ha : A ≠ 0) :
      -(S * (H ^ 2)⁻¹ * (H ^ 2 / (m ^ 2 * A) * (W + A * (m ^ 2 / H ^ 2) * V))) =
        -(H ^ 2)⁻¹ * (S * (H ^ 2 * W / (m ^ 2 * A) + V)) := by
    field_simp
  exact halg H m (A z) _ _ _ hH.ne' hm.ne' hA.ne'

/-- The graph obtained by moving the slow angles and the scale from their
independent values at an anchor. The fast angle does not enter the graph. -/
@[expose] noncomputable def graphTrialAnchoredGraph (rate : E) (δ : ℝ)
    (Ψ : (E × ℝ) × ST → ℝ) (q : Extended) (z : ST) : ℝ :=
  Ψ ((q.1.1 + (z.1 - q.2.1) • rate,
    q.1.2.1 * Real.exp (-δ * (z.1 - q.2.1))), z)

/-- At the actual clocks the entire anchored graph equals the clocked graph.
Consequently all its local graph jets are the actual graph jets. -/
theorem graphTrialAnchoredGraph_at_clock (rate : E) (h δ : ℝ)
    (Ψ : (E × ℝ) × ST → ℝ) (z : ST) :
    graphTrialAnchoredGraph rate δ Ψ (graphTrialClock rate h δ z) =
      (fun r ↦ Ψ ((r.1 • rate, acousticScale h δ r.1), r)) := by
  funext r
  change Ψ ((z.1 • rate + (r.1 - z.1) • rate,
    acousticScale h δ z.1 * Real.exp (-δ * (r.1 - z.1))), r) = _
  have ht : z.1 + (r.1 - z.1) = r.1 := by ring
  have hH : acousticScale h δ z.1 * Real.exp (-δ * (r.1 - z.1)) =
      acousticScale h δ r.1 := by
    simp only [acousticScale, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← add_smul, ht, hH]

/-- The trial residual on the slow graph and fast profile with independent
clock arguments. The anchor varies the slow graph jets with the slow clocks. -/
@[expose] noncomputable def graphTrialIndependentResidual (p : ℕ) (rate : E) (h δ : ℝ)
    (Ψ : (E × ℝ) × ST → ℝ) (V : Extended → ℝ) (q : Extended) : ℝ :=
  graphTrialClockResidual p rate h δ (graphTrialAnchoredGraph rate δ Ψ q) V q

/-- Evaluation of the fully independent residual gives the canonical source on
the graph obtained by evaluating the slow clocks. -/
theorem graphCorrectionTrialSource_eq_independentResidual
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ : ℝ} (hh : 0 < h)
    (Ψ : (E × ℝ) × ST → ℝ) {V : Extended → ℝ} {Ω : Set ST}
    (hΩ : IsOpen Ω)
    {ψ : ST → ℝ} (hψeq : ψ = fun r ↦ Ψ ((r.1 • rate, acousticScale h δ r.1), r))
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hrad : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    (hs : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V (graphTrialClock rate h δ z)) {z : ST} (hz : z ∈ Ω) :
    graphCorrectionTrialSource p ψ h δ (V ∘ graphTrialClock rate h δ) z =
      -(acousticScale h δ z.1 ^ 2)⁻¹ *
        (physicalGraphSigma p ψ z ^ (1 / 2 : ℝ) *
          graphTrialIndependentResidual p rate h δ Ψ V (graphTrialClock rate h δ z)) := by
  rw [graphTrialIndependentResidual, graphTrialAnchoredGraph_at_clock, ← hψeq]
  exact graphCorrectionTrialSource_eq_clockResidual hp rate hh hΩ hψ hrad hs hV hz

end Clocks


section Spatial

variable {E X T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixing the clock leaves exactly the spatial slice and the same spatial
derivative tensors. -/
theorem iteratedFDeriv_graphTrialClock_slice (Ωrate : E) (h δ a : ℝ)
    (U : (E × ℝ × ℝ) × (ℝ × Space) → ℝ) (n : ℕ) (x : Space) :
    iteratedFDeriv ℝ n (fun y ↦ (U ∘ graphTrialClock Ωrate h δ) (a, y)) x =
      iteratedFDeriv ℝ n
        (fun y ↦ U ((a • Ωrate, acousticScale h δ a, acousticFastPhase h δ a), (a, y))) x := rfl

private theorem norm_iteratedFDeriv_spatial_scaled_mul_le {s : Set X} (hs : IsOpen s)
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {H ρ M : ℝ} (hH : 0 < H) (hρ : 0 ≤ ρ)
    {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i)
    {n : ℕ} {x : X} (hx : x ∈ s)
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A i * ρ ^ i)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B i * (M * ρ ^ i)) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (-(H ^ 2)⁻¹) * (f y * g y)) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)) *
        ((H ^ 2)⁻¹ * M * ρ ^ n) := by
  have hc : ContDiffAt ℝ n (fun y ↦ f y * g y) x :=
    ((hf.mul hg).contDiffAt (hs.mem_nhds hx)).of_le (by simp)
  have hmul := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hmul
  rw [show (fun y ↦ -(H ^ 2)⁻¹ * (f y * g y)) =
    (fun y ↦ (-(H ^ 2)⁻¹) • (f y * g y)) from rfl,
    iteratedFDeriv_const_smul_apply' hc, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hH.le 2))]
  refine (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (pow_nonneg hH.le 2))).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hterm := mul_le_mul
    (mul_le_mul_of_nonneg_left (ha i hin) (Nat.cast_nonneg (n.choose i)))
    (hb (n - i) (Nat.sub_le _ _)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg hρ _)))
  calc
    _ ≤ (H ^ 2)⁻¹ * ((n.choose i : ℝ) * (A i * ρ ^ i) * (B (n - i) * (M * ρ ^ (n - i)))) :=
      mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr (pow_nonneg hH.le 2))
    _ = (n.choose i : ℝ) * A i * B (n - i) * ((H ^ 2)⁻¹ * M * (ρ ^ i * ρ ^ (n - i))) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]

/-- On a fixed-time spatial slice, multiplication by minus the square root of
the density and by the inverse square scale converts residual bounds through
order 100 into bounds of order 199. At every spatial order the same Leibniz
estimate gives the exponent minus two minus half the derivative order. -/
theorem exists_spatial_trial_source_bounds
    {s : Set X} (hs : IsOpen s) {H : T → ℝ} (hH : ∀ a, 0 < H a)
    {S E₀ : T → X → ℝ}
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (S a) s)
    (hesmooth : ∀ a, ContDiffOn ℝ ∞ (E₀ a) s)
    {A B C D : ℕ → ℝ}
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i)
    (hs₁ : ∀ a i, i ≤ 100 → ∀ x ∈ s, ‖iteratedFDeriv ℝ i (S a) x‖ ≤ A i)
    (he₁ : ∀ a i, i ≤ 100 → ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i (E₀ a) x‖ ≤ B i * H a ^ (201 : ℕ))
    (hs₂ : ∀ a i, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (S a) x‖ ≤ C i * H a ^ (-(i : ℝ) / 2))
    (he₂ : ∀ a i, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (E₀ a) x‖ ≤ D i * H a ^ (-(i : ℝ) / 2)) :
    ∃ L J : ℕ → ℝ, (∀ i, 0 ≤ L i) ∧ (∀ i, 0 ≤ J i) ∧
      (∀ a n, n ≤ 100 → ∀ x ∈ s,
        ‖iteratedFDeriv ℝ n (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * E₀ a y)) x‖ ≤ L n * H a ^ (199 : ℕ)) ∧
      ∀ a n, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ n (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * E₀ a y)) x‖ ≤
          J n * H a ^ (-2 - (n : ℝ) / 2) := by
  let K (P Q : ℕ → ℝ) (n : ℕ) :=
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * P i * Q (n - i)
  have hK (P Q : ℕ → ℝ) (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) :
      ∀ n, 0 ≤ K P Q n := fun n ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP i)) (hQ _)
  refine ⟨K A B, K C D, hK A B hA hB, hK C D hC hD, ?_, ?_⟩
  · intro a n hn x hx
    have h := norm_iteratedFDeriv_spatial_scaled_mul_le hs (hsmooth a) (hesmooth a)
      (hH a) zero_le_one hA hx
      (fun i hi ↦ by simpa only [one_pow, mul_one] using hs₁ a i (hi.trans hn) x hx)
      (fun i hi ↦ by simpa only [one_pow, mul_one] using he₁ a i (hi.trans hn) x hx)
    have hp : (H a ^ 2)⁻¹ * H a ^ (201 : ℕ) = H a ^ (199 : ℕ) := by
      rw [show (201 : ℕ) = 2 + 199 by decide, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (hH a).ne'), one_mul]
    simpa only [one_pow, mul_one, hp, K] using h
  · intro a n x hx
    have hr (i : ℕ) : (H a ^ (-(1 / 2) : ℝ)) ^ i = H a ^ (-(i : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast (hH a).le]
      congr 1
      ring
    have h := norm_iteratedFDeriv_spatial_scaled_mul_le hs (hsmooth a) (hesmooth a)
      (ρ := H a ^ (-(1 / 2) : ℝ)) (M := 1) (hH a) (Real.rpow_nonneg (hH a).le _) hC (n := n) hx
      (fun i _ ↦ by simpa only [hr] using hs₂ a i x hx)
      (fun i _ ↦ by simpa only [one_mul, hr] using he₂ a i x hx)
    have hp : (H a ^ 2)⁻¹ * H a ^ (-(n : ℝ) / 2) = H a ^ (-2 - (n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (H a) 2, ← Real.rpow_neg (hH a).le, ← Real.rpow_add (hH a)]
      push_cast
      congr 1
      ring
    simpa only [mul_one, hr, hp, K] using h

end Spatial


/-- Uniform pre-evaluation spatial bounds for the normalized residual and the
square root of the density give both spatial bounds for the canonical graph
source. The clock values in each pre-evaluation spatial slice stay fixed. -/
theorem exists_graphCorrectionTrialSource_spatial_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ : ℝ} (hh : 0 < h)
    {s : Set Space} (hs : IsOpen s)
    (Ψ : (E × ℝ) × (ℝ × Space) → ℝ)
    {V : (E × ℝ × ℝ) × (ℝ × Space) → ℝ}
    {ψ : ℝ × Space → ℝ}
    (hψeq : ψ = fun r ↦ Ψ ((r.1 • rate, acousticScale h δ r.1), r))
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ s))
    (hrad : ∀ z ∈ Ioi t₀ ×ˢ s, 0 < physicalGraphRadicand ψ z)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ s, 0 < phaseGraphSlope 1 ψ z)
    (hV : ∀ z ∈ Ioi t₀ ×ˢ s, ContDiffAt ℝ ∞ V (graphTrialClock rate h δ z)) :
    let S := fun (a : ℝ) y ↦ physicalGraphSigma p ψ (a, y) ^ (1 / 2 : ℝ)
    let R := graphTrialIndependentResidual p rate h δ Ψ V
    let H := acousticScale h δ
    let source := graphCorrectionTrialSource p ψ h δ (V ∘ graphTrialClock rate h δ)
    (∀ a > t₀, ContDiffOn ℝ ∞ (S a) s) →
    (∀ a > t₀, ∀ c : E × ℝ × ℝ, ContDiffOn ℝ ∞ (fun y ↦ R (c, (a, y))) s) →
    ∀ (A B C D : ℕ → ℝ),
    (∀ j, 0 ≤ A j) → (∀ j, 0 ≤ B j) → (∀ j, 0 ≤ C j) → (∀ j, 0 ≤ D j) →
    (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (S a) x‖ ≤ A j) →
    (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ s, ∀ η : E, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ j (fun y ↦ R ((η, H a, θ), (a, y))) x‖ ≤ B j * H a ^ (201 : ℕ)) →
    (∀ a > t₀, ∀ j : ℕ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ j (S a) x‖ ≤ C j * H a ^ (-(j : ℝ) / 2)) →
    (∀ a > t₀, ∀ j : ℕ, ∀ x ∈ s, ∀ η : E, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ j (fun y ↦ R ((η, H a, θ), (a, y))) x‖ ≤
        D j * H a ^ (-(j : ℝ) / 2)) →
    ∃ L J : ℕ → ℝ, (∀ j, 0 ≤ L j) ∧ (∀ j, 0 ≤ J j) ∧
      (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ L j * H a ^ (199 : ℕ)) ∧
      ∀ a > t₀, ∀ j : ℕ, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ J j * H a ^ (-2 - (j : ℝ) / 2) := by
  intro S R H source hSm hRm A B C D hA hB hC hD hs₁ he₁ hs₂ he₂
  let Hr := fun a : Ioi t₀ ↦ H a
  let Er := fun (a : Ioi t₀) y ↦ R ((a.val • rate, Hr a, acousticFastPhase h δ a), (a, y))
  have hHr (a : Ioi t₀) : 0 < Hr a := mul_pos hh (Real.exp_pos _)
  have hEr (a : Ioi t₀) : ContDiffOn ℝ ∞ (Er a) s := hRm a a.property _
  obtain ⟨L, J, hL, hJ, hL', hJ'⟩ := exists_spatial_trial_source_bounds hs hHr
    (fun a ↦ hSm a a.property) hEr hA hB hC hD
    (fun a j hj x hx ↦ hs₁ a a.property j hj x hx)
    (fun a j hj x hx ↦ he₁ a a.property j hj x hx (a.val • rate) (acousticFastPhase h δ a))
    (fun a j x hx ↦ hs₂ a a.property j x hx)
    (fun a j x hx ↦ he₂ a a.property j x hx (a.val • rate) (acousticFastPhase h δ a))
  have heq (a : Ioi t₀) (j : ℕ) (x : Space) (hx : x ∈ s) :
      iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x =
        iteratedFDeriv ℝ j (fun y ↦ -(Hr a ^ 2)⁻¹ * (S a y * Er a y)) x := by
    have he : (fun y ↦ source (a, y)) =ᶠ[nhds x]
        (fun y ↦ -(Hr a ^ 2)⁻¹ * (S a y * Er a y)) :=
      Filter.Eventually.mono (hs.mem_nhds hx) fun y hy ↦
        graphCorrectionTrialSource_eq_independentResidual hp rate hh Ψ
          (isOpen_Ioi.prod hs) hψeq hψ hrad hw hV ⟨a.property, hy⟩
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds
  refine ⟨L, J, hL, hJ, ?_, ?_⟩
  · intro a ha j hj x hx
    exact (heq ⟨a, ha⟩ j x hx).symm ▸ hL' ⟨a, ha⟩ j hj x hx
  · intro a ha j x hx
    exact (heq ⟨a, ha⟩ j x hx).symm ▸ hJ' ⟨a, ha⟩ j x hx

end NLW
