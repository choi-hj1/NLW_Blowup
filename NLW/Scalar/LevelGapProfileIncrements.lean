module

public import NLW.Scalar.LevelGapHillMoments

import all NLW.Scalar.LevelGapHillMoments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Spatial jets and covector increments of the scheduled Hill profile -/

public section

noncomputable section

open Function Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem iteratedFDeriv_profile_slice
    {f : Space × Space → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x ξ : Space) :
    iteratedFDeriv ℝ n (fun y ↦ f (y, ξ)) x =
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ Space Space)
        (iteratedFDeriv ℝ n f (x, ξ)) := by
  let A := ContinuousLinearMap.inl ℝ Space Space
  let G := fun q : Space × Space ↦ f (q + (0, ξ))
  have hG : ContDiff ℝ ∞ G := hf.comp (contDiff_id.add contDiff_const)
  have he : (fun y ↦ f (y, ξ)) = G ∘ A := by
    funext y
    change f (y, ξ) = f ((y, (0 : Space)) + (0, ξ))
    simp
  have hx : A x + (0, ξ) = (x, ξ) := by
    change (x, (0 : Space)) + (0, ξ) = (x, ξ)
    simp
  rw [he, A.iteratedFDeriv_comp_right hG x (by simp)]
  simp only [G, iteratedFDeriv_comp_add_right, hx,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply]; rfl

private theorem iteratedFDeriv_directional_profile
    {f : Space × Space → ℂ} (hf : ContDiff ℝ ∞ f) (v : Space × Space)
    (n : ℕ) (p : Space × Space) :
    iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ f q v) p =
      fderiv ℝ (iteratedFDeriv ℝ n f) p v := by
  induction n generalizing p with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ (Space × Space) ℂ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    change e (fderiv ℝ f p v) = fderiv ℝ (e ∘ f) p v
    rw [e.fderiv_comp_left (hf.differentiable (by simp) p)]
    rfl
  | succ n ih =>
    let G := iteratedFDeriv ℝ n f
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) ↦ Space × Space) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hG : ContDiff ℝ ∞ G := hf.iteratedFDeriv_right (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hG.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp) p
    have he : iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ f q v) =
        fun q ↦ fderiv ℝ G q v := funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, he, fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
    rw [iteratedFDeriv_succ_eq_comp_left]
    change (fderiv ℝ (fderiv ℝ G) p (m 0) v) (Fin.tail m) =
      (fderiv ℝ (e ∘ fderiv ℝ G) p v) m
    rw [e.fderiv_comp_left hd]
    change (fderiv ℝ (fderiv ℝ G) p (m 0) v) (Fin.tail m) =
      (fderiv ℝ (fderiv ℝ G) p v (m 0)) (Fin.tail m)
    rw [hG.contDiffAt.isSymmSndFDerivAt (by simp) (m 0) v]

/-- A uniform singleton cutoff jet controls covector increments of the
spatial jet in the scaled covector. -/
theorem norm_sub_iteratedFDeriv_slice_le_of_cutoff_covector_jet
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (n : ℕ) (w : Space)
    (hjet : ∀ ν v : Space, ‖v‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun x ↦ (levelCutoffCovectorJet [v] f (x, ν) : ℂ)) w‖ ≤ C)
    (ξ η : Space) :
    ‖iteratedFDeriv ℝ n (fun x ↦ (f (x, ξ) : ℂ)) w -
      iteratedFDeriv ℝ n (fun x ↦ (f (x, η) : ℂ)) w‖ ≤ C * ‖ξ - η‖ := by
  let F (p : Space × Space) : ℂ := f p
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ Space Space)
  let A : Space →L[ℝ] Space × Space :=
    (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
  let J (ν : Space) := iteratedFDeriv ℝ n (fun x ↦ F (x, ν)) w
  have he : J = fun ν ↦ R (iteratedFDeriv ℝ n F (w, ν)) :=
    funext fun ν ↦ iteratedFDeriv_profile_slice hF n w ν
  have hJ (ν : Space) : HasFDerivAt J
      (R.comp ((fderiv ℝ (iteratedFDeriv ℝ n F) (w, ν)).comp A)) ν := by
    rw [he]
    have hA : HasFDerivAt (fun z : Space ↦ (w, z)) A ν :=
      (hasFDerivAt_const w ν).prodMk (hasFDerivAt_id ν)
    have hd := (hF.differentiable_iteratedFDeriv (m := n) (by simp) (w, ν)).hasFDerivAt
    exact R.hasFDerivAt.comp ν (hd.comp ν hA)
  have hdir (ν v : Space) : fderiv ℝ J ν v =
      iteratedFDeriv ℝ n (fun x ↦ (levelCutoffCovectorJet [v] f (x, ν) : ℂ)) w := by
    rw [(hJ ν).fderiv]
    change R (fderiv ℝ (iteratedFDeriv ℝ n F) (w, ν) (0, v)) = _
    rw [← iteratedFDeriv_directional_profile hF (0, v) n (w, ν)]
    have hd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ F q (0, v)) :=
      (hF.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    change ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ Space Space)
      (iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ F q (0, v)) (w, ν)) = _
    rw [← iteratedFDeriv_profile_slice hd n w ν]
    apply congrArg (fun g : Space → ℂ ↦ iteratedFDeriv ℝ n g w)
    funext x
    have h := (Complex.ofRealCLM.hasFDerivAt.comp (x, ν)
      (hf.differentiable (by simp) (x, ν)).hasFDerivAt).fderiv
    exact congrArg (fun L : (Space × Space) →L[ℝ] ℂ ↦ L (0, v)) h
  have hb (ν : Space) : ‖fderiv ℝ J ν‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    by_cases hv : v = 0
    · simp [hv]
    let d := ‖v‖
    have hd : 0 < d := norm_pos_iff.mpr hv
    let u := d⁻¹ • v
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      exact (inv_mul_cancel₀ hd.ne').le
    have huv : d • u = v := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    calc
      ‖fderiv ℝ J ν v‖ = ‖fderiv ℝ J ν (d • u)‖ := by rw [huv]
      _ = d * ‖fderiv ℝ J ν u‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hd.le]
      _ ≤ d * C := mul_le_mul_of_nonneg_left (by rw [hdir]; exact hjet ν u hu) hd.le
      _ = C * ‖v‖ := mul_comm _ _
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun ν _ ↦ (hJ ν).differentiableAt) (fun ν _ ↦ hb ν)
    convex_univ (mem_univ η) (mem_univ ξ)

private theorem norm_iteratedFDeriv_profile_sub_const_le
    (f : Space → ℂ) (e : ℂ) (n : ℕ) (w : Space) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x - e) w‖ ≤ ‖iteratedFDeriv ℝ n f w‖ + ‖e‖ := by
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero] using norm_sub_le (f w) e
  | succ n =>
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
    exact le_add_of_nonneg_right (norm_nonneg _)

private theorem scaled_profile_slice_bounds
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (N : ℕ) (x₀ : Space)
    (h₀ : ∀ n ≤ N, ∀ w ν, ‖iteratedFDeriv ℝ n (fun x ↦ (f (x, ν) : ℂ)) w‖ ≤ C)
    (h₁ : ∀ n ≤ N, ∀ w ν v, ‖v‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun x ↦ (levelCutoffCovectorJet [v] f (x, ν) : ℂ)) w‖ ≤ C) :
    let p : Space → Space → ℂ := fun x ξ ↦ f (x, H • ξ)
    (∀ n ≤ N, ∀ w ξ, ‖iteratedFDeriv ℝ n (fun x ↦ p x ξ - p x₀ ξ) w‖ ≤ 2 * C) ∧
    (∀ ξ, ‖p x₀ ξ‖ ≤ 2 * C) ∧
    (∀ n ≤ N, ∀ w ξ η, ‖iteratedFDeriv ℝ n
      (fun x ↦ (p x ξ - p x₀ ξ) - (p x η - p x₀ η)) w‖ ≤ H * (2 * C) * ‖ξ - η‖) ∧
    (∀ ξ η, ‖p x₀ ξ - p x₀ η‖ ≤ H * (2 * C) * ‖ξ - η‖) := by
  intro p
  have hs (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ p x ξ) :=
    Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_id.prodMk contDiff_const))
  have he (ξ : Space) : ‖p x₀ ξ‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using h₀ 0 (Nat.zero_le N) x₀ (H • ξ)
  have hi (n : ℕ) (hn : n ≤ N) (w ξ η : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ p x ξ - p x η) w‖ ≤ C * (H * ‖ξ - η‖) := by
    rw [fun_iteratedFDeriv_sub_apply ((hs ξ).contDiffAt.of_le (by simp))
      ((hs η).contDiffAt.of_le (by simp))]
    have h := norm_sub_iteratedFDeriv_slice_le_of_cutoff_covector_jet hf hC n w
      (h₁ n hn w) (H • ξ) (H • η)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hH] at h
    exact h
  have hei (ξ η : Space) : ‖p x₀ ξ - p x₀ η‖ ≤ C * (H * ‖ξ - η‖) := by
    simpa only [norm_iteratedFDeriv_zero] using hi 0 (Nat.zero_le N) x₀ ξ η
  refine ⟨?_, fun ξ ↦ (he ξ).trans ?_, ?_, ?_⟩
  · intro n hn w ξ
    exact (norm_iteratedFDeriv_profile_sub_const_le _ _ _ _).trans
      ((add_le_add (h₀ n hn w (H • ξ)) (he ξ)).trans_eq (two_mul C).symm)
  · rw [two_mul]
    exact le_add_of_nonneg_right hC
  · intro n hn w ξ η
    have hfun : (fun x ↦ (p x ξ - p x₀ ξ) - (p x η - p x₀ η)) =
        fun x ↦ (p x ξ - p x η) - (p x₀ ξ - p x₀ η) := by
      funext x
      abel
    rw [hfun]
    exact (norm_iteratedFDeriv_profile_sub_const_le _ _ _ _).trans
      ((add_le_add (hi n hn w ξ η) (hei ξ η)).trans_eq (by ring))
  · intro ξ η
    exact (hei ξ η).trans ((le_add_of_nonneg_right
      (mul_nonneg hC (mul_nonneg hH (norm_nonneg (ξ - η))))).trans_eq (by ring))

private theorem exists_scheduled_hill_entry_jet_bound
    {s₀ h δ u c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {F : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (hF : ∀ k l, ContDiff ℝ ∞ (F k l))
    (hper : ∀ k l v, Periodic (fun θ ↦ F k l (v, θ)) Real.pi)
    (hzero : ∀ k l v, u < v → ∀ θ, F k l (v, θ) = 0)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (o : Option ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > s₀, ∀ (θ : ℝ) (k l d : Fin 2) (vs : List Space),
      vs.length = (d : ℕ) → (∀ v ∈ vs, ‖v‖ ≤ 1) →
      ∀ n ≤ o.elim 10 (fun q ↦ 2 * (q + 5)), ∀ x ξ,
        ‖iteratedFDeriv ℝ n (fun y ↦ (levelCutoffCovectorJet vs
          (fun p ↦ F k l (levelMetricSq (levelScheduleMetric g a p.1) p.2, θ)) (y, ξ) : ℂ)) x‖ ≤
          C * o.elim 1 (fun q ↦ (sourceScheduleScale h δ a)⁻¹ ^ (q + 5)) := by
  let m := o.getD 0
  let N := o.elim 10 (fun q ↦ 2 * (q + 5))
  choose C₀ C₁ hC₀ hC₁ hjet using fun k l (d : Fin 2) ↦
    exists_uniform_hill_covector_slice_bounds hh hc (hF k l) (hper k l) (hzero k l)
      hg hell hlow hhigh (d : ℕ) m (d.isLt.le.trans (by decide))
  let I := Fin 2 × Fin 2 × Fin 2 × Fin (N + 1)
  let M (i : I) := C₀ i.1 i.2.1 i.2.2.1 i.2.2.2.val + C₁ i.1 i.2.1 i.2.2.1 i.2.2.2.val
  have hM (i : I) : 0 ≤ M i :=
    add_nonneg (hC₀ _ _ _ _) (hC₁ _ _ _ _)
  let C : ℝ := ∑ i : I, M i
  refine ⟨C, Finset.sum_nonneg (fun i _ ↦ hM i), ?_⟩
  intro a ha θ k l d vs hvs hv n hn x ξ
  have hs : C₀ k l d n + C₁ k l d n ≤ C := by
    let i : I := (k, l, d, ⟨n, Nat.lt_succ_of_le hn⟩)
    exact Finset.single_le_sum (f := M) (fun j _ ↦ hM j) (Finset.mem_univ i)
  obtain ⟨hj₀, hj₁⟩ := hjet k l d a ha θ
  cases o with
  | none =>
    change _ ≤ C * 1
    rw [mul_one]
    exact (hj₀ vs hvs hv n hn x ξ).trans
      ((le_add_of_nonneg_right (hC₁ k l d n)).trans hs)
  | some q =>
    let H := sourceScheduleScale h δ a
    have hp : 0 < H := mul_pos hh (Real.exp_pos _)
    have hsqrt : 0 < Real.sqrt H := Real.sqrt_pos.mpr hp
    have hsqrt₁ : Real.sqrt H ≤ 1 :=
      (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH a ha⟩
    have hn' : n ≤ 2 * (q + 5) := hn
    have hpow : 1 / Real.sqrt H ^ n ≤ H⁻¹ ^ (q + 5) := by
      rw [inv_pow, one_div]
      apply inv_anti₀ (pow_pos hp _)
      calc
        H ^ (q + 5) = Real.sqrt H ^ (2 * (q + 5)) := by
          rw [pow_mul, Real.sq_sqrt hp.le]
        _ ≤ Real.sqrt H ^ n := pow_le_pow_of_le_one hsqrt.le hsqrt₁ hn'
    change _ ≤ C * H⁻¹ ^ (q + 5)
    apply (hj₁ vs hvs hv n hn' x ξ).trans
    change C₁ k l d n / Real.sqrt H ^ n ≤ _
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hpow (hC₁ k l d n)).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (hC₀ k l d n)).trans hs)
        (pow_nonneg (inv_nonneg.mpr hp.le) _))

private theorem scaled_profile_slice_localization
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f) (H : ℝ)
    {S : Set Space} (hS : IsClosed S) (x₀ : Space)
    (hext : ∀ x ν, x ∉ S → f (x, ν) = f (x₀, ν)) :
    let p : Space → Space → ℂ := fun x ξ ↦ f (x, H • ξ)
    (∀ ξ, ContDiff ℝ ∞ (fun x ↦ p x ξ - p x₀ ξ)) ∧
    (∀ ξ, tsupport (fun x ↦ p x ξ - p x₀ ξ) ⊆ S) := by
  intro p
  constructor
  · intro ξ
    have hi : ContDiff ℝ ∞ (fun x : Space ↦ (x, H • ξ)) :=
      contDiff_id.prodMk contDiff_const
    have hp : ContDiff ℝ ∞ (fun x ↦ p x ξ) :=
      Complex.ofRealCLM.contDiff.comp (hf.comp hi)
    exact hp.sub contDiff_const
  · intro ξ
    apply closure_minimal _ hS
    intro x hx
    by_contra ho
    exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal (hext x (H • ξ) ho)))

private theorem exists_scheduled_hill_centered_entry_bounds
    {s₀ h δ u c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {F : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (hF : ∀ k l, ContDiff ℝ ∞ (F k l))
    (hper : ∀ k l v, Periodic (fun θ ↦ F k l (v, θ)) Real.pi)
    (hzero : ∀ k l v, u < v → ∀ θ, F k l (v, θ) = 0)
    {S : Set Space} (hS : IsClosed S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (θ : ℝ → ℝ) :
    ∃ C : Option ℕ → ℝ, (∀ o, 0 ≤ C o) ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ
      let p := fun (x ξ : Space) (k l : Fin 2) ↦
        (F k l (levelMetricSq (levelScheduleMetric g a x) (H a • ξ), θ a) : ℂ)
      (∀ k l ξ, ContDiff ℝ ∞ (fun x ↦ p x ξ k l - p x₀ ξ k l)) ∧
      (∀ k l ξ, tsupport (fun x ↦ p x ξ k l - p x₀ ξ k l) ⊆ S) ∧
      ∀ (o : Option ℕ) (k l : Fin 2),
        let N := o.elim 10 (fun q ↦ 2 * (q + 5))
        let M := C o * o.elim 1 (fun q ↦ (H a)⁻¹ ^ (q + 5))
        (∀ n ≤ N, ∀ w ξ, ‖iteratedFDeriv ℝ n (fun x ↦ p x ξ k l - p x₀ ξ k l) w‖ ≤ M) ∧
        (∀ ξ, ‖p x₀ ξ k l‖ ≤ M) ∧
        (∀ n ≤ N, ∀ w ξ η, ‖iteratedFDeriv ℝ n
          (fun x ↦ (p x ξ k l - p x₀ ξ k l) - (p x η k l - p x₀ η k l)) w‖ ≤
            H a * M * ‖ξ - η‖) ∧
        (∀ ξ η, ‖p x₀ ξ k l - p x₀ η k l‖ ≤ H a * M * ‖ξ - η‖) := by
  choose D hD hjet using fun o ↦
    exists_scheduled_hill_entry_jet_bound hh hc hF hper hzero hg hell hH hlow hhigh o
  refine ⟨fun o ↦ 2 * D o, fun o ↦ mul_nonneg two_pos.le (hD o), ?_⟩
  intro a ha H p
  let f (k l : Fin 2) (z : Space × Space) :=
    F k l (levelMetricSq (levelScheduleMetric g a z.1) z.2, θ a)
  have hmetric : ContDiff ℝ ∞ (levelScheduleMetric g a) :=
    contDiff_hill_schedule_metric_space hg a
  have hf (k l : Fin 2) : ContDiff ℝ ∞ (f k l) :=
    (hF k l).comp ((contDiff_levelMetricSq.comp
      ((hmetric.comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const)
  have he (k l : Fin 2) (x ν : Space) (hx : x ∉ S) : f k l (x, ν) = f k l (x₀, ν) := by
    simp only [f, levelScheduleMetric_sq, hext a x hx, hext a x₀ hx₀]
  have hloc (k l : Fin 2) :=
    scaled_profile_slice_localization (hf k l) (H a) hS x₀ (he k l)
  have hp : 0 < H a := mul_pos hh (Real.exp_pos _)
  refine ⟨fun k l ↦ (hloc k l).1, fun k l ↦ (hloc k l).2, ?_⟩
  intro o k l N M
  let E := o.elim 1 (fun q ↦ (H a)⁻¹ ^ (q + 5))
  have hE : 0 ≤ E := by
    cases o with
    | none => exact zero_le_one
    | some q => exact pow_nonneg (inv_nonneg.mpr hp.le) _
  have h₀ (n : ℕ) (hn : n ≤ N) (w ν : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ (f k l (x, ν) : ℂ)) w‖ ≤ D o * E := by
    simpa only [f, levelCutoffCovectorJet] using
      hjet o a ha (θ a) k l 0 [] (by decide) (by simp) n hn w ν
  have h₁ (n : ℕ) (hn : n ≤ N) (w ν v : Space) (hv : ‖v‖ ≤ 1) :
      ‖iteratedFDeriv ℝ n (fun x ↦ (levelCutoffCovectorJet [v] (f k l) (x, ν) : ℂ)) w‖ ≤
        D o * E := by
    refine hjet o a ha (θ a) k l 1 [v] rfl ?_ n hn w ν
    intro v' hv'
    rw [List.mem_singleton] at hv'
    simpa only [hv'] using hv
  have hb := scaled_profile_slice_bounds (H := H a)
    (hf k l) hp.le (mul_nonneg (hD o) hE) N x₀ h₀ h₁
  have hM : M = 2 * (D o * E) := mul_assoc _ _ _
  rw [hM]
  exact hb

/-- Proof of Lemma 9.4 (scalar level gap). The actual order-zero physical Hill profile has uniform
spatial jets through order ten (`none`) and half-scale spatial jets through order `2 * (q + 5)`
(`some q`). Both the centered jets and the exterior value have covector increments with the
additional factor `H * ‖ξ - η‖`. -/
theorem exists_scheduled_level_gap_profile_jet_bounds
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    {V : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V P χ 0))
    (hper : ∀ v, Periodic (fun θ ↦ levelGapProfiles V P χ 0 (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V P χ 0 (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k))) :
    ∃ C : Option ℕ → ℝ, (∀ o, 0 ≤ C o) ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ
      let B := fun z : ST ↦ levelScheduleMetric g z.1 z.2
      let p := fun (x ξ : Space) (k l : Fin 2) ↦
        (levelGapPhysicalProfile V P χ 0 B H (levelGapFastPhase h δ) a x ξ k l : ℂ)
      (∀ k l ξ, ContDiff ℝ ∞ (fun x ↦ p x ξ k l - p x₀ ξ k l)) ∧
      (∀ k l ξ, tsupport (fun x ↦ p x ξ k l - p x₀ ξ k l) ⊆ S) ∧
      ∀ (o : Option ℕ) (k l : Fin 2),
        let N := o.elim 10 (fun q ↦ 2 * (q + 5))
        let M := C o * o.elim 1 (fun q ↦ (H a)⁻¹ ^ (q + 5))
        (∀ n ≤ N, ∀ w ξ, ‖iteratedFDeriv ℝ n (fun x ↦ p x ξ k l - p x₀ ξ k l) w‖ ≤ M) ∧
        (∀ ξ, ‖p x₀ ξ k l‖ ≤ M) ∧
        (∀ n ≤ N, ∀ w ξ η, ‖iteratedFDeriv ℝ n
          (fun x ↦ (p x ξ k l - p x₀ ξ k l) - (p x η k l - p x₀ η k l)) w‖ ≤
            H a * M * ‖ξ - η‖) ∧
        (∀ ξ η, ‖p x₀ ξ k l - p x₀ η k l‖ ≤ H a * M * ‖ξ - η‖) := by
  let κ := 2 * Real.pi
  have hκ : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  let F (k l : Fin 2) (p : ℝ × ℝ) :=
    levelGapProfiles V P χ 0 (κ * Real.sqrt p.1, p.2) k l
  have hF (k l' : Fin 2) : ContDiff ℝ ∞ (F k l') := by
    have hsm := contDiff_levelGapProfiles_sqrt hl hprof
      (fun v hv θ ↦ hs v (fun h ↦ (not_le_of_gt hv) h.1) θ)
    exact (contDiff_pi.mp (contDiff_pi.mp hsm k)) l'
  have hFp (k l : Fin 2) (v : ℝ) : Periodic (fun θ ↦ F k l (v, θ)) Real.pi :=
    fun θ ↦ congrArg (fun A : Mat ↦ A k l) (hper (κ * Real.sqrt v) θ)
  have hFz (k l : Fin 2) (v : ℝ) (hv : (u / κ) ^ 2 < v) (θ : ℝ) : F k l (v, θ) = 0 := by
    have hsqrt := (Real.lt_sqrt (div_nonneg (hl.le.trans hlu) hκ.le)).2 hv
    have huv : u < κ * Real.sqrt v :=
      (div_lt_iff₀ hκ).1 hsqrt |>.trans_eq (mul_comm _ _)
    exact congrArg (fun A : Mat ↦ A k l)
      (hs (κ * Real.sqrt v) (fun h ↦ (not_le_of_gt huv) h.2) θ)
  exact exists_scheduled_hill_centered_entry_bounds (F := F) hh hc hF hFp hFz
    hS.isClosed hx₀ hg hext hell hH hlow hhigh (levelGapFastPhase h δ)

end NLW
