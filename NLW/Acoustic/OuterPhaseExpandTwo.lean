module

public import NLW.Acoustic.OuterPhaseExpandAmbient
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the first two derivatives at a point

Elementary rules for functions whose first two derivatives at one point are bounded by a common
constant: sums, products, compositions, pairs and affine functions. They are used for the terms of
the phase in Theorem 2 (Section 6.4).
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The function `F` is twice differentiable at `p`, and its first two derivatives there are at
most `b`. The value of `F` is not bounded. -/
structure OuterPhaseExpandTwo (b : ℝ) (F : V → W) (p : V) : Prop where
  nonneg : 0 ≤ b
  regular : ContDiffAt ℝ 2 F p
  first : ∀ v, ‖fderiv ℝ F p v‖ ≤ b * ‖v‖
  second : ∀ v w, ‖fderiv ℝ (fderiv ℝ F) p v w‖ ≤ b * ‖v‖ * ‖w‖

namespace OuterPhaseExpandTwo

variable {b c B : ℝ} {p : V} {F G : V → W}

theorem mono (h : OuterPhaseExpandTwo b F p) (hb : b ≤ c) : OuterPhaseExpandTwo c F p :=
  ⟨h.nonneg.trans hb, h.regular, fun v ↦ (h.first v).trans (by gcongr),
    fun v w ↦ (h.second v w).trans (by gcongr)⟩

theorem congr (h : OuterPhaseExpandTwo b F p) (he : G =ᶠ[𝓝 p] F) : OuterPhaseExpandTwo b G p :=
  ⟨h.nonneg, h.regular.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact h.first,
    by rw [he.fderiv.fderiv_eq]; exact h.second⟩

theorem diff_fderiv (h : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fderiv ℝ F) p :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem of_iterated (hb : 0 ≤ b) (h : ContDiffAt ℝ 2 F p) (h₁ : ‖iteratedFDeriv ℝ 1 F p‖ ≤ b)
    (h₂ : ‖iteratedFDeriv ℝ 2 F p‖ ≤ b) : OuterPhaseExpandTwo b F p := by
  refine ⟨hb, h, fun v ↦ ?_, fun v w ↦ ?_⟩
  · have h₃ := (iteratedFDeriv ℝ 1 F p).le_opNorm fun _ ↦ v
    rw [iteratedFDeriv_one_apply] at h₃
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg v))
  · have h₃ := (iteratedFDeriv ℝ 2 F p).le_opNorm ![v, w]
    rw [iteratedFDeriv_two_apply] at h₃
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h₃
    refine h₃.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem affine {L : V →L[ℝ] W} (hb : 0 ≤ b) (hL : ∀ v, ‖L v‖ ≤ b * ‖v‖) (e : W) (p : V) :
    OuterPhaseExpandTwo b (fun q ↦ L q + e) p := by
  have h : fderiv ℝ (fun q ↦ L q + e) = fun _ ↦ L :=
    funext fun q ↦ (L.hasFDerivAt.add_const e).fderiv
  refine ⟨hb, L.contDiff.contDiffAt.add contDiffAt_const, by rw [h]; exact hL, fun v w ↦ ?_⟩
  rw [h, fderiv_fun_const]
  simp only [zero_apply, norm_zero]
  positivity

theorem const (e : W) (p : V) : OuterPhaseExpandTwo 0 (fun _ : V ↦ e) p := by
  refine ⟨le_rfl, contDiffAt_const, fun v ↦ by simp, fun v w ↦ ?_⟩
  have h : fderiv ℝ (fun _ : V ↦ e) = fun _ ↦ 0 := funext fun q ↦ fderiv_const_apply e
  rw [h, fderiv_const_apply]
  simp

/-- The sum of two functions. -/
theorem add (h : OuterPhaseExpandTwo b F p) (h' : OuterPhaseExpandTwo c G p) :
    OuterPhaseExpandTwo (b + c) (fun q ↦ F q + G q) p := by
  have he : fderiv ℝ (fun q ↦ F q + G q) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q + fderiv ℝ G q := by
    filter_upwards [h.regular.eventually (by simp), h'.regular.eventually (by simp)] with q h₁ h₂
    exact fderiv_fun_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  refine ⟨add_nonneg h.nonneg h'.nonneg, h.regular.add h'.regular, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds, add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.first v) (h'.first v))
  · rw [he.fderiv_eq, fderiv_fun_add (diff_fderiv h.regular) (diff_fderiv h'.regular), add_apply,
      add_apply, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.second v w) (h'.second v w))

/-- The composition with a function whose first two derivatives are bounded at the image point. -/
theorem comp {G : W → X} (hG : OuterPhaseExpandTwo c G (F p)) (hF : OuterPhaseExpandTwo b F p) :
    OuterPhaseExpandTwo (c * (1 + b) ^ 2) (fun q ↦ G (F q)) p := by
  have hb := hF.nonneg
  have hc := hG.nonneg
  have hcb := mul_nonneg hc hb
  have hcont : ContinuousAt F p := hF.regular.continuousAt
  have he : fderiv ℝ (fun q ↦ G (F q)) =ᶠ[𝓝 p] fun q ↦ (fderiv ℝ G (F q)).comp (fderiv ℝ F q) := by
    filter_upwards [hcont.eventually (hG.regular.eventually (by simp)),
      hF.regular.eventually (by simp)] with q h₁ h₂
    exact fderiv_comp q (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  refine ⟨mul_nonneg hc (sq_nonneg _), hG.regular.comp p hF.regular, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds, ContinuousLinearMap.comp_apply]
    calc _ ≤ c * (b * ‖v‖) := (hG.first _).trans (mul_le_mul_of_nonneg_left (hF.first v) hc)
      _ = c * b * ‖v‖ := by ring
      _ ≤ c * (1 + b) ^ 2 * ‖v‖ := by
        gcongr
        nlinarith only [hb]
  · have h₁ : HasFDerivAt (fun q ↦ fderiv ℝ G (F q))
        ((fderiv ℝ (fderiv ℝ G) (F p)).comp (fderiv ℝ F p)) p :=
      (diff_fderiv hG.regular).hasFDerivAt.comp p (hF.regular.differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.clm_comp (diff_fderiv hF.regular).hasFDerivAt
    have h₃ : fderiv ℝ (fderiv ℝ fun q ↦ G (F q)) p v w =
        fderiv ℝ G (F p) (fderiv ℝ (fderiv ℝ F) p v w) +
          fderiv ℝ (fderiv ℝ G) (F p) (fderiv ℝ F p v) (fderiv ℝ F p w) := by
      rw [he.fderiv_eq, h₂.fderiv]
      rfl
    rw [h₃]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ c * (b * ‖v‖ * ‖w‖) + c * (b * ‖v‖) * (b * ‖w‖) := by
          refine add_le_add ((hG.first _).trans (mul_le_mul_of_nonneg_left (hF.second v w) hc))
            ((hG.second _ _).trans ?_)
          gcongr
          · exact hF.first v
          · exact hF.first w
      _ = (c * b + c * b * b) * (‖v‖ * ‖w‖) := by ring
      _ ≤ c * (1 + b) ^ 2 * (‖v‖ * ‖w‖) := by
        gcongr
        nlinarith only [hb, hc, hcb]
      _ = _ := by ring

/-- A pair of functions. -/
theorem prodMk {G : V → X} (h : OuterPhaseExpandTwo b F p) (h' : OuterPhaseExpandTwo c G p) :
    OuterPhaseExpandTwo (b + c) (fun q ↦ (F q, G q)) p := by
  have hb := h.nonneg
  have hc := h'.nonneg
  have he : fderiv ℝ (fun q ↦ (F q, G q)) =ᶠ[𝓝 p] fun q ↦ (fderiv ℝ F q).prod (fderiv ℝ G q) := by
    filter_upwards [h.regular.eventually (by simp), h'.regular.eventually (by simp)] with q h₁ h₂
    exact (h₁.differentiableAt (by simp)).fderiv_prodMk (h₂.differentiableAt (by simp))
  have key {x : W} {y : X} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖(x, y)‖ ≤ s + t :=
    max_le (hx.trans (le_add_of_nonneg_right ((norm_nonneg y).trans hy)))
      (hy.trans (le_add_of_nonneg_left ((norm_nonneg x).trans hx)))
  refine ⟨add_nonneg hb hc, h.regular.prodMk h'.regular, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds, ContinuousLinearMap.prod_apply, add_mul]
    exact key (h.first v) (h'.first v)
  · have h₃ : HasFDerivAt (fun q ↦ (fderiv ℝ F q).prod (fderiv ℝ G q)) _ p :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := W) (G := X)
        ℝ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
          ((diff_fderiv h.regular).hasFDerivAt.prodMk (diff_fderiv h'.regular).hasFDerivAt)
    have h₄ : fderiv ℝ (fderiv ℝ fun q ↦ (F q, G q)) p v w =
        (fderiv ℝ (fderiv ℝ F) p v w, fderiv ℝ (fderiv ℝ G) p v w) := by
      rw [he.fderiv_eq, h₃.fderiv]
      rfl
    rw [h₄, add_mul, add_mul]
    exact key (h.second v w) (h'.second v w)

/-- The product of two real functions with bounded values. -/
theorem mul {F G : V → ℝ} (h : OuterPhaseExpandTwo b F p) (h' : OuterPhaseExpandTwo c G p)
    (hF : |F p| ≤ b) (hG : |G p| ≤ c) : OuterPhaseExpandTwo (4 * (b * c)) (fun q ↦ F q * G q) p := by
  have hb := h.nonneg
  have hc := h'.nonneg
  have hbc := mul_nonneg hb hc
  have he : fderiv ℝ (fun q ↦ F q * G q) =ᶠ[𝓝 p] fun q ↦ F q • fderiv ℝ G q + G q • fderiv ℝ F q := by
    filter_upwards [h.regular.eventually (by simp), h'.regular.eventually (by simp)] with q h₁ h₂
    exact fderiv_fun_mul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have e {s t c₁ c₂ x : ℝ} (hs : |s| ≤ c₁) (ht : ‖t‖ ≤ c₂ * x) : |s * t| ≤ c₁ * c₂ * x := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
  refine ⟨by positivity, h.regular.mul h'.regular, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds]
    change |F p * fderiv ℝ G p v + G p * fderiv ℝ F p v| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (e hF (h'.first v)) (e hG (h.first v))).trans ?_)
    have := mul_nonneg hbc (norm_nonneg v)
    linarith only [this]
  · have hd := ((h.regular.differentiableAt (by simp)).hasFDerivAt.smul
      (diff_fderiv h'.regular).hasFDerivAt).add ((h'.regular.differentiableAt (by simp)).hasFDerivAt.smul
        (diff_fderiv h.regular).hasFDerivAt)
    have h₃ : fderiv ℝ (fderiv ℝ fun q ↦ F q * G q) p v w =
        (F p * fderiv ℝ (fderiv ℝ G) p v w + fderiv ℝ F p v * fderiv ℝ G p w) +
          (G p * fderiv ℝ (fderiv ℝ F) p v w + fderiv ℝ G p v * fderiv ℝ F p w) := by
      rw [he.fderiv_eq]
      exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hd.fderiv) v)) w
    rw [h₃, Real.norm_eq_abs]
    have k₁ := e hF (x := ‖v‖ * ‖w‖) ((h'.second v w).trans_eq (by ring))
    have k₂ := e hG (x := ‖v‖ * ‖w‖) ((h.second v w).trans_eq (by ring))
    have k₃ : |fderiv ℝ F p v * fderiv ℝ G p w| ≤ b * c * (‖v‖ * ‖w‖) := by
      rw [abs_mul]
      exact (mul_le_mul (h.first v) (h'.first w) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have k₄ : |fderiv ℝ G p v * fderiv ℝ F p w| ≤ b * c * (‖v‖ * ‖w‖) := by
      rw [abs_mul]
      exact (mul_le_mul (h'.first v) (h.first w) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k₁ k₃))
      ((abs_add_le _ _).trans (add_le_add k₂ k₄))).trans_eq ?_)
    ring

theorem const_mul {F : V → ℝ} (h : OuterPhaseExpandTwo b F p) (s : ℝ) :
    OuterPhaseExpandTwo (|s| * b) (fun q ↦ s * F q) p := by
  have he : fderiv ℝ (fun q ↦ s * F q) =ᶠ[𝓝 p] fun q ↦ s • fderiv ℝ F q :=
    (h.regular.eventually (by simp)).mono fun q hq ↦
      fderiv_const_mul (hq.differentiableAt (by simp)) s
  refine ⟨mul_nonneg (abs_nonneg s) h.nonneg, contDiffAt_const.mul h.regular, fun v ↦ ?_,
    fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds, smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.first v) (norm_nonneg s)
  · have hd : HasFDerivAt (fun q ↦ s • fderiv ℝ F q) (s • fderiv ℝ (fderiv ℝ F) p) p :=
      (diff_fderiv h.regular).hasFDerivAt.const_smul s
    rw [he.fderiv_eq, hd.fderiv, smul_apply, smul_apply, norm_smul, mul_assoc, mul_assoc,
      ← mul_assoc b]
    exact mul_le_mul_of_nonneg_left (h.second v w) (norm_nonneg s)

/-- The composition with an affine map of the profile variables whose linear part has size `s` in the
directions `(t, r, v)`, with `v` measured at radius `J`. -/
theorem jet {F : V → ℝ} {J s : ℝ} (L : Profile →L[ℝ] V) (e : V) {q : Profile} (hs : 0 ≤ s)
    (h : OuterPhaseExpandTwo b F (L q + e))
    (hL : ∀ (t r : ℝ) (v : Space), ‖L (t, r, J⁻¹ • v)‖ ≤ s * outerPhaseExpandSize t r v) :
    OuterPhaseExpandJet J (b * s) (b * s ^ 2) (fun q ↦ F (L q + e)) q := by
  have hA (q : Profile) : HasFDerivAt (fun q ↦ L q + e) L q := L.hasFDerivAt.add_const e
  have he : fderiv ℝ (fun q ↦ F (L q + e)) =ᶠ[𝓝 q] fun q ↦ (fderiv ℝ F (L q + e)).comp L := by
    filter_upwards [(hA q).continuousAt.eventually (h.regular.eventually (by simp))] with q' hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q' (hA q')).fderiv
  have hb := h.nonneg
  refine ⟨h.regular.comp q (L.contDiff.contDiffAt.add contDiffAt_const), fun t r v ↦ ?_,
    fun t r t' r' v v' ↦ ?_⟩
  · rw [he.eq_of_nhds, ContinuousLinearMap.comp_apply, mul_assoc]
    exact (h.first _).trans (mul_le_mul_of_nonneg_left (hL t r v) hb)
  · set d : Profile := (t, r, J⁻¹ • v)
    set d' : Profile := (t', r', J⁻¹ • v')
    have h₁ : HasFDerivAt (fun q ↦ fderiv ℝ F (L q + e)) _ q :=
      (diff_fderiv h.regular).hasFDerivAt.comp q (hA q)
    have h₂ := h₁.clm_comp (hasFDerivAt_const L q)
    have hsec : outerPhaseSecond (fun q ↦ F (L q + e)) q d d' =
        fderiv ℝ (fderiv ℝ F) (L q + e) (L d) (L d') := by
      rw [outerPhaseSecond, he.fderiv_eq, h₂.fderiv]
      simp
    rw [hsec]
    have hN := outerPhaseExpandSize_nonneg t r v
    refine (h.second _ _).trans ?_
    calc _ ≤ b * (s * outerPhaseExpandSize t r v) * (s * outerPhaseExpandSize t' r' v') := by
          gcongr
          · exact hL t r v
          · exact hL t' r' v'
      _ = _ := by ring

end OuterPhaseExpandTwo

end NLW
