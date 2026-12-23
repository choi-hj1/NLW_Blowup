module

public import NLW.Acoustic.VanishCloseLowPreRate
public import NLW.Acoustic.GraphJoinSignedMixedSynthesis

import all NLW.Acoustic.VanishCloseLowPreOrder
import all NLW.Scalar.HighRiccatiWeylEnvelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The divided tests as a differentiable family of operators

Step 1 of the proof of Lemma 8.11, orthogonality of the low fields: the pairing with the divided
test is differentiated in time. At a fixed member of the sequence the symbol has compact support in
time, position and frequency: time and position through the compactly supported time factor `e` and
the spatial cutoff `χ`, and frequency through the upper cutoff in `H λ`, since `H` is bounded below
on the support of `e`. Its quantization is therefore a continuously differentiable family of bounded
operators, and the derivative is the quantization of the differentiated symbol.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ν₀" => highSignedShiftMeasure

/-- A symbol which is smooth with compact support in time, position and frequency has a
differentiable quantization. -/
theorem exists_lowPre_compact_family {f : ℝ × Space × Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    ∃ A : ℝ → L² →L[ℂ] L², ContDiff ℝ 1 A ∧
      (∀ t w, A t w =ᵐ[volume] weylFourierOp ν₀
        (highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ))) w) ∧
      ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp ν₀
        (highSignedShiftAmplitude 0 (fun y ξ ↦ deriv (fun s ↦ f (s, y, ξ)) t)) w := by
  let d := graphJoinFixedCovectorTimeDerivative
  have hd {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (d F) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hds {F : ℝ × Space × Space → ℂ} (hF : HasCompactSupport F) : HasCompactSupport (d F) :=
    hF.fderiv_apply ℝ (1, 0, 0)
  have hbr : Continuous (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous
  have hone {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F) (n : ℕ) :
      ∃ C ≥ (0 : ℝ), ∀ t ξ y, ‖iteratedFDeriv ℝ n (fun x ↦ F (t, x, ξ)) y‖ ≤ C * (J ξ)⁻¹ := by
    let g (x : ℝ × Space × Space) : ℝ := J x.2.2 * ‖iteratedFDeriv ℝ n F x‖
    have hg : Continuous g := (hbr.comp continuous_snd.snd).mul
      (hF.continuous_iteratedFDeriv (by simp)).norm
    have hgs : HasCompactSupport g := (hFs.iteratedFDeriv n).norm.mul_left
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun t ξ y ↦ ?_⟩
    let L : Space →L[ℝ] ℝ × Space × Space :=
      (ContinuousLinearMap.inr ℝ ℝ (Space × Space)).comp (ContinuousLinearMap.inl ℝ Space Space)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [L, Prod.norm_def]
    have h := norm_iteratedFDeriv_affine_le hF L hL (t, 0, ξ) y n
    have he (x : Space) : (t, (0 : Space), ξ) + L x = (t, x, ξ) := by simp [L]
    simp only [he] at h
    have hJ := japaneseBracket_pos ξ
    rw [← div_eq_mul_inv, le_div_iff₀ hJ, mul_comm]
    refine (mul_le_mul_of_nonneg_left h hJ.le).trans ((le_abs_self _).trans ?_)
    exact hC (t, y, ξ)
  have hall {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F) :
      ∃ C ≥ (0 : ℝ), ∀ t ξ n, n ≤ 12 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ F (t, x, ξ)) y‖ ≤ C * (J ξ)⁻¹ := by
    choose C hC h using hone hF hFs
    refine ⟨∑ n ∈ Finset.range 13, C n, Finset.sum_nonneg fun n _ ↦ hC n, fun t ξ n hn y ↦ ?_⟩
    exact (h n t ξ y).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun n _ ↦ hC n) (Finset.mem_range.mpr (by omega)))
        (inv_pos.mpr (japaneseBracket_pos ξ)).le)
  have hK : IsCompact ((fun x : ℝ × Space × Space ↦ x.2.1) '' tsupport f) :=
    hs.isCompact.image (by fun_prop)
  have hK₀ (t : ℝ) (y ξ : Space) (hy : y ∉ (fun x : ℝ × Space × Space ↦ x.2.1) '' tsupport f) :
      f (t, y, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, rfl⟩
  have h1 := hd hf
  have h2 := hd h1
  have h3 := hd h2
  have s1 := hds hs
  have s2 := hds s1
  have s3 := hds s2
  obtain ⟨C₀, hC₀, b₀⟩ := hall hf hs
  obtain ⟨C₁, hC₁, b₁⟩ := hall h1 s1
  obtain ⟨C₂, hC₂, b₂⟩ := hall h2 s2
  obtain ⟨C₃, hC₃, b₃⟩ := hall h3 s3
  obtain ⟨A, hA, _, hAq, hAt, _, _⟩ := exists_graph_join_compact_symbol_test_quantization hf hK hK₀
    isClosed_univ (fun t _ _ ht ↦ (ht (mem_univ t)).elim) ⟨C₀ + C₁ + C₂ + C₃, by positivity, by
      intro F hF t ξ n hn y
      have hJ := (inv_pos.mpr (japaneseBracket_pos ξ)).le
      simp only [mem_insert_iff, mem_singleton_iff] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact (b₀ t ξ n hn y).trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
      · exact (b₁ t ξ n hn y).trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
      · exact (b₂ t ξ n hn y).trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
      · exact (b₃ t ξ n hn y).trans (mul_le_mul_of_nonneg_right (by linarith) hJ)⟩
  refine ⟨A, hA, hAq, fun t w ↦ ?_⟩
  have he : (fun y ξ ↦ deriv (fun s ↦ f (s, y, ξ)) t) =
      fun y ξ ↦ graphJoinFixedCovectorTimeDerivative f (t, y, ξ) := by
    funext y ξ
    exact ((hf.differentiable (by simp) (t, y, ξ)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (y, ξ)))).deriv
  rw [he]
  exact hAt t w

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness of a divided test in time, position and frequency. -/
theorem contDiff_lowPre_orderTest_time {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {G : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hχ : ContDiff ℝ ∞ χ) (hG : ContDiff ℝ ∞ G) (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) {p : ℝ → P} (hp : ContDiff ℝ ∞ p) {H : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ t, 0 < H t)
    (hEll : ∀ t y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p t, y) v⟫_ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Space × Space ↦
      vanishCloseLowOrderTest B χ ρ G (p x.1) (H x.1) x.2.2 x.2.1) := by
  have ht : ContDiff ℝ ∞ fun x : ℝ × Space × Space ↦ x.1 := contDiff_fst
  have hy : ContDiff ℝ ∞ fun x : ℝ × Space × Space ↦ x.2.1 := contDiff_snd.fst
  have hξ : ContDiff ℝ ∞ fun x : ℝ × Space × Space ↦ x.2.2 := contDiff_snd.snd
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : ‖x.2.2‖ < ε
  · have hz : (fun x : ℝ × Space × Space ↦
        vanishCloseLowOrderTest B χ ρ G (p x.1) (H x.1) x.2.2 x.2.1) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hξ.continuous.norm.continuousAt.eventually_lt_const hx] with z hz
      simp only [vanishCloseLowOrderTest, hlo _ hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hx₀ : x.2.2 ≠ 0 := fun h ↦ hx (by rw [h, norm_zero]; exact hε)
    have hsq (x : ℝ × Space × Space) : 0 < 1 + ⟪x.2.2, B (p x.1, x.2.1) x.2.2⟫_ℝ :=
      add_pos_of_pos_of_nonneg one_pos
        ((mul_nonneg hc.le (sq_nonneg _)).trans (hEll x.1 x.2.1 x.2.2))
    have hr : ContDiff ℝ ∞ fun x : ℝ × Space × Space ↦
        vanishCloseLowRoot B (p x.1) x.2.2 x.2.1 :=
      (contDiff_const.add (hξ.inner ℝ ((hB.comp ((hp.comp ht).prodMk hy)).clm_apply hξ))).sqrt
        fun x ↦ (hsq x).ne'
    have hr₀ (x : ℝ × Space × Space) : 0 < vanishCloseLowRoot B (p x.1) x.2.2 x.2.1 :=
      Real.sqrt_pos.mpr (hsq x)
    have hk := (hH.comp ht).mul hr
    have hi := hr.inv fun x ↦ (hr₀ x).ne'
    have hu := hk.div (contDiff_const (c := (1 : ℝ)).add hk) fun x ↦
      (add_pos one_pos (mul_pos (hH₀ x.1) (hr₀ x))).ne'
    have hd : ContDiffAt ℝ ∞ (fun x : ℝ × Space × Space ↦ ‖x.2.2‖⁻¹ • x.2.2) x :=
      ((hξ.contDiffAt.norm ℝ hx₀).inv (norm_ne_zero_iff.mpr hx₀)).smul hξ.contDiffAt
    exact (hρ.comp hξ).contDiffAt.mul ((hχ.comp hy).contDiffAt.mul
      ((Complex.ofRealCLM.contDiff.comp hi).contDiffAt.mul (hG.contDiffAt.comp x
        ((hp.comp ht).contDiffAt.prodMk (hy.contDiffAt.prodMk (hd.prodMk
          (hu.contDiffAt.prodMk hi.contDiffAt)))))))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A divided test which vanishes for large `H λ`, with a cutoff in time, has compact support. -/
theorem hasCompactSupport_lowPre_orderTest_time {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {G : P × Space × Space × (ℝ × ℝ) → ℂ} {c u₀ : ℝ} (hc : 0 < c) (hu₀ : u₀ < 1)
    (hχ : HasCompactSupport χ) (hG : ∀ x : P × Space × Space × (ℝ × ℝ), u₀ ≤ x.2.2.2.1 → G x = 0)
    {p : ℝ → P} {H : ℝ → ℝ} (hH : Continuous H) (hH₀ : ∀ t, 0 < H t)
    (hEll : ∀ t y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p t, y) v⟫_ℝ) {e : ℝ → ℂ} (he : HasCompactSupport e) :
    HasCompactSupport (fun x : ℝ × Space × Space ↦
      e x.1 * vanishCloseLowOrderTest B χ ρ G (p x.1) (H x.1) x.2.2 x.2.1) := by
  obtain ⟨h, hh, hhH⟩ : ∃ h > 0, ∀ t ∈ tsupport e, h ≤ H t := by
    rcases (tsupport e).eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun t ht ↦ by simp [hE] at ht⟩
    · obtain ⟨t₀, _, ht₀⟩ := he.isCompact.exists_isMinOn hE hH.continuousOn
      exact ⟨H t₀, hH₀ t₀, fun t ht ↦ ht₀ ht⟩
  let a := Real.sqrt (min 1 c)
  have ha : 0 < a := Real.sqrt_pos.mpr (lt_min one_pos hc)
  let R := u₀ / (1 - u₀) / (h * a)
  refine HasCompactSupport.intro (K := tsupport e ×ˢ (tsupport χ ×ˢ Metric.closedBall 0 R))
    (he.isCompact.prod (hχ.isCompact.prod (isCompact_closedBall _ _))) fun x hx ↦ ?_
  by_cases ht : x.1 ∈ tsupport e
  swap
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  by_cases hy : x.2.1 ∈ tsupport χ
  swap
  · simp only [vanishCloseLowOrderTest, image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  have hξ : R < ‖x.2.2‖ := by
    by_contra hn
    exact hx ⟨ht, hy, mem_closedBall_zero_iff.mpr (not_lt.mp hn)⟩
  let r := vanishCloseLowRoot B (p x.1) x.2.2 x.2.1
  have hr : a * ‖x.2.2‖ ≤ r := (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket _) ha.le).trans
    (lowOrder_root_lower hc (hEll x.1) x.2.2 x.2.1)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hk : u₀ / (1 - u₀) ≤ H x.1 * r := by
    have h₁ : u₀ / (1 - u₀) < ‖x.2.2‖ * (h * a) := (div_lt_iff₀ (mul_pos hh ha)).mp hξ
    have h₂ : h * (a * ‖x.2.2‖) ≤ H x.1 * r :=
      mul_le_mul (hhH x.1 ht) hr (mul_nonneg ha.le (norm_nonneg _)) (hH₀ x.1).le
    linarith only [h₁, h₂]
  have hk₀ : 0 < 1 + H x.1 * r := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hH₀ x.1).le hr₀)
  have hu : u₀ ≤ H x.1 * r / (1 + H x.1 * r) := by
    rw [le_div_iff₀ hk₀]
    have h := (div_le_iff₀ (by linarith only [hu₀])).mp hk
    linarith only [h]
  change e x.1 * (ρ x.2.2 * (χ x.2.1 * (((r⁻¹ : ℝ) : ℂ) * G (p x.1, x.2.1, ‖x.2.2‖⁻¹ • x.2.2,
    (H x.1 * r / (1 + H x.1 * r), r⁻¹))))) = 0
  rw [hG _ hu]
  simp only [mul_zero]

/-- The quantized divided test with a time factor `e`, and its derivative: the factor is
differentiated, and the slow variables give the test of `vanishCloseLowRate`. -/
theorem exists_vanishCloseLowOrderTest_family {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {G : P × Space × Space × ℝ → ℂ} {c ε δ u₀ : ℝ} (hc : 0 < c) (hu₀ : u₀ < 1)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hG : ContDiff ℝ ∞ G) (hG₀ : ∀ x : P × Space × Space × ℝ, u₀ ≤ x.2.2.2 → G x = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) {p : ℝ → P}
    (hp : ContDiff ℝ ∞ p) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ t, 0 < H t)
    (hHt : ∀ t, HasDerivAt H (-δ * H t) t) (hEll : ∀ t y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p t, y) v⟫_ℝ)
    {e : ℝ → ℂ} (he : ContDiff ℝ ∞ e) (hes : HasCompactSupport e) :
    let q := fun t ξ y ↦ vanishCloseLowOrderTest B χ ρ
      (fun x ↦ G (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) (p t) (H t) ξ y
    let r := fun t ξ y ↦ vanishCloseLowOrderTest (fun w : (P × P) × Space ↦ B (w.1.1, w.2)) χ ρ
      (vanishCloseLowRate B c δ G) (p t, deriv p t) (H t) ξ y
    ∃ A : ℝ → L² →L[ℂ] L², ContDiff ℝ 1 A ∧
      (∀ t w, A t w =ᵐ[volume] weylFourierOp ν₀
        (highSignedShiftAmplitude 0 (fun y ξ ↦ e t * q t ξ y)) w) ∧
      ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp ν₀
        (highSignedShiftAmplitude 0 (fun y ξ ↦ deriv e t * q t ξ y + e t * r t ξ y)) w := by
  intro q r
  have hG' : ContDiff ℝ ∞ (fun x : P × Space × Space × (ℝ × ℝ) ↦
      G (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) := hG.comp (by fun_prop)
  have hsm := contDiff_lowPre_orderTest_time hc hB hχ hG' hρ hε hlo hp hH hH₀ hEll
  obtain ⟨A, hA, hAq, hAt⟩ := exists_lowPre_compact_family
    ((he.comp contDiff_fst).mul hsm)
    (hasCompactSupport_lowPre_orderTest_time hc hu₀ hχs (fun x hx ↦ hG₀ _ hx) hH.continuous hH₀
      hEll hes)
  refine ⟨A, hA, hAq, fun t w ↦ ?_⟩
  have hd : (fun y ξ ↦ deriv e t * q t ξ y + e t * r t ξ y) =
      fun y ξ ↦ deriv (fun s ↦ e s * q s ξ y) t := by
    funext y ξ
    exact ((((he.differentiable (by simp)) t).hasDerivAt.mul
      (hasDerivAt_vanishCloseLowOrderTest hB hc hG χ ρ (hlo 0 (by rwa [norm_zero]))
        ((hp.differentiable (by simp)) t).hasDerivAt (hHt t) (hH₀ t) (hEll t) ξ y)).deriv).symm
  rw [hd]
  exact hAt t w

end NLW
