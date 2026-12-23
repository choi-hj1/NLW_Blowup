module

public import NLW.Scalar.WeylCompactLimit

import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.FourierField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covector derivatives of compactified Weyl tests -/

public section

namespace NLW

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff InnerProductSpace Topology

private theorem iteratedFDeriv_affine_at_zero
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} (L : G →L[ℝ] E) (n : ℕ) (hf : ContDiffAt ℝ n f x) :
    iteratedFDeriv ℝ n (fun z ↦ f (x + L z)) 0 =
      (iteratedFDeriv ℝ n f x).compContinuousLinearMap (fun _ ↦ L) := by
  let g (z : E) := f (x + z)
  have hg : ContDiffAt ℝ n g 0 := by
    apply ContDiffAt.comp 0 (f := fun z : E ↦ x + z) _
      (contDiff_const.add contDiff_id).contDiffAt
    simpa only [add_zero] using hf
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
  have hz : L 0 ∈ U := by simpa only [map_zero] using hx
  have hpre := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hgV.mono hUV) hU.uniqueDiffOn
    hpre.uniqueDiffOn hz (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hz, iteratedFDerivWithin_of_isOpen n hU hz,
    map_zero] at h
  change iteratedFDeriv ℝ n (g ∘ L) 0 = _
  rw [h, show g = (fun z ↦ f (x + z)) from rfl, iteratedFDeriv_comp_add_left, add_zero]

private abbrev Parameters (P : Type*) := (P × ℝ × (ℝ × ℝ)) × Space × Space

private def sphereParameters : Set (ℝ × Space) :=
  {w | w.1 ^ 2 + ‖w.2‖ ^ 2 = 1}

private theorem isCompact_sphereParameters : IsCompact sphereParameters := by
  have hc : IsClosed sphereParameters :=
    isClosed_eq (continuous_fst.pow 2 |>.add (continuous_snd.norm.pow 2)) continuous_const
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Space) 1)).of_isClosed_subset hc ?_
  intro w hw
  change w.1 ^ 2 + ‖w.2‖ ^ 2 = 1 at hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hw, sq_nonneg w.1, norm_nonneg w.2]

private theorem normalized_mem_sphereParameters (ξ : Space) :
    ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ) ∈ sphereParameters := by
  have hs : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  change (japaneseBracket ξ)⁻¹ ^ 2 + ‖(japaneseBracket ξ)⁻¹ • ξ‖ ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le)]
  field_simp
  rw [← hs, div_self (pow_ne_zero _ (japaneseBracket_pos ξ).ne')]

private noncomputable def liftCutoff (ρ : Space → ℂ) (w : ℝ × Space) : ℂ :=
  if w.1 = 0 then 1 else ρ (w.1⁻¹ • w.2)

private theorem liftCutoff_contDiffAt {ρ : Space → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    {R : ℝ} (hR : ∀ ξ : Space, R ≤ ‖ξ‖ → ρ ξ = 1) {s : ℝ} {v : Space}
    (hv : s = 0 → v ≠ 0) :
    ContDiffAt ℝ ∞ (liftCutoff ρ) (s, v) := by
  by_cases hs : s = 0
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr (hv hs)
    have ho : ∀ᶠ w : ℝ × Space in 𝓝 (s, v), R * |w.1| < ‖w.2‖ :=
      ((continuous_const.mul continuous_fst.abs).continuousAt.eventually_lt
        (continuous_snd.norm.continuousAt)) (by change R * |s| < ‖v‖; simpa only [hs, abs_zero, mul_zero] using hn)
    apply contDiffAt_const (c := (1 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [ho] with w hw
    by_cases h : w.1 = 0
    · simp only [liftCutoff, ite_eq_left h]
    · rw [liftCutoff, ite_eq_right h]
      apply hR
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
      exact (le_div_iff₀ (abs_pos.mpr h)).2 hw.le
  · apply (hρ.contDiffAt.comp (s, v)
      ((contDiffAt_fst.inv hs).smul contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hs] with w hw
    simp only [liftCutoff, ite_eq_right hw]
    rfl

/-- The evaluated symbol with the unit covector direction and a smooth low-frequency cutoff. -/
@[expose] noncomputable def compactWeylTestWithDirection {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ)
    (p : P) (H N : ℝ) (ξ y : Space) : ℂ :=
  ρ ξ * compactWeylTest B χ Q p H N (‖ξ‖⁻¹ • ξ) y ξ

/-- The compactified test in coordinates `((p, s, u, l), v, y)`, where
`(s,v)` is the normalized covector and `(u,l)` are the two scale coordinates
before metric rescaling. -/
noncomputable def compactWeylTestLift {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ)
    (w : (P × ℝ × (ℝ × ℝ)) × Space × Space) : ℂ :=
  let ((p, s, u, l), v, y) := w
  let r := Real.sqrt (s ^ 2 + ⟪v, B (p, y) v⟫_ℝ)
  liftCutoff ρ (s, v) *
    (χ y * Q (p, y, ‖v‖⁻¹ • v, compactScaleMul u r, compactScaleMul l r))

private theorem liftedTest_contDiffAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {ε R : ℝ}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : P} {s u l : ℝ} {v y : Space}
    (hq : 0 < s ^ 2 + ⟪v, B (p, y) v⟫_ℝ)
    (hu : u ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (compactWeylTestLift B χ ρ Q) ((p, s, u, l), v, y) := by
  let x : Parameters P := ((p, s, u, l), v, y)
  by_cases hv : v = 0
  · have hs : s ≠ 0 := by
      intro he
      simp only [hv, he, zero_pow (by decide : (2 : ℕ) ≠ 0),
        inner_zero_left, add_zero, lt_irrefl] at hq
    have he : ∀ᶠ w : Parameters P in 𝓝 x, w.1.2.1 ≠ 0 :=
      (continuous_fst.snd.fst.continuousAt.eventually_ne hs)
    have hh : ContDiffAt ℝ ∞ (fun w : Parameters P ↦ w.1.2.1⁻¹ • w.2.1) x :=
      (contDiffAt_fst.snd.fst.inv hs).smul contDiffAt_snd.fst
    have he' : ∀ᶠ w : Parameters P in 𝓝 x, ‖w.1.2.1⁻¹ • w.2.1‖ < ε :=
      hh.continuousAt.norm.eventually_lt continuousAt_const
        (by simpa only [x, hv, smul_zero, norm_zero] using hε)
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [he, he'] with w hw hw'
    simp only [compactWeylTestLift, liftCutoff, ite_eq_right hw, hlo _ hw', zero_mul]
  · let r (w : Parameters P) :=
      Real.sqrt (w.1.2.1 ^ 2 + ⟪w.2.1, B (w.1.1, w.2.2) w.2.1⟫_ℝ)
    have hb : ContDiff ℝ ∞ (fun w : Parameters P ↦ B (w.1.1, w.2.2) w.2.1) := by
      fun_prop
    have hr : ContDiffAt ℝ ∞ r x := by
      apply (Real.contDiffAt_sqrt hq.ne').comp x
      exact (((by fun_prop : ContDiff ℝ ∞ (fun w : Parameters P ↦ w.1.2.1 ^ 2)).add
        (contDiff_snd.fst.inner ℝ hb))).contDiffAt
    have hscale (e : Parameters P → ℝ) (he : ContDiff ℝ ∞ e) (he₀ : e x ∈ Icc 0 1) :
        ContDiffAt ℝ ∞ (fun w ↦ compactScaleMul (e w) (r w)) x := by
      unfold compactScaleMul
      exact (he.contDiffAt.mul hr).div
        ((contDiffAt_const.sub he.contDiffAt).add (he.contDiffAt.mul hr))
        (compactScaleMul_pos_denominator he₀ (Real.sqrt_pos.2 hq)).ne'
    have hd : ContDiffAt ℝ ∞ (fun w : Parameters P ↦ ‖w.2.1‖⁻¹ • w.2.1) x :=
      (((contDiffAt_snd.fst.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv))).smul contDiffAt_snd.fst
    have hc := (liftCutoff_contDiffAt hρ hhi (fun _ ↦ hv)).comp x
      (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd.fst)
    exact hc.mul ((hχ.comp contDiff_snd.snd).contDiffAt.mul (hQ.contDiffAt.comp x
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.snd.prodMk (hd.prodMk
        ((hscale (fun w ↦ w.1.2.2.1) (by fun_prop) hu).prodMk
          (hscale (fun w ↦ w.1.2.2.2) (by fun_prop) hl)))))))

/-- At positive inverse length, the lift agrees with evaluation of the
physical compactified test, with both scale coordinates rescaled together. -/
theorem compactWeylTestLift_eq_compactWeylTestWithDirection {P : Type*}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    {p : P} {H N s : ℝ} {ξ y : Space} (hH : 0 ≤ H) (hN : 0 < N) (hs : 0 < s)
    (hB : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    compactWeylTestLift B χ ρ Q ((p, s, twoScaleCoordinates (H / s) N), s • ξ, y) =
      compactWeylTestWithDirection B χ ρ Q p H N ξ y := by
  let L := Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hL : 0 < L := Real.sqrt_pos.2 (by linarith)
  have hr : Real.sqrt (s ^ 2 + ⟪s • ξ, B (p, y) (s • ξ)⟫_ℝ) = s * L := by
    have he : s ^ 2 + ⟪s • ξ, B (p, y) (s • ξ)⟫_ℝ =
        s ^ 2 * (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hv : ‖s • ξ‖⁻¹ • (s • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  have hc : liftCutoff ρ (s, s • ξ) = ρ ξ := by
    rw [liftCutoff, ite_eq_right hs.ne', smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  simp only [compactWeylTestLift, hr, hv, hc, compactWeylTestWithDirection, compactWeylTest]
  change ρ ξ * (χ y * Q (p, y, ‖ξ‖⁻¹ • ξ,
    compactScaleMul ((H / s) / (1 + H / s)) (s * L),
    compactScaleMul ((H / s / N) / (1 + H / s / N)) (s * L))) = _
  rw [compactScaleMul_div_one_add (div_nonneg hH hs.le) (mul_pos hs hL),
    compactScaleMul_div_one_add (div_nonneg (div_nonneg hH hs.le) hN.le) (mul_pos hs hL)]
  have h₁ : H / s * (s * L) = H * L := by field_simp
  have h₂ : H / s / N * (s * L) = H * L / N := by field_simp
  rw [h₁, h₂]
  rfl

private def spatialInclusion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Space →L[ℝ] Parameters P :=
  (ContinuousLinearMap.inr ℝ (P × ℝ × (ℝ × ℝ)) (Space × Space)).comp
    (ContinuousLinearMap.inr ℝ Space Space)

private def covectorInclusion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Space →L[ℝ] Parameters P :=
  (ContinuousLinearMap.inr ℝ (P × ℝ × (ℝ × ℝ)) (Space × Space)).comp
    (ContinuousLinearMap.inl ℝ Space Space)

private noncomputable def restrictedSpatialJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (Y : Space →L[ℝ] E) (j : ℕ) (x : E) :
    Space [×j]→L[ℝ] ℂ :=
  (iteratedFDeriv ℝ j f x).compContinuousLinearMap (fun _ ↦ Y)

private theorem restrictedSpatialJet_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (Y : Space →L[ℝ] E) (j : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ContDiffAt ℝ n (restrictedSpatialJet f Y j) x :=
  (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin j ↦ Y)).contDiff.contDiffAt.comp
    x (hf.iteratedFDeriv_right (show (n : ℕ∞ω) + j ≤ ∞ from by exact_mod_cast (show ((n + j : ℕ) : ℕ∞) ≤ ⊤ from le_top)))

private theorem iteratedFDeriv_affine_spatial_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (X Y : Space →L[ℝ] E) (i j : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) :
    iteratedFDeriv ℝ i (fun z ↦ iteratedFDeriv ℝ j (fun w ↦ f (x + X z + Y w)) 0) 0 =
      (iteratedFDeriv ℝ i (restrictedSpatialJet f Y j) x).compContinuousLinearMap
        (fun _ ↦ X) := by
  have he : ∀ᶠ z : Space in 𝓝 0, ContDiffAt ℝ j f (x + X z) := by
    obtain ⟨V, hV, hfV⟩ := hf.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
    obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
    have hc : ContinuousAt (fun z : Space ↦ x + X z) 0 :=
      (continuous_const.add X.continuous).continuousAt
    have hnear := hc.eventually_mem (hU.mem_nhds (by simpa only [map_zero, add_zero] using hx))
    filter_upwards [hnear] with z hz
    exact hfV.contDiffAt (mem_of_superset (hU.mem_nhds hz) hUV)
  have heq : (fun z ↦ iteratedFDeriv ℝ j (fun w ↦ f (x + X z + Y w)) 0) =ᶠ[𝓝 0]
      (fun z ↦ restrictedSpatialJet f Y j (x + X z)) := by
    filter_upwards [he] with z hz
    exact iteratedFDeriv_affine_at_zero Y j hz
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  exact iteratedFDeriv_affine_at_zero X i
    (restrictedSpatialJet_contDiffAt Y j hf i)

private theorem mixed_affine_jet_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (X Y : Space →L[ℝ] E) (i j : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (fun q ↦ (iteratedFDeriv ℝ i (restrictedSpatialJet f Y j) q).compContinuousLinearMap (fun _ ↦ X)) x :=
  (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i ↦ X)).continuous.continuousAt.comp
    ((restrictedSpatialJet_contDiffAt Y j hf i).continuousAt_iteratedFDeriv le_rfl)

private theorem norm_compContinuousLinearMap_const_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : ℕ} (M : E [×i]→L[ℝ] F) (X : Space →L[ℝ] E) {s : ℝ} (hs : 0 ≤ s) :
    ‖M.compContinuousLinearMap (fun _ ↦ s • X)‖ =
      s ^ i * ‖M.compContinuousLinearMap (fun _ ↦ X)‖ := by
  have he : M.compContinuousLinearMap (fun _ ↦ s • X) =
      s ^ i • M.compContinuousLinearMap (fun _ ↦ X) := by
    ext w
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      smul_apply,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg hs _)]

/-- The compact lift is smooth across the two scale faces `u = 1` and
`l = 0`, including their intersection, and across the covector face `s = 0`. -/
theorem contDiffAt_compactWeylTestLift
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : P} (hp : p ∈ A) {s u l : ℝ} {v y : Space}
    (hn : s ^ 2 + ‖v‖ ^ 2 = 1) (hu : u ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (compactWeylTestLift B χ ρ Q) ((p, s, u, l), v, y) := by
  have hq := hEll p hp y v
  have hpos : 0 < s ^ 2 + ⟪v, B (p, y) v⟫_ℝ := by
    rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with hv | hv
    · rw [← hv, add_zero] at hn
      rw [← hv, mul_zero] at hq
      rw [hn]
      exact add_pos_of_pos_of_nonneg zero_lt_one hq
    · exact add_pos_of_nonneg_of_pos (sq_nonneg s) ((mul_pos hc hv).trans_le hq)
  exact liftedTest_contDiffAt hB hχ hQ hρ hε hlo hhi hpos hu hl

private theorem exists_uniform_restricted_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {F : Parameters P → ℂ}
    (hA : IsCompact A) (hK : IsCompact K)
    (hF : ∀ p ∈ A, ∀ (s : ℝ) (v : Space), (s, v) ∈ sphereParameters →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ContDiffAt ℝ ∞ F ((p, s, u, l), v, y))
    (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ (s : ℝ) (v : Space), (s, v) ∈ sphereParameters →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖(iteratedFDeriv ℝ i (restrictedSpatialJet F spatialInclusion j)
          ((p, s, u, l), v, y)).compContinuousLinearMap (fun _ ↦ covectorInclusion)‖ ≤ D := by
  let U := A ×ˢ (sphereParameters ×ˢ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K))
  let e (w : P × (ℝ × Space) × (ℝ × ℝ) × Space) : Parameters P :=
    ((w.1, w.2.1.1, w.2.2.1), w.2.1.2, w.2.2.2)
  let J (x : Parameters P) :=
    (iteratedFDeriv ℝ i (restrictedSpatialJet F spatialInclusion j) x).compContinuousLinearMap
      (fun _ ↦ covectorInclusion)
  have hU : IsCompact U := hA.prod (isCompact_sphereParameters.prod
    ((isCompact_Icc.prod isCompact_Icc).prod hK))
  have hsmooth (w : P × (ℝ × Space) × (ℝ × ℝ) × Space) (hw : w ∈ U) :
      ContDiffAt ℝ ∞ F (e w) :=
    hF _ hw.1 _ _ hw.2.1 _ hw.2.2.1.1 _ hw.2.2.1.2 _ hw.2.2.2
  have he : Continuous e := by fun_prop
  have hJ : ContinuousOn (J ∘ e) U := by
    intro w hw
    have hj : ContinuousAt J (e w) :=
      mixed_affine_jet_continuousAt (E := Parameters P) (f := F) (x := e w)
        covectorInclusion spatialInclusion i j (hsmooth w hw)
    exact (hj.comp he.continuousAt).continuousWithinAt
  obtain ⟨D, hD⟩ := hU.exists_bound_of_continuousOn hJ
  refine ⟨max D 0, le_max_right _ _, fun p hp s v hv u hu l hl y hy ↦ ?_⟩
  have hw : (p, (s, v), (u, l), y) ∈ U := ⟨hp, hv, ⟨hu, hl⟩, hy⟩
  exact (hD _ hw).trans (le_max_left _ _)

/-- The mixed jets of the lifted test are bounded on the closed square of
scale coordinates, with the same bound on both faces and at their intersection. -/
theorem exists_uniform_mixed_jet_compactWeylTestLift
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ (s : ℝ) (v : Space), s ^ 2 + ‖v‖ ^ 2 = 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ i (fun v' ↦ iteratedFDeriv ℝ j
        (fun y' ↦ compactWeylTestLift B χ ρ Q ((p, s, u, l), v', y')) y) v‖ ≤ D := by
  let F := compactWeylTestLift B χ ρ Q
  have hF (p : P) (hp : p ∈ A) (s : ℝ) (v : Space) (hv : (s, v) ∈ sphereParameters)
      (u : ℝ) (hu : u ∈ Icc 0 1) (l : ℝ) (hl : l ∈ Icc 0 1) (y : Space) :
      ContDiffAt ℝ ∞ F ((p, s, u, l), v, y) :=
    contDiffAt_compactWeylTestLift hc hEll hB hχ hQ hρ hε hlo hhi hp hv hu hl
  obtain ⟨D, hD, hbound⟩ :=
    exists_uniform_restricted_jets hA hK (fun p hp s v hv u hu l hl y _ ↦
      hF p hp s v hv u hu l hl y) i j
  refine ⟨D, hD, fun p hp s v hv u hu l hl y hy ↦ ?_⟩
  let x : Parameters P := ((p, s, u, l), v, y)
  let g (v' : Space) := iteratedFDeriv ℝ j (fun y' ↦ F ((p, s, u, l), v', y')) y
  have h (z : Space) : iteratedFDeriv ℝ j
      (fun w ↦ F (x + covectorInclusion z + spatialInclusion w)) 0 = g (v + z) := by
    have he (w : Space) :
        x + covectorInclusion z + spatialInclusion w = ((p, s, u, l), v + z, y + w) := by
      simp [x, covectorInclusion, spatialInclusion]
    have hslice : (fun w ↦ F (x + covectorInclusion z + spatialInclusion w)) =
        (fun w ↦ F ((p, s, u, l), v + z, y + w)) :=
      funext (fun w ↦ congrArg F (he w))
    rw [hslice]
    have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun y' ↦ F ((p, s, u, l), v + z, y')) j y 0
    rw [add_zero] at htranslate
    exact htranslate
  have hfx : ContDiffAt ℝ ∞ F x := hF p hp s v hv u hu l hl y
  have ht := iteratedFDeriv_affine_spatial_jet covectorInclusion spatialInclusion i j hfx
  simp only [h] at ht
  have htr := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) i v 0
  rw [add_zero] at htr
  change ‖iteratedFDeriv ℝ i g v‖ ≤ D
  rw [← htr, ht]
  exact hbound p hp s v hv u hu l hl y hy

/-- The mixed covector–spatial jets gain one Japanese bracket per covector
derivative. The compact-parameter bound is taken on the entire closed
coordinate square, including the two faces and their intersection. -/
theorem exists_uniform_mixed_jet_compactWeylTestWithDirection
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ ξ y,
      ‖iteratedFDeriv ℝ i (fun η ↦
        iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N η) y) ξ‖ ≤
        D * (japaneseBracket ξ)⁻¹ ^ i := by
  let F := compactWeylTestLift B χ ρ Q
  let X : Space →L[ℝ] Parameters P := covectorInclusion
  let Y : Space →L[ℝ] Parameters P := spatialInclusion
  have hF (p : P) (hp : p ∈ A) (s : ℝ) (v : Space) (hv : (s, v) ∈ sphereParameters)
      (u : ℝ) (hu : u ∈ Icc 0 1) (l : ℝ) (hl : l ∈ Icc 0 1) (y : Space) :
      ContDiffAt ℝ ∞ F ((p, s, u, l), v, y) :=
    contDiffAt_compactWeylTestLift hc hEll hB hχ hQ hρ hε hlo hhi hp hv hu hl
  obtain ⟨D, hD, hbound⟩ :=
    exists_uniform_restricted_jets hA hK (fun p hp s v hv u hu l hl y _ ↦
      hF p hp s v hv u hu l hl y) i j
  refine ⟨D, hD, fun p hp H hH N hN ξ y ↦ ?_⟩
  by_cases hy : y ∈ K
  · let s := (japaneseBracket ξ)⁻¹
    have hs : 0 < s := inv_pos.mpr (japaneseBracket_pos ξ)
    let u := twoScaleCoordinates (H / s) N
    let x : Parameters P := ((p, s, u), s • ξ, y)
    have hcoord (r : ℝ) (hr : 0 ≤ r) : r / (1 + r) ∈ Icc 0 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have hnorm : (s, s • ξ) ∈ sphereParameters := normalized_mem_sphereParameters ξ
    have hu : u.1 ∈ Icc 0 1 := hcoord _ (div_nonneg hH hs.le)
    have hl : u.2 ∈ Icc 0 1 := hcoord _ (div_nonneg (div_nonneg hH hs.le) hN.le)
    have he (z w : Space) :
        F (x + (s • X) z + Y w) = compactWeylTestWithDirection B χ ρ Q p H N (ξ + z) (y + w) := by
      have hx : x + (s • X) z + Y w = ((p, s, u), s • (ξ + z), y + w) := by
        simp [x, X, Y, covectorInclusion, spatialInclusion, smul_add]
      rw [hx]
      exact compactWeylTestLift_eq_compactWeylTestWithDirection hH hN hs
        ((mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp (y + w) (ξ + z)))
    have hfx : ContDiffAt ℝ ∞ F x := hF p hp s (s • ξ) hnorm u.1 hu u.2 hl y
    have hjet := iteratedFDeriv_affine_spatial_jet (s • X) Y i j hfx
    have hslice (z : Space) : (fun w ↦ F (x + (s • X) z + Y w)) =
        fun w ↦ compactWeylTestWithDirection B χ ρ Q p H N (ξ + z) (y + w) := funext (he z)
    have htj (z : Space) : iteratedFDeriv ℝ j (fun w ↦ F (x + (s • X) z + Y w)) 0 =
        iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N (ξ + z)) y := by
      rw [hslice, iteratedFDeriv_comp_add_left, add_zero]
    simp only [htj] at hjet
    have ht : iteratedFDeriv ℝ i (fun η ↦
        iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N η) y) ξ =
        (iteratedFDeriv ℝ i (restrictedSpatialJet F Y j) x).compContinuousLinearMap
          (fun _ ↦ s • X) := by
      let g (η : Space) := iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N η) y
      have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) i ξ 0
      rw [add_zero] at htranslate
      exact htranslate.symm.trans hjet
    rw [ht, norm_compContinuousLinearMap_const_smul _ X hs.le, mul_comm (s ^ i)]
    exact mul_le_mul_of_nonneg_right (hbound p hp s (s • ξ) hnorm u.1 hu u.2 hl y hy)
      (pow_nonneg hs.le _)
  · have hv (η : Space) :
        iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N η) y = 0 := by
      by_contra h
      apply hy
      apply hχK
      have hm := support_iteratedFDeriv_subset (𝕜 := ℝ) (f :=
        compactWeylTestWithDirection B χ ρ Q p H N η) j h
      exact tsupport_mul_subset_left (tsupport_mul_subset_right hm)
    have hzero : 0 ≤ D * (japaneseBracket ξ)⁻¹ ^ i :=
      mul_nonneg hD (pow_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le) _)
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero, hv, norm_zero] using hzero
    | succ i => simpa only [hv, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hzero

private theorem contDiff_spatial_jet_evaluated
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {ε R : ℝ}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : P} {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    (hEll : ∀ y v, 0 ≤ ⟪v, B (p, y) v⟫_ℝ) (j n : ℕ) :
    ContDiff ℝ n (fun w : Space × Space ↦
      iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N w.1) w.2) := by
  let F := compactWeylTestLift B χ ρ Q
  let Y : Space →L[ℝ] Parameters P := spatialInclusion
  let e (w : Space × Space) : Parameters P := ((p, 1, twoScaleCoordinates H N), w)
  have hcoord (r : ℝ) (hr : 0 ≤ r) : r / (1 + r) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hf (w : Space × Space) : ContDiffAt ℝ ∞ F (e w) :=
    liftedTest_contDiffAt hB hχ hQ hρ hε hlo hhi
      (by simpa only [one_pow] using add_pos_of_pos_of_nonneg zero_lt_one (hEll w.2 w.1))
      (hcoord H hH) (hcoord (H / N) (div_nonneg hH hN.le))
  have he (w : Space × Space) (z : Space) :
      F (e w + Y z) = compactWeylTestWithDirection B χ ρ Q p H N w.1 (w.2 + z) := by
    have hw : e w + Y z = ((p, 1, twoScaleCoordinates H N), w.1, w.2 + z) := by
      simp [e, Y, spatialInclusion, Prod.add_def]
    rw [hw]
    simpa only [one_smul, div_one] using
      (compactWeylTestLift_eq_compactWeylTestWithDirection (ρ := ρ) (χ := χ) (Q := Q) hH hN
        (show (0 : ℝ) < 1 by norm_num) (hEll (w.2 + z) w.1))
  have hjet (w : Space × Space) :
      iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N w.1) w.2 =
        restrictedSpatialJet F Y j (e w) := by
    have h := iteratedFDeriv_affine_at_zero Y j ((hf w).of_le (by simp))
    rw [show (fun z ↦ F (e w + Y z)) =
      (fun z ↦ compactWeylTestWithDirection B χ ρ Q p H N w.1 (w.2 + z)) from funext (he w),
      iteratedFDeriv_comp_add_left, add_zero] at h
    exact h
  simp only [hjet]
  exact contDiff_iff_contDiffAt.2 fun w ↦
    (restrictedSpatialJet_contDiffAt Y j (hf w) n).comp w (by fun_prop : ContDiffAt ℝ n e w)

private theorem tsupport_evaluated_subset
    {P : Type*} {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {K : Set Space}
    (hχK : tsupport χ ⊆ K) (p : P) (H N : ℝ) (ξ : Space) :
    tsupport (compactWeylTestWithDirection B χ ρ Q p H N ξ) ⊆ K :=
  tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK)

private theorem norm_jet_difference_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (hg : Differentiable ℝ g) {D : ℝ} (hD : 0 ≤ D)
    (hder : ∀ ξ, ‖fderiv ℝ g ξ‖ ≤ D * (japaneseBracket ξ)⁻¹) (ξ w : Space) :
    ‖g (ξ + w) - g ξ‖ ≤ D * (2 * japaneseBracket w) * (japaneseBracket ξ)⁻¹ * ‖w‖ := by
  have ht (z : Space) (hz : z ∈ segment ℝ ξ (ξ + w)) :
      ‖fderiv ℝ g z‖ ≤ D * (2 * japaneseBracket w) * (japaneseBracket ξ)⁻¹ := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
    have h := japaneseBracket_add_smul_rpow_le ξ w
      (s := t) (by rw [abs_of_nonneg ht.1]; exact ht.2) (-1)
    rw [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one] at h
    rw [add_comm (t • w) ξ]
    exact (hder _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hD)
  simpa only [add_sub_cancel_left] using
    (convex_segment (𝕜 := ℝ) ξ (ξ + w)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg z) ht (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

/-- Spatial Fourier shift decay for differences of evaluated compact Weyl
tests. The first covector derivative gives the inverse frequency weight,
with the bracket of the displacement accounting for translation. -/
theorem exists_fourier_difference_bound_compactWeylTestWithDirection
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ z ξ w,
      ‖𝓕 (compactWeylTestWithDirection B χ ρ Q p H N (ξ + w)) z -
        𝓕 (compactWeylTestWithDirection B χ ρ Q p H N ξ) z‖ ≤
        (C * japaneseBracket z ^ (-(↑(2 * n) : ℤ))) *
          ((2 * japaneseBracket w) * (japaneseBracket ξ)⁻¹ * ‖w‖) := by
  have hjets (j : Fin (2 * n + 1)) := exists_uniform_mixed_jet_compactWeylTestWithDirection
    hA hK hc hEll hB hχ hχK hQ hρ hε hlo hhi 1 (j : ℕ)
  choose D hD hjet using hjets
  let M := ∑ j, D j
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ ↦ hD j)
  refine ⟨compactFourierDecayConstant n K * M,
    mul_nonneg (by unfold compactFourierDecayConstant; positivity) hM,
    fun p hp H hH N hN z ξ w ↦ ?_⟩
  let f := compactWeylTestWithDirection B χ ρ Q p H N
  have hs (j k : ℕ) := contDiff_spatial_jet_evaluated (p := p) hB hχ hQ hρ hε hlo hhi hH hN
    (fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y v)) j k
  have hdiff (η : Space) (k : ℕ) : ContDiff ℝ k (f η) := by
    have h := (hs 0 k).comp ((contDiff_const (c := η)).prodMk (contDiff_id : ContDiff ℝ k id))
    let L := (continuousMultilinearCurryFin0 ℝ Space ℂ).toContinuousLinearEquiv
    have he := L.contDiff.comp h
    simpa [L, f, Function.comp_def, iteratedFDeriv_zero_apply] using he
  have hsup (η) : tsupport (f η) ⊆ K := tsupport_evaluated_subset hχK p H N η
  have hcs (η) : HasCompactSupport (f η) :=
    hK.of_isClosed_subset isClosed_closure (hsup η)
  have hi (η) : Integrable (f η) := (hdiff η 0).continuous.integrable_of_hasCompactSupport (hcs η)
  have hsub : 𝓕 (f (ξ + w) - f ξ) z = 𝓕 (f (ξ + w)) z - 𝓕 (f ξ) z := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff z).2 (hi _))
      ((Real.fourierIntegral_convergent_iff z).2 (hi _))
  change ‖𝓕 (f (ξ + w)) z - 𝓕 (f ξ) z‖ ≤ _
  rw [← hsub]
  have hd (j : ℕ) (hj : j ≤ 2 * n) (y : Space) :
      ‖iteratedFDeriv ℝ j (f (ξ + w) - f ξ) y‖ ≤
        M * ((2 * japaneseBracket w) * (japaneseBracket ξ)⁻¹ * ‖w‖) := by
    let k : Fin (2 * n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let g (η : Space) := iteratedFDeriv ℝ j (f η) y
    have hg : Differentiable ℝ g :=
      ((hs j 1).comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by norm_num)
    have hb (η : Space) : ‖fderiv ℝ g η‖ ≤ M * (japaneseBracket η)⁻¹ := by
      have hh := hjet k p hp H hH N hN η y
      rw [norm_iteratedFDeriv_one, pow_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hD j) (Finset.mem_univ k))
        (inv_nonneg.mpr (japaneseBracket_pos η).le))
    rw [iteratedFDeriv_sub_apply (hdiff _ j).contDiffAt (hdiff _ j).contDiffAt]
    exact (norm_jet_difference_le hg hM hb ξ w).trans_eq (by ring)
  exact (norm_fourier_le_compact_derivative_bound (n := n) hK
    ((hdiff _ _).sub (hdiff _ _))
    (closure_minimal (fun y hy ↦ by
      by_contra hyK
      have hzero (η : Space) : f η y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hyK (hsup η h))
      exact hy (by simp only [hzero, sub_self])) hK.isClosed) hd z).trans_eq (by ring)

open scoped SchwartzMap

private theorem memLp_weyl_spatial_cutoff_negative
    {a : Space → Space → ℂ} {W : Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hW : Integrable (fun z ↦ W z * japaneseBracket z))
    (ha₀ : ∀ z ξ, ‖a z ξ‖ ≤ W z)
    (ha₁ : ∀ z ξ s, ‖a z (ξ + s) - a z ξ‖ ≤
      W z * ((2 * japaneseBracket s) * (japaneseBracket ξ)⁻¹ * ‖s‖))
    (κ w : 𝓢(Space, ℂ)) :
    let b := 𝓕 (κ : Space → ℂ)
    let u := 𝓕 (w : Space → ℂ)
    let v := weylFourierOp volume a u
    let M (s : Space) := 4 * japaneseBracket s * ‖s‖ * ‖b s‖
    let E := weylFourierOp volume a (weylFourierOp volume (fun s _ ↦ b s) u) -
      weylFourierOp volume (fun s _ ↦ b s) v
    MemLp E 2 volume ∧ lpNorm E 2 volume ≤
      ((∫ z, W z * japaneseBracket z) * (∫ s, M s)) *
        lpNorm (fun x ↦ (japaneseBracket x)⁻¹ • u x) 2 volume := by
  intro b u v M E
  let J := japaneseBracket (E := Space)
  let S (p : Space × Space) := p.1 + p.2
  let K₁ (x : Space) (p : Space × Space) :=
    a p.1 (x - (1 / 2 : ℝ) • p.1) * b p.2 * u (x - S p)
  let K₂ (x : Space) (p : Space × Space) :=
    a p.1 (x - (1 / 2 : ℝ) • p.1 - p.2) * b p.2 * u (x - S p)
  let L (x : Space) (p : Space × Space) :=
    (a p.1 (x - (1 / 2 : ℝ) • p.1) - a p.1 (x - (1 / 2 : ℝ) • p.1 - p.2)) *
      b p.2 * u (x - S p)
  have huc : u = ((𝓕 w : 𝓢(Space, ℂ)) : Space → ℂ) := by
    change 𝓕 (w : Space → ℂ) = _
    rw [SchwartzMap.fourier_coe]
  have hbc : b = ((𝓕 κ : 𝓢(Space, ℂ)) : Space → ℂ) := by
    change 𝓕 (κ : Space → ℂ) = _
    rw [SchwartzMap.fourier_coe]
  have hu : Measurable u := by
    rw [huc]
    exact (𝓕 w).continuous.measurable
  have hb : Measurable b := by
    rw [hbc]
    exact (𝓕 κ).continuous.measurable
  have hu₂ : MemLp u 2 volume := by
    rw [huc]
    exact (𝓕 w).memLp 2 (by norm_num) volume
  have hbi : Integrable (fun s ↦ ‖b s‖) := by
    rw [hbc]
    exact (𝓕 κ).integrable.norm
  have hU (x : Space) : ‖u x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 w) := by
    rw [huc]
    exact SchwartzMap.norm_le_seminorm ℝ (𝓕 w) x
  have hWi : Integrable W := hW.mono' hWm.aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hW₀ z)]
      exact le_mul_of_one_le_right (hW₀ z) (one_le_japaneseBracket z))
  have hJm : Measurable J := lipschitzWith_japaneseBracket.continuous.measurable
  have hMm : Measurable M := ((measurable_const.mul hJm).mul measurable_id.norm).mul hb.norm
  have hM₀ (s : Space) : 0 ≤ M s := by dsimp [M]; positivity [japaneseBracket_pos s]
  have hMi : Integrable M := by
    have hi (k : ℕ) : Integrable (fun s : Space ↦ ‖s‖ ^ k * ‖b s‖) := by
      rw [hbc]
      exact (𝓕 κ).integrable_pow_mul volume k
    refine ((hi 1).add (hi 2)).const_mul 4 |>.mono'
      hMm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hM₀ s)]
    have hJ : J s ≤ 1 + ‖s‖ := by
      simpa [J, japaneseBracket, norm_zero] using japaneseBracket_add_le (0 : Space) s
    calc
      _ ≤ 4 * (1 + ‖s‖) * ‖s‖ * ‖b s‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hJ (by norm_num)) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by simp only [Pi.add_apply, pow_one]; ring
  have hk₁ : Measurable (Function.uncurry K₁) := by
    exact ((ha.comp (show Measurable (fun q : Space × (Space × Space) ↦
      (q.2.1, q.1 - (1 / 2 : ℝ) • q.2.1)) by fun_prop)).mul (hb.comp measurable_snd.snd)).mul
      (hu.comp (show Measurable (fun q : Space × (Space × Space) ↦ q.1 - S q.2) by
        unfold S; fun_prop))
  have hk₂ : Measurable (Function.uncurry K₂) := by
    exact ((ha.comp (show Measurable (fun q : Space × (Space × Space) ↦
      (q.2.1, q.1 - (1 / 2 : ℝ) • q.2.1 - q.2.2)) by fun_prop)).mul
      (hb.comp measurable_snd.snd)).mul
      (hu.comp (show Measurable (fun q : Space × (Space × Space) ↦ q.1 - S q.2) by
        unfold S; fun_prop))
  have hL : (Function.uncurry L) = Function.uncurry K₁ - Function.uncurry K₂ := by
    funext q
    simp only [Function.uncurry, L, K₁, K₂, Pi.sub_apply, sub_mul]
  have hi₁ (x : Space) : Integrable (K₁ x) (volume.prod volume) := by
    refine ((hWi.mul_prod hbi).mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 w))).mono'
      (hk₁.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [K₁, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha₀ _ _) (norm_nonneg _))
      (norm_nonneg _) |>.trans (mul_le_mul_of_nonneg_left (hU _) (mul_nonneg (hW₀ _) (norm_nonneg _)))
  have hi₂ (x : Space) : Integrable (K₂ x) (volume.prod volume) := by
    refine ((hWi.mul_prod hbi).mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 w))).mono'
      (hk₂.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [K₂, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha₀ _ _) (norm_nonneg _))
      (norm_nonneg _) |>.trans (mul_le_mul_of_nonneg_left (hU _) (mul_nonneg (hW₀ _) (norm_nonneg _)))
  have he (x : Space) : E x = ∫ p, L x p ∂(volume.prod volume) := by
    have h₁ : (∫ p, K₁ x p ∂(volume.prod volume)) =
        weylFourierOp volume a (weylFourierOp volume (fun s _ ↦ b s) u) x := by
      rw [integral_prod _ (hi₁ x)]
      unfold weylFourierOp
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      simp only [K₁, S, sub_add_eq_sub_sub, mul_assoc, ← integral_const_mul]
    have h₂ : (∫ p, K₂ x p ∂(volume.prod volume)) =
        weylFourierOp volume (fun s _ ↦ b s) v x := by
      rw [← integral_prod_swap (K₂ x)]
      change (∫ p, (K₂ x ∘ Prod.swap) p ∂(volume.prod volume)) = _
      rw [integral_prod _ (hi₂ x).swap]
      unfold v weylFourierOp
      apply integral_congr_ae
      refine .of_forall fun s ↦ ?_
      change (∫ z, K₂ x (z, s)) =
        b s * ∫ z, a z (x - s - (1 / 2 : ℝ) • z) * u (x - s - z)
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      simp only [K₂, S, sub_add_eq_sub_sub]
      rw [sub_right_comm x ((1 / 2 : ℝ) • z) s, mul_comm (a z _) (b s), mul_assoc,
        sub_right_comm x z s]
    change weylFourierOp volume a (weylFourierOp volume (fun s _ ↦ b s) u) x - _ = _
    rw [show L x = (fun p ↦ K₁ x p - K₂ x p) from funext (fun p ↦ congrFun hL (x, p)),
      integral_sub (hi₁ x) (hi₂ x), h₁, h₂]
  let g (x : Space) := (J x)⁻¹ • u x
  have hg : Measurable g := (lipschitzWith_japaneseBracket.continuous.measurable.inv).smul hu
  have hgi : MemLp g 2 volume := by
    apply hu₂.mono hg.aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    rw [show g x = (J x)⁻¹ • u x from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos x).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_japaneseBracket x))
  have hdom (x : Space) (p : Space × Space) :
      ‖L x p‖ ≤ (W p.1 * J p.1 * M p.2) * ‖g (x - S p)‖ := by
    let η := x - S p
    let ξ := x - (1 / 2 : ℝ) • p.1 - p.2
    have hξ : ξ = η + (1 / 2 : ℝ) • p.1 := by
      have hh : (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.1 = p.1 := by
        rw [← add_smul]
        norm_num
      dsimp [ξ, η, S]
      rw [sub_add_eq_sub_sub, sub_right_comm x p.1 p.2,
        sub_right_comm x ((1 / 2 : ℝ) • p.1) p.2]
      symm
      calc
        _ = x - p.2 - ((1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.1) + (1 / 2 : ℝ) • p.1 := by rw [hh]
        _ = _ := by rw [sub_add_eq_sub_sub, sub_add_cancel]
    have hshift := japaneseBracket_add_smul_rpow_le η p.1 (s := (1 / 2 : ℝ)) (by norm_num) (-1)
    rw [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one, ← hξ] at hshift
    have hdiff := ha₁ p.1 ξ p.2
    rw [show ξ + p.2 = x - (1 / 2 : ℝ) • p.1 from sub_add_cancel _ _] at hdiff
    have hgη : ‖g η‖ = (J η)⁻¹ * ‖u η‖ := by
      rw [show g η = (J η)⁻¹ • u η from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos η).le)]
    change ‖(a p.1 (x - (1 / 2 : ℝ) • p.1) - a p.1 ξ) * b p.2 * u η‖ ≤
      (W p.1 * J p.1 * M p.2) * ‖g η‖
    rw [norm_mul, norm_mul, hgη]
    calc
      _ ≤ (W p.1 * ((2 * J p.2) * (J ξ)⁻¹ * ‖p.2‖)) * ‖b p.2‖ * ‖u η‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (W p.1 * ((2 * J p.2) * ((2 * J p.1) * (J η)⁻¹) * ‖p.2‖)) *
          ‖b p.2‖ * ‖u η‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hshift (mul_nonneg (by norm_num)
            (japaneseBracket_pos p.2).le)) (norm_nonneg _)) (hW₀ _)
      _ = _ := by dsimp [M]; ring
  have h := memLp_integral_of_norm_le_parametric_shift (s := S)
    (measurable_fst.add measurable_snd) (hL ▸ hk₁.sub hk₂)
    (((hWm.mul lipschitzWith_japaneseBracket.continuous.measurable).comp measurable_fst).mul
      (hMm.comp measurable_snd)) (hW.mul_prod hMi)
    (fun p ↦ mul_nonneg (mul_nonneg (hW₀ _) (japaneseBracket_pos _).le) (hM₀ _)) hg hgi hdom
  rw [← funext he] at h
  refine ⟨h.2.1, ?_⟩
  have hm := h.2.2
  change lpNorm E 2 volume ≤
    (∫ p : Space × Space, (W p.1 * J p.1) * M p.2 ∂(volume.prod volume)) * lpNorm g 2 volume at hm
  rw [← integral_prod_mul (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
    (fun z ↦ W z * J z) M]
  exact hm

private theorem measurable_fourier_evaluated
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {p : T → P} {H N : T → ℝ}
    (hB : Continuous B) (hχ : Continuous χ) (hρ : Continuous ρ) (hQ : Continuous Q)
    (hp : Measurable p) (hH : Measurable H) (hN : Measurable N) :
    Measurable (fun w : T × Space × Space ↦
      𝓕 (compactWeylTestWithDirection B χ ρ Q (p w.1) (H w.1) (N w.1) w.2.2) w.2.1) := by
  let f (w : (T × Space) × Space) :=
    compactWeylTestWithDirection B χ ρ Q (p w.1.1) (H w.1.1) (N w.1.1) w.1.2 w.2
  have hf : Measurable f := by
    have hχm := hχ.measurable
    have hρm := hρ.measurable
    have hQm := hQ.measurable
    have hbe : Continuous (fun w : (P × Space) × Space ↦ B w.1 w.2) :=
      (hB.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    have hd : Measurable (fun w : (T × Space) × Space ↦ ‖w.1.2‖⁻¹ • w.1.2) :=
      measurable_fst.snd.norm.inv.smul measurable_fst.snd
    let k (w : (T × Space) × Space) := H w.1.1 *
      Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)
    have hk : Measurable k := (hH.comp measurable_fst.fst).mul hq
    have hkn := hk.div (hN.comp measurable_fst.fst)
    have h₁ : Measurable (fun w : (T × Space) × Space ↦ k w / (1 + k w)) :=
      hk.div (measurable_const.add hk)
    have h₂ : Measurable (fun w : (T × Space) × Space ↦
        (k w / N w.1.1) / (1 + k w / N w.1.1)) :=
      hkn.div (measurable_const.add hkn)
    exact (hρm.comp measurable_fst.snd).mul ((hχm.comp measurable_snd).mul
      (hQm.comp ((hp.comp measurable_fst.fst).prodMk (measurable_snd.prodMk
        (hd.prodMk (h₁.prodMk h₂))))))
  let e (w : T × Space × Space) : (T × Space) × Space := ((w.1, w.2.2), w.2.1)
  have hem : Measurable e :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  change Measurable (spatialFourierSlices f ∘ e)
  exact (measurable_spatialFourierSlices hf).comp hem

private theorem integrable_fourier_decay_mul_bracket (C : ℝ) (hC : 0 ≤ C) :
    Integrable (fun z : Space ↦ (C * japaneseBracket z ^ (-8 : ℤ)) * japaneseBracket z) := by
  have hW : Continuous (fun z : Space ↦ C * japaneseBracket z ^ (-8 : ℤ)) :=
    continuous_const.mul (lipschitzWith_japaneseBracket.continuous.zpow₀ _
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))
  refine (integrable_japaneseBracket_neg_four.const_mul C).mono'
    (hW.mul lipschitzWith_japaneseBracket.continuous).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hz := japaneseBracket_pos z
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (zpow_nonneg hz.le _)) hz.le), mul_assoc,
    ← zpow_add_one₀ hz.ne']
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hC

/-- The cutoff error on the Weyl output is controlled by the spatial input
tail and its order-minus-one Fourier norm, uniformly in both test scales. -/
theorem memLp_timeWeyl_compactTest_output_sub_spatial_cutoff
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {τ : Measure ℝ} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (κ : 𝓢(Space, ℂ)) :
    ∃ C ≥ 0, ∀ {p : ℝ → P} {H N : ℝ → ℝ},
      Measurable p → (∀ t, p t ∈ A) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ (w : ℝ → 𝓢(Space, ℂ)), Measurable (fun x : ℝ × Space ↦ w x.1 x.2) →
      let u := spatialFourierSlices (fun x : ℝ × Space ↦ w x.1 x.2)
      let a (x : ℝ × Space × Space) :=
        𝓕 (compactWeylTestWithDirection B χ ρ Q (p x.1) (H x.1) (N x.1) x.2.2) x.2.1
      let v := timeWeylShiftIntegral volume a u
      let b (x : ℝ × Space × Space) := 𝓕 (κ : Space → ℂ) x.2.1
      let r := u - timeWeylShiftIntegral volume b u
      let E := v - timeWeylShiftIntegral volume b v
      MemLp u 2 (τ.prod volume) →
      MemLp E 2 (τ.prod volume) ∧ lpNorm E 2 (τ.prod volume) ≤
        C * (lpNorm r 2 (τ.prod volume) +
          lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume)) := by
  obtain ⟨D, hD, h0⟩ := exists_uniform_spatial_jet_compactWeylTest
    hA hK hc hEll hB hχ hχK hQ 8
  obtain ⟨C, hC, h1⟩ := exists_fourier_difference_bound_compactWeylTestWithDirection
    hA hK hc hEll hB hχ hχK hQ hρ hε hlo hhi 4
  let A₀ := compactFourierDecayConstant 4 K * D
  have hA₀ : 0 ≤ A₀ := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  let W (z : Space) := (A₀ + C) * japaneseBracket z ^ (-8 : ℤ)
  have hW₀ (z : Space) : 0 ≤ W z :=
    mul_nonneg (add_nonneg hA₀ hC) (zpow_nonneg (japaneseBracket_pos z).le _)
  have hWm : Measurable W := (continuous_const.mul
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).measurable
  let M (s : Space) := 4 * japaneseBracket s * ‖s‖ * ‖𝓕 (κ : Space → ℂ) s‖
  let D₀ := ∫ z, W z
  let D₁ := (∫ z, W z * japaneseBracket z) * (∫ s, M s)
  have hWi₁ := integrable_fourier_decay_mul_bracket _ (add_nonneg hA₀ hC)
  have hWi : Integrable W := hWi₁.mono' hWm.aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hW₀ z)]
      exact le_mul_of_one_le_right (hW₀ z) (one_le_japaneseBracket z))
  have hD₀ : 0 ≤ D₀ := integral_nonneg hW₀
  have hD₁ : 0 ≤ D₁ := mul_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (hW₀ z) (japaneseBracket_pos z).le)
    (integral_nonneg fun s ↦ by dsimp [M]; positivity [japaneseBracket_pos s])
  refine ⟨max D₀ D₁, hD₀.trans (le_max_left _ _), ?_⟩
  intro p H N hp hpA hHm hH hNm hN w hw u a v b r E hu₂
  let uκ := timeWeylShiftIntegral volume b u
  let F := timeWeylShiftIntegral volume a uκ - timeWeylShiftIntegral volume b v
  have hu : Measurable u := measurable_spatialFourierSlices hw
  have ha : Measurable a := measurable_fourier_evaluated hB.continuous hχ.continuous
    hρ.continuous hQ.continuous hp hHm hNm
  have hv : Measurable v := measurable_timeWeylShiftIntegral ha hu
  have hb₀ : Measurable (𝓕 (κ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 κ).continuous.measurable
  have hb : Measurable b := hb₀.comp measurable_snd.fst
  have huκ : Measurable uκ := measurable_timeWeylShiftIntegral hb hu
  have hFm : Measurable F := (measurable_timeWeylShiftIntegral ha huκ).sub
    (measurable_timeWeylShiftIntegral hb hv)
  have hrm : Measurable r := hu.sub huκ
  let Wκ (s : Space) := ‖𝓕 (κ : Space → ℂ) s‖
  have hWκ : Integrable Wκ := by
    change Integrable (fun s ↦ ‖𝓕 (κ : Space → ℂ) s‖)
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 κ).integrable.norm
  have hcut := memLp_timeWeylShiftIntegral (τ := τ) (ν := volume) (A := Wκ) 0 0 hb hu
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simp [Wκ, b])
    (by simpa using hWκ) (integral_nonneg fun _ ↦ norm_nonneg _)
    (C := ∫ z, Wκ z) (by simp) (by simpa using hu₂)
  have hcut₂ : MemLp uκ 2 (τ.prod volume) := by
    simpa only [sub_self, spatialFourierWeight_zero] using hcut.1
  have hr₂ : MemLp r 2 (τ.prod volume) := hu₂.sub hcut₂
  have hweight : MemLp (spatialFourierWeight (-1) u) 2 (τ.prod volume) :=
    (memLp_spatialFourierWeight_of_nonpos (by norm_num) hu₂).1
  have hweightm : Measurable (spatialFourierWeight (-1) u) :=
    ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd).smul hu
  have hat₀ (t : ℝ) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ W z := by
    let f := compactWeylTestWithDirection B χ ρ Q (p t) (H t) (N t) ξ
    have hd (j : ℕ) : ContDiff ℝ j f := by
      have h := contDiff_spatial_jet_evaluated (p := p t) hB hχ hQ hρ hε hlo hhi (hH t) (hN t)
        (fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll (p t) (hpA t) y v)) 0 j
      let L := (continuousMultilinearCurryFin0 ℝ Space ℂ).toContinuousLinearEquiv
      simpa [L, f, Function.comp_def, iteratedFDeriv_zero_apply] using
        L.contDiff.comp (h.comp ((contDiff_const (c := ξ)).prodMk
          (contDiff_id : ContDiff ℝ j id)))
    have hj (j : ℕ) (hj : j ≤ 8) (y : Space) : ‖iteratedFDeriv ℝ j f y‖ ≤ D := by
      let d : Space := ‖ξ‖⁻¹ • ξ
      have hd₁ : ‖d‖ ≤ 1 := by
        by_cases hξ : ξ = 0
        · simp [d, hξ]
        · rw [show ‖d‖ = |‖ξ‖⁻¹| * ‖ξ‖ from by rw [norm_smul, Real.norm_eq_abs],
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
      by_cases hρξ : ρ ξ = 0
      · have hf : f = fun _ ↦ 0 := by
          funext y
          change ρ ξ * _ = _
          rw [hρξ, zero_mul]
        rw [hf]
        cases j with
        | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hD
        | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hD
      · let g := fun y ↦ compactWeylTest B χ Q (p t) (H t) (N t) d y ξ
        have hfg : f = ρ ξ • g := rfl
        have hgf : g = (ρ ξ)⁻¹ • f := by
          rw [hfg, smul_smul, inv_mul_cancel₀ hρξ, one_smul]
        have hg : ContDiff ℝ j g := by
          rw [hgf]
          exact (hd j).const_smul (ρ ξ)⁻¹
        rw [hfg, iteratedFDeriv_const_smul_apply hg.contDiffAt, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hρb ξ)).trans
          (h0 _ (hpA t) _ (hH t) _ (hN t) _ hd₁ ξ j hj y)
    exact (norm_fourier_le_compact_derivative_bound (n := 4) hK (hd 8)
      (tsupport_evaluated_subset hχK _ _ _ _) hj z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
        (zpow_nonneg (japaneseBracket_pos z).le _))
  have hat₁ (t : ℝ) (z ξ s : Space) : ‖a (t, z, ξ + s) - a (t, z, ξ)‖ ≤
      W z * ((2 * japaneseBracket s) * (japaneseBracket ξ)⁻¹ * ‖s‖) :=
    (h1 _ (hpA t) _ (hH t) _ (hN t) z ξ s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA₀) (zpow_nonneg (japaneseBracket_pos z).le _))
        (by positivity [japaneseBracket_pos s, japaneseBracket_pos ξ]))
  have hF : MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤ D₁ * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
    apply memLp_adjoint_commutator_of_slices hD₁ hweightm hFm hweight
    refine .of_forall fun t _ ↦ ?_
    have hat : Measurable (Function.uncurry (fun z ξ ↦ a (t, z, ξ))) :=
      ha.comp (measurable_const.prodMk measurable_id)
    have hFt : (fun x ↦ F (t, x)) =
        weylFourierOp volume (fun z ξ ↦ a (t, z, ξ))
          (weylFourierOp volume (fun s _ ↦ 𝓕 (κ : Space → ℂ) s) (𝓕 (w t : Space → ℂ))) -
        weylFourierOp volume (fun s _ ↦ 𝓕 (κ : Space → ℂ) s)
          (weylFourierOp volume (fun z ξ ↦ a (t, z, ξ)) (𝓕 (w t : Space → ℂ))) := rfl
    rw [hFt]
    simpa only [spatialFourierWeight, Real.rpow_neg_one, u, spatialFourierSlices] using
      memLp_weyl_spatial_cutoff_negative hat hWm hW₀ hWi₁ (hat₀ t) (hat₁ t) κ (w t)
  have hract := memLp_timeWeylShiftIntegral (τ := τ) (ν := volume) (A := W) 0 0 ha hrm
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa using hat₀ t z ξ)
    (by simpa using hWi) hD₀ (by simp [D₀]) (by simpa using hr₂)
  have hract' : MemLp (timeWeylShiftIntegral volume a r) 2 (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral volume a r) 2 (τ.prod volume) ≤
        D₀ * lpNorm r 2 (τ.prod volume) := by
    simpa only [sub_self, spatialFourierWeight_zero] using hract
  have hsum : E = timeWeylShiftIntegral volume a r + F := by
    funext x
    let q (z : Space) := a (x.1, z, x.2 - (1 / 2 : ℝ) • z)
    have hq : Measurable q := ha.comp (show Measurable
      (fun z : Space ↦ (x.1, z, x.2 - (1 / 2 : ℝ) • z)) by fun_prop)
    have hi {g : ℝ × Space → ℂ} (hg : Measurable g) {U : ℝ} (hU : ∀ y, ‖g (x.1, y)‖ ≤ U) :
        Integrable (fun z ↦ q z * g (x.1, x.2 - z)) := by
      refine (hWi.mul_const U).mono' (hq.mul (hg.comp (show Measurable
        (fun z : Space ↦ (x.1, x.2 - z)) by fun_prop))).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hat₀ _ _ _) (hU _) (norm_nonneg _) (hW₀ _)
    have hU (y : Space) : ‖u (x.1, y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 (w x.1)) := by
      change ‖𝓕 (w x.1 : Space → ℂ) y‖ ≤ _
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.norm_le_seminorm ℝ _ _
    have hκU (y : Space) : ‖uκ (x.1, y)‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (𝓕 (SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) (w x.1))) := by
      change ‖weylFourierOp volume (fun s _ ↦ 𝓕 (κ : Space → ℂ) s)
        (𝓕 (w x.1 : Space → ℂ)) y‖ ≤ _
      rw [weylFourierOp_fourier_spatial_cutoff κ (w x.1)]
      rw [show (fun z ↦ κ z * w x.1 z) =
          (SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) (w x.1) : Space → ℂ) from
          by simpa only [smul_eq_mul] using
            (SchwartzMap.smulLeftCLM_apply κ.hasTemperateGrowth (w x.1)).symm]
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.norm_le_seminorm ℝ _ _
    change v x - _ =
      (∫ z, q z * (u (x.1, x.2 - z) - uκ (x.1, x.2 - z))) + F x
    simp only [mul_sub, integral_sub (hi hu hU) (hi huκ hκU)]
    change v x - _ = v x - timeWeylShiftIntegral volume a uκ x +
      (timeWeylShiftIntegral volume a uκ x - timeWeylShiftIntegral volume b v x)
    abel
  rw [hsum]
  refine ⟨hract'.1.add hF.1, (lpNorm_add_le hract'.1 (by norm_num)).trans ?_⟩
  rw [mul_add]
  exact add_le_add (hract'.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg))
    (hF.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg))

/-- Spatial cutoff insertion has vanishing joint error on localized inputs
whose Fourier slices escape every fixed bounded frequency set. -/
theorem tendsto_timeWeyl_compactTest_output_sub_spatial_cutoff
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {τ : Measure ℝ} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (κ : 𝓢(Space, ℂ)) {p : ℕ → ℝ → P} {H N : ℕ → ℝ → ℝ}
    (hp : ∀ i, Measurable (p i)) (hpA : ∀ i t, p i t ∈ A)
    (hHm : ∀ i, Measurable (H i)) (hH : ∀ i t, 0 ≤ H i t)
    (hNm : ∀ i, Measurable (N i)) (hN : ∀ i t, 0 < N i t)
    (w : ℕ → ℝ → 𝓢(Space, ℂ))
    (hw : ∀ i, Measurable (fun x : ℝ × Space ↦ w i x.1 x.2)) :
    let u (i : ℕ) := spatialFourierSlices (fun x : ℝ × Space ↦ w i x.1 x.2)
    let a (i : ℕ) (x : ℝ × Space × Space) :=
      𝓕 (compactWeylTestWithDirection B χ ρ Q (p i x.1) (H i x.1) (N i x.1) x.2.2) x.2.1
    let v (i : ℕ) := timeWeylShiftIntegral volume (a i) (u i)
    let r (i : ℕ) := u i - timeWeylShiftIntegral volume (fun x ↦ 𝓕 (κ : Space → ℂ) x.2.1) (u i)
    free_of_bounded_frequencies (τ.prod volume) u →
    Tendsto (fun i ↦ lpNorm (r i) 2 (τ.prod volume)) atTop (𝓝 0) →
    Tendsto (fun i ↦ lpNorm
      (v i - timeWeylShiftIntegral volume (fun x ↦ 𝓕 (κ : Space → ℂ) x.2.1) (v i))
      2 (τ.prod volume)) atTop (𝓝 0) := by
  intro u a v r hu hrzero
  obtain ⟨C, _, hC⟩ := memLp_timeWeyl_compactTest_output_sub_spatial_cutoff
    (τ := τ) hA hK hc hEll hB hχ hχK hQ hρ hρb hε hlo hhi κ
  have hzero := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (s := -1) (by norm_num) hu.1 hu.2.1).1 hu
  apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (fun i ↦ (hC (hp i) (hpA i) (hHm i) (hH i) (hNm i) (hN i)
      (w i) (hw i) (hu.1 i)).2)
  simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul (hrzero.add hzero)

end NLW
