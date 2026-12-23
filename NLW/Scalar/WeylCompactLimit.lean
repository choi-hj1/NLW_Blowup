module

public import NLW.Scalar.AnnularSeparation
public import NLW.Scalar.TwoScaleSupport
public import NLW.Scalar.WeylGradientMeasure

import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.FourierField
import NLW.Scalar.JoinKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compactified Weyl tests

The two frequency magnitudes can be evaluated using compact parameters
before taking spatial derivatives or Fourier transforms.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff InnerProductSpace Topology

/-- Multiplication of a nonnegative magnitude by a positive factor, expressed
in the coordinate (u=k/(1+k)). -/
@[expose] noncomputable def compactScaleMul (u r : ℝ) : ℝ :=
  u * r / (1 - u + u * r)

/-- The two endpoint coordinates have a common smooth rescaling formula. -/
theorem compactScaleMul_pos_denominator {u r : ℝ} (hu : u ∈ Icc 0 1)
    (hr : 0 < r) : 0 < 1 - u + u * r := by
  rcases eq_or_lt_of_le hu.2 with he | hl
  · subst u
    simpa using hr
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hl) (mul_nonneg hu.1 hr.le)

/-- Compactified rescaling agrees with ordinary multiplication at finite magnitude. -/
theorem compactScaleMul_div_one_add {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) :
    compactScaleMul (k / (1 + k)) r = k * r / (1 + k * r) := by
  have hd : 1 + k ≠ 0 := by positivity
  have he : 1 + k * r ≠ 0 := by positivity
  have hden : 1 - k / (1 + k) + k / (1 + k) * r ≠ 0 :=
    (compactScaleMul_pos_denominator
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩ hr).ne'
  have hrewrite : 1 - k / (1 + k) + k / (1 + k) * r = (1 + k * r) / (1 + k) := by
    field_simp
    ring
  rw [compactScaleMul, hrewrite, div_mul_eq_mul_div, div_div_div_cancel_right₀ hd]

private theorem norm_iteratedFDeriv_spatial_slice
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × Space → F}
    {p : P} {x : Space} (hf : ContDiffAt ℝ ∞ f (p, x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (p, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ P Space
  let g := fun w : P × Space ↦ f ((p, 0) + w)
  have hpoint : (p, 0) + L x = (p, x) := by simp [L]
  have hg : ContDiffAt ℝ ∞ g (L x) := by
    apply ContDiffAt.comp (L x) (f := fun w : P × Space ↦ (p, 0) + w) _
      (contDiff_const.add contDiff_id).contDiffAt
    rwa [hpoint]
  have heq : (fun y ↦ f (p, y)) = g ∘ L := by
    funext y
    change f (p, y) = f ((p, 0) + (0, y))
    simp
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
  have hgs := hgV.mono hUV
  have hpre := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hgs hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre hx, iteratedFDerivWithin_of_isOpen j hU hx] at h
  rw [heq, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P Space
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans_eq ?_
  rw [iteratedFDeriv_comp_add_left, hpoint]

/-- A smooth family on a neighborhood of a compact parameter and spatial set
has uniformly bounded spatial jets there. If the spatial slices are supported
there, the same bounds hold everywhere in space. -/
theorem exists_uniform_spatial_jet_of_compact_parameters
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {f : P × Space → ℂ}
    (hA : IsCompact A) (hK : IsCompact K)
    (hf : ∀ p ∈ A ×ˢ K, ContDiffAt ℝ ∞ f p)
    (hs : ∀ a ∈ A, tsupport (fun y ↦ f (a, y)) ⊆ K) (m : ℕ) :
    ∃ D ≥ 0, ∀ a ∈ A, ∀ j ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ f (a, y)) x‖ ≤ D := by
  have hbounds (j : Fin (m + 1)) : ∃ D : ℝ, ∀ w ∈ A ×ˢ K,
      ‖iteratedFDeriv ℝ (j : ℕ) f w‖ ≤ D :=
    (hA.prod hK).exists_bound_of_continuousOn fun w hw ↦
      ((hf w hw).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose D hD using hbounds
  refine ⟨∑ j, max 0 (D j), Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), ?_⟩
  intro a ha j hj x
  by_cases hx : x ∈ K
  · let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (norm_iteratedFDeriv_spatial_slice (hf (a, x) ⟨ha, hx⟩) j).trans
      ((hD i (a, x) ⟨ha, hx⟩).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i))))
  · have hz : iteratedFDeriv ℝ j (fun y ↦ f (a, y)) x = 0 := by
      by_contra h
      exact hx (hs a ha (support_iteratedFDeriv_subset j h))
    rw [hz, norm_zero]
    exact Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)

/-- A positive metric length divided by the Japanese bracket is the square
root of its normalized quadratic form. -/
theorem metric_length_div_japaneseBracket (B : Space →L[ℝ] Space) (ξ : Space) :
    Real.sqrt (1 + ⟪ξ, B ξ⟫_ℝ) / japaneseBracket ξ =
      Real.sqrt ((japaneseBracket ξ)⁻¹ ^ 2 +
        ⟪(japaneseBracket ξ)⁻¹ • ξ, B ((japaneseBracket ξ)⁻¹ • ξ)⟫_ℝ) := by
  let s := (japaneseBracket ξ)⁻¹
  have hs : 0 ≤ s := inv_nonneg.mpr (japaneseBracket_pos ξ).le
  have hq : s ^ 2 + ⟪s • ξ, B (s • ξ)⟫_ℝ = s ^ 2 * (1 + ⟪ξ, B ξ⟫_ℝ) := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  change _ = Real.sqrt (s ^ 2 + ⟪s • ξ, B (s • ξ)⟫_ℝ)
  rw [hq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, div_eq_mul_inv, mul_comm]

/-- The actual evaluated compactified test, multiplied by a spatial cutoff.
The two scales may vary with the external parameter. The argument supplied as
the direction can be taken to be the normalized covector off the low cutoff. -/
@[expose] noncomputable def compactWeylTest {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ)
    (p : P) (H N : ℝ) (d y ξ : Space) : ℂ :=
  χ y * Q (p, y, d, twoScaleCoordinates (H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N)

private abbrev TestParameters (P : Type*) := P × Space × (ℝ × Space) × (ℝ × ℝ)

private def normalizedCovectors : Set (ℝ × Space) :=
  {w | w.1 ^ 2 + ‖w.2‖ ^ 2 = 1}

private theorem isCompact_normalizedCovectors : IsCompact normalizedCovectors := by
  have hc : IsClosed normalizedCovectors :=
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

private theorem normalizedCovectors_mem (ξ : Space) :
    ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ) ∈ normalizedCovectors := by
  have hs : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  change (japaneseBracket ξ)⁻¹ ^ 2 + ‖(japaneseBracket ξ)⁻¹ • ξ‖ ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le)]
  field_simp
  rw [← hs, div_self (pow_ne_zero _ (japaneseBracket_pos ξ).ne')]

private noncomputable def compactWeylTestFamily {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ)
    (w : TestParameters P × Space) : ℂ :=
  let (p, d, (s, v), u, l) := w.1
  let r := Real.sqrt (s ^ 2 + ⟪v, B (p, w.2) v⟫_ℝ)
  χ w.2 * Q (p, w.2, d, compactScaleMul u r, compactScaleMul l r)

private theorem compactWeylTestFamily_contDiffAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    {p : P} {d v y : Space} {s u l : ℝ}
    (hpos : 0 < s ^ 2 + ⟪v, B (p, y) v⟫_ℝ) (hu : u ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (compactWeylTestFamily B χ Q) ((p, d, (s, v), u, l), y) := by
  let x : TestParameters P × Space := ((p, d, (s, v), u, l), y)
  let r (w : TestParameters P × Space) :=
    Real.sqrt (w.1.2.2.1.1 ^ 2 + ⟪w.1.2.2.1.2, B (w.1.1, w.2) w.1.2.2.1.2⟫_ℝ)
  have hr : ContDiffAt ℝ ∞ r x := by
    have harg : ContDiff ℝ ∞ (fun w : TestParameters P × Space ↦
        B (w.1.1, w.2) w.1.2.2.1.2) := by fun_prop
    exact (Real.contDiffAt_sqrt hpos.ne').comp x
      (((by fun_prop : ContDiff ℝ ∞ (fun w : TestParameters P × Space ↦ w.1.2.2.1.1 ^ 2)).add
        ((by fun_prop : ContDiff ℝ ∞ (fun w : TestParameters P × Space ↦ w.1.2.2.1.2)).inner ℝ
          harg)).contDiffAt)
  have hscale (e : TestParameters P × Space → ℝ) (he : ContDiff ℝ ∞ e)
      (he₀ : e x ∈ Icc 0 1) :
      ContDiffAt ℝ ∞ (fun w ↦ compactScaleMul (e w) (r w)) x := by
    unfold compactScaleMul
    apply (he.contDiffAt.mul hr).div
      ((contDiffAt_const.sub he.contDiffAt).add (he.contDiffAt.mul hr))
    exact (compactScaleMul_pos_denominator he₀ (Real.sqrt_pos.2 hpos)).ne'
  have hfirst := hscale (fun w ↦ w.1.2.2.2.1) (by fun_prop) hu
  have hsecond := hscale (fun w ↦ w.1.2.2.2.2) (by fun_prop) hl
  change ContDiffAt ℝ ∞ (fun w : TestParameters P × Space ↦
    χ w.2 * Q (w.1.1, w.2, w.1.2.1,
      compactScaleMul w.1.2.2.2.1 (r w), compactScaleMul w.1.2.2.2.2 (r w))) x
  exact (hχ.comp contDiff_snd).contDiffAt.mul (hQ.contDiffAt.comp x
    ((by fun_prop : ContDiffAt ℝ ∞ (fun w : TestParameters P × Space ↦ w.1.1) x).prodMk
      (contDiffAt_snd.prodMk
        ((by fun_prop : ContDiffAt ℝ ∞ (fun w : TestParameters P × Space ↦ w.1.2.1) x).prodMk
          (hfirst.prodMk hsecond)))))

private theorem compactWeylTest_eq_family {P : Type*}
    {B : P × Space → Space →L[ℝ] Space} {χ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    {p : P} {H N : ℝ} {d y ξ : Space}
    (hH : 0 ≤ H) (hN : 0 < N) (hB : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    compactWeylTest B χ Q p H N d y ξ =
      compactWeylTestFamily B χ Q
        ((p, d, ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ),
          twoScaleCoordinates (H * japaneseBracket ξ) N), y) := by
  let J := japaneseBracket ξ
  let L := Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hL : 0 < L := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < L / J := div_pos hL hJ
  simp only [compactWeylTest, compactWeylTestFamily, twoScaleCoordinates]
  rw [← metric_length_div_japaneseBracket]
  change χ y * Q (p, y, d, twoScaleCoordinates (H * L) N) =
    χ y * Q (p, y, d,
      compactScaleMul ((H * J) / (1 + H * J)) (L / J),
      compactScaleMul ((H * J / N) / (1 + H * J / N)) (L / J))
  rw [compactScaleMul_div_one_add (mul_nonneg hH hJ.le) hr,
    compactScaleMul_div_one_add (div_nonneg (mul_nonneg hH hJ.le) hN.le) hr]
  have he₁ : H * J * (L / J) = H * L := by field_simp
  have he₂ : H * J / N * (L / J) = H * L / N := by field_simp
  rw [he₁, he₂]
  rfl

/-- For a smooth uniformly elliptic metric and a smooth phase-space test,
every fixed spatial derivative of the evaluated symbol is uniformly bounded.
The bound is independent of both positive frequency scales and of the
covector, including at the compactified endpoint limits. -/
theorem exists_uniform_spatial_jet_compactWeylTest
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (m : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ d : Space, ‖d‖ ≤ 1 →
      ∀ ξ j, j ≤ m → ∀ y,
        ‖iteratedFDeriv ℝ j (fun x ↦ compactWeylTest B χ Q p H N d x ξ) y‖ ≤ D := by
  let U : Set (TestParameters P) := A ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ
    (normalizedCovectors ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
  let F := compactWeylTestFamily B χ Q
  have hU : IsCompact U := hA.prod ((isCompact_closedBall _ _).prod
    (isCompact_normalizedCovectors.prod (isCompact_Icc.prod isCompact_Icc)))
  have hF : ∀ x ∈ U ×ˢ K, ContDiffAt ℝ ∞ F x := by
    rintro ⟨⟨p, d, ⟨s, v⟩, u, l⟩, y⟩ ⟨⟨hp, _, hnorm, hu, hl⟩, _⟩
    change s ^ 2 + ‖v‖ ^ 2 = 1 at hnorm
    have hlower := hEll p hp y v
    have hpos : 0 < s ^ 2 + ⟪v, B (p, y) v⟫_ℝ := by
      rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with hv | hv
      · rw [← hv, add_zero] at hnorm
        rw [← hv, mul_zero] at hlower
        rw [hnorm]
        exact add_pos_of_pos_of_nonneg zero_lt_one hlower
      · exact add_pos_of_nonneg_of_pos (sq_nonneg s) ((mul_pos hc hv).trans_le hlower)
    exact compactWeylTestFamily_contDiffAt hB hχ hQ hpos hu hl
  have hs (a : TestParameters P) (_ : a ∈ U) : tsupport (fun y ↦ F (a, y)) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra hyK
    have hz := image_eq_zero_of_notMem_tsupport (f := χ) (fun h ↦ hyK (hχK h))
    exact hy (by simp only [F, compactWeylTestFamily, hz, zero_mul])
  obtain ⟨D, hD, hbound⟩ := exists_uniform_spatial_jet_of_compact_parameters hU hK hF hs m
  refine ⟨D, hD, fun p hp H hH N hN d hd ξ j hj y ↦ ?_⟩
  let k := H * japaneseBracket ξ
  have hk : 0 ≤ k := mul_nonneg hH (japaneseBracket_pos ξ).le
  have hmem (r : ℝ) (hr : 0 ≤ r) : r / (1 + r) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  let a : TestParameters P := (p, d, ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ),
    twoScaleCoordinates k N)
  have ha : a ∈ U :=
    ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
      normalizedCovectors_mem ξ, hmem k hk, hmem (k / N) (div_nonneg hk hN.le)⟩
  have heq : (fun x ↦ compactWeylTest B χ Q p H N d x ξ) = fun x ↦ F (a, x) := by
    funext x
    exact compactWeylTest_eq_family hH hN ((mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp x ξ))
  rw [heq]
  exact hbound a ha j hj y

private theorem compactWeylTest_contDiff_support
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    (hK : IsCompact K) (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ K) (hQ : ContDiff ℝ ∞ Q)
    {p : P} {H N : ℝ} {d ξ : Space} (hH : 0 ≤ H) (hN : 0 < N)
    (hEll : ∀ y, 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    let g := fun y ↦ compactWeylTest B χ Q p H N d y ξ
    ContDiff ℝ ∞ g ∧ tsupport g ⊆ K := by
  intro g
  have hq (y : Space) : 0 < 1 + ⟪ξ, B (p, y) ξ⟫_ℝ :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (hEll y))
  have hg : ContDiff ℝ ∞ g := by
    have hb : ContDiff ℝ ∞ (fun y ↦ B (p, y) ξ) := by fun_prop
    have hs : ContDiff ℝ ∞ (fun y ↦ Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) :=
      (contDiff_const.add (contDiff_const.inner ℝ hb)).sqrt (fun y ↦ (hq y).ne')
    let k (y : Space) := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    have hk : ContDiff ℝ ∞ k := contDiff_const.mul hs
    have hk₀ (y : Space) : 0 ≤ k y := mul_nonneg (hH) (Real.sqrt_nonneg _)
    have hkn : ContDiff ℝ ∞ (fun y ↦ k y / N) := hk.div contDiff_const (fun _ ↦ (hN).ne')
    have hk₁ : ContDiff ℝ ∞ (fun y ↦ k y / (1 + k y)) :=
      hk.div (contDiff_const.add hk) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hk₀ y)).ne')
    have hk₂ : ContDiff ℝ ∞ (fun y ↦ (k y / N) / (1 + k y / N)) :=
      hkn.div (contDiff_const.add hkn) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (hk₀ y) (hN).le)).ne')
    exact hχ.mul (hQ.comp (contDiff_const.prodMk
      (contDiff_id.prodMk (contDiff_const.prodMk (hk₁.prodMk hk₂)))))
  refine ⟨hg, ?_⟩
  refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
  by_contra hyK
  have hz := image_eq_zero_of_notMem_tsupport (f := χ) (fun h ↦ hyK (hχK h))
  exact hy (by simp only [g, compactWeylTest, hz, zero_mul])

/-- A jointly measurable collection of spatially compact symbols with eight
uniform spatial derivative bounds defines a bounded joint Weyl action. -/
theorem memLp_timeWeylShiftIntegral_of_uniform_spatial_jet
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D)
    {f : T → Space → Space → ℂ}
    (hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2))
    (hs : ∀ t ξ, ContDiff ℝ 8 (f t ξ))
    (hKf : ∀ t ξ, tsupport (f t ξ) ⊆ K)
    (hD₀ : ∀ t ξ j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D)
    {u : T × Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
    let a : T × Space × Space → ℂ := fun w ↦ 𝓕 (f w.1 w.2.2) w.2.1
    let C := ∫ z : Space, compactFourierDecayConstant 4 K * D * japaneseBracket z ^ (-8 : ℤ)
    MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ≤
        C * lpNorm u 2 (τ.prod volume) := by
  intro a C
  let M := compactFourierDecayConstant 4 K * D
  let W (z : Space) := M * japaneseBracket z ^ (-8 : ℤ)
  have hM : 0 ≤ M := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg hM (zpow_nonneg (japaneseBracket_pos z).le _)
  have hW : Integrable W := by
    refine (integrable_japaneseBracket_neg_four.const_mul M).mono'
      (continuous_const.mul
        (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
          (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hW₀ z)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hM
  have ha : Measurable a := by
    have h := measurable_spatialFourierSlices (T := T × Space) hf
    have he : Measurable (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    change Measurable ((spatialFourierSlices (fun w ↦ f w.1.1 w.1.2 w.2)) ∘
      (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
    exact h.comp he
  have haW (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ W z :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK
      (hs t ξ) (hKf t ξ) (hD₀ t ξ) z
  have h := memLp_timeWeylShiftIntegral (τ := τ) (ν := volume) (A := W) 0 0 ha hu
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa using haW t z ξ)
    (by simpa using hW) (C := ∫ z, W z ∂(volume : Measure Space))
    (integral_nonneg hW₀) (by simp)
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  simpa only [sub_self, spatialFourierWeight_zero] using h

/-- Compactly supported evaluated phase-space tests act uniformly on the
joint time–frequency energy space. The bound uses the actual spatial Fourier
density with Mathlib's Fourier convention. The direction and the bounded
low-frequency cutoff need only be measurable here, since only spatial jets
are used in this estimate. -/
theorem memLp_timeWeylShiftIntegral_compactWeylTest
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T]
    {τ : Measure T} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) :
    ∃ C ≥ 0, ∀ {p : T → P} {H N : T → ℝ} {d : Space → Space} {ρ : Space → ℂ},
      Measurable p → (∀ t, p t ∈ A) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) → Measurable d → (∀ ξ, ‖d ξ‖ ≤ 1) →
      Measurable ρ → (∀ ξ, ‖ρ ξ‖ ≤ 1) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      let a : T × Space × Space → ℂ := fun w ↦
        𝓕 (fun y ↦ ρ w.2.2 * compactWeylTest B χ Q (p w.1) (H w.1) (N w.1)
          (d w.2.2) y w.2.2) w.2.1
      MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
        lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ≤
          C * lpNorm u 2 (τ.prod volume) := by
  obtain ⟨D, hD, hjet⟩ :=
    exists_uniform_spatial_jet_compactWeylTest hA hK hc hEll hB hχ hχK hQ 8
  let M := compactFourierDecayConstant 4 K * D
  refine ⟨∫ z : Space, M * japaneseBracket z ^ (-8 : ℤ), integral_nonneg (fun z ↦
    mul_nonneg (mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD)
      (zpow_nonneg (japaneseBracket_pos z).le _)), ?_⟩
  intro p H N d ρ hp hpA hH hH₀ hN hN₀ hd hd₁ hρ hρ₁ u hu hu₂ a
  let f (t : T) (ξ y : Space) :=
    ρ ξ * compactWeylTest B χ Q (p t) (H t) (N t) (d ξ) y ξ
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := hχ.continuous.measurable
    have hQm := hQ.continuous.measurable
    have hbe : Continuous (fun w : (P × Space) × Space ↦ B w.1 w.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    unfold f compactWeylTest twoScaleCoordinates
    fun_prop
  have hlocal (t : T) (ξ : Space) := compactWeylTest_contDiff_support hK hB hχ hχK hQ
    (hH₀ t) (hN₀ t) (p := p t) (d := d ξ) (ξ := ξ)
    (fun y ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll (p t) (hpA t) y ξ))
  have hs (t : T) (ξ : Space) : ContDiff ℝ 8 (f t ξ) :=
    (contDiff_const.mul (hlocal t ξ).1).of_le (by simp)
  have hsf (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K :=
    tsupport_mul_subset_right.trans (hlocal t ξ).2
  have hj (t : T) (ξ : Space) (j : ℕ) (hj : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D := by
    let g := fun x ↦ compactWeylTest B χ Q (p t) (H t) (N t) (d ξ) x ξ
    have hfg : f t ξ = ρ ξ • g := rfl
    rw [hfg, iteratedFDeriv_const_smul_apply ((hlocal t ξ).1.contDiffAt.of_le (by simp)),
      norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ₁ ξ)).trans
      (hjet (p t) (hpA t) (H t) (hH₀ t) (N t) (hN₀ t) (d ξ) (hd₁ ξ) ξ j hj y)
  exact memLp_timeWeylShiftIntegral_of_uniform_spatial_jet hK hD hf hs hsf hj hu hu₂

private theorem weyl_compose_spatial_cutoff_integrand
    (a : Space → Space → ℂ) (b : Space → ℂ) (ξ z s : Space) :
    weylComposeAmplitude a (fun w _ ↦ b w) z s (ξ - (1 / 2 : ℝ) • (z + s)) =
      a z (ξ - (1 / 2 : ℝ) • z) * b s := by
  unfold weylComposeAmplitude
  rw [smul_add, sub_add_eq_sub_sub, sub_add_cancel]

private theorem spatial_cutoff_compose_weyl_integrand
    (a : Space → Space → ℂ) (b : Space → ℂ) (ξ z s : Space) :
    weylComposeAmplitude (fun w _ ↦ b w) a s z (ξ - (1 / 2 : ℝ) • (z + s)) =
      a z (ξ - (1 / 2 : ℝ) • z - s) * b s := by
  unfold weylComposeAmplitude
  change b s * a z (ξ - (1 / 2 : ℝ) • (z + s) - (1 / 2 : ℝ) • s) = _
  rw [smul_add, sub_add_eq_sub_sub, sub_sub, ← add_smul]
  norm_num [mul_comm]

/-- Commuting a Weyl action with a spatial cutoff costs one frequency derivative
of the Weyl symbol and one absolute shift moment of the cutoff. This is an
unweighted error estimate for an order-one action and uses the full Fourier
convolution representing the cutoff. -/
theorem memLp_weyl_spatial_cutoff_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : Space → Space → ℂ} {b u : Space → ℂ} {A B D C U : ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable b)
    (hu : Measurable u) (hu₂ : MemLp u 2 volume)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (haA : ∀ z x, ‖a z x‖ ≤ A * (1 + ‖z‖ + ‖x‖))
    (hbB : ∀ s, ‖b s‖ ≤ B) (huU : ∀ x, ‖u x‖ ≤ U)
    (haD : ∀ z x y, ‖a z x - a z y‖ ≤ D * ‖x - y‖)
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (hν : Integrable (fun z : Space ↦ 1 + ‖z‖) ν)
    (hC : D * B * (μ.real univ * ∫ s, ‖s‖ ∂ν) ≤ C) :
    let v := weylFourierOp μ a (weylFourierOp ν (fun s _ ↦ b s) u) -
      weylFourierOp ν (fun s _ ↦ b s) (weylFourierOp μ a u)
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤ C * lpNorm u 2 volume := by
  intro v
  let S (p : Space × Space) := p.1 + p.2
  let K (x : Space) (p : Space × Space) :=
    (a p.1 (x - (1 / 2 : ℝ) • p.1) - a p.1 (x - (1 / 2 : ℝ) • p.1 - p.2)) *
      b p.2 * u (x - S p)
  have hs : Measurable S := measurable_fst.add measurable_snd
  have hb' : Measurable (Function.uncurry (fun s (_ : Space) ↦ b s)) :=
    hb.comp measurable_fst
  have hKN : Measurable (Function.uncurry K) := by
    change Measurable (fun r : Space × (Space × Space) ↦
      (a r.2.1 (r.1 - (1 / 2 : ℝ) • r.2.1) -
        a r.2.1 (r.1 - (1 / 2 : ℝ) • r.2.1 - r.2.2)) * b r.2.2 * u (r.1 - S r.2))
    have h₁ : Measurable (fun r : Space × (Space × Space) ↦
        (r.2.1, r.1 - (1 / 2 : ℝ) • r.2.1)) := by fun_prop
    have h₂ : Measurable (fun r : Space × (Space × Space) ↦
        (r.2.1, r.1 - (1 / 2 : ℝ) • r.2.1 - r.2.2)) := by fun_prop
    exact (((ha.comp h₁).sub (ha.comp h₂)).mul
      (hb.comp measurable_snd.snd)).mul (hu.comp (measurable_fst.sub (hs.comp measurable_snd)))
  have hhalf : ∀ x s : Space, ‖x - (x - s)‖ = ‖s‖ := fun x s ↦ by rw [sub_sub_cancel]
  have hcross (x : Space) (p : Space × Space) :
      ‖K x p‖ ≤ (D * B * ‖p.2‖) * ‖u (x - S p)‖ := by
    simp only [K, norm_mul]
    have hh := haD p.1 (x - (1 / 2 : ℝ) • p.1) (x - (1 / 2 : ℝ) • p.1 - p.2)
    rw [hhalf] at hh
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hh (hbB p.2) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      (norm_nonneg _)
  have hν₁ : Integrable (fun s : Space ↦ ‖s‖) ν :=
    hν.mono' continuous_norm.aestronglyMeasurable (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact le_add_of_nonneg_left zero_le_one)
  have hdom : Integrable (fun p : Space × Space ↦ D * B * ‖p.2‖) (μ.prod ν) :=
    (hν₁.comp_snd μ).const_mul (D * B)
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift hs hKN
    (measurable_const.mul measurable_snd.norm) hdom
    (fun p ↦ mul_nonneg (mul_nonneg hD hB) (norm_nonneg p.2)) hu hu₂ hcross
  have ha' (z x : Space) : ‖a z x‖ ≤ A * (1 + ‖z‖ + ‖x‖) ^ (1 : ℕ) := by
    simpa only [pow_one] using haA z x
  have hb'' (s x : Space) : ‖b s‖ ≤ B * (1 + ‖s‖ + ‖x‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hbB s
  have hμ₁ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) μ := by
    simpa only [pow_one] using hμ
  have hν₁' : Integrable (fun s : Space ↦ (1 + ‖s‖) ^ (1 : ℕ)) ν := by
    simpa only [pow_one] using hν
  have hν₀ : Integrable (fun s : Space ↦ (1 + ‖s‖) ^ (0 : ℕ)) ν := by
    simpa only [pow_zero] using (integrable_const (μ := ν) (1 : ℝ))
  have heq : v = fun x ↦ ∫ p, K x p ∂(μ.prod ν) := by
    funext x
    have hi := integrable_weyl_compose_integrand ha hb' hu hA hB ha' hb'' huU hμ₁ hν₀ x
    have hj := integrable_weyl_compose_integrand hb' ha hu hB hA hb'' ha' huU hν₁' hμ₁ x
    simp only [v, Pi.sub_apply]
    rw [weyl_fourier_op_comp ha hb' hu hA hB ha' hb'' huU hμ₁ hν₀ x,
      weyl_fourier_op_comp hb' ha hu hB hA hb'' ha' huU hν₁' hμ₁ x]
    rw [← integral_prod_swap (μ := ν) (ν := μ)]
    have hj' : Integrable (fun z : Space × Space ↦
        weylComposeAmplitude (fun s _ ↦ b s) a z.swap.1 z.swap.2
          (x - (1 / 2 : ℝ) • (z.swap.1 + z.swap.2)) * u (x - (z.swap.1 + z.swap.2)))
        (μ.prod ν) := hj.swap
    rw [← integral_sub hi hj']
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Prod.swap, add_comm p.2 p.1,
      weyl_compose_spatial_cutoff_integrand, spatial_cutoff_compose_weyl_integrand, K, S,
      sub_mul]
  rw [heq]
  refine ⟨hm, hn.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  change (∫ p : Space × Space, (D * B) * ‖p.2‖ ∂(μ.prod ν)) ≤ C
  rw [integral_const_mul, integral_fun_snd, smul_eq_mul]
  exact hC

open scoped SchwartzMap

/-- The Fourier Weyl action of a spatial Schwartz cutoff is exactly the
Fourier transform of multiplication on a physical Schwartz test. -/
theorem weylFourierOp_fourier_spatial_cutoff (χ w : 𝓢(Space, ℂ)) (ξ : Space) :
    weylFourierOp volume (fun z _ ↦ 𝓕 (χ : Space → ℂ) z) (𝓕 (w : Space → ℂ)) ξ =
      𝓕 (fun y ↦ χ y * w y) ξ := by
  let u := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) (𝓕 w)
  have heq : (u : Space → ℂ) =
      complexConvolution (𝓕 (χ : Space → ℂ)) (𝓕 (w : Space → ℂ)) := by
    funext x
    rw [complexConvolution_eq, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) (𝓕 w) x
  have hinv : (𝓕⁻ (u : Space → ℂ)) = fun x ↦ χ x * w x := by
    rw [heq]
    funext x
    rw [fourierInv_complexConvolution_fourier_cutoff χ
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 w).integrable),
      ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  rw [← hinv, ← SchwartzMap.fourierInv_coe u, ← SchwartzMap.fourier_coe (𝓕⁻ u), fourier_fourierInv_eq,
    heq, complexConvolution_eq]
  rfl

/-- If the spatial cutoff is one on the physical input's support, applying
its complement to the order-one Weyl output costs only the input's
unweighted energy norm. The cutoff operates by convolution with its actual
spatial Fourier transform. -/
theorem memLp_weyl_output_sub_spatial_cutoff
    {μ : Measure Space} [IsFiniteMeasure μ]
    {a : Space → Space → ℂ} {A D : ℝ}
    (ha : Measurable (Function.uncurry a)) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (haA : ∀ z x, ‖a z x‖ ≤ A * (1 + ‖z‖ + ‖x‖))
    (haD : ∀ z x y, ‖a z x - a z y‖ ≤ D * ‖x - y‖)
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (χ w : 𝓢(Space, ℂ)) (hχ : ∀ y, χ y * w y = w y) :
    let u := 𝓕 (w : Space → ℂ)
    let v := weylFourierOp μ a u
    let E := v - weylFourierOp volume (fun z _ ↦ 𝓕 (χ : Space → ℂ) z) v
    MemLp E 2 volume ∧
      lpNorm E 2 volume ≤
        D * (μ.real univ * ∫ z, ‖z‖ * ‖𝓕 (χ : Space → ℂ) z‖) * lpNorm u 2 volume := by
  intro u v E
  let q : Space → ℂ := 𝓕 (χ : Space → ℂ)
  let b (s : Space) := q s / (‖q s‖ : ℂ)
  let ν := (volume : Measure Space).withDensity (fun s ↦ ENNReal.ofReal ‖q s‖)
  have hq : Measurable q := by
    change Measurable (𝓕 (χ : Space → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hqi : Integrable q := by
    change Integrable (𝓕 (χ : Space → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).integrable
  have hνf : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hqi.norm.hasFiniteIntegral
  have hq₁ : Integrable (fun s : Space ↦ ‖s‖ * ‖q s‖) := by
    change Integrable (fun s : Space ↦ ‖s‖ * ‖𝓕 (χ : Space → ℂ) s‖) volume
    rw [← SchwartzMap.fourier_coe]
    have hp : Integrable (fun z : Space ↦ ‖z‖ ^ (1 : ℕ) * ‖(𝓕 χ) z‖)
        (volume : Measure Space) := (𝓕 χ).integrable_pow_mul volume 1
    simpa only [pow_one] using hp
  have hν : Integrable (fun s : Space ↦ 1 + ‖s‖) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hq.norm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    refine (hqi.norm.add hq₁).congr (.of_forall fun s ↦ ?_)
    change ‖q s‖ + ‖s‖ * ‖q s‖ = (ENNReal.ofReal ‖q s‖).toReal • (1 + ‖s‖)
    rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
    ring
  have hb : Measurable b := hq.div (Complex.continuous_ofReal.measurable.comp hq.norm)
  have hb₁ (s : Space) : ‖b s‖ ≤ 1 := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hs : ‖q s‖ = 0
    · simp [hs]
    · rw [div_self hs]
  have hconvolution (g : Space → ℂ) :
      weylFourierOp ν (fun z _ ↦ b z) g = weylFourierOp volume (fun z _ ↦ q z) g := by
    funext x
    simp only [weylFourierOp, ν]
    rw [integral_withDensity_eq_integral_toReal_smul hq.norm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae (.of_forall fun s ↦ ?_)
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Complex.real_smul, ← mul_assoc]
    by_cases hs : q s = 0
    · simp [b, hs]
    · have hn : (‖q s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)
      change (‖q s‖ : ℂ) * (q s / (‖q s‖ : ℂ)) * g (x - s) = _
      rw [← mul_div_assoc, mul_comm (‖q s‖ : ℂ), mul_div_cancel_right₀ _ hn]
  have hcut : weylFourierOp ν (fun z _ ↦ b z) u = u := by
    rw [hconvolution]
    funext x
    rw [show weylFourierOp volume (fun z _ ↦ q z) u x =
      𝓕 (fun y ↦ χ y * w y) x from weylFourierOp_fourier_spatial_cutoff χ w x]
    rw [funext hχ]
  have hu : Measurable u := by
    change Measurable (𝓕 (w : Space → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 w).continuous.measurable
  have hu₂ : MemLp u 2 volume := by
    change MemLp (𝓕 (w : Space → ℂ)) 2 volume
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 w).memLp 2 (by norm_num) volume
  have huU (x : Space) : ‖u x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 w) := by
    change ‖𝓕 (w : Space → ℂ) x‖ ≤ _
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.norm_le_seminorm ℝ (𝓕 w) x
  have hmoment : (∫ s, ‖s‖ ∂ν) = ∫ s, ‖s‖ * ‖q s‖ := by
    rw [integral_withDensity_eq_integral_toReal_smul hq.norm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun s ↦ by
      change (ENNReal.ofReal ‖q s‖).toReal • ‖s‖ = ‖s‖ * ‖q s‖
      rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm])
  have h := memLp_weyl_spatial_cutoff_commutator (μ := μ) (ν := ν)
    ha hb hu hu₂ hA zero_le_one hD haA hb₁ huU haD hμ hν
    (C := D * (μ.real univ * ∫ z, ‖z‖ * ‖q z‖)) (by rw [mul_one, hmoment])
  simpa only [hcut, hconvolution, E, v, q] using h

/-- Spatial localization of the order-one Weyl output holds in joint
time–frequency energy. The cutoff may equal one on any fixed closed
spatial support of the input, and the error vanishes when the unweighted
input tends to zero. -/
theorem memLp_timeWeyl_output_sub_spatial_cutoff
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [IsFiniteMeasure μ]
    {a : ℝ × Space × Space → ℂ} {A D : ℝ}
    (ha : Measurable a) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (haA : ∀ t z x, ‖a (t, z, x)‖ ≤ A * (1 + ‖z‖ + ‖x‖))
    (haD : ∀ t z x y, ‖a (t, z, x) - a (t, z, y)‖ ≤ D * ‖x - y‖)
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (χ : 𝓢(Space, ℂ)) (w : ℝ → 𝓢(Space, ℂ))
    (hχ : ∀ t y, χ y * w t y = w t y)
    (hw : Measurable (fun p : ℝ × Space ↦ w p.1 p.2))
    (hu₂ : MemLp (spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)) 2 (τ.prod volume)) :
    let u := spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)
    let v := timeWeylShiftIntegral μ a u
    let E := v - timeWeylShiftIntegral volume (fun p ↦ 𝓕 (χ : Space → ℂ) p.2.1) v
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤
        D * (μ.real univ * ∫ z, ‖z‖ * ‖𝓕 (χ : Space → ℂ) z‖) * lpNorm u 2 (τ.prod volume) := by
  intro u v E
  have hu : Measurable u := measurable_spatialFourierSlices hw
  have hv : Measurable v := measurable_timeWeylShiftIntegral ha hu
  have hq : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hEm : Measurable E :=
    hv.sub (measurable_timeWeylShiftIntegral (hq.comp measurable_snd.fst) hv)
  refine memLp_adjoint_commutator_of_slices
    (mul_nonneg hD (mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ by positivity))))
    hu hEm hu₂ (.of_forall fun t _ ↦ ?_)
  have ht : Measurable (Function.uncurry (fun z x ↦ a (t, z, x))) :=
    ha.comp (measurable_const.prodMk measurable_id)
  exact memLp_weyl_output_sub_spatial_cutoff ht hA hD (haA t) (haD t) hμ χ (w t) (hχ t)

/-- The spatial localization estimate also applies directly to an integrable
Fourier shift envelope. The original shift measure can be spatial volume
plus the exterior atom. -/
theorem memLp_timeWeyl_output_sub_spatial_cutoff_of_shift_envelope
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a : ℝ × Space × Space → ℂ} {W : Space → ℝ} {A D : ℝ}
    (ha : Measurable a) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hW : Integrable (fun z ↦ W z * (1 + ‖z‖)) σ)
    (haA : ∀ t z x, ‖a (t, z, x)‖ ≤ W z * (A * (1 + ‖z‖ + ‖x‖)))
    (haD : ∀ t z x y, ‖a (t, z, x) - a (t, z, y)‖ ≤ W z * (D * ‖x - y‖))
    (χ : 𝓢(Space, ℂ)) (w : ℝ → 𝓢(Space, ℂ))
    (hχ : ∀ t y, χ y * w t y = w t y)
    (hw : Measurable (fun p : ℝ × Space ↦ w p.1 p.2))
    (hu₂ : MemLp (spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)) 2 (τ.prod volume)) :
    let u := spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)
    let v := timeWeylShiftIntegral σ a u
    let E := v - timeWeylShiftIntegral volume (fun p ↦ 𝓕 (χ : Space → ℂ) p.2.1) v
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤
        D * ((∫ z, W z ∂σ) * ∫ z, ‖z‖ * ‖𝓕 (χ : Space → ℂ) z‖) * lpNorm u 2 (τ.prod volume) := by
  intro u v E
  let μ := σ.withDensity (fun z ↦ ENNReal.ofReal (W z))
  let b (p : ℝ × Space × Space) := a p / (W p.2.1 : ℂ)
  have hWi : Integrable W σ := hW.mono' hWm.aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hW₀ z)]
      exact le_mul_of_one_le_right (hW₀ z) (le_add_of_nonneg_right (norm_nonneg _)))
  have hμf : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ := by
    apply (integrable_withDensity_iff_integrable_smul' hWm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    exact hW.congr (.of_forall fun z ↦ by
      change _ = (ENNReal.ofReal (W z)).toReal • (1 + ‖z‖)
      rw [ENNReal.toReal_ofReal (hW₀ z), smul_eq_mul])
  have hb : Measurable b := ha.div (Complex.continuous_ofReal.measurable.comp
    (hWm.comp measurable_snd.fst))
  have hbA (t : ℝ) (z x : Space) : ‖b (t, z, x)‖ ≤ A * (1 + ‖z‖ + ‖x‖) := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_of_nonneg (hW₀ z)]
    rcases eq_or_lt_of_le (hW₀ z) with hz | hz
    · rw [← hz, div_zero]
      exact mul_nonneg hA (by positivity)
    · exact (div_le_iff₀ hz).2 ((haA t z x).trans_eq (mul_comm _ _))
  have hbD (t : ℝ) (z x y : Space) : ‖b (t, z, x) - b (t, z, y)‖ ≤ D * ‖x - y‖ := by
    simp only [b, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (hW₀ z)]
    rcases eq_or_lt_of_le (hW₀ z) with hz | hz
    · rw [← hz, div_zero]
      exact mul_nonneg hD (norm_nonneg _)
    · exact (div_le_iff₀ hz).2 ((haD t z x y).trans_eq (mul_comm _ _))
  have hact : timeWeylShiftIntegral μ b u = v := by
    funext x
    simp only [v, timeWeylShiftIntegral, weylShiftIntegral, μ]
    rw [integral_withDensity_eq_integral_toReal_smul hWm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae (.of_forall fun z ↦ ?_)
    rw [ENNReal.toReal_ofReal (hW₀ z), Complex.real_smul, ← mul_assoc]
    change (W z : ℂ) * (a (x.1, z, x.2 - (1 / 2 : ℝ) • z) / (W z : ℂ)) * u (x.1, x.2 - z) = _
    rcases eq_or_lt_of_le (hW₀ z) with hz | hz
    · have hzero (ξ : Space) : a (x.1, z, ξ) = 0 := by
        apply norm_eq_zero.mp
        have h := haA x.1 z ξ
        rw [← hz, zero_mul] at h
        exact le_antisymm h (norm_nonneg _)
      simp only [hzero, zero_div, mul_zero, zero_mul]
    · rw [← mul_div_assoc, mul_comm (W z : ℂ),
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  have hmass : μ.real univ = ∫ z, W z ∂σ := calc
    μ.real univ = ∫ _ : Space, (1 : ℝ) ∂μ := by rw [integral_const, smul_eq_mul, mul_one]
    _ = _ := by
      change (∫ _ : Space, (1 : ℝ) ∂(σ.withDensity (fun z ↦ ENNReal.ofReal (W z)))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hWm.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun z ↦ by
        change (ENNReal.ofReal (W z)).toReal • (1 : ℝ) = _
        rw [ENNReal.toReal_ofReal (hW₀ z), smul_eq_mul, mul_one])
  have h := memLp_timeWeyl_output_sub_spatial_cutoff
    hb hA hD hbA hbD hμ χ w hχ hw hu₂
  simpa only [hact, hmass, E, u] using h

/-- The Fourier action of the spatial complement tends strongly to zero
on order-one Weyl outputs of inputs with vanishing unweighted energy. -/
theorem tendsto_lpNorm_timeWeyl_output_sub_spatial_cutoff
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [IsFiniteMeasure μ]
    {a : ℕ → ℝ × Space × Space → ℂ} {A D : ℝ}
    (ha : ∀ i, Measurable (a i)) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (haA : ∀ i t z x, ‖a i (t, z, x)‖ ≤ A * (1 + ‖z‖ + ‖x‖))
    (haD : ∀ i t z x y, ‖a i (t, z, x) - a i (t, z, y)‖ ≤ D * ‖x - y‖)
    (hμ : Integrable (fun z : Space ↦ 1 + ‖z‖) μ)
    (χ : 𝓢(Space, ℂ)) (w : ℕ → ℝ → 𝓢(Space, ℂ))
    (hχ : ∀ i t y, χ y * w i t y = w i t y)
    (hw : ∀ i, Measurable (fun p : ℝ × Space ↦ w i p.1 p.2)) :
    let u := fun i ↦ spatialFourierSlices (fun p : ℝ × Space ↦ w i p.1 p.2)
    let v := fun i ↦ timeWeylShiftIntegral μ (a i) (u i)
    (∀ i, MemLp (u i) 2 (τ.prod volume)) →
    Tendsto (fun i ↦ lpNorm (u i) 2 (τ.prod volume)) atTop (𝓝 0) →
    Tendsto (fun i ↦ lpNorm
      (v i - timeWeylShiftIntegral volume (fun p ↦ 𝓕 (χ : Space → ℂ) p.2.1) (v i))
      2 (τ.prod volume)) atTop (𝓝 0) := by
  intro u v hu hzero
  apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (fun i ↦ (memLp_timeWeyl_output_sub_spatial_cutoff (ha i) hA hD
      (haA i) (haD i) hμ χ (w i) (hχ i) (hw i) (hu i)).2)
  simpa only [mul_zero] using tendsto_const_nhds.mul hzero

/-- The two-face probes vanish identically after compactified evaluation
and Fourier quantization, once the logarithmic scale diverges uniformly. -/
theorem eventually_timeWeylShiftIntegral_twoScaleCutoffProduct_eq_zero
    {ι T : Type*} {F : Filter ι}
    {B : ι → T × Space → Space →L[ℝ] Space}
    {H N : ι → T → ℝ} (hH : ∀ i t, 0 ≤ H i t)
    (hN : ∀ R : ℝ, ∀ᶠ i in F, ∀ t, R ≤ N i t)
    (χ ρ : Space → ℂ) (u : ι → T × Space → ℂ) (n : ℕ) :
    ∀ᶠ i in F, timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (fun y ↦ ρ w.2.2 * compactWeylTest
        (B i) χ (fun q ↦ (twoScaleCutoffProduct n q.2.2.2 : ℂ))
        w.1 (H i w.1) (N i w.1) 0 y w.2.2) w.2.1) (u i) = 0 := by
  let k (i : ι) (w : T × Space × Space) :=
    H i w.1 * Real.sqrt (1 + ⟪w.2.2, B i (w.1, w.2.1) w.2.2⟫_ℝ)
  have hk (i : ι) (w : T × Space × Space) : 0 ≤ k i w :=
    mul_nonneg (hH i w.1) (Real.sqrt_nonneg _)
  have hN' : ∀ R : ℝ, ∀ᶠ i in F, ∀ w : T × Space × Space, R ≤ N i w.1 :=
    fun R ↦ (hN R).mono fun _ hi w ↦ hi w.1
  filter_upwards [eventually_twoScaleCutoffProduct_eq_zero hk hN' n] with i hi
  have hz (t : T) (ξ : Space) : (fun y ↦ ρ ξ * compactWeylTest
        (B i) χ (fun q ↦ (twoScaleCutoffProduct n q.2.2.2 : ℂ))
        t (H i t) (N i t) 0 y ξ) = 0 := by
    funext y
    have hy := hi (t, y, ξ)
    simp only [compactWeylTest, k] at hy ⊢
    rw [hy, Complex.ofReal_zero, mul_zero, mul_zero, Pi.zero_apply]
  funext w
  simp only [timeWeylShiftIntegral, weylShiftIntegral, hz, Real.fourier_eq',
    Pi.zero_apply, smul_zero, integral_zero, zero_mul]

/-- Any finite measure representing the limiting evaluated Weyl pairings on
the face probes is concentrated on the two closed faces, including their
common endpoint. -/
theorem ae_two_scale_faces_of_compactWeylTest_limits
    {ι T X : Type*} {F : Filter ι} [NeBot F] [MeasurableSpace T] [MeasurableSpace X]
    {τ : Measure T} {μ : Measure X} [IsFiniteMeasure μ] {q : X → ℝ × ℝ}
    {B : ι → T × Space → Space →L[ℝ] Space}
    {H N : ι → T → ℝ} (hH : ∀ i t, 0 ≤ H i t)
    (hN : ∀ R : ℝ, ∀ᶠ i in F, ∀ t, R ≤ N i t)
    (χ ρ : Space → ℂ) (u : ι → T × Space → ℂ)
    (hq : Measurable q) (hbox : ∀ᵐ x ∂μ, q x ∈ Icc 0 1 ×ˢ Icc 0 1)
    (hlim : ∀ n, Tendsto (fun i ↦ (∫ p, star (u i p) * timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (fun y ↦ ρ w.2.2 * compactWeylTest
        (B i) χ (fun r ↦ (twoScaleCutoffProduct n r.2.2.2 : ℂ))
        w.1 (H i w.1) (N i w.1) 0 y w.2.2) w.2.1) (u i) p ∂(τ.prod volume)).re)
      F (𝓝 (∫ x, twoScaleCutoffProduct n (q x) ∂μ))) :
    ∀ᵐ x ∂μ, (q x).2 = 0 ∨ (q x).1 = 1 := by
  apply ae_two_scale_faces_of_integral_cutoffs_eq_zero hq hbox
  intro n
  refine tendsto_nhds_unique_of_eventuallyEq (hlim n) tendsto_const_nhds
    ((eventually_timeWeylShiftIntegral_twoScaleCutoffProduct_eq_zero (B := B) hH hN χ ρ u n).mono ?_)
  intro i hi
  simp only [hi, Pi.zero_apply, mul_zero, integral_zero, Complex.zero_re]

end NLW
