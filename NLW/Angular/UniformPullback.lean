module

public import NLW.Angular.HigherPatching
public import NLW.Angular.RotationJets

import NLW.Angular.HigherSourceRegularity
import NLW.Angular.SourceTime
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform spatial jets of cutoff spherical backgrounds

The cutoff at physical radii `5D` and `6D` is a dilation of one fixed bump.
Using the physical sphere radius as the rotation scale yields a uniform
chart estimate at every spatial order.
-/

public section

open Filter Metric Set
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

private def pullbackPlanarEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (PiLp.continuousLinearEquiv 2 ℝ _).symm

private theorem pullbackPlanarEquiv_apply (y : ℝ × ℝ) :
    pullbackPlanarEquiv y = !₂[y.1, y.2] := by
  ext i
  fin_cases i <;> rfl

/-- The inward planar bump with physical radii five and six times `D`. -/
@[expose] def inwardPlanarCutoffFiveSix {D : ℝ} (hD : 0 < D) (y : ℝ × ℝ) : ℝ :=
  inwardPlanarBump (B := 5 * D) (C := 6 * D) (by positivity) (by linarith) !₂[y.1, y.2]

private theorem inwardPlanarCutoffFiveSix_eq (D : ℝ) (hD : 0 < D) (y : ℝ × ℝ) :
    inwardPlanarCutoffFiveSix hD y =
      inwardPlanarBump (B := 5 * D) (C := 6 * D) (by positivity) (by linarith)
        (pullbackPlanarEquiv y) := by
  rw [pullbackPlanarEquiv_apply]
  rfl

/-- The physical cutoff is one throughout the closed inner disk. -/
theorem inwardPlanarCutoffFiveSix_eq_one {D : ℝ} (hD : 0 < D) {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 5 * D) : inwardPlanarCutoffFiveSix hD y = 1 :=
  (inwardPlanarBump _ _).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, inwardPlanarBump, frameChartPlanarNorm] using hy)

/-- The physical cutoff is zero from the outer radius onward. -/
theorem inwardPlanarCutoffFiveSix_eq_zero {D : ℝ} (hD : 0 < D) {y : ℝ × ℝ}
    (hy : 6 * D ≤ frameChartPlanarNorm y) : inwardPlanarCutoffFiveSix hD y = 0 :=
  (inwardPlanarBump _ _).zero_of_le_dist (by simpa only [dist_zero_right, inwardPlanarBump, frameChartPlanarNorm] using hy)

/-- Each cutoff is the dilation of the same bump on the fixed planar disk. -/
theorem inwardPlanarCutoffFiveSix_eq_dilate {D : ℝ} (hD : 0 < D) (y : ℝ × ℝ) :
    inwardPlanarCutoffFiveSix hD y =
      inwardPlanarCutoffFiveSix (D := 1) zero_lt_one (D⁻¹ • y) := by
  rw [inwardPlanarCutoffFiveSix_eq, inwardPlanarCutoffFiveSix_eq, map_smul]
  rw [ContDiffBump.apply, ContDiffBump.apply]
  simp only [inwardPlanarBump, mul_one, sub_zero, smul_smul, mul_inv]
  rw [show (6 * D) / (5 * D) = (6 : ℝ) / 5 by field_simp]

/-- The planar cutoff is smooth on the entire plane. -/
theorem contDiff_inwardPlanarCutoffFiveSix {D : ℝ} (hD : 0 < D) :
    ContDiff ℝ ∞ (inwardPlanarCutoffFiveSix hD) := by
  let b := inwardPlanarBump (B := 5 * D) (C := 6 * D) (by positivity) (by linarith)
  have he : inwardPlanarCutoffFiveSix hD = b ∘ pullbackPlanarEquiv :=
    funext (inwardPlanarCutoffFiveSix_eq D hD)
  rw [he]
  exact b.contDiff.comp pullbackPlanarEquiv.contDiff

private theorem continuous_pullbackPlanarNorm : Continuous frameChartPlanarNorm := by
  have he : frameChartPlanarNorm = fun y ↦ ‖pullbackPlanarEquiv y‖ :=
    funext (fun y ↦ congrArg norm (pullbackPlanarEquiv_apply y).symm)
  rw [he]
  exact pullbackPlanarEquiv.continuous.norm

private theorem isOpen_pullbackFrameChartDisk (J : ℝ) : IsOpen (frameChartDisk J) :=
  isOpen_lt continuous_pullbackPlanarNorm continuous_const

private theorem contDiff_inwardPlanarCutoffFiveSix_mul {D J : ℝ}
    (hD : 0 < D) (hDJ : 6 * D < J) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (frameChartDisk J)) :
    ContDiff ℝ ∞ (fun z ↦ inwardPlanarCutoffFiveSix hD z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ frameChartDisk J
  · exact (contDiff_inwardPlanarCutoffFiveSix hD).contDiffAt.mul
      (hf.contDiffAt ((isOpen_pullbackFrameChartDisk J).mem_nhds hz))
  · have hz' : 6 * D < frameChartPlanarNorm z := hDJ.trans_le (le_of_not_gt hz)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_pullbackPlanarNorm).mem_nhds hz']
      with w hw
    rw [inwardPlanarCutoffFiveSix_eq_zero hD (show 6 * D < frameChartPlanarNorm w from hw).le,
      zero_mul]

private theorem iteratedFDeriv_inwardPlanarCutoffFiveSix_mul_eq_zero {D J : ℝ}
    (hD : 0 < D) (hDJ : 6 * D < J) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (frameChartDisk J)) (n : ℕ) {y : ℝ × ℝ}
    (hy : 6 * D ≤ frameChartPlanarNorm y) :
    iteratedFDeriv ℝ n (fun z ↦ inwardPlanarCutoffFiveSix hD z * f z) y = 0 := by
  let g := fun z ↦ inwardPlanarCutoffFiveSix hD z * f z
  let exterior := {z | 6 * D < frameChartPlanarNorm z}
  have hopen : IsOpen exterior := isOpen_lt continuous_const continuous_pullbackPlanarNorm
  have hloc {z : ℝ × ℝ} (hz : z ∈ exterior) : g =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    change inwardPlanarCutoffFiveSix hD w * f w = 0
    rw [inwardPlanarCutoffFiveSix_eq_zero hD (show 6 * D < frameChartPlanarNorm w from hw).le,
      zero_mul]
  have hg : ContDiff ℝ ∞ g := contDiff_inwardPlanarCutoffFiveSix_mul hD hDJ hf
  have hclosure : y ∈ closure exterior := by
    have hext : exterior =
        pullbackPlanarEquiv.toHomeomorph ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (6 * D))ᶜ := by
      ext z
      simp only [exterior, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_closedBall,
        dist_zero_right, not_le]
      change _ ↔ 6 * D < ‖pullbackPlanarEquiv z‖
      rw [pullbackPlanarEquiv_apply]
    rw [hext, ← Homeomorph.preimage_closure, closure_compl, interior_closedBall _ (by positivity)]
    simpa only [mem_preimage, mem_compl_iff, mem_ball, dist_zero_right,
      ContinuousLinearEquiv.coe_toHomeomorph, pullbackPlanarEquiv_apply, not_lt] using hy
  apply closure_minimal _ (isClosed_eq (hg.continuous_iteratedFDeriv (by simp)) continuous_const)
    hclosure
  intro z hz
  change iteratedFDeriv ℝ n g z = 0
  rw [((hloc hz).iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]

/-- The cutoff's spatial derivatives have the physical dilation factor `D⁻¹ ^ n`. -/
theorem exists_norm_iteratedFDeriv_inwardPlanarCutoffFiveSix_le (n : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {D : ℝ} (hD : 0 < D) (y : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (inwardPlanarCutoffFiveSix hD) y‖ ≤ A * (D⁻¹) ^ n := by
  let b := inwardPlanarCutoffFiveSix (D := 1) zero_lt_one
  let K := pullbackPlanarEquiv.toHomeomorph ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6
  have hK : IsCompact K :=
    pullbackPlanarEquiv.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := hK.bddAbove_image
    (((contDiff_inwardPlanarCutoffFiveSix zero_lt_one).continuous_iteratedFDeriv
      (m := n) (by simp)).norm.continuousOn)
  have hb (z : ℝ × ℝ) : ‖iteratedFDeriv ℝ n b z‖ ≤ max 0 A := by
    by_cases hz : z ∈ K
    · exact (hA (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    · have hz' : 6 ≤ frameChartPlanarNorm z := by
        apply le_of_lt
        simpa only [K, mem_preimage, mem_closedBall, dist_zero_right,
          ContinuousLinearEquiv.coe_toHomeomorph, pullbackPlanarEquiv_apply, not_le] using hz
      have hzero := iteratedFDeriv_inwardPlanarCutoffFiveSix_mul_eq_zero
        (J := 7) zero_lt_one (by norm_num) (f := fun _ ↦ 1) contDiffOn_const n
        (by simpa only [mul_one] using hz')
      rw [show iteratedFDeriv ℝ n b z = 0 by simpa only [b, mul_one] using hzero, norm_zero]
      exact le_max_left _ _
  refine ⟨max 0 A, le_max_left _ _, ?_⟩
  intro D hD y
  rw [show inwardPlanarCutoffFiveSix hD = fun z ↦ b (D⁻¹ • z) from
    funext (inwardPlanarCutoffFiveSix_eq_dilate hD)]
  rw [iteratedFDeriv_comp_const_smul D⁻¹
    ((contDiff_inwardPlanarCutoffFiveSix zero_lt_one).of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (inv_nonneg.mpr hD.le) _)

/-- The real spherical background in a physical chart, multiplied by the inward cutoff. -/
@[expose] def inwardSpherePullbackFiveSix (p : UnitSphere) (J : ℝ) {D : ℝ}
    (hD : 0 < D) (u : UnitSphere → ℝ) (y : ℝ × ℝ) : ℝ :=
  inwardPlanarCutoffFiveSix hD y * u (sphereNormalize (frameChart p J y))

private theorem contDiffOn_spherePullback (p : UnitSphere) {J : ℝ} (hJ : 0 < J)
    {u : UnitSphere → ℝ} {G : Space → ℝ} (hG : ContDiff ℝ ∞ G)
    (he : ∀ x : UnitSphere, G x = u x) :
    ContDiffOn ℝ ∞ (fun y ↦ u (sphereNormalize (frameChart p J y))) (frameChartDisk J) := by
  intro y hy
  have hn : frameChart p J y ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_frameChart p hy.le).trans_ne hJ.ne')
  simp_rw [← he]
  exact ((contDiffAt_comp_sphereNormalize hG hn).comp y
    (contDiffAt_frameChart p hy)).contDiffWithinAt

/-- Every spatial jet of the cutoff background vanishes from the outer radius onward,
including on the boundary circle. -/
theorem iteratedFDeriv_inwardSpherePullbackFiveSix_eq_zero (n : ℕ)
    (p : UnitSphere) {J D : ℝ} (hD : 0 < D) (hDJ : 6 * D < J)
    {u : UnitSphere → ℝ} {G : Space → ℝ} (hG : ContDiff ℝ ∞ G)
    (he : ∀ x : UnitSphere, G x = u x) {y : ℝ × ℝ}
    (hy : 6 * D ≤ frameChartPlanarNorm y) :
    iteratedFDeriv ℝ n (inwardSpherePullbackFiveSix p J hD u) y = 0 :=
  iteratedFDeriv_inwardPlanarCutoffFiveSix_mul_eq_zero hD hDJ
    (contDiffOn_spherePullback p ((by positivity : 0 < 6 * D).trans hDJ) hG he) n hy

/-- The order-`n` spatial jet of the cutoff background is bounded by any
upper bound for the scaled rotation words of lengths up to `n` at the
lifted point. The constant depends only on `n`. At and beyond the outer
radius the spatial jet is zero. -/
theorem exists_norm_iteratedFDeriv_inwardSpherePullbackFiveSix_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J D : ℝ} (hD : 1 ≤ D), 12 * D ≤ J →
      ∀ {u : UnitSphere → ℝ} {G : Space → ℝ}, ContDiff ℝ ∞ G →
        (∀ x : UnitSphere, G x = u x) → ∀ (y : ℝ × ℝ) {M : ℝ}, 0 ≤ M →
        (frameChartPlanarNorm y < 6 * D →
          ∀ w : List (Fin 3 × Fin 3), w.length ≤ n →
            |scaledSphereWord J w u (sphereNormalize (frameChart p J y))| ≤ M) →
        ‖iteratedFDeriv ℝ n (inwardSpherePullbackFiveSix p J (zero_lt_one.trans_le hD) u) y‖ ≤
          C * M := by
  choose A hA hcut using exists_norm_iteratedFDeriv_inwardPlanarCutoffFiveSix_le
  choose B hB hchart using exists_norm_iteratedFDeriv_sphere_frameChart_le
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ by positivity [hA i, hB (n - i)])
  refine ⟨C, hC, ?_⟩
  intro p J D hD hDJ u G hG he y M hM hwords
  have hD₀ := zero_lt_one.trans_le hD
  have hJ₁ : 1 ≤ J := by linarith
  have hJ := zero_lt_one.trans_le hJ₁
  have hDJ' : 6 * D < J := by linarith
  by_cases hy : frameChartPlanarNorm y < 6 * D
  · have hy' : y ∈ frameChartDisk J := hy.trans hDJ'
    have hyhalf : frameChartPlanarNorm y ≤ J / 2 := by linarith
    have hopen := isOpen_pullbackFrameChartDisk J
    have hf := contDiffOn_spherePullback p hJ hG he
    rw [← iteratedFDerivWithin_of_isOpen n hopen hy']
    refine (norm_iteratedFDerivWithin_mul_le
      (contDiff_inwardPlanarCutoffFiveSix hD₀).contDiffOn hf hopen.uniqueDiffOn hy'
      (by simp)).trans ?_
    simp_rw [iteratedFDerivWithin_of_isOpen _ hopen hy']
    rw [show C * M = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) * M by
      dsimp only [C]
      rw [Finset.sum_mul]]
    apply Finset.sum_le_sum
    intro i _
    have ha : ‖iteratedFDeriv ℝ i (inwardPlanarCutoffFiveSix hD₀) y‖ ≤ A i :=
      (hcut i hD₀ y).trans (mul_le_of_le_one_right (hA i)
        (pow_le_one₀ (inv_nonneg.mpr hD₀.le) (inv_le_one_of_one_le₀ hD)))
    have hb := hchart (n - i) p hJ hJ₁ hG he y hyhalf hM
      (fun w hw ↦ hwords hy w (hw.trans (Nat.sub_le _ _)))
    rw [div_self hJ.ne', one_pow, mul_one] at hb
    calc
      _ ≤ ((n.choose i : ℝ) * A i) * (B (n - i) * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))
      _ = _ := by rw [mul_assoc ((n.choose i : ℝ) * A i)]
  · rw [iteratedFDeriv_inwardSpherePullbackFiveSix_eq_zero n p hD₀ hDJ' hG he (le_of_not_gt hy),
      norm_zero]
    exact mul_nonneg hC hM

/-- The pointwise supremum of the absolute scaled rotation words through order `n`. -/
@[expose] def scaledSphereWordSup (J : ℝ) (n : ℕ) (u : UnitSphere → ℝ) (x : UnitSphere) : ℝ :=
  sSup ((fun w ↦ |scaledSphereWord J w u x|) ''
    {w : List (Fin 3 × Fin 3) | w.length ≤ n})

/-- Each word through order `n` is bounded by the finite pointwise supremum. -/
theorem abs_scaledSphereWord_le_scaledSphereWordSup (J : ℝ) (n : ℕ)
    (u : UnitSphere → ℝ) (x : UnitSphere) {w : List (Fin 3 × Fin 3)} (hw : w.length ≤ n) :
    |scaledSphereWord J w u x| ≤ scaledSphereWordSup J n u x := by
  unfold scaledSphereWordSup
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  apply Set.Finite.bddAbove
  apply Set.Finite.image
  let words := fun q : Σ k : Fin (n + 1), Fin k.val → Fin 3 × Fin 3 ↦ List.ofFn q.2
  refine (Set.finite_range words).subset ?_
  intro v hv
  exact ⟨⟨⟨v.length, Nat.lt_succ_of_le hv⟩, v.get⟩, List.ofFn_get v⟩

/-- The pointwise rotation supremum is nonnegative, as it includes the empty word. -/
theorem scaledSphereWordSup_nonneg (J : ℝ) (n : ℕ) (u : UnitSphere → ℝ) (x : UnitSphere) :
    0 ≤ scaledSphereWordSup J n u x :=
  (abs_nonneg _).trans (abs_scaledSphereWord_le_scaledSphereWordSup J n u x (w := [])
    (Nat.zero_le n))

/-- The spatial cutoff estimate with the finite pointwise rotation supremum on
the right. A supremum over the sphere therefore also bounds the jets in every
chart with the same constant. -/
theorem exists_norm_iteratedFDeriv_inwardSpherePullbackFiveSix_le_wordSup (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J D : ℝ} (hD : 1 ≤ D), 12 * D ≤ J →
      ∀ {u : UnitSphere → ℝ} {G : Space → ℝ}, ContDiff ℝ ∞ G →
        (∀ x : UnitSphere, G x = u x) → ∀ y : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (inwardSpherePullbackFiveSix p J (zero_lt_one.trans_le hD) u) y‖ ≤
          C * scaledSphereWordSup J n u (sphereNormalize (frameChart p J y)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_inwardSpherePullbackFiveSix_le n
  exact ⟨C, hC, fun p J D hD hDJ u G hG he y ↦
    hbound p hD hDJ hG he y (scaledSphereWordSup_nonneg J n u _)
      (fun _ _ hw ↦ abs_scaledSphereWord_le_scaledSphereWordSup J n u _ hw)⟩

/-- A spherical time derivative on the closed slab has a smooth ambient spatial slice. -/
private theorem exists_contDiff_sphereTimeSlice {a : ℝ} {u : ℝ → UnitSphere → ℝ}
    {G : ℝ × Space → ℝ} (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ s ≥ a, ∀ x : UnitSphere, G (s, x) = u s x)
    (m : ℕ) {t : ℝ} (ht : a ≤ t) :
    ∃ F : Space → ℝ, ContDiff ℝ ∞ F ∧
      ∀ x : UnitSphere, F x = iteratedDerivWithin m (fun s ↦ u s x) (Ici a) t := by
  obtain ⟨H, hH, heH⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hG)
  let U : ℝ → Space → ℝ := fun s x ↦ (H (s, x)).re
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := Complex.reCLM.contDiff.comp hH
  refine ⟨fun x ↦ iteratedDeriv m (fun s ↦ U s x) t,
    (contDiff_uncurry_iteratedDeriv_time hU m).comp (contDiff_const.prodMk contDiff_id), ?_⟩
  intro x
  have hcurve : ContDiff ℝ ∞ (fun s ↦ U s x) :=
    hU.comp (contDiff_id.prodMk contDiff_const)
  change iteratedDeriv m (fun s ↦ U s x) t = _
  rw [← iteratedDerivWithin_eq_iteratedDeriv (n := m) (uniqueDiffOn_Ici a)
    (hcurve.contDiffAt.of_le (by simp)) ht]
  apply iteratedDerivWithin_congr _ ht
  intro s hs
  change (H (s, x)).re = u s x
  rw [heH ⟨s, hs⟩ x, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_re, he s hs x]

/-- Spatial derivatives after any number of within time derivatives obey the
same uniform bound. The rotation supremum is taken on the differentiated
spherical datum. The estimate includes the initial time. -/
theorem exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardSpherePullbackFiveSix_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J D a : ℝ} (hD : 1 ≤ D), 12 * D ≤ J →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
        ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
        (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
        ∀ (m : ℕ) (t : ℝ), a ≤ t → ∀ y : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (fun z ↦ iteratedDerivWithin m
          (fun s ↦ inwardSpherePullbackFiveSix p J (zero_lt_one.trans_le hD) (u s) z) (Ici a) t) y‖ ≤
          C * scaledSphereWordSup J n (fun x ↦ iteratedDerivWithin m (fun s ↦ u s x) (Ici a) t)
            (sphereNormalize (frameChart p J y)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_inwardSpherePullbackFiveSix_le_wordSup n
  refine ⟨C, hC, ?_⟩
  intro p J D a hD hDJ u G hG he m t ht y
  obtain ⟨F, hF, heF⟩ := exists_contDiff_sphereTimeSlice hG he m ht
  simp_rw [inwardSpherePullbackFiveSix, iteratedDerivWithin_const_mul_field]
  exact hbound p hD hDJ hF heF y

/-- On the time slab, complexifying the real pullback gives the chart slow
potential used for the inward background. -/
theorem inwardChartSlowPotential_eq_inwardSpherePullbackFiveSix {a J D : ℝ}
    (p : UnitSphere) (hD : 0 < D) (hDJ : 6 * D < J)
    {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x)
    {t : ℝ} (ht : a ≤ t) (y : ℝ × ℝ) :
    inwardChartSlowPotential p J (B := 5 * D) (C := 6 * D) (by positivity) (by linarith)
      (fun q ↦ (G q : ℂ)) (t, y) =
      (inwardSpherePullbackFiveSix p J hD (u t) y : ℂ) := by
  change (inwardPlanarCutoffFiveSix hD y : ℂ) * (G (t, J⁻¹ • frameChart p J y) : ℂ) =
    (inwardSpherePullbackFiveSix p J hD (u t) y : ℂ)
  rw [inwardSpherePullbackFiveSix, Complex.ofReal_mul]
  by_cases hy : 6 * D ≤ frameChartPlanarNorm y
  · rw [inwardPlanarCutoffFiveSix_eq_zero hD hy, Complex.ofReal_zero, zero_mul, zero_mul]
  · have hJ : 0 < J := (show 0 < 6 * D by positivity).trans hDJ
    rw [← coe_sphereNormalize_frameChart p hJ ((lt_of_not_ge hy).trans hDJ).le, he t ht]

/-- The mixed time and spatial estimate for the actual complex chart slow
potential. The pure spatial estimate is the case `m = 0`. -/
theorem exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardChartSlowPotential_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J D a : ℝ} (hD : 1 ≤ D), 12 * D ≤ J →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
        ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
        (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
        ∀ (m : ℕ) (t : ℝ), a ≤ t → ∀ y : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (fun z ↦ iteratedDerivWithin m
          (fun s ↦ inwardChartSlowPotential p J (B := 5 * D) (C := 6 * D)
            (by positivity) (by linarith) (fun q ↦ (G q : ℂ)) (s, z)) (Ici a) t) y‖ ≤
          C * scaledSphereWordSup J n (fun x ↦ iteratedDerivWithin m (fun s ↦ u s x) (Ici a) t)
            (sphereNormalize (frameChart p J y)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_inwardSpherePullbackFiveSix_le_wordSup n
  refine ⟨C, hC, ?_⟩
  intro p J D a hD hDJ u G hG he m t ht y
  have hD₀ := zero_lt_one.trans_le hD
  have hDJ' : 6 * D < J := by linarith
  have hJ : 0 < J := by linarith
  let um : UnitSphere → ℝ := fun x ↦ iteratedDerivWithin m (fun s ↦ u s x) (Ici a) t
  obtain ⟨F, hF, heF⟩ := exists_contDiff_sphereTimeSlice hG he m ht
  have hdif : ContDiff ℝ ∞ (inwardSpherePullbackFiveSix p J hD₀ um) :=
    contDiff_inwardPlanarCutoffFiveSix_mul hD₀ hDJ' (contDiffOn_spherePullback p hJ hF heF)
  have htime (z : ℝ × ℝ) :
      iteratedDerivWithin m
        (fun s ↦ inwardChartSlowPotential p J (B := 5 * D) (C := 6 * D)
          (by positivity) (by linarith) (fun q ↦ (G q : ℂ)) (s, z)) (Ici a) t =
        (inwardSpherePullbackFiveSix p J hD₀ um z : ℂ) := by
    let x := sphereNormalize (frameChart p J z)
    let f := fun s ↦ inwardSpherePullbackFiveSix p J hD₀ (u s) z
    have hfU : ContDiffOn ℝ ∞ (fun s ↦ u s x) (Ici a) := by
      refine (hG.comp (contDiff_id.prodMk (contDiff_const (c := (x : Space)))).contDiffOn
        ?_).congr (fun s hs ↦ ?_)
      · exact fun s hs ↦ ⟨hs, mem_univ (x : Space)⟩
      · exact (he s hs x).symm
    have hf : ContDiffOn ℝ ∞ f (Ici a) := contDiffOn_const.mul hfU
    calc
      _ = iteratedDerivWithin m (Complex.ofRealCLM ∘ f) (Ici a) t :=
        iteratedDerivWithin_congr
          (fun s hs ↦ inwardChartSlowPotential_eq_inwardSpherePullbackFiveSix p hD₀ hDJ' he hs z) ht
      _ = Complex.ofReal (iteratedDerivWithin m f (Ici a) t) := by
        unfold iteratedDerivWithin
        rw [Complex.ofRealCLM.iteratedFDerivWithin_comp_left (hf t ht) (uniqueDiffOn_Ici a)
          ht (by simp)]
        rfl
      _ = _ := by
        change Complex.ofReal (iteratedDerivWithin m
          (fun s ↦ inwardPlanarCutoffFiveSix hD₀ z * u s x) (Ici a) t) = _
        rw [iteratedDerivWithin_const_mul_field]
        rfl
  simp_rw [htime]
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ inwardSpherePullbackFiveSix p J hD₀ um) y‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hdif.contDiffAt (by simp)]
  exact hbound p hD hDJ hF heF y

end

end NLW
