module

public import NLW.Radial.SmallProductBallKernel
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bounds of the averages on the ball

Lemma B.1(iv). The averages on the ball of width at most one are bounded in the weighted `L²` norms
and in the weighted norms of the derivatives, uniformly in the width, for every weight which is
comparable at distance one. The bound on the ball of radius `R` uses the ball of radius `R + s`,
where `s` is the width.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Pointwise

variable {T : Type*} [Fintype T]

/-- The derivatives in a chart at a point at bounded distance from the center are
bounded by those of the chart centered at the point. -/
private theorem exists_jet_chart_le (n : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (c w : Space), ‖w‖ ≤ b → ∀ f : Ball,
      smallJet (smallPoint (θ, w)) (smallBallField t) n (smallChart c f) ≤
      C * smallJet (smallPoint (θ, 0)) (smallBallField t) n
        (smallChart (joinedHyperboloidBoost w (-c)) f) := by
  let _ : ProperSpace (Space →L[ℝ] Space) := FiniteDimensional.proper ℝ _
  let Φ : Space × (Space × (Space →L[ℝ] Space)) → Space :=
    fun x => x.2.2 (joinedHyperboloidBoost x.1 x.2.1)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_snd.comp contDiff_snd).clm_apply
    (contDiff_joinedHyperboloidBoost_pair.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  let K : Set (Space × (Space × (Space →L[ℝ] Space))) :=
    closedBall 0 b ×ˢ (closedBall 0 b ×ˢ closedBall 0 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC₀, hC⟩ := exists_jet_pull_le (T := T) n hK hΦ
  refine ⟨C, hC₀, fun t θ c w hw f => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c w
  let q : Space × (Space →L[ℝ] Space) := (w, R.toContinuousLinearMap)
  have hq : (w, q) ∈ K := ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_zero_iff.2 hw,
    mem_closedBall_zero_iff.2 R.norm_toContinuousLinearMap_le⟩
  have h₀ : Φ (w, q) = 0 := by
    have h := hyperbolicChartDist_self w
    unfold hyperbolicChartDist at h
    change R (joinedHyperboloidBoost w w) = 0
    rw [norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h), map_zero]
  have he : smallChart c f = smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q)
      (smallChart (joinedHyperboloidBoost w (-c)) f) := Subtype.ext <| funext fun z => by
    rw [smallChart_apply, smallPull_apply, smallChart_apply]
    refine congrArg (fun y => (f : Cell → ℝ) (z.1, y)) ?_
    change _ = joinedHyperboloidBoost (R (joinedHyperboloidBoost z.2 w)) _
    rw [← hR, joinedHyperboloidBoost_neg_inverse]
  have h := hC t θ w q hq (smallChart (joinedHyperboloidBoost w (-c)) f)
  rwa [h₀, ← he] at h

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {κ : Measure K} [IsProbabilityMeasure κ]

/-- The family of charts of a field is a smooth family. -/
private theorem contDiff_chartFamily (g : Ball) : ContDiff ℝ ∞ fun x : Cell × Space =>
    (g : Cell → ℝ) (x.1.1, joinedHyperboloidBoost x.1.2 (-x.2)) :=
  (joinedSmoothAlgebra_contDiff g).comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_joinedHyperboloidBoost_pair.comp ((contDiff_snd.comp contDiff_fst).prodMk
      contDiff_snd.neg)))

/-- The derivatives in the chart centered at the point are continuous. -/
theorem continuous_smallJet_center (t : T → ℝ × ℝ) (n : ℕ) (g : Ball) : Continuous fun z : Cell =>
    smallJet (smallPoint (z.1, 0)) (smallBallField t) n (smallChart z.2 g) :=
  (continuous_smallJet_slice t n (contDiff_chartFamily g)).comp
    (f := fun z : Cell => (((z.1, 0), z.2) : Cell × Space))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

theorem continuous_smallFrameJet_center (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (g : Ball) :
    Continuous fun z : Cell => smallFrameJet (smallPoint (z.1, 0)) (smallBallField t)
      (smallBallFrame Ω) n (smallChart z.2 g) :=
  (continuous_smallFrameJet_slice t Ω n (contDiff_chartFamily g)).comp
    (f := fun z : Cell => (((z.1, 0), z.2) : Cell × Space))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure κ] in
private theorem continuous_points {U : K → ℝ × ℝ} {Y : K → Space} {s : ℝ} (hK : SmallBallKernel κ U Y s) (z : Cell) :
    Continuous fun k => ((z.1 + U k, joinedHyperboloidBoost (Y k) (-z.2)) : Cell) :=
  (continuous_const.add hK.continuous_torus).prodMk
    ((contDiff_joinedHyperboloidBoost_fixed (-z.2)).continuous.comp hK.continuous_space)

private theorem slice_eq (g : Ball) (u : ℝ × ℝ) (y : Space) (z : Cell)
    (hΨ : ContDiff ℝ ∞ fun x : Space × Space => joinedHyperboloidBoost x.2 (-x.1)) :
    (smallSlice (smallKernelFamily g) (contDiff_smallKernelFamily g) (u, y) : Cell → ℝ) z =
      (smallPull (fun w => joinedHyperboloidBoost y (-w)) (contDiff_mapSlice hΨ y) g : Cell → ℝ)
        (z + (u, 0)) := by
  rw [smallPull_apply]
  change (g : Cell → ℝ) (z.1 + u, joinedHyperboloidBoost y (-z.2)) =
    (g : Cell → ℝ) (z.1 + u, joinedHyperboloidBoost y (-(z.2 + 0)))
  rw [add_zero]

private theorem contDiff_reverse :
    ContDiff ℝ ∞ fun x : Space × Space => joinedHyperboloidBoost x.2 (-x.1) :=
  contDiff_joinedHyperboloidBoost_pair.comp (contDiff_snd.prodMk contDiff_fst.neg)

/-- The derivatives of a kernel average in the chart centered at a point are at most a constant
times the average of the derivatives at the nearby points, each in its own chart. -/
theorem exists_smallJet_average_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ)
    {U : K → ℝ × ℝ} {Y : K → Space} {s : ℝ} {A : Ball →ₗ[ℝ] Ball} (_ : SmallBallKernel κ U Y s)
    (_ : s ≤ 1) (_ : SmallKernelAverage κ U Y A) (g : Ball) (z : Cell),
      smallJet (smallPoint (z.1, 0)) (smallBallField t) n (smallChart z.2 (A g)) ≤
        C * ∫ k, smallJet (smallPoint (z.1 + U k, 0)) (smallBallField t) n
          (smallChart (joinedHyperboloidBoost (Y k) (-z.2)) g) ∂κ := by
  have hcomp : IsCompact (({0} : Set Space) ×ˢ closedBall (0 : Space) (Real.sinh 1)) :=
    isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_jet_pull_le (T := T) n hcomp contDiff_reverse
  obtain ⟨C₂, hC₂, h₂⟩ := exists_jet_chart_le (T := T) n (Real.sinh 1)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun t {U Y s A} hK hs hA g z => ?_⟩
  have ha : Continuous fun k => ((U k, Y k) : Cell) :=
    hK.continuous_torus.prodMk hK.continuous_space
  set h := smallChart z.2 g with hh
  have hle := smallJet_integral_le (κ := κ) t n ha (contDiff_smallKernelFamily h) (hA h) (z.1, 0)
  rw [smallChart_kernelAverage hK hA]
  refine hle.trans ?_
  rw [← integral_const_mul]
  have hc₁ : Continuous fun k => smallJet (smallPoint ((z.1, 0) : Cell)) (smallBallField t) n
      (smallSlice (smallKernelFamily h) (contDiff_smallKernelFamily h) (U k, Y k)) :=
    (continuous_smallJet_slice t n (contDiff_smallKernelFamily h)).comp
      (f := fun k => ((((z.1, 0) : Cell), (U k, Y k)) : Cell × Cell)) (continuous_const.prodMk ha)
  have hc₂ : Continuous fun k => C₁ * C₂ * smallJet (smallPoint (z.1 + U k, 0)) (smallBallField t) n
      (smallChart (joinedHyperboloidBoost (Y k) (-z.2)) g) :=
    continuous_const.mul ((continuous_smallJet_center t n g).comp (continuous_points hK z))
  refine integral_mono (hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun k => ?_
  have hy : ‖Y k‖ ≤ Real.sinh 1 := norm_le_sinh_one hs (hK.near k)
  have h₃ := smallJet_shift t n (U k) (slice_eq h (U k) (Y k) · contDiff_reverse) (z.1, 0)
  have h₄ := h₁ t (z.1 + U k) 0 (Y k) ⟨rfl, mem_closedBall_zero_iff.2 hy⟩ h
  have h₅ := h₂ t (z.1 + U k) z.2 (Y k) hy g
  have h₆ : joinedHyperboloidBoost (Y k) (-(0 : Space)) = Y k := by
    simp [joinedHyperboloidBoost]
  have h₇ : ((z.1, 0) : Cell) + (U k, 0) = (z.1 + U k, 0) := by simp
  rw [h₇] at h₃
  simp only [h₆] at h₄
  change smallJet _ _ n (smallSlice _ _ (U k, Y k)) ≤ C₁ * C₂ * _
  rw [h₃, mul_assoc]
  exact h₄.trans (mul_le_mul_of_nonneg_left h₅ hC₁)

/-- The same bound for the derivatives of the values of the frame of a kernel average. -/
theorem exists_smallFrameJet_average_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ)
    {U : K → ℝ × ℝ} {Y : K → Space} {s : ℝ} {A : Ball →ₗ[ℝ] Ball} (_ : SmallBallKernel κ U Y s)
    (_ : s ≤ 1) (_ : SmallKernelAverage κ U Y A) (g : Ball) (z : Cell),
      smallFrameJet (smallPoint (z.1, 0)) (smallBallField t) (smallBallFrame Ω) n
        (smallChart z.2 (A g)) ≤
      C * ∫ k, smallFrameJet (smallPoint (z.1 + U k, 0)) (smallBallField t) (smallBallFrame Ω) n
          (smallChart (joinedHyperboloidBoost (Y k) (-z.2)) g) ∂κ := by
  have hcomp : IsCompact (({0} : Set Space) ×ˢ closedBall (0 : Space) (Real.sinh 1)) :=
    isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_frameJet_pull_le (T := T) n hcomp contDiff_reverse
  obtain ⟨C₂, hC₂, h₂⟩ := exists_frameJet_chart_le (T := T) n (Real.sinh 1)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun t Ω {U Y s A} hK hs hA g z => ?_⟩
  have ha : Continuous fun k => ((U k, Y k) : Cell) :=
    hK.continuous_torus.prodMk hK.continuous_space
  set h := smallChart z.2 g with hh
  have hle := smallFrameJet_integral_le (κ := κ) t Ω n ha (contDiff_smallKernelFamily h) (hA h)
    (z.1, 0)
  rw [smallChart_kernelAverage hK hA]
  refine hle.trans ?_
  rw [← integral_const_mul]
  have hc₁ : Continuous fun k => smallFrameJet (smallPoint ((z.1, 0) : Cell)) (smallBallField t)
      (smallBallFrame Ω) n
        (smallSlice (smallKernelFamily h) (contDiff_smallKernelFamily h) (U k, Y k)) :=
    (continuous_smallFrameJet_slice t Ω n (contDiff_smallKernelFamily h)).comp
      (f := fun k => ((((z.1, 0) : Cell), (U k, Y k)) : Cell × Cell)) (continuous_const.prodMk ha)
  have hc₂ : Continuous fun k => C₁ * C₂ * smallFrameJet (smallPoint (z.1 + U k, 0))
      (smallBallField t) (smallBallFrame Ω) n
        (smallChart (joinedHyperboloidBoost (Y k) (-z.2)) g) :=
    continuous_const.mul ((continuous_smallFrameJet_center t Ω n g).comp (continuous_points hK z))
  refine integral_mono (hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun k => ?_
  have hy : ‖Y k‖ ≤ Real.sinh 1 := norm_le_sinh_one hs (hK.near k)
  have h₃ := smallFrameJet_shift t Ω n (U k) (slice_eq h (U k) (Y k) · contDiff_reverse) (z.1, 0)
  have h₄ := h₁ t Ω (z.1 + U k) 0 (Y k) ⟨rfl, mem_closedBall_zero_iff.2 hy⟩ h
  have h₅ := h₂ t Ω (z.1 + U k) z.2 (Y k) hy g
  have h₆ : joinedHyperboloidBoost (Y k) (-(0 : Space)) = Y k := by
    simp [joinedHyperboloidBoost]
  have h₇ : ((z.1, 0) : Cell) + (U k, 0) = (z.1 + U k, 0) := by simp
  rw [h₇] at h₃
  simp only [h₆] at h₄
  change smallFrameJet _ _ _ n (smallSlice _ _ (U k, Y k)) ≤ C₁ * C₂ * _
  rw [h₃, mul_assoc]
  exact h₄.trans (mul_le_mul_of_nonneg_left h₅ hC₁)

end Pointwise

section Weighted

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K]
  {κ : Measure K} [IsProbabilityMeasure κ] {U : K → ℝ × ℝ} {Y : K → Space} {s : ℝ}

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [SecondCountableTopology K] in
/-- The square of an integral over a probability space. -/
private theorem ofReal_integral_sq_le {φ : K → ℝ} (hφ : AEMeasurable φ κ) :
    ENNReal.ofReal ((∫ k, φ k ∂κ) ^ 2) ≤ ∫⁻ k, ENNReal.ofReal (φ k ^ 2) ∂κ := by
  have h (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
  simp only [h]
  calc
    _ ≤ (∫⁻ k, ‖φ k‖ₑ ∂κ) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm φ) (by norm_num)
    _ ≤ _ := by
      have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq κ (Real.HolderConjugate.two_two)
        hφ.eNorm (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h₁
      refine (ENNReal.rpow_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul]
      norm_num

omit [CompactSpace K] in
/-- A quantity which is bounded pointwise by the average of a second quantity over the
points of the kernel is bounded in the weighted norm. -/
theorem smallBallSq_average_le (hK : SmallBallKernel κ U Y s) (hs : s ≤ 1) {w : Space → ℝ}
    (hw : Continuous w) {W : ℝ} (hW : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x')
    {W' : ℝ} (hW' : W ≤ W') (hW₀ : 0 ≤ W') {C : ℝ} {G G' : Cell → ℝ} (hG₀ : ∀ z, 0 ≤ G z)
    (hG : Continuous G') (hwpos : ∀ x, 0 ≤ w x)
    (hper : ∀ (i : Fin 2) (z : Cell), G' (z + (smallCoordinates i, 0)) = G' z)
    (hle : ∀ z, G z ≤ C * ∫ k, G' (z.1 + U k, joinedHyperboloidBoost (Y k) (-z.2)) ∂κ) (R : ℝ) :
    smallBallSq w R (fun q x => ENNReal.ofReal (G (q, x) ^ 2)) ≤ ENNReal.ofReal (C ^ 2 * W') *
      smallBallSq w (R + s) (fun q x => ENNReal.ofReal (G' (q, x) ^ 2)) := by
  let H (x : Space) : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal (G' (q, x) ^ 2) ∂smallTorusMeasure
  have hGm : Measurable fun z : Cell => ENNReal.ofReal (G' z ^ 2) :=
    (ENNReal.continuous_ofReal.comp (hG.pow 2)).measurable
  have hHm : Measurable H := hGm.lintegral_prod_left'
  have hwm : Measurable fun x => ENNReal.ofReal (w x) := hw.measurable.ennreal_ofReal
  have hp (z : Cell) := continuous_points hK z
  have hyc : Continuous fun p : Space × K => joinedHyperboloidBoost (Y p.2) (-p.1) :=
    contDiff_joinedHyperboloidBoost_pair.continuous.comp
      ((hK.continuous_space.comp continuous_snd).prodMk continuous_fst.neg)
  have hpoint (x : Space) : ∫⁻ q, ENNReal.ofReal (G (q, x) ^ 2) ∂smallTorusMeasure ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ k, H (joinedHyperboloidBoost (Y k) (-x)) ∂κ := by
    calc
      _ ≤ ∫⁻ q, ENNReal.ofReal (C ^ 2) * ∫⁻ k, ENNReal.ofReal
          (G' (q + U k, joinedHyperboloidBoost (Y k) (-x)) ^ 2) ∂κ ∂smallTorusMeasure := by
        refine lintegral_mono fun q => ?_
        have h₁ := ofReal_integral_sq_le (κ := κ) ((hG.comp (hp (q, x))).measurable.aemeasurable)
        refine le_trans ?_ (mul_le_mul_right h₁ _)
        rw [← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hG₀ _) (hle (q, x)) 2)
      _ = ENNReal.ofReal (C ^ 2) * ∫⁻ k, ∫⁻ q, ENNReal.ofReal
          (G' (q + U k, joinedHyperboloidBoost (Y k) (-x)) ^ 2) ∂smallTorusMeasure ∂κ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        refine (hGm.comp ?_).aemeasurable
        exact ((continuous_fst.add (hK.continuous_torus.comp continuous_snd)).prodMk
          (hyc.comp (continuous_const.prodMk continuous_snd))).measurable
      _ = _ := by
        refine congrArg (ENNReal.ofReal (C ^ 2) * ·) (lintegral_congr fun k => ?_)
        have hm : Measurable fun q : ℝ × ℝ =>
            ENNReal.ofReal (G' (q, joinedHyperboloidBoost (Y k) (-x)) ^ 2) :=
          hGm.comp (measurable_id.prodMk measurable_const)
        refine lintegral_smallTorusMeasure_add hm (fun r r' => ?_) (fun r r' => ?_) (U k)
        · have h := hper 0 ((r, r'), joinedHyperboloidBoost (Y k) (-x))
          simp only [smallCoordinates, ite_true, Prod.mk_add_mk, add_zero] at h
          rw [h]
        · have h := hper 1 ((r, r'), joinedHyperboloidBoost (Y k) (-x))
          simp only [smallCoordinates, one_ne_zero, ite_false, Prod.mk_add_mk, add_zero] at h
          rw [h]
  have hweight (x : Space) (k : K) :
      w x ≤ W' * w (joinedHyperboloidBoost (Y k) (-x)) := by
    refine (hW x _ ?_).trans (mul_le_mul_of_nonneg_right hW' (hwpos _))
    have h := hyperbolicChartDist_boost (Y k) 0 (-x)
    rw [seedLocal_boost_pole] at h
    rw [hyperbolicChartDist_comm, h]
    exact (hK.near k).trans hs
  calc
    _ ≤ ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (C ^ 2 * W') *
        ∫⁻ k, ENNReal.ofReal (w (joinedHyperboloidBoost (Y k) (-x))) *
          H (joinedHyperboloidBoost (Y k) (-x)) ∂κ ∂hyperbolicChartVolume := by
      refine lintegral_mono fun x => (mul_le_mul_right (hpoint x) _).trans ?_
      have hm : Measurable fun k => H (joinedHyperboloidBoost (Y k) (-x)) :=
        hHm.comp (hyc.comp (continuous_const.prodMk continuous_id)).measurable
      rw [mul_left_comm, ENNReal.ofReal_mul (sq_nonneg C), mul_assoc, ← lintegral_const_mul _ hm]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' (ENNReal.ofReal W') _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun k => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hW₀]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hweight x k)) _
    _ = ENNReal.ofReal (C ^ 2 * W') * ∫⁻ x in hyperbolicChartClosedBall 0 R,
        ∫⁻ k, (fun x => ENNReal.ofReal (w x) * H x) (joinedHyperboloidBoost (Y k) (-x)) ∂κ
          ∂hyperbolicChartVolume := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (hK.schur R _ (hwm.mul hHm)) _

end Weighted

end NLW
