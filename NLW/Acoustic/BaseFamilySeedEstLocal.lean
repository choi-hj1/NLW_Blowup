module

public import NLW.Acoustic.GraphTrialSeedCover
import NLW.Acoustic.GraphTrialSeedSupBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform local Sobolev bounds in hyperbolic charts

Sections 5.1 and 6.1. The norms of a field on the ball use the hyperbolic derivatives, that is,
derivatives in local orthonormal frames. Here the derivatives at a point `x` are those of the field
in the chart recentered at `x` by a boost. The charts at two points at bounded distance differ by a
rotation and a boost of bounded size, so the derivatives in one chart are bounded by those in the
other, uniformly in the center. The local Sobolev embedding in five dimensions then bounds the
derivatives at the center by the square integral over a hyperbolic ball of fixed radius.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace Nat

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "E5" => EuclideanSpace ℝ (Fin 5)

section Frames

/-- The boost with center `c` moves the pole to `c`. -/
theorem seedLocal_boost_pole (c : Space) : joinedHyperboloidBoost 0 (-c) = c := by
  simp [joinedHyperboloidBoost, joinedHyperboloidTime]

private theorem boost_neg_right (x c : Space) :
    joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c = x := by
  simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)

private theorem boost_self (x : Space) : joinedHyperboloidBoost x x = 0 := by
  have h := hyperbolicChartDist_self x
  unfold hyperbolicChartDist at h
  exact norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h)

private theorem contDiff_boost :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ joinedHyperboloidBoost q.1 q.2) := by
  have ht : ContDiff ℝ ∞ joinedHyperboloidTime :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ ne_of_gt (by positivity)
  unfold joinedHyperboloidBoost
  refine contDiff_fst.add ((((contDiff_fst.inner ℝ contDiff_snd).div
    (contDiff_const.add (ht.comp contDiff_snd)) fun q ↦ ?_).sub
      (ht.comp contDiff_fst)).smul contDiff_snd)
  have h : 0 < joinedHyperboloidTime q.2 := Real.sqrt_pos.2 (by positivity)
  exact (add_pos one_pos h).ne'

/-- The boosts at two centers differ by a rotation and by the boost at their relative position
(Section 5.1). -/
theorem exists_rotation_boost_comp (c y : Space) : ∃ R : Space →ₗᵢ[ℝ] Space, ∀ w : Space,
    joinedHyperboloidBoost (joinedHyperboloidBoost w (-c)) (joinedHyperboloidBoost y (-c)) =
      R (joinedHyperboloidBoost w y) := by
  let F : Space → Space := fun z ↦ joinedHyperboloidBoost
    (joinedHyperboloidBoost (joinedHyperboloidBoost z (-y)) (-c)) (joinedHyperboloidBoost y (-c))
  have hF0 : F 0 = 0 := by
    change joinedHyperboloidBoost (joinedHyperboloidBoost (joinedHyperboloidBoost 0 (-y)) (-c)) _ = _
    rw [seedLocal_boost_pole, boost_self]
  have hd (a b : Space) : hyperbolicChartDist (F a) (F b) = hyperbolicChartDist a b := by
    simp only [F, hyperbolicChartDist_boost]
  have hcosh (a b : Space) : joinedHyperboloidTime (F a) * joinedHyperboloidTime (F b) -
      ⟪F a, F b⟫ = joinedHyperboloidTime a * joinedHyperboloidTime b - ⟪a, b⟫ := by
    rw [← cosh_arsinh_norm_joinedHyperboloidBoost, ← cosh_arsinh_norm_joinedHyperboloidBoost]
    exact congrArg Real.cosh (hd a b)
  have htime (a : Space) : joinedHyperboloidTime (F a) = joinedHyperboloidTime a := by
    have h := hcosh a 0
    have h0 : joinedHyperboloidTime (0 : Space) = 1 := by simp [joinedHyperboloidTime]
    rwa [hF0, h0, mul_one, mul_one, inner_zero_right, inner_zero_right, sub_zero, sub_zero] at h
  have hinner (a b : Space) : ⟪F a, F b⟫ = ⟪a, b⟫ := by
    have h := hcosh a b
    rw [htime, htime] at h
    linarith only [h]
  have hadd (a b : Space) : F (a + b) = F a + F b := by
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hinner]
    ring
  have hsmul (s : ℝ) (a : Space) : F (s • a) = s • F a := by
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  have hnorm (a : Space) : ‖F a‖ = ‖a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  refine ⟨⟨⟨⟨F, hadd⟩, hsmul⟩, hnorm⟩, fun w ↦ ?_⟩
  change _ = joinedHyperboloidBoost (joinedHyperboloidBoost
    (joinedHyperboloidBoost (joinedHyperboloidBoost w y) (-y)) (-c)) _
  rw [joinedHyperboloidBoost_neg_inverse]

end Frames

section Jets

/-- The field in the hyperbolic chart recentered at `c`. The angles are kept. -/
@[expose] def seedBoostField (c : Space) (f : Slow → ℝ) (w : Slow) : ℝ :=
  f (w.1, joinedHyperboloidBoost w.2 (-c))

/-- The derivative of order `k` at `(θ, x)` in the chart recentered at `x` (Section 5.1). -/
@[expose] def seedHyperbolicJet (k : ℕ) (f : Slow → ℝ) (θ : Angles) (x : Space) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Slow) ℝ :=
  iteratedFDeriv ℝ k (seedBoostField x f) (θ, 0)

/-- The square sum of the derivatives of order at most `n` at one point. -/
@[expose] def seedHyperbolicJetSq (n : ℕ) (f : Slow → ℝ) (θ : Angles) (x : Space) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ‖seedHyperbolicJet k f θ x‖ₑ ^ 2

/-- The local square integral, over the angles within `r` of `θ` and the hyperbolic ball of radius
`r` about `c`, of the derivatives of order at most `n` (Section 5.1, uniformly local norms). -/
@[expose] def seedLocalJetEnergy (n : ℕ) (f : Slow → ℝ) (θ : Angles) (c : Space) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in closedBall θ r, ∫⁻ x in hyperbolicChartClosedBall c r,
    seedHyperbolicJetSq n f t x ∂hyperbolicChartVolume

theorem contDiff_seedBoostField (c : Space) {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {f : Slow → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (seedBoostField c f) :=
  hf.comp (contDiff_fst.prodMk
    (((contDiff_joinedHyperboloidBoost_fixed (-c)).of_le hn).comp contDiff_snd))

private def boostShift (y : Space) (w : Slow) : Slow := (w.1, joinedHyperboloidBoost w.2 y)

private theorem contDiff_boostShift (y : Space) : ContDiff ℝ ∞ (boostShift y) :=
  contDiff_fst.prodMk ((contDiff_joinedHyperboloidBoost_fixed y).comp contDiff_snd)

/-- On a compact set of centers the boosts have bounded derivatives. -/
private theorem exists_boostShift_bound (n : ℕ) (ρ : ℝ) : ∃ D ≥ (1 : ℝ), ∀ y : Space, ‖y‖ ≤ ρ →
    ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (boostShift y) (0, y)‖ ≤ D ^ i := by
  let B : Slow × Space → Slow := fun q ↦ (q.1.1, joinedHyperboloidBoost q.1.2 q.2)
  have hB : ContDiff ℝ ∞ B :=
    contDiff_fst.fst.prodMk (contDiff_boost.comp (contDiff_fst.snd.prodMk contDiff_snd))
  have hbd (i : ℕ) : ∃ A : ℝ, ∀ y ∈ closedBall (0 : Space) ρ,
      ‖iteratedFDeriv ℝ i B (((0 : Angles), y), y)‖ ≤ A :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((hB.continuous_iteratedFDeriv (by simp)).comp (by fun_prop)).continuousOn
  choose A hA using hbd
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), |A i|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨D, hD, fun y hy i hi hin ↦ ?_⟩
  let ι : Slow →L[ℝ] Slow × Space := ContinuousLinearMap.inl ℝ Slow Space
  have he : boostShift y = (fun q ↦ B (q + ((0 : Slow), y))) ∘ ι := by
    funext w
    change _ = B ((w, (0 : Space)) + ((0 : Slow), y))
    rw [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have hs : ContDiff ℝ ∞ fun q ↦ B (q + ((0 : Slow), y)) := hB.comp (contDiff_id.add contDiff_const)
  rw [he, ι.iteratedFDeriv_comp_right hs _ (by simp), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _j : Fin i, ‖ι‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Slow Space)
  have hz : ι ((0 : Angles), y) + ((0 : Slow), y) = (((0 : Angles), y), y) := by
    change ((((0 : Angles), y), (0 : Space)) + ((0 : Slow), y) : Slow × Space) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hz]
  calc
    _ ≤ A i * 1 := mul_le_mul (hA i y (mem_closedBall_zero_iff.mpr hy)) hp
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        ((norm_nonneg _).trans (hA i y (mem_closedBall_zero_iff.mpr hy)))
    _ ≤ |A i| := by rw [mul_one]; exact le_abs_self _
    _ ≤ ∑ i ∈ Finset.range (n + 1), |A i| := Finset.single_le_sum (f := fun i ↦ |A i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
    _ ≤ D := le_add_of_nonneg_left zero_le_one
    _ ≤ D ^ i := le_self_pow₀ hD (by omega)

/-- Translate the angles to zero. -/
private def shiftAngles (θ : Angles) (f : Slow → ℝ) (w : Slow) : ℝ := f (w.1 + θ, w.2)

private theorem iteratedFDeriv_boost_shift (k : ℕ) (f : Slow → ℝ) (θ : Angles) (c y : Space) :
    iteratedFDeriv ℝ k (seedBoostField c (shiftAngles θ f)) (0, y) =
      iteratedFDeriv ℝ k (seedBoostField c f) (θ, y) := by
  have he : seedBoostField c (shiftAngles θ f) =
      fun w ↦ seedBoostField c f (w + (θ, (0 : Space))) := by
    funext w
    simp only [seedBoostField, shiftAngles, Prod.fst_add, Prod.snd_add, add_zero]
  rw [he, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]

private theorem contDiff_shiftAngles (θ : Angles) {n : ℕ∞ω} {f : Slow → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (shiftAngles θ f) :=
  hf.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

/-- The derivatives in the chart at `c` at a point `y` of bounded size are bounded by the
derivatives at the corresponding point in its own chart, with a constant independent of `c` (Section
5.1). -/
theorem exists_iteratedFDeriv_seedBoostField_le (n : ℕ) (ρ : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ f : Slow → ℝ, ContDiff ℝ n f → ∀ (θ : Angles) (c y : Space), ‖y‖ ≤ ρ → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (seedBoostField c f) (θ, y)‖ ≤ C * ∑ k ∈ Finset.range (n + 1),
        ‖seedHyperbolicJet k f θ (joinedHyperboloidBoost y (-c))‖ := by
  obtain ⟨D, hD, hDb⟩ := exists_boostShift_bound n ρ
  refine ⟨(n ! : ℕ) * D ^ n, by positivity, fun f hf θ c y hy i hi ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c y
  let x := joinedHyperboloidBoost y (-c)
  let g := shiftAngles θ f
  have hg : ContDiff ℝ n g := contDiff_shiftAngles θ hf
  let Λ : Slow →L[ℝ] Slow :=
    (ContinuousLinearMap.fst ℝ Angles Space).prod
      (R.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Angles Space))
  have hΛ : ‖Λ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    change ‖((w.1, R w.2) : Slow)‖ ≤ 1 * ‖w‖
    rw [one_mul]
    exact max_le (norm_fst_le w) ((R.norm_map w.2).le.trans (norm_snd_le w))
  have hcd : ((i : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hi
  have hT : ContDiff ℝ ∞ (Λ ∘ boostShift y) := Λ.contDiff.comp (contDiff_boostShift y)
  have he : seedBoostField c g = seedBoostField x g ∘ (Λ ∘ boostShift y) := by
    funext w
    change g (w.1, joinedHyperboloidBoost w.2 (-c)) =
      g (w.1, joinedHyperboloidBoost (R (joinedHyperboloidBoost w.2 y)) (-x))
    rw [← hR, joinedHyperboloidBoost_neg_inverse]
  have hpt : (Λ ∘ boostShift y) (0, y) = (0, 0) := by
    change ((0 : Angles), R (joinedHyperboloidBoost y y)) = _
    rw [boost_self, map_zero]
  let σ := ∑ k ∈ Finset.range (n + 1), ‖seedHyperbolicJet k f θ x‖
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← iteratedFDeriv_boost_shift, he]
  refine (norm_iteratedFDeriv_comp_le (contDiff_seedBoostField x (by simp) hg)
    (hT.of_le (by simp)) hcd (0, y) (C := σ) (D := D) (fun k hk ↦ ?_) (fun k hk hki ↦ ?_)).trans ?_
  · rw [hpt, iteratedFDeriv_boost_shift]
    exact Finset.single_le_sum (f := fun k ↦ ‖seedHyperbolicJet k f θ x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hi)))
  · rw [Λ.iteratedFDeriv_comp_left (contDiff_boostShift y).contDiffAt (by simp)]
    refine (Λ.norm_compContinuousMultilinearMap_le _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hΛ).trans (hDb y hy k hk (hki.trans hi))
  · have h1 : ((i ! : ℕ) : ℝ) ≤ (n ! : ℕ) := by exact_mod_cast Nat.factorial_le hi
    have h2 : D ^ i ≤ D ^ n := pow_le_pow_right₀ hD hi
    calc
      _ ≤ (n ! : ℕ) * σ * D ^ n := mul_le_mul (mul_le_mul_of_nonneg_right h1 hσ) h2
        (by positivity) (by positivity)
      _ = _ := by ring

/-- On a compact set of centers the derivatives in the fixed coordinates are
bounded by those in the recentered charts. -/
theorem exists_iteratedFDeriv_le_seedHyperbolicJet (n : ℕ) (ρ : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ f : Slow → ℝ, ContDiff ℝ n f → ∀ (θ : Angles) (x : Space), ‖x‖ ≤ ρ → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i f (θ, x)‖ ≤ C * ∑ k ∈ Finset.range (n + 1),
        ‖seedHyperbolicJet k f θ x‖ := by
  obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_seedBoostField_le n ρ
  refine ⟨C, hC, fun f hf θ x hx i hi ↦ ?_⟩
  have h1 := h f hf θ 0 x hx i hi
  have h0 (z : Space) : joinedHyperboloidBoost z (-0) = z := by
    simp [joinedHyperboloidBoost]
  have he : seedBoostField 0 f = f := by
    funext w
    simp only [seedBoostField, h0]
  rwa [he, h0] at h1

end Jets

section Sobolev

/-- Lebesgue measure on a recentered ball is bounded by the hyperbolic volume,
for every function. -/
private theorem lintegral_boost_le (c : Space) (r : ℝ) (g : Space → ℝ≥0∞) :
    ∫⁻ y in closedBall (0 : Space) (Real.sinh r), g (joinedHyperboloidBoost y (-c)) ≤
      ENNReal.ofReal (Real.cosh r) *
        ∫⁻ x in hyperbolicChartClosedBall c r, g x ∂hyperbolicChartVolume := by
  let e : Space ≃ₜ Space :=
    { toFun := fun y ↦ joinedHyperboloidBoost y (-c)
      invFun := fun x ↦ joinedHyperboloidBoost x c
      left_inv := fun y ↦ boost_neg_right y c
      right_inv := fun x ↦ joinedHyperboloidBoost_neg_inverse x c
      continuous_toFun := (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous
      continuous_invFun := (contDiff_joinedHyperboloidBoost_fixed c).continuous }
  have hmap : MeasurePreserving e hyperbolicChartVolume hyperbolicChartVolume := by
    refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply e.continuous.measurable hs]
    have h := hyperbolicChartVolume_boost_image (-c) (e.continuous.measurable hs)
    rw [← h]
    exact congrArg _ (image_preimage_eq s e.surjective)
  have hpre : e ⁻¹' hyperbolicChartClosedBall c r = closedBall (0 : Space) (Real.sinh r) := by
    ext y
    change Real.arsinh ‖joinedHyperboloidBoost (joinedHyperboloidBoost y (-c)) c‖ ≤ r ↔ _
    rw [boost_neg_right, mem_closedBall_zero_iff, ← Real.sinh_le_sinh, Real.sinh_arsinh]
  have hle : (volume : Measure Space).restrict (closedBall 0 (Real.sinh r)) ≤
      ENNReal.ofReal (Real.cosh r) •
        hyperbolicChartVolume.restrict (closedBall 0 (Real.sinh r)) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, smul_apply, Measure.restrict_apply hA, smul_eq_mul,
      hyperbolicChartVolume, withDensity_apply _ (hA.inter measurableSet_closedBall),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
    refine setLIntegral_mono' (hA.inter measurableSet_closedBall) fun y hy ↦ ?_
    have ht : 0 < joinedHyperboloidTime y := Real.sqrt_pos.2 (by positivity)
    have hy' : ‖y‖ ≤ Real.sinh r := mem_closedBall_zero_iff.mp hy.2
    have htc : joinedHyperboloidTime y ≤ Real.cosh r := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.cosh_pos r).le, ?_⟩
      have h1 := pow_le_pow_left₀ (norm_nonneg y) hy' 2
      have h2 := Real.cosh_sq r
      linarith only [h1, h2]
    rw [← ENNReal.ofReal_mul (Real.cosh_pos r).le, ENNReal.one_le_ofReal, ← div_eq_mul_inv,
      one_le_div ht]
    exact htc
  calc
    _ ≤ ∫⁻ y, g (e y) ∂(ENNReal.ofReal (Real.cosh r) •
        hyperbolicChartVolume.restrict (closedBall 0 (Real.sinh r))) :=
      lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal (Real.cosh r) *
        ∫⁻ y in e ⁻¹' hyperbolicChartClosedBall c r, g (e y) ∂hyperbolicChartVolume := by
      rw [lintegral_smul_measure, smul_eq_mul, hpre]
    _ = _ := by
      rw [hmap.setLIntegral_comp_preimage_emb e.measurableEmbedding]

/-- One square is bounded by the square sum of the derivatives. -/
private theorem enorm_sq_le_jetSq {n : ℕ} {f : Slow → ℝ} {θ : Angles} {x : Space} {a C : ℝ}
    (ha : 0 ≤ a) (h : a ≤ C * ∑ k ∈ Finset.range (n + 1), ‖seedHyperbolicJet k f θ x‖) :
    ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (C ^ 2 * (n + 1)) * seedHyperbolicJetSq n f θ x := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (fun _ ↦ (1 : ℝ))
    (fun k ↦ ‖seedHyperbolicJet k f θ x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h1
  have h2 : seedHyperbolicJetSq n f θ x =
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), ‖seedHyperbolicJet k f θ x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ha h 2).trans ?_)
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg C)

/-- The square integral of the derivatives in the chart at `c`. -/
private theorem exists_chart_energy_le (n : ℕ) (r : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ f : Slow → ℝ, ContDiff ℝ n f → ∀ (θ : Angles) (c : Space), ∀ i ≤ n,
      ∫⁻ w in closedBall θ r ×ˢ closedBall (0 : Space) (Real.sinh r),
        ENNReal.ofReal (‖iteratedFDeriv ℝ i (seedBoostField c f) w‖ ^ 2) ≤
          ENNReal.ofReal C * seedLocalJetEnergy n f θ c r := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_seedBoostField_le n (Real.sinh r)
  refine ⟨C ^ 2 * (n + 1) * Real.cosh r, by positivity, fun f hf θ c i hi ↦ ?_⟩
  have hcd : ((i : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hi
  have hm : Measurable fun w ↦
      ENNReal.ofReal (‖iteratedFDeriv ℝ i (seedBoostField c f) w‖ ^ 2) :=
    (((contDiff_seedBoostField c (by simp) hf).continuous_iteratedFDeriv hcd).norm.pow
      2).measurable.ennreal_ofReal
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable, seedLocalJetEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  have hpos : 0 ≤ C ^ 2 * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ ∫⁻ y in closedBall (0 : Space) (Real.sinh r), ENNReal.ofReal (C ^ 2 * (n + 1)) *
        seedHyperbolicJetSq n f t (joinedHyperboloidBoost y (-c)) :=
      setLIntegral_mono' measurableSet_closedBall fun y hy ↦
        enorm_sq_le_jetSq (norm_nonneg _)
          (hb f hf t c y (mem_closedBall_zero_iff.mp hy) i hi)
    _ ≤ ENNReal.ofReal (C ^ 2 * (n + 1)) * (ENNReal.ofReal (Real.cosh r) *
        ∫⁻ x in hyperbolicChartClosedBall c r, seedHyperbolicJetSq n f t x
          ∂hyperbolicChartVolume) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_boost_le c r _) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hpos]

/-- Section 6.1, local Sobolev embedding, uniformly in the center. The derivatives of order at most
`m` at `(θ, c)` in the chart at `c` are bounded by the square integral of `m + 3` derivatives over
the hyperbolic ball of radius `r`. The constant depends only on `m` and `r`. -/
theorem exists_seedHyperbolicJet_le_localEnergy (m : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C ≥ (0 : ℝ),
    ∀ f : Slow → ℝ, ContDiff ℝ (m + 3 : ℕ) f → ∀ (θ : Angles) (c : Space), ∀ M ≥ (0 : ℝ),
      seedLocalJetEnergy (m + 3) f θ c r ≤ ENNReal.ofReal (M ^ 2) →
        ∀ k ≤ m, ‖seedHyperbolicJet k f θ c‖ ≤ C * M := by
  obtain ⟨C₁, hC₁, henergy⟩ := exists_chart_energy_le (m + 3) r
  obtain ⟨e⟩ : Nonempty (Slow ≃L[ℝ] E5) := ⟨ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod, Space])⟩
  have : (volume : Measure Angles).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have : (volume : Measure Slow).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Angles) (volume : Measure Space)
  obtain ⟨a, ha, hmap⟩ : ∃ a : ℝ≥0∞, a ≠ ⊤ ∧
      Measure.map e.symm (volume : Measure E5) = a • (volume : Measure Slow) :=
    ⟨(Measure.addHaarScalarFactor (Measure.map e.symm (volume : Measure E5))
      (volume : Measure Slow) : NNReal), ENNReal.coe_ne_top,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  let P : ℝ := max 1 ‖(e.symm : E5 →L[ℝ] Slow)‖
  have hP : 1 ≤ P := le_max_left _ _
  let d : ℝ := r / (3 * P)
  have hd : 0 < d := by positivity
  let b : ContDiffBump (0 : E5) := ⟨d, 2 * d, hd, by linarith only [hd]⟩
  obtain ⟨Kχ, hKχ, hbχ⟩ := HasCompactSupport.exists_bound_iteratedFDeriv
    b.hasCompactSupport (b.contDiff (n := ⊤)) (m + 3)
  let A : ℝ := ‖Complex.ofRealCLM‖ * P ^ (m + 3)
  have hA : 0 ≤ A := by positivity
  let A₂ : ℝ := Real.sqrt (A ^ 2 * (a.toReal * C₁))
  have hA₂ : A₂ ^ 2 = A ^ 2 * (a.toReal * C₁) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg A) (mul_nonneg ENNReal.toReal_nonneg hC₁))
  let Q : ℝ := max 1 ((2 * Real.pi) ^ m) * seedSobolevEmbeddingL1Const E5 *
    (seedBesselOfWeakL2Const (Fin 5) (m + 3) * (Kχ * 2 ^ (m + 3)))
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    seedSobolevEmbeddingL1Const_nonneg) (mul_nonneg (seedBesselOfWeakL2Const_nonneg _ _)
      (mul_nonneg hKχ (by positivity)))
  let Pe : ℝ := max 1 ‖(e : Slow →L[ℝ] E5)‖
  have hPe : 1 ≤ Pe := le_max_left _ _
  refine ⟨‖Complex.reCLM‖ * (Q * A₂ * Pe ^ m), by positivity, fun f hf θ c M hM hE k hk ↦ ?_⟩
  let g := seedBoostField c f
  have hg : ContDiff ℝ (m + 3 : ℕ) g := contDiff_seedBoostField c (by simp) hf
  let F : E5 → ℂ := Complex.ofRealCLM ∘ (g ∘ e.symm)
  have hge : ContDiff ℝ (m + 3 : ℕ) (g ∘ e.symm) := hg.comp e.symm.contDiff
  have hF : ContDiff ℝ (m + 3 : ℕ) F := Complex.ofRealCLM.contDiff.comp hge
  let q₀ : E5 := e (θ, 0)
  have hFb (j : ℕ) (hj : j ≤ m + 3) (q : E5) :
      ‖iteratedFDeriv ℝ j F q‖ ≤ A * ‖iteratedFDeriv ℝ j g (e.symm q)‖ := by
    have hcd : ((j : ℕ) : ℕ∞ω) ≤ (m + 3 : ℕ) := by exact_mod_cast hj
    have hcomp : iteratedFDeriv ℝ j (g ∘ e.symm) q =
        (iteratedFDeriv ℝ j g (e.symm q)).compContinuousLinearMap
          fun _ ↦ (e.symm : E5 →L[ℝ] Slow) :=
      (e.symm : E5 →L[ℝ] Slow).iteratedFDeriv_comp_right hg q hcd
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hge.contDiffAt hcd, hcomp]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    simp only [A, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hP hj)) (norm_nonneg _)
  let S : Set Slow := closedBall θ r ×ˢ closedBall (0 : Space) (Real.sinh r)
  have hS : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hsub : ball q₀ (3 * d) ⊆ e.symm ⁻¹' S := by
    intro q hq
    have h1 : e.symm q - (θ, 0) = (e.symm : E5 →L[ℝ] Slow) (q - q₀) := by
      change _ = e.symm (q - e (θ, 0))
      rw [map_sub, e.symm_apply_apply]
    have h2 : ‖e.symm q - ((θ, 0) : Slow)‖ ≤ r := by
      rw [h1]
      refine ((e.symm : E5 →L[ℝ] Slow).le_opNorm _).trans ?_
      have h3 : ‖q - q₀‖ ≤ 3 * d := (mem_ball_iff_norm.mp hq).le
      calc
        _ ≤ P * (3 * d) := mul_le_mul (le_max_right _ _) h3 (norm_nonneg _) (by positivity)
        _ = r := by
          simp only [d]
          field_simp
    have h3 : r ≤ Real.sinh r := Real.self_le_sinh_iff.mpr hr.le
    refine ⟨mem_closedBall_iff_norm.mpr ((norm_fst_le _).trans h2), ?_⟩
    have h4 := (norm_snd_le _).trans h2
    rw [mem_closedBall_iff_norm]
    exact h4.trans h3
  have hL2 (j : ℕ) (hj : j ≤ m + 3) :
      ∫ q in ball q₀ (3 * d), ‖iteratedFDeriv ℝ j F q‖ ^ 2 ≤ (A₂ * M) ^ 2 := by
    have hcd : ((j : ℕ) : ℕ∞ω) ≤ (m + 3 : ℕ) := by exact_mod_cast hj
    have hφ : Measurable fun w ↦ ENNReal.ofReal (‖iteratedFDeriv ℝ j g w‖ ^ 2) :=
      ((hg.continuous_iteratedFDeriv hcd).norm.pow 2).measurable.ennreal_ofReal
    have h1 : ∫⁻ q in ball q₀ (3 * d), ENNReal.ofReal (‖iteratedFDeriv ℝ j F q‖ ^ 2) ≤
        ENNReal.ofReal ((A₂ * M) ^ 2) := by
      calc
        _ ≤ ∫⁻ q in e.symm ⁻¹' S, ENNReal.ofReal (A ^ 2) *
            ENNReal.ofReal (‖iteratedFDeriv ℝ j g (e.symm q)‖ ^ 2) := by
          refine lintegral_mono' (Measure.restrict_mono hsub le_rfl) fun q ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg A), ← mul_pow]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hFb j hj q) 2)
        _ = ENNReal.ofReal (A ^ 2) *
            (a * ∫⁻ w in S, ENNReal.ofReal (‖iteratedFDeriv ℝ j g w‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← setLIntegral_map hS hφ e.symm.continuous.measurable, hmap, Measure.restrict_smul,
            lintegral_smul_measure, smul_eq_mul]
        _ ≤ ENNReal.ofReal (A ^ 2) * (a * (ENNReal.ofReal C₁ * ENNReal.ofReal (M ^ 2))) := by
          gcongr
          exact (henergy f hf θ c j hj).trans (mul_le_mul_right hE _)
        _ = ENNReal.ofReal ((A₂ * M) ^ 2) := by
          rw [mul_pow A₂, hA₂, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (sq_nonneg A), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ha]
          ring
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hF.continuous_iteratedFDeriv hcd).norm.pow 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h1
  have hsup := seedSupBound_of_ball_L2 (EuclideanSpace.basisFun (Fin 5) ℝ) (by simp) m
    (c := q₀) (r₁ := d) (r₂ := 3 * d) (K_χ := Kχ) (M := A₂ * M) (f := F)
    (χ := fun q ↦ b (q - q₀)) hF.contDiffOn (b.contDiff.comp (contDiff_id.sub contDiff_const))
    ?_ ?_ ?_ ?_ hKχ (by positivity) (fun j hj ↦ ?_) hL2 k hk q₀ (mem_ball_self hd)
  · have hcd : ((k : ℕ) : ℕ∞ω) ≤ (m + 3 : ℕ) := by exact_mod_cast hk.trans (Nat.le_add_right m 3)
    have hback : g = Complex.reCLM ∘ (F ∘ e) := by
      funext w
      simp only [F, Function.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_re, e.symm_apply_apply]
    have hcomp : iteratedFDeriv ℝ k (F ∘ e) (θ, 0) =
        (iteratedFDeriv ℝ k F q₀).compContinuousLinearMap fun _ ↦ (e : Slow →L[ℝ] E5) :=
      (e : Slow →L[ℝ] E5).iteratedFDeriv_comp_right hF (θ, 0) hcd
    change ‖iteratedFDeriv ℝ k g (θ, 0)‖ ≤ _
    rw [hback, Complex.reCLM.iteratedFDeriv_comp_left (hF.comp e.contDiff).contDiffAt hcd, hcomp,
      mul_assoc]
    refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (Q * (A₂ * M)) * Pe ^ m := mul_le_mul hsup
        ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hPe hk)) (by positivity) (by positivity)
      _ = _ := by ring
  · refine HasCompactSupport.intro (isCompact_closedBall q₀ (2 * d)) fun q hq ↦ ?_
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right]
    exact (not_le.mp fun h ↦ hq (mem_closedBall_iff_norm.mpr h)).le
  · have hs : support (fun q ↦ b (q - q₀)) ⊆ closedBall q₀ (2 * d) := by
      intro q hq
      have h : q - q₀ ∈ support b := hq
      rw [b.support_eq, mem_ball_zero_iff] at h
      exact mem_closedBall_iff_norm.mpr h.le
    exact (closure_minimal hs isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith only [hd]))
  · intro q hq
    refine b.one_of_mem_closedBall ?_
    exact mem_closedBall_zero_iff.mpr (mem_ball_iff_norm.mp hq).le
  · intro i hi q
    rw [iteratedFDeriv_comp_sub]
    exact hbχ i hi _
  · have hcd : ((j : ℕ) : ℕ∞ω) ≤ (m + 3 : ℕ) := by exact_mod_cast hj
    exact (((hF.continuous_iteratedFDeriv hcd).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall q₀ (3 * d))).mono_set ball_subset_closedBall

/-- Lemma 5.2(i) and Section 6.1: the weight (5.11) aimed at the center of the ball is one there,
and its logarithm varies by at most `A` on the ball. Hence the local square integral is at most
`e^A` times the one with the weight. -/
theorem seedLocalJetEnergy_le_weighted (n : ℕ) (f : Slow → ℝ) (θ : Angles) (ε : ℝ) (N : ℕ)
    {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (c : Space) {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : 0 ≤ B) (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)), DifferentiableAt ℝ (fun u ↦ Real.log
      (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)), ‖fderiv ℝ (fun u ↦ Real.log
      (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y‖ ≤ B) :
    seedLocalJetEnergy n f θ c (2 * r) ≤ ENNReal.ofReal (Real.exp A) *
      ∫⁻ t in closedBall θ (2 * r), ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
        ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) x) * seedHyperbolicJetSq n f t x
          ∂hyperbolicChartVolume :=
  seed_lintegral_ball_le_center_weighted (volume.restrict (closedBall θ (2 * r))) ε N hψ c hr hr1 hB
    hscale hd hgrad fun z ↦ seedHyperbolicJetSq n f z.2 z.1

end Sobolev

end NLW
