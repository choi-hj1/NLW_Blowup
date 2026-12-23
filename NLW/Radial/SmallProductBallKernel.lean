module

public import NLW.Radial.SmallProductBallEnergy
public import NLW.Radial.SmallProductBallSlice
public import NLW.Radial.SmallProductRotation
import all NLW.Radial.JoinedLinearDefsKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages on the ball which commute with the charts

Lemma B.1(iv). An average on the ball is given by a probability measure on small translations `u` of
the torus and small vectors `y`, `A g (θ, x) = ∫ g (θ + u, B(y, -x))`, where `B(·, -x)` is the boost
which takes the origin to `x`. If the law of `y` is invariant under the rotations, then the average
commutes with the hyperbolic charts, with the torus derivatives and with the rotations about the
origin. The bounds of the derivatives of these averages are in `SmallProductBallAverage`. The
averages in one torus variable and over hyperbolic balls are shown to be of this form in
`SmallProductBallBoost`.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Kernel

variable {K : Type*} [MeasurableSpace K]

/-- A probability measure on small translations of the torus and small vectors of the
ball. The law of the vectors is invariant under the rotations, and the average over
the boosts does not increase integrals of nonnegative functions over balls about the
origin, up to an increase of the radius by `s`. -/
structure SmallBallKernel [TopologicalSpace K] (κ : Measure K) (U : K → ℝ × ℝ) (Y : K → Space)
    (s : ℝ) : Prop where
  continuous_torus : Continuous U
  continuous_space : Continuous Y
  near : ∀ k, hyperbolicChartDist (Y k) 0 ≤ s
  rotation : ∀ (R : Space →ₗᵢ[ℝ] Space) (φ : Cell → ℝ), Continuous φ →
    ∫ k, φ (U k, R (Y k)) ∂κ = ∫ k, φ (U k, Y k) ∂κ
  schur : ∀ (r : ℝ) (H : Space → ℝ≥0∞), Measurable H →
    ∫⁻ x in hyperbolicChartClosedBall 0 r, ∫⁻ k, H (joinedHyperboloidBoost (Y k) (-x)) ∂κ
      ∂hyperbolicChartVolume ≤ ∫⁻ x in hyperbolicChartClosedBall 0 (r + s), H x
        ∂hyperbolicChartVolume

/-- The operator `A` is the average for the measure `κ`. -/
@[expose] def SmallKernelAverage (κ : Measure K) (U : K → ℝ × ℝ) (Y : K → Space)
    (A : Ball →ₗ[ℝ] Ball) : Prop :=
  ∀ g z, (A g : Cell → ℝ) z =
    ∫ k, (g : Cell → ℝ) (z.1 + U k, joinedHyperboloidBoost (Y k) (-z.2)) ∂κ

end Kernel

section Family

/-- The family of functions in the average of `g`. -/
@[expose] noncomputable def smallKernelFamily (g : Ball) (x : Cell × Cell) : ℝ :=
  (g : Cell → ℝ) (x.1.1 + x.2.1, joinedHyperboloidBoost x.2.2 (-x.1.2))

theorem contDiff_smallKernelFamily (g : Ball) : ContDiff ℝ ∞ (smallKernelFamily g) :=
  (joinedSmoothAlgebra_contDiff g).comp (((contDiff_fst.comp contDiff_fst).add
    (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_joinedHyperboloidBoost_pair.comp
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst).neg)))

private theorem boost_neg_right (x c : Space) :
    joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c = x := by
  simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)

private theorem boost_isometry (R : Space →ₗᵢ[ℝ] Space) (x c : Space) :
    joinedHyperboloidBoost (R x) (R c) = R (joinedHyperboloidBoost x c) := by
  simp only [joinedHyperboloidBoost, joinedHyperboloidTime, R.inner_map_map, R.norm_map, map_add,
    map_smul]

theorem norm_le_sinh_one {y : Space} {s : ℝ} (hs : s ≤ 1) (h : hyperbolicChartDist y 0 ≤ s) :
    ‖y‖ ≤ Real.sinh 1 := by
  rw [hyperbolicChartDist_zero] at h
  have h₁ := Real.sinh_le_sinh.2 (h.trans hs)
  rwa [Real.sinh_arsinh] at h₁

end Family

section Covariance

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {κ : Measure K} [IsProbabilityMeasure κ] {U : K → ℝ × ℝ} {Y : K → Space} {s : ℝ}
  {A : Ball →ₗ[ℝ] Ball}

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure κ] in
/-- The average commutes with the hyperbolic charts. -/
theorem smallChart_kernelAverage (hK : SmallBallKernel κ U Y s) (hA : SmallKernelAverage κ U Y A)
    (c : Space) (g : Ball) : smallChart c (A g) = A (smallChart c g) :=
  Subtype.ext <| funext fun z => by
    obtain ⟨R, hR⟩ := exists_rotation_boost_comp c z.2
    set p := joinedHyperboloidBoost z.2 (-c) with hp
    have h (k : K) : joinedHyperboloidBoost (joinedHyperboloidBoost (Y k) (-z.2)) (-c) =
        joinedHyperboloidBoost (R (Y k)) (-p) := by
      have h₁ := hR (joinedHyperboloidBoost (Y k) (-z.2))
      rw [boost_neg_right] at h₁
      rw [← h₁, joinedHyperboloidBoost_neg_inverse]
    have hφ : Continuous fun q : Cell =>
        (g : Cell → ℝ) (z.1 + q.1, joinedHyperboloidBoost q.2 (-p)) :=
      (joinedSmoothAlgebra_contDiff g).continuous.comp ((continuous_const.add continuous_fst).prodMk
        ((contDiff_joinedHyperboloidBoost_fixed (-p)).continuous.comp continuous_snd))
    rw [smallChart_apply, hA, hA]
    change ∫ k, (g : Cell → ℝ) (z.1 + U k, joinedHyperboloidBoost (Y k) (-p)) ∂κ =
      ∫ k, (g : Cell → ℝ) (z.1 + U k, joinedHyperboloidBoost (joinedHyperboloidBoost (Y k)
        (-z.2)) (-c)) ∂κ
    simp only [h]
    exact (hK.rotation R _ hφ).symm

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure κ] in
theorem kernelAverage_periodic (hA : SmallKernelAverage κ U Y A) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : A g ∈ smallBallPeriodic := fun i z => by
  rw [hA, hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have h := hg i (z.1 + U k, joinedHyperboloidBoost (Y k) (-z.2))
  refine Eq.trans (congrArg (g : Cell → ℝ) (Prod.ext ?_ ?_)) h
  · exact add_right_comm _ _ _
  · simp

/-- The average commutes with the torus derivatives. -/
theorem kernelAverage_torus (hK : SmallBallKernel κ U Y s) (hA : SmallKernelAverage κ U Y A)
    (t : ℝ × ℝ) (g : Ball) : smallTorusField t (A g) = A (smallTorusField t g) :=
  Subtype.ext <| funext fun z => by
    have h := constant_smallSlice_integral (κ := κ)
      (hK.continuous_torus.prodMk hK.continuous_space) (contDiff_smallKernelFamily g)
      (hA g) (t, 0) z
    rw [hA, smallTorusField, h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    let L : Cell × Cell →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space ∘L
      ContinuousLinearMap.fst ℝ Cell Cell) + (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space ∘L
        ContinuousLinearMap.snd ℝ Cell Cell)
    let B : Cell × Cell → Space := fun x => joinedHyperboloidBoost x.2.2 (-x.1.2)
    have hB : ContDiff ℝ ∞ B := contDiff_joinedHyperboloidBoost_pair.comp
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst).neg)
    set x : Cell × Cell := (z, (U k, Y k)) with hx
    have h₁ : HasFDerivAt (fun x : Cell × Cell => ((L x, B x) : Cell)) (L.prod (fderiv ℝ B x)) x :=
      L.hasFDerivAt.prodMk ((hB.differentiable (by simp)) x).hasFDerivAt
    have h₂ := (((joinedSmoothAlgebra_contDiff g).differentiable (by simp)) (L x, B x)).hasFDerivAt.comp
      x h₁
    have h₃ : fderiv ℝ B x ((t, 0), 0) = 0 := by
      have hline : HasDerivAt (fun r : ℝ => x + r • (((t, 0), 0) : Cell × Cell))
          (((t, 0), 0) : Cell × Cell) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((t, 0), 0) : Cell × Cell)).const_add x
      have h₄ : HasFDerivAt B (fderiv ℝ B x) (x + (0 : ℝ) • (((t, 0), 0) : Cell × Cell)) := by
        rw [zero_smul, add_zero]
        exact ((hB.differentiable (by simp)) x).hasFDerivAt
      have h₅ := h₄.comp_hasDerivAt (0 : ℝ) hline
      have h₆ : (B ∘ fun r : ℝ => x + r • (((t, 0), 0) : Cell × Cell)) = fun _ => B x := by
        funext r
        simp [B]
      rw [h₆] at h₅
      exact h₅.unique (hasDerivAt_const _ _)
    change fderiv ℝ (smallKernelFamily g) x ((t, 0), 0) = (smallTorusField t g : Cell → ℝ) (L x, B x)
    rw [smallTorusField_apply]
    refine (congrArg (fun M : Cell × Cell →L[ℝ] ℝ => M ((t, 0), 0)) h₂.fderiv).trans ?_
    change fderiv ℝ (g : Cell → ℝ) (L x, B x) (L ((t, 0), 0), fderiv ℝ B x ((t, 0), 0)) = _
    rw [h₃]
    simp [L]

private noncomputable def flowIsometry (i : Fin 3) (r : ℝ) : Space →ₗᵢ[ℝ] Space :=
  ⟨(smallFlow i r).toLinearMap, norm_flow i r⟩

private theorem flowIsometry_apply (i : Fin 3) (r : ℝ) (y : Space) :
    flowIsometry i r y = smallFlow i r y := rfl

private theorem hasDerivAt_ballFlow (f : Ball) (θ : ℝ × ℝ) (i : Fin 3) (r : ℝ) (y : Space) :
    HasDerivAt (fun r => (f : Cell → ℝ) (θ, smallFlow i r y))
      (fderiv ℝ (f : Cell → ℝ) (θ, smallFlow i r y) (0, Real.cos r • joinedRotation i y +
        Real.sin r • joinedRotation i (joinedRotation i y))) r :=
  ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (θ, smallFlow i r y)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r θ).prodMk (hasDerivAt_smallFlow i r y))

/-- The average commutes with the scaled rotations about the origin. -/
theorem kernelAverage_rotation (hK : SmallBallKernel κ U Y s) (hA : SmallKernelAverage κ U Y A)
    (S : ℝ) (i : Fin 3) (f : Ball) : joinedAffineDerivation 0 (joinedBallRotation S i) (A f) =
      A (joinedAffineDerivation 0 (joinedBallRotation S i) f) :=
  Subtype.ext <| funext fun ⟨θ, x⟩ => by
    have hf := joinedSmoothAlgebra_contDiff f
    have hd : Continuous (fderiv ℝ (f : Cell → ℝ)) := hf.continuous_fderiv (by simp)
    let y (k : K) : Space := joinedHyperboloidBoost (Y k) (-x)
    have hy : Continuous y :=
      (contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp hK.continuous_space
    have hflow (r : ℝ) : (A f : Cell → ℝ) (θ, smallFlow i r x) =
        ∫ k, (f : Cell → ℝ) (θ + U k, smallFlow i r (y k)) ∂κ := by
      have hφ : Continuous fun q : Cell => (f : Cell → ℝ) (θ + q.1,
          joinedHyperboloidBoost q.2 (-smallFlow i r x)) :=
        hf.continuous.comp ((continuous_const.add continuous_fst).prodMk
          ((contDiff_joinedHyperboloidBoost_fixed _).continuous.comp continuous_snd))
      rw [hA]
      refine (hK.rotation (flowIsometry i r) _ hφ).symm.trans (integral_congr_ae
        (Filter.Eventually.of_forall fun k => congrArg (fun y => (f : Cell → ℝ) (θ + U k, y)) ?_))
      have h := boost_isometry (flowIsometry i r) (Y k) (-x)
      rwa [map_neg] at h
    have h₁ := hasDerivAt_ballFlow (A f) θ i 0 x
    simp only [hflow] at h₁
    have hy' : Continuous fun p : ℝ × K => y p.2 := hy.comp continuous_snd
    have hγ : Continuous fun p : ℝ × K => ((θ + U p.2, smallFlow i p.1 (y p.2)) : Cell) :=
      (continuous_const.add (hK.continuous_torus.comp continuous_snd)).prodMk
        (((continuous_smallFlow i).comp continuous_fst).clm_apply hy')
    have h₂ := hasDerivAt_compact_integral (μ := κ)
      (F := fun (r : ℝ) (k : K) => (f : Cell → ℝ) (θ + U k, smallFlow i r (y k)))
      (F' := fun r k => fderiv ℝ (f : Cell → ℝ) (θ + U k, smallFlow i r (y k))
        (0, Real.cos r • joinedRotation i (y k) +
          Real.sin r • joinedRotation i (joinedRotation i (y k))))
      (hf.continuous.comp hγ) ((hd.comp hγ).clm_apply (continuous_const.prodMk
        (((Real.continuous_cos.comp continuous_fst).smul ((joinedRotation i).continuous.comp
          hy')).add ((Real.continuous_sin.comp continuous_fst).smul
            ((joinedRotation i).continuous.comp ((joinedRotation i).continuous.comp hy'))))))
      (fun r k => hasDerivAt_ballFlow f (θ + U k) i r (y k)) 0
    have h₃ := h₁.unique h₂
    have h₀ (y : Space) : smallFlow i 0 y = y := by
      rw [smallFlow_apply, Real.sin_zero, Real.cos_zero, sub_self, zero_smul, zero_smul, add_zero,
        add_zero]
    simp only [h₀, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h₃
    have hs (g : Ball) (q : ℝ × ℝ) (v : Space) :
        (joinedAffineDerivation 0 (joinedBallRotation S i) g : Cell → ℝ) (q, v) =
          S⁻¹ * fderiv ℝ (g : Cell → ℝ) (q, v) (0, joinedRotation i v) := by
      have h : (0 : Cell) + joinedBallRotation S i (q, v) =
          S⁻¹ • ((0, joinedRotation i v) : Cell) := by
        rw [joinedBallRotation_apply, zero_add, Prod.smul_mk, smul_zero]
      rw [joinedAffineDerivation_apply, h, ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [hs, h₃, hA, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => (hs f _ (y k)).symm)

/-- The average commutes with the letters of the commuted equations. -/
theorem kernelAverage_letter {T : Type*} (hK : SmallBallKernel κ U Y s)
    (hA : SmallKernelAverage κ U Y A) (t : T → ℝ × ℝ) (S : ℝ) (j : T ⊕ Fin 3) (g : Ball) :
    smallBallLetter t S j (A g) = A (smallBallLetter t S j g) := by
  rcases j with i | i
  · exact kernelAverage_torus hK hA _ g
  · exact kernelAverage_rotation hK hA S i g

end Covariance

end NLW
