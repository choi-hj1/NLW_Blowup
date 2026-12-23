module

public import NLW.Acoustic.OuterChartDataJet
public import NLW.Acoustic.OuterChartDataEquation
public import NLW.Angular.LayerActualMotionJets

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inversion of the fast transport on the outgoing charts

Section 4.1, the inverse `∂_Ω⁻¹`: the Fourier bound for `∂_Ω⁻¹` on functions of zero torus mean
gives a primitive of a periodic function minus its mean, which is bounded in the derivatives `∂` and
`ε ∂_s` when the function is: `3n + 18` orders of the function give `n` orders of the primitive.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The torus mean of a chart function, as a function of `s` and `y`. -/
@[expose] noncomputable def outerMean (f : OuterChartPoint → ℝ) (z : OuterChartPoint) : ℝ :=
  angularMean fun θ ↦ f (z.1, (z.2.1, θ))

/-- The primitive for `∂_Ω` of a chart function minus its torus mean. The natural number `J` is the
denominator of the time frequencies. -/
@[expose] noncomputable def outerPrimitive (J : ℕ) (ε : ℝ) (M : OuterChartPoint → ℝ)
    (z : OuterChartPoint) : ℝ :=
  layerMovingDefectPrimitive J 0 (M ∘ outerRescale ε) ((ε⁻¹ * z.1, z.2.1), z.2.2)

private noncomputable def unscaleMap (ε : ℝ) : OuterChartPoint →L[ℝ] ProfilePoint × (ℝ × ℝ) :=
  ((ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters))).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters))

private theorem rescale_unscale {ε : ℝ} (hε : ε ≠ 0) (z : OuterChartPoint) :
    outerRescale ε (unscaleMap ε z) = z := by
  change (ε * (ε⁻¹ * z.1), _) = z
  rw [mul_inv_cancel_left₀ hε]
  rfl

variable {J : ℕ} {ε : ℝ} {M : OuterChartPoint → ℝ}

private theorem rescaled_periodic (hp : OuterChartPeriodic M) :
    (∀ z t, Function.Periodic (fun s ↦ (M ∘ outerRescale ε) (z, (s, t))) (2 * Real.pi)) ∧
      ∀ z s, Function.Periodic (fun t ↦ (M ∘ outerRescale ε) (z, (s, t))) (2 * Real.pi) :=
  ⟨fun z t ↦ hp.first (ε * z.1) z.2 t, fun z s ↦ hp.second (ε * z.1) z.2 s⟩

/-- The primitive is smooth. -/
theorem contDiff_outerPrimitive (hM : ContDiff ℝ ∞ M) (hp : OuterChartPeriodic M) :
    ContDiff ℝ ∞ (outerPrimitive J ε M) :=
  (contDiff_layerMovingDefectPrimitive_of_periodic (P := J) (d := 0)
    (hM.comp (contDiff_outerRescale ε)) (rescaled_periodic hp).1 (rescaled_periodic hp).2).comp
    (unscaleMap ε).contDiff

/-- The primitive is periodic in the two angles. -/
theorem outerPrimitive_periodic : OuterChartPeriodic (outerPrimitive J ε M) := by
  constructor
  · intro t y b a
    simp only [outerPrimitive, layerMovingDefectPrimitive, inwardTemporalCorrector,
      layerFastInverse, latticeReconstruct, latticeSeries]
    congr 1
    exact tsum_congr fun m ↦ congrArg (_ * ·) (lattice_char_periodic_fst 0 b 0 m a)
  · intro t y a b
    simp only [outerPrimitive, layerMovingDefectPrimitive, inwardTemporalCorrector,
      layerFastInverse, latticeReconstruct, latticeSeries]
    congr 1
    exact tsum_congr fun m ↦ congrArg (_ * ·) (lattice_char_periodic_snd 0 a 0 m b)

/-- The derivative along `∂_Ω` recovers the function minus its torus mean. -/
theorem outerDir_outerPrimitive (hJ : 0 < J) (hε : ε ≠ 0) (hM : ContDiff ℝ ∞ M)
    (hp : OuterChartPeriodic M) (z : OuterChartPoint) :
    outerDir (0, (1 / (J : ℝ), Real.sqrt 2 / (J : ℝ))) (outerPrimitive J ε M) z =
      M z - outerMean M z := by
  rcases z with ⟨s, y, θ⟩
  have h := (layerMovingDefectPrimitive_spec hJ 0 (hM.comp (contDiff_outerRescale ε))
    (rescaled_periodic hp).1 (rescaled_periodic hp).2 (ε⁻¹ * s, y)).2 θ
  have hK := contDiff_outerPrimitive (J := J) (ε := ε) hM hp
  have hline : HasDerivAt (fun t : ℝ ↦ ((s, (y, θ + t • (1 / (J : ℝ), Real.sqrt 2 / (J : ℝ)))) :
      OuterChartPoint)) (0, (0, (1 / (J : ℝ), Real.sqrt 2 / (J : ℝ)))) 0 := by
    have h₁ := ((hasDerivAt_id (0 : ℝ)).smul_const
      ((1 / (J : ℝ), Real.sqrt 2 / (J : ℝ)) : ℝ × ℝ)).const_add θ
    rw [one_smul] at h₁
    exact (hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk h₁)
  have hz : (s, (y, θ + (0 : ℝ) • ((1 / (J : ℝ), Real.sqrt 2 / (J : ℝ)) : ℝ × ℝ))) =
      ((s, (y, θ)) : OuterChartPoint) := by rw [zero_smul, add_zero]
  have hd := ((hK.differentiable (by simp) (s, (y, θ))).hasFDerivAt).comp_hasDerivAt_of_eq
    (0 : ℝ) hline hz.symm
  refine (hd.unique h).trans ?_
  have hs (α : ℝ × ℝ) : (M ∘ outerRescale ε) ((ε⁻¹ * s, y), α) = M (s, (y, α)) := by
    change M (ε * (ε⁻¹ * s), (y, α)) = _
    rw [mul_inv_cancel_left₀ hε]
  simp only [hs]
  rfl

/-- A region containing with each point its whole phase torus. -/
@[expose] def IsPhaseTube (Ω : Set OuterChartPoint) : Prop :=
  ∀ z ∈ Ω, ∀ θ : ℝ × ℝ, (z.1, (z.2.1, θ)) ∈ Ω

/-- The primitive of a family with bounded scaled derivatives has bounded
scaled derivatives: `3n + 18` orders of the function give `n` orders of the primitive. -/
theorem OuterBounded.primitive {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}
    {M : P → OuterChartPoint → ℝ} (hM : OuterBounded (n + 2 * (n + 9)) ε Ω M)
    (hp : ∀ i, OuterChartPeriodic (M i)) (hε : ∀ i, ε i ≠ 0) (hΩ : ∀ i, IsPhaseTube (Ω i))
    (J : ℕ) : OuterBounded n ε Ω fun i ↦ outerPrimitive J (ε i) (M i) := by
  obtain ⟨B, hB₀, hB⟩ := hM.nonneg_bound
  refine ⟨fun i ↦ contDiff_outerPrimitive (hM.1 i) (hp i), ?_⟩
  set N := n + 2 * (n + 9)
  set S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  set A := (2 : ℝ) ^ n * (1 * (3 ^ n * (((J : ℝ) * (2 ^ (n + 9) * (2 ^ (n + 9) *
    (2 ^ (n + 9) * (5 ^ N * B))))) * S)))
  have hS : 0 ≤ S := tsum_nonneg fun q ↦ pow_nonneg (inv_nonneg.mpr
    (zero_le_one.trans (one_le_lattice_weight q))) _
  have hA : 0 ≤ A := by positivity
  refine ⟨A * 8 ^ n, fun w hw i z hz ↦ ?_⟩
  set q := unscaleMap (ε i) z
  have hzq : outerRescale (ε i) q = z := rescale_unscale (hε i) z
  have hs := (hM.1 i).comp (contDiff_outerRescale (ε i))
  have hr := rescaled_periodic (ε := ε i) (hp i)
  have hjets (θ : ℝ × ℝ) : LayerMovingJetLE N (q.1, θ) (M i ∘ outerRescale (ε i)) (5 ^ N * B) := by
    intro k hk
    have hmem : outerRescale (ε i) (q.1, θ) ∈ Ω i := by
      have h : outerRescale (ε i) (q.1, θ) = (z.1, (z.2.1, θ)) := by
        change (ε i * ((ε i)⁻¹ * z.1), _) = _
        rw [mul_inv_cancel_left₀ (hε i)]
        rfl
      rw [h]
      exact hΩ i z hz θ
    refine (norm_iteratedFDeriv_rescale_le (hM.1 i) hB₀ fun u hu ↦
      hB u (by omega) i _ hmem).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hB₀
  have hone : LayerMovingJetLE n q (fun z : ProfilePoint × (ℝ × ℝ) ↦
      (fun _ : ℝ ↦ (1 : ℝ)) z.1.1) 1 := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      simp
  have hcor := layer_actual_motion_correction_jets (P := J) (d := 0) (n := n) hs hr.1 hr.2
    (χ := fun _ ↦ 1) contDiff_const q (mul_nonneg (by positivity) hB₀) zero_le_one
    (fun θ _ ↦ hjets θ) hone
  have hfun : layerActualMotionCorrection J 0 (fun _ ↦ 1) (M i ∘ outerRescale (ε i)) =
      outerPrimitive J (ε i) (M i) ∘ outerRescale (ε i) := by
    funext p
    change 1 * layerMovingDefectPrimitive J 0 (M i ∘ outerRescale (ε i)) p =
      layerMovingDefectPrimitive J 0 (M i ∘ outerRescale (ε i))
        (((ε i)⁻¹ * (ε i * p.1.1), p.1.2), p.2)
    rw [one_mul, inv_mul_cancel_left₀ (hε i)]
  rw [hfun] at hcor
  have hK := contDiff_outerPrimitive (J := J) (ε := ε i) (hM.1 i) (hp i)
  have hword := outerChartWord_rescale (ε i) hK w q
  rw [hzq] at hword
  rw [← hword]
  refine (abs_outerChartWord_le_iteratedFDeriv (hK.comp (contDiff_outerRescale (ε i))) w
    norm_outerRescaledLetter_le q).trans ?_
  exact mul_le_mul (hcor w.length hw) (pow_le_pow_right₀ (by norm_num) hw) (by positivity) hA

end NLW
