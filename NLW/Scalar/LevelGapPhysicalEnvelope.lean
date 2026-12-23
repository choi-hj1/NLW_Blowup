module

public import NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelGapSymbolCurves

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem levelGapShiftAmplitude_local_bound_quadratic
    {K : Set Space} (hK : IsCompact K)
    {f : ℝ × (Space × Space) → ℂ} {e : ℝ × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hKext : ∀ t y ξ, y ∉ K → f (t, y, ξ) = e (t, ξ))
    {a r : ℝ} {F : Set Space} (hF : IsCompact F)
    (hzero : ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Metric.ball a r, ∀ z ξ,
      ‖levelGapShiftAmplitude (fun y ν ↦ f (t, y, ν)) (fun ν ↦ e (t, ν)) z ξ‖ ≤
        levelGapShiftEnvelope 3 K C C z := by
  let G (p : (ℝ × Space) × Space) := f (p.1.1, p.2, p.1.2) - e p.1
  have hG : ContDiff ℝ ∞ G :=
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd))).sub
      (he.comp contDiff_fst)
  have hgK (p : ℝ × Space) : tsupport (fun y ↦ G (p, y)) ⊆ K :=
    closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (sub_eq_zero.mpr (hKext p.1 y p.2 hn))) hK.isClosed
  have hJ := (isCompact_closedBall a r).prod hF
  obtain ⟨C, hC, hj⟩ := exists_uniform_spatial_jet_of_compact_parameters hJ hK
    (fun _ _ ↦ hG.contDiffAt) (fun p _ ↦ hgK p) 6
  obtain ⟨D, hD⟩ := hJ.exists_bound_of_continuousOn he.continuous.continuousOn
  refine ⟨C + max D 0, by positivity, ?_⟩
  intro t ht z ξ
  apply norm_levelGapShiftAmplitude_le hK
  · intro ν
    have hh : ContDiff ℝ ∞ (fun y : Space ↦ G ((t, ν), y)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    exact hh.of_le (by simp)
  · intro ν
    exact hgK (t, ν)
  · intro m hm y ν
    by_cases hν : ν ∈ F
    · exact (hj (t, ν) ⟨Metric.ball_subset_closedBall ht, hν⟩ m hm y).trans
        (le_add_of_nonneg_right (le_max_right _ _))
    · have hz : (fun x ↦ f (t, x, ν) - e (t, ν)) = 0 := by
        funext x
        rw [(hzero t ht ν hν).1 x, (hzero t ht ν hν).2, sub_zero, Pi.zero_apply]
      rw [hz, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  · intro ν
    by_cases hν : ν ∈ F
    · exact (hD (t, ν) ⟨Metric.ball_subset_closedBall ht, hν⟩).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left hC))
    · rw [(hzero t ht ν hν).2, norm_zero]
      positivity

theorem exists_levelGapPhysicalAmplitude_quadratic_envelope
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {j : Fin 3} {l u c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hP : ContDiff ℝ ∞ (levelGapProfiles V S χ j))
    (hs : ∀ k ∉ Icc l u, ∀ θ, levelGapProfiles V S χ j (k, θ) = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) (i k : Fin 2) :
    ∀ t, Measurable (Function.uncurry (levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t)) ∧
      ∃ A : Space → ℝ,
        Integrable (fun z ↦ A z * japaneseBracket z ^ (2 : ℝ)) (volume + Measure.dirac 0) ∧
        ∀ z ξ, ‖levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t z ξ‖ ≤ A z := by
  let f (p : ℝ × (Space × Space)) :=
    (levelGapPhysicalProfile V S χ j B H θ p.1 p.2.1 p.2.2 i k : ℂ)
  let e (p : ℝ × Space) := f (p.1, y₀, p.2)
  have hg := (contDiff_levelGapPhysicalProfile hl hP
    (fun k hk θ ↦ hs k (fun h ↦ (not_le_of_gt hk) h.1) θ) hB hH hθ).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hg i) k)
  have he : ContDiff ℝ ∞ e := hf.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hE (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = e (t, ξ) := by
    simp only [f, e, levelGapPhysicalProfile, hExt t y hy]
  have hz (a : ℝ) : ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0 := by
    obtain ⟨r, hr, F, hF, hbound⟩ := exists_levelGapAngularRadius_outer_support
      (u := u) hc hH.continuous hHp hell a
    refine ⟨r, hr, F, hF, fun t ht ξ hξ ↦ ?_⟩
    have hz (y : Space) : f (t, y, ξ) = 0 := by
      simp only [f, levelGapPhysicalProfile,
        hs _ (fun h ↦ (not_le_of_gt (hbound t ht ξ hξ y)) h.2),
        Matrix.zero_apply, Complex.ofReal_zero]
    exact ⟨hz, hz y₀⟩
  obtain ⟨_, _, _, _, _, _, _, hmeas⟩ :=
    exists_levelGapPhysicalWeylCurve hl hc hP hs hK y₀ hB hH hθ hHp hell hExt i k
  intro t
  refine ⟨(hmeas t).1, ?_⟩
  obtain ⟨r, hr, F, hF, hzero⟩ := hz t
  obtain ⟨C, hC, hbound⟩ := levelGapShiftAmplitude_local_bound_quadratic hK hf he hE hF hzero
  let A := levelGapShiftEnvelope 3 K C C
  refine ⟨A, ?_, ?_⟩
  · have hmoment : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 : ℕ))
        (volume + Measure.dirac 0) :=
      (levelGapShiftEnvelope_moment (n := 3) (d := 2) (K := K) (by decide) hC hC).1
    have hA : Measurable A := measurable_levelGapShiftEnvelope 3 K C C
    have hAn (z : Space) : 0 ≤ A z := levelGapShiftEnvelope_nonneg 3 K hC hC z
    have hbr (z : Space) : japaneseBracket z ≤ 1 + ‖z‖ := by
      change Real.sqrt (1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith only [norm_nonneg z]
    simp only [show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) from fun x => by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]; simp only [Real.rpow_natCast]]
    refine hmoment.mono_nonneg
      (hA.mul (((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 2).measurable)
        |>.aestronglyMeasurable) ?_ ?_
    · exact Filter.Eventually.of_forall (fun z ↦ mul_nonneg (hAn z) (sq_nonneg _))
    · exact Filter.Eventually.of_forall (fun z ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (japaneseBracket_pos z).le (hbr z) 2) (hAn z))
  · exact hbound t (Metric.mem_ball_self hr)

end NLW
