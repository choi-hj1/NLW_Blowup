module

public import NLW.Scalar.LevelGapPhysicalAdjointEstimate
public import NLW.Scalar.LevelGapFrozenPositivity
import all NLW.Scalar.LevelGapPhysicalEnvelope
import all NLW.Scalar.LevelGapStrongDerivative

/-! # Principal rows in the physical scalar level gap -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Matrix
  Matrix.Norms.Elementwise SchwartzMap ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The coordinate entries determine the physical cutoff metric uniquely. -/
theorem eq_levelScheduleMetric_of_apply_single
    {g : Fin 3 → Fin 3 → ST → ℝ} {m : ST → LevelMetric}
    (hm : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i) :
    m = fun x ↦ levelScheduleMetric g x.1 x.2 := by
  funext x
  apply DFunLike.ext'_iff.mpr
  change ⇑((m x).toLinearMap) = ⇑((levelScheduleMetric g x.1 x.2).toLinearMap)
  apply congrArg (fun L : Space →ₗ[ℝ] Space ↦ (L : Space → Space))
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro j
  ext i
  change m x (EuclideanSpace.basisFun (Fin 3) ℝ j) i =
    levelScheduleMetric g x.1 x.2 (EuclideanSpace.basisFun (Fin 3) ℝ j) i
  rw [EuclideanSpace.basisFun_apply]
  refine (hm i j x).symm.trans ?_
  change g i j x = levelScheduleMetric g x.1 x.2 (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i
  rw [levelScheduleMetric, Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- The stage margin gives positivity on the closed support of the cutoff. -/
theorem posDef_levelGap_on_cutoff
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ} {l u : ℝ}
    (hχs : ∀ k ∉ Icc l u, χ k = 0)
    (hP : ContDiff ℝ ∞ P) (hsym : ∀ θ, (P θ).IsSymm)
    (hgap : ∀ k ∈ Icc l u, ∀ θ (x : Fin 2 → ℝ),
      let A := annularHillGenerator k (V₀ θ)
      2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv P θ + Aᵀ * P θ + P θ * A) *ᵥ x)) :
    ∀ k ∈ tsupport χ, ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef := by
  have hsupport : tsupport χ ⊆ Icc l u :=
    closure_minimal (fun k hk ↦ by by_contra hs; exact hk (hχs k hs)) isClosed_Icc
  intro k hk θ
  exact posDef_annularEnergyMatrix_of_frozen_covariant_bound
    (hP.differentiable (by simp) θ) hsym (hgap k (hsupport hk) θ)

/-- The fast derivative, test, and the two square-factor profiles in a physical slice. -/
@[expose] def levelGapPrincipalProfiles (V₀ : ℝ → ℝ) (P : ℝ → Mat) (χ : ℝ → ℝ)
    (m : ST → LevelMetric) (H θ : ℝ → ℝ) (t : ℝ) : Fin 4 → Space → Space → Mat :=
  ![levelGapPhysicalProfile V₀ (deriv P) χ 0 m H θ t,
    levelGapPhysicalProfile V₀ P χ 0 m H θ t,
    levelGapPhysicalProfile V₀ P χ 1 m H θ t,
    levelGapPhysicalProfile V₀ P χ 2 m H θ t]

private theorem fourier_physical_gap_slice_rows (p₁ p₂ : 𝓢(ST, ℂ)) (t : ℝ) :
    let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let f : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ t), 𝓕 (physicalGapSchwartzSlice p₂ t)]
    ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j := by
  intro z f j
  have he (p : 𝓢(ST, ℂ)) : (T (spacetimeSchwartzSliceL2 p t) : L²) =ᵐ[volume]
      (𝓕 (physicalGapSchwartzSlice p t) : Sc) := by
    have hs : spacetimeSchwartzSliceL2 p t = (physicalGapSchwartzSlice p t).toLp 2 volume := by
      apply Lp.ext
      exact (memLp_spacetimeSchwartz_slice p t).coeFn_toLp.trans
        (((physicalGapSchwartzSlice p t).coeFn_toLp two_ne_zero volume).trans
          (.of_forall (physicalGapSchwartzSlice_apply p t))).symm
    rw [hs]
    change (𝓕 ((physicalGapSchwartzSlice p t).toLp 2 volume) : L²) =ᵐ[volume] _
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 (physicalGapSchwartzSlice p t) : Sc).coeFn_toLp two_ne_zero volume
  fin_cases j
  · exact he p₁
  · exact he p₂

private theorem exists_principal_rows_of_slice_envelopes
    (h δ t : ℝ) (V₀ : ℝ → ℝ) {P : ℝ → Mat} {χ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (g : Fin 3 → Fin 3 → ST → ℝ) (y₀ : Space) (g₁ : Fin 3 → Fin 3 → Sc)
    (hg : ∀ i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ i j y)
    (hmetric : ∀ y (ν : Space), 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j)
    (f : Fin 2 → Sc) (z : GapL²) (Qfast : Blocks)
    (hf : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let prof := levelGapPrincipalProfiles V₀ P χ m H θ t
    let a := annularHillMatrixKernel (H t) (V₀ (θ t)) (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁
    let W := fun k ↦ levelGapPhysicalMatrixKernel (prof k) y₀
    let F := gapPrincipalAmplitude (W 0) a (W 1) (W 2) (W 3)
    let σ := gapPrincipalMeasure (W 0) a (W 1) (W 2) (W 3)
    (∀ i j (v : L²), Qfast i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m H θ y₀ i j t) v) →
    (∀ k i j ξ, ContDiff ℝ 8 (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ k i j ξ, HasCompactSupport (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ ξ i j, Integrable (fun s ↦ a.amplitude s ξ i j) a.measure) →
    (∀ k ξ i j, Integrable (fun s ↦ (W k).amplitude s ξ i j) (W k).measure) →
    (∀ k i j, Measurable (Function.uncurry fun s ξ ↦ F k s ξ i j)) →
    (∀ k, ∃ E : Space × Space → ℝ, Measurable E ∧ Integrable E (σ k) ∧
      (∀ s, 0 ≤ E s) ∧ (∀ i j s ξ, ‖F k s ξ i j‖ ≤ E s)) →
    ∃ p : Fin 4 → GapL²,
      (∀ j i, (T (physicalGapRow (p j) i) : L²) =ᵐ[volume]
        (gapOrderedFactors a (W 1) (W 2) (W 3) j).1.principalProductAction
          (gapOrderedFactors a (W 1) (W 2) (W 3) j).2 (fun k ↦ f k) i) ∧
      inner ℝ z (levelGapWeylBlock Qfast z + p 0 + p 1) = inner ℝ z (p 2 + p 3) := by
  intro H θ m prof a W F σ hQ hp hc ha hW hFm hE
  let zfast := levelGapWeylBlock Qfast z
  have hfast := fourier_physical_gap_weyl_block_rows (W 0) Qfast hQ z
    (fun j ↦ (f j).continuous.measurable) hf
  have h₀fast (i : Fin 2) : (T (physicalGapRow zfast i) : L²) =ᵐ[volume]
      fun ξ ↦ ∑ j, ∫ s : Space × Space,
        F 0 s (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) i j * f j (ξ - (s.1 + s.2)) ∂(σ 0) := by
    refine (hfast i).trans (.of_forall fun ξ ↦ ?_)
    unfold GapMatrixShiftKernel.action
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (level_gap_pair_action_dirac_zero (W 0).measure
      (fun s η ↦ (W 0).amplitude s η i j) (f j)).symm ξ
  choose E hEm hEi hEn hEb using hE
  obtain ⟨p, hp', hcancel⟩ := exists_physical_gap_fast_clock_principal_rows h δ t V₀ hP hpos
    g y₀ (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁ hg hmetric f z zfast (hf 0) (hf 1)
    hp hc ha hW hFm E hEm hEi hEn hEb h₀fast
  exact ⟨p, physical_gap_principal_rows_of_fast_clock_action (W 0) a (W 1) (W 2) (W 3)
    f zfast p hp', hcancel⟩

private theorem physical_profile_principal_data
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ} {j : Fin 3}
    {l u ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hp : ContDiff ℝ ∞ (levelGapProfiles V₀ P χ j))
    (hχs : ∀ k ∉ Icc l u, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} {H θ : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀)) (t : ℝ) :
    let p := levelGapPhysicalProfile V₀ P χ j m H θ t
    let W := levelGapPhysicalMatrixKernel p y₀
    (∀ i j ξ, ContDiff ℝ 8 (fun y ↦ (p y ξ i j : ℂ) - (p y₀ ξ i j : ℂ))) ∧
    (∀ i j ξ, HasCompactSupport (fun y ↦ (p y ξ i j : ℂ) - (p y₀ ξ i j : ℂ))) ∧
    (∀ i j, Measurable (Function.uncurry fun s ξ ↦ W.amplitude s ξ i j)) ∧
    ∃ (A : Space → ℝ) (R : ℝ), Measurable A ∧ Integrable A W.measure ∧
      (∀ s, 0 ≤ A s) ∧ (∀ i j s ξ, ‖W.amplitude s ξ i j‖ ≤ A s) ∧
      (∀ i j s ξ, W.amplitude s ξ i j ≠ 0 → H t * ‖ξ‖ ≤ R) := by
  intro p W
  have hcut : ∀ k ∉ Icc l u, ∀ θ, levelGapProfiles V₀ P χ j (k, θ) = 0 :=
    fun k hk θ ↦ levelGapProfiles_eq_zero_of_cutoff_zero (hχs k hk) j θ
  obtain ⟨r, hr, F, hF, hrad⟩ := exists_levelGapAngularRadius_outer_support
    (u := u) hε hH.continuous hHp hell t
  obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall (0 : Space)
  let f (i k : Fin 2) (x : ℝ × (Space × Space)) :=
    (levelGapPhysicalProfile V₀ P χ j m H θ x.1 x.2.1 x.2.2 i k : ℂ)
  let e (i k : Fin 2) (x : ℝ × Space) := f i k (x.1, y₀, x.2)
  have hg := (contDiff_levelGapPhysicalProfile hl hp
    (fun k hk θ ↦ hcut k (fun hs ↦ (not_le_of_gt hk) hs.1) θ) hm hH hθ).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hf (i k : Fin 2) : ContDiff ℝ ∞ (f i k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hg i) k)
  have he (i k : Fin 2) : ContDiff ℝ ∞ (e i k) := (hf i k).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hE (i k : Fin 2) (s : ℝ) (y ξ : Space) (hy : y ∉ K) :
      f i k (s, y, ξ) = e i k (s, ξ) := by
    simp only [f, e, levelGapPhysicalProfile, hExt s y hy]
  have hz (i k : Fin 2) (s : ℝ) (hs : s ∈ Metric.ball t r) (ξ : Space) (hξ : ξ ∉ F)
      (y : Space) : f i k (s, y, ξ) = 0 := by
    simp only [f, levelGapPhysicalProfile,
      hcut _ (fun h ↦ (not_le_of_gt (hrad s hs ξ hξ y)) h.2),
      Matrix.zero_apply, Complex.ofReal_zero]
  have hb (i k : Fin 2) := levelGapShiftAmplitude_local_bound_quadratic hK (hf i k) (he i k)
    (hE i k) hF (fun s hs ξ hξ ↦ ⟨hz i k s hs ξ hξ, hz i k s hs ξ hξ y₀⟩)
  choose C hC hbound using hb
  let A (s : Space) := ∑ i, ∑ k, levelGapShiftEnvelope 3 K (C i k) (C i k) s
  refine ⟨?_, ?_, ?_, A, H t * R, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k ξ
    exact (((hf i k).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).sub
      contDiff_const).of_le (by simp)
  · intro i k ξ
    exact HasCompactSupport.of_support_subset_isCompact hK (fun y hy ↦ by
      by_contra hn
      exact hy (sub_eq_zero.mpr (hE i k t y ξ hn)))
  · intro i k
    exact (exists_levelGapPhysicalAmplitude_quadratic_envelope hl hε hp hcut
      hK y₀ hm hH hθ hHp hell hExt i k t).1
  · exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_levelGapShiftEnvelope 3 K (C i k) (C i k)
  · refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
    change Integrable _ Σ
    simpa only [pow_zero, mul_one] using
      (levelGapShiftEnvelope_moment (n := 3) (d := 0) (K := K) (by decide) (hC i k) (hC i k)).1
  · exact fun s ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      levelGapShiftEnvelope_nonneg 3 K (hC i k) (hC i k) s
  · intro i k s ξ
    refine (hbound i k t (Metric.mem_ball_self hr) s ξ).trans ?_
    exact (Finset.single_le_sum (fun k _ ↦ levelGapShiftEnvelope_nonneg 3 K (hC i k) (hC i k) s)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        levelGapShiftEnvelope_nonneg 3 K (hC i k) (hC i k) s) (Finset.mem_univ i))
  · intro i k s ξ hn
    have hξ : ξ ∈ F := by
      by_contra hξ
      apply hn
      change levelGapShiftAmplitude (fun y ν ↦ f i k (t, y, ν)) (fun ν ↦ e i k (t, ν)) s ξ = 0
      simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude,
        hz i k t (Metric.mem_ball_self hr) ξ hξ, e, sub_zero]
      simp only [Real.fourier_eq', smul_zero, integral_zero, ite_self]
    have hnorm : ‖ξ‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hξ
    exact mul_le_mul_of_nonneg_left hnorm (hHp t).le

private theorem measurable_principal_product (a b : GapMatrixShiftKernel)
    (ha : ∀ i j, Measurable (Function.uncurry fun s ξ ↦ a.amplitude s ξ i j))
    (hb : ∀ i j, Measurable (Function.uncurry fun s ξ ↦ b.amplitude s ξ i j)) (i j : Fin 2) :
    Measurable (Function.uncurry fun (s : Space × Space) ξ ↦
      (a.amplitude s.1 ξ * b.amplitude s.2 ξ) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((ha i k).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hb k j).comp (measurable_fst.snd.prodMk measurable_snd))

private theorem measurable_principal_adjoint (a : GapMatrixShiftKernel)
    (ha : ∀ i j, Measurable (Function.uncurry fun s ξ ↦ a.amplitude s ξ i j)) (i j : Fin 2) :
    Measurable (Function.uncurry fun s ξ ↦ a.adjoint.amplitude s ξ i j) := by
  exact Complex.continuous_conj.measurable.comp
    ((ha j i).comp (measurable_fst.neg.prodMk measurable_snd))

private theorem integrable_principal_reflection (a : GapMatrixShiftKernel) {A : Space → ℝ}
    (hA : Integrable A a.measure) : Integrable (fun s ↦ A (-s)) a.adjoint.measure := by
  change Integrable (fun s ↦ A (-s)) (a.measure.map (MeasurableEquiv.neg Space))
  rw [(MeasurableEquiv.neg Space).measurableEmbedding.integrable_map_iff]
  simpa only [Function.comp_def, MeasurableEquiv.neg_apply, neg_neg] using hA

private theorem integrable_principal_entry (a : GapMatrixShiftKernel) (ξ : Space) (i j : Fin 2)
    (hm : Measurable (Function.uncurry fun s ξ ↦ a.amplitude s ξ i j))
    {A : Space → ℝ} (hA : Integrable A a.measure)
    (hb : ∀ s, ‖a.amplitude s ξ i j‖ ≤ A s) :
    Integrable (fun s ↦ a.amplitude s ξ i j) a.measure :=
  hA.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall hb)

private theorem exists_gap_principal_envelopes
    (fast a q c r : GapMatrixShiftKernel) {H R : ℝ} (hH : 0 ≤ H)
    (A : Space → ℝ) (W : Fin 4 → GapMatrixShiftKernel) (E : Fin 4 → Space → ℝ)
    (hW : W = ![fast, q, c, r])
    (hAm : Measurable A) (hAi : Integrable A a.measure) (hAn : ∀ s, 0 ≤ A s)
    (ha : ∀ i j s ξ, ‖a.amplitude s ξ i j‖ ≤ A s * (1 + H * ‖ξ‖) ^ 2)
    (hEm : ∀ k, Measurable (E k)) (hEi : ∀ k, Integrable (E k) (W k).measure)
    (hEn : ∀ k s, 0 ≤ E k s) (hEb : ∀ k i j s ξ, ‖(W k).amplitude s ξ i j‖ ≤ E k s)
    (hEs : ∀ k i j s ξ, (W k).amplitude s ξ i j ≠ 0 → H * ‖ξ‖ ≤ R) :
    ∀ k, ∃ D : Space × Space → ℝ, Measurable D ∧
      Integrable D (gapPrincipalMeasure fast a q c r k) ∧ (∀ s, 0 ≤ D s) ∧
      (∀ i j s ξ, ‖gapPrincipalAmplitude fast a q c r k s ξ i j‖ ≤ D s) := by
  subst W
  let D (B C : Space → ℝ) (s : Space × Space) := 2 * (1 + R) ^ 2 * (B s.1 * C s.2)
  have hDm (B C : Space → ℝ) (hB : Measurable B) (hC : Measurable C) : Measurable (D B C) :=
    measurable_const.mul ((hB.comp measurable_fst).mul (hC.comp measurable_snd))
  have hDn (B C : Space → ℝ) (hB : ∀ s, 0 ≤ B s) (hC : ∀ s, 0 ≤ C s) (s : Space × Space) :
      0 ≤ D B C s := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (hB _) (hC _))
  have hAdj {b : GapMatrixShiftKernel} {B : Space → ℝ}
      (hb : ∀ i j s ξ, ‖b.amplitude s ξ i j‖ ≤ B s * (1 + H * ‖ξ‖) ^ 2)
      (i j : Fin 2) (s ξ : Space) :
      ‖b.adjoint.amplitude s ξ i j‖ ≤ B (-s) * (1 + H * ‖ξ‖) ^ 2 := by
    change ‖conj (b.amplitude (-s) ξ j i)‖ ≤ _
    rw [Complex.norm_conj]
    exact hb j i (-s) ξ
  have hPoly (k : Fin 4) (i j : Fin 2) (s ξ : Space) :
      ‖(![fast, q, c, r] k).amplitude s ξ i j‖ ≤ E k s * (1 + H * ‖ξ‖) ^ 2 :=
    (hEb k i j s ξ).trans (le_mul_of_one_le_right (hEn k s)
      (one_le_pow₀ (by linarith only [mul_nonneg hH (norm_nonneg ξ)])))
  intro k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> decide
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun s ↦ E 0 s.1, (hEm 0).comp measurable_fst, ?_, fun s ↦ hEn 0 s.1,
      fun i j s ξ ↦ hEb 0 i j s.1 ξ⟩
    change Integrable _ (fast.measure.prod (Measure.dirac 0))
    have hi : Integrable (E 0) fast.measure := hEi 0
    simpa only [mul_one] using hi.mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : Space ↦ (1 : ℝ)) (Measure.dirac 0))
  · let B := fun s ↦ A (-s)
    obtain ⟨hi, _, hb⟩ := level_gap_compact_principal_product_envelope q a.adjoint hH
      (E 1) B (hEn 1) (fun s ↦ hAn (-s)) (hEi 1) (integrable_principal_reflection a hAi)
      (hEb 1) (hAdj ha) (hEs 1)
    have hbi : Integrable (D B (E 1)) (a.adjoint.measure.prod q.measure) :=
      ((integrable_principal_reflection a hAi).mul_prod (hEi 1)).const_mul _
    exact ⟨D B (E 1), hDm B (E 1) (hAm.comp measurable_neg) (hEm 1), hbi,
      hDn B (E 1) (fun s ↦ hAn (-s)) (hEn 1), fun i j s ξ ↦ by
        change ‖(a.adjoint.amplitude s.1 ξ * q.amplitude s.2 ξ) i j‖ ≤ _
        simpa only [D, mul_comm (E 1 s.2) (B s.1)] using hb i j (s.2, s.1) ξ⟩
  · obtain ⟨hi, hb, _⟩ := level_gap_compact_principal_product_envelope q a hH
      (E 1) A (hEn 1) hAn (hEi 1) hAi (hEb 1) ha (hEs 1)
    exact ⟨D (E 1) A, hDm _ _ (hEm 1) hAm, hi, hDn _ _ (hEn 1) hAn, hb⟩
  · let B := fun s ↦ E 2 (-s)
    obtain ⟨_, _, hb⟩ := level_gap_compact_principal_product_envelope c c.adjoint hH
      (E 2) B (hEn 2) (fun s ↦ hEn 2 (-s)) (hEi 2) (integrable_principal_reflection c (hEi 2))
      (hEb 2) (hAdj (hPoly 2)) (hEs 2)
    have hi : Integrable (D B (E 2)) (c.adjoint.measure.prod c.measure) :=
      ((integrable_principal_reflection c (hEi 2)).mul_prod (hEi 2)).const_mul _
    exact ⟨D B (E 2), hDm _ _ ((hEm 2).comp measurable_neg) (hEm 2), hi,
      hDn _ _ (fun s ↦ hEn 2 (-s)) (hEn 2), fun i j s ξ ↦ by
        change ‖(-(c.adjoint.amplitude s.1 ξ * c.amplitude s.2 ξ)) i j‖ ≤ _
        simpa only [Matrix.neg_apply, norm_neg, D, mul_comm (E 2 s.2) (B s.1)] using hb i j (s.2, s.1) ξ⟩
  · let B := fun s ↦ E 3 (-s)
    obtain ⟨_, _, hb⟩ := level_gap_compact_principal_product_envelope r r.adjoint hH
      (E 3) B (hEn 3) (fun s ↦ hEn 3 (-s)) (hEi 3) (integrable_principal_reflection r (hEi 3))
      (hEb 3) (hAdj (hPoly 3)) (hEs 3)
    have hi : Integrable (D B (E 3)) (r.adjoint.measure.prod r.measure) :=
      ((integrable_principal_reflection r (hEi 3)).mul_prod (hEi 3)).const_mul _
    exact ⟨D B (E 3), hDm _ _ ((hEm 3).comp measurable_neg) (hEm 3), hi,
      hDn _ _ (fun s ↦ hEn 3 (-s)) (hEn 3), fun i j s ξ ↦ by
        change ‖(-(r.adjoint.amplitude s.1 ξ * r.amplitude s.2 ξ)) i j‖ ≤ _
        simpa only [Matrix.neg_apply, norm_neg, D, mul_comm (E 3 s.2) (B s.1)] using hb i j (s.2, s.1) ξ⟩

/-- Proof of Lemma 9.4: a physical slice has the four common-midpoint principal rows, with their
Fourier representatives and the fast-clock pairing identity. -/
theorem exists_physical_gap_principal_rows
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (t : ℝ)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ} {l u ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hprofiles : ∀ j, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ j))
    (hχs : ∀ k ∉ Icc l u, χ k = 0)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    (g : Fin 3 → Fin 3 → ST → ℝ) {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hmetric : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    (g₁ : Fin 3 → Fin 3 → Sc)
    (hg : ∀ i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ i j y)
    (f : Fin 2 → Sc) (z : GapL²) (Qfast : Blocks)
    (hf : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hQfast : ∀ i j (v : L²), Qfast i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let a := annularHillMatrixKernel (H t) (V₀ (θ t)) (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁
    let W := fun k ↦ levelGapPhysicalMatrixKernel (levelGapPrincipalProfiles V₀ P χ m H θ t k) y₀
    ∃ p : Fin 4 → GapL²,
      (∀ j i, (T (physicalGapRow (p j) i) : L²) =ᵐ[volume]
        (gapOrderedFactors a (W 1) (W 2) (W 3) j).1.principalProductAction
          (gapOrderedFactors a (W 1) (W 2) (W 3) j).2 (fun k ↦ f k) i) ∧
      inner ℝ z (levelGapWeylBlock Qfast z + p 0 + p 1) = inner ℝ z (p 2 + p 3) := by
  have hm_eq := eq_levelScheduleMetric_of_apply_single hmetric
  subst m
  intro H θ a W
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hθ := contDiff_levelGapFastPhase hh hδ
  have hfprof : ContDiff ℝ ∞ (levelGapProfiles V₀ (deriv P) χ 0) :=
    ((hχ.comp contDiff_fst).pow 2).smul ((contDiff_infty_iff_deriv.mp hP).2.comp contDiff_snd)
  let m : ST → LevelMetric := fun x ↦ levelScheduleMetric g x.1 x.2
  let prof := levelGapPrincipalProfiles V₀ P χ m H θ t
  have hdata (k : Fin 4) :
      (∀ i j ξ, ContDiff ℝ 8 (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) ∧
      (∀ i j ξ, HasCompactSupport (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) ∧
      (∀ i j, Measurable (Function.uncurry fun s ξ ↦ (W k).amplitude s ξ i j)) ∧
      ∃ (A : Space → ℝ) (R : ℝ), Measurable A ∧ Integrable A (W k).measure ∧
        (∀ s, 0 ≤ A s) ∧ (∀ i j s ξ, ‖(W k).amplitude s ξ i j‖ ≤ A s) ∧
        (∀ i j s ξ, (W k).amplitude s ξ i j ≠ 0 → H t * ‖ξ‖ ≤ R) := by
    have hh' {S : ℝ → Mat} {j : Fin 3} (hp : ContDiff ℝ ∞ (levelGapProfiles V₀ S χ j)) :=
      physical_profile_principal_data hl hε hp hχs hK y₀ hm hH hθ hHp hell hExt t
    fin_cases k
    · exact hh' hfprof
    · exact hh' (hprofiles 0)
    · exact hh' (hprofiles 1)
    · exact hh' (hprofiles 2)
  choose E R hEm hEi hEn hEb hEs using fun k ↦ (hdata k).2.2.2
  have hEs' (k i j) (s ξ : Space) (hn : (W k).amplitude s ξ i j ≠ 0) :
      H t * ‖ξ‖ ≤ ∑ k, max 0 (R k) :=
    ((hEs k i j s ξ hn).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (R k)) (Finset.mem_univ k))
  have hWm (k : Fin 4) := (hdata k).2.2.1
  have ham := measurable_level_gap_hill_kernel (H t) (V₀ (θ t))
    (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁
  obtain ⟨A, hAm, hAn, hAi, ha⟩ := exists_annular_hill_envelope (hHp t).le (V₀ (θ t))
    (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁
  have hA₀ : Integrable A a.measure := by
    have hi : Integrable (fun s ↦ A s * (1 + ‖s‖) ^ (0 : ℕ)) a.measure := hAi 0
    simpa only [pow_zero, mul_one] using hi
  have hm₀ (y ν : Space) : 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j := by
    rw [← levelScheduleMetric_sq]
    exact (mul_nonneg hε.le (sq_nonneg _)).trans (hell t y ν)
  refine exists_principal_rows_of_slice_envelopes h δ t V₀ hP hpos g y₀ g₁ hg hm₀ f z Qfast hf
    hQfast (fun k ↦ (hdata k).1) (fun k ↦ (hdata k).2.1) ?_ ?_ ?_ ?_
  · exact fun ξ i j ↦ integrable_principal_entry a ξ i j (ham i j)
      (hA₀.mul_const ((1 + H t * ‖ξ‖) ^ 2)) (fun s ↦ ha i j s ξ)
  · exact fun k ξ i j ↦ integrable_principal_entry (W k) ξ i j (hWm k i j)
      (hEi k) (fun s ↦ hEb k i j s ξ)
  · intro k i j
    fin_cases k
    · exact (hWm 0 i j).comp (measurable_fst.fst.prodMk measurable_snd)
    · exact measurable_principal_product a.adjoint (W 1) (measurable_principal_adjoint a ham)
        (hWm 1) i j
    · exact measurable_principal_product (W 1) a (hWm 1) ham i j
    · exact (measurable_principal_product (W 2).adjoint (W 2)
        (measurable_principal_adjoint (W 2) (hWm 2)) (hWm 2) i j).neg
    · exact (measurable_principal_product (W 3).adjoint (W 3)
        (measurable_principal_adjoint (W 3) (hWm 3)) (hWm 3) i j).neg
  · exact exists_gap_principal_envelopes (W 0) a (W 1) (W 2) (W 3) (hHp t).le
      A W E (by funext k; fin_cases k <;> rfl) hAm hA₀ hAn ha hEm hEi hEn hEb hEs'

/-- Proof of Lemma 9.4 (scalar level gap): the integrated adjoint estimate with its principal
identity supplied by the four physical common-midpoint rows. The Fourier formulas identify the very
rows used in the integrated errors. -/
theorem integral_compact_test_physical_gap_principal_rows_estimate
    {A widths Kseq : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i)))
    (hApos : ∀ i, 0 < A i) (ht : ∀ i, 0 < widths i) (i : ℕ)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {Ω : Set ST} (w : weightedLevelCompactTests Ω) {a h δ γ bphys Cweight : ℝ}
    (ha : 0 ≤ a) (hstart : ∀ x ∈ tsupport (w : ST → ℝ), a < x.1)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hcB : ∀ j t, HasCompactSupport (fun y ↦ B j (t,y)))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hsym : ∀ i j, g j i = g i j)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    {l u₀ ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hprofiles : ∀ n, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ n))
    (hχs : ∀ k ∉ Icc l u₀, χ k = 0)
    (hsymP : ∀ θ, (P θ).IsSymm)
    (hgap : ∀ k ∈ Icc l u₀, ∀ θ (x : Fin 2 → ℝ),
      let A := annularHillGenerator k (V₀ θ)
      2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv P θ + Aᵀ * P θ + P θ * A) *ᵥ x))
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hmetric : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    (Q Qfast Qslow C Sroot : ℝ → Blocks)
    (hQ : ∀ t i j (v : L²), Q t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 0 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hC : ∀ t i j (v : L²), C t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 1 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hS : ∀ t i j (v : L²), Sroot t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 2 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hQfast : ∀ t i j (v : L²), Qfast t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hQslow : ∀ t i j (v : L²), Qslow t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude
        (fun y ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))
        (fun ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y₀)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))) v)
    (kernels : ℕ → ST × Space → ℝ)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hDnonneg : ∀ k i n, 0 ≤ D k i n) :
    ∃ (b : ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (g₁ : ℝ → Fin 3 → Fin 3 → Sc)
      (d u : ℝ → L² × L²),
      a < b ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b) ∧
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      (∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) ∧
      let H := sourceScheduleScale h δ
      let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
        spacetimeSchwartzSliceL2 p₂ t)
      let M (t : ℝ) := annularPhysicalHillAction (H t) (V₀ (levelGapFastPhase h δ t))
        (fun i j ↦ (g i j (t, y₀) : ℂ)) (g₁ t)
        (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
      let Az (t : ℝ) : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart (M t).1).toLp 2,
        (annularRealSchwartzPart (M t).2).toLp 2)
      let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
      let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * (w : ST → ℝ) (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
      let res (t : ℝ) (y : Space) :=
        let x := scalarSliceMap t y
        annularPhysicalRemainder δ bphys (H t)
          (V (t, y) - (H t)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ t))
          (annularPhysicalMetricCorrection (g₁ t) y).re (Z₁ x, Z₂ x) +
          (0, physicalLevelOperator B g V bphys w (t, y))
      (∀ t, ((d t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₁ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((d t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₂ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((u t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).1 : ℂ))) ∧
      (∀ t, ((u t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).2 : ℂ))) ∧
      (∀ t, HasDerivAt z ((H t)⁻¹ • Az t + WithLp.toLp 2 (u t) - WithLp.toLp 2 (d t)) t) ∧
      z a = 0 ∧ z b = 0 ∧
      let q := fun t ↦ levelGapWeylBlock (Q t)
      let qs := fun t ↦ levelGapWeylBlock (Qslow t)
      let c := fun t ↦ levelGapWeylBlock (C t)
      let s := fun t ↦ levelGapWeylBlock (Sroot t)
      let Bz := fun t ↦ WithLp.toLp 2 (d t)
      let uz := fun t ↦ WithLp.toLp 2 (u t)
      let W := fun t k ↦ levelGapPhysicalMatrixKernel
        (levelGapPrincipalProfiles V₀ P χ m H (levelGapFastPhase h δ) t k) y₀
      let f : ℝ → Fin 2 → Sc := fun t ↦ ![𝓕 (physicalGapSchwartzSlice p₁ t),
        𝓕 (physicalGapSchwartzSlice p₂ t)]
      let Kₐ := fun t ↦ annularHillMatrixKernel (H t) (V₀ (levelGapFastPhase h δ t))
        (fun i j ↦ (g i j (t, y₀) : ℂ)) (g₁ t)
      ∃ (v0 BQz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        (∀ t i, (T (physicalGapRow (v0 t) i) : L²) =ᵐ[volume]
          (Kₐ t).adjoint.action ((W t 1).action (fun j ↦ f t j)) i) ∧
        (∀ t i, (T (physicalGapRow (BQz t) i) : L²) =ᵐ[volume]
          (levelGapTransportKernel B t).action ((W t 1).action (fun j ↦ f t j)) i) ∧
        (∀ t i, MemLp ((levelGapTransportKernel B t).action
          ((W t 1).action (fun j ↦ f t j)) i) 2 volume) ∧
        (∀ t j i, (T (physicalGapRow (p j t) i) : L²) =ᵐ[volume]
          (gapOrderedFactors (Kₐ t) (W t 1) (W t 2) (W t 3) j).1.principalProductAction
            (gapOrderedFactors (Kₐ t) (W t 1) (W t 2) (W t 3) j).2 (fun k ↦ f t k) i) ∧
        fastScheduledSignedAnnularConclusion hs widths Kseq h δ γ a Cweight bphys
          B g V w z Az v0 Bz BQz uz p q qs c s kernels i D := by
  rcases integral_compact_test_physical_gap_adjoint_estimate
      (A := A) (Kseq := Kseq) (γ := γ) (bphys := bphys) (Cweight := Cweight)
      hs hmono hApos ht i w ha hstart hh hh₁ hδ hB hcB hg hV hsym hl hε hP hχ
      hprofiles hχs hK y₀ hm hmetric hell hExt Q Qfast Qslow C Sroot hQ hC hS
      hQfast hQslow kernels D hDnonneg with
    ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, hrest⟩
  refine ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, ?_⟩
  intro H z M Az B' Z₁ Z₂ res
  rcases hrest with ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, hrest⟩
  refine ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, ?_⟩
  intro q qs c s Bz uz W f Kₐ
  rcases hrest with ⟨v0, hv0, hest⟩
  have hpos := posDef_levelGap_on_cutoff hχs hP hsymP hgap
  have hrows (t : ℝ) := exists_physical_gap_principal_rows hh hδ t hl hε hP hχ hprofiles
    hχs (fun k hk ↦ hpos k (subset_tsupport χ hk)) hK y₀ g hm hmetric hell hExt
    (g₁ t) (hsplit t) (f t) (z t) (Qfast t)
    (fourier_physical_gap_slice_rows p₁ p₂ t) (hQfast t)
  choose p hp hcancel using hrows
  obtain ⟨BQz, hBQz, hBQzL, hbound⟩ := hest (fun j t ↦ p t j) (fun t _ ↦ hcancel t)
  exact ⟨v0, BQz, fun j t ↦ p t j, hv0, hBQz, hBQzL, hp, hbound⟩

end NLW
