module

public import NLW.Acoustic.ShiftedPeriodicInterior
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import NLW.Acoustic.GraphTrialFromBall

/-! # Normal recovery and Sobolev embedding for shifted interior solves

The shift affects only lower-order coefficients. The spatial tensor admits an
explicit lower bound in the hyperboloid frame and in Cartesian coordinates.
On a full-space chart with the normal-normal term isolated, weak normal
recovery loses no total derivative orders. Using even Bessel orders and
five-dimensional embedding, `m + 4` orders of the tangentially differentiated
field and its first normal derivative (counted in total order) suffice for
`C^m`. The estimates for localized solutions can then be glued almost everywhere.

This does not construct the chart localization of the actual angular-ball
operator or prove the variable-coefficient Cartesian elliptic estimate at the
axis. The recursive chart theorem uses smooth temperate coefficients, with
bounds on only the indicated finite collection of their derivatives.
-/

public section

open MeasureTheory FourierTransform TemperedDistribution Set
open scoped SchwartzMap ContDiff ENNReal Real Laplacian

namespace NLW

local notation "ST" => ℝ × Space

/-- The spatial quadratic form of the interior principal tensor has the
indicated lower bound in the hyperboloid orthonormal frame. Positivity of
`W` alone does not guarantee a positive bound. -/
theorem shiftedInterior_spatialTensor_lowerBound {n : ℕ} {α : ℝ}
    (p : SeedFirstJet n) (v : Fin n → ℝ) (hα : 0 ≤ α) (hW : 0 < seedSpacelike p) :
    (1 - 2 * α * (∑ i, p.2 i ^ 2) / seedSpacelike p) * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, (seedTensor α p).1 i j * v i * v j := by
  classical
  have hform : (∑ i, ∑ j, (seedTensor α p).1 i j * v i * v j) =
      (∑ i, v i ^ 2) - (2 * α / seedSpacelike p) * (∑ i, p.2 i * v i) ^ 2 := by
    simp only [seedTensor, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp [ite_mul, pow_two]
    · simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
  rw [hform, sub_mul, one_mul]
  have H := mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.2 v)
    (div_nonneg (by positivity : 0 ≤ 2 * α) hW.le)
  linarith only [show (2 * α / seedSpacelike p) * ((∑ i, p.2 i ^ 2) * (∑ i, v i ^ 2)) =
    (2 * α * (∑ i, p.2 i ^ 2) / seedSpacelike p) * (∑ i, v i ^ 2) by ring, H]

/-- A positive lower bound for the spatial frame tensor is also a lower bound
in smooth Cartesian coordinates, including the origin. The frame stretches
covectors, as its square is `I + xxᵀ`. -/
theorem shiftedInterior_cartesianSpatialSymbol_lowerBound {α lam : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (p : SeedFirstJet 3) (x ξ : Space)
    (hα : 0 ≤ α) (hW : 0 < seedSpacelike p) (hlam : 0 ≤ lam)
    (hgap : lam ≤ 1 - 2 * α * (∑ i, p.2 i ^ 2) / seedSpacelike p) :
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (seedTensor α p).1 i j *
      inner ℝ (interiorHyperbolicFrameMap x (e i)) ξ *
      inner ℝ (interiorHyperbolicFrameMap x (e j)) ξ := by
  let v (i : Fin 3) := inner ℝ (interiorHyperbolicFrameMap x (e i)) ξ
  have he : ∑ i, v i ^ 2 = ‖interiorHyperbolicFrameMap x ξ‖ ^ 2 := by
    simp only [v, inner_interiorHyperbolicFrameMap]
    exact e.sum_sq_inner_right (interiorHyperbolicFrameMap x ξ)
  have hv : ‖ξ‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
    rw [he, ← real_inner_self_eq_norm_sq ξ, ← real_inner_self_eq_norm_sq (interiorHyperbolicFrameMap x ξ),
      inner_interiorHyperbolicFrameMap, interiorHyperbolicFrameMap_sq,
      inner_add_right, real_inner_smul_right, real_inner_comm ξ x, ← pow_two]
    exact le_add_of_nonneg_right (sq_nonneg _)
  change lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (seedTensor α p).1 i j * v i * v j
  calc
    _ ≤ lam * (∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left hv hlam
    _ ≤ _ := (mul_le_mul_of_nonneg_right hgap (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))).trans
      (shiftedInterior_spatialTensor_lowerBound p v hα hW)

/-- If the spatial graph jet vanishes on the axis, joint continuity gives a
uniform Cartesian ellipticity margin near the axis over a compact set of
angles. The statement is in terms of the graph first jet `p`, so it is
independent of the shift, of the angular derivative rate and of polar frames. -/
theorem exists_shiftedInterior_axis_ellipticity {A : Type*} [TopologicalSpace A]
    {K : Set A} (hK : IsCompact K) {α : ℝ} (hα : 0 ≤ α)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (p : A × Space → SeedFirstJet 3)
    (hp : Continuous p) (haxis : ∀ η ∈ K, (p (η, 0)).2 = 0) :
    ∃ r > 0, ∀ η ∈ K, ∀ x ∈ Metric.ball (0 : Space) r, ∀ ξ : Space,
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (seedTensor α (p (η, x))).1 i j *
        inner ℝ (interiorHyperbolicFrameMap x (e i)) ξ *
        inner ℝ (interiorHyperbolicFrameMap x (e j)) ξ := by
  let Q (z : A × Space) := ∑ i, (p z).2 i ^ 2
  have hQ : Continuous Q := continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp hp.snd).pow 2)
  let U := Q ⁻¹' Iio (1 / (1 + 4 * α))
  have hU : IsOpen U := isOpen_Iio.preimage hQ
  have hden : 0 < 1 + 4 * α := by positivity
  have hKU : K ×ˢ ({0} : Set Space) ⊆ U := by
    intro z hz
    have hz' : z.2 = 0 := hz.2
    change Q z < 1 / (1 + 4 * α)
    have he : p z = p (z.1, 0) := congrArg p (Prod.ext rfl hz')
    simp only [Q, he, haxis z.1 hz.1, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact one_div_pos.mpr hden
  obtain ⟨V, W, _, hW, hKV, h0W, hVW⟩ := generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 (h0W (mem_singleton _))
  refine ⟨r, hr, fun η hη x hx ξ ↦ ?_⟩
  have hlt : Q (η, x) < 1 / (1 + 4 * α) := hVW ⟨hKV hη, hrW hx⟩
  have ht := (lt_div_iff₀ hden).mp hlt
  have ht₀ : 0 ≤ Q (η, x) := Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hpos : 0 < seedSpacelike (p (η, x)) := by
    change 0 < 1 - Q (η, x)
    linarith [mul_nonneg (show 0 ≤ 4 * α by positivity) ht₀]
  refine shiftedInterior_cartesianSpatialSymbol_lowerBound e _ _ _ hα hpos (by norm_num) ?_
  have H : 2 * α * Q (η, x) / seedSpacelike (p (η, x)) ≤ 1 / 2 := by
    apply (div_le_iff₀ hpos).mpr
    change 2 * α * Q (η, x) ≤ 1 / 2 * (1 - Q (η, x))
    linarith only [ht]
  change 1 / 2 ≤ 1 - 2 * α * Q (η, x) / seedSpacelike (p (η, x))
  linarith only [H]

/-- Spacelikeness and a nonzero coefficient in one direction do not force
spatial ellipticity: the other diagonal entry can already be negative. -/
theorem exists_seedTensor_indefinite_of_spacelike :
    ∃ p : SeedFirstJet 3, 0 < seedSpacelike p ∧
      (seedTensor 1 p).1 1 1 = 1 ∧ (seedTensor 1 p).1 0 0 < 0 := by
  refine ⟨(0, fun i ↦ if i = 0 then 3 / 4 else 0), ?_⟩
  norm_num [seedSpacelike, seedTensor, Fin.sum_univ_succ, Fin.isValue]

private theorem acousticInteriorVariation_scale {n : ℕ} (α δ c : ℝ) (p v : SeedFirstJet n)
    (H K : SeedHessianJet n) :
    acousticInteriorVariation α δ p (c • v) H (c • K) =
      c * acousticInteriorVariation α δ p v H K := by
  have hv : seedSpacelikeVariation p (c • v) = c * seedSpacelikeVariation p v := by
    simp only [seedSpacelikeVariation, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have ht : seedTensorVariation α p (c • v) = c • seedTensorVariation α p v := by
    simp only [seedTensorVariation, hv]
    ext <;> simp <;> ring
  have hk : seedContract (c • K) (seedTensor α p) = c * seedContract K (seedTensor α p) := by
    simp only [seedContract_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
      · exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    · ring
  rw [acousticInteriorVariation, hk, ht, map_smul, smul_eq_mul, hv, Prod.smul_fst,
    smul_eq_mul, acousticInteriorVariation]
  ring

/-- The principal part of the actual shifted normalized operator is the
unshifted Hessian contraction with the endpoint tensor. The residual `S`
only involves the value and first jet of the variation. This identity is
valid also at the axis, with no radial coordinates. -/
theorem shiftedInteriorNormalizedOperator_principalPart {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ST → ℝ) (y : Space) (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y)) :
    let z : ST := (0, similarityToHyperboloid y)
    let p := acousticInteriorCartesianFirst e G z
    let v := acousticInteriorCartesianFirst e u z
    let S : SeedHessianJet 3 := (0, fun i ↦ -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * u z)
    shiftedInteriorNormalizedOperator α δ γ ε e G u y =
      seedContract (acousticInteriorCartesianSecond e u z) (seedTensor α p) +
        acousticInteriorVariation α δ p (v.1 - γ * u z, v.2)
          (acousticInteriorCartesianSecond e G z) S := by
  simp only [shiftedInteriorNormalizedOperator, acousticInteriorVariation_scale,
    mul_div_cancel_left₀ _ (div_ne_zero (mul_ne_zero hα hε) two_ne_zero)]
  rw [acousticInteriorCartesianSecond_centered e hu,
    acousticInteriorCartesianFirst_centered e (hu.differentiableAt (by simp))]
  simp only [acousticInteriorVariation, seedContract_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, sub_mul, add_mul, mul_sub,
    Finset.sum_sub_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The annular reconstruction and embedding budget fits within the gap at
a shifted solve, between wave degree `i + 1` and phase degree `i`.
This comparison does not pay for establishing the tangential estimates. -/
theorem shiftedInteriorRegularity_order_budget (i : ℕ) :
    trialPhaseBallOrder i + 4 ≤ trialWaveBallOrder (i + 1) := by
  unfold trialPhaseBallOrder trialWaveBallOrder
  omega

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_moment_of_weightedL1 {m k : ℕ} (hk : k ≤ m)
    (v : Lp ℂ 1 (volume : Measure E)) :
    Integrable (fun x ↦ ‖x‖ ^ k * ‖((1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) • v x‖) := by
  have hm (x : E) : ‖x‖ ^ k ≤ (1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2) := by
    have h : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have h1 : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ‖x‖]
    calc
      ‖x‖ ^ k ≤ Real.sqrt (1 + ‖x‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) h _
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) ^ m := pow_le_pow_right₀ h1 hk
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity))
  apply ((memLp_one_iff_integrable.mp (Lp.memLp v)).norm).mono
  · exact (continuous_norm.pow k).aestronglyMeasurable.mul
      (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).norm
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    calc
      _ ≤ ((1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2) *
          (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)) * ‖v x‖ := by gcongr; exact hm x
      _ = _ := by rw [← Real.rpow_add (by positivity), show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]

/-- **Sobolev embedding for the interior solve** (Theorem 3(i)). On a full Euclidean chart, order `m
+ 3` in ambient dimension at most five provides a `C^m` representative, here identified by its
pairings with Schwartz tests. Apply this to localized fields before restricting them back to the
open interior ball. -/
theorem exists_contDiff_representative_of_shiftedInterior_sobolev
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {u : 𝓢'(E, ℂ)}
    (hu : MemSobolev ((m : ℝ) + 3) 2 u) :
    ∃ f : E → ℂ, ContDiff ℝ m f ∧ ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x * f x := by
  have hu' : MemSobolev 3 2 (besselPotential E ℂ m u) := memSobolev_besselPotential_iff.mpr hu
  have hd' : (Module.finrank ℝ E : ℝ) < 2 * 3 := by exact_mod_cast (show Module.finrank ℝ E < 6 by omega)
  obtain ⟨v, hv⟩ := hu'.fourier_memL1 hd'
  let a : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2)
  have hag : (fun x ↦ (a x : ℂ)).HasTemperateGrowth := by
    dsimp [a]; fun_prop
  have ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume : Measure E) := by
    refine memLp_top_of_bound hag.1.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + ‖x‖ ^ 2 by linarith [sq_nonneg ‖x‖])
      (show (-(m : ℝ) / 2) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hFourier : 𝓕 u = ((ha.toLp _ • v : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_smul_eq hag, ← hv,
      ← fourier_besselPotential_eq_smulLeftCLM_fourier_apply (- (m : ℝ)),
      besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  let g : E → ℂ := fun x ↦ a x • v x
  let f : E → ℂ := 𝓕⁻ g
  have hg : (ha.toLp _ • v : Lp ℂ 1 (volume : Measure E)) =ᵐ[volume] g := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (ha.toLp _) v, ha.coeFn_toLp] with x hx hx'
    rw [hx]
    change (ha.toLp _) x * v x = a x • v x
    rw [hx', Complex.real_smul]
  have hgI : Integrable g := (memLp_one_iff_integrable.mp (Lp.memLp _)).congr hg
  have hcd : ContDiff ℝ (m : ℕ∞) (𝓕 g) :=
    Real.contDiff_fourier (fun k hk ↦ integrable_moment_of_weightedL1 (by exact_mod_cast hk) v)
  refine ⟨f, ?_, ?_⟩
  · simp only [f, show 𝓕⁻ g = fun x ↦ 𝓕 g (-x) from funext (Real.fourierInv_eq_fourier_neg g)]
    exact hcd.comp (contDiff_id.neg)
  · intro φ
    have he := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕⁻ T φ) hFourier
    simp only [fourierInv_fourier_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul] at he
    rw [he]
    let L := (-innerSL ℝ (E := E)).toLinearMap₁₂
    have hc : Continuous (fun p : E × E ↦ L p.1 p.2) := by
      change Continuous (fun p : E × E ↦ -inner ℝ p.1 p.2)
      exact continuous_inner.neg
    have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (e := Real.fourierChar) (L := L) (ContinuousLinearMap.mul ℂ ℂ)
      Real.continuous_fourierChar hc (φ.integrable (μ := volume)) hgI
    have hsym : L.flip = L := by
      ext x y
      exact congrArg Neg.neg (real_inner_comm x y)
    rw [hsym] at hflip
    calc
      _ = ∫ x, (𝓕⁻ (φ : E → ℂ)) x * g x := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx, SchwartzMap.fourierInv_coe]
      _ = _ := hflip

/-- The representative given by the full-chart embedding agrees almost
everywhere with the original `L²` class. -/
theorem exists_contDiff_ae_eq_of_shiftedInterior_sobolev
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {v : Lp ℂ 2 (volume : Measure E)}
    (hv : MemSobolev ((m : ℝ) + 3) 2 (v : 𝓢'(E, ℂ))) :
    ∃ f : E → ℂ, ContDiff ℝ m f ∧ f =ᵐ[volume] v := by
  obtain ⟨f, hf, hp⟩ := exists_contDiff_representative_of_shiftedInterior_sobolev hd hv
  refine ⟨f, hf, ae_eq_of_integral_contDiff_smul_eq hf.continuous.locallyIntegrable
    ((Lp.memLp v).locallyIntegrable (by simp)) ?_⟩
  intro g hg hgc
  let φ : 𝓢(E, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have h := hp φ
  rw [Lp.toTemperedDistribution_apply] at h
  simp only [Complex.real_smul]
  exact h.symm

/-- **Local embedding for the interior solve** (Theorem 3(i)). Full Sobolev estimates on localized
Euclidean charts give a single real representative of class `C^m` on the open set. The local complex
`L²` representatives agree with the given real solution on the regions where the cutoffs are one. -/
theorem exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {U : Set E} (u : E → ℝ)
    (h : ∀ x ∈ U, ∃ (V : Set E) (v : Lp ℂ 2 (volume : Measure E)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        v =ᵐ[volume.restrict V] (fun y ↦ (u y : ℂ)) ∧
        MemSobolev ((m : ℝ) + 3) 2 (v : 𝓢'(E, ℂ))) :
    ∃ f : E → ℝ, ContDiffOn ℝ m f U ∧ f =ᵐ[volume.restrict U] u := by
  classical
  have hloc (x : U) : ∃ (V : Set E) (g : E → ℝ), IsOpen V ∧ (x : E) ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ m g ∧ g =ᵐ[volume.restrict V] u := by
    obtain ⟨V, v, hVo, hxV, hVU, huv, hS⟩ := h x x.property
    obtain ⟨g, hcd, hg⟩ := exists_contDiff_ae_eq_of_shiftedInterior_sobolev hd hS
    refine ⟨V, Complex.reCLM ∘ g, hVo, hxV, hVU, Complex.reCLM.contDiff.comp hcd, ?_⟩
    filter_upwards [ae_restrict_of_ae hg (s := V), huv] with y hy hy'
    change (g y).re = u y
    rw [hy, hy', Complex.ofReal_re]
  choose V g hVo hxV hVU hg hgu using hloc
  let f (x : E) := if hx : x ∈ U then g ⟨x, hx⟩ x else 0
  have he (x : U) : EqOn f (g x) (V x) := by
    intro y hy
    let z : U := ⟨y, hVU x hy⟩
    have haz : g z =ᵐ[volume.restrict (V z ∩ V x)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hgu z)
    have hax : g x =ᵐ[volume.restrict (V z ∩ V x)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgu x)
    have ha := haz.trans hax.symm
    have heq := Measure.eqOn_open_of_ae_eq ha ((hVo z).inter (hVo x))
      (hg z).continuous.continuousOn (hg x).continuous.continuousOn
    simpa only [f, dite_eq_left (hVU x hy)] using heq (show y ∈ V z ∩ V x from ⟨hxV z, hy⟩)
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    exact ((hg ⟨x, hx⟩).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V ⟨x, hx⟩,
        (hVo ⟨x, hx⟩).mem_nhds (hxV ⟨x, hx⟩), fun _ hy ↦ he ⟨x, hx⟩ hy⟩)).contDiffWithinAt
  have hcov : U ⊆ ⋃ x : U, V x := fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨S, hSc, hSU⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hVo hcov
  apply ae_restrict_of_ae_restrict_of_subset hSU
  exact (ae_restrict_biUnion_iff V hSc _).2 fun x _ ↦ by
    filter_upwards [ae_restrict_mem (hVo x).measurableSet, hgu x] with y hy hy'
    exact (he x hy).trans hy'

end Embedding

section Normal

open LineDeriv
open scoped LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-- Weak coordinate derivative associated with a word of directions. -/
noncomputable def shiftedWeakWord (d : Option ι → E) : List (Option ι) → 𝓢'(E, ℂ) → 𝓢'(E, ℂ)
  | [], T => T
  | i :: w, T => ∂_{d i} (shiftedWeakWord d w T)

/-- `none` is the normal direction, and `some i` denotes a tangential direction. -/
def shiftedNormalCount (w : List (Option ι)) : ℕ := w.countP Option.isNone

/-- Ordinary iterated coordinate partials of a chart coefficient. -/
noncomputable def shiftedCoefficientWord (d : Option ι → E) :
    List (Option ι) → (E → ℂ) → E → ℂ
  | [], a => a
  | i :: w, a => fun x ↦ fderiv ℝ (shiftedCoefficientWord d w a) x (d i)

private noncomputable abbrev mulDistr (a : E → ℂ) (T : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) := smulLeftCLM ℂ a T

private theorem sobolev_zero_mul {a : E → ℂ} {T : 𝓢'(E, ℂ)}
    (hT : MemSobolev 0 2 T) (ha : a.HasTemperateGrowth)
    (hb : ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C) : MemSobolev 0 2 (mulDistr a T) := by
  obtain ⟨f, rfl⟩ := memSobolev_zero_iff.mp hT
  obtain ⟨C, hC⟩ := hb
  have htop : MemLp a ∞ (volume : Measure E) :=
    memLp_top_of_bound ha.1.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  exact memSobolev_zero_iff.mpr ⟨htop.toLp _ • f, (Lp.toTemperedDistribution_smul_eq ha htop f).symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem temperate_directional {a : E → ℂ} (ha : a.HasTemperateGrowth) (v : E) :
    (fun x ↦ fderiv ℝ a x v).HasTemperateGrowth := by
  let ev := ContinuousLinearMap.apply ℝ ℂ v
  have hcd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.1.fderiv_right (by simp)
  refine ⟨hcd.clm_apply contDiff_const, fun n ↦ ?_⟩
  obtain ⟨k, C, hC⟩ := ha.2 (n + 1)
  refine ⟨k, ‖ev‖ * C, fun x ↦ ?_⟩
  calc
    _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ a) x‖ :=
      ev.norm_iteratedFDeriv_comp_left hcd.contDiffAt (by simp)
    _ = ‖ev‖ * ‖iteratedFDeriv ℝ (n + 1) a x‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg ev)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weak_line_mul (v : E) {a : E → ℂ} (ha : a.HasTemperateGrowth)
    (T : 𝓢'(E, ℂ)) :
    ∂_{v} (mulDistr a T) = mulDistr a (∂_{v} T) + mulDistr (fun x ↦ fderiv ℝ a x v) T := by
  have hd := temperate_directional ha v
  ext φ
  change (∂_{v} (mulDistr a T)) φ = mulDistr a (∂_{v} T) φ +
    mulDistr (fun x ↦ fderiv ℝ a x v) T φ
  simp only [lineDerivOp_apply_apply, smulLeftCLM_apply_apply]
  rw [← map_add]
  congr 1
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply hd,
    neg_apply, add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    smul_eq_mul]
  have he : (SchwartzMap.smulLeftCLM ℂ a φ : E → ℂ) = fun y ↦ a y * φ y :=
    funext (SchwartzMap.smulLeftCLM_apply_apply ha φ)
  rw [he, fderiv_fun_mul (ha.1.differentiable (by simp) x) (φ.differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem weak_line_comm (v t : E) (T : 𝓢'(E, ℂ)) :
    ∂_{v} (∂_{t} T) = ∂_{t} (∂_{v} T) := by
  have h : 𝓕 (∂_{v} (∂_{t} T)) = 𝓕 (∂_{t} (∂_{v} T)) := by
    have hv : (fun x : E ↦ (inner ℝ x v : ℂ)).HasTemperateGrowth := by fun_prop
    have ht : (fun x : E ↦ (inner ℝ x t : ℂ)).HasTemperateGrowth := by fun_prop
    simp only [fourier_lineDerivOp_eq, map_smul, smul_smul,
      smulLeftCLM_smulLeftCLM_apply hv ht, smulLeftCLM_smulLeftCLM_apply ht hv]
    rw [mul_comm (fun x ↦ (inner ℝ x t : ℂ))]
  simpa only [fourierInv_fourier_eq] using congrArg (fun U : 𝓢'(E, ℂ) ↦ 𝓕⁻ U) h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weakWord_append (d : Option ι → E) (v w : List (Option ι)) (T : 𝓢'(E, ℂ)) :
    shiftedWeakWord d (v ++ w) T = shiftedWeakWord d v (shiftedWeakWord d w T) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append, shiftedWeakWord, ih]

private theorem weakWord_comm (d : Option ι → E) (v : List (Option ι)) (t : E) (T : 𝓢'(E, ℂ)) :
    shiftedWeakWord d v (∂_{t} T) = ∂_{t} (shiftedWeakWord d v T) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [shiftedWeakWord, ih, weak_line_comm (d i) t]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weakWord_add (d : Option ι → E) (w : List (Option ι)) (T U : 𝓢'(E, ℂ)) :
    shiftedWeakWord d w (T + U) = shiftedWeakWord d w T + shiftedWeakWord d w U := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [shiftedWeakWord, ih, lineDerivOp_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weakWord_sum {κ : Type*} (d : Option ι → E) (w : List (Option ι))
    (s : Finset κ) (T : κ → 𝓢'(E, ℂ)) :
    shiftedWeakWord d w (∑ j ∈ s, T j) = ∑ j ∈ s, shiftedWeakWord d w (T j) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [shiftedWeakWord, ih]
    exact map_sum (lineDerivOpCLM ℂ 𝓢'(E, ℂ) (d i)) _ s

private theorem weakWord_mul (d : Option ι → E) (w : List (Option ι))
    {a : E → ℂ} {T : 𝓢'(E, ℂ)} (ha : a.HasTemperateGrowth)
    (hb : ∀ p : List (Option ι), p.length ≤ w.length →
      ∃ C : ℝ, ∀ x, ‖shiftedCoefficientWord d p a x‖ ≤ C)
    (hT : ∀ v, v.length ≤ w.length → shiftedNormalCount v ≤ shiftedNormalCount w →
      MemSobolev 0 2 (shiftedWeakWord d v T)) :
    MemSobolev 0 2 (shiftedWeakWord d w (mulDistr a T)) := by
  induction w generalizing T a with
  | nil => exact sobolev_zero_mul (hT [] le_rfl le_rfl) ha (hb [] le_rfl)
  | cons i w ih =>
    rw [shiftedWeakWord, ← weakWord_comm, weak_line_mul _ ha, weakWord_add]
    apply MemSobolev.add
    · apply ih ha (fun p hp ↦ hb p (hp.trans (Nat.le_succ _)))
      intro v hv hn
      rw [weakWord_comm, ← shiftedWeakWord]
      exact hT (i :: v) (by simpa using hv) (by
        simp only [shiftedNormalCount, List.countP_cons] at *
        split <;> omega)
    · have happ (p q : List (Option ι)) :
          shiftedCoefficientWord d (p ++ q) a =
            shiftedCoefficientWord d p (shiftedCoefficientWord d q a) := by
        induction p with
        | nil => rfl
        | cons j p ihp => simp only [List.cons_append, shiftedCoefficientWord, ihp]
      apply ih (temperate_directional ha (d i))
      · intro p hp
        have H := hb (p ++ [i]) (by simp; omega)
        rw [happ] at H
        exact H
      · intro v hv hn
        apply hT v (hv.trans (Nat.le_succ _))
        simp only [shiftedNormalCount, List.countP_cons] at *
        split <;> omega

private theorem weakWord_extract_normal (d : Option ι → E) (T : 𝓢'(E, ℂ))
    (w : List (Option ι)) (hw : 0 < shiftedNormalCount w) :
    ∃ v, v.length + 1 = w.length ∧ shiftedNormalCount v + 1 = shiftedNormalCount w ∧
      shiftedWeakWord d w T = shiftedWeakWord d v (∂_{d none} T) := by
  induction w with
  | nil => simp [shiftedNormalCount] at hw
  | cons i w ih =>
    cases i with
    | none => exact ⟨w, rfl, by simp [shiftedNormalCount], (weakWord_comm d w _ T).symm⟩
    | some i =>
      have hc : shiftedNormalCount (some i :: w) = shiftedNormalCount w := by
        simp [shiftedNormalCount]
      obtain ⟨v, hl, hn, he⟩ := ih (hc ▸ hw)
      exact ⟨some i :: v, by simp only [List.length_cons]; omega,
        by simpa [shiftedNormalCount] using hn, by simp only [shiftedWeakWord, he]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Division by the noncharacteristic coefficient is valid at the distribution
level. A positive lower bound in norm guarantees pointwise invertibility; the
reciprocal must have temperate growth for multiplication on full-space charts. -/
theorem shifted_normalEquation_divide {a : E → ℂ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ x, c ≤ ‖a x‖) (ha : a.HasTemperateGrowth)
    (hi : (fun x ↦ (a x)⁻¹).HasTemperateGrowth) {T G : 𝓢'(E, ℂ)}
    (he : smulLeftCLM ℂ a T = G) : T = smulLeftCLM ℂ (fun x ↦ (a x)⁻¹) G := by
  rw [← he, smulLeftCLM_smulLeftCLM_apply ha hi]
  have h : a * (fun x ↦ (a x)⁻¹) = fun _ ↦ 1 := by
    funext x
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hc.trans_le (hb x)))
  rw [h, smulLeftCLM_const, one_smul]

/-- **Annular normal recovery** (Theorem 3(i)). For the full-space distributional equation in a
flattened chart, with the normal-normal coefficient already divided out, tangentially differentiated
`u` and `∂ₙ u` through total order `N` give *all* derivatives through order `N`. The source and
normalized coefficients are differentiated only through `N - 2`. The words `p j` describe all
lower-order and other principal terms; in particular none of them contains the second normal
derivative. -/
theorem shiftedWeakWord_memL2_of_normalEquation {κ : Type*} (s : Finset κ)
    (d : Option ι → E) (p : κ → List (Option ι)) (a : κ → E → ℂ) (N : ℕ)
    {u F : 𝓢'(E, ℂ)}
    (heq : ∂_{d none} (∂_{d none} u) = F +
      ∑ j ∈ s, smulLeftCLM ℂ (a j) (shiftedWeakWord d (p j) u))
    (hp : ∀ j ∈ s, (p j).length ≤ 2 ∧ shiftedNormalCount (p j) ≤ 1)
    (ha : ∀ j ∈ s, (a j).HasTemperateGrowth)
    (hb : ∀ j ∈ s, ∀ w, w.length ≤ N - 2 →
      ∃ C : ℝ, ∀ x, ‖shiftedCoefficientWord d w (a j) x‖ ≤ C)
    (hF : ∀ w, w.length ≤ N - 2 → MemSobolev 0 2 (shiftedWeakWord d w F))
    (hu : ∀ w, w.length ≤ N → shiftedNormalCount w ≤ 1 →
      MemSobolev 0 2 (shiftedWeakWord d w u)) :
    ∀ w, w.length ≤ N → MemSobolev 0 2 (shiftedWeakWord d w u) := by
  suffices ∀ n w, shiftedNormalCount w = n → w.length ≤ N →
      MemSobolev 0 2 (shiftedWeakWord d w u) from fun w hw ↦ this _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw
    by_cases hsmall : n ≤ 1
    · exact hu w hw (hn.trans_le hsmall)
    obtain ⟨v, hv, hnv, he⟩ := weakWord_extract_normal d u w (by omega)
    obtain ⟨q, hq, hnq, he'⟩ := weakWord_extract_normal d (∂_{d none} u) v (by omega)
    rw [he, he', heq, weakWord_add, weakWord_sum]
    refine (hF q (by omega)).add ?_
    have hs (j) (hj : j ∈ s) : MemSobolev 0 2
        (shiftedWeakWord d q (mulDistr (a j) (shiftedWeakWord d (p j) u))) := by
      obtain ⟨hl, hc⟩ := hp j hj
      apply weakWord_mul d q (ha j hj) (fun w hw' ↦ hb j hj w (by omega))
      intro z hz hz'
      rw [← weakWord_append]
      apply ih (shiftedNormalCount (z ++ p j)) (by
        simp only [shiftedNormalCount, List.countP_append] at *
        omega) _ rfl
      simp only [List.length_append]
      omega
    clear heq hp ha hb hF hu ih
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih' =>
      rw [Finset.sum_insert hj]
      exact (hs j (Finset.mem_insert_self ..)).add
        (ih' fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))

private theorem besselPotential_two_eq (u : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 u = u - (↑((((2 : ℝ) * Real.pi) ^ 2)⁻¹) : ℂ) • Δ u := by
  suffices h : besselPotential E ℂ 2 u = u - (((2 : ℝ) * Real.pi) ^ 2)⁻¹ • Δ u from
    h.trans (congrArg (fun t : 𝓢'(E, ℂ) ↦ u - t)
      (RCLike.real_smul_eq_coe_smul (K := ℂ) _ (Δ u)))
  let g : E → ℂ := fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by dsimp [g]; fun_prop
  have h1 : (fun _ : E ↦ (1 : ℂ)).HasTemperateGrowth := by fun_prop
  rw [laplacian_eq_fourierMultiplierCLM, besselPotential]
  have hp : (2 * Real.pi) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [smul_smul, mul_neg, inv_mul_cancel₀ hp]
  rw [neg_one_smul, sub_neg_eq_add]
  change _ = u + fourierMultiplierCLM ℂ g u
  have he : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ : E ↦ (1 : ℂ)) + g := by
    funext x
    norm_num [g]
  rw [he, fourierMultiplierCLM_apply, smulLeftCLM_add h1 hg]
  simp only [add_apply, smulLeftCLM_const, one_smul, fourierInv_add,
    fourierInv_fourier_eq, ← fourierMultiplierCLM_apply]

private theorem sobolev_succ_even {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ E)
    (d : Option ι → E) (idx : κ → Option ι) (he : ∀ j, e j = d (idx j))
    (k : ℕ) (u : 𝓢'(E, ℂ))
    (hu : ∀ w, w.length ≤ 2 * k → MemSobolev 0 2 (shiftedWeakWord d w u)) :
    MemSobolev (2 * (k : ℝ)) 2 u := by
  induction k generalizing u with
  | zero => simpa [shiftedWeakWord] using hu [] (by simp)
  | succ k ih =>
    have hs : MemSobolev (2 * (k : ℝ)) 2 (besselPotential E ℂ 2 u) := by
      rw [besselPotential_two_eq]
      apply MemSobolev.sub (ih u (fun w hw ↦ hu w (by omega)))
      apply MemSobolev.smul
      rw [laplacian_eq_sum e]
      have H : ∀ j : κ, MemSobolev (2 * (k : ℝ)) 2 (∂_{e j} (∂_{e j} u)) := by
        intro j
        rw [he j]
        apply ih
        intro w hw
        change MemSobolev 0 2 (shiftedWeakWord d w (shiftedWeakWord d [idx j, idx j] u))
        rw [← weakWord_append]
        exact hu _ (by simp; omega)
      classical
      apply Finset.sum_induction _ (fun t ↦ MemSobolev (2 * (k : ℝ)) 2 t)
      · exact fun _ _ ↦ MemSobolev.add
      · simp
      · exact fun j _ ↦ H j
    have H := memSobolev_besselPotential_iff.mp hs
    convert H using 1
    push_cast
    ring

/-- Mixed weak jets of order `m+4` imply Bessel order `m+3` on a full
Euclidean chart, using the largest even order no greater than `m+4`. -/
theorem memSobolev_of_shiftedWeakWords {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ E) (d : Option ι → E) (idx : κ → Option ι)
    (he : ∀ j, e j = d (idx j)) {m : ℕ} {u : 𝓢'(E, ℂ)}
    (hu : ∀ w, w.length ≤ m + 4 → MemSobolev 0 2 (shiftedWeakWord d w u)) :
    MemSobolev ((m : ℝ) + 3) 2 u := by
  let k := (m + 4) / 2
  have hlo : m + 3 ≤ 2 * k := by dsimp [k]; omega
  have hhi : 2 * k ≤ m + 4 := by dsimp [k]; omega
  have hS := sobolev_succ_even e d idx he k u (fun w hw ↦ hu w (hw.trans hhi))
  exact hS.mono (by exact_mod_cast hlo)

/-- **Normal regularity and embedding on an annular chart** (Theorem 3(i)). After localization and
division by its normal coefficient, the weak equation gives a `C^m` representative from `m + 4`
total orders with at most one normal derivative. It uses only `m + 2` source and coefficient
partials in the reconstruction. -/
theorem exists_contDiff_representative_of_shiftedNormalEquation
    {κ J : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ E) (d : Option ι → E)
    (idx : κ → Option ι) (he : ∀ j, e j = d (idx j)) (hd : Module.finrank ℝ E ≤ 5)
    (s : Finset J) (p : J → List (Option ι)) (a : J → E → ℂ) {m : ℕ} {u F : 𝓢'(E, ℂ)}
    (heq : ∂_{d none} (∂_{d none} u) = F +
      ∑ j ∈ s, smulLeftCLM ℂ (a j) (shiftedWeakWord d (p j) u))
    (hp : ∀ j ∈ s, (p j).length ≤ 2 ∧ shiftedNormalCount (p j) ≤ 1)
    (ha : ∀ j ∈ s, (a j).HasTemperateGrowth)
    (hb : ∀ j ∈ s, ∀ w, w.length ≤ m + 2 →
      ∃ C : ℝ, ∀ x, ‖shiftedCoefficientWord d w (a j) x‖ ≤ C)
    (hF : ∀ w, w.length ≤ m + 2 → MemSobolev 0 2 (shiftedWeakWord d w F))
    (hu : ∀ w, w.length ≤ m + 4 → shiftedNormalCount w ≤ 1 →
      MemSobolev 0 2 (shiftedWeakWord d w u)) :
    ∃ f : E → ℂ, ContDiff ℝ m f ∧ ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x * f x :=
  exists_contDiff_representative_of_shiftedInterior_sobolev hd
    (memSobolev_of_shiftedWeakWords e d idx he
      (shiftedWeakWord_memL2_of_normalEquation s d p a (m + 4) heq hp ha hb hF hu))

end Normal

end NLW
