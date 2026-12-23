module

public import NLW.Angular.InwardCoreRound
public import NLW.Angular.InwardCoreResidual
public import NLW.Angular.InwardAnnulusJets
public import NLW.Angular.InwardSphereExterior
public import NLW.Angular.ChartDilation

import NLW.Angular.ChartSourceJets
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.TaperSeparation
import NLW.Angular.InwardModelResidual
import NLW.Angular.PolarCalculus
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The round residual and chord patch of a finite inward history -/

public section

open Filter Set Finset Polynomial Metric
open scoped ContDiff Topology Pointwise

namespace NLW

open SlowProfile

noncomputable section

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The physical planar potential of a completed stage, including its
normalized radial Taylor polynomial. -/
@[expose] def inwardCorePotential (A : IncidentLabels N Λ) (c : ℕ → ℝ)
    (ℓ ε : ℝ) (r K : ℕ) (k : Fin P.count) : InwardPlanarPoint → ℝ :=
  inwardPlanarPotential K A.P A.d Λ ε (truncateProfile (r + 3) (T.fast () k))
    (truncateProfile (r + 1) (fun j ↦ (T.slow () j).chart (P.centers k)
      P.chart_pos P.chart_lt P.chart_inside)) (radialPotentialCoeff a c ℓ)

/-- The ambient spherical patch of the same finite potential. The original
time angle is fixed before applying the spatially translated fast phases. -/
@[expose] def inwardRoundPatchedPotential (A : IncidentLabels N Λ) (c : ℕ → ℝ)
    (ℓ ε : ℝ) (r K : ℕ) (q : ℝ × ℝ × Space) : ℝ :=
  Real.log q.2.1 / 2 +
    (∑ j ∈ range K, ε ^ (j + 2) * radialProfilePotentialCoeff c ℓ j q.2.1) +
    T.sphereCorrection P A r ε (q.2.1, q.2.2,
      ε⁻¹ • (q.1 • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))))

private theorem core_poly_real_sum {P d Λ K : ℕ} {a ε : ℝ}
    (b : ℕ → SlowProfile a) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardPlanarPolynomial P d Λ ε (X ^ 2 * profilePolynomial K b) q =
      ∑ j ∈ range K, ε ^ (j + 2) * (inwardPhasePullback a P d Λ ε q (b j)).re := by
  have hf (f : SlowProfile a) :
      inwardPlanarReal P d Λ ε f q = (inwardPhasePullback a P d Λ ε q f).re := by
    rw [inwardPhasePullback_apply_of_mem P d Λ q ⟨hq.2.1, hq.2.2⟩,
      layerProfileReconstruct_apply, inwardPlanarReal, inwardPlanarTrace]
    dsimp only
    rw [div_eq_inv_mul (q.2.1 - 1) ε]
    have he := funext (f.representative_apply ⟨q.2, hq.2.1, hq.2.2⟩)
    change f.representative q.2 = _ at he
    rw [he]
  have he (p : (SlowProfile a)[X]) :
      inwardPlanarPolynomial P d Λ ε p q =
        (layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε p).re := by
    simp only [inwardPlanarPolynomial, layerPolynomialEval, coe_eval₂RingHom, eval₂_eq_sum,
      Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hf, mul_comm]
  rw [he, map_mul, map_pow]
  have hX : layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε X = (ε : ℂ) :=
    eval₂_X _ _
  have hb : layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε
      (profilePolynomial K b) =
        ∑ j ∈ range K, (ε : ℂ) ^ j * inwardPhasePullback a P d Λ ε q (b j) := by
    simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom,
      eval₂_monomial, mul_comm]
  rw [hX, hb, Finset.mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc, ← pow_add, add_comm 2 j, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem sum_truncate_eq {n K : ℕ} (hn : n ≤ K) (f : ℕ → ℝ) :
    (∑ j ∈ range K, if j < n then f j else 0) = ∑ j ∈ range n, f j := by
  calc
    _ = ∑ j ∈ range n, (if j < n then f j else 0) :=
      (sum_subset (range_mono hn) (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (mem_range.mpr h)))).symm
    _ = _ := sum_congr rfl (fun j hj ↦ ite_eq_left (mem_range.mp hj))

private def inwardRoundUntaperedPotential (A : IncidentLabels N Λ) (c : ℕ → ℝ)
    (ℓ ε : ℝ) (r K : ℕ) (k : Fin P.count) (q : ℝ × ℝ × Space) : ℝ :=
  let z : InwardSpherePoint := (q.2.1, q.2.2,
    ε⁻¹ • (q.1 • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))))
  Real.log q.2.1 / 2 +
    (∑ j ∈ range K, ε ^ (j + 2) * radialProfilePotentialCoeff c ℓ j q.2.1) +
    (T.sphereSlow P r ε z + T.sphereChartFast P A r ε k z)

private theorem combined_core_phase (A : IncidentLabels N Λ) (ε : ℝ)
    (t : ℝ) (κ : Ici a) (w : ℝ × ℝ) :
    let q : InwardPlanarPoint := (t, κ, w)
    let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
    let ζ : profileDomain a := ⟨(κ, w), κ.property, mem_univ _⟩
    inwardPhasePullback a A.P A.d Λ ε q = layerProfileReconstruct ζ A.d
      (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε) := by
  intro q θ ζ
  ext f
  rw [inwardPhasePullback_apply_of_mem A.P A.d Λ q ζ.property]
  have ht : ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)) +
      ((Λ : ℝ) / A.P) • w) = θ + ((Λ : ℝ) / A.P / ε) • w := by
    dsimp only [θ]
    simp only [smul_add, smul_smul, div_eq_mul_inv ((Λ : ℝ) / A.P)]
    rw [mul_comm ε⁻¹ ((Λ : ℝ) / A.P)]
  change layerProfileReconstruct ζ A.d _ _ f = _
  rw [ht]

private theorem combined_slow_sum (A : IncidentLabels N Λ) (ε : ℝ) {r K : ℕ}
    (hK : r + 1 ≤ K) (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : dist y (P.centers k) ≤ 4 * D / J) :
    let w := frameProjection (P.centers k) (J • (y : Space))
    let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
    let φ := inwardPhasePullback a A.P A.d Λ ε (t, κ, w)
    (∑ j ∈ range K, ε ^ (j + 2) * (φ (truncateProfile (r + 1)
      (fun i ↦ (T.slow () i).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside) j)).re) =
        T.sphereSlow P r ε (κ, (y : Space), θ) := by
  let w := frameProjection (P.centers k) (J • (y : Space))
  let q : InwardPlanarPoint := (t, κ, w)
  let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
  let ζ : profileDomain a := ⟨(κ, w), κ.property, mem_univ _⟩
  let φ := inwardPhasePullback a A.P A.d Λ ε q
  have hφ : φ = layerProfileReconstruct ζ A.d
      (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε) :=
    combined_core_phase A ε t κ w
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hy' : dist (J • (y : Space)) (J • (P.centers k : Space)) ≤ 4 * D := by
    change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) ≤ 4 * D
    rw [dist_sphereDilation, mul_comm J]
    exact (le_div_iff₀ hJ).mp hy
  have hframe := frameChart_frameProjection_of_mem_inward_taper P k y hy
  have hcore : frameChartPlanarNorm w ≤ 5 * D := by
    have h := frameChart_planarNorm_le_chord (P.centers k) J w
    rw [show frameChart (P.centers k) J w = J • (y : Space) from hframe, ← dist_eq_norm] at h
    linarith only [h, hy', P.chart_pos]
  have hslow (j : ℕ) : (φ ((T.slow () j).chart (P.centers k)
      P.chart_pos P.chart_lt P.chart_inside)).re = (T.slow () j).value (κ, (y : Space)) := by
    rw [hφ, layerProfileReconstruct_apply, latticeReconstruct, latticeSeries, tsum_eq_single 0]
    · rw [lattice_char_zero, mul_one, InwardSmoothBackground.chart,
        inwardBackgroundProfile_apply_zero_on_core _ _ _ _ _ ζ hcore, hframe,
        inv_smul_smul₀ hJ.ne', Complex.ofReal_re]
    · intro m hm
      rw [InwardSmoothBackground.chart, inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ ζ hm,
        zero_mul]
  unfold sphereSlow
  dsimp only
  rw [← sum_truncate_eq hK]
  apply sum_congr rfl
  intro j _
  by_cases hj : j < r + 1
  · rw [truncateProfile, ite_eq_left hj, ite_eq_left hj, hslow]
  · rw [truncateProfile, ite_eq_right hj, ite_eq_right hj, map_zero, Complex.zero_re, mul_zero]

private theorem combined_fast_sum (A : IncidentLabels N Λ) (ε : ℝ) {r K : ℕ}
    (hK : r + 3 ≤ K) (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere) :
    let w := frameProjection (P.centers k) (J • (y : Space))
    let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
    let φ := inwardPhasePullback a A.P A.d Λ ε (t, κ, w)
    (∑ j ∈ range K, ε ^ (j + 2) *
      (φ (truncateProfile (r + 3) (T.fast () k) j)).re) =
        T.sphereChartFast P A r ε k (κ, (y : Space), θ) := by
  let w := frameProjection (P.centers k) (J • (y : Space))
  let q : InwardPlanarPoint := (t, κ, w)
  let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
  let ζ : profileDomain a := ⟨(κ, w), κ.property, mem_univ _⟩
  let φ := inwardPhasePullback a A.P A.d Λ ε q
  have hφ : φ = layerProfileReconstruct ζ A.d
      (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε) :=
    combined_core_phase A ε t κ w
  have hfast (j : ℕ) : (φ (T.fast () k j)).re =
      (latticeReconstruct A.d ((T.fast () k j).representative (κ, w))
        (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε)).re := by
    rw [hφ, layerProfileReconstruct_apply]
    exact congrArg Complex.re (congrArg (fun f : WaveLattice → ℂ ↦
      latticeReconstruct A.d f (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε))
      (funext ((T.fast () k j).representative_apply ζ)).symm)
  unfold sphereChartFast
  dsimp only
  rw [← sum_truncate_eq hK]
  apply sum_congr rfl
  intro j _
  by_cases hj : j < r + 3
  · rw [truncateProfile, ite_eq_left hj, ite_eq_left hj, hfast]
  · rw [truncateProfile, ite_eq_right hj, ite_eq_right hj, map_zero, Complex.zero_re, mul_zero]

private theorem inwardRoundUntaperedPotential_eq_inwardCorePotential
    (A : IncidentLabels N Λ) (c : ℕ → ℝ) (ℓ ε : ℝ) {r K : ℕ} (hK : r + 3 ≤ K)
    (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : dist y (P.centers k) ≤ 4 * D / J) :
    T.inwardRoundUntaperedPotential P A c ℓ ε r K k (t, κ, (y : Space)) =
      T.inwardCorePotential P A c ℓ ε r K k
        (t, κ, frameProjection (P.centers k) (J • (y : Space))) := by
  let w := frameProjection (P.centers k) (J • (y : Space))
  let q : InwardPlanarPoint := (t, κ, w)
  let θ : ℝ × ℝ := ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)))
  let ζ : profileDomain a := ⟨(κ, w), κ.property, mem_univ _⟩
  let φ := inwardPhasePullback a A.P A.d Λ ε q
  have hφ : φ = layerProfileReconstruct ζ A.d
      (θ + ((Λ : ℝ) / A.P / ε) • w) (((κ : ℝ) - 1) / ε) :=
    combined_core_phase A ε t κ w
  have hrad (j : ℕ) : (φ (radialPotentialCoeff a c ℓ j)).re =
      radialProfilePotentialCoeff c ℓ j κ := by
    rw [hφ, layerProfileReconstruct_apply, latticeReconstruct, latticeSeries, tsum_eq_single 0]
    · simp only [radialPotentialCoeff_apply, latticeDelta, ite_true, mul_one,
        lattice_char_zero, Complex.ofReal_re]
      rfl
    · intro m hm
      simp only [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hm, mul_zero, zero_mul]
  have hsumS := T.combined_slow_sum P A ε (show r + 1 ≤ K by omega) k t κ y hy
  have hsumF := T.combined_fast_sum P A ε hK k t κ y
  let F := truncateProfile (r + 3) (T.fast () k)
  let H := truncateProfile (r + 1) (fun j ↦ (T.slow () j).chart (P.centers k)
    P.chart_pos P.chart_lt P.chart_inside)
  let R := ∑ j ∈ range K, ε ^ (j + 2) * radialProfilePotentialCoeff c ℓ j κ
  have hterm (j : ℕ) : (φ (profilePotential F H (radialPotentialCoeff a c ℓ) j)).re =
      radialProfilePotentialCoeff c ℓ j κ + (φ (H j)).re + (φ (F j)).re := by
    rw [profilePotential, map_add, map_add, Complex.add_re, Complex.add_re, hrad]
  have hmain := core_poly_real_sum (P := A.P) (d := A.d) (Λ := Λ) (ε := ε) (K := K)
    (profilePotential F H (radialPotentialCoeff a c ℓ))
    (q := q) (show q ∈ inwardPlanarDomain a from ⟨mem_univ _, ζ.property⟩)
  change _ = ∑ j ∈ range K, ε ^ (j + 2) *
    (φ (profilePotential F H (radialPotentialCoeff a c ℓ) j)).re at hmain
  simp only [hterm, mul_add, sum_add_distrib] at hmain
  change _ = R + (∑ j ∈ range K, ε ^ (j + 2) * (φ (H j)).re) +
    (∑ j ∈ range K, ε ^ (j + 2) * (φ (F j)).re) at hmain
  rw [show (∑ j ∈ range K, ε ^ (j + 2) * (φ (H j)).re) = _ from hsumS,
    show (∑ j ∈ range K, ε ^ (j + 2) * (φ (F j)).re) = _ from hsumF] at hmain
  change Real.log (κ : ℝ) / 2 + R +
    (T.sphereSlow P r ε (κ, (y : Space), θ) + T.sphereChartFast P A r ε k (κ, (y : Space), θ)) =
    (1 / 2 : ℝ) * Real.log (κ : ℝ) +
      inwardPlanarPolynomial A.P A.d Λ ε (X ^ 2 *
        profilePolynomial K (profilePotential F H (radialPotentialCoeff a c ℓ))) q
  rw [hmain, div_eq_mul_inv (Real.log (κ : ℝ)), one_div, mul_comm (Real.log (κ : ℝ))]
  ac_rfl

/-- The actual patched potential equals the evaluated planar potential
on the closed spherical core, including the beginning of the taper. -/
theorem inwardRoundPatchedPotential_eq_inwardCorePotential
    (A : IncidentLabels N Λ) (c : ℕ → ℝ) (ℓ ε : ℝ) {r K : ℕ} (hK : r + 3 ≤ K)
    (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : dist y (P.centers k) ≤ 3 * D / J) :
    T.inwardRoundPatchedPotential P A c ℓ ε r K (t, κ, (y : Space)) =
      T.inwardCorePotential P A c ℓ ε r K k
        (t, κ, frameProjection (P.centers k) (J • (y : Space))) := by
  let z : InwardSpherePoint := (κ, (y : Space),
    ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))))
  let b := Real.log (κ : ℝ) / 2 + ∑ j ∈ range K, ε ^ (j + 2) * radialProfilePotentialCoeff c ℓ j κ
  have hp : T.inwardRoundPatchedPotential P A c ℓ ε r K (t, κ, (y : Space)) =
      T.inwardRoundUntaperedPotential P A c ℓ ε r K k (t, κ, (y : Space)) :=
    congrArg (b + ·) (T.sphereCorrection_eq_add_chartFast P A r ε k z hy)
  exact hp.trans (T.inwardRoundUntaperedPotential_eq_inwardCorePotential P A c ℓ ε hK k t κ y
    (hy.trans P.taper_lt.le))

private abbrev RoundAmbientPoint := ℝ × ℝ × Space

private def roundAmbientSlab (a : ℝ) : Set RoundAmbientPoint :=
  univ ×ˢ Ici a ×ˢ univ

private theorem uniqueDiffOn_roundAmbientSlab (a : ℝ) :
    UniqueDiffOn ℝ (roundAmbientSlab a) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)

private theorem round_slice_direction {a : ℝ} {F : RoundAmbientPoint → ℝ}
    (hF : ContDiffOn ℝ ∞ F (roundAmbientSlab a)) (x : Space)
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ Ici a) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ F (q.1, q.2, x)) ((univ : Set ℝ) ×ˢ Ici a) q v =
      fderivWithin ℝ F (roundAmbientSlab a) (q.1, q.2, x) (v.1, v.2, 0) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] Space))
  let g := fun q : ℝ × ℝ ↦ (q.1, q.2, x)
  have hg : HasFDerivAt g L q := by
    have hd := L.hasFDerivAt (x := q)
    have he := hd.add_const (0, 0, x)
    apply he.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun w ↦ by
      change (w.1, w.2, x) = (w.1 + 0, w.2 + 0, 0 + x)
      rw [add_zero, add_zero, zero_add])
  have hmap : MapsTo g ((Set.univ : Set ℝ) ×ˢ Ici a) (roundAmbientSlab a) :=
    fun _ hz ↦ ⟨hz.1, hz.2, mem_univ _⟩
  have hD := ((hF.differentiableOn (by simp) _ (hmap hq)).hasFDerivWithinAt.comp q
    hg.hasFDerivWithinAt hmap).fderivWithin ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a)) q hq)
  exact congrArg (fun d : (ℝ × ℝ) →L[ℝ] ℝ ↦ d v) hD

private theorem round_model_residual_congr_slice {a J L t : ℝ}
    {F G : RoundAmbientPoint → ℝ}
    (hF : ContDiffOn ℝ ∞ F (roundAmbientSlab a))
    (hG : ContDiffOn ℝ ∞ G (roundAmbientSlab a))
    (κ : Ici a) (y : UnitSphere)
    (he : ∀ t (κ : Ici a), F (t, κ, (y : Space)) = G (t, κ, (y : Space)))
    (hang : sphericalLaplaceAtRadius J (fun x ↦ F (t, κ, x)) y =
      sphericalLaplaceAtRadius J (fun x ↦ G (t, κ, x)) y) :
    inwardRoundModelResidualWithin a J L F t κ y = inwardRoundModelResidualWithin a J L G t κ y := by
  let U := roundAmbientSlab a
  let s : Set (ℝ × ℝ) := univ ×ˢ Ici a
  let RF := fun z ↦ 2 * fderivWithin ℝ F U z (0, 1, 0)
  let RG := fun z ↦ 2 * fderivWithin ℝ G U z (0, 1, 0)
  have hRF : ContDiffOn ℝ ∞ RF U := contDiffOn_const.mul
    ((hF.fderivWithin (uniqueDiffOn_roundAmbientSlab a) (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hRG : ContDiffOn ℝ ∞ RG U := contDiffOn_const.mul
    ((hG.fderivWithin (uniqueDiffOn_roundAmbientSlab a) (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hFG : EqOn (fun q : ℝ × ℝ ↦ F (q.1, q.2, (y : Space)))
      (fun q : ℝ × ℝ ↦ G (q.1, q.2, (y : Space))) s :=
    fun q hq ↦ he q.1 ⟨q.2, hq.2⟩
  have hR : EqOn (fun q : ℝ × ℝ ↦ RF (q.1, q.2, (y : Space)))
      (fun q : ℝ × ℝ ↦ RG (q.1, q.2, (y : Space))) s := by
    intro q hq
    change 2 * fderivWithin ℝ F U (q.1, q.2, (y : Space)) (0, 1, 0) =
      2 * fderivWithin ℝ G U (q.1, q.2, (y : Space)) (0, 1, 0)
    rw [← round_slice_direction hF (y : Space) hq (0, 1), ← round_slice_direction hG
      (y : Space) hq (0, 1), fderivWithin_congr' hFG hq]
  have hx : (t, (κ : ℝ)) ∈ s := ⟨mem_univ _, κ.property⟩
  have hd (v : ℝ × ℝ) :
      fderivWithin ℝ RF U (t, κ, (y : Space)) (v.1, v.2, 0) =
        fderivWithin ℝ RG U (t, κ, (y : Space)) (v.1, v.2, 0) := by
    rw [← round_slice_direction hRF (y : Space) hx v, ← round_slice_direction hRG
      (y : Space) hx v, fderivWithin_congr' hR hx]
  change fderivWithin ℝ RF U (t, κ, (y : Space)) (1, 0, 0) +
    ((κ : ℝ) - 1 / RF (t, κ, (y : Space))) * fderivWithin ℝ RF U (t, κ, (y : Space)) (0, 1, 0) +
      sphericalLaplaceAtRadius J (fun x ↦ F (t, κ, x)) y / 2 + 2 * L =
    fderivWithin ℝ RG U (t, κ, (y : Space)) (1, 0, 0) +
      ((κ : ℝ) - 1 / RG (t, κ, (y : Space))) * fderivWithin ℝ RG U (t, κ, (y : Space)) (0, 1, 0) +
      sphericalLaplaceAtRadius J (fun x ↦ G (t, κ, x)) y / 2 + 2 * L
  have heR : RF (t, κ, (y : Space)) = RG (t, κ, (y : Space)) := hR hx
  rw [hd (1, 0), hd (0, 1), heR, hang]

private theorem angular_slice_smooth {a : ℝ} {F : RoundAmbientPoint → ℝ}
    (hF : ContDiffOn ℝ ∞ F (roundAmbientSlab a))
    (t : ℝ) (κ : Ici a) : ContDiff ℝ ∞ (fun x ↦ F (t, κ, x)) := by
  rw [← contDiffOn_univ]
  exact hF.comp ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn)
    (fun _ _ ↦ ⟨mem_univ _, κ.property, mem_univ _⟩)

private theorem sphericalLaplaceAtRadius_congr_closedBall {J R : ℝ} (hR : 0 < R) {p : Space}
    {y : UnitSphere} (hy : (y : Space) ∈ closedBall p R) {F G : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (he : EqOn F G (closedBall p R)) :
    sphericalLaplaceAtRadius J F y = sphericalLaplaceAtRadius J G y := by
  let s := closedBall p R
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_convex (convex_closedBall p R)
    (by rw [interior_closedBall p hR.ne']; exact nonempty_ball.mpr hR)
  have hjet (n : ℕ) : iteratedFDeriv ℝ n F (y : Space) = iteratedFDeriv ℝ n G (y : Space) := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hF.contDiffAt.of_le (by simp)) hy,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hs (hG.contDiffAt.of_le (by simp)) hy]
    exact iteratedFDerivWithin_congr he hy n
  have h₁ := congrArg (fun f ↦ f (fun _ ↦ (y : Space))) (hjet 1)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h₁
  have h₂ := congrArg (fun f ↦ f ![(y : Space), (y : Space)]) (hjet 2)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h₂
  unfold sphericalLaplaceAtRadius sphericalLaplaceAt
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ), InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  change fderiv ℝ (fderiv ℝ F) (y : Space) y y =
    fderiv ℝ (fderiv ℝ G) (y : Space) y y at h₂
  rw [hjet 2, h₁, h₂]


private theorem round_patched_potential_smooth
    {A : IncidentLabels N Λ} {D₁ : ℝ} {r : ℕ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)}
    (hb : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r T)
    (ha : 0 < a) (c : ℕ → ℝ) (ℓ ε : ℝ) (K : ℕ) (k : Fin P.count) :
    ContDiffOn ℝ ∞ (T.inwardRoundPatchedPotential P A c ℓ ε r K) (roundAmbientSlab a) ∧
      ContDiffOn ℝ ∞ (T.inwardRoundUntaperedPotential P A c ℓ ε r K k) (roundAmbientSlab a) := by
  let s := roundAmbientSlab a
  let g : RoundAmbientPoint → InwardSpherePoint := fun q ↦ (q.2.1, q.2.2,
    ε⁻¹ • (q.1 • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))))
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hm : MapsTo g s (inwardSphereDomain a) := by
    intro q hq
    unfold inwardSphereDomain
    exact ⟨hq.2.1, mem_univ _⟩
  have hr (i : ℕ) : ContDiff ℝ ∞ (fun q : RoundAmbientPoint ↦
      ε ^ (i + 2) * radialProfilePotentialCoeff c ℓ i q.2.1) :=
    contDiff_const.mul ((contDiff_radialProfilePotentialCoeff c ℓ i).comp contDiff_snd.fst)
  have hκ : ContDiffOn ℝ ∞ (fun q : RoundAmbientPoint ↦ q.2.1) s := contDiff_snd.fst.contDiffOn
  have hlog : ContDiffOn ℝ ∞ (fun q : RoundAmbientPoint ↦ Real.log q.2.1 / 2) s :=
    (hκ.log (fun _ hq ↦ (ha.trans_le hq.2.1).ne')).div_const _
  have hsum : ContDiffOn ℝ ∞ (fun q : RoundAmbientPoint ↦
      ∑ i ∈ range K, ε ^ (i + 2) * radialProfilePotentialCoeff c ℓ i q.2.1) s :=
    ContDiffOn.sum fun i _ ↦ (hr i).contDiffOn
  have hrad := hlog.add hsum
  refine ⟨hrad.add ((hb.contDiffOn_sphereCorrection P T ha.le ε).comp hg.contDiffOn hm), ?_⟩
  have hslow := T.contDiffOn_sphereSlow P r ε
  have hfast := T.contDiffOn_sphereChartFast P A r ε k
    (fun _ hi ↦ hb.rapid_sphere_fast P T ha.le k hi)
  exact hrad.add ((hslow.add hfast).comp hg.contDiffOn hm)

private theorem round_projected_potential_smooth {G : InwardPlanarPoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a)) (p : UnitSphere) :
    ContDiffOn ℝ ∞ (fun z : RoundAmbientPoint ↦
      G (z.1, z.2.1, frameProjection p (J • z.2.2))) (roundAmbientSlab a) := by
  let g : RoundAmbientPoint → InwardPlanarPoint := fun z ↦
    (z.1, z.2.1, frameProjectionCLM p (J • z.2.2))
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hm : MapsTo g (roundAmbientSlab a) (inwardPlanarDomain a) :=
    fun _ hz ↦ ⟨hz.1, hz.2.1, mem_univ _⟩
  exact hG.comp hg.contDiffOn hm

/-- The one-sided round model of the true spherical patch on the closed
core is the normalized planar residual plus the exact spherical angular
Hessian and gradient correction of the same history potential. -/
theorem inwardRoundModelResidualWithin_patched_eq_planar_add_round
    {A : IncidentLabels N Λ} {D₁ : ℝ} {r K : ℕ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)}
    (hb : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r T)
    (ha : 0 < a) (hK : r + 3 ≤ K) (c : ℕ → ℝ) (ℓ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : dist y (P.centers k) ≤ 3 * D / J) :
    let G := T.inwardCorePotential P A c ℓ ε r K k
    let q : InwardPlanarPoint := (t, κ, frameProjection (P.centers k) (J • (y : Space)))
    inwardRoundModelResidualWithin a J (ε ^ 2 * ℓ) (T.inwardRoundPatchedPotential P A c ℓ ε r K) t κ y =
      inwardPlanarModelResidual a (ε ^ 2 * ℓ) G q + inwardCoreRoundDefect J G q := by
  intro G q
  let F := T.inwardRoundPatchedPotential P A c ℓ ε r K
  let U := T.inwardRoundUntaperedPotential P A c ℓ ε r K k
  let V : RoundAmbientPoint → ℝ := fun z ↦ G (z.1, z.2.1, frameProjection (P.centers k) (J • z.2.2))
  have hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a) :=
    contDiffOn_inwardPlanarPotential ha hε K A.P A.d Λ _ _ _
  have hV : ContDiffOn ℝ ∞ V (roundAmbientSlab a) :=
    round_projected_potential_smooth hG (P.centers k)
  obtain ⟨hF, hU⟩ := round_patched_potential_smooth P T hb ha c ℓ ε K k
  have he : ∀ t (κ : Ici a), F (t, κ, (y : Space)) = V (t, κ, (y : Space)) :=
    fun t κ ↦ T.inwardRoundPatchedPotential_eq_inwardCorePotential P A c ℓ ε hK k t κ y hy
  have hball : EqOn (fun x ↦ F (t, κ, x)) (fun x ↦ U (t, κ, x))
      (closedBall (P.centers k : Space) (3 * D / J)) := by
    intro x hx
    let z : InwardSpherePoint := (κ, x,
      ε⁻¹ • (t • (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))))
    let b := Real.log (κ : ℝ) / 2 + ∑ i ∈ range K, ε ^ (i + 2) * radialProfilePotentialCoeff c ℓ i κ
    exact congrArg (b + ·) (T.sphereCorrection_eq_add_chartFast P A r ε k z (mem_closedBall.mp hx))
  have hFU := sphericalLaplaceAtRadius_congr_closedBall (J := J) P.taper_pos
    (mem_closedBall.mpr hy) (angular_slice_smooth hF t κ) (angular_slice_smooth hU t κ) hball
  have hUV : (fun x : UnitSphere ↦ U (t, κ, (x : Space))) =ᶠ[𝓝 y]
      (fun x : UnitSphere ↦ V (t, κ, (x : Space))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (hy.trans_lt P.taper_lt))] with x hx
    exact T.inwardRoundUntaperedPotential_eq_inwardCorePotential P A c ℓ ε hK k t κ x
      (mem_ball.mp hx).le
  have hh := sphericalLaplaceAt_congr
    ((angular_slice_smooth hU t κ).contDiffAt.of_le (by simp))
    ((angular_slice_smooth hV t κ).contDiffAt.of_le (by simp)) hUV
  have hang : sphericalLaplaceAtRadius J (fun x ↦ F (t, κ, x)) y =
      sphericalLaplaceAtRadius J (fun x ↦ V (t, κ, x)) y :=
    hFU.trans (congrArg ((J ^ 2)⁻¹ * ·) hh)
  exact (round_model_residual_congr_slice hF hV κ y he hang).trans
    (inwardRoundModelResidualWithin_frameProjection
      (zero_lt_one.trans_le P.radius_ge_one).ne' (P.centers k) y t κ hG κ.property)

/-- On any planar chart set with a spherical lift in the closed chord core,
the actual patched round residual has exactly the mixed jets of the
normalized planar residual plus the angular correction. -/
theorem iteratedFDerivWithin_inwardRoundModelResidualWithin_patched
    {A : IncidentLabels N Λ} {D₁ : ℝ} {r K : ℕ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)}
    (hb : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r T)
    (ha : 0 < a) (hK : r + 3 ≤ K) (c : ℕ → ℝ) (ℓ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin P.count) {s : Set InwardPlanarPoint} (hs : s ⊆ inwardPlanarDomain a)
    (y : InwardPlanarPoint → UnitSphere)
    (hy : ∀ z ∈ s, dist (y z) (P.centers k) ≤ 3 * D / J)
    (hp : ∀ z ∈ s, frameProjection (P.centers k) (J • (y z : Space)) = z.2.2)
    {x : InwardPlanarPoint} (hx : x ∈ s) (n : ℕ) :
    let G := T.inwardCorePotential P A c ℓ ε r K k
    iteratedFDerivWithin ℝ n (fun z ↦ inwardRoundModelResidualWithin a J (ε ^ 2 * ℓ)
      (T.inwardRoundPatchedPotential P A c ℓ ε r K) z.1 z.2.1 (y z)) s x =
      iteratedFDerivWithin ℝ n (fun z ↦
        inwardPlanarModelResidual a (ε ^ 2 * ℓ) G z + inwardCoreRoundDefect J G z) s x := by
  intro G
  apply iteratedFDerivWithin_congr _ hx n
  intro z hz
  have he := T.inwardRoundModelResidualWithin_patched_eq_planar_add_round P hb ha hK c ℓ hε
    k z.1 ⟨z.2.1, (hs hz).2.1⟩ (y z) (hy z hz)
  change _ = inwardPlanarModelResidual a (ε ^ 2 * ℓ) G
    (z.1, z.2.1, frameProjection (P.centers k) (J • (y z : Space))) +
      inwardCoreRoundDefect J G (z.1, z.2.1, frameProjection (P.centers k) (J • (y z : Space))) at he
  rw [hp z hz] at he
  exact he

section History

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))


private theorem combined_eval_profilePolynomial {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* ℂ) (ε : ℝ) (L : ℕ) (q : ℕ → A) :
    layerPolynomialEval φ ε (profilePolynomial L q) =
      ∑ i ∈ Finset.range L, (ε : ℂ) ^ i * φ (q i) := by
  simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom,
    eval₂_monomial, mul_comm]

private theorem combined_eval_velocity_series {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* ℂ) (ε : ℝ) (V : A[X]) (L : ℕ)
    (hzero : V.coeff 0 = 0) (hL : ∀ i ≥ L, V.coeff i = 0) :
    layerPolynomialEval φ ε (1 + V) =
      1 + ∑ i ∈ Finset.Ico 1 L, ε ^ i • φ (V.coeff i) := by
  have hV : profilePolynomial L V.coeff = V := by
    ext i
    rw [coeff_profilePolynomial]
    split
    · rfl
    · exact (hL i (by omega)).symm
  rw [map_add, map_one]
  congr 1
  conv_lhs => rw [← hV, combined_eval_profilePolynomial]
  calc
    _ = ∑ i ∈ Finset.Ico 1 L, (ε : ℂ) ^ i * φ (V.coeff i) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) ?_
      intro i hi hni
      have hi₀ : i = 0 := by
        by_contra h
        exact hni (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h, Finset.mem_range.mp hi⟩)
      subst i
      rw [hzero, map_zero, mul_zero]
    _ = _ := by simp only [Complex.real_smul, Complex.ofReal_pow]

private theorem combined_planar_residual_smooth {a L : ℝ} {G : InwardPlanarPoint → ℝ}
    {s : Set InwardPlanarPoint} (hs : s ⊆ inwardPlanarDomain a)
    (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a))
    (hR : ∀ x ∈ s, 2 * inwardPlanarDeriv a (0, 1, 0) G x ≠ 0) :
    ContDiffOn ℝ ∞ (inwardPlanarModelResidual a L G) s := by
  let U := inwardPlanarDomain a
  have hU : UniqueDiffOn ℝ U :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hd {f : InwardPlanarPoint → ℝ} (hf : ContDiffOn ℝ ∞ f U) (v : InwardPlanarPoint) :
      ContDiffOn ℝ ∞ (inwardPlanarDeriv a v f) U :=
    (hf.fderivWithin hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  let R := fun q ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G q
  have hRs : ContDiffOn ℝ ∞ R U := contDiffOn_const.mul (hd hG _)
  have hi : ContDiffOn ℝ ∞ (fun q ↦ 1 / R q) s :=
    contDiffOn_const.div (hRs.mono hs) hR
  have hκ : ContDiffOn ℝ ∞ (fun q : InwardPlanarPoint ↦ q.2.1) s := contDiff_snd.fst.contDiffOn
  exact (((hd hRs (1, 0, 0)).mono hs).add
    ((hκ.sub hi).mul ((hd hRs (0, 1, 0)).mono hs))).add
      (((hd (hd hG (0, 0, 1, 0)) (0, 0, 1, 0)).add
        (hd (hd hG (0, 0, 0, 1)) (0, 0, 0, 1))).mono hs |>.div_const 2) |>.add contDiffOn_const

private theorem combined_norm_velocity_tail {s : Set InwardPlanarPoint} (hs : UniqueDiffOn ℝ s)
    {x : InwardPlanarPoint} (hx : x ∈ s) (v : ℕ → InwardPlanarPoint → ℂ)
    (L : ℕ) {ε W B : ℝ} (he : 0 < ε) (hW : 1 ≤ W) (hB : 0 ≤ B)
    (hsmall : ((L : ℝ) * B + 1) * (ε * W ^ 3) ≤ 1 / 2)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) s)
    (hb : ∀ i, ‖iteratedFDerivWithin ℝ 0 (v i) s x‖ ≤ B * W ^ (i + 2)) :
    ‖∑ i ∈ Ico 1 L, ε ^ i • v i x‖ ≤ 1 / 2 := by
  have hnonneg : 0 ≤ (L : ℝ) * B := by positivity
  have hεW3 : ε * W ^ 3 ≤ 1 / 2 :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hnonneg)).trans hsmall
  have hεW : ε * W ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ hW (show 1 ≤ 3 by decide)) he.le).trans
      (hεW3.trans (by norm_num))
  have h := norm_iteratedFDerivWithin_inward_series_tail_le hs hx v 1 L 0 2
    he.le (zero_le_one.trans hW) hεW hB (fun i _ ↦ (hv i).of_le (by simp)) (fun i _ ↦ hb i)
  rw [norm_iteratedFDerivWithin_zero, pow_one] at h
  refine h.trans ?_
  calc
    _ = (L * B) * (ε * W ^ 3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hsmall

private theorem combined_norm_velocity_poly {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (K : ℕ) (A : IncidentLabels N Λ) (c : ℕ → ℝ) (ℓ : ℝ) (F H : ℕ → SlowProfile a)
    (hH : ∀ j (z : profileDomain a) m, m ≠ 0 → H j z m = 0)
    {x : InwardPlanarPoint} (hx : x ∈ inwardPlanarDomain a) :
    let Gb := radialPotentialCoeff a c ℓ
    let φ := inwardPhasePullback a A.P A.d Λ ε x
    let V := C (kappa a) * profileVelocityPolynomial K (inwardProfileOperators a A.P A.d Λ) F H Gb
    (layerPolynomialEval φ ε (1 + V)).re =
      x.2.1 * (2 * inwardPlanarDeriv a (0, 1, 0)
        (inwardPlanarPotential K A.P A.d Λ ε F H Gb) x) := by
  intro Gb φ V
  let R := profileVelocityPolynomial K (inwardProfileOperators a A.P A.d Λ) F H Gb
  have hfast (j : ℕ) : (inwardProfileOperators a A.P A.d Λ).fast (Gb j + H j) = 0 := by
    ext z m
    change fastDirectionalDerivation A.d 0 1 (Gb j + H j) z m = 0
    rw [fastDirectionalDerivation_apply]
    by_cases hm : m = 0
    · subst m
      simp [latticeCharDerivativeMultiplier, quadValue]
    · simp only [SlowProfile.add_apply, Gb, radialPotentialCoeff_apply, latticeDelta,
        ite_eq_right hm, hH j z m hm, mul_zero, add_zero]
  have hv := inwardPlanarVelocity_eq ha he.ne' K A.P A.d Λ F H Gb hfast hx
  change 2 * inwardPlanarDeriv a (0, 1, 0) (inwardPlanarPotential K A.P A.d Λ ε F H Gb) x =
    x.2.1⁻¹ + inwardPlanarPolynomial A.P A.d Λ ε R x at hv
  rw [hv]
  have hk : φ (kappa a) = (x.2.1 : ℂ) := by
    change inwardPhasePullback a A.P A.d Λ ε x (kappa a) = _
    rw [inwardPhasePullback_apply_of_mem A.P A.d Λ x ⟨hx.2.1, hx.2.2⟩,
      layerProfileReconstruct_apply, latticeReconstruct, latticeSeries, tsum_eq_single 0]
    · simp only [kappa_apply, latticeDelta, ite_true, mul_one, lattice_char_zero]
    · intro m hm
      simp only [kappa_apply, latticeDelta, ite_eq_right hm, mul_zero, zero_mul]
  have hp : inwardPlanarPolynomial A.P A.d Λ ε R x = (layerPolynomialEval φ ε R).re := by
    have hf (f : SlowProfile a) :
        inwardPlanarReal A.P A.d Λ ε f x = (φ f).re := by
      change _ = (inwardPhasePullback a A.P A.d Λ ε x f).re
      rw [inwardPhasePullback_apply_of_mem A.P A.d Λ x ⟨hx.2.1, hx.2.2⟩,
        layerProfileReconstruct_apply, inwardPlanarReal, inwardPlanarTrace]
      dsimp only
      rw [div_eq_inv_mul (x.2.1 - 1) ε]
      have heq := funext (f.representative_apply ⟨x.2, hx.2.1, hx.2.2⟩)
      change f.representative x.2 = _ at heq
      rw [heq]
    simp only [inwardPlanarPolynomial, layerPolynomialEval, coe_eval₂RingHom, eval₂_eq_sum,
      Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hf, mul_comm]
  change (layerPolynomialEval φ ε (1 + C (kappa a) * R)).re = _
  rw [map_add, map_one, map_mul, show layerPolynomialEval φ ε (C (kappa a)) = φ (kappa a)
    from eval₂_C _ _, hk, hp, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    mul_add, mul_inv_cancel₀ (ha.trans_le hx.2.1).ne']

private theorem combined_core_projected_norm_le {p y : UnitSphere} {J D : ℝ}
    (hJ : 0 < J) (hy : dist y p ≤ 3 * D / J) :
    ‖frameProjection p (J • (y : Space))‖ ≤ 3 * D := by
  have hp := (frameProjectionCLM p).le_opNorm (J • ((y : Space) - p))
  have hp₀ : frameProjectionCLM p (J • (p : Space)) = 0 := by
    rw [map_smul, frameProjectionCLM_apply, frameProjection, sphereFrame_apply_center]
    exact smul_zero J
  rw [norm_smul, Real.norm_of_nonneg hJ.le] at hp
  rw [show frameProjectionCLM p (J • ((y : Space) - p)) =
    frameProjectionCLM p (J • (y : Space)) by rw [smul_sub, map_sub, hp₀, sub_zero]] at hp
  calc
    _ ≤ _ := hp
    _ ≤ J * dist y p := by
      rw [show dist y p = ‖(y : Space) - p‖ from dist_eq_norm (y : Space) (p : Space)]
      exact mul_le_of_le_one_left (by positivity) (norm_frameProjectionCLM_le_one p)
    _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ hJ).mp hy

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- One completed stage and one epsilon threshold control the mixed jets
of the normalized round core residual through the prescribed order. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_round_core_residual_le
    (j : ℕ) (accuracy : ℝ) :
    ∀ r, inwardCoreResidualStage j accuracy ≤ r → r ≤ M → ∀ K, r + 3 ≤ K →
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u,
        ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (t : ℝ) (κ : Ici (a u)) (y : UnitSphere),
          (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
          dist y ((P u).centers k) ≤ 3 * D u / J u →
          ∀ n ≤ j,
          let A := incidentLabels hN hΛ
          let G := (S u r).inwardCorePotential (P u) A c ℓ (ε u) r K k
          let s : Set InwardPlanarPoint := univ ×ˢ
            (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
          let x : InwardPlanarPoint := (t, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
          ‖iteratedFDerivWithin ℝ n (fun z ↦
            inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G z +
              inwardCoreRoundDefect (J u) G z) s x‖ ≤ C * ε u ^ accuracy ∧
          ∀ {v : Set InwardPlanarPoint}, v ⊆ s → UniqueDiffOn ℝ v → x ∈ v →
            (∀ z ∈ v, z.2.2 ∈ frameChartDisk (J u) ∧
              dist (frameChart ((P u).centers k) (J u) z.2.2)
                (J u • ((P u).centers k : Space)) ≤ 3 * D u) →
            ‖iteratedFDerivWithin ℝ n (fun z ↦ inwardRoundModelResidualWithin (a u) (J u)
              (ε u ^ 2 * ℓ) ((S u r).inwardRoundPatchedPotential (P u) A c ℓ (ε u) r K)
              z.1 z.2.1 (frameChartDirection ((P u).centers k) (J u) z.2.2)) v x‖ ≤
                C * ε u ^ accuracy := by
  intro r hr hrM K hK
  let A := incidentLabels hN hΛ
  obtain ⟨Cf, hCf, ηf, hηf, hf⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_planar_core_residual_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius j accuracy r hr hrM K (by omega)
  have hfast : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro n j b
    obtain ⟨C, hC, hb⟩ := hfast₀ n j b 0
    exact ⟨C, hC, fun u k m hm l hl w hw z ↦ by
      simpa only [profileSlowWeight, pow_zero, mul_one] using hb u k m hm l hl w hw z⟩
  obtain ⟨q, hq⟩ := exists_nat_ge accuracy
  obtain ⟨Cr, hCr, hround⟩ := History.eventually_norm_iteratedFDerivWithin_inwardCoreRoundDefect_le_pow
    P hist ha hD hJ hD₁ B hB hfast hslow₀ hℓ K j q
  obtain ⟨ηr, hηr, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hround
  obtain ⟨_, Lv, _, hLv, hjet⟩ :=
    History.exists_uniform_flat_physical_coefficient_jet_budgets_of_varying_starts
      P hist ha hD hJ hD₁ B hB hfast hslow₀ K
  obtain ⟨_, _, Bv, hBv, hjet⟩ := hjet 0
  obtain ⟨ηv, hηv, hsmall⟩ := exists_inward_rational_tail_smallness Lv hBv
  refine ⟨Cf + Cr, add_nonneg hCf hCr, min ηv (min ηf ηr),
    lt_min hηv.1 (lt_min hηf hηr), ?_⟩
  intro u he hal hrnd k t κ y hκ hy n hn A' G s x
  have he₀ := he.1
  have hev : ε u ≤ ηv := he.2.le.trans (min_le_left _ _)
  have he₁ := hev.trans hηv.2
  have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hrad : (1 : ℝ) ≤ ε u ^ (-(1 / 32 : ℝ)) := by
    rw [← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge he₀ he₁ (by norm_num)
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (by linarith only [(ha u).2, hrad])).prod uniqueDiffOn_univ)
  have hsub : s ⊆ inwardPlanarDomain (a u) := fun _ hz ↦ ⟨hz.1, hz.2.1.1, hz.2.2⟩
  have hx : x ∈ s := ⟨mem_univ _, ⟨κ.property, hκ⟩, mem_univ _⟩
  have hDpow : D₁ u ^ 8 ≤ ε u ^ (-(1 / 16) : ℝ) := by
    rw [hheatScale u, ← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
    norm_num
  have hDD₁ : D u ≤ D₁ u := by
    rw [hchartScale u, hheatScale u]
    exact Real.rpow_le_rpow_of_exponent_ge he₀ he₁ (by norm_num)
  let F := truncateProfile (r + 3) ((S u r).fast () k)
  let H := truncateProfile (r + 1) (fun i ↦ ((S u r).slow () i).chart
    ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
  let Gb := radialPotentialCoeff (a u) c ℓ
  let O := inwardProfileOperators (a u) A.P A.d Λ
  let φ := inwardPhasePullback (a u) A.P A.d Λ (ε u)
  let V := C (kappa (a u)) * profileVelocityPolynomial K O F H Gb
  let W := fun z : InwardPhasePoint ↦ D₁ u ^ 8 * (1 + z.2.1)
  have hm : MapsTo Prod.snd s (profileDomain (a u)) :=
    fun _ hz ↦ ⟨hz.2.1.1, hz.2.2⟩
  obtain ⟨_, hvsm, hcoeff⟩ := hjet u r hrM k he₀ hs hm
  have hH (i : ℕ) (z : profileDomain (a u)) (m : WaveLattice) (hm : m ≠ 0) :
      H i z m = 0 := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ z hm
    · exact SlowProfile.zero_apply z m
  have hR (z : InwardPlanarPoint) (hz : z ∈ s) :
      2 * inwardPlanarDeriv (a u) (0, 1, 0) G z ≠ 0 := by
    have hκ₀ := ha₀.le.trans (hm hz).1
    have hW : 1 ≤ W z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hD₁ u))
      (le_add_of_nonneg_right hκ₀)
    have hb := combined_norm_velocity_tail hs hz (fun i x ↦ φ x (V.coeff i)) Lv he₀ hW hBv
      (hsmall ⟨he₀, hev⟩ (hD₁ u) hκ₀ hDpow hz.2.1.2) hvsm (fun i ↦ by
        simpa only [pow_zero, mul_one] using (hcoeff z hz 0 le_rfl i).2)
    have hvzero : V.coeff 0 = 0 := by simp [V, profileVelocityPolynomial]
    have hseries := combined_eval_velocity_series (φ z) (ε u) V Lv hvzero (hLv u r hrM k)
    have heq := combined_norm_velocity_poly ha₀ he₀ K A c ℓ F H hH (hsub hz)
    change (layerPolynomialEval (φ z) (ε u) (1 + V)).re =
      z.2.1 * (2 * inwardPlanarDeriv (a u) (0, 1, 0) G z) at heq
    rw [hseries, Complex.add_re, Complex.one_re] at heq
    have hab := (Complex.abs_re_le_norm _).trans hb
    intro hzero
    rw [hzero, mul_zero] at heq
    linarith only [heq, (abs_le.mp hab).1]
  have hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain (a u)) :=
    contDiffOn_inwardPlanarPotential ha₀ he₀ K A.P A.d Λ F H Gb
  have hflat := combined_planar_residual_smooth (L := ε u ^ 2 * ℓ) hsub hG hR
  have hdef := (contDiffOn_inwardCoreRoundDefect (J := J u) hG).mono hsub
  have hjets := fun_iteratedFDerivWithin_add_apply ((hflat x hx).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    ((hdef x hx).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) hs hx
  have hflat' : ‖iteratedFDerivWithin ℝ n (inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G) s x‖ ≤
      Cf * ε u ^ accuracy :=
    hf u ⟨he₀, he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      hal hrnd k t κ y hκ hy n hn
  have hw := combined_core_projected_norm_le (zero_lt_one.trans_le (P u).radius_ge_one) hy
  have hround' : ‖iteratedFDerivWithin ℝ n (inwardCoreRoundDefect (J u) G) s x‖ ≤ Cr * ε u ^ accuracy := by
    rw [iteratedFDerivWithin_inwardCoreRoundDefect_subset hG hs hsub hx]
    have hjet := hcut ⟨he₀, he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      u r hrM k hal hrnd (hradius u) hDD₁ hDpow (hsub hx) hκ hw n hn
    refine hjet.trans (mul_le_mul_of_nonneg_left ?_ hCr)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he₀ he₁ hq
  have hsum : ‖iteratedFDerivWithin ℝ n (fun z ↦
      inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G z + inwardCoreRoundDefect (J u) G z) s x‖ ≤
      (Cf + Cr) * ε u ^ accuracy := by
    rw [hjets]
    exact (norm_add_le _ _).trans ((add_le_add hflat' hround').trans_eq (by rw [add_mul]))
  refine ⟨hsum, ?_⟩
  intro v hvs hv hxv hcore
  let Y (z : InwardPlanarPoint) := frameChartDirection ((P u).centers k) (J u) z.2.2
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  have hY (z : InwardPlanarPoint) (hz : z ∈ v) :
      dist (Y z) ((P u).centers k) ≤ 3 * D u / J u := by
    apply (le_div_iff₀ hJ₀).mpr
    have hdist := dist_sphereDilation hJ₀ (Y z) ((P u).centers k)
    change dist (J u • (Y z : Space)) (J u • ((P u).centers k : Space)) =
      J u * dist (Y z) ((P u).centers k) at hdist
    rw [mul_comm, ← hdist, smul_frameChartDirection hJ₀ _ (hcore z hz).1]
    exact (hcore z hz).2
  have hproj (z : InwardPlanarPoint) (hz : z ∈ v) :
      frameProjection ((P u).centers k) (J u • (Y z : Space)) = z.2.2 := by
    rw [smul_frameChartDirection hJ₀ _ (hcore z hz).1, frameProjection_frameChart]
  change ‖iteratedFDerivWithin ℝ n (fun z ↦ inwardRoundModelResidualWithin (a u) (J u)
    (ε u ^ 2 * ℓ) ((S u r).inwardRoundPatchedPotential (P u) A c ℓ (ε u) r K)
    z.1 z.2.1 (Y z)) v x‖ ≤ (Cf + Cr) * ε u ^ accuracy
  rw [(S u r).iteratedFDerivWithin_inwardRoundModelResidualWithin_patched (P u)
    ((hist u).bounds r hrM) ha₀ hK c ℓ he₀ k (hvs.trans hsub) Y hY hproj hxv n,
    iteratedFDerivWithin_subset hvs hv hs ((hflat.add hdef).of_le (by simp)) hxv]
  exact hsum


private theorem combined_tapered_fast_eq {a J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (k : Fin P.count) (hD : 0 < D)
    (h₁ : 0 < 3 * D / 1) (h₂ : 3 * D / 1 < 4 * D / 1) :
    T.sphereTaperedFast P A r ε k ∘ inwardSphereUnitCoordinates J =
      fun z ↦ radialCutoff h₁ h₂ (z.2.1 - J • (P.centers k : Space)) *
        ∑ i ∈ range (r + 3), ε ^ (i + 2) *
          inwardSphereFastCoefficient (T.fast () k i) A.d (P.centers k) 1
            ((Λ : ℝ) / A.P / ε) ε z := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  funext z
  simp only [Function.comp_apply]
  unfold sphereTaperedFast sphereChartFast inwardSphereUnitCoordinates inwardSphereFastCoefficient
  simp only [one_smul, smul_smul, mul_inv_cancel₀ hJ.ne']
  have hscale : J / D * J⁻¹ = 1 / D := by
    rw [div_eq_mul_inv J, mul_right_comm, mul_inv_cancel₀ hJ.ne', one_mul, one_div]
  rw [radialCutoff_three_four_apply hJ hD P.taper_pos P.taper_lt,
    radialCutoff_three_four_apply zero_lt_one hD h₁ h₂]
  simp only [smul_sub, smul_smul, hscale, div_mul_eq_mul_div, one_mul]

private theorem combined_patch_sub_slow_germ {a J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (k : Fin P.count)
    (κ : ℝ) (y : UnitSphere) (θ : ℝ × ℝ)
    (hy : dist (J • (y : Space)) (J • (P.centers k : Space)) ≤ 4 * D) :
    (fun z ↦ T.sphereCorrection P A r ε (inwardSphereUnitCoordinates J z) -
      T.sphereSlow P r ε (inwardSphereUnitCoordinates J z)) =ᶠ[𝓝 (κ, J • (y : Space), θ)]
        T.sphereTaperedFast P A r ε k ∘ inwardSphereUnitCoordinates J := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hu : dist y (P.centers k) ≤ 4 * D / J := by
    apply (le_div_iff₀ hJ).mpr
    change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) ≤ 4 * D at hy
    rw [dist_sphereDilation, mul_comm J] at hy
    exact hy
  let z : InwardSpherePoint := (κ, J • (y : Space), θ)
  let f := inwardSphereUnitCoordinates J
  have hf : ContinuousAt f z := by unfold f inwardSphereUnitCoordinates; fun_prop
  have hfz : f z = (κ, (y : Space), θ) := by
    dsimp only [f, inwardSphereUnitCoordinates, z]
    rw [inv_smul_smul₀ hJ.ne']
  have hh := (T.sphereCorrection_eventuallyEq_add_taperedFast P A r ε k (f z)
    (by rw [hfz]; exact hu)).comp_tendsto hf
  filter_upwards [hh] with w hw
  exact (congrArg (fun v : ℝ ↦ v - T.sphereSlow P r ε (f w)) hw).trans
    (add_sub_cancel_left _ _)

include hist ha hD hJ hD₁ B hB hfast₀ hslow₀ hchartScale hheatScale in
/-- The actual spherical patch differs from its slow part by arbitrarily
small mixed jets on the entire closed physical taper annulus. This is
uniform in the varying starts and all charts of the selected stage. -/
theorem History.exists_uniform_inward_round_annulus_patch_jets
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : ∀ u, 0 < d u) (hdD : ∀ u, d u ≤ D u)
    {r : ℕ} (hr : r ≤ M) (j : ℕ) (accuracy : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u (k : Fin (P u).count) (κ : Ici (a u)) (y : UnitSphere) (θ : ℝ × ℝ),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ n ≤ j, ‖iteratedFDerivWithin ℝ n (fun z ↦
        (S u r).sphereCorrection (P u) (incidentLabels hN hΛ) r (ε u)
            (inwardSphereUnitCoordinates (J u) z) -
          (S u r).sphereSlow (P u) r (ε u) (inwardSphereUnitCoordinates (J u) z))
        (inwardSphereDomain (a u)) (κ, J u • (y : Space), θ)‖ ≤ C * ε u ^ accuracy := by
  classical
  let I := Σ u : ι, Fin (P u).count × Fin (r + 3)
  let A := incidentLabels hN hΛ
  let F (x : I) := (S x.1 r).fast () x.2.1 x.2.2
  let E (x : I) := tsupport ((P x.1).envelope x.2.1)
  have hne (x : I) : (E x).Nonempty := by
    obtain ⟨q, hq⟩ := (P x.1).packets_nonempty (hd x.1) (hdD x.1) x.2.1
    have hval := ((P x.1).envelope_on_core x.2.1 q hq q
      (by rw [dist_self]; exact div_nonneg (div_nonneg (hd x.1).le
        (zero_le_one.trans (P x.1).radius_ge_one)) (by norm_num))).2
    exact ⟨_, subset_tsupport _ (by
      change (P x.1).envelope x.2.1 _ ≠ 0
      rw [hval]
      exact one_ne_zero)⟩
  have hjets (n l b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ i ≤ n,
      ∀ z : profileDomain (a x.1), profileSlowWeight (E x) b s z * (F x).jetSeminorm i l z ≤
        C * D₁ x.1 ^ (8 * x.2.2.val) := by
    obtain ⟨C, hC, hb, _⟩ := History.exists_uniform_weighted_jets_of_varying_starts
      P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀ n l b s
    exact ⟨C, hC, fun x i hi z ↦ hb r hr x.1 x.2.1 x.2.2 (by omega) i hi l le_rfl z⟩
  choose C hC hb using fun n : ℕ ↦ exists_norm_iteratedFDerivWithin_inward_chord_annulus_le_rpow
    (M := r + 2) (D₁ := fun x : I ↦ D₁ x.1) (S := E) (m := fun x ↦ x.2.2.val)
    F (fun x ↦ (P x.1).centers x.2.1) (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1)
    (fun x ↦ hchartScale x.1) (fun x ↦ (hheatScale x.1).le) (fun x ↦ hD₁ x.1)
    (fun x ↦ by omega) (fun x ↦ hJ x.1) hne (fun x ↦ (P x.1).envelope_disk _) hjets
    A.d n 0 0 ((Λ : ℝ) / A.P) accuracy
  choose L hL hl using exists_norm_iteratedFDerivWithin_inward_chord_cutoff_mul_le
  let C₀ := ∑ n ∈ range (j + 1), C n
  let L₀ := ∑ n ∈ range (j + 1), L n
  have hC₀ : 0 ≤ C₀ := sum_nonneg (fun n _ ↦ hC n)
  have hL₀ : 0 ≤ L₀ := sum_nonneg (fun n _ ↦ hL n)
  refine ⟨L₀ * ((r + 3 : ℝ) * C₀), by positivity, ?_⟩
  intro u k κ y θ hlo hhi n hn
  let z : InwardSpherePoint := (κ, J u • (y : Space), θ)
  let s := inwardSphereDomain (a u)
  have hz : z ∈ s := by
    unfold s inwardSphereDomain
    exact ⟨κ.property, mem_univ _⟩
  let g i := inwardSphereFastCoefficient ((S u r).fast () k i) A.d ((P u).centers k) 1
    ((Λ : ℝ) / A.P / ε u) (ε u)
  let U := fun w ↦ ∑ i ∈ range (r + 3), ε u ^ (i + 2) * g i w
  have hu (i : ℕ) (hi : i ∈ range (r + 3)) : ContDiffOn ℝ ∞ (g i) s :=
    (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _
      (((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) k (mem_range_succ_iff.mp hi))
      _ _ _ _ _).1
  have hU : ContDiffOn ℝ ∞ U s := ContDiffOn.sum (fun i hi ↦ contDiffOn_const.mul (hu i hi))
  have hpow := Real.rpow_nonneg (hε u).le accuracy
  have hjet (l : ℕ) (hlj : l ≤ j) :
      ‖iteratedFDerivWithin ℝ l U s z‖ ≤ ((r + 3 : ℝ) * C₀) * ε u ^ accuracy := by
    unfold U
    have hs := uniqueDiffOn_inwardSphereDomain (a u)
    rw [iteratedFDerivWithin_fun_sum_apply hs hz (fun i hi ↦
      ((contDiffOn_const.mul (hu i hi)) z hz).of_le (by simp))]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ C₀ * ε u ^ accuracy)
      (fun i hi ↦ ?_)).trans_eq ?_)
    · let x : I := ⟨u, k, ⟨i, mem_range.mp hi⟩⟩
      have hg : ‖iteratedFDerivWithin ℝ l (g i) s z‖ ≤ C l * ε u ^ accuracy := by
        simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hb l x κ y θ hlo hhi
      change ‖iteratedFDerivWithin ℝ l ((ε u ^ (i + 2)) • g i) s z‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply ((hu i hi z hz).of_le (by simp)) hs hz,
        norm_smul, Real.norm_of_nonneg (pow_nonneg (hε u).le _)]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε u).le (hε₁ u))).trans hg).trans
        (mul_le_mul_of_nonneg_right (single_le_sum (fun i _ ↦ hC i)
          (mem_range_succ_iff.mpr hlj)) hpow)
    · simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc]
  have hD₀ := zero_lt_one.trans_le (hD u)
  have h₁ : 0 < 3 * D u / 1 := by positivity
  have h₂ : 3 * D u / 1 < 4 * D u / 1 := by linarith
  have hg := combined_patch_sub_slow_germ (P u) (S u r) A r (ε u) k κ y θ hhi
  rw [(hg.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hg.eq_of_nhds n,
    combined_tapered_fast_eq (P u) (S u r) A r (ε u) k hD₀ h₁ h₂]
  refine (hl n (hD u) h₁ h₂ (J u • ((P u).centers k : Space)) U hU z hz
    (by positivity) (fun l hln ↦ hjet l (hln.trans hn))).trans ?_
  rw [mul_assoc L₀]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun i _ ↦ hL i)
    (mem_range_succ_iff.mpr hn)) (by positivity)

end History

end InwardSequenceStage

end

end NLW
