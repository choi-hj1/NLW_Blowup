module

public import NLW.Angular.OutgoingFlatIdentification
public import NLW.Angular.InwardTiltFourier

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring

/-! # Linear flat expansion of the outgoing particular correction

The pair profile is differentiated before graph substitution. Its two incident
angles move with their respective outgoing roots.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

noncomputable section

private theorem clm_add_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F) (v : E) : (A + B) v = A v + B v := rfl

private theorem clm_smul_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (A : E →L[ℝ] F) (v : E) : (a • A) v = a • A v := rfl

private theorem clm_zero_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) : (0 : E →L[ℝ] F) v = 0 := rfl

/-- The independent variables of one pair profile at the transported chart point. -/
@[expose] def outgoingPairChart (N Λ : ℕ) (ε κ : ℝ) (i j : AngularIndex N)
    (x : OutgoingJetPoint) : OutgoingPairPoint :=
  (κ + ε * x.1, x.2.1,
    outgoingAngularPhase N Λ ε i (κ + ε * x.1) x.2.2,
    outgoingAngularPhase N Λ ε j (κ + ε * x.1) x.2.2)

/-- The fixed-angle profile underlying one summand of the particular correction. -/
@[expose] def outgoingPairProfile (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (i j : AngularIndex N) (p : OutgoingPairPoint) : ℝ :=
  outgoingPairCorrection p.1 (angularTemporal N i) (angularTemporal N j)
    (angularWaveVector N Λ i) (angularWaveVector N Λ j)
    (incidentAmplitude N Λ lam) (incidentAmplitude N Λ lam)
    p.2.1 p.2.2.1 p.2.2.2

/-- Angular label evaluated on a flat direction. -/
@[expose] def outgoingPairAngleRate (N : ℕ) (i : AngularIndex N) (v : OutgoingJetPoint) : ℝ :=
  (angularLabel N i).1 * v.2.2.1 + (angularLabel N i).2 * v.2.2.2

/-- Transported phase rate, including the radial part. -/
@[expose] def outgoingPairPhaseRate (N Λ : ℕ) (i : AngularIndex N) (r : ℝ) (v : OutgoingJetPoint) : ℝ :=
  outgoingPairAngleRate N i v - outgoingAngularRoot N Λ i r * v.1

private def pairTangent (N Λ : ℕ) (ε : ℝ) (i j : AngularIndex N) (r : ℝ) (v : OutgoingJetPoint) : OutgoingPairPoint :=
  (ε * v.1, v.2.1, outgoingPairPhaseRate N Λ i r v, outgoingPairPhaseRate N Λ j r v)

/-- The second derivative of the pair chart divided by the outgoing scale. -/
@[expose] def outgoingPairBend (N Λ : ℕ) (i j : AngularIndex N) (r : ℝ) (v w : OutgoingJetPoint) : OutgoingPairPoint :=
  (0, 0, -deriv (outgoingAngularRoot N Λ i) r * v.1 * w.1,
    -deriv (outgoingAngularRoot N Λ j) r * v.1 * w.1)

private def angleCLM (N : ℕ) (i : AngularIndex N) : OutgoingJetPoint →L[ℝ] ℝ :=
  ((angularLabel N i).1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
  ((angularLabel N i).2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private theorem phase_fderiv (N Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0)
    (i : AngularIndex N) (x : OutgoingJetPoint) :
    HasFDerivAt (fun z : OutgoingJetPoint => outgoingAngularPhase N Λ ε i (κ + ε * z.1) z.2.2)
      (angleCLM N i - outgoingAngularRoot N Λ i (κ + ε * x.1) •
        ContinuousLinearMap.fst ℝ ℝ _) x := by
  let L := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let r := fun z => κ + ε * L z
  have hr : HasFDerivAt r (ε • L) x :=
    (L.hasFDerivAt.const_mul ε).const_add κ
  have h := (hasDerivAt_outgoingAngularPhase N Λ ε (r x) i (0, 0)).comp_hasFDerivAt x hr
  have he : (fun z : OutgoingJetPoint => outgoingAngularPhase N Λ ε i (κ + ε * z.1) z.2.2) =
      fun z => angleCLM N i z + outgoingAngularPhase N Λ ε i (r z) (0, 0) := by
    funext z
    simp [outgoingAngularPhase, angularPhase, angleCLM, r, L]
    ring
  rw [he]
  convert (angleCLM N i).hasFDerivAt.add h using 1
  · rfl
  · rw [smul_smul, show -(outgoingAngularRoot N Λ i (r x) / ε) * ε =
        -outgoingAngularRoot N Λ i (r x) by field_simp]
    rw [neg_smul, sub_eq_add_neg]
    rfl

private theorem chart_fderiv (N Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0)
    (i j : AngularIndex N) (x : OutgoingJetPoint) :
    DifferentiableAt ℝ (outgoingPairChart N Λ ε κ i j) x ∧
      ∀ v, fderiv ℝ (outgoingPairChart N Λ ε κ i j) x v =
        pairTangent N Λ ε i j (κ + ε * x.1) v := by
  let L := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let Y := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  have hr : HasFDerivAt (fun z => κ + ε * L z) (ε • L) x :=
    (L.hasFDerivAt.const_mul ε).const_add κ
  have h := hr.prodMk (Y.hasFDerivAt.prodMk
    ((phase_fderiv N Λ (κ := κ) hε i x).prodMk (phase_fderiv N Λ (κ := κ) hε j x)))
  change HasFDerivAt (outgoingPairChart N Λ ε κ i j) _ x at h
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  rfl

private theorem temporal_pos {N : ℕ} (hN : 0 < N) (i : AngularIndex N) :
    0 < angularTemporal N i :=
  zero_lt_one.trans_le (angular_temporal_bounds hN i).1

private theorem planar_pos {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    (i : AngularIndex N) : 0 < planarNormSq (angularWaveVector N Λ i) := by
  have h := (div_pos (pow_pos hΛ 2) (by norm_num : (0 : ℝ) < 32)).trans_le
    (angular_radial_bounds hN (Λ : ℝ) i).1
  exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) (temporal_pos hN i))).mp h

private theorem root_smooth {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    (i : AngularIndex N) {r : ℝ} (hr : r ≤ 1) :
    ContDiffAt ℝ ∞ (outgoingAngularRoot N Λ i) r := by
  apply contDiffAt_outgoing_root (temporal_pos hN i).ne'
  unfold outgoingDiscriminant
  have h := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (planar_pos hN hΛ i).le)
    (sq_nonneg (angularTemporal N i))
  linarith

private theorem tangent_fderiv {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    (ε κ : ℝ) (i j : AngularIndex N) (x : OutgoingJetPoint)
    (hx : κ + ε * x.1 ≤ 1) (w : OutgoingJetPoint) :
    let T := fun z : OutgoingJetPoint => pairTangent N Λ ε i j (κ + ε * z.1) w
    DifferentiableAt ℝ T x ∧ ∀ v,
      fderiv ℝ T x v = ε • outgoingPairBend N Λ i j (κ + ε * x.1) v w := by
  intro T
  let L := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let r := fun z => κ + ε * L z
  have hr : HasFDerivAt r (ε • L) x :=
    (L.hasFDerivAt.const_mul ε).const_add κ
  have h (k : AngularIndex N) :=
    (HasDerivAt.comp_hasFDerivAt x
      (((root_smooth hN hΛ k hx).differentiableAt (by simp)).hasDerivAt.mul_const w.1)
      hr).const_sub (outgoingPairAngleRate N k w)
  have ht := (hasFDerivAt_const (𝕜 := ℝ) (ε * w.1) x).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) w.2.1 x).prodMk ((h i).prodMk (h j)))
  change HasFDerivAt (𝕜 := ℝ) T _ x at ht
  refine ⟨ht.differentiableAt, fun v => ?_⟩
  rw [ht.fderiv]
  change (0, 0, -((deriv (outgoingAngularRoot N Λ i) (r x) * w.1) * (ε * v.1)),
    -((deriv (outgoingAngularRoot N Λ j) (r x) * w.1) * (ε * v.1))) = _
  simp only [outgoingPairBend, Prod.smul_mk, smul_zero, smul_eq_mul,
    show r x = κ + ε * x.1 from rfl]
  congr 3 <;> ring

/-- The fixed-variable Hessian of a pair profile applied to two directions. -/
@[expose] def outgoingPairHessian (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint) (v w : OutgoingPairPoint) : ℝ :=
  fderiv ℝ (fderiv ℝ F) p v w

private theorem pair_chain_two {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    {ε κ : ℝ} (hε : ε ≠ 0) (i j : AngularIndex N) {x : OutgoingJetPoint}
    (hx : κ + ε * x.1 ≤ 1) {F : OutgoingPairPoint → ℝ}
    (hF : ContDiffAt ℝ ∞ F (outgoingPairChart N Λ ε κ i j x)) (v w : OutgoingJetPoint) :
    let J := outgoingPairChart N Λ ε κ i j
    let r := κ + ε * x.1
    outgoingFlatD v (outgoingFlatD w (F ∘ J)) x =
      outgoingPairHessian F (J x) (pairTangent N Λ ε i j r v) (pairTangent N Λ ε i j r w) +
        ε * fderiv ℝ F (J x) (outgoingPairBend N Λ i j r v w) := by
  intro J r
  let T := fun z : OutgoingJetPoint => pairTangent N Λ ε i j (κ + ε * z.1) w
  have hJ := (chart_fderiv N Λ (κ := κ) hε i j x).1
  have he : outgoingFlatD w (F ∘ J) =ᶠ[nhds x] fun z => fderiv ℝ F (J z) (T z) := by
    filter_upwards [hJ.continuousAt.preimage_mem_nhds
      ((hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with z hz
    change ContDiffAt ℝ 1 F (J z) at hz
    have hJz := chart_fderiv N Λ (κ := κ) hε i j z
    unfold outgoingFlatD
    rw [fderiv_comp z (hz.differentiableAt one_ne_zero) hJz.1]
    exact congrArg (fderiv ℝ F (J z)) (hJz.2 w)
  have hF' := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ht := tangent_fderiv hN hΛ ε κ i j x hx w
  change fderiv ℝ (outgoingFlatD w (F ∘ J)) x v = _
  rw [he.fderiv.eq_of_nhds]
  change fderiv ℝ (fun z => ((fderiv ℝ F) ∘ J) z (T z)) x v = _
  rw [fderiv_clm_apply (hF'.comp x hJ) ht.1]
  simp only [clm_add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_comp x hF' hJ,
    (chart_fderiv N Λ (κ := κ) hε i j x).2 v, ht.2 v, ContinuousLinearMap.map_smul, smul_eq_mul]
  exact add_comm _ _


/-- The fast directional increment in the independent pair variables. -/
@[expose] def outgoingPairFast (N Λ : ℕ) (i j : AngularIndex N) (r : ℝ) (v : OutgoingJetPoint) : OutgoingPairPoint :=
  (0, 0, outgoingPairPhaseRate N Λ i r v, outgoingPairPhaseRate N Λ j r v)

/-- The slow directional increment in the independent pair variables. -/
@[expose] def outgoingPairSlow (v w : OutgoingJetPoint) : OutgoingPairPoint :=
  (v.1, w.2.1, 0, 0)

private theorem tangent_split (N Λ : ℕ) (ε r : ℝ) (i j : AngularIndex N)
    (v w : OutgoingJetPoint) (hv : v.2.1 = 0) (hw₁ : w.1 = 0) (hw₂ : w.2.2 = 0) :
    pairTangent N Λ ε i j r (v + ε • w) =
      outgoingPairFast N Λ i j r v + ε • outgoingPairSlow v w := by
  simp [pairTangent, outgoingPairFast, outgoingPairSlow, outgoingPairPhaseRate, outgoingPairAngleRate, Prod.smul_mk, hv, hw₁, hw₂]

private theorem pair_chain_split {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    {ε κ : ℝ} (hε : ε ≠ 0) (i j : AngularIndex N) {x : OutgoingJetPoint}
    (hx : κ + ε * x.1 ≤ 1) {F : OutgoingPairPoint → ℝ}
    (hF : ContDiffAt ℝ ∞ F (outgoingPairChart N Λ ε κ i j x))
    (v v' w w' : OutgoingJetPoint) (hv : v.2.1 = 0) (hw : w.2.1 = 0)
    (hv'₁ : v'.1 = 0) (hv'₂ : v'.2.2 = 0) (hw'₁ : w'.1 = 0) (hw'₂ : w'.2.2 = 0) :
    let p := outgoingPairChart N Λ ε κ i j x
    let H := outgoingPairHessian F p
    let V := outgoingPairFast N Λ i j p.1 v
    let W := outgoingPairFast N Λ i j p.1 w
    let V' := outgoingPairSlow v v'
    let W' := outgoingPairSlow w w'
    outgoingFlatD (v + ε • v') (outgoingFlatD (w + ε • w') (F ∘
      outgoingPairChart N Λ ε κ i j)) x =
        H V W + ε * (H V W' + H V' W +
          fderiv ℝ F p (outgoingPairBend N Λ i j p.1 v w)) + ε ^ 2 * H V' W' := by
  intro p H V W V' W'
  rw [pair_chain_two hN hΛ hε i j hx hF,
    tangent_split N Λ ε _ i j v v' hv hv'₁ hv'₂,
    tangent_split N Λ ε _ i j w w' hw hw'₁ hw'₂]
  change H (V + ε • V') (W + ε • W') +
    ε * fderiv ℝ F p (outgoingPairBend N Λ i j p.1 (v + ε • v') (w + ε • w')) = _
  have hb : outgoingPairBend N Λ i j p.1 (v + ε • v') (w + ε • w') =
      outgoingPairBend N Λ i j p.1 v w := by
    simp [outgoingPairBend, Prod.smul_fst, hv'₁, hw'₁]
  rw [hb]
  unfold H outgoingPairHessian
  simp only [map_add, clm_add_apply, ContinuousLinearMap.map_smul,
    clm_smul_apply, smul_eq_mul]
  ring

private theorem profile_smooth {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {i j : AngularIndex N} (hij : i ≠ j)
    {p : OutgoingPairPoint} (hp : p.1 ≤ 1) :
    ContDiffAt ℝ ∞ (outgoingPairProfile N Λ lam i j) p := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ₀
  let labels := incidentLabels hN₀ hΛ
  have hd : angularTemporal N j • angularWaveVector N Λ i ≠
      angularTemporal N i • angularWaveVector N Λ j := by
    simpa only [IncidentLabels.outgoingTemporal, IncidentLabels.outgoingWaveVector,
      labels.temporal_eq, labels.wave_vector_eq] using
        labels.outgoing_directions_nonproportional hN₀ hΛ₀ hij
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := (contDiff_const.mul hlam).div_const _
  exact contDiffAt_outgoing_pair_correction hp (temporal_pos hN₀ i) (temporal_pos hN₀ j)
    (planar_pos hN₀ hΛR i) (planar_pos hN₀ hΛR j) hd hA hA
    (mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange i hp)
    (mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange j hp)

/-- The complete linear part of the flat equation acting on a real scaled
potential, with the physical factor `ε⁻²` factored out. -/
@[expose] def outgoingParticularLinear (P Λ : ℕ) (ε κ : ℝ)
    (F : OutgoingJetPoint → ℝ) (x : OutgoingJetPoint) : ℝ :=
  2 * (κ + ε * x.1 - 1) *
      outgoingFlatD outgoingFlatRadial (outgoingFlatD outgoingFlatRadial F) x +
    2 * outgoingFlatD (outgoingFlatTime P) (outgoingFlatD outgoingFlatRadial F) x +
    (∑ k : Fin 2, outgoingFlatD (outgoingFlatSpatial P Λ ε k)
      (outgoingFlatD (outgoingFlatSpatial P Λ ε k) F) x) / 2

/-- The coefficient linear in the scale for one pair of flat derivatives. -/
@[expose] def outgoingPairFirst (N Λ : ℕ) (i j : AngularIndex N) (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint)
    (v v' w w' : OutgoingJetPoint) : ℝ :=
  outgoingPairHessian F p (outgoingPairFast N Λ i j p.1 v) (outgoingPairSlow w w') +
    outgoingPairHessian F p (outgoingPairSlow v v') (outgoingPairFast N Λ i j p.1 w) +
    fderiv ℝ F p (outgoingPairBend N Λ i j p.1 v w)

/-- The first correction to the normalized operator on a pair, including
the radial derivative of each root and the mixed slow derivatives. -/
@[expose] def outgoingPairLinearCorrection (N Λ : ℕ) (i j : AngularIndex N)
    (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint) : ℝ :=
  2 * (p.1 - 1) * outgoingPairFirst N Λ i j F p outgoingFlatRadial 0 outgoingFlatRadial 0 +
    2 * outgoingPairFirst N Λ i j F p (outgoingFlatTime (10 * N)) 0 outgoingFlatRadial 0 +
    (∑ k : Fin 2, outgoingPairFirst N Λ i j F p (outgoingFlatAngular (10 * N) Λ k)
      (outgoingFlatSlow k) (outgoingFlatAngular (10 * N) Λ k) (outgoingFlatSlow k)) / 2

/-- The purely slow second derivatives in the normalized pair operator. -/
@[expose] def outgoingPairQuadraticCorrection (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint) : ℝ :=
  2 * (p.1 - 1) * outgoingPairHessian F p (1, 0, 0, 0) (1, 0, 0, 0) +
    (∑ k : Fin 2, outgoingPairHessian F p (0, (outgoingFlatSlow k).2.1, 0, 0)
      (0, (outgoingFlatSlow k).2.1, 0, 0)) / 2

private def pairPrincipal (N Λ : ℕ) (i j : AngularIndex N)
    (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint) : ℝ :=
  let D := fun v => outgoingPairFast N Λ i j p.1 v
  let H := outgoingPairHessian F p
  2 * (p.1 - 1) * H (D outgoingFlatRadial) (D outgoingFlatRadial) +
    2 * H (D (outgoingFlatTime (10 * N))) (D outgoingFlatRadial) +
    (∑ k : Fin 2, H (D (outgoingFlatAngular (10 * N) Λ k))
      (D (outgoingFlatAngular (10 * N) Λ k))) / 2

private theorem linear_pair_raw {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    {ε κ : ℝ} (hε : ε ≠ 0) (i j : AngularIndex N) {x : OutgoingJetPoint}
    (hx : κ + ε * x.1 ≤ 1) {F : OutgoingPairPoint → ℝ}
    (hF : ContDiffAt ℝ ∞ F (outgoingPairChart N Λ ε κ i j x)) :
    let p := outgoingPairChart N Λ ε κ i j x
    outgoingParticularLinear (10 * N) Λ ε κ (F ∘ outgoingPairChart N Λ ε κ i j) x =
      pairPrincipal N Λ i j F p + ε * outgoingPairLinearCorrection N Λ i j F p +
        ε ^ 2 * outgoingPairQuadraticCorrection F p := by
  intro p
  have hR := pair_chain_split hN hΛ hε i j hx hF
    outgoingFlatRadial 0 outgoingFlatRadial 0 rfl rfl rfl rfl rfl rfl
  have hT := pair_chain_split hN hΛ hε i j hx hF
    (outgoingFlatTime (10 * N)) 0 outgoingFlatRadial 0 rfl rfl rfl rfl rfl rfl
  have hS (k : Fin 2) := pair_chain_split hN hΛ hε i j hx hF
    (outgoingFlatAngular (10 * N) Λ k) (outgoingFlatSlow k)
    (outgoingFlatAngular (10 * N) Λ k) (outgoingFlatSlow k) rfl rfl rfl rfl rfl rfl
  simp only [smul_zero, add_zero] at hR hT
  unfold outgoingParticularLinear outgoingFlatSpatial
  rw [Fin.sum_univ_two, hR, hT, hS 0, hS 1]
  unfold pairPrincipal outgoingPairLinearCorrection outgoingPairQuadraticCorrection outgoingPairFirst
  simp only [Fin.sum_univ_two]
  change 2 * (p.1 - 1) * _ + 2 * _ + (_ + _) / 2 = _
  simp only [show outgoingPairSlow (outgoingFlatTime (10 * N)) 0 = 0 from rfl,
    show outgoingPairSlow outgoingFlatRadial 0 = (1, 0, 0, 0) from rfl,
    show ∀ k, outgoingPairSlow (outgoingFlatAngular (10 * N) Λ k) (outgoingFlatSlow k) =
      (0, (outgoingFlatSlow k).2.1, 0, 0) from fun _ => rfl]
  unfold outgoingPairHessian
  simp only [map_zero, clm_zero_apply, mul_zero, add_zero]
  ring


private def angleOne : OutgoingPairPoint := (0, 0, 1, 0)
private def angleTwo : OutgoingPairPoint := (0, 0, 0, 1)

private theorem hessian_angles {F : OutgoingPairPoint → ℝ} {p : OutgoingPairPoint}
    (hF : ContDiffAt ℝ ∞ F p) (a b c d : ℝ) :
    outgoingPairHessian F p (0, 0, a, b) (0, 0, c, d) =
      a * c * outgoingPairHessian F p angleOne angleOne +
        (a * d + b * c) * outgoingPairHessian F p angleOne angleTwo +
        b * d * outgoingPairHessian F p angleTwo angleTwo := by
  have hs : outgoingPairHessian F p angleTwo angleOne = outgoingPairHessian F p angleOne angleTwo :=
    hF.isSymmSndFDerivAt (by simp) _ _
  have hvec (u v : ℝ) : (0, 0, u, v) = u • angleOne + v • angleTwo := by
    simp [angleOne, angleTwo, Prod.smul_mk, smul_eq_mul]
  rw [hvec a b, hvec c d]
  change fderiv ℝ (fderiv ℝ F) p (a • angleOne + b • angleTwo)
      (c • angleOne + d • angleTwo) = _
  simp only [map_add, clm_add_apply, ContinuousLinearMap.map_smul,
    clm_smul_apply, smul_eq_mul]
  change c * (a * outgoingPairHessian F p angleOne angleOne + b * outgoingPairHessian F p angleTwo angleOne) +
    d * (a * outgoingPairHessian F p angleOne angleTwo + b * outgoingPairHessian F p angleTwo angleTwo) = _
  rw [hs]
  ring

private theorem hessian_mixed_deriv {F : OutgoingPairPoint → ℝ} {p : OutgoingPairPoint}
    (hF : ContDiffAt ℝ ∞ F p) :
    outgoingPairHessian F p angleOne angleTwo =
      deriv (fun a => deriv (fun b => F (p.1, p.2.1, a, b)) p.2.2.2) p.2.2.1 := by
  let A := fun a : ℝ => (p.1, p.2.1, a, p.2.2.2)
  let H := fun q => fderiv ℝ F q angleTwo
  have hA : HasDerivAt A angleOne p.2.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
  have hEq : (fun a => deriv (fun b => F (p.1, p.2.1, a, b)) p.2.2.2) =ᶠ[nhds p.2.2.1] H ∘ A := by
    filter_upwards [hA.continuousAt.preimage_mem_nhds
      ((hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with a ha
    change ContDiffAt ℝ 1 F (A a) at ha
    have hB : HasDerivAt (fun b : ℝ => (p.1, p.2.1, a, b)) angleTwo p.2.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    exact ((ha.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2.2.2 hB).deriv
  rw [hEq.deriv_eq]
  have hH := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := angleTwo))).differentiableAt (by simp)
  have he := (hH.hasFDerivAt.comp_hasDerivAt _ hA).deriv
  change deriv (H ∘ A) p.2.2.1 = fderiv ℝ H p angleOne at he
  rw [he]
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold H outgoingPairHessian
  rw [fderiv_clm_apply hd (differentiableAt_const angleTwo),
    (hasFDerivAt_const (𝕜 := ℝ) angleTwo p).fderiv]
  simp [ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply]

private theorem outgoingPairFast_time (N Λ : ℕ) (i j : AngularIndex N) (r : ℝ) :
    outgoingPairFast N Λ i j r (outgoingFlatTime (10 * N)) =
      (0, 0, angularTemporal N i, angularTemporal N j) := by
  simp only [outgoingPairFast, outgoingPairPhaseRate, outgoingFlatTime, mul_zero, sub_zero, outgoingPairAngleRate]
  rw [angular_temporal_eq_quad_value_div, angular_temporal_eq_quad_value_div]
  unfold quadValue
  rw [Nat.cast_mul, Nat.cast_ofNat]
  congr 3 <;> ring

private theorem outgoingPairFast_angular (N Λ : ℕ) (i j : AngularIndex N) (r : ℝ)
    (k : Fin 2) :
    outgoingPairFast N Λ i j r (outgoingFlatAngular (10 * N) Λ k) =
      (0, 0, if k = 0 then (angularWaveVector N Λ i).1 else (angularWaveVector N Λ i).2,
        if k = 0 then (angularWaveVector N Λ j).1 else (angularWaveVector N Λ j).2) := by
  rw [angular_wave_vector_eq_label_div, angular_wave_vector_eq_label_div]
  fin_cases k <;>
    simp [outgoingPairFast, outgoingPairPhaseRate, outgoingFlatAngular, outgoingPairAngleRate, mul_comm, mul_div_assoc]

/-- The pair's leading fast coefficient is the polarized symbol times the
mixed angle derivative, with the two pure angle terms canceled by the roots. -/
@[expose] def outgoingPairPrincipalCoefficient (N Λ : ℕ) (i j : AngularIndex N)
    (F : OutgoingPairPoint → ℝ) (p : OutgoingPairPoint) : ℝ :=
  -outgoingCrossSymbol p.1 (angularTemporal N i) (angularTemporal N j)
    (angularWaveVector N Λ i) (angularWaveVector N Λ j)
    (outgoingAngularRoot N Λ i p.1) (outgoingAngularRoot N Λ j p.1) *
    deriv (fun a => deriv (fun b => F (p.1, p.2.1, a, b)) p.2.2.2) p.2.2.1

private theorem pairPrincipal_eq {N Λ : ℕ} (hN : 0 < N) (i j : AngularIndex N)
    {F : OutgoingPairPoint → ℝ} {p : OutgoingPairPoint} (hp : p.1 ≤ 1)
    (hF : ContDiffAt ℝ ∞ F p) :
    pairPrincipal N Λ i j F p = outgoingPairPrincipalCoefficient N Λ i j F p := by
  have hi := outgoing_symbol_root_eq_zero (angularWaveVector N Λ i) (temporal_pos hN i).ne' hp
  have hj := outgoing_symbol_root_eq_zero (angularWaveVector N Λ j) (temporal_pos hN j).ne' hp
  have hr : outgoingPairFast N Λ i j p.1 outgoingFlatRadial =
      (0, 0, -outgoingAngularRoot N Λ i p.1, -outgoingAngularRoot N Λ j p.1) := by
    simp [outgoingPairFast, outgoingPairPhaseRate, outgoingFlatRadial, outgoingPairAngleRate]
  unfold pairPrincipal outgoingPairPrincipalCoefficient
  simp only [Fin.sum_univ_two, hr, outgoingPairFast_time, outgoingPairFast_angular,
    ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  simp only [hessian_angles hF]
  rw [← hessian_mixed_deriv hF]
  convert outgoing_pair_principal_on_null hi hj
    (outgoingPairHessian F p angleOne angleOne) (outgoingPairHessian F p angleOne angleTwo)
    (outgoingPairHessian F p angleTwo angleTwo) using 1 <;>
    simp only [planarNormSq, planarDot, outgoingAngularRoot]; ring

/-- Exact second-order expansion of the scaled linear operator on an
evaluated pair. The physical cubic prefactor contributes one further
power of the scale to every term. -/
theorem outgoing_particular_linear_pair_expansion {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 0 < (Λ : ℝ)) {ε κ : ℝ} (hε : ε ≠ 0)
    (i j : AngularIndex N) {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ)
    {F : OutgoingPairPoint → ℝ}
    (hF : ContDiffAt ℝ ∞ F (outgoingPairChart N Λ ε κ i j x)) :
    let p := outgoingPairChart N Λ ε κ i j x
    outgoingParticularLinear (10 * N) Λ ε κ (F ∘ outgoingPairChart N Λ ε κ i j) x =
      outgoingPairPrincipalCoefficient N Λ i j F p +
        ε * outgoingPairLinearCorrection N Λ i j F p +
        ε ^ 2 * outgoingPairQuadraticCorrection F p := by
  intro p
  rw [linear_pair_raw hN hΛ hε i j (le_of_lt hx) hF, pairPrincipal_eq hN i j (p := p) (le_of_lt hx) hF]


private theorem chart_smooth {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    {ε κ : ℝ} (hε : ε ≠ 0) (i j : AngularIndex N) :
    ContDiffOn ℝ ∞ (outgoingPairChart N Λ ε κ i j) (outgoingJetDomain ε κ) := by
  let U := outgoingJetDomain ε κ
  let r := fun x : OutgoingJetPoint => κ + ε * x.1
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hphase (k : AngularIndex N) :
      ContDiffOn ℝ ∞ (fun x : OutgoingJetPoint => outgoingAngularPhase N Λ ε k (r x) x.2.2) U := by
    let A := fun x : OutgoingJetPoint => outgoingAngularPhase N Λ ε k (r x) x.2.2
    apply (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_outgoingJetDomain ε κ)).2
    have hd (x : OutgoingJetPoint) := phase_fderiv N Λ (κ := κ) hε k x
    refine ⟨fun x _ => (hd x).differentiableAt.differentiableWithinAt, ?_⟩
    rw [show fderiv ℝ A = _ from funext fun x => (hd x).fderiv]
    apply contDiffOn_const.sub
    apply ContDiffOn.fun_smul _ contDiffOn_const
    intro x hx
    exact ((root_smooth hN hΛ k (le_of_lt hx)).comp x hr.contDiffAt).contDiffWithinAt
  exact hr.contDiffOn.prodMk
    (contDiff_snd.fst.contDiffOn.prodMk ((hphase i).prodMk (hphase j)))

private theorem clm_sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → OutgoingJetPoint →L[ℝ] ℝ) (v : OutgoingJetPoint) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ v) F s

private theorem flatD2_sum {ι : Type*} (s : Finset ι) {f : ι → OutgoingJetPoint → ℝ}
    {U : Set OutgoingJetPoint} (hU : IsOpen U) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U)
    {x : OutgoingJetPoint} (hx : x ∈ U) (v w : OutgoingJetPoint) (c : ℝ) :
    outgoingFlatD v (outgoingFlatD w (fun p => c * ∑ i ∈ s, f i p)) x =
      c * ∑ i ∈ s, outgoingFlatD v (outgoingFlatD w (f i)) x := by
  have hfirst : outgoingFlatD w (fun p => c * ∑ i ∈ s, f i p) =ᶠ[nhds x]
      fun p => c * ∑ i ∈ s, outgoingFlatD w (f i) p := by
    filter_upwards [hU.mem_nhds hx] with p hp
    have hs (i) (hi : i ∈ s) := (hf i hi).differentiableOn (by simp) p hp
    have hd (i) (hi : i ∈ s) := (hs i hi).differentiableAt (hU.mem_nhds hp)
    unfold outgoingFlatD
    rw [fderiv_const_mul (DifferentiableAt.fun_sum hd), fderiv_fun_sum hd,
      clm_smul_apply, clm_sum_apply, smul_eq_mul]
  change fderiv ℝ (outgoingFlatD w (fun p => c * ∑ i ∈ s, f i p)) x v = _
  rw [hfirst.fderiv.eq_of_nhds]
  have hd (i) (hi : i ∈ s) : DifferentiableAt ℝ (outgoingFlatD w (f i)) x :=
    by
      have hs : ContDiffOn ℝ ∞ (outgoingFlatD w (f i)) U :=
        ((hf i hi).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
      exact (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_const_mul (DifferentiableAt.fun_sum hd), fderiv_fun_sum hd,
    clm_smul_apply, clm_sum_apply, smul_eq_mul]
  rfl

/-- The mixed-angle coefficient in the order-one residual, evaluated at the
physical radius, slow point, and transported incident angles. -/
@[expose] def outgoingParticularCoefficient (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε r : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  (∑ ij ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
    outgoingPairPrincipalCoefficient N Λ ij.1 ij.2 (outgoingPairProfile N Λ lam ij.1 ij.2)
      (r, y, outgoingAngularPhase N Λ ε ij.1 r θ, outgoingAngularPhase N Λ ε ij.2 r θ)) / 2

/-- The normalized remainder at the physical point. Its first term includes
all mixed slow derivatives and the radial bending of the phases. -/
@[expose] def outgoingParticularRemainder (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε r : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  (∑ ij ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
    let F := outgoingPairProfile N Λ lam ij.1 ij.2
    let p : OutgoingPairPoint :=
      (r, y, outgoingAngularPhase N Λ ε ij.1 r θ, outgoingAngularPhase N Λ ε ij.2 r θ)
    outgoingPairLinearCorrection N Λ ij.1 ij.2 F p +
      ε * outgoingPairQuadraticCorrection F p) / 2

/-- Exact expansion of the linear contribution of the cubic particular term
in `outgoingApproximatePotential`. The operator differentiates at fixed flat
coordinates and includes the physical normalization `ε⁻²`. -/
theorem outgoing_particular_physical_linear_expansion
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {ε κ : ℝ} (hε : ε ≠ 0)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain ε κ) :
    let r := κ + ε * x.1
    outgoingParticularLinear (10 * N) Λ ε κ (fun z =>
      ε ^ 3 * outgoingMixedPotential N Λ lam ε (κ + ε * z.1) z.2.1 z.2.2) x / ε ^ 2 =
      ε * outgoingParticularCoefficient N Λ lam ε r x.2.1 x.2.2 +
        ε ^ 2 * outgoingParticularRemainder N Λ lam ε r x.2.1 x.2.2 := by
  intro r
  let s := (Finset.univ : Finset (AngularIndex N)).offDiag
  let F := fun (ij : AngularIndex N × AngularIndex N) => outgoingPairProfile N Λ lam ij.1 ij.2
  let J := fun (ij : AngularIndex N × AngularIndex N) => outgoingPairChart N Λ ε κ ij.1 ij.2
  let U := outgoingJetDomain ε κ
  have hU := isOpen_outgoingJetDomain ε κ
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hbase (ij) (hij : ij ∈ s) (z : OutgoingJetPoint) (hz : z ∈ U) :
      ContDiffAt ℝ ∞ (F ij) (J ij z) :=
    profile_smooth hN hΛ hlam hrange (Finset.mem_offDiag.mp hij).2.2 (le_of_lt hz)
  have hf (ij) (hij : ij ∈ s) : ContDiffOn ℝ ∞ (F ij ∘ J ij) U := by
    intro z hz
    exact ((hbase ij hij z hz).comp z
      ((chart_smooth hN₀ hΛR (κ := κ) hε ij.1 ij.2).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hfield : (fun z : OutgoingJetPoint =>
      ε ^ 3 * outgoingMixedPotential N Λ lam ε (κ + ε * z.1) z.2.1 z.2.2) =
      fun z => (ε ^ 3 / 2) * ∑ ij ∈ s, (F ij ∘ J ij) z := by
    funext z
    change ε ^ 3 * ((∑ ij ∈ s, (F ij ∘ J ij) z) / 2) = _
    ring
  have hs :
      outgoingParticularLinear (10 * N) Λ ε κ (fun z => (ε ^ 3 / 2) *
        ∑ ij ∈ s, (F ij ∘ J ij) z) x =
      (ε ^ 3 / 2) * ∑ ij ∈ s, outgoingParticularLinear (10 * N) Λ ε κ (F ij ∘ J ij) x := by
    unfold outgoingParticularLinear
    simp only [flatD2_sum s hU hf hx, Fin.sum_univ_two]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ij _
    ring
  rw [hfield, hs]
  have hexp (ij) (hi : ij ∈ s) :=
    outgoing_particular_linear_pair_expansion hN₀ hΛR hε ij.1 ij.2 hx (hbase ij hi x hx)
  have hsum := Finset.sum_congr (rfl : s = s) hexp
  rw [hsum]
  unfold outgoingParticularCoefficient outgoingParticularRemainder
  change (ε ^ 3 / 2) * (∑ ij ∈ s,
    (outgoingPairPrincipalCoefficient N Λ ij.1 ij.2 (F ij) (J ij x) +
      ε * outgoingPairLinearCorrection N Λ ij.1 ij.2 (F ij) (J ij x) +
      ε ^ 2 * outgoingPairQuadraticCorrection (F ij) (J ij x))) / ε ^ 2 = _
  dsimp only [s, J, F, r, outgoingPairChart]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- The exact physical expansion survives any order of differentiation after
substitution of a continuous graph below the matching radius. -/
theorem iteratedFDeriv_outgoing_particular_physical_linear_expansion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {ε κ : ℝ} (hε : ε ≠ 0)
    {B : E → ℝ} (y θ : E → ℝ × ℝ) {x : E} (hB : ContinuousAt B x) (hx : B x < 1)
    (n : ℕ) :
    iteratedFDeriv ℝ n (fun p =>
      outgoingParticularLinear (10 * N) Λ ε κ (fun z =>
        ε ^ 3 * outgoingMixedPotential N Λ lam ε (κ + ε * z.1) z.2.1 z.2.2)
          (outgoingScaledGraph ε κ B y θ p) / ε ^ 2) x =
    iteratedFDeriv ℝ n (fun p =>
      ε * outgoingParticularCoefficient N Λ lam ε (B p) (y p) (θ p) +
        ε ^ 2 * outgoingParticularRemainder N Λ lam ε (B p) (y p) (θ p)) x := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply Filter.EventuallyEq.iteratedFDeriv
  filter_upwards [hB (Iio_mem_nhds hx)] with p hp
  have hr := outgoing_scaled_graph_radius hε κ B y θ p
  have hm : outgoingScaledGraph ε κ B y θ p ∈ outgoingJetDomain ε κ := by
    change κ + ε * (outgoingScaledGraph ε κ B y θ p).1 < 1
    rw [hr]
    exact hp
  have h := outgoing_particular_physical_linear_expansion hN hΛ hlam hrange hε hm
  dsimp only at h
  rw [hr] at h
  exact h


private def pairRemainder (N Λ : ℕ) (i j : AngularIndex N)
    (F : OutgoingPairPoint → ℝ) (b : ℝ × OutgoingPairPoint) : ℝ :=
  outgoingPairLinearCorrection N Λ i j F b.2 +
    b.1 * outgoingPairQuadraticCorrection F b.2

private theorem pairRemainder_smooth {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    (i j : AngularIndex N) {F : OutgoingPairPoint → ℝ} {b : ℝ × OutgoingPairPoint}
    (hb : b.2.1 ≤ 1) (hF : ContDiffAt ℝ ∞ F b.2) :
    ContDiffAt ℝ ∞ (pairRemainder N Λ i j F) b := by
  have hr (k : AngularIndex N) :
      ContDiffAt ℝ ∞ (fun p : OutgoingPairPoint => outgoingAngularRoot N Λ k p.1) b.2 :=
    (root_smooth hN hΛ k hb).comp b.2 contDiffAt_fst
  have hdr (k : AngularIndex N) :
      ContDiffAt ℝ ∞ (fun p : OutgoingPairPoint => deriv (outgoingAngularRoot N Λ k) p.1) b.2 :=
    ((root_smooth hN hΛ k hb).derivWithin (m := ∞) (by simp)).comp b.2 contDiffAt_fst
  have hfast (v : OutgoingJetPoint) :
      ContDiffAt ℝ ∞ (fun p : OutgoingPairPoint => outgoingPairFast N Λ i j p.1 v) b.2 := by
    unfold outgoingPairFast outgoingPairPhaseRate
    exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((contDiffAt_const.sub ((hr i).mul contDiffAt_const)).prodMk
        (contDiffAt_const.sub ((hr j).mul contDiffAt_const))))
  have hbend (v w : OutgoingJetPoint) :
      ContDiffAt ℝ ∞ (fun p : OutgoingPairPoint => outgoingPairBend N Λ i j p.1 v w) b.2 := by
    unfold outgoingPairBend
    exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((((hdr i).neg.mul contDiffAt_const).mul contDiffAt_const).prodMk
        (((hdr j).neg.mul contDiffAt_const).mul contDiffAt_const)))
  have hD := hF.fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hfirst (v v' w w' : OutgoingJetPoint) :
      ContDiffAt ℝ ∞ (outgoingPairFirst N Λ i j F · v v' w w') b.2 := by
    unfold outgoingPairFirst outgoingPairHessian
    exact (((hDD.clm_apply (hfast v)).clm_apply contDiffAt_const).add
      ((hDD.clm_apply contDiffAt_const).clm_apply (hfast w))).add
        (hD.clm_apply (hbend v w))
  have hess (v w : OutgoingPairPoint) :
      ContDiffAt ℝ ∞ (fun p => outgoingPairHessian F p v w) b.2 :=
    (hDD.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hα : ContDiffAt ℝ ∞ (outgoingPairLinearCorrection N Λ i j F) b.2 := by
    unfold outgoingPairLinearCorrection
    simp only [Fin.sum_univ_two]
    fun_prop
  have hβ : ContDiffAt ℝ ∞ (outgoingPairQuadraticCorrection F) b.2 := by
    unfold outgoingPairQuadraticCorrection
    simp only [Fin.sum_univ_two]
    fun_prop
  exact (hα.comp b contDiffAt_snd).add (contDiffAt_fst.mul (hβ.comp b contDiffAt_snd))

private abbrev PairBase := ℝ × OutgoingPairPoint

private def centeredChart (N Λ : ℕ) (i j : AngularIndex N)
    (b : PairBase × OutgoingJetPoint) : PairBase :=
  let ε := b.1.1
  let r := b.1.2.1
  let w := b.2
  (ε, r + ε * w.1, b.1.2.2.1 + w.2.1,
    b.1.2.2.2.1 + outgoingPairAngleRate N i w +
      outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ i) ε r w.1,
    b.1.2.2.2.2 + outgoingPairAngleRate N j w +
      outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ j) ε r w.1)

private theorem centeredChart_zero (N Λ : ℕ) (i j : AngularIndex N) (b : PairBase) :
    centeredChart N Λ i j (b, 0) = b := by
  rcases b with ⟨ε, r, y, a, c⟩
  simp [centeredChart, outgoingPairAngleRate, outgoingScaledPhaseIncrement]

private theorem centeredChart_smooth {N Λ : ℕ} (hN : 0 < N) (hΛ : 0 < (Λ : ℝ))
    (i j : AngularIndex N) {b : PairBase} (hb : b.2.1 ≤ 1) :
    ContDiffAt ℝ ∞ (centeredChart N Λ i j) (b, 0) := by
  have hinc (k : AngularIndex N) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ k) q.1 q.2.1 q.2.2)
          (b.1, b.2.1, 0) := by
    let d := outgoingDiscriminant (angularTemporal N k) (planarNormSq (angularWaveVector N Λ k))
    have hd : Continuous d := by unfold d outgoingDiscriminant; fun_prop
    have hpos : 0 < d b.2.1 := by
      unfold d outgoingDiscriminant
      have hm := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (planar_pos hN hΛ k).le)
        (sq_nonneg (angularTemporal N k))
      linarith
    obtain ⟨l, u, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_lt continuous_const hd).mem_nhds hpos)
    exact contDiffAt_outgoing_scaled_phase_increment isOpen_Ioo (convex_Ioo l u)
      (fun a ha => (contDiffAt_outgoing_root (temporal_pos hN k).ne'
        (show 0 < d a from hsub ha)).contDiffWithinAt) hmem (by simpa using hmem)
  have hstep (k : AngularIndex N) :
      ContDiffAt ℝ ∞ (fun q : PairBase × OutgoingJetPoint =>
        outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ k)
          q.1.1 q.1.2.1 q.2.1) (b, 0) :=
    (hinc k).comp (b, (0 : OutgoingJetPoint))
      (f := fun q : PairBase × OutgoingJetPoint => (q.1.1, q.1.2.1, q.2.1)) (by fun_prop)
  unfold centeredChart outgoingPairAngleRate
  fun_prop

private theorem continuous_angular_root (N Λ : ℕ) (i : AngularIndex N) :
    Continuous (outgoingAngularRoot N Λ i) := by
  let n := angularTemporal N i
  let K := planarNormSq (angularWaveVector N Λ i)
  change Continuous (outgoingRoot n K)
  unfold outgoingRoot
  by_cases hn : n = 0
  · simpa only [hn, mul_zero, zero_mul, div_zero] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · apply continuous_const.div
    · unfold outgoingDiscriminant; fun_prop
    · intro r
      exact mul_ne_zero (mul_ne_zero two_ne_zero hn)
        (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne'

private theorem centeredChart_eq {N Λ : ℕ} {ε κ : ℝ} (hε : ε ≠ 0)
    (i j : AngularIndex N) (z w : OutgoingJetPoint) :
    centeredChart N Λ i j ((ε, outgoingPairChart N Λ ε κ i j z), w) =
      (ε, outgoingPairChart N Λ ε κ i j (z + w)) := by
  have hr : κ + ε * z.1 + ε * w.1 = κ + ε * (z + w).1 := by
    change κ + ε * z.1 + ε * w.1 = κ + ε * (z.1 + w.1)
    ring
  have ha (k : AngularIndex N) :
      outgoingAngularPhase N Λ ε k (κ + ε * z.1) z.2.2 + outgoingPairAngleRate N k w +
        outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ k) ε (κ + ε * z.1) w.1 =
        outgoingAngularPhase N Λ ε k (κ + ε * (z + w).1) (z + w).2.2 := by
    rw [outgoing_scaled_phase_increment_eq _ hε, hr]
    unfold outgoingAngularPhase outgoingPairAngleRate angularPhase
    have hi := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((continuous_angular_root N Λ k).intervalIntegrable 1 (κ + ε * z.1))
      ((continuous_angular_root N Λ k).intervalIntegrable (κ + ε * z.1) (κ + ε * (z + w).1))
    rw [← hi]
    change _ = (↑(angularLabel N k).1 * (z.2.2.1 + w.2.2.1) +
      ↑(angularLabel N k).2 * (z.2.2.2 + w.2.2.2) + angularOffset N k) - _
    ring
  change (ε, κ + ε * z.1 + ε * w.1, z.2.1 + w.2.1,
    outgoingAngularPhase N Λ ε i (κ + ε * z.1) z.2.2 + outgoingPairAngleRate N i w +
      outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ i) ε (κ + ε * z.1) w.1,
    outgoingAngularPhase N Λ ε j (κ + ε * z.1) z.2.2 + outgoingPairAngleRate N j w +
      outgoingScaledPhaseIncrement (outgoingAngularRoot N Λ j) ε (κ + ε * z.1) w.1) = _
  rw [ha i, ha j, hr]
  rfl

private def centeredRemainder (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (i j : AngularIndex N) :
    PairBase × OutgoingJetPoint → ℝ :=
  pairRemainder N Λ i j (outgoingPairProfile N Λ lam i j) ∘ centeredChart N Λ i j

private theorem centeredRemainder_smooth {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {i j : AngularIndex N} (hij : i ≠ j)
    {b : PairBase} (hb : b.2.1 ≤ 1) :
    ContDiffAt ℝ ∞ (centeredRemainder N Λ lam i j) (b, 0) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have h := pairRemainder_smooth hN₀ hΛR i j hb (profile_smooth hN hΛ hlam hrange hij hb)
  rw [← centeredChart_zero N Λ i j b] at h
  exact h.comp (b, 0) (centeredChart_smooth hN₀ hΛR i j hb)


private theorem local_jet_comp_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {g : E → F} {x : E} (n : ℕ) {A D : ℝ}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ A)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ (n.factorial : ℝ) * A * D ^ n := by
  have hfin : (n : ℕ∞ω) ≤ ∞ := by simp
  have hne : (n : ℕ∞ω) ≠ ∞ := by simp
  obtain ⟨V, hV, hfv⟩ := hf.contDiffOn hfin (fun h => (hne h).elim)
  obtain ⟨W, hW, hgw⟩ := hg.contDiffOn hfin (fun h => (hne h).elim)
  obtain ⟨T, hTV, hT, hxT⟩ := mem_nhds_iff.mp hV
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hW
    (hg.continuousAt.preimage_mem_nhds (hT.mem_nhds hxT)))
  have hmap : MapsTo g U T := fun z hz => (hUW hz).2
  have h := norm_iteratedFDerivWithin_comp_le (hfv.mono hTV)
    (hgw.mono fun z hz => (hUW hz).1) (n := n) (by simp)
    hT.uniqueDiffOn hU.uniqueDiffOn hmap hxU (C := A) (D := D)
  rw [iteratedFDerivWithin_of_isOpen n hU hxU] at h
  exact h (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hT hxT]; exact hA i hi)
    (fun i hi hn => by rw [iteratedFDerivWithin_of_isOpen i hU hxU]; exact hD i hi hn)

private theorem norm_centered_graph_jet_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → OutgoingJetPoint} {x : E} (hZ : ContDiffAt ℝ ∞ Z x)
    (b : PairBase) {m : ℕ} (hm : 1 ≤ m) :
    ‖iteratedFDeriv ℝ m (fun z => (b, Z z - Z x)) x‖ ≤
      ‖iteratedFDeriv ℝ m Z x‖ := by
  rw [iteratedFDeriv_prodMk (contDiffAt_const (c := b)) (hZ.sub contDiffAt_const) (by simp),
    iteratedFDeriv_const_of_ne (by omega : m ≠ 0), iteratedFDeriv_sub_const hm]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change max ‖(0 : PairBase)‖ ‖iteratedFDeriv ℝ m Z x v‖ ≤ _
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact (iteratedFDeriv ℝ m Z x).le_opNorm v

private theorem exists_pair_remainder_graph_jet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {i j : AngularIndex N} (hij : i ≠ j)
    {K : Set PairBase} (hK : IsCompact K) (hbranch : ∀ b ∈ K, b.2.1 ≤ 1) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε κ : ℝ}, ε ≠ 0 →
      ∀ {Z : E → OutgoingJetPoint} {x : E} {D : ℝ}, 0 ≤ D →
      (ε, outgoingPairChart N Λ ε κ i j (Z x)) ∈ K →
      ContDiffAt ℝ ∞ Z x →
      (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m Z x‖ ≤ D ^ m) →
      ‖iteratedFDeriv ℝ n (fun z =>
        pairRemainder N Λ i j (outgoingPairProfile N Λ lam i j)
          (ε, outgoingPairChart N Λ ε κ i j (Z z))) x‖ ≤ C * D ^ n := by
  let R := centeredRemainder N Λ lam i j
  have h (m : ℕ) : ∃ A ≥ (0 : ℝ), ∀ b ∈ K, ‖iteratedFDeriv ℝ m R (b, 0)‖ ≤ A := by
    have hc : ContinuousOn (fun b : PairBase => iteratedFDeriv ℝ m R (b, 0)) K := by
      intro b hb
      have hs : ContDiffAt ℝ ∞ R (b, 0) :=
        centeredRemainder_smooth hN hΛ hlam hrange hij (hbranch b hb)
      have hd := hs.continuousAt_iteratedFDeriv (k := m) (by simp)
      have hi : ContinuousAt (fun q : PairBase => (q, (0 : OutgoingJetPoint))) b :=
        continuousAt_id.prodMk continuousAt_const
      exact (hd.comp (f := fun q : PairBase => (q, (0 : OutgoingJetPoint))) hi).continuousWithinAt
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max A 0, le_max_right .., fun b hb => (hA b hb).trans (le_max_left ..)⟩
  choose A hA hb using h
  let L := ∑ m ∈ Finset.range (n + 1), A m
  have hL : 0 ≤ L := Finset.sum_nonneg fun m _ => hA m
  refine ⟨(n.factorial : ℝ) * L, mul_nonneg (Nat.cast_nonneg _) hL, ?_⟩
  intro ε κ hε Z x D _ hx hZ hZj
  let b := (ε, outgoingPairChart N Λ ε κ i j (Z x))
  let W : E → PairBase × OutgoingJetPoint := fun z => (b, Z z - Z x)
  have hz : W x = (b, 0) := by simp [W]
  have hW : ContDiffAt ℝ ∞ W x := contDiffAt_const.prodMk (hZ.sub contDiffAt_const)
  have hf : ContDiffAt ℝ ∞ R (W x) := by
    rw [hz]
    exact centeredRemainder_smooth hN hΛ hlam hrange hij (hbranch b hx)
  have hEq : (fun z => pairRemainder N Λ i j (outgoingPairProfile N Λ lam i j)
      (ε, outgoingPairChart N Λ ε κ i j (Z z))) = R ∘ W := by
    funext z
    change _ = pairRemainder N Λ i j (outgoingPairProfile N Λ lam i j)
      (centeredChart N Λ i j ((ε, outgoingPairChart N Λ ε κ i j (Z x)), Z z - Z x))
    rw [centeredChart_eq hε, show Z x + (Z z - Z x) = Z z by abel]
  rw [hEq]
  apply local_jet_comp_bound n hf hW
  · intro m hm
    rw [hz]
    exact (hb m b hx).trans (Finset.single_le_sum (fun k _ => hA k)
      (Finset.mem_range_succ_iff.mpr hm))
  · intro m hm hmn
    exact (norm_centered_graph_jet_le hZ b hm).trans (hZj m hm hmn)

/-- The normalized particular remainder has a uniform mixed jet budget on a
compact set of the centered pair parameters. The bound uses the positive
jets of the same scaled moving chart as the residual estimate. -/
theorem exists_outgoing_particular_remainder_graph_jet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {K : Set (ℝ × OutgoingPairPoint)} (hK : IsCompact K)
    (hbranch : ∀ b ∈ K, b.2.1 ≤ 1) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε κ : ℝ}, ε ≠ 0 →
      ∀ {B : E → ℝ} {y θ : E → ℝ × ℝ} {x : E} {D : ℝ}, 0 ≤ D →
      let Z := outgoingScaledGraph ε κ B y θ
      (∀ i j : AngularIndex N, i ≠ j → (ε, outgoingPairChart N Λ ε κ i j (Z x)) ∈ K) →
      ContDiffAt ℝ ∞ Z x →
      (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m Z x‖ ≤ D ^ m) →
      ‖iteratedFDeriv ℝ n (fun z =>
        ε ^ 2 * outgoingParticularRemainder N Λ lam ε (B z) (y z) (θ z)) x‖ ≤
        C * D ^ n * ε ^ 2 := by
  classical
  let s := (Finset.univ : Finset (AngularIndex N)).offDiag
  choose A hA hjet using fun ij : {ij // ij ∈ s} =>
    exists_pair_remainder_graph_jet_le (E := E) hN hΛ hlam hrange
      (Finset.mem_offDiag.mp ij.2).2.2 hK hbranch n
  let C := ∑ ij ∈ s.attach, A ij
  have hC : 0 ≤ C := Finset.sum_nonneg fun ij _ => hA ij
  refine ⟨C / 2, div_nonneg hC (by norm_num), ?_⟩
  intro ε κ hε B y θ x D hD Z hx hZ hZj
  let W := fun (ij : {ij // ij ∈ s}) z =>
    pairRemainder N Λ ij.1.1 ij.1.2 (outgoingPairProfile N Λ lam ij.1.1 ij.1.2)
      (ε, outgoingPairChart N Λ ε κ ij.1.1 ij.1.2 (Z z))
  have hW (ij : {ij // ij ∈ s}) : ContDiffAt ℝ ∞ (W ij) x := by
    have hd := (Finset.mem_offDiag.mp ij.2).2.2
    let b := (ε, outgoingPairChart N Λ ε κ ij.1.1 ij.1.2 (Z x))
    let Q : E → PairBase × OutgoingJetPoint := fun z => (b, Z z - Z x)
    have he : W ij = centeredRemainder N Λ lam ij.1.1 ij.1.2 ∘ Q := by
      funext z
      change _ = pairRemainder N Λ ij.1.1 ij.1.2
        (outgoingPairProfile N Λ lam ij.1.1 ij.1.2)
        (centeredChart N Λ ij.1.1 ij.1.2 ((ε, outgoingPairChart N Λ ε κ ij.1.1 ij.1.2 (Z x)),
          Z z - Z x))
      rw [centeredChart_eq hε, show Z x + (Z z - Z x) = Z z by abel]
    rw [he]
    have hq : ContDiffAt ℝ ∞ Q x := contDiffAt_const.prodMk (hZ.sub contDiffAt_const)
    have hf : ContDiffAt ℝ ∞ (centeredRemainder N Λ lam ij.1.1 ij.1.2) (Q x) := by
      change ContDiffAt ℝ ∞ _ (b, Z x - Z x)
      rw [sub_self]
      exact centeredRemainder_smooth hN hΛ hlam hrange hd (hbranch b (hx _ _ hd))
    exact hf.comp x hq
  have hEq : (fun z => ε ^ 2 * outgoingParticularRemainder N Λ lam ε (B z) (y z) (θ z)) =
      (ε ^ 2 / 2) • (fun z => ∑ ij ∈ s.attach, W ij z) := by
    funext z
    have hr : κ + ε * (Z z).1 = B z := outgoing_scaled_graph_radius hε κ B y θ z
    let f (ij : AngularIndex N × AngularIndex N) :=
      pairRemainder N Λ ij.1 ij.2 (outgoingPairProfile N Λ lam ij.1 ij.2)
        (ε, (B z, y z, outgoingAngularPhase N Λ ε ij.1 (B z) (θ z),
          outgoingAngularPhase N Λ ε ij.2 (B z) (θ z)))
    have hval (ij : {ij // ij ∈ s}) : W ij z = f ij.1 := by
      unfold W f outgoingPairChart
      rw [hr]
      rfl
    change ε ^ 2 * ((∑ ij ∈ s, f ij) / 2) = (ε ^ 2 / 2) * ∑ ij ∈ s.attach, W ij z
    simp only [hval, Finset.sum_attach]
    ring
  rw [hEq, iteratedFDeriv_const_smul_apply
    ((ContDiffAt.sum (fun ij _ => hW ij)).of_le (by simp)), iteratedFDeriv_fun_sum_apply
      (fun ij _ => (hW ij).of_le (by simp)), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg ε) (by norm_num))]
  have hS : ‖∑ ij ∈ s.attach, iteratedFDeriv ℝ n (W ij) x‖ ≤ C * D ^ n := by
    refine (norm_sum_le ..).trans ?_
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ij _ =>
      hjet ij hε hD (hx _ _ (Finset.mem_offDiag.mp ij.2).2.2) hZ hZj
  exact (mul_le_mul_of_nonneg_left hS (div_nonneg (sq_nonneg ε) (by norm_num))).trans_eq (by ring)


/-- The coefficient extracted from the physical pair operator is precisely the
pair summand of the existing order-one cancellation identity. -/
theorem outgoing_order_one_coefficient_eq_incident_add_particular
    (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (ε r : ℝ) (y θ : ℝ × ℝ) :
    let n := angularTemporal N
    let k := angularWaveVector N Λ
    let A := incidentAmplitude N Λ lam
    let a := fun i => outgoingAngularPhase N Λ ε i r θ
    outgoingOrderOneCoefficient N Λ lam ε r y θ =
      (∑ i : AngularIndex N, outgoingIncidentOrderOneLinear r (n i) (k i) A y (a i)) +
        qOut N Λ lam ε r y θ *
          (∑ i : AngularIndex N, -(outgoingAngularRoot N Λ i r *
            deriv (fun t => outgoingIncidentWave (n i) (k i) A (r, y, t)) (a i))) +
        outgoingParticularCoefficient N Λ lam ε r y θ := rfl


/-- The particular expansion error and the twice-differentiated normalized
free traces have a common budget on the same scaled moving graph. Each trace
uses its own canonical coefficient and its individual trace jet bounds. -/
theorem exists_outgoing_particular_and_trace_graph_jet_budget
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {K : Set (ℝ × OutgoingPairPoint)} (hK : IsCompact K)
    (hbranch : ∀ b ∈ K, b.2.1 ≤ 1)
    {F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ∀ a, ContDiff ℝ ∞ (F a))
    (hper₁ : ∀ a y t, Function.Periodic (fun s => F a (y, s, t)) (2 * Real.pi))
    (hper₂ : ∀ a y s, Function.Periodic (fun t => F a (y, s, t)) (2 * Real.pi))
    {J : ℕ → ℕ → ℝ} (hJ : ∀ j d, 0 ≤ J j d)
    (hb : ∀ a j d y, ∀ r ∈ ({0, d + 8} : Set ℕ), ∀ u ∈ ({0, d + 8} : Set ℕ),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ v : Fin j → ℝ × ℝ, ‖torusTiltAngularJet r u
        (fun α => iteratedFDeriv ℝ j (fun z => (F a (z, α) : ℂ)) y v) θ‖ ≤
          J j d * ∏ i, ‖v i‖)
    (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {ε κ : ℝ}, ε ≠ 0 → |ε| ≤ 1 →
      ∀ {V : Set E}, IsOpen V → ∀ {B : E → ℝ} {y θ : E → ℝ × ℝ},
      (∀ p ∈ V, B p < 1) →
      let Z := outgoingScaledGraph ε κ B y θ
      ContDiffOn ℝ ∞ Z V → ∀ x ∈ V,
      (∀ i j : AngularIndex N, i ≠ j → (ε, outgoingPairChart N Λ ε κ i j (Z x)) ∈ K) →
      (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m Z x‖ ≤ D ^ m) →
      (‖iteratedFDeriv ℝ n (fun p =>
          outgoingParticularLinear (10 * N) Λ ε κ (fun z =>
            ε ^ 3 * outgoingMixedPotential N Λ lam ε (κ + ε * z.1) z.2.1 z.2.2)
              (Z p) / ε ^ 2 -
          ε * outgoingParticularCoefficient N Λ lam ε (B p) (y p) (θ p)) x‖ ≤ C * ε ^ 2) ∧
      (∀ (a : ι) (v w : OutgoingJetPoint),
        let f := fun p : OutgoingJetPoint => outgoingTraceSeries (10 * N) Λ ε
          (κ + ε * p.1) p.2.2 (outgoingPotentialTraceCoeff (fun α => F a (p.2.1, α)))
        ‖iteratedFDeriv ℝ n (outgoingFlatD v (outgoingFlatD w f) ∘ Z) x‖ ≤
          C * ‖v‖ * ‖w‖) := by
  have hP : 0 < 10 * N := by omega
  obtain ⟨A, hA, hPair⟩ := exists_outgoing_particular_remainder_graph_jet_le
    (E := E) hN hΛ hlam hrange hK hbranch n
  obtain ⟨T, hT, hTrace⟩ := exists_uniform_outgoing_canonical_trace_flatD2_graph_le
    (E := E) hP Λ hF hper₁ hper₂ hJ hb n hD
  refine ⟨A * D ^ n + T, add_nonneg (mul_nonneg hA (pow_nonneg hD _)) hT, ?_⟩
  intro ε κ hε hε₁ V hV B y θ hB Z hZ x hx hKx hZj
  constructor
  · have hZx := hZ.contDiffAt (hV.mem_nhds hx)
    have hEq : (fun p =>
        outgoingParticularLinear (10 * N) Λ ε κ (fun z =>
          ε ^ 3 * outgoingMixedPotential N Λ lam ε (κ + ε * z.1) z.2.1 z.2.2) (Z p) / ε ^ 2 -
          ε * outgoingParticularCoefficient N Λ lam ε (B p) (y p) (θ p)) =ᶠ[nhds x]
        (fun p => ε ^ 2 * outgoingParticularRemainder N Λ lam ε (B p) (y p) (θ p)) := by
      filter_upwards [hV.mem_nhds hx] with p hp
      have hr : κ + ε * (Z p).1 = B p := outgoing_scaled_graph_radius hε κ B y θ p
      have hz : Z p ∈ outgoingJetDomain ε κ := by
        change κ + ε * (Z p).1 < 1
        rw [hr]
        exact hB p hp
      have he := outgoing_particular_physical_linear_expansion hN hΛ hlam hrange hε hz
      dsimp only at he
      rw [hr] at he
      change _ = ε * outgoingParticularCoefficient N Λ lam ε (B p) (y p) (θ p) +
        ε ^ 2 * outgoingParticularRemainder N Λ lam ε (B p) (y p) (θ p) at he
      rw [he]
      ring
    rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (hPair hε hD hKx hZx hZj).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT) (sq_nonneg ε))
  · intro a v w
    exact (hTrace a ε κ hε hε₁ hV hB hZ x hx hZj v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hA (pow_nonneg hD _)))
          (norm_nonneg v)) (norm_nonneg w))

end

end NLW
