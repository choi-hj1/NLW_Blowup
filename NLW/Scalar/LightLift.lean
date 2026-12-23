module

public import NLW.Scalar.HighLightTransport
public import NLW.Scalar.LightArcTransfer
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-! # Spacetime cotangent lift of a fixed-sign scalar ray -/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "E" => ℝ × Space
local notation "D" => StrongDual ℝ E
local notation "P" => LightPhase Space

/-- The spacetime covector with the given time coefficient and spatial Riesz vector. -/
@[expose] noncomputable def lightChartCovector : E →L[ℝ] D :=
  let T : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.mul ℝ ℝ
  let X : Space →L[ℝ] StrongDual ℝ Space :=
    (InnerProductSpace.toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let T' : E →L[ℝ] D := ((compL ℝ E ℝ ℝ).flip (fst ℝ ℝ Space)).comp
    (T.comp (fst ℝ ℝ Space))
  let X' : E →L[ℝ] D := ((compL ℝ E Space ℝ).flip (snd ℝ ℝ Space)).comp
    (X.comp (snd ℝ ℝ Space))
  T' + X'

/-- The pairing of a chart covector with a spacetime tangent vector. -/
theorem light_chart_covector_apply (u w : E) :
    lightChartCovector u w = u.1 * w.1 + ⟪u.2, w.2⟫_ℝ := rfl

/-- Resolving a constructed covector recovers its time coefficient and spatial vector. -/
theorem light_covector_components_chart_covector (u : E) :
    lightCovectorComponents (lightChartCovector u) = u := by
  apply Prod.ext
  · change lightChartCovector u (1, 0) = u.1
    rw [light_chart_covector_apply, inner_zero_right, mul_one, add_zero]
  · apply (InnerProductSpace.toDual ℝ Space).injective
    ext w
    change ⟪(lightCovectorComponents (lightChartCovector u)).2, w⟫_ℝ = ⟪u.2, w⟫_ℝ
    calc
      _ = lightChartCovector u (0, w) := by
        rw [light_covector_apply_eq (lightChartCovector u) (0, w), mul_zero, zero_add]
      _ = _ := by rw [light_chart_covector_apply, mul_zero, zero_add]

/-- Project a light phase point to its spacetime base. -/
@[expose] def lightChartBase : P →L[ℝ] E :=
  ((fst ℝ ℝ (Space × Space)).prod ((fst ℝ Space Space).comp (snd ℝ ℝ (Space × Space)))).comp
    (snd ℝ ℝ (RayPhase Space))

/-- Project a light phase point to its full chart covector. -/
@[expose] noncomputable def lightChartFiber : P →L[ℝ] D :=
  lightChartCovector.comp ((fst ℝ ℝ (RayPhase Space)).prod
    ((snd ℝ Space Space).comp ((snd ℝ ℝ (Space × Space)).comp (snd ℝ ℝ (RayPhase Space)))))

/-- Insert a base direction with zero covector variation. -/
@[expose] def lightChartBaseDirection : E →L[ℝ] P :=
  (0 : E →L[ℝ] ℝ).prod ((fst ℝ ℝ Space).prod
    ((snd ℝ ℝ Space).prod (0 : E →L[ℝ] Space)))

/-- Insert a full covector direction with zero base variation. -/
@[expose] noncomputable def lightChartFiberDirection : D →L[ℝ] P :=
  (((fst ℝ ℝ Space).prod ((0 : E →L[ℝ] ℝ).prod
    ((0 : E →L[ℝ] Space).prod (snd ℝ ℝ Space)))).comp lightCovectorComponents)

/-- Assemble the wave-symbol phase coordinates from a base and a spacetime covector. -/
@[expose] noncomputable def lightChartPhase (x : E) (ξ : D) : P := lightChartBaseDirection x + lightChartFiberDirection ξ

/-- The symbol coordinates are ordered as time covector, time, position and spatial covector. -/
theorem light_chart_phase_apply (x : E) (ξ : D) :
    lightChartPhase x ξ = ((lightCovectorComponents ξ).1, x.1, x.2, (lightCovectorComponents ξ).2) := by
  change (0 + (lightCovectorComponents ξ).1, x.1 + 0, x.2 + 0,
    0 + (lightCovectorComponents ξ).2) = _
  rw [zero_add, add_zero, add_zero, zero_add]

/-- Splitting a light phase point into base and covector preserves all four coordinates. -/
theorem light_chart_phase_base_fiber (Q : P) :
    lightChartPhase (lightChartBase Q) (lightChartFiber Q) = Q := by
  rw [light_chart_phase_apply]
  change ((lightCovectorComponents (lightChartCovector (Q.1, Q.2.2.2))).1,
    Q.2.1, Q.2.2.1, (lightCovectorComponents (lightChartCovector (Q.1, Q.2.2.2))).2) = Q
  rw [light_covector_components_chart_covector]

private theorem differentiableAt_light_wave_symbol {c : E → ℝ} {m k : RayPhase Space → ℝ}
    {Q : P} (hc : DifferentiableAt ℝ c (lightChartBase Q))
    (hm : DifferentiableAt ℝ m Q.2) (hk : DifferentiableAt ℝ k Q.2) :
    DifferentiableAt ℝ (lightWaveSymbol c m k) Q := by
  exact (hc.comp Q lightChartBase.differentiableAt).mul
    (((fst ℝ ℝ (RayPhase Space)).differentiableAt.add
      (hm.comp Q (snd ℝ ℝ (RayPhase Space)).differentiableAt)).pow 2 |>.sub
      ((hk.comp Q (snd ℝ ℝ (RayPhase Space)).differentiableAt).pow 2))

/-- If the chart symbol has the wave form on an open set, the on-shell reduced velocity
satisfies both full cotangent Hamilton equations there, with one common multiplier. -/
theorem light_sheet_canonical {Φ : E → E} {U : Set E} (hU : IsOpen U)
    {c : E → ℝ} {m k : RayPhase Space → ℝ} {q : RayPhase Space} {v : ℝ}
    (hsymbol : ∀ x ∈ U, ∀ ξ : D,
      lightPullbackSymbol Φ lightMinkowskiForm x ξ = lightWaveSymbol c m k (lightChartPhase x ξ))
    (hbase : (q.1, q.2.1) ∈ U) (hv : v ^ 2 = 1)
    (hc : DifferentiableAt ℝ c (q.1, q.2.1))
    (hm : DifferentiableAt ℝ m q) (hk : DifferentiableAt ℝ k q)
    (hkpos : 0 < k q) (hc0 : c (q.1, q.2.1) ≠ 0) :
    let H := lightReducedHamiltonian m k v
    let Q := lightSheetLift m k v q
    let V : P := (-rayTimeDeriv H q, 1, rayFiberGrad H q, -rayBaseGrad H q)
    let fac := (2 * c (q.1, q.2.1) * v * k q)⁻¹
    (∀ ζ : D, ζ (lightChartBase V) =
      fac * fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (lightChartBase Q))
        (lightChartFiber Q) ζ) ∧
    (∀ w : E, lightChartFiber V w =
      -(fac * fderiv ℝ (fun y ↦ lightPullbackSymbol Φ lightMinkowskiForm y (lightChartFiber Q))
        (lightChartBase Q) w)) := by
  intro H Q V fac
  have hs : Q.1 + m Q.2 = v * k Q.2 := by
    change -(m q - v * k q) + m q = v * k q
    ring
  have hd := (differentiableAt_light_wave_symbol hc hm hk (Q := Q)).hasFDerivAt
  have hcanon := light_wave_hamilton_equations hv hs hc hm hk hkpos hc0
  have htime := fderiv_light_wave_symbol_timeCovector hv hs hc hm hk
  change fderiv ℝ (lightWaveSymbol c m k) Q (1, 0) = 2 * c (q.1, q.2.1) * v * k q at htime
  have hQ := light_chart_phase_base_fiber Q
  have hd' : HasFDerivAt (lightWaveSymbol c m k) (fderiv ℝ (lightWaveSymbol c m k) Q)
      (lightChartPhase (lightChartBase Q) (lightChartFiber Q)) := by
    rw [hQ]
    exact hd
  have hbase' : lightChartBase Q ∈ U := hbase
  have hf : HasFDerivAt (fun ξ ↦ lightWaveSymbol c m k (lightChartPhase (lightChartBase Q) ξ))
      ((fderiv ℝ (lightWaveSymbol c m k) Q).comp lightChartFiberDirection) (lightChartFiber Q) := by
    have ha := (hasFDerivAt_const (lightChartBaseDirection (lightChartBase Q)) (lightChartFiber Q)).add
      (lightChartFiberDirection.hasFDerivAt (x := lightChartFiber Q))
    rw [zero_add] at ha
    exact hd'.comp _ ha
  have hb : HasFDerivAt (fun x ↦ lightWaveSymbol c m k (lightChartPhase x (lightChartFiber Q)))
      ((fderiv ℝ (lightWaveSymbol c m k) Q).comp lightChartBaseDirection) (lightChartBase Q) := by
    have ha := (lightChartBaseDirection.hasFDerivAt (x := lightChartBase Q)).add
      (hasFDerivAt_const (lightChartFiberDirection (lightChartFiber Q)) (lightChartBase Q))
    rw [add_zero] at ha
    exact (hd'.comp (lightChartBase Q) ha)
  constructor
  · intro ζ
    have hdζ := hf.congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ hsymbol _ hbase' ξ)
    rw [hdζ.fderiv, comp_apply, mul_comm]
    change ζ (lightChartBase V) =
      fderiv ℝ (lightWaveSymbol c m k) Q (lightChartFiberDirection ζ) /
        (2 * c (q.1, q.2.1) * v * k q)
    rw [← htime, hcanon, light_covector_apply_eq ζ]
    change _ = 1 * (lightCovectorComponents ζ).1 - V.1 * 0 +
      ⟪V.2.2.1, (lightCovectorComponents ζ).2⟫_ℝ - ⟪V.2.2.2, 0⟫_ℝ
    change (lightCovectorComponents ζ).1 * 1 + ⟪(lightCovectorComponents ζ).2, V.2.2.1⟫_ℝ = _
    simp only [one_mul, mul_one, mul_zero, sub_zero, inner_zero_right,
      real_inner_comm (lightCovectorComponents ζ).2]
  · intro w
    have hdw := hb.congr_of_eventuallyEq (Filter.Eventually.mono (hU.mem_nhds hbase')
      fun y hy ↦ hsymbol y hy (lightChartFiber Q))
    rw [hdw.fderiv, comp_apply, mul_comm]
    change lightChartFiber V w =
      -(fderiv ℝ (lightWaveSymbol c m k) Q (lightChartBaseDirection w) / (2 * c (q.1, q.2.1) * v * k q))
    rw [← htime, hcanon]
    change lightChartCovector (V.1, V.2.2.2) w =
      -(1 * 0 - V.1 * w.1 + ⟪V.2.2.1, 0⟫_ℝ - ⟪V.2.2.2, w.2⟫_ℝ)
    rw [light_chart_covector_apply, mul_zero, inner_zero_right]
    ring

/-- The sheet lift into the spacetime base and its continuous dual is locally `C¹`
where the drift and magnitude are locally `C¹`. -/
theorem contDiffAt_light_chart_lift {m k : RayPhase Space → ℝ} {q : RayPhase Space} (v : ℝ)
    (hm : ContDiffAt ℝ 1 m q) (hk : ContDiffAt ℝ 1 k q) :
    ContDiffAt ℝ 1 (fun r ↦
      (lightChartBase (lightSheetLift m k v r), lightChartFiber (lightSheetLift m k v r))) q := by
  have hH : ContDiffAt ℝ 1 (lightReducedHamiltonian m k v) q :=
    hm.sub (contDiffAt_const.mul hk)
  have hQ : ContDiffAt ℝ 1 (lightSheetLift m k v) q := hH.neg.prodMk contDiffAt_id
  exact ((lightChartBase.prod lightChartFiber).contDiff.contDiffAt).comp q hQ

private theorem contDiffAt_light_fiberScale {f : RayPhase Space → ℝ}
    {r : ℝ} {q : RayPhase Space} (hf : ray_pos_homogeneous f) (hr : 0 < r)
    (hd : ContDiffAt ℝ 1 f q) : ContDiffAt ℝ 1 f (rayFiberScale r q) := by
  have hinv : rayFiberScale r⁻¹ (rayFiberScale r q) = q := by
    simp only [rayFiberScale_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Prod.eta]
  have hd' : ContDiffAt ℝ 1 f (rayFiberScale r⁻¹ (rayFiberScale r q)) := by rwa [hinv]
  have heq : (fun z ↦ r * f (rayFiberScale r⁻¹ z)) = f := by
    funext z
    rw [hf _ (inv_pos.mpr hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [← heq]
  let L : RayPhase Space →L[ℝ] RayPhase Space := rayFiberScale r⁻¹
  have hL : ContDiffAt ℝ 1 L (rayFiberScale r q) := L.contDiff.contDiffAt
  exact contDiffAt_const.mul (hd'.comp _ hL)

private theorem ac_comp_light_contDiffAt
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℝ → V} {F : V → W} {a b : ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hF : ∀ v ∈ q '' uIcc a b, ContDiffAt ℝ 1 F v) :
    AbsolutelyContinuousOnInterval (fun s ↦ F (q s)) a b := by
  have hloc : LocallyLipschitzOn (q '' uIcc a b) F := by
    intro v hv
    obtain ⟨L, U, hU, hL⟩ := (hF v hv).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hq.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hq

private theorem ac_comp_light_affine {V : Type*} [PseudoMetricSpace V]
    {q : ℝ → V} {σ : ℝ → ℝ} {a b l u : ℝ}
    (hq : AbsolutelyContinuousOnInterval q l u)
    (hσ : MapsTo σ (uIcc a b) (uIcc l u)) (hiso : Isometry σ)
    (horder : Monotone σ ∨ Antitone σ) :
    AbsolutelyContinuousOnInterval (fun t ↦ q (σ t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hq ⊢
  intro ε hε
  obtain ⟨δ, hδ, hεq⟩ := hq ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, I⟩ hI hlen
  let J : ℕ × (ℕ → ℝ × ℝ) := (n, fun i ↦ (σ (I i).1, σ (I i).2))
  have hJ : J ∈ AbsolutelyContinuousOnInterval.disjWithin l u := by
    refine ⟨fun i hi ↦ ⟨hσ (hI.1 i hi).1, hσ (hI.1 i hi).2⟩, ?_⟩
    intro i hi j hj hij
    have hdisj := hI.2 hi hj hij
    change Disjoint (uIoc (σ (I i).1) (σ (I i).2)) (uIoc (σ (I j).1) (σ (I j).2))
    simp only [uIoc, Ioc_disjoint_Ioc] at hdisj ⊢
    rcases horder with hmono | hanti
    · simpa only [hmono.map_min, hmono.map_max] using hmono hdisj
    · simpa only [hanti.map_min, hanti.map_max] using hanti hdisj
  apply hεq J hJ
  simpa only [J, hiso.dist_eq] using hlen

/-- The affine inverse of the clock on a fixed-sign arc. -/
@[expose] def lightScalarParameter (l a₀ v t : ℝ) : ℝ := l - v * (t - a₀)

/-- The spatial ray in scalar time, with the exponential fiber scale removed. -/
@[expose] noncomputable def lightUnscaledRay (q : ℝ → RayPhase Space) (l δ v : ℝ)
    (t : ℝ) : RayPhase Space :=
  let r := q (lightScalarParameter l (q l).1 v t)
  rayFiberScale (Real.exp (δ * r.1)) r

private theorem light_scalar_time_eq {q : ℝ → RayPhase Space} {m k : RayPhase Space → ℝ}
    {l u δ v : ℝ} (hAC : AbsolutelyContinuousOnInterval q l u)
    (hq : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt q (rayVelocity k m δ v (q s)) s) :
    ∀ s ∈ uIcc l u, (q s).1 = (q l).1 - v * (s - l) := by
  apply light_time_eq_affine (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hAC)
  filter_upwards [hq] with s hs hmem
  exact (fst ℝ ℝ (Space × Space)).hasFDerivAt.comp_hasDerivAt s (hs hmem)

private theorem light_scalar_parameter_maps {q : ℝ → RayPhase Space} {l u v : ℝ}
    (hv : v ^ 2 = 1) (ha : ∀ s ∈ uIcc l u, (q s).1 = (q l).1 - v * (s - l)) :
    MapsTo (lightScalarParameter l (q l).1 v) (uIcc (q l).1 (q u).1) (uIcc l u) ∧
    Isometry (lightScalarParameter l (q l).1 v) ∧
    (Monotone (lightScalarParameter l (q l).1 v) ∨
      Antitone (lightScalarParameter l (q l).1 v)) := by
  let σ := lightScalarParameter l (q l).1 v
  have hl : σ (q l).1 = l := by simp [σ, lightScalarParameter]
  have hu : σ (q u).1 = u := by
    dsimp [σ, lightScalarParameter]
    rw [ha u right_mem_uIcc]
    calc
      _ = l + v ^ 2 * (u - l) := by ring
      _ = u := by rw [hv]; ring
  have horder : Monotone σ ∨ Antitone σ := by
    rcases sq_eq_one_iff.mp hv with rfl | rfl
    · right; intro x y hxy; dsimp [σ, lightScalarParameter]; linarith only [hxy]
    · left; intro x y hxy; dsimp [σ, lightScalarParameter]; linarith only [hxy]
  have hmaps : MapsTo σ (uIcc (q l).1 (q u).1) (uIcc l u) := by
    rcases horder with hmono | hanti
    · simpa only [hl, hu] using hmono.mapsTo_uIcc (a := (q l).1) (b := (q u).1)
    · simpa only [hl, hu] using hanti.mapsTo_uIcc (a := (q l).1) (b := (q u).1)
  refine ⟨hmaps, Isometry.of_dist_eq (fun x y ↦ ?_), horder⟩
  simp only [Real.dist_eq]
  rw [show σ x - σ y = (-v) * (x - y) by dsimp [σ, lightScalarParameter]; ring, abs_mul]
  rcases sq_eq_one_iff.mp hv with rfl | rfl <;> simp

private theorem contDiff_light_unscale (δ : ℝ) :
    ContDiff ℝ 1 (fun r : RayPhase Space ↦ rayFiberScale (Real.exp (δ * r.1)) r) := by
  simp only [rayFiberScale_apply]
  exact contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
      (contDiff_snd.comp contDiff_snd)))

/-- A fixed-sign controlled arc yields an absolutely continuous spacetime cotangent arc
in scalar time. Its full canonical equations have exactly the directional-derivative
form required by `light_minkowski_arc_transfer`. The chart covector is nonzero and null
throughout the interval. -/
theorem light_lift_ae
    (Φ : OpenPartialHomeomorph E E) {c : E → ℝ} {m k : RayPhase Space → ℝ}
    {q : ℝ → RayPhase Space} {l u δ v : ℝ}
    (hsymbol : ∀ x ∈ Φ.source, ∀ ξ : D,
      lightPullbackSymbol Φ lightMinkowskiForm x ξ = lightWaveSymbol c m k (lightChartPhase x ξ))
    (hv : v ^ 2 = 1) (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hchart : ∀ s ∈ uIcc l u, ((q s).1, (q s).2.1) ∈ Φ.source)
    (hc : ∀ x ∈ Φ.source, DifferentiableAt ℝ c x)
    (hc0 : ∀ x ∈ Φ.source, c x ≠ 0)
    (hmd : ∀ s ∈ uIcc l u, ContDiffAt ℝ 1 m (q s))
    (hkd : ∀ s ∈ uIcc l u, ContDiffAt ℝ 1 k (q s))
    (hpos : ∀ s ∈ uIcc l u, 0 < k (q s))
    (hAC : AbsolutelyContinuousOnInterval q l u)
    (hq : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt q (rayVelocity k m δ v (q s)) s) :
    let p := lightUnscaledRay q l δ v
    let H := lightReducedHamiltonian m k v
    let Q := fun t ↦ lightSheetLift m k v (p t)
    let V : ℝ → P := fun t ↦ (-rayTimeDeriv H (p t), 1, rayFiberGrad H (p t), -rayBaseGrad H (p t))
    let x := fun t ↦ lightChartBase (Q t)
    let ξ := fun t ↦ lightChartFiber (Q t)
    let factor := fun t ↦ (2 * c (x t) * v * k (p t))⁻¹
    (∀ t ∈ uIcc (q l).1 (q u).1, (x t).1 = t) ∧
    MapsTo x (uIcc (q l).1 (q u).1) Φ.source ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (x t, ξ t)) (q l).1 (q u).1 ∧
    (∀ t ∈ uIcc (q l).1 (q u).1,
      ξ t ≠ 0 ∧ lightPullbackSymbol Φ lightMinkowskiForm (x t) (ξ t) = 0) ∧
    ∀ᵐ t ∂volume, t ∈ uIcc (q l).1 (q u).1 →
      HasDerivAt x (lightChartBase (V t)) t ∧ HasDerivAt ξ (lightChartFiber (V t)) t ∧
      (∀ ζ : D, ζ (lightChartBase (V t)) = factor t *
        fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x t)) (ξ t) ζ) ∧
      (∀ w : E, lightChartFiber (V t) w = -(factor t *
        fderiv ℝ (fun y ↦ lightPullbackSymbol Φ lightMinkowskiForm y (ξ t)) (x t) w)) := by
  intro p H Q V x ξ factor
  let σ := lightScalarParameter l (q l).1 v
  have ha : ∀ s ∈ uIcc l u, (q s).1 = (q l).1 - v * (s - l) :=
    light_scalar_time_eq (q := q) (m := m) (k := k) (δ := δ) hAC hq
  obtain ⟨hσ, hiso, horder⟩ := light_scalar_parameter_maps (q := q) (l := l) (u := u) (v := v) hv ha
  have hσAC : AbsolutelyContinuousOnInterval (fun t ↦ q (σ t)) (q l).1 (q u).1 :=
    ac_comp_light_affine (q := q) (σ := σ) (a := (q l).1) (b := (q u).1)
      (l := l) (u := u) hAC hσ hiso horder
  have hpAC : AbsolutelyContinuousOnInterval p (q l).1 (q u).1 :=
    ac_comp_light_contDiffAt (q := fun t ↦ q (σ t)) (a := (q l).1) (b := (q u).1)
      (F := fun r : RayPhase Space ↦ rayFiberScale (Real.exp (δ * r.1)) r) hσAC
      (fun _ _ ↦ (contDiff_light_unscale δ).contDiffAt)
  have hm' (t : ℝ) (ht : t ∈ uIcc (q l).1 (q u).1) : ContDiffAt ℝ 1 m (p t) :=
    contDiffAt_light_fiberScale hm (Real.exp_pos _) (hmd (σ t) (hσ ht))
  have hk' (t : ℝ) (ht : t ∈ uIcc (q l).1 (q u).1) : ContDiffAt ℝ 1 k (p t) :=
    contDiffAt_light_fiberScale hk (Real.exp_pos _) (hkd (σ t) (hσ ht))
  have hpos' (t : ℝ) (ht : t ∈ uIcc (q l).1 (q u).1) : 0 < k (p t) := by
    change 0 < k (rayFiberScale (Real.exp (δ * (q (σ t)).1)) (q (σ t)))
    rw [hk _ (Real.exp_pos _)]
    exact mul_pos (Real.exp_pos _) (hpos (σ t) (hσ ht))
  have hx : MapsTo x (uIcc (q l).1 (q u).1) Φ.source :=
    fun t ht ↦ hchart (σ t) (hσ ht)
  have ⟨htime, hvel⟩ := light_transport_ae hv hm hk
    (fun s hs ↦ (hmd s hs).differentiableAt (by decide))
    (fun s hs ↦ (hkd s hs).differentiableAt (by decide)) hAC hq
  refine ⟨?_, hx, ?_, ?_, ?_⟩
  · change ∀ t ∈ uIcc (q l).1 (q u).1, (p t).1 = t
    exact htime
  · apply ac_comp_light_contDiffAt (q := p)
      (F := fun r ↦ (lightChartBase (lightSheetLift m k v r),
        lightChartFiber (lightSheetLift m k v r))) hpAC
    rintro _ ⟨t, ht, rfl⟩
    exact contDiffAt_light_chart_lift v (hm' t ht) (hk' t ht)
  · intro t ht
    constructor
    · intro hz
      have hvec := congrArg (fun η : D ↦ (lightCovectorComponents η).2) hz
      have hzero : (p t).2.2 = 0 := by
        change (lightCovectorComponents (lightChartCovector ((Q t).1, (p t).2.2))).2 =
          (lightCovectorComponents 0).2 at hvec
        simpa only [light_covector_components_chart_covector, map_zero, Prod.snd_zero] using hvec
      have heq : rayFiberScale 2 (p t) = p t := by
        rw [rayFiberScale_apply]
        exact Prod.ext rfl (Prod.ext rfl (by rw [hzero, smul_zero]))
      have hh := hk 2 (by norm_num) (p t)
      rw [heq] at hh
      linarith only [hh, hpos' t ht]
    · change lightPullbackSymbol Φ lightMinkowskiForm (lightChartBase (Q t)) (lightChartFiber (Q t)) = 0
      rw [hsymbol _ (hx ht), light_chart_phase_base_fiber]
      apply light_wave_symbol_eq_zero c m k hv
      change -(m (p t) - v * k (p t)) + m (p t) = v * k (p t)
      ring
  · filter_upwards [hvel] with t ht hmem
    have hmt := (hm' t hmem).differentiableAt (by decide)
    have hkt := (hk' t hmem).differentiableAt (by decide)
    have hd : HasDerivAt Q (V t) t := hasDerivAt_light_sheet_lift hmt hkt (ht hmem)
    have he := light_sheet_canonical Φ.open_source hsymbol (hx hmem) hv (hc _ (hx hmem))
      hmt hkt (hpos' t hmem) (hc0 _ (hx hmem))
    exact ⟨lightChartBase.hasFDerivAt.comp_hasDerivAt t hd,
      lightChartFiber.hasFDerivAt.comp_hasDerivAt t hd, he.1, he.2⟩

/-- A nondegenerate fixed-sign scalar arc in a Minkowski chart has a constant physical
null covector and a unit-speed spatial line in the remaining physical time. -/
theorem light_lift_eq_physical_line
    (Φ : OpenPartialHomeomorph E E) (A : E → E →L[ℝ] E)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hA : ContDiffOn ℝ 1 A Φ.target)
    (hInv : ∀ y ∈ Φ.target, HasFDerivAt Φ.symm (A y) y)
    {c : E → ℝ} {m k : RayPhase Space → ℝ} {q : ℝ → RayPhase Space} {l u δ v : ℝ}
    (hsymbol : ∀ x ∈ Φ.source, ∀ ξ : D,
      lightPullbackSymbol Φ lightMinkowskiForm x ξ = lightWaveSymbol c m k (lightChartPhase x ξ))
    (hlu : l ≠ u) (hv : v ^ 2 = 1) (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hchart : ∀ s ∈ uIcc l u, ((q s).1, (q s).2.1) ∈ Φ.source)
    (hc : ∀ x ∈ Φ.source, DifferentiableAt ℝ c x)
    (hc0 : ∀ x ∈ Φ.source, c x ≠ 0)
    (hmd : ∀ s ∈ uIcc l u, ContDiffAt ℝ 1 m (q s))
    (hkd : ∀ s ∈ uIcc l u, ContDiffAt ℝ 1 k (q s))
    (hpos : ∀ s ∈ uIcc l u, 0 < k (q s))
    (hAC : AbsolutelyContinuousOnInterval q l u)
    (hq : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt q (rayVelocity k m δ v (q s)) s) :
    let a := (q l).1
    let b := (q u).1
    let Q := fun t ↦ lightSheetLift m k v (lightUnscaledRay q l δ v t)
    let z := fun t ↦ Φ (lightChartBase (Q t))
    let η := fun t ↦ lightPhysicalCovector Φ (lightChartBase (Q t)) (lightChartFiber (Q t))
    ∃ e : Space, ‖e‖ = 1 ∧
      (lightCovectorComponents (η a)).1 ≠ 0 ∧ EqOn η (fun _ ↦ η a) (uIcc a b) ∧
      (∀ s ∈ uIcc a b, ∀ w : E, η s w =
        (lightCovectorComponents (η a)).1 * (w.1 + ⟪e, w.2⟫_ℝ)) ∧
      ∀ r ∈ uIcc a b, ∀ s ∈ uIcc a b,
        (z s).2 = (z r).2 + ((z r).1 - (z s).1) • e := by
  intro a b Q z η
  have hab : a ≠ b := by
    have hu := light_scalar_time_eq hAC hq u right_mem_uIcc
    intro he
    have he' : (q l).1 = (q u).1 := he
    have hz : v * (u - l) = 0 := by linarith only [hu, he']
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact hlu (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hv0)).symm
  obtain ⟨_, hx, hcotAC, hnull, hHam⟩ :=
    light_lift_ae Φ hsymbol hv hm hk hchart hc hc0 hmd hkd hpos hAC hq
  exact light_minkowski_null_arc_eq_line Φ A hΦ hA hInv hab hx hcotAC hHam
    (hnull a left_mem_uIcc).1 (hnull a left_mem_uIcc).2

end NLW
