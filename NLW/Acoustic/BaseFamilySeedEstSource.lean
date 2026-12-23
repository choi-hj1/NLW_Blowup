module

public import NLW.Acoustic.BaseFamilySeedCoreSlots
import NLW.Angular.InwardSelectedCollarTrace
import NLW.Radial.LogDerivative
import all NLW.Acoustic.GraphTrialSeedBackground
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The source and the operator of the seed, separated by damping

Section 6.1. The regular radial background solves the undamped equation exactly, in the physical
prescription and in the outer one. Hence the normalized residual vanishes on the radial part `κ >
K/2` of the interior, and the undamped source is the outer residual alone, times its cutoff. The
damping enters both prescriptions linearly (Lemma 3.1 and Lemma 3.2). So the residual slots of the
solver follow from one formula for each of its undamped operator, damping operator, source and
damping source (`chirp`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

section Radial

/-- The hyperbolic cotangent at the null height `κ`. -/
private theorem cosh_div_sinh_radialXi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hb : α * L * κ < 1) : Real.cosh (radialXi α L κ) / Real.sinh (radialXi α L κ) =
      (1 + α * L * κ) / (1 - α * L * κ) := by
  have hs := Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ hb)
  have he : α * L * κ = Real.exp (-radialXi α L κ) ^ 2 := by
    have h := mul_radial_kappa_eq_exp (ξ := radialXi α L κ) hα.ne' hL.ne'
    rw [radialKappa_radialXi hα hL hκ] at h
    rw [h, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h1 : Real.exp (radialXi α L κ) * Real.exp (-radialXi α L κ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_div_iff hs.ne' (sub_pos.mpr hb).ne', Real.cosh_eq, Real.sinh_eq, he]
  linear_combination (-Real.exp (-radialXi α L κ)) * h1

/-- The scalar identity behind the radial equation in the null chart. -/
private theorem radial_scaled_identity {α L κ v w : ℝ} (hα : α ≠ 0) (hκ : κ ≠ 0)
    (hd : 1 - α * L * κ ≠ 0) (hv : 1 - v ^ 2 ≠ 0)
    (heq : (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) * w =
      2 * (1 - α) - 2 * v * ((1 + α * L * κ) / (1 - α * L * κ))) :
    let R := (1 - v) / (α * κ)
    let S := w / (2 * α * κ ^ 2) - (1 - v) / (α * κ ^ 2)
    κ * S + 2 * L / (1 - α * L * κ) + (α - 2 * α * L * κ / (1 - α * L * κ)) * R -
      (1 - α * κ * R) * ((2 * S - α * (R ^ 2 + 2 * κ * R * S)) / (2 * R - α * κ * R ^ 2)) = 0 := by
  intro R S
  have hN : 2 * R - α * κ * R ^ 2 = (1 - v ^ 2) / (α * κ) := by
    simp only [R]
    field_simp
    ring
  have hN0 : (1 - v ^ 2) / (α * κ) ≠ 0 := div_ne_zero hv (mul_ne_zero hα hκ)
  have hq : (2 * S - α * (R ^ 2 + 2 * κ * R * S)) / (2 * R - α * κ * R ^ 2) =
      -1 / κ + v * w / (κ * (1 - v ^ 2)) := by
    rw [hN, div_eq_iff hN0]
    simp only [R, S]
    field_simp
    ring
  have hfac : κ * S + 2 * L / (1 - α * L * κ) + (α - 2 * α * L * κ / (1 - α * L * κ)) * R -
      (1 - α * κ * R) * (-1 / κ + v * w / (κ * (1 - v ^ 2))) =
        1 / (2 * α * κ) * ((1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) * w -
          (2 * (1 - α) - 2 * v * ((1 + α * L * κ) / (1 - α * L * κ)))) := by
    simp only [R, S]
    obtain ⟨d, hdd⟩ : ∃ d, d = 1 - α * L * κ := ⟨_, rfl⟩
    rw [← hdd] at hd ⊢
    have hLe : L = (1 - d) / (α * κ) := by
      rw [hdd]
      field_simp
      ring
    rw [hLe]
    field_simp
    ring
  rw [hq, hfac, heq, sub_self, mul_zero]

variable {α L κ : ℝ} {g : ℝ → ℝ}

/-- The two radial derivatives of the background potential. -/
private theorem seedRadialPotential_derivs (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hg : ContDiff ℝ ∞ g) :
    (∀ t > 0, HasDerivAt (seedRadialPotential α L g)
      ((1 - deriv g (radialXi α L t)) / (2 * α * t)) t) ∧
    HasDerivAt (deriv (seedRadialPotential α L g))
      (deriv (deriv g) (radialXi α L κ) / (4 * α * κ ^ 2) -
        (1 - deriv g (radialXi α L κ)) / (2 * α * κ ^ 2)) κ := by
  have h1 (t : ℝ) (ht : 0 < t) : HasDerivAt (seedRadialPotential α L g)
      ((1 - deriv g (radialXi α L t)) / (2 * α * t)) t := by
    have h := hasDerivAt_radial_xi hα hL ht
    have hd := (hg.differentiable (by simp) (radialXi α L t)).hasDerivAt
    have hc := ((hd.comp t h).sub h).div_const α
    refine hc.congr_deriv ?_
    field_simp
    ring
  refine ⟨h1, ?_⟩
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have h := hasDerivAt_radial_xi hα hL hκ
  have hd := ((hdg.differentiable (by simp) (radialXi α L κ)).hasDerivAt).comp κ h
  have hq := (hd.const_sub 1).fun_div ((hasDerivAt_id' κ).const_mul (2 * α))
    (by positivity : 2 * α * κ ≠ 0)
  have he : deriv (seedRadialPotential α L g) =ᶠ[𝓝 κ]
      fun t ↦ (1 - (deriv g ∘ radialXi α L) t) / (2 * α * t) := by
    filter_upwards [lt_mem_nhds hκ] with t ht
    exact (h1 t ht).deriv
  refine (hq.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The radial part of the space-time chart. -/
private def heightMap : Chart →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))

/-- Section 6.1: the undamped scaled residual of a profile which agrees near the point with the
regular radial background vanishes. -/
theorem acousticOuterResidual_zero_of_eventuallyEq_radial (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L)
    (hκ : 0 < κ) (hb : α * L * κ < 1) (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x)
    {G : Chart → ℝ} {y : UnitSphere}
    (hG : G =ᶠ[𝓝 (0, κ, (y : Space))] fun q ↦ seedRadialPotential α L g q.2.1)
    (e : OrthonormalBasis (Fin 3) ℝ Space) :
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ y e
    j.slope α = 1 ∧
      acousticOuterResidual α L κ 0 (acousticOuterFirst j) (acousticOuterSecond j) = 0 := by
  intro j
  let p : Chart := (0, κ, (y : Space))
  let B := seedRadialPotential α L g
  let ξ := radialXi α L κ
  let v := deriv g ξ
  let w := deriv (deriv g) ξ
  obtain ⟨hB, hB2⟩ := seedRadialPotential_derivs hα hL hκ hg
  have hQ (q : Chart) : HasFDerivAt (fun q : Chart ↦ q.2.1) heightMap q := heightMap.hasFDerivAt
  have hD (q : Chart) (hq : 0 < q.2.1) :
      HasFDerivAt (fun q : Chart ↦ B q.2.1) (deriv B q.2.1 • heightMap) q := by
    have h := (hB _ hq).deriv ▸ hB _ hq
    exact h.comp_hasFDerivAt q (hQ q)
  have hpos : ∀ᶠ q : Chart in 𝓝 p, 0 < q.2.1 :=
    (heightMap.continuous.continuousAt (x := p)).eventually (Ioi_mem_nhds hκ)
  have hF1 : fderiv ℝ G p = deriv B κ • heightMap := hG.fderiv_eq.trans (hD p hκ).fderiv
  have hF2 : fderiv ℝ (fderiv ℝ G) p =
      ((w / (4 * α * κ ^ 2) - (1 - v) / (2 * α * κ ^ 2)) • heightMap).smulRight heightMap := by
    have h1 : fderiv ℝ G =ᶠ[𝓝 p] fun q ↦ deriv B q.2.1 • heightMap := by
      refine hG.fderiv.trans ?_
      filter_upwards [hpos] with q hq
      exact (hD q hq).fderiv
    rw [h1.fderiv_eq]
    exact ((hB2.comp_hasFDerivAt p (hQ p)).smul_const heightMap).fderiv
  have hh (a k : ℝ) (u : Space) : heightMap (a, k, u) = k := rfl
  have hv0 : deriv g 0 = 0 := by
    have h1 := deriv_comp_neg g 0
    have h2 : (fun x ↦ g (-x)) = g := funext hge
    rw [h2, neg_zero] at h1
    linarith only [h1]
  obtain ⟨⟨-, hvpos, hvlt, -, heq⟩, -⟩ := radial_comparison_of_smooth_axis_solution hα hα₁
    (contDiff_infty_iff_deriv.mp hg).2 hv0 hode ξ (radialXi_pos hα hL hκ hb)
  have hvne : 1 - v ^ 2 ≠ 0 := by
    have h1 : v ^ 2 < 1 := by
      have h2 : v < 1 := by linarith only [hvlt, hα]
      exact pow_lt_one₀ hvpos.le h2 two_ne_zero
    exact (sub_pos.mpr h1).ne'
  rw [cosh_div_sinh_radialXi hα hL hκ hb] at heq
  have hid := radial_scaled_identity (L := L) hα.ne' hκ.ne' (sub_pos.mpr hb).ne' hvne heq
  have hR : 2 * deriv B κ = (1 - v) / (α * κ) := by
    rw [(hB κ hκ).deriv]
    change 2 * ((1 - v) / (2 * α * κ)) = _
    field_simp
  have hS : 2 * (w / (4 * α * κ ^ 2) - (1 - v) / (2 * α * κ ^ 2)) =
      w / (2 * α * κ ^ 2) - (1 - v) / (α * κ ^ 2) := by
    field_simp
    ring
  have hj : j = ⟨(1 - v) / (α * κ), w / (2 * α * κ ^ 2) - (1 - v) / (α * κ ^ 2),
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    change scaledAcousticGraphJet _ G 0 κ y e = _
    simp only [scaledAcousticGraphJet, phaseGraphRadial]
    change ScaledAcousticJet.mk (2 * fderiv ℝ G p (0, 1, 0)) _ _ _ _ _ _ _ _ _ _ _ _ _ = _
    simp only [p] at hF1 hF2
    simp only [p, hF1, hF2, ContinuousLinearMap.smulRight_apply, smul_apply, hh, smul_eq_mul,
      mul_one, mul_zero, sub_zero, hR, hS]
  constructor
  · rw [hj]
    simp only [ScaledAcousticJet.slope, mul_zero, add_zero]
  · change (acousticOuterJet (acousticOuterFirst j) (acousticOuterSecond j)).scaledRhs α L κ 0 = 0
    rw [acousticOuterJet_split, hj]
    simp only [ScaledAcousticJet.scaledRhs, ScaledAcousticJet.chartDenom,
      ScaledAcousticJet.numerator, ScaledAcousticJet.numeratorκ, ScaledAcousticJet.numeratorA,
      ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.gradSq, ScaledAcousticJet.gradGκ,
      ScaledAcousticJet.gradGa, ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, mul_zero,
      zero_mul, add_zero, sub_zero, zero_div]
    exact hid

/-- Section 6.1: the undamped source of the outer prescription is zero on the radial part `κ > K/2`.
-/
theorem seedInputsOuterSource_zero_eq_zero {K ε : ℝ} {Ω : Angles} {P : Cover → ℝ} (hα : 0 < α)
    (hα₁ : α < 1) (hL : 0 < L) (hK : 0 < K) (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow} (hz : z.2 ≠ 0)
    (hκ : K / 2 < seedInputsHeight α L z.2) :
    seedInputsOuterSource α L K ε 0 Ω (seedRadialPotential α L g) P e z = 0 := by
  have hloc : seedShellBase K ε Ω (seedRadialPotential α L g) P z.1
      =ᶠ[𝓝 (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))]
        fun q ↦ seedRadialPotential α L g q.2.1 := by
    have hc : ContinuousAt (fun q : Chart ↦ q.2.1)
        (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) := by fun_prop
    filter_upwards [hc.eventually (Ioi_mem_nhds hκ)] with q hq
    have hq' : K / 2 < q.2.1 := hq
    simp only [seedShellBase, acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hq'.le,
      sub_self, zero_mul, add_zero]
  have h := (acousticOuterResidual_zero_of_eventuallyEq_radial hα hα₁ hL
    (seedInputsHeight_pos hα hL z.2) (mul_seedInputsHeight_lt_one hα hL hz) hg hge hode hloc e).2
  simp only [seedInputsOuterSource, zero_mul, add_zero]
  rw [h, neg_zero]

/-- Section 6.1: the radial background solves the undamped equation, so the undamped source of the
physical prescription is zero off the axis. -/
theorem seedInputsBallSource_zero_eq_zero {ε : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L)
    (hαL : α * L < 1) (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x)
    (hgap : ∀ x, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    (b : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow} (hz : z.2 ≠ 0) :
    seedInputsBallSource α ε 0 g b z = 0 := by
  let κ₀ := seedInputsHeight α L z.2
  let y := sphereNormalize z.2
  let U : Chart → ℝ := fun q ↦ seedRadialPotential α L g q.2.1
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
  have hκ : 0 < κ₀ := seedInputsHeight_pos hα hL z.2
  have hb : α * L * κ₀ < 1 := mul_seedInputsHeight_lt_one hα hL hz
  have hx := sinh_radialXi_seedInputsHeight_smul hα hL hz
  have hgb : ContDiff ℝ 2 (hyperboloidReferenceHeight g) :=
    (contDiff_hyperboloidReferenceHeight hg hge).of_le (by simp)
  have hg₀ : ContDiff ℝ 2 g₀ := hgb.comp contDiff_snd
  have hU : ContDiffAt ℝ 2 U (0, κ₀, (y : Space)) :=
    ContDiffAt.comp (g := seedRadialPotential α L g) (0, κ₀, (y : Space))
      ((contDiffAt_seedRadialPotential hα hL hκ hg).of_le (by simp)) contDiffAt_snd.fst
  have hslope : seedSlope (acousticInteriorCartesianFirst b g₀ (0, z.2)) = 1 := by
    have hD := (hgb.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp ((0 : ℝ), z.2)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), z.2)))
    simp only [seedSlope, acousticInteriorCartesianFirst,
      show fderiv ℝ g₀ (0, z.2) = _ from hD.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', map_zero, add_zero]
  have hspace : seedSpacelike (acousticInteriorCartesianFirst b g₀ (0, z.2)) ≠ 0 := by
    have h := (seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hg₀.contDiffAt.differentiableAt (x := ((0 : ℝ), z.2)) (by simp))).symm ▸ hgap z.2
    exact (hα.trans_le h).ne'
  have hmain := (seedInputs_cartesian_residual_eq (δ := 0) (a := 0) (κ := κ₀) (y := y) (U := U)
    (g := g₀) b hα hL hαL hκ hb hU hg₀.contDiffAt
    (Eventually.of_forall fun q ↦ seedRadialPotential_match hα hge q.2.1 (sphereNormalize q.2.2))
    (Or.inl (by
      rw [hx, hslope]
      exact ⟨one_ne_zero, hspace⟩))).2.2
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial y
  obtain ⟨hw, hres⟩ := acousticOuterResidual_zero_of_eventuallyEq_radial (G := U) (y := y) hα hα₁ hL
    hκ hb hg hge hode EventuallyEq.rfl e
  have hrhs : scaledAcousticGraphRhs α L 0 U 0 κ₀ y = 0 := by
    rw [← scaledAcousticGraphJet_scaledRhs_eq he hU (sub_pos.mpr hb).ne'
      (show _ ≠ 0 from (hw.trans_ne one_ne_zero))]
    change (acousticOuterJet (acousticOuterFirst _) (acousticOuterSecond _)).scaledRhs _ _ _ _ = 0
      at hres
    rwa [acousticOuterJet_split] at hres
  rw [hx, hrhs, mul_zero, acousticInteriorResidual, mul_zero, zero_mul, add_zero] at hmain
  simp only [seedInputsBallSource, zero_mul, add_zero]
  rw [hmain, neg_zero, zero_div]

end Radial

section Damping

/-- Lemma 3.1: the coefficient of the damping in the physical prescription. -/
@[expose] def seedEstBallDamping (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (f h : Slow → ℝ) (z : Slow) : ℝ :=
  seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1
    (acousticInteriorCartesianFirst b (fun q : ST ↦ hyperboloidReferenceHeight g q.2) (0, z.2))
    (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2))
    (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω h z.1) (0, z.2))

/-- Lemma 3.2: the coefficient of the damping in the outer prescription. -/
@[expose] def seedEstOuterDamping (α L K ε : ℝ) (Ω : Angles) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (f h : Slow → ℝ) (z : Slow) : ℝ :=
  let κ := seedInputsHeight α L z.2
  let first := fun G : Chart → ℝ ↦ acousticOuterFirst
    (scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ (sphereNormalize z.2) e)
  (ε / 2) * seedChirpCoefficient (outerSeedChirp α L) (ε / 2) 1 1
    (κ, first (seedShellBase K ε Ω Gb P z.1)) (0, first (seedInputsNullField α L ε Ω f z.1))
      (0, first (seedInputsNullField α L ε Ω h z.1))

/-- The part of the physical source proportional to the damping. -/
@[expose] def seedEstBallChirp (α ε : ℝ) (g : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (z : Slow) : ℝ :=
  seedChirpSource (interiorSeedChirp α) 1 (1 / (α * ε / 2))
    (acousticInteriorCartesianFirst b (fun q : ST ↦ hyperboloidReferenceHeight g q.2) (0, z.2))

/-- The part of the outer source proportional to the damping. -/
@[expose] def seedEstOuterChirp (α L K ε : ℝ) (Ω : Angles) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) : ℝ :=
  seedChirpSource (outerSeedChirp α L) 1 1 (seedInputsHeight α L z.2,
    acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedShellBase K ε Ω Gb P z.1) 0 (seedInputsHeight α L z.2) (sphereNormalize z.2) e))

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1: the residual slots from one formula for each part of the solver. The undamped trial
operator and the damping operator are the blended prescriptions. The undamped source is the
normalized outer residual of the approximation times a cutoff `χ` equal to one above the height
`low`. No physical part of this source appears, since the radial background is exact. The damping
source (`chirp`) is the blended first-order term. -/
@[expose] def seedCoreResidualSlots_of_parts {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) {L₁ L₂ : ℝ}
    (jet : V →ₗ[ℝ] SeedJoinedSlots E μ) (rd : M →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    {α L K ε low : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (Ω : Angles) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x)
    (hgap : ∀ x, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    (P : Cover → ℝ) (m : Measure Slow) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (proj : Q →L[ℝ] Lp ℝ 2 m) (scale χ : Slow → ℝ) (hscale : ∀ z, 0 < scale z)
    (hχ : ∀ z ∈ seedInputsRegion α L low, χ z = 1)
    (frame : Slow → OrthonormalBasis (Fin 3) ℝ Space)
    (hframe : ∀ z, frame z 0 = (sphereNormalize z.2 : Space))
    (hundamped : ∀ v ∈ f.ball, ∀ w : V, ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj ((f.frozen + f.trial v) (jet w)) z =
        seedCoreBlend α L K z * seedInputsBallTrial α ε 0 Ω g b
            (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z +
          (1 - seedCoreBlend α L K z) * scale z *
            seedInputsOuterTrial α L K ε 0 Ω (seedRadialPotential α L g) P (frame z)
              (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z)
    (hdamping : ∀ v ∈ f.ball, ∀ w : V, ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj (f.damping v (jet w)) z =
        seedCoreBlend α L K z * seedEstBallDamping α ε Ω g b
            (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z +
          (1 - seedCoreBlend α L K z) * scale z *
            seedEstOuterDamping α L K ε Ω (seedRadialPotential α L g) P (frame z)
              (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z)
    (hsource : ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj (f.inject f.source) z = χ z * (scale z *
        seedInputsOuterSource α L K ε 0 Ω (seedRadialPotential α L g) P (frame z) z))
    (hchirp : ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj (f.inject f.chirp) z = seedCoreBlend α L K z * seedEstBallChirp α ε g b z +
        (1 - seedCoreBlend α L K z) * scale z *
          seedEstOuterChirp α L K ε Ω (seedRadialPotential α L g) P (frame z) z) :
    SeedCoreResidualSlots f jet rd α L K ε low Ω g P (fun _ : Unit ↦ Slow) (fun _ ↦ m) :=
  seedCoreResidualSlots_of_blend f jet rd hK Ω g P m b proj scale hscale frame hframe
    (by
      intro δ v hv w
      have h : f.operator δ v (jet w) =
          (f.frozen + f.trial v) (jet w) + δ • f.damping v (jet w) := rfl
      rw [h, map_add, map_smul]
      filter_upwards [hundamped v hv w, hdamping v hv w,
        Lp.coeFn_add (proj ((f.frozen + f.trial v) (jet w))) (δ • proj (f.damping v (jet w))),
        Lp.coeFn_smul δ (proj (f.damping v (jet w)))] with z h1 h2 h3 h4 hz
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1 hz, h2 hz, smul_eq_mul]
      simp only [seedInputsBallTrial, seedInputsOuterTrial, seedEstBallDamping,
        seedEstOuterDamping, zero_mul, add_zero]
      ring)
    (by
      intro δ
      rw [map_add, map_smul, map_add, map_smul]
      filter_upwards [hsource, hchirp,
        Lp.coeFn_add (proj (f.inject f.source)) (δ • proj (f.inject f.chirp)),
        Lp.coeFn_smul δ (proj (f.inject f.chirp))] with z h1 h2 h3 h4 hz
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1 hz, h2 hz, smul_eq_mul, hχ z hz, one_mul]
      have hball := seedInputsBallSource_zero_eq_zero (ε := ε) hα hα₁ hL hαL hg hge hode hgap b
        (z := z) hz.1
      have houter : seedCoreBlend α L K z *
          seedInputsOuterSource α L K ε 0 Ω (seedRadialPotential α L g) P (frame z) z = 0 := by
        by_cases h0 : seedCoreBlend α L K z = 0
        · rw [h0, zero_mul]
        · have hκ := le_height_of_seedCoreBlend_ne_zero hK h0
          rw [seedInputsOuterSource_zero_eq_zero hα hα₁ hL hK hg hge hode (frame z) hz.1
            (by linarith only [hK, hκ]), mul_zero]
      have hb : seedInputsBallSource α ε δ g b z =
          seedInputsBallSource α ε 0 g b z + δ * seedEstBallChirp α ε g b z := by
        simp only [seedInputsBallSource, seedEstBallChirp, zero_mul, add_zero]
      have ho : seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P (frame z) z =
          seedInputsOuterSource α L K ε 0 Ω (seedRadialPotential α L g) P (frame z) z +
            δ * seedEstOuterChirp α L K ε Ω (seedRadialPotential α L g) P (frame z) z := by
        simp only [seedInputsOuterSource, seedEstOuterChirp, zero_mul, add_zero]
      rw [hb, ho, hball]
      linear_combination scale z * houter)

end Damping

end NLW
