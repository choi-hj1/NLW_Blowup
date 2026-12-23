module

public import NLW.Acoustic.SeedSourceActualLayer
public import NLW.Acoustic.SeedSourceActualCompare
public import NLW.Acoustic.SeedSourceActualSlope
public import NLW.Acoustic.SeedTaperFar
import NLW.Acoustic.SeedSourceActualTail
import NLW.Acoustic.SeedTaperNear
import NLW.Acoustic.BaseFamilySeedEstSource
import NLW.Radial.WaveActualCoefficientShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The approximation in the coordinates of the slab

Proposition 3.9 and Section 6.1, for the actual histories. The approximation is the radial
background plus the correction `U + Q` with its radial taper, by an inward stage `U` and a layer
`Q`. On the unit sphere its graph along an orbit of the clock is the graph of the potential `G_b +
(1 - χ) U + Q` in the coordinates `(κ, J y, θ)`, up to a constant. This file contains this fact, the
bounds of the derivatives and of the velocity of the potential, and the scaled equation for the
radial background.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The nonradial correction `U + Q` of an approximation, by the inward stage and a layer `q`. -/
@[expose] def seedSourceSum (u : H.Index) (q : Cover → ℝ) : Cover → ℝ :=
  seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps + q

/-- The graph of the approximation along the orbit of the clock through `θ`: the radial background and
the correction with its radial taper, extended to be constant along the rays. -/
@[expose] def seedSourceShell (u : H.Index) (q : Cover → ℝ) (g : ℝ → ℝ) (θ : Angles) (x : Chart) : ℝ :=
  seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g x.2.1 +
    inwardRadialCutoff (x.2.1 / radialCut u.eps) * H.seedSourceSum u q
      ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, (sphereNormalize x.2.2 : Space))

/-- The potential in the coordinates `(κ, J y, θ)`: the tapered inward potential plus the layer. -/
@[expose] def seedSourceFull (u : H.Index) (q : Cover → ℝ) (w : InwardSpherePoint) : ℝ :=
  H.slabPotential u w + q (w.2.2, w.1, u.radius⁻¹ • w.2.1)

variable {H}

private theorem interior {u : H.Index} {z : InwardSpherePoint} (hz : u.start < z.1) :
    (Ici u.start ×ˢ univ : Set InwardSpherePoint) ∈ 𝓝 z :=
  mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hz) univ_mem) fun _ hw ↦ ⟨hw.1.le, hw.2⟩

/-- The derivatives through order two of a layer in the coordinates `(κ, J y, θ)` are at most `c ε²` for
`1 - ε^(1/8) < κ ≤ K`, if the layer has the bounds `WaveActualLayer` of order two with the constant `c`. -/
theorem seedSource_layer_jet {u : H.Index} {c : ℝ} {q : Cover → ℝ}
    (hq : WaveActualLayer 2 c u.eps (u.radius / u.eps) (radialCut u.eps) q) {κ : ℝ}
    (hκ : u.start < κ) (hκK : κ ≤ radialCut u.eps) (y : UnitSphere) (θ : Angles) :
    WaveActualJet 2 (fun w : InwardSpherePoint ↦ q (w.2.2, w.1, u.radius⁻¹ • w.2.1))
      (κ, u.radius • (y : Space), θ) (c * u.eps ^ 2) := by
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hi : 1 ≤ u.eps⁻¹ := (one_le_inv₀ hε).2 hε₁
  let T : InwardSpherePoint →L[ℝ] InwardSpherePoint :=
    (u.eps⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Space × Angles)).prod
      ((u.eps⁻¹ • (ContinuousLinearMap.fst ℝ Space Angles).comp
          (ContinuousLinearMap.snd ℝ ℝ (Space × Angles))).prod
        ((ContinuousLinearMap.snd ℝ Space Angles).comp (ContinuousLinearMap.snd ℝ ℝ (Space × Angles))))
  have hTa (w : InwardSpherePoint) : T w = (u.eps⁻¹ * w.1, u.eps⁻¹ • w.2.1, w.2.2) := rfl
  have hT : ‖T‖ ≤ u.eps⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hε).le fun w ↦ ?_
    have h₁ : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
    have h₂ : ‖w.2.1‖ ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
    have h₃ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
    rw [hTa]
    refine max_le ?_ (max_le ?_ (h₃.trans (le_mul_of_one_le_left (norm_nonneg w) hi)))
    · rw [norm_mul, Real.norm_of_nonneg (inv_pos.2 hε).le]
      exact mul_le_mul_of_nonneg_left h₁ (inv_pos.2 hε).le
    · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le]
      exact mul_le_mul_of_nonneg_left h₂ (inv_pos.2 hε).le
  let c₀ : InwardSpherePoint := (-u.eps⁻¹, 0, 0)
  let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
  have hx (w : InwardSpherePoint) : waveActualKappa u.eps (T w + c₀) = w.1 := by
    change 1 + u.eps * (u.eps⁻¹ * w.1 + -u.eps⁻¹) = w.1
    have := hε.ne'
    field_simp
    ring
  have hn : ‖(T z + c₀).2.1‖ = u.radius / u.eps := by
    change ‖u.eps⁻¹ • (u.radius • (y : Space)) + 0‖ = _
    rw [add_zero, norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 y.property, mul_one,
      Real.norm_of_nonneg hJ.le, Real.norm_of_nonneg (inv_pos.2 hε).le, inv_mul_eq_div]
  have h := (hq.jets (T z + c₀) hn (by rw [hx]; exact hκ) (by rw [hx]; exact hκK)).comp_affine hi hT
    (g := fun w : InwardSpherePoint ↦ q (w.2.2, w.1, u.radius⁻¹ • w.2.1)) (Eventually.of_forall
      fun w ↦ ?_)
  · refine h.mono (le_of_eq ?_)
    have := hε.ne'
    field_simp
  · refine congrArg q (Prod.ext (add_zero _).symm (Prod.ext (hx w).symm ?_))
    change u.radius⁻¹ • w.2.1 = (u.radius / u.eps)⁻¹ • (u.eps⁻¹ • w.2.1 + 0)
    rw [add_zero, smul_smul]
    congr 1
    have := hε.ne'
    field_simp

/-- The velocity of the inward potential for `κ ≤ K` is at least `ε / 2`. -/
private theorem slab_velocity {u : H.Index} {κ : ℝ} {y : UnitSphere} {θ : Angles} (hκ : u.start < κ)
    (hκK : κ ≤ radialCut u.eps) (h : 1 / (2 * κ) ≤ (H.stage u r).physicalVelocity (H.packet u)
      (incidentLabels hN hΛ) r u.eps (radialCut u.eps) (H.radialPotential u)
        (κ, u.radius • (y : Space), θ)) :
    u.eps / 2 ≤ 2 * fderiv ℝ (H.slabPotential u) (κ, u.radius • (y : Space), θ) (1, 0) := by
  have hε := u.eps_pos
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have h₁ : (H.stage u r).physicalVelocity (H.packet u) (incidentLabels hN hΛ) r u.eps
      (radialCut u.eps) (H.radialPotential u) (κ, u.radius • (y : Space), θ) =
        2 * fderiv ℝ (H.slabPotential u) (κ, u.radius • (y : Space), θ) (1, 0) := by
    change 2 * fderivWithin ℝ (H.slabPotential u) (Ici u.start ×ˢ univ) _ (1, 0) = _
    rw [fderivWithin_of_mem_nhds (interior hκ)]
  rw [← h₁]
  refine le_trans ?_ h
  have h₂ : radialCut u.eps ≤ u.eps⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε (H.scales u).eps_le_one (by norm_num)
  have h₃ : u.eps * κ ≤ 1 := by
    have h₄ := mul_le_mul_of_nonneg_left (hκK.trans h₂) hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h₄
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₃]

/-- If the velocity `2 ∂_κ V` is at least `v` at a point and the derivatives of `W` through order two are at most
`b` there, then the velocity of `V + W` is at least `v - 2 b`. -/
theorem seedSource_velocity_add {V W : InwardSpherePoint → ℝ} {z : InwardSpherePoint} {a b : ℝ}
    (hV : WaveActualJet 2 V z a) (hW : WaveActualJet 2 W z b) {v : ℝ} (hv : v ≤ 2 * fderiv ℝ V z (1, 0)) :
    v - 2 * b ≤ 2 * fderiv ℝ (fun w ↦ V w + W w) z (1, 0) := by
  have h₁ : fderiv ℝ (fun w ↦ V w + W w) z = fderiv ℝ V z + fderiv ℝ W z :=
    fderiv_fun_add (hV.contDiffAt.differentiableAt (by simp)) (hW.contDiffAt.differentiableAt (by simp))
  have h₂ : |fderiv ℝ W z (1, 0)| ≤ b := by
    have h₃ : ‖((1, 0) : InwardSpherePoint)‖ = 1 := by
      rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    have h₄ := (fderiv ℝ W z).le_opNorm (1, 0)
    rw [h₃, mul_one, Real.norm_eq_abs] at h₄
    exact h₄.trans hW.seedSource_fderiv_le.1
  have h₃ := (abs_le.1 h₂).1
  rw [h₁, add_apply]
  linarith only [hv, h₃]

variable (H)

/-- The correction `U + Q` is smooth near the points of the unit sphere with `κ > 1 - ε^(1/8)` at which the
layer is smooth. -/
theorem seedSourceSum_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) {u : H.Index} {q : Cover → ℝ}
    {θ : Angles} {κ : ℝ} {y : UnitSphere} (hκ : u.start < κ)
    (hq : ContDiffAt ℝ ∞ q (θ, κ, (y : Space))) :
    ContDiffAt ℝ ∞ (H.seedSourceSum u q) (θ, κ, (y : Space)) := by
  have h₁ : ContDiffAt ℝ ∞ (H.radialPotential u) κ :=
    (H.radialPotential_contDiffOn hℓ u).contDiffAt (Ici_mem_nhds hκ)
  have h₂ := (H.inward_contDiffAt hℓ u (q := (θ, κ, (y : Space))) hκ).sub
    (h₁.comp (f := fun x : Cover ↦ x.2.1) (θ, κ, (y : Space)) contDiffAt_snd.fst)
  refine (h₂.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).add hq
  exact (add_sub_cancel_left _ _).symm

theorem seedSourceShell_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) {u : H.Index} {q : Cover → ℝ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {θ : Angles} {κ : ℝ} {y : UnitSphere} (hκ : u.start < κ)
    (hq : ContDiffAt ℝ ∞ q (θ, κ, (y : Space))) :
    ContDiffAt ℝ 2 (H.seedSourceShell u q g θ) (0, κ, (y : Space)) := by
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hy : (y : Space) ≠ 0 :=
    norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 y.property).trans_ne one_ne_zero)
  have h₁ := (contDiffAt_seedRadialPotential (H.scales u).alpha_pos
    (mul_pos (pow_pos u.eps_pos 2) hℓ) hκ₀ hg).comp (f := fun x : Chart ↦ x.2.1)
      (0, κ, (y : Space)) contDiffAt_snd.fst
  have h₂ : ContDiffAt ℝ ∞ (fun x : Chart ↦ inwardRadialCutoff (x.2.1 / radialCut u.eps))
      (0, κ, (y : Space)) :=
    (contDiff_inwardRadialCutoff.comp (contDiff_snd.fst.div_const _)).contDiffAt
  have h₀ : ContDiffAt ℝ ∞ (fun x : Chart ↦ (sphereNormalize x.2.2 : Space)) (0, κ, (y : Space)) :=
    ContDiffAt.comp (g := fun x : Space ↦ (sphereNormalize x : Space)) (f := fun x : Chart ↦ x.2.2)
      (0, κ, (y : Space)) (contDiffAt_sphereNormalize hy) contDiffAt_snd.snd
  have h₃ : ContDiffAt ℝ ∞ (fun x : Chart ↦ (((x.1 / u.eps) • seedTaperRates N + θ, x.2.1,
      (sphereNormalize x.2.2 : Space)) : Cover)) (0, κ, (y : Space)) :=
    (((contDiffAt_fst.div_const _).smul contDiffAt_const).add contDiffAt_const).prodMk
      (contDiffAt_snd.fst.prodMk h₀)
  have h₄ : ((((0 : ℝ) / u.eps) • seedTaperRates N + θ, κ, (sphereNormalize (y : Space) : Space)) :
      Cover) = (θ, κ, (y : Space)) := by
    rw [zero_div, zero_smul, zero_add, sphereNormalize_coe]
  have h₅ := (h₄ ▸ H.seedSourceSum_contDiffAt hℓ hκ hq : ContDiffAt ℝ ∞ (H.seedSourceSum u q)
    (((0 : ℝ) / u.eps) • seedTaperRates N + θ, κ, (sphereNormalize (y : Space) : Space)))
  exact (h₁.add (h₂.mul (h₅.comp (0, κ, (y : Space)) h₃))).of_le (by simp)

/-- On the unit sphere the graph of the approximation is the one of the potential, up to a constant,
near points where the radial taper of the layer has no effect. -/
theorem seedSourceShell_eq {u : H.Index} {q : Cover → ℝ} {g : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : ∀ κ > 0, seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g κ =
      H.radialPotential u κ + c₀) {θ : Angles} {κ : ℝ} {y : UnitSphere} (hκ : 0 < κ)
    (hq : ∀ᶠ x : Cover in 𝓝 (θ, κ, (y : Space)),
      inwardRadialCutoff (x.2.1 / radialCut u.eps) * q x = q x) :
    ∀ᶠ x : Chart in 𝓝 (0, κ, (y : Space)), ‖x.2.2‖ = 1 → H.seedSourceShell u q g θ x =
      seedSourceGraph (seedTaperRates N) u.eps u.radius (H.seedSourceFull u q) θ x + c₀ := by
  have hJ : u.radius ≠ 0 := (H.scales u).radius_pos.ne'
  have hc : ContinuousAt (fun x : Chart ↦
      (((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, x.2.2) : Cover)) (0, κ, (y : Space)) := by
    fun_prop
  have h₀ : ((((0 : ℝ) / u.eps) • seedTaperRates N + θ, κ, (y : Space)) : Cover) =
      (θ, κ, (y : Space)) := by
    rw [zero_div, zero_smul, zero_add]
  rw [← h₀] at hq
  have hp : ContinuousAt (fun x : Chart ↦ x.2.1) (0, κ, (y : Space)) := by fun_prop
  filter_upwards [hc.eventually hq, hp.eventually (lt_mem_nhds hκ)] with x hx hx₀ hn
  have h₁ : (sphereNormalize x.2.2 : Space) = x.2.2 := by
    rw [coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.1 (hn.trans_ne one_ne_zero)), hn, inv_one,
      one_smul]
  let w : InwardSpherePoint := (x.2.1, u.radius • x.2.2, (x.1 / u.eps) • seedTaperRates N + θ)
  have h₂ : H.slabPotential u w = H.radialPotential u x.2.1 +
      inwardRadialCutoff (x.2.1 / radialCut u.eps) * (H.stage u r).physicalCorrection (H.packet u)
        (incidentLabels hN hΛ) r u.eps w := rfl
  have h₃ : H.seedSourceSum u q ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, x.2.2) =
      (H.stage u r).physicalCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps w +
        q ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, x.2.2) := rfl
  have h₄ : seedSourceGraph (seedTaperRates N) u.eps u.radius (H.seedSourceFull u q) θ x =
      H.slabPotential u w + q ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, x.2.2) := by
    change _ + q (_, _, u.radius⁻¹ • u.radius • x.2.2) = _
    rw [inv_smul_smul₀ hJ]
  rw [h₄, h₂, seedSourceShell, h₁, h₃, mul_add, hx, hc₀ _ hx₀]
  ring

/-- For small `ε` and `1 - ε^(1/8) < κ ≤ K` the derivatives through order two of the tapered inward potential in
the coordinates `(κ, J y, θ)` are at most `C ε^(-e)`, and its velocity is at least `ε/2`. -/
theorem exists_seedSource_slab_data (hℓ : 0 < seedTaperEll N Λ aStar) :
    ∃ C ≥ (0 : ℝ), ∃ e : ℕ, ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ (θ : Angles) (κ : ℝ)
      (y : UnitSphere), u.start < κ → κ ≤ radialCut u.eps →
        WaveActualJet 2 (H.slabPotential u) (κ, u.radius • (y : Space), θ) (C * u.eps⁻¹ ^ e) ∧
          u.eps / 2 ≤ 2 * fderiv ℝ (H.slabPotential u) (κ, u.radius • (y : Space), θ) (1, 0) := by
  obtain ⟨C, hC, e, η₁, hη₁, h₁⟩ := H.exists_slabPotential_jet_le hℓ 2
  obtain ⟨η₂, hη₂, h₂⟩ := H.exists_slabVelocity_bounds hℓ
  refine ⟨C, hC, e, min η₁ η₂, lt_min hη₁ hη₂, fun u hu θ κ y hκ hκK ↦ ?_⟩
  have hK : 0 < radialCut u.eps := radialCut_pos u.eps_pos
  have hκm : κ ∈ Icc u.start (2 * radialCut u.eps) := ⟨hκ.le, by linarith only [hκK, hK]⟩
  exact ⟨.of_seedSourceWithin (H.slabPotential_contDiffOn hℓ u) hκ fun k hk ↦
      h₁ u (hu.trans_le (min_le_left _ _)) k hk κ hκm y θ,
    slab_velocity hκ hκK (h₂ u (hu.trans_le (min_le_right _ _)) κ hκm y θ).1⟩

private theorem actual_slope (u : H.Index) : IsActualRadialSlope u.alpha (H.slope u) :=
  ⟨(H.slope_smooth u).1, (H.slope_smooth u).2.1, H.slope_ode u, H.slope_compare u⟩

/-- The radial background of Section 6.1, for any even smooth `g` whose derivative solves the radial
equation, is the one of the histories on `κ > 0`, up to a constant. -/
theorem exists_seedSource_background_const (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) :
    ∃ c₀ : ℝ, ∀ κ > 0, seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g κ =
      H.radialPotential u κ + c₀ := by
  have hα := (H.scales u).alpha_pos
  have hα₁ : u.alpha < 1 := (H.scales u).alpha_lt.trans (by norm_num)
  have h := (isActualRadialSlope_deriv hα hα₁ hg hge hode).seedSource_unique hα hα₁ (H.actual_slope u)
  obtain ⟨c₀, hc₀⟩ := exists_seedSource_radial_const (L := u.eps ^ 2 * seedTaperEll N Λ aStar) hα
    (mul_pos (pow_pos u.eps_pos 2) hℓ) hg
  rw [h] at hc₀
  exact ⟨c₀, hc₀⟩

/-- Section 6.1: the residual of the radial background in the scaled equation is zero at the points
with `κ > 0` and `α L κ < 1`. -/
theorem seedSource_radial_residual (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) {κ : ℝ} (hκ : 0 < κ)
    (hb : u.alpha * (u.eps ^ 2 * seedTaperEll N Λ aStar) * κ < 1) (y : UnitSphere)
    (b : OrthonormalBasis (Fin 3) ℝ Space) :
    (scaledAcousticGraphJet u.radius (fun x : Chart ↦ seedRadialPotential u.alpha
      (u.eps ^ 2 * seedTaperEll N Λ aStar) g x.2.1) 0 κ y b).scaledRhs u.alpha
        (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0 = 0 := by
  have h := (acousticOuterResidual_zero_of_eventuallyEq_radial (H.scales u).alpha_pos
    ((H.scales u).alpha_lt.trans (by norm_num)) (mul_pos (pow_pos u.eps_pos 2) hℓ) hκ hb hg hge hode
      (EventuallyEq.refl (𝓝 ((0, κ, (y : Space)) : Chart)) _) b).2
  rw [acousticOuterResidual, acousticOuterJet_split] at h
  exact h

end SeedTaperHistory

end NLW
