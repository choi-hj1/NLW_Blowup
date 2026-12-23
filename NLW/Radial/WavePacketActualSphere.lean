module

public import NLW.Radial.WavePacketActualLaplace
public import NLW.Angular.ChartDilation

import NLW.Angular.PolarCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pullback of a sphere field to a density chart

Lemma 5.5, step 4 of the proof. A smooth field on the radial line times the sphere of radius `R` is
written in the orthogonal projection chart at `p`, with the square root of the area density and a
cutoff. Assume `1 ≤ d` and `12 d ≤ R`. At points within `5d` of the axis of the chart near which the
cutoff is one, the chart operator `wavePacketLaplacian R d` (the flat square `wavePacketK` plus the
metric correction), applied to the pullback, is the square root of the area density times the
negative Laplacian of the sphere. So it is the half-density conjugate of that Laplacian there;
`wavePacketK` alone is flat.
-/

public section

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The unit direction over the transverse coordinates of `v` in the chart at `p`. -/
@[expose] noncomputable def wavePacketDirection (p : UnitSphere) (R : ℝ) (v : Space) : Space :=
  R⁻¹ • frameChart p R (v 1, v 2)

/-- The half density, that is, the square root of the area density: the
reciprocal of `chartInvHalfDensity`. -/
@[expose] noncomputable def wavePacketHalfDensity (R : ℝ) (v : Space) : ℝ :=
  (chartInvHalfDensity R (wavePacketAngular v))⁻¹

/-- The pullback of a field on the line times the sphere to the chart at `p`, cut off by `c`. -/
@[expose] noncomputable def wavePacketPullback (p : UnitSphere) (R : ℝ) (c : Space → ℝ)
    (Φ : ℝ × Space → ℝ) (v : Space) : ℝ :=
  c v * (wavePacketHalfDensity R v * Φ (v 0, wavePacketDirection p R v))

theorem wavePacketAngular_eq (v : Space) : wavePacketAngular v = !₂[v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

variable {p : UnitSphere} {R : ℝ}

theorem mem_frameChartDisk_iff {v : Space} :
    ((v 1, v 2) : ℝ × ℝ) ∈ frameChartDisk R ↔ ‖wavePacketAngular v‖ < R := by
  rw [wavePacketAngular_eq]
  rfl

theorem isOpen_wavePacketDisk (R : ℝ) : IsOpen {v : Space | ‖wavePacketAngular v‖ < R} :=
  isOpen_lt wavePacketAngular.continuous.norm continuous_const

private theorem contDiff_pair : ContDiff ℝ ∞ fun v : Space => ((v 1, v 2) : ℝ × ℝ) :=
  (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.prodMk
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff

theorem contDiffAt_wavePacketDirection {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    ContDiffAt ℝ ∞ (wavePacketDirection p R) v := by
  have h := (contDiffAt_frameChart (n := ∞) p (mem_frameChartDisk_iff.2 hv)).comp v
    contDiff_pair.contDiffAt
  exact h.const_smul R⁻¹

theorem chartHeightFactor_pos_of_lt {z : Plane} (hz : ‖z‖ < R) : 0 < chartHeightFactor R z := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  rw [chartHeightFactor, sub_pos, inv_mul_lt_iff₀ (pow_pos hR 2), mul_one]
  exact pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero

theorem chartInvHalfDensity_pos {z : Plane} (hz : ‖z‖ < R) : 0 < chartInvHalfDensity R z :=
  Real.rpow_pos_of_pos (chartHeightFactor_pos_of_lt hz) _

theorem contDiffAt_chartInvHalfDensity' {z : Plane} (hz : ‖z‖ < R) :
    ContDiffAt ℝ ∞ (chartInvHalfDensity R) z := by
  have h : ContDiff ℝ ∞ (chartHeightFactor R) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact h.contDiffAt.rpow_const_of_ne (chartHeightFactor_pos_of_lt hz).ne'

theorem contDiffAt_wavePacketHalfDensity {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    ContDiffAt ℝ ∞ (wavePacketHalfDensity R) v :=
  ((contDiffAt_chartInvHalfDensity' hv).comp v wavePacketAngular.contDiff.contDiffAt).inv
    (chartInvHalfDensity_pos hv).ne'

/-- The direction is a unit vector over the disk. -/
theorem norm_wavePacketDirection {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    ‖wavePacketDirection p R v‖ = 1 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hv
  rw [wavePacketDirection, norm_smul, norm_frameChart p (le_of_lt (mem_frameChartDisk_iff.2 hv)),
    Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_cancel₀ hR.ne']

theorem coe_frameChartDirection {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    (frameChartDirection p R (v 1, v 2) : Space) = wavePacketDirection p R v := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hv
  rw [wavePacketDirection, ← smul_frameChartDirection hR p (mem_frameChartDisk_iff.2 hv),
    inv_smul_smul₀ hR.ne']

/-- Joint smoothness of the pullback, for a field with parameters in a normed space. -/
theorem contDiff_wavePacketPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hs : ∀ v ∈ tsupport c, ‖wavePacketAngular v‖ < R)
    {Φ : E × (ℝ × Space) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ fun q : E × Space => wavePacketPullback p R c (fun z => Φ (q.1, z)) q.2 := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : ‖wavePacketAngular q.2‖ < R
  · have h₀ : ContDiffAt ℝ ∞ (fun q : E × Space => q.2) q := contDiffAt_snd
    have hx : ContDiffAt ℝ ∞ (fun q : E × Space => q.2 0) q :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q h₀
    have hd : ContDiffAt ℝ ∞ (fun q : E × Space => wavePacketDirection p R q.2) q :=
      (contDiffAt_wavePacketDirection hq).comp q h₀
    have hw : ContDiffAt ℝ ∞ (fun q : E × Space => wavePacketHalfDensity R q.2) q :=
      (contDiffAt_wavePacketHalfDensity hq).comp q h₀
    exact (hc.contDiffAt.comp q h₀).mul
      (hw.mul (hΦ.contDiffAt.comp q (contDiffAt_fst.prodMk (hx.prodMk hd))))
  · have hn : q.2 ∉ tsupport c := fun h => hq (hs _ h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_iff.2 (isClosed_tsupport c)).preimage
      (continuous_snd (X := E)) |>.mem_nhds hn] with r hr
    rw [wavePacketPullback, image_eq_zero_of_notMem_tsupport hr, zero_mul]

/-- The pullback of one field is smooth. -/
theorem contDiff_wavePacketPullback_slice {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hs : ∀ v ∈ tsupport c, ‖wavePacketAngular v‖ < R) {Φ : ℝ × Space → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (wavePacketPullback p R c Φ) := by
  have h := contDiff_wavePacketPullback (p := p) (E := ℝ) hc hs
    (Φ := fun q => Φ q.2) (hΦ.comp contDiff_snd)
  exact h.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

theorem hasCompactSupport_wavePacketPullback {c : Space → ℝ} (hc : HasCompactSupport c)
    (Φ : ℝ × Space → ℝ) : HasCompactSupport (wavePacketPullback p R c Φ) :=
  hc.mul_right

private theorem planeProjection_frame {v : Space} (hR : 0 < R) :
    planeProjectionEuclidean (sphereFrame p (R • wavePacketDirection p R v)) =
      wavePacketAngular v := by
  rw [wavePacketDirection, smul_inv_smul₀ hR.ne', frameChart, LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

private theorem slice_coordinates (v : Space) (z : Plane) :
    (v + wavePacketTransverse (z - wavePacketAngular v)) 0 = v 0 ∧
      wavePacketAngular (v + wavePacketTransverse (z - wavePacketAngular v)) = z := by
  have h (w : Plane) (k : Fin 3) : wavePacketTransverse w k =
      ∑ i : Fin 2, w i * (EuclideanSpace.basisFun (Fin 3) ℝ i.succ) k := by
    rw [wavePacketTransverse, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  constructor
  · rw [PiLp.add_apply, h, Fin.sum_univ_two]
    simp
  · ext i
    rw [wavePacketAngular_apply, PiLp.add_apply, h, Fin.sum_univ_two]
    fin_cases i <;> simp [wavePacketAngular_apply]

private theorem slice_pullback {c : Space → ℝ} (Φ : ℝ × Space → ℝ) (v : Space)
    {y : UnitSphere} (hR : 0 < R) (hy : 0 < sphereFrame p (y : Space) 2)
    (hc : c (v + wavePacketTransverse (planeProjectionEuclidean (sphereFrame p (R • (y : Space))) -
      wavePacketAngular v)) = 1) :
    chartInvHalfDensity R (planeProjectionEuclidean (sphereFrame p (R • (y : Space)))) *
      wavePacketSlice (wavePacketPullback p R c Φ) v
        (planeProjectionEuclidean (sphereFrame p (R • (y : Space)))) = Φ (v 0, y) := by
  let z := planeProjectionEuclidean (sphereFrame p (R • (y : Space)))
  let v' := v + wavePacketTransverse (z - wavePacketAngular v)
  obtain ⟨h₀, hz⟩ := slice_coordinates v z
  have hmem : R • (y : Space) ∈ frameChartHemisphere p R := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp y.property, mul_one]
    · rw [map_smul]
      exact mul_pos hR hy
  have hpair : ((v' 1, v' 2) : ℝ × ℝ) = frameProjection p (R • (y : Space)) :=
    Prod.ext (congrArg (fun w : Plane => w 0) hz) (congrArg (fun w : Plane => w 1) hz)
  have hdir : wavePacketDirection p R v' = y := by
    rw [wavePacketDirection, hpair, frameChart_frameProjection hmem, inv_smul_smul₀ hR.ne']
  have hlt : ‖z‖ < R := by
    rw [← hz]
    refine mem_frameChartDisk_iff.1 ?_
    change ((v' 1, v' 2) : ℝ × ℝ) ∈ _
    rw [hpair]
    exact frameProjection_mem_disk hmem
  change chartInvHalfDensity R z * (c v' * (wavePacketHalfDensity R v' *
    Φ (v' 0, wavePacketDirection p R v'))) = _
  rw [hdir, show v' 0 = v 0 from h₀, show c v' = 1 from hc, one_mul, wavePacketHalfDensity,
    show wavePacketAngular v' = z from hz, ← mul_assoc,
    mul_inv_cancel₀ (chartInvHalfDensity_pos hlt).ne', one_mul]

/-- Lemma 5.5, step 4 of the proof: the chart operator on the pullback of a field, at a point such
that the cutoff is identically one in a neighborhood of the point, is minus the Laplacian of the
sphere of radius `R`, times the square root of the area density, under the hypotheses of
`wavePacketLaplacian_pullback`. -/
theorem wavePacketLaplacian_pullback {d : ℝ} (hd : 1 ≤ d) (hdR : 12 * d ≤ R) {c : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ∀ v ∈ tsupport c, ‖wavePacketAngular v‖ < R)
    {Φ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {f : S}
    (hf : ∀ y, f y = (wavePacketPullback p R c Φ y : ℂ)) {v : Space} (hv : c =ᶠ[𝓝 v] 1)
    (hvd : ‖wavePacketAngular v‖ ≤ 5 * d) :
    wavePacketLaplacian R d f v = ((-(wavePacketHalfDensity R v *
      ((R ^ 2)⁻¹ * sphericalLaplaceAt (fun y => Φ (v 0, y)) (wavePacketDirection p R v))) : ℝ) : ℂ) := by
  have hR : 0 < R := by linarith only [hd, hdR]
  have hvR : ‖wavePacketAngular v‖ < R := by linarith only [hd, hdR, hvd]
  let φ := wavePacketPullback p R c Φ
  have hφ : ContDiff ℝ ∞ φ := contDiff_wavePacketPullback_slice hc hs hΦ
  let h := wavePacketSlice φ v
  have hh : ContDiff ℝ ∞ h := contDiff_wavePacketSlice hφ v
  let u := wavePacketDirection p R v
  let P := fun w : Space => planeProjectionEuclidean (sphereFrame p (R • w))
  have hPu : P u = wavePacketAngular v := planeProjection_frame hR
  have h₁ := spherical_chart_conjugation_eq_extended (sphereFrame p) (by linarith only [hd]) hdR u
    (by exact_mod_cast contDiff_infty.mp hh 2) (by
      change ‖P u‖ ≤ 5 * d
      rwa [hPu])
  let M := fun z : Plane => (∑ i : Fin 2, ∑ j : Fin 2,
      extendedChartMetricCoefficient R d (.second i j) z * iteratedFDeriv ℝ 2 h z
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ j]) +
    (∑ i : Fin 2, extendedChartMetricCoefficient R d (.first i) z *
      fderiv ℝ h z (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
    extendedChartMetricCoefficient R d .zeroth z * h z
  change (chartInvHalfDensity R (P u))⁻¹ * (-((R ^ 2)⁻¹ * sphericalLaplaceAt
    (fun w => chartInvHalfDensity R (P w) * h (P w)) u)) + Laplacian.laplacian h (P u) =
      M (P u) at h₁
  have hunit : ‖u‖ = 1 := norm_wavePacketDirection hvR
  let w₀ : UnitSphere := ⟨u, mem_sphere_zero_iff_norm.mpr hunit⟩
  have hPc : ContDiff ℝ ∞ P := planeProjectionEuclidean.contDiff.comp
    ((sphereFrame p).toContinuousLinearEquiv.contDiff.comp (contDiff_id.const_smul R))
  have hF : ContDiffAt ℝ ∞ (fun w => chartInvHalfDensity R (P w) * h (P w)) u :=
    ((contDiffAt_chartInvHalfDensity' (by rwa [hPu])).comp u hPc.contDiffAt).mul
      (hh.comp hPc).contDiffAt
  have hG : ContDiff ℝ ∞ fun y => Φ (v 0, y) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hgerm : (fun y : UnitSphere => chartInvHalfDensity R (P y) * h (P y)) =ᶠ[𝓝 w₀]
      fun y => Φ (v 0, y) := by
    have hcont : Continuous fun y : UnitSphere =>
        v + wavePacketTransverse (P y - wavePacketAngular v) :=
      continuous_const.add (wavePacketTransverse.continuous.comp
        ((hPc.continuous.comp continuous_subtypeVal).sub continuous_const))
    have hlim : Tendsto (fun y : UnitSphere =>
        v + wavePacketTransverse (P y - wavePacketAngular v)) (𝓝 w₀) (𝓝 v) := by
      have := hcont.tendsto w₀
      rwa [show P (w₀ : Space) = wavePacketAngular v from hPu, sub_self, map_zero, add_zero] at this
    have hpos : 0 < sphereFrame p (w₀ : Space) 2 := by
      have := (frameChart_mem_hemisphere p (mem_frameChartDisk_iff.2 hvR)).2
      change 0 < sphereFrame p (R⁻¹ • frameChart p R (v 1, v 2)) 2
      rw [map_smul]
      exact mul_pos (inv_pos.2 hR) this
    have hopen : ∀ᶠ y : UnitSphere in 𝓝 w₀, 0 < sphereFrame p (y : Space) 2 :=
      (isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
        ((sphereFrame p).continuous.comp continuous_subtypeVal))).mem_nhds hpos
    filter_upwards [hlim.eventually hv, hopen] with y hy₁ hy₂
    exact slice_pullback Φ v hR hy₂ hy₁
  have hG₂ : ContDiff ℝ 2 fun y => Φ (v 0, y) := by exact_mod_cast contDiff_infty.mp hG 2
  have hF₂ : ContDiffAt ℝ 2 (fun w => chartInvHalfDensity R (P w) * h (P w)) u := by
    exact_mod_cast contDiffAt_infty.mp hF 2
  have h₂ := sphericalLaplaceAt_congr (w := w₀) hF₂ hG₂.contDiffAt hgerm
  change sphericalLaplaceAt (fun w => chartInvHalfDensity R (P w) * h (P w)) u = _ at h₂
  rw [h₂, hPu] at h₁
  rw [wavePacketLaplacian_apply_real hd hdR hφ hf v, Complex.ofReal_inj]
  change -(Laplacian.laplacian h (wavePacketAngular v)) + M (wavePacketAngular v) = _
  rw [← h₁, wavePacketHalfDensity]
  ring

end NLW
