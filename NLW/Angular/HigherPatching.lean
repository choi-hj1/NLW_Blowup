module

public import NLW.Angular.FrameSupport
public import NLW.Angular.HigherHeatSource
public import NLW.Angular.PacketBump
public import NLW.Angular.Packets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Patching the higher inward heat source

The purely slow products are formed globally. Only the change in the joint
logarithmic coefficient caused by the oscillatory profiles is tapered. The
core identity uses separation of each core from the other tapers.
-/

public section

open Filter Metric Set
open scoped BigOperators ContDiff Topology

namespace NLW

open SlowProfile

variable {a : ℝ}

/-- The change in the chart's joint heat source due to the oscillatory
potentials, keeping the slow and radial potentials fixed. -/
@[expose] noncomputable def inwardOscillatoryHeatSource (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) (z : profileDomain a) : ℂ :=
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j ↦ zeroMode (H j) (hH j)
  inwardJointHeatSource i (profileVelocity D F H₀ Gb) (profileVelocity D 0 H₀ Gb) z

/-- The global slow source plus the finite sum of tapered chart differences.
The spatial carrier can be the sphere itself or its ambient space. -/
@[expose] noncomputable def globalInwardHeatSource {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    (i : ℕ) (t : Ici a) (y : Y) : ℂ :=
  inwardSlowHeatSource a c ℓ H i t y +
    ∑ k, (taper k y : ℂ) *
      inwardOscillatoryHeatSource P d Λ c ℓ (F k) (K k) (hK k) i
        ⟨(t, project k y), t.property, mem_univ _⟩

/-- Where every taper vanishes, the source is entirely the global scalar term. -/
theorem global_inward_heat_source_eq_slow_of_tapers_eq_zero {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    (i : ℕ) (t : Ici a) (y : Y) (hzero : ∀ k, taper k y = 0) :
    globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y =
      inwardSlowHeatSource a c ℓ H i t y := by
  simp only [globalInwardHeatSource, hzero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    add_zero]

private theorem inward_slow_heat_source_congr_time {X Y : Type*}
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (K : ℕ → ℝ × X → ℂ)
    (i : ℕ) (t : Ici a) (x : X) (y : Y)
    (h : ∀ j < i - 2, EqOn (fun u ↦ K j (u, x)) (fun u ↦ H j (u, y)) (Ici a)) :
    inwardSlowHeatSource a c ℓ K i t x = inwardSlowHeatSource a c ℓ H i t y := by
  unfold inwardSlowHeatSource
  congr 1
  have hvel (u : ℝ) (hu : u ∈ Ici a) :
      truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ K j u x) =
        truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H j u y) := by
    funext j
    by_cases hj : j < i
    · rw [truncateProfile, ite_eq_left hj, truncateProfile, ite_eq_left hj]
      unfold inwardScalarSlowVelocity
      by_cases hj₂ : 2 ≤ j
      · rw [ite_eq_left hj₂, ite_eq_left hj₂]
        have heq := h (j - 2) (by omega)
        rw [derivWithin_congr heq (heq hu)]
      · rw [ite_eq_right hj₂, ite_eq_right hj₂]
    · simp only [truncateProfile, ite_eq_right hj]
  exact derivWithin_congr (fun u hu ↦ by rw [hvel u hu]) (by rw [hvel t t.property])

/-- The global source equals the source of the radially subtracted joint
residual on a core where its own taper is one and all others vanish. Only the
earlier scalar coefficients need coincide with the chart restrictions along
the time slice through that point. -/
theorem global_inward_heat_source_eq_on_core {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    (i : ℕ) (t : Ici a) (k : ι) (y : Y)
    (hone : taper k y = 1) (hzero : ∀ l ≠ k, taper l y = 0)
    (hrestrict : ∀ j < i - 2,
      EqOn (fun u ↦ K k j (u, project k y)) (fun u ↦ H j (u, y)) (Ici a)) :
    let z : profileDomain a := ⟨(t, project k y), t.property, mem_univ _⟩
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let H₀ := fun j ↦ zeroMode (K k j) (hK k j)
    globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y =
      inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb) (profileVelocity D 0 0 Gb) z := by
  dsimp only
  rw [globalInwardHeatSource, inward_joint_heat_source_eq_slow_add_oscillatory]
  rw [← inward_slow_heat_source_congr_time c ℓ H (K k) i t _ y hrestrict]
  congr 1
  have hvanish (l : ι) (hl : l ≠ k) : (taper l y : ℂ) *
      inwardOscillatoryHeatSource P d Λ c ℓ (F l) (K l) (hK l) i
        ⟨(t, project l y), t.property, mem_univ _⟩ = 0 := by
    rw [hzero l hl, Complex.ofReal_zero, zero_mul]
  rw [Fintype.sum_eq_single k hvanish, hone, Complex.ofReal_one, one_mul,
    inwardOscillatoryHeatSource]

/-- The radial chord taper for a packet chart on the unit sphere. -/
@[expose] noncomputable def inwardPacketTaper (p : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (y : UnitSphere) : ℝ :=
  radialCutoff hr hrR ((y : Space) - (p : Space))

/-- A packet taper is one on its closed core. -/
theorem inward_packet_taper_eq_one (p : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {y : UnitSphere} (hy : dist y p ≤ r) :
    inwardPacketTaper p hr hrR y = 1 := by
  apply radialCutoff_eq_one
  exact (dist_eq_norm (y : Space) (p : Space)) ▸ hy

/-- A packet taper is zero from its outer radius onward. -/
theorem inward_packet_taper_eq_zero (p : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {y : UnitSphere} (hy : R ≤ dist y p) :
    inwardPacketTaper p hr hrR y = 0 := by
  apply radialCutoff_eq_zero
  exact (dist_eq_norm (y : Space) (p : Space)) ▸ hy

/-- Core agreement for radial chord tapers whose outer radius plus core radius
is at most the center separation. This condition allows the outer balls to
intersect away from the cores. -/
theorem global_inward_heat_source_eq_on_packet_core {ι : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × UnitSphere → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → UnitSphere → ℝ × ℝ) (p : ι → UnitSphere)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    (i : ℕ) (t : Ici a) (k : ι) {y : UnitSphere} (hy : dist y (p k) ≤ r)
    (hrestrict : ∀ j < i - 2,
      EqOn (fun u ↦ K k j (u, project k y)) (fun u ↦ H j (u, y)) (Ici a)) :
    let z : profileDomain a := ⟨(t, project k y), t.property, mem_univ _⟩
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let H₀ := fun j ↦ zeroMode (K k j) (hK k j)
    globalInwardHeatSource P d Λ c ℓ H F K hK project
        (fun l ↦ inwardPacketTaper (p l) hr hrR) i t y =
      inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb) (profileVelocity D 0 0 Gb) z := by
  apply global_inward_heat_source_eq_on_core P d Λ c ℓ H F K hK project _
    i t k y (inward_packet_taper_eq_one (p k) hr hrR hy) _ hrestrict
  intro l hl
  apply inward_packet_taper_eq_zero
  have hdist := dist_triangle (p k) y (p l)
  rw [dist_comm (p k) y] at hdist
  linarith only [hsep hl.symm, hdist, hy]

private theorem contDiff_planarCoordinates :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))) := by
  let equiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  refine equiv.contDiff.comp (contDiff_pi.mpr ?_)
  intro j
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd

/-- The Euclidean planar bump used to extend the slow chart potentials. -/
@[expose] noncomputable def inwardPlanarBump {B C : ℝ} (hB : 0 < B) (hBC : B < C) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨B, C, hB, hBC⟩

/-- The restriction of an ambient scalar potential to a projection chart,
cut off smoothly between planar radii `B` and `C`. The ambient potential is
expressed in unit-sphere coordinates. -/
@[expose] noncomputable def inwardChartSlowPotential (p : UnitSphere) (J : ℝ)
    {B C : ℝ} (hB : 0 < B) (hBC : B < C) (H : ℝ × Space → ℂ) (z : ProfilePoint) : ℂ :=
  (inwardPlanarBump hB hBC !₂[z.2.1, z.2.2] : ℂ) *
    H (z.1, J⁻¹ • frameChart p J z.2)

/-- The planar cutoff preserves joint smoothness on the closed time slab
when its support lies inside the projection disk. -/
theorem contDiffOn_inwardChartSlowPotential (p : UnitSphere) {J B C : ℝ}
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) {H : ℝ × Space → ℂ}
    (hH : ContDiffOn ℝ ∞ H (Ici a ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (inwardChartSlowPotential p J hB hBC H) (profileDomain a) := by
  intro z hz
  let b := inwardPlanarBump hB hBC
  have hb : ContDiff ℝ ∞ (fun w : ProfilePoint ↦ b !₂[w.2.1, w.2.2]) :=
    b.contDiff.comp (contDiff_planarCoordinates.comp contDiff_snd)
  by_cases h : z.2 ∈ frameChartDisk J
  · have hspace : ContDiffAt ℝ ∞ (fun w : ProfilePoint ↦ J⁻¹ • frameChart p J w.2) z :=
      ((contDiffAt_frameChart p h).comp z contDiff_snd.contDiffAt).const_smul _
    have hmap : MapsTo (fun w : ProfilePoint ↦ (w.1, J⁻¹ • frameChart p J w.2))
        (profileDomain a) (Ici a ×ˢ (univ : Set Space)) :=
      fun _ hw ↦ ⟨hw.1, mem_univ _⟩
    have hcomp := (hH _ (hmap hz)).comp z
      (contDiff_fst.contDiffAt.prodMk hspace).contDiffWithinAt hmap
    unfold inwardChartSlowPotential
    exact (Complex.ofRealCLM.contDiff.comp hb).contDiffWithinAt.mul hcomp
  · have hzC : C < frameChartPlanarNorm z.2 := hCJ.trans_le (le_of_not_gt h)
    have hnorm : Continuous (fun w : ProfilePoint ↦ frameChartPlanarNorm w.2) :=
      (contDiff_planarCoordinates.continuous.comp continuous_snd).norm
    have hz0 (w : ProfilePoint) (hw : C < frameChartPlanarNorm w.2) :
        inwardChartSlowPotential p J hB hBC H w = 0 := by
      have hbw : b !₂[w.2.1, w.2.2] = 0 := b.zero_of_le_dist (by
        simpa only [dist_zero_right, b, inwardPlanarBump] using hw.le)
      rw [inwardChartSlowPotential, show inwardPlanarBump hB hBC !₂[w.2.1, w.2.2] = 0 from hbw,
        Complex.ofReal_zero, zero_mul]
    apply (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const hnorm).mem_nhds hzC)] with w hw
      exact hz0 w hw
    · exact hz0 z hzC

/-- The cutoff chart potential recovers the ambient potential at the projected
point of the sphere whenever the physical chord lies within its inner radius. -/
theorem inward_chart_slow_potential_eq (p y : UnitSphere) {J B C : ℝ}
    (hJ : 0 < J) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (H : ℝ × Space → ℂ) (t : ℝ) (hy : J * dist y p ≤ B) :
    inwardChartSlowPotential p J hB hBC H (t, frameProjection p (J • (y : Space))) =
      H (t, y) := by
  have hdist : dist (sphereDilation hJ y) (sphereDilation hJ p) ≤ B := by
    rw [dist_sphereDilation hJ]
    exact hy
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    (hdist.trans_lt (hBC.trans hCJ))
  have hlift : frameChart p J (frameProjection p (J • (y : Space))) = J • (y : Space) :=
    frameChart_frameProjection hhem
  have hnorm := frameChart_planarNorm_le_chord p J (frameProjection p (J • (y : Space)))
  rw [hlift, ← dist_eq_norm] at hnorm
  have hplanar := hnorm.trans hdist
  have hb : inwardPlanarBump hB hBC !₂[(frameProjection p (J • (y : Space))).1,
      (frameProjection p (J • (y : Space))).2] = 1 :=
    (inwardPlanarBump hB hBC).one_of_mem_closedBall (by
      simpa only [mem_closedBall, dist_zero_right, inwardPlanarBump] using hplanar)
  rw [inwardChartSlowPotential, hb, Complex.ofReal_one, one_mul, hlift, smul_smul,
    inv_mul_cancel₀ hJ.ne', one_smul]

/-- For the usual closed chord cores of radius `3D/J`, the paper packet geometry keeps every other
radius-`4D/J` taper off the core. -/
theorem AngularPacketGeometry.inward_packet_taper_separated {n : ℕ} {δ r : ℝ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry δ r p S) (hδ : 0 ≤ δ) :
    Pairwise fun k l ↦ 3 * δ + 4 * δ ≤ dist (p k) (p l) := by
  intro k l hkl
  linarith only [hgeom.outer_separated hkl, hδ]

/-- With actual smooth cut-off chart restrictions of the global scalar
potentials, the spherical source recovers the joint residual source at the
projected point of every closed packet core. -/
theorem global_inward_heat_source_eq_on_projected_packet_core {ι : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    {J r R B C : ℝ} (hJ : 0 < J) (hr : 0 < r) (hrR : r < R)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (hrB : J * r ≤ B)
    (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    (i : ℕ) (t : Ici a) (k : ι) {y : UnitSphere} (hy : dist y (p k) ≤ r) :
    let project := fun l (x : UnitSphere) ↦ frameProjection (p l) (J • (x : Space))
    let K := fun l j ↦ inwardChartSlowPotential (p l) J hB hBC (H j)
    let hK := fun l j ↦ contDiffOn_inwardChartSlowPotential (p l) hB hBC hCJ (hH j)
    let z : profileDomain a := ⟨(t, project k y), t.property, mem_univ _⟩
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let H₀ := fun j ↦ zeroMode (K k j) (hK k j)
    globalInwardHeatSource P d Λ c ℓ (fun j (w : ℝ × UnitSphere) ↦ H j (w.1, w.2)) F K hK project
        (fun l ↦ inwardPacketTaper (p l) hr hrR) i t y =
      inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb) (profileVelocity D 0 0 Gb) z := by
  intro project K hK z D Gb H₀
  apply global_inward_heat_source_eq_on_packet_core P d Λ c ℓ _ F K hK project p
    hr hrR hsep i t k hy
  intro j _ u _
  exact inward_chart_slow_potential_eq (p k) y hJ hB hBC hCJ (H j) u
    ((mul_le_mul_of_nonneg_left hy hJ.le).trans hrB)

end NLW
