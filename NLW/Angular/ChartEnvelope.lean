module

public import NLW.Angular.FrameSupport
public import NLW.Angular.FrameBounds
public import NLW.Angular.PhysicalEnvelope

import Mathlib.Tactic.Linarith

/-! # Plane extensions of physical packet envelopes

Packet separation gives an open zero collar around the cutoff circle,
so differentiating the extension costs no cutoff factors.
The hypotheses on the ambient envelope match those supplied for the envelope
by `exists_physical_angular_envelope`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

/-- The ambient envelope pulled back inside radius 3D and extended by zero on the plane. -/
@[expose] noncomputable def frameChartEnvelope (p : UnitSphere) (J D : ℝ)
    (f : Space → ℝ) (y : ℝ × ℝ) : ℝ :=
  if frameChartPlanarNorm y < 3 * D then f (frameChart p J y) else 0

/-- The extension agrees with the pullback throughout the open cutoff disk. -/
theorem frameChartEnvelope_of_lt {p : UnitSphere} {J D : ℝ} {f : Space → ℝ}
    {y : ℝ × ℝ} (hy : frameChartPlanarNorm y < 3 * D) :
    frameChartEnvelope p J D f y = f (frameChart p J y) := ite_eq_left hy

/-- The extension is zero on and beyond the cutoff circle. -/
theorem frameChartEnvelope_eq_zero_of_cutoff_le {p : UnitSphere} {J D : ℝ}
    {f : Space → ℝ} {y : ℝ × ℝ} (hy : 3 * D ≤ frameChartPlanarNorm y) :
    frameChartEnvelope p J D f y = 0 := ite_eq_right hy.not_gt

/-- A unit-interval ambient envelope gives a unit-interval planar extension. -/
theorem frameChartEnvelope_mem_Icc (p : UnitSphere) (J D : ℝ) {f : Space → ℝ}
    (hf : ∀ x, f x ∈ Icc 0 1) (y : ℝ × ℝ) :
    frameChartEnvelope p J D f y ∈ Icc 0 1 := by
  by_cases hy : frameChartPlanarNorm y < 3 * D
  · rw [frameChartEnvelope_of_lt hy]
    exact hf _
  · rw [frameChartEnvelope_eq_zero_of_cutoff_le (le_of_not_gt hy)]
    exact ⟨le_rfl, zero_le_one⟩

private theorem continuous_frameChartPlanarNorm : Continuous frameChartPlanarNorm := by
  have heq (y : ℝ × ℝ) :
      frameChartPlanarNorm y = Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
    rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [show frameChartPlanarNorm = (fun y : ℝ × ℝ => Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) from
    funext heq]
  exact Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private theorem frameChartEnvelope_eventuallyEq_pullback {p : UnitSphere} {J D : ℝ}
    {f : Space → ℝ} {y : ℝ × ℝ} (hy : frameChartPlanarNorm y < 3 * D) :
    frameChartEnvelope p J D f =ᶠ[𝓝 y] f ∘ frameChart p J := by
  filter_upwards [(isOpen_lt continuous_frameChartPlanarNorm continuous_const).eventually_mem
    (show y ∈ {z | frameChartPlanarNorm z < 3 * D} from hy)] with z hz
  exact frameChartEnvelope_of_lt hz

section Packets

variable {J D d : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
  {f : Space → ℝ} {i : Fin n}

private theorem packet_index_eq_of_mem_frameChartSupport
    (hJ : 0 < J) (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    {x : PhysicalSphere J} (hx : x ∈ frameChartSupport (p i) J (4 * D))
    {j : Fin n} {q : UnitSphere} (hq : q ∈ S j)
    (hxq : x ∈ closedBall (sphereDilation hJ q) (d / 10)) : i = j := by
  by_contra hij
  have hnear := mem_ball.mp (frameChartSupport_subset_ball hJ hD
    (by linarith only [hD, hDJ]) (p i) hx)
  have hpacket := mem_ball.mp (hgeom.closedBall_envelope_subset hJ hdD hq hxq)
  have htri := dist_triangle (sphereDilation hJ (p i)) x (sphereDilation hJ (p j))
  rw [dist_comm (sphereDilation hJ (p i)) x] at htri
  linarith only [hnear, hpacket, htri, hgeom.physical_outer_separated hJ hij, hD]

/-- A point in a closed packet envelope ball projects inside radius 11D/10,
and the chart lift of that projection is the original point. -/
theorem AngularPacketGeometry.frameChart_envelope_projection
    (hJ : 0 < J) (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    {q : UnitSphere} (hq : q ∈ S i) {x : PhysicalSphere J}
    (hx : x ∈ closedBall (sphereDilation hJ q) (d / 10)) :
    frameChartPlanarNorm (frameProjection (p i) x) < 11 * D / 10 ∧
      frameChart (p i) J (frameProjection (p i) x) = (x : Space) := by
  have hnear := mem_ball.mp (hgeom.closedBall_envelope_subset hJ hdD hq hx)
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ (p i) x
    (hnear.trans_le (by linarith only [hD, hDJ]))
  have hlift := frameChart_frameProjection hhem
  refine ⟨(frameChart_planarNorm_le_chord (p i) J (frameProjection (p i) x)).trans_lt ?_, hlift⟩
  rw [hlift]
  exact hnear

/-- On its own closed packet envelope balls, the extension recovers the ambient envelope. -/
theorem AngularPacketGeometry.frameChartEnvelope_projection_eq
    (hJ : 0 < J) (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    {q : UnitSphere} (hq : q ∈ S i) {x : PhysicalSphere J}
    (hx : x ∈ closedBall (sphereDilation hJ q) (d / 10)) :
    frameChartEnvelope (p i) J D f (frameProjection (p i) x) = f (x : Space) := by
  obtain ⟨hradius, hlift⟩ := hgeom.frameChart_envelope_projection hJ hD hdD hDJ hq hx
  rw [frameChartEnvelope_of_lt (hradius.trans_le (by linarith only [hD])), hlift]

/-- On the facing hemisphere, the projected extension vanishes off the chart's
own open packet envelope balls. -/
theorem AngularPacketGeometry.frameChartEnvelope_projection_eq_zero
    (hJ : 0 < J) (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    (hfar : ∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0)
    {x : PhysicalSphere J} (hx : (x : Space) ∈ frameChartHemisphere (p i) J)
    (hxi : ∀ q ∈ S i, d / 10 ≤ dist x (sphereDilation hJ q)) :
    frameChartEnvelope (p i) J D f (frameProjection (p i) x) = 0 := by
  by_cases hr : frameChartPlanarNorm (frameProjection (p i) x) < 3 * D
  · rw [frameChartEnvelope_of_lt hr, frameChart_frameProjection hx]
    apply hfar
    intro j q hq
    change d / 10 ≤ dist x (sphereDilation hJ q)
    by_contra! hclose
    have hxs : x ∈ frameChartSupport (p i) J (4 * D) :=
      ⟨hx, hr.le.trans (by linarith only [hD])⟩
    have hij := packet_index_eq_of_mem_frameChartSupport hJ hD hdD hDJ hgeom hxs
      hq (mem_closedBall.mpr hclose.le)
    subst j
    exact hclose.not_ge (hxi q hq)
  · exact frameChartEnvelope_eq_zero_of_cutoff_le (le_of_not_gt hr)

/-- The plane envelope is zero on and beyond radius 11D/10. -/
theorem AngularPacketGeometry.frameChartEnvelope_eq_zero_of_le
    (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    (hfar : ∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0)
    {y : ℝ × ℝ} (hy : 11 * D / 10 ≤ frameChartPlanarNorm y) :
    frameChartEnvelope (p i) J D f y = 0 := by
  by_cases hr : frameChartPlanarNorm y < 3 * D
  · have hJ : 0 < J := by linarith only [hD, hDJ]
    have hdisk : y ∈ frameChartDisk J := hr.trans_le (by linarith only [hD, hDJ])
    have hhem := frameChart_mem_hemisphere (p i) hdisk
    let x : PhysicalSphere J := ⟨frameChart (p i) J y, mem_sphere_zero_iff_norm.mpr hhem.1⟩
    have hproj : frameProjection (p i) x = y := frameProjection_frameChart (p i) J y
    rw [← hproj]
    refine hgeom.frameChartEnvelope_projection_eq_zero hJ hD hdD hDJ hfar hhem ?_
    intro q hq
    by_contra! hclose
    have hsmall := (hgeom.frameChart_envelope_projection hJ hD hdD hDJ hq
      (mem_closedBall.mpr hclose.le)).1
    rw [hproj] at hsmall
    exact hsmall.not_ge hy
  · exact frameChartEnvelope_eq_zero_of_cutoff_le (le_of_not_gt hr)

private theorem AngularPacketGeometry.frameChartEnvelope_eventuallyEq_zero
    (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    (hfar : ∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0)
    {y : ℝ × ℝ} (hy : 11 * D / 10 < frameChartPlanarNorm y) :
    frameChartEnvelope (p i) J D f =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_frameChartPlanarNorm).eventually_mem
    (show y ∈ {z | 11 * D / 10 < frameChartPlanarNorm z} from hy)] with z hz
  exact hgeom.frameChartEnvelope_eq_zero_of_le hD hdD hDJ hfar (le_of_lt hz)

/-- The topological support lies strictly inside the radius-2D disk. -/
theorem AngularPacketGeometry.tsupport_frameChartEnvelope_subset
    (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    (hfar : ∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0) :
    tsupport (frameChartEnvelope (p i) J D f) ⊆ frameChartDisk (2 * D) := by
  have hs : tsupport (frameChartEnvelope (p i) J D f) ⊆
      {y | frameChartPlanarNorm y ≤ 11 * D / 10} :=
    closure_minimal (fun y hy => le_of_not_gt fun h =>
      hy (hgeom.frameChartEnvelope_eq_zero_of_le hD hdD hDJ hfar h.le))
      (isClosed_le continuous_frameChartPlanarNorm continuous_const)
  refine hs.trans fun y hy => ?_
  change frameChartPlanarNorm y < 2 * D
  exact lt_of_le_of_lt hy (by linarith only [hD])

/-- The zero collar makes the planar extension globally smooth. -/
theorem AngularPacketGeometry.contDiff_frameChartEnvelope
    (hD : 0 < D) (hdD : d ≤ D) (hDJ : 120 * D ≤ J)
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) (hf : ContDiff ℝ ∞ f)
    (hfar : ∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0) :
    ContDiff ℝ ∞ (frameChartEnvelope (p i) J D f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : frameChartPlanarNorm y < 3 * D
  · have hinner : y ∈ frameChartDisk J := hy.trans_le (by linarith only [hD, hDJ])
    exact (hf.contDiffAt.comp y (contDiffAt_frameChart (p i) hinner)).congr_of_eventuallyEq
      (frameChartEnvelope_eventuallyEq_pullback hy)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (hgeom.frameChartEnvelope_eventuallyEq_zero hD hdD hDJ hfar
        (lt_of_lt_of_le (by linarith only [hD]) (le_of_not_gt hy)))

end Packets

/-- Global planar jets have the same powers of the scale d as the ambient jets.
The new constants depend only on the ambient constants and the derivative order. -/
theorem exists_frameChartEnvelope_jet_bounds (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ {J D d : ℝ}, 0 < d → d ≤ D → 120 * D ≤ J →
      ∀ {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) (d / J) p S →
        ∀ {f : Space → ℝ}, ContDiff ℝ ∞ f →
        (∀ x, (∀ j, ∀ q ∈ S j, d / 10 ≤ dist x (J • (q : Space))) → f x = 0) →
        (∀ (m : ℕ) (x : Space), ‖iteratedFDeriv ℝ m f x‖ ≤ B m * (d⁻¹) ^ m) →
        ∀ (i : Fin n) (m : ℕ) (y : ℝ × ℝ),
          ‖iteratedFDeriv ℝ m (frameChartEnvelope (p i) J D f) y‖ ≤ C m * (d⁻¹) ^ m := by
  obtain ⟨C, hC, hjet⟩ := exists_frameChart_jet_bounds (F := ℝ) B hB
  refine ⟨C, hC, ?_⟩
  intro J D d hd hdD hDJ n p S hgeom f hf hfar hamb i m y
  have hD := hd.trans_le hdD
  by_cases hy : frameChartPlanarNorm y < 3 * D
  · rw [((frameChartEnvelope_eventuallyEq_pullback hy).iteratedFDeriv ℝ m).eq_of_nhds]
    exact hjet (p i) hd (by linarith only [hdD, hD, hDJ]) hf (fun k x _ => hamb k x) m y
      (hy.le.trans (by linarith only [hD, hDJ]))
  · have heq := hgeom.frameChartEnvelope_eventuallyEq_zero (i := i) hD hdD hDJ hfar
      (lt_of_lt_of_le (by linarith only [hD]) (le_of_not_gt hy))
    rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
    have hzero : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => (0 : ℝ)) y = 0 := by
      cases m with
      | zero =>
        apply ContinuousMultilinearMap.ext
        intro v
        rw [iteratedFDeriv_zero_apply]
        rfl
      | succ m => rw [iteratedFDeriv_succ_const]; rfl
    rw [hzero, norm_zero]
    exact mul_nonneg (hC m) (pow_nonneg (inv_nonneg.mpr hd.le) _)

end NLW
