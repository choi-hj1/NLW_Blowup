module

public import NLW.Angular.InwardPacketExteriorSign
import all NLW.Angular.InwardPacketExteriorSign
import all NLW.Angular.InwardSphereExterior
import NLW.Angular.FrameSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distance from the envelopes for points away from the packets

Sections 3.3 and 4.1. A point of the sphere of radius `J` whose distance from every packet center is
at least `d / 10 + 3` has, in every packet chart, planar distance more than two from the support of
the envelope. The displacement of the characteristics of (4.5) is at most two, so that they do not
reach the support.
-/

public section

open Metric Set Filter
open scoped Topology

namespace NLW

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The chart position `y` has planar distance more than two from the support of an envelope. -/
@[expose] def OuterExactQuietAt (lam : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : Prop :=
  ∀ x ∈ tsupport lam, 2 < frameChartPlanarNorm (y - x)

/-- A point at distance `d / 10 + ρ` from all packets has distance at least `ρ` from all points
over the support of an envelope. -/
private theorem le_dist_frameChart (P : InwardPacketData N Λ aStar J D d) (v : UnitSphere) {ρ : ℝ}
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + ρ) / J ≤ dist v q)
    (k : Fin P.count) {x : ℝ × ℝ} (hx : x ∈ tsupport (P.envelope k)) :
    ρ ≤ dist (J • (v : Space)) (frameChart (P.centers k) J x) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  apply closure_minimal (s := Function.support (P.envelope k)) (t := {x |
    ρ ≤ dist (J • (v : Space)) (frameChart (P.centers k) J x)}) ?_
    (isClosed_le continuous_const (continuous_const.dist (continuous_packet_frameChart _ _))) hx
  intro y hy
  have hyK : y ∈ tsupport (P.envelope k) := subset_closure hy
  have hyJ : frameChartPlanarNorm y ≤ J :=
    (P.envelope_disk k hyK).le.trans (by linarith only [hD, P.chart_inside])
  let h := frameChart (P.centers k) J y
  let w : UnitSphere := ⟨J⁻¹ • h, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), norm_frameChart _ hyJ,
      inv_mul_cancel₀ hJ.ne'])⟩
  have hw : J • (w : Space) = h := by
    change J • (J⁻¹ • h) = h
    rw [smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  have hwk : dist w (P.centers k) ≤ 3 * D / J := by
    have he := dist_sphereDilation hJ w (P.centers k)
    change dist (J • (w : Space)) (J • (P.centers k : Space)) = _ at he
    rw [hw] at he
    apply (le_div_iff₀ hJ).mpr
    rw [mul_comm, ← he]
    exact (P.envelope_inside_taper k y hyK).le
  change ρ ≤ dist (J • (v : Space)) h
  by_contra! hnear
  have hvw : J * dist v w < ρ := by
    have he := dist_sphereDilation hJ v w
    change dist (J • (v : Space)) (J • (w : Space)) = _ at he
    rw [hw] at he
    rwa [← he]
  have hwfar (i : Fin P.count) (q : UnitSphere) (hq : q ∈ P.packets i) :
      (d / J) / 10 ≤ dist w q := by
    have hvq := (div_le_iff₀ hJ).mp (hfar i q hq)
    have htri := mul_le_mul_of_nonneg_left (dist_triangle v w q) hJ.le
    have hl : d / 10 ≤ J * dist w q := by
      rw [mul_comm] at hvq
      rw [mul_add] at htri
      linarith only [htri, hvq, hvw]
    rw [show (d / J) / 10 = (d / 10) / J by ring]
    exact (div_le_iff₀ hJ).mpr (by rwa [mul_comm])
  apply (Function.mem_support.mp hy)
  simpa only [hw, h, frameProjection_frameChart] using (P.outside_packets w hwfar).2 k hwk

/-- The chord between a point over the `5D` disk and a point over the `2D` disk is controlled by their
planar distance. -/
private theorem norm_frameChart_sub_sq_le (p : UnitSphere) (hD : 0 < D) (hJ : 6 * D ≤ J) {y x : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 5 * D) (hx : frameChartPlanarNorm x ≤ 2 * D) :
    ‖frameChart p J y - frameChart p J x‖ ^ 2 ≤ 113 / 64 * frameChartPlanarNorm (y - x) ^ 2 := by
  let Y := projectionChartHeight J !₂[y.1, y.2]
  let X := projectionChartHeight J !₂[x.1, x.2]
  let u := frameChartPlanarNorm y
  let v := frameChartPlanarNorm x
  let w := frameChartPlanarNorm (y - x)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hsY : u ^ 2 + Y ^ 2 = J ^ 2 :=
    projection_chart_sphere_identity (hy.trans (by linarith only [hD, hJ]))
  have hsX : v ^ 2 + X ^ 2 = J ^ 2 :=
    projection_chart_sphere_identity (hx.trans (by linarith only [hD, hJ]))
  have hJ2 := pow_le_pow_left₀ (show 0 ≤ 6 * D by positivity) hJ 2
  have hYu : 3 * D ≤ Y := by
    by_contra! h
    nlinarith only [hsY, hJ2, pow_le_pow_left₀ hu hy 2,
      pow_le_pow_left₀ hY h.le 2, sq_pos_of_pos hD]
  have hXv : 5 * D ≤ X := by
    by_contra! h
    nlinarith only [hsX, hJ2, pow_le_pow_left₀ hv hx 2,
      pow_le_pow_left₀ hX h.le 2, sq_pos_of_pos hD]
  have hd : |u - v| ≤ w := by
    have he : (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) - !₂[x.1, x.2] =
        !₂[(y - x).1, (y - x).2] := by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    simpa only [u, v, w, he] using
      abs_norm_sub_norm_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) !₂[x.1, x.2]
  have hdiff : |Y - X| ≤ (7 / 8 : ℝ) * w := by
    have he : (Y - X) * (Y + X) = -(u - v) * (u + v) := by
      nlinarith only [hsY, hsX]
    have he' : |Y - X| * (Y + X) = |u - v| * (u + v) := by
      simpa only [abs_mul, abs_neg, abs_of_nonneg (add_nonneg hY hX),
        abs_of_nonneg (add_nonneg hu hv)] using congrArg abs he
    have hl : 8 * D * |Y - X| ≤ w * (7 * D) := calc
      _ ≤ |Y - X| * (Y + X) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith only [hYu, hXv]) (abs_nonneg _)
      _ = _ := he'
      _ ≤ _ := mul_le_mul hd (by linarith only [hy, hx]) (add_nonneg hu hv) hw
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left h (show 0 < 8 * D by positivity)
    nlinarith only [hl, hmul]
  have hs := norm_frameChart_sub_sq p J y x
  change _ = w ^ 2 + (Y - X) ^ 2 at hs
  have habs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs] at habs
  change _ ≤ 113 / 64 * w ^ 2
  rw [hs]
  linarith only [habs]

/-- Points of the sphere at distance at least `d / 10 + 3` from all packet centers have planar distance
more than two from the support of the envelope, in every packet chart on its `5D` disk. -/
theorem outerExactQuietAt_of_far (P : InwardPacketData N Λ aStar J D d) (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 3) / J ≤ dist v q) (k : Fin P.count) {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 5 * D) (hv : frameChart (P.centers k) J y = J • (v : Space)) :
    OuterExactQuietAt (P.envelope k) y := by
  intro x hx
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  have h₁ := le_dist_frameChart P v hfar k hx
  have h₂ := norm_frameChart_sub_sq_le (P.centers k) hD P.chart_inside.le hy (P.envelope_disk k hx).le
  rw [← hv, dist_eq_norm] at h₁
  by_contra! h
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h₁ 2
  linarith only [h₂, h₃, h₄]

private theorem planarNorm_neg (w : ℝ × ℝ) : frameChartPlanarNorm (-w) = frameChartPlanarNorm w := by
  have he : (!₂[(-w).1, (-w).2] : EuclideanSpace ℝ (Fin 2)) = -!₂[w.1, w.2] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  change ‖(!₂[(-w).1, (-w).2] : EuclideanSpace ℝ (Fin 2))‖ = _
  rw [he, norm_neg]

/-- A translation by at most two units does not reach the support. -/
theorem OuterExactQuietAt.sub_notMem {lam : ℝ × ℝ → ℝ} {y w : ℝ × ℝ} (h : OuterExactQuietAt lam y)
    (hw : frameChartPlanarNorm w ≤ 2) : y - w ∉ tsupport lam := fun hx ↦ by
  have h₁ := h _ hx
  rw [sub_sub_cancel] at h₁
  exact absurd hw (not_le.mpr h₁)

/-- The points at distance at most two from a compact set form a closed set. -/
private theorem isClosed_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed {y : ℝ × ℝ | ∃ x ∈ K, frameChartPlanarNorm (y - x) ≤ 2} := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hy
  choose x hx hux using hu
  obtain ⟨a, ha, φ, hφ, hxa⟩ := hK.tendsto_subseq hx
  have h₁ : Tendsto (fun n ↦ u (φ n) - x (φ n)) atTop (𝓝 (y - a)) :=
    (hlim.comp hφ.tendsto_atTop).sub hxa
  exact ⟨a, ha, le_of_tendsto ((continuous_packet_planarNorm.tendsto _).comp h₁)
    (Eventually.of_forall fun n ↦ hux (φ n))⟩

/-- The condition is open. -/
theorem isOpen_outerExactQuietAt {lam : ℝ × ℝ → ℝ} (hc : HasCompactSupport lam) :
    IsOpen {y | OuterExactQuietAt lam y} := by
  have he : {y | OuterExactQuietAt lam y} =
      {y : ℝ × ℝ | ∃ x ∈ tsupport lam, frameChartPlanarNorm (y - x) ≤ 2}ᶜ := by
    refine Set.ext fun y ↦ ⟨fun h ⟨x, hx, hle⟩ ↦ absurd hle (not_le.mpr (h x hx)), fun h x hx ↦ ?_⟩
    by_contra! hle
    exact h ⟨x, hx, hle⟩
  rw [he]
  exact (isClosed_near hc.isCompact).isOpen_compl

/-- The distance in the maximum norm from the support is at least one. -/
theorem OuterExactQuietAt.one_le_infDist {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : OuterExactQuietAt lam y)
    (hne : (tsupport lam).Nonempty) : 1 ≤ infDist y (tsupport lam) := by
  refine (le_infDist hne).mpr fun x hx ↦ ?_
  rw [dist_eq_norm]
  linarith only [h x hx, frameChartPlanarNorm_le_two_mul_norm (y - x)]

/-- The support of an envelope is nonempty. -/
theorem InwardPacketData.outerExactQuiet_tsupport_nonempty (P : InwardPacketData N Λ aStar J D d)
    (hd : 0 < d) (hdD : d ≤ D) (k : Fin P.count) : (tsupport (P.envelope k)).Nonempty := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  obtain ⟨q, hq⟩ := P.packets_nonempty hd hdD k
  have he := (P.envelope_on_core k q hq q (by rw [dist_self]; positivity)).2
  exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩

end NLW
