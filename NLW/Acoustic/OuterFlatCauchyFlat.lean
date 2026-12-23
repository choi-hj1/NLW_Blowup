module

public import NLW.Acoustic.OuterChartDataExact

import all NLW.Acoustic.OuterChartDataLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # From the difference system to the flat equation

Section 4.4, (4.19): at a point where the unknowns are the differences of the velocities and of the
scaled gradients on the graph, the system says that the potential solves the flat equation there,
given the profile residual of `G^out` and `d_B ≠ 0`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

private theorem dir_congr_near {f g : OuterChartPoint → ℝ} {z : OuterChartPoint} (h : f =ᶠ[𝓝 z] g)
    (v : OuterChartPoint) : inwardTraceDirectional v f z = inwardTraceDirectional v g z := by
  unfold inwardTraceDirectional
  rw [h.fderiv_eq]

/-- Section 4.4, (4.19), the converse direction. The lower-order term `L` of the flat equation
enters its residual linearly; so the residual of `G` is removed by a change of `L`, and the two
equations for the difference are compared. -/
theorem flatResidual_eq_zero_of_solves (hε : ε ≠ 0) (hO : O.Smooth) (hU : ∀ z, O.speed F ε z ≠ 0)
    {L : ℝ} {G Gout : OuterChartPoint → ℝ} {W : Set OuterChartPoint} (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (hGout : ContDiffOn ℝ ∞ Gout W) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (hUw : ∀ z, O.speed F ε z + w z ≠ 0)
    {Ω : Set OuterChartPoint} (hΩ : IsOpen Ω) (hmem : ∀ z ∈ Ω, O.graphPoint ε z ∈ W)
    (htrace : ∀ z ∈ Ω, radialVelocity Gout (O.graphPoint ε z) = O.speed F ε z)
    (hw : ∀ z ∈ Ω, w z = O.graphDifference ε (radialVelocity G) (radialVelocity Gout) z)
    (hp : ∀ z ∈ Ω, ∀ v, p v z = outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε)
    {z : OuterChartPoint} (hz : z ∈ Ω) (hd : O.d ε z ≠ 0)
    (hout : flatResidual F ε L Gout (O.graphPoint ε z) = ε ^ 2 * O.e z)
    (hsol : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {z}) :
    flatResidual F ε L G (O.graphPoint ε z) = 0 := by
  set ρ := flatResidual F ε L G (O.graphPoint ε z)
  have hshift (H : OuterChartPoint → ℝ) (q : OuterChartPoint) :
      flatResidual F ε (L - ρ / 2) H q = flatResidual F ε L H q - ρ := by
    unfold flatResidual flatGraphResidual
    ring
  obtain ⟨g, hg, e⟩ := outerChart_exists_germ hW hG (hmem z hz)
  obtain ⟨g', hg', e'⟩ := outerChart_exists_germ hW hGout (hmem z hz)
  -- The profile whose residual is that of the shifted equation.
  let O' : OuterProfile := { O with e := fun q ↦ O.e q - ρ / ε ^ 2 }
  have hO' : O'.Smooth := ⟨hO.Q, hO.r, hO.e.sub contDiff_const⟩
  have hw' : w =ᶠ[𝓝 z] O.graphDifference ε (radialVelocity g) (radialVelocity g') := by
    filter_upwards [hΩ.mem_nhds hz, difference_germ hO.1 (radialVelocity_germ e)
      (radialVelocity_germ e')] with q hq hq'
    rw [hw q hq, hq']
  have hp' (v) : p v =ᶠ[𝓝 z] fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε := by
    filter_upwards [hΩ.mem_nhds hz, dir_germ' (difference_germ hO.1 e e') (0, F.Y ε v)]
      with q hq hq'
    rw [hp q hq v]
    exact congrArg (· / ε) hq'.symm
  have hs' : radialVelocity g' (O.graphPoint ε z) = O.speed F ε z :=
    (radialVelocity_germ e').eq_of_nhds.trans (htrace z hz)
  have hs : radialVelocity g (O.graphPoint ε z) = O.speed F ε z + w z := by
    rw [hw'.eq_of_nhds, graphDifference, hs', add_sub_cancel]
  have hflat : flatResidual F ε (L - ρ / 2) g (O.graphPoint ε z) = 0 := by
    rw [hshift, flatResidual_germ e L]
    exact sub_self _
  have h := point_speed hε hO hg hg' (F := F) (L := L - ρ / 2) (z := z) (by rw [hs]; exact hUw z)
    (by rw [hs']; exact hU z) hflat
  rw [hshift, (flatResidual_germ e' L).trans hout, hs, hs'] at h
  have d₁ (v) : outerDir v w z = _ := dir_congr_near hw' (0, v)
  have d₂ : outerChartTime w z = _ := dir_congr_near hw' _
  have d₃ (v) : outerDir (F.Y ε v) (p v) z = _ := dir_congr_near (hp' v) (0, F.Y ε v)
  have hsol' : (O'.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {z} := by
    refine solves_of_difference (V := fun z ↦ fderiv ℝ (radialVelocity g')
      (O.graphPoint ε z) (1, 0)) hε hO' hU hUw (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq v ↦ ?_
    · obtain rfl := mem_singleton_iff.mp hq
      have hc := (contDiff_graphPoint (ε := ε) hO.1).continuous.continuousAt (x := q)
      have ht : (fun q ↦ radialVelocity g' (O.graphPoint ε q)) =ᶠ[𝓝 q] O.speed F ε := by
        filter_upwards [hc.eventually (radialVelocity_germ e'), hΩ.mem_nhds hz] with x hx hx'
        rw [hx, htrace x hx']
      exact point_velocity hO hg' ht
    · obtain rfl := mem_singleton_iff.mp hq
      have hR : -O.d ε q * (ε ^ 2 * (O.e q - ρ / ε ^ 2)) = -O.d ε q * (ε ^ 2 * O.e q - ρ) := by
        field_simp
      change _ = -O.d ε q * (ε ^ 2 * (O.e q - ρ / ε ^ 2))
      rw [hR, ← h]
      change outgoingTimeCoeff ε (O.height ε q) (O.speed F ε q + w q) (outerDir F.D (O.height ε) q)
        (outerDir (F.Y ε 0) (O.height ε) q, outerDir (F.Y ε 1) (O.height ε) q) *
          outerChartTime w q + _ + _ + _ = _
      rw [d₁, d₁, d₁, d₂, d₃, d₃, ← hw'.eq_of_nhds]
      rfl
    · obtain rfl := mem_singleton_iff.mp hq
      have h₁ := hsol.gradient q rfl v
      have e₁ : ∑ j, outerCoeff (F.Y ε v) j * outerChartSpace j
          (fun x ↦ (O.system F ε w p).d x * (O.system F ε w p).w x) q =
          outerDir (F.Y ε v) (fun x ↦ O.d ε x * w x) q := (outerDir_eq_sum _ _ q).symm
      rw [e₁] at h₁
      change outerChartTime (p v) q = -(outerDir (F.Y ε v) (fun x ↦ O.d ε x * w x) q) / (2 * ε)
      change outerChartTime (p v) q + _ = 0 at h₁
      linear_combination h₁
  have k₁ := hsol.velocity z rfl
  have k₂ := hsol'.velocity z rfl
  have k₃ : (O.system F ε w p).f z = (O'.system F ε w p).f z := k₁.symm.trans k₂
  change -(ε ^ 2 * (O.d ε z * O.e z)) = -(ε ^ 2 * (O.d ε z * (O.e z - ρ / ε ^ 2))) at k₃
  have k₄ : O.d ε z * ρ = 0 := by
    have k₅ : ε ^ 2 * (O.d ε z * (ρ / ε ^ 2)) = O.d ε z * ρ := by field_simp
    linear_combination -k₃ - k₅
  exact (mul_eq_zero.mp k₄).resolve_left hd

end OuterProfile

end NLW
