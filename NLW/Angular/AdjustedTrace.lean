module

public import NLW.Angular.TraceEquation
public import NLW.Angular.InverseWords
public import NLW.Angular.LowTrace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial trace of the corrected spherical heat inverse -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- The initial value of the inverse plus the homogeneous correction with
datum given by the trace discrepancy. -/
@[expose] noncomputable def angularHeatAdjustedTrace (J D₁ a : ℝ) (f : ℝ → Space → ℝ)
    (F Uₐ : Space → ℝ) (y : UnitSphere) : ℝ :=
  angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y +
    angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a
      (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) a y

private theorem sphereAngularDerivative_restrict_add_trace {r b a x : ℝ}
    {U G : Space → ℝ} (hU : ContDiff ℝ ∞ U) (hG : ContDiff ℝ ∞ G)
    (hb : 0 < b) (hx : a ≤ x) (i j : Fin 3) :
    sphereAngularDerivative i j
      (fun y : UnitSphere => U (y : Space) + angularHeatTraceAdjustment r b a G x y) =
      fun y : UnitSphere => angularDerivative i j U (y : Space) +
        angularHeatTraceAdjustment r b a (angularDerivative i j G) x y := by
  funext y
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false,
      angularDerivative, sub_self, map_zero, angularHeatTraceAdjustment,
      heatSourceMode, zonalIntegral, mul_zero, integral_zero, heatTraceMode, tsum_zero, add_zero]
  · rw [sphereAngularDerivative, dite_eq_left hij]
    have hzero : sphereMap (rotPlane i j hij 0) y = y :=
      Subtype.ext (rot_plane_zero_apply i j hij (y : Space))
    have h := (hasDerivAt_restrict_rotPlane hU i j hij y 0).add
      (hasDerivAt_angularHeatTraceAdjustment_rotPlane (r := r) hG hb hx i j hij y 0)
    simpa only [hzero, Pi.add_def] using h.deriv

/-- The intrinsic Laplacian of the sum of a smooth restriction and
a trace adjustment distributes over the sum. Both terms have actual
first and second derivatives along the rotation curves. -/
theorem sphereLaplacian_restrict_add_angularHeatTraceAdjustment {r b a x : ℝ}
    {U G : Space → ℝ} (hU : ContDiff ℝ ∞ U) (hG : ContDiff ℝ ∞ G)
    (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    sphereLaplacian
        (fun z : UnitSphere => U (z : Space) + angularHeatTraceAdjustment r b a G x z) y =
      sphericalLaplaceAt U (y : Space) +
        sphereLaplacian (angularHeatTraceAdjustment r b a G x) y := by
  have hsecond (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j
        (fun z : UnitSphere => U (z : Space) + angularHeatTraceAdjustment r b a G x z)) y =
        angularDerivative i j (angularDerivative i j U) (y : Space) +
          sphereAngularDerivative i j (sphereAngularDerivative i j
            (angularHeatTraceAdjustment r b a G x)) y := by
    rw [sphereAngularDerivative_restrict_add_trace hU hG hb hx i j,
      sphereAngularDerivative_restrict_add_trace (contDiff_angular_derivative hU i j)
        (contDiff_angular_derivative hG i j) hb hx i j,
      funext (sphereAngularDerivative_angularHeatTraceAdjustment hG hb hx i j),
      sphereAngularDerivative_angularHeatTraceAdjustment (contDiff_angular_derivative hG i j) hb hx i j]
  simp only [sphereLaplacian, hsecond, Finset.sum_add_distrib,
    ← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hU (mem_sphere_zero_iff_norm.mp y.property)]
  ring

/-- The adjusted initial trace is the target datum minus the finite low
cutoff applied to the discrepancy. The formula holds for any smooth
ambient extension of the inverse at the base time. -/
theorem inv_sq_mul_sphereLaplacian_angularHeatAdjustedTrace_initial
    {J D₁ a : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {L : ℕ}
    (hf : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ Uₐ) (hJ : 0 < J) (hD₁ : 0 < D₁)
    (hL : 2 ≤ (L : ℝ) * (D₁ / (2 * J)))
    (hext : ∀ z : UnitSphere, Uₐ (z : Space) =
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphereLaplacian (angularHeatAdjustedTrace J D₁ a f F Uₐ) y = F (y : Space) -
      zonalIntegral (zonalSum L (fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
        (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) (y : Space) := by
  let G (z : Space) := F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hG : ContDiff ℝ ∞ G :=
    hf.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hU))
  have htrace : angularHeatAdjustedTrace J D₁ a f F Uₐ =
      fun z : UnitSphere => Uₐ (z : Space) +
        angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a G a z := by
    funext z
    rw [angularHeatAdjustedTrace, hext z]
  rw [htrace, sphereLaplacian_restrict_add_angularHeatTraceAdjustment hU hG (by positivity) le_rfl,
    mul_add, inv_sq_mul_sphereLaplacian_angularHeatTraceAdjustment_initial hG hJ hD₁ hL y]
  dsimp only [G]
  ring

/-- The adjusted trace error inherits the low cutoff bound for each scaled
intrinsic angular word. The size bounds refer to the target datum, its
shorter word, and the corresponding word of the actual inverse. -/
theorem exists_scaledSphereWord_adjustedTrace_error_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D D₁ J r : ℝ}, 1 ≤ D → 120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {L : ℕ}, 1 ≤ L → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
          (L : ℝ) * (D₁ / (2 * J)) ≤ 3 →
        ∀ {a : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
          ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
          (∀ z : UnitSphere, Uₐ (z : Space) =
            angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
          ∀ (w : List (Fin 3 × Fin 3)) {M : ℝ},
            (∀ z : UnitSphere, |F (z : Space)| ≤ M) →
            (∀ z : UnitSphere, |scaledSphereWord J w.tail (fun y => F (y : Space)) z| ≤ M) →
            (∀ z : UnitSphere, |scaledSphereWord J w
              (angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a) z| ≤ M) →
            ∀ y : UnitSphere,
              |scaledSphereWord J w (fun z => F (z : Space) - (J ^ 2)⁻¹ *
                sphereLaplacian (angularHeatAdjustedTrace J D₁ a f F Uₐ) z) y| ≤
                C * M * (D / D₁ + (D₁ ^ 2)⁻¹) := by
  obtain ⟨C, hC, hbound⟩ := exists_low_trace_word_bound
  refine ⟨C, hC, ?_⟩
  intro D D₁ J r hD hD₁ hJ n hn p S hgeom L hL hlo hhi a f F Uₐ hF hU hext hmean w M hF₀ hFtail hUw y
  have hD₁pos : 0 < D₁ := by linarith
  have hJpos := hD₁pos.trans_le hJ
  let G (z : Space) := F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  let K := zonalSum L (fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l))
  have hEq : (fun z : UnitSphere => F (z : Space) - (J ^ 2)⁻¹ *
      sphereLaplacian (angularHeatAdjustedTrace J D₁ a f F Uₐ) z) =
      fun z : UnitSphere => zonalIntegral K G (z : Space) := by
    funext z
    rw [inv_sq_mul_sphereLaplacian_angularHeatAdjustedTrace_initial hF hU hJpos hD₁pos hlo hext z]
    simp only [sub_sub_cancel, K, G]
  have hK : ContDiff ℝ ∞ K :=
    ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_legendre _)
  have hG : ContDiff ℝ ∞ G :=
    hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hU))
  rw [hEq, scaledSphereWord_restrict J w (contDiff_zonalIntegral hK hG)]
  simp only [scaledSphereWord_restrict J w.tail hF] at hFtail
  rw [← funext hext, scaledSphereWord_restrict J w hU] at hUw
  exact hbound hD hD₁ hJ hn hgeom hL hlo hhi hF hU hmean w hF₀ hFtail hUw y

end NLW
