module

public import NLW.Angular.Tilt
import NLW.Angular.FrequencyBounds
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The frozen second-order graph tilt

The normalized graph tilt has an exact rational form whose reciprocal
denominator tends to one as the small parameter tends to zero.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- Exact normalized graph tilt for the frozen polynomial data of Section 3.3. -/
theorem graph_tilt_div_sq_eq {ε : ℝ} (Q c B1 q q1 u2 : ℝ) (g g1 : ℝ × ℝ)
    (hε : ε ≠ 0) (hU : 1 + ε * q + ε ^ 2 * u2 ≠ 0) :
    graphTilt ε (1 + ε ^ 2 * (Q + c) + ε ^ 3 * B1)
      (1 + ε * q + ε ^ 2 * u2) (ε ^ 2 * q + ε ^ 3 * q1)
      (ε ^ 2 • g + ε ^ 3 • g1) / ε ^ 2 =
    Q + c + ε * B1 + (u2 - q * (q + ε * u2)) / (1 + ε * q + ε ^ 2 * u2) -
      q1 + planarNormSq (g + ε • g1) / 4 := by
  have hrecip :
      1 - 1 / (1 + ε * q + ε ^ 2 * u2) - ε * q =
        ε ^ 2 * ((u2 - q * (q + ε * u2)) / (1 + ε * q + ε ^ 2 * u2)) := by
    field_simp [hU]
    ring
  have htime : (ε ^ 2 * q + ε ^ 3 * q1) / ε = ε * q + ε ^ 2 * q1 := by
    apply (div_eq_iff hε).2
    ring
  have hvec : ε ^ 2 • g + ε ^ 3 • g1 = ε ^ 2 • (g + ε • g1) := by
    rw [smul_add, smul_smul, pow_succ ε 2]
  have hangular :
      planarNormSq (ε ^ 2 • g + ε ^ 3 • g1) / (4 * ε ^ 2) =
        ε ^ 2 * (planarNormSq (g + ε • g1) / 4) := by
    rw [hvec, planar_norm_sq_smul]
    field_simp [hε]
  unfold graphTilt
  rw [htime, hangular]
  apply (div_eq_iff (pow_ne_zero 2 hε)).2
  calc
    _ = (1 - 1 / (1 + ε * q + ε ^ 2 * u2) - ε * q) +
        ε ^ 2 * (Q + c + ε * B1 - q1 + planarNormSq (g + ε • g1) / 4) := by ring
    _ = _ := by rw [hrecip]; ring

/-- The frozen tilt coefficient with a second-order trace term that converges
along the punctured neighbourhood of zero. -/
theorem tendsto_graph_tilt_div_sq_of_tendsto (Q c B1 q q1 : ℝ) (g g1 : ℝ × ℝ)
    {u2 : ℝ → ℝ} {u : ℝ} (hu : Tendsto u2 (𝓝[≠] (0 : ℝ)) (𝓝 u)) :
    Tendsto (fun ε : ℝ ↦ graphTilt ε (1 + ε ^ 2 * (Q + c) + ε ^ 3 * B1)
      (1 + ε * q + ε ^ 2 * u2 ε) (ε ^ 2 * q + ε ^ 3 * q1)
      (ε ^ 2 • g + ε ^ 3 • g1) / ε ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q + c + u - q ^ 2 - q1 + planarNormSq g / 4)) := by
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hU : Tendsto (fun ε : ℝ ↦ 1 + ε * q + ε ^ 2 * u2 ε)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using ((hε.mul_const q).const_add 1).add ((hε.pow 2).mul hu)
  have hnum : Tendsto (fun ε : ℝ ↦ u2 ε - q * (q + ε * u2 ε))
      (𝓝[≠] (0 : ℝ)) (𝓝 (u - q * q)) := by
    simpa only [zero_mul, add_zero] using hu.sub (((hε.mul hu).const_add q).const_mul q)
  have hnorm : Continuous planarNormSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hangular : Tendsto (fun ε : ℝ ↦ planarNormSq (g + ε • g1) / 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (planarNormSq g / 4)) := by
    have hv : Tendsto (fun ε : ℝ ↦ g + ε • g1) (𝓝[≠] (0 : ℝ)) (𝓝 g) := by
      simpa only [zero_smul, add_zero] using (hε.smul_const g1).const_add g
    exact ((hnorm.tendsto g).comp hv).div_const 4
  have hlimit : Tendsto (fun ε : ℝ ↦ Q + c + ε * B1 +
      (u2 ε - q * (q + ε * u2 ε)) / (1 + ε * q + ε ^ 2 * u2 ε) -
      q1 + planarNormSq (g + ε • g1) / 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q + c + u - q ^ 2 - q1 + planarNormSq g / 4)) := by
    have hrearrange : Q + c + (u - q * q) = Q + c + u - q ^ 2 := by ring
    simpa only [zero_mul, add_zero, div_one, Pi.div_apply, hrearrange] using
      ((((hε.mul_const B1).const_add (Q + c)).add (hnum.div hU one_ne_zero)).sub_const q1).add
        hangular
  refine hlimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hU.eventually_ne one_ne_zero] with ε hεne hUne
  exact (graph_tilt_div_sq_eq Q c B1 q q1 (u2 ε) g g1 hεne hUne).symm

/-- For constant frozen data the normalized graph tilt tends to its
second-order coefficient as epsilon tends to zero through nonzero reals. -/
theorem tendsto_graph_tilt_div_sq (Q c B1 q q1 u2 : ℝ) (g g1 : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦ graphTilt ε (1 + ε ^ 2 * (Q + c) + ε ^ 3 * B1)
      (1 + ε * q + ε ^ 2 * u2) (ε ^ 2 * q + ε ^ 3 * q1)
      (ε ^ 2 • g + ε ^ 3 • g1) / ε ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q + c + u2 - q ^ 2 - q1 + planarNormSq g / 4)) :=
  tendsto_graph_tilt_div_sq_of_tendsto Q c B1 q q1 g g1 tendsto_const_nhds

end NLW
