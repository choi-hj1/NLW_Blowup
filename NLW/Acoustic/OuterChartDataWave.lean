module

public import NLW.Acoustic.OuterChartDataBranch
public import NLW.Angular.OutgoingApproximation

import NLW.Angular.BurgersMean
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing waves as functions of the amplitude

Section 4.1, (4.5) and (4.6): one outgoing wave and its primitive are fixed smooth functions of the
radius, the value of the incident amplitude at the moved point and the phase. The identities with
the wave and the primitive hold for `n ≠ 0`, `κ ≤ 1` and displacement times amplitude at most `1 /
2` in absolute value. The envelope enters only through this value.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

private theorem clamp_spec : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ s = s) ∧ ∀ s, σ s ∈ Ioo (-1 : ℝ) 1 :=
  exists_outerChartClamp (by norm_num) (by norm_num) (by norm_num)

private noncomputable def slopeClamp : ℝ → ℝ := clamp_spec.choose

private theorem abs_slopeClamp_lt (s : ℝ) : |slopeClamp s| < 1 :=
  abs_lt.mpr (clamp_spec.choose_spec.2.2 s)

private theorem slopeClamp_eq {s : ℝ} (hs : |s| ≤ 1 / 2) : slopeClamp s = s :=
  clamp_spec.choose_spec.2.1 s (abs_le.mp hs)

/-- The cosine profile of the characteristic map, extended smoothly from the
strip of slopes at most one half to the plane. -/
noncomputable def outerChartBurgers (p : ℝ × ℝ) : ℝ := burgCosProfile (slopeClamp p.1, p.2)

theorem outerChartBurgers_eq {s : ℝ} (hs : |s| ≤ 1 / 2) (z : ℝ) :
    outerChartBurgers (s, z) = burgCosProfile (s, z) := by
  unfold outerChartBurgers
  rw [slopeClamp_eq hs]

theorem contDiff_outerChartBurgers : ContDiff ℝ ∞ outerChartBurgers :=
  contDiff_iff_contDiffAt.mpr fun p ↦
    (contDiffAt_burgCosProfile (p := (slopeClamp p.1, p.2)) (abs_slopeClamp_lt _)).comp p
      ((clamp_spec.choose_spec.1.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

theorem periodic_outerChartBurgers (s : ℝ) :
    Function.Periodic (fun z ↦ outerChartBurgers (s, z)) (2 * Real.pi) :=
  periodic_burgCosProfile (abs_slopeClamp_lt s)

/-- The periodic angle primitive of zero mean of the extended profile. -/
noncomputable def outerChartBurgersPrimitive (p : ℝ × ℝ) : ℝ :=
  anglePrimitive (2 * Real.pi) (-(1 / 2)) (fun q ↦ outerChartBurgers (q.1, q.2.2)) (p.1, 0, p.2)

theorem contDiff_outerChartBurgersPrimitive : ContDiff ℝ ∞ outerChartBurgersPrimitive := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) fun q : ℝ × (ℝ × ℝ) × ℝ ↦ outerChartBurgers (q.1, q.2.2) :=
    contDiff_outerChartBurgers.comp (contDiff_fst.prodMk contDiff_snd.snd)
  exact (contDiff_anglePrimitive (T := 2 * Real.pi) (s := -(1 / 2)) h).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

theorem periodic_outerChartBurgersPrimitive (s : ℝ) :
    Function.Periodic (fun z ↦ outerChartBurgersPrimitive (s, z)) (2 * Real.pi) := by
  refine periodic_anglePrimitive (f := fun q ↦ outerChartBurgers (q.1, q.2.2)) ?_
    (periodic_outerChartBurgers s) (integral_cos_burg_inverse_eq_zero (abs_slopeClamp_lt s))
  exact contDiff_outerChartBurgers.continuous.comp (by fun_prop)

/-- One outgoing wave as a function of the radius, the amplitude and the phase. -/
@[expose] noncomputable def outerChartWaveProfile (n K : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  outgoingDamping (outgoingIncidentLinear n K) q.1 * q.2.1 *
    outerChartBurgers (outgoingDisplacement (outgoingIncidentLinear n K)
      (outgoingIncidentNonlinear n K) q.1 * q.2.1, q.2.2)

/-- The primitive of one outgoing wave as a function of the radius, the
amplitude and the phase. -/
@[expose] noncomputable def outerChartPrimitiveProfile (n K : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  outgoingDamping (outgoingIncidentLinear n K) q.1 * q.2.1 *
    outerChartBurgersPrimitive (outgoingDisplacement (outgoingIncidentLinear n K)
      (outgoingIncidentNonlinear n K) q.1 * q.2.1, q.2.2) / (-2 * outgoingRoot n K q.1)

variable {n K : ℝ}

private theorem profile_smooth (hn : 0 < n) (hK : 0 ≤ K) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ outgoingDamping (outgoingIncidentLinear n K) q.1 * q.2.1 *
      f (outgoingDisplacement (outgoingIncidentLinear n K)
        (outgoingIncidentNonlinear n K) q.1 * q.2.1, q.2.2)) {q | q.1 ∈ outerChartBranch n K} := by
  have hf₁ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) {q | q.1 ∈ outerChartBranch n K} :=
    contDiff_snd.fst.contDiffOn
  have hd := (contDiffOn_outerChartDamping hn hK).comp
    (contDiff_fst.contDiffOn (s := {q : ℝ × ℝ × ℝ | q.1 ∈ outerChartBranch n K})) fun _ h ↦ h
  have hs := (contDiffOn_outerChartDisplacement hn hK).comp
    (contDiff_fst.contDiffOn (s := {q : ℝ × ℝ × ℝ | q.1 ∈ outerChartBranch n K})) fun _ h ↦ h
  exact (hd.mul hf₁).mul (hf.comp_contDiffOn
    ((hs.mul hf₁).prodMk contDiff_snd.snd.contDiffOn))

theorem contDiffOn_outerChartWaveProfile (hn : 0 < n) (hK : 0 ≤ K) :
    ContDiffOn ℝ ∞ (outerChartWaveProfile n K) {q | q.1 ∈ outerChartBranch n K} :=
  profile_smooth hn hK contDiff_outerChartBurgers

theorem contDiffOn_outerChartPrimitiveProfile (hn : 0 < n) (hK : 0 < K) :
    ContDiffOn ℝ ∞ (outerChartPrimitiveProfile n K) {q | q.1 ∈ outerChartBranch n K} := by
  have hr := (contDiffOn_outerChartRoot (K := K) hn).comp
    (contDiff_fst.contDiffOn (s := {q : ℝ × ℝ × ℝ | q.1 ∈ outerChartBranch n K})) fun _ h ↦ h
  refine (profile_smooth hn hK.le contDiff_outerChartBurgersPrimitive).div
    (contDiffOn_const.mul hr) fun q _ ↦ ?_
  exact mul_ne_zero (by norm_num) ((outgoing_root_pos_iff hK).mpr hn).ne'

theorem periodic_outerChartWaveProfile (t a : ℝ) :
    Function.Periodic (fun z ↦ outerChartWaveProfile n K (t, a, z)) (2 * Real.pi) := fun z ↦
  congrArg (_ * ·) (periodic_outerChartBurgers _ z)

theorem periodic_outerChartPrimitiveProfile (t a : ℝ) :
    Function.Periodic (fun z ↦ outerChartPrimitiveProfile n K (t, a, z)) (2 * Real.pi) := fun z ↦
  congrArg (fun x ↦ _ * x / _) (periodic_outerChartBurgersPrimitive _ z)

variable {k : ℝ × ℝ} {A : ℝ × ℝ → ℝ} {t : ℝ} {y : ℝ × ℝ}

/-- The amplitude of the wave at a point: the incident amplitude at the
translated point. -/
@[expose] noncomputable def outerChartFoot (n : ℝ) (k : ℝ × ℝ) (A : ℝ × ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ :=
  A (y - outgoingTranslation (outgoingIncidentVelocity n k) t)

/-- The outgoing wave in terms of its profile. -/
theorem outgoingIncidentWave_eq_outerChart (hn : n ≠ 0) (ht : t ≤ 1)
    (hs : |outgoingDisplacement (outgoingIncidentLinear n (planarNormSq k))
      (outgoingIncidentNonlinear n (planarNormSq k)) t * outerChartFoot n k A t y| ≤ 1 / 2) (z : ℝ) :
    outgoingIncidentWave n k A (t, y, z) =
      outerChartWaveProfile n (planarNormSq k) (t, outerChartFoot n k A t y, z) := by
  rw [outgoingIncidentWave_eq_flow hn ht]
  unfold outgoingFlow outerChartWaveProfile
  dsimp only
  rw [outerChartBurgers_eq hs]
  rfl

/-- The outgoing primitive in terms of its profile. -/
theorem outgoingIncidentPrimitive_eq_outerChart (hn : n ≠ 0) (ht : t ≤ 1)
    (hs : |outgoingDisplacement (outgoingIncidentLinear n (planarNormSq k))
      (outgoingIncidentNonlinear n (planarNormSq k)) t * outerChartFoot n k A t y| ≤ 1 / 2) (z : ℝ) :
    outgoingIncidentPrimitive n k A (t, y, z) =
      outerChartPrimitiveProfile n (planarNormSq k) (t, outerChartFoot n k A t y, z) := by
  unfold outgoingIncidentPrimitive anglePrimitive outerChartPrimitiveProfile outerChartBurgersPrimitive
    anglePrimitive
  simp only [outgoingIncidentWave_eq_outerChart hn ht hs, outerChartWaveProfile,
    intervalIntegral.integral_const_mul]
  ring

end NLW
