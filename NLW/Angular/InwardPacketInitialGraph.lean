module

public import NLW.Angular.InwardActualMeanError
public import NLW.Angular.InwardActualTrace
public import NLW.Angular.InwardDisplacedHeatTrace

import NLW.Angular.InwardTaper
import NLW.Angular.InwardScaledTransfer
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial inward packet graphs

The chart extension blends the potential to its radial background. Its radial
derivative has the same cutoff, so the positive velocity margin is preserved.
-/

public section

open Set Filter
open scoped ContDiff Topology Interval

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

/-- Blend the physical chart potential to the radial background with a
cutoff independent of both the angle and the radius. -/
@[expose] noncomputable def inwardPacketInitialPotential (p : UnitSphere) (J D ρ : ℝ)
    (Gb : ℝ → ℝ) (V : Plane × ℝ × Space → ℝ) (z : Chart) : ℝ :=
  Gb z.1 + inwardSpatialTaper D z.2.2 *
    (V (z.2.1 - ρ • z.2.2, z.1, J⁻¹ • frameChart p J z.2.2) - Gb z.1)

/-- The velocity of the blended potential is twice its radial derivative. -/
@[expose] noncomputable def inwardPacketInitialVelocity (p : UnitSphere) (J D ρ : ℝ)
    (Gb : ℝ → ℝ) (V : Plane × ℝ × Space → ℝ) : Chart → ℝ :=
  fun z => 2 * fderiv ℝ (inwardPacketInitialPotential p J D ρ Gb V) z (1, 0)

private theorem continuous_packetPlanarNorm : Continuous frameChartPlanarNorm := by
  unfold frameChartPlanarNorm
  fun_prop

/-- The potential is smooth even across the boundary of the chart disk, because
the collar has already become radial there. -/
theorem contDiff_inwardPacketInitialPotential {D J : ℝ} (hD : 0 < D) (hDJ : 4 * D < J)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (inwardPacketInitialPotential p J D ρ Gb V) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hb : ContDiffAt ℝ ∞ (fun w : Chart => Gb w.1) z :=
    (hGb.comp contDiff_fst).contDiffAt
  by_cases hy : z.2.2 ∈ frameChartDisk J
  · have hc : ContDiffAt ℝ ∞ (fun w : Chart => J⁻¹ • frameChart p J w.2.2) z :=
      ((contDiffAt_frameChart p hy).comp z
        (contDiff_snd.snd.contDiffAt : ContDiffAt ℝ ∞ (fun w : Chart => w.2.2) z)).const_smul _
    have hp : ContDiffAt ℝ ∞ (fun w : Chart => w.2.1 - ρ • w.2.2) z :=
      (contDiff_snd.fst.sub (contDiff_snd.snd.const_smul ρ)).contDiffAt
    have hpull := hV.contDiffAt.comp z (hp.prodMk (contDiff_fst.contDiffAt.prodMk hc))
    exact hb.add (((contDiff_inwardSpatialTaper D).comp contDiff_snd.snd).contDiffAt.mul
      (hpull.sub hb))
  · have hz : 4 * D < frameChartPlanarNorm z.2.2 := hDJ.trans_le (le_of_not_gt hy)
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_packetPlanarNorm.comp continuous_snd.snd)).mem_nhds hz] with w hw
    simp only [inwardPacketInitialPotential, inwardSpatialTaper_eq_zero hD (le_of_lt hw),
      zero_mul, add_zero]

/-- The radial derivative of the chart potential is smooth throughout the plane. -/
theorem contDiff_inwardPacketInitialVelocity {D J : ℝ} (hD : 0 < D) (hDJ : 4 * D < J)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (inwardPacketInitialVelocity p J D ρ Gb V) :=
  contDiff_const.mul (contDiff_inwardTraceDirectional
    (contDiff_inwardPacketInitialPotential hD hDJ p ρ hGb hV) _)

/-- The velocity is the same convex blend of the background and the actual
physical velocity at every radius. -/
theorem inwardPacketInitialVelocity_eq {D J : ℝ} (hD : 0 < D) (hDJ : 4 * D < J)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) (z : Chart) :
    inwardPacketInitialVelocity p J D ρ Gb V z =
      (1 - inwardSpatialTaper D z.2.2) * (2 * deriv Gb z.1) +
        inwardSpatialTaper D z.2.2 * (2 * fderiv ℝ V
          (z.2.1 - ρ • z.2.2, z.1, J⁻¹ • frameChart p J z.2.2) (0, 1, 0)) := by
  let G := inwardPacketInitialPotential p J D ρ Gb V
  let f := fun t : ℝ => (t, z.2)
  let g := fun t : ℝ => (z.2.1 - ρ • z.2.2, t, J⁻¹ • frameChart p J z.2.2)
  have hf : HasDerivAt f ((1 : ℝ), (0 : Phase)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hg : HasDerivAt g ((0 : Plane), (1 : ℝ), (0 : Space)) z.1 :=
    (hasDerivAt_const z.1 _).prodMk ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 _))
  have hG := contDiff_inwardPacketInitialPotential hD hDJ p ρ hGb hV
  have hleft := ((hG.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hf).deriv
  have hright := ((hV.differentiable (by simp) (g z.1)).hasFDerivAt.comp_hasDerivAt z.1 hg)
  have hb := (hGb.differentiable (by simp) z.1).hasDerivAt
  have h := (hb.add ((hright.sub hb).const_mul (inwardSpatialTaper D z.2.2))).deriv
  change 2 * fderiv ℝ G z (1, 0) = _
  rw [← hleft]
  change 2 * deriv (Gb + fun y => inwardSpatialTaper D z.2.2 * (V ∘ g - Gb) y) z.1 = _
  rw [h]
  dsimp only [g]
  ring

/-- A lower bound on both chart and background velocities persists under
the blend. The chart bound is only needed where the collar has nonzero weight. -/
theorem le_inwardPacketInitialVelocity {D J b : ℝ} (hD : 0 < D) (hDJ : 4 * D < J)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) (z : Chart)
    (hb : b ≤ 2 * deriv Gb z.1)
    (hchart : frameChartPlanarNorm z.2.2 < 4 * D →
      b ≤ 2 * fderiv ℝ V
        (z.2.1 - ρ • z.2.2, z.1, J⁻¹ • frameChart p J z.2.2) (0, 1, 0)) :
    b ≤ inwardPacketInitialVelocity p J D ρ Gb V z := by
  rw [inwardPacketInitialVelocity_eq hD hDJ p ρ hGb hV]
  by_cases hy : frameChartPlanarNorm z.2.2 < 4 * D
  · have h₀ : 0 ≤ inwardSpatialTaper D z.2.2 := Real.smoothTransition.nonneg _
    have h₁ : inwardSpatialTaper D z.2.2 ≤ 1 := Real.smoothTransition.le_one _
    calc
      b = (1 - inwardSpatialTaper D z.2.2) * b + inwardSpatialTaper D z.2.2 * b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left (hchart hy) h₀)
  · simpa only [inwardSpatialTaper_eq_zero hD (le_of_not_gt hy), sub_zero, one_mul,
      zero_mul, add_zero] using hb

/-- Both lifted angular periods of the physical extension survive the blend. -/
theorem inwardPacketInitialPotential_periodic (p : UnitSphere) (J D ρ : ℝ)
    (Gb : ℝ → ℝ) {V : Plane × ℝ × Space → ℝ}
    (h₁ : ∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (h₂ : ∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (t : ℝ) :
    InwardPhasePeriodic (fun z => inwardPacketInitialPotential p J D ρ Gb V (t, z)) := by
  constructor
  · rintro ⟨⟨s, u⟩, y⟩
    simp only [inwardPacketInitialPotential, Prod.mk_add_mk, add_zero]
    congr 2
    simp only [Prod.sub_def]
    rw [show s + 2 * Real.pi - (ρ • y).1 = s - (ρ • y).1 + 2 * Real.pi by ring]
    exact congrArg (fun r => r - Gb t) (h₁ t _ (u - (ρ • y).2) (s - (ρ • y).1))
  · rintro ⟨⟨s, u⟩, y⟩
    simp only [inwardPacketInitialPotential, Prod.mk_add_mk, add_zero]
    congr 2
    simp only [Prod.sub_def]
    rw [show u + 2 * Real.pi - (ρ • y).2 = u - (ρ • y).2 + 2 * Real.pi by ring]
    exact congrArg (fun r => r - Gb t) (h₂ t _ (s - (ρ • y).1) (u - (ρ • y).2))

private theorem packet_periodic_directional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {a : E}
    (hf : Differentiable ℝ f) (hp : Function.Periodic f a) (v : E) :
    Function.Periodic (fun z => fderiv ℝ f z v) a := by
  intro z
  have h := ((hf (z + a)).hasFDerivAt.comp z (hasFDerivAt_id z |>.add_const a))
  have h' : (fun y => f (y + a)) = f := funext hp
  change HasFDerivAt (fun y => f (y + a)) (_ ∘SL _) z at h
  rw [h'] at h
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) (by simpa only [ContinuousLinearMap.comp_id] using h.fderiv.symm)

/-- The actual chart velocity has the same two angular periods as the potential. -/
theorem inwardPacketInitialVelocity_periodic (p : UnitSphere) {J D : ℝ}
    (hD : 0 < D) (hDJ : 4 * D < J) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V)
    (h₁ : ∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (h₂ : ∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (t : ℝ) :
    InwardPhasePeriodic (fun z => inwardPacketInitialVelocity p J D ρ Gb V (t, z)) := by
  let G := inwardPacketInitialPotential p J D ρ Gb V
  have hG := (contDiff_inwardPacketInitialPotential hD hDJ p ρ hGb hV).differentiable (by simp)
  have hp := inwardPacketInitialPotential_periodic p J D ρ Gb h₁ h₂
  have h (a : Phase) (ha : ∀ r, Function.Periodic (fun z => G (r, z)) a) :
      Function.Periodic (fun z => inwardPacketInitialVelocity p J D ρ Gb V (t, z)) a := by
    have ha' : Function.Periodic G (0, a) := fun z => by
      rcases z with ⟨r, w⟩
      simpa only [Prod.mk_add_mk, add_zero] using ha r w
    intro z
    simpa only [inwardPacketInitialVelocity, Prod.mk_add_mk, add_zero] using
      congrArg (fun v : ℝ => 2 * v) (packet_periodic_directional hG ha' (1, 0) (t, z))
  exact ⟨h _ (fun r => (hp r).1), h _ (fun r => (hp r).2)⟩


/-- Positive velocities with uniform jets have uniformly bounded reciprocal
jets. The inverse is differentiated on a compact interval in the positive axis. -/
theorem exists_uniform_inward_packet_reciprocal_jets {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → E → ℝ} {b : ℝ}
    (hb : 0 < b) (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hpos : ∀ i x, b ≤ U i x)
    (hjet : ∀ n, ∃ C ≥ 1, ∀ i x, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (U i) x‖ ≤ C) :
    ∀ n, ∃ C ≥ 0, ∀ i x, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun y => (U i y)⁻¹) x‖ ≤ C := by
  intro n
  obtain ⟨M, hM, hbound⟩ := hjet n
  have hs : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi 0) :=
    contDiffOn_id.inv fun _ hx => ne_of_gt hx
  have hcont (k : ℕ) :
      ContinuousOn (fun t : ℝ => ‖iteratedFDeriv ℝ k (Inv.inv : ℝ → ℝ) t‖) (Icc b M) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hs isOpen_Ioi (by simp)).norm).mono
      (fun _ hx => hb.trans_le hx.1)
  choose B hB using fun k => isCompact_Icc.bddAbove_image (hcont k)
  let K := ∑ k ∈ Finset.range (n + 1), max 0 (B k)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨(n.factorial : ℝ) * K * M ^ n, by positivity, fun i x j hj => ?_⟩
  have hx : U i x ∈ Icc b M := ⟨hpos i x, by
    have h := hbound i x 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)⟩
  have hI (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k (Inv.inv : ℝ → ℝ) (U i x)‖ ≤ K :=
    (hB k (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun _ _ => le_max_left _ _)
        (Finset.mem_range_succ_iff.mpr (hk.trans hj))))
  have hrange : Set.range (U i) ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨y, rfl⟩
    exact hb.trans_le (hpos i y)
  refine (norm_iteratedFDeriv_comp_le' (C := K) (D := M) (f := U i) (g := (Inv.inv : ℝ → ℝ))
    hrange
    (uniqueDiffOn_Ioi 0) hs (hU i) (by simp) x (fun k hk => ?_) (fun k hk hkj => ?_)).trans ?_
  · rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioi (hb.trans_le hx.1)]
    exact hI k hk
  · exact (hbound i x k (hkj.trans hj)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hM hk)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hK)
      (pow_le_pow_right₀ hM hj) (by positivity) (by positivity)

/-- A uniform bound for the height coefficient keeps the entire interpolation
from radius one inside the given radial slab. -/
theorem inward_initial_segment_mem_Icc {a b ε M A t : ℝ}
    (hM : |A| ≤ M) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a ≤ 1 - ε ^ 2 * M) (hb : 1 + ε ^ 2 * M ≤ b) :
    1 + t * (ε ^ 2 * A) ∈ Icc a b := by
  have h : |t * (ε ^ 2 * A)| ≤ ε ^ 2 * M := by
    rw [abs_mul, abs_of_nonneg ht.1, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (sq_nonneg ε)) ht.1).trans
      (mul_le_of_le_one_left (mul_nonneg (sq_nonneg ε) ((abs_nonneg A).trans hM)) ht.2)
  exact ⟨ha.trans (by linarith only [(abs_le.mp h).1]),
    (show 1 + t * (ε ^ 2 * A) ≤ 1 + ε ^ 2 * M by linarith only [(abs_le.mp h).2]).trans hb⟩

private theorem packet_norm_iteratedFDeriv_prodMk_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ‖iteratedFDeriv ℝ n f x‖ ≤ C) (hc : ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => (f y, g y)) x‖ ≤ C := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def, max_le_iff]
  exact ⟨((iteratedFDeriv ℝ n f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _)),
    ((iteratedFDeriv ℝ n g x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun _ _ => norm_nonneg _))⟩

private theorem packet_norm_iteratedFDeriv_const_mul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : E) (a : ℝ) {C : ℝ} (hb : ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun y => a * f y) x‖ ≤ |a| * C := by
  change ‖iteratedFDeriv ℝ k (fun y => a • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private theorem packet_norm_iteratedFDeriv_id_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (hk : 1 ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ k (id : E → E) x‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases k with
  | zero =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from
      funext fun _ => fderiv_id]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]

/-- Mixed jets of the physical radial derivative, expressed in the scaled
radial variable, bound the divided velocity displacement in full phase jets. -/
theorem norm_iteratedFDeriv_inward_quadratic_velocity_displacement_le
    {R : Chart → ℝ} {A : Phase → ℝ} {ε s U V : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A) (n : ℕ) (z : Phase)
    (ha : ∀ j ≤ n, ‖iteratedFDeriv ℝ j A z‖ ≤ U)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun p : Chart =>
        fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) (t * (s * (ε * A z)), z)‖ ≤ V) :
    ‖iteratedFDeriv ℝ n (fun y => (R (1 + s * (ε ^ 2 * A y), y) - R (1, y)) / ε ^ 2) z‖ ≤
      (2 : ℝ) ^ n * (U * ((n.factorial : ℝ) * V * U ^ n)) := by
  let D : Chart → ℝ := fun p => fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)
  let F (y : Phase) (t : ℝ) := D (t * (s * (ε * A y)), y)
  have hD : ContDiff ℝ ∞ D :=
    (contDiff_inwardTraceDirectional hR (1, 0)).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hD.comp (by
    change ContDiff ℝ ∞ (fun p : Phase × ℝ => (p.2 * (s * (ε * A p.1)), p.1))
    fun_prop)
  have hFTC (y : Phase) :
      (R (1 + s * (ε ^ 2 * A y), y) - R (1, y)) / ε ^ 2 =
        (s * A y) * ∫ t in (0 : ℝ)..1, F y t := by
    let W := s * (ε ^ 2 * A y)
    let f := fun t : ℝ => R (1 + t * W, y)
    have hf (t : ℝ) : HasDerivAt f (W * F y t) t := by
      have ht : HasDerivAt (fun r : ℝ => (1 + r * W, y)) (W, (0 : Phase)) t :=
        by simpa only [id_eq, one_mul] using
          (((hasDerivAt_id t).mul_const W).const_add 1).prodMk (hasDerivAt_const t y)
      have h := ((hR.differentiable (by simp) (1 + t * W, y)).hasFDerivAt.comp_hasDerivAt t ht)
      have he : 1 + ε * (t * (s * (ε * A y))) = 1 + t * W := by dsimp only [W]; ring
      have hv : ((W, 0) : Chart) = W • ((1, 0) : Chart) := by simp
      simpa only [f, Function.comp_def, F, D, he, hv, map_smul, smul_eq_mul] using h
    have hcont : Continuous (fun t => W * F y t) :=
      continuous_const.mul (hF.continuous.comp (continuous_const.prodMk continuous_id))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at h
    change _ = f 1 - f 0 at h
    simp only [f, one_mul, zero_mul, add_zero] at h
    rw [← h]
    dsimp only [W]
    field_simp [hε.ne']
  let I := fun y : Phase => ∫ t in (0 : ℝ)..1, F y t
  have hI : ContDiff ℝ ∞ I := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral convex_univ uniqueDiffOn_univ hF.contDiffOn
  have htel (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ j (F · t) z‖ ≤ (n.factorial : ℝ) * V * U ^ n := by
    let c := t * (s * ε)
    have hc : 0 ≤ c ∧ c ≤ 1 :=
      ⟨mul_nonneg ht.1 (mul_nonneg hs.1 hε.le),
        (mul_le_of_le_one_left (mul_nonneg hs.1 hε.le) ht.2).trans
          ((mul_le_of_le_one_left hε.le hs.2).trans hε₁)⟩
    let g := fun y : Phase => (c * A y, y)
    have hg : ContDiff ℝ ∞ g := (contDiff_const.mul hA).prodMk contDiff_id
    have he : (fun y => F y t) = D ∘ g := by
      funext y
      dsimp only [F, g, c, Function.comp_apply]
      congr 2
      ring
    rw [he]
    refine (norm_iteratedFDeriv_comp_le (C := V) (D := U) hD hg (by simp) z
      (fun i hi => ?_) (fun i hi hij => ?_)).trans ?_
    · have hpt : g z = (t * (s * (ε * A z)), z) := by dsimp only [g, c]; congr 1; ring
      rw [hpt]
      exact hvel t ht i (hi.trans hj)
    · refine le_trans ?_ (by simpa only [pow_one] using pow_le_pow_right₀ hU hi)
      refine packet_norm_iteratedFDeriv_prodMk_le (contDiff_const.mul hA) contDiff_id _ _
        (zero_le_one.trans hU) ?_ ?_
      · exact (packet_norm_iteratedFDeriv_const_mul_le hA i z c (ha i (hij.trans hj))).trans
          (mul_le_of_le_one_left (zero_le_one.trans hU) (by simpa only [abs_of_nonneg hc.1] using hc.2))
      · exact (packet_norm_iteratedFDeriv_id_le i hi z).trans hU
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hV)
        (pow_le_pow_right₀ hU hj) (by positivity) (by positivity)
  have hIj (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j I z‖ ≤ (n.factorial : ℝ) * V * U ^ n := by
    have h := iteratedFDerivWithin_unit_intervalIntegral convex_univ uniqueDiffOn_univ
      hF.contDiffOn j (mem_univ z)
    simp only [iteratedFDerivWithin_univ] at h
    rw [show iteratedFDeriv ℝ j I z = _ from h]
    simpa only [sub_zero, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (fun t ht => htel j hj t (mem_Icc_of_Ioc ((uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)) ▸ ht))))
  rw [funext hFTC]
  refine (norm_iteratedFDeriv_mul_le (contDiff_const.mul hA) hI z (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (U * ((n.factorial : ℝ) * V * U ^ n)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range_succ_iff.mp hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul
        ((packet_norm_iteratedFDeriv_const_mul_le hA j z s (ha j hj')).trans
          (mul_le_of_le_one_left (zero_le_one.trans hU) (by simpa only [abs_of_nonneg hs.1] using hs.2)))
        (hIj _ (Nat.sub_le _ _)) (norm_nonneg _) (zero_le_one.trans hU)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]


/-- The lower velocity margin on the sphere supplies a lower bound on the
entire blended chart. Arbitrary lifted angles are realized by taking the
phase velocity equal to the translated angle and the phase time equal to epsilon. -/
theorem le_inwardPacketInitialVelocity_of_phaseGraphRadial
    {D J ε a b m : ℝ} (hD : 0 < D) (hDJ : 4 * D < J) (hε : ε ≠ 0)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V)
    (hback : ∀ r ∈ Icc a b, m ≤ 2 * deriv Gb r)
    (hmargin : ∀ (Ω : Plane) (τ r : ℝ), r ∈ Icc a b → ∀ x : UnitSphere,
      m ≤ phaseGraphRadial (inwardPhaseGraph Ω ε V) (τ, r, (x : Space)))
    (z : Chart) (hz : z.1 ∈ Icc a b) :
    m ≤ inwardPacketInitialVelocity p J D ρ Gb V z := by
  refine le_inwardPacketInitialVelocity hD hDJ p ρ hGb hV z (hback _ hz) ?_
  intro hy
  have hJ : 0 < J := (show 0 < 4 * D by positivity).trans hDJ
  have hdisk : z.2.2 ∈ frameChartDisk J := hy.trans hDJ
  let x := frameChartDirection p J z.2.2
  have hx : J⁻¹ • frameChart p J z.2.2 = (x : Space) := by
    rw [← smul_frameChartDirection hJ p hdisk, inv_smul_smul₀ hJ.ne']
  have h := hmargin (z.2.1 - ρ • z.2.2) ε z.1 hz x
  rw [phaseGraphRadial_inwardPhaseGraph _ _ (hV.of_le (by simp)), div_self hε, one_smul] at h
  rwa [hx]

/-- The common history's reciprocal-radius margin yields a positive
constant velocity bound on the part of the slab with radius at most two. -/
theorem one_quarter_le_inwardPacketInitialVelocity_of_slab
    {D J ε a b : ℝ} (hD : 0 < D) (hDJ : 4 * D < J) (hε : ε ≠ 0)
    (p : UnitSphere) (ρ : ℝ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V)
    (hback : ∀ r ∈ Icc a b, (1 / 4 : ℝ) ≤ 2 * deriv Gb r)
    (hmargin : ∀ (Ω : Plane) (τ r : ℝ), r ∈ Icc a b → ∀ x : UnitSphere,
      1 / (2 * r) ≤ phaseGraphRadial (inwardPhaseGraph Ω ε V) (τ, r, (x : Space)))
    (z : Chart) (hz : z.1 ∈ Icc a b) (hr : z.1 ∈ Ioc (0 : ℝ) 2) :
    (1 / 4 : ℝ) ≤ inwardPacketInitialVelocity p J D ρ Gb V z := by
  refine le_inwardPacketInitialVelocity_of_phaseGraphRadial (a := z.1) (b := z.1)
    hD hDJ hε p ρ hGb hV (fun r h => ?_) (fun Ω τ r h x => ?_) z ⟨le_rfl, le_rfl⟩
  · rw [le_antisymm h.2 h.1]
    exact hback _ hz
  · have he : r = z.1 := le_antisymm h.2 h.1
    subst r
    exact ((le_div_iff₀ (mul_pos (by norm_num) hr.1)).2 (by linarith only [hr.2])).trans
      (hmargin Ω τ z.1 hz x)


/-- The exact quadratic tilt is periodic in each lifted angle. -/
theorem inward_packet_quadratic_normalized_tilt_periodic {ε c : ℝ} {P Λ : ℕ}
    {R : Chart → ℝ} {Q : Phase → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ t, InwardPhasePeriodic (fun z => R (t, z))) :
    let T := inwardQuadraticNormalizedTilt ε c P Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) ∧
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) := by
  intro T
  let B := fun z : Phase => 1 + ε ^ 2 * (Q (z.2, z.1) + c)
  have hB : ContDiff ℝ ∞ B := by dsimp only [B]; fun_prop
  have hT (a : Plane) (hQa : Function.Periodic Q (a, 0))
      (hRa : ∀ r, Function.Periodic (fun z => R (r, z)) (a, 0)) :
      Function.Periodic T (0, a) := by
    have hBa : Function.Periodic B (0, a) := by
      rintro ⟨y, θ⟩
      have h : Q (θ + a, y) = Q (θ, y) := by
        simpa only [Prod.mk_add_mk, add_zero] using hQa (θ, y)
      simp only [B, Prod.mk_add_mk, add_zero, h]
    have hd (v : Phase) := packet_periodic_directional (hB.differentiable (by simp)) hBa v
    rintro ⟨y, θ⟩
    have hR' (r : ℝ) : R (r, (θ + a, y)) = R (r, (θ, y)) := by
      simpa only [Prod.mk_add_mk, add_zero] using hRa r (θ, y)
    have hb : B (y, θ + a) = B (y, θ) := by
      simpa only [Prod.mk_add_mk, add_zero] using hBa (y, θ)
    have hd' (v : Phase) : fderiv ℝ B (y, θ + a) v = fderiv ℝ B (y, θ) v := by
      simpa only [Prod.mk_add_mk, add_zero] using hd v (y, θ)
    simp only [Prod.mk_add_mk, add_zero]
    unfold T inwardQuadraticNormalizedTilt inwardTiltOnGraph inwardTiltAngular inwardTraceDirectional
    change graphTilt ε (B (y, θ + a)) (R (B (y, θ + a), (θ + a, y))) _ _ / ε ^ 2 =
      graphTilt ε (B (y, θ)) (R (B (y, θ), (θ, y))) _ _ / ε ^ 2
    dsimp only [B] at hd'
    simp only [hb, hR', hd']
  constructor
  · intro y t s
    simpa only [Prod.mk_add_mk, add_zero] using hT _ hQp.1 (fun r => (hRp r).1) (y, s, t)
  · intro y s t
    simpa only [Prod.mk_add_mk, add_zero] using hT _ hQp.2 (fun r => (hRp r).2) (y, s, t)


private theorem packet_norm_iteratedFDeriv_swap (f : Phase → ℝ)
    (k : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ k (fun y : Phase => f (y.2, y.1)) z‖ =
      ‖iteratedFDeriv ℝ k f (z.2, z.1)‖ :=
  (LinearIsometryEquiv.prodComm ℝ Plane Plane).norm_iteratedFDeriv_comp_right f z k

private theorem packet_norm_iteratedFDeriv_slice_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (θ x : Plane) :
    ‖iteratedFDeriv ℝ k (fun y => f (θ, y)) x‖ ≤ ‖iteratedFDeriv ℝ k f (θ, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let g : Phase → ℝ := fun z => f ((θ, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp ((contDiff_const (c := (θ, 0))).add contDiff_id)
  have he : (fun y => f (θ, y)) = g ∘ L := by
    funext y
    change f (θ, y) = f (θ + 0, 0 + y)
    rw [add_zero, zero_add]
  rw [he, L.iteratedFDeriv_comp_right hg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left k (θ, 0) (L x)]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane)) (norm_nonneg _)).trans ?_
  rw [mul_one]
  simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, le_refl]

/-- Uniform mixed radial derivative jets and the radius-one expansion
give the real, mean-zero Fourier correction for the actual quadratic graph. -/
theorem exists_uniform_inward_packet_initial_corrector {ι : Type*}
    (ε c : ι → ℝ) {N Λ : ℕ} (hN : 0 < N) (R : ι → Chart → ℝ) (Q : ι → Phase → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hQp : ∀ i, InwardPhasePeriodic (Q i))
    (hRp : ∀ i r, InwardPhasePeriodic (fun z => R i (r, z)))
    (hc : ∃ C ≥ 0, ∀ i, |c i| ≤ C)
    (hQj : ∀ n, ∃ C ≥ 1, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q i) z‖ ≤ C)
    (hfit : ∀ i z, ε i * |Q i z + c i| ≤ 1)
    {b : ℝ} (hb : 0 < b)
    (hmargin : ∀ i r, |r| ≤ 1 → ∀ z, b ≤ R i (1 + ε i * r, z))
    (htrace : ∀ n, ∃ C ≥ 0, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y =>
      (R i (1, y) - (1 + ε i * fderiv ℝ (Q i) y (angularTime N, 0))) / ε i ^ 2) z‖ ≤ C)
    (hrad : ∀ n, ∃ C ≥ 0, ∀ i r, |r| ≤ 1 → ∀ z, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun p : Chart =>
        fderiv ℝ (R i) (1 + ε i * p.1, p.2) (1, 0)) (r, z)‖ ≤ C) :
    let H := fun i => inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)
    (∀ i, ContDiff ℝ ∞ (H i) ∧ InwardPhasePeriodic (H i) ∧ ∀ y,
      angularMean (fun θ => H i (θ, y)) = 0 ∧
      ∀ θ, HasDerivAt (fun t : ℝ => H i (θ + t • angularTime N, y))
        (inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
          (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, θ) -
          angularMean (fun α => inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
            (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, α))) 0) ∧
    ∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C := by
  intro H
  let A := fun i z => Q i z + c i
  let U := fun i z => R i (1 + ε i ^ 2 * A i z, z)
  let q := fun i z => fderiv ℝ (Q i) z (angularTime N, 0)
  let W := fun i z => (U i z - (1 + ε i * q i z)) / ε i ^ 2
  have hA (i : ι) : ContDiff ℝ ∞ (A i) := (hQ i).add contDiff_const
  have hU (i : ι) : ContDiff ℝ ∞ (U i) :=
    (hR i).comp ((contDiff_const.add (contDiff_const.mul (hA i))).prodMk contDiff_id)
  have hq (i : ι) : ContDiff ℝ ∞ (q i) := contDiff_inwardTraceDirectional (hQ i) _
  have hW (i : ι) : ContDiff ℝ ∞ (W i) :=
    ((hU i).sub (contDiff_const.add (contDiff_const.mul (hq i)))).div_const _
  have hpos (i : ι) (z : Phase) : b ≤ U i z := by
    have h := hfit i z
    rw [← abs_of_pos (hε i), ← abs_mul] at h
    simpa only [U, pow_two, mul_assoc] using hmargin i _ h z
  have hUn (i : ι) (z : Phase) : U i z ≠ 0 := (hb.trans_le (hpos i z)).ne'
  obtain ⟨Cc, hCc, hc⟩ := hc
  have hAj (n : ℕ) : ∃ C ≥ 1, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (A i) z‖ ≤ C := by
    obtain ⟨C, hC, hJ⟩ := hQj n
    refine ⟨C + Cc, hC.trans (le_add_of_nonneg_right hCc), fun i z j hj => ?_⟩
    rw [show A i = fun y => Q i y + c i from rfl,
      fun_iteratedFDeriv_add ((hQ i).of_le (by simp)) contDiff_const]
    refine (norm_add_le _ _).trans (add_le_add (hJ i z j hj) ?_)
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc i
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hCc
  have hWj (n : ℕ) : ∃ C ≥ 0, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (W i) z‖ ≤ C := by
    obtain ⟨B, hB, hAB⟩ := hAj n
    obtain ⟨V, hV, hRV⟩ := hrad n
    obtain ⟨C, hC, hT⟩ := htrace n
    refine ⟨(2 : ℝ) ^ n * (B * ((n.factorial : ℝ) * V * B ^ n)) + C, by positivity, ?_⟩
    intro i z j hj
    let D := fun y => (U i y - R i (1, y)) / ε i ^ 2
    let T := fun y => (R i (1, y) - (1 + ε i * q i y)) / ε i ^ 2
    have hD : ContDiff ℝ ∞ D :=
      ((hU i).sub ((hR i).comp (contDiff_const.prodMk contDiff_id))).div_const _
    have hT' : ContDiff ℝ ∞ T :=
      (((hR i).comp (contDiff_const.prodMk contDiff_id)).sub
        (contDiff_const.add (contDiff_const.mul (hq i)))).div_const _
    have h := norm_iteratedFDeriv_inward_quadratic_velocity_displacement_le
      (hε i) (hε₁ i) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hB hV (hR i) (hA i) j z
      (fun k hk => hAB i z k (hk.trans hj)) (fun t ht k hk => ?_)
    · simp only [one_mul] at h
      rw [show W i = fun y => D y + T y by funext y; dsimp only [W, D, T]; ring,
        fun_iteratedFDeriv_add (hD.of_le (by simp)) (hT'.of_le (by simp))]
      refine (norm_add_le _ _).trans (add_le_add (h.trans ?_) (hT i z j hj))
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hV)
            (pow_le_pow_right₀ hB hj) (by positivity) (by positivity))
          (zero_le_one.trans hB)) (by positivity) (by positivity)
    · refine hRV i _ ?_ z k (hk.trans hj)
      simp only [one_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos (hε i)]
      exact (mul_le_of_le_one_left (mul_nonneg (hε i).le (abs_nonneg _)) ht.2).trans (hfit i z)
  have hUeq (i : ι) : U i = fun z => 1 + ε i * q i z + ε i ^ 2 * W i z := by
    funext z
    dsimp only [W]
    field_simp [(hε i).ne']
    ring
  have hUj (n : ℕ) : ∃ C ≥ 1, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (U i) z‖ ≤ C := by
    obtain ⟨B, hB, hBQ⟩ := hQj (n + 1)
    obtain ⟨V, hV, hVW⟩ := hWj n
    let d : Phase := (angularTime N, 0)
    refine ⟨1 + ‖d‖ * B + V,
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (zero_le_one.trans hB))).trans
        (le_add_of_nonneg_right hV), ?_⟩
    intro i z j hj
    have hqj : ‖iteratedFDeriv ℝ j (q i) z‖ ≤ ‖d‖ * B := by
      have hd := (hQ i).fderiv_right (m := ∞) (by simp)
      refine (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by simp)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hBQ i z (j + 1) (Nat.succ_le_succ hj)) (norm_nonneg _)
    have hm : |ε i| ≤ 1 := (abs_of_pos (hε i)).trans_le (hε₁ i)
    have hm₂ : |ε i ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hε i).le (hε₁ i)
    have h₀ : ‖iteratedFDeriv ℝ j (fun _ : Phase => (1 : ℝ)) z‖ ≤ 1 := by
      cases j with
      | zero => simp only [norm_iteratedFDeriv_zero, norm_one, le_refl]
      | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
    rw [hUeq i, fun_iteratedFDeriv_add
      ((contDiff_const.add (contDiff_const.mul (hq i))).of_le (by simp))
      ((contDiff_const.mul (hW i)).of_le (by simp)),
      fun_iteratedFDeriv_add contDiff_const ((contDiff_const.mul (hq i)).of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀
      ((packet_norm_iteratedFDeriv_const_mul_le (hq i) j z (ε i) hqj).trans
        (mul_le_of_le_one_left (by positivity) hm))))
      ((packet_norm_iteratedFDeriv_const_mul_le (hW i) j z (ε i ^ 2) (hVW i z j hj)).trans
        (mul_le_of_le_one_left hV hm₂)))
  have hInv := exists_uniform_inward_packet_reciprocal_jets hb hU hpos hUj
  have hper (i : ι) := inward_packet_quadratic_normalized_tilt_periodic
    (ε := ε i) (c := c i) (P := 10 * N) (Λ := Λ) (hQ i) (hQp i) (hRp i)
  have hcancel (i : ι) :
      inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
        (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) =
      inwardQuadraticCanceledTilt (ε i) (c i) (10 * N) Λ
        (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) :=
    inwardQuadraticNormalizedTilt_eq_canceled (hε i).ne'
      (((hQ i).comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp))
      (fun z => hUn i (z.2, z.1))
  have hcorr : (∀ i, ContDiff ℝ ∞ (H i)) ∧
      ∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C := by
    refine exists_uniform_inwardInitialCorrector_jets_of_velocity ε c N Λ R Q
      (fun i => (hε i).ne') (fun i => (abs_of_pos (hε i)).trans_le (hε₁ i))
      hR hQ hUn ?_ ?_ ⟨Cc, hCc, hc⟩ ?_ ?_ ?_
    · intro i y t
      simpa only [hcancel i] using (hper i).1 y t
    · intro i y s
      simpa only [hcancel i] using (hper i).2 y s
    · intro n
      obtain ⟨C, hC, hJ⟩ := hQj (n + 1)
      exact ⟨C, zero_le_one.trans hC, fun i z j hj =>
        (packet_norm_iteratedFDeriv_swap (Q i) j z).trans_le (hJ i (z.2, z.1) j hj)⟩
    · intro n
      obtain ⟨C, hC, hJ⟩ := hWj n
      refine ⟨C, hC, fun i z j hj => ?_⟩
      let L := (LinearIsometryEquiv.prodComm ℝ Plane Plane).toContinuousLinearMap
      have hd (y : Phase) :
          inwardTraceDirectional
            (0, (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ)))
            (fun p : Phase => Q i (p.2, p.1)) y = q i (y.2, y.1) := by
        unfold inwardTraceDirectional
        change fderiv ℝ (Q i ∘ L) y _ = _
        rw [fderiv_comp y ((hQ i).differentiable (by simp) _) L.differentiableAt,
          L.fderiv, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (Q i) (y.2, y.1)
          ((1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ)), 0) = _
        simp only [q, angularTime, Nat.cast_mul, Nat.cast_ofNat]
      simp_rw [hd]
      exact (packet_norm_iteratedFDeriv_swap (W i) j z).trans_le (hJ i (z.2, z.1) j hj)
    · intro n
      obtain ⟨C, hC, hJ⟩ := hInv n
      exact ⟨C, hC, fun i z j hj =>
        (packet_norm_iteratedFDeriv_swap (fun p => (U i p)⁻¹) j z).trans_le
          (hJ i (z.2, z.1) j hj)⟩
  refine ⟨fun i => ⟨hcorr.1 i, inwardInitialCorrector_periodic _ _ _ _ _ _, fun y => ?_⟩,
    hcorr.2⟩
  exact inwardInitialCorrector_spec (ε i) (c i) hN Λ (hR i) (hQ i) (hUn i) y
    ((hper i).1 y) ((hper i).2 y)


/-- The chart agrees with the actual potential on the open inner collar.
The radius and angles are unrestricted in this local identity. -/
theorem inwardPacketInitialPotential_eventuallyEq_core
    {D J : ℝ} (hD : 0 < D) (p : UnitSphere) (ρ : ℝ)
    (Gb : ℝ → ℝ) (V : Plane × ℝ × Space → ℝ) {z : Chart}
    (hz : frameChartPlanarNorm z.2.2 < 3 * D) :
    inwardPacketInitialPotential p J D ρ Gb V =ᶠ[𝓝 z] fun w =>
      V (w.2.1 - ρ • w.2.2, w.1, J⁻¹ • frameChart p J w.2.2) := by
  filter_upwards [(isOpen_lt (continuous_packetPlanarNorm.comp continuous_snd.snd)
    continuous_const).mem_nhds hz] with w hw
  have hw' : frameChartPlanarNorm w.2.2 ≤ 3 * D := le_of_lt hw
  simp only [inwardPacketInitialPotential, inwardSpatialTaper_eq_one hD hw', one_mul,
    add_sub_cancel]

/-- A bounded cubic height coefficient gives a slab-valued segment and the
slow velocity jets used by the displaced heat trace. The mixed input is the
radial derivative in scaled coordinates, and the trace input is at radius one. -/
theorem inward_packet_cubic_segment_jets {R : Chart → ℝ} {Q : Phase → ℝ}
    {ε c a b U V V₀ : ℝ} {N Λ : ℕ} (n : ℕ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hfit : ε * U ≤ 1) (ha : a ≤ 1 - ε) (hb : 1 + ε ≤ b)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    ContDiff ℝ ∞ H →
    (∀ z, ∀ k ≤ n, ‖iteratedFDeriv ℝ k A z‖ ≤ U) →
    (∀ z, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => R (1, y) - 1) z‖ ≤ V₀ * ε) →
    (∀ r, |r| ≤ 1 → ∀ z, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun p : Chart =>
      fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) (r, z)‖ ≤ V) →
    (∀ z t, t ∈ Icc (0 : ℝ) 1 → 1 + t * (ε ^ 2 * A z) ∈ Icc a b) ∧
    (∀ z, inwardInitialHeight ε c N Λ R Q z ∈ Icc a b) ∧
    ∀ k ≤ n, ∀ x θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) x‖ ≤
        ((2 : ℝ) ^ n * (U * ((n.factorial : ℝ) * V * U ^ n)) + V₀) * ε := by
  intro H A hH hA htrace hrad
  have hAs : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  have hAz (z : Phase) : |A z| ≤ U := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hA z 0 (Nat.zero_le n)
  have hεU : ε ^ 2 * U ≤ ε := by
    simpa only [pow_two, mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hfit hε.le
  have hseg (z : Phase) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      1 + t * (ε ^ 2 * A z) ∈ Icc a b :=
    inward_initial_segment_mem_Icc (hAz z) ht (by linarith only [ha, hεU])
      (by linarith only [hb, hεU])
  refine ⟨hseg, fun z => ?_, fun k hk x θ t ht => ?_⟩
  · convert hseg z 1 (by simp) using 1
    simp only [inwardInitialHeight, one_mul, A, H]
    ring
  let f := fun y => R (1 + t * (ε ^ 2 * A y), y) - 1
  let g := fun y => (R (1 + t * (ε ^ 2 * A y), y) - R (1, y)) / ε ^ 2
  let w := fun y : Phase => R (1, y) - 1
  have hf : ContDiff ℝ ∞ f := by dsimp only [f]; fun_prop
  have hg : ContDiff ℝ ∞ g := by dsimp only [g]; fun_prop
  have hw : ContDiff ℝ ∞ w := by dsimp only [w]; fun_prop
  refine (packet_norm_iteratedFDeriv_slice_le hf k θ x).trans ?_
  rw [show f = fun y => ε ^ 2 * g y + w y by
        funext y; dsimp only [f, g, w]; field_simp [hε.ne']; ring,
    fun_iteratedFDeriv_add ((contDiff_const.mul hg).of_le (by simp)) (hw.of_le (by simp))]
  have hgj : ‖iteratedFDeriv ℝ k g (θ, x)‖ ≤ (2 : ℝ) ^ n * (U * ((n.factorial : ℝ) * V * U ^ n)) := by
    have h := norm_iteratedFDeriv_inward_quadratic_velocity_displacement_le hε hε₁ ht hU hV
      hR hAs k (θ, x) (fun j hj => hA (θ, x) j (hj.trans hk)) (fun s hs j hj => ?_)
    · refine h.trans ?_
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hV)
            (pow_le_pow_right₀ hU hk) (by positivity) (by positivity))
          (zero_le_one.trans hU)) (by positivity) (by positivity)
    · refine hrad _ ?_ _ j (hj.trans hk)
      simp only [abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ht.1, abs_of_pos hε]
      have h₀ := (mul_le_mul_of_nonneg_left (hAz (θ, x)) hε.le).trans hfit
      exact (mul_le_of_le_one_left (mul_nonneg ht.1 (mul_nonneg hε.le (abs_nonneg _))) hs.2).trans
        ((mul_le_of_le_one_left (mul_nonneg hε.le (abs_nonneg _)) ht.2).trans h₀)
  let C := (2 : ℝ) ^ n * (U * ((n.factorial : ℝ) * V * U ^ n))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hε₂ : ε ^ 2 ≤ ε := by simpa only [pow_two, one_mul] using
    mul_le_mul_of_nonneg_right hε₁ hε.le
  have hscaled := packet_norm_iteratedFDeriv_const_mul_le hg k (θ, x) (ε ^ 2) hgj
  rw [abs_of_nonneg (sq_nonneg _)] at hscaled
  exact (norm_add_le _ _).trans ((add_le_add
    (hscaled.trans (mul_le_mul_of_nonneg_right hε₂ hC)) (htrace (θ, x) k hk)).trans_eq (by
      change ε * C + V₀ * ε = (C + V₀) * ε
      ring))


/-- Mixed radial jets and the radius-one matching expansion imply the heat
trace bound on the actual cubic graph, with two extra slow derivative orders. -/
theorem exists_norm_iteratedFDeriv_inward_packet_initial_heatTrace_le (n : ℕ) (x : Plane) :
    ∃ C ≥ 0, ∀ {G R : Chart → ℝ} {Q F₀ T : Phase → ℝ} {H₀ : Plane → ℝ}
      {J ε c Gb a b U V V₀ K L : ℝ} {N Λ : ℕ},
      1 ≤ J → 0 < ε → ε ≤ 1 → 1 ≤ U → 0 ≤ V → 0 ≤ V₀ → 0 ≤ K → 0 ≤ L →
      ε * U ≤ 1 → a ≤ 1 - ε → 1 + ε ≤ b →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ F₀ → ContDiff ℝ ∞ H₀ → ContDiff ℝ ∞ T →
      (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      (∀ y, angularMean (fun θ => F₀ (θ, y)) = 0) →
      (∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z) →
      let H := inwardInitialCorrector ε c N Λ R Q
      let A := fun z => Q z + c + ε * H z
      let P := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c / 2))
      let B := (2 : ℝ) ^ (n + 2) * (U * (((n + 2).factorial : ℝ) * V * U ^ (n + 2))) + V₀
      ContDiff ℝ ∞ H →
      (∀ z, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k A z‖ ≤ U) →
      (∀ z, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y => R (1, y) - 1) z‖ ≤ V₀ * ε) →
      (∀ r, |r| ≤ 1 → ∀ z, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun p : Chart =>
        fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) (r, z)‖ ≤ V) →
      (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ K) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (θ, y)) x‖ ≤
        L * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) x‖ ≤
        C * ((2 : ℝ) ^ (n + 2) * (U * (B / 2)) + K / 2 + L) * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, hLap⟩ := exists_norm_iteratedFDeriv_inward_initial_heatTrace_laplacian_le n x
  refine ⟨C, hC, ?_⟩
  intro G R Q F₀ T H₀ J ε c Gb a b U V V₀ K L N Λ hJ hε hε₁ hU hV hV₀ hK hL
    hfit ha hb hG hR hQ hF₀ hH₀ hT hGR hQm hFm hmatch H A P B hH hAj htrace hrad hHj hTj
  have hU₀ := zero_le_one.trans hU
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨_, _, hseg⟩ := inward_packet_cubic_segment_jets (N := N) (Λ := Λ) (c := c)
    (n + 2) hε hε₁ hU hV hfit ha hb hR hQ hH hAj htrace hrad
  have hAs : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  exact hLap hJ hε hε₁ hU₀ hB hK hL hG hR hQ hH hF₀ hH₀ hT hGR hQm hFm hmatch
    (fun k hk θ => (packet_norm_iteratedFDeriv_slice_le hAs k θ x).trans (hAj (θ, x) k hk))
    (fun k hk θ => hseg k hk x θ)
    (fun k hk θ => (packet_norm_iteratedFDeriv_slice_le hH k θ x).trans (hHj θ k hk))
    hTj


/-- The radial background can be used as a global smooth chart function
while preserving its original values and its within radial derivative. -/
theorem exists_contDiff_inward_packet_radial_background {a : ℝ} {Gb : ℝ → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g Gb (Ici a) ∧
      EqOn (deriv g) (derivWithin Gb (Ici a)) (Ici a) := by
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Gb p.1) (Ici a ×ˢ univ) :=
    hGb.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  obtain ⟨G, hG, hEq, _, _⟩ := exists_contDiff_halfSpace_extension a hf
  let g := fun r => G (r, (0 : ℝ))
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_id.prodMk contDiff_const)
  have he : EqOn g Gb (Ici a) := fun r hr => hEq ⟨hr, mem_univ _⟩
  refine ⟨g, hg, he, fun r hr => ?_⟩
  rw [← ((hg.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici a r hr)), derivWithin_congr he (he hr)]

/-- Inside the inner collar, the blended velocity and the unblended
chart velocity have identical within jets on the closed radial half-line. -/
theorem iteratedFDerivWithin_inwardPacketInitialVelocity_eq_core
    {a D J : ℝ} (hD : 0 < D) (hDJ : 4 * D < J) (p : UnitSphere) (ρ : ℝ)
    {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V)
    {z : Chart} (hz : frameChartPlanarNorm z.2.2 < 3 * D) (n : ℕ) :
    iteratedFDerivWithin ℝ n (inwardPacketInitialVelocity p J D ρ Gb V)
      (Ici a ×ˢ univ) z =
    iteratedFDerivWithin ℝ n (fun w : Chart =>
      2 * fderiv ℝ V (w.2.1 - ρ • w.2.2, w.1, J⁻¹ • frameChart p J w.2.2) (0, 1, 0))
      (Ici a ×ˢ univ) z := by
  have h : inwardPacketInitialVelocity p J D ρ Gb V =ᶠ[𝓝 z] fun w : Chart =>
      2 * fderiv ℝ V (w.2.1 - ρ • w.2.2, w.1, J⁻¹ • frameChart p J w.2.2) (0, 1, 0) := by
    filter_upwards [(isOpen_lt (continuous_packetPlanarNorm.comp continuous_snd.snd)
      continuous_const).mem_nhds hz] with w hw
    have hw' : frameChartPlanarNorm w.2.2 ≤ 3 * D := le_of_lt hw
    rw [inwardPacketInitialVelocity_eq hD hDJ p ρ hGb hV, inwardSpatialTaper_eq_one hD hw',
      sub_self, zero_mul, one_mul, zero_add]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds n


/-- The quadratic profile is cut off with the same angularly independent
collar as the actual velocity. -/
@[expose] noncomputable def inwardPacketInitialQuadratic (D : ℝ) (Q : Phase → ℝ)
    (z : Phase) : ℝ :=
  inwardSpatialTaper D z.2 * Q z

/-- The quadratic collar preserves smoothness on the whole plane. -/
theorem contDiff_inwardPacketInitialQuadratic (D : ℝ) {Q : Phase → ℝ}
    (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (inwardPacketInitialQuadratic D Q) :=
  ((contDiff_inwardSpatialTaper D).comp contDiff_snd).mul hQ

/-- A cutoff acting on the slow position preserves both lifted angular
periods and the vanishing angular mean. -/
theorem inwardPacketInitialQuadratic_periodic_mean (D : ℝ) {Q : Phase → ℝ}
    (hQ : InwardPhasePeriodic Q) (hm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0) :
    InwardPhasePeriodic (inwardPacketInitialQuadratic D Q) ∧
      ∀ y, angularMean (fun θ => inwardPacketInitialQuadratic D Q (θ, y)) = 0 := by
  refine ⟨⟨fun z => ?_, fun z => ?_⟩, fun y => ?_⟩
  · rcases z with ⟨θ, y⟩
    simpa only [inwardPacketInitialQuadratic, Prod.mk_add_mk, add_zero] using
      congrArg (fun v => inwardSpatialTaper D y * v) (hQ.1 (θ, y))
  · rcases z with ⟨θ, y⟩
    simpa only [inwardPacketInitialQuadratic, Prod.mk_add_mk, add_zero] using
      congrArg (fun v => inwardSpatialTaper D y * v) (hQ.2 (θ, y))
  · simp only [inwardPacketInitialQuadratic, angularMean_const_mul, hm, mul_zero]

/-- The radius-one canceled velocity trace is the same collar blend of
the local canceled trace and the centered radial velocity. -/
theorem inwardPacketInitialVelocity_trace_sub_eq {D J : ℝ} (hD : 0 < D) (hDJ : 4 * D < J)
    (p : UnitSphere) (ρ ε : ℝ) (N : ℕ) {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    {Q : Phase → ℝ} (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) (hQ : ContDiff ℝ ∞ Q)
    (z : Phase) :
    inwardPacketInitialVelocity p J D ρ Gb V (1, z) -
        (1 + ε * fderiv ℝ (inwardPacketInitialQuadratic D Q) z (angularTime N, 0)) =
      (1 - inwardSpatialTaper D z.2) * (2 * deriv Gb 1 - 1) +
        inwardSpatialTaper D z.2 * (2 * fderiv ℝ V
          (z.1 - ρ • z.2, 1, J⁻¹ • frameChart p J z.2) (0, 1, 0) -
          (1 + ε * fderiv ℝ Q z (angularTime N, 0))) := by
  let τ := fun w : Phase => inwardSpatialTaper D w.2
  have hτ : Differentiable ℝ τ := ((contDiff_inwardSpatialTaper D).comp contDiff_snd).differentiable
    (by simp)
  have hd : fderiv ℝ τ z (angularTime N, 0) = 0 := by
    have h := (((contDiff_inwardSpatialTaper D).differentiable (by simp) z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt).fderiv
    change fderiv ℝ τ z = _ at h
    rw [h, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (inwardSpatialTaper D) z.2 0 = 0
    exact map_zero _
  rw [inwardPacketInitialVelocity_eq hD hDJ p ρ hGb hV]
  change _ - (1 + ε * fderiv ℝ (τ * Q) z (angularTime N, 0)) = _
  have hdir : fderiv ℝ (τ * Q) z (angularTime N, 0) =
      τ z * fderiv ℝ Q z (angularTime N, 0) := by
    rw [fderiv_mul (hτ z) ((hQ.differentiable (by simp)) z)]
    change τ z * fderiv ℝ Q z (angularTime N, 0) +
      Q z * fderiv ℝ τ z (angularTime N, 0) = _
    rw [hd, mul_zero, add_zero]
  rw [hdir]
  dsimp only [τ]
  ring


/-- The scaled cubic height coefficient has a jet bound from the two
profiles and the constant displacement. -/
theorem norm_iteratedFDeriv_inward_initial_height_coefficient_le
    {R : Chart → ℝ} {Q : Phase → ℝ} {ε c CQ CH : ℝ} {N Λ : ℕ}
    (hε : |ε| ≤ 1) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (z : Phase) :
    let H := inwardInitialCorrector ε c N Λ R Q
    ContDiff ℝ ∞ H →
    ‖iteratedFDeriv ℝ n Q z‖ ≤ CQ →
    ‖iteratedFDeriv ℝ n H z‖ ≤ CH →
    ‖iteratedFDeriv ℝ n (fun y => Q y + c + ε * H y) z‖ ≤ CQ + |c| + CH := by
  intro H hH hQj hHj
  have hCH := (norm_nonneg _).trans hHj
  have hc : ‖iteratedFDeriv ℝ n (fun _ : Phase => c) z‖ ≤ |c| := by
    cases n with
    | zero => simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, le_refl]
    | succ n => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, abs_nonneg]
  rw [fun_iteratedFDeriv_add ((hQ.add contDiff_const).of_le (by simp))
    ((contDiff_const.mul hH).of_le (by simp)),
    fun_iteratedFDeriv_add (hQ.of_le (by simp)) contDiff_const]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hQj hc))
    ((packet_norm_iteratedFDeriv_const_mul_le hH n z ε hHj).trans
      (mul_le_of_le_one_left hCH hε)))


/-- The unit window in the scaled radial coordinate lies inside the
common history's near-one slab. -/
theorem inward_packet_scaled_radius_mem_near_one {ε r : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : |r| ≤ 1) :
    1 + ε * r ∈ Icc (1 - ε ^ (1 / 8 : ℝ)) (1 + ε ^ (1 / 8 : ℝ)) := by
  have he : ε ≤ ε ^ (1 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have h : |ε * r| ≤ ε ^ (1 / 8 : ℝ) := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le hr).trans he
  exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩


namespace InwardSequenceStage

open SlowProfile

/-- On the inner collar the blended velocity has the same closed-half-line
jets as the common history's actual velocity in slow-first chart coordinates. -/
theorem iteratedFDerivWithin_inward_packet_initial_velocity_eq_actual
    {a aStar J D d δ ε : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (hδ : 0 < δ) (hδJ : 4 * δ < J) (k : Fin P.count)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    {z : ℝ × InwardTraceParameters} (hz : frameChartPlanarNorm z.2.1 < 3 * δ) (n : ℕ) :
    iteratedFDerivWithin ℝ n
        (fun w : ℝ × InwardTraceParameters => inwardPacketInitialVelocity
          (P.centers k) J δ ((Λ : ℝ) / (A.P : ℝ) / ε) g V (w.1, (w.2.2, w.2.1)))
        (Ici a ×ˢ univ) z =
      iteratedFDerivWithin ℝ n (inwardActualChartVelocity P A ε k V) (Ici a ×ˢ univ) z := by
  let B := fun w : ℝ × InwardTraceParameters => inwardPacketInitialVelocity
    (P.centers k) J δ ((Λ : ℝ) / (A.P : ℝ) / ε) g V (w.1, (w.2.2, w.2.1))
  have h : B =ᶠ[𝓝 z] inwardActualChartVelocity P A ε k V := by
    filter_upwards [(isOpen_lt (continuous_packetPlanarNorm.comp continuous_snd.fst)
      continuous_const).mem_nhds hz] with w hw
    have hw' : frameChartPlanarNorm w.2.1 ≤ 3 * δ := le_of_lt hw
    dsimp only [B]
    rw [inwardPacketInitialVelocity_eq hδ hδJ (P.centers k) _ hg hV,
      inwardSpatialTaper_eq_one hδ hw', sub_self, zero_mul, one_mul, zero_add]
    rfl
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds n

/-- The inner collar transfers the actual radius-one and mixed trace jets
to the blended velocity, with the starting slice included. -/
theorem inwardActualTraceJet_inward_packet_initial_velocity_eq
    {a aStar J D d δ ε : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (hδ : 0 < δ) (hδJ : 4 * δ < J) (k : Fin P.count)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    {t : ℝ} {z : InwardTraceParameters} (hz : frameChartPlanarNorm z.1 < 3 * δ)
    (j : ℕ) {n : ℕ} (w : Fin n → InwardTraceParameters) :
    inwardActualTraceJet a
      (fun p : ℝ × InwardTraceParameters => inwardPacketInitialVelocity
        (P.centers k) J δ ((Λ : ℝ) / (A.P : ℝ) / ε) g V (p.1, (p.2.2, p.2.1)))
      j w t z =
    inwardActualTraceJet a (inwardActualChartVelocity P A ε k V) j w t z := by
  have he := iteratedFDerivWithin_inward_packet_initial_velocity_eq_actual
    (a := a) (ε := ε) P A hδ hδJ k hg hV (z := (t, z)) hz (n + j)
  exact congrArg (fun L : ContinuousMultilinearMap ℝ
    (fun _ : Fin (n + j) => ℝ × InwardTraceParameters) ℝ =>
      L (Fin.append (fun i => (0, w i)) (fun _ : Fin j => (1, 0)))) he

/-- The blended chart velocity has exactly the within jets of the radial
background and local slow and fast potential sums on the untapered core. -/
theorem iteratedFDerivWithin_inward_packet_initial_velocity_eq_radial
    {a aStar J D d δ ε K : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ)
    (hδ : 0 < δ) (hδJ : 4 * δ < J)
    {Gb g : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hg : ContDiff ℝ ∞ g)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : Plane × ℝ × Space → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVjet : ∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V)
      (iteratedFDerivWithin ℝ m
        (fun p => S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1))
        (univ ×ˢ (Ici a ×ˢ univ))) (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (z : ℝ × InwardTraceParameters) (ht : a ≤ z.1)
    (hK : 0 < K) (htK : z.1 < K / 4) (hy : z.2.1 ∈ frameChartDisk J)
    (hx : dist (frameChartDirection (P.centers k) J z.2.1) (P.centers k) < 3 * D / J)
    (hz : frameChartPlanarNorm z.2.1 < 3 * δ) (n : ℕ) :
    let G := fun w : ℝ × InwardTraceParameters => Gb w.1 +
      ((∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) *
        (inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
          (fun q => ((S.slow () m).value q : ℂ)) (w.1, w.2.1)).re) +
        ∑ m ∈ Finset.range (r + 3), ε ^ (m + 2) * inwardPhysicalAxial ε
          (fastTrace (a := fun _ : Unit => a) (fun _ : Unit => P) A.d (u := ()) S k m) w)
    iteratedFDerivWithin ℝ n
      (fun w : ℝ × InwardTraceParameters => inwardPacketInitialVelocity
        (P.centers k) J δ ((Λ : ℝ) / (A.P : ℝ) / ε) g V (w.1, (w.2.2, w.2.1)))
      (Ici a ×ˢ univ) z =
    iteratedFDerivWithin ℝ n (inwardGraphRadial a G) (Ici a ×ˢ univ) z := by
  intro G
  have he := iteratedFDerivWithin_inward_packet_initial_velocity_eq_actual
    (a := a) (ε := ε) P A hδ hδJ k hg hV hz n
  exact he.trans (iteratedFDerivWithin_inwardActualChartVelocity_eq
    (ε := ε) (K := K) P A S r hGb hF hVjet k z ht hK htK hy hx n)

end InwardSequenceStage

end NLW
