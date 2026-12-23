module

public import NLW.Acoustic.FinitePhysicalTensorSolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Profiles with a fast phase on the lifted section

Section 4.1, (4.6). The outgoing profiles depend on `ε` through a translation of the angle alone. A
profile `F (κ, x, φ)` which is independent of `ε` is evaluated at a capped radius and at the phase
`ℓ θ + ε⁻¹ (A x - Φ κ)`. Its derivatives in `ε ∂_κ`, in the angles and in `ε ∂_x` are therefore
bounded by those of `F`, uniformly in `ε`.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

section Cap

/-- The bump whose integral is the capped radius: it is one on
`[-1/2 - η, 1 + η]` and vanishes off `[-1/2 - 2 η, 1 + 2 η]`. -/
def outerGlobalCapBump (η : ℝ) (hη : 0 < η) : ContDiffBump (1 / 4 : ℝ) :=
  ⟨3 / 4 + η, 3 / 4 + 2 * η, by positivity, by linarith⟩

/-- A smooth map of the radius, equal to the identity near `[-1/2, 1]`, with
derivative in `[0, 1]` and values in `[-1/2 - 2 η, 1 + 2 η]`. It supplies the
extension of the outgoing profiles beyond the transition. -/
def outerGlobalCap (η : ℝ) (hη : 0 < η) (κ : ℝ) : ℝ :=
  1 / 4 + ∫ t in (1 / 4 : ℝ)..κ, outerGlobalCapBump η hη t

variable {η : ℝ} (hη : 0 < η)

theorem hasDerivAt_outerGlobalCap (κ : ℝ) :
    HasDerivAt (outerGlobalCap η hη) (outerGlobalCapBump η hη κ) κ :=
  ((outerGlobalCapBump η hη).continuous.integral_hasStrictDerivAt _ κ).hasDerivAt.const_add _

theorem deriv_outerGlobalCap : deriv (outerGlobalCap η hη) = outerGlobalCapBump η hη :=
  funext fun κ => (hasDerivAt_outerGlobalCap hη κ).deriv

theorem contDiff_outerGlobalCap : ContDiff ℝ ∞ (outerGlobalCap η hη) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun κ => (hasDerivAt_outerGlobalCap hη κ).differentiableAt, ?_⟩
  rw [deriv_outerGlobalCap]
  exact (outerGlobalCapBump η hη).contDiff

theorem deriv_outerGlobalCap_mem_Icc (κ : ℝ) :
    deriv (outerGlobalCap η hη) κ ∈ Icc (0 : ℝ) 1 := by
  rw [deriv_outerGlobalCap]
  exact ⟨(outerGlobalCapBump η hη).nonneg, (outerGlobalCapBump η hη).le_one⟩

theorem deriv_outerGlobalCap_eq_one {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) :
    deriv (outerGlobalCap η hη) κ = 1 := by
  rw [deriv_outerGlobalCap]
  apply (outerGlobalCapBump η hη).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(3 / 4 + η) ≤ κ - 1 / 4 ∧ κ - 1 / 4 ≤ 3 / 4 + η
  constructor <;> linarith [hκ.1, hκ.2]

theorem outerGlobalCap_eq {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) :
    outerGlobalCap η hη κ = κ := by
  have h : ∫ t in (1 / 4 : ℝ)..κ, outerGlobalCapBump η hη t = ∫ _ in (1 / 4 : ℝ)..κ, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (-(1 / 2) : ℝ) 1 :=
      (uIcc_subset_Icc (by norm_num : (1 / 4 : ℝ) ∈ Icc (-(1 / 2) : ℝ) 1) hκ) ht
    rw [← deriv_outerGlobalCap]
    exact deriv_outerGlobalCap_eq_one hη ht'
  rw [outerGlobalCap, h, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem outerGlobalCap_mem_Icc (κ : ℝ) :
    outerGlobalCap η hη κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η) := by
  set c := outerGlobalCap η hη with hc
  have hmono : Monotone c := monotone_of_deriv_nonneg
    (contDiff_outerGlobalCap hη |>.differentiable (by simp))
    fun x => (deriv_outerGlobalCap_mem_Icc hη x).1
  have hbase : c (1 / 4) = 1 / 4 := outerGlobalCap_eq hη (by norm_num)
  have hdist (a : ℝ) : |c a - c (1 / 4)| ≤ |a - 1 / 4| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := c) (C := 1)
      (s := univ) (fun x _ => (contDiff_outerGlobalCap hη).differentiable (by simp) x)
      (fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (deriv_outerGlobalCap_mem_Icc hη x).1]
        exact (deriv_outerGlobalCap_mem_Icc hη x).2) convex_univ (mem_univ (1 / 4)) (mem_univ a)
    simpa only [one_mul, Real.norm_eq_abs] using h
  have hzero (t : ℝ) (ht : 3 / 4 + 2 * η ≤ |t - 1 / 4|) : deriv c t = 0 := by
    rw [hc, deriv_outerGlobalCap]
    exact (outerGlobalCapBump η hη).zero_of_le_dist (by rw [Real.dist_eq]; exact ht)
  have hr : c (1 + 2 * η) ≤ 1 + 2 * η := by
    have h := (abs_le.mp (hdist (1 + 2 * η))).2
    rw [hbase, abs_of_nonneg (by linarith)] at h
    linarith
  have hl : -(1 / 2) - 2 * η ≤ c (-(1 / 2) - 2 * η) := by
    have h := (abs_le.mp (hdist (-(1 / 2) - 2 * η))).1
    rw [hbase, abs_of_nonpos (by linarith)] at h
    linarith
  have hdiff : Differentiable ℝ c := (contDiff_outerGlobalCap hη).differentiable (by simp)
  constructor
  · rcases le_total (-(1 / 2) - 2 * η) κ with h | h
    · exact hl.trans (hmono h)
    · have he : c κ = c (-(1 / 2) - 2 * η) := by
        refine (convex_Iic (-(1 / 2) - 2 * η)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          hdiff.differentiableOn (fun t ht => ?_) h (mem_Iic.mpr le_rfl)
        rw [(hdiff t).fderivWithin ((uniqueDiffOn_Iic _) t ht)]
        ext
        have ht' : t ≤ -(1 / 2) - 2 * η := ht
        change fderiv ℝ c t 1 = 0
        rw [fderiv_apply_one_eq_deriv]
        exact hzero t (by rw [abs_of_nonpos (by linarith)]; linarith)
      rw [he]
      exact hl
  · rcases le_total κ (1 + 2 * η) with h | h
    · exact (hmono h).trans hr
    · have he : c κ = c (1 + 2 * η) := by
        refine (convex_Ici (1 + 2 * η)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          hdiff.differentiableOn (fun t ht => ?_) h (mem_Ici.mpr le_rfl)
        rw [(hdiff t).fderivWithin ((uniqueDiffOn_Ici _) t ht)]
        ext
        have ht' : 1 + 2 * η ≤ t := ht
        change fderiv ℝ c t 1 = 0
        rw [fderiv_apply_one_eq_deriv]
        exact hzero t (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [he]
      exact hr

end Cap

section Phase

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The arguments of an `ε`-independent profile: the capped radius `c κ`, the
position, and the phase `ℓ θ + ε⁻¹ (A x - ψ κ) + φ₀`. -/
@[expose] def outerGlobalPhasePoint (ε : ℝ) (c : ℝ → ℝ) (ψ : ℝ → V) (ℓ : Angles →L[ℝ] V)
    (A : Space →L[ℝ] V) (φ₀ : V) (x : Phys) : ℝ × Space × V :=
  (c x.1, x.2.2, ℓ x.2.1 + ε⁻¹ • (A x.2.2 - ψ x.1) + φ₀)

variable {ε : ℝ} {c : ℝ → ℝ} {ψ : ℝ → V} {ℓ : Angles →L[ℝ] V} {A : Space →L[ℝ] V} {φ₀ : V}

theorem contDiff_outerGlobalPhasePoint (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (outerGlobalPhasePoint ε c ψ ℓ A φ₀) := by
  unfold outerGlobalPhasePoint
  exact (hc.comp contDiff_fst).prodMk (contDiff_snd.snd.prodMk
    (((ℓ.contDiff.comp contDiff_snd.fst).add
      (((A.contDiff.comp contDiff_snd.snd).sub (hψ.comp contDiff_fst)).const_smul ε⁻¹)).add
        contDiff_const))

/-- The chain rule along the phase map. The factor `ε⁻¹` occurs only in the
phase, for derivatives in the radius and in position. -/
theorem fderiv_comp_outerGlobalPhasePoint (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ)
    {F : ℝ × Space × V → ℝ} {x : Phys}
    (hF : DifferentiableAt ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x)) (v : Phys) :
    fderiv ℝ (fun z => F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ z)) x v =
      fderiv ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x)
        (deriv c x.1 * v.1, v.2.2, ℓ v.2.1 + ε⁻¹ • (A v.2.2 - v.1 • deriv ψ x.1)) := by
  have hx1 : HasDerivAt (fun t : ℝ => x.1 + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add x.1
  have hline {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] V) (a b : W) :
      HasDerivAt (fun t : ℝ => L (a + t • b)) (L b) 0 := by
    have h : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
    exact L.hasFDerivAt.comp_hasDerivAt 0 h
  have hcd : HasDerivAt (fun t : ℝ => c (x.1 + t * v.1)) (deriv c x.1 * v.1) 0 :=
    ((hc.differentiable (by simp) x.1).hasDerivAt).comp_of_eq 0 hx1 (by simp)
  have hψd : HasDerivAt (fun t : ℝ => ψ (x.1 + t * v.1)) (v.1 • deriv ψ x.1) 0 :=
    ((hψ.differentiable (by simp) x.1).hasDerivAt).scomp_of_eq 0 hx1 (by simp)
  have hx3 : HasDerivAt (fun t : ℝ => x.2.2 + t • v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v.2.2).const_add x.2.2
  have hpt : HasDerivAt (fun t : ℝ => outerGlobalPhasePoint ε c ψ ℓ A φ₀ (x + t • v))
      (deriv c x.1 * v.1, v.2.2, ℓ v.2.1 + ε⁻¹ • (A v.2.2 - v.1 • deriv ψ x.1)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => ℓ (x.2.1 + t • v.2.1) +
        ε⁻¹ • (A (x.2.2 + t • v.2.2) - ψ (x.1 + t * v.1)) + φ₀)
        (ℓ v.2.1 + ε⁻¹ • (A v.2.2 - v.1 • deriv ψ x.1)) 0 :=
      ((hline ℓ x.2.1 v.2.1).fun_add
        (((hline A x.2.2 v.2.2).fun_sub hψd).fun_const_smul ε⁻¹)).add_const φ₀
    exact hcd.prodMk (hx3.prodMk h3)
  have hG : DifferentiableAt ℝ (fun z => F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ z)) x :=
    hF.comp x ((contDiff_outerGlobalPhasePoint hc hψ).differentiable (by simp) x)
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h1 := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have h2 := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpt (by simp)
  exact h1.unique h2

/-- The bound for the derivative in the radius, multiplied by `ε`. -/
theorem abs_mul_fderiv_outerGlobalPhase_radial_le (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ)
    {F : ℝ × Space × V → ℝ} {x : Phys} {C K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hF : DifferentiableAt ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x))
    (hD : ‖fderiv ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x)‖ ≤ C)
    (hc₁ : |deriv c x.1| ≤ 1) (hK : ‖deriv ψ x.1‖ ≤ K) :
    |ε * fderiv ℝ (fun z => F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ z)) x (1, (0, 0), 0)| ≤
      C * (1 + K) := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  rw [fderiv_comp_outerGlobalPhasePoint hc hψ hF, ← smul_eq_mul, ← map_smul, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_of_opNorm_le _ hD _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hD)
  have hz : ((0, 0) : Angles) = 0 := rfl
  simp only [hz, map_zero, zero_add, zero_sub, one_smul, mul_one, Prod.smul_mk, smul_neg,
    smul_zero, smul_smul, mul_inv_cancel₀ hε.ne', Prod.norm_def, norm_zero, norm_neg]
  refine max_le ?_ (max_le (by linarith) (by linarith))
  rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
  have := mul_le_mul hε₁ hc₁ (abs_nonneg _) zero_le_one
  linarith

/-- The bound for the derivatives in position, multiplied by `ε`. -/
theorem abs_mul_fderiv_outerGlobalPhase_space_le (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ)
    {F : ℝ × Space × V → ℝ} {x : Phys} {C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hF : DifferentiableAt ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x))
    (hD : ‖fderiv ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x)‖ ≤ C) (v : Space) (hv : ‖v‖ = 1) :
    |ε * fderiv ℝ (fun z => F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ z)) x (0, (0, 0), v)| ≤
      C * (1 + ‖A‖) := by
  rw [fderiv_comp_outerGlobalPhasePoint hc hψ hF, ← smul_eq_mul, ← map_smul, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_of_opNorm_le _ hD _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hD)
  have hz : ((0, 0) : Angles) = 0 := rfl
  simp only [hz, map_zero, zero_add, zero_smul, sub_zero, mul_zero, Prod.smul_mk, smul_smul,
    mul_inv_cancel₀ hε.ne', one_smul, smul_zero, Prod.norm_def, norm_zero]
  have hA : ‖A v‖ ≤ ‖A‖ := by simpa [hv] using A.le_opNorm v
  refine max_le (by positivity) (max_le ?_ (hA.trans (by linarith)))
  rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos hε]
  linarith [norm_nonneg A]

/-- The derivative in the angles does not see `ε`. -/
theorem fderiv_outerGlobalPhase_angle (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ)
    {F : ℝ × Space × V → ℝ} {x : Phys}
    (hF : DifferentiableAt ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x)) (Ω : Angles) :
    fderiv ℝ (fun z => F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ z)) x (0, Ω, 0) =
      fderiv ℝ F (outerGlobalPhasePoint ε c ψ ℓ A φ₀ x) (0, 0, ℓ Ω) := by
  rw [fderiv_comp_outerGlobalPhasePoint hc hψ hF]
  simp

end Phase

section Bounds

/-- A profile which is smooth on a compact range of radii, vanishes for
positions off a ball and is periodic in the scalar phase has globally bounded
value and derivative over that range. -/
theorem exists_bound_outerGlobal_periodic_profile {F : ℝ × Space × ℝ → ℝ} {a b r T : ℝ}
    (hT : 0 < T) (hF : ∀ κ ∈ Icc a b, ∀ x φ, ContDiffAt ℝ ∞ F (κ, x, φ))
    (hzero : ∀ κ x φ, r ≤ ‖x‖ → F (κ, x, φ) = 0)
    (hper : ∀ κ ∈ Icc a b, ∀ x φ, (fun z : ℝ × Space × ℝ => F (z + (0, 0, T))) =ᶠ[𝓝 (κ, x, φ)] F) :
    ∃ C ≥ (0 : ℝ), ∀ κ ∈ Icc a b, ∀ x φ,
      |F (κ, x, φ)| ≤ C ∧ ‖fderiv ℝ F (κ, x, φ)‖ ≤ C := by
  let S : Set (ℝ × Space × ℝ) := Icc a b ×ˢ Metric.closedBall 0 r ×ˢ Icc 0 T
  have hS : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn
    (fun p hp => (hF p.1 hp.1 p.2.1 p.2.2).continuousAt.continuousWithinAt)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (f := fderiv ℝ F)
    (fun p hp => ((hF p.1 hp.1 p.2.1 p.2.2).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
  -- the pair of value and derivative is periodic in the phase
  have hstep (κ : ℝ) (hκ : κ ∈ Icc a b) (x : Space) (φ : ℝ) :
      F (κ, x, φ + T) = F (κ, x, φ) ∧ fderiv ℝ F (κ, x, φ + T) = fderiv ℝ F (κ, x, φ) := by
    have h := hper κ hκ x φ
    have he : ((κ, x, φ) : ℝ × Space × ℝ) + (0, 0, T) = (κ, x, φ + T) := by simp
    refine ⟨by simpa only [he] using h.eq_of_nhds, ?_⟩
    have hd := h.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp_add_right, he] at hd
  intro κ hκ x φ
  by_cases hx : ‖x‖ ≤ r
  · have hp0 : Function.Periodic (fun u => F (κ, x, u)) T := fun u => (hstep κ hκ x u).1
    have hp1 : Function.Periodic (fun u => fderiv ℝ F (κ, x, u)) T := fun u => (hstep κ hκ x u).2
    let u := φ - toIcoDiv hT 0 φ • T
    have hu : u ∈ Icc 0 T := Ico_subset_Icc_self
      (by simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hT 0 φ)
    have hmem : ((κ, x, u) : ℝ × Space × ℝ) ∈ S :=
      ⟨hκ, by simpa using hx, hu⟩
    have e0 : F (κ, x, u) = F (κ, x, φ) := hp0.sub_zsmul_eq _
    have e1 : fderiv ℝ F (κ, x, u) = fderiv ℝ F (κ, x, φ) := hp1.sub_zsmul_eq _
    rw [← e0, ← e1]
    exact ⟨(hC₀ _ hmem).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₁ _ hmem).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hx' : r < ‖x‖ := lt_of_not_ge hx
    have hev : F =ᶠ[𝓝 (κ, x, φ)] fun _ => 0 := by
      have hc : ContinuousAt (fun z : ℝ × Space × ℝ => ‖z.2.1‖) (κ, x, φ) := by fun_prop
      filter_upwards [hc.eventually (lt_mem_nhds hx')] with z hz
      exact hzero z.1 z.2.1 z.2.2 hz.le
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    simp

end Bounds

end NLW
