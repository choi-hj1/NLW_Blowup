module

public import NLW.Acoustic.VanishCloseRayGeomData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tangency on bounded magnitudes

Lemma 7.5, for the rays whose magnitude at the tested parameter is bounded below by a numerical
constant. The ray is stopped at its exit from `κ ≤ A + 1`, so that the round coordinates of the
center of the ball are not used.

* `RayGeomWindow`: the numerical budgets of the window of length `T`.
* `RayGeomControlled.half_lt_abs_cosine_of_slab`: `1/2 < |n|` where `κ ≤ 2` and `k ≥ c₅`, when the
  magnitude is bounded by a numerical constant on the slab `κ ≤ A + 1`.
* `RayGeomControlled.half_lt_abs_cosine`: the case of a bound along the whole ray.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The budgets of Lemma 7.5 on a window of length `T`, for the constant `B` of (7.18), controls
bounded by `V`, magnitudes at most `k`, angular momentum of size `c₁` and `C_r ≤ - cA ε² / α` off
the packets. -/
structure RayGeomWindow (α ε Λ J B V k c₁ cA d T : ℝ) : Prop where
  nonneg : 0 ≤ T
  travel : 2 * d ≤ c₁ / (2 * B * k * √α) * T
  impulse : (B ^ 3 / (2 * Λ) + ((1 + V) * (B * (2 * (1 + B ^ 2)) + B ^ 2) + V * B) * √α +
    (B ^ 2 + (1 + V) * B) * B / J) * k / √α * T ≤ c₁ / 100
  drift : (1 + V) * B ≤ c₁ / (100 * B * k * √α)
  error : ((1 + V) * (B * (2 * (1 + B ^ 2)) + B ^ 2) + V * (2 * (1 + B ^ 2))) * k * √α ≤
    cA * ε ^ 2 * c₁ ^ 2 / (4 * k)
  separation : 80 * k * (B ^ 2 + (1 + V) * B) * (2 * (1 + B ^ 2) * k) * √α <
    cA * ε ^ 2 * c₁ ^ 2 * d

variable {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c A δ V kMax kBig c₁ c₅ T : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}
  {γ : ℝ → RayT} {v : ℝ → ℝ}

/-- Lemma 7.5 at a parameter where `κ ≤ 2` and `k ≥ c₅`, with `c₅` numerical: the outer direction
cosine is larger than `1/2` in absolute value. The constants `c₁` and `A` depend on `c₅`, `C` and
the bound `kMax` of the magnitude on the slab `κ ≤ A + 1`. The bound `kBig` of the magnitude along
the whole ray does not enter the constants. The window budgets `RayGeomWindow` and the conditions
`hsize`, `hforce` on `c₁` are hypotheses. -/
theorem RayGeomControlled.half_lt_abs_cosine_of_slab (h : RayGeomControlled S δ V kBig γ v)
    (hslabk : ∀ t, rayGeomKappa α L (γ t).2.1 ≤ A + 1 → S.k (γ t) ≤ kMax)
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (hr : RayGeomRange α L K ε Λ C c (A + 1)) (hA : 2 < A) (hδ : |δ| ≤ 1) (hV : 0 ≤ V)
    (hd₀ : 0 < d) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅)
    (hsize : C * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hforce : kMax ^ 2 < 1 / (12 * C) * (1 + A) * c₁ ^ 2)
    (hw : RayGeomWindow α ε Λ (nullSphereRadius (α * L)) (rayOuterConst C (A + 1)) V kMax c₁
      (min c 1 / (4 * C ^ 3)) d T)
    (hκ₀ : rayGeomKappa α L (γ 0).2.1 ≤ 2) (hk₀ : c₅ ≤ S.k (γ 0)) :
    1 / 2 < |S.pathCosine (pathOuterCoordinate f) (γ 0)| := by
  let J := nullSphereRadius (α * L)
  have hJ : 0 < J := hr.radius_pos
  have hC : 0 < C := one_pos.trans_le hr.one_le_C
  have hkap : Continuous fun t ↦ rayGeomKappa α L (γ t).2.1 :=
    hr.continuous_kappa.comp h.continuous.snd.fst
  obtain ⟨s, hs, hslab, hexit⟩ := exists_first_slab_exit hkap (A := A + 1) hw.nonneg
    (by linarith only [hκ₀, hA])
  let x : ℝ → RayT := fun t ↦ γ (rayGeomClamp s t)
  have hx₀ : x 0 = γ 0 := congrArg γ (rayGeomClamp_eq ⟨le_rfl, hs.1⟩)
  have hκx (t : ℝ) : rayGeomKappa α L (x t).2.1 ≤ A + 1 := hslab _ (rayGeomClamp_mem hs.1 t)
  have hne (t : ℝ) : (x t).2.1 ≠ 0 := hr.ne_zero (hκx t)
  have hne' (t : ℝ) (ht : t ∈ Icc 0 s) : (γ t).2.1 ≠ 0 := hr.ne_zero (hslab t ht)
  let Y : ℝ → Metric.sphere (0 : Space) J := fun t ↦
    ⟨rayGeomSphere J (x t), mem_sphere_zero_iff_norm.mpr (norm_rayGeomSphere hJ.le (hne t))⟩
  have hcoeff (t : ℝ) := hd.state_coeff hr (h.phase (rayGeomClamp s t))
    (h.position (rayGeomClamp s t)) (hκx t)
  have hmag (t : ℝ) : (rayGeomStateJet α J S.Ω f (x t)).magnitude α
      (rayGeomTau f (x t), rayGeomEta α J f (x t)) = S.k (x t) :=
    hd.symbols.magnitude_state hr.α_pos hJ (h.phase _)
      (closedBall_subset_closedBall hd.radius_lt.le (h.position _)) (hne t)
  have hcos : (rayGeomStateJet α J S.Ω f (x 0)).cosine α
      (rayGeomTau f (x 0), rayGeomEta α J f (x 0)) =
        S.pathCosine (pathOuterCoordinate f) (x 0) :=
    hd.symbols.cosine_state hr.α_pos hJ (h.phase _)
      (closedBall_subset_closedBall hd.radius_lt.le (h.position _)) (hne 0)
  obtain ⟨hacτ, hacη, hacY⟩ := h.stopped_round_ac (α := α) (J := J) hd.symbols hd.radius_lt hs.1
    hne' T
  have hkMax : 0 < kMax :=
    (h.magnitude_pos 0).trans_le (hslabk 0 (by linarith only [hκ₀, hA]))
  have hκ₀' : rayGeomKappa α L (x 0).2.1 ≤ 2 := by rw [hx₀]; exact hκ₀
  rw [← hx₀, ← hcos]
  refine packet_ray_cosine_gt_of_control (δ := δ) (V := V) (c₅ := c₅) (A := A) (kMax := kMax)
    (Cgrowth := 1 / (12 * C)) (ε := ε) (cA := min c 1 / (4 * C ^ 3)) (d := d) (T := T)
    (B := rayOuterConst C (A + 1)) (Λ := Λ)
    (fun t ↦ rayGeomStateJet α J S.Ω f (x t)) (fun t ↦ rayGeomTau f (x t))
    (fun t ↦ rayGeomKappa α L (x t).2.1) v (fun t ↦ rayGeomEta α J f (x t)) Y center
    hr.α_pos hr.α_lt.le (one_pos.trans_le hr.one_le_Λ) hJ
    (one_le_rayOuterConst hr.one_le_C hr.two_le) hV hδ hc₁ hc₅ hkMax
    (div_pos (lt_min hr.c_pos one_pos) (by positivity)) hd₀ hw.nonneg hA le_rfl hκ₀'
    ((hcoeff 0).2.1 hκ₀') hsize
    ((hkap.comp (continuous_rayGeomClamp s)).continuousOn) hacτ hacη hd.separated
    (ae_restrict_of_ae h.control) (fun t _ _ ↦ ?_) (fun t _ _ ↦ (hcoeff t).1.growth) hforce
    (fun t _ _ hO ↦ (hcoeff t).2.2 (Y t) rfl hO) (fun t _ _ ↦ ?_) ?_ ?_ hacY hw.travel
    hw.impulse hw.drift hw.error hw.separation
  · have hj := (hcoeff t).1
    exact ⟨hj.b_le, hj.b_sub, hj.C_lower, hj.C_upper, hj.U_le, hj.Cy_le, hj.byy_le, hj.Uy_le,
      hj.br_le, hj.Ur_le⟩
  · rw [hmag]
    exact ⟨h.magnitude_pos _, hslabk _ (hκx t)⟩
  · rw [hmag, hx₀]
    exact hk₀
  · have hae : ∀ᵐ t ∂volume, t ≠ 0 ∧ t ≠ s ∧ t ≠ T := by
      refine (Measure.ae_ne volume 0).and ((Measure.ae_ne volume s).and (Measure.ae_ne volume T))
    filter_upwards [ae_restrict_of_ae
      (h.stopped_round_equations hd.symbols hd.radius_lt hr.α_pos hJ hne'),
      ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t ht hn hT hκt
    refine ht ⟨lt_of_le_of_ne hT.1 hn.1.symm, ?_⟩
    by_contra! hst
    have hx : x t = γ s := congrArg γ (rayGeomClamp_of_le hs.1 hst)
    have hsT : s < T := hst.trans_lt (lt_of_le_of_ne hT.2 hn.2.2)
    have h₁ : rayGeomKappa α L (γ s).2.1 = A + 1 := hexit hsT
    rw [← hx] at h₁
    linarith only [h₁, hκt]

/-- Lemma 7.5 at a parameter where `κ ≤ 2` and `k ≥ c₅`, for a ray whose magnitude is at most
`kMax`, under the same budgets as `half_lt_abs_cosine_of_slab`. -/
theorem RayGeomControlled.half_lt_abs_cosine (h : RayGeomControlled S δ V kMax γ v)
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (hr : RayGeomRange α L K ε Λ C c (A + 1)) (hA : 2 < A) (hδ : |δ| ≤ 1) (hV : 0 ≤ V)
    (hd₀ : 0 < d) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅)
    (hsize : C * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hforce : kMax ^ 2 < 1 / (12 * C) * (1 + A) * c₁ ^ 2)
    (hw : RayGeomWindow α ε Λ (nullSphereRadius (α * L)) (rayOuterConst C (A + 1)) V kMax c₁
      (min c 1 / (4 * C ^ 3)) d T)
    (hκ₀ : rayGeomKappa α L (γ 0).2.1 ≤ 2) (hk₀ : c₅ ≤ S.k (γ 0)) :
    1 / 2 < |S.pathCosine (pathOuterCoordinate f) (γ 0)| :=
  h.half_lt_abs_cosine_of_slab (fun t _ ↦ h.magnitude_le t) hd hr hA hδ hV hd₀ hc₁ hc₅ hsize hforce
    hw hκ₀ hk₀

end NLW
