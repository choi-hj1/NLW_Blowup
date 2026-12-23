module

public import NLW.Acoustic.VanishCloseRayGeomOuterCoeff
public import NLW.Acoustic.VanishCloseReadoutPaths
public import NLW.Acoustic.VanishClosePathEstPacket

import NLW.Acoustic.VanishCloseHighFacePaths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlled rays of the limiting symbols

(7.2). The structure `RayGeomControlled` collects what the geometric lemmas use of a complete
controlled ray: the states lie over the closed ball, the magnitude is positive and bounded, the path
is locally absolutely continuous and satisfies (7.2) almost everywhere with a bounded control. It is
invariant under translation of the parameter. A positive dilation of the covectors rescales the
magnitude bound `kMax`; here only the dilation by `1 / lo` is proved.

* `rayGeomControlled_of_box`: the paths over a magnitude box, dilated by the inverse of its lower
  magnitude, are controlled rays with magnitudes in `[1, M]`.
* `absolutelyContinuousOnInterval_comp_of_contDiffAt`: coordinates of the path.
* `exists_first_slab_exit`: the first exit time from a slab `κ ≤ A`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

/-- Absolute continuity is preserved by a monotone reparametrization which does not increase
distances, such as a translation or the stopping `t ↦ min t s`. -/
theorem absolutelyContinuousOnInterval_comp_monotone {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {g : ℝ → ℝ} (hg : Monotone g) (hg₁ : ∀ s t, dist (g s) (g t) ≤ dist s t)
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f (g a) (g b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (g t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
  refine h (E.1, fun i ↦ (g (E.2 i).1, g (E.2 i).2)) ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    ((Finset.sum_le_sum fun i _ ↦ hg₁ _ _).trans_lt hsum)
  · obtain ⟨h₁, h₂⟩ := hE.1 i hi
    exact ⟨hg.image_uIcc_subset ⟨_, h₁, rfl⟩, hg.image_uIcc_subset ⟨_, h₂, rfl⟩⟩
  · have hd := hE.2 hi hj hij
    simp only [Function.onFun, uIoc, Ioc_disjoint_Ioc] at hd ⊢
    simpa only [hg.map_min, hg.map_max] using hg hd

variable {R : ℝ}

/-- A complete controlled ray of (7.2) over the closed ball of radius `R`, with magnitudes in `(0,
kMax]` and control bounded by `V`. -/
structure RayGeomControlled (S : GraphJoinPlateauLimitSymbols R) (δ V kMax : ℝ) (γ : ℝ → RayT)
    (v : ℝ → ℝ) : Prop where
  phase : ∀ t, (γ t).1 ∈ torusPhaseSet
  position : ∀ t, (γ t).2.1 ∈ closedBall (0 : Space) R
  magnitude_pos : ∀ t, 0 < S.k (γ t)
  magnitude_le : ∀ t, S.k (γ t) ≤ kMax
  ac : ∀ a b, AbsolutelyContinuousOnInterval γ a b
  motion : ∀ᵐ t ∂volume, HasDerivAt γ (torusRayVelocity S.k S.mom S.Ω δ (γ t) (v t)) t
  control : ∀ᵐ t ∂volume, |v t| ≤ V

namespace RayGeomControlled

variable {S : GraphJoinPlateauLimitSymbols R} {δ V kMax : ℝ} {γ : ℝ → RayT} {v : ℝ → ℝ}

theorem continuous (h : RayGeomControlled S δ V kMax γ v) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦
    (h.ac (t - 1) (t + 1)).continuousOn.continuousAt (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith))

/-- Translation of the parameter. -/
theorem shift (h : RayGeomControlled S δ V kMax γ v) (t₀ : ℝ) :
    RayGeomControlled S δ V kMax (fun t ↦ γ (t + t₀)) fun t ↦ v (t + t₀) := by
  have hqmp := (measurePreserving_add_right (volume : Measure ℝ) t₀).quasiMeasurePreserving
  refine ⟨fun t ↦ h.phase _, fun t ↦ h.position _, fun t ↦ h.magnitude_pos _,
    fun t ↦ h.magnitude_le _, fun a b ↦ ?_, ?_, hqmp.ae h.control⟩
  · exact absolutelyContinuousOnInterval_comp_monotone (g := fun t ↦ t + t₀)
      (fun _ _ hst ↦ add_le_add_left hst t₀) (fun s t ↦ (dist_add_right s t t₀).le)
      (h.ac (a + t₀) (b + t₀))
  · filter_upwards [hqmp.ae h.motion] with t ht
    exact ht.comp_add_const t t₀

end RayGeomControlled

/-- The direction cosine is invariant under positive dilation of the covector. -/
theorem pathCosine_torusRayFiberScale (S : GraphJoinPlateauLimitSymbols R) (H : Base → ℝ)
    {r : ℝ} (hr : 0 < r) (q : RayT) :
    S.pathCosine H (torusRayFiberScale r q) = S.pathCosine H q := by
  have hk : S.k (torusRayFiberScale r q) = r * S.k q :=
    graph_hamiltonianK_pos_homogeneous (fun u ↦ S.b (S.p₀, u)) r hr q
  rw [GraphJoinPlateauLimitSymbols.pathCosine, GraphJoinPlateauLimitSymbols.pathCosine, hk,
    torusRayFiberScale_apply, map_smul, real_inner_smul_left, mul_assoc,
    mul_div_mul_left _ _ hr.ne']

/-- Complete paths over a magnitude box `[lo, hi]` with `hi ≤ M lo`, dilated by `1 / lo`, are
controlled rays with magnitudes in `[1, M]`. -/
theorem rayGeomControlled_of_box {S : GraphJoinPlateauLimitSymbols R} {δ C₀ M lo hi Cp : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ M * lo) {y : ℝ → RayT} {v : ℝ → ℝ}
    (hy : single_band_admissible_path (vanishCloseTorusBox S lo hi) (fun q ↦ S.k q / lo) Cp C₀
      (torusRayVelocity S.k S.mom S.Ω δ) y v) :
    RayGeomControlled S δ C₀ M (fun t ↦ torusRayFiberScale lo⁻¹ (y t)) v ∧
      ∀ t, 1 ≤ S.k (torusRayFiberScale lo⁻¹ (y t)) := by
  obtain ⟨hbox, hmag, -, hac, hd, hvb⟩ := hy
  have hkh := graph_hamiltonianK_pos_homogeneous fun u ↦ S.b (S.p₀, u)
  have hmh := graph_hamiltonianM_pos_homogeneous fun u ↦ S.B (S.p₀, u)
  let D : RayT →L[ℝ] RayT := torusRayFiberScale lo⁻¹
  have hscale (t : ℝ) : S.k (D (y t)) = S.k (y t) / lo :=
    (hkh lo⁻¹ (inv_pos.mpr hlo) (y t)).trans (div_eq_inv_mul _ _).symm
  have hone (t : ℝ) : 1 ≤ S.k (D (y t)) := (hscale t).symm ▸ (hmag t).1
  have hpos (t : ℝ) : 0 < S.k (y t) :=
    (div_pos_iff_of_pos_right hlo).mp (zero_lt_one.trans_le (hmag t).1)
  have hb₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ S.b (S.p₀, u) :=
    S.smooth_metric.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ S.B (S.p₀, u) :=
    S.smooth_drift.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨⟨fun t ↦ (vanishCloseTorusBox_base hlo (hbox (mem_univ t))).1,
    fun t ↦ (vanishCloseTorusBox_base hlo (hbox (mem_univ t))).2.1,
    fun t ↦ zero_lt_one.trans_le (hone t), fun t ↦ ?_,
    fun a b ↦ D.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a b), ?_, hvb⟩, hone⟩
  · change S.k (D (y t)) ≤ M
    obtain ⟨x, hx, hxy⟩ := hbox (mem_univ t)
    rw [hscale, ← hxy, S.k_logFaceRayToTorus_box hlo hx, div_le_iff₀ hlo]
    exact (vanishCloseRayBox_magnitude hx).2.trans hhi
  · filter_upwards [hd] with t ht
    have hk : DifferentiableAt ℝ S.k (y t) :=
      (contDiffAt_graph_hamiltonianK hb₀.contDiffAt
        (Real.sqrt_pos.mp (hpos t))).differentiableAt (by norm_num)
    have hm : DifferentiableAt ℝ S.mom (y t) :=
      (contDiffAt_graph_hamiltonianM hB₀.contDiffAt).differentiableAt (by norm_num)
    have hconj := (torus_ray_velocity_error_fiberScale S.Ω δ (v t) (y t) (inv_pos.mpr hlo)
      hkh hmh hk hm).1
    simp only [torusRayFiberScaleEquiv_apply] at hconj
    exact (D.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv hconj.symm

/-- A function which is `C¹` near the points of an absolutely continuous path is absolutely
continuous along the path. -/
theorem absolutelyContinuousOnInterval_comp_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E} {P : E → F} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hP : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 P (γ t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ P (γ t)) a b := by
  have hloc : LocallyLipschitzOn (γ '' uIcc a b) P := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, U, hU, hL⟩ := (hP t ht).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- The first exit time from the slab `κ ≤ A` on `[0, T]`. -/
theorem exists_first_slab_exit {κ : ℝ → ℝ} (hκ : Continuous κ) {A T : ℝ} (hT : 0 ≤ T)
    (h₀ : κ 0 ≤ A) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, κ t ≤ A) ∧ (s < T → κ s = A) := by
  by_cases h : ∀ t ∈ Icc 0 T, κ t ≤ A
  · exact ⟨T, ⟨hT, le_rfl⟩, h, fun h ↦ (lt_irrefl _ h).elim⟩
  push Not at h
  obtain ⟨t₁, ht₁, h₁⟩ := h
  let I := {t | t ∈ Icc 0 T ∧ A ≤ κ t}
  have hI : IsCompact I := isCompact_Icc.inter_right (isClosed_le continuous_const hκ)
  obtain ⟨s, hs, hmin⟩ := hI.exists_isLeast ⟨t₁, ht₁, h₁.le⟩
  have hlt (t : ℝ) (ht : t ∈ Ico 0 s) : κ t < A := by
    by_contra! hc
    exact (hmin ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hc⟩).not_gt ht.2
  have hs' : κ s ≤ A := by
    rcases hs.1.1.eq_or_lt with h | h
    · rwa [← h]
    · have hcl : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico h.ne]
        exact ⟨h.le, le_rfl⟩
      exact closure_minimal (fun t ht ↦ (hlt t ht).le) (isClosed_le hκ continuous_const) hcl
  refine ⟨s, hs.1, fun t ht ↦ ?_, fun _ ↦ le_antisymm hs' hs.2⟩
  rcases ht.2.eq_or_lt with h | h
  · rwa [h]
  · exact (hlt t ⟨ht.1, h⟩).le

end NLW
