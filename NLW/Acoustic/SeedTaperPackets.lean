module

public import NLW.Acoustic.SeedTaperAtlas
public import NLW.Angular.LayerSphericalFamilyJets
import NLW.Angular.FrameSupport
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The charts of a family of packets

Section 3.3. The sphere is covered by one chart around each packet center, on the disk of radius
`5D` in the scaled position, and by charts on small disks where the tapers of all packets vanish.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- A family of packets with its scales. The conditions on the scales are
assumed as fields. -/
structure SeedTaperPacketFamily (ι : Type*) (N Λ : ℕ) (aStar : ℝ) where
  J : ι → ℝ
  D : ι → ℝ
  d : ι → ℝ
  eps : ι → ℝ
  packet : ∀ i, InwardPacketData N Λ aStar (J i) (D i) (d i)
  D_ge : ∀ i, 20 ≤ D i
  J_ge : ∀ i, 10 * D i ≤ J i
  D_sq_le : ∀ i, D i ^ 2 ≤ eps i * J i ^ 2
  eps_pos : ∀ i, 0 < eps i
  eps_le_one : ∀ i, eps i ≤ 1
  N_pos : 1 ≤ N

namespace SeedTaperPacketFamily

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

theorem J_pos (i : ι) : 0 < P.J i := by linarith only [P.D_ge i, P.J_ge i]

/-- A center and a radius such that all points of the disk are outside of the
tapers of all packets. -/
@[expose] def EmptyChart (i : ι) : Type :=
  {c : UnitSphere × ℝ // 0 < c.2 ∧ c.2 ≤ P.D i ∧ ∀ y : ℝ × ℝ, frameChartPlanarNorm y < c.2 →
    ∀ k, 4 * P.D i / P.J i <
      dist ((P.J i)⁻¹ • frameChart c.1 (P.J i) y) ((P.packet i).centers k : Space)}

/-- The charts: the packets, and the empty disks. -/
abbrev ChartIndex : Type _ := Σ i, Fin (P.packet i).count ⊕ P.EmptyChart i

/-- The center of a chart. -/
@[expose] def chartCenter : P.ChartIndex → UnitSphere
  | ⟨i, .inl k⟩ => (P.packet i).centers k
  | ⟨_, .inr c⟩ => c.1.1

/-- The radius of a chart disk. -/
@[expose] def chartRadius : P.ChartIndex → ℝ
  | ⟨i, .inl _⟩ => 5 * P.D i
  | ⟨_, .inr c⟩ => c.1.2

theorem chartRadius_pos (k : P.ChartIndex) : 0 < P.chartRadius k := by
  obtain ⟨i, k | c⟩ := k
  · change 0 < 5 * P.D i
    linarith only [P.D_ge i]
  · exact c.2.1

theorem chartRadius_le (k : P.ChartIndex) : P.chartRadius k ≤ 5 * P.D k.1 := by
  obtain ⟨i, k | c⟩ := k
  · exact le_rfl
  · have h1 : c.1.2 ≤ P.D i := c.2.2.1
    change c.1.2 ≤ 5 * P.D i
    linarith only [h1, P.D_ge i]

theorem continuous_planarNorm : Continuous frameChartPlanarNorm := by
  have h : Continuous fun y : ℝ × ℝ ↦ (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  exact h.norm

theorem convex_planarDisk (r : ℝ) : Convex ℝ {y : ℝ × ℝ | frameChartPlanarNorm y < r} := by
  let L : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ !₂[y.1, y.2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> rfl }
  have h : {y : ℝ × ℝ | frameChartPlanarNorm y < r} = L ⁻¹' Metric.ball 0 r := by
    ext y
    change frameChartPlanarNorm y < r ↔ L y ∈ Metric.ball 0 r
    rw [mem_ball_zero_iff]
    rfl
  rw [h]
  exact (convex_ball _ _).linear_preimage L

private theorem facing (i : ι) (k : Fin (P.packet i).count) {v : UnitSphere}
    (h : dist (v : Space) ((P.packet i).centers k : Space) ≤ 4 * P.D i / P.J i) :
    P.J i • (v : Space) ∈ frameChartHemisphere ((P.packet i).centers k) (P.J i) ∧
      frameChartPlanarNorm (frameProjection ((P.packet i).centers k) (P.J i • (v : Space))) <
        5 * P.D i := by
  have hJ := P.J_pos i
  have hD : 0 < P.D i := by linarith only [P.D_ge i]
  have h1 : P.J i * dist (v : Space) ((P.packet i).centers k : Space) ≤ 4 * P.D i := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp h
  have h2 : dist (P.J i • (v : Space)) (P.J i • ((P.packet i).centers k : Space)) =
      P.J i * dist (v : Space) ((P.packet i).centers k : Space) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hJ.le, ← dist_eq_norm]
  have h3 : P.J i • (v : Space) ∈ frameChartHemisphere ((P.packet i).centers k) (P.J i) := by
    apply mem_frameChartHemisphere_of_dist_lt hJ ((P.packet i).centers k) (sphereDilation hJ v)
    change dist (P.J i • (v : Space)) (P.J i • ((P.packet i).centers k : Space)) < P.J i
    rw [h2]
    linarith only [h1, P.J_ge i, hD]
  refine ⟨h3, ?_⟩
  have h4 := frameChart_planarNorm_le_chord ((P.packet i).centers k) (P.J i)
    (frameProjection ((P.packet i).centers k) (P.J i • (v : Space)))
  rw [frameChart_frameProjection h3, ← dist_eq_norm, h2] at h4
  linarith only [h4, h1, hD]

private theorem exists_empty (i : ι) (v : UnitSphere)
    (h : ∀ k, 4 * P.D i / P.J i < dist (v : Space) ((P.packet i).centers k : Space)) :
    ∃ r > 0, r ≤ P.D i ∧ ∀ y : ℝ × ℝ, frameChartPlanarNorm y < r →
      ∀ k, 4 * P.D i / P.J i <
        dist ((P.J i)⁻¹ • frameChart v (P.J i) y) ((P.packet i).centers k : Space) := by
  have hJ := P.J_pos i
  have h0 : (0 : ℝ × ℝ) ∈ frameChartDisk (P.J i) := by
    change ‖(!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ < P.J i
    have h1 : (!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext j
      fin_cases j <;> rfl
    rw [h1, norm_zero]
    exact hJ
  have hc : ContinuousAt (fun y ↦ (P.J i)⁻¹ • frameChart v (P.J i) y) 0 :=
    ((contDiffAt_frameChart (n := 0) v h0).continuousAt).const_smul (P.J i)⁻¹
  have hv : (P.J i)⁻¹ • frameChart v (P.J i) 0 = (v : Space) := by
    rw [frameChart_zero v hJ.le, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ∀ k, 4 * P.D i / P.J i <
      dist ((P.J i)⁻¹ • frameChart v (P.J i) y) ((P.packet i).centers k : Space) := by
    refine eventually_all.mpr fun k ↦ ?_
    have h1 : 4 * P.D i / P.J i < dist ((P.J i)⁻¹ • frameChart v (P.J i) 0)
        ((P.packet i).centers k : Space) := by
      rw [hv]
      exact h k
    exact (hc.dist (continuousAt_const (y := ((P.packet i).centers k : Space)))).eventually
      (lt_mem_nhds h1)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min δ (P.D i), lt_min hδ (by linarith only [P.D_ge i]), min_le_right _ _,
    fun y hy ↦ hball y ?_⟩
  rw [mem_ball_zero_iff]
  have h2 : ‖y‖ ≤ frameChartPlanarNorm y := by
    refine max_le ?_ ?_
    · exact PiLp.norm_apply_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) 0
    · exact PiLp.norm_apply_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) 1
  exact h2.trans_lt (hy.trans_le (min_le_left _ _))

/-- The atlas of the slices `|x| < 2` for a family of packets. -/
@[expose] def atlas : SeedTaperAtlas ι P.ChartIndex where
  lo _ := -2
  hi := 2
  disk k := {y | frameChartPlanarNorm y < P.chartRadius k}
  lo_lt _ := by norm_num
  hi_pos := two_pos
  disk_open k := isOpen_lt continuous_planarNorm continuous_const
  disk_convex k := convex_planarDisk _
  base k := k.1
  center := P.chartCenter
  eps := P.eps
  radius := P.J
  shear := (Λ : ℝ) / (10 * (N : ℝ))
  time := 10 * N
  left _ := -2
  time_pos := Nat.mul_pos (by norm_num) P.N_pos
  eps_pos := P.eps_pos
  eps_le_one := P.eps_le_one
  one_le_radius i := (P.packet i).radius_ge_one
  lo_eq _ := rfl
  disk_small k y hy := by
    have h1 : frameChartPlanarNorm y < P.J k.1 / 2 := by
      have h3 : frameChartPlanarNorm y < P.chartRadius k := hy
      linarith only [h3, P.chartRadius_le k, P.J_ge k.1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    rw [frameChart_pair_norm_sq] at h2
    refine h2.trans_eq ?_
    ring
  cover i v := by
    by_cases h : ∃ k, dist (v : Space) ((P.packet i).centers k : Space) ≤ 4 * P.D i / P.J i
    · obtain ⟨k, hk⟩ := h
      exact ⟨⟨i, .inl k⟩, rfl, P.facing i k hk⟩
    · obtain ⟨r, hr, hrJ, hfar⟩ := P.exists_empty i v fun k ↦ by
        by_contra! hk
        exact h ⟨k, hk⟩
      have hJ := P.J_pos i
      have h1 : P.J i • (v : Space) = frameChart v (P.J i) 0 := (frameChart_zero v hJ.le).symm
      refine ⟨⟨i, .inr ⟨(v, r), hr, hrJ, hfar⟩⟩, rfl, ?_, ?_⟩
      · refine mem_frameChartHemisphere_iff.mpr ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hJ.le, mem_sphere_zero_iff_norm.mp v.property, mul_one]
        · change 0 < inner ℝ (P.J i • (v : Space)) (v : Space)
          rw [inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.property]
          simpa using hJ
      · change frameChartPlanarNorm (frameProjection v (P.J i • (v : Space))) < r
        rw [h1, frameProjection_frameChart]
        have h2 : frameChartPlanarNorm (0 : ℝ × ℝ) = 0 := by
          have h3 : (!₂[(0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2] : EuclideanSpace ℝ (Fin 2)) = 0 := by
            ext j
            fin_cases j <;> rfl
          rw [frameChartPlanarNorm, h3, norm_zero]
        rw [h2]
        exact hr

end SeedTaperPacketFamily

end NLW
