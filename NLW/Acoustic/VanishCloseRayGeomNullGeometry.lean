module

public import NLW.Acoustic.VanishCloseRayGeomNullGrowth
public import NLW.Acoustic.VanishCloseRayGeomNullOuter
public import NLW.Acoustic.VanishCloseRayGeomNullSeed

import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (7.8) for the frozen phase of the glued seed

Proof of Lemma 7.3. This file proves the outer part of (7.8) for a glued base satisfying
`RayGeomSeed` (`glued_outer_null_quotient`). The whole structure `GraphNullExcursionGeometry` for
its torus phase, with the numerical bound `20` of the phase and the constant `1100 C`, where `C` is
the constant of Theorem 2, is `glued_nullExcursionGeometry` in `VanishCloseRayGeomNullLight`. The
additional input is the normalization of the background at `κ = 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The assumed conditions on the parameters for (7.8). `eventually_rayGeomNullBudget` gives them
for `α ≤ ε ^ 22` and small `ε`. -/
structure RayGeomNullBudget (α L K ε B C : ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1 / 1028
  L_pos : 0 < L
  one_le_K : 1 ≤ K
  scale : α * L * K ≤ 1 / 2
  one_le_C : 1 ≤ C
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ 1
  correction : ε * B ≤ 1
  slow : α * C ≤ 1 / 2
  height : α * radialXi α L 1 ≤ 1
  width : 2 * C * L * (1 + K) ≤ 1
  small : 2304 * C ^ 3 * α * (1 + K) ≤ 1

namespace RayGeomNullBudget

variable {α L K ε B C : ℝ} (h : RayGeomNullBudget α L K ε B C)

include h

theorem K_pos : 0 < K := one_pos.trans_le h.one_le_K

theorem αL_lt : α * L < 1 := by
  have h₁ := mul_le_mul_of_nonneg_left h.one_le_K (mul_pos h.α_pos h.L_pos).le
  linarith only [h₁, h.scale]

theorem LK_le : L * K ≤ 1 := by
  have h₁ : L * K ≤ C * (L * K) :=
    le_mul_of_one_le_left (mul_pos h.L_pos h.K_pos).le h.one_le_C
  have h₂ : 0 < C * L := mul_pos (one_pos.trans_le h.one_le_C) h.L_pos
  have h₃ : 0 < C * (L * K) :=
    mul_pos (one_pos.trans_le h.one_le_C) (mul_pos h.L_pos h.K_pos)
  linarith only [h.width, h₁, h₂, h₃]

theorem profile : α * (C * (K + 1)) ≤ 1 := by
  have h₁ : C ≤ C ^ 3 := le_self_pow₀ h.one_le_C (by norm_num)
  have h₂ : 0 ≤ α * (1 + K) := mul_nonneg h.α_pos.le (by linarith only [h.one_le_K])
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  have h₄ : 0 ≤ C * (α * (1 + K)) := mul_nonneg (by linarith only [h.one_le_C]) h₂
  linarith only [h₃, h₄, h.small]

/-- The angular coefficient is at most four. -/
theorem angular {κ : ℝ} (hκ : κ ≤ K) : nullAngularCoefficient (α * L) κ ≤ 4 := by
  have hαL := h.αL_lt
  have hαL₀ := mul_pos h.α_pos h.L_pos
  have hd : 1 / 2 ≤ 1 - α * L * κ := by
    have h₁ := mul_le_mul_of_nonneg_left hκ hαL₀.le
    linarith only [h₁, h.scale]
  change (1 - α * L) ^ 2 / (1 - α * L * κ) ^ 2 ≤ 4
  rw [div_le_iff₀ (by positivity)]
  have h₁ : (1 - α * L) ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [hαL]) (by linarith only [hαL₀])
  have h₂ := pow_le_pow_left₀ (by norm_num) hd 2
  linarith only [h₁, h₂]

end RayGeomNullBudget

variable {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {base : E → ℝ}
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)

include hs hbase in
/-- (7.8) for `κ ≤ K`, for the first jet of the glued base over a torus angle. -/
theorem glued_outer_null_quotient {B : ℝ} (hb : RayGeomNullBudget α L K ε B C) (hΛ : 1 ≤ Λ)
    (θ : Angles) {y e : Space} (he : ‖e‖ = 1) (hy₂ : ‖y‖ ≤ 2) :
    let κ := graphNullRadius α L y
    let w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y)
    let p := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
    let Q := 1 - ⟪e, radialDirection y⟫_ℝ + L * (1 + max κ 0)
    let q := w * |1 - ⟪p, y⟫_ℝ + ⟪e, p⟫_ℝ| / pathJetRadicand p y;
    -(1 / 8) ≤ κ → κ ≤ K → Q ≤ 72 * C * q ∧ q ≤ 72 * C * Q := by
  intro κ w p Q q hκ hκK
  have hα := hb.α_pos
  have hL := hb.L_pos
  have hK := hb.K_pos
  have hC := hb.one_le_C
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨by linarith only [hκ], hκK⟩
  have hκy : (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ≤ K := hκK
  have hyr : interiorSimilarityRadius α L K ≤ ‖y‖ := by
    rw [div_le_iff₀ (by positivity)] at hκy
    rw [interiorSimilarityRadius, div_le_iff₀ (by positivity)]
    linarith only [hκy]
  have ha₀ : 0 < interiorSimilarityRadius α L K :=
    div_pos (by linarith only [hb.scale]) (by positivity)
  have hy : y ≠ 0 := norm_pos_iff.mp (ha₀.trans_le hyr)
  have hout : interiorSimilarityRadius α L K < ‖y‖ ∨
      (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K) := by
    rcases hyr.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ?_
      rw [← h, nullPlaneCoords_interiorSimilarityRadius hα hL hK]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
  let G : Profile → ℝ := fun q ↦ Gc (q.1 • rate + θ, q.2)
  have hgerm : graphTrialBallSlowSlice rate θ (base ∘ eG.symm) =ᶠ[𝓝 ((0 : ℝ), y)]
      outerSimilarityGraph α L G := by
    rw [hbase]
    exact graphTrialGluedBase_slice_eventuallyEq_outer hα hL hK hb.scale rate θ hs.matching hout
  have hgrad : p = gradient (fun u ↦ outerSimilarityGraph α L G (0, u)) y := by
    have h := hgerm.comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    have e : (fun z ↦ (base ∘ eG.symm) (θ, z)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) ∘ fun z ↦ ((0 : ℝ), id z) := by
      funext z
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add, id_eq]
    change gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y = _
    rw [e]
    exact h.gradient_eq
  let m := sphereNormalize y
  have hreg : DifferentiableAt ℝ G (0, κ, (m : Space)) :=
    (hs.phase.slice_regular θ hκ' m).differentiableAt (by norm_num)
  have hpow (s : ℝ) (hs : 0 ≤ s) : C * ε / Λ ^ s ≤ C :=
    (div_le_self (mul_nonneg hC₀.le hb.ε_nonneg) (Real.one_le_rpow hΛ hs)).trans
      (mul_le_of_le_one_right hC₀.le hb.ε_le)
  obtain ⟨r₁, r₂, r₃, -⟩ := hs.phase.radial hC hΛ θ hκ' m
  obtain ⟨s₁, s₂, -⟩ := hs.phase.slow θ κ hκ' m
  have hw : w ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have hw₁ : w = phaseGraphSlope 1 (outerSimilarityGraph α L G) (0, y) := by
      change phaseGraphSlope 1 _ _ = _
      unfold phaseGraphSlope
      rw [hgerm.fderiv_eq]
    have hw₂ : w = 1 + α * fderiv ℝ G (0, κ, (m : Space)) (1, 0, 0) := by
      rw [hw₁, phaseGraphSlope_one_outerSimilarityGraph hy (mul_ne_zero hα.ne' hL.ne') hreg]
      rfl
    have h₁ : |α * fderiv ℝ G (0, κ, (m : Space)) (1, 0, 0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hα]
      exact (mul_le_mul_of_nonneg_left (s₁.trans (hpow _ (by norm_num))) hα.le).trans hb.slow
    obtain ⟨h₂, h₃⟩ := abs_le.mp h₁
    rw [hw₂]
    exact ⟨by linarith only [h₂], by linarith only [h₃]⟩
  have hu : 1 + max κ 0 ≤ 1 + K := by linarith only [max_le hκK hK.le]
  have hmax : max 2 κ ≤ 2 * (1 + max κ 0) := by
    refine max_le (by linarith only [le_max_right κ 0]) ?_
    linarith only [le_max_left κ 0, le_max_right κ 0]
  have huS : 1 ≤ 2 * C * (1 + max κ 0) * phaseGraphRadial G (0, κ, (m : Space)) := by
    have h₀ : 0 < C * max 2 κ := mul_pos hC₀ (two_pos.trans_le (le_max_left _ _))
    have h₁ := (div_le_iff₀ h₀).mp r₁
    have hS : 0 ≤ phaseGraphRadial G (0, κ, (m : Space)) := (div_pos one_pos h₀).le.trans r₁
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax hC₀.le) hS
    change 1 ≤ phaseGraphRadial G (0, κ, (m : Space)) * _ at h₁
    linarith only [h₁, h₂]
  have hmain := outerSimilarityGraph_light_quotient (e := e) hα hL hb.αL_lt hC hy he hy₂ hreg hw
    hκ'.1 huS r₃ (s₂.trans (hpow _ (by norm_num))) (hb.angular hκK)
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hb.width)
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hb.small)
  rw [← hgrad] at hmain
  exact hmain

end NLW
