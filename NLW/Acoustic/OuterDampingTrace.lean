module

public import NLW.Acoustic.BaseFamilyInteriorReadout
import NLW.Acoustic.OuterDampingClose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Derivatives of the outer similarity graph of a profile

Section 4.4 and the limit `δ → 0` in Corollary 6.4. In the similarity coordinates beyond the radius
of the height `3K/2` the outer graph is `α` times the profile at the null height and at the
direction of the point, plus `log (1 + ‖y‖)`. Bounds of the derivatives of the profile at unit
directions give bounds of the derivatives of the graph, uniformly on the cylinder up to the radius
of `κ = -1 / 4`.

The results summarized here hold under the hypotheses of `exists_dampingTrace_bound`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- The point of the profile over a point of the exterior cylinder. -/
def dampingTraceMap (α L ε : ℝ) (Ω : Angles) (w : ST) : P :=
  ((nullPlaneCoords (α * L) 1 ‖w.2‖).2, w.1 • (ε⁻¹ • Ω), (sphereNormalize w.2 : Space))

theorem contDiffAt_dampingTraceMap {α L ε : ℝ} (hαL : 0 < α * L) (Ω : Angles) {w : ST}
    (hw : w.2 ≠ 0) : ContDiffAt ℝ ∞ (dampingTraceMap α L ε Ω) w := by
  have hnorm : ContDiffAt ℝ ∞ (fun p : ST ↦ ‖p.2‖) w :=
    (contDiffAt_norm ℝ hw).fun_comp w contDiffAt_snd
  have hk : ContDiffAt ℝ ∞ (fun p : ST ↦ (nullPlaneCoords (α * L) 1 ‖p.2‖).2) w := by
    change ContDiffAt ℝ ∞ (fun p : ST ↦ (1 - ‖p.2‖) / (α * L * (1 + ‖p.2‖))) w
    exact (contDiffAt_const.sub hnorm).div
      (contDiffAt_const.mul (contDiffAt_const.add hnorm)) (by positivity)
  have ha : ContDiffAt ℝ ∞ (fun p : ST ↦ (sphereNormalize p.2 : Space)) w :=
    ((contDiffAt_sphereNormalize hw).of_le (by simp)).fun_comp w contDiffAt_snd
  exact hk.prodMk ((contDiffAt_fst.smul contDiffAt_const).prodMk ha)

/-- The outer trace of a profile, read from a function of the height, the
angles and the direction which agrees with the profile on the unit sphere. -/
theorem eventually_baseFamilyOuterTrace_eq {α L ε : ℝ} (hαL : 0 < α * L) (Ω : Angles) {U : Cover → ℝ}
    {F : P → ℝ} {w : ST} (hw : w.2 ≠ 0)
    (h : ∀ᶠ q : P in 𝓝 (dampingTraceMap α L ε Ω w), ‖q.2.2‖ = 1 → U (q.2.1, q.1, q.2.2) = F q) :
    baseFamilyOuterTrace α L ε Ω U =ᶠ[𝓝 w] fun z ↦
      α * F (dampingTraceMap α L ε Ω z) + Real.log (1 + ‖z.2‖) := by
  have hc := (contDiffAt_dampingTraceMap (ε := ε) hαL Ω hw).continuousAt
  filter_upwards [hc.eventually h] with z hz
  have h₁ := hz (mem_sphere_zero_iff_norm.mp (sphereNormalize z.2).property)
  rw [← h₁]
  rfl

/-- Bounds of the profile at unit directions give bounds of the outer trace on
the cylinder `interiorSimilarityRadius α L (3K/2) < ‖w‖ <
fullConeSimilarityRadius α L`. The
constant depends on the parameters and on the order. -/
theorem exists_dampingTrace_bound {α L K ε : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (Ω : Angles) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ w : ST, interiorSimilarityRadius α L (3 / 2 * K) < ‖w.2‖ →
      ‖w.2‖ < fullConeSimilarityRadius α L → ∀ F : P → ℝ,
      ContDiffAt ℝ n F (dampingTraceMap α L ε Ω w) → ∀ B ≥ (0 : ℝ),
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i F (dampingTraceMap α L ε Ω w)‖ ≤ B) → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun z : ST ↦ α * F (dampingTraceMap α L ε Ω z) +
          Real.log (1 + ‖z.2‖)) w‖ ≤ C * (B + 1) := by
  have hαL : 0 < α * L := mul_pos hα hL
  have hr : 0 < interiorSimilarityRadius α L (3 / 2 * K) :=
    div_pos (by linarith only [hscale]) (by positivity)
  let T : Set ST := {0} ×ˢ {y : Space | interiorSimilarityRadius α L (3 / 2 * K) ≤ ‖y‖ ∧
    ‖y‖ ≤ fullConeSimilarityRadius α L}
  have hT : IsCompact T := by
    refine isCompact_singleton.prod ?_
    refine (isCompact_closedBall (0 : Space) (fullConeSimilarityRadius α L)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun y hy ↦ mem_closedBall_zero_iff.mpr hy.2
  have hT0 {q : ST} (hq : q ∈ T) : q.2 ≠ 0 := norm_pos_iff.mp (hr.trans_le hq.2.1)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_iteratedFDeriv_comp_bound (Y := ℝ)
    (Φ := dampingTraceMap α L ε Ω) hT
    (fun q hq ↦ contDiffAt_dampingTraceMap hαL Ω (hT0 hq)) n
  let lg : ST → ℝ := fun z ↦ Real.log (1 + ‖z.2‖)
  have hlg {q : ST} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ lg q :=
    (contDiffAt_const.add ((contDiffAt_norm ℝ hq).fun_comp q contDiffAt_snd)).log (by positivity)
  have hb (i : ℕ) : ∃ E, ∀ q ∈ T, ‖iteratedFDeriv ℝ i lg q‖ ≤ E :=
    hT.exists_bound_of_continuousOn fun q hq ↦
      (((hlg (hT0 hq)).of_le (m := i) (by simp)).continuousAt_iteratedFDeriv
        le_rfl).continuousWithinAt
  choose E hE using hb
  let C₂ := ∑ i ∈ Finset.range (n + 1), |E i|
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨α * C₁ + C₂, by positivity, fun w hw₁ hw₂ F hF B hB hFB i hi ↦ ?_⟩
  have hw0 : w.2 ≠ 0 := norm_pos_iff.mp (hr.trans hw₁)
  have hin : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  let w₀ : ST := (0, w.2)
  let c : ST := (w.1, 0)
  let d : P := (0, w.1 • (ε⁻¹ • Ω), 0)
  have hw₀ : w₀ + c = w := by simp [w₀, c]
  have hw₀T : w₀ ∈ T := ⟨rfl, hw₁.le, hw₂.le⟩
  have hmap (z : ST) : dampingTraceMap α L ε Ω (z + c) = dampingTraceMap α L ε Ω z + d := by
    have e : (z + c).2 = z.2 := add_zero _
    unfold dampingTraceMap
    rw [e]
    exact Prod.ext (add_zero _).symm (Prod.ext (add_smul _ _ _) (add_zero _).symm)
  let F' : P → ℝ := fun q ↦ F (q + d)
  have hψ : dampingTraceMap α L ε Ω w₀ + d = dampingTraceMap α L ε Ω w := by
    rw [← hmap, hw₀]
  have hF' : ContDiffAt ℝ n F' (dampingTraceMap α L ε Ω w₀) := by
    refine ContDiffAt.comp (g := F) _ ?_ (contDiffAt_id.add contDiffAt_const)
    rwa [hψ]
  have hcomp : ‖iteratedFDeriv ℝ i (fun z ↦ F (dampingTraceMap α L ε Ω z)) w‖ ≤ C₁ * B := by
    have htr : iteratedFDeriv ℝ i (fun z ↦ F (dampingTraceMap α L ε Ω z)) w =
        iteratedFDeriv ℝ i (fun z ↦ F' (dampingTraceMap α L ε Ω z)) w₀ := by
      rw [← hw₀, ← iteratedFDeriv_comp_add_right (𝕜 := ℝ) i c w₀]
      refine congrArg (fun g ↦ iteratedFDeriv ℝ i g w₀) (funext fun z ↦ ?_)
      simp only [F', hmap]
    rw [htr]
    refine h₁ w₀ hw₀T F' hF' B hB (fun j hj ↦ ?_) i hi
    rw [show iteratedFDeriv ℝ j F' (dampingTraceMap α L ε Ω w₀) =
      iteratedFDeriv ℝ j F (dampingTraceMap α L ε Ω w₀ + d) from
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) j d _, hψ]
    exact hFB j hj
  have hlog : ‖iteratedFDeriv ℝ i lg w‖ ≤ C₂ := by
    have htr : iteratedFDeriv ℝ i lg w = iteratedFDeriv ℝ i lg w₀ := by
      rw [← hw₀, ← iteratedFDeriv_comp_add_right (𝕜 := ℝ) i c w₀]
      refine congrArg (fun g ↦ iteratedFDeriv ℝ i g w₀) (funext fun z ↦ ?_)
      have e : (z + c).2 = z.2 := add_zero _
      simp only [lg, e]
    rw [htr]
    exact (hE i w₀ hw₀T).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |E i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  have hFψ : ContDiffAt ℝ i (fun z ↦ F (dampingTraceMap α L ε Ω z)) w :=
    (hF.of_le hin).comp w ((contDiffAt_dampingTraceMap hαL Ω hw0).of_le (by simp))
  have hsum : iteratedFDeriv ℝ i (fun z : ST ↦ α * F (dampingTraceMap α L ε Ω z) +
      Real.log (1 + ‖z.2‖)) w = α • iteratedFDeriv ℝ i (fun z ↦ F (dampingTraceMap α L ε Ω z)) w +
        iteratedFDeriv ℝ i lg w := by
    have e₁ : iteratedFDeriv ℝ i (fun z ↦ α • F (dampingTraceMap α L ε Ω z)) w = _ :=
      iteratedFDeriv_const_smul_apply (a := α) hFψ
    rw [← e₁]
    exact iteratedFDeriv_add_apply (contDiffAt_const.mul hFψ) ((hlg hw0).of_le (by simp))
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hα.le]
  have h₂ := mul_le_mul_of_nonneg_left hcomp hα.le
  have h₃ : 0 ≤ C₂ * B := mul_nonneg hC₂ hB
  have h₄ : 0 ≤ α * C₁ := mul_nonneg hα.le hC₁
  calc
    _ ≤ α * (C₁ * B) + C₂ := add_le_add h₂ hlog
    _ ≤ (α * C₁ + C₂) * (B + 1) := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, ← mul_assoc]
      linarith only [h₃, h₄]

end NLW
