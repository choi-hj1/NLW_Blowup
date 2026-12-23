module

public import NLW.Acoustic.OuterPhaseExpandRemainder
public import NLW.Acoustic.OuterPhaseExpandSphere
public import NLW.Acoustic.OuterChartDataHistoryOne
public import NLW.Acoustic.OuterChartDataHistoryScale
import NLW.Angular.ConeSurface
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean of the inward potential on the outgoing charts

Section 4.3, (4.15) and the proof of Theorem 2. The outgoing potential contains the mean of the
inward potential at `κ = 1`, which is the sum of the slow coefficients there. By (3.30) its first
two physical derivatives are small. -/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- A profile without waves, frozen at one height `κ₁`: as a function of the position alone it has
the same description at every height, with zero radial part, for `ε ≥ 0` and `η ≥ 0`. -/
theorem OuterPhaseLeading.frozen {ι : Type*} {J ε η g₁ g₂ κ₁ : ℝ} {n : UnitSphere} {w : ι → OuterPhaseWave}
    {G : Profile → ℝ} (h : OuterPhaseLeading J ε η g₁ g₂ ∅ w G κ₁ n) (hε : 0 ≤ ε) (hη : 0 ≤ η) (κ : ℝ) :
    OuterPhaseLeading J ε η 0 0 ∅ w (fun q ↦ G (0, κ₁, q.2.2)) κ n := by
  let L : Profile →L[ℝ] Profile := (0 : Profile →L[ℝ] ℝ).prod ((0 : Profile →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
  have hL (q : Profile) : L q + (0, κ₁, 0) = (0, κ₁, q.2.2) := by
    refine Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _))
  obtain ⟨hreg, h₁, h₂⟩ := outerPhaseExpand_fderiv_affine (F := G) L (0, κ₁, 0) (x := (0, κ, (n : Space)))
    (by rw [hL]; exact h.regular)
  simp only [hL] at hreg h₁ h₂
  have hLe (t r : ℝ) (v : Space) : L (t, r, v) = (0, 0, v) := rfl
  have hzero : ((0, 0, (0 : Space)) : Profile) = 0 := rfl
  refine ⟨hreg, ?_, fun t v hv ↦ ?_, fun t r t' r' v _ ↦ ?_, fun Y e hY he ↦ ?_⟩
  · rw [h₁, hLe, hzero, map_zero, sub_zero, abs_zero]
    exact hη
  · rw [h₁, hLe]
    have h₃ := h.slow_first 0 v hv
    rw [abs_zero, zero_add] at h₃
    refine h₃.trans ?_
    have h₅ : 0 ≤ ε * η * |t| := by positivity
    rw [mul_add]
    linarith only [h₅]
  · rw [outerPhaseSecond, h₂, hLe, hLe, hzero, map_zero]
    simp only [Finset.sum_empty, zero_mul, add_zero, sub_zero, abs_zero]
    positivity
  · have h₃ := h.hessian Y e hY he
    rw [Finset.sum_empty, sub_zero] at h₃ ⊢
    rw [inner_outerPhase_hessian h.regular hY he] at h₃
    rw [inner_outerPhase_hessian hreg hY he, outerPhaseSecond, h₂, h₁, hLe, hLe, hLe]
    exact h₃

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The mean of the inward potential in the chart about a packet, read at a unit direction of the
open hemisphere, is the tapered slow part at `κ = 1`, if `K ≥ 4`. -/
private theorem mean_eq (i : H.OuterChartPackets) (hK : 4 ≤ radialCut i.1.eps) {x : Space} (hx : ‖x‖ = 1)
    (hmem : i.1.radius • x ∈ frameChartHemisphere ((H.packet i.1).centers i.2) i.1.radius) :
    H.outerChartMean (H.outerChartIndex i)
        (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • x)) =
      H.outerPhaseExpandSlowPart i.1 (0, 1, x) := by
  have hJ : 0 < i.1.radius := zero_lt_one.trans_le (H.packet i.1).radius_ge_one
  let y : UnitSphere := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hpoint : H.family.atlas.point (H.outerChartIndex i)
      (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • x)) = y := by
    change sphereNormalize (frameChart ((H.packet i.1).centers i.2) i.1.radius
      (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • x))) = y
    rw [frameChart_frameProjection hmem]
    exact sphereNormalize_pos_smul y hJ
  have hcut : inwardRadialCutoff (1 / radialCut i.1.eps) = 1 :=
    inwardRadialCutoff_eq_one ((div_le_iff₀ (by linarith only [hK])).mpr (by linarith only [hK]))
  unfold outerChartMean slowSum outerPhaseExpandSlowPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hslow : H.slowPart m (H.outerChartIndex i)
      ((0, frameProjection ((H.packet i.1).centers i.2) (i.1.radius • x)), 0) =
        ((H.stage i.1 r).slow () m).value (1, x) := by
    unfold slowPart
    rw [hpoint, mul_zero, add_zero]
    rfl
  have hext : sphereJointNormalExtension (fun t (y : UnitSphere) ↦
      ((H.stage i.1 r).slow () m).value (t, y)) (1, x) = ((H.stage i.1 r).slow () m).value (1, x) :=
    sphereJointNormalExtension_coe _ 1 y
  rw [hslow]
  change _ = inwardRadialCutoff (1 / radialCut i.1.eps) * (i.1.eps ^ (m + 2) *
    sphereJointNormalExtension _ (1, x))
  rw [hcut, hext]
  change i.1.eps ^ 2 * (i.1.eps ^ m * _) = _
  ring

/-- The mean of the inward potential on the charts about the packets has a description without waves
with an error `C ε^(1/2)`, for all small `ε`. The point `n` has `J n` in the open hemisphere of the
chart, and `μ` is any function of the chart position which is twice differentiable at the position
of `n` and agrees near it with the mean of the history. The constant and the bound for `ε` depend on
the history. -/
theorem exists_outerPhaseExpand_mean_leading {ι : Type*} : ∃ C ≥ (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ i : H.OuterChartPackets, i.1.eps < δ₀ → ∀ (n : UnitSphere) (μ : ℝ × ℝ → ℝ),
      i.1.radius • (n : Space) ∈ frameChartHemisphere ((H.packet i.1).centers i.2) i.1.radius →
      ContDiffAt ℝ 2 μ (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • (n : Space))) →
      μ =ᶠ[𝓝 (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • (n : Space)))]
        H.outerChartMean (H.outerChartIndex i) → ∀ (κ : ℝ) (w : ι → OuterPhaseWave),
          OuterPhaseLeading i.1.radius i.1.eps (C * i.1.eps ^ (1 / 2 : ℝ)) 0 0 ∅ w
            (fun q ↦ μ (frameProjection ((H.packet i.1).centers i.2) (i.1.radius • q.2.2))) κ n := by
  obtain ⟨C, hC, hslow⟩ := H.exists_outerPhaseExpandSlowPart_leading (ι := ι)
  obtain ⟨δ₀, hδ₀, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (4 : ℝ)))
  refine ⟨C, hC, δ₀, hδ₀, fun i hi n μ hn hμ hμe κ w ↦ ?_⟩
  have he := i.1.eps_pos
  have hK : 4 ≤ radialCut i.1.eps := hcut ⟨he, hi⟩
  have hη : 0 ≤ C * i.1.eps ^ (1 / 2 : ℝ) := mul_nonneg hC (Real.rpow_nonneg he.le _)
  set c₀ := (H.packet i.1).centers i.2 with hc₀
  have hfrozen := (hslow i.1 1 (H.start_mem i.1).2 n w).frozen he.le hη κ
  have hproj : ContDiff ℝ ∞ fun q : Profile ↦ frameProjection c₀ (i.1.radius • q.2.2) :=
    (contDiff_frameProjection c₀).comp (contDiff_snd.snd.const_smul i.1.radius)
  refine hfrozen.congr_sphere ?_ ?_
  · exact ContDiffAt.comp (g := μ) ((0, κ, (n : Space)) : Profile) hμ (hproj.contDiffAt.of_le (by simp))
  · -- Near the point the unit directions stay in the hemisphere.
    have hc : ContinuousAt (fun q : Profile ↦ frameProjection c₀ (i.1.radius • q.2.2))
        (0, κ, (n : Space)) := hproj.continuous.continuousAt
    have hfr : Continuous fun q : Profile ↦ sphereFrame c₀ (i.1.radius • q.2.2) 2 := by
      have h₁ : Continuous fun q : Profile ↦ sphereFrame c₀ (i.1.radius • q.2.2) :=
        (sphereFrame c₀).continuous.comp (by fun_prop)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h₁
    have hpos : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), 0 < sphereFrame c₀ (i.1.radius • q.2.2) 2 :=
      hfr.continuousAt.eventually (lt_mem_nhds hn.2)
    filter_upwards [hc.eventually hμe, hpos] with q hq hq' hq₁
    rw [hq]
    refine H.mean_eq i hK hq₁ ⟨?_, hq'⟩
    rw [norm_smul, hq₁, mul_one, Real.norm_of_nonneg
      (zero_le_one.trans (H.packet i.1).radius_ge_one)]

end SeedTaperHistory

end NLW
