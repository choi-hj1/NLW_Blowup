module

public import NLW.Acoustic.OuterChartDataLayerField
public import NLW.Acoustic.OuterChartDataLayerMass
public import NLW.Acoustic.OuterChartDataFlatLift
public import NLW.Acoustic.OuterChartDataMetricBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The transition approximation in the coordinates of the outgoing charts

Sections 4.2 and 4.3. The transition approximation is smooth in a neighbourhood of the graphs. The
tilt, the metric term and the velocity on the graphs are written in the coordinates `(κ, y, θ)` of
the outgoing charts.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {N Λ : ℕ}

/-- The flat derivatives in the coordinates of the outgoing charts. -/
theorem outerDir_outerChartLift (hs : A.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)) (F : K → Lift → ℝ)
    (k : K) (v : Fin 2) : outerDir ((outerChartActualFrame N Λ).Y (A.eps (A.base k)) v)
      (fun q ↦ F k (outerChartLiftPoint q)) =
        fun q ↦ A.outerChartFlat v F k (outerChartLiftPoint q) := by
  funext q
  change fderiv ℝ (fun q ↦ F k (outerChartLiftPoint q)) q (0, _) = _
  rw [outerChart_fderiv_lift, outerChartLiftPoint_flat hs]
  rfl

/-- The time derivative in the coordinates of the outgoing charts. -/
theorem outerDir_time_outerChartLift (ht : A.time = 10 * N) (F : K → Lift → ℝ) (k : K)
    (q : OuterChartPoint) : outerDir (outerChartActualFrame N Λ).D
      (fun q ↦ F k (outerChartLiftPoint q)) q =
        seedTaperDir (seedTaperTimeDir A.time) F k (outerChartLiftPoint q) := by
  change fderiv ℝ (fun q ↦ F k (outerChartLiftPoint q)) q (0, _) = _
  rw [outerChart_fderiv_lift, ht]
  rfl

/-- The metric term in the coordinates of the outgoing charts. -/
theorem outerChartMetricPart_lift (hs : A.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ))
    (F : K → Lift → ℝ) (k : K) (q : OuterChartPoint) :
    outerChartMetricPart (outerChartActualFrame N Λ) (A.eps (A.base k))
      (fun q ↦ F k (outerChartLiftPoint q)) q =
        A.outerChartMetricRest F k (outerChartLiftPoint q) := by
  unfold outerChartMetricPart SeedTaperAtlas.outerChartMetricRest
  simp only [outerDir_outerChartLift hs]
  rfl

namespace SeedTaperGraph

variable {C : SeedTaperCoeff A} {g : SeedTaperGraph C}

/-- The tilt of the graphs in the coordinates of the outgoing charts. -/
theorem outerChartTilt_lift (ht : A.time = 10 * N)
    (hs : A.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)) (k : K) (q : OuterChartPoint) :
    outerChartTiltPart (outerChartActualFrame N Λ) (A.eps (A.base k))
      (fun q ↦ g.rise k (outerChartLiftPoint q)) q =
        g.outerChartTilt k (outerChartLiftPoint q) := by
  unfold outerChartTiltPart outerChartTilt
  rw [outerDir_time_outerChartLift ht, outerDir_outerChartLift hs, outerDir_outerChartLift hs]

theorem outerChartLiftPoint_height (k : K) (q : OuterChartPoint) :
    outerChartLiftPoint (outerChartHeightPoint (A.eps (A.base k))
      (fun q ↦ g.rise k (outerChartLiftPoint q)) q) = g.map k (outerChartLiftPoint q) := rfl

variable {w : K → Lift → ℝ}
  (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hw : A.Good w)
include hd hw

/-- The transition approximation is smooth at all points near a point of the graphs. -/
theorem outerChartField_smooth_near {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    ∀ᶠ p in 𝓝 (g.map k q), ContDiffAt ℝ ∞ (g.outerChartField w k) p := by
  obtain ⟨H, hH, hHq, hinv⟩ := exists_seedTaperGraphMap_inverse
    (g.height_good.reg.contDiffAt hq) (height_neg (g := g) hd k q hq).ne
  have hnear : ∀ᶠ p in 𝓝 (seedTaperGraphMap (g.height k) q), H p ∈ A.dom k :=
    hH.continuousAt.eventually ((A.isOpen_dom k).mem_nhds (by rw [hHq]; exact hq))
  filter_upwards [hnear, hinv] with p h₁ h₂
  have h₃ := outerChartField_smooth (g := g) hd hw h₁
  change ContDiffAt ℝ ∞ (g.outerChartField w k) (seedTaperGraphMap (g.height k) (H p)) at h₃
  rwa [h₂] at h₃

/-- The same in the coordinates of the outgoing charts. -/
theorem outerChartField_smooth_lift {k : K} {q : OuterChartPoint}
    (hq : outerChartLiftPoint q ∈ A.dom k) :
    ∀ᶠ p in 𝓝 (outerChartHeightPoint (A.eps (A.base k))
      (fun q ↦ g.rise k (outerChartLiftPoint q)) q),
        ContDiffAt ℝ ∞ (fun p ↦ g.outerChartField w k (outerChartLiftPoint p)) p := by
  have h₁ := contDiff_outerChartLiftPoint.continuous.tendsto
    (outerChartHeightPoint (A.eps (A.base k)) (fun q ↦ g.rise k (outerChartLiftPoint q)) q)
  rw [outerChartLiftPoint_height] at h₁
  filter_upwards [h₁.eventually (outerChartField_smooth_near (g := g) hd hw hq)] with p hp
  exact hp.comp p contDiff_outerChartLiftPoint.contDiffAt

/-- The velocity of the transition approximation on the graphs. -/
theorem outerChartField_velocity_lift {k : K} {q : OuterChartPoint}
    (hq : outerChartLiftPoint q ∈ A.dom k) :
    OuterProfile.radialVelocity (fun p ↦ g.outerChartField w k (outerChartLiftPoint p))
      (outerChartHeightPoint (A.eps (A.base k)) (fun q ↦ g.rise k (outerChartLiftPoint q)) q) =
        g.outerChartVel w k (outerChartLiftPoint q) := by
  unfold OuterProfile.radialVelocity
  rw [outerChart_fderiv_lift, outerChartLiftPoint_height]
  exact outerChartField_velocity (g := g) hd hw hq

/-- The radial derivative of the velocity of the transition approximation on the graphs. -/
theorem outerChartField_radial_lift {k : K} {q : OuterChartPoint}
    (hq : outerChartLiftPoint q ∈ A.dom k) :
    fderiv ℝ (OuterProfile.radialVelocity
        (fun p ↦ g.outerChartField w k (outerChartLiftPoint p)))
      (outerChartHeightPoint (A.eps (A.base k)) (fun q ↦ g.rise k (outerChartLiftPoint q)) q)
        (1, 0) = -1 + C.charge k (outerChartLiftPoint q) +
          A.eps (A.base k) * C.slope k (outerChartLiftPoint q) +
            C.root k (outerChartLiftPoint q) * (C.rate k (outerChartLiftPoint q) *
              A.one w k (outerChartLiftPoint q) +
                seedTaperDir seedTaperNull (A.one w) k (outerChartLiftPoint q)) *
              (1 + A.eps (A.base k) * C.speed k (outerChartLiftPoint q))⁻¹ := by
  let V : Lift → ℝ := fun p ↦ 2 * fderiv ℝ (g.outerChartField w k) p seedTaperNull
  have h₁ : OuterProfile.radialVelocity (fun p ↦ g.outerChartField w k (outerChartLiftPoint p)) =
      fun p ↦ V (outerChartLiftPoint p) :=
    funext fun p ↦ congrArg (2 * ·) (outerChart_fderiv_lift (g.outerChartField w k) p (1, 0))
  rw [h₁, outerChart_fderiv_lift, outerChartLiftPoint_height]
  exact outerChartField_radial (g := g) hd hw hq

end SeedTaperGraph

end NLW
