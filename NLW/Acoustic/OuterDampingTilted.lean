module

public import NLW.Acoustic.OuterDampingFamily
public import NLW.Acoustic.TiltedTimeRadii
import NLW.Acoustic.OuterDampingCaps
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! # The tilted time from the outer solution

Section 4.1, (4.8) and (4.9), and Proposition 6.3. The graphs of the outer solution, with the
parameter translated so that the last one has the parameter `3/2`, and the undamped profile form the
data `SeedTiltedTime` of the crossing of the height one. The lower bound of the time coefficient is
half of the lower bound of the undamped time matrix.

The results summarized here hold under the hypotheses of `OuterDampingProfiles.seedTiltedTime`.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- The heights with the parameter translated by `D - 3/2`. -/
@[expose] def dampingTiltedHeight (height : P → ℝ) (D : ℝ) (z : P) : ℝ :=
  height (z.1 + (D - 3 / 2), z.2)

/-- Some graphs with parameters larger than the initial one still lie in the
region of the interior phase. -/
theorem OuterDampingInterior.exists_later_start {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {low high cap : ℝ} {base : ℝ → P → ℝ} (I : OuterDampingInterior u low high cap base) :
    ∃ s ∈ Ioo a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere), low < u.height (s, θ, (y : Space)) := by
  have hcs : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let Q : Set ((ℝ × ℝ) × UnitSphere) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hc : Continuous fun q : ℝ × ((ℝ × ℝ) × UnitSphere) ↦
      u.height (q.1, q.2.1, (q.2.2 : Space)) :=
    u.height_smooth.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (continuous_subtypeVal.comp continuous_snd.snd)))
  have hev : ∀ᶠ s in 𝓝 a, ∀ q ∈ Q, low < u.height (s, q.1, (q.2 : Space)) :=
    hQ.eventually_forall_of_forall_eventually fun q _ ↦
      hc.continuousAt.eventually (Ioi_mem_nhds (I.low_lt q.1 q.2))
  obtain ⟨s, hs, hsI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT u.start_lt)).exists
  refine ⟨s, hsI, fun θ y ↦ ?_⟩
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative
    (g := fun θ : ℝ × ℝ ↦ u.height (s, θ, (y : Space)))
    (fun r ↦ acousticPhysicalPeriodic_firstAngle u.height_periodic s r y)
    (fun r ↦ acousticPhysicalPeriodic_secondAngle u.height_periodic s r y) θ
  rw [show u.height (s, θ, (y : Space)) = u.height (s, θ', (y : Space)) from he]
  exact hs (θ', y) ⟨hθ', mem_univ _⟩

/-- Section 4.1, (4.8) and (4.9): the profiles of the damping family give the data of the tilted
foliation. The graph parameters start at any value of the open slab. -/
theorem OuterDampingProfiles.seedTiltedTime {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {base : ℝ → P → ℝ} {cap ϱ : ℝ} {n₀ N : ℕ} {U : ℝ → P → ℝ}
    (hU : OuterDampingProfiles u base cap ϱ n₀ N U)
    (hstop : ∀ (θ : ℝ × ℝ) (y : UnitSphere), u.height (D, θ, (y : Space)) < -(1 / 4))
    {δ : ℝ} (hδ : δ ∈ Icc 0 cap) {s : ℝ} (hs : s ∈ Ioo a D) {G : Cover → ℝ}
    (hG : ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ κ ∈ Ioo (-(1 / 4)) (u.height (a, θ, (y : Space))),
      (fun q : Cover ↦ G q) =ᶠ[𝓝 (θ, κ, (y : Space))] fun q ↦ U δ (q.2.1, q.1, q.2.2)) :
    SeedTiltedTime ε α ℓ J (s - (D - 3 / 2)) (u.mass / 2) Ω (dampingTiltedHeight u.height D) G := by
  let c := D - 3 / 2
  let Φ : P → P := fun z ↦ (z.1 + c, z.2)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hd (z v : P) : fderiv ℝ (dampingTiltedHeight u.height D) z v =
      fderiv ℝ u.height (Φ z) v := by
    have h₁ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ P) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).add_const (((c, 0) : P))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      exact Prod.ext rfl (add_zero _).symm
    have h₂ := (u.height_smooth.differentiable (by simp) (Φ z)).hasFDerivAt.comp z h₁
    exact DFunLike.congr_fun h₂.fderiv v
  refine ⟨u.height_smooth.comp hΦ, fun i z ↦ ?_, fun t _ θ y ↦ ?_, fun θ y ↦ ?_, ?_⟩
  · have hz : Φ (z + acousticPhysicalAnglePeriod i) = Φ z + acousticPhysicalAnglePeriod i :=
      Prod.ext (add_right_comm _ _ _) rfl
    change u.height (Φ (z + acousticPhysicalAnglePeriod i)) = u.height (Φ z)
    rw [hz, u.height_periodic i]
  · rw [hd]
    exact u.height_rate _
  · change u.height (3 / 2 + (D - 3 / 2), θ, (y : Space)) < _
    rw [add_sub_cancel]
    exact hstop θ y
  · intro t ht θ pole y hy x hκ
    have hκ' : (-(1 / 4) : ℝ) < u.height (t + c, θ, (y : Space)) := hκ
    have htc : t + c ∈ Ioo a D := by
      have h₁ : s ≤ t + c := by
        change s ≤ t + (D - 3 / 2)
        linarith only [ht.1]
      have h₂ : t + c ≤ D := by
        change t + (D - 3 / 2) ≤ D
        linarith only [ht.2]
      refine ⟨hs.1.trans_le h₁, lt_of_le_of_ne h₂ fun he ↦ ?_⟩
      rw [he] at hκ'
      exact (hκ'.trans (hstop θ y)).false
    have hlt : u.height (t + c, θ, (y : Space)) < u.height (a, θ, (y : Space)) :=
      strictAnti_damping_height u.height_smooth u.height_rate (θ, (y : Space)) htc.1
    have hle := hU.time_lower δ hδ (t + c) htc θ pole y hy hκ'
    have hspeed : acousticPhysicalHeightSpeed .outgoing ε (dampingTiltedHeight u.height D) x =
        acousticPhysicalHeightSpeed .outgoing ε u.height (t + c, θ, (y : Space)) := by
      simp only [acousticPhysicalHeightSpeed, hd]
      rfl
    have hshear : acousticPhysicalSectionGradient J Ω (dampingTiltedHeight u.height D) x =
        acousticPhysicalSectionGradient J Ω u.height (t + c, θ, (y : Space)) := by
      funext j
      simp only [acousticPhysicalSectionGradient, hd]
      rfl
    have hjet : scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
        (fun q : ℝ × ℝ × Space ↦ G (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0
          (u.height (t + c, θ, (y : Space))) y (acousticCapBasis pole y hy) =
        scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
          (fun q ↦ U δ (dampingOrbit ε Ω θ q)) 0 (u.height (t + c, θ, (y : Space))) y
            (acousticCapBasis pole y hy) := by
      let κ := u.height (t + c, θ, (y : Space))
      let φ : ℝ × ℝ × Space → Cover := fun q ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      have hφ : Continuous φ :=
        ((continuous_fst.smul continuous_const).add continuous_const).prodMk continuous_snd
      have hφ0 : φ (0, κ, (y : Space)) = (θ, κ, (y : Space)) := by simp [φ]
      have hev : (fun q ↦ G (φ q)) =ᶠ[𝓝 (0, κ, (y : Space))] fun q ↦ U δ (dampingOrbit ε Ω θ q) :=
        (hG θ y κ ⟨hκ', hlt⟩).comp_tendsto (hφ0 ▸ hφ.tendsto (0, κ, (y : Space)))
      have h₁ : fderiv ℝ (fun q ↦ G (φ q)) =ᶠ[𝓝 (0, κ, (y : Space))] _ := hev.fderiv
      change scaledAcousticGraphJet _ (fun q ↦ G (φ q)) 0 κ y _ = _
      simp only [scaledAcousticGraphJet, phaseGraphRadial, h₁.fderiv_eq, h₁.eq_of_nhds]
      rfl
    have hx : dampingTiltedHeight u.height D x = u.height (t + c, θ, (y : Space)) := rfl
    simp only
    rw [hspeed, hshear, hx, hjet]
    exact hle

end NLW
