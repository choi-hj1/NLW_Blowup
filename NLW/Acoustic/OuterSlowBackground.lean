module

public import NLW.Acoustic.OuterSlowProfile
public import NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.GraphTrialOuterSections
import NLW.Acoustic.OuterDampingSecondJet
import NLW.Acoustic.OuterDampingSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The background read from the slow solution

Lemma 4.7 (Section 4.5) as a comparison function in Section 6.3. In every cap frame the comparison
jet read from a profile which is equal to the slow potential on the sphere near a point satisfies
(3.6) with `L = ε² ℓ` and without damping, and its first entry is the velocity `R`, which is at
least `1 / 2`. This is the premise on the leading equation in
`exists_baseFamilyOuterReferenceEstimates_of_leading` at that point. The slow radius is `J = ε J'`,
with `J'` the radius which is `J / ε` in Section 6.2.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

variable {ε c₀ ℓ J J' a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ}

/-- The comparison jet of the slow solution in a cap frame. The profile `G` must agree
with the slow potential only on the unit sphere and only near the point, so that
it may be the part of a glued comparison function where one cutoff is one. -/
theorem OuterSlowSolution.capBackground_modelRhs (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hk : 1 ≤ k) (hD : IsOpen D) (hJ : J = ε * J') (mode : FiniteGraphNormalization) (Ω : Angles)
    {height G : Phys → ℝ} {t : ℝ} {θ : Angles} {y pole : UnitSphere} {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) (hy : y ∈ D)
    (hκ : roundSlowPacketTime ε c₀ (height (t, θ, (y : Space))) ∈ Ioo a b)
    (hG : ContDiffAt ℝ 2 G (height (t, θ, (y : Space)), θ, (y : Space)))
    (he : ∀ᶠ q : Phys in 𝓝 (height (t, θ, (y : Space)), θ, (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    let B := acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J' Ω height G (t, θ, (y : Space)))
    (acousticOuterJet B.2.1.1 B.2.1.2).modelRhs (ε ^ 2 * ℓ) B.1.1.1.2 0 = 0 ∧
      B.2.1.1.1 = V (roundSlowPacketTime ε c₀ (height (t, θ, (y : Space))), (y : Space)) ∧
      1 / 2 ≤ B.2.1.1.1 := by
  intro B
  set κ := height (t, θ, (y : Space)) with hκdef
  let e := acousticCapBasis pole y hcap
  have he₀ : e 0 = (y : Space) := acousticCapBasis_apply pole y hcap 0
  let g : ℝ × ℝ × Space → ℝ := fun q => G (dampingOrbit ε Ω θ q)
  have hor : dampingOrbit ε Ω θ (0, κ, (y : Space)) = (κ, θ, (y : Space)) := by
    simp [dampingOrbit]
  have hg : ContDiffAt ℝ 2 g (0, κ, (y : Space)) := by
    have hG' : ContDiffAt ℝ 2 G (dampingOrbit ε Ω θ (0, κ, (y : Space))) := by rw [hor]; exact hG
    exact hG'.comp _ (contDiff_dampingOrbit ε Ω θ).contDiffAt
  have hslab : Icc a b ×ˢ outerSlowCone D ∈ 𝓝 (roundSlowPacketTime ε c₀ κ, (y : Space)) :=
    mem_of_superset ((isOpen_Ioo.prod (isOpen_outerSlowCone hD)).mem_nhds
      ⟨hκ, coe_mem_outerSlowCone hy⟩) (prod_mono Ioo_subset_Icc_self le_rfl)
  have hs : ContDiffAt ℝ 2 (outerSlowGraph ε c₀ P) (0, κ, (y : Space)) := by
    have hP : ContDiffAt ℝ 2 P (roundSlowPacketTime ε c₀ κ, (y : Space)) :=
      (h.potential_smooth.contDiffAt hslab).of_le (by exact_mod_cast Nat.succ_le_succ hk)
    exact hP.comp (0, κ, (y : Space))
      (((contDiff_const.sub contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffAt)
  have hev : ∀ᶠ q : ℝ × ℝ × Space in 𝓝 (0, κ, (y : Space)), ‖q.2.2‖ = 1 →
      g q = outerSlowGraph ε c₀ P q := by
    have hc : Tendsto (dampingOrbit ε Ω θ) (𝓝 (0, κ, (y : Space))) (𝓝 (κ, θ, (y : Space))) := by
      have := (contDiff_dampingOrbit ε Ω θ (n := 0)).continuous.tendsto (0, κ, (y : Space))
      rwa [hor] at this
    exact (hc.eventually he).mono fun q hq hn => hq hn
  have hjet := scaledAcousticGraphJet_congr_sphere (J := J) hg hs hev e he₀
  have h₁ : B.2.1.1 = acousticOuterFirst (scaledAcousticGraphJet J g 0 κ y e) :=
    acousticCapComparisonFirst_eq_scaledAcousticGraphJet hJ Ω θ y pole hcap G
      (hG.differentiableAt (by simp))
  have h₂ : B.2.1.2 = acousticOuterSecond (scaledAcousticGraphJet J g 0 κ y e) :=
    acousticCapComparisonSecond_eq_scaledAcousticGraphJet hJ Ω θ y pole hcap G hG
  obtain ⟨hR, hm⟩ := h.modelGraphRhs_eq_zero hk hD hκ hy 0
  have hfirst : B.2.1.1.1 = V (roundSlowPacketTime ε c₀ κ, (y : Space)) := by
    rw [h₁, hjet]
    exact hR
  refine ⟨?_, hfirst, ?_⟩
  · rw [h₁, h₂, hjet, acousticOuterJet_split]
    change (scaledAcousticGraphJet J (outerSlowGraph ε c₀ P) 0 κ y e).modelRhs (ε ^ 2 * ℓ) κ 0 = 0
    rw [scaledAcousticGraphJet_modelRhs_eq he₀ hs]
    exact hm
  · rw [hfirst]
    exact h.velocity_lower _ (Ioo_subset_Icc_self hκ) y hy

end NLW
