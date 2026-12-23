module

public import NLW.Acoustic.OuterPhaseBounds
public import NLW.Acoustic.OuterPhaseExpandWordJet
public import NLW.Acoustic.RayPhasePassageUnits
import NLW.Acoustic.OuterPhaseExpandSphere
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase and its references

Theorem 2. In the proof, in every region the exact undamped phase is compared with a reference. This
file defines the closeness (`OuterPhaseExpandClose`, a hypothesis on the two functions) and passes
descriptions from a reference to the function. The descriptions of the phase use only the values at
unit directions, so a formula for the reference is needed there only.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The function `U` of the height, of angles of the period one and of the position is close to
`ref` at the point `p`: `ref` is twice differentiable there, and the mixed words of `U - ref` of the
lengths one and two, in the height, in the two angles and along the three rotations divided by `J`,
are at most `ε⁵` at `p`. -/
structure OuterPhaseExpandClose (J ε : ℝ) (U ref : Phys → ℝ) (p : Phys) : Prop where
  regular : ContDiffAt ℝ 2 ref p
  words : ∀ q : List MixedLetter, 0 < q.length → q.length ≤ 2 →
    ‖dampingAmbientWord J (fun z ↦ U z - ref z) q p‖ ≤ ε ^ 5

/-- The profile with angles of the period `2 π` which comes from a function of the height, of angles
of the period one and of the position. -/
@[expose] def outerPhaseExpandSeed (U : Phys → ℝ) : Angles × ℝ × Space → ℝ :=
  rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun q ↦ U (q.2.1, q.1, q.2.2)

variable {ι : Type*} {J ε κ : ℝ} {n : UnitSphere} {F F' : Profile → ℝ}

/-- `OuterPhaseNear` depends only on the values at the unit directions near the point, for a profile
which is twice differentiable there. -/
theorem OuterPhaseNear.congr_sphere {c Λ M : ℝ} (h : OuterPhaseNear ι J ε c Λ M F κ n)
    (hF : ContDiffAt ℝ 2 F' (0, κ, (n : Space)))
    (he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → F' q = F q) :
    OuterPhaseNear ι J ε c Λ M F' κ n := by
  obtain ⟨s, w, g₁, g₂, η, hlead, h'⟩ := h
  exact ⟨s, w, g₁, g₂, η, hlead.congr_sphere hF he, h'⟩

/-- The second radial coefficient depends only on the values at the unit directions near the point,
for profiles which are twice differentiable there. -/
theorem outerPhaseExpand_radial_congr_sphere (hF : ContDiffAt ℝ 2 F (0, κ, (n : Space)))
    (hF' : ContDiffAt ℝ 2 F' (0, κ, (n : Space)))
    (he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → F' q = F q) :
    fderiv ℝ (phaseGraphRadial F') (0, κ, (n : Space)) (0, 1, 0) =
      fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) := by
  have hD : ContDiffAt ℝ 2 (fun q ↦ F' q - F q) (0, κ, (n : Space)) := hF'.sub hF
  have h₀ := outerPhaseLeading_of_sphere_zero (J := 1) (ε := 1) (fun i : Empty ↦ i.elim) hD
    (he.mono fun q hq hq₁ ↦ sub_eq_zero.mpr (hq hq₁))
  have h₁ := h₀.second 0 1 0 1 0 (inner_zero_right _)
  have h₂ : outerPhaseSecond (fun q ↦ F' q - F q) (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) = 0 := by
    simpa using h₁
  have h₃ := outerPhaseSecond_add hF hD (0, 1, 0) (0, 1, 0)
  have h₄ : (fun q ↦ F q + (F' q - F q)) = F' := funext fun q ↦ add_sub_cancel _ _
  rw [h₄, h₂, add_zero] at h₃
  rw [fderiv_outerPhase_radial hF', fderiv_outerPhase_radial hF, h₃]

section Read

variable {N : ℕ} {U ref : Phys → ℝ} {θ : Angles}

/-- The restriction of the profile to an orbit of the clock. -/
theorem rayGeomSlice_outerPhaseExpandSeed (N : ℕ) (ε : ℝ) (θ : Angles) (U : Phys → ℝ) :
    rayGeomSlice (ε⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) =
      fun q ↦ U (dampingOrbit ε ((2 * Real.pi)⁻¹ • seedTaperRates N) ((2 * Real.pi)⁻¹ • θ) q) :=
  rayGeomSlice_outerPhaseExpand N ε θ U

/-- The components of the velocity of the clock for angles of the period one are at most one. -/
private theorem abs_rates_le (hN : 0 < N) : |((2 * Real.pi)⁻¹ • seedTaperRates N).1| ≤ 1 ∧
    |((2 * Real.pi)⁻¹ • seedTaperRates N).2| ≤ 1 := by
  have hN' : (10 : ℝ) ≤ ((10 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ 10 * N)
  have hN₀ : (0 : ℝ) < ((10 * N : ℕ) : ℝ) := by linarith only [hN']
  have hπ : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
  have key {x : ℝ} (hx : 0 ≤ x) (hx₂ : x ≤ 2) : |(2 * Real.pi)⁻¹ * (x / ((10 * N : ℕ) : ℝ))| ≤ 1 := by
    have h₁ : x / ((10 * N : ℕ) : ℝ) ≤ 1 := (div_le_one hN₀).mpr (by linarith only [hN', hx₂])
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * (1 : ℝ) := mul_le_mul hπ h₁ (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h₂ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  exact ⟨key zero_le_one one_le_two, key (Real.sqrt_nonneg 2) h₂⟩

/-- On an orbit of the clock the difference to a close reference has the description without waves
with the error `48 ε³`. The function `U` is twice differentiable at the point, `0 < ε ≤ 1` and
`N ≥ 1`. -/
theorem OuterPhaseExpandClose.leading (w : ι → OuterPhaseWave) (hN : 0 < N) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hU : ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))))
    (h : OuterPhaseExpandClose J ε U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space)))) :
    OuterPhaseLeading J ε (48 * ε ^ 3) 0 0 ∅ w
      (fun q ↦ rayGeomSlice (ε⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) q -
        rayGeomSlice (ε⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q) κ n := by
  rw [rayGeomSlice_outerPhaseExpandSeed, rayGeomSlice_outerPhaseExpandSeed]
  refine outerPhaseLeading_of_mixed (E := fun z ↦ U z - ref z) (σ := ε ^ 5) (ω₀ := 1) w hε hε₁
    (abs_rates_le hN).1 (abs_rates_le hN).2 (hU.sub h.regular) h.words (le_of_eq ?_)
  ring

/-- The profile is twice differentiable where the function is. -/
theorem contDiffAt_outerPhaseExpandSeed (hU : ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space)))) :
    ContDiffAt ℝ 2 (outerPhaseExpandSeed U) (θ, κ, (n : Space)) := by
  have hi : ContDiff ℝ 2 fun q : Angles × ℝ × Space ↦ ((q.2.1, ((2 * Real.pi)⁻¹ • q.1, q.2.2)) : Phys) :=
    contDiff_snd.fst.prodMk ((contDiff_fst.const_smul _).prodMk contDiff_snd.snd)
  exact ContDiffAt.comp (g := U)
    (f := fun q : Angles × ℝ × Space ↦ ((q.2.1, ((2 * Real.pi)⁻¹ • q.1, q.2.2)) : Phys)) (θ, κ, (n : Space)) hU
    hi.contDiffAt

/-- The restriction of the profile to an orbit of the clock is twice differentiable where the
function is. -/
theorem contDiffAt_slice_outerPhaseExpandSeed (rate : Angles)
    (hU : ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space)))) :
    ContDiffAt ℝ 2 (rayGeomSlice rate θ (outerPhaseExpandSeed U)) (0, κ, (n : Space)) := by
  have hi : ContDiffAt ℝ 2 (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Angles × ℝ × Space))
      (0, κ, (n : Space)) :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
  refine ContDiffAt.comp (g := outerPhaseExpandSeed U)
    (f := fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Angles × ℝ × Space)) (0, κ, (n : Space)) ?_ hi
  have h := contDiffAt_outerPhaseExpandSeed hU
  simpa only [zero_smul, zero_add] using h

/-- Passage from a reference to the function: if near the point the restriction of the reference to
the orbit is `V` at unit directions, and if `V` plus the difference satisfies `OuterPhaseNear`, then
the restriction of the function satisfies it with the same constants and has the same second radial
coefficient. The function is twice differentiable at the point. -/
theorem OuterPhaseNear.outerPhaseExpand_transfer {c Λ M : ℝ} {rate : Angles} {V : Profile → ℝ}
    (hU : ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))))
    (hr : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
      rayGeomSlice rate θ (outerPhaseExpandSeed ref) q = V q)
    (h : OuterPhaseNear ι J ε c Λ M (fun q ↦ V q + (rayGeomSlice rate θ (outerPhaseExpandSeed U) q -
      rayGeomSlice rate θ (outerPhaseExpandSeed ref) q)) κ n) :
    OuterPhaseNear ι J ε c Λ M (rayGeomSlice rate θ (outerPhaseExpandSeed U)) κ n ∧
      fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ (outerPhaseExpandSeed U))) (0, κ, (n : Space)) (0, 1, 0) =
        fderiv ℝ (phaseGraphRadial fun q ↦ V q + (rayGeomSlice rate θ (outerPhaseExpandSeed U) q -
          rayGeomSlice rate θ (outerPhaseExpandSeed ref) q)) (0, κ, (n : Space)) (0, 1, 0) := by
  have hF := contDiffAt_slice_outerPhaseExpandSeed rate hU
  have he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
      rayGeomSlice rate θ (outerPhaseExpandSeed U) q = V q + (rayGeomSlice rate θ (outerPhaseExpandSeed U) q -
        rayGeomSlice rate θ (outerPhaseExpandSeed ref) q) := by
    filter_upwards [hr] with q hq hq₁
    rw [hq hq₁, add_sub_cancel]
  obtain ⟨s, w, g₁, g₂, η, hl, hw⟩ := id h
  exact ⟨h.congr_sphere hF he, outerPhaseExpand_radial_congr_sphere hl.regular hF he⟩

/-- A property of the points near `(κ, (2 π)⁻¹ θ, n)` holds along the orbit near `(0, κ, n)`. -/
theorem eventually_outerPhaseExpand_orbit {ε : ℝ} (N : ℕ) {p : Phys → Prop}
    (h : ∀ᶠ z in 𝓝 ((κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) : Phys), p z) :
    ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)),
      p (dampingOrbit ε ((2 * Real.pi)⁻¹ • seedTaperRates N) ((2 * Real.pi)⁻¹ • θ) q) := by
  have hc : ContinuousAt (dampingOrbit ε ((2 * Real.pi)⁻¹ • seedTaperRates N) ((2 * Real.pi)⁻¹ • θ))
      (0, κ, (n : Space)) := by
    have h₁ : Continuous fun q : Profile ↦ ((q.2.1, (q.1 • (ε⁻¹ • ((2 * Real.pi)⁻¹ • seedTaperRates N)) +
        (2 * Real.pi)⁻¹ • θ, q.2.2)) : Phys) := by fun_prop
    exact h₁.continuousAt
  refine hc.eventually ?_
  have h₂ : dampingOrbit ε ((2 * Real.pi)⁻¹ • seedTaperRates N) ((2 * Real.pi)⁻¹ • θ) (0, κ, (n : Space)) =
      (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (0 : ℝ) • _ + _ = _
    rw [zero_smul, zero_add]
  rwa [h₂]

end Read

end NLW
