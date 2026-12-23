module

public import NLW.Acoustic.OuterDampingTilted
public import NLW.Acoustic.OuterDampingBudget
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingSphere
import all NLW.Acoustic.OuterDampingUndamped
import all NLW.Acoustic.OuterDampingShift
import all NLW.Acoustic.OuterDampingZero
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith

/-! # A later start of the damped evolution

Section 4.1, (4.8) and (4.9), and Corollary 6.4. The interior phases are exact through a graph which
is later than the first graph of the undamped outer solution. The damped evolution may start there,
while the undamped solution and the tilted time function are kept on the whole slab. On the first
part of the slab the undamped profile is the exact undamped graph itself, so the time coefficient is
bounded below by the mass.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

variable {k : ℕ} {ε α L J a D : ℝ} {Ω : Angles}

/-- The same undamped outer solution on the shorter slab `a₁ ≤ t ≤ D`. -/
@[expose] def OuterDampingUndamped.restrict (v : OuterDampingUndamped k ε α L J a D Ω) {a₁ : ℝ}
    (h : a ≤ a₁) (h₁ : a₁ < D) : OuterDampingUndamped k ε α L J a₁ D Ω :=
  { height := v.height
    graph := v.graph
    mass := v.mass
    flux := v.flux
    eps_pos := v.eps_pos
    start_pos := v.start_pos.trans_le h
    start_lt := h₁
    radius_large := v.radius_large
    radius_eq := v.radius_eq
    height_smooth := v.height_smooth
    height_periodic := v.height_periodic
    height_rate := v.height_rate
    graph_smooth := v.graph_smooth
    graph_periodic := v.graph_periodic
    equation := fun t ht ↦ v.equation t ⟨h.trans ht.1, ht.2⟩
    mass_pos := v.mass_pos
    flux_pos := v.flux_pos
    domain := fun t ht ↦ v.domain t ⟨h.trans ht.1, ht.2⟩
    mass_lower := fun t ht ↦ v.mass_lower t ⟨h.trans ht.1, ht.2⟩
    flux_le := fun t ht ↦ v.flux_le t ⟨h.trans ht.1, ht.2⟩
    reach := (mul_le_mul_of_nonneg_left (sub_le_sub_left h D)
      (mul_nonneg (by norm_num) v.flux_pos.le)).trans v.reach }

/-- Proposition 6.3: along the exact undamped graph the time coefficient on the moving section is at
least the lower bound of the time matrix, in the frame of every cap. -/
theorem OuterDampingUndamped.time_lower_graph (v : OuterDampingUndamped k ε α L J a D Ω)
    (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Icc a D) (θ : Angles) (pole y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)) :
    let x : P := (t, θ, (y : Space))
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * L))
      (fun s ↦ v.graph (dampingOrbit ε Ω θ s)) 0 (v.height x) y (acousticCapBasis pole y hy)
    v.mass ≤ (acousticOuterPhysicalSignedPrincipal .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε v.height x) α L (v.height x)
      (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω v.height x)
      (acousticCapRotationCoordinates pole y)).1 := by
  intro x jet
  let p := dampingZeroPoint ε J Ω v.height v.graph pole y t θ
  have hmass : ∀ z : Vec, v.mass * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients .outgoing ε α L 0 0 p y).1 *ᵥ z) := by
    intro z
    have h := v.mass_lower t ht θ pole y (acousticSphericalCap_mono (by norm_num) hy) z
    unfold dampingZeroPoint at h
    rwa [finiteAcousticPointCoefficients_cap_physical] at h
  have hjet : finiteAcousticPointJet .outgoing ε 0 p = acousticOuterFirst jet :=
    (damping_zeroPoint_jet (J := J) (Ω := Ω) (t := t) (θ := θ) v.eps_pos.ne' v.radius_eq
      v.height_smooth (fun x ↦ (v.height_rate x).ne) hy
        (v.graph_smooth.of_le (by exact_mod_cast hk)).contDiffAt).1
  have hle := damping_velocity_mass_le hmass
  rw [hjet] at hle
  exact hle

/-- Section 4.1, (4.8) and (4.9): the tilted time function on the whole slab. Let the profile `G`
have a tilted time function from every graph later than `a₁`. If at unit directions `G` is the exact
undamped graph at the heights from the graph `a₁` to the first graph, it has a tilted time function
from every graph later than the first one. -/
theorem OuterDampingUndamped.seedTiltedTime_of_later (v : OuterDampingUndamped k ε α L J a D Ω)
    (hk : 2 ≤ k) {a₁ : ℝ} (ha₁ : a₁ ∈ Ioo a D) {G : Cover → ℝ}
    (hlate : ∀ s ∈ Ioo a₁ D, SeedTiltedTime ε α L J (s - (D - 3 / 2)) (v.mass / 2) Ω
      (dampingTiltedHeight v.height D) G)
    (hreg : ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ),
      ContDiffAt ℝ 2 (fun q : P ↦ G (q.2.1, q.1, q.2.2)) (κ, θ, (y : Space)))
    (hearly : ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ), v.height (a₁, θ, (y : Space)) ≤ κ →
      κ < v.height (a, θ, (y : Space)) →
        ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → G (q.2.1, q.1, q.2.2) = v.graph q)
    {s : ℝ} (hs : s ∈ Ioo a D) :
    SeedTiltedTime ε α L J (s - (D - 3 / 2)) (v.mass / 2) Ω (dampingTiltedHeight v.height D) G := by
  have h₀ := hlate ((a₁ + D) / 2) ⟨by linarith only [ha₁.2], by linarith only [ha₁.2]⟩
  have hd (z w : P) : fderiv ℝ (dampingTiltedHeight v.height D) z w =
      fderiv ℝ v.height (z.1 + (D - 3 / 2), z.2) w :=
    congrArg (fun T ↦ T w) (fderiv_damping_shift v.height (D - 3 / 2) z)
  refine ⟨h₀.height_smooth, h₀.height_periodic, fun t _ θ y ↦ ?_, h₀.stop, ?_⟩
  · rw [hd]
    exact v.height_rate _
  · intro t ht θ pole y hy x hκ
    have hx : dampingTiltedHeight v.height D x = v.height (t + (D - 3 / 2), θ, (y : Space)) := rfl
    have h₁ : s ≤ t + (D - 3 / 2) := by linarith only [ht.1]
    have h₂ : t + (D - 3 / 2) ≤ D := by linarith only [ht.2]
    rcases lt_or_ge a₁ (t + (D - 3 / 2)) with hlt | hge
    · have hs' : (a₁ + (t + (D - 3 / 2))) / 2 ∈ Ioo a₁ D :=
        ⟨by linarith only [hlt], by linarith only [hlt, h₂]⟩
      exact (hlate _ hs').time_lower t ⟨by linarith only [hlt], ht.2⟩ θ pole y hy hκ
    · have hanti := strictAnti_damping_height v.height_smooth v.height_rate (θ, (y : Space))
      have hκ₁ : v.height (a₁, θ, (y : Space)) ≤ v.height (t + (D - 3 / 2), θ, (y : Space)) :=
        hanti.antitone hge
      have hκ₂ : v.height (t + (D - 3 / 2), θ, (y : Space)) < v.height (a, θ, (y : Space)) :=
        hanti (hs.1.trans_le h₁)
      have hle := v.time_lower_graph hk (t := t + (D - 3 / 2)) ⟨(hs.1.trans_le h₁).le, h₂⟩ θ pole y hy
      have hspeed : acousticPhysicalHeightSpeed .outgoing ε (dampingTiltedHeight v.height D) x =
          acousticPhysicalHeightSpeed .outgoing ε v.height
            (t + (D - 3 / 2), θ, (y : Space)) := by
        simp only [acousticPhysicalHeightSpeed, hd]
        rfl
      have hshear : acousticPhysicalSectionGradient J Ω (dampingTiltedHeight v.height D) x =
          acousticPhysicalSectionGradient J Ω v.height (t + (D - 3 / 2), θ, (y : Space)) := by
        funext j
        simp only [acousticPhysicalSectionGradient, hd]
        rfl
      have hjet := scaledAcousticGraphJet_congr_sphere (J := nullSphereRadius (α * L))
        (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) (hreg θ y _) (by simp))
        (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω)
          (v.graph_smooth.of_le (by exact_mod_cast hk)).contDiffAt (by simp))
        (eventually_dampingOrbit_sphere (hearly θ y _ hκ₁ hκ₂)) (acousticCapBasis pole y hy)
        (acousticCapBasis_apply pole y hy 0)
      simp only
      rw [hspeed, hshear, hx]
      refine (half_le_self v.mass_pos.le).trans (hle.trans (le_of_eq ?_))
      rw [← hjet]
      rfl

/-- Corollary 6.4: a later graph `a₁` of the undamped outer solution at which the damped evolution
starts. It lies above the height `low₀`, below which the seed is not used, and it is separated by
the constant height `level` from an earlier graph `s₂` of the slab. -/
structure OuterDampingLaterStart (v : OuterDampingUndamped k ε α L J a D Ω)
    (low₀ a₁ s₂ level : ℝ) : Prop where
  later : a < s₂
  start : s₂ < a₁
  stop : a₁ < D
  start_low : ∀ (θ : Angles) (y : UnitSphere), low₀ < v.height (a₁, θ, (y : Space))
  start_le : ∀ (θ : Angles) (y : UnitSphere), v.height (a₁, θ, (y : Space)) ≤ level
  level_lt : ∀ (θ : Angles) (y : UnitSphere), level < v.height (s₂, θ, (y : Space))

end NLW
