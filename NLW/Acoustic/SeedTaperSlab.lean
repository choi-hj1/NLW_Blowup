module

public import NLW.Acoustic.SeedTaperSlowModel
public import NLW.Acoustic.SeedTaperJetCompare
import NLW.Angular.InwardVelocityMargin
import NLW.Angular.InwardPhysicalExtension
import NLW.Angular.InwardHistoryStart
import NLW.Radial.Principal
import all NLW.Angular.InwardSpherePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tapered inward potential on the radial slab

Section 3.5. Bounds of the tapered inward potential in the physical coordinates `(κ, J y, θ)`, for
`κ` from the start of the slab to twice the radial cut, uniformly in all odd exponents of the
rounding window: for `L₀ > 0` and small `ε`, polynomial jets and two-sided bounds of the null
velocity.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ

/-- A function which is smooth on a closed half space agrees there with a globally
smooth function, whose first two derivatives there obey every common bound of the
one-sided derivatives up to order two. -/
theorem exists_seedTaper_extension {a : ℝ} {U : InwardSpherePoint → ℝ}
    (hU : ContDiffOn ℝ ∞ U (inwardSphereDomain a)) :
    ∃ V : InwardSpherePoint → ℝ, ContDiff ℝ ∞ V ∧ EqOn V U (Ici a ×ˢ univ) ∧
      ∀ z ∈ (Ici a ×ˢ univ : Set InwardSpherePoint), ∀ {b : ℝ},
        (∀ k ≤ 2, ‖iteratedFDerivWithin ℝ k U (inwardSphereDomain a) z‖ ≤ b) →
          ‖fderiv ℝ V z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ b := by
  obtain ⟨V, hV, he, -, -⟩ := exists_contDiff_halfSpace_extension a hU
  refine ⟨V, hV, he, fun z hz b hb ↦ ?_⟩
  have hD : UniqueDiffOn ℝ (inwardSphereDomain a) := uniqueDiffOn_inwardSphereDomain a
  have he' : EqOn V U (inwardSphereDomain a) := he
  have key (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k V z‖ ≤ b := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hD (hV.of_le (by simp)).contDiffAt hz,
      iteratedFDerivWithin_congr he' hz]
    exact hb k hk
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h2
  exact ⟨h1, h2⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The tapered inward potential in the physical coordinates. -/
@[expose] def slabPotential (u : H.Index) : InwardSpherePoint → ℝ :=
  (H.stage u r).physicalPotential (H.packet u) (incidentLabels hN hΛ) r u.eps (radialCut u.eps)
    (H.radialPotential u)

theorem rapid_fast (u : H.Index) (k : Fin (H.packet u).count) {j : ℕ} (hj : j ≤ r + 2) :
    RapidProfile u.start univ ((H.stage u r).fast () k j).representative :=
  ((H.history u).bounds r le_rfl).rapid_sphere_fast (H.packet u) (H.stage u r)
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1) k hj

theorem slabPotential_contDiffOn (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiffOn ℝ ∞ (H.slabPotential u) (inwardSphereDomain u.start) :=
  (H.stage u r).contDiffOn_physicalPotential (H.packet u) (incidentLabels hN hΛ) r u.eps
    (radialCut u.eps) (H.radialPotential_contDiffOn hℓ u) fun k _ hj ↦ H.rapid_fast u k hj

/-- The jets of the tapered potential on the slab are polynomial in `1/ε`. -/
theorem exists_slabPotential_jet_le (hℓ : 0 < seedTaperEll N Λ aStar) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ e : ℕ, ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ k ≤ n,
      ∀ κ ∈ Icc u.start (2 * radialCut u.eps), ∀ (y : UnitSphere) (θ : Angles),
        ‖iteratedFDerivWithin ℝ k (H.slabPotential u) (inwardSphereDomain u.start)
          (κ, u.radius • (y : Space), θ)‖ ≤ C * u.eps⁻¹ ^ e := by
  obtain ⟨B, hB, hf, hs⟩ := H.weighted (n + 1) (n + 1) 0 0
  obtain ⟨C, hC, η, hη, h⟩ := History.exists_physical_potential_velocity_jet_bound hN hΛ
    H.coeff_zero H.coeff_rec hℓ n r (fun u : H.Index ↦ H.packet u) H.stage H.profile H.history
    (fun u ↦ u.eps_pos) (fun u ↦ (H.scales u).eps_le_one) (fun u ↦ (H.start_mem u).1)
    (fun u ↦ (by norm_num : (1 : ℝ) ≤ 20).trans (H.scales u).twenty_le)
    (fun u ↦ (H.scales u).alpha_pos) (fun u ↦ (H.scales u).alpha_lt) (fun u ↦ (H.scales u).round)
    H.slope (fun u ↦ (H.slope_smooth u).1) H.slope_ode H.slope_compare hB hB hf
    (fun r' hr' u j hj m w hw t ht y ↦ by
      have h1 := hs r' hr' u j hj m w hw t ht y
      rwa [pow_zero, div_one] at h1)
  exact ⟨C, hC, _, η, hη, fun u hu k hk κ hκ y θ ↦ (h u hu r le_rfl k hk κ hκ y θ).1⟩

/-- The null velocity of the tapered potential is comparable to `1/κ` on the slab. -/
theorem exists_slabVelocity_bounds (hℓ : 0 < seedTaperEll N Λ aStar) :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ κ ∈ Icc u.start (2 * radialCut u.eps),
      ∀ (y : UnitSphere) (θ : Angles),
        1 / (2 * κ) ≤ (H.stage u r).physicalVelocity (H.packet u) (incidentLabels hN hΛ) r u.eps
          (radialCut u.eps) (H.radialPotential u) (κ, u.radius • (y : Space), θ) ∧
        (H.stage u r).physicalVelocity (H.packet u) (incidentLabels hN hΛ) r u.eps
          (radialCut u.eps) (H.radialPotential u) (κ, u.radius • (y : Space), θ) ≤ 258 / κ := by
  obtain ⟨C₀, hC₀, hmargin⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le r
  obtain ⟨C₁, hC₁, hfast, hslow⟩ := H.weighted 1 1 1 0
  let C := C₀ * (C₁ + C₁)
  have hC : 0 ≤ C := by positivity
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (3 / 4 : ℝ) < 1 / 2 := by
    have h1 : ContinuousAt (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousAt
    have h2 : (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) 0 < 1 / 2 := by
      beta_reduce
      rw [Real.zero_rpow (by norm_num), mul_zero]
      norm_num
    exact nhdsWithin_le_nhds (h1.eventually_lt continuousAt_const h2)
  obtain ⟨η, hη, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨η, hη, fun u hu κ hκ y θ ↦ ?_⟩
  have hε := u.eps_pos
  have ha := (H.start_mem u).1
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans hκ.1)
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos hε 2) hℓ
  let Rb := radialRatio u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (H.slope u)
    (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) κ)
  have hRb : 2 * derivWithin (H.radialPotential u) (Ici u.start) κ = Rb := by
    have h1 : derivWithin (H.radialPotential u) (Ici u.start) κ = Rb / 2 :=
      (hasDerivAt_inwardRadialPotential (H.scales u).alpha_pos hL (H.slope_smooth u).1
        hκ₀).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici u.start κ hκ.1)
    rw [h1]
    ring
  have hest := hmargin (H.packet u) (H.stage u r) (incidentLabels hN hΛ) (H.radialPotential u)
    le_rfl hε (H.scales u).eps_le_one ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha) hC₁ hC₁
    (H.radialPotential_contDiffOn hℓ u) (fun k j hj ↦ H.rapid_fast u k hj)
    (fun k j hj l hl w hw z ↦ hfast r le_rfl u k j hj l hl w hw z)
    (fun j hj m hm s hs x ↦ by
      have h1 := hslow r le_rfl u j hj m [] (by simpa only [List.length_nil, add_zero] using hm)
        s hs x
      rwa [pow_one] at h1) κ hκ y θ
  rw [hRb] at hest
  have hp := (htail (show u.eps ∈ Ioo 0 η from ⟨hε, hu⟩)).2 u.alpha (H.scales u).alpha_pos
    (H.scales u).alpha_lt (H.scales u).round (H.scales u).log_round (H.slope u) (H.slope_ode u)
    (H.slope_compare u) κ ⟨ha.trans hκ.1, hκ.2.trans (by linarith only [hK])⟩
  have hlo : 1 < κ * Rb := hp.2.1
  have hhi : κ * Rb ≤ 257 := hp.2.2.1
  have hsm := (htail (show u.eps ∈ Ioo 0 η from ⟨hε, hu⟩)).1.le
  have h1 := abs_le.1 (hest.trans hsm)
  rw [mul_sub] at h1
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1.1, hlo]
  · rw [le_div_iff₀ hκ₀]
    linarith only [h1.2, hhi]

end SeedTaperHistory

end NLW
