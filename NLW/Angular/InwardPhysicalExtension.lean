module

public import NLW.Angular.InwardVelocityMargin
public import NLW.Angular.SeeleyExtension

import NLW.Angular.SeeleyWeights
import all NLW.Angular.InwardSpherePatch
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth periodic extension of the inward physical potential

The Seeley weights give a smooth extension across the starting radius. The phase-first
profile uses physical positions evaluated at the scaled sphere radius.
-/

public section

open Set Filter
open scoped ContDiff

namespace NLW

/-- Smooth data on a closed product half-space have a global smooth extension agreeing
with every within jet and preserving every tangential translation period. -/
theorem exists_contDiff_halfSpace_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a : ℝ) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ EqOn g f (Ici a ×ˢ univ) ∧
      (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m g)
        (iteratedFDerivWithin ℝ m f (Ici a ×ˢ univ)) (Ici a ×ˢ univ)) ∧
      ∀ v : E, (∀ x : ℝ × E, a ≤ x.1 → f (x.1, x.2 + v) = f x) →
        ∀ x : ℝ × E, g (x.1, x.2 + v) = g x := by
  obtain ⟨c, hc⟩ := exists_seeley_weights
  exact exists_contDiff_seeley_extension c hc a hf

/-- Global differentiation after phase evaluation and dilation gives the original
within jets of the composed physical data, including at the starting radius. -/
theorem iteratedFDeriv_inwardPhaseGraph_eq_within_dilation
    {a J ε : ℝ} (Ω : ℝ × ℝ) {H : InwardSpherePoint → ℝ}
    {V : (ℝ × ℝ) × ℝ × Space → ℝ} (hV : ContDiff ℝ ∞ V)
    (he : EqOn V (fun p ↦ H (p.2.1, J • p.2.2, p.1)) (univ ×ˢ (Ici a ×ˢ univ)))
    {z : ℝ × ℝ × Space} (hz : a ≤ z.2.1) (m : ℕ) :
    iteratedFDeriv ℝ m (inwardPhaseGraph Ω ε V) z =
      iteratedFDerivWithin ℝ m
        ((H ∘ inwardPhysicalPhaseMap Ω ε) ∘ inwardAngularDirection J⁻¹)
        (univ ×ˢ (Ici a ×ˢ univ)) z := by
  let s : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
  have hu : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hG : ContDiff ℝ ∞ (inwardPhaseGraph Ω ε V) := by
    have h : inwardPhaseGraph Ω ε V = V ∘ inwardPhaseMap Ω ε := by
      funext p
      simp only [Function.comp_apply, inwardPhaseMap_apply, inwardPhaseGraph]
    rw [h]
    exact hV.comp (inwardPhaseMap Ω ε).contDiff
  have he' : EqOn (inwardPhaseGraph Ω ε V)
      (inwardPhaseGraph Ω ε (fun p ↦ H (p.2.1, J • p.2.2, p.1))) s :=
    fun p hp ↦ he ⟨mem_univ _, hp.2.1, mem_univ _⟩
  have hz' : z ∈ s := ⟨mem_univ _, hz, mem_univ _⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hG.of_le (by simp)).contDiffAt hz',
    iteratedFDerivWithin_congr he' hz', inwardPhaseGraph_eq_physical_dilation]

namespace InwardSequenceStage

variable {N Λ : ℕ} {a aStar J D d : ℝ}
  (P : InwardPacketData N Λ aStar J D d)
  (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The tapered physical potential is periodic in the first phase coordinate
at every ambient position. -/
theorem physicalPotential_periodic_fst (A : IncidentLabels N Λ) (r : ℕ)
    (ε K : ℝ) (Gb : ℝ → ℝ) (t : ℝ) (v : Space) (θ₂ : ℝ) :
    Function.Periodic (fun θ₁ ↦ S.physicalPotential P A r ε K Gb (t, v, (θ₁, θ₂)))
      (2 * Real.pi) := by
  intro θ₁
  have h := S.sphereCorrection_periodic_fst P A r ε t (J⁻¹ • v) θ₂ θ₁
  dsimp only at h
  simp only [physicalPotential, inwardTaperedGraph, physicalCorrection,
    inwardGraphUnitCoordinates, physicalSlow, sphereSlow, h]

/-- The tapered physical potential is periodic in the second phase coordinate
at every ambient position. -/
theorem physicalPotential_periodic_snd (A : IncidentLabels N Λ) (r : ℕ)
    (ε K : ℝ) (Gb : ℝ → ℝ) (t : ℝ) (v : Space) (θ₁ : ℝ) :
    Function.Periodic (fun θ₂ ↦ S.physicalPotential P A r ε K Gb (t, v, (θ₁, θ₂)))
      (2 * Real.pi) := by
  intro θ₂
  have h := S.sphereCorrection_periodic_snd P A r ε t (J⁻¹ • v) θ₁ θ₂
  dsimp only at h
  simp only [physicalPotential, inwardTaperedGraph, physicalCorrection,
    inwardGraphUnitCoordinates, physicalSlow, sphereSlow, h]

/-- The dilated physical potential in phase-first coordinates has a global smooth
representative with both angle periods. On the closed half-space it has the exact
values and all within jets of the dilated potential. Its radial velocity after phase
substitution is the original one-sided velocity, including at the initial radius. -/
theorem exists_contDiff_physicalPotential_phase_extension
    (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ) {Gb : ℝ → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) :
    let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
    let f := fun p : (ℝ × ℝ) × ℝ × Space ↦
      S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1)
    ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
      (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V) (iteratedFDerivWithin ℝ m f s) s) ∧
      (∀ t v θ₂, Function.Periodic (fun θ₁ ↦ V ((θ₁, θ₂), t, v)) (2 * Real.pi)) ∧
      (∀ t v θ₁, Function.Periodic (fun θ₂ ↦ V ((θ₁, θ₂), t, v)) (2 * Real.pi)) ∧
      ∀ (Ω : ℝ × ℝ) (τ t : ℝ), a ≤ t → ∀ x : UnitSphere,
        phaseGraphRadial (inwardPhaseGraph Ω ε V) (τ, t, (x : Space)) =
          S.physicalVelocity P A r ε K Gb (t, J • (x : Space), (τ / ε) • Ω) := by
  intro s f
  obtain ⟨H, hH, he, _, hp⟩ := exists_contDiff_halfSpace_extension a
    (S.contDiffOn_physicalPotential P A r ε K hGb hF)
  let T (p : (ℝ × ℝ) × ℝ × Space) : InwardSpherePoint := (p.2.1, J • p.2.2, p.1)
  let V := H ∘ T
  have hT : ContDiff ℝ ∞ T := by
    dsimp only [T]
    fun_prop
  have hV : ContDiff ℝ ∞ V := hH.comp hT
  have hEq : EqOn V f s := fun p hp' ↦ he (show T p ∈ Ici a ×ˢ univ from
    ⟨hp'.2.1, mem_univ _⟩)
  have hu : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  refine ⟨V, hV, hEq, ?_, ?_, ?_, ?_⟩
  · intro m p hp'
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hV.of_le (by simp)).contDiffAt hp']
    exact iteratedFDerivWithin_congr hEq hp' m
  · intro t v θ₂ θ₁
    have h₁ := hp (0, (2 * Real.pi, 0)) (by
      rintro ⟨t', v', θ₁', θ₂'⟩ _
      simpa only [Prod.mk_add_mk, add_zero] using
        S.physicalPotential_periodic_fst P A r ε K Gb t' v' θ₂' θ₁')
      (t, J • v, (θ₁, θ₂))
    simpa only [Prod.mk_add_mk, add_zero, Function.comp_apply, V, T] using h₁
  · intro t v θ₁ θ₂
    have h₂ := hp (0, (0, 2 * Real.pi)) (by
      rintro ⟨t', v', θ₁', θ₂'⟩ _
      simpa only [Prod.mk_add_mk, add_zero] using
        S.physicalPotential_periodic_snd P A r ε K Gb t' v' θ₁' θ₂')
      (t, J • v, (θ₁, θ₂))
    simpa only [Prod.mk_add_mk, add_zero, Function.comp_apply, V, T] using h₂
  · intro Ω τ t ht x
    exact S.phaseGraphRadial_eq_physicalVelocity P A r hGb hF ht x Ω
      (hV.of_le (by simp)) (fun q hq ↦ hEq (show ((τ / ε) • Ω, q, (x : Space)) ∈ s from
        ⟨mem_univ _, hq, mem_univ _⟩))

end InwardSequenceStage

/-- On a tail of the canonical parameter interval, each actual inward history stage
has a global smooth periodic phase profile. The reciprocal radial bound required by
scaled transfer holds for this profile on the original closed slab. -/
theorem exists_uniform_inward_singleton_histories_physical_extension
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) {d : ℝ} (hd : 1 ≤ d) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let L := fun u => ε u ^ 2 * ℓ
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      let K := fun u => radialCut (ε u)
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u => 2 / ((exponent u : ℝ) - 1)
        let J := fun u => nullSphereRadius (α u * L u)
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
          (v : I → ℝ → ℝ),
          (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
            |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2) ∧
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u)
            (fun _ => ε u ^ (-1 / 128 : ℝ)) hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          (∀ u, ContDiff ℝ ∞ (v u) ∧ ∀ t > (0 : ℝ),
            0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
            ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
              2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t) ∧
            (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
          ∃ η > (0 : ℝ), ∀ u, ε u < η → ∀ r ≤ M,
            let Gb := inwardRadialPotential (α u) (L u) (v u)
            let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici (a u) ×ˢ univ)
            let f := fun z : (ℝ × ℝ) × ℝ × Space ↦ (S u r).physicalPotential (P u) A r
              (ε u) (K u) Gb (z.2.1, J u • z.2.2, z.1)
            ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
              (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V) (iteratedFDerivWithin ℝ m f s) s) ∧
              (∀ t x θ₂, Function.Periodic (fun θ₁ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
              (∀ t x θ₁, Function.Periodic (fun θ₂ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
              (∀ θ t x, a u ≤ t → K u / 2 ≤ t → V (θ, t, x) = Gb t) ∧
              (∀ (Ω : ℝ × ℝ) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) =
                  (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                    (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
              ∀ (B : ℝ), 4 * K u ≤ B → ∀ (Ω : ℝ × ℝ) (τ t : ℝ),
                t ∈ Icc (a u) (2 * K u) → ∀ x : UnitSphere,
                  B⁻¹ ≤ phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space))) := by
  intro hN₀ A
  obtain ⟨aStar, c, ε₀, hε₀, hℓ, hc₀, hc₁, exponent, P, p, S, v, hscales, hist, hv,
    C, hC, η, hη, hmargin⟩ :=
    exists_uniform_inward_singleton_histories_physical_velocity_margin hN hΛ M hd
  obtain ⟨η₀, hη₀, hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale (a₀ := 1 / 2) (by norm_num))
  refine ⟨aStar, c, ε₀, hε₀, hℓ, hc₀, hc₁, exponent, P, p, S, v, hscales, hist, hv,
    min η η₀, lt_min hη hη₀, ?_⟩
  intro u hu r hr Gb s f
  have ha := (hstart ⟨u.property.1, hu.trans_le (min_le_right η η₀)⟩).1.1
  have ha₀ : 0 ≤ 1 - (u : ℝ) ^ (1 / 8 : ℝ) := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha
  have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
  have hα : (0 : ℝ) < 2 / ((exponent u : ℝ) - 1) :=
    div_pos (by norm_num) (by linarith only [hfive])
  have hL : 0 < (u : ℝ) ^ 2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) :=
    mul_pos (pow_pos u.property.1 _) hℓ
  have hGb : ContDiffOn ℝ ∞ Gb (Ici (1 - (u : ℝ) ^ (1 / 8 : ℝ))) :=
    (contDiffOn_inwardRadialPotential hα hL (hv u).1).mono
      (fun t ht ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans ht))
  have hF k j (hj : j ≤ r + 2) :=
    ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha₀ k hj
  obtain ⟨V, hV, he, hj, hp₁, hp₂, hvel⟩ :=
    (S u r).exists_contDiff_physicalPotential_phase_extension (P u) A r (u : ℝ)
      (radialCut (u : ℝ)) hGb hF
  refine ⟨V, hV, he, hj, hp₁, hp₂, ?_, hvel, ?_⟩
  · intro θ t x ht hcut
    rw [he (show (θ, t, x) ∈ s from ⟨mem_univ _, ht, mem_univ _⟩)]
    exact inwardTaperedGraph_eq_radial (Real.rpow_pos_of_pos u.property.1 _) Gb _ _ hcut
  · intro B hB Ω τ t ht x
    exact (hmargin u (hu.trans_le (min_le_left η η₀)) r hr t ht x
      ((τ / (u : ℝ)) • Ω)).2.2.2.2.2.2 B τ Ω V hB (hV.of_le (by simp))
        (fun q hq ↦ he ⟨mem_univ _, hq, mem_univ _⟩)

end NLW
