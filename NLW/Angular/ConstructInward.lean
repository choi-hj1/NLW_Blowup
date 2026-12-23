module

public import NLW.Angular.AdaptiveBuilder
public import NLW.Angular.CommonLogIdentity

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Fixed-scale construction of the inward coefficients -/

public section

open Metric Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- At fixed angular and heat scales, smooth compactly supported amplitude cutoffs
determine a common inward slab and a finite construction at every order. The
incident profiles and common radial coefficients are obtained before choosing the
order. After `M` heat insertions, the potential resolves all nonjoint labels
through residual order `M + 1`, and orders zero and one vanish identically.
The ambient coefficients solve the heat equations with the final packet sources.
On separated projected cores the joint residual is the explicit round metric
correction. The first heat coefficient has the filtered initial Laplacian trace. -/
theorem exists_inward_coefficients
    {ι : Type*} [Fintype ι] {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    {J D₁ r R B C : ℝ} (hJ : 1 ≤ J) (hD₁ : 1 ≤ D₁) (ℓ : ℝ)
    (centers : ι → UnitSphere) (lam : ι → ℝ × ℝ → ℝ)
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hrange : ∀ k y, lam k y ∈ Icc (0 : ℝ) 1)
    (F : Space → ℝ) (hF : ContDiff ℝ ∞ F)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hrB : J * r < B)
    (hsep : Pairwise fun k l ↦ r + R ≤ dist (centers k) (centers l)) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (a : ℝ) (c : ℕ → ℝ), 0 ≤ a ∧ a < 1 ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∃ p : ∀ k, InitialProfile a A (lam k),
        ∀ M : ℕ, ∃ (Fcoeff : ι → ℕ → SlowProfile a) (H : ℕ → InwardSmoothBackground a),
          let D := inwardProfileOperators a A.P A.d Λ
          let Gb := radialPotentialCoeff a c ℓ
          let K := fun k j ↦ (H j).chart (centers k) hB hBC hCJ
          let Source := InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ
            Fcoeff centers hr hrR hB hBC hCJ
          (∀ k, InwardDefectStage (p k) ℓ (Fcoeff k) (K k) Gb (M + 1)) ∧
          (∀ j ≥ M, (H j).value = 0) ∧
          (∀ j < M, HasRapidTimeJets a (sphere 0 1) (fun z ↦ ((H j).value z : ℂ))) ∧
          (∀ n < M, ∃ f : ℝ → Space → ℝ,
            ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J a 1 f ∧
            (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source (n + 2) t y) ∧
            inward_adjusted_heat_rule J D₁ F n f (H n) ∧ SolvesInwardSphericalHeat J f (H n)) ∧
          (∀ n < M, ∀ k (t : Ici a) (y : UnitSphere), dist y (centers k) ≤ r →
            let w := frameProjection (centers k) (J • (y : Space))
            let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
            let v := fun q ↦ ((H n).value (t, J⁻¹ • frameChart (centers k) J q) : ℂ)
            profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (Fcoeff k) (K k) Gb z 0 =
              2 * ((1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
                (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w)))) ∧
          ∀ L : ℕ, 0 < M → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
            ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
              ∀ y : UnitSphere,
                (J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ (H 0).value (a, z)) y =
                  F y - zonalIntegral
                    (zonalSum L (fun l ↦ spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
                    (fun z ↦ F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) y := by
  intro hN₀ A
  obtain ⟨a, ha, ha₁, hinit⟩ := exists_initial_profile_for_joint_iteration hN hΛ
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  have hdata (k : ι) := hinit (lam k) (hlam k) (hrange k) (by
    intro m
    obtain ⟨K, hK, hbound⟩ := (hcompact k).exists_bound_iteratedFDeriv (hlam k) m
    exact ⟨K, hK, hbound m le_rfl⟩)
  choose p hbase using fun k ↦ (hdata k).2
  have hb : 1 ≤ D₁ ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hD₁ 2
  refine ⟨a, c, ha, ha₁, hc₀, hc₁, hrec, p, fun M ↦ ?_⟩
  obtain ⟨stages, _, hjets, _, _, hheat, _, _⟩ :=
    exists_inward_adjusted_adaptive_iteration hN₀ hΛ p centers hr hrR hB hBC hCJ
      (M := M) (c := c) (ℓ := ℓ) (D₁ := D₁) F hF hJ ha₁.le hb hlam hcompact
      (fun k ↦ (hdata k).1) ha hc₀ hrec hbase
  let T := stages M le_rfl
  refine ⟨T.F, T.H, T.defect, T.slow_tail_zero, hjets M le_rfl, hheat, ?_, ?_⟩
  · intro n hn k t y hy
    obtain ⟨f, _, _, hsource, _, hsolves⟩ := hheat n hn
    exact InwardAdaptiveStage.residual_joint_eq_round_correction_of_spherical_heat
      hN₀ hΛ p centers hr hrR hB hBC hCJ T hc₀ hrec hrB hsep hsolves t k y hy
      (hsource t y)
  · intro L hM hL
    obtain ⟨f, _, _, _, hrule, _⟩ := hheat 0 hM
    obtain ⟨Uₐ, hUₐ, _, htrace⟩ := inward_adjusted_heat_rule_initial_trace
      hF (zero_lt_one.trans_le hJ) (zero_lt_one.trans_le hD₁) hL hrule
    exact ⟨Uₐ, hUₐ, htrace⟩

end NLW
