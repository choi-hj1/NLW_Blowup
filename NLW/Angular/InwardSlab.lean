module

public import NLW.Angular.AdaptiveBuilder
public import NLW.Angular.CommonLogIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Inward coefficients on every sufficiently short left extension of the slab -/

public section

open Metric Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- A common threshold for first-order cancellation and the transport quarter bound.
For each starting time between this threshold and one, the incident profiles
restrict to that slab for every smooth envelope in the unit interval with bounded jets. -/
theorem exists_initial_profile_for_joint_iteration_on_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ a₀ ∈ Ico (0 : ℝ) 1, ∀ a ∈ Ico a₀ 1,
      ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
        (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
        (∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
          |angularTemporal N k * incidentAmplitude N Λ lam y *
            burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4) ∧
        ∃ p : InitialProfile a A lam, resonantModes A.P A.d Λ
          (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 := by
  intro hN₀ A
  obtain ⟨δp, hδp, hp⟩ := exists_initial_profile hN hΛ
  obtain ⟨δw, hδw, hw⟩ := exists_incident_wave_family
    (show (4 : ℝ) ≤ (Λ : ℝ) by exact_mod_cast hΛ) hN
  obtain ⟨δq, hδq, hq⟩ := exists_incident_line_quarter_slab hΛ hN
  let a₀ := max 0 (max (1 - δp) (max (1 - δw) (1 - δq)))
  refine ⟨a₀, ⟨le_max_left _ _, ?_⟩, ?_⟩
  · exact max_lt zero_lt_one
      (max_lt (sub_lt_self 1 hδp) (max_lt (sub_lt_self 1 hδw) (sub_lt_self 1 hδq)))
  intro a ha lam hlam hrange hjets
  have hp' : 1 - δp ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha.1)
  have hw' : 1 - δw ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha.1))
  have hq' : 1 - δq ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha.1))
  refine ⟨hq a hq' lam hrange, ?_⟩
  obtain ⟨p⟩ := hp lam hlam hrange hjets
  let p' := p.restrictSlab hp'
  refine ⟨p', ?_⟩
  apply SlowProfile.ext
  intro z q
  rw [resonantModes_apply, SlowProfile.zero_apply]
  by_cases hs : latticeInwardSymbol A.P A.d Λ q = 0
  · rw [indicator_of_mem (show q ∈ {r | latticeInwardSymbol A.P A.d Λ r = 0} from hs)]
    by_cases hangular : q.1 = 0
    · exact p'.firstInwardForcing_apply_of_fst_eq_zero z hangular
    · let F : ℕ → SlowProfile a := fun _ ↦ p'.F0
      have hc := initial_residual_one_eq_zero hN₀ hΛ (hw lam hlam hrange)
        p' hw' 0 F 0 0 rfl z (show q ∈ A.nonzeroAngularResonances from ⟨hangular, hs⟩)
      rwa [p'.profileResidualCoeff_one_apply_of_resonant 0 F 0 0 rfl z hs] at hc
  · exact indicator_of_notMem
      (show q ∉ {r | latticeInwardSymbol A.P A.d Λ r = 0} from hs) _

/-- Every inward slab starting sufficiently near one from below supports the full
finite coefficient construction. The lower endpoint threshold depends only on the
incident frequencies. The coefficients satisfy nonjoint cancellation, the packet-source
heat equations, the round metric residual on separated cores, and the filtered initial
Laplacian trace. -/
theorem exists_inward_coefficients_on_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ a₀ ∈ Ico (0 : ℝ) 1, ∀ a ∈ Ico a₀ 1,
      ∀ {ι : Type*} [Fintype ι]
        {J D₁ r R B C : ℝ} (hJ : 1 ≤ J) (hD₁ : 1 ≤ D₁) (ℓ : ℝ)
        (centers : ι → UnitSphere) (lam : ι → ℝ × ℝ → ℝ)
        (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
        (hrange : ∀ k y, lam k y ∈ Icc (0 : ℝ) 1)
        (F : Space → ℝ) (hF : ContDiff ℝ ∞ F)
        (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
        (hrB : J * r < B)
        (hsep : Pairwise fun k l ↦ r + R ≤ dist (centers k) (centers l)),
        ∃ c : ℕ → ℝ, 0 ≤ a ∧ a < 1 ∧ c 0 = 1 ∧ c 1 = 2 ∧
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
  obtain ⟨a₀, ha₀, hinit⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha ι _ J D₁ r R B C hJ hD₁ ℓ centers lam hlam hcompact hrange F hF
    hr hrR hB hBC hCJ hrB hsep
  have hdata (k : ι) := hinit a ha (lam k) (hlam k) (hrange k) (by
    intro m
    obtain ⟨K, hK, hbound⟩ := (hcompact k).exists_bound_iteratedFDeriv (hlam k) m
    exact ⟨K, hK, hbound m le_rfl⟩)
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  choose p hbase using fun k ↦ (hdata k).2
  have hb : 1 ≤ D₁ ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hD₁ 2
  refine ⟨c, ha₀.1.trans ha.1, ha.2, hc₀, hc₁, hrec, p, fun M ↦ ?_⟩
  obtain ⟨stages, _, hjets, _, _, hheat, _, _⟩ :=
    exists_inward_adjusted_adaptive_iteration hN₀ hΛ p centers hr hrR hB hBC hCJ
      (M := M) (c := c) (ℓ := ℓ) (D₁ := D₁) F hF hJ ha.2.le hb hlam hcompact
      (fun k ↦ (hdata k).1) (ha₀.1.trans ha.1) hc₀ hrec hbase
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

/-- The inward coefficient construction at the paper endpoint `1 - ε ^ (1 / 8 : ℝ)`. The positive
epsilon threshold is uniform over the admissible heat scales, packet centers, and envelopes. -/
theorem exists_inward_coefficients_at_kappa0 {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ {ι : Type*} [Fintype ι]
        {J D₁ r R B C : ℝ} (hJ : 1 ≤ J) (hD₁ : 1 ≤ D₁) (ℓ : ℝ)
        (centers : ι → UnitSphere) (lam : ι → ℝ × ℝ → ℝ)
        (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
        (hrange : ∀ k y, lam k y ∈ Icc (0 : ℝ) 1)
        (F : Space → ℝ) (hF : ContDiff ℝ ∞ F)
        (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
        (hrB : J * r < B)
        (hsep : Pairwise fun k l ↦ r + R ≤ dist (centers k) (centers l)),
        ∃ c : ℕ → ℝ, 0 ≤ 1 - ε ^ (1 / 8 : ℝ) ∧ 1 - ε ^ (1 / 8 : ℝ) < 1 ∧ c 0 = 1 ∧ c 1 = 2 ∧
          (∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          ∃ p : ∀ k, InitialProfile (1 - ε ^ (1 / 8 : ℝ)) A (lam k),
            ∀ M : ℕ, ∃ (Fcoeff : ι → ℕ → SlowProfile (1 - ε ^ (1 / 8 : ℝ)))
              (H : ℕ → InwardSmoothBackground (1 - ε ^ (1 / 8 : ℝ))),
              let D := inwardProfileOperators (1 - ε ^ (1 / 8 : ℝ)) A.P A.d Λ
              let Gb := radialPotentialCoeff (1 - ε ^ (1 / 8 : ℝ)) c ℓ
              let K := fun k j ↦ (H j).chart (centers k) hB hBC hCJ
              let Source := InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ
                Fcoeff centers hr hrR hB hBC hCJ
              (∀ k, InwardDefectStage (p k) ℓ (Fcoeff k) (K k) Gb (M + 1)) ∧
              (∀ j ≥ M, (H j).value = 0) ∧
              (∀ j < M, HasRapidTimeJets (1 - ε ^ (1 / 8 : ℝ)) (sphere 0 1) (fun z ↦ ((H j).value z : ℂ))) ∧
              (∀ n < M, ∃ f : ℝ → Space → ℝ,
                ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J (1 - ε ^ (1 / 8 : ℝ)) 1 f ∧
                (∀ (t : Ici (1 - ε ^ (1 / 8 : ℝ))) (y : UnitSphere),
                  (f t y : ℂ) = Source (n + 2) t y) ∧
                inward_adjusted_heat_rule J D₁ F n f (H n) ∧ SolvesInwardSphericalHeat J f (H n)) ∧
              (∀ n < M, ∀ k (t : Ici (1 - ε ^ (1 / 8 : ℝ))) (y : UnitSphere), dist y (centers k) ≤ r →
                let w := frameProjection (centers k) (J • (y : Space))
                let z : profileDomain (1 - ε ^ (1 / 8 : ℝ)) := ⟨(t, w), t.property, mem_univ _⟩
                let v := fun q ↦ ((H n).value (t, J⁻¹ • frameChart (centers k) J q) : ℂ)
                profileResidualCoeff D (kappa (1 - ε ^ (1 / 8 : ℝ))) (ell (1 - ε ^ (1 / 8 : ℝ)) ℓ)
                  (n + 2) (Fcoeff k) (K k) Gb z 0 =
                  2 * ((1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
                    (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w)))) ∧
              ∀ L : ℕ, 0 < M → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
                ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
                  ∀ y : UnitSphere,
                    (J ^ 2)⁻¹ * sphereLaplacian (fun z ↦ (H 0).value (1 - ε ^ (1 / 8 : ℝ), z)) y =
                      F y - zonalIntegral
                        (zonalSum L (fun l ↦ spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
                        (fun z ↦ F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) y := by
  intro hN₀ A
  obtain ⟨a₀, ha₀, hslab⟩ := exists_inward_coefficients_on_slab hN hΛ
  have hgap : 0 < 1 - a₀ := sub_pos.mpr ha₀.2
  refine ⟨(1 - a₀) ^ (8 : ℕ), pow_pos hgap 8, fun ε hε ↦ ?_⟩
  have hpow := Real.rpow_lt_rpow hε.1.le hε.2 (by norm_num : (0 : ℝ) < 1 / 8)
  have hroot : ((1 - a₀) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 - a₀ := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.pow_rpow_inv_natCast hgap.le (show (8 : ℕ) ≠ 0 by decide)
  rw [hroot] at hpow
  let a : ℝ := 1 - ε ^ (1 / 8 : ℝ)
  intro ι _ J D₁ r R B C hJ hD₁ ℓ centers lam hlam hcompact hrange F hF
    hr hrR hB hBC hCJ hrB hsep
  have ha : a ∈ Ico a₀ 1 :=
    ⟨le_sub_comm.mp hpow.le, sub_lt_self _ (Real.rpow_pos_of_pos hε.1 _)⟩
  exact hslab a ha hJ hD₁ ℓ centers lam hlam hcompact hrange F hF hr hrR hB hBC hCJ hrB hsep

end NLW
