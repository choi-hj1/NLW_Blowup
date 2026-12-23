module

public import NLW.Angular.FluxSign
public import NLW.Angular.HeatTraceTheorem

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The endpoint heat trace in the angular sign estimate

The leading mean contains the scaled spherical Laplacian at time one.
Replacing it by the target contributes half the zeroth-word heat trace error.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Replacing the actual scaled Laplacian `T` by the target `F` in the
leading mean costs half their absolute discrepancy in addition to the
pre-existing expansion remainder `R`. -/
theorem abs_angular_mean_error_le_of_heat_trace {Γ m T F divFlux R E : ℝ}
    (hmean : -Γ = m + T / 2 - divFlux / 4 + R) (htrace : |F - T| ≤ E) :
    |-Γ - (m + F / 2 - divFlux / 4)| ≤ |R| + E / 2 := by
  have hdiff : -Γ - (m + F / 2 - divFlux / 4) = R + (T - F) / 2 := by
    rw [hmean]
    ring
  calc
    _ = |R + (T - F) / 2| := congrArg abs hdiff
    _ ≤ |R| + |(T - F) / 2| := abs_add_le _ _
    _ ≤ |R| + E / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm T F]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right htrace (by norm_num))

/-- The sign margin follows from the leading mean with the actual Laplacian
at time one when the expansion remainder and half the trace discrepancy fit
in the quarter-margin budget. Here `y` is the chart coordinate of the
point at which the spherical trace is evaluated at `z`. -/
theorem angular_gamma_lower_bound_of_heat_trace {N : ℕ} (hN : 1 ≤ N) {Λ B c : ℝ}
    (hΛ : 4 ≤ Λ) (hc : 0 < c) (hlarge : 40 * (245760 : ℝ) ^ 2 * B / c ≤ Λ)
    {lam : ℝ × ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ lam) {y : ℝ × ℝ}
    (hlam : |lam y| ≤ 1) (hx : |fderiv ℝ lam y (1, 0)| ≤ B)
    (hy : |fderiv ℝ lam y (0, 1)| ≤ B)
    {H : ℝ → UnitSphere → ℝ} {F : Space → ℝ} {z : UnitSphere} {J ℓ Γ R E : ℝ}
    (hsign : 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2 ≤
      -(c / (Λ ^ 2 * (N : ℝ))))
    (hmean : -Γ = 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) +
      ((J ^ 2)⁻¹ * sphereLaplacian (H 1) z) / 2 -
      (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4 + R)
    (htrace : |F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H 1) z| ≤ E)
    (hsmall : |R| + E / 2 ≤ c / (4 * Λ ^ 2 * (N : ℝ))) :
    c / (2 * Λ ^ 2 * (N : ℝ)) ≤ Γ :=
  angular_gamma_lower_bound hN hΛ hc hlarge hsmooth hlam hx hy hsign
    ((abs_angular_mean_error_le_of_heat_trace hmean htrace).trans hsmall)

/-- The adjusted heat solution supplies the time-one trace bound for the sign estimate. The empty
rotation word uses target words through length two and source words through length four. The leading
mean is taken with this same solution and with an expansion remainder bounded at the pre-trace scale
`ε * D₁ ^ 10`, which is the size of the error in (3.32) divided by `ε²`. -/
theorem exists_angularHeatAdjusted_gamma_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
      let D := ε ^ (-1 / 256 : ℝ)
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let a := 1 - ε ^ (1 / 8 : ℝ)
      120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {f : ℝ → Space → ℝ} {F : Space → ℝ},
          ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → HasScaledSphereSourceDecay J a 1 f →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
          ∀ {M : ℝ}, 0 ≤ M →
            (∀ v : List (Fin 3 × Fin 3), v.length ≤ 2 → ∀ z : UnitSphere,
              |scaledSphereWord J v (fun y => F (y : Space)) z| ≤ M) →
            (∀ v : List (Fin 3 × Fin 3), v.length ≤ 4 → ∀ t ≥ a, ∀ z : UnitSphere,
              |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
            ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
              (∀ z : UnitSphere, Uₐ (z : Space) =
                angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
              let H := angularHeatAdjusted J D₁ a f F Uₐ
              (∀ t ≥ a, ∀ z : UnitSphere,
                HasDerivWithinAt (fun s => H s z)
                  (f t (z : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H t) z) (Ici a) t) ∧
              (∀ t ≥ a, HasScaledSphereWordRotation J (H t)) ∧
              (∀ z : UnitSphere,
                |F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H 1) z| ≤
                  C * M * ε ^ (1 / 256 : ℝ)) ∧
              ∀ {N : ℕ}, 1 ≤ N → ∀ {Λ B c K : ℝ}, 4 ≤ Λ → 0 < c →
                40 * (245760 : ℝ) ^ 2 * B / c ≤ Λ →
                K * (ε * D₁ ^ 10) + (C * M * ε ^ (1 / 256 : ℝ)) / 2 ≤
                  c / (4 * Λ ^ 2 * (N : ℝ)) →
                ∀ {lam : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ lam → ∀ {y : ℝ × ℝ},
                  |lam y| ≤ 1 → |fderiv ℝ lam y (1, 0)| ≤ B → |fderiv ℝ lam y (0, 1)| ≤ B →
                  ∀ {z : UnitSphere} {ℓ Γ R : ℝ},
                    2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2 ≤
                      -(c / (Λ ^ 2 * (N : ℝ))) →
                    -Γ = 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) +
                      ((J ^ 2)⁻¹ * sphereLaplacian (H 1) z) / 2 -
                      (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
                        fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4 + R →
                    |R| ≤ K * (ε * D₁ ^ 10) →
                    c / (2 * Λ ^ 2 * (N : ℝ)) ≤ Γ := by
  obtain ⟨C, hC, hheat⟩ := exists_angularHeatAdjusted_trace_bound
  refine ⟨C, hC, ?_⟩
  intro ε J r hε hε₁ D D₁ a hDD₁ hD₁J n hn p S hgeom f F hf hF hdec hcell M hM htarget hsource
  obtain ⟨Uₐ, hUₐ, hinit, hsolve, hrot, htrace⟩ :=
    hheat (ε := ε) hε hε₁ hDD₁ hD₁J hn hgeom hf hF hdec hcell
  have hzero (z : UnitSphere) :=
    (htrace [] hM htarget hsource z).2
  refine ⟨Uₐ, hUₐ, hinit, hsolve, hrot, hzero, ?_⟩
  intro N hN Λ B c K hΛ hc hlarge hsmall lam hsmooth y hlam hx hy z ℓ Γ R hsign hmean hR
  exact angular_gamma_lower_bound_of_heat_trace hN hΛ hc hlarge hsmooth hlam hx hy
    hsign hmean (hzero z) ((add_le_add hR le_rfl).trans hsmall)

end NLW
