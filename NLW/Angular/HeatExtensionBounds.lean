module

public import NLW.Angular.AdjustedLaplacian
public import NLW.Angular.HeatTraceTheorem
public import NLW.Angular.TraceRegularity

import NLW.Angular.AdjustedDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth slices and forward estimates for adjusted spherical heat flow -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Freezing time in the joint ambient extension gives a globally smooth
spatial extension of the adjusted solution, including at the initial time. -/
theorem exists_contDiff_angularHeatAdjusted_extension
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a c x : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hc : 0 < c) (hcb : c ≤ D₁ ^ 2)
    (hdec : HasScaledSphereSourceDecay J a c f) (hx : a ≤ x) :
    ∃ U : Space → ℝ, ContDiff ℝ ∞ U ∧
      ∀ z : UnitSphere, U (z : Space) = angularHeatAdjusted J D₁ a f F Uₐ x z := by
  obtain ⟨G, hG, heq⟩ :=
    exists_contDiffOn_angularHeatAdjusted_joint_extension hf hF hUₐ hJ ha hb hc hcb hdec
  refine ⟨fun z => G (x, z), ?_, heq x hx⟩
  exact hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hx, mem_univ z⟩)

/-- The normalized Laplacian decay estimate applies to the actual adjusted
solution on the entire closed forward half-line. -/
theorem exists_angularHeatAdjusted_word_laplacian_decay_of_source_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        HasScaledSphereSourceDecay J a 1 f →
        (∀ z : UnitSphere, Uₐ (z : Space) =
          angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
        ∀ w : List (Fin 3 × Fin 3),
          (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ M) →
          (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
            |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          ∀ x ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun z =>
              (J ^ 2)⁻¹ * sphereLaplacian (angularHeatAdjusted J D₁ a f F Uₐ x) z) y| ≤
                C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_angularHeatAdjusted_word_laplacian_decay j
  refine ⟨C, hC, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec hext w htarget hsource x hx y
  exact hbound hf hF hUₐ hJ ha ha₁ hb hM hdec hext w htarget hsource x hx
    (exists_contDiff_angularHeatAdjusted_extension hf hF hUₐ hJ ha hb zero_lt_one hb hdec hx) y

/-- One constant controls the forward decay of the value, normalized
Laplacian, and first time derivative of every adjusted heat word. The factor
`D₁ ^ 2` occurs only in the value bound. -/
theorem exists_angularHeatAdjusted_word_decay_with_laplacian (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        HasScaledSphereSourceDecay J a 1 f →
        (∀ z : UnitSphere, Uₐ (z : Space) =
          angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
        ∀ w : List (Fin 3 × Fin 3),
          (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ M) →
          (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
            |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          let H := angularHeatAdjusted J D₁ a f F Uₐ
          ∀ x ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (H x) y| ≤ C * (D₁ ^ 2) * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
            |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H x) z) y| ≤
              C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
            ∃ d : ℝ, HasDerivWithinAt (fun t => scaledSphereWord J w (H t) y) d (Ici a) x ∧
              |d| ≤ C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C₁, hC₁, hvalueTime⟩ := exists_angularHeatAdjusted_word_decay j
  obtain ⟨C₂, _, hlap⟩ := exists_angularHeatAdjusted_word_laplacian_decay_of_source_decay j
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec hext w htarget hsource H x hx y
  obtain ⟨hvalue, d, hd, htime⟩ :=
    hvalueTime hf hF hUₐ hJ ha ha₁ hb hM hdec hext w htarget hsource x hx y
  have hlap' := hlap hf hF hUₐ hJ ha ha₁ hb hM hdec hext w htarget hsource x hx y
  have hweight : 0 ≤ ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by positivity [ha.trans hx]
  refine ⟨hvalue.trans ?_, hlap'.trans ?_, d, hd, htime.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (zero_le_one.trans hb)) hM) hweight
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hM) hweight
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hM) hweight

/-- The initial datum of the spherical heat inverse has a smooth ambient
representative that can be fixed before choosing any decay order or word. -/
theorem exists_contDiff_angularHeatInverse_initial_extension
    {f : ℝ → Space → ℝ} {J D₁ a : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ D₁ ^ 2) (hdec : HasScaledSphereSourceDecay J a 1 f) :
    ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
      ∀ z : UnitSphere, Uₐ (z : Space) =
        angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z := by
  obtain ⟨G, hG, heq⟩ :=
    exists_contDiffOn_angularHeatInverse_joint_extension hf hJ ha hb zero_lt_one hb hdec
  refine ⟨fun z => G (a, z), ?_, heq a le_rfl⟩
  exact hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨le_rfl, mem_univ z⟩)

/-- At the trace theorem's scales the same adjusted solution has the endpoint
trace estimates and all forward word decay estimates. Its initial ambient
representative is chosen before the decay order and word. -/
theorem exists_angularHeatAdjusted_trace_bound_and_word_decay :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
          AngularPacketGeometry (D / J) r p S →
          ∀ {f : ℝ → Space → ℝ} {F : Space → ℝ},
            ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → HasScaledSphereSourceDecay J a 1 f →
            (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
            ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
              (∀ z : UnitSphere, Uₐ (z : Space) =
                angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
              let H := angularHeatAdjusted J D₁ a f F Uₐ
              (∀ x ≥ a, ∀ y : UnitSphere,
                HasDerivWithinAt (fun t => H t y)
                  (f x (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H x) y) (Ici a) x) ∧
              (∀ x ≥ a, HasScaledSphereWordRotation J (H x)) ∧
              (∀ (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => F (y : Space)) z| ≤ M) →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 4 → ∀ t ≥ a, ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
                ∀ y : UnitSphere,
                  let E := fun t => scaledSphereWord J w
                    (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                  |E a| ≤ C₀ * M * ε ^ (1 / 256 : ℝ) ∧ |E 1| ≤ C₀ * M * ε ^ (1 / 256 : ℝ)) ∧
              ∀ (j : ℕ) (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
                (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ M) →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
                  |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
                ∀ x ≥ a, ∀ y : UnitSphere,
                  |scaledSphereWord J w (H x) y| ≤
                    C j * (D₁ ^ 2) * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
                  |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H x) z) y| ≤
                    C j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
                  ∃ d : ℝ, HasDerivWithinAt (fun t => scaledSphereWord J w (H t) y) d (Ici a) x ∧
                    |d| ≤ C j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C₀, hC₀, htrace⟩ := exists_angularHeatAdjusted_trace_bound
  choose C hC hforward using exists_angularHeatAdjusted_word_decay_with_laplacian
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro ε J r hε hε₁ D D₁ a hD₁ hJ n hn p S hgeom f F hf hF hdec hmean
  obtain ⟨Uₐ, hUₐ, hext, hsolve, hrot, hend⟩ := htrace hε hε₁ hD₁ hJ hn hgeom hf hF hdec hmean
  obtain ⟨hD, _, ha, ha₁, hb⟩ := trace_scales_bounds hε hε₁
  have hD' : 1 ≤ D := hD
  have hJpos : 0 < J := by linarith only [hD', hD₁, hJ]
  refine ⟨Uₐ, hUₐ, hext, hsolve, hrot, hend, ?_⟩
  intro j w M hM htarget hsource
  exact hforward j hf hF hUₐ hJpos ha ha₁ hb hM hdec hext w htarget hsource

end NLW
