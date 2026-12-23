module

public import NLW.Angular.AdjustedTrace
public import NLW.Angular.ModeWords
import NLW.Angular.ModeFubini
import NLW.Angular.SphereSeries
import Mathlib.Tactic.Linarith

/-! # Smooth ambient extensions of the spherical heat inverse -/

public section

open Function MeasureTheory
open scoped ContDiff

namespace NLW

/-- At every observation time on the closed half-line, the spherical heat
inverse of a smooth decaying source admits a smooth ambient extension. -/
theorem exists_contDiff_angularHeatInverse_extension {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {a b x : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t))) :
    ∃ U : Space → ℝ, ContDiff ℝ ∞ U ∧
      ∀ y : UnitSphere, U (y : Space) = angularHeatInverse r b a f x y := by
  let g (l : ℕ) (y : Space) := (2 * (l : ℝ) + 1) *
    zonalIntegral (legendre l) (fun z => heatModeInverse (zonalEigen r l) b a (fun t => f t z) x) y
  obtain ⟨A, _, hdec₀⟩ := hdec []
  have hsize (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹ := (hdec₀ t ht y).1
  have hg (l : ℕ) : ContDiff ℝ ∞ (g l) :=
    contDiff_zonalIntegral_heatModeInverse l hf.continuous ha hb hx hsize
  have heq (l : ℕ) (y : UnitSphere) :
      g l (y : Space) = heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x :=
    (heatModeInverse_heatSourceMode_eq_zonalIntegral l y hf.continuous ha hb hx hsize).symm
  have hB (w : List (Fin 3 × Fin 3)) :
      ∃ B : ℕ → ℝ, Summable B ∧
        ∀ (l : ℕ) (y : UnitSphere), |scaledAngularWord 1 w (g l) (y : Space)| ≤ B l := by
    obtain ⟨B, hsum, _, hbound⟩ :=
      exists_summable_scaledAngularWord_heatModeInverse_majorant hf r ha hb hx hdec hg heq w
    exact ⟨B, hsum, hbound⟩
  choose B hsum hbound using hB
  obtain ⟨U, hU, hvalues⟩ := exists_contDiff_sphereSeries_extension hg hsum hbound
  refine ⟨U, hU, fun y => ?_⟩
  rw [hvalues y, angularHeatInverse]
  exact tsum_congr fun l => heq l y

/-- The adjusted trace can be formed using a smooth extension of the actual
inverse. The extension works for the exact initial trace formula and for the
initial trace error estimate at every scaled angular word. -/
theorem exists_contDiff_angularHeatAdjustedTrace_initial_error :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D D₁ J r : ℝ}, 1 ≤ D → 120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {L : ℕ}, 1 ≤ L → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
          (L : ℝ) * (D₁ / (2 * J)) ≤ 3 →
        ∀ {a : ℝ} {f : ℝ → Space → ℝ} {F : Space → ℝ},
          0 ≤ a → ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F →
          (∀ w, ∃ A, 0 ≤ A ∧
            HasHeatSourceDecay A a (D₁ ^ 2) (fun t => scaledAngularWord 1 w (f t))) →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
          ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
            (∀ z : UnitSphere, Uₐ (z : Space) =
              angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
            (∀ y : UnitSphere,
              (J ^ 2)⁻¹ * sphereLaplacian (angularHeatAdjustedTrace J D₁ a f F Uₐ) y =
                F (y : Space) -
                  zonalIntegral (zonalSum L (fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l)))
                    (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) (y : Space)) ∧
            ∀ (w : List (Fin 3 × Fin 3)) {M : ℝ},
              (∀ z : UnitSphere, |F (z : Space)| ≤ M) →
              (∀ z : UnitSphere, |scaledSphereWord J w.tail (fun y => F (y : Space)) z| ≤ M) →
              (∀ z : UnitSphere, |scaledSphereWord J w
                (angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a) z| ≤ M) →
              ∀ y : UnitSphere,
                |scaledSphereWord J w (fun z => F (z : Space) - (J ^ 2)⁻¹ *
                  sphereLaplacian (angularHeatAdjustedTrace J D₁ a f F Uₐ) z) y| ≤
                  C * M * (D / D₁ + (D₁ ^ 2)⁻¹) := by
  obtain ⟨C, hC, hbound⟩ := exists_scaledSphereWord_adjustedTrace_error_bound
  refine ⟨C, hC, ?_⟩
  intro D D₁ J r hD hD₁ hJ n hn p S hgeom L hL hlo hhi a f F ha hf hF hdec hmean
  have hD₁ge : 1 ≤ D₁ := by linarith
  have hD₁pos := zero_lt_one.trans_le hD₁ge
  have hJpos := hD₁pos.trans_le hJ
  have hb : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁ge
  obtain ⟨U, hU, hext⟩ := exists_contDiff_angularHeatInverse_extension hf (1 / (2 * J)) ha hb le_rfl hdec
  refine ⟨U, hU, hext, inv_sq_mul_sphereLaplacian_angularHeatAdjustedTrace_initial hF hU hJpos hD₁pos
    hlo hext, ?_⟩
  exact hbound hD hD₁ hJ hn hgeom hL hlo hhi hF hU hext hmean

end NLW
