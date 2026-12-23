module

public import NLW.Angular.SpectralReconstruction
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time-dependent source coefficients for the spherical heat equation -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- The degree-`l` Legendre projection of the source at time `t` and center `y`. -/
@[expose] noncomputable def heatSourceMode (f : ℝ → Space → ℝ) (y : UnitSphere)
    (l : ℕ) (t : ℝ) : ℝ :=
  (2 * (l : ℝ) + 1) * zonalIntegral (legendre l) (f t) (y : Space)

/-- Each source mode is continuous jointly in time and the unit center. -/
theorem continuous_heatSourceMode_uncurry {f : ℝ → Space → ℝ}
    (hf : Continuous (Function.uncurry f)) (l : ℕ) :
    Continuous (fun z : ℝ × UnitSphere => heatSourceMode f z.2 l z.1) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  unfold heatSourceMode zonalIntegral
  apply Continuous.const_mul _ _
  apply continuous_compact_integral (μ := sphereProb)
  apply Continuous.mul
  · exact (contDiff_legendre l).continuous.comp
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).inner
        (continuous_subtypeVal.comp continuous_snd))
  · exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))

/-- At each unit center the scalar source for a fixed mode is continuous in time. -/
theorem continuous_heatSourceMode {f : ℝ → Space → ℝ}
    (hf : Continuous (Function.uncurry f)) (y : UnitSphere) (l : ℕ) :
    Continuous (heatSourceMode f y l) :=
  (continuous_heatSourceMode_uncurry hf l).comp (continuous_id.prodMk continuous_const)

/-- At each time with a smooth spatial slice, the source is the sum of its modes. -/
theorem hasSum_heatSourceMode {f : ℝ → Space → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (f t)) (y : UnitSphere) :
    HasSum (fun l => heatSourceMode f y l t) (f t (y : Space)) :=
  hasSum_legendre_reconstruction hf y

private theorem summable_div_degree_cubed (A : ℝ) :
    Summable (fun l : ℕ => A / (1 + (l : ℝ)) ^ 3) := by
  have hs := (Real.summable_one_div_nat_pow (p := 3)).mpr (by decide)
  have hshift := hs.comp_injective (show Function.Injective (fun l : ℕ => l + 1) from
    fun i j hij => by dsimp only at hij; omega)
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), mul_one_div]
    using hshift.mul_left A

/-- Decay of the source and its sixth spherical Laplacian power supplies
a single time-independent summable majorant for all centers and modes.
The same majorant remains summable after multiplication by one plus the
scaled spherical eigenvalue. -/
theorem exists_heatSourceMode_majorant {f : ℝ → Space → ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) {A a b : ℝ} (hA : 0 ≤ A)
    (hsize : ∀ t, a ≤ t → ∀ y : UnitSphere, |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hlap : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[6]) (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) (r : ℝ) :
    ∃ c : ℕ → ℝ, (∀ l, 0 ≤ c l) ∧ Summable c ∧
      Summable (fun l => (1 + zonalEigen r l) * c l) ∧
      ∀ (y : UnitSphere) l t, a ≤ t → |heatSourceMode f y l t| ≤ c l * ((1 + t / b) ^ 2)⁻¹ := by
  let c (l : ℕ) := 2 * A / (1 + (l : ℝ)) ^ 5
  have hc (l : ℕ) : 0 ≤ c l := by dsimp only [c]; positivity
  have hweighted : Summable (fun l => (1 + zonalEigen r l) * c l) := by
    refine (summable_div_degree_cubed (2 * A * (1 + r ^ 2))).of_nonneg_of_le
      (fun l => mul_nonneg (by unfold zonalEigen; positivity) (hc l)) fun l => ?_
    let d : ℝ := 1 + l
    have hd : 0 < d := by dsimp only [d]; positivity
    have hdsq : 1 ≤ d ^ 2 := by dsimp only [d]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have heig : zonalEigen r l ≤ r ^ 2 * d ^ 2 := by
      unfold zonalEigen
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
      calc
        _ = (l : ℝ) * d := by dsimp only [d]; rw [add_comm (l : ℝ) 1]
        _ ≤ d * d := mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith) hd.le
        _ = _ := (pow_two d).symm
    have hmult : 1 + zonalEigen r l ≤ (1 + r ^ 2) * d ^ 2 := by
      linarith only [heig, hdsq, add_mul 1 (r ^ 2) (d ^ 2), one_mul (d ^ 2)]
    change (1 + zonalEigen r l) * c l ≤ (2 * A * (1 + r ^ 2)) / d ^ 3
    calc
      _ ≤ ((1 + r ^ 2) * d ^ 2) * c l := mul_le_mul_of_nonneg_right hmult (hc l)
      _ = _ := by
        change (1 + r ^ 2) * d ^ 2 * (2 * A / d ^ 5) = _
        field_simp [hd.ne']
  refine ⟨c, hc, hweighted.of_nonneg_of_le hc (fun l => ?_), hweighted, ?_⟩
  · nth_rw 1 [← one_mul (c l)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold zonalEigen; positivity)) (hc l)
  intro y l t ht
  let d : ℝ := 1 + l
  let w : ℝ := ((1 + t / b) ^ 2)⁻¹
  have hd : 0 < d := by dsimp only [d]; positivity
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hdecay := abs_zonalIntegral_legendre_mul_pow_le (hf t) 6 (hsize t ht) (hlap t ht) l hy
  rw [max_self] at hdecay
  change |zonalIntegral (legendre l) (f t) (y : Space)| * d ^ 6 ≤ A * w at hdecay
  have hfac : 2 * (l : ℝ) + 1 ≤ 2 * d := by dsimp only [d]; linarith
  have hZ : |zonalIntegral (legendre l) (f t) (y : Space)| ≤ A * w / d ^ 6 :=
    (le_div_iff₀ (pow_pos hd _)).mpr hdecay
  rw [heatSourceMode, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ) + 1)]
  calc
    _ ≤ (2 * d) * (A * w / d ^ 6) :=
      mul_le_mul hfac hZ (abs_nonneg _) (by positivity)
    _ = c l * w := by
      change 2 * d * (A * w / d ^ 6) = 2 * A / d ^ 5 * w
      field_simp [hd.ne']

end NLW
