module

public import NLW.Scalar.SourceNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.ResidualSlices
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Positivity

/-! # Weighted source slices for regular selection

The full unweighted spatial bounds control the low projections. At each time
the active count selects a high Fourier moment, and a common delay absorbs
its constants for the residual and all polynomial coefficients.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ENNReal

private theorem low_projection_memLp_and_lpNorm_le {q : Space → ℂ} {H c : ℝ}
    (hq : MemLp q 2 volume) :
    let S := coefficientLowSet japaneseBracket H c
    MemLp (S.indicator q) 2 volume ∧ lpNorm (S.indicator q) 2 volume ≤ lpNorm q 2 volume := by
  have hS : MeasurableSet (coefficientLowSet (japaneseBracket (E := Space)) H c) :=
    measurableSet_lt
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  refine ⟨hq.indicator hS.nullMeasurableSet, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_indicator_le q hS.nullMeasurableSet)

private theorem regular_source_common_delay (p : ℕ) (b : ℝ) (hb : 0 < b)
    (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ i H, 0 < H → H ≤ ε i →
        let n := 365 + i
        let A := b ^ (-(n : ℝ)) + b ^ (4 - (n : ℝ))
        let e := (n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180
        A * CR n * H ^ e ≤ 1 ∧ ∀ l ∈ Finset.Icc 2 p, A * Cc l n * H ^ e ≤ 1 := by
  let M := fun n : ℕ ↦ max (CR n) (∑ l ∈ Finset.Icc 2 p, |Cc l n|)
  choose ε hε hdelay using fun i ↦ exists_scale_for_coefficient_delay i b (M (365 + i))
  refine ⟨ε, hε, ?_⟩
  intro i H hH hscale
  dsimp
  have hmajor (m : ℝ) (hm : m ≤ M (365 + i)) :
      (b ^ (-((365 + i : ℕ) : ℝ)) + b ^ (4 - ((365 + i : ℕ) : ℝ))) * m *
        H ^ (((365 + i : ℕ) : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (add_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hb.le _)))
      (Real.rpow_nonneg hH.le _)).trans (hdelay i H hH hscale)
  refine ⟨hmajor _ (le_max_left _ _), fun l hl ↦ hmajor _ ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun k ↦ |Cc k (365 + i)|) (fun k _ ↦ abs_nonneg _) hl).trans (le_max_right _ _))

/-- The Section 9.4 weighted residual and coefficient slices follow from the full unweighted bounds,
all-order Fourier moments, and a uniform coefficient second moment. The delay can be chosen before
the active schedule and depends on the active count through the moment of order 365 + i. The
conclusion uses the same weighted profiles and common coefficient constant as the regular graph
source data. -/
theorem exists_regular_source_slices
    {μ : Measure ℝ} {p : ℕ} {C K₁ B_R B_C B₂ : ℝ} {H F₀ : ℝ → ℝ}
    {R : ℝ × Space → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (hp : 2 ≤ p) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (hBR : 0 ≤ B_R) (hBC : 0 ≤ B_C) (hH : ∀ᵐ a ∂μ, 0 < H a)
    (hR : Measurable R) (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hR₂ : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ R (a, ξ)) 2 volume ≤ B_R * H a ^ (199 : ℝ))
    (hc₂ : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ, MemLp (c l a) 2 volume ∧
      lpNorm (c l a) 2 volume ≤ B_C)
    (hc_second : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ,
      MemLp (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • c l a ξ) 2 volume ∧
      lpNorm (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • c l a ξ) 2 volume ≤ B₂)
    (residual_moment : ∀ j : ℕ, ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ≤
        CR j * H a ^ (-2 - (j : ℝ) / 2))
    (coeff_moment : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • c l a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • c l a ξ) 2 volume ≤
        Cc l j * H a ^ (-2 - (j : ℝ) / 2)) :
    ∃ (ε : ℕ → ℝ) (DR D : ℝ), (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ 0 ≤ DR ∧ 0 ≤ D ∧
      ∀ (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ),
        (∀ᵐ a ∂μ, H a ≤ ε (levels a).card) →
        (∀ᵐ a ∂μ, ∀ j ∈ levels a, K₁ ≤ K j ∧ Δ j a ≤ Real.log (H a)⁻¹ / 32) →
        let Wsrc := sourcePlusWeight levels K Δ F₀ H C
        (∀ᵐ a ∂μ,
          let u := fun ξ : Space ↦ (Wsrc (a, ξ) * d4 (H a) (japaneseBracket ξ)) • R (a, ξ)
          MemLp u 2 volume ∧ lpNorm u 2 volume ≤ DR * Real.exp (F₀ a) * H a ^ 180) ∧
        (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ,
          Integrable (c l a) ∧
            MemLp (fun ξ ↦ (Wsrc (a, ξ) * d4 (H a) (japaneseBracket ξ)) • c l a ξ) 2 volume ∧
            lpNorm (c l a) 1 volume ≤ D ∧
            lpNorm (fun ξ ↦ (Wsrc (a, ξ) * d4 (H a) (japaneseBracket ξ)) • c l a ξ) 2 volume ≤
              D * Real.exp (F₀ a)) := by
  obtain ⟨ε, hε, hdelay⟩ := regular_source_common_delay p (K₁ / C)
    (div_pos hK₁ (zero_lt_one.trans_le hC)) CR Cc
  let DR := (1 + (K₁ / C) ^ 4) * B_R + 1
  let DC := (1 + (K₁ / C) ^ 4) * B_C + 1
  let D := max (fourierSecondMomentConstant * B₂) DC
  have hDR : 0 ≤ DR := by dsimp [DR]; positivity
  have hDC : 0 ≤ DC := by dsimp [DC]; positivity
  refine ⟨ε, DR, D, hε, hDR, hDC.trans (le_max_right _ _), ?_⟩
  intro levels K Δ hscale hlevels
  have hfreq : Measurable (japaneseBracket (E := Space)) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hfreq₀ (ξ : Space) : 0 ≤ japaneseBracket ξ :=
    (norm_nonneg ξ).trans (norm_le_japaneseBracket ξ)
  have hRm := ae_all_iff.mpr residual_moment
  have hboth (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∀ᵐ a ∂μ,
        let u := coefficientSliceProfile (levels a) K (fun j ↦ Δ j a) (F₀ a) C (H a)
          japaneseBracket (fun ξ ↦ R (a, ξ))
        let v := coefficientSliceProfile (levels a) K (fun j ↦ Δ j a) (F₀ a) C (H a)
          japaneseBracket (c l a)
        (MemLp u 2 volume ∧ lpNorm u 2 volume ≤ DR * Real.exp (F₀ a) * H a ^ 180) ∧
          MemLp v 2 volume ∧ lpNorm v 2 volume ≤ DC * Real.exp (F₀ a) := by
    have hcm := ae_all_iff.mpr (coeff_moment l hl)
    filter_upwards [hH, hscale, hlevels, hR₂, hc₂ l hl, hRm, hcm] with a ha haε haL haR hac hmaR hmac
    let i := (levels a).card
    obtain ⟨hLowR, hNormR⟩ := low_projection_memLp_and_lpNorm_le (H := H a) (c := K₁ / C) haR.1
    obtain ⟨hLowC, hNormC⟩ := low_projection_memLp_and_lpNorm_le (H := H a) (c := K₁ / C) hac.1
    have hRa : AEStronglyMeasurable (fun ξ : Space ↦ R (a, ξ)) volume :=
      (hR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hca : AEStronglyMeasurable (c l a) volume :=
      ((hc l hl).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    obtain ⟨hdR, hdC⟩ := hdelay i (H a) ha haε
    obtain ⟨hu, hv, hnu, hnv⟩ := residual_and_coefficient_slice_bounds
      (i := i) ha (haε.trans (hε i).2) hC hK₁ (fun j hj ↦ (haL j hj).1) le_rfl
      (fun j hj ↦ (haL j hj).2) hfreq hfreq₀ hRa hca hLowR hLowC
      (hNormR.trans haR.2) (hNormC.trans hac.2) (hmaR (365 + i)).1 (hmac (365 + i)).1
      (hmaR (365 + i)).2 (hmac (365 + i)).2 hdR (hdC l hl)
    rw [mul_comm (Real.exp (F₀ a)) DR] at hnu
    rw [mul_comm (Real.exp (F₀ a)) DC] at hnv
    exact ⟨⟨hu, by simpa only [Real.rpow_ofNat] using hnu⟩, hv, hnv⟩
  constructor
  · exact (hboth 2 (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)).mono fun _ ha ↦ ha.1
  · intro l hl
    have hmass := ae_integrable_coefficient_slice_of_fourier_second_moment (hc_second l hl)
    filter_upwards [hboth l hl, hmass] with a ha haL
    exact ⟨haL.1, ha.2.1, haL.2.trans (le_max_left _ _),
      ha.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩

end NLW
