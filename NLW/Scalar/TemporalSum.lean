module

public import NLW.Statement
public import NLW.Scalar.TemporalCover
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

/-! # Summation of weighted temporal cell estimates

The source cells and dyadic frequency shells partition the open time tail.
Nonnegative integration allows the derivative's full squared mass to be
estimated before its square integrability is known.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NLW

local notation "ST" => ℝ × Space

variable {h δ a : ℝ} {μ : Measure ST}

/-- Nonnegative spacetime mass on the time tail is the sum of the masses on
the disjoint source time cells crossed with their frequency shells. -/
theorem lintegral_sourceTimeCell_prod_dyadicShell (hh : 0 < h) (hδ : 0 ≤ δ)
    (F : ST → ℝ≥0∞) :
    (∫⁻ z in Ioi a ×ˢ (univ : Set Space), F z ∂μ) =
      ∑' i : Σ k : ℕ, Σ m : ℕ, Fin (sourceCellCount h δ a m k),
        ∫⁻ z in sourceTimeCell h δ a i.2.1 i.1 i.2.2 ×ˢ
          sourceDyadicShell japaneseBracket i.1, F z ∂μ := by
  have hfreq : (japaneseBracket : Space → ℝ) ⁻¹' Ici 1 = univ :=
    eq_univ_of_forall fun ξ ↦ one_le_japaneseBracket ξ
  have hcover :
      (⋃ i : Σ k : ℕ, Σ m : ℕ, Fin (sourceCellCount h δ a m k),
        sourceTimeCell h δ a i.2.1 i.1 i.2.2 ×ˢ sourceDyadicShell japaneseBracket i.1) =
        Ioi a ×ˢ (univ : Set Space) := by
    rw [iUnion_sigma, ← hfreq]
    exact iUnion_sourceTimeCell_prod_dyadicShell japaneseBracket hh hδ
  rw [← hcover]
  exact lintegral_iUnion
    (fun (i : Σ k : ℕ, Σ m : ℕ, Fin (sourceCellCount h δ a m k)) ↦
      measurableSet_sourceTimeCell_prod_shell
      lipschitzWith_japaneseBracket.continuous.measurable h δ a i.2.1 i.1 i.2.2)
    (pairwiseDisjoint_sourceTimeCell_prod_dyadicShell japaneseBracket hh) F

private theorem eLpNorm_two_sq_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure X} {f : X → E} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

/-- A uniform squared cell bound yields a global squared L² bound on the time
tail. The inputs v, g, h₁, and h₂ are the already weighted fields.
The result uses the same three coefficients as the cell bound and requires
only a.e. strong measurability of the weighted derivative v. -/
theorem memLp_and_lpNorm_sq_le_of_sourceTimeCell_bound {E : Type*} [NormedAddCommGroup E]
    (hh : 0 < h) (hδ : 0 ≤ δ) {v g h₁ h₂ : ST → E} (c₀ c₁ c₂ : ℝ≥0)
    (hv : AEStronglyMeasurable v (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (hg : MemLp g 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (h₁Lp : MemLp h₁ 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (h₂Lp : MemLp h₂ 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (hcell : ∀ (m k : ℕ) (j : Fin (sourceCellCount h δ a m k)),
      let R := sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell japaneseBracket k
      (∫⁻ z in R, ‖v z‖ₑ ^ 2 ∂μ) ≤
        (c₀ : ℝ≥0∞) * (∫⁻ z in R, ‖g z‖ₑ ^ 2 ∂μ) +
        (c₁ : ℝ≥0∞) * (∫⁻ z in R, ‖h₁ z‖ₑ ^ 2 ∂μ) +
        (c₂ : ℝ≥0∞) * (∫⁻ z in R, ‖h₂ z‖ₑ ^ 2 ∂μ)) :
    let ν := μ.restrict (Ioi a ×ˢ (univ : Set Space))
    MemLp v 2 ν ∧ lpNorm v 2 ν ^ 2 ≤
      (c₀ : ℝ) * lpNorm g 2 ν ^ 2 +
      (c₁ : ℝ) * lpNorm h₁ 2 ν ^ 2 +
      (c₂ : ℝ) * lpNorm h₂ 2 ν ^ 2 := by
  let ν := μ.restrict (Ioi a ×ˢ (univ : Set Space))
  have hmass :
      (∫⁻ z, ‖v z‖ₑ ^ 2 ∂ν) ≤
        (c₀ : ℝ≥0∞) * (∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν) +
        (c₁ : ℝ≥0∞) * (∫⁻ z, ‖h₁ z‖ₑ ^ 2 ∂ν) +
        (c₂ : ℝ≥0∞) * (∫⁻ z, ‖h₂ z‖ₑ ^ 2 ∂ν) := by
    dsimp only [ν]
    simp_rw [lintegral_sourceTimeCell_prod_dyadicShell hh hδ]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← tsum_add, ← tsum_add]
    exact tsum_le_tsum fun i ↦ hcell i.2.1 i.1 i.2.2
  rw [← eLpNorm_two_sq_eq_lintegral hv, ← eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral h₁Lp.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral h₂Lp.aestronglyMeasurable] at hmass
  have hterm {f : ST → E} (hf : MemLp f 2 ν) (c : ℝ≥0) :
      (c : ℝ≥0∞) * eLpNorm f 2 ν ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hf.eLpNorm_ne_top)
  have hgfin := hterm hg c₀
  have h₁fin := hterm h₁Lp c₁
  have h₂fin := hterm h₂Lp c₂
  have hpartial := ENNReal.add_ne_top.mpr ⟨hgfin, h₁fin⟩
  have hsumfin := ENNReal.add_ne_top.mpr ⟨hpartial, h₂fin⟩
  have hvfin : eLpNorm v 2 ν < ∞ := by
    refine lt_top_iff_ne_top.mpr fun heq ↦ (hmass.trans_lt hsumfin.lt_top).ne ?_
    exact ENNReal.pow_eq_top_iff.mpr ⟨heq, by decide⟩
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hvfin, ?_⟩
  simpa only [ENNReal.toReal_add hpartial h₂fin, ENNReal.toReal_add hgfin h₁fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eLpNorm, ENNReal.coe_toReal] using
    ENNReal.toReal_mono hsumfin hmass

/-- With the temporal estimate's three numerical coefficients, a single
uniform cell inequality gives the corresponding weighted spacetime estimate. -/
theorem memLp_and_lpNorm_sq_le_of_weighted_temporal_cell {E : Type*} [NormedAddCommGroup E]
    (hh : 0 < h) (hδ : 0 ≤ δ) {v g h₁ h₂ : ST → E}
    (hv : AEStronglyMeasurable v (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (hg : MemLp g 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (h₁Lp : MemLp h₁ 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (h₂Lp : MemLp h₂ 2 (μ.restrict (Ioi a ×ˢ (univ : Set Space))))
    (hcell : ∀ (m k : ℕ) (j : Fin (sourceCellCount h δ a m k)),
      let R := sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell japaneseBracket k
      (∫⁻ z in R, ‖v z‖ₑ ^ 2 ∂μ) ≤
        432 * (∫⁻ z in R, ‖g z‖ₑ ^ 2 ∂μ) +
        6912 * (∫⁻ z in R, ‖h₁ z‖ₑ ^ 2 ∂μ) +
        110592 * (∫⁻ z in R, ‖h₂ z‖ₑ ^ 2 ∂μ)) :
    let ν := μ.restrict (Ioi a ×ˢ (univ : Set Space))
    MemLp v 2 ν ∧ lpNorm v 2 ν ^ 2 ≤
      432 * lpNorm g 2 ν ^ 2 + 6912 * lpNorm h₁ 2 ν ^ 2 + 110592 * lpNorm h₂ 2 ν ^ 2 := by
  simpa only [NNReal.coe_ofNat] using
    memLp_and_lpNorm_sq_le_of_sourceTimeCell_bound hh hδ 432 6912 110592
      hv hg h₁Lp h₂Lp (by simpa only [ENNReal.coe_ofNat] using hcell)

end NLW
