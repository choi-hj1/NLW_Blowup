module

public import NLW.Scalar.LevelGapPrincipalSynthesis
public import NLW.Scalar.LevelGapScheduledError

import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapPhysicalAssembly
import all NLW.Scalar.LevelGapPhysicalInterval
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGlobal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed Hill energies on the common neighboring time tail -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

private theorem intervalIntegrable_scheduled_physical_gap_square
    {h δ a b : ℝ} (hh : 0 < h)
    {r J : ℝ → ℝ} (hr : Continuous r) (hJ : Continuous J)
    (p₁ p₂ : 𝓢(ST, ℂ)) (Chi : ℝ → GapL² →L[ℝ] GapL²) (hChi : Continuous Chi) :
    let H := sourceScheduleScale h δ
    let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    IntervalIntegrable (fun t ↦
      r t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖Chi t (z t)‖ ^ 2)
      volume a b := by
  intro H z
  have hH : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_physicalGapSchwartzPair p₁ p₂ t).continuousAt
  exact ((((hr.pow 2).mul ((Real.continuous_exp.comp hJ.neg).pow 2)).mul
    (hH.rpow_const fun t ↦ Or.inl (hHp t).ne')).mul
    (hH.inv₀ fun t ↦ (hHp t).ne') |>.mul ((hChi.clm_apply hz).norm.pow 2)).intervalIntegrable a b

/-- The common stage budget for ordered composition, transport, the
slow Hill derivative, lower sources, and the differentiated weight. -/
@[expose] def levelGapSignedStageBudget
    (D : Fin 5 → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ k, D k i (n + 1)

/-- Integrate the five physical error costs on the common active tail.
The ordered defect keeps its signed sum, and a single stage budget
controls both neighboring annular Hill squares. -/
theorem integral_scheduled_gap_signed_annular_squares_le
    {A widths K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < widths i)
    {h δ γ a b C bphys : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ)
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    {V : ST → ℝ} (hV : ContDiff ℝ ∞ V)
    {Ω : Set ST} (w : weightedLevelCompactTests Ω)
    (hb : ∀ t > b, ∀ y, (t, y) ∉ tsupport (w : ST → ℝ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Qslow Chi R : ℝ → GapL² →L[ℝ] GapL²)
    (kernels : ℕ → ST × Space → ℝ) (i j : ℕ) (hnear : j = i ∨ j = i + 1)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let z : ℝ → GapL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let e := physicalGapSignedError H r F δ z Az AstarQz Bz BQz u p Q Qslow Chi R
    let parts (t : ℝ) : Fin 5 → ℝ := ![
      W t * (H t)⁻¹ * (inner ℝ (z t) (AstarQz t - p 0 t) +
        inner ℝ (z t) (Q t (Az t) - p 1 t) -
        inner ℝ (z t) ((Chi t).adjoint (Chi t (z t)) - p 2 t) -
        inner ℝ (z t) ((R t).adjoint (R t (z t)) - p 3 t)),
      W t * inner ℝ (z t) (BQz t - Q t (Bz t)),
      W t * inner ℝ (z t) (Qslow t (z t)),
      W t * (inner ℝ (u t) (Q t (z t)) + inner ℝ (z t) (Q t (u t))),
      W' t * inner ℝ (z t) (Q t (z t))]
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹
    let Wminus := weightedLevelFrequencyWeight hs widths K γ h δ C
    let X := fun x : ST ↦ levelWeightedOutput (levelDelayLog h δ x.1)
      (fun ξ ↦ Real.log (Wplus (x.1, ξ))) (q 0 x.1) x.2
    let Y := fun x : ST ↦ (Wminus x)⁻¹ • weightedLevelTestFourier (physicalLevelOperator B g V bphys w) x
    let density (t : ℝ) := H t ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (t, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (t, ξ)) 2 volume ^ 2)
    let S := {t | max j 1 ≤ N t}
    let μ := (volume : Measure ℝ).restrict (Ioi a)
    let square (J : ℝ → ℝ) (t : ℝ) := r t ^ 2 * Real.exp (-J t) ^ 2 *
      H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖Chi t (z t)‖ ^ 2
    IntervalIntegrable e volume a b →
    Continuous Chi →
    (∀ J ∈ ({F, G} : Set (ℝ → ℝ)), (∫ t in a..b, square J t) ≤ -(∫ t in a..b, e t)) →
    (∀ t > a, i < N t → ∀ k, |parts t k| ≤ D k i (N t) * density t) →
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)), Integrable (square J) (μ.restrict S) ∧
      (∫ t in S, square J t ∂μ) ≤
        ∫ t in S, levelGapSignedStageBudget D (N t - 1) * density t ∂μ := by
  intro H N z r F G W W' e parts q Wplus Wminus X Y density S μ square he hChi henergy hcost J hJ
  have hnear' : j ≤ i + 1 := hnear.elim (fun h ↦ h ▸ Nat.le_succ i) le_of_eq
  obtain ⟨heTail, heEq⟩ := physical_gap_signed_error_integral_eq_neighbor_tail hs hmono hA hab
    w.property.1 hB hb p₁ p₂ hp₁ hp₂ Az AstarQz Bz BQz u p Q Qslow Chi R i j hnear' he
  have hsqInactive (t : ℝ) (_ht : t ∈ Ioi a) (ht : t ∉ S) : square J t = 0 := by
    have hN : N t ≤ i := by
      apply Nat.lt_succ_iff.mp
      exact (lt_of_not_ge ht).trans_le (max_le hnear' (Nat.succ_le_succ (Nat.zero_le i)))
    have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
      rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
      exact not_lt_of_ge hN
    have hbefore : t ≤ A i - Real.sqrt (A i) :=
      le_of_not_gt fun h ↦ hinactive (mem_sourceActiveLevels.mpr h.le)
    have hr₀ : r t = 0 := levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) hbefore
    simp only [square, hr₀, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hsqEnd (t : ℝ) (ht : b < t) : square J t = 0 := by
    have hz : z t = 0 := physical_gap_rows_eq_zero_of_time w.property.1 h δ t p₁ p₂ hp₁ hp₂
      hB (hb t ht)
    simp only [square, hz, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hJc : Continuous J := by
    rcases hJ with hJF | hJG
    · rw [hJF]
      exact (contDiff_smoothLevel _ _ _ _ _).continuous
    · rw [Set.mem_singleton_iff] at hJG
      rw [hJG]
      exact (contDiff_smoothLevel _ _ _ _ _).continuous
  have hsq := intervalIntegrable_scheduled_physical_gap_square (a := a) (b := b)
    (δ := δ) (r := r) hh (contDiff_levelRamp (A i) (Real.sqrt (A i))).continuous hJc p₁ p₂ Chi hChi
  obtain ⟨hsqTail, hsqEq⟩ :=
    level_gap_integral_eq_active_tail_of_support hab hsq hsqInactive hsqEnd
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_level_gap_count hs)
  have hi := integrable_scheduled_gap_source_density (K := K) (C := C) (γ := γ) (b := bphys)
    hs ht (fun k ↦ (hA k).le) hh hh₁ hδ ha hB hg hV w kernels
      (fun n ↦ levelGapSignedStageBudget D (n - 1))
  have hi' : Integrable (fun t ↦ levelGapSignedStageBudget D (N t - 1) * density t) μ := by
    convert hi using 1
    funext t
    dsimp only [density, H, N, q, Wplus, Wminus, X, Y]
    ring
  have hpoint (t : ℝ) (hta : a < t) (htS : t ∈ S) :
      -e t ≤ levelGapSignedStageBudget D (N t - 1) * density t := by
    have hρ : 0 ≤ density t := by
      exact mul_nonneg (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    by_cases ht : i < N t
    · have heParts : e t = ∑ k, parts t k := by
        simp only [e, physicalGapSignedError, parts, W, W', Fin.sum_univ_succ,
          Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        ring
      have hstage : (∑ k, D k i (N t)) ≤ levelGapSignedStageBudget D (N t - 1) := by
        unfold levelGapSignedStageBudget
        rw [Nat.sub_add_cancel ((Nat.zero_le i).trans_lt ht)]
        exact Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l (N t))
          (Finset.mem_range.mpr ht)
      rw [heParts, ← Finset.sum_neg_distrib]
      calc
        _ ≤ ∑ k, D k i (N t) * density t :=
          Finset.sum_le_sum fun k _ ↦ (neg_le_abs _).trans (hcost t hta ht k)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hstage hρ
    · have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
        rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
        exact ht
      have hbefore : t ≤ A i - Real.sqrt (A i) :=
        le_of_not_gt fun h ↦ hinactive (mem_sourceActiveLevels.mpr h.le)
      have he0 : e t = 0 :=
        physical_gap_signed_error_eq_zero_before_start H F δ z Az AstarQz Bz BQz u p Q Qslow Chi R
          (Real.sqrt_pos.mpr (hA i)) hbefore
      rw [he0, neg_zero]
      exact mul_nonneg
        (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _) hρ
  refine ⟨hsqTail, ?_⟩
  rw [← hsqEq]
  refine (henergy J hJ).trans ?_
  rw [heEq, ← integral_neg]
  refine integral_mono_ae heTail.neg (hi'.restrict (s := S)) ?_
  filter_upwards [ae_restrict_mem (μ := μ) hSm,
    ae_restrict_of_ae (s := S) (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)]
    with t htS hta
  exact hpoint t hta htS


/-- Reconstruction of the proper Fourier slice from the two inserted
principal rows and the four measured remainders. The Hill square uses
the norm of both annular components with the differentiated time weight. -/
theorem scheduled_proper_gap_slice_sq_le
    {H F r M ρ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    {D : Fin 4 → ℝ}
    (P₁ P₂ : L² →L[ℂ] L²) (hP₁ : ‖P₁‖ ≤ M) (hP₂ : ‖P₂‖ ≤ M)
    (s : GapL²) (rem : Fin 4 → L²) (y : Space → ℂ)
    (hy : y =ᵐ[volume] ((r * Real.exp (-F)) •
      (P₁ (Lp.fourierTransformₗᵢ Space ℂ s.fst) - P₂ (Lp.fourierTransformₗᵢ Space ℂ s.snd)) +
      ∑ k, rem k : L²))
    (hrem : ∀ k, ‖rem k‖ ^ 2 ≤ D k * ρ) :
    MemLp y 2 volume ∧
      lpNorm y 2 volume ^ 2 ≤
        4 * M ^ 2 * (r ^ 2 * Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H⁻¹ * ‖s‖ ^ 2) +
        8 * (∑ k, D k) * ρ := by
  let v : L² := (r * Real.exp (-F)) •
    (P₁ (Lp.fourierTransformₗᵢ Space ℂ s.fst) - P₂ (Lp.fourierTransformₗᵢ Space ℂ s.snd))
  let e : L² := ∑ k, rem k
  have hy' : y =ᵐ[volume] (v + e : L²) := hy
  refine ⟨(Lp.memLp (v + e)).ae_eq hy'.symm, ?_⟩
  have hynorm : lpNorm y 2 volume = ‖v + e‖ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hy', Lp.norm_def]
  have hM : 0 ≤ M := (norm_nonneg P₁).trans hP₁
  have hv : ‖v‖ ≤ (r * Real.exp (-F)) * M * (‖s.fst‖ + ‖s.snd‖) := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 (Real.exp_pos _).le)]
    rw [mul_assoc (r * Real.exp (-F)) M]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr.1 (Real.exp_pos (-F)).le)
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add]
    apply add_le_add
    · refine (P₁.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hP₁ (norm_nonneg _)
    · refine (P₂.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hP₂ (norm_nonneg _)
  have hprod : ‖s‖ ^ 2 = ‖s.fst‖ ^ 2 + ‖s.snd‖ ^ 2 := by
    simpa only [Real.rpow_two] using WithLp.prod_norm_sq_eq_of_L2 s
  have hsum : (‖s.fst‖ + ‖s.snd‖) ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
    rw [hprod]
    nlinarith only [sq_nonneg (‖s.fst‖ - ‖s.snd‖)]
  have hscale : 1 ≤ H ^ (1 / 2 : ℝ) * H⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hH, ← Real.rpow_zero H]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hv₂ : ‖v‖ ^ 2 ≤
      2 * M ^ 2 * (r ^ 2 * Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H⁻¹ * ‖s‖ ^ 2) := by
    calc
      _ ≤ ((r * Real.exp (-F)) * M * (‖s.fst‖ + ‖s.snd‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ ≤ ((r * Real.exp (-F)) * M) ^ 2 * (2 * ‖s‖ ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ ≤ _ := by
        have heq :
            2 * M ^ 2 * (r ^ 2 * Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H⁻¹ * ‖s‖ ^ 2) =
              (H ^ (1 / 2 : ℝ) * H⁻¹) * (((r * Real.exp (-F)) * M) ^ 2 * (2 * ‖s‖ ^ 2)) := by ring
        rw [heq]
        exact le_mul_of_one_le_left (by positivity) hscale
  have he₂ : ‖e‖ ^ 2 ≤ 4 * (∑ k, D k) * ρ := by
    calc
      _ ≤ (∑ k, ‖rem k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ 4 * ∑ k, ‖rem k‖ ^ 2 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        change (‖rem 0‖ + (‖rem 1‖ + (‖rem 2‖ + ‖rem 3‖))) ^ 2 ≤
          4 * (‖rem 0‖ ^ 2 + (‖rem 1‖ ^ 2 + (‖rem 2‖ ^ 2 + ‖rem 3‖ ^ 2)))
        nlinarith only [sq_nonneg (‖rem 0‖ - ‖rem 1‖), sq_nonneg (‖rem 2‖ - ‖rem 3‖),
          sq_nonneg ((‖rem 0‖ + ‖rem 1‖) - (‖rem 2‖ + ‖rem 3‖))]
      _ ≤ _ := by
        rw [mul_assoc, Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hrem k) (by norm_num)
  rw [hynorm]
  calc
    _ ≤ (‖v‖ + ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v e) 2
    _ ≤ 2 * (‖v‖ ^ 2 + ‖e‖ ^ 2) := by nlinarith only [sq_nonneg (‖v‖ - ‖e‖)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hv₂ he₂) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)


/-- Assemble the proper neighboring gap on the exact endpoint density.
The two principal terms in each row are inserted on the Hill square.
The four remaining Fourier rows are paid by their separate stage budgets. -/
theorem scheduled_proper_gap_fourier_sq_le_of_annular_insertions
    {A widths K width : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < widths i) (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    {h δ a bphys C r c R : ℝ} {x₀ : Space} (ha : 0 ≤ a)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (hr : 0 < r) (hc : 0 < c)
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    {V : ST → ℝ} (hV : ContDiff ℝ ∞ V)
    (w : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall x₀ R))
    (j : ℕ) (s : ℕ → ℝ → GapL²) (M : ℕ → ℝ)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n)
    (D : Fin 4 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let F := smoothLevel (100 * δ) (δ / 32) A widths j
    let θ i := levelRamp (A i) (Real.sqrt (A i))
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let P := physicalLevelOperator B g V bphys
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ θ i z.1 * (P (Q i w) z - Q i (P w) z)
    let G := (if j = 0 then 0 else gap (j - 1)) - gap j
    let f := fun i ↦ physicalLevelWeightedTest F (gap i)
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs widths K (100 * δ) h δ C⁻¹
    let Wminus := weightedLevelFrequencyWeight hs widths K (100 * δ) h δ C
    let X := fun x : ST ↦ levelWeightedOutput (levelDelayLog h δ x.1)
      (fun ξ ↦ Real.log (Wplus (x.1, ξ))) (q 0 x.1) x.2
    let Y := fun x : ST ↦ (Wminus x)⁻¹ • weightedLevelTestFourier (P w) x
    let ρ (t : ℝ) := H t ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (t, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (t, ξ)) 2 volume ^ 2)
    let S := {t | max j 1 ≤ N t}
    let μ := (volume : Measure ℝ).restrict (Ioi a)
    let square i (t : ℝ) := θ i t ^ 2 * Real.exp (-F t) ^ 2 *
      H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖s i t‖ ^ 2
    let Pprefix n := ∑ i ∈ Finset.range (n + 2), M i ^ 2
    let tail n := ∑ i ∈ Finset.range (n + 1), ∑ k, D k i (n + 1)
    (∀ i, (i = j ∨ (j ≠ 0 ∧ i = j - 1)) →
      Integrable (square i) (μ.restrict S) ∧
      (∫ t in S, square i t ∂μ) ≤ ∫ t in S, E (N t - 1) * ρ t ∂μ) →
    (∀ i, (i = j ∨ (j ≠ 0 ∧ i = j - 1)) → ∀ t > a, t ∈ S → i < N t →
      ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
        ‖P₁‖ ≤ M i ∧ ‖P₂‖ ≤ M i ∧
        (fun ξ ↦ weightedLevelTestFourier (f i) (t, ξ)) =ᵐ[volume]
          ((θ i t * Real.exp (-F t)) •
            (P₁ (Lp.fourierTransformₗᵢ Space ℂ (s i t).fst) -
              P₂ (Lp.fourierTransformₗᵢ Space ℂ (s i t).snd)) + ∑ k, rem k : L²) ∧
        (∀ k, ‖rem k‖ ^ 2 ≤ D k i (N t) * ρ t)) →
    lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F G)) 2 (sourceTailMeasure a) ^ 2 ≤
      ∫ t in S, (16 * Pprefix (N t - 1) * E (N t - 1) + 32 * tail (N t - 1)) * ρ t ∂μ := by
  intro H N F θ kernels P Q gap G f q Wplus Wminus X Y ρ S μ square Pprefix tail henergy hrec
  let L := max (M (j - 1)) (M j)
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hρ (t : ℝ) : 0 ≤ ρ t :=
    mul_nonneg (Real.rpow_nonneg (hHp t).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have htail (n : ℕ) : 0 ≤ tail n :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hD k i _
  have hdensity (L : ℕ → ℝ) : Integrable (fun t ↦ L (N t - 1) * ρ t) (μ.restrict S) := by
    have hi := integrable_scheduled_gap_source_density (K := K) (C := C) (γ := 100 * δ) (b := bphys)
      hs ht (fun k ↦ (hA k).le) hh hh₁ hδ ha hB hg hV w kernels (fun n ↦ L (n - 1))
    apply Integrable.restrict
    convert hi using 1
    funext t
    dsimp only [ρ, H, N, q, Wplus, Wminus, X, Y]
    ring
  obtain ⟨b, hab, hws⟩ := exists_level_gap_window_of_compact_test w
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) := by
    have hbounds := levelTransition_bounds (hK i) (hwid i)
    have hlo : 0 ≤ levelTransitionLo K width i := (half_pos (hK i)).le.trans hbounds.1.le
    have hhi : levelTransitionLo K width i < levelTransitionHi K width i :=
      hbounds.2.1.trans hbounds.2.2.1
    have hk : ContDiff ℝ ∞ (kernels i) :=
      contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi
    have hkr : ∀ z x, r < dist z.2 x → kernels i (z, x) = 0 :=
      levelMidpointLowKernel_eq_zero_of_lt_dist hr H g _ _
    have hcont : ContDiff ℝ ∞ (fun t ↦ Real.exp (-F t) * θ i t) :=
      (contDiff_smoothLevel _ _ _ _ _).neg.exp.mul (contDiff_levelRamp _ _)
    obtain ⟨h₁, h₂, _⟩ := physical_level_gap_commutator_test (b := bphys) hr.le isCompact_Icc
      hk hkr hB hg hV w.property.1 w.property.2.1 hws _ hcont
    have he : f i = fun z : ST ↦ (Real.exp (-F z.1) * θ i z.1) * (P (Q i w) z - Q i (P w) z) :=
      funext fun _ ↦ (mul_assoc _ _ _).symm
    exact ⟨he.symm ▸ h₁, he.symm ▸ h₂⟩
  let slice (i : ℕ) (t : ℝ) (x : Space) : ℂ := f i (t, x)
  have hslice (i : ℕ) (t : ℝ) : MemLp (slice i t) 2 volume ∧
      lpNorm (fun ξ ↦ weightedLevelTestFourier (f i) (t, ξ)) 2 volume = lpNorm (slice i t) 2 volume := by
    let p := weightedPhysicalTestSlice (fun z : ST ↦ (f i z : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hf i).1) ((hf i).2.comp_left Complex.ofReal_zero) t
    have hp : (p : Space → ℂ) = slice i t :=
      funext (weightedPhysicalTestSlice_apply _ _ t)
    have hpl := p.memLp 2 (by norm_num) volume
    exact ⟨hp ▸ hpl, by simpa only [hp, weightedLevelTestFourier] using
      (memLp_fourier_and_lpNorm_eq p.integrable hpl).2⟩
  have hMle (i : ℕ) (hi : i = j ∨ (j ≠ 0 ∧ i = j - 1)) : M i ≤ L := by
    rcases hi with hij | ⟨_, hij⟩
    · rw [hij]
      exact le_max_right _ _
    · rw [hij]
      exact le_max_left _ _
  have hpoint (i : ℕ) (hi : i = j ∨ (j ≠ 0 ∧ i = j - 1))
      (t : ℝ) (hta : a < t) (htS : t ∈ S) :
      lpNorm (slice i t) 2 volume ^ 2 ≤ 4 * L ^ 2 * square i t + 8 * tail (N t - 1) * ρ t := by
    by_cases hn : i < N t
    · obtain ⟨P₁, P₂, rem, hp₁, hp₂, hrow, herr⟩ := hrec i hi t hta htS hn
      have hH₁ : H t ≤ 1 := (mul_le_of_le_one_right hh.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ)
          (ha.trans hta.le)))).trans hh₁.le
      have hθ : θ i t ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      rw [← (hslice i t).2]
      refine (scheduled_proper_gap_slice_sq_le (hHp t) hH₁ hθ P₁ P₂
        (hp₁.trans (hMle i hi)) (hp₂.trans (hMle i hi))
        (s i t) rem _ hrow herr).2.trans ?_
      apply add_le_add le_rfl
      have hle : (∑ k, D k i (N t)) ≤ tail (N t - 1) := by
        dsimp only [tail]
        rw [Nat.sub_add_cancel ((Nat.zero_le i).trans_lt hn)]
        exact Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _)
          (Finset.mem_range.mpr hn)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (hρ t)
    · have hiout : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
        rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
        exact hn
      have hbefore : t ≤ A i - Real.sqrt (A i) :=
        le_of_not_gt fun h ↦ hiout (mem_sourceActiveLevels.mpr h.le)
      have hr₀ : θ i t = 0 := levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) hbefore
      have hz : slice i t = 0 := by
        funext x
        simp only [slice, f, physicalLevelWeightedTest, gap, hr₀, zero_mul, mul_zero, Complex.ofReal_zero,
          Pi.zero_apply]
      rw [hz, lpNorm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (mul_nonneg (by positivity) (by
        have hp := hHp t
        dsimp only [square]
        positivity))
        (mul_nonneg (mul_nonneg (by norm_num) (htail _)) (hρ t))
  let l (t : ℝ) : Space → ℂ := if j = 0 then 0 else slice (j - 1) t
  let sqₗ (t : ℝ) := if j = 0 then 0 else square (j - 1) t
  have hl (t : ℝ) : MemLp (l t) 2 volume := by
    by_cases hj : j = 0
    · simpa only [l, hj, ite_true] using (MemLp.zero : MemLp (0 : Space → ℂ) 2 volume)
    · simpa only [l, hj, ite_false] using (hslice (j - 1) t).1
  have hlpoint (t : ℝ) (hta : a < t) (htS : t ∈ S) :
      lpNorm (l t) 2 volume ^ 2 ≤ 4 * L ^ 2 * sqₗ t + 8 * tail (N t - 1) * ρ t := by
    by_cases hj : j = 0
    · simpa only [l, sqₗ, hj, ite_true, lpNorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
        using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (htail (N t - 1))) (hρ t)
    · simpa only [l, sqₗ, hj, ite_false] using hpoint (j - 1) (Or.inr ⟨hj, rfl⟩) t hta htS
  have hleft : Integrable sqₗ (μ.restrict S) ∧
      (∫ t in S, sqₗ t ∂μ) ≤ ∫ t in S, E (N t - 1) * ρ t ∂μ := by
    by_cases hj : j = 0
    · have hz : sqₗ = 0 := funext fun _ ↦ ite_eq_left hj
      simp only [hz, integrable_zero, Pi.zero_apply, integral_zero, true_and]
      exact integral_nonneg fun t ↦ mul_nonneg (hE _) (hρ t)
    · simpa only [sqₗ, hj, ite_false] using henergy (j - 1) (Or.inr ⟨hj, rfl⟩)
  obtain ⟨hdi, hde⟩ := physical_level_gap_neighbor_fourier_sq_eq_active_tail
    (t := widths) hr hh hg hc hell hK hwid hB hV hs hmono hA w j
  let d (t : ℝ) := lpNorm (fun x : Space ↦ (physicalLevelWeightedTest F G (t, x) : ℂ)) 2 volume ^ 2
  change Integrable d (μ.restrict S) at hdi
  change _ = ∫ t in S, d t ∂μ at hde
  have hright := henergy j (Or.inl rfl)
  have hSumI : Integrable (fun t ↦ (8 * L ^ 2) * (sqₗ t + square j t)) (μ.restrict S) :=
    (hleft.1.add hright.1).const_mul _
  have hTailI : Integrable (fun t ↦ 32 * (tail (N t - 1) * ρ t)) (μ.restrict S) :=
    (hdensity tail).const_mul _
  rw [hde]
  calc
    _ ≤ ∫ t in S, (8 * L ^ 2) * (sqₗ t + square j t) + 32 * (tail (N t - 1) * ρ t) ∂μ := by
      refine integral_mono_ae hdi (hSumI.add hTailI) ?_
      filter_upwards [ae_restrict_mem (μ := μ)
        (measurableSet_le measurable_const (measurable_level_gap_count hs) : MeasurableSet S),
        ae_restrict_of_ae (s := S) (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)]
        with t htS hta
      have hd : (fun x : Space ↦ (physicalLevelWeightedTest F G (t, x) : ℂ)) = l t - slice j t := by
        funext x
        by_cases hj : j = 0
        · simp only [l, slice, f, G, hj, ite_true, physicalLevelWeightedTest, Pi.sub_apply,
            Pi.zero_apply, zero_sub, Pi.neg_apply, mul_neg, Complex.ofReal_neg]
        · simp only [l, slice, f, G, hj, ite_false, physicalLevelWeightedTest, Pi.sub_apply,
            mul_sub, Complex.ofReal_sub]
      dsimp only [d]
      rw [hd]
      calc
        _ ≤ (lpNorm (l t) 2 volume + lpNorm (slice j t) 2 volume) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg (lpNorm_sub_le (hl t) (by norm_num)) 2
        _ ≤ 2 * (lpNorm (l t) 2 volume ^ 2 + lpNorm (slice j t) 2 volume ^ 2) := by
          nlinarith only [sq_nonneg (lpNorm (l t) 2 volume - lpNorm (slice j t) 2 volume)]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (hlpoint t hta htS)
          (hpoint j (Or.inl rfl) t hta htS)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    _ ≤ ∫ t in S, (16 * L ^ 2 * E (N t - 1) + 32 * tail (N t - 1)) * ρ t ∂μ := by
      rw [integral_add hSumI hTailI, integral_const_mul, integral_add hleft.1 hright.1]
      have hsum := mul_le_mul_of_nonneg_left (add_le_add hleft.2 hright.2)
        (show 0 ≤ 8 * L ^ 2 by positivity)
      refine (add_le_add hsum le_rfl).trans_eq ?_
      have heq : (fun t ↦ (16 * L ^ 2 * E (N t - 1) + 32 * tail (N t - 1)) * ρ t) =
          fun t ↦ (16 * L ^ 2) * (E (N t - 1) * ρ t) + 32 * (tail (N t - 1) * ρ t) :=
        funext fun t ↦ by ring
      rw [heq, integral_add ((hdensity E).const_mul _) ((hdensity tail).const_mul 32),
        integral_const_mul, integral_const_mul]
      ring
    _ ≤ _ := by
      refine integral_mono_ae (hdensity (fun n ↦ 16 * L ^ 2 * E n + 32 * tail n))
        (hdensity (fun n ↦ 16 * Pprefix n * E n + 32 * tail n)) ?_
      filter_upwards [ae_restrict_mem (μ := μ)
        (measurableSet_le measurable_const (measurable_level_gap_count hs) : MeasurableSet S)] with t htS
      have hjN : j ≤ N t := (le_max_left j 1).trans htS
      have hn : 1 ≤ N t := (le_max_right j 1).trans htS
      have hP (i : ℕ) (hi : i ≤ j) : M i ^ 2 ≤ Pprefix (N t - 1) := by
        unfold Pprefix
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (M k))
          (Finset.mem_range.mpr (by omega))
      have hL : L ^ 2 ≤ Pprefix (N t - 1) := by
        dsimp only [L]
        rcases le_total (M (j - 1)) (M j) with h | h
        · rw [max_eq_right h]
          exact hP j le_rfl
        · rw [max_eq_left h]
          exact hP (j - 1) (Nat.sub_le _ _)
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (hE _)) le_rfl) (hρ t)


/-- The exact proper Fourier row is the weighted free row plus the
weighted proper-minus-free row from the diagonal truncation estimate. -/
theorem ae_scheduled_proper_gap_fourier_eq_free_add_truncation
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (H F θ : ℝ → ℝ) (lo hi r b a : ℝ) (v e : L²) :
    let p := physicalLevelMetricComplement H g lo hi
    let P := physicalLevelOperator B g V b
    let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
    let comm := fun χ ↦ P (Q χ w) - Q χ (P w)
    let vp := comm (levelMidpointDiagonal r)
    let vf := comm (fun _ ↦ 1)
    let proper := fun z : ST ↦ θ z.1 * vp z
    let trunc := fun z : ST ↦ θ z.1 * (vp z - vf z)
    Integrable (fun x : Space ↦ (vp (a, x) : ℂ)) →
    Integrable (fun x : Space ↦ (vf (a, x) : ℂ)) →
    𝓕 (fun x : Space ↦ (vf (a, x) : ℂ)) =ᵐ[volume] v →
    (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F trunc) (a, ξ)) =ᵐ[volume] e →
    (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F proper) (a, ξ)) =ᵐ[volume]
      ((θ a * Real.exp (-F a)) • v + e : L²) := by
  intro p P Q comm vp vf proper trunc hvp hvf hfree htrunc
  let α := θ a * Real.exp (-F a)
  let fₚ (x : Space) : ℂ := vp (a, x)
  let f₀ (x : Space) : ℂ := vf (a, x)
  have hp : (fun x : Space ↦ (physicalLevelWeightedTest F proper (a, x) : ℂ)) =
      fun x ↦ (α : ℂ) * fₚ x := by
    funext x
    simp only [physicalLevelWeightedTest, proper, α, fₚ, Complex.ofReal_mul]
    ring
  have ht : (fun x : Space ↦ (physicalLevelWeightedTest F trunc (a, x) : ℂ)) =
      fun x ↦ (α : ℂ) * (fₚ - f₀) x := by
    funext x
    simp only [physicalLevelWeightedTest, trunc, α, fₚ, f₀, Complex.ofReal_mul, Pi.sub_apply,
      Complex.ofReal_sub]
    ring
  filter_upwards [hfree, htrunc, Lp.coeFn_add (α • v) e, Lp.coeFn_smul α v] with ξ hv he hsum hα
  change 𝓕 (fun x : Space ↦ (physicalLevelWeightedTest F proper (a, x) : ℂ)) ξ = _
  change 𝓕 (fun x : Space ↦ (physicalLevelWeightedTest F trunc (a, x) : ℂ)) ξ = _ at he
  rw [hp, fourier_level_gap_const_mul, hsum, Pi.add_apply, hα, Pi.smul_apply, Complex.real_smul,
    ← hv, ← he, ht, fourier_level_gap_const_mul, fourier_level_gap_sub hvp hvf]
  ring

/-- Regroup the actual free insertions into local, separated, lower-order
and proper-kernel terms. All terms have the endpoint weight on the
physical slice, with the truncation term already carrying that weight. -/
theorem ae_scheduled_proper_gap_fourier_four_remainders
    {α : ℝ} (s : GapL²) (P₁ P₂ : L² →L[ℂ] L²)
    (v₁ v₂ g₁ g₂ e₁ e₂ low trunc free : L²) (y : Space → ℂ)
    (h₁ : v₁ = P₁ (Lp.fourierTransformₗᵢ Space ℂ s.fst) + g₁ + e₁)
    (h₂ : v₂ = P₂ (Lp.fourierTransformₗᵢ Space ℂ s.snd) + g₂ + e₂)
    (hfree : free = v₁ - v₂ + low)
    (hy : y =ᵐ[volume] (α • free + trunc : L²)) :
    let rem : Fin 4 → L² := ![α • (g₁ - g₂), α • (e₁ - e₂), α • low, trunc]
    y =ᵐ[volume]
      (α • (P₁ (Lp.fourierTransformₗᵢ Space ℂ s.fst) -
        P₂ (Lp.fourierTransformₗᵢ Space ℂ s.snd)) + ∑ k, rem k : L²) := by
  intro rem
  rw [hfree, h₁, h₂] at hy
  convert hy using 2
  simp only [rem, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, smul_add, smul_sub]
  abel_nf


/-- The local insertion remainder is controlled by the actual enlarged
annular projection of the two physical rows. Its operator loss is one
power of the slow scale, which pays the half-power in the slice mass. -/
theorem scheduled_gap_projected_insertion_row_sq_le
    {H K C F r L D ρ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (R₁ R₂ : L² →L[ℂ] L²) (hR₁ : ‖R₁‖ ≤ H * L) (hR₂ : ‖R₂‖ ≤ H * L)
    (s : GapL²) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let G := enlargedThresholdProjection C H K
    let e := (r * Real.exp (-F)) •
      (R₁ (P (Lp.fourierTransformₗᵢ Space ℂ s.fst)) -
        R₂ (P (Lp.fourierTransformₗᵢ Space ℂ s.snd)))
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G s.fst‖ + ‖G s.snd‖) ^ 2 ≤ D * ρ →
    ‖e‖ ^ 2 ≤ (L ^ 2 * D) * ρ := by
  intro P G e hbudget
  let T := Lp.fourierTransformₗᵢ Space ℂ
  have hp (v : L²) : ‖P (T v)‖ = ‖G v‖ := by
    simpa only [T, P, G, LinearIsometryEquiv.norm_map] using
      congrArg norm (levelGapFrequencyProjection_fourierTransform C H K v)
  have he : ‖e‖ ≤ Real.exp (-F) * (H * L) * (‖G s.fst‖ + ‖G s.snd‖) := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 (Real.exp_pos _).le)]
    have hw : r * Real.exp (-F) ≤ Real.exp (-F) :=
      mul_le_of_le_one_left (Real.exp_pos _).le hr.2
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add (((R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR₁ (norm_nonneg _))).trans_eq
      (congrArg (fun x ↦ H * L * x) (hp s.fst)))
      (((R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR₂ (norm_nonneg _))).trans_eq
        (congrArg (fun x ↦ H * L * x) (hp s.snd)))
  have hscale : H ^ (2 : ℕ) ≤ H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  calc
    _ ≤ (Real.exp (-F) * (H * L) * (‖G s.fst‖ + ‖G s.snd‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) he 2
    _ = (L ^ 2 * (Real.exp (-F) ^ 2 * (‖G s.fst‖ + ‖G s.snd‖) ^ 2)) * H ^ 2 := by ring
    _ ≤ (L ^ 2 * (Real.exp (-F) ^ 2 * (‖G s.fst‖ + ‖G s.snd‖) ^ 2)) * H ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = L ^ 2 * (Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G s.fst‖ + ‖G s.snd‖) ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbudget (sq_nonneg L)).trans_eq (by ring)

/-- Remove the two inverse scale powers used to budget the actual
separated insertion row and insert the ramp used by the proper gap. -/
theorem scheduled_gap_separated_insertion_row_sq_le
    {H F r D ρ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) (e : L²)
    (he : (Real.exp (-F) * (H ^ 2)⁻¹ * ‖e‖) ^ 2 ≤ D * ρ) :
    ‖(r * Real.exp (-F)) • e‖ ^ 2 ≤ D * ρ := by
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 (Real.exp_pos _).le)]
  have hpow : H ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hH.le hH₁
  have hs : r ≤ (H ^ (2 : ℕ))⁻¹ := hr.2.trans ((one_le_inv₀ (pow_pos hH _)).mpr hpow)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Real.exp_pos (-F)).le) (norm_nonneg e)
  have hw := mul_nonneg (mul_nonneg hr.1 (Real.exp_pos (-F)).le) (norm_nonneg e)
  rw [mul_comm ((H ^ (2 : ℕ))⁻¹) (Real.exp (-F))] at hm
  exact (pow_le_pow_left₀ hw hm 2).trans he

end NLW
