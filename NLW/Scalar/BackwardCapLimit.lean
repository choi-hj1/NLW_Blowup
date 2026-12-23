module

public import NLW.Scalar.BackwardDensity
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-! # Removing backward Fourier caps in joint L² -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NLW

/-- The product of a time weight and a Japanese-bracket weight on spacetime. -/
@[expose] noncomputable def backwardBracketWeight
    (W : ℝ → ℝ) (j : ℤ) (x : ℝ × Space) : ℝ :=
  W x.1 * japaneseBracket x.2 ^ j

/-- The backward bracket weight with an additional capped frequency power. -/
@[expose] noncomputable def backwardCappedWeight
    (W : ℝ → ℝ) (j : ℤ) (k : ℕ) (R : ℝ) (x : ℝ × Space) : ℝ :=
  backwardBracketWeight W j x * min (japaneseBracket x.2) R ^ k

/-- The uncapped bracket weight is measurable for a measurable time factor. -/
theorem measurable_backwardBracketWeight {W : ℝ → ℝ} (hW : Measurable W) (j : ℤ) :
    Measurable (backwardBracketWeight W j) := by
  have hj : Continuous (fun ξ : Space ↦ japaneseBracket ξ ^ j) :=
    lipschitzWith_japaneseBracket.continuous.zpow₀ j
      (fun ξ ↦ Or.inl (japaneseBracket_pos ξ).ne')
  exact (hW.comp measurable_fst).mul (hj.measurable.comp measurable_snd)

/-- Every fixed cap is measurable for a measurable time factor. -/
theorem measurable_backwardCappedWeight {W : ℝ → ℝ} (hW : Measurable W)
    (j : ℤ) (k : ℕ) (R : ℝ) : Measurable (backwardCappedWeight W j k R) :=
  (measurable_backwardBracketWeight hW j).mul
    (((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).min
      measurable_const).pow_const k)

/-- At each frequency the capped and uncapped weights coincide at all sufficiently large caps. -/
theorem backwardCappedWeight_eq_of_le (W : ℝ → ℝ) (j : ℤ) (k : ℕ) {R : ℝ}
    {x : ℝ × Space} (hx : japaneseBracket x.2 ≤ R) :
    backwardCappedWeight W j k R x = backwardBracketWeight W (j + (k : ℤ)) x := by
  simp only [backwardCappedWeight, backwardBracketWeight, min_eq_left hx,
    zpow_add₀ (japaneseBracket_pos x.2).ne', zpow_natCast, mul_assoc]

/-- A nonnegative cap gives a weight bounded in absolute value by the full weight. -/
theorem abs_backwardCappedWeight_le (W : ℝ → ℝ) (j : ℤ) (k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (x : ℝ × Space) :
    |backwardCappedWeight W j k R x| ≤ |backwardBracketWeight W (j + (k : ℤ)) x| := by
  rw [← backwardCappedWeight_eq_of_le W j k (R := japaneseBracket x.2) le_rfl]
  simp only [backwardCappedWeight, min_self, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (le_min (japaneseBracket_pos x.2).le hR),
        abs_of_nonneg (japaneseBracket_pos x.2).le]
      exact min_le_left _ _) _) (abs_nonneg _)

/-- At fixed nonnegative cap, the additional frequency multiplier is bounded by
the cap raised to its order. -/
theorem abs_backwardCappedWeight_le_cap_pow_mul (W : ℝ → ℝ) (j : ℤ) (k : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (x : ℝ × Space) :
    |backwardCappedWeight W j k R x| ≤ R ^ k * |backwardBracketWeight W j x| := by
  rw [backwardCappedWeight, abs_mul, mul_comm (R ^ k),
    abs_of_nonneg (pow_nonneg (le_min (japaneseBracket_pos x.2).le hR) k)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min (japaneseBracket_pos x.2).le hR) (min_le_right _ _) k)
    (abs_nonneg _)

/-- Fatou passes an eventual extended L² bound to the uncapped Fourier profile. -/
theorem eLpNorm_backwardBracketWeight_le_of_eventually_capped
    {a : ℝ} {W : ℝ → ℝ} {F : ℝ × Space → ℂ} {C : ℝ≥0∞}
    (j : ℤ) (k : ℕ) (hW : Measurable W)
    (hF : AEStronglyMeasurable F (backwardSourceMeasure a))
    (hcap : ∀ᶠ R : ℝ in atTop,
      eLpNorm (fun x ↦ backwardCappedWeight W j k R x • F x) 2
        (backwardSourceMeasure a) ≤ C) :
    eLpNorm (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a) ≤ C := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine Lp.eLpNorm_le_of_ae_tendsto (hnat.eventually hcap)
    (fun n ↦ (measurable_backwardCappedWeight hW j k n).aestronglyMeasurable.smul hF)
    ((measurable_backwardBracketWeight hW _).aestronglyMeasurable.smul hF) ?_
  refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
  exact (hnat.eventually_ge_atTop (japaneseBracket x.2)).mono fun n hn ↦
    congrArg (fun w : ℝ ↦ w • F x) (backwardCappedWeight_eq_of_le W j k hn).symm

/-- An eventual finite L² bound yields uncapped square integrability and keeps the same bound. -/
theorem memLp_lpNorm_backwardBracketWeight_le_of_eventually_capped
    {a C : ℝ} {W : ℝ → ℝ} {F : ℝ × Space → ℂ}
    (j : ℤ) (k : ℕ) (hW : Measurable W)
    (hF : AEStronglyMeasurable F (backwardSourceMeasure a)) (hC : 0 ≤ C)
    (hcap : ∀ᶠ R : ℝ in atTop,
      MemLp (fun x ↦ backwardCappedWeight W j k R x • F x) 2 (backwardSourceMeasure a) ∧
      lpNorm (fun x ↦ backwardCappedWeight W j k R x • F x) 2
        (backwardSourceMeasure a) ≤ C) :
    MemLp (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a) ∧
    lpNorm (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a) ≤ C := by
  have hbound := eLpNorm_backwardBracketWeight_le_of_eventually_capped j k hW hF
    (C := ENNReal.ofReal C) (hcap.mono fun R ⟨hmem, hle⟩ ↦ by
      rw [← ofReal_lpNorm hmem]
      exact ENNReal.ofReal_le_ofReal hle)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (hbound.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private theorem memLp_lpNorm_le_of_norm_le {a : ℝ} {f g : ℝ × Space → ℂ}
    (hf : AEStronglyMeasurable f (backwardSourceMeasure a))
    (hg : MemLp g 2 (backwardSourceMeasure a))
    (hle : ∀ᵐ x ∂backwardSourceMeasure a, ‖f x‖ ≤ ‖g x‖) :
    MemLp f 2 (backwardSourceMeasure a) ∧
    lpNorm f 2 (backwardSourceMeasure a) ≤ lpNorm g 2 (backwardSourceMeasure a) := by
  refine ⟨hg.of_le hf hle, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)

/-- A nonnegative capped weight preserves square integrability and decreases the L² norm
of a profile with square-integrable uncapped weight. -/
theorem memLp_lpNorm_backwardCappedWeight_le {a R : ℝ} {W : ℝ → ℝ}
    {F : ℝ × Space → ℂ} (j : ℤ) (k : ℕ) (hR : 0 ≤ R) (hW : Measurable W)
    (hF : AEStronglyMeasurable F (backwardSourceMeasure a))
    (hfull : MemLp (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a)) :
    MemLp (fun x ↦ backwardCappedWeight W j k R x • F x) 2 (backwardSourceMeasure a) ∧
    lpNorm (fun x ↦ backwardCappedWeight W j k R x • F x) 2 (backwardSourceMeasure a) ≤
      lpNorm (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
        (backwardSourceMeasure a) := by
  refine memLp_lpNorm_le_of_norm_le
    ((measurable_backwardCappedWeight hW j k R).aestronglyMeasurable.smul hF) hfull
    (Eventually.of_forall fun x ↦ ?_)
  simp only [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_backwardCappedWeight_le W j k hR x) (norm_nonneg _)

/-- Remove a cap from an estimate against a finite sum of capped right-hand-side norms.
Each right-hand-side profile can have its own weight and bracket orders. -/
theorem memLp_lpNorm_backwardBracketWeight_le_of_eventually_capped_sum
    {ι : Type*} {a C : ℝ} {W : ℝ → ℝ} {F : ℝ × Space → ℂ}
    (j : ℤ) (k : ℕ) (hW : Measurable W)
    (hF : AEStronglyMeasurable F (backwardSourceMeasure a)) (hC : 0 ≤ C)
    (s : Finset ι) (V : ι → ℝ → ℝ) (l : ι → ℤ) (m : ι → ℕ)
    (G : ι → ℝ × Space → ℂ) (hV : ∀ i ∈ s, Measurable (V i))
    (hG : ∀ i ∈ s, AEStronglyMeasurable (G i) (backwardSourceMeasure a))
    (hfull : ∀ i ∈ s,
      MemLp (fun x ↦ backwardBracketWeight (V i) (l i + (m i : ℤ)) x • G i x) 2
        (backwardSourceMeasure a))
    (hcap : ∀ᶠ R : ℝ in atTop,
      MemLp (fun x ↦ backwardCappedWeight W j k R x • F x) 2 (backwardSourceMeasure a) ∧
      lpNorm (fun x ↦ backwardCappedWeight W j k R x • F x) 2 (backwardSourceMeasure a) ≤
        C * ∑ i ∈ s, lpNorm (fun x ↦ backwardCappedWeight (V i) (l i) (m i) R x • G i x)
          2 (backwardSourceMeasure a)) :
    MemLp (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a) ∧
    lpNorm (fun x ↦ backwardBracketWeight W (j + (k : ℤ)) x • F x) 2
      (backwardSourceMeasure a) ≤
    C * ∑ i ∈ s, lpNorm (fun x ↦ backwardBracketWeight (V i) (l i + (m i : ℤ)) x • G i x)
      2 (backwardSourceMeasure a) := by
  refine memLp_lpNorm_backwardBracketWeight_le_of_eventually_capped j k hW hF
    (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)) ?_
  filter_upwards [hcap, eventually_ge_atTop (0 : ℝ)] with R hR hpos
  refine ⟨hR.1, hR.2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hC)⟩
  exact (memLp_lpNorm_backwardCappedWeight_le (l i) (m i) hpos (hV i hi)
    (hG i hi) (hfull i hi)).2

/-- Pointwise domination by a multiple of a base joint weight gives the corresponding
square-integrability and L² bounds. -/
theorem memLp_lpNorm_weighted_le_of_abs_le {a K : ℝ} {A B : ℝ × Space → ℝ}
    {F : ℝ × Space → ℂ} (hK : 0 ≤ K) (hA : Measurable A)
    (hF : AEStronglyMeasurable F (backwardSourceMeasure a))
    (hbase : MemLp (fun x ↦ B x • F x) 2 (backwardSourceMeasure a))
    (hle : ∀ᵐ x ∂backwardSourceMeasure a, |A x| ≤ K * |B x|) :
    MemLp (fun x ↦ A x • F x) 2 (backwardSourceMeasure a) ∧
    lpNorm (fun x ↦ A x • F x) 2 (backwardSourceMeasure a) ≤
      K * lpNorm (fun x ↦ B x • F x) 2 (backwardSourceMeasure a) := by
  have hnorm : ∀ᵐ x ∂backwardSourceMeasure a,
      ‖(A x • F x)‖ ≤ ‖(K • (fun y ↦ B y • F y)) x‖ := by
    filter_upwards [hle] with x hx
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  obtain ⟨hm, hn⟩ := memLp_lpNorm_le_of_norm_le (f := fun x ↦ A x • F x)
    (hA.aestronglyMeasurable.smul hF) (hbase.const_smul K) hnorm
  exact ⟨hm, by
    simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hK] using hn⟩

/-- L² convergence in a base joint weight implies L² convergence after multiplication
by any fixed dominated weight. -/
theorem tendsto_lpNorm_weighted_sub_of_abs_le
    {ι : Type*} {u : Filter ι} {a K : ℝ} {A B : ℝ × Space → ℝ}
    {F : ι → ℝ × Space → ℂ} {G : ℝ × Space → ℂ}
    (hK : 0 ≤ K) (hA : Measurable A)
    (hF : ∀ n, AEStronglyMeasurable (fun x ↦ F n x - G x) (backwardSourceMeasure a))
    (hbase : ∀ n, MemLp (fun x ↦ B x • (F n x - G x)) 2 (backwardSourceMeasure a))
    (hle : ∀ᵐ x ∂backwardSourceMeasure a, |A x| ≤ K * |B x|)
    (hlim : Tendsto (fun n ↦
      lpNorm (fun x ↦ B x • (F n x - G x)) 2 (backwardSourceMeasure a)) u (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ A x • (F n x - G x)) 2
      (backwardSourceMeasure a)) u (𝓝 0) := by
  have hupper := hlim.const_mul K
  rw [mul_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ lpNorm_nonneg) (fun n ↦
      (memLp_lpNorm_weighted_le_of_abs_le hK hA (hF n) (hbase n) hle).2)

/-- L² convergence in the base joint weight implies convergence of the L² norms for
any fixed dominated weight, including a fixed cap. -/
theorem tendsto_lpNorm_weighted_of_abs_le
    {ι : Type*} {u : Filter ι} {a K : ℝ} {A B : ℝ × Space → ℝ}
    {F : ι → ℝ × Space → ℂ} {G : ℝ × Space → ℂ}
    (hK : 0 ≤ K) (hA : Measurable A)
    (hF : ∀ n, AEStronglyMeasurable (F n) (backwardSourceMeasure a))
    (hG : AEStronglyMeasurable G (backwardSourceMeasure a))
    (hbaseF : ∀ n, MemLp (fun x ↦ B x • F n x) 2 (backwardSourceMeasure a))
    (hbaseG : MemLp (fun x ↦ B x • G x) 2 (backwardSourceMeasure a))
    (hle : ∀ᵐ x ∂backwardSourceMeasure a, |A x| ≤ K * |B x|)
    (hlim : Tendsto (fun n ↦
      lpNorm (fun x ↦ B x • (F n x - G x)) 2 (backwardSourceMeasure a)) u (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ A x • F n x) 2 (backwardSourceMeasure a)) u
      (𝓝 (lpNorm (fun x ↦ A x • G x) 2 (backwardSourceMeasure a))) := by
  let f (n : ι) (x : ℝ × Space) := A x • F n x
  let g (x : ℝ × Space) := A x • G x
  let d (n : ι) := lpNorm (f n - g) 2 (backwardSourceMeasure a)
  have hf (n : ι) : MemLp (f n) 2 (backwardSourceMeasure a) :=
    (memLp_lpNorm_weighted_le_of_abs_le hK hA (hF n) (hbaseF n) hle).1
  have hg : MemLp g 2 (backwardSourceMeasure a) :=
    (memLp_lpNorm_weighted_le_of_abs_le hK hA hG hbaseG hle).1
  have hd : Tendsto d u (𝓝 0) := by
    have hb (n : ι) : MemLp (fun x ↦ B x • (F n x - G x)) 2 (backwardSourceMeasure a) := by
      simp_rw [smul_sub]
      exact (hbaseF n).sub hbaseG
    have hm (n : ι) : AEStronglyMeasurable (fun x ↦ F n x - G x) (backwardSourceMeasure a) :=
      (hF n).sub hG
    have heq (n : ι) : f n - g = (fun x ↦ A x • (F n x - G x)) := by
      funext x
      exact (smul_sub (A x) (F n x) (G x)).symm
    simpa only [d, heq] using tendsto_lpNorm_weighted_sub_of_abs_le hK hA hm hb hle hlim
  change Tendsto (fun n ↦ lpNorm (f n) 2 (backwardSourceMeasure a)) u
    (𝓝 (lpNorm g 2 (backwardSourceMeasure a)))
  have hlow := tendsto_const_nhds.sub hd
    (f := fun _ : ι ↦ lpNorm g 2 (backwardSourceMeasure a))
  have hupp := tendsto_const_nhds.add hd
    (f := fun _ : ι ↦ lpNorm g 2 (backwardSourceMeasure a))
  simp only [sub_zero] at hlow
  simp only [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun n ↦ ?_) (fun n ↦ ?_)
  · have h := lpNorm_le_lpNorm_add_lpNorm_sub (f := g) (hf n) (by norm_num)
    exact sub_le_iff_le_add.mpr h
  · exact lpNorm_le_lpNorm_add_lpNorm_sub' hg (by norm_num)

/-- An eventual fixed-cap estimate passes to the limit of profiles converging in a
dominating base joint weight. The right-hand side may vary along the approximation,
provided its real values converge. -/
theorem memLp_lpNorm_backwardCappedWeight_le_of_approximation
    {ι : Type*} {u : Filter ι} [NeBot u] {a R K C D : ℝ}
    {W : ℝ → ℝ} {B : ℝ × Space → ℝ}
    {F : ι → ℝ × Space → ℂ} {G : ℝ × Space → ℂ} {rhs : ι → ℝ}
    (j : ℤ) (k : ℕ) (hW : Measurable W) (hK : 0 ≤ K)
    (hF : ∀ n, AEStronglyMeasurable (F n) (backwardSourceMeasure a))
    (hG : AEStronglyMeasurable G (backwardSourceMeasure a))
    (hbaseF : ∀ n, MemLp (fun x ↦ B x • F n x) 2 (backwardSourceMeasure a))
    (hbaseG : MemLp (fun x ↦ B x • G x) 2 (backwardSourceMeasure a))
    (hle : ∀ᵐ x ∂backwardSourceMeasure a, |backwardCappedWeight W j k R x| ≤ K * |B x|)
    (hlim : Tendsto (fun n ↦
      lpNorm (fun x ↦ B x • (F n x - G x)) 2 (backwardSourceMeasure a)) u (𝓝 0))
    (hrhs : Tendsto rhs u (𝓝 D))
    (hest : ∀ᶠ n in u,
      lpNorm (fun x ↦ backwardCappedWeight W j k R x • F n x) 2
        (backwardSourceMeasure a) ≤ C * rhs n) :
    MemLp (fun x ↦ backwardCappedWeight W j k R x • G x) 2 (backwardSourceMeasure a) ∧
    lpNorm (fun x ↦ backwardCappedWeight W j k R x • G x) 2
      (backwardSourceMeasure a) ≤ C * D := by
  have hA := measurable_backwardCappedWeight hW j k R
  exact ⟨(memLp_lpNorm_weighted_le_of_abs_le hK hA hG hbaseG hle).1,
    le_of_tendsto_of_tendsto
      (tendsto_lpNorm_weighted_of_abs_le hK hA hF hG hbaseF hbaseG hle hlim)
      (hrhs.const_mul C) hest⟩

end NLW
