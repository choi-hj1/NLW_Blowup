module

public import NLW.Acoustic.OuterChartBootDisk

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products in the weighted norms of the chart disks

Section 4.4, after (4.33): products of two fields with the supremum placed on either factor. For the
second placement the center of the weight on the factor carrying the spare derivatives must stay
fixed, since that factor is afterwards integrated in time. The two spatial integrals are exchanged
in the proof.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

variable {K : ℕ} {v : Multiset ChartMixed → BootPlane → ℝ} {u : BootPlane → ℝ} {o : ℝ × ℝ} {ρ A : ℝ}

/-- The number of spatial words with at most four letters. -/
@[expose] noncomputable def chartSpareCount : ℝ := (chartSpare.card : ℝ)

theorem one_le_chartSpareCount : 1 ≤ chartSpareCount := by
  have h : 1 ≤ chartSpare.card := Finset.card_pos.mpr ⟨0, zero_mem_chartSpare⟩
  unfold chartSpareCount
  exact Nat.one_le_cast.mpr h

/-- The constant of the two product estimates. -/
@[expose] noncomputable def chartMul : ℝ := chartEmbed * chartSpareCount + √(1024 * Real.exp 5)

theorem chartMul_nonneg : 0 ≤ chartMul :=
  add_nonneg (mul_nonneg chartEmbed_nonneg (zero_le_one.trans one_le_chartSpareCount))
    (Real.sqrt_nonneg _)

/-- A supremum bound from bounds of the localized norms at all centers. -/
theorem IsChartSlice.abs_le_of_forall (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) (hρ : 3 ≤ ρ)
    (hA : ∀ y, ∀ σ ∈ chartSpare, chartNorm (chartDisk o ρ) y (v (σ + s)) ≤ A) {x : BootPlane}
    (hx : x ∈ chartDisk o ρ) : |v s x| ≤ chartEmbed * chartSpareCount * A := by
  refine (hv.abs_le_disk hs hρ hx).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ chartEmbed_nonneg
  refine (Finset.sum_le_sum fun σ hσ ↦ hA x.2 σ hσ).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, chartSpareCount]

/-- The supremum on the factor which is bounded at all centers. -/
theorem IsChartSlice.chartNorm_mul_le (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) (hρ : 3 ≤ ρ) (hA₀ : 0 ≤ A)
    (hA : ∀ y, ∀ σ ∈ chartSpare, chartNorm (chartDisk o ρ) y (v (σ + s)) ≤ A) (hu : Continuous u)
    (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ v s x * u x) ≤
      chartMul * A * chartNorm (chartDisk o ρ) y u := by
  have hc := hv.cont s (by omega)
  have hD : chartEmbed * chartSpareCount * A ≤ chartMul * A :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hA₀
  refine chartNorm_le_mul (isChartSet_chartDisk o ρ) y (hc.mul hu) hu
    (mul_nonneg chartMul_nonneg hA₀) fun x hx ↦ ?_
  change |v s x * u x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hv.abs_le_of_forall hs hρ hA hx).trans hD) (abs_nonneg _)

private instance instOpensMeasurableOuterChartBootProduct :
    OpensMeasurableSpace (BootPlane × BootPlane) := Prod.opensMeasurableSpace

/-- The kernel comparing the localized products at two points. -/
private noncomputable def kernel (y : ℝ × ℝ) (u g : BootPlane → ℝ) (x x' : BootPlane) : ℝ :=
  bootWeight y x' * bootWeight x'.2 x * u x ^ 2 * g x' ^ 2

private theorem kernel_nonneg (y : ℝ × ℝ) (u g : BootPlane → ℝ) (x x' : BootPlane) :
    0 ≤ kernel y u g x x' :=
  mul_nonneg (mul_nonneg (mul_nonneg (bootWeight_pos _ _).le (bootWeight_pos _ _).le)
    (sq_nonneg _)) (sq_nonneg _)

private theorem kernel_continuous (y : ℝ × ℝ) (hu : Continuous u) {g : BootPlane → ℝ}
    (hg : Continuous g) : Continuous (Function.uncurry (kernel y u g)) := by
  have hw : Continuous fun z : BootPlane × BootPlane ↦ bootWeight z.2.2 z.1 := by
    unfold bootWeight bootRadius planarNormSq
    fun_prop
  exact ((((continuous_bootWeight y).comp continuous_snd).mul hw).mul
    ((hu.comp continuous_fst).pow 2)).mul ((hg.comp continuous_snd).pow 2)

private theorem kernel_section (y : ℝ × ℝ) (u : BootPlane → ℝ) {g : BootPlane → ℝ}
    (hg : Continuous g) (x : BootPlane) : Continuous (kernel y u g x) := by
  have hw : Continuous fun x' : BootPlane ↦ bootWeight x'.2 x := by
    unfold bootWeight bootRadius planarNormSq
    fun_prop
  exact (((continuous_bootWeight y).mul hw).mul continuous_const).mul (hg.pow 2)

private theorem kernel_integrable (y : ℝ × ℝ) (hu : Continuous u) {g : BootPlane → ℝ}
    (hg : Continuous g) {S : Set BootPlane} (hS : IsChartSet S) :
    Integrable (Function.uncurry (kernel y u g))
      ((bootMeasure.restrict S).prod (bootMeasure.restrict S)) := by
  obtain ⟨_, K', hK', hSK⟩ := hS
  rw [Measure.prod_restrict]
  exact ((kernel_continuous y hu hg).continuousOn.integrableOn_compact (hK'.prod hK')).mono_set
    (prod_mono hSK hSK)

private theorem double_integral_le (hu : Continuous u) {g : BootPlane → ℝ} (hg : Continuous g)
    {S : Set BootPlane} (hS : IsChartSet S) (hA : ∀ y, chartNorm S y u ≤ A) (y : ℝ × ℝ) :
    (∫ x in S, ∫ x' in S, kernel y u g x x' ∂bootMeasure ∂bootMeasure) ≤
      A ^ 2 * chartNorm S y g ^ 2 := by
  have hi := kernel_integrable y hu hg hS
  rw [integral_integral_swap hi, sq_chartNorm, ← integral_const_mul]
  refine setIntegral_mono_on hi.integral_prod_right
    (hS.integrableOn (continuous_const.mul ((continuous_bootWeight y).mul (hg.pow 2)))) hS.1
    fun x' _ ↦ ?_
  have e : (fun x ↦ kernel y u g x x') =
      fun x ↦ (bootWeight y x' * g x' ^ 2) * (bootWeight x'.2 x * u x ^ 2) := by
    funext x
    unfold kernel
    ring
  rw [e, integral_const_mul, ← sq_chartNorm, mul_comm (A ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (chartNorm_nonneg _ _ _) (hA x'.2) 2)
    (mul_nonneg (bootWeight_pos y x').le (sq_nonneg _))

private theorem kernel_lower (y : ℝ × ℝ) (u g : BootPlane → ℝ) {x x' : BootPlane}
    (hx : x'.2 ∈ chartNear x.2) :
    bootWeight y x * u x ^ 2 * g x' ^ 2 ≤ Real.exp 5 * kernel y u g x x' := by
  have k₁ : bootWeight y x ≤ Real.exp 2 * bootWeight y x' := bootWeight_near hx x.1 x'.1
  have hsymm : x.2 ∈ chartNear x'.2 := by
    have h : planarNormSq (x'.2 - x.2) ≤ 4 := hx
    have e : planarNormSq (x.2 - x'.2) = planarNormSq (x'.2 - x.2) := by
      simp only [planarNormSq, Prod.fst_sub, Prod.snd_sub]
      ring
    exact e.trans_le h
  have k₂ : 1 ≤ Real.exp 3 * bootWeight x'.2 x := one_le_bootWeight_near hsymm x.1
  have k₃ : bootWeight y x ≤ Real.exp 5 * (bootWeight y x' * bootWeight x'.2 x) := by
    have h := mul_le_mul k₁ k₂ zero_le_one
      (mul_nonneg (Real.exp_nonneg _) (bootWeight_pos y x').le)
    have e : Real.exp 5 = Real.exp 2 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
    rw [e]
    linarith only [h]
  have k₄ := mul_le_mul_of_nonneg_right k₃ (mul_nonneg (sq_nonneg (u x)) (sq_nonneg (g x')))
  unfold kernel
  linarith only [k₄]

private theorem near_integral_le (y : ℝ × ℝ) (u : BootPlane → ℝ) {g : BootPlane → ℝ}
    (hg : Continuous g) {S N : Set BootPlane} (hS : IsChartSet S) (hN : MeasurableSet N)
    (hsub : N ⊆ S) (x : BootPlane) (hnear : ∀ x' ∈ N, x'.2 ∈ chartNear x.2) :
    bootWeight y x * u x ^ 2 * (∫ x' in N, g x' ^ 2 ∂bootMeasure) ≤
      Real.exp 5 * ∫ x' in S, kernel y u g x x' ∂bootMeasure := by
  have hF : Continuous fun x' ↦ Real.exp 5 * kernel y u g x x' :=
    continuous_const.mul (kernel_section y u hg x)
  have hG : Continuous fun x' ↦ bootWeight y x * u x ^ 2 * g x' ^ 2 :=
    continuous_const.mul (hg.pow 2)
  have h₁ : (∫ x' in N, bootWeight y x * u x ^ 2 * g x' ^ 2 ∂bootMeasure) ≤
      ∫ x' in N, Real.exp 5 * kernel y u g x x' ∂bootMeasure :=
    setIntegral_mono_on ((hS.integrableOn hG).mono_set hsub) ((hS.integrableOn hF).mono_set hsub)
      hN fun x' hx' ↦ kernel_lower y u g (hnear x' hx')
  have h₂ : (∫ x' in N, Real.exp 5 * kernel y u g x x' ∂bootMeasure) ≤
      ∫ x' in S, Real.exp 5 * kernel y u g x x' ∂bootMeasure :=
    setIntegral_mono_set (hS.integrableOn hF)
      (ae_of_all _ fun x' ↦ mul_nonneg (Real.exp_nonneg _) (kernel_nonneg y u g x x'))
      (Filter.Eventually.of_forall fun x' hx' ↦ hsub hx')
  have h := h₁.trans h₂
  rw [integral_const_mul, integral_const_mul] at h
  exact h

/-- The supremum on the factor whose norm is needed at one center only. The
other factor is bounded at all centers and carries no further derivative. -/
theorem IsChartSlice.chartNorm_mul_le_spare (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) (hρ : 3 ≤ ρ) (hA₀ : 0 ≤ A) (hu : Continuous u)
    (hA : ∀ y, chartNorm (chartDisk o ρ) y u ≤ A) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ u x * v s x) ≤
      chartMul * A * ∑ σ ∈ chartSpare, chartNorm (chartDisk o ρ) y (v (σ + s)) := by
  let S := chartDisk o ρ
  have hS : IsChartSet S := isChartSet_chartDisk o ρ
  have hc {σ : Multiset ChartMixed} (hσ : σ ∈ chartSpare) : Continuous (v (σ + s)) :=
    hv.cont _ (by rw [card_add]; have := (of_mem_chartSpare hσ).2; omega)
  have hint {σ : Multiset ChartMixed} (hσ : σ ∈ chartSpare) :
      IntegrableOn (fun x ↦ ∫ x' in S, kernel y u (v (σ + s)) x x' ∂bootMeasure) S bootMeasure :=
    (kernel_integrable y hu (hc hσ) hS).integral_prod_left
  have hN (x : BootPlane) :
      MeasurableSet (univ ×ˢ ({y | bootRadius o y < ρ} ∩ chartNear x.2) : Set BootPlane) :=
    MeasurableSet.univ.prod ((isOpen_lt (continuous_bootRadius o)
      continuous_const).measurableSet.inter (isClosed_chartNear _).measurableSet)
  have key : ∀ x ∈ S, bootWeight y x * (u x * v s x) ^ 2 ≤ 1024 * Real.exp 5 *
      ∑ σ ∈ chartSpare, ∫ x' in S, kernel y u (v (σ + s)) x x' ∂bootMeasure := by
    intro x hx
    have h₁ := mul_le_mul_of_nonneg_left (hv.sq_le_disk hs hρ hx)
      (mul_nonneg (bootWeight_pos y x).le (sq_nonneg (u x)))
    have h₃ := Finset.sum_le_sum fun σ (hσ : σ ∈ chartSpare) ↦
      near_integral_le y u (hc hσ) hS (hN x) (prod_mono le_rfl inter_subset_left) x
        fun x' hx' ↦ hx'.2.2
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h₃
    calc
      _ = bootWeight y x * u x ^ 2 * v s x ^ 2 := by ring
      _ ≤ _ := h₁
      _ ≤ _ := by linarith only [h₃]
  have hsum : (∫ x in S, bootWeight y x * (u x * v s x) ^ 2 ∂bootMeasure) ≤
      ∫ x in S, 1024 * Real.exp 5 * ∑ σ ∈ chartSpare,
        ∫ x' in S, kernel y u (v (σ + s)) x x' ∂bootMeasure ∂bootMeasure := setIntegral_mono_on
    (hS.integrableOn ((continuous_bootWeight y).mul ((hu.mul (hv.cont s (by omega))).pow 2)))
    ((integrable_finsetSum _ fun σ hσ ↦ hint hσ).const_mul _) hS.1 key
  rw [integral_const_mul, integral_finsetSum _ fun σ hσ ↦ hint hσ, ← sq_chartNorm] at hsum
  have hB := Finset.sum_le_sum fun σ (hσ : σ ∈ chartSpare) ↦
    double_integral_le hu (hc hσ) hS hA y
  rw [← Finset.mul_sum] at hB
  set T := ∑ σ ∈ chartSpare, chartNorm S y (v (σ + s))
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ chartNorm_nonneg _ _ _
  have hsq : ∑ σ ∈ chartSpare, chartNorm S y (v (σ + s)) ^ 2 ≤ T ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ chartNorm_nonneg _ _ _
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg A))
  have hfin : chartNorm S y (fun x ↦ u x * v s x) ≤ √(1024 * Real.exp 5) * A * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    refine hsum.trans ((mul_le_mul_of_nonneg_left hB' (by positivity)).trans_eq (by ring))
  refine hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left ?_) hA₀) hT)
  exact mul_nonneg chartEmbed_nonneg (zero_le_one.trans one_le_chartSpareCount)

end NLW
