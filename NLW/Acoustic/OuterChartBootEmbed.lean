module

public import NLW.Acoustic.OuterChartBootNorm
public import NLW.Acoustic.OuterChartBootSplit
public import NLW.Acoustic.OuterChartBootCorner
public import Mathlib.Data.Sym.Basic

import NLW.Acoustic.OuterTorusSquareSobolev
import Mathlib.Data.Fintype.Vector
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local embedding on the chart disks

Section 4.4, after (4.26): a field is bounded pointwise by the local square integrals of its
derivatives at fixed `Θ` and `y`. The derivatives with respect to `Θ` are not replaced by the
operator `ε ∇_ω = 𝒦 + ε ∂_ω`, so no power of `ε` is lost. Four spare derivatives are used instead of
three; this changes only the count of `j`. The estimate is stated at points of the set itself; on
the open disks it is uniform at points arbitrarily close to the boundary, because a parallelogram of
fixed size with a corner at the evaluation point stays inside.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

/-- The spatial derivatives of a field at a fixed time. -/
structure IsChartSlice (K : ℕ) (v : Multiset ChartMixed → BootPlane → ℝ) : Prop where
  cont : ∀ s : Multiset ChartMixed, card s ≤ K → Continuous (v s)
  space : ∀ s : Multiset ChartMixed, card s < K → ∀ j r x,
    HasDerivAt (fun r ↦ v s (x + bootCurve j r)) (v (some j ::ₘ s) (x + bootCurve j r)) r

theorem IsChartJet.slice {ε a b : ℝ} {K : ℕ} {u : ChartJet} (hu : IsChartJet ε a b K u) {t : ℝ}
    (ht : t ∈ Ioo a b) : IsChartSlice K fun s x ↦ u s t x :=
  ⟨fun s hs ↦ continuousOn_univ.mp ((hu.cont s hs).comp
      (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩),
    fun s hs j r x ↦ hu.space s hs t ht j r x⟩

/-- The spatial words with at most four letters. -/
@[expose] def chartSpare : Finset (Multiset ChartMixed) :=
  (Finset.range 5).biUnion fun l ↦
    (Finset.univ : Finset (Sym BootLetter l)).image fun σ : Sym BootLetter l ↦ (σ : Multiset BootLetter).map some

theorem map_some_mem_chartSpare {σ : Multiset BootLetter} (h : card σ ≤ 4) :
    σ.map some ∈ chartSpare :=
  Finset.mem_biUnion.mpr ⟨card σ, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨⟨σ, rfl⟩, Finset.mem_univ _, rfl⟩⟩

theorem of_mem_chartSpare {s : Multiset ChartMixed} (h : s ∈ chartSpare) :
    chartRadial s = 0 ∧ card s ≤ 4 := by
  obtain ⟨l, hl, hs⟩ := Finset.mem_biUnion.mp h
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
  have hl' := Finset.mem_range.mp hl
  refine ⟨count_eq_zero.mpr (by simp), ?_⟩
  rw [card_map]
  exact (le_of_eq σ.2).trans (by omega)

theorem zero_mem_chartSpare : (0 : Multiset ChartMixed) ∈ chartSpare := by
  simpa using map_some_mem_chartSpare (σ := 0) (by simp)

/-- A planar set which contains a parallelogram of fixed size at every point. -/
@[expose] def HasCorners (P : Set (ℝ × ℝ)) : Prop :=
  ∀ y ∈ P, ∃ n₁ n₂ : ℝ × ℝ, |n₁.1 * n₂.2 - n₂.1 * n₁.2| = 1 ∧ (|n₁.1| ≤ 1 ∧ |n₁.2| ≤ 1) ∧
    (|n₂.1| ≤ 1 ∧ |n₂.2| ≤ 1) ∧
      ∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2), cornerMap y n₁ n₂ z ∈ P

/-- The points at slow distance at most two. -/
@[expose] def chartNear (y : ℝ × ℝ) : Set (ℝ × ℝ) := {y' | planarNormSq (y' - y) ≤ 4}

theorem isClosed_chartNear (y : ℝ × ℝ) : IsClosed (chartNear y) := by
  refine isClosed_le ?_ continuous_const
  unfold planarNormSq
  fun_prop

private theorem corner_near {y n₁ n₂ z : ℝ × ℝ} (h₁ : |n₁.1| ≤ 1 ∧ |n₁.2| ≤ 1)
    (h₂ : |n₂.1| ≤ 1 ∧ |n₂.2| ≤ 1) (hz : z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) :
    cornerMap y n₁ n₂ z ∈ chartNear y := by
  have hc {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) : (z.1 * p + z.2 * q) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    have a₁ : |z.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hz.1.1], hz.1.2⟩
    have a₂ : |z.2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hz.2.1], hz.2.2⟩
    have m₁ := mul_le_mul a₁ hp (abs_nonneg p) (by norm_num)
    have m₂ := mul_le_mul a₂ hq (abs_nonneg q) (by norm_num)
    rw [← abs_mul] at m₁ m₂
    exact (abs_add_le _ _).trans (by linarith only [m₁, m₂])
  change planarNormSq (cornerMap y n₁ n₂ z - y) ≤ 4
  have e : cornerMap y n₁ n₂ z - y = (z.1 * n₁.1 + z.2 * n₂.1, z.1 * n₁.2 + z.2 * n₂.2) := by
    unfold cornerMap
    ext <;> simp <;> ring
  rw [e, planarNormSq]
  linarith only [hc h₁.1 h₂.1, hc h₁.2 h₂.2]

variable {K : ℕ} {v : Multiset ChartMixed → BootPlane → ℝ}

private theorem slice_torus (hv : IsChartSlice K v) {s : Multiset ChartMixed} (hs : card s + 2 ≤ K)
    (θ : OuterTorus) (y : ℝ × ℝ) :
    v s (θ, y) ^ 2 ≤ 4 * ((∫ θ', v s (θ', y) ^ 2 ∂outerTorusMeasure) +
      (∫ θ', v (some (Sum.inl 0) ::ₘ s) (θ', y) ^ 2 ∂outerTorusMeasure) +
      (∫ θ', v (some (Sum.inl 1) ::ₘ s) (θ', y) ^ 2 ∂outerTorusMeasure) +
      ∫ θ', v (some (Sum.inl 0) ::ₘ some (Sum.inl 1) ::ₘ s) (θ', y) ^ 2 ∂outerTorusMeasure) := by
  have hc {s' : Multiset ChartMixed} (h : card s' ≤ K) : Continuous fun θ' ↦ v s' (θ', y) :=
    (hv.cont s' h).comp (continuous_id.prodMk continuous_const)
  have d₀ {s' : Multiset ChartMixed} (h : card s' < K) (p q : ℝ) :
      HasDerivAt (fun r : ℝ ↦ v s' (((r : UnitAddCircle), (q : UnitAddCircle)), y))
        (v (some (Sum.inl 0) ::ₘ s') (((p : UnitAddCircle), (q : UnitAddCircle)), y)) p := by
    simpa [bootCurve] using hv.space s' h (Sum.inl 0) p ((0, (q : UnitAddCircle)), y)
  have d₁ {s' : Multiset ChartMixed} (h : card s' < K) (p q : ℝ) :
      HasDerivAt (fun r : ℝ ↦ v s' (((p : UnitAddCircle), (r : UnitAddCircle)), y))
        (v (some (Sum.inl 1) ::ₘ s') (((p : UnitAddCircle), (q : UnitAddCircle)), y)) q := by
    simpa [bootCurve] using hv.space s' h (Sum.inl 1) q (((p : UnitAddCircle), 0), y)
  have k₁ : card (some (Sum.inl 1 : BootLetter) ::ₘ s) < K := by rw [card_cons]; omega
  have k₀ : card (some (Sum.inl 0 : BootLetter) ::ₘ s) ≤ K := by rw [card_cons]; omega
  have k₂ : card (some (Sum.inl 0 : BootLetter) ::ₘ some (Sum.inl 1 : BootLetter) ::ₘ s) ≤ K := by
    rw [card_cons, card_cons]; omega
  have h := norm_le_outer_torus_square_sobolev (hc (by omega : card s ≤ K)) (hc k₀) (hc k₁.le)
    (hc k₂) (d₀ (by omega)) (d₁ (by omega)) (d₀ k₁) θ
  have hl {s' : Multiset ChartMixed} (h : card s' ≤ K) :
      lpNorm (fun θ' ↦ v s' (θ', y)) 2 outerTorusMeasure ^ 2 =
        ∫ θ', v s' (θ', y) ^ 2 ∂outerTorusMeasure := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hc h).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
      Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← hl (by omega), ← hl k₀, ← hl k₁.le, ← hl k₂]
  rw [Real.norm_eq_abs] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  refine h'.trans ?_
  set p := lpNorm (fun θ' ↦ v s (θ', y)) 2 outerTorusMeasure
  set q := lpNorm (fun θ' ↦ v (some (Sum.inl 0) ::ₘ s) (θ', y)) 2 outerTorusMeasure
  set r := lpNorm (fun θ' ↦ v (some (Sum.inl 1) ::ₘ s) (θ', y)) 2 outerTorusMeasure
  set w := lpNorm (fun θ' ↦ v (some (Sum.inl 0) ::ₘ some (Sum.inl 1) ::ₘ s) (θ', y)) 2
    outerTorusMeasure
  have i₁ := two_mul_le_add_sq (p + q) (r + w)
  have i₂ := two_mul_le_add_sq p q
  have i₃ := two_mul_le_add_sq r w
  linarith only [i₁, i₂, i₃]

private theorem chartSet_prod {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hb : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ P ⊆ K) : IsChartSet (univ ×ˢ P) := by
  obtain ⟨K, hK, hPK⟩ := hb
  exact ⟨MeasurableSet.univ.prod hP, univ ×ˢ K, isCompact_univ.prod hK, prod_mono le_rfl hPK⟩

/-- The slow integral of one derivative on a torus slice is bounded by the
square integrals of all derivatives with at most four further letters. -/
private theorem slice_slow (hv : IsChartSlice K v) {s c : Multiset ChartMixed}
    (hc : ∃ σ : Multiset BootLetter, c = σ.map some ∧ card σ ≤ 2)
    (hs : card s + 4 ≤ K) (θ : OuterTorus) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hb : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ P ⊆ K) :
    (∫ y in P, v (c + s) (θ, y) ^ 2) ≤
      16 * ∑ σ ∈ chartSpare, ∫ x in univ ×ˢ P, v (σ + s) x ^ 2 ∂bootMeasure := by
  obtain ⟨σ, rfl, hσ⟩ := hc
  have hS := chartSet_prod hP hb
  let T := ∑ σ ∈ chartSpare, ∫ x in univ ×ˢ P, v (σ + s) x ^ 2 ∂bootMeasure
  have hcont {τ : Multiset BootLetter} (hτ : card τ ≤ 4) : Continuous (v (τ.map some + s)) :=
    hv.cont _ (by rw [card_add, card_map]; omega)
  have hfub {τ : Multiset BootLetter} (hτ : card τ ≤ 4) :
      IntegrableOn (fun y ↦ ∫ θ', v (τ.map some + s) (θ', y) ^ 2 ∂outerTorusMeasure) P ∧
      (∫ y in P, ∫ θ', v (τ.map some + s) (θ', y) ^ 2 ∂outerTorusMeasure) ≤ T := by
    have hi := hS.integrableOn ((hcont hτ).pow 2)
    have hi' := hi
    unfold IntegrableOn bootMeasure at hi'
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hi'
    refine ⟨hi'.integral_prod_right, ?_⟩
    have e := integral_prod_symm _ hi'
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun σ ↦ ∫ x in univ ×ˢ P, v (σ + s) x ^ 2 ∂bootMeasure)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (map_some_mem_chartSpare hτ))
    unfold bootMeasure
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact e.symm
  have key (y : ℝ × ℝ) := slice_torus hv (s := σ.map some + s)
    (by rw [card_add, card_map]; omega) θ y
  have h₀ := hfub (τ := σ) (by omega)
  have h₁ := hfub (τ := Sum.inl 0 ::ₘ σ) (by rw [card_cons]; omega)
  have h₂ := hfub (τ := Sum.inl 1 ::ₘ σ) (by rw [card_cons]; omega)
  have h₃ := hfub (τ := Sum.inl 0 ::ₘ Sum.inl 1 ::ₘ σ) (by rw [card_cons, card_cons]; omega)
  simp only [map_cons, cons_add] at h₁ h₂ h₃
  have hint : IntegrableOn (fun y ↦ v (σ.map some + s) (θ, y) ^ 2) P := by
    obtain ⟨K', hK', hPK⟩ := hb
    exact (((hcont (by omega)).comp
      (continuous_const.prodMk continuous_id)).pow 2).continuousOn.integrableOn_compact hK'
        |>.mono_set hPK
  have i₁ := h₀.1.fun_add h₁.1
  have i₂ := i₁.fun_add h₂.1
  have hle := setIntegral_mono_on hint ((i₂.fun_add h₃.1).const_mul 4) hP fun y _ ↦ key y
  rw [integral_const_mul, integral_add i₂ h₃.1, integral_add i₁ h₂.1,
    integral_add h₀.1 h₁.1] at hle
  change _ ≤ 16 * T
  linarith only [hle, h₀.2, h₁.2, h₂.2, h₃.2]

/-- Section 4.4, local embedding: at every point of a set with corners the square of a field is at
most a numerical multiple of the local square integrals of its derivatives with up to four further
spatial letters. -/
theorem IsChartSlice.sq_le_local (hv : IsChartSlice K v) {s : Multiset ChartMixed}
    (hs : card s + 4 ≤ K) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hb : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ P ⊆ K) (hcor : HasCorners P) {x : BootPlane}
    (hx : x.2 ∈ P) :
    v s x ^ 2 ≤ 1024 * ∑ σ ∈ chartSpare,
      ∫ x' in univ ×ˢ (P ∩ chartNear x.2), v (σ + s) x' ^ 2 ∂bootMeasure := by
  obtain ⟨θ, y⟩ := x
  obtain ⟨n₁, n₂, hdet, h₁, h₂, hsub⟩ := hcor y hx
  let P' := P ∩ chartNear y
  have hP' : MeasurableSet P' := hP.inter (isClosed_chartNear y).measurableSet
  have hb' : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ P' ⊆ K := by
    obtain ⟨K', hK', hPK⟩ := hb
    exact ⟨K', hK', inter_subset_left.trans hPK⟩
  have hc {c : Multiset ChartMixed} (h : card c ≤ K) : Continuous fun y ↦ v c (θ, y) :=
    (hv.cont c h).comp (continuous_const.prodMk continuous_id)
  have e₀ {c : Multiset ChartMixed} (h : card c < K) (z : ℝ × ℝ) :
      HasDerivAt (fun r ↦ v c (θ, (r, z.2))) (v (some (Sum.inr 0) ::ₘ c) (θ, z)) z.1 := by
    simpa [bootCurve] using hv.space c h (Sum.inr 0) z.1 (θ, (0, z.2))
  have e₁ {c : Multiset ChartMixed} (h : card c < K) (z : ℝ × ℝ) :
      HasDerivAt (fun r ↦ v c (θ, (z.1, r))) (v (some (Sum.inr 1) ::ₘ c) (θ, z)) z.2 := by
    simpa [bootCurve] using hv.space c h (Sum.inr 1) z.2 (θ, (z.1, 0))
  have k₁ (i : Fin 2) : card (some (Sum.inr i : BootLetter) ::ₘ s) < K := by
    rw [card_cons]; omega
  have k₂ (i k : Fin 2) :
      card (some (Sum.inr i : BootLetter) ::ₘ some (Sum.inr k : BootLetter) ::ₘ s) ≤ K := by
    rw [card_cons, card_cons]; omega
  have hint {c : Multiset ChartMixed} (h : card c ≤ K) :
      IntegrableOn (fun y ↦ v c (θ, y) ^ 2) P' := by
    obtain ⟨K', hK', hPK⟩ := hb'
    exact (((hc h).pow 2).continuousOn.integrableOn_compact hK').mono_set hPK
  have hslow {c : Multiset ChartMixed} (h : ∃ σ : Multiset BootLetter, c = σ.map some ∧ card σ ≤ 2) :=
    slice_slow hv h hs θ hP' hb'
  have h := sq_le_corner hdet h₁ h₂ hP' (fun z hz ↦ ⟨hsub z hz, corner_near h₁ h₂ hz⟩)
    (g := fun y ↦ v s (θ, y)) (d := fun i y ↦ v (some (Sum.inr i) ::ₘ s) (θ, y))
    (e := fun i k y ↦ v (some (Sum.inr i) ::ₘ some (Sum.inr k) ::ₘ s) (θ, y))
    (hc (by omega)) (fun i ↦ hc (k₁ i).le) (fun i k ↦ hc (k₂ i k))
    (e₀ (by omega)) (e₁ (by omega)) (fun i ↦ e₀ (k₁ i)) (fun i ↦ e₁ (k₁ i))
    (hint (by omega)) (fun i ↦ hint (k₁ i).le) (fun i k ↦ hint (k₂ i k))
    (A := 16 * ∑ σ ∈ chartSpare, ∫ x' in univ ×ˢ P', v (σ + s) x' ^ 2 ∂bootMeasure)
    (by simpa using hslow (c := 0) ⟨0, by simp, by simp⟩)
    (fun i ↦ by simpa using hslow (c := {some (Sum.inr i)}) ⟨{Sum.inr i}, by simp, by simp⟩)
    (fun i k ↦ by
      simpa using hslow (c := some (Sum.inr i) ::ₘ {some (Sum.inr k)})
        ⟨Sum.inr i ::ₘ {Sum.inr k}, by simp, by simp⟩)
  exact h.trans_eq (by ring)

end NLW
