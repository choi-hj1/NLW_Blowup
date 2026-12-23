module

public import NLW.Scalar.LevelGapFreeInsertion
public import NLW.Acoustic.GraphLevelPotentialBounds

import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Acoustic.GraphTrialAllMetricJets
import all NLW.Acoustic.GraphLevelPotentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform symbol moments of the realized graph coefficients -/

public section

noncomputable section

open Function Filter Metric Set MeasureTheory
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))

private theorem graphAdjointTimeJet_eq_iteratedDeriv_slice
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : ℝ) (x : Space) :
    graphAdjointTimeJet m f (a, x) = iteratedDeriv m (fun t ↦ f (t, x)) a := by
  have hsm (m : ℕ) : ContDiff ℝ ∞ (graphAdjointTimeJet m f) := by
    induction m with
    | zero => exact hf
    | succ m hm => exact (hm.fderiv_right (by simp)).clm_apply contDiff_const
  induction m generalizing a with
  | zero => rfl
  | succ m hm =>
    have ht := ((hsm m).differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a x))
    change HasDerivAt (fun t ↦ graphAdjointTimeJet m f (t, x))
      (fderiv ℝ (graphAdjointTimeJet m f) (a, x) (1, 0)) a at ht
    rw [graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisDirection_zero,
      iteratedDeriv_succ, ← funext hm, ht.deriv]

private theorem iteratedDeriv_uniform_gap_comp_left
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : ℝ) :
    iteratedDeriv m (L ∘ f) a = L (iteratedDeriv m f a) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by simp : (m : ℕ∞ω) ≤ ∞)]
  rfl

private theorem norm_iteratedFDeriv_uniform_gap_pi_le
    {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ι → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖iteratedFDeriv ℝ n (fun y ↦ f y i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v ↦ ?_
  have hv : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC hv)).2
  intro i
  let P : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have he : (iteratedFDeriv ℝ n f x v) i = iteratedFDeriv ℝ n (fun y ↦ f y i) x v := by
    change P (iteratedFDeriv ℝ n f x v) = _
    rw [show (fun y ↦ f y i) = P ∘ f from rfl,
      P.iteratedFDeriv_comp_left hf.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)]
    rfl
  rw [he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h i) hv)

/-- Componentwise graph metric bounds give the joint spatial budget of
the three time jets of the actual Euclidean metric map. A single
finite budget can be used for all orders up to the requested reserve. -/
theorem exists_level_gap_metric_time_jet_budget
    {s₀ : ℝ} {ρ : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {N : WithTop ℕ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hρ : ∀ a > s₀, 0 ≤ ρ a)
    (h : ∀ (m : Fin 3) i j, GraphAdjointGlobalJets s₀ ρ N (graphAdjointTimeJet m (g i j))) :
    ∃ D : ℕ → ℝ, (∀ n, 1 ≤ D n) ∧
      ∀ (n : ℕ) a, (n : WithTop ℕ) ≤ N → a > s₀ →
      let jet := fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet ∧ ∀ k : ℕ, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ D n ^ k * D n * ρ a ^ k := by
  classical
  let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  choose C hC hbound using fun m i j ↦ (h m i j).bounds
  let D₀ (k : ℕ) : ℝ := ∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, C m i j k
  let D (n : ℕ) : ℝ := 1 + ‖L‖ * ∑ k ∈ Finset.range (n + 1), D₀ k
  have hD₀ (k : ℕ) : 0 ≤ D₀ k :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC m i j k
  have hD (n : ℕ) : 1 ≤ D n :=
    le_add_of_nonneg_right (mul_nonneg (norm_nonneg L) (Finset.sum_nonneg fun k _ ↦ hD₀ k))
  have hC₀ (m i j : Fin 3) (k : ℕ) : C m i j k ≤ D₀ k := by
    refine (Finset.single_le_sum (fun j _ ↦ hC m i j k) (Finset.mem_univ j)).trans ?_
    refine (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC m i j k)
      (Finset.mem_univ i)).trans ?_
    exact Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hC m i j k) (Finset.mem_univ m)
  refine ⟨D, hD, ?_⟩
  intro n a hn ha jet
  let F (m : Fin 3) (x : Space) (i j : Fin 3) := graphAdjointTimeJet m (g i j) (a, x)
  have hFs (m : Fin 3) : ContDiff ℝ ∞ (F m) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ (h m i j).smooth a ha
  have he (m : Fin 3) : (fun x ↦ jet x m) = L ∘ F m := by
    funext x
    let G (t : ℝ) (i j : Fin 3) := g i j (t, x)
    have hGs : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      (hg i j).comp (contDiff_id.prodMk contDiff_const)
    change iteratedDeriv (m : ℕ) (L ∘ G) a = L (F m x)
    rw [iteratedDeriv_uniform_gap_comp_left L hGs]
    congr 1
    funext i j
    let P : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)
    change P (iteratedDeriv (m : ℕ) G a) = graphAdjointTimeJet m (g i j) (a, x)
    rw [← iteratedDeriv_uniform_gap_comp_left P hGs]
    exact (graphAdjointTimeJet_eq_iteratedDeriv_slice (hg i j) m a x).symm
  have hj : ContDiff ℝ ∞ jet := contDiff_pi.mpr fun m ↦ (he m).symm ▸ L.contDiff.comp (hFs m)
  refine ⟨hj, fun k hk x ↦ ?_⟩
  have hkp : (k : WithTop ℕ) ≤ N := (WithTop.coe_le_coe.mpr hk).trans hn
  have hloc : 0 ≤ D₀ k * ρ a ^ k := mul_nonneg (hD₀ k) (pow_nonneg (hρ a ha) _)
  have hFk (m : Fin 3) : ‖iteratedFDeriv ℝ k (F m) x‖ ≤ D₀ k * ρ a ^ k :=
    norm_iteratedFDeriv_uniform_gap_pi_le (hFs m) k x hloc fun i ↦
      norm_iteratedFDeriv_uniform_gap_pi_le ((contDiff_pi.mp (hFs m)) i) k x hloc fun j ↦
        (hbound m i j k hkp a ha x).trans
          (mul_le_mul_of_nonneg_right (hC₀ m i j k) (pow_nonneg (hρ a ha) _))
  have hjetb : ‖iteratedFDeriv ℝ k jet x‖ ≤ ‖L‖ * (D₀ k * ρ a ^ k) := by
    refine norm_iteratedFDeriv_uniform_gap_pi_le hj k x (mul_nonneg (norm_nonneg L) hloc) fun m ↦ ?_
    rw [he m]
    exact (L.norm_iteratedFDeriv_comp_left (hFs m).contDiffAt (by simp : (k : ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (hFk m) (norm_nonneg L))
  refine hjetb.trans ?_
  have hDk : ‖L‖ * D₀ k ≤ D n := by
    refine (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hD₀ j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (norm_nonneg L)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hDk.trans (le_mul_of_one_le_left
    ((zero_le_one.trans (hD n))) (one_le_pow₀ (hD n)))) (pow_nonneg (hρ a ha) _)


/-- A single positive-decay envelope can use ten uniform spatial orders
for the fifth moment and a separate finite derivative budget for all
higher moments. The high factor is the exact half-scale loss for the
polynomial test `(1 + ‖z‖)^(2m+5)`. -/
theorem exists_level_gap_shift_envelope_low_high
    {ι : Type*} {K : Set Space} (hK : IsCompact K)
    {H L D : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ)
    {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ}
    (hf : ∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ))
    (hs : ∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ K)
    (hlow : ∀ i j, j ≤ 10 → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L)
    (hhigh : ∀ i j, j ≤ 2 * (m + 5) → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ D * H⁻¹ ^ (m + 5))
    (helow : ∀ i ξ, ‖e i ξ‖ ≤ L) (hehigh : ∀ i ξ, ‖e i ξ‖ ≤ D * H⁻¹ ^ (m + 5)) :
    let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
    let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 K * L * I + L
    let C₁ := (2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) K * D) * I + D
    ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ i z ξ, ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z) ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ C₀ ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ C₁ * H⁻¹ ^ (m + 5) := by
  intro I C₀ C₁
  let E₀ := levelGapShiftEnvelope 5 K L L
  let E₁ := levelGapShiftEnvelope (m + 5) K (D * H⁻¹ ^ (m + 5)) (D * H⁻¹ ^ (m + 5))
  let A (z : Space) := min (E₀ z) (E₁ z)
  have hD₁ : 0 ≤ D * H⁻¹ ^ (m + 5) := mul_nonneg hD (pow_nonneg (inv_nonneg.mpr hH.le) _)
  have hAm : Measurable A :=
    (measurable_levelGapShiftEnvelope _ _ _ _).min (measurable_levelGapShiftEnvelope _ _ _ _)
  have hA (z : Space) : 0 ≤ A z :=
    le_min (levelGapShiftEnvelope_nonneg _ _ hL hL z) (levelGapShiftEnvelope_nonneg _ _ hD₁ hD₁ z)
  have hbound (i z ξ) : ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z := by
    apply le_min
    · exact norm_levelGapShiftAmplitude_le hK (fun ξ ↦ (hf i ξ).of_le (by simp))
        (hs i) (hlow i) (helow i) z ξ
    · exact norm_levelGapShiftAmplitude_le hK (fun ξ ↦ (hf i ξ).of_le
        (show ((2 * (m + 5) : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top))
        (hs i) (hhigh i) (hehigh i) z ξ
  have h₀ := levelGapShiftEnvelope_moment (n := 5) (d := 5) (K := K) (by decide) hL hL
  have h₁ := levelGapShiftEnvelope_moment (n := m + 5) (d := 2 * m + 5) (K := K)
    (by omega) hD₁ hD₁
  have hmono {E : Space → ℝ} (d : ℕ) (hE : ∀ z, A z ≤ E z)
      (hEi : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ d) Σ) :
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ d ∂Σ) ≤ ∫ z, E z * (1 + ‖z‖) ^ d ∂Σ := by
    have hle (z : Space) := mul_le_mul_of_nonneg_right (hE z) (by positivity : 0 ≤ (1 + ‖z‖) ^ d)
    have hm : Measurable (fun z ↦ A z * (1 + ‖z‖) ^ d) :=
      hAm.mul ((measurable_const.add continuous_norm.measurable).pow_const d)
    have hi := hEi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hA z) (by positivity))]
      exact hle z)
    exact ⟨hi, integral_mono hi hEi hle⟩
  obtain ⟨hAi₀, hA₀⟩ := hmono 5 (fun z ↦ min_le_left (E₀ z) (E₁ z)) h₀.1
  obtain ⟨hAi₁, hA₁⟩ := hmono (2 * m + 5) (fun z ↦ min_le_right (E₀ z) (E₁ z)) h₁.1
  refine ⟨A, hAm, hA, hbound, hAi₀, hA₀.trans h₀.2, hAi₁, hA₁.trans (h₁.2.trans_eq ?_)⟩
  dsimp only [C₁, I]
  ring


private theorem level_cutoff_covector_jet_eq_exterior_anchor
    {K : Set Space} (hK : IsClosed K) {x₀ : Space} (hx₀ : x₀ ∉ K)
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hext : ∀ x ξ, x ∉ K → f (x, ξ) = f (x₀, ξ))
    (vs : List Space) (x ξ : Space) (hx : x ∉ K) :
    levelCutoffCovectorJet vs f (x, ξ) = levelCutoffCovectorJet vs f (x₀, ξ) := by
  let e := fun q : Space × Space ↦ f (x₀, q.2)
  have he : ContDiff ℝ ∞ e := hf.comp (contDiff_const.prodMk contDiff_snd)
  let T : Space × Space → Space × Space := fun q ↦ (x₀ - x, 0) + q
  have ht (q : Space × Space) : HasFDerivAt T (ContinuousLinearMap.id ℝ _) q :=
    (hasFDerivAt_id q).const_add (x₀ - x, 0)
  have hshift (us : List Space) : levelCutoffCovectorJet us e ∘ T = levelCutoffCovectorJet us e := by
    induction us with
    | nil => funext q; simp only [T, e, Function.comp_apply, Prod.snd_add, zero_add,
        levelCutoffCovectorJet]
    | cons v us ih =>
      funext q
      have hD := (smooth_levelCutoffCovectorJet he us).differentiable (by simp) (T q)
      have hd := (hD.hasFDerivAt.comp q (ht q)).fderiv
      rw [ih] at hd
      exact congrArg (fun L : (Space × Space) →L[ℝ] ℝ ↦ L (0, v)) hd.symm
  have heq := congrFun (hshift vs) (x, ξ)
  have ht₀ : T (x, ξ) = (x₀, ξ) := by simp only [T, Prod.mk_add_mk, sub_add_cancel, zero_add]
  exact (levelCutoffCovectorJet_eq_off hK (fun q hq ↦ hext q.1 q.2 hq) vs (x, ξ) hx).trans
    ((show levelCutoffCovectorJet vs e (x₀, ξ) = levelCutoffCovectorJet vs e (x, ξ) by
        simpa only [Function.comp_apply, ht₀] using heq).symm.trans
      (levelCutoffCovectorJet_eq_off hK (fun q hq ↦ hext q.1 q.2 hq) vs (x₀, ξ) hx₀).symm)

private theorem exists_scheduled_gap_covector_slice_bounds
    {s₀ h δ c lo hi : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (j : Fin 3) (k m : ℕ) (hk : k ≤ 89) :
    ∃ C₀ C₁ : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C₁ n) ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
        (levelCutoffCovectorJet vs (fun z ↦ p ((a, z.1), H⁻¹ • z.2)) (x, ξ) : ℂ)
      (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) → ∀ (n : ℕ), n ≤ 10 →
        ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ) x‖ ≤ C₀ n) ∧
      (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) → ∀ (n : ℕ), n ≤ 2 * (m + 5) →
        ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ) x‖ ≤ C₁ n / Real.sqrt H ^ n) := by
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  obtain ⟨D₀, hD₀, hlowJet⟩ := exists_level_gap_metric_time_jet_budget hg
    (fun _ _ ↦ zero_le_one) hlow
  obtain ⟨D₁, hD₁, hhighJet⟩ := exists_level_gap_metric_time_jet_budget hg
    (fun a _ ↦ Real.rpow_nonneg (hHp a).le _) hhigh
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hrad : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  let N := 2 * (m + 5)
  choose C₀ hC₀ h₀ using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad (hD₀ (10 + k)) δ n k j
  choose C₁ hC₁ h₁ using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad (hD₁ (N + k)) δ n k j
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro a ha _ p f
  have htime (x : Space) : ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x) := by
    let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    change ContDiff ℝ 2 (L ∘ fun t ↦ fun i j ↦ g i j (t, x))
    exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      ((hg i j).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨hjet, hjetl⟩ := hlowJet (10 + k) a (by exact_mod_cast (show 10 + k ≤ 99 by omega)) ha
  obtain ⟨_, hjeth⟩ := hhighJet (N + k) a le_top ha
  constructor
  · intro vs hvk hv n hn x ξ
    let jet := fun (y : Space) (i : Fin 3) ↦
      iteratedDeriv (i : ℕ) (fun t ↦ levelScheduleMetric g t y) a
    have hb (d : ℕ) (hd : d ≤ n + k) (y : Space) :
        ‖iteratedFDeriv ℝ d jet y‖ ≤ D₀ (10 + k) ^ d * D₀ (10 + k) / (1 : ℝ) ^ d := by
      simpa only [one_pow, div_one, mul_one] using hjetl d (hd.trans (Nat.add_le_add_right hn k)) y
    simpa only [one_pow, div_one] using h₀ n g h a 1 hh one_pos hg htime (hell a ha) hjet
      hb vs hvk hv x ξ
  · intro vs hvk hv n hn x ξ
    apply h₁ n g h a (Real.sqrt (H a)) hh (Real.sqrt_pos.mpr (hHp a)) hg htime (hell a ha) hjet
    · intro i hi y
      have hb := hjeth i (hi.trans (Nat.add_le_add_right hn k)) y
      rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (hHp a).le,
        ← Real.sqrt_eq_rpow, inv_pow, ← div_eq_mul_inv] at hb
      exact hb
    · exact hvk
    · exact hv

private theorem exists_uniform_gap_spatial_slice_moments
    {s₀ : ℝ} {H : ℝ → ℝ} (hHp : ∀ a, 0 < H a) (hH : ∀ a > s₀, H a ≤ 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space) {ι : Type*}
    (m : ℕ) {C₀ C₁ : ℕ → ℝ} (hC₀ : ∀ n, 0 ≤ C₀ n) (hC₁ : ∀ n, 0 ≤ C₁ n)
    (F : ℝ → ι → Space → Space → ℂ)
    (hsmooth : ∀ a > s₀, ∀ i ξ, ContDiff ℝ ∞ (fun x ↦ F a i x ξ))
    (hsupp : ∀ a > s₀, ∀ i ξ, tsupport (fun x ↦ F a i x ξ - F a i x₀ ξ) ⊆ S)
    (hloF' : ∀ a > s₀, ∀ i n, n ≤ 10 → ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ C₀ n)
    (hhiF' : ∀ a > s₀, ∀ i n, n ≤ 2 * (m + 5) → ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ C₁ n / Real.sqrt (H a) ^ n) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > s₀,
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ i z ξ, ‖levelGapShiftAmplitude (F a i) (F a i x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * (H a)⁻¹ ^ (m + 5) := by
  let N := 2 * (m + 5)
  let L₀ : ℝ := 2 * ∑ n ∈ Finset.range 11, C₀ n
  let L₁ : ℝ := 2 * ∑ n ∈ Finset.range (N + 1), C₁ n
  have hsum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {l n : ℕ} (hn : n ≤ l) :
      f n + f 0 ≤ 2 * ∑ d ∈ Finset.range (l + 1), f d := by
    rw [two_mul]
    exact add_le_add (Finset.single_le_sum (fun d _ ↦ hf d) (Finset.mem_range.mpr (by omega)))
      (Finset.single_le_sum (fun d _ ↦ hf d) (Finset.mem_range.mpr (by omega)))
  have hL₀ : 0 ≤ L₀ := mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ hC₀ i)
  have hL₁ : 0 ≤ L₁ := mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ hC₁ i)
  let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let B₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 S * L₀ * I + L₀
  let B₁ := 2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * L₁ * I + L₁
  have hB₀ : 0 ≤ B₀ := by unfold B₀ compactFourierDecayConstant; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁ compactFourierDecayConstant; positivity
  refine ⟨B₀, B₁, hB₀, hB₁, fun a ha ↦ ?_⟩
  let f := F a
  let e (i : ι) (ξ : Space) := f i x₀ ξ
  have hF := hsmooth a ha
  have hSdir := hsupp a ha
  have hloF := hloF' a ha
  have hhiF := hhiF' a ha
  have hel (vs : ι) (ξ : Space) : ‖e vs ξ‖ ≤ C₀ 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hloF vs 0 (by decide) x₀ ξ
  have heh (vs : ι) (ξ : Space) : ‖e vs ξ‖ ≤ C₁ 0 := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using hhiF vs 0 (Nat.zero_le _) x₀ ξ
  have hsqrt (n : ℕ) (hn : n ≤ N) : 1 / Real.sqrt (H a) ^ n ≤ (H a)⁻¹ ^ (m + 5) := by
    have hs : 0 < Real.sqrt (H a) := Real.sqrt_pos.mpr (hHp a)
    have hs₁ : Real.sqrt (H a) ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH a ha⟩
    rw [inv_pow, one_div]
    apply inv_anti₀ (pow_pos (hHp a) _)
    calc
      H a ^ (m + 5) = Real.sqrt (H a) ^ N := by
        simp only [N, pow_mul, Real.sq_sqrt (hHp a).le]
      _ ≤ Real.sqrt (H a) ^ n := pow_le_pow_of_le_one hs.le hs₁ hn
  have hinv : 1 ≤ (H a)⁻¹ ^ (m + 5) := by
    simpa only [pow_zero, div_one] using hsqrt 0 (Nat.zero_le _)
  have hdiff (vs : ι) (ξ : Space) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ - e vs ξ) x‖ ≤
        ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ) x‖ + ‖e vs ξ‖ := by
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using norm_sub_le (f vs x ξ) (e vs ξ)
    | succ n =>
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have hsub₀ (i : ι) (n : ℕ) (hn : n ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f i y ξ - e i ξ) x‖ ≤ L₀ :=
    (hdiff i ξ n x).trans ((add_le_add (hloF i n hn x ξ) (hel i ξ)).trans (hsum C₀ hC₀ hn))
  have hsub₁ (i : ι) (n : ℕ) (hn : n ≤ N) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f i y ξ - e i ξ) x‖ ≤ L₁ * (H a)⁻¹ ^ (m + 5) := by
    calc
      _ ≤ C₁ n / Real.sqrt (H a) ^ n + C₁ 0 :=
        (hdiff i ξ n x).trans (add_le_add (hhiF i n hn x ξ) (heh i ξ))
      _ ≤ C₁ n * (H a)⁻¹ ^ (m + 5) + C₁ 0 * (H a)⁻¹ ^ (m + 5) := by
        apply add_le_add _ (le_mul_of_one_le_right (hC₁ 0) hinv)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hsqrt n hn) (hC₁ n)
      _ ≤ L₁ * (H a)⁻¹ ^ (m + 5) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hsum C₁ hC₁ hn) (pow_nonneg (inv_nonneg.mpr (hHp a).le) _)
  have he₀ (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ L₀ :=
    (hel i ξ).trans ((le_add_of_nonneg_right (hC₀ 0)).trans (hsum C₀ hC₀ (by decide)))
  have he₁ (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ L₁ * (H a)⁻¹ ^ (m + 5) := by
    calc
      _ ≤ C₁ 0 := heh i ξ
      _ ≤ C₁ 0 * (H a)⁻¹ ^ (m + 5) := le_mul_of_one_le_right (hC₁ 0) hinv
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (hC₁ 0)).trans (hsum C₁ hC₁ (Nat.zero_le _)))
        (pow_nonneg (inv_nonneg.mpr (hHp a).le) _)
  exact exists_level_gap_shift_envelope_low_high hS (hHp a) hL₀ hL₁ m
    (fun i ξ ↦ (hF i ξ).sub contDiff_const) hSdir hsub₀ hsub₁ he₀ he₁

/-- The actual metric-complement time jets and their scaled covector
derivatives have simultaneous uniform fifth moments and higher
polynomial moments on the graph tail. The same envelope controls all
unit directions at the fixed derivative order. -/
theorem exists_scheduled_gap_cutoff_covector_moments
    {s₀ h δ c lo hi : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (j : Fin 3) (k m : ℕ) (hk : k ≤ 89) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
        (levelCutoffCovectorJet vs (fun z ↦ p ((a, z.1), H⁻¹ • z.2)) (x, ξ) : ℂ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
          ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  obtain ⟨C₀, C₁, hC₀, hC₁, hSlice⟩ :=
    exists_scheduled_gap_covector_slice_bounds hh hc hlo hhi hg hell hlow hhigh j k m hk
  let Sdir := {vs : List Space | vs.length = k ∧ ∀ v ∈ vs, ‖v‖ ≤ 1}
  let p := levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
  let f (a : ℝ) (z : Space × Space) := p ((a, z.1), (H a)⁻¹ • z.2)
  let F (a : ℝ) (vs : Sdir) (x ξ : Space) : ℂ := levelCutoffCovectorJet vs (f a) (x, ξ)
  have hf (a : ℝ) : ContDiff ℝ ∞ (f a) :=
    (contDiff_levelPhysicalTimeJet
      (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  have hfe (a : ℝ) (x ξ : Space) (hx : x ∉ S) : f a (x, ξ) = f a (x₀, ξ) := by
    dsimp only [f, p]
    simp only [levelPhysicalTimeJet_eq_iteratedDeriv]
    congr 1
    funext t
    simp only [physicalLevelMetricComplement, hext t x hx, hext t x₀ hx₀]
  have hF (a : ℝ) (vs : Sdir) (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ F a vs x ξ) :=
    Complex.ofRealCLM.contDiff.comp ((smooth_levelCutoffCovectorJet (hf a) vs).comp
      (contDiff_id.prodMk contDiff_const))
  have hSdir (a : ℝ) (vs : Sdir) (ξ : Space) :
      tsupport (fun x ↦ F a vs x ξ - F a vs x₀ ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra ho
    exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal
      (level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hx₀ (hf a)
        (fun x ξ hx ↦ hfe a x ξ hx) vs x ξ ho)))
  obtain ⟨L, D, hL, hD, henv⟩ :=
    exists_uniform_gap_spatial_slice_moments hHp hH hS x₀ m hC₀ hC₁ F
      (fun a _ ↦ hF a) (fun a _ ↦ hSdir a)
      (fun a ha i n hn ↦ (hSlice a ha).1 i i.property.1 i.property.2 n hn)
      (fun a ha i n hn ↦ (hSlice a ha).2 i i.property.1 i.property.2 n hn)
  refine ⟨L, D, hL, hD, fun a ha ↦ ?_⟩
  obtain ⟨A, hAm, hA, hbound, hAi₀, hAL, hAi₁, hAD⟩ := henv a ha
  exact ⟨A, hAm, hA, fun vs hvs hv z ξ ↦ hbound ⟨vs, hvs, hv⟩ z ξ, hAi₀, hAL, hAi₁, hAD⟩

/-- The high moment converts to a fifth-moment bound on the part of the
shift measure outside a fixed scaled margin. The exponent (m) may be
chosen from the active count before selecting the spatial jet reserve. -/
theorem level_gap_shift_fifth_moment_tail
    {A : Space → ℝ} (hA : ∀ z, 0 ≤ A z) {H ρ D : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (m : ℕ)
    (hlo : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hhi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ)
    (hD : (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5)) :
    (∫ z in {z : Space | ρ / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
      D * ρ⁻¹ ^ (2 * m) * (H ^ m * H⁻¹ ^ 5) := by
  let J := {z : Space | ρ / H ≤ ‖z‖}
  let b (d : ℕ) (z : Space) := A z * (1 + ‖z‖) ^ d
  have hJ : MeasurableSet J := measurableSet_le measurable_const continuous_norm.measurable
  have hpt (z : Space) (hz : z ∈ J) : b 5 z ≤ (H / ρ) ^ (2 * m) * b (2 * m + 5) z := by
    have hzH := (div_le_iff₀ hH).mp (show ρ / H ≤ ‖z‖ from hz)
    have hbase : 1 ≤ (H / ρ) * (1 + ‖z‖) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hρ).2
        ((by simpa only [mul_comm, one_mul, mul_one] using hzH : 1 * ρ ≤ H * ‖z‖).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH.le))
    have hpow := one_le_pow₀ (n := 2 * m) hbase
    rw [mul_pow] at hpow
    calc
      b 5 z = b 5 z * 1 := (mul_one _).symm
      _ ≤ b 5 z * ((H / ρ) ^ (2 * m) * (1 + ‖z‖) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (hA z) (by positivity))
      _ = _ := by dsimp only [b]; rw [pow_add]; ring
  have hscale : 0 ≤ (H / ρ) ^ (2 * m) := pow_nonneg (div_nonneg hH.le hρ.le) _
  calc
    _ ≤ ∫ z in J, (H / ρ) ^ (2 * m) * b (2 * m + 5) z ∂Σ :=
      setIntegral_mono_on hlo.integrableOn (hhi.const_mul _).integrableOn hJ hpt
    _ ≤ (H / ρ) ^ (2 * m) * ∫ z, b (2 * m + 5) z ∂Σ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hhi (.of_forall fun z ↦ mul_nonneg (hA z) (by positivity))) hscale
    _ ≤ (H / ρ) ^ (2 * m) * (D * H⁻¹ ^ (m + 5)) :=
      mul_le_mul_of_nonneg_left hD hscale
    _ = _ := by
      have hp : H ^ m * H⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hH.ne', one_pow]
      rw [div_eq_mul_inv, mul_pow, two_mul, pow_add H, pow_add H⁻¹]
      calc
        _ = D * ρ⁻¹ ^ (m + m) * (H ^ m * H⁻¹ ^ 5) * (H ^ m * H⁻¹ ^ m) := by
          rw [pow_add ρ⁻¹]
          ring
        _ = D * ρ⁻¹ ^ (m + m) * (H ^ m * H⁻¹ ^ 5) := by rw [hp, mul_one]

/-- The same tail at the active-count exponent required by the exterior
row insertion estimate. -/
theorem level_gap_shift_active_count_fifth_moment_tail
    {A : Space → ℝ} (hA : ∀ z, 0 ≤ A z) {H ρ D : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (n : ℕ)
    (hlo : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hhi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ)
    (hD : (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
      D * H⁻¹ ^ (2 * n + 25 + 5)) :
    (∫ z in {z : Space | ρ / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
      D * ρ⁻¹ ^ (2 * (2 * n + 25)) * H ^ (2 * n + 20) := by
  have h := level_gap_shift_fifth_moment_tail hA hH hρ (2 * n + 25) hlo hhi hD
  have hp : H ^ (2 * n + 25) * H⁻¹ ^ (5 : ℕ) = H ^ (2 * n + 20) := by
    rw [show 2 * n + 25 = (2 * n + 20) + 5 by omega, pow_add, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hH.ne', one_pow, mul_one]
  rw [hp] at h
  exact h

/-- On the realized smoothed trial graph, the actual metric cutoff has
simultaneous low and high Fourier shift moments for every threshold pair
and every retained time and covector jet. -/
theorem RegularGraphTrial.exists_joinGeometry_gap_cutoff_covector_moments
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let g := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let S := tsupport (graphSourceCutoff hr hrR)
    ∃ x₀ ∉ S, ∀ {lo hi : ℝ}, 0 ≤ lo → lo < hi → ∀ (j : Fin 3) (k m : ℕ), k ≤ 89 →
      ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > t₀ + 2 * η,
        let H := sourceScheduleScale h δ a
        let p := levelPhysicalTimeJet j
          (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
        let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
          (levelCutoffCovectorJet vs (fun z ↦ p ((a, z.1), H⁻¹ • z.2)) (x, ξ) : ℂ)
        ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
          (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
            ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ A z) ∧
          Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
          (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
          Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
          (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) ∧
          ∀ ρ > 0, (∫ z in {z : Space | ρ / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
            D * ρ⁻¹ ^ (2 * m) * (H ^ m * H⁻¹ ^ 5) := by
  intro hr hrR g S
  obtain ⟨_, hg, _, _, _, hS, _, hext, _, c, _, _, _, hc, _, _, hmetric⟩ :=
    graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨_, _, _, _, _, _, _, _, hlower, _, _⟩ :=
    hmetric (a₀ := t₀ + 2 * η) le_rfl
  have hell (a : ℝ) (ha : a > t₀ + 2 * η) (x ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [EuclideanSpace.real_norm_sq_eq, levelScheduleMetric_sq]
    simpa only [mul_assoc] using hlower a ha x (fun i ↦ ξ i)
  let ρ (a : ℝ) := sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)
  have hρ (a : ℝ) (ha : a > t₀) : 1 ≤ ρ a := by
    change 1 ≤ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)
    rw [← Real.rpow_zero (sourceScheduleScale h δ a)]
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hh (Real.exp_pos _)) (hH a ha) (by norm_num)
  have hψ₄ := graph_trial_evaluated_narrow_fixed_jets (R := graph.r) rate hh hH L hf hbd
  obtain ⟨hsmooth, hgrowth⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 4
    (fun i hi ↦ (hf i hi).of_le (by decide)) (fun i hi l hl ↦ hbd i hi l (hl.trans (by decide)))
  rw [← hphase] at hψ₄ hsmooth hgrowth
  simp only [neg_div] at hgrowth
  have hψ₄full : GraphFixedJets t₀ graph.r ρ ⊤ 4 graph.ψ := by
    apply level_fixed_jets_of_joint hsmooth
    intro j m hm
    obtain ⟨D, hD, hb⟩ := hgrowth (j + m)
    exact ⟨D, hD, fun s hs x ↦ (hb s hs x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ s hs) (by omega)) hD)⟩
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    (graph.slope_bounds z hz).1
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  have hlow (m : Fin 3) :=
    (graph_global_metric_jets hη hr hrR (fun _ _ ↦ le_rfl) (by decide)
      hψ₄ graph.min_slope_pos (pow_pos graph.gap_pos 2) hw hrad (by omega : (m : ℕ) ≤ 3)).2
  have hhigh (m : Fin 3) :=
    (graph_global_metric_jets hη hr hrR hρ le_top hψ₄full
      graph.min_slope_pos (pow_pos graph.gap_pos 2) hw hrad (by omega : (m : ℕ) ≤ 3)).2
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ S := not_forall.mp (fun hs ↦ hS.ne_univ (eq_univ_of_forall hs))
  refine ⟨x₀, hx₀, fun hlo hhi j k m hk ↦ ?_⟩
  have hHtail (a : ℝ) (ha : a > t₀ + 2 * η) : sourceScheduleScale h δ a ≤ 1 :=
    hH a ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)).trans_lt ha)
  obtain ⟨B, D, hB, hD, henv⟩ :=
    exists_scheduled_gap_cutoff_covector_moments hh hc hlo hhi hS hx₀ hg
      (fun a x hx i l ↦ hext i l a x hx) hell hHtail hlow hhigh j k m hk
  refine ⟨B, D, hB, hD, fun a ha ↦ ?_⟩
  obtain ⟨A, hAm, hA, hb, hAi₀, hAL, hAi₁, hAD⟩ := henv a ha
  exact ⟨A, hAm, hA, hb, hAi₀, hAL, hAi₁, hAD, fun ρ hρ ↦
    level_gap_shift_fifth_moment_tail hA (mul_pos hh (Real.exp_pos _)) hρ m hAi₀ hAi₁ hAD⟩

/-- One constant per active count bounds the actual cutoff envelopes of
every transition retained at that count. The constants are selected
before the activation schedule. -/
theorem RegularGraphTrial.exists_joinGeometry_active_gap_cutoff_moments
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    {K width : ℕ → ℝ} (hK : ∀ i, 0 < K i) (hw : ∀ i, 0 < width i)
    {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 3) (k : ℕ) (hk : k ≤ 89) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let g := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let S := tsupport (graphSourceCutoff hr hrR)
    ∃ x₀ ∉ S, ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {A : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      ∀ a > t₀ + 2 * η, ∀ i ≤ delayedLevelCount A hs a,
        let n := delayedLevelCount A hs a
        let H := sourceScheduleScale h δ a
        let p := levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale h δ) g
          (levelTransitionLo K width i) (levelTransitionHi K width i))
        let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
          (levelCutoffCovectorJet vs (fun z ↦ p ((a, z.1), H⁻¹ • z.2)) (x, ξ) : ℂ)
        ∃ U : Space → ℝ, Measurable U ∧ (∀ z, 0 ≤ U z) ∧
          (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
            ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ U z) ∧
          Integrable (fun z ↦ U z * (1 + ‖z‖) ^ 5) Σ ∧
          (∫ z, U z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ C n ∧
          (∫ z in {z : Space | ρ / H ≤ ‖z‖}, U z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
            C n * H ^ (2 * n + 20) := by
  intro hr hrR g S
  obtain ⟨x₀, hx₀, hmoment⟩ :=
    graph.exists_joinGeometry_gap_cutoff_covector_moments hη hh hH rate L hphase hf hbd
  have hwindow (i : ℕ) : 0 ≤ levelTransitionLo K width i ∧
      levelTransitionLo K width i < levelTransitionHi K width i := by
    obtain ⟨h₀, h₁, h₂, _, _⟩ := levelTransition_bounds (hK i) (hw i)
    exact ⟨(half_pos (hK i)).le.trans h₀.le, h₁.trans h₂⟩
  choose L₀ D hL₀ hD hv using fun (n i : ℕ) ↦
    hmoment (hwindow i).1 (hwindow i).2 j k (2 * n + 25) hk
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1),
    (L₀ n i + D n i * ρ⁻¹ ^ (2 * (2 * n + 25)))
  have hterm (n i : ℕ) : 0 ≤ L₀ n i + D n i * ρ⁻¹ ^ (2 * (2 * n + 25)) :=
    add_nonneg (hL₀ n i) (mul_nonneg (hD n i) (pow_nonneg (inv_nonneg.mpr hρ.le) _))
  refine ⟨x₀, hx₀, C, fun n ↦ Finset.sum_nonneg fun i _ ↦ hterm n i, ?_⟩
  intro A hs a ha i hi n H p f
  obtain ⟨U, hUm, hU, hb, hUi, hUL, hUi', hUH, _⟩ := hv n i a ha
  have hc := Finset.single_le_sum (fun j _ ↦ hterm n j)
    (show i ∈ Finset.range (n + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hd₀ : 0 ≤ D n i * ρ⁻¹ ^ (2 * (2 * n + 25)) :=
    mul_nonneg (hD n i) (pow_nonneg (inv_nonneg.mpr hρ.le) _)
  refine ⟨U, hUm, hU, hb, hUi, hUL.trans ((le_add_of_nonneg_right hd₀).trans hc), ?_⟩
  have hHp : 0 < H := mul_pos hh (Real.exp_pos _)
  exact (level_gap_shift_active_count_fifth_moment_tail hU hHp hρ n hUi hUi' hUH).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (hL₀ n i)).trans hc) (pow_nonneg hHp.le _))

/-- The quadratic-in-frequency coefficient of the realized physical
displacement row has uniform Fourier moments. Its exterior value is
the constant negative identity, so only its compact deviation enters
a separated shift. -/
theorem graph_global_level_displacement_principal_moments
    {t₀ η r R w d : ℝ} {H : ℝ → ℝ} {ψ : ST → ℝ} {N : WithTop ℕ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1) (hN : 0 ≤ N)
    (hψ₀ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    (hψ : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (i j : Fin 3) :
    let B := graphGlobalDrift t₀ η hr hrR ψ
    let g := graphGlobalMatrix t₀ η hr hrR ψ
    let f := fun z ↦ B z i * B z j - g i j z
    let c : ℝ := -(if i = j then 1 else 0)
    let v := fun a q ↦ 𝓕 (fun x : Space ↦ ((f (a, x) - c : ℝ) : ℂ)) q
    ∃ C₀ C : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C n) ∧
      (∀ n : ℕ, ((n + 2 : ℕ) : WithTop ℕ) ≤ N → ∀ a > t₀ + 2 * η,
        (∫ q, japaneseBracket q ^ n * ‖v a q‖) ≤ C₀ n) ∧
      (∀ a > t₀ + 2 * η, ∀ n : ℕ, Integrable (fun q ↦ japaneseBracket q ^ n * ‖v a q‖) ∧
        (∫ q, japaneseBracket q ^ n * ‖v a q‖) ≤ C n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2))) ∧
      (∀ a > t₀ + 2 * η, ∀ k m : ℕ, ∀ r > 0,
        (∫ q in {q : Space | r / H a ≤ ‖q‖}, japaneseBracket q ^ k * ‖v a q‖) ≤
          (C (k + (2 * m + k + 2)) / r ^ (2 * m + k + 2)) * H a ^ m) := by
  have hρ (a : ℝ) (ha : a > t₀) : 1 ≤ H a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  obtain ⟨hlo, hconst⟩ := graph_global_level_displacement_principal_jets
    hη hr hrR (fun _ _ ↦ le_rfl) hN hψ₀ hw hd hwlo hdlo i j
  have hhi := (graph_global_level_displacement_principal_jets
    hη hr hrR hρ le_top hψ hw hd hwlo hdlo i j).1
  exact GraphAdjointGlobalJets.exists_level_shift_moments_sub_const
    ((graph_source_cutoff_spec hr hrR).2.1) hconst hlo hhi
    (fun a ha ↦ hH a ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)).trans_lt ha))

/-- Fifth moments control the cubic Taylor majorant for an actual
differential symbol of degree at most two. Both factors may carry
their zero-shift atom. -/
theorem level_gap_cutoff_differential_cubic_majorant
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    {K : ℝ} (hK : 0 ≤ K) {l : ℕ} (hl : l ≤ 2)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) μ)
    (hBi : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) ν) :
    let s (p : Space × Space) := ‖p.1‖ + ‖p.2‖
    let M (p : Space × Space) := 8 * A p.1 * B p.2 * (1 + K + 2 * s p) ^ l * s p ^ 3
    Integrable M (μ.prod ν) ∧
      (∫ p, M p ∂μ.prod ν) ≤ 8 * (3 + K) ^ l *
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν) := by
  intro s M
  let f (z : Space) := A z * (1 + ‖z‖) ^ 5
  let g (z : Space) := B z * (1 + ‖z‖) ^ 5
  let C : ℝ := 8 * (3 + K) ^ l
  have hM (p : Space × Space) : 0 ≤ M p := by
    have ha := hA p.1
    have hb := hB p.2
    dsimp only [M, s]
    positivity
  have hs : Measurable s := measurable_fst.norm.add measurable_snd.norm
  have hMm : Measurable M :=
    ((((measurable_const.mul (hAm.comp measurable_fst)).mul (hBm.comp measurable_snd)).mul
      ((measurable_const.add (measurable_const.mul hs)).pow_const l)).mul (hs.pow_const 3))
  have hp (p : Space × Space) : M p ≤ C * (f p.1 * g p.2) := by
    have ha := hA p.1
    have hb := hB p.2
    have hs₀ : 0 ≤ s p := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hbase : 1 + K + 2 * s p ≤ (3 + K) * (1 + s p) := by
      nlinarith only [hs₀, hK, mul_nonneg hK hs₀]
    have hprod : 1 + s p ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      dsimp only [s]
      nlinarith only [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    have hi : 1 ≤ 1 + s p := le_add_of_nonneg_right hs₀
    have h₁ : (1 + K + 2 * s p) ^ l ≤ (3 + K) ^ l * (1 + s p) ^ l := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase l
    have h₂ : s p ^ 3 ≤ (1 + s p) ^ 3 :=
      pow_le_pow_left₀ hs₀ (le_add_of_nonneg_left zero_le_one) _
    have h₃ : (1 + s p) ^ (l + 3) ≤ ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ 5 :=
      (pow_le_pow_right₀ hi (by omega : l + 3 ≤ 5)).trans (pow_le_pow_left₀ (by positivity) hprod _)
    calc
      M p ≤ 8 * A p.1 * B p.2 * ((3 + K) ^ l * (1 + s p) ^ l) * (1 + s p) ^ 3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
          (by positivity)
      _ = C * (A p.1 * B p.2) * (1 + s p) ^ (l + 3) := by rw [pow_add]; unfold C; ring
      _ ≤ C * (A p.1 * B p.2) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ 5 :=
        mul_le_mul_of_nonneg_left h₃ (by unfold C; positivity)
      _ = C * (f p.1 * g p.2) := by rw [mul_pow]; unfold f g; ring
  have hi : Integrable (fun p : Space × Space ↦ C * (f p.1 * g p.2)) (μ.prod ν) :=
    (hAi.mul_prod hBi).const_mul C
  have hMi : Integrable M (μ.prod ν) :=
    hi.mono' hMm.aestronglyMeasurable (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hM p)]; exact hp p)
  refine ⟨hMi, (integral_mono hMi hi hp).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_mul, ← mul_assoc]

end NLW
