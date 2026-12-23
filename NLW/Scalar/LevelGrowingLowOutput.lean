module

public import NLW.Scalar.LevelCoercivityLowOutput
public import NLW.Scalar.LevelScheduleBadOutput

import all NLW.Scalar.LevelCoercivityLowOutput
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelScheduleBadOutput
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.Positivity

/-! # Adjoint low output for growing cutoff levels -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "norm₂" => fun (u : Space → ℂ) ↦ lpNorm u 2 volume

/-- The adjoint low-output term on the entire time tail uses only the compact
frequency supports of the individual cutoffs. The density constants are fixed
before activation. The basic coercivity estimate at level zero has no such term. -/
theorem physical_level_transition_adjointLowNorm_sq_le_of_stage_supports
    {S : Set Space} {Sξ : ℕ → Set Space} (hS : IsCompact S)
    (hSξ : ∀ i, IsCompact (Sξ i))
    {d C₀ C : ℝ} (hd : 0 < d) (hC₀ : 2 ≤ C₀)
    {K width B : ℕ → ℝ} (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / C₀) (hB : ∀ n, 0 ≤ B n) :
    ∃ D : ℕ → ℝ, (∀ n, 1 ≤ D n) ∧
      ∀ {h δ γ a₀ c R : ℝ} {A t : ℕ → ℝ} {T : Set ℝ} {x₀ : Space}
        {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ} {U : ST → ℂ},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ δ → 0 ≤ a₀ →
      (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      ∀ hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      IsCompact T → T ⊆ Ioi a₀ →
      (∀ i k, ContDiff ℝ ∞ (g i k)) → 0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      ∀ j : ℕ,
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hstart
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let V := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) C (H a) (W a) (V a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) C (H a) (fun ξ ↦ U (a, ξ))
      let E := {a | max 1 j ≤ N a}
      let lo := levelTransitionLo K width
      let hi := levelTransitionHi K width
      let f := smoothLevel γ (δ / 32) A t j
      let v := physicalLevelCutoffDifference d H g lo hi A j w
      let u := levelCoordinateTest (physicalLevelWeightedTest f v)
      (∀ a ∈ Ioi a₀, j ≤ N a → ∀ i < N a, ∃ ext : Space → ℂ,
        let p := physicalLevelMetricComplement H g (lo i) (hi i)
        LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) ∧
        LevelWeylSymbolBounds S (H a) (K i) C₀ (B (N a)) (N a + 11)
          (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) ∧
        LevelScaledFrequencyBounds (Sξ i) (H a) (B (N a)) a (N a + 11) p) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), j ≤ N a →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) C (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) C (H a) ξ • V a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) C (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) →
      MemLp Y 2 (volume.restrict (Ioi a₀)) →
      (∀ a ∉ T, ∀ ξ, U (a, ξ) = 0) →
      (if j = 0 then 0 else adjointLowNorm H u ^ 2) ≤
        ∫ a in E, D (N a) * H a ^ 6 * (X a ^ 2 + Y a ^ 2) ∂volume.restrict (Ioi a₀) := by
  choose M hM hcut using fun (n i : ℕ) ↦
    physical_level_activated_low_output_bound hS (hSξ i) hd (hK i) hC₀ (hsep i) n
  let L := fun n ↦ 2 * (∑ i ∈ Finset.range n, M n i) * B n
  let D := fun n ↦ max 1 (2 * L n ^ 2)
  have hD₁ (n : ℕ) : 1 ≤ D n := le_max_left _ _
  have hD₀ (n : ℕ) : 0 ≤ D n := zero_le_one.trans (hD₁ n)
  refine ⟨D, hD₁, ?_⟩
  intro h δ γ a₀ c R A t T x₀ g w U hh hh₁ hδ ha₀ hA ht hgap hstart
    hT hTime hg hc hEll hw hwc hws j H N J K' Δ W V X Y E lo hi f v u
    hdata hweights hX hY hUtime
  by_cases hj0 : j = 0
  · rw [ite_eq_left hj0]
    exact integral_nonneg fun a ↦ mul_nonneg
      (mul_nonneg (hD₀ _) (pow_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [ite_eq_right hj0]
  have hj : 0 < j := Nat.pos_of_ne_zero hj0
  have hE (a : ℝ) : a ∈ E ↔ j ≤ N a := by
    change max 1 j ≤ N a ↔ j ≤ N a
    rw [max_eq_right hj]
  let μ := (volume : Measure ℝ).restrict (Ioi a₀)
  let G := fun z : ST ↦
    (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      scalarSpatialFourier u z
  let density := fun a ↦ D (N a) * H a ^ 6 * (X a ^ 2 + Y a ^ 2)
  have hEm : MeasurableSet E :=
    measurableSet_le measurable_const (monotone_delayedLevelCount hstart).measurable
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hscale (a : ℝ) (ha : a ∈ Ioi a₀) : H a ≤ Real.exp (-1) := by
    have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
    change h * Real.exp (-δ * a) ≤ _
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ ha')))).trans hh₁
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    (levelTransition_bounds (hK i) (hwid i)).2.1.trans (levelTransition_bounds (hK i) (hwid i)).2.2.1
  obtain ⟨hs, hsc, hsup⟩ := physicalLevelWeightedTest_cutoffDifference_test hd hT hHs hHp hg hc
    hEll hlo hhi (contDiff_smoothLevel γ (δ / 32) A t j) hw hwc hws j
  let test := physicalLevelWeightedTest f v
  have hFm : Measurable (weightedLevelTestFourier test) := measurable_weightedLevelTestFourier hs hsc
  have hbr : Continuous (scalarBracketFrequency (n := 3)) := by
    unfold scalarBracketFrequency
    exact (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hG : Measurable G := by
    simp only [G, u, scalarSpatialFourier_levelCoordinateTest]
    exact (Measurable.ite (measurableSet_le ((hHs.continuous.measurable.comp measurable_fst).mul
      (hbr.measurable.comp measurable_snd)) measurable_const)
      (hHs.continuous.measurable.comp measurable_fst).inv measurable_const).smul hFm
  have hzero (a : ℝ) (ha : a ∉ Ioi a₀) (ξ : Space) : G (a, ξ) = 0 := by
    have hwz (x : Space) : test (a, x) = 0 := by
      by_contra hx
      exact ha (hTime (hsup (subset_tsupport _ hx)).1)
    change (if _ then _ else _) • scalarSpatialFourier u (a, ξ) = 0
    rw [show scalarSpatialFourier u (a, ξ) = 0 by
      rw [scalarSpatialFourier_levelCoordinateTest]
      change 𝓕 (fun x ↦ (test (a, x) : ℂ)) ξ = 0
      rw [show (fun x ↦ (test (a, x) : ℂ)) = 0 from
        funext fun x ↦ Complex.ofReal_eq_zero.mpr (hwz x)]
      simp [Real.fourier_eq]]
    exact smul_zero _
  have hbefore (a : ℝ) (i : ℕ) (hi : N a ≤ i) : a < A i - Real.sqrt (A i) := by
    apply lt_of_not_ge
    intro ha
    have hm := (mem_sourceActiveLevels (hB := hstart) (i := i)).mpr ha
    rw [sourceActiveLevels_eq_range hstart (monotone_smoothStageStart ht hgap),
      Finset.mem_range] at hm
    exact (not_lt_of_ge hi) hm
  let vi := fun i ↦ physicalLevelLocalizedTest (A i) (levelPhysicalCutoffKernels d H g lo hi i) w
  have hvzero (a : ℝ) (i : ℕ) (hi : N a ≤ i) (x : Space) : vi i (a, x) = 0 := by
    have hp : 0 < Real.sqrt (A i) := Real.sqrt_pos.mpr (by linarith [hA i])
    simp only [vi, physicalLevelLocalizedTest, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbefore a i hi).le) hp.le), zero_mul]
  have hvdef : v = vi (j - 1) - vi j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rfl
  have hpre (a : ℝ) (ha : ¬ j ≤ N a) (ξ : Space) : G (a, ξ) = 0 := by
    have htest (x : Space) : test (a, x) = 0 := by
      simp only [test, physicalLevelWeightedTest, hvdef, Pi.sub_apply,
        hvzero a (j - 1) (by omega) x, hvzero a j (by omega) x, sub_self, mul_zero]
    change (if _ then _ else _) • scalarSpatialFourier u (a, ξ) = 0
    rw [show scalarSpatialFourier u (a, ξ) = 0 by
      rw [scalarSpatialFourier_levelCoordinateTest]
      change 𝓕 (fun x ↦ (test (a, x) : ℂ)) ξ = 0
      rw [show (fun x ↦ (test (a, x) : ℂ)) = 0 from
        funext fun x ↦ Complex.ofReal_eq_zero.mpr (htest x)]
      simp [Real.fourier_eq]]
    exact smul_zero _
  have hpair := (physicalLevelTransition_conjugation_testPairs (B := fun _ _ ↦ 0)
    (V := fun _ ↦ 0) (b := 0) (γ := γ) (δ := δ) (a₀ := a₀) (A := A) (t := t)
    hd hT hHs hHp (fun _ ↦ contDiff_const) hg hc hEll hK hwid hδ hw hwc hws j).2.1
  have hfield (a : ℝ) (ξ : Space) : weightedLevelTestFourier test (a, ξ) =
      Real.exp (-f a) •
        (weightedLevelTestFourier (vi (j - 1)) (a, ξ) - weightedLevelTestFourier (vi j) (a, ξ)) := by
    have he := congrArg WithLp.fst (hpair (a, ξ))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change Real.exp (-f a) • (japaneseBracket ξ • weightedLevelTestFourier (vi k) (a, ξ) -
      japaneseBracket ξ • weightedLevelTestFourier (vi (k + 1)) (a, ξ)) =
      japaneseBracket ξ • weightedLevelTestFourier test (a, ξ) at he
    rw [← smul_sub, smul_comm (Real.exp (-f a))] at he
    exact ((smul_right_injective ℂ (japaneseBracket_pos ξ).ne') he).symm
  have hslice : ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ G (a, ξ)) 2 volume ∧
        norm₂ (fun ξ ↦ G (a, ξ)) ^ 2 ≤ E.indicator density a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hweights]
      with a ha hwa
    by_cases hjN : j ≤ N a
    · obtain ⟨hWa, hVa, hUa⟩ := hwa hjN
      have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
      have hsmall := hscale a ha
      have hbase : γ * a ≤ f a := by
        unfold f smoothLevel
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ (by norm_num))
          (Finset.sum_nonneg fun i _ ↦ levelActivation_nonneg (ht i) _))
      have hcap (l : ℕ) : Δ a l ≤ Real.log (H a)⁻¹ / 32 :=
        (smoothStageIncrement_bounds (ht (l - 1)) (by linarith [hA (l - 1)]) hh
          (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))) hδ ha').2.2
      let I : Set Space := {ξ | H a * japaneseBracket ξ ≤ 2}
      let Q : Set Space := {ξ | H a * scalarBracketFrequency ξ ≤ 2}
      let Z := fun i ↦ (Real.exp (-f a) * (H a)⁻¹) •
        I.indicator (fun ξ ↦ weightedLevelTestFourier (vi i) (a, ξ))
      let Msum := ∑ i ∈ Finset.range (N a), M (N a) i
      have hMsum : 0 ≤ Msum := Finset.sum_nonneg fun i _ ↦ hM _ i
      have hXY : 0 ≤ X a + Y a := add_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
      have hZ (i : ℕ) : MemLp (Z i) 2 volume ∧
          norm₂ (Z i) ≤ Msum * B (N a) * H a ^ 3 * (X a + Y a) := by
        by_cases hiN : i < N a
        · obtain ⟨ext, hfData, hsData, hjet⟩ := hdata a ha hjN i hiN
          obtain ⟨hm, hn⟩ := hcut (N a) i (hHp a) hsmall (hB _) hbase (fun l _ ↦ hcap l)
            (contDiff_physicalLevelMetricComplement hHs hg (lo i) (hi i))
            (physicalLevelMetricComplement_local_support hHs.continuous hHp hc hEll (hlo i) (hhi i))
            (physicalLevelMetricComplement_even H g (lo i) (hi i)) hw hwc hfData hsData hjet
            hWa hVa hUa
          have hiSum : M (N a) i ≤ Msum :=
            Finset.single_le_sum (f := M (N a)) (fun l _ ↦ hM _ l) (Finset.mem_range.mpr hiN)
          refine ⟨hm, hn.trans ?_⟩
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiSum (hB _))
              (pow_nonneg (hHp a).le _)) hXY
        · have hz (ξ : Space) : weightedLevelTestFourier (vi i) (a, ξ) = 0 := by
            change 𝓕 (fun x ↦ (vi i (a, x) : ℂ)) ξ = 0
            rw [show (fun x ↦ (vi i (a, x) : ℂ)) = 0 from
              funext fun x ↦ Complex.ofReal_eq_zero.mpr (hvzero a i (not_lt.mp hiN) x)]
            simp [Real.fourier_eq]
          have hZzero : Z i = 0 := by
            simp only [Z, hz, indicator_zero]
            exact smul_zero _
          rw [hZzero]
          exact ⟨MemLp.zero, (lpNorm_zero _ _).trans_le
            (mul_nonneg (mul_nonneg (mul_nonneg hMsum (hB _)) (pow_nonneg (hHp a).le _)) hXY)⟩
      obtain ⟨h₁, hn₁⟩ := hZ (j - 1)
      obtain ⟨h₂, hn₂⟩ := hZ j
      have hQ : MeasurableSet Q :=
        measurableSet_le (measurable_const.mul hbr.measurable) measurable_const
      have hQI : Q ⊆ I := fun ξ hξ ↦
        (mul_le_mul_of_nonneg_left (scalarBracketFrequency_ge_japaneseBracket ξ) (hHp a).le).trans hξ
      have hGQ : (fun ξ ↦ G (a, ξ)) = Q.indicator (Z (j - 1) - Z j) := by
        funext ξ
        by_cases hξ : ξ ∈ Q
        · have hI := hQI hξ
          simp only [G, u, scalarSpatialFourier_levelCoordinateTest, show H a *
            scalarBracketFrequency ξ ≤ 2 from hξ, ite_eq_left, indicator_of_mem hξ,
            Pi.sub_apply, Z, Pi.smul_apply, indicator_of_mem hI, hfield, test,
            ← smul_sub, smul_smul, mul_comm (H a)⁻¹]
        · simp only [G, show ¬ H a * scalarBracketFrequency ξ ≤ 2 from hξ,
            ite_false, zero_smul, indicator_of_notMem hξ]
      rw [hGQ, indicator_of_mem ((hE a).2 hjN)]
      refine ⟨(h₁.sub h₂).indicator hQ.nullMeasurableSet, ?_⟩
      have hn : norm₂ (Q.indicator (Z (j - 1) - Z j)) ≤ L (N a) * H a ^ 3 * (X a + Y a) := by
        calc
          _ ≤ norm₂ (Z (j - 1)) + norm₂ (Z j) :=
            (norm₂_indicator_le (h₁.sub h₂) Q).trans (lpNorm_sub_le h₁ (by norm_num))
          _ ≤ _ := (add_le_add hn₁ hn₂).trans_eq (by dsimp only [Msum, L]; ring)
      calc
        _ ≤ (L (N a) * H a ^ 3 * (X a + Y a)) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg hn 2
        _ ≤ density a := by
          have hxy : (X a + Y a) ^ 2 ≤ 2 * (X a ^ 2 + Y a ^ 2) := by
            nlinarith only [sq_nonneg (X a - Y a)]
          calc
            _ = (L (N a) * H a ^ 3) ^ 2 * (X a + Y a) ^ 2 := by ring
            _ ≤ (L (N a) * H a ^ 3) ^ 2 * (2 * (X a ^ 2 + Y a ^ 2)) :=
              mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
            _ = (2 * L (N a) ^ 2) * H a ^ 6 * (X a ^ 2 + Y a ^ 2) := by ring
            _ ≤ density a := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (hHp a).le _))
              (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have heq : (fun ξ ↦ G (a, ξ)) = 0 := funext (hpre a hjN)
      rw [heq, indicator_of_notMem (fun haE ↦ hjN ((hE a).1 haE))]
      simp
  have hXzero (a : ℝ) (ha : a ∉ T) : X a = 0 := by
    have hwa : a ∉ Prod.fst '' tsupport w := by
      rintro ⟨z, hz, rfl⟩
      exact ha (hws hz).1
    have hva : a ∉ Prod.fst '' tsupport (physicalLevelTimeDerivative w) :=
      fun hx ↦ hwa (image_mono (physicalLevelTimeDerivative_test hw).2 hx)
    have hw' (ξ : Space) : W a ξ = 0 := weightedLevelTestFourier_eq_zero_of_time hwa
    have hv' (ξ : Space) : V a ξ = 0 := weightedLevelTestFourier_eq_zero_of_time hva
    simp only [X, annularTailX, hw', hv', smul_zero, lpNorm_fun_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, Real.sqrt_zero]
  have hYzero (a : ℝ) (ha : a ∉ T) : Y a = 0 := by
    simp only [Y, annularTailY, hUtime a ha, smul_zero, lpNorm_fun_zero]
  obtain ⟨b, hb⟩ := hT.bddAbove
  let Bmax := ∑ i ∈ Finset.range (N b + 1), D i
  have hDmax (a : ℝ) (ha : a ∈ T) : D (N a) ≤ Bmax := by
    have hn := monotone_delayedLevelCount hstart (hb ha)
    exact Finset.single_le_sum (f := D) (fun i _ ↦ hD₀ i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun i _ ↦ hD₀ i
  have hsquares : Integrable (fun a ↦ X a ^ 2 + Y a ^ 2) μ :=
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX).add
      ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).1 hY)
  have hcoeff : Measurable (fun a ↦ D (N a) * H a ^ 6) :=
    ((measurable_of_countable D).comp (monotone_delayedLevelCount hstart).measurable).mul
      (hHs.continuous.measurable.pow_const 6)
  have hdensity : Integrable density μ := by
    refine (hsquares.const_mul Bmax).mono'
      (hcoeff.aestronglyMeasurable.mul hsquares.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
    have hsum : 0 ≤ X a ^ 2 + Y a ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    change ‖density a‖ ≤ Bmax * (X a ^ 2 + Y a ^ 2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hD₀ _) (pow_nonneg (hHp a).le _)) hsum)]
    by_cases haT : a ∈ T
    · have hs : H a ≤ 1 := (hscale a ha).trans (Real.exp_le_one_iff.mpr (by norm_num))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hD₀ _) (pow_le_one₀ (hHp a).le hs)).trans (hDmax a haT)) hsum
    · simp only [hXzero a haT, hYzero a haT, zero_pow (by decide : 2 ≠ 0),
        add_zero, mul_zero, le_refl]
  have hden : Integrable (E.indicator density) μ := hdensity.indicator hEm
  obtain ⟨hmem, hnorm⟩ := low_output_sq_norm_le_integral hG hden hslice
  have hmeasure : sourceTailMeasure a₀ = (volume : Measure ST).restrict (Ioi a₀ ×ˢ univ) := by
    rw [sourceTailMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hfull : adjointLowNorm H u ^ 2 = lpNorm G 2 (sourceTailMeasure a₀) ^ 2 := by
    rw [lpNorm_two_sq_eq_integral_low hmem.aestronglyMeasurable, hmeasure]
    change Real.sqrt (∫ z, ‖G z‖ ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [hzero z.1 (fun h ↦ hz ⟨h, mem_univ _⟩) z.2, norm_zero, zero_pow (by decide)]
  rw [hfull]
  exact hnorm.trans_eq (integral_indicator hEm)

/-- Each actual metric complement uses the scaled ball with radius given by
its upper transition endpoint and the ellipticity constant. The seminorm
bound is uniform over the finitely many active indices at each count. -/
theorem exists_physical_level_growing_symbol_bounds
    {S : Set Space} (hS : IsCompact S) {K width D : ℕ → ℝ} {c M C₀ δ : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hC₀ : 100 * M ≤ C₀)
    (hK : ∀ i, 1 ≤ K i) (hwid : ∀ i, 0 < width i) (hD : ∀ n, 1 ≤ D n) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {h a : ℝ} (_hh : 0 < h) (_hsmall : sourceScheduleScale h δ a ≤ 1)
        {g : Fin 3 → Fin 3 → ST → ℝ} (_hg : ∀ i k, ContDiff ℝ ∞ (g i k))
        {xExterior : Space}
        (_hext : ∀ a x, x ∉ S → ∀ i k, g i k (a, x) = g i k (a, xExterior)),
      let H := sourceScheduleScale h δ
      let metric := levelScheduleMetric g
      (∀ x, ContDiff ℝ 2 (fun t ↦ metric t x)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ k, g i k z * ξ i * ξ k ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      ∀ n : ℕ,
      let b := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun t ↦ metric t x) a
      ContDiff ℝ ∞ b →
      (∀ k ≤ 2 * (n + 11), ∀ x,
        ‖iteratedFDeriv ℝ k b x‖ ≤ D n ^ k * D n / Real.sqrt (H a) ^ k) →
      ∀ i < n,
        let lo := levelTransitionLo K width i
        let hi := levelTransitionHi K width i
        let p := physicalLevelMetricComplement H g lo hi
        let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
        LevelMidpointFourierData ext (fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ) ∧
        LevelWeylSymbolBounds S (H a) (K i) C₀ (B n) (n + 11)
          (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) ∧
        LevelScaledFrequencyBounds (Metric.closedBall 0 (hi / Real.sqrt c))
          (H a) (B n) a (n + 11) p := by
  let lo := levelTransitionLo K width
  let hi := levelTransitionHi K width
  have hbounds i := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
  have hlo i : 0 ≤ lo i :=
    (half_pos (zero_lt_one.trans_le (hK i))).le.trans (hbounds i).1.le
  have hhi i : lo i < hi i := (hbounds i).2.1.trans (hbounds i).2.2.1
  let radius := fun i ↦ hi i / Real.sqrt c
  have hR i : 0 ≤ radius i := div_nonneg ((hlo i).trans (hhi i).le) (Real.sqrt_nonneg c)
  have hRad i : hi i ^ 2 ≤ c * radius i ^ 2 := by
    dsimp only [radius]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  choose E hE hjet using fun (n i : ℕ) ↦ exists_physical_level_schedule_jet_bounds
    (hlo i) (hhi i) hc (hR i) (hRad i) (hD n) δ (n + 11)
  let B := fun n ↦ ∑ i ∈ Finset.range n, 2 * E n i
  have hB n : 0 ≤ B n := Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_two (hE n i)
  refine ⟨B, hB, ?_⟩
  intro h a hh hsmall g hg xExterior hext H metric htime hell hupp n b hb hmetric i hiN
  let p := physicalLevelMetricComplement H g (lo i) (hi i)
  let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
  let rem := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hCompare (x ξ : Space) :=
    metric_bracket_comparison (ξ := ξ) hHp hsmall hc hM hcM (hell (a, x) ξ) (hupp (a, x) ξ)
  have hEll (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (metric a x) ξ := by
    rw [show metric = levelScheduleMetric g from rfl, levelScheduleMetric_sq]
    exact hell (a, x) ξ
  have hraw := hjet n i g hg h a hh hsmall htime hEll hb hmetric false
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg (lo i) (hi i)
  have hdata := exterior_remainder_data hS (xExterior := xExterior) hHp hsmall (hE n i)
    (by omega : 4 ≤ 2 * (n + 11)) hp hraw.1
    (actual_exterior_jet_eq (H := H) (lo := lo i) (hi := hi i) (a := a) hext false) hraw.2
  have hflat := schedule_symbol_outside_annular (i := i) (a := a) (C := C₀)
    (hK i) (hwid i) hM hC₀ hH.continuous (fun i k ↦ (hg i k).continuous) hCompare false
  have hplateau :
      (∀ x ξ, H a * japaneseBracket ξ < K i / (C₀ / 2) → p ((a, x), ξ) = 1) ∧
      (∀ x ξ, (C₀ / 2) * K i < H a * japaneseBracket ξ → p ((a, x), ξ) = 0) := by
    simpa only [scheduleSymbolJet, Bool.false_eq_true, ite_false, p, lo, hi] using hflat
  have hrem (x ξ : Space) (hξ : ξ ∉ annularBand (H a) (K i) (C₀ / 2)) : rem x ξ = 0 := by
    change ¬ (_ ≤ H a * japaneseBracket ξ ∧ H a * japaneseBracket ξ ≤ _) at hξ
    rcases not_and_or.mp hξ with hl | hu
    · simp only [rem, ext, hplateau.1 x ξ (lt_of_not_ge hl),
        hplateau.1 xExterior ξ (lt_of_not_ge hl), sub_self]
    · simp only [rem, ext, hplateau.2 x ξ (lt_of_not_ge hu),
        hplateau.2 xExterior ξ (lt_of_not_ge hu), sub_self]
  have hCp : 0 < C₀ := (by positivity : 0 < 100 * M).trans_le hC₀
  have hextLow (ξ : Space) (hξ : H a * japaneseBracket ξ < K i / C₀) : 1 - ext ξ = 0 := by
    have hl := hξ.trans_le (div_le_div_of_nonneg_left (zero_le_one.trans (hK i))
      (half_pos hCp) (half_le_self hCp.le))
    simp only [ext, hplateau.1 xExterior ξ hl, Complex.ofReal_one, sub_self]
  have hBnd : 2 * E n i ≤ B n :=
    Finset.single_le_sum (f := fun k ↦ 2 * E n k)
      (fun k _ ↦ mul_nonneg zero_le_two (hE n k)) (Finset.mem_range.mpr hiN)
  have hBounds : LevelWeylSymbolBounds S (H a) (K i) C₀ (2 * E n i) (n + 11)
      (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -rem x ξ) := by
    have h := active_weyl_bounds hS.isClosed hHp (hE n i)
      (J := 0) (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
      hextLow hdata.2.1 hdata.2.1 hdata.2.2.1 hdata.2.2.1 hrem hrem hdata.2.2.2 hdata.2.2.2
    simpa only [zero_add, one_mul, zero_smul, one_smul, zero_sub] using h
  refine ⟨hdata.1, ⟨hBounds.profile_zero, hBounds.measurable, hBounds.smooth,
    hBounds.spatial_support, hBounds.frequency_support, ?_⟩, ⟨hraw.1.support, ?_⟩⟩
  · intro k hk x ξ
    exact (hBounds.derivative_bound k hk x ξ).trans
      (mul_le_mul_of_nonneg_right hBnd (zpow_nonneg hHp.le _))
  · intro k hk x ξ
    exact (hraw.1.jet k hk x ξ).trans
      ((le_mul_of_one_le_left (hE n i) one_le_two).trans hBnd)

/-- The low-output bound for the scheduled physical annular cutoffs follows
from ellipticity, exterior homogeneity and the stage metric jet bounds.
The cost is chosen before the scale and activation times. -/
theorem exists_physical_level_transition_adjointLowNorm_sq_le
    {S : Set Space} (hS : IsCompact S) {K width D : ℕ → ℝ}
    {c M C₀ C d δ : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC₀ : 100 * M ≤ C₀) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hK : ∀ i, 1 ≤ K i) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / C₀) (hD : ∀ n, 1 ≤ D n) :
    ∃ Cost : ℕ → ℝ, (∀ n, 1 ≤ Cost n) ∧
      ∀ {h γ a₀ R : ℝ} {A t : ℕ → ℝ} {T : Set ℝ} {x₀ xExterior : Space}
        {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ} {U : ST → ℂ},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ →
      (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      ∀ hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      IsCompact T → T ⊆ Ioi a₀ →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ a x, x ∉ S → ∀ i k, g i k (a, x) = g i k (a, xExterior)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ k, g i k z * ξ i * ξ k ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      ∀ j : ℕ,
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hstart
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let V := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) C (H a) (W a) (V a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) C (H a) (fun ξ ↦ U (a, ξ))
      let E := {a | max 1 j ≤ N a}
      let lo := levelTransitionLo K width
      let hi := levelTransitionHi K width
      let f := smoothLevel γ (δ / 32) A t j
      let v := physicalLevelCutoffDifference d H g lo hi A j w
      let u := levelCoordinateTest (physicalLevelWeightedTest f v)
      (∀ a ≥ 0,
        let b := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun t ↦ levelScheduleMetric g t x) a
        ContDiff ℝ ∞ b ∧
        ∀ k ≤ 2 * (N a + 11), ∀ x,
          ‖iteratedFDeriv ℝ k b x‖ ≤ D (N a) ^ k * D (N a) / Real.sqrt (H a) ^ k) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), j ≤ N a →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) C (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) C (H a) ξ • V a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) C (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) →
      MemLp Y 2 (volume.restrict (Ioi a₀)) →
      (∀ a ∉ T, ∀ ξ, U (a, ξ) = 0) →
      (if j = 0 then 0 else adjointLowNorm H u ^ 2) ≤
        ∫ a in E, Cost (N a) * H a ^ 6 * (X a ^ 2 + Y a ^ 2) ∂volume.restrict (Ioi a₀) := by
  obtain ⟨B, hB, hsymbol⟩ := exists_physical_level_growing_symbol_bounds (δ := δ)
    hS hc hM hcM hC₀ hK hwid hD
  let Sξ : ℕ → Set Space := fun i ↦
    Metric.closedBall 0 (levelTransitionHi K width i / Real.sqrt c)
  have hSξ (i : ℕ) : IsCompact (Sξ i) := isCompact_closedBall _ _
  have hC₂ : 2 ≤ C₀ := (show 2 ≤ 100 * M by linarith only [hM]).trans hC₀
  obtain ⟨Cost, hCost, hbound⟩ :=
    physical_level_transition_adjointLowNorm_sq_le_of_stage_supports (C := C)
      hS hSξ hd hC₂ (fun i ↦ zero_lt_one.trans_le (hK i)) hwid hsep hB
  refine ⟨Cost, hCost, ?_⟩
  intro h γ a₀ R A t T x₀ xExterior g w U hh hh₁ ha₀ hA ht hgap hstart hT hTime hg hext
    htime hell hupp hw hwc hws j H N J K' Δ W V X Y E lo hi f v u hmetric hweights hX hY hUtime
  refine hbound hh hh₁ hδ ha₀ hA ht hgap hstart hT hTime hg hc hell hw hwc hws j
    ?_ hweights hX hY hUtime
  intro a ha _ i hiN
  have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
  have hhOne := hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hsmall : H a ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha'))).trans hhOne
  exact ⟨fun ξ ↦ (physicalLevelMetricComplement H g (lo i) (hi i)
    ((a, xExterior), ξ) : ℂ),
    hsymbol hh hsmall hg hext htime hell hupp (N a)
      (hmetric a ha').1 (hmetric a ha').2 i hiN⟩

end NLW
