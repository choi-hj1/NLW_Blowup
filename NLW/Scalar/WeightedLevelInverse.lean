module

public import NLW.Scalar.LevelGlobal
public import NLW.Scalar.RegularSchedule
public import NLW.Scalar.WeightedFourierInverse

import Mathlib.Tactic.Positivity

/-! # Weighted Fourier duality on the regular level schedule -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (volume.restrict (Ioi a))

/-- The smooth schedule's Fourier weight at threshold factor `s`. -/
@[expose] noncomputable def weightedLevelFrequencyWeight
    {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (z : ST) : ℝ :=
  thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB z.1)
    K (fun i ↦ smoothStageIncrement A t δ i z.1) (γ * z.1) s
    (sourceScheduleScale h δ z.1) (japaneseBracket z.2)

/-- The scheduled frequency weight is jointly measurable. -/
theorem measurable_weightedLevelFrequencyWeight {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (K : ℕ → ℝ)
    (γ h δ s : ℝ) :
    Measurable (weightedLevelFrequencyWeight hB t K γ h δ s) :=
  (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s).1

/-- The scheduled frequency weight is strictly positive. -/
theorem weightedLevelFrequencyWeight_pos {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (z : ST) :
    0 < weightedLevelFrequencyWeight hB t K γ h δ s z :=
  Real.exp_pos _

/-- The scheduled weight is even in frequency. -/
theorem weightedLevelFrequencyWeight_even {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (z : ST) :
    weightedLevelFrequencyWeight hB t K γ h δ s (z.1, -z.2) =
      weightedLevelFrequencyWeight hB t K γ h δ s z := by
  simp only [weightedLevelFrequencyWeight, japaneseBracket_neg]

/-- The spatial Fourier profile of a real spacetime function. -/
@[expose] noncomputable def weightedLevelTestFourier (v : ST → ℝ) (z : ST) : ℂ :=
  𝓕 (fun x : Space ↦ (v (z.1, x) : ℂ)) z.2

/-- Conjugate reflection in frequency fixes the transform of a real test. -/
theorem joint_hermitian_ae_weightedLevelTestFourier (v : ST → ℝ) (μ : Measure ℝ) :
    joint_hermitian_ae (μ.prod (volume : Measure Space)) (weightedLevelTestFourier v) := by
  apply ae_of_all
  intro z
  simp only [weightedLevelTestFourier, Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]

/-- A reciprocal-weighted coordinate of a real-linear family of physical tests. -/
noncomputable def weightedLevelTestCoordinate {T : Type*} [AddCommGroup T] [Module ℝ T]
    {a₀ : ℝ} (test : T →ₗ[ℝ] (ST → ℝ)) (m : ST → ℝ)
    (hint : ∀ v a, Integrable (fun x : Space ↦ (test v (a, x) : ℂ)))
    (hm : ∀ v, MemLp (fun z ↦ m z • weightedLevelTestFourier (test v) z)
      2 (sourceTailMeasure a₀)) : T →ₗ[ℝ] E[a₀] where
  toFun v := (hm v).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add (hm u) (hm v)]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply ae_of_all
    intro z
    have hu := (Real.fourierIntegral_convergent_iff z.2).2 (hint u z.1)
    have hv := (Real.fourierIntegral_convergent_iff z.2).2 (hint v z.1)
    simp only [Pi.add_apply, map_add, weightedLevelTestFourier, Real.fourier_eq,
      Complex.ofReal_add, smul_add, integral_add hu hv]
  map_smul' r v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul r (hm v)]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply ae_of_all
    intro z
    simp only [Pi.smul_apply, map_smul, weightedLevelTestFourier, Real.fourier_eq,
      smul_eq_mul, Complex.ofReal_mul, ← Complex.real_smul]
    rw [show (fun x : Space ↦ 𝐞 (-inner ℝ x z.2) • (r • (test v (z.1, x) : ℂ))) =
      fun x ↦ r • (𝐞 (-inner ℝ x z.2) • (test v (z.1, x) : ℂ)) from
        funext fun _ ↦ smul_comm _ _ _, integral_smul, smul_comm]

/-- The (L²) coordinate is represented by the weighted Fourier profile. -/
theorem weightedLevelTestCoordinate_ae {T : Type*} [AddCommGroup T] [Module ℝ T]
    {a₀ : ℝ} (test : T →ₗ[ℝ] (ST → ℝ)) (m : ST → ℝ)
    (hint : ∀ v a, Integrable (fun x : Space ↦ (test v (a, x) : ℂ)))
    (hm : ∀ v, MemLp (fun z ↦ m z • weightedLevelTestFourier (test v) z)
      2 (sourceTailMeasure a₀)) (v : T) :
    weightedLevelTestCoordinate test m hint hm v =ᵐ[sourceTailMeasure a₀]
      fun z ↦ m z • weightedLevelTestFourier (test v) z :=
  (hm v).coeFn_toLp

/-- Real smooth compact tests with topological support in the indicated domain. -/
@[expose] def weightedLevelCompactTests (Ω : Set ST) : Submodule ℝ (ST → ℝ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω}
  zero_mem' := by
    change ContDiff ℝ ∞ (0 : ST → ℝ) ∧ HasCompactSupport (0 : ST → ℝ) ∧
      tsupport (0 : ST → ℝ) ⊆ Ω
    have hz : tsupport (0 : ST → ℝ) = ∅ := by
      simp [tsupport, Function.support]
    exact ⟨contDiff_const, by rw [HasCompactSupport, hz]; exact isCompact_empty,
      hz ▸ empty_subset _⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, hu.2.1.add hv.2.1,
      (tsupport_add u v).trans (union_subset hu.2.2 hv.2.2)⟩
  smul_mem' := by
    intro r v hv
    exact ⟨hv.1.const_smul r, HasCompactSupport.smul_left hv.2.1,
      (tsupport_smul_subset_right (fun _ : ST ↦ r) v).trans hv.2.2⟩

private theorem weightedLevelCompactTests_integrable (Ω : Set ST)
    (v : weightedLevelCompactTests Ω) (a : ℝ) :
    Integrable (fun x : Space ↦ ((v : ST → ℝ) (a, x) : ℂ)) := by
  obtain ⟨hv, hc, _⟩ := v.property
  have hs : HasCompactSupport (fun x : Space ↦ (v : ST → ℝ) (a, x)) :=
    (hc.image continuous_snd).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ ⟨(a, x), subset_tsupport _ hx, rfl⟩)
        (hc.image continuous_snd).isClosed)
  exact (Complex.continuous_ofReal.comp (hv.continuous.comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)

/-- The regular schedule recursion can retain the two raw delay inequalities
used by the global level estimate while meeting the source delay and coefficient
moment requirements. The bound `b` can include further prescribed half-time
constraints. -/
theorem exists_regular_schedule_weighted_level_delays
    (K D S hShift b τ M ε : ℕ → ℝ) (γ c a₀ : ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hS : ∀ i, 1 ≤ S i) (hD : 1 ≤ D 0)
    (hτ : ∀ i, 0 < τ i) (hε : ∀ i, 0 < ε i)
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0) :
    ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
      ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      max a₀ 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
      StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧ (∀ i, b i < A i / 2) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
          levelDelayLog h δ (A i / 2)) ∧
      (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i) ∧
      (∀ a, aₛ ≤ a →
        let i := delayedLevelCount A hB a
        let n := 365 + i
        let H := sourceScheduleScale h δ a
        (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
          H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
      ∀ a, aₛ ≤ a → sourceScheduleScale h δ a ≤ ε (delayedLevelCount A hB a) := by
  let T (i : ℕ) := -Real.log (ε i / h) / δ
  obtain ⟨t, ht, hcurv⟩ := exists_level_delay_widths γ τ hδ hτ
  obtain ⟨A, aₛ, hB, haₛ, hA, hmono, hlim, hgap, hhalf, hb, hlog, hcost, _, hcoeff⟩ :=
    exists_level_delays_with_coefficient_delay K D S hShift t
      (fun i ↦ max (b i) (T (i + 1))) M c (max (max a₀ 0) (T 0)) hh hδ hS hD ht hzero
  have hgap' (i : ℕ) : A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)) :=
    (hgap i).le.trans (hhalf (i + 1))
  refine ⟨aₛ, t, A, hB, (le_max_left _ _).trans haₛ, ht, hA, hmono, hlim, hgap',
    hhalf, fun i ↦ (le_max_left _ _).trans_lt (hb i), hlog, hcost, hcurv A hgap', hcoeff, ?_⟩
  intro a ha
  apply sourceScheduleScale_le_of_time_ge hh hδ (hε _)
  change T (delayedLevelCount A hB a) ≤ a
  generalize hn : delayedLevelCount A hB a = n
  cases n with
  | zero => exact ((le_max_right _ _).trans haₛ).trans ha
  | succ i =>
      have hi : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a := by
        rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap') a,
          Finset.mem_range]
        change i < delayedLevelCount A hB a
        rw [hn]
        exact Nat.lt_succ_self i
      exact ((le_max_right _ _).trans (hb i).le).trans
        ((hhalf i).trans (mem_sourceActiveLevels.mp hi))

section Estimate

variable {A t K D S C hShift : ℕ → ℝ} {h δ γ Cb a₀ : ℝ}
variable {hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop}

local notation "L" => levelDelayLog h δ
local notation "W₊" => weightedLevelFrequencyWeight hB t K γ h δ Cb⁻¹
local notation "W₋" => weightedLevelFrequencyWeight hB t K γ h δ Cb
local notation "F₊" => (fun (a : ℝ) (ξ : Space) ↦ Real.log (W₊ (a, ξ)))
local notation "F₋" => (fun (a : ℝ) (ξ : Space) ↦ Real.log (W₋ (a, ξ)))
local notation "scheduleLevel" => smoothLevel γ (δ / 32) A t
local notation "N" => delayedLevelCount A hB
local notation "timeTail" => Measure.restrict (volume : Measure ℝ) (Ioi a₀)
local notation "spaceVolume" => (volume : Measure Space)
local notation "X[" q "]" => (fun (z : ST) ↦
  levelWeightedOutput (L (Prod.fst z)) (F₊ (Prod.fst z)) (q (Prod.fst z)) (Prod.snd z))
local notation "Y[" U "]" => (fun (z : ST) ↦ (W₋ z)⁻¹ • U z)
local notation "V[" q "," j "]" => (fun (z : ST) ↦ Real.exp (-scheduleLevel j (Prod.fst z)) •
  (q j (Prod.fst z) - q (j + 1) (Prod.fst z)) (Prod.snd z))

/-- The field component of the global level estimate on the open tail. The
time parameter is bounded on the common support of the pair and adjoint image. -/
theorem weighted_level_fst_bound_on_sourceTail
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ i, 1 ≤ D i) (hK : ∀ i, 0 ≤ K i)
    (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ L 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) < L (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (L (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    {T : ℝ} (hT : 0 ≤ T)
    (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)) (U : ST → ℂ)
    (hqzero : ∀ a ∉ Icc 0 T, ∀ i, q i a = 0)
    (hUzero : ∀ z : ST, z.1 ∉ Icc 0 T → U z = 0)
    (hInactive : ∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0)
    (hq : ∀ a j, MemLp (q j a) 2 spaceVolume)
    (hw : MemLp (X[q 0]) 2 (sourceTailMeasure a₀))
    (hg : MemLp (Y[U]) 2 (sourceTailMeasure a₀))
    (hv : ∀ j ≤ N T, MemLp (V[q, j]) 2 (sourceTailMeasure a₀))
    (hTail : ∀ a j, a ∈ Icc 0 T → j ≤ N a → 0 < N a →
      lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q j a)) 2 spaceVolume +
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q (j + 1) a)) 2 spaceVolume ≤
        C (N a) * sourceScheduleScale h δ a ^ 3 *
          (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume))
    (hlevel : ∀ j ≤ N T,
      (lpNorm (fun z ↦ (V[q, j] z).fst) 2 (sourceTailMeasure a₀) +
        lpNorm (fun z ↦ (V[q, j] z).snd) 2 (sourceTailMeasure a₀)) ^ 2 ≤
        D j ^ 2 * ‖hg.toLp (Y[U])‖ ^ 2 +
          ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
            (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume ^ 2 +
              lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail) :
    ‖(memLp_level_fst hw).toLp (fun z ↦ (X[q 0] z).fst)‖ ≤ ‖hg.toLp (Y[U])‖ := by
  let time (a : ℝ) := max 0 (min a T)
  have htime : Measurable time := measurable_const.max (measurable_id.min measurable_const)
  have ha (a : ℝ) (hmem : a ∈ Icc 0 T) : time a = a := by
    change max 0 (min a T) = a
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  have hFplus (a : ℝ) : Measurable (F₊ a) :=
    Real.measurable_log.comp
      ((measurable_weightedLevelFrequencyWeight ht hB K γ h δ Cb⁻¹).comp
        (measurable_const.prodMk measurable_id))
  have hbase (a : ℝ) (ξ : Space) : scheduleLevel 0 a ≤ F₊ a ξ := by
    rw [smoothLevel_zero]
    change γ * a ≤ Real.log (weightedLevelFrequencyWeight hB t K γ h δ Cb⁻¹ (a, ξ))
    unfold weightedLevelFrequencyWeight thresholdWeight
    rw [Real.log_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (levelActivation_nonneg (ht _) _))
  have hminus (a : ℝ) (ξ : Space) : Real.exp (-Real.log (W₋ (a, ξ))) = (W₋ (a, ξ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (weightedLevelFrequencyWeight_pos hB t K γ h δ Cb (a, ξ))]
  let X' : ST → WithLp 2 (ℂ × ℂ) := fun z ↦
    levelWeightedOutput (L (time z.1)) (F₊ z.1) (q 0 z.1) z.2
  have hX : X' = X[q 0] := by
    funext z
    by_cases hz : z.1 ∈ Icc 0 T
    · simp only [X', ha _ hz]
    · simp only [X', hqzero _ hz, levelWeightedOutput, Pi.zero_apply, smul_zero]
  have hXslice (a : ℝ) :
      levelWeightedOutput (L (time a)) (F₊ a) (q 0 a) =
        (fun ξ ↦ X[q 0] (a, ξ)) :=
    funext fun ξ ↦ congrFun hX (a, ξ)
  have hXval (a : ℝ) (ξ : Space) :
      levelWeightedOutput (L (time a)) (F₊ a) (q 0 a) ξ =
        levelWeightedOutput (L a) (F₊ a) (q 0 a) ξ :=
    congrFun hX (a, ξ)
  have hw' : MemLp X' 2 (sourceTailMeasure a₀) := hX.symm ▸ hw
  have hInactive' (a : ℝ) (i : ℕ) (hi : time a < A i - Real.sqrt (A i)) :
      q (i + 1) a = 0 := by
    by_cases hz : a ∈ Icc 0 T
    · rw [ha a hz] at hi
      exact hInactive a i hi
    · exact hqzero a hz _
  have hzeroX (a : ℝ) (hz : a ∉ Icc 0 T) : (fun ξ ↦ X[q 0] (a, ξ)) = 0 := by
    funext ξ
    simp only [levelWeightedOutput, hqzero a hz, Pi.zero_apply, smul_zero]
  have hzeroY (a : ℝ) (hz : a ∉ Icc 0 T) : (fun ξ ↦ Y[U] (a, ξ)) = 0 := by
    funext ξ
    simp only [hUzero (a, ξ) hz, smul_zero, Pi.zero_apply]
  have hErr (j : ℕ) :
      (∫ a in {a | max j 1 ≤ N (time a)}, delayedLevelError A S h δ (N (time a)) (time a) *
          (lpNorm (levelWeightedOutput (L (time a)) (F₊ a) (q 0 a)) 2 spaceVolume ^ 2 + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail) =
      ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
          (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume ^ 2 + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail := by
    have hs : MeasurableSet {a : ℝ | max j 1 ≤ N (time a)} :=
      measurableSet_le measurable_const ((monotone_delayedLevelCount hB).measurable.comp htime)
    have hs' : MeasurableSet {a : ℝ | max j 1 ≤ N a} :=
      measurableSet_le measurable_const (monotone_delayedLevelCount hB).measurable
    simp_rw [hXslice]
    rw [← integral_indicator hs, ← integral_indicator hs']
    apply congrArg (fun f : ℝ → ℝ ↦ ∫ a, f a ∂timeTail)
    funext a
    by_cases hz : a ∈ Icc 0 T
    · simp only [indicator_apply, mem_ofPred_eq, ha a hz]
    · simp only [indicator_apply]
      have hx := congrArg (fun f ↦ lpNorm f 2 spaceVolume) (hzeroX a hz)
      have hy := congrArg (fun f ↦ lpNorm f 2 spaceVolume) (hzeroY a hz)
      rw [lpNorm_zero] at hx hy
      simp only [hx, hy, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, ite_self]
  have hg' : MemLp (fun z : ST ↦ Real.exp (-F₋ z.1 z.2) • U z) 2 (sourceTailMeasure a₀) := by
    simp only [hminus]
    exact hg
  have hbound := weighted_test_bound_of_delayed_levels
    (μ := timeTail) (ν := spaceVolume) (hB := hB) (T := T) (F := scheduleLevel) (Fplus := F₊) (Fminus := F₋)
    (q := q) (U := Function.curry U) (C := C) (S := S)
    htime (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le hT (min_le_right _ _))
    hh hh₁ hδ ht hD hK hS hShift_pos hR hA hhalf hgap hzero hlog hcost
    hFplus hbase hInactive' hq hw' hg' (fun j hj ↦ hv j hj) ?_ ?_
  · rw [Lp.norm_toLp, Lp.norm_toLp, sourceTailMeasure]
    simpa only [Lp.norm_toLp, hXval, Function.curry_apply, hminus, Prod.mk.eta] using hbound.2.1
  · intro a j hj hN
    by_cases hz : a ∈ Icc 0 T
    · simpa only [ha a hz, Function.curry_apply, hminus] using hTail a j hz
        (by simpa only [ha a hz] using hj) (by simpa only [ha a hz] using hN)
    · have hz₁ : levelWeightedOutput (L (time a)) (F₊ a)
          (0 : Space → WithLp 2 (ℂ × ℂ)) = 0 := by
        funext ξ
        simp only [levelWeightedOutput, Pi.zero_apply, smul_zero]
      have hz₂ : (fun ξ : Space ↦ Real.exp (-F₋ a ξ) • U (a, ξ)) = 0 := by
        funext ξ
        simp only [hUzero (a, ξ) hz, smul_zero, Pi.zero_apply]
      simp only [Function.curry_apply, hqzero a hz, levelBadOutput, hz₁, hz₂,
        indicator_zero', lpNorm_zero, add_zero, mul_zero, le_refl]
  · intro j hj
    simp only [Lp.norm_toLp, Function.curry_apply, hminus, Prod.mk.eta]
    rw [hErr j]
    have hjlevel := hlevel j hj
    rw [Lp.norm_toLp] at hjlevel
    simpa only [sourceTailMeasure] using hjlevel

/-- The real-linear weighted Fourier inverse of Section 9.2 on the full time tail. The local inputs
are the cutoff pair, separated tail bounds, and individual level inequalities, with the adjoint and
test represented by their real physical profiles. The norm bound is uniform in the compact test
window. -/
theorem exists_weightedLevelInverse
    (ha₀ : 0 ≤ a₀)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ i, 1 ≤ D i) (hK : ∀ i, 0 ≤ K i)
    (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ L 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) < L (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (L (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    (Ω : Set Space)
    (adjoint : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω) →ₗ[ℝ] (ST → ℝ))
    (hAdjoint : ∀ v a, Integrable (fun x : Space ↦ (adjoint v (a, x) : ℂ)))
    (hg : ∀ v, MemLp (Y[weightedLevelTestFourier (adjoint v)]) 2 (sourceTailMeasure a₀))
    (hLocal : ∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω),
      let U := weightedLevelTestFourier (adjoint v)
      ∃ (T : ℝ) (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)),
      0 ≤ T ∧
      (∀ z : ST, (q 0 z.1 z.2).fst =
        japaneseBracket z.2 • weightedLevelTestFourier (v : ST → ℝ) z) ∧
      (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧
      (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
      (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
      (∀ a j, MemLp (q j a) 2 spaceVolume) ∧
      (MemLp (X[q 0]) 2 (sourceTailMeasure a₀)) ∧
      (∀ j ≤ N T, MemLp (V[q, j]) 2 (sourceTailMeasure a₀)) ∧
      (∀ a j, a ∈ Icc 0 T → j ≤ N a → 0 < N a →
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q j a)) 2 spaceVolume +
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q (j + 1) a)) 2 spaceVolume ≤
        C (N a) * sourceScheduleScale h δ a ^ 3 *
          (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume)) ∧
      (∀ j ≤ N T,
        (lpNorm (fun z ↦ (V[q, j] z).fst) 2 (sourceTailMeasure a₀) +
        lpNorm (fun z ↦ (V[q, j] z).snd) 2 (sourceTailMeasure a₀)) ^ 2 ≤
        D j ^ 2 * ‖(hg v).toLp (Y[U])‖ ^ 2 +
          ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
            (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume ^ 2 +
              lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail)) :
    let A₀ := weightedLevelTestCoordinate adjoint (fun z ↦ (W₋ z)⁻¹) hAdjoint hg
    ∃ G : E[a₀] →L[ℝ] E[a₀],
      ‖G‖ ≤ 1 ∧
      (∀ f, ‖G f‖ ≤ ‖f‖) ∧
      (∀ f, G f ∈ (LinearMap.range A₀).topologicalClosure) ∧
      (∀ f, G (J[a₀] f) = J[a₀] (G f)) ∧
      (∀ f, AEStronglyMeasurable (fun z ↦ (W₋ z)⁻¹ • G f z) (sourceTailMeasure a₀) ∧
        AEStronglyMeasurable (fun z ↦ weightedFourierSourceReciprocal L W₊ z • f z)
          (sourceTailMeasure a₀)) ∧
      ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)) f,
        let lhs := fun z ↦ ((W₋ z)⁻¹ • G f z) *
          conj (weightedLevelTestFourier (adjoint v) z)
        let rhs := fun z ↦ (weightedFourierSourceReciprocal L W₊ z • f z) *
          conj (weightedLevelTestFourier (v : ST → ℝ) z)
        Integrable lhs (sourceTailMeasure a₀) ∧ Integrable rhs (sourceTailMeasure a₀) ∧
          (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = ∫ z, (rhs z).re ∂sourceTailMeasure a₀ := by
  intro A₀
  let test := (weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)).subtype
  let m := weightedFourierSourceReciprocal L W₊
  have hBtest (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)) :
      ∃ hb : MemLp (fun z ↦ m z • weightedLevelTestFourier (test v) z)
          2 (sourceTailMeasure a₀),
        ‖hb.toLp _‖ ≤ ‖A₀ v‖ := by
    obtain ⟨T, q, hT, hq₀, hqzero, hUzero, hi, hq, hw, hv, htail, hlevel⟩ := hLocal v
    have heq (z : ST) : (X[q 0] z).fst = m z • weightedLevelTestFourier (test v) z := by
      change (((L z.1 ^ (-1 / 4 : ℝ) * Real.exp (-Real.log (W₊ z))) • q 0 z.1 z.2)).fst = _
      rw [WithLp.smul_fst, hq₀, Real.exp_neg,
        Real.exp_log (weightedLevelFrequencyWeight_pos hB t K γ h δ Cb⁻¹ z), smul_smul]
      simp only [m, weightedFourierSourceReciprocal, neg_div, test, Submodule.subtype_apply]
    have hb := (memLp_level_fst hw).ae_eq (ae_of_all _ heq)
    refine ⟨hb, ?_⟩
    rw [Lp.norm_toLp, ← eLpNorm_congr_ae (ae_of_all _ heq), ← Lp.norm_toLp _ (memLp_level_fst hw)]
    exact weighted_level_fst_bound_on_sourceTail hh hh₁ hδ ht hD hK hS hShift_pos hR hA
      hhalf hgap hzero hlog hcost hT q _ hqzero hUzero hi hq hw (hg v) hv htail hlevel
  have hb v := (hBtest v).choose
  let B₀ := weightedLevelTestCoordinate test m
    (weightedLevelCompactTests_integrable (Ioi a₀ ×ˢ Ω)) hb
  have hEstimate (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)) : ‖B₀ v‖ ≤ 1 * ‖A₀ v‖ := by
    rw [one_mul]
    exact (hBtest v).choose_spec
  have hL : Measurable L := by
    rw [show L = (fun a ↦ δ * a + Real.log h⁻¹) from funext (levelDelayLog_eq hh δ)]
    exact (measurable_const.mul measurable_id).add measurable_const
  have hLnonneg : ∀ᵐ z ∂sourceTailMeasure a₀, 0 ≤ L z.1 :=
    (ae_time_gt_on_late_product volume volume a₀).mono fun z hz ↦ by
      rw [levelDelayLog_eq hh]
      exact add_nonneg (mul_nonneg hδ.le (ha₀.trans hz.le))
        (Real.log_nonneg ((one_le_inv₀ hh).mpr hh₁.le))
  have hHerm (u : ST → ℝ) : ∀ᵐ z ∂sourceTailMeasure a₀,
      weightedLevelTestFourier u z = conj (weightedLevelTestFourier u (z.1, -z.2)) :=
    (joint_hermitian_ae_weightedLevelTestFourier u timeTail).mono fun z hz ↦ by
      rw [hz, starRingEnd_self_apply]
  obtain ⟨G, hn, hbnd, hrange, hcomm, hmeas, hpair⟩ :=
    exists_weightedFourierInverse L W₋ W₊
      (fun v ↦ weightedLevelTestFourier (adjoint v)) (fun v ↦ weightedLevelTestFourier (test v))
      A₀ B₀ id hL hLnonneg
      (measurable_weightedLevelFrequencyWeight ht hB K γ h δ Cb).aemeasurable
      (measurable_weightedLevelFrequencyWeight ht hB K γ h δ Cb⁻¹).aemeasurable
      (ae_of_all _ (weightedLevelFrequencyWeight_even hB t K γ h δ Cb))
      (ae_of_all _ (weightedLevelFrequencyWeight_even hB t K γ h δ Cb⁻¹))
      (fun v ↦ hHerm (adjoint v)) (fun v ↦ hHerm (test v))
      (weightedLevelTestCoordinate_ae adjoint _ hAdjoint hg)
      (weightedLevelTestCoordinate_ae test m _ hb)
      zero_le_one hEstimate
  refine ⟨G, hn, ?_, hrange, hcomm, hmeas, hpair⟩
  intro f
  exact (hbnd f).trans_eq (one_mul _)

end Estimate

end NLW
