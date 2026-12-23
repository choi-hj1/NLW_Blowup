module

public import NLW.Scalar.TemporalProducts
public import NLW.Scalar.SourceNorm
public import NLW.Scalar.TemporalMovingCell

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial product bounds for the temporal equation in Section 9.3 -/

public section

namespace NLW

open Filter MeasureTheory
open scoped ENNReal

/-- A spatial coefficient has a constant part and a Fourier kernel for the
remaining part. Both may depend on time. -/
structure TemporalFourierCoefficient where
  constant : ℝ → ℂ
  kernel : ℝ × Space → ℂ
  measurable_constant : Measurable constant
  measurable_kernel : Measurable kernel

/-- One term in a spatial operator, with the differentiation symbol acting
before multiplication by the coefficient. -/
structure TemporalFourierTerm extends TemporalFourierCoefficient where
  order : ℕ
  symbol : ℝ × Space → ℂ
  measurable_symbol : Measurable symbol
  norm_symbol_le : ∀ z, ‖symbol z‖ ≤ japaneseBracket z.2 ^ order

/-- The Fourier action of a finite sum of differential terms. -/
@[expose] noncomputable def temporalFourierOperator {ι : Type*} (J : Finset ι)
    (terms : ι → TemporalFourierTerm) (v : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  ∑ j ∈ J, temporalFourierProduct (terms j).constant (terms j).kernel (terms j).symbol v z

/-- Coefficient multiplication with the order-zero symbol one. In particular
this represents the spatial cutoff in the three temporal fields. -/
@[expose] noncomputable def TemporalFourierCoefficient.applyCutoff
    (cutoff : TemporalFourierCoefficient) (v : ℝ × Space → ℂ) : ℝ × Space → ℂ :=
  temporalFourierProduct cutoff.constant cutoff.kernel (fun _ ↦ 1) v

/-- The temporal potential acts diagonally in spatial Fourier variables. -/
@[expose] noncomputable def temporalEquationPotential (H b : ℝ → ℝ)
    (v : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  ((H z.1 ^ (2 : ℕ))⁻¹ * b z.1) • v z

/-- The coefficient assumptions used for the live Young estimate, including
the higher moment on shifts that can cross a schedule threshold. -/
@[expose] def TemporalFourierCoefficient.MomentBounds (c : TemporalFourierCoefficient)
    (ν : Measure ℝ) (H : ℝ → ℝ) (levels : ℝ → Finset ℕ)
    (m : ℕ) (radius B M R : ℝ) : Prop :=
  ∀ᵐ a ∂ν, ‖c.constant a‖ ≤ B ∧
    let Q := fun z : Space ↦ japaneseBracket z ^ (8 + m) * ‖c.kernel (a, z)‖
    Integrable Q ∧ (∫ z, Q z) ≤ M ∧ H a ^ (-((levels a).card : ℝ) / 32) *
      (∫ z in {z : Space | radius / H a ≤ ‖z‖}, Q z) ≤ R

variable {A t K : ℕ → ℝ} {γ h δ : ℝ}
variable (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
variable {ν : Measure ℝ}

local notation "dν" => (ν.prod (volume : Measure Space))
local notation "H" => sourceScheduleScale h δ
local notation "S" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
local notation "W[" s "]" => (fun z : ℝ × Space ↦
  smoothScheduleWeight hB t K γ h δ s (Prod.fst z) (japaneseBracket (Prod.snd z)))
local notation "P[" s "," r "," q "," m "]" => temporalProductWeight hB t K γ h δ s id 0 r q m
local notation "L[" s "," r "," q "," m ";" v "]" => (fun z ↦ P[s,r,q,m] z • (v) z)
local notation "N[" f "]" => lpNorm (f) 2 dν
local notation "Q[" s "," m ";" v "]" => sourceTemporalWeightedProfile hB t K γ h δ s m (v)

/-- The spatial product weight at order zero in the bracket agrees with
the live weight used in the temporal cell estimate. -/
theorem temporalProductWeight_live_profile (s : ℝ) (m : ℕ) (v : ℝ × Space → ℂ) :
    L[s,0,0,m;v] = Q[s,m;v] := by
  funext z
  simp only [temporalProductWeight, sourceTemporalWeightedProfile, sourceTemporalMultiplier,
    temporalSpatialFactor, temporalMu, id_eq, pow_zero, Real.rpow_zero, mul_one, inv_pow]

private theorem temporalProductWeight_live_pos (hh : 0 < h) (s r q : ℝ) (m : ℕ)
    (z : ℝ × Space) : 0 < P[s,r,q,m] z := by
  have hμ : 0 < temporalMu (H z.1) z.2 :=
    add_pos (japaneseBracket_pos _) (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))
  simpa only [temporalProductWeight, id_eq, temporalSpatialFactor, pow_zero, one_mul] using
    mul_pos (mul_pos (show 0 < W[s] z from Real.exp_pos _)
      (mul_pos (Real.rpow_pos_of_pos (japaneseBracket_pos z.2) r) (Real.rpow_pos_of_pos hμ q)))
      (inv_pos.mpr (pow_pos hμ m))

private theorem memLp_weighted_of_le {U V : ℝ × Space → ℝ} {v : ℝ × Space → ℂ}
    (hU : Measurable U) (hV : Measurable V) (hUpos : ∀ᵐ z ∂dν, 0 < U z)
    (hVU : ∀ᵐ z ∂dν, |V z| ≤ U z)
    (hv : MemLp (fun z ↦ (U z • v z : ℂ)) 2 dν) :
    MemLp (fun z ↦ (V z • v z : ℂ)) 2 dν ∧ N[fun z ↦ (V z • v z : ℂ)] ≤ N[fun z ↦ (U z • v z : ℂ)] := by
  have hm : AEStronglyMeasurable v dν := by
    refine (hU.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr ?_
    filter_upwards [hUpos] with z hz
    exact inv_smul_smul₀ hz.ne' (v z)
  have hmV := hV.aestronglyMeasurable.smul hm
  have hn : ∀ᵐ z ∂dν, ‖V z • v z‖ ≤ ‖U z • v z‖ := by
    filter_upwards [hVU, hUpos] with z hz hp
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  refine ⟨hv.of_le hmV hn, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hmV hn)

private theorem live_weight_antitone (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ)
    (hK : ∀ i, 0 ≤ K i) {s s' : ℝ} (hs : s ≤ s') (z : ℝ × Space) :
    W[s'] z ≤ W[s] z :=
  thresholdWeight_antitone_scale hs (fun i _ ↦ hK i) (fun i _ ↦
    mul_nonneg (div_nonneg hδ (by norm_num))
      (levelActivation_nonneg (ht i) _))

/-- Increasing the live threshold factor contracts the order-zero Fourier
norm. -/
theorem temporalProductWeight_memLp_of_le_threshold {s s' : ℝ}
    {v : ℝ × Space → ℂ} (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hK : ∀ i, 0 ≤ K i) (hs : s ≤ s') (hv : MemLp L[s,0,0,0;v] 2 dν) :
    MemLp L[s',0,0,0;v] 2 dν ∧ N[L[s',0,0,0;v]] ≤ N[L[s,0,0,0;v]] := by
  apply memLp_weighted_of_le (measurable_temporalProductWeight hB ht measurable_id 0 0 0 0)
    (measurable_temporalProductWeight hB ht measurable_id 0 0 0 0)
    (.of_forall (temporalProductWeight_live_pos hB hh s 0 0 0)) _ hv
  refine .of_forall fun z ↦ ?_
  rw [abs_of_pos (temporalProductWeight_live_pos hB hh s' 0 0 0 z)]
  simpa only [temporalProductWeight, temporalSpatialFactor, pow_zero, one_mul,
    Real.rpow_zero, mul_one, inv_one, id_eq] using
    live_weight_antitone hB ht hδ hK hs z

/-- A backward-wave input controlled by the full exponential weight also
lies in the order-zero live input space, with constant one. -/
theorem temporalWeightedProfile_memLp_of_full_weight {s : ℝ} {w : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : ∀ᵐ a ∂ν, 0 ≤ a)
    (hw : MemLp (fun z ↦ Real.exp (smoothLevelLimit γ (δ / 32) A t z.1) • w z) 2 dν) :
    MemLp Q[s,0;w] 2 dν ∧
      N[Q[s,0;w]] ≤ N[fun z ↦ Real.exp (smoothLevelLimit γ (δ / 32) A t z.1) • w z] := by
  let U := fun z : ℝ × Space ↦ Real.exp (smoothLevelLimit γ (δ / 32) A t z.1)
  have hf : Measurable (smoothLevelLimit γ (δ / 32) A t) := by
    rw [← funext (sourceFullExponent_eq_smoothLevelLimit ht hB γ δ)]
    exact measurable_sourceFullExponent _ (measurable_smoothStageIncrement_active ht hB δ)
      (measurable_const.mul measurable_id)
  obtain ⟨hW, hWpos⟩ := measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s
  have hle : ∀ᵐ z ∂dν, |W[s] z| ≤ U z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with z hz
    rw [abs_of_pos (show 0 < W[s] z from hWpos z)]
    exact (smoothScheduleWeight_mem_Icc hB ht hγ hδ hz).2
  have hQ : Q[s,0;w] = (fun z ↦ W[s] z • w z) := by
    funext z
    simp only [sourceTemporalWeightedProfile, pow_zero, mul_one]
  rw [hQ]
  exact memLp_weighted_of_le (U := U) (V := W[s]) (hf.comp measurable_fst).exp hW
      (.of_forall fun z ↦ Real.exp_pos (smoothLevelLimit γ (δ / 32) A t z.1)) hle hw

/-- On times with log inverse scale at least one, the source norm X₀ with
plus weight controls the inverse-bracket profile at any later threshold. -/
theorem temporalProductWeight_memLp_of_sourceX0 {s sPlus : ℝ}
    {F : ℝ × Space → ℂ} (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hK : ∀ i, 0 ≤ K i) (hs : sPlus ≤ s)
    (hL : ∀ᵐ a ∂ν, 1 ≤ Real.log (H a)⁻¹)
    (hF : MemLp (sourceX0Profile H W[sPlus] F) 2 dν) :
    MemLp L[s,-1,0,0;F] 2 dν ∧ N[L[s,-1,0,0;F]] ≤ sourceX0 dν H W[sPlus] F := by
  let U := fun z : ℝ × Space ↦
    sourceTimeWeight H z.1 * (W[sPlus] z * (japaneseBracket z.2)⁻¹)
  have hH : Measurable H := ((measurable_const.mul measurable_id).exp).const_mul h
  have hT : Measurable (fun z : ℝ × Space ↦ sourceTimeWeight H z.1) :=
    (Real.measurable_log.comp (hH.comp measurable_fst).inv).pow_const _
  have hW : Measurable W[sPlus] :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ sPlus).1
  have hbr : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hU : Measurable U := hT.mul (hW.mul hbr.inv)
  have hUp : ∀ᵐ z ∂dν, 0 < U z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL] with z hz
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _)
      (mul_pos (Real.exp_pos _) (inv_pos.mpr (japaneseBracket_pos _)))
  have heq : (fun z ↦ U z • F z) = sourceX0Profile H W[sPlus] F := by
    funext z
    exact mul_smul _ _ _
  rw [← heq] at hF
  rw [sourceX0, ← heq]
  apply memLp_weighted_of_le hU (measurable_temporalProductWeight hB ht measurable_id 0 (-1) 0 0)
    hUp _ hF
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL] with z hz
  rw [abs_of_pos (temporalProductWeight_live_pos hB hh s (-1) 0 0 z)]
  have hW := live_weight_antitone (γ := γ) (h := h) hB ht hδ hK hs z
  have hT₁ : 1 ≤ sourceTimeWeight H z.1 := Real.one_le_rpow hz (by norm_num)
  simp only [U, temporalProductWeight, temporalSpatialFactor, pow_zero, one_mul,
    Real.rpow_zero, Real.rpow_neg_one, mul_one, inv_one, id_eq]
  exact (mul_le_mul_of_nonneg_right hW (inv_nonneg.mpr (japaneseBracket_pos _).le)).trans
    (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le
      (inv_nonneg.mpr (japaneseBracket_pos _).le)) hT₁)

variable [SFinite ν]

/-- Bound a finite Fourier operator after the first threshold shift. Each
term is estimated at its own order before transferring to the common order. -/
theorem temporalFourierOperator_memLp {ι : Type*} (J : Finset ι)
    (terms : ι → TemporalFourierTerm) {s s' κ B M R : ℝ} {n : ℕ} {v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hs : s < s') (hκ : 0 < κ) (hK : ∀ i, κ ≤ K i)
    (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hB₀ : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hm : ∀ j ∈ J, (terms j).order ≤ n)
    (hc : ∀ j ∈ J, (terms j).toTemporalFourierCoefficient.MomentBounds
      ν H S (terms j).order ((s' - s) * κ) B M R)
    (hv : MemLp L[s,0,0,0;v] 2 dν) :
    MemLp L[s',0,0,n;temporalFourierOperator J terms v] 2 dν ∧
      N[L[s',0,0,n;temporalFourierOperator J terms v]] ≤
        (∑ j ∈ J, (B + (2 : ℝ) ^ (8 + (terms j).order) * (M + R))) * N[L[s,0,0,0;v]] := by
  rw [Finset.sum_mul]
  unfold temporalFourierOperator
  apply temporalProductWeight_memLp_finsetSum hB J ht hh measurable_id hm
  intro j hj
  have hcj := hc j hj
  exact (smoothScheduleWeight_temporal_product hB ht hA hh hh₁ hδ hs hκ hK
    (by norm_num) (by norm_num) hB₀ hM hR
    (terms j).measurable_constant.aestronglyMeasurable (terms j).measurable_kernel
    (terms j).measurable_symbol
    (ha.and (hcj.mono fun a hca ↦ ⟨hca.1, fun x ↦ (terms j).norm_symbol_le (a, x)⟩))
    (hcj.mono fun _ hca ↦ hca.2) hv).2

/-- The second threshold shift through the cutoff preserves the input power
of the bracket and the inverse temporal scale. -/
theorem TemporalFourierCoefficient.applyCutoff_memLp (cutoff : TemporalFourierCoefficient)
    {s s' κ B M R r : ℝ} {n : ℕ} {v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hs : s < s') (hκ : 0 < κ) (hK : ∀ i, κ ≤ K i)
    (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hB₀ : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hrn : |r| + (n : ℝ) ≤ 4)
    (hc : cutoff.MomentBounds ν H S 0 ((s' - s) * κ) B M R)
    (hv : MemLp L[s,r,0,n;v] 2 dν) :
    MemLp L[s',r,0,n;cutoff.applyCutoff v] 2 dν ∧
      N[L[s',r,0,n;cutoff.applyCutoff v]] ≤ (B + (2 : ℝ) ^ (8 : ℕ) * (M + R)) * N[L[s,r,0,n;v]] := by
  have horder (u : ℝ) (z : ℝ × Space) : P[u,r,0,n] z = P[u,r,-(n : ℝ),0] z := by
    simpa only [Nat.add_zero, zero_sub] using
      temporalProductWeight_move_order (t := t) (K := K) (γ := γ) (δ := δ) (s := u)
        hB hh id 0 n 0 z (r := r) (q := 0)
  simp_rw [horder] at hv ⊢
  exact (smoothScheduleWeight_temporal_product hB ht hA hh hh₁ hδ hs hκ hK
    (k := 0) (m := 0) (by norm_num) (by rwa [abs_neg, Nat.abs_cast])
    hB₀ hM hR cutoff.measurable_constant.aestronglyMeasurable cutoff.measurable_kernel measurable_const
    (ha.and (hc.mono fun _ hca ↦ ⟨hca.1, fun _ ↦ by simp only [norm_one, pow_zero, le_refl]⟩))
    (hc.mono fun _ hca ↦ hca.2) hv).2

/-- The bounds (9.28) for the cutoff field, the divergence-in-time term with its minus sign, and the
remaining source. A single constant works for every Fourier input and source with the indicated
weighted norms. -/
theorem exists_temporalEquationProducts_bound {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) (cutoff : TemporalFourierCoefficient)
    (V₀ : ℝ → ℝ) {C_b sMid sOut κ B M R B₀ : ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hCb : 1 ≤ C_b) (hmid : C_b < sMid) (hout : sMid < sOut)
    (hκ : 0 < κ) (hK : ∀ i, κ ≤ K i) (ha : ∀ᵐ a ∂ν, 0 ≤ a)
    (hL : ∀ᵐ a ∂ν, 1 ≤ Real.log (H a)⁻¹)
    (hB₀ : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hV₀ : Measurable V₀) (hBpot : 0 ≤ B₀) (hVbound : ∀ a, |V₀ a| ≤ B₀)
    (hm₁ : ∀ j ∈ J₁, (T₁ j).order ≤ 1)
    (hmd : ∀ j ∈ Jd, (dtT₁ j).order ≤ 1)
    (hm₂ : ∀ j ∈ J₂, (T₂ j).order ≤ 2)
    (hc₁ : ∀ j ∈ J₁, (T₁ j).toTemporalFourierCoefficient.MomentBounds
      ν H S (T₁ j).order ((sMid - C_b) * κ) B M R)
    (hcd : ∀ j ∈ Jd, (dtT₁ j).toTemporalFourierCoefficient.MomentBounds
      ν H S (dtT₁ j).order ((sMid - C_b) * κ) B M R)
    (hc₂ : ∀ j ∈ J₂, (T₂ j).toTemporalFourierCoefficient.MomentBounds
      ν H S (T₂ j).order ((sMid - C_b) * κ) B M R)
    (hcχ : cutoff.MomentBounds ν H S 0 ((sOut - sMid) * κ) B M R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w F : ℝ × Space → ℂ},
      MemLp Q[C_b,0;w] 2 dν → MemLp (sourceX0Profile H W[C_b⁻¹] F) 2 dν →
      let g := cutoff.applyCutoff w
      let h₁ := -cutoff.applyCutoff (temporalFourierOperator J₁ T₁ w)
      let h₂ := cutoff.applyCutoff (F + temporalFourierOperator Jd dtT₁ w -
        temporalFourierOperator J₂ T₂ w - temporalEquationPotential H V₀ w)
      MemLp Q[sOut,0;g] 2 dν ∧ MemLp Q[sOut,1;h₁] 2 dν ∧
        MemLp Q[sOut,2;h₂] 2 dν ∧
        N[Q[sOut,0;g]] + N[Q[sOut,1;h₁]] + N[Q[sOut,2;h₂]] ≤
          C * (N[Q[C_b,0;w]] + sourceX0 dν H W[C_b⁻¹] F) := by
  let D := fun n : ℕ ↦ B + (2 : ℝ) ^ (8 + n) * (M + R)
  let D₁ := ∑ j ∈ J₁, D (T₁ j).order
  let Dd := ∑ j ∈ Jd, D (dtT₁ j).order
  let D₂ := ∑ j ∈ J₂, D (T₂ j).order
  have hD (n : ℕ) : 0 ≤ D n := by dsimp only [D]; positivity
  have hD₁ : 0 ≤ D₁ := Finset.sum_nonneg fun _ _ ↦ hD _
  have hDd : 0 ≤ Dd := Finset.sum_nonneg fun _ _ ↦ hD _
  have hD₂ : 0 ≤ D₂ := Finset.sum_nonneg fun _ _ ↦ hD _
  refine ⟨D 0 * (1 + D₁ + Dd + D₂ + B₀), by positivity, ?_⟩
  intro w F hw hF g h₁ h₂
  simp_rw [← temporalProductWeight_live_profile] at hw ⊢
  let Tw := temporalFourierOperator J₁ T₁ w
  let dTw := temporalFourierOperator Jd dtT₁ w
  let T₂w := temporalFourierOperator J₂ T₂ w
  let Vw := temporalEquationPotential H V₀ w
  let Rhs := F + dTw - T₂w - Vw
  let nw := N[L[C_b,0,0,0;w]]
  let nF := sourceX0 dν H W[C_b⁻¹] F
  have hK₀ (i : ℕ) : 0 ≤ K i := hκ.le.trans (hK i)
  have hCbplus : C_b⁻¹ ≤ sMid :=
    ((inv_le_one₀ (zero_lt_one.trans_le hCb)).2 hCb).trans (hCb.trans hmid.le)
  obtain ⟨hwm, hwmN⟩ := temporalProductWeight_memLp_of_le_threshold hB ht hh hδ hK₀ hmid.le hw
  obtain ⟨hTm, hTN⟩ := temporalFourierOperator_memLp hB J₁ T₁ ht hA hh hh₁ hδ
    hmid hκ hK ha hB₀ hM hR hm₁ hc₁ hw
  obtain ⟨hdm, hdN⟩ := temporalFourierOperator_memLp hB Jd dtT₁ ht hA hh hh₁ hδ
    hmid hκ hK ha hB₀ hM hR hmd hcd hw
  obtain ⟨hdm₂, hdN₂⟩ := temporalProductWeight_memLp_of_le_order hB ht hh measurable_id
    (by norm_num : (1 : ℕ) ≤ 2) hdm
  obtain ⟨hT₂m, hT₂N⟩ := temporalFourierOperator_memLp hB J₂ T₂ ht hA hh hh₁ hδ
    hmid hκ hK ha hB₀ hM hR hm₂ hc₂ hw
  obtain ⟨hVm, hVN⟩ := temporalProductWeight_potential_memLp hB ht hh hV₀ hBpot hVbound hwm
  obtain ⟨hFm, hFN⟩ := temporalProductWeight_memLp_of_sourceX0 hB ht hh hδ hK₀ hCbplus hL hF
  obtain ⟨hFm₂, hFN₂⟩ := temporalProductWeight_source_memLp hB ht hh measurable_id hFm
  have hRhs : L[sMid,0,0,2;Rhs] =
      L[sMid,0,0,2;F] + L[sMid,0,0,2;dTw] - L[sMid,0,0,2;T₂w] - L[sMid,0,0,2;Vw] := by
    funext z
    simp only [Rhs, Pi.sub_apply, Pi.add_apply, smul_sub, smul_add]
  have hRhsM : MemLp L[sMid,0,0,2;Rhs] 2 dν := by
    rw [hRhs]
    exact (((hFm₂.add hdm₂).sub hT₂m).sub hVm)
  have hRhsN : N[L[sMid,0,0,2;Rhs]] ≤ nF + (Dd + D₂ + B₀) * nw := by
    rw [hRhs]
    have hFdt := (lpNorm_add_le hFm₂ (g := L[sMid,0,0,2;dTw]) (by norm_num)).trans
      (add_le_add (hFN₂.trans hFN) (hdN₂.trans hdN))
    have hFdtT := (lpNorm_sub_le (hFm₂.add hdm₂) (g := L[sMid,0,0,2;T₂w]) (by norm_num)).trans
      (add_le_add hFdt hT₂N)
    have hVscaled := hVN.trans (mul_le_mul_of_nonneg_left hwmN hBpot)
    have hsum := (lpNorm_sub_le ((hFm₂.add hdm₂).sub hT₂m) (g := L[sMid,0,0,2;Vw])
      (by norm_num)).trans (add_le_add hFdtT hVscaled)
    simpa only [nF, nw, Dd, D₂, D, add_mul, add_assoc] using hsum
  obtain ⟨hgM, hgN⟩ := cutoff.applyCutoff_memLp hB ht hA hh hh₁ hδ hout hκ hK ha hB₀ hM hR
    (by norm_num : |(0 : ℝ)| + ((0 : ℕ) : ℝ) ≤ 4) hcχ hwm
  obtain ⟨h₁M, h₁N⟩ := cutoff.applyCutoff_memLp hB ht hA hh hh₁ hδ hout hκ hK ha hB₀ hM hR
    (by norm_num : |(0 : ℝ)| + ((1 : ℕ) : ℝ) ≤ 4) hcχ hTm
  obtain ⟨h₂M, h₂N⟩ := cutoff.applyCutoff_memLp hB ht hA hh hh₁ hδ hout hκ hK ha hB₀ hM hR
    (by norm_num : |(0 : ℝ)| + ((2 : ℕ) : ℝ) ≤ 4) hcχ hRhsM
  have hh₁neg : L[sOut,0,0,1;h₁] = -L[sOut,0,0,1;cutoff.applyCutoff Tw] := by
    funext z
    exact smul_neg _ _
  refine ⟨hgM, hh₁neg ▸ h₁M.neg, h₂M, ?_⟩
  rw [hh₁neg, lpNorm_neg]
  change _ ≤ D 0 * (1 + D₁ + Dd + D₂ + B₀) * (nw + nF)
  have hgBound := hgN.trans (mul_le_mul_of_nonneg_left hwmN (hD 0))
  have h₁Bound := h₁N.trans (mul_le_mul_of_nonneg_left hTN (hD 0))
  have h₂Bound := h₂N.trans (mul_le_mul_of_nonneg_left hRhsN (hD 0))
  refine (add_le_add (add_le_add hgBound h₁Bound) h₂Bound).trans ?_
  change D 0 * nw + D 0 * (D₁ * nw) + D 0 * (nF + (Dd + D₂ + B₀) * nw) ≤ _
  have hC : 1 ≤ 1 + D₁ + Dd + D₂ + B₀ := by linarith only [hD₁, hDd, hD₂, hBpot]
  calc
    _ = D 0 * ((1 + D₁ + Dd + D₂ + B₀) * nw + nF) := by ring
    _ ≤ D 0 * ((1 + D₁ + Dd + D₂ + B₀) * nw + (1 + D₁ + Dd + D₂ + B₀) * nF) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_left (show 0 ≤ nF from lpNorm_nonneg) hC)) (hD 0)
    _ = _ := by ring

end NLW
