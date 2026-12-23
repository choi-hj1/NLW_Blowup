module

public import NLW.Scalar.TemporalEquationProducts
public import NLW.Scalar.TemporalWeakEstimate
public import NLW.Scalar.JoinErrorOperator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Schedule-uniform temporal and low joining error estimates

The constants for the weak velocity and the low commutator are fixed before the
schedule and are expressed in terms of the quantitative spatial product bounds.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "N[" a ";" f "]" => lpNorm (f) 2 (sourceTailMeasure a)
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile (f))

/-- The spatial product constant for the three terms of the localized time
equation, using the moment bound at each term's differential order. -/
@[expose] noncomputable def temporalEquationProductsConstant {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) (B M R B₀ : ℝ) : ℝ :=
  let D (n : ℕ) := B + (2 : ℝ) ^ (8 + n) * (M + R)
  D 0 * (1 + (∑ j ∈ J₁, D (T₁ j).order) + (∑ j ∈ Jd, D (dtT₁ j).order) +
    (∑ j ∈ J₂, D (T₂ j).order) + B₀)

/-- The product constant is nonnegative for nonnegative coefficient bounds. -/
theorem temporalEquationProductsConstant_nonneg {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) {B M R B₀ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) :
    0 ≤ temporalEquationProductsConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀ := by
  unfold temporalEquationProductsConstant
  positivity

section Products

variable {A t K : ℕ → ℝ} {γ h δ : ℝ}
variable (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
variable {ν : Measure ℝ} [SFinite ν]

local notation "dν" => (ν.prod (volume : Measure Space))
local notation "H" => sourceScheduleScale h δ
local notation "S" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
local notation "W[" s "]" => (fun z : ℝ × Space ↦
  smoothScheduleWeight hB t K γ h δ s (Prod.fst z) (japaneseBracket (Prod.snd z)))
local notation "P[" s "," r "," q "," m "]" => temporalProductWeight hB t K γ h δ s id 0 r q m
local notation "L[" s "," r "," q "," m ";" v "]" => (fun z ↦ P[s,r,q,m] z • (v) z)
local notation "Pnorm[" f "]" => lpNorm (f) 2 dν
local notation "Q[" s "," m ";" v "]" => sourceTemporalWeightedProfile hB t K γ h δ s m (v)

/-- The localized temporal equation product estimate with a fixed coefficient. -/
theorem temporalEquationProducts_bound {ι₁ ιd ι₂ : Type*}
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
    ∀ {w F : ℝ × Space → ℂ},
      MemLp Q[C_b,0;w] 2 dν → MemLp (sourceX0Profile H W[C_b⁻¹] F) 2 dν →
      let g := cutoff.applyCutoff w
      let h₁ := -cutoff.applyCutoff (temporalFourierOperator J₁ T₁ w)
      let h₂ := cutoff.applyCutoff (F + temporalFourierOperator Jd dtT₁ w -
        temporalFourierOperator J₂ T₂ w - temporalEquationPotential H V₀ w)
      MemLp Q[sOut,0;g] 2 dν ∧ MemLp Q[sOut,1;h₁] 2 dν ∧
        MemLp Q[sOut,2;h₂] 2 dν ∧
        Pnorm[Q[sOut,0;g]] + Pnorm[Q[sOut,1;h₁]] + Pnorm[Q[sOut,2;h₂]] ≤
          temporalEquationProductsConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀ *
            (Pnorm[Q[C_b,0;w]] + sourceX0 dν H W[C_b⁻¹] F) := by
  let D := fun n : ℕ ↦ B + (2 : ℝ) ^ (8 + n) * (M + R)
  let D₁ := ∑ j ∈ J₁, D (T₁ j).order
  let Dd := ∑ j ∈ Jd, D (dtT₁ j).order
  let D₂ := ∑ j ∈ J₂, D (T₂ j).order
  have hD (n : ℕ) : 0 ≤ D n := by dsimp only [D]; positivity
  have hD₁ : 0 ≤ D₁ := Finset.sum_nonneg fun _ _ ↦ hD _
  have hDd : 0 ≤ Dd := Finset.sum_nonneg fun _ _ ↦ hD _
  have hD₂ : 0 ≤ D₂ := Finset.sum_nonneg fun _ _ ↦ hD _
  intro w F hw hF g h₁ h₂
  simp_rw [← temporalProductWeight_live_profile] at hw ⊢
  let Tw := temporalFourierOperator J₁ T₁ w
  let dTw := temporalFourierOperator Jd dtT₁ w
  let T₂w := temporalFourierOperator J₂ T₂ w
  let Vw := temporalEquationPotential H V₀ w
  let Rhs := F + dTw - T₂w - Vw
  let nw := Pnorm[L[C_b,0,0,0;w]]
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
  have hRhsN : Pnorm[L[sMid,0,0,2;Rhs]] ≤ nF + (Dd + D₂ + B₀) * nw := by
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


end Products

/-- The late-tail temporal estimate constant for an input estimate with constant one. -/
@[expose] noncomputable def joinTemporalConstant {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) (B M R B₀ : ℝ) : ℝ :=
  (1 + Real.sqrt 117936) * temporalEquationProductsConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀ * 2

/-- The schedule-independent temporal constant is nonnegative. -/
theorem joinTemporalConstant_nonneg {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) {B M R B₀ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) :
    0 ≤ joinTemporalConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀ := by
  have := temporalEquationProductsConstant_nonneg J₁ Jd J₂ T₁ dtT₁ T₂ hB hM hR hB₀
  unfold joinTemporalConstant
  positivity

/-- A common late start and explicit temporal constant for every valid schedule.
The weighted velocity is the weak derivative of the same localized field, in
the order-minus-two Fourier chart. Both weighted norms use threshold `2 * C_b`. -/
theorem exists_temporal_scheduled_estimate_uniform
    {ι₁ ιd ι₂ : Type*} (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) (cutoff : TemporalFourierCoefficient)
    (V₀ : ℝ → ℝ) {h δ C_b B M R B₀ b : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (hB₀ : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hV₀ : Measurable V₀) (hBpot : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hm₁ : ∀ j ∈ J₁, (T₁ j).order ≤ 1)
    (hmd : ∀ j ∈ Jd, (dtT₁ j).order ≤ 1)
    (hm₂ : ∀ j ∈ J₂, (T₂ j).order ≤ 2) :
    let C := joinTemporalConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀
    0 ≤ C ∧ ∃ T : ℝ, 0 ≤ T ∧ b ≤ T ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (sourceScheduleScale h δ x)⁻¹ ^ (1 / 16 : ℝ)) →
    let H := sourceScheduleScale h δ
    let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule
    let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ
    let Wplus := fun z : ST ↦
      smoothScheduleWeight hSchedule t K (100 * δ) h δ C_b⁻¹ z.1 (japaneseBracket z.2)
    (∀ j ∈ J₁, (T₁ j).toTemporalFourierCoefficient.MomentBounds
      ν[b] H S (T₁ j).order (C_b / 4) B M R) →
    (∀ j ∈ Jd, (dtT₁ j).toTemporalFourierCoefficient.MomentBounds
      ν[b] H S (dtT₁ j).order (C_b / 4) B M R) →
    (∀ j ∈ J₂, (T₂ j).toTemporalFourierCoefficient.MomentBounds
      ν[b] H S (T₂ j).order (C_b / 4) B M R) →
    cutoff.MomentBounds ν[b] H S 0 (C_b / 4) B M R →
      ∀ a, T ≤ a → ∀ {w F : ST → ℂ},
        MemLp (sourceX0Profile H Wplus F) 2 (sourceTailMeasure a) →
        MemLp (W C_b 0 w) 2 (sourceTailMeasure a) →
        N[a;W C_b 0 w] ≤ sourceX0 (sourceTailMeasure a) H Wplus F →
        let gF := cutoff.applyCutoff w
        let h₁F := -cutoff.applyCutoff (temporalFourierOperator J₁ T₁ w)
        let h₂F := cutoff.applyCutoff (F + temporalFourierOperator Jd dtT₁ w -
          temporalFourierOperator J₂ T₂ w - temporalEquationPotential H V₀ w)
        let g := chart[gF]
        let h₁ := chart[h₁F]
        let h₂ := chart[h₂F]
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x) →
        ∃ (c : L²) (G : ℝ → L²) (V : ST → ℂ),
          let v (x : ℝ) := h₁ x + (∫ y in a..x, h₂ y) + c
          Measurable V ∧
          (∀ᵐ x ∂ν[a], v x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) ∧
          (∀ r, a < r → MemLp v 2 (volume.restrict (Ioo a r))) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • g x) = -(∫ x, φ x • v x)) ∧
          G =ᵐ[ν[a]] g ∧
          (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
          (∀ᵐ x ∂ν[a], HasDerivAt G (v x) x) ∧
          MemLp (W (2 * C_b) 0 gF) 2 (sourceTailMeasure a) ∧
          MemLp (W (2 * C_b) 1 V) 2 (sourceTailMeasure a) ∧
          N[a;W (2 * C_b) 0 gF] + N[a;W (2 * C_b) 1 V] ≤
            C * sourceX0 (sourceTailMeasure a) H Wplus F := by
  intro C
  have hCp := temporalEquationProductsConstant_nonneg J₁ Jd J₂ T₁ dtT₁ T₂ hB₀ hM hR hBpot
  have hC : 0 ≤ C := joinTemporalConstant_nonneg J₁ Jd J₂ T₁ dtT₁ T₂ hB₀ hM hR hBpot
  let sMid := C_b + C_b / 4
  let s₂ := sMid + C_b / 4
  let s₁ := s₂ + C_b / 4
  have hmid : C_b < sMid := by dsimp only [sMid]; linarith only [hCb]
  have hout : sMid < s₂ := by dsimp only [s₂]; linarith only [hCb]
  have hs₂ : 0 < s₂ := by linarith only [hCb, hmid, hout]
  have hs₁s₂ : s₂ < s₁ := by dsimp only [s₁]; linarith only [hCb]
  have hs₁out : s₁ ≤ 2 * C_b := by dsimp only [s₁, s₂, sMid]; linarith only [hCb]
  have hγ : 0 ≤ 100 * δ := by positivity
  obtain ⟨T₀, hT₀, hEstimate⟩ := exists_weighted_temporal_estimate hh hδ hγ hs₂ hs₁s₂
  let T := max T₀ (max b ((1 - Real.log h⁻¹) / δ))
  have hT₀T : T₀ ≤ T := le_max_left _ _
  have hbT : b ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT : (1 - Real.log h⁻¹) / δ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hC, T, hT₀.trans hT₀T, hbT, ?_⟩
  intro A t K hSchedule ht hA hgap hK₀ hK hcap H S W Wplus hc₁ hcd hc₂ hcχ a ha
    w F hF hw hwN gF h₁F h₂F g h₁ h₂ hequation
  have ha₀ := (hT₀.trans hT₀T).trans ha
  have hLate : ∀ᵐ x ∂ν[a], 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (ha₀).trans (mem_Ioi.mp hx).le
  have hL : ∀ᵐ x ∂ν[a], 1 ≤ Real.log (H x)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := a))]
      with x hx
    have hxδ := (div_le_iff₀ hδ).mp ((hTT.trans ha).trans (mem_Ioi.mp hx).le)
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hxδ]
  have hKmin (i : ℕ) : 1 ≤ K i := by
    induction i with
    | zero => exact hK₀
    | succ i hi => exact (show 1 ≤ 2 * K i by linarith only [hi]).trans (hK i)
  have htail : ν[a] ≤ ν[b] := Measure.restrict_mono_set volume (Ioi_subset_Ioi (hbT.trans ha))
  have hr₁ : (sMid - C_b) * 1 = C_b / 4 := by dsimp only [sMid]; ring
  have hr₂ : (s₂ - sMid) * 1 = C_b / 4 := by dsimp only [s₂]; ring
  have hmom₁ (j) (hj : j ∈ J₁) :
      (T₁ j).toTemporalFourierCoefficient.MomentBounds ν[a] H S
        (T₁ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hc₁ j hj)
  have hmomd (j) (hj : j ∈ Jd) :
      (dtT₁ j).toTemporalFourierCoefficient.MomentBounds ν[a] H S
        (dtT₁ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hcd j hj)
  have hmom₂ (j) (hj : j ∈ J₂) :
      (T₂ j).toTemporalFourierCoefficient.MomentBounds ν[a] H S
        (T₂ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hc₂ j hj)
  have hmomχ : cutoff.MomentBounds ν[a] H S 0 ((s₂ - sMid) * 1) B M R := by
    rw [hr₂]
    exact ae_mono htail hcχ
  let Cp := temporalEquationProductsConstant J₁ Jd J₂ T₁ dtT₁ T₂ B M R B₀
  obtain ⟨hgF, h₁Lp, h₂Lp, hsum⟩ := temporalEquationProducts_bound (γ := 100 * δ)
    hSchedule J₁ Jd J₂ T₁ dtT₁ T₂ cutoff V₀ ht hA hh hh₁ hδ.le hCb hmid hout
    (by norm_num : (0 : ℝ) < 1) hKmin hLate hL hB₀ hM hR hV₀ hBpot hVbound
    hm₁ hmd hm₂ hmom₁ hmomd hmom₂ hmomχ hw hF
  have hg_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le
    ha₀ (by norm_num) hgF (Eventually.of_forall fun _ ↦ rfl)).1
  have h₁_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le
    ha₀ (by norm_num) h₁Lp (Eventually.of_forall fun _ ↦ rfl)).1
  have h₂_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le
    ha₀ (by norm_num) h₂Lp (Eventually.of_forall fun _ ↦ rfl)).1
  obtain ⟨c, G, V, hV, hrep, hloc, hweak, hG, hAC, hDeriv, houtLp⟩ :=
    hEstimate hSchedule ht hgap hK₀ hK hcap a (hT₀T.trans ha)
      hequation hg_rep h₁_rep h₂_rep hgF h₁Lp h₂Lp
  obtain ⟨hgOut, _, hVOut, _, htotal⟩ := houtLp (2 * C_b) hs₁out
  refine ⟨c, G, V, hV, hrep, hloc, hweak, hG, hAC, hDeriv, hgOut, hVOut, htotal.trans ?_⟩
  have hsum' : N[a;W s₂ 0 gF] + N[a;W s₂ 1 h₁F] + N[a;W s₂ 2 h₂F] ≤
      Cp * (N[a;W C_b 0 w] + sourceX0 (sourceTailMeasure a) H Wplus F) := hsum
  let ng := N[a;W s₂ 0 gF]
  let n₁ := N[a;W s₂ 1 h₁F]
  let n₂ := N[a;W s₂ 2 h₂F]
  let X := sourceX0 (sourceTailMeasure a) H Wplus F
  have hng : 0 ≤ ng := lpNorm_nonneg
  have hn₁ : 0 ≤ n₁ := lpNorm_nonneg
  have hn₂ : 0 ≤ n₂ := lpNorm_nonneg
  have hsum_nn : 0 ≤ ng + n₁ + n₂ := by positivity
  have hroot : Real.sqrt (432 * ng ^ 2 + 6912 * n₁ ^ 2 + 110592 * n₂ ^ 2) ≤
      Real.sqrt 117936 * (ng + n₁ + n₂) := by
    conv_rhs => rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 117936)]
    apply Real.sqrt_le_sqrt
    have hgSq := pow_le_pow_left₀ hng (show ng ≤ ng + n₁ + n₂ by linarith only [hn₁, hn₂]) 2
    have h₁Sq := pow_le_pow_left₀ hn₁ (show n₁ ≤ ng + n₁ + n₂ by linarith only [hng, hn₂]) 2
    have h₂Sq := pow_le_pow_left₀ hn₂ (show n₂ ≤ ng + n₁ + n₂ by linarith only [hng, hn₁]) 2
    linarith only [hgSq, h₁Sq, h₂Sq]
  calc
    ng + Real.sqrt (432 * ng ^ 2 + 6912 * n₁ ^ 2 + 110592 * n₂ ^ 2) ≤
        (1 + Real.sqrt 117936) * (ng + n₁ + n₂) := by
      rw [add_mul, one_mul]
      exact add_le_add (by linarith only [hn₁, hn₂]) hroot
    _ ≤ (1 + Real.sqrt 117936) * (Cp * (N[a;W C_b 0 w] + X)) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ ≤ (1 + Real.sqrt 117936) * (Cp * (X + X)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hwN le_rfl) hCp) (by positivity)
    _ = C * X := by
      dsimp only [C, joinTemporalConstant, Cp]
      ring

local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 (μ[a])
local notation "castB(" b ")" => (fun i a ↦ ((b i a : ℝ) : ℂ))

/-- The low joining commutator coefficient obtained from the cutoff Fourier
moment, the spatial comparison bound, and the temporal estimate constant. -/
@[expose] noncomputable def joinUniformCommConstant
    (χ : 𝓢(Space, ℂ)) (D Ctemporal : ℝ) : ℝ :=
  (8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) * D * Ctemporal

/-- The low joining error bound with the explicit temporal constant. Its
commutator coefficient and nonnegativity are available before the choice of
activation times, widths, or frequency thresholds. -/
theorem exists_joinLowError_operator_uniform {h δ C_b M N a₀ : ℝ}
    {ι₁ ιd ι₂ : Type*} (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) {Btemporal Mtemporal Rtemporal B₀ : ℝ}
    (hBtemporal : 0 ≤ Btemporal) (hMtemporal : 0 ≤ Mtemporal)
    (hRtemporal : 0 ≤ Rtemporal) (hB₀ : 0 ≤ B₀) (Ttemporal : ℝ)
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχreal : ∀ x, (χ x).im = 0) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁r : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (hU₁ : ∀ i, Measurable (U₁ i)) (hU₂ : ∀ i, Measurable (U₂ i))
    (hb₁r : ∀ i, Measurable (b₁r i)) (hb₂ : ∀ i, Measurable (b₂ i)) :
    let Ctemporal := joinTemporalConstant J₁ Jd J₂ T₁ dtT₁ T₂ Btemporal Mtemporal Rtemporal B₀
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁r i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let b₁ := fun (i : I₁) a ↦ joinTransportCoefficientScale i * b₁r i a
    ∀ (C : ℕ → ℝ), (∀ n, 0 ≤ C n) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    ∀ (B : Space → ℝ),
    (∀ᵐ a ∂ν[a₀], ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ castB(b₁) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ castB(b₁)) (a, z)‖ ≤ B z) →
    (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure) →
    (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) →
    ∃ (b : ℕ → ℝ) (T D : ℝ), (∀ i, b₀ i ≤ b i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (H[h, δ] T)⁻¹ ∧ 0 ≤ D ∧
      let Ccomm := joinUniformCommConstant χ D Ctemporal
      0 ≤ Ccomm ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, b i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ a ≥ max T Ttemporal,
        let H := H[h, δ]
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hB) K
          (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
        let decode := fun u : L[a] ↦ sourceDecode H f plus u
        let W := sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b)
        ∀ (g v : L[a] → ST → ℂ),
        (∀ (r s : ℝ) u w, g (r • u + s • w) =ᵐ[μ[a]] r • g u + s • g w) →
        (∀ (r s : ℝ) u w, v (r • u + s • w) =ᵐ[μ[a]] r • v u + s • v w) →
        (∀ u, joint_hermitian_ae μ[a] (decode u) →
          joint_hermitian_ae μ[a] (g u) ∧ joint_hermitian_ae μ[a] (v u)) →
        (∀ u, MemLp (W 0 (g u)) 2 μ[a] ∧ MemLp (W 1 (v u)) 2 μ[a] ∧
          lpNorm (W 0 (g u)) 2 μ[a] + lpNorm (W 1 (v u)) 2 μ[a] ≤
            Ctemporal * sourceX0 μ[a] H plus (decode u)) →
        ∃ E₁ : L[a] → ST → ℂ,
          (∀ u, Measurable (E₁ u) ∧
            E₁ u =ᵐ[μ[a]] joinLowError χ ρ h δ U₁ U₂ b₁r b₂ (g u) (v u)) ∧
          (∀ u w, E₁ (u + w) =ᵐ[μ[a]] E₁ u + E₁ w) ∧
          (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[μ[a]] r • E₁ u) ∧
          (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 μ[a]) ∧
          (∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 μ[a] ≤
            (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
              sourceX0 μ[a] H plus (decode u)) ∧
          (∀ u, joint_hermitian_ae μ[a] (decode u) → joint_hermitian_ae μ[a] (E₁ u)) := by
  intro Ctemporal c₁ c₂ b₁ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  have hCtemporal : 0 ≤ Ctemporal :=
    joinTemporalConstant_nonneg J₁ Jd J₂ T₁ dtT₁ T₂ hBtemporal hMtemporal hRtemporal hB₀
  obtain ⟨b, T, D, hb, hT, ha₀, hlog, hD, hError⟩ :=
    exists_joinLowError_operator χ ρ hρ hχreal hρeven hρreal b₀ hh hh₁ hδ hCb hM hN
      U₁ U₂ b₁r b₂ hU₁ hU₂ hb₁r hb₂ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  refine ⟨b, T, D, hb, hT, ha₀, hlog, hD, ?_⟩
  dsimp only
  refine ⟨mul_nonneg (mul_nonneg ?_ hD) hCtemporal, ?_⟩
  · exact mul_nonneg (by norm_num) (integral_nonneg fun ξ ↦
      mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _))
  · intro A t K ht hA hB hmono hb' hdelay
    exact (hError A t K ht hA hB hmono hb' hdelay Ttemporal Ctemporal hCtemporal).2

end NLW
