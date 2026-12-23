module

public import NLW.Scalar.TemporalEquationProducts
public import NLW.Scalar.TemporalWeakEstimate

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Scheduled localized time derivative at threshold `2 * C_b`

The time variable is the original time coordinate of the scalar equation.
The equation is tested in the order-minus-two Fourier chart.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "Ω[" a "]" => (Set.prod (Ioi a) (univ : Set Space))
local notation "N[" a ";" f "]" => lpNorm (f) 2 (sourceTailMeasure a)
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile (f))

private theorem sourceTailMeasure_restrict {b a : ℝ} (hba : b ≤ a) :
    (sourceTailMeasure b).restrict Ω[a] = sourceTailMeasure a := by
  change (sourceTailMeasure b).restrict (Ioi a ×ˢ (univ : Set Space)) = _
  rw [sourceTailMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hba), sourceTailMeasure]

private theorem memLp_indicator_sourceTail {b a : ℝ} (hba : b ≤ a) {U : ST → ℝ}
    {f : ST → ℂ} (hf : MemLp (fun z ↦ U z • f z) 2 (sourceTailMeasure a)) :
    MemLp (fun z ↦ U z • Ω[a].indicator f z) 2 (sourceTailMeasure b) ∧
      N[b;fun z ↦ U z • Ω[a].indicator f z] = N[a;fun z ↦ U z • f z] := by
  have hm : MeasurableSet Ω[a] := measurableSet_Ioi.prod MeasurableSet.univ
  have he : (fun z ↦ U z • Ω[a].indicator f z) = Ω[a].indicator (fun z ↦ U z • f z) := by
    funext z
    by_cases hz : z ∈ Ω[a]
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, smul_zero]
  rw [he, memLp_indicator_iff_restrict hm.nullMeasurableSet, sourceTailMeasure_restrict hba]
  refine ⟨hf, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
    sourceTailMeasure_restrict hba, toReal_eLpNorm]

private theorem memLp_sourceTail_of_eq {b a : ℝ} (hba : b ≤ a) {f g : ST → ℂ}
    (heq : ∀ z : ST, a < z.1 → f z = g z)
    (hg : MemLp g 2 (sourceTailMeasure b)) :
    MemLp f 2 (sourceTailMeasure a) ∧ N[a;f] ≤ N[b;g] := by
  have hle : sourceTailMeasure a ≤ sourceTailMeasure b :=
    sourceTailMeasure_restrict hba ▸ Measure.restrict_le_self
  have hae : f =ᵐ[sourceTailMeasure a] g := by
    rw [← sourceTailMeasure_restrict (le_rfl : a ≤ a)]
    exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun z hz ↦ heq z hz.1
  refine ⟨(hg.mono_measure hle).ae_eq hae.symm, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hae]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure g hle)

private theorem temporalFourierProduct_congr_slice {c₀ : ℝ → ℂ} {c p u v : ST → ℂ}
    {z : ST} (heq : ∀ ξ, u (z.1, ξ) = v (z.1, ξ)) :
    temporalFourierProduct c₀ c p u z = temporalFourierProduct c₀ c p v z := by
  have hz := heq z.2
  rw [Prod.mk.eta] at hz
  unfold temporalFourierProduct
  rw [hz, funext fun ξ ↦ congrArg (fun q ↦ p (z.1, ξ) * q) (heq ξ)]

private theorem temporalFourierOperator_congr_slice {ι : Type*} (J : Finset ι)
    (terms : ι → TemporalFourierTerm) {u v : ST → ℂ} {z : ST}
    (heq : ∀ ξ, u (z.1, ξ) = v (z.1, ξ)) :
    temporalFourierOperator J terms u z = temporalFourierOperator J terms v z := by
  unfold temporalFourierOperator
  exact Finset.sum_congr rfl fun _ _ ↦ temporalFourierProduct_congr_slice heq

private theorem temporalCutoff_congr_slice (cutoff : TemporalFourierCoefficient)
    {u v : ST → ℂ} {z : ST} (heq : ∀ ξ, u (z.1, ξ) = v (z.1, ξ)) :
    cutoff.applyCutoff u z = cutoff.applyCutoff v z :=
  temporalFourierProduct_congr_slice heq

/-- On a common late tail, the coefficient moments and the global `W₋` bound
give the localized field and weak velocity estimate at `2 * C_b`. The source
is measured in `X₀` with the plus threshold `C_b⁻¹`. The constant is uniform
over all later starting times and all sources with the given global bound.
The Bochner identity uses the canonical order-minus-two slices of the three
localized Fourier fields. The resulting representative is absolutely continuous
on each bounded interval of the tail, including its starting endpoint. -/
theorem exists_temporal_scheduled_estimate
    {ι₁ ιd ι₂ : Type*} (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) (cutoff : TemporalFourierCoefficient)
    (V₀ : ℝ → ℝ) {A t K : ℕ → ℝ} {h δ C_b B M R B₀ Cw b : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hK₀ : 1 ≤ K 0) (hK : ∀ i, 2 * K i ≤ K (i + 1))
    (hcap : ∀ i x, A i - Real.sqrt (A i) ≤ x →
      K i ≤ Real.log (sourceScheduleScale h δ x)⁻¹ ^ (1 / 16 : ℝ))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (hB₀ : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hV₀ : Measurable V₀) (hBpot : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hm₁ : ∀ j ∈ J₁, (T₁ j).order ≤ 1)
    (hmd : ∀ j ∈ Jd, (dtT₁ j).order ≤ 1)
    (hm₂ : ∀ j ∈ J₂, (T₂ j).order ≤ 2)
    (hCw : 0 ≤ Cw) :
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
    ∃ T C : ℝ, 0 ≤ T ∧ b ≤ T ∧ 0 ≤ C ∧
      ∀ a, T ≤ a → ∀ {w F : ST → ℂ},
        MemLp (sourceX0Profile H Wplus F) 2 (sourceTailMeasure a) →
        MemLp (W C_b 0 w) 2 (sourceTailMeasure a) →
        N[a;W C_b 0 w] ≤ Cw * sourceX0 (sourceTailMeasure a) H Wplus F →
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
  intro H S W Wplus hc₁ hcd hc₂ hcχ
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
  have hLate : ∀ᵐ x ∂ν[T], 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hT₀.trans hT₀T).trans (mem_Ioi.mp hx).le
  have hL : ∀ᵐ x ∂ν[T], 1 ≤ Real.log (H x)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := T))]
      with x hx
    have hxδ := (div_le_iff₀ hδ).mp (hTT.trans (mem_Ioi.mp hx).le)
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hxδ]
  have hKmin (i : ℕ) : 1 ≤ K i := by
    induction i with
    | zero => exact hK₀
    | succ i hi => exact (show 1 ≤ 2 * K i by linarith only [hi]).trans (hK i)
  have htail : ν[T] ≤ ν[b] := Measure.restrict_mono_set volume (Ioi_subset_Ioi hbT)
  have hr₁ : (sMid - C_b) * 1 = C_b / 4 := by dsimp only [sMid]; ring
  have hr₂ : (s₂ - sMid) * 1 = C_b / 4 := by dsimp only [s₂]; ring
  have hmom₁ (j) (hj : j ∈ J₁) :
      (T₁ j).toTemporalFourierCoefficient.MomentBounds ν[T] H S
        (T₁ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hc₁ j hj)
  have hmomd (j) (hj : j ∈ Jd) :
      (dtT₁ j).toTemporalFourierCoefficient.MomentBounds ν[T] H S
        (dtT₁ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hcd j hj)
  have hmom₂ (j) (hj : j ∈ J₂) :
      (T₂ j).toTemporalFourierCoefficient.MomentBounds ν[T] H S
        (T₂ j).order ((sMid - C_b) * 1) B M R := by
    rw [hr₁]
    exact ae_mono htail (hc₂ j hj)
  have hmomχ : cutoff.MomentBounds ν[T] H S 0 ((s₂ - sMid) * 1) B M R := by
    rw [hr₂]
    exact ae_mono htail hcχ
  obtain ⟨Cp, hCp, hproducts⟩ := exists_temporalEquationProducts_bound (γ := 100 * δ)
    hSchedule J₁ Jd J₂ T₁ dtT₁ T₂ cutoff V₀ ht hA hh hh₁ hδ.le hCb hmid hout
    (by norm_num : (0 : ℝ) < 1) hKmin hLate hL hB₀ hM hR hV₀ hBpot hVbound
    hm₁ hmd hm₂ hmom₁ hmomd hmom₂ hmomχ
  refine ⟨T, (1 + Real.sqrt 117936) * Cp * (Cw + 1), hT₀.trans hT₀T, hbT, by positivity, ?_⟩
  intro a ha w F hF hw hwN gF h₁F h₂F g h₁ h₂ hequation
  let we := Ω[a].indicator w
  let Fe := Ω[a].indicator F
  have hWform (f : ST → ℂ) : W C_b 0 f = fun z ↦
      smoothScheduleWeight hSchedule t K (100 * δ) h δ C_b z.1 (japaneseBracket z.2) • f z := by
    funext z
    simp only [W, sourceTemporalWeightedProfile, pow_zero, mul_one]
  have hFform (f : ST → ℂ) : sourceX0Profile H Wplus f = fun z ↦
      (sourceTimeWeight H z.1 * (Wplus z * (japaneseBracket z.2)⁻¹)) • f z := by
    funext z
    exact (mul_smul _ _ _).symm
  obtain ⟨hwe, hweN⟩ := memLp_indicator_sourceTail ha (f := w) (hWform w ▸ hw)
  obtain ⟨hFe, hFeN⟩ := memLp_indicator_sourceTail ha (f := F) (hFform F ▸ hF)
  have hFeLp : MemLp (sourceX0Profile H Wplus Fe) 2 (sourceTailMeasure T) := hFform Fe ▸ hFe
  have hFe_norm : sourceX0 (sourceTailMeasure T) H Wplus Fe =
      sourceX0 (sourceTailMeasure a) H Wplus F := by
    rw [sourceX0, sourceX0, hFform, hFform]
    exact hFeN
  have hwe' : MemLp (W C_b 0 we) 2 (sourceTailMeasure T) := hWform we ▸ hwe
  obtain ⟨hge, h₁e, h₂e, hsum⟩ := hproducts (w := we) (F := Fe) hwe' hFeLp
  have hwe_eq (z : ST) (hz : a < z.1) : we z = w z :=
    indicator_of_mem (s := Ω[a]) (a := z) ⟨hz, mem_univ _⟩ _
  have hFe_eq (z : ST) (hz : a < z.1) : Fe z = F z :=
    indicator_of_mem (s := Ω[a]) (a := z) ⟨hz, mem_univ _⟩ _
  let Rhs := F + temporalFourierOperator Jd dtT₁ w -
    temporalFourierOperator J₂ T₂ w - temporalEquationPotential H V₀ w
  let Rhse := Fe + temporalFourierOperator Jd dtT₁ we -
    temporalFourierOperator J₂ T₂ we - temporalEquationPotential H V₀ we
  have hRhs_eq (x : ℝ) (hx : a < x) (ξ : Space) : Rhs (x, ξ) = Rhse (x, ξ) := by
    have hd_eq := temporalFourierOperator_congr_slice Jd dtT₁ (z := (x, ξ))
      (fun η ↦ hwe_eq (x, η) hx)
    have h₂_eq := temporalFourierOperator_congr_slice J₂ T₂ (z := (x, ξ))
      (fun η ↦ hwe_eq (x, η) hx)
    simp only [Rhs, Rhse, Pi.sub_apply, Pi.add_apply, hFe_eq (x, ξ) hx, hd_eq, h₂_eq,
      temporalEquationPotential, hwe_eq (x, ξ) hx]
  obtain ⟨hgF, hgN⟩ := memLp_sourceTail_of_eq ha (f := W s₂ 0 gF) (fun z hz ↦ by
    simp only [W, sourceTemporalWeightedProfile, gF,
      temporalCutoff_congr_slice cutoff (z := z) (fun ξ ↦ (hwe_eq (z.1, ξ) hz).symm)]) hge
  obtain ⟨h₁Lp, h₁N⟩ := memLp_sourceTail_of_eq ha (f := W s₂ 1 h₁F) (fun z hz ↦ by
    simp only [W, sourceTemporalWeightedProfile, h₁F, Pi.neg_apply,
      temporalCutoff_congr_slice cutoff (z := z) (fun ξ ↦ temporalFourierOperator_congr_slice J₁ T₁
        (z := (z.1, ξ)) (fun η ↦ (hwe_eq (z.1, η) hz).symm))]) h₁e
  obtain ⟨h₂Lp, h₂N⟩ := memLp_sourceTail_of_eq ha (f := W s₂ 2 h₂F) (fun z hz ↦ by
    change W s₂ 2 (cutoff.applyCutoff Rhs) z = W s₂ 2 (cutoff.applyCutoff Rhse) z
    simp only [W, sourceTemporalWeightedProfile, temporalCutoff_congr_slice cutoff
      (z := z) (hRhs_eq z.1 hz)]) h₂e
  have hwe_norm : N[T;W C_b 0 we] = N[a;W C_b 0 w] := by
    rw [hWform, hWform]
    exact hweN
  have hsum' : N[a;W s₂ 0 gF] + N[a;W s₂ 1 h₁F] + N[a;W s₂ 2 h₂F] ≤
      Cp * (N[a;W C_b 0 w] + sourceX0 (sourceTailMeasure a) H Wplus F) := by
    refine (add_le_add (add_le_add hgN h₁N) h₂N).trans ?_
    change _ ≤ Cp * (N[T;W C_b 0 we] + sourceX0 (sourceTailMeasure T) H Wplus Fe) at hsum
    rwa [hwe_norm, hFe_norm] at hsum
  have ha₀ := (hT₀.trans hT₀T).trans ha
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
    _ ≤ (1 + Real.sqrt 117936) * (Cp * ((Cw + 1) * X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hCp
      rw [add_mul, one_mul]
      exact add_le_add hwN le_rfl
    _ = (1 + Real.sqrt 117936) * Cp * (Cw + 1) * X := by ring

end NLW
