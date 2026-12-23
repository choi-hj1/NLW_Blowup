module

public import NLW.Acoustic.TimeLineOutwardExtReflect
public import NLW.Acoustic.GraphCarrierDilationApproximation
public import NLW.Acoustic.AcousticLineExhaustion

import all NLW.Acoustic.GraphCarrierDilationApproximation
import all NLW.Acoustic.GraphCarrierInverseBridge
import all NLW.Acoustic.AcousticLineExhaustion

/-! # Extension of a source jet from a time segment

Theorem 3(ii). The directional solve on a chart depends on the source on the segment `|t| < T₁`
only, while the torus solve needs a source which vanishes near the ends of the chart. The
restriction of a weak jet to the segment is extended to a weak jet supported in a slightly longer
segment, with a bound by the restricted jet alone and a constant independent of `T₁`, for `T₁ = n +
1`, `n : ℕ`, uniformly in `n`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)

section Smoothing

/-- Section 6.5: a weak jet on the cylinder over a ball is the strong `L²` limit, in every entry, of
smooth families which satisfy the classical derivative relations on the cylinder. -/
theorem exists_timeLineOutwardExt_smooth_jets {k : ℕ} {R : ℝ} (hR : 0 < R)
    (u : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hu : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (u a) (u b)) :
    ∃ f : ℕ → AcousticMultiIndex k → ST → ℝ, (∀ n a, ContDiff ℝ ∞ (f n a)) ∧
      (∀ n (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
        EqOn (spacetimeBasisPartial i (f n a)) (f n b) (Ω[R])) ∧
      ∀ a, Tendsto (fun n ↦ eLpNorm (f n a - (u a : ST → ℝ)) 2 (volume.restrict (Ω[R]))) atTop
        (𝓝 0) := by
  let s (n : ℕ) := ((n : ℝ) + 2)⁻¹
  let P := min R 1 / 2
  let η (n : ℕ) := P * (s n) ^ 2
  have hs n : 0 < s n := by dsimp [s]; positivity
  have hs₁ n : s n ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hs₀ : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hP : 0 < P := half_pos (lt_min hR zero_lt_one)
  have hP₁ : P ≤ 1 :=
    (div_le_div_of_nonneg_right (min_le_right R 1) (by norm_num)).trans (by norm_num)
  have hPR : P < R := (half_lt_self (lt_min hR zero_lt_one)).trans_le (min_le_left ..)
  have hη n : 0 < η n := mul_pos hP (pow_pos (hs n) _)
  have hη₁ n : η n ≤ 1 :=
    (mul_le_of_le_one_right hP.le (pow_le_one₀ (hs n).le (hs₁ n))).trans hP₁
  have hηR n : η n < s n * R := by
    dsimp [η]
    rw [pow_two, ← mul_assoc, mul_comm (s n) R]
    exact mul_lt_mul_of_pos_right ((mul_le_of_le_one_right hP.le (hs₁ n)).trans_lt hPR) (hs n)
  have hη₀ : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (tendsto_const_nhds (x := P)).mul (hs₀.pow 2)
  choose v ρ hv _ hρ hc hn hm hsup hf hrow using fun n ↦
    exists_smooth_acousticSegmentJet_spatial_dilation (hs n) (hη n) (hηR n) u hu
  let c (n : ℕ) : ℝ := (1 + s n)⁻¹
  have hc0 n : 0 < c n := by have := hs n; dsimp [c]; positivity
  have hc1 n : c n ≤ 1 := inv_le_one₀ (by have := hs n; positivity) |>.mpr
    (by linarith only [hs n])
  have hct : Tendsto c atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hs₀).inv₀ (by norm_num)
    simpa [c] using h
  let f (n : ℕ) (a : AcousticMultiIndex k) : ST → ℝ :=
    (carrierCylinder (R / c n)).indicator (v n a) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n
  refine ⟨f, hf, fun n a b i hab ↦
    (hrow n a b i hab).mono (prod_mono_right Metric.ball_subset_closedBall), fun a ↦ ?_⟩
  let g : ST → ℝ := (carrierCylinder R).indicator (u a)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict (carrierCylinder_measurable R).nullMeasurableSet).mpr
      (Lp.memLp (u a))
  let Tg (n : ℕ) : ST → ℝ := (fun z : ST ↦ g (z.1, (1 + s n)⁻¹ • z.2))
    ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n
  have hlim : Tendsto (fun n ↦ eLpNorm (Tg n - g) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_acoustic_dilation_convolution_sub hs hs₁ hs₀ hη₁ hη₀ hρ hc hn hm hsup hg
  have hfT (n : ℕ) : f n a = c n ^ a.spatialOrder • Tg n := by
    funext z
    have he := (ae_restrict_iff' (carrierCylinder_measurable (R / c n))).mp (hv n a)
    rw [Pi.smul_apply, smul_eq_mul]
    change (∫ y, (carrierCylinder (R / c n)).indicator (v n a) y * ρ n (z - y)) =
      c n ^ a.spatialOrder * ∫ y, g (y.1, c n • y.2) * ρ n (z - y)
    rw [← integral_const_mul]
    refine integral_congr_ae (he.mono fun y hy ↦ ?_)
    have hpre : ((y.1, c n • y.2) : ST) ∈ carrierCylinder R ↔ y ∈ carrierCylinder (R / c n) :=
      Set.ext_iff.mp (carrierDilation_preimage (c n) (hc0 n) R) y
    change (carrierCylinder (R / c n)).indicator (v n a) y * ρ n (z - y) =
      c n ^ a.spatialOrder * (g (y.1, c n • y.2) * ρ n (z - y))
    by_cases hy' : y ∈ carrierCylinder (R / c n)
    · rw [indicator_of_mem hy', hy hy']
      change c n ^ a.spatialOrder * u a (y.1, c n • y.2) * ρ n (z - y) =
        c n ^ a.spatialOrder * ((carrierCylinder R).indicator (u a) (y.1, c n • y.2) * ρ n (z - y))
      rw [indicator_of_mem (hpre.mpr hy'), mul_assoc]
    · rw [indicator_of_notMem hy']
      change 0 * ρ n (z - y) = c n ^ a.spatialOrder *
        ((carrierCylinder R).indicator (u a) (y.1, c n • y.2) * ρ n (z - y))
      rw [indicator_of_notMem (mt hpre.mp hy')]
      ring
  have hbound (n : ℕ) : eLpNorm (f n a - (u a : ST → ℝ)) 2 (volume.restrict (Ω[R])) ≤
      eLpNorm (Tg n - g) 2 volume +
        ENNReal.ofReal |c n ^ a.spatialOrder - 1| * eLpNorm g 2 volume := by
    have he : (f n a - (u a : ST → ℝ)) =ᵐ[volume.restrict (Ω[R])] f n a - g := by
      filter_upwards [ae_restrict_mem (carrierCylinder_measurable R)] with z hz
      change f n a z - u a z = f n a z - (carrierCylinder R).indicator (u a) z
      rw [indicator_of_mem (show z ∈ carrierCylinder R from hz)]
    rw [eLpNorm_congr_ae he]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hsplit : f n a - g =
        c n ^ a.spatialOrder • (Tg n - g) + (c n ^ a.spatialOrder - 1) • g := by
      rw [hfT n]
      funext z
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_const_smul_le.trans ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (hc0 n).le _)]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ (hc0 n).le (hc1 n)))
    · refine eLpNorm_const_smul_le.trans_eq ?_
      rw [Real.eNorm_eq_ofReal_abs]
  have hcoef : Tendsto (fun n ↦ ENNReal.ofReal |c n ^ a.spatialOrder - 1| * eLpNorm g 2 volume)
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ |c n ^ a.spatialOrder - 1|) atTop (𝓝 0) := by
      simpa using ((hct.pow a.spatialOrder).sub_const 1).abs
    have h₂ := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h₁)
      (Or.inr hg.eLpNorm_ne_top : _ ∨ eLpNorm g 2 volume ≠ (⊤ : ℝ≥0∞))
    simpa using h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hcoef) (fun _ ↦ zero_le) hbound

end Smoothing

section Identification

private theorem ae_eq_of_segment_tests {O Ω : Set ST} (hO : IsOpen O) (hsub : O ⊆ Ω)
    {V w : ST → ℝ} (hV : MemLp V 2 (volume.restrict Ω)) (hw : MemLp w 2 (volume.restrict O))
    (h : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ z, V z * φ z ∂volume.restrict Ω) = ∫ z, w z * φ z ∂volume.restrict O) :
    V =ᵐ[volume.restrict O] w := by
  have hV' : MemLp V 2 (volume.restrict O) :=
    hV.mono_measure (Measure.restrict_mono_set _ hsub)
  have hl : LocallyIntegrableOn (fun z ↦ V z - w z) O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hV'.locallyIntegrable one_le_two).sub (hw.locallyIntegrable one_le_two))
  have he : ∀ᵐ z ∂volume, z ∈ O → V z - w z = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro φ hφ hc hs
    have hφO : Function.support φ ⊆ O := (subset_tsupport _).trans hs
    have hφ₂ : MemLp φ 2 (volume.restrict O) := hφ.continuous.memLp_of_hasCompactSupport hc
    have hr {S : Set ST} (hS : O ⊆ S) (q : ST → ℝ) :
        (∫ z, q z * φ z ∂volume.restrict S) = ∫ z, q z * φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        mul_eq_zero_of_right _ (Function.notMem_support.mp fun h' ↦ hz (hS (hφO h')))
    have hval : (∫ z, V z * φ z ∂volume.restrict O) = ∫ z, w z * φ z ∂volume.restrict O := by
      rw [hr Subset.rfl V, ← hr hsub V]
      exact h φ hφ hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O)
      (fun z hz ↦ smul_eq_zero_of_left (Function.notMem_support.mp (fun h' ↦ hz (hφO h'))) _)]
    simp only [smul_eq_mul, mul_comm (φ _), sub_mul]
    have hVi : Integrable (fun z ↦ V z * φ z) (volume.restrict O) := hV'.integrable_mul hφ₂
    have hwi : Integrable (fun z ↦ w z * φ z) (volume.restrict O) := hw.integrable_mul hφ₂
    rw [integral_sub hVi hwi, hval, sub_self]
  exact ((ae_restrict_iff' hO.measurableSet).mpr he).mono fun z hz ↦ sub_eq_zero.mp hz

private theorem segment_rows_zero {k : ℕ} {I : Set ℝ} {B : Set Space} (Ω : Set ST)
    (a b : AcousticMultiIndex k) (i : Fin 4) :
    AcousticSegmentIBP Ω i ((0 : AcousticSegmentJet k I B) a) ((0 : AcousticSegmentJet k I B) b) := by
  intro φ _ _ _
  have h (c : AcousticMultiIndex k) (q : ST → ℝ) :
      (∫ z, (0 : AcousticSegmentJet k I B) c z * q z ∂volume.restrict (I ×ˢ B)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (I ×ˢ B))] with z hz
    change ((0 : Lp ℝ 2 (volume.restrict (I ×ˢ B))) : ST → ℝ) z * q z = 0
    rw [hz, Pi.zero_apply, zero_mul]
  rw [h, h, neg_zero]

/-- Vanishing of the zeroth entry on an open time set passes to all entries. -/
private theorem segment_entries_eq_zero {k : ℕ} {R : ℝ} (hR : 0 < R) {J : Set ℝ} (hJ : IsOpen J)
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hG : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (G a) (G b))
    (hzero : (G (AcousticMultiIndex.zero k) : ST → ℝ)
      =ᵐ[volume.restrict (J ×ˢ Metric.ball (0 : Space) R)] fun _ ↦ 0) (a : AcousticMultiIndex k) :
    (G a : ST → ℝ) =ᵐ[volume.restrict (J ×ˢ Metric.ball (0 : Space) R)] fun _ ↦ 0 := by
  obtain ⟨_, _, hamb⟩ := exists_ambient_acousticJet_of_ball k hR
  obtain ⟨W, hW, hW0, _⟩ := hamb G hG
  have hsub : volume.restrict (J ×ˢ Metric.ball (0 : Space) R) ≤ volume.restrict (Ω[R]) :=
    Measure.restrict_mono_set _ (prod_mono (subset_univ _) Subset.rfl)
  have h₁ := ae_eq_acousticJet_of_ae_eq_zero_entry (isOpen_univ.prod Metric.isOpen_ball) G W hG hW
    hW0 a
  have hz (c : AcousticMultiIndex k) :
      ((0 : AcousticSegmentJet k J (Metric.ball (0 : Space) R)) c : ST → ℝ)
        =ᵐ[volume.restrict (J ×ˢ Metric.ball (0 : Space) R)] fun _ ↦ 0 :=
    Lp.coeFn_zero ℝ 2 _
  have hW0' : (W (AcousticMultiIndex.zero k) : ST → ℝ)
      =ᵐ[volume.restrict (J ×ˢ Metric.ball (0 : Space) R)]
        (0 : AcousticSegmentJet k J (Metric.ball (0 : Space) R)) (AcousticMultiIndex.zero k) :=
    ((hW0.filter_mono (ae_mono hsub)).trans hzero).trans (hz _).symm
  have h₂ := ae_eq_acousticJet_of_ae_eq_zero_entry (hJ.prod Metric.isOpen_ball)
    (0 : AcousticSegmentJet k J (Metric.ball (0 : Space) R)) W
    (fun a b i _ ↦ segment_rows_zero _ a b i) hW hW0' a
  exact ((h₁.filter_mono (ae_mono hsub)).symm.trans h₂).trans (hz a)

end Identification

private theorem eLpNorm_iteratedFDeriv_le_sum_entries {k : ℕ} {R : ℝ}
    (f : AcousticMultiIndex k → ST → ℝ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hr : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      EqOn (spacetimeBasisPartial i (f a)) (f b) (Ω[R]))
    {J : Set ℝ} (hJ : MeasurableSet J) {j : ℕ} (hj : j ≤ k) :
    eLpNorm (iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k))) 2
        (volume.restrict (J ×ˢ Metric.ball (0 : Space) R)) ≤
      ENNReal.ofReal ((max 1 ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ * 4) ^ k) *
        ∑ a, eLpNorm (f a) 2 (volume.restrict (J ×ˢ Metric.ball (0 : Space) R)) := by
  classical
  let μ := (volume : Measure ST).restrict (J ×ˢ Metric.ball (0 : Space) R)
  let β := ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖
  let K : ℝ := (max 1 β * 4) ^ k
  have hK : 0 ≤ K := by positivity
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  choose a _ he using fun p ↦ carrier_frechet_coordinate_entry hΩ f hf hr hj p
  let m (b : AcousticMultiIndex k) := fun z ↦ ‖f b z‖
  have hdom : ∀ᵐ z ∂μ, ‖iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) z‖ ≤
      (K • ∑ b, m b) z := by
    filter_upwards [ae_restrict_mem (hJ.prod Metric.isOpen_ball.measurableSet)] with z hz
    have hz' : z ∈ Ω[R] := ⟨mem_univ _, hz.2⟩
    refine (carrier_multilinear_norm_le _).trans ?_
    have hle : ∑ p : Fin j → Fin 4, ‖iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) z
        (fun l ↦ spacetimeBasisDirection (p l))‖ ≤ 4 ^ j * ∑ b, m b z := by
      refine (Finset.sum_le_sum (g := fun _ ↦ ∑ b, m b z) fun p _ ↦ ?_).trans_eq ?_
      · have hp : iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) z
            (fun l ↦ spacetimeBasisDirection (p l)) = f (a p) z := he p hz'
        rw [hp]
        exact Finset.single_le_sum (f := fun b ↦ m b z) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ (a p))
      · simp [nsmul_eq_mul]
    have hS : 0 ≤ ∑ b, m b z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    calc β ^ j * _ ≤ β ^ j * (4 ^ j * ∑ b, m b z) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)
      _ = (β * 4) ^ j * ∑ b, m b z := by rw [mul_pow, mul_assoc]
      _ ≤ (max 1 β * 4) ^ j * ∑ b, m b z := by
          gcongr
          exact le_max_right _ _
      _ ≤ K * ∑ b, m b z := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ hj) hS
          linarith only [le_max_left (1 : ℝ) β]
  have hcont : Continuous (iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k))) :=
    (hf _).continuous_iteratedFDeriv (by simp)
  refine (eLpNorm_mono_ae_real hcont.aestronglyMeasurable hdom).trans ?_
  refine (eLpNorm_const_smul_le (f := ∑ b, m b) (c := K)).trans ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hK]
  refine mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans ?_) _
  exact Finset.sum_le_sum fun b _ ↦ (eLpNorm_norm _ (hf b).continuous.aestronglyMeasurable).le

/-- Theorem 3(ii): the restriction of a weak jet to the segment `|t| < n + 1` extends to a weak jet
on the whole cylinder which vanishes for `|t| > n + 3/2`. The bound uses only the restricted jet,
and the constant is the same for all `n`. -/
theorem exists_timeLineOutwardExt_segment_extension (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (F : AcousticSegmentJet k univ (Metric.ball (0 : Space) R)),
      (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[R]) i (F a) (F b)) →
      ∃ G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (G a) (G b)) ∧
        (G (AcousticMultiIndex.zero k) : ST → ℝ)
          =ᵐ[volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) R)] F (AcousticMultiIndex.zero k) ∧
        (∀ a, (G a : ST → ℝ) =ᵐ[volume.restrict
          ({t : ℝ | (n : ℝ) + 1 + 1 / 2 < |t|} ×ˢ Metric.ball (0 : Space) R)] fun _ ↦ 0) ∧
        ‖G‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F‖ := by
  classical
  let B := Metric.ball (0 : Space) R
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨A, hA, hjet⟩ := exists_acousticSegmentJet_of_frechet (I := (univ : Set ℝ)) (B := B) hΩ k
  obtain ⟨D, hD⟩ := exists_timeLineOutwardExt_smooth_extension k
  let K : ℝ := (max 1 ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ * 4) ^ k
  have hK : 0 ≤ K := by positivity
  let q : ℕ := Fintype.card (AcousticMultiIndex k)
  let E : ℝ := D * ((k + 1 : ℕ) * (K * (q + 1 : ℕ)))
  have hE : 0 ≤ E := by positivity
  refine ⟨A * E, mul_nonneg hA hE, fun n F hF ↦ ?_⟩
  let o := AcousticMultiIndex.zero k
  let J' : Set ℝ := {t : ℝ | (n : ℝ) + 1 + 1 / 2 < |t|}
  have hJ' : IsOpen J' := isOpen_lt continuous_const continuous_abs
  let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
  have hIsub : I[n] ×ˢ B ⊆ Ω[R] := prod_mono (subset_univ _) Subset.rfl
  have hJsub : J' ×ˢ B ⊆ Ω[R] := prod_mono (subset_univ _) Subset.rfl
  have hFs (a : AcousticMultiIndex k) : (Fs a : ST → ℝ) =ᵐ[volume.restrict (I[n] ×ˢ B)] F a :=
    acousticRestrictJet_apply_ae Metric.isOpen_ball.measurableSet F a
  rcases (norm_nonneg Fs).eq_or_lt with h0 | hpos
  · refine ⟨0, fun a b i _ ↦ segment_rows_zero _ a b i, ?_, fun a ↦ ?_, ?_⟩
    · have hz : ‖Fs o‖ = 0 :=
        le_antisymm ((PiLp.norm_apply_le Fs o).trans_eq h0.symm) (norm_nonneg _)
      have hz' : (Fs o : ST → ℝ) =ᵐ[volume.restrict (I[n] ×ˢ B)] fun _ ↦ 0 := by
        rw [norm_eq_zero.mp hz]
        exact Lp.coeFn_zero ℝ 2 _
      have h₁ : ((0 : AcousticSegmentJet k univ B) o : ST → ℝ) =ᵐ[volume.restrict (Ω[R])]
          fun _ ↦ 0 := Lp.coeFn_zero ℝ 2 _
      exact (h₁.filter_mono (ae_mono (Measure.restrict_mono_set _ hIsub))).trans
        (hz'.symm.trans (hFs o))
    · have h₁ : ((0 : AcousticSegmentJet k univ B) a : ST → ℝ) =ᵐ[volume.restrict (Ω[R])]
          fun _ ↦ 0 := Lp.coeFn_zero ℝ 2 _
      exact h₁.filter_mono (ae_mono (Measure.restrict_mono_set _ hJsub))
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hA hE) (norm_nonneg _)
  let M : ℝ := E * ‖Fs‖
  have hM : 0 ≤ M := mul_nonneg hE hpos.le
  let T : ℝ := (n : ℝ) + 1
  have hT : 1 ≤ T := by simp [T]
  obtain ⟨f, hf, hrow, hlim⟩ := exists_timeLineOutwardExt_smooth_jets hR F hF
  let e (m : ℕ) : ℝ≥0∞ := ∑ a, eLpNorm (f m a - (F a : ST → ℝ)) 2 (volume.restrict (Ω[R]))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ ↦ hlim a
  have hev : ∀ᶠ m in atTop, e m ≤ ENNReal.ofReal ‖Fs‖ :=
    ENNReal.tendsto_nhds_zero.mp he _ (ENNReal.ofReal_pos.mpr hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hμI : (volume : Measure ST).restrict (Icc (-T) T ×ˢ B) = volume.restrict (I[n] ×ˢ B) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Real.ball_eq_Ioo, zero_sub, zero_add, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hentry (m : ℕ) (hm : N ≤ m) :
      ∑ a, eLpNorm (f m a) 2 (volume.restrict (Icc (-T) T ×ˢ B)) ≤
        ENNReal.ofReal ((q + 1 : ℕ) * ‖Fs‖) := by
    have h₁ (a : AcousticMultiIndex k) :
        eLpNorm (f m a) 2 (volume.restrict (Icc (-T) T ×ˢ B)) ≤
          ENNReal.ofReal ‖Fs‖ +
            eLpNorm (f m a - (F a : ST → ℝ)) 2 (volume.restrict (Ω[R])) := by
      rw [hμI]
      have hsplit : f m a = (F a : ST → ℝ) + (f m a - (F a : ST → ℝ)) := by
        rw [add_sub_cancel]
      conv_lhs => rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hIsub)))
      rw [← eLpNorm_congr_ae (hFs a), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (Fs a)),
        ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le Fs a)
    refine (Finset.sum_le_sum fun a _ ↦ h₁ a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    refine (add_le_add_right (hN m hm) _).trans_eq ?_
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ENNReal.ofReal_add (by positivity) hpos.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  choose g hg hgeq hgzero hgb using fun m : ℕ ↦
    hD T hT B (f (m + N) o) ((hf (m + N) o).of_le (by simp))
  have hgM (m j : ℕ) (hj : j ≤ k) :
      eLpNorm (iteratedFDeriv ℝ j (g m)) 2 (volume.restrict (Ω[R])) ≤ ENNReal.ofReal M := by
    refine (hgb m j hj).trans ?_
    have h₂ (l : Fin (k + 1)) : eLpNorm (iteratedFDeriv ℝ l.val (f (m + N) o)) 2
        (volume.restrict (Icc (-T) T ×ˢ B)) ≤ ENNReal.ofReal (K * ((q + 1 : ℕ) * ‖Fs‖)) := by
      refine (eLpNorm_iteratedFDeriv_le_sum_entries (f (m + N)) (hf _) (hrow _) measurableSet_Icc
        (Nat.le_of_lt_succ l.isLt)).trans ?_
      rw [ENNReal.ofReal_mul hK]
      exact mul_le_mul_right (hentry _ (Nat.le_add_left _ _)) _
    refine (mul_le_mul_right (Finset.sum_le_sum fun l _ ↦ h₂ l) _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hME : M = D * ((k + 1 : ℕ) * (K * ((q + 1 : ℕ) * ‖Fs‖))) := by
      dsimp only [M, E]
      ring
    rw [hME, ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  have hgL (m j : ℕ) (hj : j ≤ k) :
      MemLp (iteratedFDerivWithin ℝ j (g m) (Ω[R])) 2 (volume.restrict (Ω[R])) ∧
      lpNorm (iteratedFDerivWithin ℝ j (g m) (Ω[R])) 2 (volume.restrict (Ω[R])) ≤ M := by
    have hae : iteratedFDerivWithin ℝ j (g m) (Ω[R]) =ᵐ[volume.restrict (Ω[R])]
        iteratedFDeriv ℝ j (g m) :=
      (ae_restrict_mem hΩ.measurableSet).mono (iteratedFDerivWithin_of_isOpen j hΩ)
    have hb : eLpNorm (iteratedFDerivWithin ℝ j (g m) (Ω[R])) 2 (volume.restrict (Ω[R])) ≤
        ENNReal.ofReal M := by
      rw [eLpNorm_congr_ae hae]
      exact hgM m j hj
    have hsm : AEStronglyMeasurable (iteratedFDerivWithin ℝ j (g m) (Ω[R]))
        (volume.restrict (Ω[R])) :=
      ((hg m).continuous_iteratedFDeriv (Nat.cast_le.mpr hj)).aestronglyMeasurable.congr hae.symm
    refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top), ?_⟩
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hM]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  choose U hUrow hUzero hUnorm using fun m ↦ hjet (hg m).contDiffOn hM (hgL m)
  obtain ⟨l, V, hl, hla, hV, hweak⟩ := exists_weak_limit_of_eventually_norm_le
    (Eventually.of_forall hUnorm : ∀ᶠ m in atTop, ‖U m‖ ≤ A * M)
  have hVrow (a b : AcousticMultiIndex k) (i : Fin 4) (hab : a.IsSuccessor b i) :
      AcousticSegmentIBP (Ω[R]) i (V a) (V b) :=
    acousticSegmentIBP_of_tendsto_weak hweak (Eventually.of_forall fun m ↦ hUrow m a b i hab)
  have htest {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      Tendsto (fun m ↦ ∫ z, g m z * φ z ∂volume.restrict (Ω[R])) l
        (𝓝 (∫ z, V o z * φ z ∂volume.restrict (Ω[R]))) := by
    refine (tendsto_acoustic_test (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ o) hweak)
      (hφ.continuous.memLp_of_hasCompactSupport hc)).congr fun m ↦ ?_
    exact integral_congr_ae ((hUzero m).mono fun z hz ↦ congrArg (· * φ z) hz)
  have hcut {O : Set ST} (hO : IsOpen O) (hsub : O ⊆ Ω[R]) {φ : ST → ℝ} (hs : tsupport φ ⊆ O)
      (w : ST → ℝ) :
      (∫ z, w z * φ z ∂volume.restrict (Ω[R])) = ∫ z, w z * φ z ∂volume.restrict O := by
    have h {S : Set ST} (hS : O ⊆ S) : (∫ z, w z * φ z ∂volume.restrict S) = ∫ z, w z * φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hS (hs h')))
    rw [h hsub, h Subset.rfl]
  refine ⟨V, hVrow, ?_, segment_entries_eq_zero hR hJ' V hVrow ?_,
    hV.trans_eq (mul_assoc A E ‖Fs‖).symm⟩
  · have hO : IsOpen (I[n] ×ˢ B) := Metric.isOpen_ball.prod Metric.isOpen_ball
    refine ae_eq_of_segment_tests hO hIsub (Lp.memLp (V o))
      ((Lp.memLp (F o)).mono_measure (Measure.restrict_mono_set _ hIsub)) fun φ hφ hc hs ↦ ?_
    refine tendsto_nhds_unique (htest hφ hc) ?_
    have hφ₂ : MemLp φ 2 (volume.restrict (Ω[R])) := hφ.continuous.memLp_of_hasCompactSupport hc
    have hgf (m : ℕ) : (∫ z, g m z * φ z ∂volume.restrict (Ω[R])) =
        ∫ z, f (m + N) o z * φ z ∂volume.restrict (Ω[R]) := by
      rw [hcut hO hIsub hs, hcut hO hIsub hs]
      refine integral_congr_ae ((ae_restrict_mem hO.measurableSet).mono fun z hz ↦ ?_)
      have hz₁ : |z.1| ≤ T := by
        have h := hz.1
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
        exact h.le
      change g m z * φ z = f (m + N) o z * φ z
      rw [hgeq m z hz₁]
    simp_rw [hgf]
    rw [← hcut hO hIsub hs]
    refine Tendsto.mono_left ?_ hla
    have hfm (m : ℕ) (hm : N ≤ m) :
        MemLp (f m o - (F o : ST → ℝ)) 2 (volume.restrict (Ω[R])) := by
      refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr ?_
      refine lt_of_le_of_lt ?_ ((hN m hm).trans_lt ENNReal.ofReal_lt_top)
      exact Finset.single_le_sum
        (f := fun a ↦ eLpNorm (f m a - (F a : ST → ℝ)) 2 (volume.restrict (Ω[R])))
        (fun _ _ ↦ zero_le) (Finset.mem_univ o)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbnd (m : ℕ) : ‖(∫ z, f (m + N) o z * φ z ∂volume.restrict (Ω[R])) -
        ∫ z, F o z * φ z ∂volume.restrict (Ω[R])‖ ≤
        (eLpNorm (f (m + N) o - (F o : ST → ℝ)) 2 (volume.restrict (Ω[R]))).toReal *
          ‖hφ₂.toLp φ‖ := by
      have hd := hfm (m + N) (Nat.le_add_left _ _)
      have hfi : Integrable (fun z ↦ f (m + N) o z * φ z) (volume.restrict (Ω[R])) := by
        have h := (hd.add (Lp.memLp (F o))).integrable_mul hφ₂
        refine h.congr (Eventually.of_forall fun z ↦ ?_)
        simp
      have hFi : Integrable (fun z ↦ F o z * φ z) (volume.restrict (Ω[R])) :=
        (Lp.memLp (F o)).integrable_mul hφ₂
      rw [← integral_sub hfi hFi]
      have hin : (∫ z, (f (m + N) o z * φ z - F o z * φ z) ∂volume.restrict (Ω[R])) =
          inner ℝ (hφ₂.toLp φ) (hd.toLp _) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hd.coeFn_toLp, hφ₂.coeFn_toLp] with z hz hz'
        rw [hz, hz']
        simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply]
        ring
      rw [hin, ← Lp.norm_toLp _ hd, mul_comm]
      exact norm_inner_le_norm _ _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbnd ?_
    have h₀ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((hlim o).comp (tendsto_add_atTop_nat N))
    simpa using h₀.mul_const ‖hφ₂.toLp φ‖
  · have hO : IsOpen (J' ×ˢ B) := hJ'.prod Metric.isOpen_ball
    refine ae_eq_of_segment_tests hO hJsub (Lp.memLp (V o)) MemLp.zero' fun φ hφ hc hs ↦ ?_
    refine tendsto_nhds_unique (htest hφ hc) ?_
    refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [hcut hO hJsub hs]
    refine integral_congr_ae ((ae_restrict_mem hO.measurableSet).mono fun z hz ↦ ?_)
    change 0 * φ z = g m z * φ z
    rw [hgzero m z (le_of_lt hz.1)]

end NLW
