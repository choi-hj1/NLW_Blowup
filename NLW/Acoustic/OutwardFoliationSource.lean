module

public import NLW.Acoustic.GraphCarrierDilationApproximation
public import NLW.Acoustic.OutwardFoliationHigher
import all NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.GraphCarrierDilationApproximation
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximation of the outward source

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. A source of finite Sobolev order
vanishing inside a sphere is approximated by smooth functions with uniform per-derivative \(L^2\)
bounds of \(8\|G\|\) on the original cylinder through order \(k\). The spatial dilation moves the
support outwards, so the approximations vanish on a slightly larger ball.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

local instance outwardFoliationSource_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

/-- A bound of the `L²` norm read as a bound of the square integral. -/
theorem outwardFoliation_integral_sq_le {μ : Measure ST} {f : ST → ℝ} (hf : MemLp f 2 μ) {X : ℝ}
    (hX : 0 ≤ X) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal X) : ∫ z, f z ^ 2 ∂μ ≤ X ^ 2 := by
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂μ := integral_nonneg fun z ↦ sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) ((ENNReal.ofReal_le_ofReal_iff hX).mp h) 2
  rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show ((2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ)) = 1 by norm_num,
    Real.rpow_one] at h₁

private theorem outwardFoliation_dilation_ae {c : ℝ} (hc : 0 < c) {P : ST → Prop}
    (h : ∀ᵐ z : ST, P z) : ∀ᵐ z : ST, P (z.1, c • z.2) := by
  have hm : Measurable fun z : ST ↦ ((z.1, c • z.2) : ST) :=
    measurable_fst.prodMk (measurable_snd.const_smul c)
  have hmap : Measure.map (fun z : ST ↦ ((z.1, c • z.2) : ST)) volume =
      ENNReal.ofReal |(c ^ Module.finrank ℝ Space)⁻¹| • volume := by
    rw [Measure.volume_eq_prod]
    change Measure.map (Prod.map id (c • ·))
      ((volume : Measure ℝ).prod (volume : Measure Space)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul c), Measure.map_id,
      Measure.map_addHaar_smul _ hc.ne', Measure.prod_smul_right]
  have hq : QuasiMeasurePreserving (fun z : ST ↦ ((z.1, c • z.2) : ST)) volume volume :=
    ⟨hm.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae h

/-- A mollification of a square integrable function is bounded. -/
private theorem outwardFoliation_convolution_bounded {F ρ : ST → ℝ} (hF : MemLp F 2 volume)
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∃ B, ∀ z, |(F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z| ≤ B := by
  have i₁ : Integrable fun y ↦ F y ^ 2 := hF.integrable_sq
  have i₂ : Integrable fun y ↦ ρ y ^ 2 := (hρ.memLp_of_hasCompactSupport hc).integrable_sq
  refine ⟨((∫ y, F y ^ 2) + ∫ y, ρ y ^ 2) / 2, fun z ↦ ?_⟩
  have i₃ : Integrable fun y ↦ ρ (z - y) ^ 2 := i₂.comp_sub_left z
  have e₃ : ∫ y, ρ (z - y) ^ 2 = ∫ y, ρ y ^ 2 :=
    integral_sub_left_eq_self (fun y ↦ ρ y ^ 2) volume z
  have i₄ : Integrable fun y ↦ (F y ^ 2 + ρ (z - y) ^ 2) / 2 := (i₁.add i₃).div_const 2
  have e₄ : ∫ y, (F y ^ 2 + ρ (z - y) ^ 2) / 2 = ((∫ y, F y ^ 2) + ∫ y, ρ y ^ 2) / 2 := by
    rw [integral_div, integral_add i₁ i₃, e₃]
  rw [← e₄, ← Real.norm_eq_abs, convolution_def]
  refine norm_integral_le_of_norm_le i₄ (.of_forall fun y ↦ ?_)
  change |F y * ρ (z - y)| ≤ _
  rw [abs_mul, ← sq_abs (F y), ← sq_abs (ρ (z - y))]
  nlinarith [sq_nonneg (|F y| - |ρ (z - y)|)]

private theorem exists_outwardFoliation_source_single {k : ℕ} {R t₀ s : ℝ} (ht₀ : 0 < t₀)
    (htR : t₀ < R) (hs : 0 < s) (hs₁ : s ≤ 1)
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hG : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (G a) (G b))
    (h0 : ∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → G (AcousticMultiIndex.zero k) z = 0) :
    ∃ ρ f : ST → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧ ∫ z, ρ z = 1 ∧
      tsupport ρ ⊆ Metric.closedBall 0 (s * min t₀ 1 / 8) ∧
      f = (fun z : ST ↦ (Ω[R]).indicator (G (AcousticMultiIndex.zero k)) (z.1, (1 + s)⁻¹ • z.2))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ ∧ ContDiff ℝ ∞ f ∧
      (∀ z : ST, ‖z.2‖ ≤ (1 + 3 / 4 * s) * t₀ → f z = 0) ∧
      ∀ w : List (Fin 4), w.length ≤ k → (∃ B, ∀ z : ST, ‖z.2‖ < R → |D w f z| ≤ B) ∧
        IntegrableOn (fun z ↦ D w f z ^ 2) (Ω[R]) ∧
          ∫ z in Ω[R], D w f z ^ 2 ≤ (8 * ‖G‖) ^ 2 := by
  have hR : 0 < R := ht₀.trans htR
  set η : ℝ := s * min t₀ 1 / 8 with hηdef
  have hmin : 0 < min t₀ 1 := lt_min ht₀ one_pos
  have hη : 0 < η := by positivity
  have hηt : η ≤ s * t₀ / 8 := by
    rw [hηdef]
    gcongr
    exact min_le_left _ _
  have hst : 0 < s * t₀ := by positivity
  have hηR : η < s * R := by
    have : s * t₀ < s * R := mul_lt_mul_of_pos_left htR hs
    linarith
  set c : ℝ := (1 + s)⁻¹ with hcdef
  have hc0 : 0 < c := by positivity
  have hm (r : ℝ) : MeasurableSet (Ω[r]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  obtain ⟨v, ρ, hv, hvn, hρ, hcρ, hn, hm1, hsup, hf, hrow⟩ :=
    exists_smooth_acousticSegmentJet_spatial_dilation hs hη hηR G hG
  let a₀ := AcousticMultiIndex.zero k
  let F (a : AcousticMultiIndex k) : ST → ℝ := (Ω[R / c]).indicator (v a)
  let f (a : AcousticMultiIndex k) : ST → ℝ := F a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
  have hF (a : AcousticMultiIndex k) : MemLp (F a) 2 volume :=
    (memLp_indicator_iff_restrict (hm _).nullMeasurableSet).mpr (Lp.memLp (v a))
  have hF₀ : F a₀ =ᵐ[volume]
      fun z : ST ↦ (Ω[R]).indicator (G a₀) (z.1, c • z.2) := by
    have he := (ae_restrict_iff' (hm (R / c))).mp (hv a₀)
    filter_upwards [he] with z hz
    have hpre : ((z.1, c • z.2) : ST) ∈ Ω[R] ↔ z ∈ Ω[R / c] := by
      simp only [mem_prod, mem_univ, true_and, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg hc0.le, lt_div_iff₀ hc0, mul_comm]
    by_cases hz' : z ∈ Ω[R / c]
    · have hzero : a₀.spatialOrder = 0 := by
        simp [a₀, AcousticMultiIndex.spatialOrder, AcousticMultiIndex.zero]
      rw [show F a₀ z = v a₀ z from indicator_of_mem hz' _, indicator_of_mem (hpre.mpr hz')]
      simpa only [hzero, pow_zero, one_mul] using hz hz'
    · rw [show F a₀ z = 0 from indicator_of_notMem hz' _, indicator_of_notMem (mt hpre.mp hz')]
  have hfeq : f a₀ = (fun z : ST ↦ (Ω[R]).indicator (G a₀) (z.1, c • z.2))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
    funext z
    rw [show f a₀ z = ∫ y, F a₀ y * ρ (z - y) from rfl, convolution_def]
    exact integral_congr_ae (hF₀.mono fun y hy ↦ congrArg (· * ρ (z - y)) hy)
  have hbound (a : AcousticMultiIndex k) : eLpNorm (f a) 2 volume ≤ ENNReal.ofReal (8 * ‖G‖) := by
    refine (eLpNorm_two_acoustic_convolution_le hρ hcρ hn hm1 (hF a)).trans ?_
    have h₁ : eLpNorm (F a) 2 volume = _ :=
      (eLpNorm_indicator_eq_eLpNorm_restrict (hm _).nullMeasurableSet).trans (hvn a)
    rw [h₁]
    have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow : ENNReal.ofReal (c ^ a.spatialOrder) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (pow_le_one₀ hc0.le hc₁)
    have hJ : ENNReal.ofReal (c ^ 3)⁻¹ ≤ 8 := by
      rw [show (c ^ 3)⁻¹ = (1 + s) ^ 3 by rw [hcdef, inv_pow, inv_inv]]
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + s by positivity)
        (show 1 + s ≤ 2 by linarith only [hs₁]) 3
      norm_num at hh
      simpa using hh
    have hJ' : ENNReal.ofReal (c ^ 3)⁻¹ ^ (1 / 2 : ℝ) ≤ 8 :=
      (ENNReal.rpow_le_rpow hJ (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
        (by simpa only [ENNReal.rpow_one] using (ENNReal.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ≥0∞) ≤ 8 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)))
    have hnorm : eLpNorm (G a : ST → ℝ) 2 (volume.restrict (Ω[R])) ≤ ENNReal.ofReal ‖G‖ := by
      rw [← ENNReal.ofReal_toReal (Lp.memLp (G a)).eLpNorm_ne_top, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le G a)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      show ENNReal.ofReal (8 : ℝ) = 8 by norm_num]
    exact (mul_le_mul' (mul_le_mul' hpow hJ') hnorm).trans_eq (by rw [one_mul])
  have hfm (a : AcousticMultiIndex k) : MemLp (f a) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound a).trans_lt ENNReal.ofReal_lt_top)
  -- words of the zeroth entry are entries
  have hO : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hword (w : List (Fin 4)) (hw : w.length ≤ k) :
      ∃ a : AcousticMultiIndex k, a.order = w.length ∧ EqOn (D w (f a₀)) (f a) (Ω[R]) := by
    induction w with
    | nil =>
      exact ⟨a₀, by simp [a₀, AcousticMultiIndex.order, AcousticMultiIndex.zero], fun z _ ↦ rfl⟩
    | cons i w ih =>
      have hw' : w.length < k := hw
      obtain ⟨a, ha, he⟩ := ih hw'.le
      obtain ⟨b, hab⟩ := AcousticMultiIndex.exists_isSuccessor_of_order_lt (ha.trans_lt hw') i
      have hcount (j : Fin 4) : (b.val j : ℕ) = (a.val j : ℕ) + if j = i then 1 else 0 := hab j
      refine ⟨b, ?_, fun z hz ↦ ?_⟩
      · simp only [AcousticMultiIndex.order, hcount, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        exact congrArg (· + 1) ha
      · have he' : D w (f a₀) =ᶠ[𝓝 z] f a := eventually_of_mem (hO.mem_nhds hz) he
        rw [outwardFoliation_word_cons, spacetimeBasisPartial, he'.fderiv_eq]
        exact hrow a b i hab ⟨mem_univ _, Metric.ball_subset_closedBall hz.2⟩
  refine ⟨ρ, f a₀, hρ, hcρ, hn, hm1, hsup, hfeq, hf a₀, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hfeq, convolution_def]
    have hd := outwardFoliation_dilation_ae hc0 ((ae_restrict_iff' (hm R)).mp h0)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd] with y hy
    change (Ω[R]).indicator (G a₀) (y.1, c • y.2) * ρ (z - y) = 0
    by_cases hyz : z - y ∈ tsupport ρ
    · have h₁ : ‖z - y‖ ≤ η := mem_closedBall_zero_iff.mp (hsup hyz)
      have h₂ : ‖y.2‖ ≤ ‖z.2‖ + ‖(z - y).2‖ := by
        have : y.2 = z.2 - (z - y).2 := by rw [Prod.snd_sub, sub_sub_cancel]
        calc ‖y.2‖ = ‖z.2 - (z - y).2‖ := by rw [← this]
          _ ≤ _ := norm_sub_le _ _
      have h₃ := norm_snd_le (z - y)
      have h₄ : ‖c • y.2‖ < t₀ := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le, hcdef, inv_mul_lt_iff₀ (by positivity)]
        linarith
      by_cases hyR : ((y.1, c • y.2) : ST) ∈ Ω[R]
      · rw [indicator_of_mem hyR, hy hyR h₄, zero_mul]
      · rw [indicator_of_notMem hyR, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hyz, mul_zero]
  · obtain ⟨a, -, he⟩ := hword w hw
    obtain ⟨B, hB⟩ := outwardFoliation_convolution_bounded (hF a) hρ.continuous hcρ
    have he₂ : EqOn (fun z ↦ D w (f a₀) z ^ 2) (fun z ↦ f a z ^ 2) (Ω[R]) := fun z hz ↦
      congrArg (· ^ 2) (he hz)
    refine ⟨⟨B, fun z hz ↦ ?_⟩, ?_, ?_⟩
    · rw [he ⟨mem_univ _, mem_ball_zero_iff.mpr hz⟩]
      exact hB z
    · exact ((hfm a).integrable_sq.integrableOn).congr_fun he₂.symm (hm R)
    · rw [setIntegral_congr_fun (hm R) he₂]
      refine (setIntegral_le_integral (hfm a).integrable_sq (.of_forall fun z ↦ sq_nonneg _)).trans
        ?_
      exact outwardFoliation_integral_sq_le (hfm a) (by positivity) (hbound a)

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone: smooth approximations of a
source of order `k` vanishing for `‖y‖ < t₀`. At dilation scale `s n` they vanish for `‖y‖ ≤ (1 + 3
/ 4 * s n) * t₀`. -/
theorem exists_outwardFoliation_source_approximation {k : ℕ} {R t₀ : ℝ} (ht₀ : 0 < t₀)
    (htR : t₀ < R) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs₁ : ∀ n, s n ≤ 1)
    (hs₀ : Tendsto s atTop (𝓝 0))
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hG : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (G a) (G b))
    (h0 : ∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → G (AcousticMultiIndex.zero k) z = 0) :
    ∃ g : ℕ → ST → ℝ, (∀ n, ContDiff ℝ ∞ (g n) ∧
      (∀ z : ST, ‖z.2‖ ≤ (1 + 3 / 4 * s n) * t₀ → g n z = 0) ∧
      ∀ w : List (Fin 4), w.length ≤ k → (∃ B, ∀ z : ST, ‖z.2‖ < R → |D w (g n) z| ≤ B) ∧
        IntegrableOn (fun z ↦ D w (g n) z ^ 2) (Ω[R]) ∧
          ∫ z in Ω[R], D w (g n) z ^ 2 ≤ (8 * ‖G‖) ^ 2) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ g n z - G (AcousticMultiIndex.zero k) z) 2
        (volume.restrict (Ω[R]))) atTop (𝓝 0) := by
  choose ρ g hρ hc hn hm hsup hfeq hf hv hw using fun n ↦
    exists_outwardFoliation_source_single ht₀ htR (hs n) (hs₁ n) G hG h0
  refine ⟨g, fun n ↦ ⟨hf n, hv n, hw n⟩, ?_⟩
  have hmin : 0 < min t₀ 1 := lt_min ht₀ one_pos
  have hΩ : MeasurableSet (Ω[R]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hη₁ (n) : s n * min t₀ 1 / 8 ≤ 1 := by
    have : s n * min t₀ 1 ≤ 1 := (mul_le_of_le_one_left hmin.le (hs₁ n)).trans (min_le_right _ _)
    linarith
  have hη₀ : Tendsto (fun n ↦ s n * min t₀ 1 / 8) atTop (𝓝 0) := by
    simpa using (hs₀.mul_const (min t₀ 1)).div_const 8
  let g₀ : ST → ℝ := (Ω[R]).indicator (G (AcousticMultiIndex.zero k))
  have hg₀ : MemLp g₀ 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
    (Lp.memLp (G (AcousticMultiIndex.zero k)))
  have hlim := tendsto_eLpNorm_acoustic_dilation_convolution_sub hs hs₁ hs₀ hη₁ hη₀ hρ hc hn hm
    hsup hg₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  have he : (fun z ↦ g n z - G (AcousticMultiIndex.zero k) z) =ᵐ[volume.restrict (Ω[R])]
      (fun z : ST ↦ g₀ (z.1, (1 + s n)⁻¹ • z.2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n -
        g₀ := by
    filter_upwards [ae_restrict_mem hΩ] with z hz
    rw [Pi.sub_apply, show g₀ z = _ from indicator_of_mem hz _, hfeq n]
  change eLpNorm (fun z ↦ g n z - G (AcousticMultiIndex.zero k) z) 2 (volume.restrict (Ω[R])) ≤ _
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end NLW
