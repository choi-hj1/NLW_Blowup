module

public import NLW.Acoustic.VanishCloseTransportLossy
public import NLW.Acoustic.LogFacePlateauRows

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Scalar.HighSignedReconstruction

/-! # The commutators with the drift and with the metric root

Lemmas 8.9 and 8.10: for compactly supported real symbols `f n` with uniform dilated jets of an
order `s < 1`, the pairing of `Op(f n)` with the drift generator, and with the root of the metric,
is controlled as follows: twice the imaginary part of the ordered pairing equals the real part of
the pairing with the Hamilton bracket up to an error which tends to zero along states leaving every
bounded set of frequencies.

* `vanishCloseTransportBracket`: the Hamilton bracket at a fixed time.
* `tendsto_symbol_commutator`: the statement for a generator with a smooth real symbol.
* `tendsto_drift_commutator`, `tendsto_root_commutator`: the drift and the metric root.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

/-- The Hamilton bracket of two real symbols at a fixed time, in radian covectors. -/
@[expose] def vanishCloseTransportBracket (H f : PT → ℝ) (p : PT) : ℂ :=
  highSignedHamilton (fun w ↦ (H (p.1, w) : ℂ)) (fun w ↦ (f (p.1, w) : ℂ)) p.2

private theorem fderiv_transport_slice {G : PT → ℂ} (hG : ContDiff ℝ ∞ G) (t : ℝ)
    (w e : Space × Space) :
    fderiv ℝ (fun x ↦ G (t, x)) w e = fderiv ℝ G (t, w) (0, e) := by
  have h : HasFDerivAt (fun x ↦ G (t, x))
      ((fderiv ℝ G (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ (Space × Space))) w :=
    (hG.differentiable (by simp) (t, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
  rw [h.fderiv]
  rfl

private theorem contDiff_transportBracket {H f : PT → ℝ} (hH : ContDiff ℝ ∞ H)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (vanishCloseTransportBracket H f) := by
  have hH' : ContDiff ℝ ∞ (fun p ↦ (H p : ℂ)) := Complex.ofRealCLM.contDiff.comp hH
  have hf' : ContDiff ℝ ∞ (fun p ↦ (f p : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hD {G : PT → ℂ} (hG : ContDiff ℝ ∞ G) (e : PT) : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ G p e) :=
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have he : vanishCloseTransportBracket H f = fun p ↦ ∑ i : Fin 3,
      (fderiv ℝ (fun p ↦ (H p : ℂ)) p (0, 0, EuclideanSpace.basisFun (Fin 3) ℝ i) *
          fderiv ℝ (fun p ↦ (f p : ℂ)) p (0, EuclideanSpace.basisFun (Fin 3) ℝ i, 0) -
        fderiv ℝ (fun p ↦ (H p : ℂ)) p (0, EuclideanSpace.basisFun (Fin 3) ℝ i, 0) *
          fderiv ℝ (fun p ↦ (f p : ℂ)) p (0, 0, EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
    funext p
    unfold vanishCloseTransportBracket highSignedHamilton
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_transport_slice hH', fderiv_transport_slice hf', fderiv_transport_slice hH',
      fderiv_transport_slice hf']
  rw [he]
  exact ContDiff.sum fun i _ ↦ ((hD hH' _).mul (hD hf' _)).sub ((hD hH' _).mul (hD hf' _))

private theorem hasCompactSupport_transportBracket {H f : PT → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasCompactSupport (vanishCloseTransportBracket H f) := by
  have hf' : ContDiff ℝ ∞ (fun p ↦ (f p : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hc' : HasCompactSupport (fun p ↦ (f p : ℂ)) := hc.comp_left Complex.ofReal_zero
  refine HasCompactSupport.of_support_subset_isCompact hc' fun p hp ↦ ?_
  by_contra hn
  apply hp
  have hz : fderiv ℝ (fun p ↦ (f p : ℂ)) p = 0 := fderiv_of_notMem_tsupport ℝ hn
  unfold vanishCloseTransportBracket highSignedHamilton
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [fderiv_transport_slice hf', fderiv_transport_slice hf', show (p.1, p.2) = p from rfl, hz]
  simp

/-- Compact smooth symbols have measurable amplitudes with decay of order minus one. -/
private theorem transport_compact_amplitude {f : PT → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let q := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ))
    Measurable (fun p : PT ↦ q p.1 p.2.1 p.2.2) ∧
      (∃ C ≥ (0 : ℝ), ∀ t z ξ, ‖q t z ξ‖ ≤ C * (J ξ)⁻¹) ∧
      ∀ t y ξ, weylShiftSymbol νs (q t) y ξ = f (t, y, ξ) := by
  intro q
  let K := (fun p : PT ↦ p.2.1) '' tsupport f
  have hK : IsCompact K := hc.image (continuous_fst.comp continuous_snd)
  have hz (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y, ξ), h, rfl⟩
  obtain ⟨_, _, _, _, _, _, C, hC, hbound⟩ := exists_graph_join_compact_symbol_test_quantization
    hf hK hz (s := univ) isClosed_univ (fun _ _ _ ht ↦ (ht (mem_univ _)).elim)
    (GraphJoinFailureSequence.exists_bandTest_quantization_jet hf hc)
  refine ⟨GraphJoinFailureSequence.measurable_band_synthesis (f := fun t y ξ ↦ f (t, y, ξ))
    hf.continuous.measurable, ⟨C, hC, fun t z ξ ↦ (hbound t z ξ).1⟩, fun t y ξ ↦ ?_⟩
  have h := (weylShiftSymbol_highSignedShiftAmplitude (a := fun y ξ ↦ f (t, y, ξ)) 0 y ξ
    ((hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le (by simp))
    (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
      by_contra hn
      exact hx (hz t x ξ hn)) hK.isClosed))).2
  rwa [Pi.zero_apply, zero_add] at h

/-- A compactly supported symbol with dilated jets of order `s` has dilated jets of order zero,
with a constant depending on its support. -/
private theorem exists_transport_order_zero_jets {f : PT → ℝ} (hfc : HasCompactSupport f)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hj : ∀ t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s) :
    ∃ C₀ ≥ (0 : ℝ), ∀ t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C₀ := by
  have hJ : Continuous (fun p : PT ↦ J p.2.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.comp
      (continuous_snd.comp continuous_snd)
  obtain ⟨ρ, hρ⟩ := (hfc.image hJ).bddAbove
  refine ⟨C * max ρ 1 ^ s, by positivity, fun t m hm y ξ ↦ ?_⟩
  have hξ := japaneseBracket_pos ξ
  by_cases hp : (t, y, ξ) ∈ tsupport f
  · refine (hj t m hm y ξ).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow hξ.le ((hρ ⟨_, hp, rfl⟩).trans (le_max_left _ _)) hs
  · have hc : Continuous (fun x : Space × Space ↦ ((t, x.1, J ξ • x.2) : PT)) := by fun_prop
    have he : (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)]
        fun _ ↦ 0 := by
      have hn : (tsupport f)ᶜ ∈ 𝓝 ((t, y, J ξ • ((J ξ)⁻¹ • ξ)) : PT) := by
        rw [smul_inv_smul₀ hξ.ne']
        exact (isClosed_tsupport f).isOpen_compl.mem_nhds hp
      filter_upwards [hc.continuousAt.eventually hn] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have hz : iteratedFDeriv ℝ m (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by
      simp
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).eq_of_nhds, hz, norm_zero]
    positivity

/-- Lemmas 8.9 and 8.10: the commutator of compact real symbols of order `s < 1` with a Hermitian
generator of order one and smooth real symbol `H n`. The jets of `f n` in the dilated covector are
uniform; compactness of the support is not. The case `s = 0` is that of a fixed frequency window; a
small `s > 0` absorbs the loss of narrow windows. -/
theorem tendsto_symbol_commutator
    {F : ℕ → ℝ → Space → Space → ℂ} {H f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hH : ∀ n, ContDiff ℝ ∞ (H n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) 1) {D : ℝ}
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hFm : ∀ n, Measurable (fun p : PT ↦ F n p.1 p.2.1 p.2.2))
    (hFR : ∀ n t z x, conj (F n t (-z) x) = F n t z x)
    (hFs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = (H n (t, y, ξ) : ℂ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦
      2 * (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im -
      (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ vanishCloseTransportBracket (H n) (f n) (t, y, ξ)))
        (u n) (u n)).re) atTop (𝓝 0) := by
  have hamp (n : ℕ) (t : ℝ) : highSignedShiftAmplitude (fun _ ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ) - ((0 : ℝ) : ℂ)) =
        highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)) :=
    congrArg₂ highSignedShiftAmplitude (funext fun _ ↦ Complex.ofReal_zero)
      (funext fun y ↦ funext fun ξ ↦ by rw [Complex.ofReal_zero, sub_zero])
  obtain ⟨A, -, hA⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℕ × ℝ) hK
    (fun i y ξ ↦ f i.1 (i.2, y, ξ)) (fun _ _ ↦ 0) (j := s) hC
    (fun i ↦ (hf i.1).comp (contDiff_const.prodMk contDiff_id))
    (fun i y hy ↦ funext fun ξ ↦ hfK i.1 i.2 y ξ hy) hy₀
    (fun i m hm y ξ ↦ hj i.1 i.2 m hm y ξ)
  have hA' (n : ℕ) (t : ℝ) : ∃ W : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) s,
      W.C₀ = A ∧ W.C₁ = A ∧ W.C₂ = A := hamp n t ▸ hA (n, t)
  choose hqs hqsA using hA'
  have hzero (n : ℕ) : ∃ A₀ : ℝ, ∀ t, ∃ W : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) 0,
      W.C₀ = A₀ ∧ W.C₁ = A₀ ∧ W.C₂ = A₀ := by
    obtain ⟨C₀, hC₀, hj₀⟩ := exists_transport_order_zero_jets (hfc n) hs hC (hj n)
    obtain ⟨A₀, -, hA₀⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℝ) hK
      (fun t y ξ ↦ f n (t, y, ξ)) (fun _ _ ↦ 0) (j := 0) hC₀
      (fun t ↦ (hf n).comp (contDiff_const.prodMk contDiff_id))
      (fun t y hy ↦ funext fun ξ ↦ hfK n t y ξ hy) hy₀
      (fun t m hm y ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hj₀ t m hm y ξ)
    exact ⟨A₀, fun t ↦ hamp n t ▸ hA₀ t⟩
  choose A₀ hq hqA using hzero
  have hfC (n : ℕ) : ContDiff ℝ ∞ (fun p ↦ (f n p : ℂ)) := Complex.ofRealCLM.contDiff.comp (hf n)
  have hHC (n : ℕ) : ContDiff ℝ ∞ (fun p ↦ (H n p : ℂ)) := Complex.ofRealCLM.contDiff.comp (hH n)
  have hsl (t : ℝ) : ContDiff ℝ ∞ (fun w : Space × Space ↦ ((t, w) : PT)) :=
    contDiff_const.prodMk contDiff_id
  have hQ (n : ℕ) := transport_compact_amplitude (hfC n) ((hfc n).comp_left Complex.ofReal_zero)
  have hb (n : ℕ) := transport_compact_amplitude (contDiff_transportBracket (hH n) (hf n))
    (hasCompactSupport_transportBracket (H := H n) (hf n) (hfc n))
  exact tendsto_ordered_pairing_sub_hamilton_of_order (Q := fun n t w ↦ (f n (t, w) : ℂ))
    (P := fun n t w ↦ (H n (t, w) : ℂ)) hs hs₁ hq
    (fun n t ↦ ⟨(hqA n t).1.le, (hqA n t).2.1.le, (hqA n t).2.2.le⟩) hqs
    (fun n t ↦ ⟨(hqsA n t).1.le, (hqsA n t).2.1.le, (hqsA n t).2.2.le⟩) hF hFD
    (fun n ↦ (hQ n).1) hFm (fun n ↦ (hb n).1)
    (fun n t z x ↦ by
      have h := graph_join_real_symbol_hermitian (fun _ ↦ 0) (fun y ξ ↦ f n (t, y, ξ)) z x
      rwa [show (fun _ : Space ↦ ((0 : ℝ) : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero] at h)
    hFR (fun n ↦ (hQ n).2.1)
    (fun n ↦ by
      obtain ⟨M, hM, hMb⟩ := (hb n).2.1
      exact ⟨fun _ ↦ M, integrable_const M, fun t z ξ ↦ (hMb t z ξ).trans
        (mul_le_of_le_one_right hM (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)))⟩)
    (fun n ↦ (hQ n).2.2) hFs
    (fun n t ↦ ((hfC n).comp (hsl t)).differentiable (by simp))
    (fun n t ↦ ((hHC n).comp (hsl t)).differentiable (by simp))
    (fun n ↦ (hb n).2.2) hum hu

/-- The drift generator in radian covectors. -/
@[expose] def vanishCloseDriftSymbol (B : FT → Space) (p : PT) : ℝ :=
  ∑ i : Fin 3, B (p.1, p.2.1) i * p.2.2 i

/-- The root of the metric in radian covectors. -/
@[expose] def vanishCloseRootSymbol (b : Fin 3 → Fin 3 → FT → ℝ) (p : PT) : ℝ :=
  graphMetricRoot (fun i j x ↦ b i j (p.1, x)) p.2.1 ((2 * Real.pi : ℝ)⁻¹ • p.2.2)

private theorem weylShiftSymbol_common_drift {B : FT → Space} (hB : ContDiff ℝ ∞ B)
    {K : Set Space} (hK : IsCompact K) (hBE : ∀ p, p.2 ∉ K → B p = 0) (t : ℝ) (y ξ : Space) :
    weylShiftSymbol νs
      (graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t) y ξ =
        (vanishCloseDriftSymbol B (t, y, ξ) : ℂ) := by
  let β (i : Fin 3) (z : Space) : ℂ :=
    highSignedShiftAmplitude 0 (fun x (_ : Space) ↦ (B (t, x) i : ℂ)) z 0
  have hs (i : Fin 3) := weylShiftSymbol_highSignedShiftAmplitude
    (a := fun x (_ : Space) ↦ (B (t, x) i : ℂ)) 0 y 0
    ((Complex.ofRealCLM.contDiff.comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp (contDiff_const.prodMk contDiff_id)))).of_le (by simp))
    (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
      by_contra hn
      exact hx (by simp only [hBE (t, x) hn, PiLp.zero_apply, Complex.ofReal_zero])) hK.isClosed))
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hi (i : Fin 3) : Integrable (fun z ↦ radianPhase y z * β i z) νs :=
    (hs i).1.norm.mono' (hp.aestronglyMeasurable.mul (hs i).1.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  have he (i : Fin 3) : (∫ z, radianPhase y z * β i z ∂νs) = (B (t, y) i : ℂ) := by
    have h := (hs i).2
    rwa [Pi.zero_apply, zero_add] at h
  calc
    _ = ∫ z, ∑ i : Fin 3, radianPhase y z * β i z * (ξ i : ℂ) ∂νs := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      change radianPhase y z * (∑ i : Fin 3, β i z * (ξ i : ℂ)) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ i : Fin 3, (B (t, y) i : ℂ) * (ξ i : ℂ) := by
      rw [integral_finsetSum _ fun i _ ↦ (hi i).mul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, he]
    _ = _ := by simp only [vanishCloseDriftSymbol, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Lemmas 8.9 and 8.10: the drift `D` contributes the bracket with its symbol, with a remainder
tending to zero. -/
theorem tendsto_drift_commutator
    {B : ℕ → FT → Space} {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hBE : ∀ n p, p.2 ∉ K → B n p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hBj : ∀ n i t m, m ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ m (fun x : Space ↦ B n (t, x) i) y‖ ≤ M)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦
      2 * (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow
          (graphJoinCommonDriftAmplitude (fun i p ↦ B n (levelPhysicalCoordinates p) i)) (u n))
        (u n)).im -
      (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ vanishCloseTransportBracket (vanishCloseDriftSymbol (B n)) (f n) (t, y, ξ)))
        (u n) (u n)).re) atTop (𝓝 0) := by
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  obtain ⟨hDm, D, hD, hW⟩ := exists_graph_join_common_drift_amplitude_bounds hK
    (fun n i p ↦ B n (levelPhysicalCoordinates p) i)
    (fun n i ↦ ((hproj i).continuous.comp (hB n).continuous).measurable)
    (fun n i t ↦ ((hproj i).comp ((hB n).comp (contDiff_const.prodMk contDiff_id))).of_le (by simp))
    (fun n i t ↦ closure_minimal (fun x hx ↦ by
      by_contra hn
      exact hx (by
        change B n (t, x) i = 0
        rw [hBE n (t, x) hn, PiLp.zero_apply])) hK.isClosed) hM hBj
  choose hF hFD using hW
  have hy : ContDiff ℝ ∞ (fun p : PT ↦ (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact tendsto_symbol_commutator hK hy₀
    (fun n ↦ ContDiff.sum fun i _ ↦ ((hproj i).comp ((hB n).comp hy)).mul
      ((hproj i).comp (contDiff_snd.comp contDiff_snd))) hf hfc hfK hs hs₁ hC hj hF
    (fun n t ↦ ⟨(hFD n t).1.le, (hFD n t).2.1.le, (hFD n t).2.2.trans_le hD⟩) hDm
    (fun n t z x ↦ graph_join_common_drift_hermitian _ t z x)
    (fun n t y ξ ↦ weylShiftSymbol_common_drift (hB n) hK (hBE n) t y ξ) hum hu

/-- Lemmas 8.9 and 8.10: the principal part contributes the bracket with the root of the metric,
with a remainder tending to zero. -/
theorem tendsto_root_commutator
    {b : ℕ → Fin 3 → Fin 3 → FT → ℝ} {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbj : ∀ n t i j m, m ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ b n i j (t, x)) y‖ ≤ M)
    (hell : ∀ n p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b n i j p * (ξ i * ξ j))
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦
      2 * (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow
          (fun t ↦ graphJoinMetricSignedAmplitude (fun i j x ↦ b n i j (t, x)) false) (u n))
        (u n)).im -
      (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ vanishCloseTransportBracket (vanishCloseRootSymbol (b n)) (f n) (t, y, ξ)))
        (u n) (u n)).re) atTop (𝓝 0) := by
  have hbs (n : ℕ) (t : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ b n i j (t, x)) :=
    (hb n i j).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨D, -, hW⟩ := exists_graph_join_metric_angular_amplitude_bounds
    (fun (a : ℕ × ℝ) i j x ↦ b a.1 i j (a.2, x)) hK hy₀ hM hκ (fun a ↦ hbs a.1 a.2)
    (fun a i j y hy ↦ hbE a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ) false
  have hW' (n : ℕ) (t : ℝ) : ∃ W : WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j x ↦ b n i j (t, x)) false) 1,
      W.C₀ = D ∧ W.C₁ = D ∧ W.C₂ = D := hW (n, t)
  choose hF hFD using hW'
  refine tendsto_symbol_commutator hK hy₀ (H := fun n ↦ vanishCloseRootSymbol (b n))
    (fun n ↦ ?_) hf hfc hfK hs hs₁ hC hj hF
    (fun n t ↦ ⟨(hFD n t).1.le, (hFD n t).2.1.le, (hFD n t).2.2.le⟩)
    (fun n ↦ measurable_graph_join_metric_signed_amplitude_family (fun t i j x ↦ b n i j (t, x))
      (fun i j ↦ (hb n i j).continuous.measurable) false)
    (fun n t z x ↦ ?_) (fun n t y ξ ↦ ?_) hum hu
  · exact (graph_join_radian_root_joint_contDiff (b n) (hb n)
      (fun p ξ ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell n p ξ))).comp
        ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd))
  · simpa only [graphJoinMetricSignedAmplitude, Bool.false_eq_true, ite_false,
      Complex.ofReal_sub] using graph_join_real_symbol_hermitian
        (fun ξ ↦ graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))
        (fun y ξ ↦ graphMetricRoot (fun i j x ↦ b n i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ) -
          graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ)) z x
  · have h := ((graph_join_metric_signed_symbol (fun i j x ↦ b n i j (t, x)) hK (hbs n t)
      (fun i j y hy ↦ hbE n i j (t, y) hy) hκ.le (fun y ξ ↦ hell n (t, y) ξ) y ξ).1 false).2
    simp only [Bool.false_eq_true, ite_false] at h
    exact h

end NLW
