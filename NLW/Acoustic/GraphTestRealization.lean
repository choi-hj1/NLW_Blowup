module

public import NLW.Acoustic.GraphDecodedSource
public import NLW.Acoustic.GraphJoinCutoffGeometry
public import NLW.Scalar.JoinWaveTestPair

import NLW.Acoustic.GraphCoefficientSmooth
import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.WeightedProduct
import Mathlib.Tactic.Ring

/-! # Physical realization of the graph join on the cutoff plateau -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace ComplexConjugate Topology

local notation "ST" => ℝ × Space
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem partial_subset (i : Fin 4) (f : ST → ℝ) :
    tsupport (∂ᵢ i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (spacetimeBasisDirection i)

private theorem partial_smooth {f : ST → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (∂ᵢ i f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_mul_test {D : Set ST} (hD : IsOpen D) {c f : ST → ℝ}
    (hc : ContDiffOn ℝ ∞ c D) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ D) :
    ContDiff ℝ ∞ (fun x ↦ c x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hc.contDiffAt (hD.mem_nhds (hs hx))).mul hf.contDiffAt
  · have hn : ∀ᶠ y in 𝓝 x, y ∈ (tsupport f)ᶜ :=
      (isClosed_tsupport f).isOpen_compl.mem_nhds hx
    have he : (fun y ↦ c y * f y) =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      hn.mono fun y hy ↦
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem integrable_mul_test {D : Set ST} {u f : ST → ℝ}
    (hu : LocallyIntegrableOn u D volume) (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D) :
    Integrable (fun x ↦ u x * f x) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right u f).trans (subset_tsupport f))).mp
  change Integrable (u * f) (volume.restrict (tsupport f))
  rw [mul_comm]
  exact (hu.integrableOn_compact_subset hs hc).mul_of_top_right
    (hf.memLp_top_of_hasCompactSupport hc _)

private theorem partial_test_integrable {D : Set ST} {u f : ST → ℝ}
    (hu : LocallyIntegrableOn u D volume) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D) (i : Fin 4) :
    Integrable (fun x ↦ u x * ∂ᵢ i f x) volume :=
  integrable_mul_test hu (partial_smooth hf i).continuous
    (hc.fderiv_apply ℝ (spacetimeBasisDirection i)) ((partial_subset i f).trans hs)

local notation "S" => graphScalarSpatial
local notation "M" => graphScalarMixed
local notation "B" => graphScalarSpatialFirst
local notation "T" => graphScalarTimeFirst
local notation "W" => graphCorrectionWeight

/-- The signed coefficient of the undifferentiated field in the linear graph source. -/
@[expose] def graphLinearWaveZero (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V : ST → ℝ)
    (x : ST) : ℝ :=
  -(graphWaveJetZero ψ (W p ψ h δ) x +
      (p : ℝ) * (graphTrialAmplitude p ψ h δ x * V x) ^ (p - 1) * W p ψ h δ x) /
    graphCorrectionDenominator ψ (W p ψ h δ) x

/-- The physical transpose of the normalized graph wave in Lebesgue measure. -/
@[expose] def graphLinearWaveTranspose (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V φ : ST → ℝ)
    (x : ST) : ℝ :=
  ∂ᵢ 0 (∂ᵢ 0 φ) x -
    (∑ i : Fin 3, ∑ j : Fin 3, ∂ᵢ j.succ (∂ᵢ i.succ (fun z ↦ S ψ i j z * φ z)) x) -
    (∑ i : Fin 3, ∂ᵢ 0 (∂ᵢ i.succ (fun z ↦ M ψ i z * φ z)) x) +
    (∑ i : Fin 3, ∂ᵢ i.succ (fun z ↦ B ψ (W p ψ h δ) i z * φ z) x) +
    ∂ᵢ 0 (fun z ↦ T ψ (W p ψ h δ) z * φ z) x - graphLinearWaveZero p ψ h δ V x * φ x

/-- Taking the transpose preserves the topological support of the test. -/
theorem tsupport_graphLinearWaveTranspose_subset
    (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V φ : ST → ℝ) :
    tsupport (graphLinearWaveTranspose p ψ h δ V φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra h
  have hz {f : ST → ℝ} (hf : tsupport f ⊆ tsupport φ) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx ↦ h (hf hx))
  have hm (c : ST → ℝ) : tsupport (fun z ↦ c z * φ z) ⊆ tsupport φ :=
    tsupport_mul_subset_right (f := c) (g := φ)
  apply hx
  simp only [graphLinearWaveTranspose, hz ((partial_subset _ _).trans (partial_subset _ _)),
    hz ((partial_subset _ _).trans ((partial_subset _ _).trans (hm _))),
    hz ((partial_subset _ _).trans (hm _)), hz (hm _), Finset.sum_const_zero,
    sub_zero, add_zero]

/-- Local smoothness of the graph coefficients suffices for the transpose of a
compactly supported interior test to be globally smooth and compactly supported. -/
theorem graphLinearWaveTranspose_test_regular
    {D : Set ST} (hD : IsOpen D) (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V : ST → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (S ψ i j) D)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M ψ i) D)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B ψ (W p ψ h δ) i) D)
    (hT : ContDiffOn ℝ ∞ (T ψ (W p ψ h δ)) D)
    (hW : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D)
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) :
    ContDiff ℝ ∞ (graphLinearWaveTranspose p ψ h δ V φ) ∧
      HasCompactSupport (graphLinearWaveTranspose p ψ h δ V φ) := by
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_graphLinearWaveTranspose_subset p ψ h δ V φ))⟩
  have hm {c : ST → ℝ} (h : ContDiffOn ℝ ∞ c D) :=
    smooth_mul_test hD h hφ hs
  exact (((((partial_smooth (partial_smooth hφ 0) 0).sub
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      partial_smooth (partial_smooth (hm (hS i j)) i.succ) j.succ)).sub
    (ContDiff.sum fun i _ ↦ partial_smooth (partial_smooth (hm (hM i)) i.succ) 0)).add
    (ContDiff.sum fun i _ ↦ partial_smooth (hm (hB i)) i.succ)).add
    (partial_smooth (hm hT) 0)).sub (hm hW)

/-- Two spatial integrations by parts and one weak time integration by parts
realize the transpose in terms of the selected displacement and velocity jets. -/
theorem graphLinearWaveTranspose_test_integrals
    {D : Set ST} (hD : IsOpen D) (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V : ST → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (S ψ i j) D)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M ψ i) D)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B ψ (W p ψ h δ) i) D)
    (hT : ContDiffOn ℝ ∞ (T ψ (W p ψ h δ)) D)
    (hW : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D)
    {q dq : ℝ → Space → ℂ}
    (ht : HasWeakSpacetimePartialOn D 0 (realSpatialJet q []) (realSpatialJet dq []))
    (hq : ∀ i w, HasWeakSpacetimePartialOn D (Fin.succ i)
      (realSpatialJet q w) (realSpatialJet q (i :: w)))
    (hdq : ∀ i, HasWeakSpacetimePartialOn D (Fin.succ i)
      (realSpatialJet dq []) (realSpatialJet dq [i]))
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    Integrable (fun x ↦ graphLinearWaveSource p ψ h δ V (realSpatialJet q) (realSpatialJet dq) x *
      φ x) volume ∧
    (∫ x, realSpatialJet q [] x * graphLinearWaveTranspose p ψ h δ V φ x) =
      -(∫ x, realSpatialJet dq [] x * ∂ᵢ 0 φ x) -
        ∫ x, graphLinearWaveSource p ψ h δ V (realSpatialJet q) (realSpatialJet dq) x * φ x := by
  have hm {c : ST → ℝ} (h : ContDiffOn ℝ ∞ c D) :=
    smooth_mul_test hD h hφ hs
  have hmc (c : ST → ℝ) : HasCompactSupport (fun x ↦ c x * φ x) := hc.mul_left
  have hms (c : ST → ℝ) : tsupport (fun x ↦ c x * φ x) ⊆ D :=
    (tsupport_mul_subset_right (f := c) (g := φ)).trans hs
  have hp {u : ST → ℝ} (hu : LocallyIntegrableOn u D volume) {c : ST → ℝ}
      (h : ContDiffOn ℝ ∞ c D) :
      Integrable (fun x ↦ u x * (c x * φ x)) volume :=
    integrable_mul_test hu (hm h).continuous (hmc c) (hms c)
  have h₀ := ht.2.2 _ (partial_smooth hφ 0)
    (hc.fderiv_apply ℝ (spacetimeBasisDirection 0)) ((partial_subset 0 φ).trans hs)
  have h₂ (i j : Fin 3) :
      (∫ x, realSpatialJet q [] x * ∂ᵢ j.succ (∂ᵢ i.succ (fun z ↦ S ψ i j z * φ z)) x) =
        ∫ x, realSpatialJet q [i, j] x * (S ψ i j x * φ x) := by
    let f := fun z ↦ S ψ i j z * φ z
    rw [(hq j []).2.2 _ (partial_smooth (hm (hS i j)) i.succ)
      ((hmc (S ψ i j)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
      ((partial_subset i.succ f).trans (hms (S ψ i j))),
      (hq i [j]).2.2 _ (hm (hS i j)) (hmc _) (hms _), neg_neg]
  have hmix (i : Fin 3) :
      (∫ x, realSpatialJet q [] x * ∂ᵢ 0 (∂ᵢ i.succ (fun z ↦ M ψ i z * φ z)) x) =
        ∫ x, realSpatialJet dq [i] x * (M ψ i x * φ x) := by
    let f := fun z ↦ M ψ i z * φ z
    rw [ht.2.2 _ (partial_smooth (hm (hM i)) i.succ)
      ((hmc (M ψ i)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
      ((partial_subset i.succ f).trans (hms (M ψ i))),
      (hdq i).2.2 _ (hm (hM i)) (hmc _) (hms _), neg_neg]
  have hs₁ (i : Fin 3) := (hq i []).2.2 _ (hm (hB i)) (hmc _) (hms _)
  have ht₁ := ht.2.2 _ (hm hT) (hmc _) (hms _)
  have hleft₀ := partial_test_integrable ht.1 (partial_smooth hφ 0)
    (hc.fderiv_apply ℝ (spacetimeBasisDirection 0)) ((partial_subset 0 φ).trans hs) 0
  have hl₂ (i j : Fin 3) := partial_test_integrable ht.1 (partial_smooth (hm (hS i j)) i.succ)
    ((hmc (S ψ i j)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
    ((partial_subset i.succ _).trans (hms (S ψ i j))) j.succ
  have hlm (i : Fin 3) := partial_test_integrable ht.1 (partial_smooth (hm (hM i)) i.succ)
    ((hmc (M ψ i)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
    ((partial_subset i.succ _).trans (hms (M ψ i))) 0
  have hls (i : Fin 3) := partial_test_integrable ht.1 (hm (hB i)) (hmc _) (hms _) i.succ
  have hlt := partial_test_integrable ht.1 (hm hT) (hmc _) (hms _) 0
  have hlz := hp ht.1 hW
  have hr₂ (i j : Fin 3) := hp (hq i [j]).2.1 (hS i j)
  have hrm (i : Fin 3) := hp (hdq i).2.1 (hM i)
  have hrs (i : Fin 3) := hp (hq i []).2.1 (hB i)
  have hrt := hp ht.2.1 hT
  have hrz := hp ht.1 hW
  have collect {f : Fin 3 → ST → ℝ}
      (hf : ∀ i, Integrable (f i) volume) :
      Integrable (fun x ↦ ∑ i, f i x) volume :=
    integrable_finsetSum _ fun i _ ↦ hf i
  have hsource (x : ST) :
      graphLinearWaveSource p ψ h δ V (realSpatialJet q) (realSpatialJet dq) x * φ x =
        (∑ i : Fin 3, ∑ j : Fin 3, realSpatialJet q [i, j] x * (S ψ i j x * φ x)) +
        (∑ i : Fin 3, realSpatialJet dq [i] x * (M ψ i x * φ x)) +
        (∑ i : Fin 3, realSpatialJet q [i] x * (B ψ (W p ψ h δ) i x * φ x)) +
        realSpatialJet dq [] x * (T ψ (W p ψ h δ) x * φ x) +
        realSpatialJet q [] x * (graphLinearWaveZero p ψ h δ V x * φ x) := by
    simp only [graphLinearWaveSource, graphLinearWaveZero, add_mul, sub_mul, Finset.sum_mul,
      neg_div]
    simp_rw [show ∀ i j : Fin 3, S ψ i j x * realSpatialJet q [i, j] x * φ x =
        realSpatialJet q [i, j] x * (S ψ i j x * φ x) from fun _ _ ↦ by ring,
      show ∀ i : Fin 3, M ψ i x * realSpatialJet dq [i] x * φ x =
        realSpatialJet dq [i] x * (M ψ i x * φ x) from fun _ ↦ by ring,
      show ∀ i : Fin 3, B ψ (W p ψ h δ) i x * realSpatialJet q [i] x * φ x =
        realSpatialJet q [i] x * (B ψ (W p ψ h δ) i x * φ x) from fun _ ↦ by ring]
    ring
  have hrS := collect fun i ↦ collect (hr₂ i)
  have hrM := collect hrm
  have hrB := collect hrs
  refine ⟨?_, ?_⟩
  · simp_rw [hsource]
    exact (((hrS.add hrM).add hrB).add hrt).add hrz
  simp only [graphLinearWaveTranspose, mul_sub, mul_add, Finset.mul_sum]
  have hlS := collect fun i ↦ collect (hl₂ i)
  have hlM := collect hlm
  have hlB := collect hls
  have l₁ := integral_sub hleft₀ hlS
  have l₂ := integral_sub (hleft₀.sub hlS) hlM
  have l₃ := integral_add ((hleft₀.sub hlS).sub hlM) hlB
  have l₄ := integral_add (((hleft₀.sub hlS).sub hlM).add hlB) hlt
  have l₅ := integral_sub ((((hleft₀.sub hlS).sub hlM).add hlB).add hlt) hlz
  simp only [Pi.add_apply, Pi.sub_apply] at l₂ l₃ l₄ l₅
  rw [l₅, l₄, l₃, l₂, l₁, h₀, ht₁]
  rw [integral_finsetSum _ (fun i _ ↦ collect (hl₂ i)),
    integral_finsetSum _ (fun i _ ↦ hlm i), integral_finsetSum _ (fun i _ ↦ hls i)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hl₂ _ j), h₂, hmix, hs₁, Finset.sum_neg_distrib]
  simp_rw [hsource]
  have r₁ := integral_add hrS hrM
  have r₂ := integral_add (hrS.add hrM) hrB
  have r₃ := integral_add ((hrS.add hrM).add hrB) hrt
  have r₄ := integral_add (((hrS.add hrM).add hrB).add hrt) hrz
  simp only [Pi.add_apply] at r₂ r₃ r₄
  rw [r₄, r₃, r₂, r₁, integral_finsetSum _ (fun i _ ↦ collect (hr₂ i)),
    integral_finsetSum _ (fun i _ ↦ hrm i), integral_finsetSum _ (fun i _ ↦ hrs i)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hr₂ _ j)]
  ring

private theorem tsupport_real_to_complex_subset (φ : ST → ℝ) :
    tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ :=
  tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ

private theorem hasCompactSupport_real_to_complex {φ : ST → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ (φ x : ℂ)) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_real_to_complex_subset φ)

/-- The real part of the joint Fourier pairing is ordinary physical integration
against the real inverse Fourier field on compact real interior tests. -/
theorem joinWaveSelectionPairing_realSpatialJet_integrals
    {a : ℝ} {u : ℝ → Space → ℂ} (hu : Measurable (uncurry u))
    (hu₂ : MemLp (uncurry u) 2 (backwardSourceMeasure a))
    (hu₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (u s))
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    Integrable (fun x ↦ realSpatialJet u [] x * φ x) volume ∧
    (joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (uncurry u)).re =
      ∫ x, realSpatialJet u [] x * φ x := by
  classical
  let ν : Measure ℝ := volume.restrict (Ioi a)
  let U : ST → ℂ := fun x ↦ 𝓕⁻ (u x.1) x.2
  let FourierL2 := Lp ℂ 2 (volume : Measure Space)
  have hμ : backwardSourceMeasure a = ν.prod volume :=
    (backwardSourceMeasure_eq_sourceTailMeasure a).trans rfl
  have hU : Measurable U := measurable_fourierInv_spatial_slices hu
  have hφz : ContDiff ℝ ∞ (fun x ↦ (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hφzc := hasCompactSupport_real_to_complex hc
  have hI := joinWaveSelection_integrable_fieldPairing hφz hφzc hu₂
  rw [hμ] at hu₂ hI
  obtain ⟨hs₂, hn⟩ := (memLp_two_prod_iff_slice hu).mp hu₂
  let v (s : ℝ) : FourierL2 := if h : MemLp (u s) 2 volume then 𝓕⁻ (h.toLp _) else 0
  have hv : ∀ᵐ s ∂ν, v s =ᵐ[volume] fun x ↦ U (s, x) := by
    filter_upwards [hs₂, hu₁] with s hs₂ hs₁
    change MemLp (u s) 2 volume at hs₂
    simpa only [v, dite_eq_left hs₂] using fourierInv_toLp_ae_eq hs₁ hs₂
  have hF : ∀ᵐ s ∂ν, (𝓕 (v s) : FourierL2) =ᵐ[volume] u s := by
    filter_upwards [hs₂] with s hs₂
    change MemLp (u s) 2 volume at hs₂
    simpa only [v, dite_eq_left hs₂, fourier_fourierInv_eq] using hs₂.coeFn_toLp
  have hU₂ : MemLp U 2 (ν.prod volume) := by
    refine (memLp_two_prod_iff_slice hU).mpr ⟨hv.mono fun s h ↦ (Lp.memLp (v s)).ae_eq h, ?_⟩
    apply hn.ae_eq
    filter_upwards [hv, hF] with s hs' hF'
    change lpNorm (u s) 2 volume = lpNorm (fun x ↦ U (s, x)) 2 volume
    simp only [lpNorm, ← eLpNorm_congr_ae hs', ← eLpNorm_congr_ae hF', ← Lp.norm_def]
    exact Lp.norm_fourier_eq (v s)
  have htest : MemLp (fun x ↦ conj ((φ x : ℝ) : ℂ)) 2 (ν.prod volume) :=
    (contDiff_weightedPhysicalTest_conj hφz).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_weightedPhysicalTest_conj hφzc)
  have hi : Integrable (fun x ↦ U x * conj ((φ x : ℝ) : ℂ)) (ν.prod volume) :=
    hU₂.integrable_mul htest
  have he := integral_physical_eq_fourier_of_slice hφz hφzc hv hF hi
    (by simpa only [RCLike.inner_apply, backwardWaveSpatialFourier, uncurry_apply_pair] using hI)
  have hr : ν.prod (volume : Measure Space) =
      (volume : Measure ST).restrict (Ioi a ×ˢ (univ : Set Space)) := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hzero (x : ST) (hx : x ∉ Ioi a ×ˢ (univ : Set Space)) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
  have hire := hi.re
  simp only [RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, hr] at hire
  refine ⟨?_, ?_⟩
  · apply (integrableOn_iff_integrable_of_support_subset ?_).mp hire
    exact (support_mul_subset_right (fun x ↦ (U x).re) φ).trans ((subset_tsupport φ).trans hs)
  rw [joinWaveSelectionPairing, hμ]
  simp only [RCLike.inner_apply, backwardWaveSpatialFourier]
  rw [← he, ← RCLike.re_eq_complex_re, ← integral_re hi]
  simp only [RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change _ = ∫ x, (U x).re * φ x
  rw [hr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    mul_eq_zero_of_right _ (hzero x hx)

/-- On the inner ball, pairing a selected cutoff displacement against a local
test is the same as pairing its uncut profile. The geometry supplies the
plateau and the cutoff pairing theorem supplies the Fourier equality. -/
theorem GraphJoinCutoffGeometry.joinWaveSelectionPairing_eq_uncut
    {R a r : ℝ} (g : GraphJoinCutoffGeometry R) (hr : r ≤ g.r₁)
    {v : ST → ℂ} {q : ℝ → Space → ℂ} (hv : Measurable v)
    (hvneg : MemLp (fun x ↦ (japaneseBracket x.2)⁻¹ • v x) 2 (backwardSourceMeasure a))
    (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
    (hq : uncurry q =ᵐ[backwardSourceMeasure a] joinRegularCutoff g.ψ v)
    {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) r) :
    joinWaveSelectionPairing a φ (uncurry q) = joinWaveSelectionPairing a φ v := by
  rw [joinRegularCutoff_eq_joinOuterCutoff] at hq
  calc
    _ = joinWaveSelectionPairing a φ (joinOuterCutoff g.ψ v) := by
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
    _ = _ := joinWaveSelection_pairing_joinOuterCutoff_local g.ψ g.outer_real hφ hc
      (fun x hx ↦ interior_subset (g.outer_plateau
        (ball_subset_closedBall (ball_subset_ball hr (hs hx).2)))) hv hvneg (hq₂.ae_eq hq)

/-- A Fourier residual tested against the canonical physical transpose gives
the real graph residual on the cutoff plateau, with the same original forcing.
The weak time derivative is used only for the two differentiations in time
and for the time derivative in the mixed term. -/
theorem GraphJoinCutoffGeometry.graphLinearWave_test_residual
    {R a r : ℝ} (g : GraphJoinCutoffGeometry R) (hr : r ≤ g.r₁)
    {p : ℕ} (hp : 1 < p) {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a ×ˢ ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi a ×ˢ ball (0 : Space) r))
    (hgap : ∀ x ∈ Ioi a ×ˢ ball (0 : Space) r,
      let d := gradient (fun y ↦ ψ (x.1, y)) x.2
      ‖d‖ + ε ≤ 1 - inner ℝ d x.2)
    (hw : ∀ x ∈ Ioi a ×ˢ ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ x)
    {v : ST → ℂ} {q dq f : ℝ → Space → ℂ} (hv : Measurable v)
    (hvneg : MemLp (fun x ↦ (japaneseBracket x.2)⁻¹ • v x) 2 (backwardSourceMeasure a))
    (hq : uncurry q =ᵐ[backwardSourceMeasure a] joinRegularCutoff g.ψ v)
    (hqm : Measurable (uncurry q)) (hfm : Measurable (uncurry f))
    (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
    (hf₂ : MemLp (uncurry f) 2 (backwardSourceMeasure a))
    (hq₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (q s))
    (hf₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (f s))
    (ht : HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) 0
      (realSpatialJet q []) (realSpatialJet dq []))
    (hqs : ∀ i w, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) (Fin.succ i)
      (realSpatialJet q w) (realSpatialJet q (i :: w)))
    (hdqs : ∀ i, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) (Fin.succ i)
      (realSpatialJet dq []) (realSpatialJet dq [i]))
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) r) :
    (∫ x, realSpatialJet dq [] x * ∂ᵢ 0 φ x) +
      (∫ x, (graphLinearWaveSource p ψ h δ V (realSpatialJet q) (realSpatialJet dq) x +
        (𝓕⁻ (f x.1) x.2).re) * φ x) =
    (joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (uncurry f) -
      joinWaveSelectionPairing a (fun x ↦ (graphLinearWaveTranspose p ψ h δ V φ x : ℂ))
        v).re := by
  let D := Ioi a ×ˢ ball (0 : Space) r
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_ball
  obtain ⟨hS, hM, hB, hT, hpow⟩ := contDiffOn_graph_scalar_coefficients (δ := δ)
    hD hp hψ hV hh hε hgap hw
  have hZ : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D := by
    let l : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le (Nat.one_le_of_lt hp)⟩
    have he : graphScalarPower p ψ h δ V l = graphLinearWaveZero p ψ h δ V := by
      funext x
      simp only [graphScalarPower, graphLinearWaveZero, l, one_ne_zero, ite_false, ite_true,
        neg_div]
    exact he ▸ hpow l
  let A := graphLinearWaveTranspose p ψ h δ V φ
  obtain ⟨hA, hAc⟩ := graphLinearWaveTranspose_test_regular hD p ψ h δ V hS hM hB hT hZ hφ hc hs
  have hAs : tsupport A ⊆ D :=
    (tsupport_graphLinearWaveTranspose_subset p ψ h δ V φ).trans hs
  have hstrip : D ⊆ Ioi a ×ˢ (univ : Set Space) := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨hfI, hfE⟩ := joinWaveSelectionPairing_realSpatialJet_integrals hfm hf₂ hf₁
    hφ hc (hs.trans hstrip)
  obtain ⟨_, hAE⟩ := joinWaveSelectionPairing_realSpatialJet_integrals hqm hq₂ hq₁
    hA hAc (hAs.trans hstrip)
  have hcut := g.joinWaveSelectionPairing_eq_uncut hr hv hvneg hq₂ hq
    (Complex.ofRealCLM.contDiff.comp hA) (hasCompactSupport_real_to_complex hAc)
    ((tsupport_real_to_complex_subset A).trans hAs)
  obtain ⟨hSI, hSE⟩ := graphLinearWaveTranspose_test_integrals hD p ψ h δ V
    hS hM hB hT hZ ht hqs hdqs hφ hc hs
  change (joinWaveSelectionPairing a (fun x ↦ (A x : ℂ)) (uncurry q)).re = _ at hAE
  change joinWaveSelectionPairing a (fun x ↦ (A x : ℂ)) (uncurry q) =
    joinWaveSelectionPairing a (fun x ↦ (A x : ℂ)) v at hcut
  rw [hcut] at hAE
  change _ = (joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (uncurry f) -
    joinWaveSelectionPairing a (fun x ↦ (A x : ℂ)) v).re
  simp only [realSpatialJet_nil] at hfE hfI
  rw [Complex.sub_re, hfE, hAE, hSE]
  simp_rw [add_mul]
  rw [integral_add hSI hfI]
  ring

/-- A weak time identity for the selected Fourier displacement and velocity
implies their weak time relationship as inverse Fourier fields. -/
theorem hasWeakSpacetimePartialOn_realSpatialJet_of_joinWaveSelectionPairing
    {a : ℝ} {D : Set ST} (hD : D ⊆ Ioi a ×ˢ (univ : Set Space))
    {q dq : ℝ → Space → ℂ} (hq : Measurable (uncurry q)) (hdq : Measurable (uncurry dq))
    (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
    (hdq₂ : MemLp (uncurry dq) 2 (backwardSourceMeasure a))
    (hq₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (q s))
    (hdq₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (dq s))
    (hqL : LocallyIntegrableOn (realSpatialJet q []) D volume)
    (hdqL : LocallyIntegrableOn (realSpatialJet dq []) D volume)
    (ht : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      joinWaveSelectionPairing a (fun x ↦ (∂ᵢ 0 φ x : ℂ)) (uncurry q) =
        -joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (uncurry dq)) :
    HasWeakSpacetimePartialOn D 0 (realSpatialJet q []) (realSpatialJet dq []) := by
  refine ⟨hqL, hdqL, ?_⟩
  intro φ hφ hc hs
  have he₁ := (joinWaveSelectionPairing_realSpatialJet_integrals hq hq₂ hq₁
    (partial_smooth hφ 0) (hc.fderiv_apply ℝ (spacetimeBasisDirection 0))
    ((partial_subset 0 φ).trans (hs.trans hD))).2
  have he₂ := (joinWaveSelectionPairing_realSpatialJet_integrals hdq hdq₂ hdq₁
    hφ hc (hs.trans hD)).2
  rw [← he₁, ← he₂, ht φ hφ hc hs, Complex.neg_re]

end NLW
