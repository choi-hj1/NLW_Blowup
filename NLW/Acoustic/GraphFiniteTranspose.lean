module

public import NLW.Acoustic.GraphTestRealization

import NLW.Acoustic.GraphCoefficientSmooth
import Mathlib.Tactic.Ring

/-! # Finite-order integration by parts for graph wave tests -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped BigOperators ContDiff InnerProductSpace Topology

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

private theorem tsupport_real_to_complex_subset (φ : ST → ℝ) :
    tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ :=
  tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ

private theorem hasCompactSupport_real_to_complex {φ : ST → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ (φ x : ℂ)) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_real_to_complex_subset φ)

/-- The transpose realizes the graph source using displacement jets through order two
and velocity jets through order one. Each weak partial includes local integrability of
its two fields. The time partial moves one test derivative onto the velocity. -/
theorem graphLinearWaveTranspose_test_integrals_finite
    {D : Set ST} (hD : IsOpen D) (p : ℕ) (ψ : ST → ℝ) (h δ : ℝ) (V : ST → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (S ψ i j) D)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M ψ i) D)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B ψ (W p ψ h δ) i) D)
    (hT : ContDiffOn ℝ ∞ (T ψ (W p ψ h δ)) D)
    (hW : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D)
    {U Vt : List (Fin 3) → ST → ℝ}
    (ht : HasWeakSpacetimePartialOn D 0 (U []) (Vt []))
    (hq₁ : ∀ (i : Fin 3), HasWeakSpacetimePartialOn D i.succ (U []) (U [i]))
    (hq₂ : ∀ (i j : Fin 3), HasWeakSpacetimePartialOn D i.succ (U [j]) (U [i, j]))
    (hdq : ∀ i, HasWeakSpacetimePartialOn D (Fin.succ i)
      (Vt []) (Vt [i]))
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    Integrable (fun x ↦ graphLinearWaveSource p ψ h δ V U Vt x *
      φ x) volume ∧
    (∫ x, U [] x * graphLinearWaveTranspose p ψ h δ V φ x) =
      -(∫ x, Vt [] x * ∂ᵢ 0 φ x) -
        ∫ x, graphLinearWaveSource p ψ h δ V U Vt x * φ x := by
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
      (∫ x, U [] x * ∂ᵢ j.succ (∂ᵢ i.succ (fun z ↦ S ψ i j z * φ z)) x) =
        ∫ x, U [i, j] x * (S ψ i j x * φ x) := by
    let f := fun z ↦ S ψ i j z * φ z
    rw [(hq₁ j).2.2 _ (partial_smooth (hm (hS i j)) i.succ)
      ((hmc (S ψ i j)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
      ((partial_subset i.succ f).trans (hms (S ψ i j))),
      (hq₂ i j).2.2 _ (hm (hS i j)) (hmc _) (hms _), neg_neg]
  have hmix (i : Fin 3) :
      (∫ x, U [] x * ∂ᵢ 0 (∂ᵢ i.succ (fun z ↦ M ψ i z * φ z)) x) =
        ∫ x, Vt [i] x * (M ψ i x * φ x) := by
    let f := fun z ↦ M ψ i z * φ z
    rw [ht.2.2 _ (partial_smooth (hm (hM i)) i.succ)
      ((hmc (M ψ i)).fderiv_apply ℝ (spacetimeBasisDirection i.succ))
      ((partial_subset i.succ f).trans (hms (M ψ i))),
      (hdq i).2.2 _ (hm (hM i)) (hmc _) (hms _), neg_neg]
  have hs₁ (i : Fin 3) := (hq₁ i).2.2 _ (hm (hB i)) (hmc _) (hms _)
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
  have hr₂ (i j : Fin 3) := hp (hq₂ i j).2.1 (hS i j)
  have hrm (i : Fin 3) := hp (hdq i).2.1 (hM i)
  have hrs (i : Fin 3) := hp (hq₁ i).2.1 (hB i)
  have hrt := hp ht.2.1 hT
  have hrz := hlz
  have collect {f : Fin 3 → ST → ℝ}
      (hf : ∀ i, Integrable (f i) volume) :
      Integrable (fun x ↦ ∑ i, f i x) volume :=
    integrable_finsetSum _ fun i _ ↦ hf i
  have hsource (x : ST) :
      graphLinearWaveSource p ψ h δ V U Vt x * φ x =
        (∑ i : Fin 3, ∑ j : Fin 3, U [i, j] x * (S ψ i j x * φ x)) +
        (∑ i : Fin 3, Vt [i] x * (M ψ i x * φ x)) +
        (∑ i : Fin 3, U [i] x * (B ψ (W p ψ h δ) i x * φ x)) +
        Vt [] x * (T ψ (W p ψ h δ) x * φ x) +
        U [] x * (graphLinearWaveZero p ψ h δ V x * φ x) := by
    simp only [graphLinearWaveSource, graphLinearWaveZero, add_mul, sub_mul, Finset.sum_mul,
      neg_div]
    simp_rw [show ∀ i j : Fin 3, S ψ i j x * U [i, j] x * φ x =
        U [i, j] x * (S ψ i j x * φ x) from fun _ _ ↦ by ring,
      show ∀ i : Fin 3, M ψ i x * Vt [i] x * φ x =
        Vt [i] x * (M ψ i x * φ x) from fun _ ↦ by ring,
      show ∀ i : Fin 3, B ψ (W p ψ h δ) i x * U [i] x * φ x =
        U [i] x * (B ψ (W p ψ h δ) i x * φ x) from fun _ ↦ by ring]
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

/-- A Fourier residual tested against the canonical physical transpose gives
the real graph residual on the cutoff plateau, with the same original forcing.
The spatial hypotheses concern the first two orders of displacement and the first
order of velocity. The forcing can be any Fourier profile satisfying the pairing
hypotheses. -/
theorem GraphJoinCutoffGeometry.graphLinearWave_test_residual_finite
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
    (hqs₁ : ∀ (i : Fin 3), HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) i.succ
      (realSpatialJet q []) (realSpatialJet q [i]))
    (hqs₂ : ∀ (i j : Fin 3), HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) i.succ
      (realSpatialJet q [j]) (realSpatialJet q [i, j]))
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
  obtain ⟨hSI, hSE⟩ := graphLinearWaveTranspose_test_integrals_finite hD p ψ h δ V
    hS hM hB hT hZ ht hqs₁ hqs₂ hdqs hφ hc hs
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

end NLW
