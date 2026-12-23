module

public import NLW.Acoustic.VanishCloseSlotCovAmplitude
public import NLW.Scalar.LowCrossTime

import all NLW.Scalar.WeylCompactLimit
import all NLW.Scalar.WeylCompactCovector
import all NLW.Scalar.WindowFourierDecay
import all NLW.Scalar.AnnularSeparation
import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.FourierField
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform slow time derivatives of quantized tests

Lemma 8.9: the derivative of a test along the evolution is `H⁻¹ Q_θ` plus a term which is bounded
uniformly in the scale. Here this is proved in operator norm for the slow variables. In the
compactified coordinates of the covector and of the two scales the slow evolution is the flow of a
smooth vector field which does not depend on the scale. Hence every slow derivative of an evaluated
test is again the evaluation of a smooth function on a fixed compact set.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "μw" => slotCovShiftMeasure slotCovWeight

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a symbol along a vector field in the parameters. -/
def slotCovFlowDeriv (X : E → E) (F : E × Space → ℂ) (w : E × Space) : ℂ :=
  fderiv ℝ F w (X w.1, 0)

/-- A symbol which is smooth over a set of parameters and supported in `K`. -/
structure SlotCovFamily (U : Set E) (K : Set Space) (F : E × Space → ℂ) : Prop where
  contDiffAt : ∀ e ∈ U, ∀ y, ContDiffAt ℝ ∞ F (e, y)
  eq_zero : ∀ e, ∀ y ∉ K, F (e, y) = 0

variable {U : Set E} {K : Set Space} {F : E × Space → ℂ}

theorem SlotCovFamily.flowDeriv (hF : SlotCovFamily U K F) (hK : IsCompact K) {X : E → E}
    (hX : ContDiff ℝ ∞ X) : SlotCovFamily U K (slotCovFlowDeriv X F) := by
  refine ⟨fun e he y ↦ ?_, fun e y hy ↦ ?_⟩
  · exact ((hF.contDiffAt e he y).fderiv_right (by simp)).clm_apply
      ((hX.comp contDiff_fst).prodMk contDiff_const).contDiffAt
  · have h : F =ᶠ[𝓝 (e, y)] fun _ ↦ 0 := by
      filter_upwards [(continuous_snd.continuousAt (x := (e, y))).eventually
        (hK.isClosed.isOpen_compl.mem_nhds hy)] with w hw
      exact hF.eq_zero w.1 w.2 hw
    rw [slotCovFlowDeriv, h.fderiv_eq]
    simp

private theorem SlotCovFamily.slice (hF : SlotCovFamily U K F) (hK : IsCompact K) {e : E}
    (he : e ∈ U) : ContDiff ℝ ∞ (fun y ↦ F (e, y)) ∧ tsupport (fun y ↦ F (e, y)) ⊆ K := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun y ↦ (hF.contDiffAt e he y).comp y
    (contDiffAt_const.prodMk contDiffAt_id), closure_minimal (fun y hy ↦ ?_) hK.isClosed⟩
  by_contra h
  exact hy (hF.eq_zero e y h)

/-- The Fourier amplitudes are bounded by the density of the shift measure, uniformly over a
compact set of parameters. -/
private theorem SlotCovFamily.exists_bound (hF : SlotCovFamily U K F) (hU : IsCompact U)
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ e ∈ U, ∀ z, ‖slotCovAmplitude (fun _ y ↦ F (e, y)) z 0‖ ≤ C) ∧
      ∀ e ∈ U, ∀ y, ‖F (e, y)‖ ≤ C := by
  have hj (j : Fin 13) : ∃ D : ℝ, ∀ w ∈ U ×ˢ K, ‖iteratedFDeriv ℝ (j : ℕ) F w‖ ≤ D :=
    (hU.prod hK).exists_bound_of_continuousOn fun w hw ↦
      ((hF.contDiffAt w.1 hw.1 w.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose D hD using hj
  let L := ∑ j, |D j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hjet (e : E) (he : e ∈ U) (j : ℕ) (hj : j ≤ 2 * 6) (y : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F (e, y)) y‖ ≤ L := by
    by_cases hy : y ∈ K
    · refine (norm_iteratedFDeriv_spatial_slice (hF.contDiffAt e he y) j).trans ?_
      refine ((hD ⟨j, by omega⟩ (e, y) ⟨he, hy⟩).trans (le_abs_self _)).trans ?_
      exact Finset.single_le_sum (f := fun j ↦ |D j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ _)
    · have h₀ : y ∉ tsupport (fun y ↦ F (e, y)) := fun h ↦ hy ((hF.slice hK he).2 h)
      have h₁ : iteratedFDeriv ℝ j (fun y ↦ F (e, y)) y = 0 := by
        by_contra h
        exact h₀ (support_iteratedFDeriv_subset (𝕜 := ℝ) j h)
      rw [h₁, norm_zero]
      exact hL
  have hC : 0 ≤ compactFourierDecayConstant 6 K := by
    unfold compactFourierDecayConstant
    positivity
  refine ⟨compactFourierDecayConstant 6 K * L + L, by positivity, fun e he z ↦ ?_,
    fun e he y ↦ ?_⟩
  · have h := norm_fourier_le_compact_derivative_bound (n := 6) hK
      ((hF.slice hK he).1.of_le (by simp)) (hF.slice hK he).2 (hjet e he) z
    rw [slotCovAmplitude, norm_smul]
    exact (slotCov_norm_mul_bound h).trans (le_add_of_nonneg_right hL)
  · have h := hjet e he 0 (by norm_num) y
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_add_of_nonneg_left (mul_nonneg hC hL))
where
  slotCov_norm_mul_bound {r : ℝ} {z : Space} {C : ℝ}
      (h : r ≤ C * japaneseBracket z ^ (-(↑(2 * 6) : ℤ))) : ‖(slotCovWeight z)⁻¹‖ * r ≤ C := by
    have hz := japaneseBracket_pos z
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (slotCovWeight_pos z).le), slotCovWeight, inv_inv]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hz.le _)).trans_eq ?_
    rw [show (-(↑(2 * 6) : ℤ)) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    field_simp

/-- Differentiation of the Fourier amplitude along the flow. -/
private theorem SlotCovFamily.hasDerivAt (hF : SlotCovFamily U K F) (hU : IsCompact U)
    (hK : IsCompact K) {X : E → E} (hX : ContDiff ℝ ∞ X) {γ : ℝ → E} (hγ : ∀ t, γ t ∈ U)
    {J : Set ℝ} (hJ : IsOpen J) (hd : ∀ t ∈ J, HasDerivAt γ (X (γ t)) t) {t : ℝ} (ht : t ∈ J)
    (z ξ : Space) :
    HasDerivAt (fun s ↦ slotCovAmplitude (fun _ y ↦ F (γ s, y)) z ξ)
      (slotCovAmplitude (fun _ y ↦ slotCovFlowDeriv X F (γ t, y)) z ξ) t := by
  have hF' := hF.flowDeriv hK hX
  obtain ⟨C, hC, -, hb⟩ := hF'.exists_bound hU hK
  have hci {G : E × Space → ℂ} (hG : SlotCovFamily U K G) (s : ℝ) :
      Integrable (fun y ↦ G (γ s, y)) :=
    (hG.slice hK (hγ s)).1.continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (hG.slice hK (hγ s)).2)
  have hint {G : E × Space → ℂ} (hG : SlotCovFamily U K G) (s : ℝ) :
      Integrable fun y ↦ Real.fourierChar (-⟪y, z⟫_ℝ) • G (γ s, y) :=
    (Real.fourierIntegral_convergent_iff z).2 (hci hG s)
  have hpt (y : Space) (s : ℝ) (hs : s ∈ J) :
      HasDerivAt (fun s ↦ F (γ s, y)) (slotCovFlowDeriv X F (γ s, y)) s :=
    ((hF.contDiffAt _ (hγ s) y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hd s hs).prodMk (hasDerivAt_const s y))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space))
    (F := fun s y ↦ Real.fourierChar (-⟪y, z⟫_ℝ) • F (γ s, y))
    (F' := fun s y ↦ Real.fourierChar (-⟪y, z⟫_ℝ) • slotCovFlowDeriv X F (γ s, y))
    (bound := K.indicator fun _ ↦ C) (hJ.mem_nhds ht)
    (.of_forall fun s ↦ (hint hF s).aestronglyMeasurable) (hint hF t)
    (hint hF' t).aestronglyMeasurable (.of_forall fun y s hs ↦ ?_)
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    (.of_forall fun y s hs ↦ ?_)).2
  · simp only [slotCovAmplitude, Real.fourier_eq]
    exact h.const_smul (slotCovWeight z)⁻¹
  · rw [Circle.norm_smul]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hb _ (hγ s) y
    · rw [indicator_of_notMem hy, hF'.eq_zero _ y hy, norm_zero]
  · exact (hpt y s hs).const_smul (Real.fourierChar (-⟪y, z⟫_ℝ))

/-- Lemma 8.9: a family of symbols on a compact set of parameters, evaluated along a flow which may
depend on the covector, is quantized by operators with one derivative on the open flow interval. The
operators and the derivative are bounded, the derivative is continuous there, and the bounds do not
depend on the flow line. -/
theorem SlotCovFamily.exists_quantization (hF : SlotCovFamily U K F) (hU : IsCompact U)
    (hK : IsCompact K) {X : E → E} (hX : ContDiff ℝ ∞ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ → Space → E), (∀ t ξ, γ t ξ ∈ U) → (∀ t, Continuous (γ t)) →
      ∀ J : Set ℝ, IsOpen J → (∀ t ∈ J, ∀ ξ, HasDerivAt (fun s ↦ γ s ξ) (X (γ t ξ)) t) →
      ∃ S S' : ℝ → Op,
        (∀ t (u : L²), S t u =ᵐ[volume]
          weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ F (γ t ξ, y)) z) u) ∧
        (∀ t, ‖S t‖ ≤ C ∧ ‖S' t‖ ≤ C) ∧
        ∀ t ∈ J, HasDerivAt S (S' t) t ∧ ContinuousAt S' t := by
  have := isFiniteMeasure_slotCovWeight
  let F₁ := slotCovFlowDeriv X F
  let F₂ := slotCovFlowDeriv X F₁
  let F₃ := slotCovFlowDeriv X F₂
  have h₁ : SlotCovFamily U K F₁ := hF.flowDeriv hK hX
  have h₂ : SlotCovFamily U K F₂ := h₁.flowDeriv hK hX
  have h₃ : SlotCovFamily U K F₃ := h₂.flowDeriv hK hX
  obtain ⟨C₀, hC₀, hb₀, -⟩ := hF.exists_bound hU hK
  obtain ⟨C₁, hC₁, hb₁, -⟩ := h₁.exists_bound hU hK
  obtain ⟨C₂, hC₂, hb₂, -⟩ := h₂.exists_bound hU hK
  obtain ⟨C₃, hC₃, hb₃, -⟩ := h₃.exists_bound hU hK
  let D := C₀ + C₁ + C₂ + C₃
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (μw).real univ, by positivity, fun γ hγ hγc J hJ hd ↦ ?_⟩
  let a (G : E × Space → ℂ) (t : ℝ) (z ξ : Space) : ℂ :=
    slotCovAmplitude (fun η y ↦ G (γ t η, y)) z ξ
  have hm {G : E × Space → ℂ} (hG : SlotCovFamily U K G) (t : ℝ) :
      Measurable (Function.uncurry (a G t)) := by
    have hc : Continuous fun w : Space × Space ↦ G (γ t w.2, w.1) :=
      continuous_iff_continuousAt.mpr fun w ↦
        (hG.contDiffAt _ (hγ t w.2) w.1).continuousAt.comp
          (f := fun w : Space × Space ↦ (γ t w.2, w.1))
          (((hγc t).comp continuous_snd).prodMk continuous_fst).continuousAt
    exact (measurable_slotCovWeight.inv.comp measurable_fst).smul
      (measurable_window_spatial_fourier (q := fun y ξ ↦ G (γ t ξ, y)) hc.measurable)
  have hb {G : E × Space → ℂ} {C : ℝ} (hC : C ≤ D)
      (h : ∀ e ∈ U, ∀ z, ‖slotCovAmplitude (fun _ y ↦ G (e, y)) z 0‖ ≤ C) (t : ℝ) (z ξ : Space) :
      ‖a G t z ξ‖ ≤ D := (h _ (hγ t ξ) z).trans hC
  have hle₀ : C₀ ≤ D := by dsimp only [D]; linarith
  have hle₁ : C₁ ≤ D := by dsimp only [D]; linarith
  have hle₂ : C₂ ≤ D := by dsimp only [D]; linarith
  have hle₃ : C₃ ≤ D := by dsimp only [D]; linarith
  have hq {G : E × Space → ℂ} (hG : SlotCovFamily U K G) (hGb : ∀ t z ξ, ‖a G t z ξ‖ ≤ D) (t : ℝ) :
      ∃ T : Op, (∀ u : L², T u =ᵐ[volume] weylFourierOp μw (a G t) u) ∧
        ‖T‖ ≤ D * (μw).real univ := by
    obtain ⟨T, hT, hn⟩ := exists_weylFourierOp_clm (μ := μw) (hm hG t) (integrable_const D)
      (.of_forall fun z ξ ↦ hGb t z ξ)
    refine ⟨T, hT, hn.trans_eq ?_⟩
    rw [integral_const, smul_eq_mul, mul_comm]
  choose S hS hSn using hq hF (hb hle₀ hb₀)
  choose S' hS' hSn' using hq h₁ (hb hle₁ hb₁)
  choose S'' hS'' _ using hq h₂ (hb hle₂ hb₂)
  have hder {G : E × Space → ℂ} (hG : SlotCovFamily U K G) (t : ℝ) (ht : t ∈ J) (z ξ : Space) :
      HasDerivAt (fun s ↦ a G s z ξ) (a (slotCovFlowDeriv X G) t z ξ) t :=
    hG.hasDerivAt hU hK hX (γ := fun s ↦ γ s ξ) (fun s ↦ hγ s ξ) hJ (fun s hs ↦ hd s hs ξ) ht z ξ
  refine ⟨S, S', fun t u ↦ ?_, fun t ↦ ⟨hSn t, hSn' t⟩, fun t ht ↦ ?_⟩
  · refine (hS t u).trans (.of_forall fun x ↦ ?_)
    exact weylFourierOp_slotCovShiftMeasure measurable_slotCovWeight slotCovWeight_pos
      (fun z ξ ↦ 𝓕 (fun y ↦ F (γ t ξ, y)) z) u x
  · obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.mp hJ t ht
    have hd₁ := hasDerivAt_weylFourierOp_clm (μ := μw) (q := a F) (qt := a F₁) (qtt := a F₂)
      (A := fun _ ↦ D) hr (integrable_const D) (fun s ↦ hm hF s) (hm h₁ t)
      (fun s ↦ .of_forall fun z ξ ↦ hb hle₀ hb₀ s z ξ) (.of_forall fun z ξ ↦ hb hle₁ hb₁ t z ξ)
      hS (hS' t) (.of_forall fun z s hs ξ ↦ ⟨hder hF s (hrJ hs) z ξ, hder h₁ s (hrJ hs) z ξ,
        hb hle₂ hb₂ s z ξ⟩)
    have hd₂ := hasDerivAt_weylFourierOp_clm (μ := μw) (q := a F₁) (qt := a F₂) (qtt := a F₃)
      (A := fun _ ↦ D) hr (integrable_const D) (fun s ↦ hm h₁ s) (hm h₂ t)
      (fun s ↦ .of_forall fun z ξ ↦ hb hle₁ hb₁ s z ξ) (.of_forall fun z ξ ↦ hb hle₂ hb₂ t z ξ)
      hS' (hS'' t) (.of_forall fun z s hs ξ ↦ ⟨hder h₁ s (hrJ hs) z ξ, hder h₂ s (hrJ hs) z ξ,
        hb hle₃ hb₃ s z ξ⟩)
    exact ⟨hd₁, hd₂.continuousAt⟩

end Flow

section Evaluated

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The compactified slow variables: the phase, the inverse logarithmic scale, the inverse
length of the covector, the two scale coordinates, and the normalized covector. -/
private abbrev SlowSpace (P : Type*) := ((P × ℝ) × ℝ × (ℝ × ℝ)) × Space

/-- The slow vector field in the compactified variables. It does not depend on the scale. -/
private def slowField (X : P → P) (δ : ℝ) (e : SlowSpace P) : SlowSpace P :=
  (((X e.1.1.1, -(δ * e.1.1.2 ^ 2)), 0, (-(δ * (e.1.2.2.1 * (1 - e.1.2.2.1))),
    -(δ * (1 + e.1.1.2) * (e.1.2.2.2 * (1 - e.1.2.2.2))))), 0)

private theorem contDiff_slowField {X : P → P} (hX : ContDiff ℝ ∞ X) (δ : ℝ) :
    ContDiff ℝ ∞ (slowField X δ) := by
  unfold slowField
  have h₁ : ContDiff ℝ ∞ fun e : SlowSpace P ↦ X e.1.1.1 := hX.comp (by fun_prop)
  exact ((h₁.prodMk (by fun_prop)).prodMk (contDiff_const.prodMk
    ((by fun_prop : ContDiff ℝ ∞ fun e : SlowSpace P ↦ -(δ * (e.1.2.2.1 * (1 - e.1.2.2.1)))).prodMk
      (by fun_prop)))).prodMk contDiff_const

private def slowSet (A : Set P) : Set (SlowSpace P) :=
  (fun w : (P × ℝ) × (ℝ × Space) × (ℝ × ℝ) ↦ ((w.1, w.2.1.1, w.2.2), w.2.1.2)) ''
    ((A ×ˢ Icc 0 1) ×ˢ (sphereParameters ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))

omit [NormedSpace ℝ P] in
private theorem isCompact_slowSet {A : Set P} (hA : IsCompact A) : IsCompact (slowSet A) :=
  ((hA.prod isCompact_Icc).prod
    (isCompact_sphereParameters.prod (isCompact_Icc.prod isCompact_Icc))).image (by fun_prop)

private theorem div_one_add_mem {r : ℝ} (hr : 0 ≤ r) : r / (1 + r) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The rate of `k / (1 + k)` for a quantity `k` with logarithmic rate `m`. -/
private theorem hasDerivAt_div_one_add {k : ℝ → ℝ} {m t : ℝ} (hk : HasDerivAt k (m * k t) t)
    (h₀ : 0 ≤ k t) : HasDerivAt (fun s ↦ k s / (1 + k s))
      (m * (k t / (1 + k t) * (1 - k t / (1 + k t)))) t := by
  have hn : 1 + k t ≠ 0 := by positivity
  refine (hk.div (hk.const_add 1) hn).congr_deriv ?_
  field_simp

/-- Lemma 8.9: the quantization of an evaluated compact test along the slow variables `p t`, `H = h
e^{-δ t}` and `N = max 1 (log (1 / H))` is differentiable in operator norm where `H < e^{-1}`. The
operators and their derivatives are bounded uniformly in `h` and in the phase curve, among all
curves following a fixed smooth vector field in a compact set. -/
theorem exists_slotCov_time_quantization
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {X : P → P} (hX : ContDiff ℝ ∞ X) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ → P, (∀ t, p t ∈ A) → (∀ t, HasDerivAt p (X (p t)) t) →
      ∀ h > (0 : ℝ),
      let H t := h * Real.exp (-δ * t)
      let N t := max 1 (Real.log (1 / H t))
      ∃ S S' : ℝ → Op,
        (∀ t (u : L²), S t u =ᵐ[volume] weylFourierOp volume
          (fun z ξ ↦ 𝓕 (compactWeylTestWithDirection B χ ρ Q (p t) (H t) (N t) ξ) z) u) ∧
        (∀ t, ‖S t‖ ≤ C ∧ ‖S' t‖ ≤ C) ∧
        ∀ t, H t < Real.exp (-1) → HasDerivAt S (S' t) t ∧ ContinuousAt S' t := by
  let B' (w : (P × ℝ) × Space) : Space →L[ℝ] Space := B (w.1.1, w.2)
  let Q' (w : (P × ℝ) × Space × Space × (ℝ × ℝ)) : ℂ := Q (w.1.1, w.2)
  have hB' : ContDiff ℝ ∞ B' := hB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hQ' : ContDiff ℝ ∞ Q' := hQ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let F (w : SlowSpace P × Space) : ℂ := compactWeylTestLift B' χ ρ Q' (w.1.1, w.1.2, w.2)
  have hassoc : ContDiff ℝ ∞ fun w : SlowSpace P × Space ↦ (w.1.1, w.1.2, w.2) := by fun_prop
  have hF : SlotCovFamily (slowSet A) K F := by
    refine ⟨?_, fun e y hy ↦ ?_⟩
    · rintro _ ⟨⟨⟨p, e⟩, ⟨s, v⟩, u, l⟩, ⟨⟨hp, _⟩, hsv, hu, hl⟩, rfl⟩ y
      exact (contDiffAt_compactWeylTestLift (A := A ×ˢ (univ : Set ℝ)) hc
        (fun q hq ↦ hEll q.1 hq.1) hB' hχ hQ' hρ hε hlo hhi (p := (p, e)) ⟨hp, mem_univ e⟩
        hsv hu hl).comp (((((p, e), s, (u, l)), v), y) : SlowSpace P × Space) hassoc.contDiffAt
    · have h₀ : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχK h)
      simp only [F, compactWeylTestLift, h₀, zero_mul, mul_zero]
  obtain ⟨C, hC, hquant⟩ := hF.exists_quantization (isCompact_slowSet hA) hK
    (contDiff_slowField hX δ)
  refine ⟨C, hC, ?_⟩
  intro p hp hpd h hh H N
  have hH (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hN (t : ℝ) : 1 ≤ N t := le_max_left _ _
  have hN₀ (t : ℝ) : 0 < N t := one_pos.trans_le (hN t)
  let s (ξ : Space) : ℝ := (japaneseBracket ξ)⁻¹
  have hs (ξ : Space) : 0 < s ξ := inv_pos.mpr (japaneseBracket_pos ξ)
  let γ (t : ℝ) (ξ : Space) : SlowSpace P :=
    (((p t, (N t)⁻¹), s ξ, twoScaleCoordinates (H t / s ξ) (N t)), s ξ • ξ)
  have hγ (t : ℝ) (ξ : Space) : γ t ξ ∈ slowSet A :=
    ⟨((p t, (N t)⁻¹), (s ξ, s ξ • ξ), twoScaleCoordinates (H t / s ξ) (N t)),
      ⟨⟨hp t, inv_nonneg.mpr (hN₀ t).le, inv_le_one_of_one_le₀ (hN t)⟩,
        normalized_mem_sphereParameters ξ, div_one_add_mem (div_nonneg (hH t).le (hs ξ).le),
        div_one_add_mem (div_nonneg (div_nonneg (hH t).le (hs ξ).le) (hN₀ t).le)⟩, rfl⟩
  have hsc : Continuous s := (lipschitzWith_japaneseBracket (E := Space)).continuous.inv₀
    fun ξ ↦ (japaneseBracket_pos ξ).ne'
  have hγc (t : ℝ) : Continuous (γ t) := by
    have hk : Continuous fun ξ ↦ H t / s ξ := continuous_const.div hsc fun ξ ↦ (hs ξ).ne'
    have hkn (ξ : Space) : 0 ≤ H t / s ξ := div_nonneg (hH t).le (hs ξ).le
    have hkN : Continuous fun ξ ↦ H t / s ξ / N t := hk.div_const _
    have hc₂ : Continuous fun ξ ↦ twoScaleCoordinates (H t / s ξ) (N t) :=
      (hk.div (continuous_const.add hk) fun ξ ↦ (add_pos_of_pos_of_nonneg one_pos (hkn ξ)).ne').prodMk
        (hkN.div (continuous_const.add hkN) fun ξ ↦
          (add_pos_of_pos_of_nonneg one_pos (div_nonneg (hkn ξ) (hN₀ t).le)).ne')
    exact (continuous_const.prodMk (hsc.prodMk hc₂)).prodMk (hsc.smul continuous_id)
  have hHd (t : ℝ) : HasDerivAt H (-δ * H t) t := by
    refine ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul h).congr_deriv ?_
    change h * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h * Real.exp (-δ * t))
    ring
  let J : Set ℝ := {t | H t < Real.exp (-1)}
  have hHc : Continuous H := by fun_prop
  have hJ : IsOpen J := isOpen_lt hHc continuous_const
  have hNJ (t : ℝ) (ht : t ∈ J) : 1 < Real.log (1 / H t) := by
    rw [one_div, Real.log_inv, lt_neg]
    exact (Real.log_lt_iff_lt_exp (hH t)).mpr ht
  have hNd (t : ℝ) (ht : t ∈ J) : HasDerivAt N δ t := by
    have h₁ : HasDerivAt (fun t ↦ -Real.log (H t)) δ t := by
      refine ((hHd t).log (hH t).ne').neg.congr_deriv ?_
      rw [mul_div_assoc, div_self (hH t).ne', mul_one, neg_neg]
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds ht] with r hr
    change max 1 (Real.log (1 / H r)) = _
    rw [max_eq_right (hNJ r hr).le, one_div, Real.log_inv]
  have hγd (t : ℝ) (ht : t ∈ J) (ξ : Space) :
      HasDerivAt (fun r ↦ γ r ξ) (slowField X δ (γ t ξ)) t := by
    have h₁ : HasDerivAt (fun r ↦ (N r)⁻¹) (-(δ * (N t)⁻¹ ^ 2)) t := by
      refine ((hNd t ht).inv (hN₀ t).ne').congr_deriv ?_
      rw [inv_pow, neg_div, div_eq_mul_inv]
    have h₂ : HasDerivAt (fun r ↦ H r / s ξ) (-δ * (H t / s ξ)) t :=
      ((hHd t).div_const (s ξ)).congr_deriv (mul_div_assoc _ _ _)
    have h₃ : HasDerivAt (fun r ↦ H r / s ξ / N r) (-δ * (1 + (N t)⁻¹) * (H t / s ξ / N t)) t := by
      refine (h₂.div (hNd t ht) (hN₀ t).ne').congr_deriv ?_
      have hn := (hN₀ t).ne'
      field_simp
      ring
    have h₄ := hasDerivAt_div_one_add h₂ (div_nonneg (hH t).le (hs ξ).le)
    have h₅ := hasDerivAt_div_one_add h₃
      (div_nonneg (div_nonneg (hH t).le (hs ξ).le) (hN₀ t).le)
    refine ((((hpd t).prodMk h₁).prodMk ((hasDerivAt_const t (s ξ)).prodMk
      (h₄.prodMk h₅))).prodMk (hasDerivAt_const t (s ξ • ξ))).congr_deriv ?_
    simp only [slowField, γ, twoScaleCoordinates, neg_mul]
  obtain ⟨S, S', hS, hSb, hSd⟩ := hquant γ hγ hγc J hJ hγd
  refine ⟨S, S', fun t u ↦ ?_, hSb, hSd⟩
  have he (ξ : Space) : (fun y ↦ F (γ t ξ, y)) =
      compactWeylTestWithDirection B χ ρ Q (p t) (H t) (N t) ξ := funext fun y ↦
    compactWeylTestLift_eq_compactWeylTestWithDirection (B := B') (Q := Q') (p := (p t, (N t)⁻¹))
      (hH t).le (hN₀ t) (hs ξ) ((mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hp t) y ξ))
  simpa only [he] using hS t u

end Evaluated

end NLW
