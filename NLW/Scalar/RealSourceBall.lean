module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.HermitianSubspace
public import NLW.Scalar.NonproductOperator
public import NLW.Scalar.SourceBall
import NLW.Scalar.RealSourceSolution
import NLW.Scalar.SourceBallContraction
import NLW.Scalar.SourceContraction
import NLW.Scalar.ThresholdSchedule
import NLW.Scalar.RealProducts
import Mathlib.Tactic.NormNum

/-! # Real solutions for the late source equation

The slice estimates of Section 9.4 give continuous multilinear convolution operators. The real input
profiles ensure that the contraction preserves the Hermitian source subspace.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators FourierTransform Topology

namespace NLW

/-- A raw source belongs to the closed source unit ball precisely when it is
the decoding, almost everywhere, of a coordinate in the source unit ball. -/
theorem exists_sourceDecode_ae_mem_source_unit_ball_iff
    {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {F : ℝ × Space → ℂ}
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    (∃ u : Lp ℂ 2 μ, sourceXNorm μ H f W u ≤ 1 ∧ sourceDecode H f W u =ᵐ[μ] F) ↔
      MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ ∧
        sourceX μ H f W F ≤ 1 := by
  constructor
  · rintro ⟨u, hu, hdecode⟩
    obtain ⟨⟨h0, hhigh⟩, _⟩ := sourceDecode_lp_rep hH hf hW hpos u
    refine ⟨?_, ?_, (sourceX_congr_ae hdecode).symm.trans_le hu⟩
    · apply MemLp.ae_eq _ h0
      filter_upwards [hdecode] with z hz
      rw [sourceX0Profile, sourceX0Profile, hz]
    · apply MemLp.ae_eq _ hhigh
      filter_upwards [hdecode] with z hz
      by_cases hm : z ∈ sourceHighSet H
      · rw [sourceHighProfile, sourceHighProfile, Set.indicator_of_mem hm,
          Set.indicator_of_mem hm, hz]
      · rw [sourceHighProfile, sourceHighProfile, Set.indicator_of_notMem hm,
          Set.indicator_of_notMem hm]
  · rintro ⟨h0, hhigh, hF⟩
    have hencode : MemLp (sourceEncode H f W F) 2 μ := by
      rw [sourceEncode_eq_add]
      exact h0.add hhigh
    have hdecode := sourceDecode_toLp_sourceEncode_ae hencode hpos
    exact ⟨hencode.toLp _, (sourceX_congr_ae hdecode).trans_le hF, hdecode⟩

private theorem source_polynomial_mapsTo_and_contracts
    {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (P : Lp ℂ 2 μ → Lp ℂ 2 μ) (Φ : Lp ℂ 2 μ → ℝ × Space → ℂ)
    (hdecode : ∀ u, sourceDecode H f W (P u) =ᵐ[μ] Φ u)
    (hmap : MapsTo P {u | sourceXNorm μ H f W u ≤ 1} {u | sourceXNorm μ H f W u ≤ 1})
    (hlip : ∀ u v, sourceXNorm μ H f W u ≤ 1 → sourceXNorm μ H f W v ≤ 1 →
      sourceXNorm μ H f W (P u - P v) ≤ (1 / 2) * sourceXNorm μ H f W (u - v)) :
    (∀ u, sourceXNorm μ H f W u ≤ 1 →
      MemLp (sourceX0Profile H W (Φ u)) 2 μ ∧ MemLp (sourceHighProfile H f (Φ u)) 2 μ ∧
        sourceX μ H f W (Φ u) ≤ 1) ∧
    ∀ u v, sourceXNorm μ H f W u ≤ 1 → sourceXNorm μ H f W v ≤ 1 →
      sourceX μ H f W (Φ u - Φ v) ≤
        (1 / 2) * sourceX μ H f W (sourceDecode H f W u - sourceDecode H f W v) := by
  constructor
  · intro u hu
    exact (exists_sourceDecode_ae_mem_source_unit_ball_iff hH hf hW hpos).mp
      ⟨P u, hmap hu, hdecode u⟩
  · intro u v hu hv
    have hout : sourceXNorm μ H f W (P u - P v) = sourceX μ H f W (Φ u - Φ v) :=
      (sourceXNorm_sub (H := H) (f := f) (W := W) (P u) (P v)).trans
        (sourceX_congr_ae ((hdecode u).sub (hdecode v)))
    rw [← hout, ← sourceXNorm_sub]
    exact hlip u v hu hv

section Transport

variable {p : ℕ} {h δ : ℝ} {scale exponent : ℝ → ℝ} {weight : ℝ × Space → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

private theorem eventually_real_source_ball_of_nonproduct_bound
    (hh : 0 < h) (hδ : 0 < δ)
    (hH : Measurable scale) (hf : Measurable exponent) (hW : Measurable weight)
    (encoded : ∀ t, E[t])
    (B : ∀ t l, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t])
    (R : ℝ × Space → ℂ) (Q : ∀ t, ℕ → E[t] → ℝ × Space → ℂ)
    (hpos : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t,
      0 < scale z.1 ∧ scale z.1 < 1 ∧ 0 < weight z)
    (hsym : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t, weight (z.1, -z.2) = weight z)
    (hres : ∀ᶠ t in atTop, sourceDecode scale exponent weight (encoded t) =ᵐ[sourceTailMeasure t] R ∧
      encoded t ∈ jointHermitianSubspace (μ[t]))
    (hB : ∀ᶠ t in atTop, ∀ l ∈ Finset.Icc 2 p,
      (∀ u, sourceDecode scale exponent weight (B t l (fun _ ↦ u)) =ᵐ[sourceTailMeasure t] Q t l u) ∧
      ∀ u : Fin l → E[t], (∀ i, u i ∈ jointHermitianSubspace (μ[t])) →
        B t l u ∈ jointHermitianSubspace (μ[t]))
    (hRlim : Tendsto (fun t ↦ ‖encoded t‖) atTop (𝓝 0))
    (hBbound : ∀ l ∈ Finset.Icc 2 p, ∃ A : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ A * (⨆ a : Ioi t, nonproductWeight h δ l a))
    (hreal : ∀ᶠ t in atTop, ∃ F : E[t], ‖F‖ ≤ 1 ∧
      (sourceDecode scale exponent weight F =ᵐ[sourceTailMeasure t]
        fun z ↦ R z - ∑ l ∈ Finset.Icc 2 p, Q t l F z) ∧
      F ∈ jointHermitianSubspace (μ[t]) ∧
      joint_hermitian_ae (sourceTailMeasure t) (sourceDecode scale exponent weight F) ∧
      (∀ᵐ a ∂μ[t], ∀ x : Space,
        (𝓕⁻ (fun ξ ↦ sourceDecode scale exponent weight F (a, ξ)) x).im = 0) ∧
      ∀ G : E[t], ‖G‖ ≤ 1 →
        (sourceDecode scale exponent weight G =ᵐ[sourceTailMeasure t]
          fun z ↦ R z - ∑ l ∈ Finset.Icc 2 p, Q t l G z) → G = F) :
    ∀ᶠ t in atTop,
      let decode := fun u : E[t] ↦ sourceDecode scale exponent weight u
      let X := sourceX (sourceTailMeasure t) scale exponent weight
      let Φ := fun u : E[t] ↦
        fun z ↦ R z - ∑ l ∈ Finset.Icc 2 p, Q t l u z
      (∀ u, X (decode u) ≤ 1 →
        MemLp (sourceX0Profile scale weight (Φ u)) 2 (sourceTailMeasure t) ∧
        MemLp (sourceHighProfile scale exponent (Φ u)) 2 (sourceTailMeasure t) ∧ X (Φ u) ≤ 1) ∧
      (∀ u v, X (decode u) ≤ 1 → X (decode v) ≤ 1 →
        X (Φ u - Φ v) ≤ (1 / 2) * X (decode u - decode v)) ∧
      (∀ u, u ∈ jointHermitianSubspace (μ[t]) →
        joint_hermitian_ae (sourceTailMeasure t) (Φ u)) ∧
      ∃ F : E[t], X (decode F) ≤ 1 ∧ decode F =ᵐ[sourceTailMeasure t] Φ F ∧
        F ∈ jointHermitianSubspace (μ[t]) ∧
        joint_hermitian_ae (sourceTailMeasure t) (decode F) ∧
        (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ decode F (a, ξ)) x).im = 0) ∧
        ∀ G : E[t], X (decode G) ≤ 1 → decode G =ᵐ[sourceTailMeasure t] Φ G → G = F := by
  have hcontract := eventually_multilinear_contraction_on_source_unit_ball_of_nonproduct_bound
    hh hδ hH hf hW encoded B hpos hRlim hBbound
  filter_upwards [hpos, hcontract, hreal, hres, hB, hsym] with t hpost hcontractt hrealt hrest hBt hsymt
  let P : E[t] → E[t] := fun u ↦ encoded t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ u)
  let decode : E[t] → ℝ × Space → ℂ := fun u ↦ sourceDecode scale exponent weight u
  let Φ : E[t] → ℝ × Space → ℂ := fun u z ↦ R z - ∑ l ∈ Finset.Icc 2 p, Q t l u z
  obtain ⟨hmap, hlip, F, hF, hFhalf, hFfix, _⟩ := hcontractt
  obtain ⟨G, _, _, hGherm, hGdecoded, hGreal, huniq⟩ := hrealt
  have hrepr (u : E[t]) : decode (P u) =ᵐ[sourceTailMeasure t] Φ u :=
    (sourceDecode_eq_sub_sum_iff (Finset.Icc 2 p) (P u) (encoded t)
      (fun l ↦ B t l (fun _ ↦ u)) R (fun l ↦ Q t l u) hpost hrest.1
      (fun l hl ↦ (hBt l hl).1 u)).mp rfl
  have hfix : P F = F := hFfix.eq
  have hFeq : decode F =ᵐ[sourceTailMeasure t] Φ F := by
    simpa only [hfix] using hrepr F
  have hFG : F = G := huniq F (hFhalf.trans (by norm_num)) hFeq
  subst G
  obtain ⟨himage, hdist⟩ :=
    source_polynomial_mapsTo_and_contracts hH hf hW hpost P Φ hrepr hmap hlip
  refine ⟨himage, hdist, ?_, F, hF, hFeq, hGherm, hGdecoded, hGreal, ?_⟩
  · intro u hu
    have hpoly : P u ∈ jointHermitianSubspace (μ[t]) := by
      apply (jointHermitianSubspace (μ[t])).sub_mem hrest.2
      apply (jointHermitianSubspace (μ[t])).sum_mem
      intro l hl
      exact (hBt l hl).2 (fun _ ↦ u) (fun _ ↦ hu)
    exact (((mem_jointHermitianSubspace_iff (P u)).mp hpoly).sourceDecode hsymt).congr (hrepr u)
  · intro u hu hEq
    exact huniq u ((sourceXNorm_bounds hH hf hW hpost u).1.trans hu) hEq

end Transport

section

variable {p : ℕ} {h δ C D D_R Cq t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀
local notation "U" => (fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x))
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "fieldMass" => (fun (a : ℝ) (v : Space → ℂ) ↦
  Real.exp (F₀ a) * H a ^ (20 : ℕ) * lpNorm v 1 volume)
local notation "weightedField" => (fun (a : ℝ) (v : Space → ℂ) ↦
  lpNorm (fun x ↦ V a x • v x) 2 volume)

private theorem measurable_real_source_weights
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) :
    Measurable H ∧ Measurable f ∧ Measurable W := by
  have hH : Measurable H := by
    apply Continuous.measurable
    fun_prop
  have hF₀ : Measurable F₀ := by
    apply Continuous.measurable
    fun_prop
  exact ⟨hH, @measurable_sourceFullExponent levels Δ F₀ hactive hF₀,
    @measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C Δ F₀ H hactive hF₀ hH⟩

private theorem exists_real_nonproduct_operator
    (c : ℕ → ℝ → Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hCq : 0 ≤ Cq)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hcoeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (c l a) 1 volume ≤ D ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (F₀ a))
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hqAdd : ∀ t ≥ t₀, ∀ x y,
      Function.uncurry (q t (x + y)) =ᵐ[sourceTailMeasure t]
        Function.uncurry (q t x) + Function.uncurry (q t y))
    (hqSmul : ∀ t ≥ t₀, ∀ (r : ℝ) u,
      Function.uncurry (q t (r • u)) =ᵐ[sourceTailMeasure t] r • Function.uncurry (q t u))
    (hfieldSlice : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      Integrable (q t u a) ∧ MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        fieldMass a (q t u a) ≤ Cq * ‖u‖)
    (hfieldTime : ∀ t ≥ t₀, ∀ u,
      MemLp (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ∧
        MemLp (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ∧
        lpNorm (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖ ∧
        lpNorm (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖)
    {coeff : ℕ → ℝ → Space → ℝ}
    (hcreal : ∀ l ∈ Finset.Icc 2 p, Function.uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2)
    (hqherm : ∀ t ≥ t₀, ∀ u : E[t], u ∈ jointHermitianSubspace (μ[t]) →
      joint_hermitian_ae (sourceTailMeasure t) (Function.uncurry (q t u)))
    (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
    ∃ B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t],
      ‖B‖ ≤ (2 * ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * Cq ^ l) *
        (⨆ a : Ioi t, nonproductWeight h δ l a) ∧
      (∀ u, sourceDecode H f W (B (fun _ ↦ u)) =ᵐ[sourceTailMeasure t]
        nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ u)) ∧
      ∀ u : Fin l → E[t], (∀ i, u i ∈ jointHermitianSubspace (μ[t])) →
        B u ∈ jointHermitianSubspace (μ[t]) := by
  have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
  have hcle : sourceTailMeasure t ≤ sourceTailMeasure t₀ := Measure.prod_mono hle le_rfl
  have hcherm := joint_hermitian_ae_of_ae_fourier_ofReal (hc l hl) (hcreal l hl)
  obtain ⟨hl₂, hlp⟩ := Finset.mem_Icc.mp hl
  have hslice (u : E[t]) := hfieldSlice t ht u
  have htime (u : E[t]) := hfieldTime t ht u
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t] :=
    nonproductOperator (c l) (q t) hh hh₁ hδ (ht₀.trans ht) hC hD hl₂ hlp hK hgap hactive (hc l hl) (hq t ht) (hqAdd t ht) (hqSmul t ht)
    (ae_mono hle hΔ) (ae_mono hle (hcoeff l hl))
    (fun u ↦ (hslice u).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
    (fun u ↦ (htime u).1) (fun u ↦ (htime u).2.1)
    (fun u ↦ (htime u).2.2.1) (fun u ↦ (htime u).2.2.2)
    (fun u ↦ (hslice u).mono fun _ ha ↦ ha.2.2) (ae_mono hle hcap)
  refine ⟨B, ?_, ?_, ?_⟩
  · exact norm_nonproductOperator_le (c l) (q t) hh hh₁ hδ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ hCq
  · intro u
    exact sourceDecode_nonproductOperator_ae (c l) (q t) hh hh₁ hδ
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ u)
  · intro u hu
    exact nonproductOperator_mem_jointHermitianSubspace (c l) (q t) hh hh₁ hδ
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u (ae_mono hcle hcherm)
      (fun i ↦ hqherm t ht (u i) (hu i))

/-- On every sufficiently late tail the decoded convolution polynomial maps
the closed source unit ball to itself with Lipschitz constant at most one half
in the source norm. It preserves Hermitian symmetry and has a unique
fixed point in the entire source unit ball. The inverse Fourier transform of
the fixed point is real at every spatial point for almost every time. -/
theorem eventually_sourceDecode_nonproduct_contraction_on_real_source_unit_ball
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    {r : ℝ → Space → ℝ} {coeff : ℕ → ℝ → Space → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hDR : 0 ≤ D_R) (hCq : 0 ≤ Cq)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let r := fun x : Space ↦ U a x • R (a, x)
      MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hcoeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (c l a) 1 volume ≤ D ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (F₀ a))
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hqAdd : ∀ t ≥ t₀, ∀ x y,
      Function.uncurry (q t (x + y)) =ᵐ[sourceTailMeasure t]
        Function.uncurry (q t x) + Function.uncurry (q t y))
    (hqSmul : ∀ t ≥ t₀, ∀ (r : ℝ) u,
      Function.uncurry (q t (r • u)) =ᵐ[sourceTailMeasure t] r • Function.uncurry (q t u))
    (hfieldSlice : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      Integrable (q t u a) ∧ MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        fieldMass a (q t u a) ≤ Cq * ‖u‖)
    (hfieldTime : ∀ t ≥ t₀, ∀ u,
      MemLp (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ∧
        MemLp (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ∧
        lpNorm (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖ ∧
        lpNorm (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖)
    (hRreal : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (r z.1 x : ℂ)) z.2)
    (hcreal : ∀ l ∈ Finset.Icc 2 p, Function.uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2)
    (hqherm : ∀ t ≥ t₀, ∀ u : E[t], u ∈ jointHermitianSubspace (μ[t]) →
      joint_hermitian_ae (sourceTailMeasure t) (Function.uncurry (q t u))) :
    ∀ᶠ t in atTop,
      let decode := fun u : E[t] ↦ sourceDecode H f W u
      let X := sourceX (sourceTailMeasure t) H f W
      let Φ := fun u : E[t] ↦
        fun z ↦ R z - ∑ l ∈ Finset.Icc 2 p,
          nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ u) z
      (∀ u, X (decode u) ≤ 1 →
        MemLp (sourceX0Profile H W (Φ u)) 2 (sourceTailMeasure t) ∧
        MemLp (sourceHighProfile H f (Φ u)) 2 (sourceTailMeasure t) ∧ X (Φ u) ≤ 1) ∧
      (∀ u v, X (decode u) ≤ 1 → X (decode v) ≤ 1 →
        X (Φ u - Φ v) ≤ (1 / 2) * X (decode u - decode v)) ∧
      (∀ u, u ∈ jointHermitianSubspace (μ[t]) →
        joint_hermitian_ae (sourceTailMeasure t) (Φ u)) ∧
      ∃ F : E[t], X (decode F) ≤ 1 ∧ decode F =ᵐ[sourceTailMeasure t] Φ F ∧
        F ∈ jointHermitianSubspace (μ[t]) ∧
        joint_hermitian_ae (sourceTailMeasure t) (decode F) ∧
        (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ decode F (a, ξ)) x).im = 0) ∧
        ∀ G : E[t], X (decode G) ≤ 1 → decode G =ᵐ[sourceTailMeasure t] Φ G → G = F := by
  classical
  let Q (t : ℝ) (l : ℕ) (u : E[t]) := nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ u)
  let BType (t : ℝ) (l : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t]
  let A (l : ℕ) : ℝ := 2 * ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * Cq ^ l
  have hoperators (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∃ B : BType t l, ‖B‖ ≤ A l * (⨆ a : Ioi t, nonproductWeight h δ l a) ∧
        (∀ u, sourceDecode H f W (B (fun _ ↦ u)) =ᵐ[sourceTailMeasure t] Q t l u) ∧
        ∀ u : Fin l → E[t], (∀ i, u i ∈ jointHermitianSubspace (μ[t])) →
          B u ∈ jointHermitianSubspace (μ[t]) := by
    exact exists_real_nonproduct_operator c q hh hh₁ hδ ht₀ hC hD hCq hK hgap hactive
      hΔ hcap hc hcoeff hq hqAdd hqSmul hfieldSlice hfieldTime hcreal hqherm t ht l hl
  let B (t : ℝ) (l : ℕ) : BType t l :=
    if ht : t₀ ≤ t then
      if hl : l ∈ Finset.Icc 2 p then (hoperators t ht l hl).choose else 0
    else 0
  have hBlate (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      B t l = (hoperators t ht l hl).choose := by
    simp only [B, dite_eq_left ht, dite_eq_left hl]
  have hBbound (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∃ A : ℝ, ∀ᶠ t in atTop,
        ‖B t l‖ ≤ A * (⨆ a : Ioi t, nonproductWeight h δ l a) := by
    refine ⟨A l, (eventually_ge_atTop t₀).mono fun t ht ↦ ?_⟩
    rw [hBlate t ht l hl]
    exact (hoperators t ht l hl).choose_spec.1
  obtain ⟨hH, hf, hW⟩ := measurable_real_source_weights
    (h := h) (δ := δ) (C := C) (K := K) hactive
  have hpos {t : ℝ} (ht : t₀ ≤ t) :
      ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z :=
    ae_residual_source_weights_pos hh hh₁ hδ (ht₀.trans ht)
  let encoded := encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap
  have hreal := eventually_exists_hermitian_sourceDecode_nonproduct_fixedPoint_of_real_inputs
    c R q hh hh₁ hδ ht₀ hC hD hDR hCq hK hgap hactive hΔ hcap hR hRslice hc hcoeff
    hq hqAdd hqSmul hfieldSlice hfieldTime hRreal hcreal hqherm
  refine eventually_real_source_ball_of_nonproduct_bound (p := p) hh hδ hH hf hW encoded B R Q
    ((eventually_ge_atTop t₀).mono fun _ ht ↦ hpos ht)
    (Eventually.of_forall fun _ ↦
      Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C))
    ?_ ?_ (tendsto_norm_encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap) hBbound hreal
  · exact (eventually_ge_atTop t₀).mono fun t ht ↦
      ⟨sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap ht,
        encodedResidual_mem_jointHermitianSubspace_of_ae_fourier_ofReal
          hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap t hRreal⟩
  · refine (eventually_ge_atTop t₀).mono fun t ht l hl ↦ ?_
    rw [hBlate t ht l hl]
    exact (hoperators t ht l hl).choose_spec.2

end

end NLW
