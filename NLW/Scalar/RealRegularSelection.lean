module

public import NLW.Scalar.RealSourceSolution
public import NLW.Scalar.SourceFieldData
public import NLW.Scalar.SourceSmallField

import NLW.Scalar.ThresholdMonotone

/-! # The real fixed point of the regular source selection

The regular weighted estimates and the weak time derivative give the field norms for the real source
contraction in Section 9.4. The same selection supplies the continuous real field of the solution on
the open tail.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal FourierTransform Topology

/-- Dividing by a nonvanishing even real frequency weight preserves joint
Hermitian symmetry. -/
theorem joint_hermitian_ae.of_smul_even {A : Type*} [MeasurableSpace A]
    {μ : Measure (A × Space)} {w : A × Space → ℝ} {g : A × Space → ℂ}
    (hg : joint_hermitian_ae μ (fun z ↦ w z • g z))
    (hw : ∀ᵐ z ∂μ, w (z.1, -z.2) = w z)
    (hn : ∀ᵐ z ∂μ, w z ≠ 0) : joint_hermitian_ae μ g := by
  filter_upwards [hg, hw, hn] with z hz hwe hne
  apply smul_right_injective ℂ hne
  simpa only [hwe, Complex.real_smul, map_mul, Complex.conj_ofReal] using hz

section

variable {p : ℕ} {h δ C D D_R D_q t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀
local notation "U" => (fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x))
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "A" => fieldTimeWeight h δ

/-- The weighted regular selection and its weak derivative give a unique real
source fixed point on every sufficiently late tail. The weighted real-linear
map intertwines conjugate frequency reflection. Its Fourier representative is
used both in the nonlinear source identity and in the continuous inverse Fourier
field. The constant `Cq` is independent of the tail, and the starting threshold
can be increased to accommodate further late-time estimates. -/
theorem exists_late_real_source_fixedPoint_of_regular_selection
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ)
    (q q' : ∀ t, E[t] → ℝ → Space → ℂ)
    (Q : ∀ t, E[t] →L[ℝ] E[t])
    (P P' : ∀ t, E[t] → ℝ → FourierL2)
    {r : ℝ → Space → ℝ} {coeff : ℕ → ℝ → Space → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hDR : 0 ≤ D_R)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let w := fun x : Space ↦ U a x • R (a, x)
      MemLp w 2 volume ∧ lpNorm w 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hcoeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (c l a) 1 volume ≤ D ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (F₀ a))
    (hRreal : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (r z.1 x : ℂ)) z.2)
    (hcreal : ∀ l ∈ Finset.Icc 2 p, Function.uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2)
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hq' : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q' t u)))
    (hQ : ∀ t ≥ t₀, ∀ u, Q t u =ᵐ[sourceTailMeasure t]
      fun z ↦ V z.1 z.2 • q t u z.1 z.2)
    (hQconj : ∀ t ≥ t₀, ∀ u,
      jointConjReflection (μ[t]) (Q t u) = Q t (jointConjReflection (μ[t]) u))
    (hregular : ∀ t ≥ t₀, ∀ u,
      let d := fun z : ℝ × Space ↦
        (V z.1 z.2 * (japaneseBracket z.2 + (H z.1)⁻¹)⁻¹) • q' t u z.1 z.2
      MemLp d 2 (sourceTailMeasure t) ∧
        ‖Q t u‖ + lpNorm d 2 (sourceTailMeasure t) ≤ D_q * ‖u‖)
    (hP : ∀ t ≥ t₀, ∀ u, LocallyIntegrableOn (P t u) (Ioi t))
    (hP' : ∀ t ≥ t₀, ∀ u, LocallyIntegrableOn (P' t u) (Ioi t))
    (hrep : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      P t u a =ᵐ[volume] fun x ↦ fourierSobolevWeight x • q t u a x)
    (hrep' : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      P' t u a =ᵐ[volume] fun x ↦ fourierSobolevWeight x • q' t u a x)
    (hweak : ∀ t ≥ t₀, ∀ u, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • P t u a) = -(∫ a, φ a • P' t u a)) :
    let Cq := max 0 ((1 + fourierSobolevConstant * (2 + 80 * δ)) * D_q)
    ∃ T ≥ t₀, ∀ t ≥ T, ∃ (F : E[t]) (v : ℝ → Space →ᵇ ℂ),
      ‖F‖ ≤ 1 ∧ F ∈ jointHermitianSubspace (μ[t]) ∧
      (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z =
        R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z) ∧
      joint_hermitian_ae (sourceTailMeasure t) (sourceDecode H f W F) ∧
      (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x).im = 0) ∧
      ContinuousOn v (Ioi t) ∧
      ContinuousOn (fun z : ℝ × Space ↦ v z.1 z.2) (Ioi t ×ˢ univ) ∧
      (∀ᵐ a ∂μ[t], Integrable (q t F a) ∧ ∀ x, v a x = 𝓕⁻ (q t F a) x) ∧
      (∀ a > t, ∀ x, (v a x).im = 0) ∧
      (∀ a > t, ‖v a‖ ≤ (A a)⁻¹ * Cq) ∧
      Tendsto (fun a ↦ ‖v a‖) atTop (𝓝 0) ∧
      ∀ G : E[t], ‖G‖ ≤ 1 →
        (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W G z =
          R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ G) z) →
        G = F := by
  intro Cq
  let S (t : ℝ) (u : E[t]) (a : ℝ) := A a • P t u a
  let S' (t : ℝ) (u : E[t]) (a : ℝ) := A a • (P' t u a + (80 * δ) • P t u a)
  have hS (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) : ∀ᵐ a ∂μ[t],
      S t u a =ᵐ[volume] fun x ↦ (A a * fourierSobolevWeight x) • q t u a x := by
    filter_upwards [hrep t ht u] with a ha
    filter_upwards [Lp.coeFn_smul (A a) (P t u a), ha] with x hx hqx
    simpa only [Pi.smul_apply, hqx, smul_smul] using hx
  have hS' (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) : ∀ᵐ a ∂μ[t],
      S' t u a =ᵐ[volume] fun x ↦
        (A a * fourierSobolevWeight x) • (q' t u a x + (80 * δ) • q t u a x) := by
    filter_upwards [hrep t ht u, hrep' t ht u] with a ha ha'
    filter_upwards [Lp.coeFn_smul (A a) (P' t u a + (80 * δ) • P t u a),
      Lp.coeFn_add (P' t u a) ((80 * δ) • P t u a), Lp.coeFn_smul (80 * δ) (P t u a), ha, ha']
      with x hx hadd hsmul hqx hq'x
    change (A a • (P' t u a + (80 * δ) • P t u a)) x = _
    rw [hx, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hqx, hq'x,
      smul_comm (80 * δ) (fourierSobolevWeight x), ← smul_add, smul_smul]
  have hwS (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) :=
    (weak_time_deriv_fieldTimeWeight_Ioi (h := h) (δ := δ)
      (hP t ht u) (hP' t ht u) (hweak t ht u)).2.2
  have hΔnonneg := hΔ.mono fun a ha i hi ↦ (ha i hi).1
  obtain ⟨hCq, hadd, hsmul, hslice, htime⟩ :=
    source_field_data_of_regular_of_weak_deriv q q' Q S S' hh hh₁ hδ.le ht₀
      hactive hΔnonneg hq hq' hQ hregular hS hS' hwS
  have hqherm (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) (hu : u ∈ jointHermitianSubspace (μ[t])) :
      joint_hermitian_ae (sourceTailMeasure t) (Function.uncurry (q t u)) := by
    have hfixed := (jointConjReflection_eq_self_iff u).2
      ((mem_jointHermitianSubspace_iff u).1 hu)
    have hsym := (jointConjReflection_eq_self_iff (Q t u)).1
      ((hQconj t ht u).trans (congrArg (Q t) hfixed))
    apply joint_hermitian_ae.of_smul_even (hsym.congr (hQ t ht u))
    · exact Eventually.of_forall fun z ↦ by simp only [japaneseBracket_neg]
    · exact Eventually.of_forall fun z ↦
        (thresholdWeightOut_mul_thresholdD4_pos (levels z.1) K (fun i ↦ Δ i z.1)
          (F₀ z.1) C (H z.1) (japaneseBracket z.2)).ne'
  have hfixed := eventually_exists_hermitian_sourceDecode_nonproduct_fixedPoint_of_real_inputs
    c R q hh hh₁ hδ ht₀ hC hD hDR hCq hK hgap hactive hΔ hcap hR hRslice hc hcoeff
      hq hadd hsmul hslice htime hRreal hcreal hqherm
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hfixed)
  refine ⟨max T t₀, le_max_right _ _, ?_⟩
  intro t ht
  obtain ⟨htail, F, hFn, hEq, hFherm, hDec, hDecReal, huniq⟩ := hT t ((le_max_left _ _).trans ht)
  have hwt := (Lp.memLp (Q t F)).ae_eq (hQ t htail F)
  have hnorm : lpNorm (fun z : ℝ × Space ↦ V z.1 z.2 • q t F z.1 z.2) 2
      (sourceTailMeasure t) = ‖Q t F‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hQ t htail F)]
    rfl
  obtain ⟨hwt', hb⟩ := hregular t htail F
  rw [← hnorm] at hb
  have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi htail)
  obtain ⟨v, hv, hvJoint, hvRep, hvBound, hvLimit⟩ :=
    exists_continuous_small_field_of_regular_of_weak_deriv hh hh₁ hδ (ht₀.trans htail)
      hactive (hq t htail F) (hq' t htail F) (ae_mono hle hΔnonneg) hwt hwt' hb
      (hS t htail F) (hS' t htail F) (hwS t htail F)
  refine ⟨F, v, hFn, hFherm, hEq, hDec, hDecReal, hv, hvJoint, hvRep, ?_, ?_, hvLimit, huniq⟩
  · exact continuous_fourier_field_im_eq_zero hv
      (hvRep.mono fun _ ha ↦ ha.2) (hqherm t htail F hFherm).ae_slice
  · intro a ha
    refine (hvBound a ha).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg F)).trans
        (mul_le_of_le_one_right hCq hFn)
    · change 0 ≤ (Real.exp (F₀ a) * H a ^ (20 : ℕ))⁻¹
      exact inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) _))

end

end NLW
