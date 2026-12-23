module

public import NLW.Acoustic.VanishCloseLowActualTransport

import all NLW.Acoustic.VanishCloseLowActualQuantize
import all NLW.Acoustic.VanishCloseLowActualTransport
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.CarrierCutoff
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The data of the failure sequence

(8.1), (8.2) and Corollary 8.4, and Lemma 8.7. A sequence of displacements with bounded bracket
norm, vanishing residual and vanishing `L²` norm gives the data of the signed rows. Every member has
its own metric, drift and potential, with common jets.

* `VanishCloseLowActualDisplacements`: the sequence of displacements.
* `VanishCloseLowActualDisplacements.exists_data`: the data of the signed rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "J" => japaneseBracket
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- (8.1) and (8.2). Displacements with bounded bracket norm and with vanishing residual, `L²` norm
and scale. The member `k` has the metric `A k`, the drift `b k` and the slow potential `W k`; only
their jets are common. Outside `K` the metric is the identity and the drift and the potential
vanish. -/
structure VanishCloseLowActualDisplacements (K : Set Space) (y₀ : Space) (κ D δ c C₁ : ℝ) (p : ℕ)
    (P : ℝ → ℝ) (A A' : ℕ → ℝ → Space → Mat) (b b' : ℕ → ℝ → Space → Space) (h : ℕ → ℝ)
    (Θ : ℕ → ℝ → ℝ) (B : ℕ → Fin 3 → CT → ℝ) (G : ℕ → Fin 3 → Fin 3 → CT → ℝ) (W : ℕ → CT → ℝ)
    (w : ℕ → CT → ℂ) : Prop where
  geometry : ∀ k, VanishCloseLowActualGeometry K y₀ κ D δ (A k) (A' k) (b k) (carrierScale (h k) δ)
    (Θ k)
  metric_exterior : ∀ k t, A k t y₀ = ContinuousLinearMap.id ℝ Space
  drift_exterior : ∀ k t, b k t y₀ = 0
  drift_rate : ∀ k, VanishCloseLowActualField K y₀ D (b' k)
  hasDerivAt_drift : ∀ k t y, HasDerivAt (fun s ↦ b k s y) (b' k t y) t
  drift_smooth : ∀ k i, ContDiff ℝ ∞ (B k i)
  drift_eq : ∀ k i (y : CT), B k i y = b k y.1 (WithLp.toLp 2 y.2) i
  metric_eq : ∀ k i j (y : CT),
    G k i j y = A k y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i
  symmetric : ∀ k i j, G k i j = G k j i
  potential_smooth : ∀ k, ContDiff ℝ ∞ (W k)
  potential_le : ∀ k y, |W k y| ≤ D
  potential_exterior : ∀ k (y : CT), WithLp.toLp 2 y.2 ∉ K → W k y = 0
  scale_pos : ∀ k, 0 < h k
  scale_le : ∀ k, h k ≤ 1
  tendsto_scale : Tendsto h atTop (𝓝 0)
  smooth : ∀ k, ContDiff ℝ ∞ (w k)
  compact : ∀ k, HasCompactSupport (w k)
  start : ∀ k, ∀ x ∈ tsupport (w k), 0 < x.1
  bracket_le : ∀ k, adjointBracketNorm (w k) ≤ C₁
  tendsto_displacement : Tendsto (fun k ↦ scalarL2Norm (w k)) atTop (𝓝 0)
  tendsto_residual : Tendsto (fun k ↦ scalarL2Norm (vanishCloseLowActualResidual p P
    (carrierScale (h k) δ) (Θ k) (B k) (G k) (W k) c (w k))) atTop (𝓝 0)

variable {K : Set Space} {y₀ : Space} {κ D δ c C₁ : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}

private theorem exists_cutoff_log_le {Λ₁ Λ₀ : ℝ} (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a, |deriv χ a * a| ≤ L := by
  have hc : Continuous fun a ↦ deriv χ a * a :=
    (hχ.smooth.continuous_deriv (by simp)).mul continuous_id
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := Λ₁) (b := Λ₀)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 L, le_max_left _ _, fun a ↦ ?_⟩
  by_cases ha : a ∈ Icc Λ₁ Λ₀
  · exact (hL a ha).trans (le_max_right _ _)
  have hd : deriv χ a = 0 := by
    rcases lt_or_ge a Λ₁ with h₁ | h₁
    · have he : χ =ᶠ[𝓝 a] fun _ ↦ (1 : ℝ) :=
        (gt_mem_nhds h₁).mono fun y hy ↦ hχ.one y hy.le
      rw [he.deriv_eq, deriv_const]
    · have h₂ : Λ₀ < a := not_le.1 fun h₂ ↦ ha ⟨h₁, h₂⟩
      have he : χ =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) :=
        (lt_mem_nhds h₂).mono fun y hy ↦ hχ.zero y hy.le
      rw [he.deriv_eq, deriv_const]
  rw [hd, zero_mul, abs_zero]
  exact le_max_left _ _

/-- Lemma 8.2 and Corollary 8.4. A sequence of displacements gives the data of the signed rows: the
first amplitude has a bounded derivative on the band and tends to zero, and the second amplitude is
bounded in `L²` and tends to zero in the norm of order `-1`. -/
theorem VanishCloseLowActualDisplacements.exists_data (hK : IsCompact K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    {T : ℝ} (hT : 0 < T) (hper : Periodic g T) (hδ : 0 ≤ δ) {K₁ : ℝ} (hK₁ : 1 ≤ K₁)
    (hχ : VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (Q : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w) :
    ∃ (C₀ : ℝ) (ε : ℕ → ℝ), 0 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ k,
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ (A k) (A' k) (b k) (carrierScale (h k) δ)
        (Θ k) (B k) (G k) (W k) (w k) (ε k) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans ((Q.geometry 0).metric.jets 0 0 (by norm_num) 0)
  have hC₁ : 0 ≤ C₁ := (scalarL2Norm_nonneg _).trans (Q.bracket_le 0)
  let H k := carrierScale (h k) δ
  let u k := vanishCloseLowActualFirst p P g (H k) (Θ k) (B k) c δ (w k)
  let v k := vanishCloseLowActualSecond p P g (H k) (Θ k) (B k) c δ (w k)
  let f k := vanishCloseLowActualResidual p P (H k) (Θ k) (B k) (G k) (W k) c (w k)
  obtain ⟨F₀, hF₀⟩ := Q.tendsto_residual.bddAbove_range
  have hfF (k : ℕ) : scalarL2Norm (f k) ≤ F₀ := hF₀ (mem_range_self k)
  have hPs : ContDiff ℝ ∞ P := (oscillator_contDiff hP hg).1
  let Pm := max 1 (smallHillEnergy p P g / oscillatorAlpha p)
  have hPa (a : ℝ) : |(p : ℝ) * P a ^ (p - 1)| ≤ p * Pm ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (carrier_oscillator_bounds hp ho hP hg a).2 _) (Nat.cast_nonneg p)
  obtain ⟨Cz, hCz, hsat⟩ := exists_lowActual_saturated_le hK y₀ hD hδ c κ hPs hPa
  let C₂ := (1 + Cz) * (C₁ + max F₀ 0)
  have hF₁ : 0 ≤ max F₀ 0 := le_max_right _ _
  have hBase : C₁ + max F₀ 0 ≤ C₂ := by
    dsimp only [C₂]
    nlinarith only [mul_nonneg hCz (add_nonneg hC₁ hF₁)]
  have htr (k : ℕ) : MemLp (vanishCloseLowActualSaturated (H k) (B k) (w k)) 2 volume ∧
      lpNorm (vanishCloseLowActualSaturated (H k) (B k) (w k)) 2 volume ≤ C₂ := by
    obtain ⟨h₁, h₂⟩ := hsat (Q.geometry k) (Q.drift_rate k) (Q.hasDerivAt_drift k) (Q.drift_exterior k)
      (Q.metric_exterior k) (Q.drift_smooth k) (Q.drift_eq k) (Q.metric_eq k) (Q.potential_smooth k)
      (Q.potential_le k) (Q.potential_exterior k) (Q.scale_pos k) (Q.scale_le k) (Q.smooth k)
      (Q.compact k) (fun x hx ↦ (Q.start k x hx).le)
    refine ⟨h₁, h₂.trans ?_⟩
    have h₃ := add_le_add (Q.bracket_le k) ((hfF k).trans (le_max_left F₀ 0))
    refine (mul_le_mul_of_nonneg_left h₃ hCz).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only) (add_nonneg hC₁ hF₁)
  obtain ⟨L, hL, hlog⟩ := exists_cutoff_log_le hχ
  have hjet (k : ℕ) (i : Fin 3) := field_coordinate (Q.geometry k).drift i
  have hslice (k : ℕ) (i : Fin 3) (a : ℝ) : B k i ∘ scalarSliceMap a = fun y ↦ b k a y i :=
    funext fun y ↦ Q.drift_eq k i (scalarSliceMap a y)
  have hGle (k : ℕ) (i j : Fin 3) (x : CT) : |G k i j x| ≤ D := by
    rw [Q.metric_eq]
    have h₁ := (field_entry (Q.geometry k).metric i j).jets x.1 0 (by norm_num) (WithLp.toLp 2 x.2)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
  have hforward (k : ℕ) (x : CT) (hx : x.1 < 0) : w k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs ↦ (hx.trans (Q.start k x hs)).false
  have he := lowActual_carrier_escape (c := c) (M := D) (B := C₂)
    (b₀ := fun _ _ _ ↦ 0) (d := B) (m := G) (W₀ := W) (w := w) hp ho hP hg h₀ hT hper hK hD
    (fun _ _ ↦ contDiff_const) Q.drift_smooth
    (fun k i a ↦ by
      rw [hslice]
      refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
      by_contra hyK
      refine hy ?_
      change b k a y i = 0
      rw [(Q.geometry k).drift.exterior a y hyK, Q.drift_exterior]
      rfl)
    (fun _ _ _ ↦ by simpa only [abs_zero] using hD)
    (fun k i a j hj y ↦ by
      rw [hslice]
      exact (hjet k i).jets a j (hj.trans (by norm_num)) y)
    hK₁ (hχ.smooth.of_le (by simp)) hχb hχ.one hχ.zero hL hlog hD hδ ((add_nonneg hC₁ hF₁).trans hBase)
    Q.scale_pos Q.scale_le Q.tendsto_scale (fun k ↦ (Q.geometry k).hasDerivAt_angle)
    (fun k i j ↦ contDiff_vanishCloseLowActual_metric (Q.geometry k) (Q.metric_eq k) i j) hGle
    Q.potential_smooth Q.potential_le Q.smooth Q.compact hforward Q.tendsto_displacement
  simp only [zero_add] at he
  have hB₀ : C₁ ≤ C₂ := (le_add_of_nonneg_right hF₁).trans hBase
  obtain ⟨⟨C, hC, hbound⟩, hu₀, hv₀⟩ := he (fun k ↦ (htr k).1) (fun k ↦ by
      rw [← scalarL2Norm_eq_lpNorm
        (scalarBracketFrequency_plancherel (Q.smooth k) (Q.compact k)).1.aestronglyMeasurable]
      exact (Q.bracket_le k).trans hB₀)
    (fun k ↦ (htr k).2)
    (fun k ↦ (hfF k).trans ((le_max_left _ _).trans ((le_add_of_nonneg_left hC₁).trans hBase)))
  have hH (k : ℕ) : ContDiff ℝ ∞ (H k) :=
    contDiff_vanishCloseLowActual_scale (Q.geometry k).hasDerivAt_scale
  have hθ (k : ℕ) : ContDiff ℝ ∞ (Θ k) := contDiff_vanishCloseLowActual_angle (hH k)
    (Q.geometry k).scale_pos (Q.geometry k).hasDerivAt_angle
  have hs (k : ℕ) := physical_carrier_amplitudes_smooth_support (p := p) (c := c) (δ := δ) hP hg (hH k)
    (fun a ↦ ((Q.geometry k).scale_pos a).ne') (hθ k) (Q.drift_smooth k) (Q.smooth k)
  have hu (k : ℕ) : ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) :=
    ⟨(hs k).1.1, (Q.compact k).of_isClosed_subset isClosed_closure (hs k).1.2⟩
  have hv (k : ℕ) : ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) :=
    ⟨(hs k).2.1, (Q.compact k).of_isClosed_subset isClosed_closure (hs k).2.2⟩
  let e₁ k := scalarL2Norm (w k)
  let e₂ k := scalarL2Norm (f k)
  let e₃ k := scalarL2Norm (u k)
  let e₄ k := lpNorm (spatialFourierWeight (-1) (scalarSpatialFourier (v k))) 2 volume
  have h₁ (k : ℕ) : 0 ≤ e₁ k := scalarL2Norm_nonneg _
  have h₂ (k : ℕ) : 0 ≤ e₂ k := scalarL2Norm_nonneg _
  have h₃ (k : ℕ) : 0 ≤ e₃ k := scalarL2Norm_nonneg _
  have h₄ (k : ℕ) : 0 ≤ e₄ k := lpNorm_nonneg
  have h₅ (k : ℕ) : 0 ≤ h k := (Q.scale_pos k).le
  have hv₁ : Tendsto e₄ atTop (𝓝 0) := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (s := -1) (by norm_num) hv₀.1 hv₀.2.1).1 hv₀
  refine ⟨C₁ + C, fun k ↦ e₁ k + e₂ k + e₃ k + e₄ k + h k, by positivity, ?_, fun k ↦ ?_⟩
  · have hu₁ : Tendsto e₃ atTop (𝓝 0) := hu₀
    have h₆ := (((Q.tendsto_displacement.add Q.tendsto_residual).add hu₁).add hv₁).add Q.tendsto_scale
    simp only [add_zero] at h₆
    exact h₆
  exact {
    geometry := Q.geometry k
    drift_smooth := Q.drift_smooth k
    drift_eq := Q.drift_eq k
    metric_eq := Q.metric_eq k
    symmetric := Q.symmetric k
    potential_continuous := (Q.potential_smooth k).continuous
    potential_le := fun y _ ↦ Q.potential_le k y
    smooth := Q.smooth k
    compact := Q.compact k
    start := Q.start k
    displacement_small := by
      change e₁ k ≤ _
      linarith only [h₂ k, h₃ k, h₄ k, h₅ k]
    displacement_bracket := (vanishCloseLowActualLe_bracket (Q.smooth k) (Q.compact k)).mono
      ((Q.bracket_le k).trans (le_add_of_nonneg_right hC))
    residual_small := by
      change e₂ k ≤ _
      linarith only [h₁ k, h₃ k, h₄ k, h₅ k]
    first_small := (physicalCarrierAngularProfile_le (hu k).1.continuous (hu k).2).mono (by
      change e₃ k ≤ _
      linarith only [h₁ k, h₂ k, h₄ k, h₅ k])
    second_small := (vanishCloseLowActualLe_negative (hv k).1 (hv k).2).mono (by
      change e₄ k ≤ _
      linarith only [h₁ k, h₂ k, h₃ k, h₅ k])
    first_bound := (vanishCloseLowActualLe_carrier hχ.smooth.continuous.measurable
      (hH k).continuous.measurable (hu k).1.continuous (hu k).2 (hbound k).1 (hbound k).2.1).mono
        (le_add_of_nonneg_left hC₁)
    second_bound := (physicalCarrierAngularProfile_le (hv k).1.continuous (hv k).2).mono
      ((hbound k).2.2.trans (le_add_of_nonneg_left hC₁))
    scale_le := fun t ht ↦ by
      have h₆ := (carrierScale_mem_Icc (h₅ k) hδ ht.le).2
      linarith only [h₁ k, h₂ k, h₃ k, h₄ k, h₆] }

end NLW
