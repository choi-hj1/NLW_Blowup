module

public import NLW.Acoustic.VanishCloseLowActualCurrentField
public import NLW.Acoustic.VanishCloseLowActualCurrentRow
public import NLW.Acoustic.VanishCloseLowActualPosition

import NLW.Acoustic.VanishCloseLowActualCurrentOp
import NLW.Acoustic.VanishCloseLowActualCurrentPair
import NLW.Acoustic.VanishCloseLowActualMember
import NLW.Acoustic.VanishCloseLowActualTransform
import all NLW.Scalar.PhysicalCarrierClosure
import NLW.Oscillator.SmallGeneratorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two rows of the actual displacements

(8.17) and step 4 of the proof of Lemma 8.11. For the data of one displacement `w` the field `H (D +
c + δ / 2) w` is the second row `(g', (1 + α) g)` of the carrier applied to the first amplitude and
to `H` times the second amplitude. Both rows are recovered from the signed fields by the cut-off
rows of the frame.

* `VanishCloseLowActualData.velocity`: the second row on the Fourier side.
* `VanishCloseLowActualCurrentCutoff.exists_symbols`: the symbols of the cut-off velocity row.
* `exists_lowActual_row_le`: the reconstruction of a row by the signed fields.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ Λ Λ₀ K₁ M : ℝ} {p : ℕ} {P g χ χ₀ ζ σ : ℝ → ℝ}
  {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P} {hgc : Continuous g}

section Velocity

variable {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ}

/-- The second row of the carrier inverse. -/
private theorem inverse_second (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) (r : ℝ) (w z : ℂ) :
    z = ((-(P r ^ p) : ℝ) : ℂ) * (carrierInverse p P g r w z).1 +
      (((1 + oscillatorAlpha p) * g r : ℝ) : ℂ) * (carrierInverse p P g r w z).2 := by
  have hE : (smallHillEnergy p P g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (smallHillEnergy_pos hp ho hP hg h₀).ne'
  have he := congrArg (fun x : ℝ ↦ (x : ℂ)) (smallHillEnergy_eq hp hP hg r)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    pow_succ (P r)] at he
  simp only [carrierInverse, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_neg]
  field_simp
  rw [he]
  ring

/-- (8.17): the field `H (D + c + δ / 2) w` in terms of the amplitudes on the Fourier side. -/
theorem VanishCloseLowActualData.velocity (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) (x : FT) :
    (H x.1 : ℂ) * (𝓟 (scalarTransport B w) x + ((c + δ / 2 : ℝ) : ℂ) * 𝓟 w x) =
      ((-(P (θ x.1) ^ p) : ℝ) : ℂ) * 𝓟 (vanishCloseLowActualFirst p P g H θ B c δ w) x +
        ((H x.1 * ((1 + oscillatorAlpha p) * g (θ x.1)) : ℝ) : ℂ) *
          𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w) x := by
  let u₁ := vanishCloseLowActualFirst p P g H θ B c δ w
  let u₂ := vanishCloseLowActualSecond p P g H θ B c δ w
  let T := scalarTransport B w
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  have hT : ContDiff ℝ ∞ T := carrier_transport_smooth h.drift_smooth h.smooth
  have hTc : HasCompactSupport T := h.compact.of_isClosed_subset (isClosed_tsupport _)
    (carrier_transport_support w)
  have huc : HasCompactSupport u₁ := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
  have hvc : HasCompactSupport u₂ := h.compact.of_isClosed_subset (isClosed_tsupport _) hvs
  let k₀ (t : ℝ) : ℂ := (H t : ℂ)
  let k₁ (t : ℝ) : ℂ := ((-(P (θ t) ^ p) : ℝ) : ℂ)
  let k₂ (t : ℝ) : ℂ := ((H t * ((1 + oscillatorAlpha p) * g (θ t)) : ℝ) : ℂ)
  have hk₁ : Continuous k₁ := Complex.continuous_ofReal.comp ((hPc.comp hθ.continuous).pow p).neg
  have hk₂ : Continuous k₂ := Complex.continuous_ofReal.comp
    (hH.continuous.mul (continuous_const.mul (hgc.comp hθ.continuous)))
  have he : (fun y : CT ↦ k₀ y.1 * (T y + ((c + δ / 2 : ℝ) : ℂ) * w y)) =
      fun y : CT ↦ k₁ y.1 * u₁ y + k₂ y.1 * u₂ y := by
    funext y
    have hHy : (H y.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.geometry.scale_pos y.1).ne'
    have h₁ := inverse_second hp ho hP hg h₀ (θ y.1) (w y)
      (H y.1 • (scalarTransport B w y + (c + δ / 2) • w y))
    have h₂ : u₂ y = (H y.1 : ℂ)⁻¹ * (carrierInverse p P g (θ y.1) (w y)
        (H y.1 • (scalarTransport B w y + (c + δ / 2) • w y))).2 := by
      change (H y.1)⁻¹ • _ = _
      rw [Complex.real_smul, Complex.ofReal_inv]
    have h₃ : k₂ y.1 * u₂ y = (((1 + oscillatorAlpha p) * g (θ y.1) : ℝ) : ℂ) *
        (carrierInverse p P g (θ y.1) (w y)
          (H y.1 • (scalarTransport B w y + (c + δ / 2) • w y))).2 := by
      rw [h₂]
      simp only [k₂, Complex.ofReal_mul (H y.1)]
      field_simp
    rw [h₃]
    refine Eq.trans ?_ h₁
    rw [Complex.real_smul, Complex.real_smul]
  have h₁ := congrArg (𝓟 · x) he
  have h₃ : Continuous (fun y : CT ↦ k₁ y.1 * u₁ y) ∧ HasCompactSupport fun y : CT ↦ k₁ y.1 * u₁ y :=
    ⟨(hk₁.comp continuous_fst).mul hu.continuous, huc.mul_left⟩
  have h₄ : Continuous (fun y : CT ↦ k₂ y.1 * u₂ y) ∧ HasCompactSupport fun y : CT ↦ k₂ y.1 * u₂ y :=
    ⟨(hk₂.comp continuous_fst).mul hv.continuous, hvc.mul_left⟩
  have h₅ : Continuous (fun y : CT ↦ ((c + δ / 2 : ℝ) : ℂ) * w y) ∧
      HasCompactSupport fun y : CT ↦ ((c + δ / 2 : ℝ) : ℂ) * w y :=
    ⟨continuous_const.mul h.smooth.continuous, h.compact.mul_left⟩
  rw [physicalCarrierAngularProfile_smul k₀, physicalCarrierAngularProfile_add hT.continuous hTc h₅.1
    h₅.2, physicalCarrierAngularProfile_smul (fun _ ↦ ((c + δ / 2 : ℝ) : ℂ)),
      physicalCarrierAngularProfile_add h₃.1 h₃.2 h₄.1 h₄.2, physicalCarrierAngularProfile_smul k₁,
      physicalCarrierAngularProfile_smul k₂] at h₁
  exact h₁

end Velocity

section Symbols

variable {e : ℝ → ℝ} {τ : Bool → ℝ × ℝ → ℂ} {b₀ : ℝ}

/-- The symbols of the cut-off velocity row, uniformly in the geometry. -/
theorem VanishCloseLowActualCurrentCutoff.exists_symbols
    (hR : VanishCloseLowActualCurrentCutoff p hPc hgc χ ρ b₀ e τ) (hb₀ : 0 < b₀) (K : Set Space)
    (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M
        fun t y ξ ↦ τ i (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)) ∧
      VanishCloseLowActualSymbol K y₀ 0 M
        fun t y ξ ↦ ((e (H t * vanishCloseLowActualRoot (A t y) ξ) /
          (H t * vanishCloseLowActualRoot (A t y) ξ) : ℝ) : ℂ) := by
  have h₁ (i : Bool) : VanishCloseLowActualPeriodic (1 / 4) fun x : ℝ × ℝ ↦ τ i (2 * x.1, x.2) :=
    ⟨(hR.smooth i).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun θ κ ↦ by
      rw [mul_add]
      exact hR.periodic i _ _, fun θ κ h ↦ hR.support i _ _ h⟩
  have hdiv : ContDiff ℝ ∞ fun κ ↦ e κ / κ := by
    refine contDiff_iff_contDiffAt.2 fun κ ↦ ?_
    rcases eq_or_ne κ 0 with rfl | hκ₀
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (half_pos hb₀)] with κ hκ
      rw [hR.low κ (le_of_lt hκ), zero_div]
    · exact hR.smooth_cutoff.contDiffAt.div contDiffAt_id hκ₀
  have h₂ : VanishCloseLowActualPeriodic (1 / 4) fun x : ℝ × ℝ ↦ ((e x.2 / x.2 : ℝ) : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp (hdiv.comp contDiff_snd), fun _ _ ↦ rfl,
      fun θ κ h ↦ by rw [hR.high κ h, zero_div, Complex.ofReal_zero]⟩
  choose B hB hprof using fun i ↦ (h₁ i).exists_profile
  obtain ⟨B', hB', hprof'⟩ := h₂.exists_profile
  choose M₁ hM₁ hsym using fun i ↦ exists_lowActual_profile_symbol K y₀ D (1 / 4) (B i) hκ (hB i)
  obtain ⟨M₂, hM₂, hsym'⟩ := exists_lowActual_profile_symbol K y₀ D (1 / 4) B' hκ hB'
  refine ⟨M₁ true + M₁ false + M₂, add_nonneg (add_nonneg (hM₁ _) (hM₁ _)) hM₂,
    fun {A A' b H θ} hA ↦ ⟨fun i ↦ ?_, ?_⟩⟩ <;>
    have hHm : Measurable H :=
      (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable <;>
    have hθm : Measurable θ :=
      (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  · have h := hsym i hA.metric hA.elliptic (hprof i (hθm.div_const 2)) hA.scale_pos hHm
    have he (t : ℝ) : 2 * (θ t / 2) = θ t := mul_div_cancel₀ _ two_ne_zero
    simp only [he] at h
    have h3 := hM₁ true
    have h4 := hM₁ false
    exact h.mono (by cases i <;> linarith only [h3, h4, hM₂])
  · have h3 := hM₁ true
    have h4 := hM₁ false
    exact (hsym' hA.metric hA.elliptic (hprof' hθm) hA.scale_pos hHm).mono
      (by linarith only [h3, h4])

end Symbols

/-- (8.17). Let the field `X` be a row `c₁ û + c₂ v̂` of the amplitudes of one displacement, and let
symbols `s i` of order zero satisfy `∑ s_i Φ_{i0} = c₁ a₂` and `∑ s_i Φ_{i1} = c₂ a₂ λ`, with `a₂`
supported in `H λ ≤ 1 / 4`. Then `∑ Op(s_i) Y_i` is `Op(a₂) Op(λ) X` up to an error which is small
in `L²`. -/
theorem exists_lowActual_row_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε ε' : ℝ}
      {s : Bool → Sym} {a₂ : Sym} {c₁ c₂ : ℝ → ℂ} {X : FT → ℂ}, ε ≤ ε' →
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s i)) → VanishCloseLowActualSymbol K y₀ 0 M a₂ →
      (∀ t y ξ, 1 / 4 < |H t * vanishCloseLowActualRoot (A t y) ξ| → a₂ t y ξ = 0) →
      Measurable c₁ → Measurable c₂ → VanishCloseLowActualDecay X → Le 0 X ε' →
      (∀ x : FT, X x = c₁ x.1 * 𝓟 (vanishCloseLowActualFirst p P g H θ B c δ w) x +
        c₂ x.1 * 𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w) x) →
      (∀ t y ξ, ∑ i, s i t y ξ * vanishCloseLowActualFrame p hPc hgc χ i 0
        (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) = c₁ t * a₂ t y ξ) →
      (∀ t y ξ, ∑ i, s i t y ξ * vanishCloseLowActualFrame p hPc hgc χ i 1
        (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) =
          c₂ t * (a₂ t y ξ * vanishCloseLowActualLength A t y ξ)) →
      let Y := fun i ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      Le 0 (fun x ↦ Op y₀ (s true) (Y true) x + Op y₀ (s false) (Y false) x -
        Op y₀ a₂ (Op y₀ (vanishCloseLowActualLength A) X) x) (C * ε') := by
  obtain ⟨M₃, hM₃, hband⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  obtain ⟨M₄, hM₄, hbd⟩ := exists_lowActual_cutoff_le 0 hχ
  obtain ⟨C₃, hC₃, hrec⟩ := exists_lowActual_reconstruction_le (D := D) (δ := δ) hK hy₀ hκ
    (add_nonneg hM hM₃) (Φ := vanishCloseLowActualFrame p hPc hgc χ) hC.periodic_frame
  refine ⟨C₃ * (1 + M₄), by positivity, ?_⟩
  intro A A' b H θ B G W w ε ε' s a₂ c₁ c₂ X hεε h hs ha₂ hsupp hc₁ hc₂ hXd hX hrow hid₁ hid₂ Y
  have hε₀ : 0 ≤ ε' := h.first_small.nonneg.trans hεε
  have hA := h.geometry
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hud := physicalCarrierAngularProfile_decay hu
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hus)
  have hvd := physicalCarrierAngularProfile_decay hv
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hvs)
  obtain ⟨⟨hmm, -⟩, hmb⟩ := hbd H hHm hA.scale_pos
  have hcut {u : FT → ℂ} (hu : VanishCloseLowActualDecay u) :
      VanishCloseLowActualDecay fun x : FT ↦ vanishCloseLowActualBand χ₀ H x.1 x.2 * u x :=
    hu.of_norm_le (hmm.mul hu.measurable) fun t ↦ ⟨M₄, fun ξ ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmb t ξ).1 (norm_nonneg _))⟩
  have hcar {r e : ℝ} {u : FT → ℂ} (hu : Le r u e) (he : e ≤ ε') :
      Le r (fun x : FT ↦ vanishCloseLowActualBand χ₀ H x.1 x.2 * u x) ((1 + M₄) * ε') :=
    (hu.mul hmm hM₄ fun x _ ↦ (hmb x.1 x.2).1).mono
      ((mul_le_mul_of_nonneg_left he hM₄).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε₀))
  have hm := hband hA.scale_pos hHm
  have ham (t : ℝ) (y ξ : Space) : a₂ t y ξ * vanishCloseLowActualBand χ₀ H t ξ = a₂ t y ξ := by
    by_cases hz : 1 / 4 < |H t * vanishCloseLowActualRoot (A t y) ξ|
    · rw [hsupp t y ξ hz, zero_mul]
    · have h₁ := mul_bracket_le_vanishCloseLowActualRoot hκ.le (hA.elliptic t y) ξ
      have h₂ := mul_le_mul_of_nonneg_left h₁ (hA.scale_pos t).le
      have hq : 0 < √(min 1 κ) := Real.sqrt_pos.2 (lt_min one_pos hκ)
      have h₃ : H t * J ξ * √(min 1 κ) ≤ K₁ * √(min 1 κ) := by
        refine le_trans ?_ ((h₂.trans ((le_abs_self _).trans (not_lt.1 hz))).trans hK₁)
        exact le_of_eq (by ring)
      rw [vanishCloseLowActualBand, hχ.one _ (le_of_mul_le_mul_right h₃ hq), Complex.ofReal_one,
        mul_one]
  have hr := hrec (m := vanishCloseLowActualBand χ₀ H) (s := s) (a := a₂) (W := X) hA
    (fun i ↦ (hs i).mono (le_add_of_nonneg_right hM₃)) (ha₂.mono (le_add_of_nonneg_right hM₃))
    (hm.mono (le_add_of_nonneg_left hM)) ham hc₁ hc₂ (hcut hud) (hcut hvd) hXd
    (hcar h.first_small hεε) (hcar h.second_small hεε)
    (hX.mono (le_mul_of_one_le_left hε₀ (le_add_of_nonneg_right hM₄))) (fun x ↦ ?_)
    (fun t y ξ ↦ ?_) (fun t y ξ ↦ ?_)
  · rw [mul_assoc]
    exact hr
  · rw [hrow x]
    ring
  · have h₁ := hid₁ t y ξ
    simp only [Fintype.sum_bool] at h₁ ⊢
    simp only [vanishCloseLowActualEntry₁, vanishCloseLowActualLength]
    linear_combination (vanishCloseLowActualRoot (A t y) ξ : ℂ) * h₁
  · exact hid₂ t y ξ

end NLW
