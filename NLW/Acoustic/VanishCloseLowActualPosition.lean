module

public import NLW.Acoustic.VanishCloseLowActualGram
public import NLW.Acoustic.VanishCloseLowActualReconstruct
public import NLW.Acoustic.VanishCloseLowActualRow
public import NLW.Acoustic.VanishCloseLowActualSequence

import NLW.Acoustic.VanishCloseLowActualBounds
import NLW.Acoustic.VanishCloseLowActualMember
import NLW.Acoustic.VanishCloseLowActualSize
import NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The position component of the actual displacements

(8.17) and step 2 of the proof of Lemma 8.11. For the displacement `w` of a member of the sequence
the position component is `Op(λ) w`. At low scaled frequencies it is recovered from the two fields
`Y₊`, `Y₋` by the cut-off row, and its quadratic forms are sums of the sesquilinear forms of these
fields. The constants do not depend on the member.

* `vanishCloseLowActualPosition`: the position component.
* `exists_lowActual_position_gram_le`: sizes and quadratic forms.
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
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

/-- The position component `Op(λ) w` of a displacement, in angular frequencies. -/
@[expose] def vanishCloseLowActualPosition (y₀ : Space) (A : ℝ → Space → Mat) (w : CT → ℂ) :
    FT → ℂ :=
  Op y₀ (vanishCloseLowActualLength A) (𝓟 w)

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ Λ Λ₀ K₁ M : ℝ} {p : ℕ} {P g χ χ₀ ζ σ : ℝ → ℝ}
  {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P} {hgc : Continuous g}

/-- The symbols of the cut-off row, uniformly in the geometry. The entries have period `2π` in the
fast angle. -/
theorem VanishCloseLowActualRowCutoff.exists_symbols
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ) (K : Set Space) (y₀ : Space) (D δ : ℝ)
    (hκ : 0 < κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M
        fun t y ξ ↦ ρ i (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)) ∧
      VanishCloseLowActualSymbol K y₀ 0 M
        fun t y ξ ↦ (σ (H t * vanishCloseLowActualRoot (A t y) ξ) : ℂ) := by
  have h₁ (i : Bool) : VanishCloseLowActualPeriodic (1 / 4) fun x : ℝ × ℝ ↦ ρ i (2 * x.1, x.2) :=
    ⟨(hR.smooth i).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun θ κ ↦ by
      rw [mul_add]
      exact hR.periodic i _ _, fun θ κ h ↦ hR.support i _ _ h⟩
  have h₂ : VanishCloseLowActualPeriodic (1 / 4) fun x : ℝ × ℝ ↦ (σ x.2 : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp (hR.smooth_cutoff.comp contDiff_snd), fun _ _ ↦ rfl,
      fun θ κ h ↦ by rw [hR.support_cutoff κ h, Complex.ofReal_zero]⟩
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

/-- (8.17) and step 2 of the proof of Lemma 8.11, at finite scale. For the displacement of one
member, whose size is measured by `ε ≤ ε₀`, the position component `x` and the fields `Y i` are
bounded in `L²` and of size `ε` in the weight of order minus one, and for every symbol `a` of order
zero supported in the band of the cutoff `σ`, the form of `a` in `x` is the sum of the forms of `a
ρ_i ρ̄_j` in `Y_i`, `Y_j` up to `C ε`. The band of the cutoff `χ₀` of the fields has to contain the
band of `σ`, which is the condition on `K₁`. -/
theorem exists_lowActual_position_gram_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hp : 1 < p)
    (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {N : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ) (hM : 0 ≤ M) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ}, ε ≤ ε₀ →
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      let x := vanishCloseLowActualPosition y₀ A w
      let Y := fun i ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      (VanishCloseLowActualBounded x ∧ Le 0 x C ∧ Le (-1) x (C * ε)) ∧
      (∀ i, VanishCloseLowActualBounded (Y i) ∧ Le 0 (Y i) C ∧ Le (-1) (Y i) (C * ε)) ∧
      ∀ a : Sym, VanishCloseLowActualSymbol K y₀ 0 M a →
        (∀ t y ξ, a t y ξ * σ (H t * vanishCloseLowActualRoot (A t y) ξ) = a t y ξ) →
        ‖⟪Op y₀ a x, x⟫ₗ - ∑ i, ∑ j, ⟪Op y₀ (fun t y ξ ↦ a t y ξ *
          ρ i (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) *
          conj (ρ j (θ t, H t * vanishCloseLowActualRoot (A t y) ξ))) (Y i), Y j⟫ₗ‖ ≤ C * ε := by
  obtain ⟨C₁, hC₁, hsize⟩ := exists_lowActual_size (K := K) (p := p) κ D δ c hK hy₀ hP hg hN hC₀ hχ
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  obtain ⟨C₂, hC₂, hsig⟩ := exists_lowActual_signed_le (D := D) (δ := δ) hK hy₀ hN hκ hC₁₀ hΛ₀ hC
  obtain ⟨M₁, hM₁, hsym⟩ := hR.exists_symbols K y₀ D δ hκ
  obtain ⟨M₂, hM₂, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₃, hM₃, hband⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  obtain ⟨M₄, hM₄, hbd⟩ := exists_lowActual_cutoff_le 0 hχ
  have hM' : 0 ≤ M + M₁ + M₃ := by positivity
  obtain ⟨C₃, hC₃, hrec⟩ := exists_lowActual_reconstruction_le (D := D) (δ := δ) hK hy₀ hκ hM'
    (Φ := vanishCloseLowActualFrame p hPc hgc χ) hC.periodic_frame
  obtain ⟨C₄, hC₄, hgram⟩ := exists_lowActual_gram_le hK hy₀ hM'
  obtain ⟨C₅, hC₅, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hM₂
    (by norm_num) (by norm_num)
  obtain ⟨C₆, hC₆, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := -1) (r' := 0) hM₂
    (by norm_num) (by norm_num)
  let N' := C₂ + C₅ * C₀
  let L := C₂ * C₁ + C₆ + C₃ * C₁
  have hN' : 0 ≤ N' := by positivity
  have hL : 0 ≤ L := by positivity
  refine ⟨N' + L + C₄ * (L * N'), C₁⁻¹, by positivity, inv_pos.2 (zero_lt_one.trans_le hC₁), ?_⟩
  intro A A' b H θ B G W w ε hε h x Y
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hε₁ : C₁ * ε ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hε hC₁₀
    rwa [mul_inv_cancel₀ (zero_lt_one.trans_le hC₁).ne'] at h₁
  have hεC : ε ≤ C₁ * ε := le_mul_of_one_le_left hε₀ hC₁
  have hA := h.geometry
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  let U := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w)
  let V := vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w)
  have hS := hsize (hεC.trans hε₁) h
  obtain ⟨a₀, R, ha₀, -, hzero⟩ := exists_vanishCloseLowActual_times h.compact h.start
  have hpair := h.pair hK hy₀ hp ho hP hg h₀ hχ ha₀ hzero
  have hY := hsig hε₁ hA hpair hS
  -- decay of the fields
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hud := physicalCarrierAngularProfile_decay hu
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hus)
  have hvd := physicalCarrierAngularProfile_decay hv
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hvs)
  have hWd := physicalCarrierAngularProfile_decay h.smooth h.compact
  obtain ⟨⟨hmm, -⟩, hmb⟩ := hbd H hHm hA.scale_pos
  have hcut {u : FT → ℂ} (hu : VanishCloseLowActualDecay u) :
      VanishCloseLowActualDecay fun x : FT ↦ vanishCloseLowActualBand χ₀ H x.1 x.2 * u x :=
    hu.of_norm_le (hmm.mul hu.measurable) fun t ↦ ⟨M₄, fun ξ ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmb t ξ).1 (norm_nonneg _))⟩
  have hUd : VanishCloseLowActualDecay U := hcut hud
  have hVd : VanishCloseLowActualDecay V := hcut hvd
  -- the symbols
  obtain ⟨hs, hσ⟩ := hsym hA
  have hl : VanishCloseLowActualSymbol K y₀ 1 M₂ (vanishCloseLowActualLength A) :=
    hroot hA.metric hA.elliptic
  have hm := hband hA.scale_pos hHm
  -- the position component
  have hW₀ : Le 0 (𝓟 w) ε :=
    (physicalCarrierAngularProfile_le h.smooth.continuous h.compact).mono h.displacement_small
  have hx₀ : Le 0 x (C₅ * C₀) := hop hl h.displacement_bracket
  have hx₁ : Le (-1) x (C₆ * ε) := hop' hl hW₀
  have hbdd {j C : ℝ} {s : Sym} {u : FT → ℂ} (hs : VanishCloseLowActualSymbol K y₀ j C s)
      (hj : |j| ≤ 4) (hu : VanishCloseLowActualDecay u) : VanishCloseLowActualBounded (Op y₀ s u) := by
    obtain ⟨_, _, hF⟩ := exists_lowActual_family hK hy₀ (j := j) hs.nonneg
    exact hu.op (hF _ hs) hj
  have hxb : VanishCloseLowActualBounded x := hbdd hl (by norm_num) hWd
  have hYb (i : Bool) : VanishCloseLowActualBounded (Y i) := by
    obtain ⟨_, _, h₁⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 0)
    obtain ⟨_, _, h₂⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 1)
    exact (hbdd (h₁ hA).2.2.1 (by norm_num) hUd).add (hbdd (h₂ hA).2.2.2.1 (by norm_num) hVd)
  have hLN : N' ≤ N' + L + C₄ * (L * N') := by
    have h₁ : 0 ≤ C₄ * (L * N') := by positivity
    linarith only [h₁, hL]
  have hLε : L * ε ≤ (N' + L + C₄ * (L * N')) * ε := by
    have h₁ : 0 ≤ C₄ * (L * N') := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁, hN']) hε₀
  have h12 : 0 ≤ C₂ * C₁ := by positivity
  have h31 : 0 ≤ C₃ * C₁ := by positivity
  have h50 : 0 ≤ C₅ * C₀ := by positivity
  have hx₀' : Le 0 x N' := hx₀.mono (le_add_of_nonneg_left hC₂)
  have hx₁' : Le (-1) x (L * ε) := hx₁.mono
    (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith only [h12, h31]) hε₀)
  have hY₀' (i : Bool) : Le 0 (Y i) N' := (hY i).1.mono (le_add_of_nonneg_right h50)
  have hY₁' (i : Bool) : Le (-1) (Y i) (L * ε) := (hY i).2.1.mono (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith only [hC₆, h31]) hε₀)
  refine ⟨⟨hxb, hx₀'.mono hLN, hx₁'.mono hLε⟩,
    fun i ↦ ⟨hYb i, (hY₀' i).mono hLN, (hY₁' i).mono hLε⟩, fun a ha haσ ↦ ?_⟩
  -- the reconstruction
  let s : Bool → Sym := fun i t y ξ ↦ ρ i (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)
  let a₂ : Sym := fun t y ξ ↦ (σ (H t * vanishCloseLowActualRoot (A t y) ξ) : ℂ)
  have hsM (i : Bool) : VanishCloseLowActualSymbol K y₀ 0 (M + M₁ + M₃) (s i) :=
    (hs i).mono (by linarith only [hM, hM₃])
  have haM : VanishCloseLowActualSymbol K y₀ 0 (M + M₁ + M₃) a₂ :=
    hσ.mono (by linarith only [hM, hM₃])
  have ham (t : ℝ) (y ξ : Space) : a₂ t y ξ * vanishCloseLowActualBand χ₀ H t ξ = a₂ t y ξ := by
    by_cases hz : 1 / 4 < |H t * vanishCloseLowActualRoot (A t y) ξ|
    · simp only [a₂, hR.support_cutoff _ hz, Complex.ofReal_zero, zero_mul]
    · have h₁ := mul_bracket_le_vanishCloseLowActualRoot hκ.le (hA.elliptic t y) ξ
      have h₂ := mul_le_mul_of_nonneg_left h₁ (hA.scale_pos t).le
      have hq : 0 < √(min 1 κ) := Real.sqrt_pos.2 (lt_min one_pos hκ)
      have h₃ : H t * J ξ * √(min 1 κ) ≤ K₁ * √(min 1 κ) := by
        refine le_trans ?_ ((h₂.trans ((le_abs_self _).trans (not_lt.1 hz))).trans hK₁)
        exact le_of_eq (by ring)
      rw [vanishCloseLowActualBand, hχ.one _ (le_of_mul_le_mul_right h₃ hq), Complex.ofReal_one,
        mul_one]
  have hc₁ : Measurable fun t ↦ (g (θ t) : ℂ) :=
    Complex.measurable_ofReal.comp (hgc.measurable.comp hθm)
  have hc₂ : Measurable fun t ↦ ((H t * (oscillatorAlpha p * P (θ t)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hHm.mul ((hPc.measurable.comp hθm).const_mul _))
  have hr := hrec (m := vanishCloseLowActualBand χ₀ H) (s := s) (a := a₂) (W := 𝓟 w) hA hsM haM
    (hm.mono (by linarith only [hM, hM₁])) ham hc₁ hc₂ hUd hVd hWd hS.small₁ hS.small₂
    (hW₀.mono hεC) (fun x ↦ ?_) (fun t y ξ ↦ ?_) (fun t y ξ ↦ ?_)
  · have hr' : Le 0 (fun z ↦ Op y₀ (s true) (Y true) z + Op y₀ (s false) (Y false) z -
        Op y₀ a₂ x z) (L * ε) := hr.mono (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith only [hC₆, h12]) hε₀)
    refine (hgram (ha.mono (by linarith only [hM₁, hM₃])) haM hsM (fun t y ξ ↦ ?_) hxb hx₀' hx₁'
      (fun i ↦ ⟨hYb i, hY₀' i, hY₁' i⟩) hr').trans ?_
    · simp only [a₂, Complex.conj_ofReal, haσ]
    · refine le_trans (le_of_eq (by ring : _ = C₄ * (L * N') * ε)) ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hN', hL]) hε₀
  · have h₁ := h.displacement hp ho hP hg h₀ x
    simp only [U, V, vanishCloseLowActualCarrier]
    rw [h₁]
    ring
  · have h₁ := hR.first (θ t) (H t * vanishCloseLowActualRoot (A t y) ξ)
    simp only [Fintype.sum_bool] at h₁ ⊢
    simp only [s, a₂, vanishCloseLowActualEntry₁, vanishCloseLowActualLength]
    linear_combination (vanishCloseLowActualRoot (A t y) ξ : ℂ) * h₁
  · have h₁ := hR.second (θ t) (H t * vanishCloseLowActualRoot (A t y) ξ)
    simp only [Fintype.sum_bool] at h₁ ⊢
    simp only [s, a₂, vanishCloseLowActualEntry₂, vanishCloseLowActualLength]
    rw [h₁]
    push_cast
    ring

end NLW
