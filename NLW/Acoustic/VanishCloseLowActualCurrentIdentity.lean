module

public import NLW.Acoustic.VanishCloseLowActualCurrentForm

import NLW.Acoustic.VanishCloseLowActualCurrentOp
import NLW.Acoustic.VanishCloseLowActualCurrentPair
import NLW.Acoustic.VanishCloseLowActualMember
import NLW.Acoustic.VanishCloseLowActualTransform
import all NLW.Scalar.PhysicalCarrierClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The current of the actual displacements in the two copies

Step 4 of the proof of Lemma 8.11. The two rows of a displacement `w` are recovered from the signed
fields, and the current of the two rows of the frame is `± 1` on the copies. Hence the imaginary
part of the pairing of the velocity with the position component is the difference of the masses of
the two signed fields, in every band `b ≤ H λ ≤ 1 / 8` and up to an error of the size of the
displacement. The velocity is cut off at a lower frequency `H ⟨ξ⟩ ~ η`, as in the forward fields of
the basic sequence.

* `VanishCloseLowActualData.velocity_le`: the second row is small in `L²`.
* `exists_lowActual_current_form_le`: the identity at finite scale.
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

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ Λ Λ₀ K₁ M : ℝ} {p : ℕ} {P g χ χ₀ ζ σ : ℝ → ℝ}
  {ρ : Bool → ℝ × ℝ → ℂ} {hPc : Continuous P} {hgc : Continuous g}

section Velocity

variable {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε N : ℝ}

/-- The fields `H (D + c + δ / 2) w` and `H D w` are bounded by the size of the displacement. -/
theorem VanishCloseLowActualData.velocity_le (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) :
    let L := N ^ p + (1 + |oscillatorAlpha p|) * N * C₀
    VanishCloseLowActualDecay (𝓟 (scalarTransport B w)) ∧ VanishCloseLowActualDecay (𝓟 w) ∧
      Le 0 (𝓟 w) ε ∧ Le 0 (fun x : FT ↦ (H x.1 : ℂ) * 𝓟 w x) (ε * ε) ∧
      Le 0 (fun x : FT ↦ (H x.1 : ℂ) *
        (𝓟 (scalarTransport B w) x + ((c + δ / 2 : ℝ) : ℂ) * 𝓟 w x)) (L * ε) ∧
      Le 0 (fun x : FT ↦ (H x.1 : ℂ) * 𝓟 (scalarTransport B w) x) (L * ε + |c + δ / 2| * (ε * ε)) := by
  intro L
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hA := h.geometry
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  obtain ⟨a₀, R, ha₀, -, hzero⟩ := exists_vanishCloseLowActual_times h.compact h.start
  -- fields supported in the support of `w` vanish for nonpositive times
  have hpos {u : CT → ℂ} (hu : tsupport u ⊆ tsupport w) {x : FT} (hx : 𝓟 u x ≠ 0) : 0 < x.1 := by
    by_contra h'
    refine hx (physicalCarrierAngularProfile_eq_zero (t := x.1) (fun y ↦ ?_) x.2)
    exact image_eq_zero_of_notMem_tsupport fun hy ↦
      hzero x.1 (Or.inl ((not_lt.1 h').trans ha₀.le)) y (hu hy)
  have hHle {t : ℝ} (ht : 0 < t) : ‖(H t : ℂ)‖ ≤ ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hA.scale_pos t).le]
    exact h.scale_le t ht
  have hHm' : Measurable fun x : FT ↦ (H x.1 : ℂ) :=
    Complex.measurable_ofReal.comp (hHm.comp measurable_fst)
  have hT : ContDiff ℝ ∞ (scalarTransport B w) := 
    carrier_transport_smooth h.drift_smooth h.smooth
  have hTs : tsupport (scalarTransport B w) ⊆ tsupport w := carrier_transport_support w
  have hw₀ : Le 0 (𝓟 w) ε :=
    (physicalCarrierAngularProfile_le h.smooth.continuous h.compact).mono h.displacement_small
  have hHw : Le 0 (fun x : FT ↦ (H x.1 : ℂ) * 𝓟 w x) (ε * ε) :=
    hw₀.mul hHm' hε₀ fun x hx ↦ hHle (hpos Subset.rfl hx)
  have h₁ : Le 0 (fun x : FT ↦ ((-(P (θ x.1) ^ p) : ℝ) : ℂ) *
      𝓟 (vanishCloseLowActualFirst p P g H θ B c δ w) x) (N ^ p * ε) := by
    refine h.first_small.mul (Complex.measurable_ofReal.comp
      (((hPc.measurable.comp (hθm.comp measurable_fst)).pow_const p).neg)) (by positivity)
        fun x _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hN _).1 p
  have h₂ : Le 0 (fun x : FT ↦ ((H x.1 * ((1 + oscillatorAlpha p) * g (θ x.1)) : ℝ) : ℂ) *
      𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w) x)
        (ε * ((1 + |oscillatorAlpha p|) * N) * C₀) := by
    refine h.second_bound.mul (Complex.measurable_ofReal.comp ((hHm.comp measurable_fst).mul
      ((hgc.measurable.comp (hθm.comp measurable_fst)).const_mul _))) (by positivity) fun x hx ↦ ?_
    rw [Complex.ofReal_mul, norm_mul]
    refine mul_le_mul (hHle (hpos hvs hx)) ?_ (norm_nonneg _) hε₀
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (by rw [abs_one])) (hN _).2 (abs_nonneg _)
      (by positivity)
  have hX : Le 0 (fun x : FT ↦ (H x.1 : ℂ) *
      (𝓟 (scalarTransport B w) x + ((c + δ / 2 : ℝ) : ℂ) * 𝓟 w x)) (L * ε) := by
    refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) ?_).mp (h₁.add h₂)
    · exact (h.velocity hp ho hP hg h₀ x).symm
    · dsimp only [L]
      ring
  refine ⟨physicalCarrierAngularProfile_decay hT (h.compact.of_isClosed_subset (isClosed_tsupport _) hTs),
    physicalCarrierAngularProfile_decay h.smooth h.compact, hw₀, hHw, hX, ?_⟩
  have h₃ := hX.sub (hHw.mul (c := fun _ ↦ ((c + δ / 2 : ℝ) : ℂ)) measurable_const
    (abs_nonneg (c + δ / 2)) fun x _ ↦ (Complex.norm_real _).le)
  refine (congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp h₃
  ring

end Velocity

private theorem root_le {M : Mat} {D : ℝ} (hM : ‖M‖ ≤ D) (ξ : Space) :
    vanishCloseLowActualRoot M ξ ≤ √(1 + |D|) * (2 * Real.pi * J ((2 * Real.pi)⁻¹ • ξ)) := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hpi₀ : 0 < 2 * Real.pi := by positivity
  have h₁ : ⟪ξ, M ξ⟫_ℝ ≤ |D| * ‖ξ‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have h₂ := (M.le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right (hM.trans (le_abs_self D)) (norm_nonneg ξ))
    calc ‖ξ‖ * ‖M ξ‖ ≤ ‖ξ‖ * (|D| * ‖ξ‖) := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
      _ = |D| * ‖ξ‖ ^ 2 := by ring
  have h₂ : √(1 + ‖ξ‖ ^ 2) ≤ 2 * Real.pi * J ((2 * Real.pi)⁻¹ • ξ) := by
    rw [japaneseBracket, ← Real.sqrt_sq hpi₀.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h₃ : (2 * Real.pi) ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) = (2 * Real.pi) ^ 2 + ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpi₀.le)]
      field_simp
    rw [Real.sqrt_sq hpi₀.le, h₃]
    exact add_le_add (one_le_pow₀ hpi) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
  rw [vanishCloseLowActualRoot, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h₃ : 0 ≤ |D| + ‖ξ‖ ^ 2 := by positivity
  linarith only [h₁, h₃]

/-- Step 4 of the proof of Lemma 8.11, at finite scale. For the displacement `w` of one member,
whose size is measured by `ε`, and for a real symbol `a` of order zero supported in `b₀ ≤ H λ ≤ 1 /
8`, the imaginary part of the form of `a` in the velocity `D w`, cut off at the frequencies `H ⟨ξ⟩ ≥
η`, and in the position component `x` is the difference of the forms of `a` in the two signed
fields, up to `C ε`. The cutoff level must satisfy `η * (4 π √(1 + |D|)) ≤ b₀`, where `D` bounds the
metric. The constants `C` and `ε₀` are chosen after `η` and `b₀`. -/
theorem exists_lowActual_current_form_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hp : 1 < p)
    (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {N : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ₀) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (hR : VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ) {e : ℝ → ℝ} {τ : Bool → ℝ × ℝ → ℂ} {b₀ : ℝ}
    (hT : VanishCloseLowActualCurrentCutoff p hPc hgc χ ρ b₀ e τ) (hb₀ : 0 < b₀) (hM : 0 ≤ M) {η : ℝ}
    (hη : 0 < η) (hηb : η * (4 * Real.pi * √(1 + |D|)) ≤ b₀) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ}, ε ≤ ε₀ →
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      let Y := fun i ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      ∀ a : Sym, VanishCloseLowActualSymbol K y₀ 0 M a → (∀ t y ξ, conj (a t y ξ) = a t y ξ) →
        (∀ t y ξ, a t y ξ ≠ 0 → H t * vanishCloseLowActualRoot (A t y) ξ ∈ Icc b₀ (1 / 8)) →
        |(⟪Op y₀ a (vanishCloseLowActualCutTransport η H B w), vanishCloseLowActualPosition y₀ A w⟫ₗ).im -
          ((⟪Op y₀ a (Y true), Y true⟫ₗ).re - (⟪Op y₀ a (Y false), Y false⟫ₗ).re)| ≤ C * ε := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hpos⟩ := exists_lowActual_position_gram_le (D := D) (δ := δ) (c := c) hK hy₀
    hκ hp ho hP hg h₀ hN hC₀ hΛ₀ hχ hK₁ hC hR hM
  obtain ⟨M₁, hM₁, hsym⟩ := hR.exists_symbols K y₀ D δ hκ
  obtain ⟨M₂, hM₂, hsym'⟩ := hT.exists_symbols hb₀ K y₀ D δ hκ
  obtain ⟨M₃, hM₃, hcut⟩ := exists_lowActual_velocityCut_symbol K y₀ hη
  let M' := M + M₁ + M₂ + M₃
  have hM' : 0 ≤ M' := by positivity
  obtain ⟨C₂, hC₂, hrow⟩ := exists_lowActual_row_le (D := D) (δ := δ) (c := c) (C₀ := C₀) hK hy₀ hκ hP
    hg hχ hK₁ hC hM'
  obtain ⟨C₃, hC₃, hpair⟩ := exists_lowActual_pair_im_le hK hy₀ hM'
  obtain ⟨C₄, hC₄, hcur⟩ := exists_lowActual_current_op_le (D := D) hK hy₀ hκ hM' (c + δ / 2)
  obtain ⟨C₅, hC₅, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
    (by norm_num) (by norm_num)
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  let L := N ^ p + (1 + |oscillatorAlpha p|) * N * C₀ + |c + δ / 2| + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hC₂' : 0 ≤ C₂ * L := by positivity
  let N' := C₁ + (C₅ * C₁ + C₅ * C₁ + C₂ * L)
  have hN' : 0 ≤ N' := by positivity
  let E := C₁ + C₂ * L + C₁
  have hE : 0 ≤ E := by positivity
  refine ⟨C₃ * (E * N') + C₄ * L * C₁, min ε₁ 1, by positivity, lt_min hε₁ one_pos, ?_⟩
  intro A A' b H θ B G W w ε hε h Y a ha har hsupp
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hε' := hε.trans (min_le_right _ _)
  have hA := h.geometry
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  let x := vanishCloseLowActualPosition y₀ A w
  obtain ⟨⟨hxb, hx₀, hx₁⟩, hY, -⟩ := hpos (hε.trans (min_le_left _ _)) h
  obtain ⟨hZd, hWd, hW₀, hHW, hX, hHZ⟩ := h.velocity_le hp ho hP hg h₀ hN
  have hεε : ε * ε ≤ ε := mul_le_of_le_one_left hε₀ hε'
  have hεL : ε ≤ L * ε := le_mul_of_one_le_left hε₀ hL
  have hX' := hX.mono (mul_le_mul_of_nonneg_right
    (by dsimp only [L]; linarith only [abs_nonneg (c + δ / 2)] :
      N ^ p + (1 + |oscillatorAlpha p|) * N * C₀ ≤ L) hε₀)
  have hHZ' := hHZ.mono (show _ ≤ L * ε by
    have h₁ := mul_le_mul_of_nonneg_left hεε (abs_nonneg (c + δ / 2))
    dsimp only [L]
    linarith only [h₁, hε₀])
  -- the symbols
  obtain ⟨hs, hσ⟩ := hsym hA
  obtain ⟨hs', he⟩ := hsym' hA
  let k (t : ℝ) (y ξ : Space) : ℝ := H t * vanishCloseLowActualRoot (A t y) ξ
  let s : Bool → Sym := fun i t y ξ ↦ ρ i (θ t, k t y ξ)
  let s' : Bool → Sym := fun i t y ξ ↦ τ i (θ t, k t y ξ)
  let a₂ : Sym := fun t y ξ ↦ (σ (k t y ξ) : ℂ)
  let q : Sym := fun t y ξ ↦ ((e (k t y ξ) / k t y ξ : ℝ) : ℂ)
  have hk (t : ℝ) (y ξ : Space) : 0 < k t y ξ :=
    mul_pos (hA.scale_pos t) (vanishCloseLowActualRoot_pos hκ (hA.elliptic t y) ξ)
  have hsM (i : Bool) : VanishCloseLowActualSymbol K y₀ 0 M' (s i) :=
    (hs i).mono (by dsimp only [M']; linarith only [hM, hM₂, hM₃])
  have hsM' (i : Bool) : VanishCloseLowActualSymbol K y₀ 0 M' (s' i) :=
    (hs' i).mono (by dsimp only [M']; linarith only [hM, hM₁, hM₃])
  have hσM : VanishCloseLowActualSymbol K y₀ 0 M' a₂ :=
    hσ.mono (by dsimp only [M']; linarith only [hM, hM₂, hM₃])
  have hqM : VanishCloseLowActualSymbol K y₀ 0 M' q :=
    he.mono (by dsimp only [M']; linarith only [hM, hM₁, hM₃])
  have haM : VanishCloseLowActualSymbol K y₀ 0 M' a :=
    ha.mono (by dsimp only [M']; linarith only [hM₁, hM₂, hM₃])
  have hcM := (hcut hA.scale_pos hHm).mono
    (by dsimp only [M']; linarith only [hM, hM₁, hM₂] : M₃ ≤ M')
  -- the velocity row
  let X : FT → ℂ := fun x ↦ (H x.1 : ℂ) *
    (𝓟 (scalarTransport B w) x + ((c + δ / 2 : ℝ) : ℂ) * 𝓟 w x)
  let x' := Op y₀ q (Op y₀ (vanishCloseLowActualLength A) X)
  have hside (t : ℝ) (y ξ : Space) :
      (H t : ℂ) * (a t y ξ * q t y ξ * vanishCloseLowActualLength A t y ξ) = a t y ξ := by
    by_cases hz : a t y ξ = 0
    · rw [hz, zero_mul, zero_mul, mul_zero]
    · have h₁ := hT.one _ (hsupp t y ξ hz)
      have h₂ : (H t : ℂ) * (vanishCloseLowActualRoot (A t y) ξ : ℂ) * ((1 / k t y ξ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        exact (congrArg _ (mul_one_div_cancel (hk t y ξ).ne')).trans Complex.ofReal_one
      change (H t : ℂ) * (a t y ξ * ((e (k t y ξ) / k t y ξ : ℝ) : ℂ) *
        (vanishCloseLowActualRoot (A t y) ξ : ℂ)) = a t y ξ
      rw [h₁]
      linear_combination a t y ξ * h₂
  have hside' (t : ℝ) (y ξ : Space) (hz : a t y ξ ≠ 0) : vanishCloseLowActualVelocityCut η H t ξ = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h₁ := (hsupp t y ξ hz).1
    have h₂ := mul_le_mul_of_nonneg_left (root_le (M := A t y) (D := D)
      ((norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A t) (x := y)).symm.trans_le
        (hA.metric.jets t 0 (Nat.zero_le _) y)) ξ) (hA.scale_pos t).le
    have hq : 0 < 2 * Real.pi * √(1 + |D|) := by positivity
    have h₃ : 2 * η * (2 * Real.pi * √(1 + |D|)) ≤
        H t * J ((2 * Real.pi)⁻¹ • ξ) * (2 * Real.pi * √(1 + |D|)) := by
      refine le_trans (le_of_eq (by ring)) (hηb.trans (h₁.trans (h₂.trans (le_of_eq (by ring)))))
    have h₄ := le_of_mul_le_mul_right h₃ hq
    rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hη]
    linarith only [h₄]
  obtain ⟨hx'b, hcu⟩ := hcur (a := a) (E := q) (S := vanishCloseLowActualVelocityCut η H)
    (Z := 𝓟 (scalarTransport B w)) (X := 𝓟 w) (ε := L * ε) hA.metric hA.elliptic hHm haM hqM hcM
    hside hside' hZd hWd hHZ' (hW₀.mono hεL) (hHW.mono (hεε.trans hεL))
  have hr' : Le 0 (fun z ↦ Op y₀ (s' true) (Y true) z + Op y₀ (s' false) (Y false) z - x' z)
      (C₂ * (L * ε)) := by
    refine hrow (c₁ := fun t ↦ ((-(P (θ t) ^ p) : ℝ) : ℂ))
      (c₂ := fun t ↦ ((H t * ((1 + oscillatorAlpha p) * g (θ t)) : ℝ) : ℂ)) hεL h hsM' hqM
      (fun t y ξ hz ↦ ?_) (Complex.measurable_ofReal.comp ((hPc.measurable.comp hθm).pow_const p).neg)
      (Complex.measurable_ofReal.comp (hHm.mul ((hgc.measurable.comp hθm).const_mul _))) ?_ hX'
      (fun x ↦ h.velocity hp ho hP hg h₀ x) (fun t y ξ ↦ ?_) (fun t y ξ ↦ ?_)
    · simp only [q, k, hT.high _ hz, zero_div, Complex.ofReal_zero]
    · exact (hZd.add (hWd.of_norm_le (hWd.measurable.const_mul _) fun t ↦
        ⟨‖((c + δ / 2 : ℝ) : ℂ)‖, fun ξ ↦ norm_mul_le _ _⟩)).of_norm_le (by
          exact (Complex.measurable_ofReal.comp (hHm.comp measurable_fst)).mul
            (hZd.measurable.add (hWd.measurable.const_mul _))) fun t ↦ ⟨‖(H t : ℂ)‖, fun ξ ↦ norm_mul_le _ _⟩
    · have h₁ := hT.first (θ t) (k t y ξ)
      refine h₁.trans ?_
      simp only [q]
      push_cast
      ring
    · have h₁ := hT.second (θ t) (k t y ξ)
      refine h₁.trans ?_
      have h₂ : (H t : ℂ) * (vanishCloseLowActualRoot (A t y) ξ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_mul]
        exact Complex.ofReal_ne_zero.2 (hk t y ξ).ne'
      have h₃ : (H t : ℂ) ≠ 0 := left_ne_zero_of_mul h₂
      have h₄ : (vanishCloseLowActualRoot (A t y) ξ : ℂ) ≠ 0 := right_ne_zero_of_mul h₂
      simp only [q, k, vanishCloseLowActualLength]
      push_cast
      field_simp
  -- the position row
  have hr : Le 0 (fun z ↦ Op y₀ (s true) (Y true) z + Op y₀ (s false) (Y false) z - Op y₀ a₂ x z)
      (C₂ * (L * ε)) := by
    refine hrow (c₁ := fun t ↦ (g (θ t) : ℂ))
      (c₂ := fun t ↦ ((H t * (oscillatorAlpha p * P (θ t)) : ℝ) : ℂ)) hεL h hsM hσM
      (fun t y ξ hz ↦ ?_) (Complex.measurable_ofReal.comp (hgc.measurable.comp hθm))
      (Complex.measurable_ofReal.comp (hHm.mul ((hPc.measurable.comp hθm).const_mul _))) hWd
      (hW₀.mono hεL) (fun x ↦ h.displacement hp ho hP hg h₀ x) (fun t y ξ ↦ ?_) (fun t y ξ ↦ ?_)
    · simp only [a₂, k, hR.support_cutoff _ hz, Complex.ofReal_zero]
    · exact (hR.first (θ t) (k t y ξ)).trans (mul_comm _ _)
    · refine (hR.second (θ t) (k t y ξ)).trans ?_
      simp only [a₂, k, vanishCloseLowActualLength]
      push_cast
      ring
  -- the bounds of the fields
  have hEε {C : ℝ} (hC : C ≤ E) : C * ε ≤ E * ε := mul_le_mul_of_nonneg_right hC hε₀
  have hC₂E : C₂ * (L * ε) ≤ E * ε := by
    rw [← mul_assoc]
    exact hEε (by dsimp only [E]; linarith only [hC₁])
  have hC₁E : C₁ ≤ E := by dsimp only [E]; linarith only [hC₁, hC₂']
  have hC₁N : C₁ ≤ N' := le_add_of_nonneg_right (by positivity)
  have hx'₀ : Le 0 x' N' := by
    have h₁ := ((hop (hsM' true) (hY true).2.1).add (hop (hsM' false) (hY false).2.1)).sub hr'
    refine ((congrArg (Le 0 · _) (funext fun z ↦ ?_)).mp h₁).mono ?_
    · dsimp only
      ring
    · have h₂ : C₂ * (L * ε) ≤ C₂ * L := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right hC₂' hε'
      dsimp only [N']
      linarith only [h₂, hC₁]
  have haa (t : ℝ) (y ξ : Space) : a t y ξ * conj (a₂ t y ξ) = a t y ξ := by
    by_cases hz : a t y ξ = 0
    · rw [hz, zero_mul]
    · have h₁ := hsupp t y ξ hz
      simp only [a₂, hR.one _ ⟨(hk t y ξ).le, h₁.2⟩, Complex.ofReal_one, map_one, mul_one]
  have hmain := hpair haM hσM hsM hsM' haa har
    (fun t y ξ hz i j ↦ hT.current (θ t) (k t y ξ) (hsupp t y ξ hz) i j) hxb
    (hx₀.mono hC₁N) (hx₁.mono (hEε hC₁E)) hx'b hx'₀
    (fun i ↦ ⟨(hY i).1, (hY i).2.1.mono hC₁N, (hY i).2.2.mono (hEε hC₁E)⟩) (hr.mono hC₂E)
    (hr'.mono hC₂E)
  -- the replacement of the velocity
  have hx00 : Le (-0) x C₁ := by rwa [neg_zero]
  have hax' := hop haM hx'₀
  have hcut' : Le 0 (Op y₀ a (vanishCloseLowActualCutTransport η H B w))
      (C₅ * N' + C₄ * (L * ε)) := by
    refine (congrArg (Le 0 · _) (funext fun z ↦ ?_)).mp (hax'.sub hcu)
    exact sub_sub_cancel _ _
  have hdiff := norm_vanishCloseLowActualInner_le hcu hx00
  have hsub := vanishCloseLowActualInner_sub_left hax' hcut' hx00
  have h₁ : ‖⟪Op y₀ a x', x⟫ₗ - ⟪Op y₀ a (vanishCloseLowActualCutTransport η H B w), x⟫ₗ‖ ≤
      C₄ * (L * ε) * C₁ := by
    rw [← hsub]
    exact hdiff
  have h₂ := (Complex.abs_im_le_norm _).trans h₁
  rw [Complex.sub_im] at h₂
  have h₃ : (C₃ * (E * N') + C₄ * L * C₁) * ε = C₄ * (L * ε) * C₁ + C₃ * (E * ε * N') := by ring
  rw [h₃]
  rw [abs_le] at h₂ hmain ⊢
  constructor <;> linarith only [h₂.1, h₂.2, hmain.1, hmain.2]

end NLW
