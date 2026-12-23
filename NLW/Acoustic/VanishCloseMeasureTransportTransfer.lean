module

public import NLW.Acoustic.VanishCloseMeasureTransportPair
public import NLW.Acoustic.VanishCloseFixedRowsSignedLimit
public import NLW.Acoustic.VanishCloseFixedRowsSignedSlice

import all NLW.Scalar.TerminalProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transfer between the two pairs for tests on phase space

Lemma 8.10, for the metric root of Section 8.11. Removing powers of the metric ratio from the test
replaces the pair `(Λ ŵ, Π₁ (D w)^)` by the pair with the metric root.

* `measureTransportRatio`: the metric ratio at a point of phase space.
* `fixedRowsAmplitude_slotTwist`: the slot symbols with powers of the ratio removed, as tests.
* `form_eq_inner`: the pairing as an inner product.
* `form_transfer`: the comparison on a slice.
* `integral_form_le_of_slices`: the bound of the time integral.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

section Ratio

variable {κ : ℝ} {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : PS × Space → ℝ}

/-- The metric ratio `⟨b d, d⟩ ^ (1 / 2)` in the direction `d` of the covector. -/
@[expose] def measureTransportRatio (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : PS × Space) : ℝ :=
  fixedRowsRoot κ (fun y ↦ b (x.1.2.1, y)) (‖x.1.2.2‖⁻¹ • x.1.2.2) x.2

/-- A test divided by a power of the ratio. -/
@[expose] def measureTransportTwist (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (m : ℕ)
    (F : PS × Space → ℝ) (x : PS × Space) : ℝ := (measureTransportRatio κ b x)⁻¹ ^ m * F x

theorem measureTransportRatio_pos (hκ : 0 < κ) (x : PS × Space) : 0 < measureTransportRatio κ b x :=
  Real.sqrt_pos.mpr (fixedRowsFloor_pos hκ _)

theorem AssembleTest.twist (hF : AssembleTest F) (hκ : 0 < κ) (hb : ContDiff ℝ ∞ b) (m : ℕ) :
    AssembleTest (measureTransportTwist κ b m F) := by
  refine hF.mul fun x hx ↦ ?_
  have hz := hF.away x hx
  let e (x : PS × Space) : WeylTestAmbient := (x.1.2.1, x.2, ‖x.1.2.2‖⁻¹ • x.1.2.2, 0, 0)
  have hζ : ContDiffAt ℝ ∞ (fun x : PS × Space ↦ x.1.2.2) x := contDiffAt_fst.snd.snd
  have he : ContDiffAt ℝ ∞ e x := contDiffAt_fst.snd.fst.prodMk (contDiffAt_snd.prodMk
    ((((hζ.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul hζ).prodMk contDiffAt_const))
  have h : ContDiffAt ℝ ∞ (fun x ↦ fixedRowsRatio κ b (e x)) x :=
    (contDiff_fixedRowsRatio hκ hb).contDiffAt.comp x he
  exact (h.inv (fixedRowsRatio_pos hκ b (e x)).ne').pow m

/-- The slot symbols with powers of the ratio removed are tests on phase space, if the slot symbol is. -/
theorem fixedRowsAmplitude_slotTwist {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {q : WeylTestAmbient → ℝ} {p : WeylPhaseAmbient}
    {H : ℝ} (hH : 0 < H)
    (h : ∀ ξ y : Space, fixedRowsTest ho B q p H ξ y = ((F ((H, p, H • ξ), y) : ℝ) : ℂ)) (m : ℕ) :
    fixedRowsAmplitude ho B (fixedRowsSlotTwist κ b q (fun _ ↦ 1) (fun _ ↦ 1) 0 0 m) p H =
      assembleAmp (measureTransportTwist κ b m F) H p := by
  have hφ : fixedRowsSlotFactor q (fun _ ↦ 1) (fun _ ↦ 1) 0 0 = q := by
    funext x
    simp [fixedRowsSlotFactor, fixedRowsSlotPower]
  funext z ξ
  unfold fixedRowsAmplitude assembleAmp assembleFourier
  refine congrArg (fun f : Space → ℂ ↦ 𝓕 f z) (funext fun y ↦ ?_)
  have hd : ‖H • ξ‖⁻¹ • (H • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg hH.le, smul_smul, mul_inv, mul_assoc, mul_comm ‖ξ‖⁻¹ H,
      ← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
  unfold fixedRowsSlotTwist
  rw [fixedRowsTest_twist, hφ, h ξ y]
  change _ = (((fixedRowsRoot κ (fun y ↦ b (p, y)) (‖H • ξ‖⁻¹ • (H • ξ)) y)⁻¹ ^ m *
    F ((H, p, H • ξ), y) : ℝ) : ℂ)
  rw [hd, mul_comm, Complex.ofReal_mul]

end Ratio

section Forms

variable {G : PS × Space → ℝ} {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient} {u w : ST → ℂ}

/-- The pairing on a slice is an inner product with the operator of the test. -/
theorem form_eq_inner (hG : AssembleSmooth G) (hu : MeasureTransportField u) (hw : MeasureTransportField w)
    (t : ℝ) : measureTransportForm G H θ u w t =
      inner ℂ (rowsSlice w t) (fixedRowsOperator (assembleAmp G (H t) (θ t)) (rowsSlice u t)) := by
  obtain ⟨C, -, h⟩ := exists_assembleAmp_le hG
  have hq := h (H t) (θ t)
  have hop : fixedRowsOperator (assembleAmp G (H t) (θ t)) (rowsSlice u t) =ᵐ[volume]
      weylFourierOp volume (assembleAmp G (H t) (θ t)) fun ξ ↦ u (t, ξ) := by
    refine (fixedRowsOperator_ae hq _).trans (.of_forall fun x ↦ integral_congr_ae ?_)
    have h := ((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (rowsSlice_ae (hu.slice t))
    filter_upwards [h] with z hz
    rw [hz]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hop, rowsSlice_ae (hw.slice t)] with x h₁ h₂
  rw [h₁, h₂]
  exact (RCLike.inner_apply _ _).symm

/-- The operators of tests are symmetric on the slices. -/
theorem inner_operator_symm (hG : AssembleSmooth G) (hu : MeasureTransportField u)
    (hw : MeasureTransportField w) (t : ℝ) :
    inner ℂ (rowsSlice w t) (fixedRowsOperator (assembleAmp G (H t) (θ t)) (rowsSlice u t)) =
      inner ℂ (fixedRowsOperator (assembleAmp G (H t) (θ t)) (rowsSlice w t)) (rowsSlice u t) := by
  rw [← form_eq_inner hG hu hw t, ← inner_conj_symm, ← form_eq_inner hG hw hu t, form_symm hG hu hw t,
    Complex.conj_conj]

/-- Lemma 8.10: on a slice, the pairings of a basic pair `(w₀, w₁)` against those of a pair `(u₀,
u₁)`, if the operators of three tests transfer one pair into the other up to `e`. -/
theorem form_transfer {G₀ G₁ G₂ : PS × Space → ℝ} (h₀ : AssembleSmooth G₀) (h₁ : AssembleSmooth G₁)
    (h₂ : AssembleSmooth G₂) {w₀ w₁ u₀ u₁ : ST → ℂ} (hw₀ : MeasureTransportField w₀)
    (hw₁ : MeasureTransportField w₁) (hu₀ : MeasureTransportField u₀) (hu₁ : MeasureTransportField u₁)
    {t e : ℝ}
    (e₁ : ‖fixedRowsOperator (assembleAmp G₁ (H t) (θ t)) (rowsSlice u₀ t) -
      fixedRowsOperator (assembleAmp G₀ (H t) (θ t)) (rowsSlice w₀ t)‖ ≤ e)
    (e₂ : ‖fixedRowsOperator (assembleAmp G₂ (H t) (θ t)) (rowsSlice u₀ t) -
      fixedRowsOperator (assembleAmp G₁ (H t) (θ t)) (rowsSlice w₀ t)‖ ≤ e)
    (e₃ : ‖fixedRowsOperator (assembleAmp G₁ (H t) (θ t)) (rowsSlice u₁ t) -
      fixedRowsOperator (assembleAmp G₁ (H t) (θ t)) (rowsSlice w₁ t)‖ ≤ e) :
    ‖measureTransportForm G₀ H θ w₀ w₀ t - measureTransportForm G₂ H θ u₀ u₀ t‖ ≤
        e * (‖rowsSlice w₀ t‖ + ‖rowsSlice u₀ t‖) ∧
      ‖measureTransportForm G₀ H θ w₀ w₁ t - measureTransportForm G₁ H θ u₀ u₁ t‖ ≤
        e * (‖rowsSlice w₁ t‖ + ‖rowsSlice u₀ t‖) := by
  let T (G : PS × Space → ℝ) : L² →L[ℂ] L² := fixedRowsOperator (assembleAmp G (H t) (θ t))
  have key {a x y d f g : L²} (hx : ‖y - x‖ ≤ e) (hd : ‖f - d‖ ≤ e) :
      ‖inner ℂ a x - inner ℂ a y + (inner ℂ d g - inner ℂ f g)‖ ≤ e * (‖a‖ + ‖g‖) := by
    rw [← inner_sub_right, ← inner_sub_left]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) a (x - y)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev x y).trans_le hx) (norm_nonneg a))
    have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (d - f) g).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev d f).trans_le hd) (norm_nonneg g))
    linarith only [h₁, h₂]
  constructor
  · have h := key (a := rowsSlice w₀ t) (g := rowsSlice u₀ t) e₁ e₂
    rw [form_eq_inner h₀ hw₀ hw₀, form_eq_inner h₂ hu₀ hu₀, inner_operator_symm h₂ hu₀ hu₀]
    rw [inner_operator_symm h₁ hu₀ hw₀] at h
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    ring
  · have h := key (a := rowsSlice w₁ t) (g := rowsSlice u₀ t) e₁ e₃
    rw [form_eq_inner h₀ hw₀ hw₁, form_eq_inner h₁ hu₀ hu₁, inner_operator_symm h₁ hu₀ hu₁]
    rw [inner_operator_symm h₁ hu₀ hw₁] at h
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    ring

/-- The time integral of a quantity bounded on the slices by a small error times the norms of two fields. -/
theorem integral_form_le_of_slices {φ : ℝ → ℂ} {e : ℝ → ℝ} (he : MemLp e 2 volume) {s₀ K : ℝ} (hs₀ : 0 < s₀)
    (hes₀ : lpNorm e 2 volume ≤ s₀) (hu : MeasureTransportField u) (hw : MeasureTransportField w)
    (huK : lpNorm u 2 MST ≤ K) (hwK : lpNorm w 2 MST ≤ K)
    (h : ∀ t, ‖φ t‖ ≤ e t * (‖rowsSlice u t‖ + ‖rowsSlice w t‖)) :
    ∫ t, ‖φ t‖ ≤ s₀ * (1 + 2 * K ^ 2) := by
  have hK : 0 ≤ K := lpNorm_nonneg.trans huK
  have hn (f : ST → ℂ) (t : ℝ) : ‖rowsSlice f t‖ = lpNorm (fun x ↦ f (t, x)) 2 volume := norm_rowsSlice_eq f t
  obtain ⟨iu, nu⟩ := hu.integrable_sq
  obtain ⟨iw, nw⟩ := hw.integrable_sq
  simp only [← hn] at iu iw nu nw
  have ie : Integrable fun t ↦ e t ^ 2 := he.integrable_sq
  have ne : ∫ t, e t ^ 2 ≤ s₀ ^ 2 := by
    have h₁ := lpNorm_two_sq_eq_integral he.aestronglyMeasurable
    simp only [Real.norm_eq_abs, sq_abs] at h₁
    rw [← h₁]
    exact pow_le_pow_left₀ lpNorm_nonneg hes₀ 2
  let g (t : ℝ) : ℝ := s₀⁻¹ * e t ^ 2 + s₀ * (‖rowsSlice u t‖ ^ 2 + ‖rowsSlice w t‖ ^ 2)
  have ig : Integrable g := (ie.const_mul _).add ((iu.add iw).const_mul _)
  have hle (t : ℝ) : ‖φ t‖ ≤ g t := by
    refine (h t).trans ?_
    let a := ‖rowsSlice u t‖
    let b := ‖rowsSlice w t‖
    have h₁ : e t * (a + b) ≤ (s₀⁻¹ * e t ^ 2 + s₀ * (a + b) ^ 2) / 2 := by
      have h₂ : 0 ≤ s₀⁻¹ * (e t - s₀ * (a + b)) ^ 2 := by positivity
      have h₃ : s₀⁻¹ * (e t - s₀ * (a + b)) ^ 2 =
          s₀⁻¹ * e t ^ 2 + s₀ * (a + b) ^ 2 - 2 * (e t * (a + b)) := by
        field_simp
        ring
      linarith only [h₂, h₃]
    have h₄ : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hs₀.le
    have h₆ : 0 ≤ s₀⁻¹ * e t ^ 2 := by positivity
    change e t * (a + b) ≤ s₀⁻¹ * e t ^ 2 + s₀ * (a ^ 2 + b ^ 2)
    linarith only [h₁, h₅, h₆]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ig (.of_forall hle)).trans ?_
  have e₀ : ∫ t, g t = s₀⁻¹ * (∫ t, e t ^ 2) + s₀ * (lpNorm u 2 MST ^ 2 + lpNorm w 2 MST ^ 2) := by
    refine (integral_add (ie.const_mul s₀⁻¹) ((iu.add iw).const_mul s₀)).trans ?_
    rw [integral_const_mul, integral_const_mul]
    refine congrArg (fun a ↦ s₀⁻¹ * (∫ t, e t ^ 2) + s₀ * a) ?_
    refine (integral_add iu iw).trans ?_
    rw [nu, nw]
  rw [e₀]
  have h₁ : s₀⁻¹ * (∫ t, e t ^ 2) ≤ s₀ := by
    rw [inv_mul_le_iff₀ hs₀, ← sq]
    exact ne
  have h₂ := pow_le_pow_left₀ lpNorm_nonneg huK 2
  have h₃ := pow_le_pow_left₀ lpNorm_nonneg hwK 2
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hs₀.le
  linarith only [h₁, h₄]

end Forms

end NLW
