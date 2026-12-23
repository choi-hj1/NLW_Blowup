module

public import NLW.Acoustic.VanishCloseFixedRowsCommutator
public import NLW.Acoustic.VanishCloseFixedRowsCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of two shift operators with weights

Lemma B.5 and (B.19). A product of two operators on a time slice is an integral over two shifts,
with an amplitude evaluated at the midpoint. The weight `1 + (H ⟨ξ⟩)⁻¹` compares the displacement
`H⁻¹ w` with its gradient, and the velocity with its saturated part. At frequencies comparable to `1
/ H` it costs one power of the shift.

* `AssemblePairAmp`: amplitudes of two shifts, with `weylPairIntegral` linear in them.
* `AssemblePairAmp.weighted_le`: the weighted estimate.
* `weylFourierOp_pair_left`, `weylFourierOp_pair_right`: products with a multiplication operator.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NLW

local notation "J" => japaneseBracket

/-- The amplitudes of two shifts with fourth order decay in both. -/
structure AssemblePairAmp (c : ℝ) (a : Space × Space → Space → ℂ) : Prop where
  measurable : Measurable (uncurry a)
  norm_le : ∀ s ξ, ‖a s ξ‖ ≤ c * ((J s.1 ^ (4 : ℕ))⁻¹ * (J s.2 ^ (4 : ℕ))⁻¹)

/-- The weight `1 + (H ⟨x⟩)⁻¹`. -/
@[expose] def assembleWeight (H : ℝ) (x : Space) : ℝ := 1 + (H * J x)⁻¹

theorem one_le_assembleWeight {H : ℝ} (hH : 0 < H) (x : Space) : 1 ≤ assembleWeight H x :=
  le_add_of_nonneg_right (inv_nonneg.mpr (mul_pos hH (japaneseBracket_pos x)).le)

theorem measurable_assembleWeight (H : ℝ) : Measurable (assembleWeight H) :=
  measurable_const.add (measurable_fixedRows_japaneseBracket.const_mul H).inv

theorem assemble_bracket_add_le (x y : Space) : J (x + y) ≤ 2 * J x * J y := by
  have h := japaneseBracket_add_le x y
  have h₁ := norm_le_japaneseBracket y
  have hx := one_le_japaneseBracket x
  have hy := one_le_japaneseBracket y
  nlinarith only [h, h₁, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy), hx, hy]

/-- Near a frequency `ξ` with `H ‖ξ‖ ≥ c` the weight is bounded by the bracket of the distance. -/
theorem assembleWeight_le {H c : ℝ} (hH : 0 < H) (hc : 0 < c) {ξ : Space} (hξ : c ≤ H * ‖ξ‖)
    (v : Space) : assembleWeight H (ξ + v) ≤ (1 + 2 / c) * J v := by
  have hv := one_le_japaneseBracket v
  have hx := japaneseBracket_pos (ξ + v)
  have h₁ : c ≤ 2 * (H * J (ξ + v)) * J v := by
    have h := assemble_bracket_add_le (ξ + v) (-v)
    rw [add_neg_cancel_right, japaneseBracket_neg] at h
    calc c ≤ H * ‖ξ‖ := hξ
      _ ≤ H * (2 * J (ξ + v) * J v) :=
        mul_le_mul_of_nonneg_left ((norm_le_japaneseBracket ξ).trans h) hH.le
      _ = _ := by ring
  have h₂ : (H * J (ξ + v))⁻¹ ≤ 2 / c * J v := by
    rw [inv_le_iff_one_le_mul₀' (mul_pos hH hx), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hc,
      one_mul]
    calc c ≤ 2 * (H * J (ξ + v)) * J v := h₁
      _ = _ := by ring
  rw [assembleWeight, add_mul, one_mul]
  exact add_le_add hv h₂

namespace AssemblePairAmp

variable {a b : Space × Space → Space → ℂ} {c d : ℝ}

theorem nonneg (h : AssemblePairAmp c a) : 0 ≤ c := by
  have h₁ := (norm_nonneg _).trans (h.norm_le (0, 0) 0)
  exact nonneg_of_mul_nonneg_left h₁ (mul_pos (inv_pos.mpr (pow_pos (japaneseBracket_pos _) 4))
    (inv_pos.mpr (pow_pos (japaneseBracket_pos _) 4)))

theorem mono (h : AssemblePairAmp c a) (hcd : c ≤ d) : AssemblePairAmp d a :=
  ⟨h.measurable, fun s ξ ↦ (h.norm_le s ξ).trans (mul_le_mul_of_nonneg_right hcd
    (mul_nonneg (fixedRows_inv_nonneg _ 4) (fixedRows_inv_nonneg _ 4)))⟩

theorem add (h : AssemblePairAmp c a) (h' : AssemblePairAmp d b) :
    AssemblePairAmp (c + d) fun s ξ ↦ a s ξ + b s ξ :=
  ⟨h.measurable.add h'.measurable, fun s ξ ↦ (norm_add_le _ _).trans
    ((add_le_add (h.norm_le s ξ) (h'.norm_le s ξ)).trans_eq (add_mul _ _ _).symm)⟩

theorem sub (h : AssemblePairAmp c a) (h' : AssemblePairAmp d b) :
    AssemblePairAmp (c + d) fun s ξ ↦ a s ξ - b s ξ :=
  ⟨h.measurable.sub h'.measurable, fun s ξ ↦ (norm_sub_le _ _).trans
    ((add_le_add (h.norm_le s ξ) (h'.norm_le s ξ)).trans_eq (add_mul _ _ _).symm)⟩

/-- The integrand is integrable for bounded inputs. -/
theorem integrable (h : AssemblePairAmp c a) {ψ : Space → ℂ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) : Integrable (fun s : Space × Space ↦
      a s (x - (1 / 2 : ℝ) • (s.1 + s.2)) * ψ (x - (s.1 + s.2)))
        ((volume : Measure Space).prod volume) := by
  have hbase : Integrable (fun s : Space × Space ↦
      c * ((J s.1 ^ (4 : ℕ))⁻¹ * (J s.2 ^ (4 : ℕ))⁻¹) * B) ((volume : Measure Space).prod volume) :=
    ((integrable_fixedRows_weight.mul_prod integrable_fixedRows_weight).const_mul c).mul_const B
  have hm₁ : Measurable fun s : Space × Space ↦ (s, x - (1 / 2 : ℝ) • (s.1 + s.2)) := by fun_prop
  have hm₂ : Measurable fun s : Space × Space ↦ x - (s.1 + s.2) := by fun_prop
  refine hbase.mono' ((h.measurable.comp hm₁).mul (hψ.comp hm₂)).aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (h.norm_le _ _) (hB _) (norm_nonneg _) (mul_nonneg h.nonneg
    (mul_nonneg (fixedRows_inv_nonneg _ 4) (fixedRows_inv_nonneg _ 4)))

theorem pair_add (h : AssemblePairAmp c a) (h' : AssemblePairAmp d b) {ψ : Space → ℂ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    weylPairIntegral volume volume (fun s ξ ↦ a s ξ + b s ξ) ψ x =
      weylPairIntegral volume volume a ψ x + weylPairIntegral volume volume b ψ x := by
  unfold weylPairIntegral
  rw [← integral_add (h.integrable hψ hB x) (h'.integrable hψ hB x)]
  exact integral_congr_ae (.of_forall fun s ↦ add_mul _ _ _)

theorem pair_sub (h : AssemblePairAmp c a) (h' : AssemblePairAmp d b) {ψ : Space → ℂ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    weylPairIntegral volume volume (fun s ξ ↦ a s ξ - b s ξ) ψ x =
      weylPairIntegral volume volume a ψ x - weylPairIntegral volume volume b ψ x := by
  unfold weylPairIntegral
  rw [← integral_sub (h.integrable hψ hB x) (h'.integrable hψ hB x)]
  exact integral_congr_ae (.of_forall fun s ↦ sub_mul _ _ _)

/-- The weighted estimate for a product of two shifts: the input and the output carry the weight. -/
theorem weighted_le (h : AssemblePairAmp c a) {H k : ℝ} (hH : 0 < H) (hk : 0 ≤ k)
    (hw : ∀ s x, assembleWeight H x * ‖a s (x - (1 / 2 : ℝ) • (s.1 + s.2))‖ *
      assembleWeight H (x - (s.1 + s.2)) ≤ k * ((J s.1 ^ (4 : ℕ))⁻¹ * (J s.2 ^ (4 : ℕ))⁻¹))
    {ψ f : Space → ℂ} (hψ : Measurable ψ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B)
    (hB' : ∀ x, ‖f x‖ ≤ B) (hψf : ∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) {e : ℝ}
    (hfe : FixedRowsLe f e) :
    FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * weylPairIntegral volume volume a ψ x)
      (fixedRowsMass * k * (fixedRowsMass * e)) := by
  let K (x z w : Space) : ℂ := (assembleWeight H x : ℂ) *
    (a (z, w) (x - (1 / 2 : ℝ) • (z + w)) * ψ (x - (z + w)))
  have hK : Measurable fun y : (Space × Space) × Space ↦ K y.1.1 y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Space × Space) × Space ↦
      ((y.1.2, y.2), y.1.1 - (1 / 2 : ℝ) • (y.1.2 + y.2)) := by fun_prop
    have h₂ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - (y.1.2 + y.2) := by fun_prop
    have h₃ : Measurable fun y : (Space × Space) × Space ↦ (assembleWeight H y.1.1 : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_assembleWeight H).comp
        (measurable_fst.comp measurable_fst))
    exact h₃.mul ((h.measurable.comp h₁).mul (hψ.comp h₂))
  refine (fixedRows_double_kernel hK hf hB' hfe hk fun x z w ↦ ?_).congr (.of_forall fun x ↦ ?_)
  · have hw₁ : 0 ≤ assembleWeight H x := zero_le_one.trans (one_le_assembleWeight hH x)
    simp only [K]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₁]
    calc _ ≤ assembleWeight H x * (‖a (z, w) (x - (1 / 2 : ℝ) • (z + w))‖ *
          (assembleWeight H (x - (z + w)) * ‖f (x - (z + w))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψf _) (norm_nonneg _)) hw₁
      _ = (assembleWeight H x * ‖a (z, w) (x - (1 / 2 : ℝ) • (z + w))‖ *
          assembleWeight H (x - (z + w))) * ‖f (x - (z + w))‖ := by ring
      _ ≤ k * ((J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹) * ‖f (x - (z + w))‖ :=
        mul_le_mul_of_nonneg_right (hw (z, w) x) (norm_nonneg _)
      _ = _ := by rw [sub_sub]; ring
  · have hi := (h.integrable hψ hB x).const_mul (assembleWeight H x : ℂ)
    dsimp only [weylPairIntegral]
    rw [← integral_const_mul, integral_prod _ hi]

end AssemblePairAmp

variable {q : Space → Space → ℂ} {p : Space → ℂ} {C D : ℝ}

private theorem inv_eight_le (z : Space) : (J z ^ (8 : ℕ))⁻¹ ≤ (J z ^ (4 : ℕ))⁻¹ := by
  simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)

/-- The amplitude of a product with a multiplication operator, with an affine midpoint. -/
theorem assemblePairAmp_mul (hq : FixedRowsAmp C q) (hp : FixedRowsAmp D fun z _ ↦ p z) (t : ℝ) :
    AssemblePairAmp (C * D) fun s ξ ↦ q s.1 (ξ + t • s.2) * p s.2 := by
  have hpm : Measurable p := hp.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  refine ⟨?_, fun s ξ ↦ ?_⟩
  · have h₁ : Measurable fun y : (Space × Space) × Space ↦ (y.1.1, y.2 + t • y.1.2) := by fun_prop
    exact (hq.measurable.comp h₁).mul (hpm.comp (measurable_snd.comp measurable_fst))
  · rw [norm_mul]
    calc _ ≤ C * (J s.1 ^ (8 : ℕ))⁻¹ * (D * (J s.2 ^ (8 : ℕ))⁻¹) :=
        mul_le_mul (hq.norm_le _ _) (hp.norm_le s.2 0) (norm_nonneg _)
          (mul_nonneg hq.nonneg (fixedRows_inv_nonneg _ 8))
      _ = C * D * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (8 : ℕ))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (inv_eight_le _) (inv_eight_le _)
        (fixedRows_inv_nonneg _ 8) (fixedRows_inv_nonneg _ 4)) (mul_nonneg hq.nonneg hp.nonneg)

/-- A symbol applied after a multiplication operator. -/
theorem weylFourierOp_pair_left (hq : FixedRowsAmp C q) (hp : FixedRowsAmp D fun z _ ↦ p z)
    {ψ : Space → ℂ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z) ψ) x =
      weylPairIntegral volume volume (fun s ξ ↦ q s.1 (ξ + (1 / 2 : ℝ) • s.2) * p s.2) ψ x := by
  have hi := (assemblePairAmp_mul hq hp (1 / 2)).integrable hψ hB x
  unfold weylPairIntegral
  rw [integral_prod _ hi]
  unfold weylFourierOp
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have e₁ : x - (1 / 2 : ℝ) • (z + w) + (1 / 2 : ℝ) • w = x - (1 / 2 : ℝ) • z := by module
  dsimp only
  rw [e₁, sub_sub, mul_assoc]

/-- A multiplication operator applied after a symbol. -/
theorem weylFourierOp_pair_right (hq : FixedRowsAmp C q) (hp : FixedRowsAmp D fun z _ ↦ p z)
    {ψ : Space → ℂ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    weylFourierOp volume (fun z _ ↦ p z) (weylFourierOp volume q ψ) x =
      weylPairIntegral volume volume (fun s ξ ↦ q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) * p s.2) ψ x := by
  have hi := (assemblePairAmp_mul hq hp (-(1 / 2))).integrable hψ hB x
  unfold weylPairIntegral
  rw [integral_prod_symm _ hi]
  unfold weylFourierOp
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have e₁ : x - (1 / 2 : ℝ) • (z + w) + (-(1 / 2) : ℝ) • w = x - w - (1 / 2 : ℝ) • z := by module
  have e₂ : x - (z + w) = x - w - z := by module
  dsimp only
  rw [e₁, e₂]
  ring

end NLW
