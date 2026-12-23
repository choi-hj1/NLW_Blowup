module

public import NLW.Radial.SmallProductLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product estimate in the weighted norms on the outer interval

Proposition 5.8, (5.43). A coefficient with uniformly local `H^m` norm at most `η`, `m ≥ 10`,
satisfies the product estimate of order `m` for the weighted `L²` norms on two nested radial
intervals, for `S ≥ 4` and weights comparable at physical distance one. The larger interval extends
the smaller one by at least one unit to the left and need not extend it to the right.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The weighted seminorm on the radial interval `[a, b]` for the transverse
measure of the sphere of radius `S` and the weight `ρ`. -/
@[expose] noncomputable def smallSeminorm (S a b : ℝ) {ρ : Cell → ℝ} (hρ : Continuous ρ) :
    Seminorm ℝ Smooth :=
  joinedWeightedSeminorm (joinedOuterMeasure_memLp (a := a) (b := b) isCompact_smallCellSet
    (ae_smallCellMeasure S) (hρ.comp continuous_snd))

variable {S : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)

theorem smallSeminorm_le_iff {a b V : ℝ} (hV : 0 ≤ V) (f : Smooth) :
    smallSeminorm S a b hρ f ≤ V ↔ ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) *
      ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤
        ENNReal.ofReal V ^ (2 : ℝ) := by
  rw [smallSeminorm, joinedWeightedSeminorm_le_iff _ hV,
    lintegral_joinedOuterMeasure a b (hρ.comp continuous_snd).measurable (measurable_smooth_sq f)]
  rfl

theorem smallSeminorm_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (f : Smooth) :
    smallSeminorm S a b hρ f ≤ smallSeminorm S a' b' hρ f :=
  joinedWeightedSeminorm_mono _ _ (joinedOuterMeasure_mono ha hb) f

private theorem ae_cell : ∀ᵐ z : Outer ∂(volume : Measure ℝ).prod (smallCellMeasure S),
    z.2 ∈ smallCellSet :=
  Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure S)

/-- The product of a coefficient with five spare orders and a field. -/
private theorem coefficient_case {η C : ℝ} {m : ℕ} {e : Smooth} (hS : 4 ≤ S) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (hC₁ : 7116521984 ≤ C ^ 2) (he : SmallLocalBound S m η e) {a b : ℝ} {i : ℕ}
    {l : List Letters} (hi : i + l.length + 5 ≤ m) (u : Smooth) :
    smallSeminorm S a b hρ (derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) l e) * u) ≤ C * η * smallSeminorm S a b hρ u := by
  refine joinedWeightedSeminorm_mul_le _ _ u ?_
  filter_upwards [joinedOuterMeasure_ae_mem (a := a) (b := b) (w := fun z => ρ z.2)
    (ae_smallCellMeasure S)] with z hz
  have h := he.enorm_sq_le hS hi hz.2
  have h₁ : ENNReal.ofReal (C * η) ^ (2 : ℝ) = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal η ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two]
  have h₂ : (7116521984 : ℝ≥0∞) ≤ ENNReal.ofReal (C ^ 2) := by
    rw [show (7116521984 : ℝ≥0∞) = ENNReal.ofReal 7116521984 by norm_num]
    exact ENNReal.ofReal_le_ofReal hC₁
  have h₃ := h.trans ((mul_le_mul_left h₂ _).trans h₁.ge)
  rw [ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs] at h₃
  exact h₃

/-- The product when at most four derivatives fall on the field. -/
private theorem field_case {η C c V : ℝ} {m : ℕ} {e v : Smooth} (hS : 4 ≤ S) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hC₁ : 7116521984 * c ≤ C ^ 2) (hV : 0 ≤ V)
    (hρ₁ : SmallWeightBound S c ρ) (he : SmallLocalBound S m η e) {a b a' b' : ℝ} (ha : a' ≤ a - 1)
    (hb : b ≤ b') (hv : ∀ k l, k + l.length ≤ 9 → smallSeminorm S a' b' hρ
      (derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) l v)) ≤ V)
    {i k : ℕ} {l n : List Letters} (hi : i + l.length ≤ m) (hk : k + n.length ≤ 4) :
    smallSeminorm S a b hρ (derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) l e) * derivationPower joinedSmoothRadial k
        (derivationWord (joinedSmoothLetter S) n v)) ≤ C * (η * V) := by
  set E := derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) l e) with hE
  set G := derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) n v) with hG
  set μ := (volume : Measure ℝ).prod (smallCellMeasure S) with hμ
  have hWm : Measurable fun z : Outer => ENNReal.ofReal (ρ z.2) :=
    (hρ.comp continuous_snd).measurable.ennreal_ofReal
  have hbase := setLIntegral_mul_le_of_local (μ := μ) (measurableSet_smallBoxRelation S)
    (S₁ := Icc a b ×ˢ univ) (S₂ := Icc a' b' ×ˢ univ) (measurableSet_Icc.prod .univ)
    (measurableSet_Icc.prod .univ) (measurable_smooth_sq E) (measurable_smallDensity S G) hWm
    (g := fun z => ‖(G : Outer → ℝ) z‖ₑ ^ (2 : ℝ)) (C := 4556032) (c := ENNReal.ofReal c)
    (H := ENNReal.ofReal η ^ (2 : ℝ))
    (ae_cell.mono fun z hz _ => enorm_sq_le_smallBox hS G hz)
    (Filter.Eventually.of_forall fun z hz y hy =>
      ⟨⟨by linarith [hy.1.1, hz.1.1], hy.1.2.trans (hz.1.2.trans hb)⟩, mem_univ _⟩)
    (ae_cell.mono fun z hz _ => ae_cell.mono fun y hy hzy => by
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hρ₁ _ hz _ hy hzy.2))
    (ae_cell.mono fun y hy _ => by
      refine (lintegral_mono_set fun z hz => ?_).trans (he i l hi y.1 y.2.2 hy.2)
      refine ⟨⟨hz.1.2, by linarith [hz.1.1]⟩, ?_⟩
      have h : S * Real.arccos ⟪y.2.2, z.2.2⟫_ℝ < 1 := hz.2
      rwa [real_inner_comm] at h)
  -- the field on the larger interval
  have hfield : ∫⁻ z in Icc a' b' ×ˢ univ, ENNReal.ofReal (ρ z.2) * smallDensity S G z ∂μ ≤
      1562 * ENNReal.ofReal V ^ (2 : ℝ) := by
    rw [← lintegral_joinedOuterMeasure a' b' (w := fun z => ρ z.2)
      (hρ.comp continuous_snd).measurable (measurable_smallDensity S G)]
    refine lintegral_smallDensity_le S (n := 4) (fun k l hk => ?_) hk
    exact (joinedWeightedSeminorm_le_iff _ hV _).1 (hv k l hk)
  rw [smallSeminorm_le_iff hρ (by positivity)]
  have hprod : ∀ z : Outer, ‖((E * G : Smooth) : Outer → ℝ) z‖ₑ ^ (2 : ℝ) =
      ‖(E : Outer → ℝ) z‖ₑ ^ (2 : ℝ) * ‖(G : Outer → ℝ) z‖ₑ ^ (2 : ℝ) := fun z => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← eNorm_mul]
    rfl
  simp only [hprod]
  refine (hbase.trans (mul_le_mul_right hfield _)).trans ?_
  have h₁ : (4556032 : ℝ≥0∞) * ENNReal.ofReal c * 1562 ≤ ENNReal.ofReal C ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hC₁)
    rw [ENNReal.ofReal_mul (by norm_num), mul_right_comm]
    norm_num
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hη, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc
    _ = (4556032 * ENNReal.ofReal c * 1562) *
        (ENNReal.ofReal η ^ (2 : ℝ) * ENNReal.ofReal V ^ (2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_left h₁ _

/-- Proposition 5.8, (5.43): a coefficient with uniformly local `H^m` norm at most `η`, `m ≥ 10`,
satisfies it with the bound `C η` for the weighted norms on the intervals `[a, b]` and `[a', b']`
with `a' ≤ a - 1` and `b ≤ b'`, for `S ≥ 4`. The constant `C` depends only on the constant `c` of
the comparison of the weight at unit physical distance. -/
theorem SmallLocalBound.productCoefficient {η C c : ℝ} {m : ℕ} {e : Smooth} (hm : 10 ≤ m)
    (hS : 4 ≤ S) (hη : 0 ≤ η) (hC : 0 ≤ C) (hc : 1 ≤ c) (hC₁ : 7116521984 * c ≤ C ^ 2)
    (hρ₁ : SmallWeightBound S c ρ) (he : SmallLocalBound S m η e) {a b a' b' : ℝ} (ha : a' ≤ a - 1)
    (hb : b ≤ b') {d : JoinedOuterCalculus Letters Smooth} (hdx : d.dx = joinedSmoothRadial)
    (hY : d.Y = joinedSmoothLetter S) :
    d.ProductCoefficient (smallSeminorm S a b hρ) (smallSeminorm S a' b' hρ) m (C * η) e := by
  have hC₂ : 7116521984 ≤ C ^ 2 := le_trans (by linarith) hC₁
  have hmono := smallSeminorm_mono (S := S) hρ (show a' ≤ a by linarith) hb
  refine ⟨fun u => ?_, fun v V hv i l k n h₁ h₂ => ?_⟩
  · have h := coefficient_case hρ (a := a) (b := b) (i := 0) (l := []) hS hη hC hC₂ he
      (by simp only [List.length_nil]; omega) u
    exact h.trans (mul_le_mul_of_nonneg_left (hmono u) (by positivity))
  · simp only [JoinedOuterCalculus.D, JoinedOuterCalculus.W, hdx, hY] at hv ⊢
    have hV : 0 ≤ V := (apply_nonneg _ _).trans (hv 0 [] (by simp only [List.length_nil]; omega))
    by_cases hi : i + l.length + 5 ≤ m
    · exact (coefficient_case hρ hS hη hC hC₂ he hi _).trans
        (mul_le_mul_of_nonneg_left ((hmono _).trans (hv k n (by omega))) (by positivity))
    · rw [mul_assoc]
      exact field_case hρ hS hη hC (zero_le_one.trans hc) hC₁ hV hρ₁ he ha hb
        (fun k l hk => hv k l (by omega)) (by omega) (by omega)

end NLW
