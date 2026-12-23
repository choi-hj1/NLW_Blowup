module

public import NLW.Acoustic.VanishCloseLowActualPosition
public import NLW.Acoustic.VanishCloseLowPreRadian
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.VanishCloseLowActualSystem
import NLW.Acoustic.VanishCloseLowActualCoordinate
import NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The position component and the bracket of the displacement

Section 8.8, Lemma 8.11, and Section 8.11. The position component `Op(λ) w` (`λ` is `λ_b` in the
paper) of the low system and the first field `⟨ξ⟩ ŵ` of the basic extraction differ by the symbol `λ
/ ⟨ξ⟩` of order zero. Up to the size `ε` of the displacement, a quadratic form of the position
component is the quadratic form of the field `⟨ξ⟩ ŵ` with the symbol multiplied by `(λ / ⟨ξ⟩)²`.

* `vanishCloseLowActualBracket`: the field `⟨ξ⟩ ŵ` in angular frequencies.
* `vanishCloseLowActualRatio`: the symbol `λ / ⟨ξ⟩`.
* `exists_lowActual_position_bounds`: the bounds of the position component.
* `exists_lowActual_position_ratio_le`: the comparison of the quadratic forms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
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

/-- The field `⟨ξ⟩ ŵ` of a displacement, in angular frequencies. -/
@[expose] def vanishCloseLowActualBracket (w : CT → ℂ) (x : FT) : ℂ := (J x.2 : ℂ) * 𝓟 w x

/-- The symbol `λ / ⟨ξ⟩`. -/
@[expose] def vanishCloseLowActualRatio (A : ℝ → Space → Mat) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualLength A t y ξ * (((J ξ)⁻¹ : ℝ) : ℂ)

/-- In the ordinary Fourier variable the bracket is the first field of the basic pair. -/
theorem vanishCloseLowTwoPi_bracket (w : CT → ℂ) :
    vanishCloseLowTwoPi (vanishCloseLowActualBracket w) = rowsBracketField w := by
  funext x
  have h₁ : vanishCloseLowTwoPi (vanishCloseLowActualBracket w) x =
      (J (adjointAngularFrequency x.2) : ℂ) * vanishCloseLowTwoPi (𝓟 w) x :=
    (mul_smul_comm _ _ _).symm
  rw [h₁, vanishCloseLowTwoPi_profile, rowsBracketField, Complex.real_smul]
  exact congrArg (fun a : ℝ ↦ (a : ℂ) * _) (japaneseBracket_adjointAngularFrequency x.2)

variable {K : Set Space} {y₀ : Space} {κ D M : ℝ}

/-- The bracket field is bounded in `L²` by the bracket norm, and of size `ε` in the weight of order
minus one. -/
theorem lowActual_bracket_le {w : CT → ℂ} {N ε : ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hN : Le 1 (𝓟 w) N) (hε : Le 0 (𝓟 w) ε) :
    VanishCloseLowActualBounded (vanishCloseLowActualBracket w) ∧
      Le 0 (vanishCloseLowActualBracket w) N ∧ Le (-1) (vanishCloseLowActualBracket w) ε := by
  have hd := physicalCarrierAngularProfile_decay hw hc
  have hJ : Continuous fun ξ : Space ↦ J ξ := by
    unfold japaneseBracket
    fun_prop
  have hm : Measurable (vanishCloseLowActualBracket w) :=
    (Complex.measurable_ofReal.comp (hJ.measurable.comp measurable_snd)).mul hd.measurable
  have hn (x : FT) : ‖vanishCloseLowActualBracket w x‖ = J x.2 * ‖𝓟 w x‖ := by
    rw [vanishCloseLowActualBracket, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (japaneseBracket_pos _).le]
  refine ⟨⟨hm, fun t ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hd.bound t
    refine ⟨B, fun ξ ↦ (hn (t, ξ)).trans_le
      ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hB ξ))⟩
    exact le_self_pow₀ (one_le_japaneseBracket ξ) four_ne_zero
  · refine (hN.of_norm_le (r' := 0) hm zero_le_one fun x ↦ ?_).mono (one_mul N).le
    rw [hn, Real.rpow_zero, Real.rpow_one]
  · refine (hε.of_norm_le (r' := -1) hm zero_le_one fun x ↦ ?_).mono (one_mul ε).le
    rw [hn, Real.rpow_zero, one_mul, one_mul, Real.rpow_neg_one, ← mul_assoc,
      inv_mul_cancel₀ (japaneseBracket_pos _).ne', one_mul]

/-- The bracket and its inverse are symbols of order one and minus one. -/
theorem exists_lowActual_bracket_symbols (K : Set Space) (y₀ : Space) : ∃ C : ℝ, 0 ≤ C ∧
    VanishCloseLowActualSymbol K y₀ 1 C (fun _ _ ξ ↦ (J ξ : ℂ)) ∧
      VanishCloseLowActualSymbol K y₀ (-1) C fun _ _ ξ ↦ (((J ξ)⁻¹ : ℝ) : ℂ) := by
  have hfield : VanishCloseLowActualField K y₀ 1 fun _ _ ↦ ContinuousLinearMap.id ℝ Space := by
    refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one
  have hell (_ : ℝ) (_ v : Space) : (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, ContinuousLinearMap.id ℝ Space v⟫_ℝ := by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  have hroot (ξ : Space) : vanishCloseLowActualRoot (ContinuousLinearMap.id ℝ Space) ξ = J ξ := by
    rw [vanishCloseLowActualRoot, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      japaneseBracket]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowActual_root_symbol K y₀ 1 one_pos
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lowActual_inverse_root_symbol K y₀ 1 one_pos
  have h₁' := h₁ hfield hell
  have h₂' := h₂ hfield hell
  simp only [hroot] at h₁' h₂'
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, h₁'.mono (le_add_of_nonneg_right hC₂),
    h₂'.mono (le_add_of_nonneg_left hC₁)⟩

/-- The position component is bounded in `L²` by the bracket norm, and by the `L²` norm of the
displacement in the weight of order minus one. -/
theorem exists_lowActual_position_bounds (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {w : CT → ℂ} {N ε : ℝ},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      ContDiff ℝ ∞ w → HasCompactSupport w → Le 1 (𝓟 w) N → Le 0 (𝓟 w) ε →
      VanishCloseLowActualBounded (vanishCloseLowActualPosition y₀ A w) ∧
        Le 0 (vanishCloseLowActualPosition y₀ A w) (C * N) ∧
          Le (-1) (vanishCloseLowActualPosition y₀ A w) (C * ε) := by
  obtain ⟨M, hM, hl⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨C₁, hC₁, hop₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hop₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := -1) (r' := 0) hM
    (by norm_num) (by norm_num)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {A w N ε} hA hE hw hc hN hε ↦ ?_⟩
  have hl' : VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualLength A) := hl hA hE
  obtain ⟨_, _, hF⟩ := exists_lowActual_family hK hy₀ (j := 1) hM
  exact ⟨(physicalCarrierAngularProfile_decay hw hc).op (hF _ hl') (by norm_num),
    (hop₁ hl' hN).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hN.nonneg),
    (hop₂ hl' hε).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hε.nonneg)⟩

/-- Section 8.8, Lemma 8.11: the quadratic form of a symbol of order zero in the position component
of a displacement is the form of the symbol multiplied by `(λ / ⟨ξ⟩)²` in the field `⟨ξ⟩ ŵ`, up to
the product of the bracket norm and the `L²` norm of the displacement. -/
theorem exists_lowActual_position_ratio_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {w : CT → ℂ} {a : Sym} {N ε : ℝ},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      ContDiff ℝ ∞ w → HasCompactSupport w → Le 1 (𝓟 w) N → Le 0 (𝓟 w) ε →
      VanishCloseLowActualSymbol K y₀ 0 M a →
      ‖⟪Op y₀ a (vanishCloseLowActualPosition y₀ A w), vanishCloseLowActualPosition y₀ A w⟫ₗ -
        ⟪Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualRatio A t y ξ *
          conj (vanishCloseLowActualRatio A t y ξ)) (vanishCloseLowActualBracket w),
            vanishCloseLowActualBracket w⟫ₗ‖ ≤ C * (ε * N) := by
  obtain ⟨M₁, hM₁, hl⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₂, hM₂, hj, hj'⟩ := exists_lowActual_bracket_symbols K y₀
  let M' := M + M₁ + M₂ + 2 ^ 14 * (M₁ * M₂)
  have hM₃ : 0 ≤ 2 ^ 14 * (M₁ * M₂) := by positivity
  have hM' : 0 ≤ M' := by positivity
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := 0) hM' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
    (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hM'
    (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, hquad⟩ := exists_lowActual_quadratic_le hK hy₀ hM'
  refine ⟨C₂ * C₁ * C₃ + C₂ * C₂ * C₁ + C₄, by positivity,
    fun {A w a N ε} hA hE hw hc hN hε ha ↦ ?_⟩
  let u := 𝓟 w
  let z := vanishCloseLowActualBracket w
  let q := vanishCloseLowActualRatio A
  let x := vanishCloseLowActualPosition y₀ A w
  let y := Op y₀ q z
  have hl' : VanishCloseLowActualSymbol K y₀ 1 M' (vanishCloseLowActualLength A) :=
    (hl hA hE).mono (by dsimp only [M']; linarith only [hM, hM₂, hM₃])
  have hj₁ : VanishCloseLowActualSymbol K y₀ 1 M' fun _ _ ξ ↦ (J ξ : ℂ) :=
    hj.mono (by dsimp only [M']; linarith only [hM, hM₁, hM₃])
  have ha' : VanishCloseLowActualSymbol K y₀ 0 M' a :=
    ha.mono (by dsimp only [M']; linarith only [hM₁, hM₂, hM₃])
  have hq : VanishCloseLowActualSymbol K y₀ 0 M' q := by
    have h₁ := (hl hA hE).mul hj'
    rw [add_neg_cancel] at h₁
    exact h₁.mono (by dsimp only [M']; linarith only [hM, hM₁, hM₂])
  have hud : VanishCloseLowActualDecay u := physicalCarrierAngularProfile_decay hw hc
  obtain ⟨hzb, hz₀, hz₁⟩ := lowActual_bracket_le hw hc hN hε
  -- the position component is `Op(λ / ⟨ξ⟩)` of the bracket field up to a small error
  have hzO : Op y₀ (fun _ _ ξ ↦ (J ξ : ℂ)) u = z :=
    funext fun x ↦ vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ ξ ↦ (J ξ : ℂ)) u x
  have hprod : (fun t y ξ ↦ q t y ξ * (J ξ : ℂ)) = vanishCloseLowActualLength A := by
    funext t y ξ
    change _ * (((J ξ)⁻¹ : ℝ) : ℂ) * (J ξ : ℂ) = _
    rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (japaneseBracket_pos ξ).ne',
      Complex.ofReal_one, mul_one]
  have he : Le 0 (fun s ↦ y s - x s) (C₁ * ε) := by
    have h₁ := hcomp hq hj₁ hud hε
    rw [hzO] at h₁
    simp only [hprod] at h₁
    exact h₁
  have hx₀ : Le 0 x (C₃ * N) := hop' hl' hN
  have hy₀' : Le 0 y (C₂ * N) := hop hq hz₀
  have hxb : VanishCloseLowActualBounded x := by
    obtain ⟨_, _, hF⟩ := exists_lowActual_family hK hy₀ (j := 1) hl'.nonneg
    exact hud.op (hF _ hl') (by norm_num)
  have hyb : VanishCloseLowActualBounded y := hq.op_bounded hK hy₀ le_rfl hzb
  let e : FT → ℂ := fun s ↦ -1 * (y s - x s)
  have he' : Le 0 e (C₁ * ε) := by
    refine (congrArg (Le 0 · (C₁ * ε)) (funext fun s ↦ ?_)).mp he.neg
    exact (neg_one_mul _).symm
  have heb : VanishCloseLowActualBounded e := by
    refine (congrArg VanishCloseLowActualBounded (funext fun s ↦ ?_)).mp
      (hxb.add (hyb.smul (c := fun _ ↦ (-1 : ℂ)) measurable_const))
    change x s + -1 * y s = -1 * (y s - x s)
    ring
  have hxe : x = fun s ↦ e s + y s := funext fun s ↦ by
    change x s = -1 * (y s - x s) + y s
    ring
  have hOx : Op y₀ a x = fun s ↦ Op y₀ a e s + Op y₀ a y s := by
    funext s
    rw [← ha'.op_add hK hy₀ (by norm_num) heb hyb s, ← hxe]
  have hz' {v : FT → ℂ} {C : ℝ} (h : Le 0 v C) : Le (-0) v C := by rwa [neg_zero]
  have h₁ : ⟪Op y₀ a x, x⟫ₗ = ⟪Op y₀ a e, x⟫ₗ + (⟪Op y₀ a y, e⟫ₗ + ⟪Op y₀ a y, y⟫ₗ) := by
    have h₂ := vanishCloseLowActualInner_add_left (hop ha' he') (hop ha' hy₀') (hz' hx₀)
    have h₃ := vanishCloseLowActualInner_add_right (hop ha' hy₀') (hz' he') (hz' hy₀')
    rw [← hxe] at h₃
    rw [← h₃, ← h₂, ← hOx]
  have h₂ := norm_vanishCloseLowActualInner_le (hop ha' he') (hz' hx₀)
  have h₃ := norm_vanishCloseLowActualInner_le (hop ha' hy₀') (hz' he')
  have h₄ := hquad ha' hq hq hzb hz₀ hz₁ hz₀
  change ‖⟪Op y₀ a x, x⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ a t y ξ * q t y ξ * conj (q t y ξ)) z, z⟫ₗ‖ ≤ _
  have h₅ : ⟪Op y₀ a x, x⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ a t y ξ * q t y ξ * conj (q t y ξ)) z, z⟫ₗ =
      ⟪Op y₀ a e, x⟫ₗ + ⟪Op y₀ a y, e⟫ₗ + (⟪Op y₀ a (Op y₀ q z), Op y₀ q z⟫ₗ -
        ⟪Op y₀ (fun t y ξ ↦ a t y ξ * q t y ξ * conj (q t y ξ)) z, z⟫ₗ) := by
    rw [h₁]
    ring
  rw [h₅]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₃)) h₄).trans
    (le_of_eq ?_))
  ring

end NLW
