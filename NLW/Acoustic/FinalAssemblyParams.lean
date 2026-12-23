module

public import NLW.Acoustic.GraphTrialSeedBackground
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearDefs
import NLW.Acoustic.BaseFamilySeedEstRadial
import NLW.Radial.JoinedLinearDefsExists
import NLW.Scalar.RoundedExponentPowerBounds
import NLW.Radial.ScaleLimit
import NLW.Radial.CutScale
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The parameters of the final assembly

Section 2.1, (2.5), and Section 3.2, (3.7). For all small `ε` there is an odd integer within one of
the exponent parameter, and it exceeds any given threshold. For every such exponent the regular
radial slope has an even primitive `g` which is normalized at the height `κ = 1`. The parameters `q`
of Proposition 5.3 are taken with the slope `g'`, so that one radial background is used in all four
inputs of `GraphJoinFourInputs`.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

/-- Section 3.2, (3.7): the radial background of the glued seed for the exponent parameter `α`,
normalized at the height `κ = 1`, with the bound of Lemma 3.4 at the interface `K`. -/
structure FinalAssemblyRadial (α L K : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  even : Function.Even g
  ode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x
  slope : IsActualRadialSlope α (deriv g)
  slope_zero : deriv (deriv g) 0 = 2 * (1 - α) / 3
  range : ∀ x > 0, 0 < deriv g x ∧ deriv g x < 1 - α
  normalized : g (radialXi α L 1) = radialXi α L 1
  potential : deriv (seedRadialPotential α L g) K ≤ 257 / K

/-- Section 2.1, (2.5): for every number `x ≥ 1` there is an odd natural number within one of `x`.
-/
theorem finalAssembly_exists_odd_nat {x : ℝ} (hx : 1 ≤ x) : ∃ p : ℕ, Odd p ∧ |(p : ℝ) - x| ≤ 1 := by
  have h₀ : 0 ≤ x / 2 := by positivity
  refine ⟨2 * ⌊x / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have h₁ := Nat.floor_le h₀
  have h₂ := Nat.lt_floor_add_one (x / 2)
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Section 2.1, (2.5): for all small `ε` there is an odd exponent within one of the exponent
parameter, and every such exponent is larger than five and at least the given number `P`. -/
theorem finalAssembly_eventually_exists_odd {ℓ : ℝ} (hℓ : 0 < ℓ) (P : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∃ p : ℕ, Odd p ∧ |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1) ∧
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → 5 < p ∧ P ≤ p := by
  filter_upwards [(tendsto_oddExponentParameter_at_zero_right hℓ).eventually_ge_atTop
    ((P : ℝ) + 7)] with ε hε
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  refine ⟨finalAssembly_exists_odd_nat (by linarith only [hε, hP]), fun p _ hp ↦ ?_⟩
  have h := (abs_le.mp hp).1
  constructor
  · have : (5 : ℝ) < p := by linarith only [h, hε, hP]
    exact_mod_cast this
  · have : (P : ℝ) ≤ p := by linarith only [h, hε]
    exact_mod_cast this

/-- Section 2.1, (2.5), and Section 3.2, (3.7): for all small `ε` and every rounded odd exponent the
normalized radial background exists, and for every velocity `Ω` and weight exponent `N₀` there are
parameters `q` whose slope is `g'`. -/
theorem eventually_exists_finalAssembly_params {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∃ g : ℝ → ℝ, FinalAssemblyRadial (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) g ∧
        ∀ (Ω : ℝ × ℝ) (N₀ : ℕ), ∃ q : JoinedParams, q.ε = ε ∧ q.ℓ = ℓ ∧
          q.α = 2 / ((p : ℝ) - 1) ∧ q.v = deriv g ∧ q.Ω = Ω ∧ q.N₀ = N₀ := by
  filter_upwards [eventually_exists_joinedParams hℓ, eventually_hasDerivAt_seedRadialPotential_bounds hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0, finalAssembly_eventually_exists_odd hℓ 0,
    self_mem_nhdsWithin, tendsto_radialCut_atTop.eventually_ge_atTop 1]
    with ε hparams hpot hsmall hexp hε hK
  intro p hp hround
  have hε : 0 < ε := hε
  have hK : 1 ≤ radialCut ε := hK
  have hp5 : (5 : ℝ) < p := by exact_mod_cast (hexp.2 p hp hround).1
  have hα : 0 < 2 / ((p : ℝ) - 1) := div_pos two_pos (by linarith only [hp5])
  have hα₁ : 2 / ((p : ℝ) - 1) < 1 := (hsmall p hp hround).trans_lt (by norm_num)
  obtain ⟨v, hv, hvo, -, hv₀, hode, hrange⟩ := exists_regular_radial_slope hα hα₁
  obtain ⟨g, hg, hge, hgv, hgn, -⟩ :=
    exists_normalized_even_primitive hv hvo (radialXi (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) 1)
  have hslope : IsActualRadialSlope (2 / ((p : ℝ) - 1)) v :=
    ⟨hv, hvo, fun t ht ↦ ⟨(hode t ht.ne').differentiableAt, (hrange t ht).1, (hrange t ht).2.1,
      (hrange t ht).2.2.2.1, (hrange t ht).2.2.1⟩, fun t ht ↦ (hrange t ht).2.2.2.2.2⟩
  have hode' : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField (2 / ((p : ℝ) - 1)) x (deriv g x)) x := by
    rw [hgv]
    exact hode
  refine ⟨g, ⟨hg, hge, hode', hgv.symm ▸ hslope, hgv.symm ▸ hv₀, fun x hx ↦ ?_, hgn, ?_⟩,
    fun Ω N₀ ↦ ?_⟩
  · rw [hgv]
    exact ⟨(hrange x hx).1, (hrange x hx).2.1⟩
  · obtain ⟨R, hR, -, hR₁⟩ := hpot p hp hround g hg hge hode' (radialCut ε)
      ⟨by linarith only [hK], by linarith only [hK]⟩
    have hK₀ : 0 < radialCut ε := one_pos.trans_le hK
    have hR₂ : R ≤ 257 / radialCut ε := (le_div_iff₀ hK₀).mpr (by linarith only [hR₁])
    rw [hR.deriv]
    have h₁ : 0 ≤ 257 / radialCut ε := by positivity
    linarith only [hR₂, h₁]
  · rw [hgv]
    exact (hparams p hp hround).2 v hslope Ω N₀

end NLW
