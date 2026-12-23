module

public import NLW.Radial.JoinedLinearBasicTest
public import NLW.Radial.PrincipalSmallFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular terms against the additional test

Proposition 5.7, step 1 of the proof. Let `T` be the flow of a scaled rotation, `L` the
multiplication by the logarithmic derivative of `√ρ`, and `X` the derivative `∂ₓ`, which commutes
with both. For a cut-off field with angular derivative `v`, the derivative `X v` is the angular
derivative `w` of `u`, up to a remainder `r` from the cutoff.

* A second angular derivative with a small coefficient, paired with `S u`, is bounded by the
  coefficient, the size of `S` and first derivatives of the field.
* The conjugation of a second angular derivative by `√ρ`, paired with `S u`, changes the pairing by
  the size of `L` times the size of `S` times the square of first derivatives of the field. No
  second derivative of `ρ` is used.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem abs_inner_le {x y : H} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : |⟪x, y⟫_ℝ| ≤ a * b :=
  (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem flowDeriv_iff (T : AcousticTranslationFlow H) (L : H →L[ℝ] H) (u u' : H) :
    flowDeriv T L u u' ↔ flowDeriv T 0 u (u' + L u) := by
  change HasDerivAt _ (u' + L u) 0 ↔ HasDerivAt _ (u' + L u + (0 : H →L[ℝ] H) u) 0
  rw [show (0 : H →L[ℝ] H) u = 0 from rfl, add_zero]

/-- A bounded correction of the derivative changes the commutator by a bounded operator. -/
theorem SmallComm.weight {T : AcousticTranslationFlow H} {S L : H →L[ℝ] H} {s Λ : ℝ}
    (h : SmallComm (flowDeriv T 0) S s) (hS : ‖S‖ ≤ s) (hL : ‖L‖ ≤ Λ) :
    SmallComm (flowDeriv T L) S ((1 + 2 * Λ) * s) := by
  intro u u' hu
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hL
  obtain ⟨v, hv, hvn⟩ := h ((flowDeriv_iff T L u u').1 hu)
  refine ⟨v - L (S u), (flowDeriv_iff T L _ _).2 (by rwa [sub_add_cancel]), ?_⟩
  have h₁ : ‖S (L u)‖ ≤ s * (Λ * ‖u‖) := (S.le_of_opNorm_le hS _).trans
    (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL u) hs)
  have h₂ : ‖L (S u)‖ ≤ Λ * (s * ‖u‖) := (L.le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (S.le_of_opNorm_le hS u) hΛ)
  have h₃ : v - L (S u) - S u' = (v - S (u' + L u)) + S (L u) - L (S u) := by
    rw [map_add]
    abel
  rw [h₃]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hvn h₁))
    h₂).trans_eq (by ring))

/-- Proposition 5.7, step 1 of the proof: a second angular derivative `v'` with a small coefficient
`B`, paired with `S u`. The relation `X v = w + r` has a remainder `r` from the cutoff.
-/
theorem abs_inner_second_test_remainder_le {X R : H → H → Prop} {κ : ℝ} (hX : SmallSkew X 0)
    (hR : SmallSkew R κ) (hκ : 0 ≤ κ) {B S : H →L[ℝ] H} {b s g N : ℝ} (hB : ‖B‖ ≤ b)
    (hBs : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (hBX : SmallComm X B b) (hBR : SmallComm R B b)
    (hS : ‖S‖ ≤ s) (hSs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hSX : SmallComm X S s)
    {s' : ℝ} (hSR : SmallComm R S s') (hs' : 0 ≤ s') (hgain : SmallGain X S B g) (hg : 0 ≤ g)
    {v v' w r u : H} (hv : R v v') (hu : R u w) (hvw : X v (w + r)) (hvN : ‖v‖ ≤ N)
    (huN : ‖u‖ ≤ N) (hrN : ‖r‖ ≤ N) :
    |⟪B v', S u⟫_ℝ| ≤ ((3 + κ) * (b * s) + b * s' + g / 2) * N ^ 2 := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have hN : 0 ≤ N := (norm_nonneg _).trans hvN
  have h₁ := abs_inner_small_parts_le hR hκ hB hBR hb hS hSR hs' hv hu hvN huN
  have h₂ := abs_inner_small_antisymm_le hX le_rfl hB hBs hBX hb hS hSs hSX hs hgain hg hvw hvw hvN
    hvN
  rw [← two_mul, abs_mul, abs_two] at h₂
  have h₃ : |⟪B v, S r⟫_ℝ| ≤ (b * N) * (s * N) := abs_inner_le
    ((B.le_of_opNorm_le hB v).trans (mul_le_mul_of_nonneg_left hvN hb))
      ((S.le_of_opNorm_le hS r).trans (mul_le_mul_of_nonneg_left hrN hs))
  have h₄ : ⟪B v', S u⟫_ℝ = (⟪B v', S u⟫_ℝ + ⟪B v, S w⟫_ℝ) - ⟪B v, S (w + r)⟫_ℝ + ⟪B v, S r⟫_ℝ := by
    rw [map_add, inner_add_right]
    ring
  rw [h₄]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) h₃).trans ?_)
  linarith only [h₁, h₂]

/-- Proposition 5.7, step 1 of the proof: the conjugation of a second angular derivative by `√ρ`,
against the test `S u`. In the flow of the rotation, `φ` has the derivative `v + L φ` and `v + L φ`
has the derivative `d`; in the weighted sense `v` has the derivative `v'`. Then `d` is the second
derivative of the function multiplied by `√ρ`, and `v'` is `√ρ` times the second derivative.
-/
theorem abs_inner_weight_commutator_le {T Y : AcousticTranslationFlow H} {S L : H →L[ℝ] H}
    {s Λ N : ℝ} (hS : ‖S‖ ≤ s)
    (hST : SmallComm (flowDeriv T 0) S s) (hSX : SmallComm (flowDeriv Y 0) S s) (hL : ‖L‖ ≤ Λ)
    (hLX : ∀ ⦃x x' : H⦄, flowDeriv Y 0 x x' → flowDeriv Y 0 (L x) (L x')) (hΛ : Λ ≤ 1)
    {φ φ' v v' d w r u : H} (hd : flowDeriv T 0 (v + L φ) d) (hv : flowDeriv T L v v')
    (hφ : flowDeriv Y 0 φ φ') (hu : flowDeriv T L u w) (hvw : flowDeriv Y 0 v (w + r))
    (hφN : ‖φ‖ ≤ N) (hφN' : ‖φ'‖ ≤ N) (hvN : ‖v‖ ≤ N) (huN : ‖u‖ ≤ N) (hrN : ‖r‖ ≤ N) :
    |⟪d - v', S u⟫_ℝ| ≤ 6 * (Λ * s) * N ^ 2 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans hL
  have hN : 0 ≤ N := (norm_nonneg _).trans hφN
  have skew (F : AcousticTranslationFlow H) {x x' y y' : H} (hx : flowDeriv F 0 x x')
      (hy : flowDeriv F 0 y y') : ⟪x', y⟫_ℝ + ⟪x, y'⟫_ℝ = 0 := by
    have h := smallSkew_flowDeriv F (0 : H →L[ℝ] H) hx hy
    rw [norm_zero, mul_zero, zero_mul] at h
    exact abs_nonpos_iff.1 h
  have hLn {x : H} (hx : ‖x‖ ≤ N) : ‖L x‖ ≤ Λ * N :=
    (L.le_of_opNorm_le hL x).trans (mul_le_mul_of_nonneg_left hx hΛ₀)
  have hSn {x : H} {a : ℝ} (hx : ‖x‖ ≤ a) : ‖S x‖ ≤ s * a :=
    (S.le_of_opNorm_le hS x).trans (mul_le_mul_of_nonneg_left hx hs)
  -- the derivative of `L φ` along the rotation
  have h₁ : flowDeriv T 0 (L φ) (d - (v' + L v)) := by
    have h₂ := (flowDeriv_iff T L v v').1 hv
    have h₃ : HasDerivAt (fun t => T.act t (v + L φ) - T.act t v)
        ((d + (0 : H →L[ℝ] H) (v + L φ)) - (v' + L v + (0 : H →L[ℝ] H) v)) 0 := hd.sub h₂
    refine (h₃.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · change d + 0 - (v' + L v + 0) = d - (v' + L v) + 0
      abel
    · change T.act t (L φ) = T.act t (v + L φ) - T.act t v
      rw [map_add, add_sub_cancel_left]
  -- the derivative of the test along the rotation
  obtain ⟨z, hz, hzn⟩ := hST ((flowDeriv_iff T L u w).1 hu)
  have h₂ := skew T h₁ hz
  -- the derivative `X` on the test
  obtain ⟨y, hy, hyn⟩ := hSX hvw
  have h₃ := skew Y (hLX hφ) hy
  have hzN : ‖z - S (w + L u)‖ ≤ s * N := hzn.trans (mul_le_mul_of_nonneg_left huN hs)
  have hyN : ‖y - S (w + r)‖ ≤ s * N := hyn.trans (mul_le_mul_of_nonneg_left hvN hs)
  have e : ⟪d - v', S u⟫_ℝ = ⟪L v, S u⟫_ℝ - ⟪L φ, z - S (w + L u)⟫_ℝ - ⟪L φ, S (L u)⟫_ℝ +
      ⟪L φ, y - S (w + r)⟫_ℝ + ⟪L φ, S r⟫_ℝ + ⟪L φ', S v⟫_ℝ := by
    have h₄ : ⟪d - v', S u⟫_ℝ = ⟪L v, S u⟫_ℝ + ⟪d - (v' + L v), S u⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    rw [h₄]
    simp only [inner_sub_right, map_add, inner_add_right]
    linarith only [h₂, h₃]
  have b₁ : |⟪L v, S u⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hvN) (hSn huN)
  have b₂ : |⟪L φ, z - S (w + L u)⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hφN) hzN
  have b₃ : |⟪L φ, S (L u)⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hφN)
    (hSn ((hLn huN).trans (mul_le_of_le_one_left hN hΛ)))
  have b₄ : |⟪L φ, y - S (w + r)⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hφN) hyN
  have b₅ : |⟪L φ, S r⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hφN) (hSn hrN)
  have b₆ : |⟪L φ', S v⟫_ℝ| ≤ Λ * N * (s * N) := abs_inner_le (hLn hφN') (hSn hvN)
  rw [e]
  rw [abs_le] at b₁ b₂ b₃ b₄ b₅ b₆ ⊢
  constructor <;> linarith only [b₁, b₂, b₃, b₄, b₅, b₆]

end NLW
