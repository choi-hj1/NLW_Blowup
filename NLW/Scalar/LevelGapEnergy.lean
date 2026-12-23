module

public import NLW.Scalar.AnnularCost
public import NLW.Scalar.AnnularGapSequence
public import NLW.Scalar.AnnularOperatorTail
public import NLW.Scalar.AnnularSquare
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Annular gap energy

The localized covariant derivative splits into two squares. The operator
energy identity retains the defects of quantizing that factorization and
compressing the metric to the annulus.
-/

public section

open Filter Set WithLp MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The rescaled oscillator form on a closed gap factors into the cutoff
square and a positive Cholesky square. The factor is smooth in the angle. -/
theorem annular_gap_cutoff_factor {V : ℝ → ℝ} {R : ℝ → ℝ → Mat}
    {a b c k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hV : ContDiff ℝ ∞ V) (hk : k ∈ Icc a b)
    (hR : ∀ q ∈ Icc a b, ContDiff ℝ ∞ (R q))
    (hsymm : ∀ θ, (R k θ).IsSymm)
    (hgap : ∀ q ∈ Icc a b, ∀ θ (x : Fin 2 → ℝ),
      let A := scaledHillGenerator q (V θ)
      c * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv (R q) θ + Aᵀ * R q θ + R q θ * A) *ᵥ x))
    (χ : ℝ) :
    let S := fun θ => annularGapForm (annularGapMultiplier b c) k (R k θ)
    let A := fun θ => annularHillGenerator k (V θ)
    ∃ B : ℝ → Mat, ContDiff ℝ ∞ B ∧ ∀ θ,
      χ ^ 2 • (deriv S θ + (A θ)ᵀ * S θ + S θ * A θ) =
        χ ^ 2 • (1 : Mat) + (B θ)ᵀ * B θ := by
  intro S A
  obtain ⟨_, hcov⟩ := annular_gap_form_covariant_lower_bound ha hb hc
    (fun q hq => (hR q hq).differentiable (by simp)) hgap
  have hs : ContDiff ℝ ∞ S := contDiffOn_univ.mp
    (contDiffOn_annularGapForm _ contDiffOn_const
      (fun _ _ => (ha.trans_le hk.1).ne') (hR k hk).contDiffOn)
  let M := fun θ => deriv S θ + (A θ)ᵀ * S θ + S θ * A θ - 1
  have hm : ContDiff ℝ ∞ M := contDiff_annular_covariant_deriv_sub_one k hs hV
  have hp (θ : ℝ) : (M θ).PosDef :=
    posDef_annular_covariant_deriv_sub_one (hs.differentiable (by simp) θ)
      (fun t => isSymm_annularGapForm (hsymm t) _ _) (hcov k hk θ)
  refine ⟨fun θ => χ • cholesky2 (M θ), ?_, fun θ => ?_⟩
  · exact contDiffOn_univ.mp
      (contDiffOn_localized_cholesky2 hm.contDiffOn contDiffOn_const fun θ _ => hp θ)
  · rw [transpose_smul_cholesky2_mul_self (hp θ), ← smul_add]
    congr 1
    exact ((add_comm (1 : Mat) (M θ)).trans (sub_add_cancel _ _)).symm

/-- The oscillator gap sequence supplies factors for the covariant derivative
on every closed gap, with one Cholesky symbol independent of the choice of
cutoff. The centers are unbounded and the gap widths are positive. -/
theorem exists_oscillator_gap_energy_factors :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ θ, HasDerivAt P (v θ) θ) →
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        ∃ (n w : ℕ → ℝ) (S B : ℕ → ℝ → ℝ → Mat),
          StrictMono n ∧ Tendsto n atTop atTop ∧
          ∀ j, 0 < w j ∧ 0 < n j - 4 * w j ∧
            ∀ k ∈ Icc (n j - 4 * w j) (n j + 4 * w j),
              ContDiff ℝ ∞ (S j k) ∧ ContDiff ℝ ∞ (B j k) ∧
              ∀ θ χ : ℝ,
                let A := annularHillGenerator k (V θ)
                χ ^ 2 • (deriv (S j k) θ + Aᵀ * S j k θ + S j k θ * A) =
                  χ ^ 2 • (1 : Mat) + (χ • B j k θ)ᵀ * (χ • B j k θ) := by
  obtain ⟨M₀, hM, p₀, hp₀, hseq⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V
  obtain ⟨_, _, _, _, _, _, n, w, R, c, _, _, _, hmono, _, htop, _, _, _, hgap, _, hforms⟩ :=
    hseq hp hpmin hP hv hP₀ hv₀ hleast
  let S j k θ := annularGapForm (annularGapMultiplier (n j + 4 * w j) (c * w j)) k (R j k θ)
  let A k θ := annularHillGenerator k (V θ)
  let D j k θ := deriv (S j k) θ + (A k θ)ᵀ * S j k θ + S j k θ * A k θ - 1
  refine ⟨n, w, S, fun j k θ => cholesky2 (D j k θ), hmono, htop, ?_⟩
  intro j
  refine ⟨(hgap j).1, (hforms j).1, fun k hk => ?_⟩
  obtain ⟨hs, _, _, _, hd, hpos⟩ := (hforms j).2.2.2 k hk
  refine ⟨hs, contDiffOn_univ.mp
    (contDiffOn_cholesky2 hd.contDiffOn (fun θ _ => hpos θ)), fun θ χ => ?_⟩
  rw [transpose_smul_cholesky2_mul_self (hpos θ), ← smul_add]
  congr 1
  exact ((add_comm (1 : Mat) (D j k θ)).trans (sub_add_cancel _ _)).symm

/-- The logarithmic price from squaring the annular cost leaves the gain `h^{1/4}` in (9.20). -/
theorem annular_gap_log_cost {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) :
    (Real.log H⁻¹) ^ (1 / 2 : ℝ) * H ^ (7 / 16 : ℝ) ≤
      2 * H ^ (1 / 4 : ℝ) := by
  have hL : 0 ≤ Real.log H⁻¹ := Real.log_nonneg ((one_le_inv₀ hH).mpr hH₁)
  have hlog := Real.log_le_rpow_div (inv_nonneg.mpr hH.le) (show (0 : ℝ) < 3 / 8 by norm_num)
  rw [Real.inv_rpow hH.le, ← Real.rpow_neg hH.le] at hlog
  have hlog' : Real.log H⁻¹ ≤ 4 * H ^ (-(3 / 8) : ℝ) := by
    linarith only [hlog, Real.rpow_nonneg hH.le (-(3 / 8) : ℝ)]
  calc
    _ ≤ (4 * H ^ (-(3 / 8) : ℝ)) ^ (1 / 2 : ℝ) * H ^ (7 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL hlog' (by norm_num))
        (Real.rpow_nonneg hH.le _)
    _ = 2 * H ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hH.le _), ← Real.rpow_mul hH.le,
        mul_assoc, ← Real.rpow_add hH]
      norm_num [← Real.sqrt_eq_rpow]

/-- The derivative of the weight in the integrated gap energy. Its formula
stays regular at ramp zeros and depends on the level only through its slope. -/
theorem hasDerivAt_annular_gap_weight {ramp F H : ℝ → ℝ} {t r' F' δ : ℝ}
    (hr : HasDerivAt ramp r' t) (hF : HasDerivAt F F' t)
    (hH : HasDerivAt H (-δ * H t) t) (hpos : 0 < H t) :
    HasDerivAt (fun s => ramp s ^ 2 * Real.exp (-2 * F s) * H s ^ (1 / 2 : ℝ))
      ((2 * ramp t * r' - ramp t ^ 2 * (2 * F' + δ / 2)) *
        (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))) t := by
  have hP := (hF.const_mul (-2)).exp
  have hs := hH.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  convert ((hr.pow 2).mul hP).mul hs using 1
  have hh : H t * H t ^ (1 / 2 - 1 : ℝ) = H t ^ (1 / 2 : ℝ) := by
    calc
      _ = H t ^ (1 : ℝ) * H t ^ (1 / 2 - 1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hpos]; ring_nf
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply]
  linear_combination Real.exp (-2 * F t) * ramp t ^ 2 * (δ / 2) * hh

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Op" => E →L[ℝ] E
local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- Differentiating the metric pairing for the annular evolution produces
the covariant derivative and the two source pairings. -/
theorem hasDerivAt_annular_gap_pairing {B : ℝ → Op} {z : ℝ → E} {a H : ℝ}
    {B' A : Op} {u : E} (hH : 0 < H)
    (hB : HasDerivAt B B' a) (hz : HasDerivAt z (H⁻¹ • A (z a) + u) a) :
    HasDerivAt (fun t => ⟪z t, B t (z t)⟫)
      (H⁻¹ * ⟪z a, (H • B' + A.adjoint.comp (B a) + (B a).comp A) (z a)⟫ +
        (⟪u, B a (z a)⟫ + ⟪z a, B a u⟫)) a := by
  convert hz.inner ℝ (hB.clm_apply hz) using 1
  simp only [add_apply, smul_apply, comp_apply, map_add, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, adjoint_inner_right]
  field_simp
  ring

/-- The defect in the differentiated principal operator after removing the
cutoff square and the Cholesky square. -/
@[expose] noncomputable def annularGapSquareDefect
    (H : ℝ) (B B' A χ R : Op) : Op :=
  H • B' + A.adjoint.comp B + B.comp A - (χ.adjoint.comp χ + R.adjoint.comp R)

/-- The differentiated principal operator contributes both squared norms
and the pairing with the quantization defect. -/
theorem annular_gap_square_identity (H : ℝ) (B B' A χ R : Op) (z : E) :
    ⟪z, (H • B' + A.adjoint.comp B + B.comp A) z⟫ =
      ‖χ z‖ ^ 2 + ‖R z‖ ^ 2 + ⟪z, annularGapSquareDefect H B B' A χ R z⟫ := by
  simp only [annularGapSquareDefect, add_apply, sub_apply, comp_apply, inner_add_right,
    inner_sub_right, adjoint_inner_right, real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace E] in

private theorem abs_inner_apply_le (B : Op) (x y : E) :
    |⟪x, B y⟫| ≤ ‖B‖ * (‖x‖ * ‖y‖) := by
  rw [← Real.norm_eq_abs]

  calc
    _ ≤ ‖x‖ * ‖B y‖ := norm_inner_le_norm (𝕜 := ℝ) x (B y)
    _ ≤ ‖x‖ * (‖B‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring


private theorem abs_inner_compressed_le {G B B₀ Bsep : Op} {x y : E} {M : ℝ}
    (hB : B = G.adjoint.comp (B₀.comp G) + Bsep) (hM : ‖B₀‖ ≤ M) :
    |⟪x, B y⟫| ≤ M * (‖G x‖ * ‖G y‖) + |⟪x, Bsep y⟫| := by
  rw [hB, add_apply, inner_add_right, comp_apply, adjoint_inner_right, comp_apply]
  exact (abs_add_le ..).trans (add_le_add_left
    ((abs_inner_apply_le B₀ (G x) (G y)).trans
      (mul_le_mul_of_nonneg_right hM (by positivity))) _)

/-- The separated pairings from compression of the metric and the square
defect, with the reciprocal scale of the differentiated principal term. -/
@[expose] noncomputable def annularGapEnergyTail
    (H K : ℝ) (Bsep Dsep : Op) (z u : E) : ℝ :=
  K * |⟪z, Bsep z⟫| + |⟪u, Bsep z⟫| + |⟪z, Bsep u⟫| + H⁻¹ * |⟪z, Dsep z⟫|

private theorem annular_gap_energy_density_le
    {B : ℝ → Op} {z u : ℝ → E} {weight : ℝ → ℝ}
    {t H q K M weight' : ℝ} {B' A χ R G B₀ D₀ Bsep Dsep : Op} (hH : 0 < H)
    (hweight₀ : 0 ≤ weight t) (hweightq : weight t ≤ q) (hweight' : |weight'| ≤ K * q)
    (hweight : HasDerivAt weight weight' t)
    (hz : HasDerivAt z (H⁻¹ • A (z t) + u t) t)
    (hB : HasDerivAt B B' t)
    (hBsplit : B t = G.adjoint.comp (B₀.comp G) + Bsep)
    (hDsplit : annularGapSquareDefect H (B t) B' A χ R =
      H • G.adjoint.comp (D₀.comp G) + Dsep)
    (hB₀ : ‖B₀‖ ≤ M) (hD₀ : ‖D₀‖ ≤ M) :
    weight t * H⁻¹ * ‖χ (z t)‖ ^ 2 ≤
      deriv (fun s => weight s * ⟪z s, B s (z s)⟫) t +
        q * ((K + 3) * M * (‖G (z t)‖ ^ 2 + ‖G (u t)‖ ^ 2) +
          annularGapEnergyTail H K Bsep Dsep (z t) (u t)) := by
  have hq := hweight₀.trans hweightq
  have hM := (norm_nonneg _).trans hB₀
  have hKq := (abs_nonneg _).trans hweight'
  have hd := (hweight.mul (hasDerivAt_annular_gap_pairing hH hB hz)).deriv
  change deriv (fun s => weight s * ⟪z s, B s (z s)⟫) t = _ at hd
  rw [annular_gap_square_identity H (B t) B' A χ R (z t), hDsplit] at hd
  simp only [add_apply, smul_apply, comp_apply, inner_add_right, real_inner_smul_right,
    adjoint_inner_right] at hd
  have hinv (x y v d : ℝ) : H⁻¹ * (x + y + (H * v + d)) =
      H⁻¹ * x + H⁻¹ * y + v + H⁻¹ * d := by
    simp only [mul_add, ← mul_assoc H⁻¹ H, inv_mul_cancel₀ hH.ne', one_mul]
    ring
  rw [hinv] at hd
  have hprincipal : weight t * H⁻¹ * ‖χ (z t)‖ ^ 2 ≤
      deriv (fun s => weight s * ⟪z s, B s (z s)⟫) t
      + |weight'| * |⟪z t, B t (z t)⟫|
      + weight t * (|⟪G (z t), D₀ (G (z t))⟫| + |⟪u t, B t (z t)⟫| +
        |⟪z t, B t (u t)⟫| + H⁻¹ * |⟪z t, Dsep (z t)⟫|) := by
    rw [hd]
    have hmetric := neg_abs_le (weight' * ⟪z t, B t (z t)⟫)
    rw [abs_mul] at hmetric
    have hD := mul_nonneg hweight₀ (add_nonneg (sub_nonneg.mpr (neg_abs_le ⟪G (z t), D₀ (G (z t))⟫))
      (mul_nonneg (inv_nonneg.mpr hH.le)
        (neg_abs_le ⟪z t, Dsep (z t)⟫ |> sub_nonneg.mpr)))
    have hu := mul_nonneg hweight₀ (add_nonneg
      (neg_abs_le ⟪u t, B t (z t)⟫ |> sub_nonneg.mpr)
      (neg_abs_le ⟪z t, B t (u t)⟫ |> sub_nonneg.mpr))
    have hR := mul_nonneg (mul_nonneg hweight₀ (inv_nonneg.mpr hH.le)) (sq_nonneg ‖R (z t)‖)
    linarith only [hmetric, hD, hu, hR]
  have hzz := abs_inner_compressed_le (x := z t) (y := z t) hBsplit hB₀
  have huz := abs_inner_compressed_le (x := u t) (y := z t) hBsplit hB₀
  have hzu := abs_inner_compressed_le (x := z t) (y := u t) hBsplit hB₀
  have hD := (abs_inner_apply_le D₀ (G (z t)) (G (z t))).trans
    (mul_le_mul_of_nonneg_right hD₀ (by positivity))
  have hweight := mul_le_mul hweight' hzz (abs_nonneg _) hKq
  have hbulk := mul_le_mul hweightq
    (add_le_add (add_le_add (add_le_add hD huz) hzu)
      (le_refl (H⁻¹ * |⟪z t, Dsep (z t)⟫|)))
    (by positivity) hq
  let v := ‖G (z t)‖
  let f := ‖G (u t)‖
  have hlocal : q * (K * M * (v * v) + M * (v * v) + M * (f * v) + M * (v * f)) ≤
      q * ((K + 3) * M * (v ^ 2 + f ^ 2)) := by
    have hcross : M * (f * v) + M * (v * f) ≤ M * (v ^ 2 + f ^ 2) :=
      (mul_le_mul_of_nonneg_left (show f * v + v * f ≤ v ^ 2 + f ^ 2 by
        nlinarith only [sq_nonneg (v - f)]) hM).trans_eq' (by ring)
    have h₁ := mul_nonneg hKq (mul_nonneg hM (sq_nonneg f))
    have h₂ := mul_nonneg hq (mul_nonneg hM (sq_nonneg v))
    have h₃ := mul_nonneg hq (mul_nonneg hM (sq_nonneg f))
    have h₄ := mul_le_mul_of_nonneg_left hcross hq
    nlinarith only [h₁, h₂, h₃, h₄]
  dsimp only [v, f] at hlocal
  unfold annularGapEnergyTail
  linarith only [hprincipal, hweight, hbulk, hlocal]

/-- Integrated annular gap estimate in operator form. The local terms are
controlled by the compressed metric and the compressed square defect divided
by the scale. All remaining pairings are kept explicitly as separated errors. -/
theorem annular_gap_energy_bound_of_compression
    {a b K M : ℝ} (hab : a ≤ b)
    {H q weight weight' : ℝ → ℝ} {z u : ℝ → E}
    {B B' A χ R G B₀ D₀ Bsep Dsep : ℝ → Op}
    (hH : ∀ t ∈ Icc a b, 0 < H t)
    (hweight₀ : ∀ t ∈ Icc a b, 0 ≤ weight t) (hweightq : ∀ t ∈ Icc a b, weight t ≤ q t)
    (hweight' : ∀ t ∈ Icc a b, |weight' t| ≤ K * q t)
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (weight' t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z ((H t)⁻¹ • A t (z t) + u t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (hBsplit : ∀ t ∈ Icc a b, B t = (G t).adjoint.comp ((B₀ t).comp (G t)) + Bsep t)
    (hDsplit : ∀ t ∈ Icc a b, annularGapSquareDefect (H t) (B t) (B' t) (A t) (χ t) (R t) =
      H t • (G t).adjoint.comp ((D₀ t).comp (G t)) + Dsep t)
    (hB₀ : ∀ t ∈ Icc a b, ‖B₀ t‖ ≤ M) (hD₀ : ∀ t ∈ Icc a b, ‖D₀ t‖ ≤ M)
    (ha : z a = 0) (hb : z b = 0)
    (hlhs : IntervalIntegrable (fun t => weight t * (H t)⁻¹ * ‖χ t (z t)‖ ^ 2) volume a b)
    (hderiv : IntervalIntegrable (deriv (fun t => weight t * ⟪z t, B t (z t)⟫)) volume a b)
    (hrhs : IntervalIntegrable (fun t => q t *
      ((K + 3) * M * (‖G t (z t)‖ ^ 2 + ‖G t (u t)‖ ^ 2) +
        annularGapEnergyTail (H t) K (Bsep t) (Dsep t) (z t) (u t))) volume a b) :
    (∫ t in a..b, weight t * (H t)⁻¹ * ‖χ t (z t)‖ ^ 2) ≤
      ∫ t in a..b, q t * ((K + 3) * M * (‖G t (z t)‖ ^ 2 + ‖G t (u t)‖ ^ 2) +
        annularGapEnergyTail (H t) K (Bsep t) (Dsep t) (z t) (u t)) := by
  have hFTC : (∫ t in a..b, deriv (fun s => weight s * ⟪z s, B s (z s)⟫) t) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub _ hderiv]
    · simp only [ha, hb, inner_zero_left, mul_zero, sub_self]
    · rw [uIcc_of_le hab]
      intro t ht
      exact ((hweight t ht).mul (hasDerivAt_annular_gap_pairing
        (hH t ht) (hB t ht) (hz t ht))).differentiableAt
  refine (intervalIntegral.integral_mono_on hab hlhs (hderiv.add hrhs) ?_).trans_eq ?_
  · intro t ht
    exact annular_gap_energy_density_le (hH t ht) (hweight₀ t ht) (hweightq t ht) (hweight' t ht)
      (hweight t ht) (hz t ht) (hB t ht) (hBsplit t ht) (hDsplit t ht) (hB₀ t ht) (hD₀ t ht)
  · rw [intervalIntegral.integral_add hderiv hrhs, hFTC, zero_add]


end Operator

/-- Squaring the slice cost (9.17) converts the annular mass into the quarter-power weighted
density. -/
theorem annular_gap_local_cost {H p m X Y : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcost : p * m ≤ 2 * ((Real.log H⁻¹) ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y)) :
    p ^ 2 * H ^ (1 / 2 : ℝ) * m ^ 2 ≤ 16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hL : 0 ≤ Real.log H⁻¹ := Real.log_nonneg ((one_le_inv₀ hH).mpr hH₁)
  have hs := pow_le_pow_left₀ (mul_nonneg hp hm) hcost 2
  have hscale (x : ℝ) (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ (2 : ℕ) = x ^ (r * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  calc
    _ = H ^ (1 / 2 : ℝ) * (p * m) ^ 2 := by ring
    _ ≤ H ^ (1 / 2 : ℝ) *
        (2 * ((Real.log H⁻¹) ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hH.le _)
    _ = 4 * ((Real.log H⁻¹) ^ (1 / 2 : ℝ) * H ^ (7 / 16 : ℝ)) * (X + Y) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hscale _ hL, hscale _ hH.le]
      norm_num only
      calc
        _ = 4 * ((Real.log H⁻¹) ^ (1 / 2 : ℝ) *
            (H ^ (1 / 2 : ℝ) * H ^ (-(1 / 16) : ℝ))) * (X + Y) ^ 2 := by ring
        _ = _ := by rw [← Real.rpow_add hH]; norm_num
    _ ≤ 4 * (2 * H ^ (1 / 4 : ℝ)) * (2 * (X ^ 2 + Y ^ 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (annular_gap_log_cost hH hH₁) (by norm_num)
      · nlinarith only [sq_nonneg (X - Y)]
      · positivity
      · positivity
    _ = _ := by ring

section WeightedEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Op" => E →L[ℝ] E
local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- The integrated annular energy with the quarter-power gain. The slice cost
controls the compressed displacement and forcing. The separated quadratic
pairings enter through the integrable density T. -/
theorem annular_gap_energy_bound
    {a b K M : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {H q p X Y T : ℝ → ℝ} {weight weight' : ℝ → ℝ} {z u : ℝ → E}
    {B B' A χ R G B₀ D₀ Bsep Dsep : ℝ → Op}
    (hH : ∀ t ∈ Icc a b, 0 < H t)
    (hweight₀ : ∀ t ∈ Icc a b, 0 ≤ weight t) (hweightq : ∀ t ∈ Icc a b, weight t ≤ q t)
    (hweight' : ∀ t ∈ Icc a b, |weight' t| ≤ K * q t)
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (weight' t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z ((H t)⁻¹ • A t (z t) + u t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (hBsplit : ∀ t ∈ Icc a b, B t = (G t).adjoint.comp ((B₀ t).comp (G t)) + Bsep t)
    (hDsplit : ∀ t ∈ Icc a b, annularGapSquareDefect (H t) (B t) (B' t) (A t) (χ t) (R t) =
      H t • (G t).adjoint.comp ((D₀ t).comp (G t)) + Dsep t)
    (hB₀ : ∀ t ∈ Icc a b, ‖B₀ t‖ ≤ M) (hD₀ : ∀ t ∈ Icc a b, ‖D₀ t‖ ≤ M)
    (ha : z a = 0) (hb : z b = 0)
    (hlhs : IntervalIntegrable (fun t => weight t * (H t)⁻¹ * ‖χ t (z t)‖ ^ 2) volume a b)
    (hderiv : IntervalIntegrable (deriv (fun t => weight t * ⟪z t, B t (z t)⟫)) volume a b)
    (hsmall : ∀ t ∈ Icc a b, H t ≤ 1)
    (hp : ∀ t ∈ Icc a b, 0 ≤ p t)
    (hq : ∀ t ∈ Icc a b, q t = p t ^ 2 * H t ^ (1 / 2 : ℝ))
    (hcost : ∀ t ∈ Icc a b, p t * Real.sqrt (‖G t (z t)‖ ^ 2 + ‖G t (u t)‖ ^ 2) ≤
      2 * ((Real.log (H t)⁻¹) ^ (1 / 4 : ℝ) * H t ^ (-(1 / 32) : ℝ)) * (X t + Y t))
    (hsep : ∀ t ∈ Icc a b, q t * annularGapEnergyTail (H t) K (Bsep t) (Dsep t) (z t) (u t)
      ≤ T t)
    (hrhs : IntervalIntegrable (fun t => q t *
      ((K + 3) * M * (‖G t (z t)‖ ^ 2 + ‖G t (u t)‖ ^ 2) +
        annularGapEnergyTail (H t) K (Bsep t) (Dsep t) (z t) (u t))) volume a b)
    (hweighted : IntervalIntegrable (fun t =>
      (16 * (K + 3) * M) * (H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)) + T t) volume a b) :
    (∫ t in a..b, weight t * (H t)⁻¹ * ‖χ t (z t)‖ ^ 2) ≤
      ∫ t in a..b, (16 * (K + 3) * M) * (H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)) + T t := by
  apply (annular_gap_energy_bound_of_compression hab hH hweight₀ hweightq hweight'
    hweight hz hB hBsplit hDsplit hB₀ hD₀ ha hb hlhs hderiv hrhs).trans
  apply intervalIntegral.integral_mono_on hab hrhs hweighted
  intro t ht
  have hm : 0 ≤ ‖G t (z t)‖ ^ 2 + ‖G t (u t)‖ ^ 2 := by positivity
  have h := annular_gap_local_cost (hH t ht) (hsmall t ht) (hp t ht)
    (Real.sqrt_nonneg _) (hcost t ht)
  rw [Real.sq_sqrt hm, ← hq t ht] at h
  have hloc := mul_le_mul_of_nonneg_left h (show 0 ≤ (K + 3) * M by positivity)
  linarith only [hloc, hsep t ht]

end WeightedEnergy

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The projected displacement, velocity and source in the smooth schedule
give the quarter-power bound after squaring the exact slice cost. -/
theorem smooth_annular_gap_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hLambda : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let Wplus := fun ξ : Space ↦ thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let Wminus := fun ξ : Space ↦ thresholdWeightMinus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let lambdaW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hLambda.toLp _)
    let L := Real.log H⁻¹
    let X := Real.sqrt
      (lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹) • T lambdaW ξ) 2 volume ^ 2 +
       lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹ *
         min 1 (H * japaneseBracket ξ)) • T dw ξ) 2 volume ^ 2)
    let Y := lpNorm (fun ξ ↦ (Wminus ξ)⁻¹ • T U ξ) 2 volume
    let P := enlargedThresholdProjection C H (K i)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) ^ 2 * H ^ (1 / 2 : ℝ) *
      (‖P lambdaW‖ + ‖P dw‖ + ‖P U‖) ^ 2 ≤ 16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro H levels Δ Wplus Wminus lambdaW L X Y P
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := by
    have hlog : 0 ≤ Real.log H⁻¹ := zero_le_one.trans hL
    exact (one_le_inv₀ hH).mp ((Real.log_nonneg_iff (inv_pos.mpr hH)).mp hlog)
  exact annular_gap_local_cost hH hH₁ (Real.exp_pos _).le (by positivity)
    (smooth_annular_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ ha hL γ i w dw U hLambda)


local notation "norm₂" => (fun f : Space → ℂ => lpNorm f 2 volume)

/-- The separated Weyl pairing retains its quadratic gain after insertion
of the semiclassical half-power from the time-energy weight. -/
theorem annular_gap_weyl_quadratic_tail {S : Set Space} (hS : IsCompact S)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n s t d : ℕ}
    (hd : s + t + (2 * n + 20) + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F G C : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F → F₀ ≤ G →
      ∀ {levels : Finset ℕ}, levels.card = n →
      ∀ {K Δ : ℕ → ℝ}, (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {χ q : Space → Space → ℂ}, Measurable (Function.uncurry χ) →
      (∀ ξ η, ‖χ ξ η‖ ≤ 1) →
      (∀ ξ η, χ ξ η ≠ 0 → AnnularlySeparated H K₀ C₀ ξ η) →
      Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S) →
      (∀ l ≤ 2 * d, ∀ y z,
        ‖iteratedFDeriv ℝ l (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w w' U u g : Space → ℂ}, Measurable u →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • w' ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      MemLp g 2 volume →
      norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) ≤ annularTailMass w w' U →
      norm₂ g ≤ annularTailMass w w' U →
      ∀ {loss : ℕ}, loss ≤ 14 →
      let v := fun ξ ↦ japaneseBracket ξ ^ t •
        ∫ η, localizedWeylFourierKernel χ q ξ η * u η
      MemLp v 2 volume ∧
        H ^ (1 / 2 : ℝ) * (Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹ * (∫ ξ, ‖v ξ‖ * ‖g ξ‖)) ≤
          8 * D * B * H ^ 2 * (annularTailX levels K Δ F₀ C H w w' ^ 2 +
            annularTailY levels K Δ F₀ C H U ^ 2) := by
  obtain ⟨D, hD, htail⟩ := annular_weyl_quadratic_tail hS hK₀ hC₀ hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F G C hH hsmall hB hF hG levels hcard K Δ hcap χ q hχ hχ₁ hsep hq hqd hqs
    hb w w' U u g hu hw hw' hU hu₂ hg huMass hgMass loss hloss v
  obtain ⟨hv, htail⟩ := htail hH hsmall hB hF hG hcard hcap hχ hχ₁ hsep hq hqd hqs hb hu
    hw hw' hU hu₂ hg huMass hgMass hloss
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hp : H ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hH.le hH₁ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine ⟨hv, ?_⟩
  have hn : 0 ≤ ∫ ξ, ‖v ξ‖ * ‖g ξ‖ := integral_nonneg (fun _ => by positivity)
  exact (mul_le_of_le_one_left (by positivity) hp).trans htail

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_annular_commutator_density_le
    {v z r e : E} {A : E →L[ℝ] E} {H p θ M m : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hθ : |θ| ≤ 1) (_hm : 0 ≤ m)
    (hA : ‖A‖ ≤ M) (hr : ‖r‖ ≤ M * m) (heq : v = A z + H • r + e) :
    (θ * p) ^ 2 * ‖v‖ ^ 2 ≤ 3 * M ^ 2 *
        (θ ^ 2 * p ^ 2 * H ^ (1 / 2 : ℝ) * H⁻¹ * ‖z‖ ^ 2 +
          p ^ 2 * H ^ (1 / 2 : ℝ) * m ^ 2) + 3 * (p ^ 2 * ‖e‖ ^ 2) := by
  have hM := (norm_nonneg _).trans hA
  have hθ₂ : θ ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg θ) hθ 2
  have hs : H ≤ H ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hH hH₁ (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hmain : 1 ≤ H ^ (1 / 2 : ℝ) * H⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hH, one_mul]
    exact hs
  have hrem : H ^ 2 ≤ H ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge hH hH₁ (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hv : ‖v‖ ≤ M * ‖z‖ + H * (M * m) + ‖e‖ := by
    rw [heq]
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hH]
      exact mul_le_mul_of_nonneg_left hr hH.le
  have hsum : (M * ‖z‖ + H * (M * m) + ‖e‖) ^ 2 ≤
      3 * ((M * ‖z‖) ^ 2 + (H * (M * m)) ^ 2 + ‖e‖ ^ 2) := by
    nlinarith only [sq_nonneg (M * ‖z‖ - H * (M * m)),
      sq_nonneg (M * ‖z‖ - ‖e‖), sq_nonneg (H * (M * m) - ‖e‖)]
  calc
    _ ≤ (θ * p) ^ 2 * (3 * ((M * ‖z‖) ^ 2 + (H * (M * m)) ^ 2 + ‖e‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hv 2).trans hsum) (sq_nonneg _)
    _ = 3 * M ^ 2 * (θ ^ 2 * p ^ 2 * ‖z‖ ^ 2 + θ ^ 2 * H ^ 2 * p ^ 2 * m ^ 2) +
        3 * (θ ^ 2 * (p ^ 2 * ‖e‖ ^ 2)) := by ring
    _ ≤ _ := by
      have hfirst : θ ^ 2 * p ^ 2 * ‖z‖ ^ 2 ≤
          θ ^ 2 * p ^ 2 * H ^ (1 / 2 : ℝ) * H⁻¹ * ‖z‖ ^ 2 := calc
        _ = 1 * (θ ^ 2 * p ^ 2 * ‖z‖ ^ 2) := by ring
        _ ≤ (H ^ (1 / 2 : ℝ) * H⁻¹) * (θ ^ 2 * p ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
        _ = _ := by ring
      have hsecond : θ ^ 2 * H ^ 2 * p ^ 2 * m ^ 2 ≤ p ^ 2 * H ^ (1 / 2 : ℝ) * m ^ 2 := calc
        _ = (θ ^ 2 * H ^ 2) * (p ^ 2 * m ^ 2) := by ring
        _ ≤ H ^ (1 / 2 : ℝ) * (p ^ 2 * m ^ 2) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left (sq_nonneg H) hθ₂).trans hrem) (by positivity)
        _ = _ := by ring
      exact add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hθ₂) (by norm_num))

/-- Once the annular energy has been integrated, inserting the cutoff in the
principal commutator leaves a quarter-power error. The two tail densities
control the separated quadratic pairing and the separated commutator,
respectively. The annular mass is the slice mass used in the annular cost. -/
theorem weighted_level_gap_commutator_bound
    {a b C M : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {H p θ m X Y T₁ T₂ : ℝ → ℝ} {v z r e : ℝ → E} {A : ℝ → E →L[ℝ] E}
    (hH : ∀ t ∈ Icc a b, 0 < H t ∧ H t ≤ 1)
    (hp : ∀ t ∈ Icc a b, 0 ≤ p t) (hθ : ∀ t ∈ Icc a b, |θ t| ≤ 1)
    (hm : ∀ t ∈ Icc a b, 0 ≤ m t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (hr : ∀ t ∈ Icc a b, ‖r t‖ ≤ M * m t)
    (heq : ∀ t ∈ Icc a b, v t = A t (z t) + H t • r t + e t)
    (hsep : ∀ t ∈ Icc a b, p t ^ 2 * ‖e t‖ ^ 2 ≤ T₂ t)
    (hcost : ∀ t ∈ Icc a b, p t * m t ≤
      2 * ((Real.log (H t)⁻¹) ^ (1 / 4 : ℝ) * H t ^ (-(1 / 32) : ℝ)) * (X t + Y t)) :
    let localMass := fun t => p t ^ 2 * H t ^ (1 / 2 : ℝ) * m t ^ 2
    let energy := fun t => θ t ^ 2 * p t ^ 2 * H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖z t‖ ^ 2
    let density := fun t => H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)
    IntervalIntegrable (fun t => (θ t * p t) ^ 2 * ‖v t‖ ^ 2) volume a b →
    IntervalIntegrable localMass volume a b →
    IntervalIntegrable energy volume a b →
    IntervalIntegrable density volume a b →
    IntervalIntegrable T₁ volume a b → IntervalIntegrable T₂ volume a b →
    (∫ t in a..b, energy t) ≤ (∫ t in a..b, C * localMass t + T₁ t) →
    (∫ t in a..b, (θ t * p t) ^ 2 * ‖v t‖ ^ 2) ≤
      ∫ t in a..b, (48 * M ^ 2 * (C + 1)) * density t + 3 * M ^ 2 * T₁ t + 3 * T₂ t := by
  intro localMass energy density hv hmass henergy hdensity hT₁ hT₂ hbound
  have hmassBound : (∫ t in a..b, localMass t) ≤ 16 * (∫ t in a..b, density t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hmass (hdensity.const_mul 16) fun t ht =>
      annular_gap_local_cost (hH t ht).1 (hH t ht).2 (hp t ht) (hm t ht) (hcost t ht)
  rw [intervalIntegral.integral_add (hmass.const_mul C) hT₁,
    intervalIntegral.integral_const_mul] at hbound
  have hvBound := intervalIntegral.integral_mono_on hab hv
    (((henergy.add hmass).const_mul (3 * M ^ 2)).add (hT₂.const_mul 3)) (f := fun t =>
      (θ t * p t) ^ 2 * ‖v t‖ ^ 2) (g := fun t =>
      3 * M ^ 2 * (energy t + localMass t) + 3 * T₂ t) (fun t ht => by
      exact (weighted_annular_commutator_density_le (hH t ht).1 (hH t ht).2 (hθ t ht)
        (hm t ht) (hA t ht) (hr t ht) (heq t ht)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsep t ht) (show (0 : ℝ) ≤ 3 by norm_num))))
  rw [intervalIntegral.integral_add ((henergy.add hmass).const_mul _) (hT₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add henergy hmass,
    intervalIntegral.integral_const_mul] at hvBound
  rw [intervalIntegral.integral_add ((hdensity.const_mul _).add (hT₁.const_mul _))
    (hT₂.const_mul _), intervalIntegral.integral_add (hdensity.const_mul _) (hT₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hCmass := mul_le_mul_of_nonneg_left hmassBound hC
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (hbound.trans (add_le_add_left hCmass _)) hmassBound)
    (show 0 ≤ 3 * M ^ 2 by positivity)
  linarith only [hvBound, h]

end Commutator

end NLW
