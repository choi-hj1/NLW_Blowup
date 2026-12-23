module

public import NLW.Angular.OutgoingRoot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.Generators
import NLW.Angular.QuadraticSymbol
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds for outgoing derivatives

Differentiation preserves the span of monomials in the inverses of the square root
of the discriminant and of one plus that square root. On the outgoing half-line
both inverses are at most one. Each differentiation costs one factor of
`K / (2 * n²)`, which has polynomial growth on the angular lattice.
-/

public section

open Filter
open scoped Topology

namespace NLW

private noncomputable def rootMonomial (n K : ℝ) (a b : ℤ) (κ : ℝ) : ℝ :=
  Real.sqrt (outgoingDiscriminant n K κ) ^ a *
    (1 + Real.sqrt (outgoingDiscriminant n K κ)) ^ b

private theorem contDiff_outgoing_discriminant (n K : ℝ) {j : WithTop ℕ∞} :
    ContDiff ℝ j (outgoingDiscriminant n K) := by
  unfold outgoingDiscriminant
  exact contDiff_const.sub (((contDiff_id.sub contDiff_const).mul contDiff_const).div_const _)

private theorem contDiffAt_root_monomial {n K κ : ℝ} {j : WithTop ℕ∞} (a b : ℤ)
    (hD : 0 < outgoingDiscriminant n K κ) :
    ContDiffAt ℝ j (rootMonomial n K a b) κ := by
  have hz := (contDiff_outgoing_discriminant n K (j := j)).contDiffAt.sqrt hD.ne'
  have hz₁ : ContDiffAt ℝ j (fun x ↦ 1 + Real.sqrt (outgoingDiscriminant n K x)) κ :=
    contDiffAt_const.add hz
  have hpos := Real.sqrt_pos.2 hD
  have hpow (f : ℝ → ℝ) (hf : ContDiffAt ℝ j f κ) (hne : f κ ≠ 0) (e : ℤ) :
      ContDiffAt ℝ j (fun x ↦ f x ^ e) κ := by
    cases e with
    | ofNat k =>
        change ContDiffAt ℝ j (fun x ↦ f x ^ (k : ℤ)) κ
        rw [show (fun x ↦ f x ^ (k : ℤ)) = (fun x ↦ f x ^ k) by
          funext x; exact zpow_natCast _ _]
        exact hf.pow k
    | negSucc k =>
        rw [show (fun x ↦ f x ^ Int.negSucc k) = (fun x ↦ (f x ^ (k + 1))⁻¹) by
          funext x; exact zpow_negSucc _ _]
        exact (hf.pow (k + 1)).inv (pow_ne_zero _ hne)
  exact (hpow _ hz hpos.ne' a).mul (hpow _ hz₁ (by positivity) b)

private theorem deriv_root_monomial {n K κ : ℝ} (a b : ℤ)
    (hD : 0 < outgoingDiscriminant n K κ) :
    deriv (rootMonomial n K a b) κ =
      (-(a : ℝ) * (K / n ^ 2 / 2)) * rootMonomial n K (a - 2) b κ +
      (-(b : ℝ) * (K / n ^ 2 / 2)) * rootMonomial n K (a - 1) (b - 1) κ := by
  let z := Real.sqrt (outgoingDiscriminant n K κ)
  have hz : z ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hz₁ : 1 + z ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne'
  have hD' : HasDerivAt (outgoingDiscriminant n K) (-(1 * K / n ^ 2)) κ :=
    HasDerivAt.const_sub 1 (HasDerivAt.div_const
      (HasDerivAt.mul_const (HasDerivAt.sub_const 1 (hasDerivAt_id' κ)) K) (n ^ 2))
  have hs := hD'.sqrt hD.ne'
  have hs₁ := HasDerivAt.const_add 1 hs
  have ha := (hasDerivAt_zpow a z (Or.inl hz)).comp κ hs
  have hb := (hasDerivAt_zpow b (1 + z) (Or.inl hz₁)).comp κ hs₁
  have hd := (ha.mul hb).deriv
  change deriv (rootMonomial n K a b) κ = _ at hd
  rw [hd]
  change ((a : ℝ) * z ^ (a - 1) * (-(1 * K / n ^ 2) / (2 * z))) * (1 + z) ^ b +
      z ^ a * ((b : ℝ) * (1 + z) ^ (b - 1) * (-(1 * K / n ^ 2) / (2 * z))) = _
  have hza : z ^ (a - 2) = z ^ (a - 1) / z := by
    rw [show a - 2 = (a - 1) - 1 by omega, zpow_sub₀ hz, zpow_one]
  simp only [rootMonomial, ← show z = Real.sqrt (outgoingDiscriminant n K κ) from rfl,
    hza, zpow_sub₀ hz a 1, zpow_one, div_eq_mul_inv, mul_inv, one_mul]
  ring

private theorem abs_iteratedDeriv_root_monomial_le (j : ℕ) (a b : ℤ)
    (ha : a ≤ 0) (hb : b ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n K κ : ℝ), 0 ≤ K → κ ≤ 1 →
      |iteratedDeriv j (rootMonomial n K a b) κ| ≤ C * (K / n ^ 2 / 2) ^ j := by
  induction j generalizing a b with
  | zero =>
      refine ⟨1, zero_le_one, fun n K κ hK hκ ↦ ?_⟩
      rw [iteratedDeriv_zero, pow_zero, mul_one]
      have hz := Real.one_le_sqrt.mpr (one_le_outgoing_discriminant (n := n) hK hκ)
      have hz₁ : 1 ≤ 1 + Real.sqrt (outgoingDiscriminant n K κ) :=
        le_add_of_nonneg_right (Real.sqrt_nonneg _)
      unfold rootMonomial
      rw [abs_of_nonneg (mul_nonneg (zpow_nonneg (zero_le_one.trans hz) _)
        (zpow_nonneg (zero_le_one.trans hz₁) _))]
      calc
        _ ≤ 1 * (1 + Real.sqrt (outgoingDiscriminant n K κ)) ^ b :=
          mul_le_mul_of_nonneg_right (zpow_le_one_of_nonpos₀ hz ha)
            (zpow_nonneg (zero_le_one.trans hz₁) _)
        _ ≤ 1 := by rw [one_mul]; exact zpow_le_one_of_nonpos₀ hz₁ hb
  | succ j ih =>
      obtain ⟨A, hA, hboundA⟩ := ih (a - 2) b (by omega) hb
      obtain ⟨B, hB, hboundB⟩ := ih (a - 1) (b - 1) (by omega) (by omega)
      refine ⟨|(a : ℝ)| * A + |(b : ℝ)| * B, by positivity, fun n K κ hK hκ ↦ ?_⟩
      let c := K / n ^ 2 / 2
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have hD : 0 < outgoingDiscriminant n K κ :=
        zero_lt_one.trans_le (one_le_outgoing_discriminant hK hκ)
      have hevent : ∀ᶠ x in 𝓝 κ, 0 < outgoingDiscriminant n K x :=
        ((contDiff_outgoing_discriminant n K (j := 0)).continuous.continuousAt.eventually
          (lt_mem_nhds hD))
      have heq : deriv (rootMonomial n K a b) =ᶠ[𝓝 κ]
          (fun x ↦ (-(a : ℝ) * c) * rootMonomial n K (a - 2) b x +
            (-(b : ℝ) * c) * rootMonomial n K (a - 1) (b - 1) x) :=
        hevent.mono fun _ hx ↦ deriv_root_monomial a b hx
      have hdiffA := contDiffAt_root_monomial (j := (j : WithTop ℕ∞)) (a - 2) b hD
      have hdiffB := contDiffAt_root_monomial (j := (j : WithTop ℕ∞)) (a - 1) (b - 1) hD
      rw [iteratedDeriv_succ', heq.iteratedDeriv_eq j,
        iteratedDeriv_fun_add (contDiffAt_const.mul hdiffA) (contDiffAt_const.mul hdiffB),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      calc
        _ ≤ |(-(a : ℝ) * c) * iteratedDeriv j (rootMonomial n K (a - 2) b) κ| +
            |(-(b : ℝ) * c) * iteratedDeriv j (rootMonomial n K (a - 1) (b - 1)) κ| :=
          abs_add_le _ _
        _ ≤ (|(a : ℝ)| * c) * (A * c ^ j) + (|(b : ℝ)| * c) * (B * c ^ j) := by
          simp only [abs_mul, abs_neg, abs_of_nonneg hc]
          exact add_le_add (mul_le_mul_of_nonneg_left (hboundA n K κ hK hκ) (by positivity))
            (mul_le_mul_of_nonneg_left (hboundB n K κ hK hκ) (by positivity))
        _ = _ := by rw [pow_succ]; ring

/-- Each outgoing-root derivative is bounded by its frequency scale times the corresponding
power of the normalized discriminant slope, uniformly on `κ ≤ 1`. -/
theorem abs_iteratedDeriv_outgoing_root_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n K κ : ℝ), 0 ≤ K → κ ≤ 1 →
      |iteratedDeriv j (outgoingRoot n K) κ| ≤ C * (K * |n⁻¹| / 2) * (K / n ^ 2 / 2) ^ j := by
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_root_monomial_le j 0 (-1) le_rfl (by decide)
  refine ⟨C, hC, fun n K κ hK hκ ↦ ?_⟩
  have heq : outgoingRoot n K = fun x ↦ (K / (2 * n)) * rootMonomial n K 0 (-1) x := by
    funext x
    simp only [outgoingRoot, rootMonomial, zpow_zero, zpow_neg_one, one_mul, div_mul_eq_div_div]
    rw [div_eq_mul_inv (K / 2 / n)]
  rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_div, abs_mul,
    abs_of_nonneg hK, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_inv]
  calc
    _ ≤ (K / (2 * |n|)) * (C * (K / n ^ 2 / 2) ^ j) :=
      mul_le_mul_of_nonneg_left (hbound n K κ hK hκ) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- Derivatives of the reciprocal quadratic linearization have the inverse temporal
frequency scale and the same slope cost per derivative, uniformly on `κ ≤ 1`. -/
theorem abs_iteratedDeriv_inv_outgoing_root_gap_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n K κ : ℝ), n ≠ 0 → 0 ≤ K → κ ≤ 1 →
      |iteratedDeriv j (fun x ↦ (n - 2 * (x - 1) * outgoingRoot n K x)⁻¹) κ| ≤
        C * |n⁻¹| * (K / n ^ 2 / 2) ^ j := by
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_root_monomial_le j (-1) 0 (by decide) le_rfl
  refine ⟨C, hC, fun n K κ hn hK hκ ↦ ?_⟩
  have hD : 0 < outgoingDiscriminant n K κ :=
    zero_lt_one.trans_le (one_le_outgoing_discriminant hK hκ)
  have heq : (fun x ↦ (n - 2 * (x - 1) * outgoingRoot n K x)⁻¹) =ᶠ[𝓝 κ]
      (fun x ↦ n⁻¹ * rootMonomial n K (-1) 0 x) := by
    filter_upwards [(contDiff_outgoing_discriminant n K (j := 0)).continuous.continuousAt.eventually
      (lt_mem_nhds hD)] with x hx
    rw [outgoing_root_gap hn (le_of_lt hx), mul_inv]
    simp only [rootMonomial, zpow_zero, zpow_neg_one, mul_one]
  rw [heq.iteratedDeriv_eq j, iteratedDeriv_const_mul_field, abs_mul]
  calc
    _ ≤ |n⁻¹| * (C * (K / n ^ 2 / 2) ^ j) :=
      mul_le_mul_of_nonneg_left (hbound n K κ hK hκ) (abs_nonneg _)
    _ = _ := by ring

private theorem outgoing_lattice_scales (P Λ : ℕ) (q : WaveLattice) :
    let n := quadValue q.1 / (P : ℝ)
    let K := planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P)
    let w := latticeWeight q
    0 ≤ K ∧ |n⁻¹| ≤ (P : ℝ) * w ∧
      K * |n⁻¹| / 2 ≤ (((Λ : ℝ) / P) ^ 2 * P) * w ^ 3 ∧
      K / n ^ 2 / 2 ≤ (Λ : ℝ) ^ 2 * w ^ 4 := by
  let n := quadValue q.1 / (P : ℝ)
  let K := planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P)
  let w := latticeWeight q
  change 0 ≤ K ∧ |n⁻¹| ≤ (P : ℝ) * w ∧
    K * |n⁻¹| / 2 ≤ (((Λ : ℝ) / P) ^ 2 * P) * w ^ 3 ∧
    K / n ^ 2 / 2 ≤ (Λ : ℝ) ^ 2 * w ^ 4
  have hw : 0 ≤ w := zero_le_one.trans (one_le_lattice_weight q)
  have hh : quadHeight q.1 ≤ w := by
    unfold w latticeWeight
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (by unfold quadHeight; positivity))
  have hn : |n⁻¹| ≤ (P : ℝ) * w :=
    (abs_inv_quadratic_temporal_frequency_le q.1 P).trans
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg P))
  have h₁ : |(q.1.1 : ℝ)| ≤ w := (le_add_of_nonneg_right (by positivity)).trans hh
  have h₂ : |(q.1.2 : ℝ)| ≤ w := by
    apply le_trans _ hh
    unfold quadHeight
    linarith only [abs_nonneg (q.1.1 : ℝ), abs_nonneg (q.1.2 : ℝ)]
  have hsq {x : ℝ} (hx : |x| ≤ w) : x ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hK₀ : 0 ≤ K := by unfold K planarNormSq; positivity
  have hK : K ≤ (2 * ((Λ : ℝ) / P) ^ 2) * w ^ 2 := by
    calc
      _ = ((Λ : ℝ) / P) ^ 2 * ((q.1.1 : ℝ) ^ 2 + (q.1.2 : ℝ) ^ 2) := by
        unfold K planarNormSq
        dsimp only
        ring
      _ ≤ ((Λ : ℝ) / P) ^ 2 * (w ^ 2 + w ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hsq h₁) (hsq h₂)) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨hK₀, hn, ?_, ?_⟩
  · calc
      _ ≤ ((2 * ((Λ : ℝ) / P) ^ 2) * w ^ 2) * ((P : ℝ) * w) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hK hn (abs_nonneg _) (by positivity)) zero_le_two
      _ = _ := by ring
  · have hdiv : ((Λ : ℝ) / P) ^ 2 * (P : ℝ) ^ 2 ≤ (Λ : ℝ) ^ 2 := by
      by_cases hP : (P : ℝ) = 0
      · simp only [hP, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sq_nonneg]
      · exact le_of_eq (by rw [← mul_pow, div_mul_cancel₀ _ hP])
    calc
      _ = K * |n⁻¹| ^ 2 / 2 := by rw [sq_abs, inv_pow, div_eq_mul_inv K]
      _ ≤ ((2 * ((Λ : ℝ) / P) ^ 2) * w ^ 2) * ((P : ℝ) * w) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hK (pow_le_pow_left₀ (abs_nonneg _) hn 2) (sq_nonneg _) (by positivity))
          zero_le_two
      _ = (((Λ : ℝ) / P) ^ 2 * (P : ℝ) ^ 2) * w ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- For every order `j`, the outgoing radial frequency has a uniform `κ ≤ 1`
derivative bound with lattice-weight exponent `4 * j + 3`. The constant depends only
on `j` and the fixed lattice scales `P` and `Λ`. -/
theorem abs_iteratedDeriv_outgoing_root_lattice_le (P Λ j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : WaveLattice) (κ : ℝ), q.1 ≠ 0 → κ ≤ 1 →
      |iteratedDeriv j (outgoingRoot (quadValue q.1 / (P : ℝ))
        (planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P))) κ| ≤
        C * latticeWeight q ^ (4 * j + 3) := by
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_outgoing_root_le j
  refine ⟨C * (((Λ : ℝ) / P) ^ 2 * P) * ((Λ : ℝ) ^ 2) ^ j, by positivity,
    fun q κ _ hκ ↦ ?_⟩
  let n := quadValue q.1 / (P : ℝ)
  let K := planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P)
  let w := latticeWeight q
  have hw : 0 ≤ w := zero_le_one.trans (one_le_lattice_weight q)
  obtain ⟨hK, _, hroot, hslope⟩ := outgoing_lattice_scales P Λ q
  change 0 ≤ K at hK
  change K * |n⁻¹| / 2 ≤ (((Λ : ℝ) / P) ^ 2 * P) * w ^ 3 at hroot
  change K / n ^ 2 / 2 ≤ (Λ : ℝ) ^ 2 * w ^ 4 at hslope
  calc
    _ ≤ C * (K * |n⁻¹| / 2) * (K / n ^ 2 / 2) ^ j := hbound n K κ hK hκ
    _ ≤ (C * ((((Λ : ℝ) / P) ^ 2 * P) * w ^ 3)) * ((Λ : ℝ) ^ 2 * w ^ 4) ^ j :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot hC)
        (pow_le_pow_left₀ (by positivity) hslope j) (by positivity) (by positivity)
    _ = _ := by
      change _ = _ * w ^ (4 * j + 3)
      rw [pow_add, pow_mul, mul_pow]
      ring

/-- For a nonzero angular label, the reciprocal of `n - 2 * (κ - 1) * μ`
has a uniform `κ ≤ 1` derivative bound with lattice-weight exponent `4 * j + 1`.
The constant depends only on the order and the fixed lattice scales. -/
theorem abs_iteratedDeriv_inv_outgoing_root_gap_lattice_le {P : ℕ} (hP : 0 < P) (Λ j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : WaveLattice) (κ : ℝ), q.1 ≠ 0 → κ ≤ 1 →
      let n := quadValue q.1 / (P : ℝ)
      let K := planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P)
      |iteratedDeriv j (fun x ↦ (n - 2 * (x - 1) * outgoingRoot n K x)⁻¹) κ| ≤
        C * latticeWeight q ^ (4 * j + 1) := by
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_inv_outgoing_root_gap_le j
  refine ⟨C * (P : ℝ) * ((Λ : ℝ) ^ 2) ^ j, by positivity, fun q κ hq hκ ↦ ?_⟩
  let n := quadValue q.1 / (P : ℝ)
  let K := planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P)
  let w := latticeWeight q
  have hw : 0 ≤ w := zero_le_one.trans (one_le_lattice_weight q)
  have hn₀ : n ≠ 0 := by
    have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
    exact div_ne_zero (fun h ↦ hq (quad_value_injective (h.trans hzero.symm)))
      (Nat.cast_ne_zero.mpr hP.ne')
  obtain ⟨hK, hn, _, hslope⟩ := outgoing_lattice_scales P Λ q
  change 0 ≤ K at hK
  change |n⁻¹| ≤ (P : ℝ) * w at hn
  change K / n ^ 2 / 2 ≤ (Λ : ℝ) ^ 2 * w ^ 4 at hslope
  calc
    _ ≤ C * |n⁻¹| * (K / n ^ 2 / 2) ^ j := hbound n K κ hn₀ hK hκ
    _ ≤ (C * ((P : ℝ) * w)) * ((Λ : ℝ) ^ 2 * w ^ 4) ^ j :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn hC)
        (pow_le_pow_left₀ (by positivity) hslope j) (by positivity) (by positivity)
    _ = _ := by
      change _ = _ * w ^ (4 * j + 1)
      rw [pow_add, pow_mul, pow_one, mul_pow]
      ring

end NLW
