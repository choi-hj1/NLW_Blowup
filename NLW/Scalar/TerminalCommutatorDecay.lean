module

public import NLW.Scalar.BackwardCommutators
public import NLW.Scalar.TerminalFieldTail

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import NLW.Scalar.TerminalForcing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay of the terminal smoothing commutator -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform ContDiff

local notation "ST" => ℝ × Space
local notation "τ" => (fun b : ℝ ↦ volume.restrict (Ioi b))
local notation "λ₀" => japaneseBracket

private theorem measurable_terminal_bracket : Measurable (λ₀ : Space → ℝ) :=
  lipschitzWith_japaneseBracket.continuous.measurable

private theorem memLp_terminal_shift_of_norm_le {b : ℝ}
    {K : ST × Space → ℂ} {g : ST → ℂ} {B : Space → ℝ}
    (hK : Measurable K) (hg : Measurable g) (hg₂ : MemLp g 2 ((τ b).prod volume))
    (hB : Integrable B) (hB₀ : ∀ η, 0 ≤ B η)
    (hdom : ∀ᵐ a ∂τ b, ∀ ξ η, ‖K ((a, ξ), η)‖ ≤ B η * ‖g (a, ξ - η)‖) :
    MemLp (fun x ↦ ∫ η, K (x, η)) 2 ((τ b).prod volume) := by
  have hout : Measurable (fun x ↦ ∫ η, K (x, η)) :=
    hK.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨hgSlice, hgNorm⟩ := (memLp_two_prod_iff_slice hg).mp hg₂
  have hs : ∀ᵐ a ∂τ b,
      MemLp (fun ξ ↦ ∫ η, K ((a, ξ), η)) 2 volume ∧
      lpNorm (fun ξ ↦ ∫ η, K ((a, ξ), η)) 2 volume ≤
        (∫ η, B η) * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume := by
    filter_upwards [hgSlice, hdom] with a ha hd
    have hm : Measurable (fun z : Space × Space ↦ K ((a, z.1), z.2)) :=
      hK.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (memLp_integral_of_norm_le_shift (μ := volume)
      (K := fun ξ η ↦ K ((a, ξ), η)) hm.aestronglyMeasurable hB (.of_forall hB₀) ha
      (.of_forall fun ξ ↦ .of_forall (hd ξ))).2
  exact (memLp_two_prod_iff_slice hout).mpr ⟨hs.mono fun _ ha ↦ ha.1,
    hgNorm.of_le_mul (c := ∫ η, B η) (measurable_lpNorm_slice hout 2).aestronglyMeasurable
      (hs.mono fun _ ha ↦ by simpa only [Real.norm_of_nonneg lpNorm_nonneg] using ha.2)⟩

private theorem terminal_shift_bracket_bounds {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {ξ η : Space} (ht : min (λ₀ ξ) (λ₀ (ξ - η)) ≤ (s ^ 5)⁻¹) :
    max (λ₀ ξ) (λ₀ (ξ - η)) ≤ 2 * (s ^ 5)⁻¹ * λ₀ η := by
  have h₁ : λ₀ ξ ≤ λ₀ (ξ - η) + ‖η‖ := by
    simpa only [sub_add_cancel] using japaneseBracket_add_le (ξ - η) η
  have h₂ : λ₀ (ξ - η) ≤ λ₀ ξ + ‖η‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using japaneseBracket_add_le ξ (-η)
  have hdiff : max (λ₀ ξ) (λ₀ (ξ - η)) ≤ min (λ₀ ξ) (λ₀ (ξ - η)) + ‖η‖ := by
    rcases le_total (λ₀ ξ) (λ₀ (ξ - η)) with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact h₂
    · rw [max_eq_left h, min_eq_right h]
      exact h₁
  have hi : 1 ≤ (s ^ 5)⁻¹ :=
    (one_le_inv₀ (pow_pos hs _)).2 (pow_le_one₀ hs.le hs₁)
  have hj := one_le_japaneseBracket η
  have hprod₁ := le_mul_of_one_le_right (zero_le_one.trans hi) hj
  have hprod₂ := le_mul_of_one_le_left (japaneseBracket_pos η).le hi
  linarith only [hdiff, ht, norm_le_japaneseBracket η, hprod₁, hprod₂]

private theorem terminal_shift_large_of_transition {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {ξ η : Space} (hout : (s ^ 4)⁻¹ ≤ max (λ₀ ξ) (λ₀ (ξ - η)))
    (hin : λ₀ (ξ - η) < (s ^ 4)⁻¹ / 2) :
    s⁻¹ ≤ 2 * λ₀ η := by
  have hs4 : s ^ 4 ≤ s := by
    calc
      s ^ 4 = s ^ 3 * s := pow_succ s 3
      _ ≤ s := mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le hs₁)
  have hi : s⁻¹ ≤ (s ^ 4)⁻¹ := inv_anti₀ (pow_pos hs 4) hs4
  have hξ : (s ^ 4)⁻¹ ≤ λ₀ ξ :=
    (le_max_iff.mp hout).resolve_right (by linarith only [hin, inv_pos.mpr (pow_pos hs 4)])
  have hadd : λ₀ ξ ≤ λ₀ (ξ - η) + ‖η‖ := by
    simpa only [sub_add_cancel] using japaneseBracket_add_le (ξ - η) η
  linarith only [hi, hξ, hadd, hin, norm_le_japaneseBracket η]

private theorem terminal_weighted_shift_symbol_le {n d : ℕ} {ξ η : Space}
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hupper : min (λ₀ ξ) (λ₀ (ξ - η)) ≤ (s ^ 5)⁻¹) :
    λ₀ ξ ^ n * (max (λ₀ ξ) (λ₀ (ξ - η)) ^ d * λ₀ (ξ - η)) ≤
      (2 : ℝ) ^ (n + d + 1) * s ^ (-(5 * ((n + d + 1 : ℕ) : ℝ))) *
        λ₀ η ^ (n + d + 1) := by
  let j := n + d + 1
  let L := max (λ₀ ξ) (λ₀ (ξ - η))
  have hL : 0 ≤ L := (japaneseBracket_pos ξ).le.trans (le_max_left _ _)
  calc
    _ ≤ L ^ n * (L ^ d * L) :=
      mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos ξ).le (le_max_left _ _) n)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hL _))
        (mul_nonneg (pow_nonneg hL _) (japaneseBracket_pos _).le) (pow_nonneg hL _)
    _ = L ^ j := by dsimp only [j]; rw [pow_succ, pow_add, mul_assoc]
    _ ≤ (2 * (s ^ 5)⁻¹ * λ₀ η) ^ j :=
      pow_le_pow_left₀ hL (terminal_shift_bracket_bounds hs hs₁ hupper) _
    _ = _ := by
      change _ = (2 : ℝ) ^ j * s ^ (-(5 * (j : ℝ))) * λ₀ η ^ j
      rw [mul_pow, mul_pow, Real.rpow_neg hs.le, Real.rpow_mul hs.le, Real.rpow_natCast,
        inv_pow, show s ^ (5 : ℝ) = s ^ (5 : ℕ) from Real.rpow_natCast s 5]

/-- A coefficient Fourier shift with a bounded transition factor and a
differential symbol of order d gives rapid decay at every output order.
The input may have spatial order minus one and needs rapid time decay only
above half the lower transition threshold. The coefficient estimate costs
half a power of the scale per Fourier moment. -/
theorem scalar_tail_decay_terminal_transition_shift
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    (h₁ : ∀ᵐ a ∂τ b, H a ≤ 1)
    {c u : ST → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hcoef : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ η,
      ‖c (a, η)‖ ≤ C * H a ^ (-((j : ℝ) / 2)) * (λ₀ η ^ j)⁻¹)
    (hu₂ : MemLp (fun x ↦ (λ₀ x.2)⁻¹ • u x) 2 ((τ b).prod volume))
    (hhigh : scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u x)))
    {P : ℝ → Space → Space → ℂ}
    (hP : Measurable (fun z : ST × Space ↦ P z.1.1 z.1.2 z.2))
    {D : ℝ} (hD : 0 ≤ D) (d n : ℕ)
    (horder : ∀ a ξ ζ, ‖P a ξ ζ‖ ≤ D * max (λ₀ ξ) (λ₀ ζ) ^ d)
    (hsupp : ∀ a ξ ζ, P a ξ ζ ≠ 0 →
      (H a ^ 4)⁻¹ ≤ max (λ₀ ξ) (λ₀ ζ) ∧ min (λ₀ ξ) (λ₀ ζ) ≤ (H a ^ 5)⁻¹) :
    scalarTailDecay H λ₀ n b volume (fun x ↦
      backwardFourierShift volume (fun η ↦ c (x.1, η)) (P x.1) (fun ξ ↦ u (x.1, ξ)) x.2) := by
  intro m hm
  let j := n + d + 1
  let k := ⌈2 * m + 11 * (j : ℝ) + 5⌉₊
  let l := j + 5 + k
  let M := m + 5 * (j : ℝ) + (l : ℝ) / 2
  obtain ⟨C, hC, hcBound⟩ := hcoef l
  have hM : 0 < M := by dsimp only [M]; positivity
  let A : Set ST := {x | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}
  let v : ST → ℂ := fun x ↦ (λ₀ x.2)⁻¹ • u x
  let g : ST → ℂ := A.indicator (fun x ↦ H x.1 ^ (-M) • v x) + Aᶜ.indicator v
  let B : Space → ℝ := fun η ↦ D * C * (2 : ℝ) ^ (j + k) * λ₀ η ^ (-5 : ℤ)
  let K : ST × Space → ℂ := fun z ↦ (H z.1.1 ^ (-m) * λ₀ z.1.2 ^ n) •
    (P z.1.1 z.1.2 (z.1.2 - z.2) * (c (z.1.1, z.2) * u (z.1.1, z.1.2 - z.2)))
  have hj := measurable_terminal_bracket
  have hA : MeasurableSet A := measurableSet_le
    (((hH.comp measurable_fst).pow_const (4 : ℕ)).inv.div_const 2)
    (hj.comp measurable_snd)
  have hv : Measurable v := ((hj.comp measurable_snd).inv).smul hu
  have hg : Measurable g :=
    ((((hH.comp measurable_fst).pow_const (-M)).smul hv).indicator hA).add (hv.indicator hA.compl)
  have hg₂ : MemLp g 2 ((τ b).prod volume) := by
    have heq : A.indicator (fun x ↦ H x.1 ^ (-M) • v x) =
        fun x ↦ (H x.1 ^ (-M) * λ₀ x.2 ^ 0) • A.indicator v x := by
      funext x
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx, pow_zero, mul_one]
      · simp only [indicator_of_notMem hx, smul_zero]
    have hpart : MemLp (A.indicator (fun x ↦ H x.1 ^ (-M) • v x)) 2 ((τ b).prod volume) := by
      rw [heq]
      exact hhigh M hM
    exact hpart.add (hu₂.indicator hA.compl.nullMeasurableSet)
  have hK : Measurable K := by
    apply (((hH.comp measurable_fst.fst).pow_const (-m)).mul
        ((hj.comp measurable_fst.snd).pow_const n)).smul
    exact (hP.comp (measurable_fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))))
  have hB : Integrable B := integrable_weyl_moment_majorant.const_mul _
  have hB₀ (η : Space) : 0 ≤ B η :=
    mul_nonneg (mul_nonneg (mul_nonneg hD hC) (pow_nonneg zero_le_two _))
      (zpow_nonneg (japaneseBracket_pos η).le _)
  have hdom : ∀ᵐ a ∂τ b, ∀ ξ η, ‖K ((a, ξ), η)‖ ≤ B η * ‖g (a, ξ - η)‖ := by
    filter_upwards [h₁, hcBound] with a ha hca
    intro ξ η
    by_cases hp : P a ξ (ξ - η) = 0
    · simpa only [K, hp, zero_mul, smul_zero, norm_zero] using
        mul_nonneg (hB₀ η) (norm_nonneg (g (a, ξ - η)))
    obtain ⟨hlower, hupper⟩ := hsupp a ξ (ξ - η) hp
    have hjη := japaneseBracket_pos η
    have hξ := japaneseBracket_pos ξ
    have hξη := japaneseBracket_pos (ξ - η)
    have hHa := hpos a
    have hvEq : ‖u (a, ξ - η)‖ = λ₀ (ξ - η) * ‖v (a, ξ - η)‖ := by
      rw [show ‖v (a, ξ - η)‖ = (λ₀ (ξ - η))⁻¹ * ‖u (a, ξ - η)‖ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos _).le)]]
      rw [← mul_assoc, mul_inv_cancel₀ (japaneseBracket_pos _).ne', one_mul]
    have hbase : ‖K ((a, ξ), η)‖ ≤
        (D * C * (2 : ℝ) ^ j * (λ₀ η ^ j * (λ₀ η ^ l)⁻¹)) *
          H a ^ (-M) * ‖v (a, ξ - η)‖ := by
      dsimp only [K, Prod.fst, Prod.snd]
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (hpos a).le _) (pow_nonneg (japaneseBracket_pos ξ).le _)),
        norm_mul, norm_mul, hvEq]
      calc
        _ ≤ (H a ^ (-m) * λ₀ ξ ^ n) *
          ((D * max (λ₀ ξ) (λ₀ (ξ - η)) ^ d) *
            ((C * H a ^ (-((l : ℝ) / 2)) * (λ₀ η ^ l)⁻¹) *
              (λ₀ (ξ - η) * ‖v (a, ξ - η)‖))) := by
          gcongr
          · exact horder _ _ _
          · exact hca _
        _ = (λ₀ ξ ^ n * (max (λ₀ ξ) (λ₀ (ξ - η)) ^ d * λ₀ (ξ - η))) *
          (D * C * (H a ^ (-m) * H a ^ (-((l : ℝ) / 2))) *
            (λ₀ η ^ l)⁻¹ * ‖v (a, ξ - η)‖) := by ring
        _ ≤ ((2 : ℝ) ^ j * H a ^ (-(5 * (j : ℝ))) * λ₀ η ^ j) *
          (D * C * (H a ^ (-m) * H a ^ (-((l : ℝ) / 2))) *
            (λ₀ η ^ l)⁻¹ * ‖v (a, ξ - η)‖) :=
          mul_le_mul_of_nonneg_right (terminal_weighted_shift_symbol_le (hpos a) ha hupper)
            (by positivity)
        _ = _ := by
          rw [show -M = -(5 * (j : ℝ)) + -m + -((l : ℝ) / 2) by dsimp only [M]; ring,
            Real.rpow_add (hpos a), Real.rpow_add (hpos a)]
          ring
    have hdec : λ₀ η ^ j * (λ₀ η ^ l)⁻¹ * λ₀ η ^ k = λ₀ η ^ (-5 : ℤ) := by
      have he : (j : ℤ) + -(l : ℤ) + (k : ℤ) = -5 := by
        dsimp only [l]
        push_cast
        ring
      rw [← zpow_natCast (λ₀ η) j, ← zpow_natCast (λ₀ η) l, ← zpow_natCast (λ₀ η) k,
        ← zpow_neg, ← zpow_add₀ hjη.ne', ← zpow_add₀ hjη.ne', he]
    have hcost : 0 ≤ D * C * (2 : ℝ) ^ j * (λ₀ η ^ j * (λ₀ η ^ l)⁻¹) := by positivity
    have hmass : (D * C * (2 : ℝ) ^ j * (λ₀ η ^ j * (λ₀ η ^ l)⁻¹)) *
        (2 * λ₀ η) ^ k = B η := by
      dsimp only [B]
      rw [pow_add, mul_pow, ← hdec]
      ring
    by_cases hin : (a, ξ - η) ∈ A
    · have hgEq : ‖g (a, ξ - η)‖ = H a ^ (-M) * ‖v (a, ξ - η)‖ := by
        simp only [g, Pi.add_apply, indicator_of_mem hin,
          indicator_of_notMem (show (a, ξ - η) ∉ Aᶜ from fun h ↦ h hin), add_zero,
          norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos a).le _)]
      have hfac : D * C * (2 : ℝ) ^ j * (λ₀ η ^ j * (λ₀ η ^ l)⁻¹) ≤ B η := by
        rw [← hmass]
        apply le_mul_of_one_le_right hcost (one_le_pow₀ _)
        linarith only [one_le_japaneseBracket η]
      rw [hgEq]
      exact hbase.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (hpos a).le _)) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _))
    · have hin' : λ₀ (ξ - η) < (H a ^ 4)⁻¹ / 2 := lt_of_not_ge hin
      have hlarge := terminal_shift_large_of_transition (hpos a) ha hlower hin'
      have hMk : M ≤ (k : ℝ) := by
        have hk : 2 * m + 11 * (j : ℝ) + 5 ≤ (k : ℝ) := Nat.le_ceil _
        dsimp only [M, l]
        push_cast
        linarith only [hk]
      have ht : H a ^ (-M) ≤ (2 * λ₀ η) ^ k := by
        calc
          _ ≤ H a ^ (-(k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (hpos a) ha (neg_le_neg hMk)
          _ = ((H a)⁻¹) ^ k := by rw [Real.rpow_neg (hpos a).le, Real.rpow_natCast, inv_pow]
          _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr (hpos a).le) hlarge k
      have hgEq : g (a, ξ - η) = v (a, ξ - η) := by
        simp only [g, Pi.add_apply, indicator_of_notMem hin,
          indicator_of_mem (show (a, ξ - η) ∈ Aᶜ from hin), zero_add]
      exact hbase.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hcost) (norm_nonneg _)).trans_eq (by rw [hmass, hgEq]))
  simpa only [K, backwardFourierShift, integral_smul] using
    memLp_terminal_shift_of_norm_le hK hg hg₂ hB hB₀ hdom

private theorem terminal_bracket_max_le_mul_min (ξ η : Space) :
    max (λ₀ ξ) (λ₀ (ξ - η)) ≤ (2 * λ₀ η) * min (λ₀ ξ) (λ₀ (ξ - η)) := by
  have h₁ : λ₀ ξ ≤ (2 * λ₀ η) * λ₀ (ξ - η) := by
    simpa only [sub_add_cancel] using japaneseBracket_add_le_mul (ξ - η) η
  have h₂ : λ₀ (ξ - η) ≤ (2 * λ₀ η) * λ₀ ξ := by
    simpa only [sub_eq_add_neg, japaneseBracket_neg] using japaneseBracket_add_le_mul ξ (-η)
  rcases le_total (λ₀ ξ) (λ₀ (ξ - η)) with h | h
  · rwa [max_eq_right h, min_eq_left h]
  · rwa [max_eq_left h, min_eq_right h]

/-- The Fourier kernel truncation error, on either side of a coefficient
shift, gives all terminal orders from input of spatial order minus one.
Polynomial differential factors and tails of the coefficient multiplication
are included in the estimate. The symbol envelope is at the smaller of the
input and output brackets, as holds for the difference of two error symbols. -/
theorem scalar_tail_decay_terminal_smoothing_shift
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    (h₁ : ∀ᵐ a ∂τ b, H a ≤ 1)
    {c u : ST → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hcoef : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ η,
      ‖c (a, η)‖ ≤ C * H a ^ (-((j : ℝ) / 2)) * (λ₀ η ^ j)⁻¹)
    (hu₂ : MemLp (fun x ↦ (λ₀ x.2)⁻¹ • u x) 2 ((τ b).prod volume))
    {P : ℝ → Space → Space → ℂ}
    (hP : Measurable (fun z : ST × Space ↦ P z.1.1 z.1.2 z.2)) (d n : ℕ)
    (herror : ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ a ∂τ b, ∀ ξ ζ,
      ‖P a ξ ζ‖ ≤ E * H a ^ (N : ℝ) * max (λ₀ ξ) (λ₀ ζ) ^ d *
        (min (λ₀ ξ) (λ₀ ζ) ^ j)⁻¹) :
    scalarTailDecay H λ₀ n b volume (fun x ↦
      backwardFourierShift volume (fun η ↦ c (x.1, η)) (P x.1) (fun ξ ↦ u (x.1, ξ)) x.2) := by
  intro m hm
  let j := n + d + 1
  let l := j + 5
  let N := ⌈m + (l : ℝ) / 2⌉₊
  obtain ⟨C, hC, hcBound⟩ := hcoef l
  obtain ⟨E, hE, heBound⟩ := herror N j
  let v : ST → ℂ := fun x ↦ (λ₀ x.2)⁻¹ • u x
  let B : Space → ℝ := fun η ↦ E * C * (2 : ℝ) ^ j * λ₀ η ^ (-5 : ℤ)
  let K : ST × Space → ℂ := fun z ↦ (H z.1.1 ^ (-m) * λ₀ z.1.2 ^ n) •
    (P z.1.1 z.1.2 (z.1.2 - z.2) * (c (z.1.1, z.2) * u (z.1.1, z.1.2 - z.2)))
  have hv : Measurable v := ((measurable_terminal_bracket.comp measurable_snd).inv).smul hu
  have hK : Measurable K := by
    apply (((hH.comp measurable_fst.fst).pow_const (-m)).mul
        ((measurable_terminal_bracket.comp measurable_fst.snd).pow_const n)).smul
    exact (hP.comp (measurable_fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))))
  have hB : Integrable B := integrable_weyl_moment_majorant.const_mul _
  have hB₀ (η : Space) : 0 ≤ B η :=
    mul_nonneg (mul_nonneg (mul_nonneg hE hC) (pow_nonneg zero_le_two _))
      (zpow_nonneg (japaneseBracket_pos η).le _)
  have hdom : ∀ᵐ a ∂τ b, ∀ ξ η, ‖K ((a, ξ), η)‖ ≤ B η * ‖v (a, ξ - η)‖ := by
    filter_upwards [h₁, hcBound, heBound] with a ha hca hea
    intro ξ η
    let L := max (λ₀ ξ) (λ₀ (ξ - η))
    let S := min (λ₀ ξ) (λ₀ (ξ - η))
    have hξ := japaneseBracket_pos ξ
    have hη := japaneseBracket_pos η
    have hζ := japaneseBracket_pos (ξ - η)
    have hHa := hpos a
    have hL : 0 ≤ L := hξ.le.trans (le_max_left _ _)
    have hS : 0 < S := lt_min hξ hζ
    have hvEq : ‖u (a, ξ - η)‖ = λ₀ (ξ - η) * ‖v (a, ξ - η)‖ := by
      rw [show ‖v (a, ξ - η)‖ = (λ₀ (ξ - η))⁻¹ * ‖u (a, ξ - η)‖ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ.le)]]
      rw [← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul]
    have hspace : λ₀ ξ ^ n * L ^ d * λ₀ (ξ - η) * (S ^ j)⁻¹ ≤ (2 * λ₀ η) ^ j := by
      calc
        _ ≤ L ^ j * (S ^ j)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg hS.le _))
          change _ ≤ L ^ (n + d + 1)
          rw [pow_succ, pow_add]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hξ.le (le_max_left _ _) n) (pow_nonneg hL _))
            (le_max_right _ _) hζ.le (mul_nonneg (pow_nonneg hL _) (pow_nonneg hL _))
        _ ≤ _ := by
          have h := pow_le_pow_left₀ hL (terminal_bracket_max_le_mul_min ξ η) j
          rw [mul_pow] at h
          exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (pow_nonneg hS.le _))).trans_eq
            (by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hS.ne'), mul_one])
    have htime : H a ^ (-m) * H a ^ (N : ℝ) * H a ^ (-((l : ℝ) / 2)) ≤ 1 := by
      rw [← Real.rpow_add hHa, ← Real.rpow_add hHa, ← Real.rpow_zero (H a)]
      exact Real.rpow_le_rpow_of_exponent_ge hHa ha (by linarith only [Nat.le_ceil (m + (l : ℝ) / 2)])
    have hdec : λ₀ η ^ j * (λ₀ η ^ l)⁻¹ = λ₀ η ^ (-5 : ℤ) := by
      rw [← zpow_natCast (λ₀ η) j, ← zpow_natCast (λ₀ η) l,
        ← zpow_neg, ← zpow_add₀ hη.ne']
      congr 1
      dsimp only [l]
      push_cast
      ring
    dsimp only [K, Prod.fst, Prod.snd]
    rw [norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hHa.le _) (pow_nonneg hξ.le _)), norm_mul, norm_mul, hvEq]
    calc
      _ ≤ (H a ^ (-m) * λ₀ ξ ^ n) *
          ((E * H a ^ (N : ℝ) * L ^ d * (S ^ j)⁻¹) *
            ((C * H a ^ (-((l : ℝ) / 2)) * (λ₀ η ^ l)⁻¹) *
              (λ₀ (ξ - η) * ‖v (a, ξ - η)‖))) := by
          gcongr
          · exact hea ξ (ξ - η)
          · exact hca η
      _ = (H a ^ (-m) * H a ^ (N : ℝ) * H a ^ (-((l : ℝ) / 2))) *
          (λ₀ ξ ^ n * L ^ d * λ₀ (ξ - η) * (S ^ j)⁻¹) *
          (E * C * (λ₀ η ^ l)⁻¹ * ‖v (a, ξ - η)‖) := by ring
      _ ≤ 1 * (2 * λ₀ η) ^ j * (E * C * (λ₀ η ^ l)⁻¹ * ‖v (a, ξ - η)‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul htime hspace (by positivity) zero_le_one)
          (by positivity)
      _ = _ := by dsimp only [B]; rw [one_mul, mul_pow, ← hdec]; ring
  simpa only [K, backwardFourierShift, integral_smul] using
    memLp_terminal_shift_of_norm_le hK hv hu₂ hB hB₀ hdom

/-- The two direct time-derivative terms in the commutator use the transition
cutoff on a single frequency. Spatial differentiation costs at most
five powers of the inverse scale per derivative, including the derivative
needed to pass from spatial order minus one to order zero. -/
theorem scalar_tail_decay_terminal_transition_multiplier
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    {p : ST → ℝ} (hp : Measurable p) {B : ℝ} (hB : ∀ x, ‖p x‖ ≤ B)
    (hsupp : ∀ x, p x ≠ 0 → (H x.1 ^ 4)⁻¹ ≤ λ₀ x.2 ∧ λ₀ x.2 ≤ (H x.1 ^ 5)⁻¹)
    {u : ST → ℂ}
    (hhigh : scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u x))) (n : ℕ) :
    scalarTailDecay H λ₀ n b volume (fun x ↦ p x • u x) := by
  let A : Set ST := {x | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}
  let v : ST → ℂ := fun x ↦ (λ₀ x.2)⁻¹ • u x
  let q : ST → ℝ := fun x ↦ λ₀ x.2 ^ (n + 1) * p x
  have hq : Measurable q := ((measurable_terminal_bracket.comp measurable_snd).pow_const _).mul hp
  have hqB (x : ST) : ‖q x‖ ≤ B * H x.1 ^ (-(5 * ((n + 1 : ℕ) : ℝ))) := by
    have hB₀ := (norm_nonneg _).trans (hB x)
    have hh := hpos x.1
    by_cases hx : p x = 0
    · simpa only [q, hx, mul_zero, norm_zero] using
        mul_nonneg hB₀ (Real.rpow_nonneg hh.le _)
    have hBracket := japaneseBracket_pos x.2
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hBracket.le _)]
    calc
      _ ≤ ((H x.1 ^ 5)⁻¹) ^ (n + 1) * B :=
        mul_le_mul (pow_le_pow_left₀ hBracket.le (hsupp x hx).2 _) (hB x)
          (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr (pow_nonneg hh.le _)) _)
      _ = _ := by
        rw [mul_comm, Real.rpow_neg hh.le, Real.rpow_mul hh.le, Real.rpow_natCast,
          inv_pow, show H x.1 ^ (5 : ℝ) = H x.1 ^ (5 : ℕ) from Real.rpow_natCast _ 5]
  have hsmul := hhigh.smul_of_norm_le_inv_rpow hH hpos hq.aestronglyMeasurable
    (show 0 ≤ 5 * ((n + 1 : ℕ) : ℝ) by positivity) (.of_forall hqB)
  intro m hm
  apply (hsmul m hm).ae_eq
  refine .of_forall fun x ↦ ?_
  change (H x.1 ^ (-m) * λ₀ x.2 ^ 0) • (q x • A.indicator v x) =
    (H x.1 ^ (-m) * λ₀ x.2 ^ n) • (p x • u x)
  by_cases hx : p x = 0
  · simp only [q, hx, mul_zero, zero_smul, smul_zero]
  have hA : x ∈ A := by
    change (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2
    have hle := (hsupp x hx).1
    linarith only [hle, inv_pos.mpr (pow_pos (hpos x.1) 4)]
  simp only [indicator_of_mem hA, q, v, pow_zero, mul_one, smul_smul]
  congr 1
  rw [pow_succ, show (λ₀ x.2 ^ n * λ₀ x.2 * p x) * (λ₀ x.2)⁻¹ =
      λ₀ x.2 ^ n * p x * (λ₀ x.2 * (λ₀ x.2)⁻¹) by ring,
    mul_inv_cancel₀ (japaneseBracket_pos _).ne', mul_one, mul_assoc]

/-- For one differential term with a Fourier coefficient, the input minus
output multiplier difference gives the bracket with the spatial smoothing
operator. The regular part uses the two constant regions of the smoothing
symbol and the error part uses the Fourier kernel truncation estimates.
Convolution with the Fourier transform of the final fixed cutoff preserves
the resulting terminal decay. -/
theorem scalar_tail_decay_terminal_cutoff_bracket
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    (h₁ : ∀ᵐ a ∂τ b, H a ≤ 1)
    {c u : ST → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hcoef : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ η,
      ‖c (a, η)‖ ≤ C * H a ^ (-((j : ℝ) / 2)) * (λ₀ η ^ j)⁻¹)
    (hu₂ : MemLp (fun x ↦ (λ₀ x.2)⁻¹ • u x) 2 ((τ b).prod volume))
    (hhigh : scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u x)))
    {r : ℝ → Space → Space → ℂ}
    (hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
    {D : ℝ} (hD : 0 ≤ D) (d n : ℕ)
    (horder : ∀ a ξ ζ, ‖r a ξ ζ‖ ≤ D * max (λ₀ ξ) (λ₀ ζ) ^ d)
    {p e : ST → ℂ} (hp : Measurable p) (he : Measurable e)
    {B : ℝ} (hB : 0 ≤ B) (hpB : ∀ x, ‖p x‖ ≤ B)
    (hplo : ∀ x, λ₀ x.2 < (H x.1 ^ 4)⁻¹ → p x = 1)
    (hphi : ∀ x, (H x.1 ^ 5)⁻¹ < λ₀ x.2 → p x = 0)
    (herror : ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ a ∂τ b, ∀ ξ,
      ‖e (a, ξ)‖ ≤ E * H a ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    scalarTailDecay H λ₀ n b volume (fun x ↦ complexConvolution (𝓕 χ) (fun ξ ↦
      backwardFourierShift volume (fun η ↦ c (x.1, η))
        (fun y z ↦ r x.1 y z * (p (x.1, z) - p (x.1, y))) (fun η ↦ u (x.1, η)) ξ +
      backwardFourierShift volume (fun η ↦ c (x.1, η))
        (fun y z ↦ r x.1 y z * (e (x.1, z) - e (x.1, y))) (fun η ↦ u (x.1, η)) ξ) x.2) := by
  let P (s : ST → ℂ) (a : ℝ) (ξ ζ : Space) := r a ξ ζ * (s (a, ζ) - s (a, ξ))
  let f (s : ST → ℂ) (x : ST) :=
    backwardFourierShift volume (fun η ↦ c (x.1, η)) (P s x.1) (fun η ↦ u (x.1, η)) x.2
  have hP {s : ST → ℂ} (hs : Measurable s) :
      Measurable (fun z : ST × Space ↦ P s z.1.1 z.1.2 z.2) :=
    hr.mul ((hs.comp (measurable_fst.fst.prodMk measurable_snd)).sub (hs.comp measurable_fst))
  have hfm {s : ST → ℂ} (hs : Measurable s) : Measurable (f s) := by
    unfold f backwardFourierShift
    have hKernel := ((hP hs).comp (measurable_fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))))
    exact hKernel.stronglyMeasurable.integral_prod_right'.measurable
  have hpDecay : scalarTailDecay H λ₀ n b volume (f p) := by
    apply scalar_tail_decay_terminal_transition_shift hH hpos h₁ hc hu hcoef hu₂ hhigh
      (hP hp) (mul_nonneg hD (add_nonneg hB hB)) d n
    · intro a ξ ζ
      rw [norm_mul]
      have hdiff := (norm_sub_le (p (a, ζ)) (p (a, ξ))).trans
        (add_le_add (hpB (a, ζ)) (hpB (a, ξ)))
      exact (mul_le_mul (horder a ξ ζ) hdiff (norm_nonneg _)
        ((norm_nonneg _).trans (horder a ξ ζ))).trans_eq (by ring)
    · intro a ξ ζ hnon
      constructor
      · by_contra! hh
        rw [show P p a ξ ζ = 0 by unfold P; rw [hplo (a, ξ) ((le_max_left _ _).trans_lt hh),
          hplo (a, ζ) ((le_max_right _ _).trans_lt hh), sub_self, mul_zero]] at hnon
        exact hnon rfl
      · by_contra! hh
        rw [show P p a ξ ζ = 0 by unfold P; rw [hphi (a, ξ) (hh.trans_le (min_le_left _ _)),
          hphi (a, ζ) (hh.trans_le (min_le_right _ _)), sub_self, mul_zero]] at hnon
        exact hnon rfl
  have heDecay : scalarTailDecay H λ₀ n b volume (f e) := by
    apply scalar_tail_decay_terminal_smoothing_shift hH hpos h₁ hc hu hcoef hu₂ (hP he) d n
    intro N j
    obtain ⟨E, hE, hEb⟩ := herror N j
    refine ⟨D * (E + E), mul_nonneg hD (add_nonneg hE hE), ?_⟩
    filter_upwards [hEb] with a ha
    intro ξ ζ
    have hb (z : Space) (hz : min (λ₀ ξ) (λ₀ ζ) ≤ λ₀ z) :
        ‖e (a, z)‖ ≤ E * H a ^ (N : ℝ) * (min (λ₀ ξ) (λ₀ ζ) ^ j)⁻¹ :=
      (ha z).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos (lt_min (japaneseBracket_pos ξ) (japaneseBracket_pos ζ)) _)
          (pow_le_pow_left₀ (le_of_lt (lt_min (japaneseBracket_pos ξ) (japaneseBracket_pos ζ))) hz _))
        (mul_nonneg hE (Real.rpow_nonneg (hpos a).le _)))
    rw [norm_mul]
    refine (mul_le_mul (horder a ξ ζ)
      ((norm_sub_le (e (a, ζ)) (e (a, ξ))).trans
        (add_le_add (hb ζ (min_le_right _ _)) (hb ξ (min_le_left _ _))))
      (norm_nonneg _) ((norm_nonneg _).trans (horder a ξ ζ))).trans_eq ?_
    ring
  exact (hpDecay.add heDecay).smooth_cutoff_fourier hH hpos ((hfm hp).add (hfm he)) hχ hχc

/-- A first time derivative of the smoothing multiplier followed by a spatial
differential term has all terminal orders. This accounts for the one-sided
Fourier coefficient shift in the commutator expansion. -/
theorem scalar_tail_decay_terminal_one_sided_shift
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    (h₁ : ∀ᵐ a ∂τ b, H a ≤ 1)
    {c u : ST → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hcoef : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ η,
      ‖c (a, η)‖ ≤ C * H a ^ (-((j : ℝ) / 2)) * (λ₀ η ^ j)⁻¹)
    (hu₂ : MemLp (fun x ↦ (λ₀ x.2)⁻¹ • u x) 2 ((τ b).prod volume))
    (hhigh : scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u x)))
    {r : ℝ → Space → Space → ℂ}
    (hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
    {D : ℝ} (hD : 0 ≤ D) (d n : ℕ)
    (horder : ∀ a ξ ζ, ‖r a ξ ζ‖ ≤ D * max (λ₀ ξ) (λ₀ ζ) ^ d)
    {p e : ST → ℂ} (hp : Measurable p) (he : Measurable e)
    {B : ℝ} (hB : 0 ≤ B) (hpB : ∀ x, ‖p x‖ ≤ B)
    (hpsupp : ∀ x, p x ≠ 0 → (H x.1 ^ 4)⁻¹ ≤ λ₀ x.2 ∧ λ₀ x.2 ≤ (H x.1 ^ 5)⁻¹)
    (herror : ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ a ∂τ b, ∀ ξ,
      ‖e (a, ξ)‖ ≤ E * H a ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹) :
    scalarTailDecay H λ₀ n b volume (fun x ↦
      backwardFourierShift volume (fun η ↦ c (x.1, η))
        (fun y z ↦ r x.1 y z * p (x.1, z)) (fun η ↦ u (x.1, η)) x.2 +
      backwardFourierShift volume (fun η ↦ c (x.1, η))
        (fun y z ↦ r x.1 y z * e (x.1, z)) (fun η ↦ u (x.1, η)) x.2) := by
  let P (s : ST → ℂ) (a : ℝ) (ξ ζ : Space) := r a ξ ζ * s (a, ζ)
  have hP {s : ST → ℂ} (hs : Measurable s) :
      Measurable (fun z : ST × Space ↦ P s z.1.1 z.1.2 z.2) :=
    hr.mul (hs.comp (measurable_fst.fst.prodMk measurable_snd))
  have hpDecay := scalar_tail_decay_terminal_transition_shift hH hpos h₁ hc hu hcoef hu₂ hhigh
    (P := P p) (hP hp) (mul_nonneg hD hB) d n
  have heDecay := scalar_tail_decay_terminal_smoothing_shift hH hpos h₁ hc hu hcoef hu₂
    (P := P e) (hP he) d n
  apply scalarTailDecay.add (hpDecay ?_ ?_) (heDecay ?_)
  · intro a ξ ζ
    rw [norm_mul]
    exact (mul_le_mul (horder a ξ ζ) (hpB _) (norm_nonneg _)
      ((norm_nonneg _).trans (horder a ξ ζ))).trans_eq (by ring)
  · intro a ξ ζ h
    have hn : p (a, ζ) ≠ 0 := by
      intro hzero
      apply h
      change r a ξ ζ * p (a, ζ) = 0
      rw [hzero, mul_zero]
    obtain ⟨hl, hh⟩ := hpsupp (a, ζ) hn
    exact ⟨hl.trans (le_max_right _ _), (min_le_right _ _).trans hh⟩
  · intro N j
    obtain ⟨E, hE, hEb⟩ := herror N j
    refine ⟨D * E, mul_nonneg hD hE, ?_⟩
    filter_upwards [hEb] with a ha
    intro ξ ζ
    have hmin : 0 < min (λ₀ ξ) (λ₀ ζ) := lt_min (japaneseBracket_pos ξ) (japaneseBracket_pos ζ)
    have hb := (ha ζ).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hmin _)
        (pow_le_pow_left₀ hmin.le (min_le_right (λ₀ ξ) (λ₀ ζ)) j))
      (mul_nonneg hE (Real.rpow_nonneg (hpos a).le _)))
    rw [norm_mul]
    exact (mul_le_mul (horder a ξ ζ) hb (norm_nonneg _)
      ((norm_nonneg _).trans (horder a ξ ζ))).trans_eq (by ring)

/-- The temporal estimate for a localized input controls the rapid time
weights needed on the transition input. The full exponential level weight
is required only on the high part. On this part the temporal derivative
denominator differs from the spatial bracket by a bounded factor. -/
theorem scalar_tail_decay_terminal_high_of_temporal
    {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i)
    (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (sourceScheduleScale h δ b)⁻¹)
    {u : ST → ℂ} (hu : Measurable u) {W : ST → ℝ}
    (h₁ : ∀ᵐ x ∂(τ b).prod (volume : Measure Space), sourceScheduleScale h δ x.1 ≤ 1)
    (hweight : ∀ᵐ x ∂(τ b).prod (volume : Measure Space),
      (sourceScheduleScale h δ x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2 →
        Real.exp (smoothLevelLimit γ (δ / 32) A t x.1) ≤ W x)
    (hinput : MemLp (fun x ↦ (W x * (λ₀ x.2 + (sourceScheduleScale h δ x.1)⁻¹)⁻¹) • u x)
      2 ((τ b).prod volume)) :
    scalarTailDecay (sourceScheduleScale h δ) λ₀ 0 b volume
      ({x : ST | (sourceScheduleScale h δ x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u x)) := by
  let H := sourceScheduleScale h δ
  let S : Set ST := {x | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}
  let v : ST → ℂ := S.indicator (fun x ↦ (λ₀ x.2)⁻¹ • u x)
  have hH : Continuous H := by unfold H sourceScheduleScale; fun_prop
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hS : MeasurableSet S :=
    measurableSet_le (((hH.measurable.comp measurable_fst).pow_const (4 : ℕ)).inv.div_const 2)
      (measurable_terminal_bracket.comp measurable_snd)
  have hv : Measurable v := (((measurable_terminal_bracket.comp measurable_snd).inv).smul hu).indicator hS
  apply scalar_tail_decay_of_backward_wave_weight (l := 1) hh hδ ht hA hb measurable_terminal_bracket
    (fun ξ ↦ (japaneseBracket_pos ξ).le) hv
  have hw : Measurable (backwardWaveWeight h δ γ A t 1) := by
    unfold backwardWaveWeight sourceTimeWeight
    simp only [zpow_one]
    exact (((hH.measurable.inv.log).pow_const (1 / 4 : ℝ)).mul
      (Real.continuous_exp.comp (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous).measurable).mul
        (hH.measurable)
  apply hinput.of_le_mul (c := 3)
    (((hw.comp measurable_fst).mul ((measurable_terminal_bracket.comp measurable_snd).pow_const 0)).smul
      hv).aestronglyMeasurable
  filter_upwards [h₁, hweight] with x hx₁ hxW
  change ‖(backwardWaveWeight h δ γ A t 1 x.1 * λ₀ x.2 ^ 0) • v x‖ ≤
    3 * ‖(W x * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • u x‖
  rw [pow_zero, mul_one]
  by_cases hx : x ∈ S
  swap
  · simp only [v, indicator_of_notMem hx, smul_zero, norm_zero]
    positivity
  have hHpos := hpos x.1
  have hBracketPos := japaneseBracket_pos x.2
  have hHi : 1 ≤ (H x.1)⁻¹ := (one_le_inv₀ hHpos).mpr hx₁
  have htime : 0 ≤ sourceTimeWeight H x.1 := Real.rpow_nonneg
    (Real.log_nonneg hHi) _
  have htime' : sourceTimeWeight H x.1 ≤ (H x.1)⁻¹ := by
    calc
      _ ≤ ((H x.1)⁻¹) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.log_nonneg hHi)
        (by linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hHpos)]) (by norm_num)
      _ ≤ _ := Real.rpow_le_self_of_one_le hHi (by norm_num)
  have hwave : backwardWaveWeight h δ γ A t 1 x.1 ≤
      Real.exp (smoothLevelLimit γ (δ / 32) A t x.1) := by
    change sourceTimeWeight H x.1 * Real.exp (smoothLevelLimit γ (δ / 32) A t x.1) *
      H x.1 ^ (1 : ℤ) ≤ _
    rw [zpow_one]
    calc
      _ ≤ (H x.1)⁻¹ * Real.exp (smoothLevelLimit γ (δ / 32) A t x.1) * H x.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htime' (Real.exp_pos _).le) hHpos.le
      _ = _ := by rw [mul_right_comm, inv_mul_cancel₀ hHpos.ne', one_mul]
  have hW₀ := (Real.exp_pos _).le.trans (hxW hx)
  have hpow : H x.1 ^ 4 ≤ H x.1 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hHpos.le (pow_le_one₀ hHpos.le hx₁)
  have hInvBracket : (H x.1)⁻¹ ≤ 2 * λ₀ x.2 := by
    have hcut : (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2 := hx
    linarith only [hcut, inv_anti₀ (pow_pos hHpos 4) hpow]
  have hinv : (λ₀ x.2)⁻¹ ≤ 3 * (λ₀ x.2 + (H x.1)⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hBracketPos
      (add_pos hBracketPos (inv_pos.mpr hHpos))]
    linarith only [hInvBracket]
  have hw₀ : 0 ≤ backwardWaveWeight h δ γ A t 1 x.1 :=
    mul_nonneg (mul_nonneg htime (Real.exp_pos _).le) (zpow_nonneg hHpos.le _)
  simp only [v, indicator_of_mem hx, norm_smul]
  rw [Real.norm_of_nonneg hw₀, Real.norm_of_nonneg (inv_nonneg.mpr hBracketPos.le),
    Real.norm_of_nonneg (mul_nonneg hW₀ (inv_nonneg.mpr (add_nonneg hBracketPos.le (inv_nonneg.mpr hHpos.le))))]
  calc
    _ ≤ W x * (3 * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) * ‖u x‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hwave.trans (hxW hx)) hinv (inv_nonneg.mpr hBracketPos.le) hW₀) (norm_nonneg _)
    _ = _ := by ring

/-- A finite commutator expansion with diagonal terms and coefficient shifts has every terminal
order after the final physical cutoff. In Section 9.3 the diagonal terms are the two terms with only
time derivatives on the multiplier. The shifts are the differential terms in the one-sided product
and the two spatial brackets. The profile identity is an almost-everywhere Fourier representation
and may use any representative of the correction. -/
theorem scalar_tail_decay_terminal_commutator_of_fourier_expansion
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    {H : ℝ → ℝ} {b : ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    (h₁ : ∀ᵐ a ∂τ b, H a ≤ 1)
    (u : ι → ST → ℂ) (v : κ → ST → ℂ) (c : ι → ST → ℂ)
    (hu : ∀ i ∈ I, Measurable (u i)) (hv : ∀ k ∈ J, Measurable (v k))
    (hc : ∀ i ∈ I, Measurable (c i))
    (hcoef : ∀ i ∈ I, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ η,
      ‖c i (a, η)‖ ≤ C * H a ^ (-((j : ℝ) / 2)) * (λ₀ η ^ j)⁻¹)
    (hu₂ : ∀ i ∈ I, MemLp (fun x ↦ (λ₀ x.2)⁻¹ • u i x) 2 ((τ b).prod volume))
    (hv₂ : ∀ k ∈ J, MemLp (fun x ↦ (λ₀ x.2)⁻¹ • v k x) 2 ((τ b).prod volume))
    (huHigh : ∀ i ∈ I, scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • u i x)))
    (hvHigh : ∀ k ∈ J, scalarTailDecay H λ₀ 0 b volume
      ({x : ST | (H x.1 ^ 4)⁻¹ / 2 ≤ λ₀ x.2}.indicator
        (fun x ↦ (λ₀ x.2)⁻¹ • v k x)))
    (P E : ι → ℝ → Space → Space → ℂ) (p e : κ → ST → ℝ)
    (hP : ∀ i ∈ I, Measurable (fun z : ST × Space ↦ P i z.1.1 z.1.2 z.2))
    (hE : ∀ i ∈ I, Measurable (fun z : ST × Space ↦ E i z.1.1 z.1.2 z.2))
    (hp : ∀ k ∈ J, Measurable (p k)) (he : ∀ k ∈ J, Measurable (e k))
    (d : ι → ℕ) (D : ι → ℝ) (B : κ → ℝ) (hD : ∀ i ∈ I, 0 ≤ D i)
    (horder : ∀ i ∈ I, ∀ a ξ ζ, ‖P i a ξ ζ‖ ≤ D i * max (λ₀ ξ) (λ₀ ζ) ^ d i)
    (hPsupp : ∀ i ∈ I, ∀ a ξ ζ, P i a ξ ζ ≠ 0 →
      (H a ^ 4)⁻¹ ≤ max (λ₀ ξ) (λ₀ ζ) ∧ min (λ₀ ξ) (λ₀ ζ) ≤ (H a ^ 5)⁻¹)
    (hEbound : ∀ i ∈ I, ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ ξ ζ,
      ‖E i a ξ ζ‖ ≤ C * H a ^ (N : ℝ) * max (λ₀ ξ) (λ₀ ζ) ^ d i *
        (min (λ₀ ξ) (λ₀ ζ) ^ j)⁻¹)
    (hpB : ∀ k ∈ J, ∀ x, ‖p k x‖ ≤ B k)
    (hpsupp : ∀ k ∈ J, ∀ x, p k x ≠ 0 →
      (H x.1 ^ 4)⁻¹ ≤ λ₀ x.2 ∧ λ₀ x.2 ≤ (H x.1 ^ 5)⁻¹)
    (hebound : ∀ k ∈ J, ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(τ b).prod (volume : Measure Space),
      ‖e k x‖ ≤ C * H x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {comm : ST → ℂ}
    (hrep : ∀ᵐ x ∂(τ b).prod (volume : Measure Space),
      complexConvolution (𝓕 χ) (fun ξ ↦
        (∑ k ∈ J, (p k (x.1, ξ) • v k (x.1, ξ) + e k (x.1, ξ) • v k (x.1, ξ))) +
        ∑ i ∈ I, (backwardFourierShift volume (fun η ↦ c i (x.1, η))
          (P i x.1) (fun η ↦ u i (x.1, η)) ξ +
          backwardFourierShift volume (fun η ↦ c i (x.1, η))
          (E i x.1) (fun η ↦ u i (x.1, η)) ξ)) x.2 = comm x) (n : ℕ) :
    scalarTailDecay H λ₀ n b volume comm := by
  let f (R : ι → ℝ → Space → Space → ℂ) (i : ι) (x : ST) :=
    backwardFourierShift volume (fun η ↦ c i (x.1, η)) (R i x.1) (fun η ↦ u i (x.1, η)) x.2
  let g (k : κ) (x : ST) := p k x • v k x + e k x • v k x
  have hf (R : ι → ℝ → Space → Space → ℂ) (i : ι) (hi : i ∈ I)
      (hR : Measurable (fun z : ST × Space ↦ R i z.1.1 z.1.2 z.2)) : Measurable (f R i) := by
    have hKernel := (hR.comp (measurable_fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      (((hc i hi).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hu i hi).comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))))
    exact hKernel.stronglyMeasurable.integral_prod_right'.measurable
  have hshift (i : ι) (hi : i ∈ I) :
      scalarTailDecay H λ₀ n b volume (fun x ↦ f P i x + f E i x) :=
    (scalar_tail_decay_terminal_transition_shift hH hpos h₁ (hc i hi) (hu i hi) (hcoef i hi)
      (hu₂ i hi) (huHigh i hi) (hP i hi) (hD i hi) (d i) n (horder i hi) (hPsupp i hi)).add
      (scalar_tail_decay_terminal_smoothing_shift hH hpos h₁ (hc i hi) (hu i hi) (hcoef i hi)
        (hu₂ i hi) (hE i hi) (d i) n (hEbound i hi))
  have hfst : QuasiMeasurePreserving Prod.fst ((τ b).prod (volume : Measure Space)) (τ b) :=
    Measure.quasiMeasurePreserving_fst
  have hdiag (k : κ) (hk : k ∈ J) : scalarTailDecay H λ₀ n b volume (g k) :=
    (scalar_tail_decay_terminal_transition_multiplier hH hpos (hp k hk) (hpB k hk)
      (hpsupp k hk) (hvHigh k hk) n).add
      (scalar_tail_decay_smoothing_error hH hpos (hfst.ae h₁) (hv₂ k hk) (he k hk) (hebound k hk))
  have hdec := (scalarTailDecay.sum J g hdiag).add
    (scalarTailDecay.sum I (fun i x ↦ f P i x + f E i x) hshift)
  have hmeas : Measurable (fun x ↦ (∑ k ∈ J, g k x) + ∑ i ∈ I, (f P i x + f E i x)) :=
    (Finset.measurable_sum J fun k hk ↦ ((hp k hk).smul (hv k hk)).add
        ((he k hk).smul (hv k hk))).add
      (Finset.measurable_sum I fun i hi ↦ (hf P i hi (hP i hi)).add (hf E i hi (hE i hi)))
  exact (hdec.smooth_cutoff_fourier hH hpos hmeas hχ hχc).congr hrep

end NLW
