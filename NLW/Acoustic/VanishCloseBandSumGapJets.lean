module

public import NLW.Scalar.NarrowGapSymbolJets

import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jets of sums over a growing number of gaps, uniformly over a family

Section 8.9, proof of Lemma 8.14: the symbol `S_*` and its derivatives of order at most thirty are
bounded by `C_p H^(-1/100)`. The estimate is stated here for the general sum with a cutoff in each
gap, a weight bounded by a power of the reciprocal width, a payload depending on the frequency, and
one factor in the physical variables. The frequency map, the factor and the scale belong to an
arbitrary family, so that all members of a sequence and all times are included.

* `VanishCloseBandSumWindows`: the centers and widths of Theorem 4.
* `vanishCloseGapSum`: the sum.
* `VanishCloseBandSumWindows.exists_gapSum_jets`: the estimate.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The centers `n` and the widths `w` of the instability intervals of Theorem 4, in the form of the
estimates used for the simultaneous test: from the index `J₀` on, the widths are at most one and the
intervals of radius `4 w` lie above frequency one. -/
structure VanishCloseBandSumWindows (n w : ℕ → ℝ) (a c : ℝ) (J₀ : ℕ) : Prop where
  tendsto : Tendsto n atTop atTop
  strip_pos : 0 < a
  const_pos : 0 < c
  width : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j
  width_le : ∀ j, J₀ ≤ j → w j ≤ 1
  high : ∀ j, J₀ ≤ j → 1 ≤ n j - 4 * w j
  center_nonneg : ∀ j, 0 ≤ n j
  disjoint : Pairwise fun i j ↦
    Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j))

/-- A sum over gaps of a weight, a cutoff at the gap, a factor and a payload; the
factor may depend on the gap. -/
@[expose] def vanishCloseGapSum (s : Finset ℕ) (n w v : ℕ → ℝ) (cut : ℝ → ℝ) (T : ℕ → ℝ → ℝ)
    (r : ℕ → ℝ) (k : ℝ) : ℝ :=
  ∑ j ∈ s, v j * (cut ((k - n j) / w j) * (r j * T j k))

namespace VanishCloseBandSumWindows

variable {n w : ℕ → ℝ} {a c : ℝ} {J₀ : ℕ} (hW : VanishCloseBandSumWindows n w a c J₀)

include hW

theorem width_pos (j : ℕ) : 0 < w j :=
  (mul_pos hW.const_pos (Real.exp_pos _)).trans_le (hW.width j)

/-- At most one summand is different from zero. -/
theorem eq_of_abs_sub_le {i j : ℕ} {u : ℝ} (hi : |u - n i| ≤ 3 * w i) (hj : |u - n j| ≤ 3 * w j) :
    i = j := by
  by_contra hij
  have h (l : ℕ) (hl : |u - n l| ≤ 3 * w l) : u ∈ Icc (n l - 4 * w l) (n l + 4 * w l) := by
    have hw := hW.width_pos l
    obtain ⟨h₁, h₂⟩ := abs_le.mp hl
    exact ⟨by linarith only [h₁, hw], by linarith only [h₂, hw]⟩
  exact (Set.disjoint_left.mp (hW.disjoint hij)) (h i hi) (h j hj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι Θ : Type*}

/-- Proof of Lemma 8.14: a sum over the gaps `J₀ ≤ j` with centers at most `b_* log (1 / H) / a`,
`b_* = 10 l₀`, has jets of order at most thirty bounded by `C H^(-1/100)`, uniformly over the family
`ι`. The frequency map and the factor need their polynomial bounds only on the strips. -/
theorem exists_gapSum_jets {cut : ℝ → ℝ} (hcut : ContDiff ℝ 30 cut)
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) {A B Cv D T₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hCv : 0 < Cv)
    (hD : 1 ≤ D) (hT₀ : 0 < T₀) (hcutB : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i cut u‖ ≤ A)
    {m e d q : ℕ} (hq : q + 30 ≤ 50) {T : Θ → ℕ → ℝ → ℝ}
    (hT : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ContDiffAt ℝ 30 (T θ j) u ∧
      ∀ i ≤ 30, ‖iteratedDeriv i (T θ j) u‖ ≤ B * (1 + n j) ^ m)
    {H : ι → ℝ} (hH : ∀ τ, H τ ∈ Ioc (0 : ℝ) 1) {k : ι → E → ℝ} {R : ι → ℕ → E → ℝ}
    (hk : ∀ τ, ContDiff ℝ 30 (k τ)) (hR : ∀ τ j, ContDiff ℝ 30 (R τ j))
    (hjet : ∀ τ, ∀ j ∈ scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (H τ), ∀ x,
      |k τ x - n j| ≤ 3 * w j →
        (∀ i, 1 ≤ i → i ≤ 30 →
          ‖iteratedFDeriv ℝ i (k τ) x‖ ≤ (D * (1 + Real.log (1 / H τ) / a) ^ d) ^ i) ∧
        ∀ i ≤ 30, ‖iteratedFDeriv ℝ i (R τ j) x‖ ≤ T₀ * (1 + Real.log (1 / H τ) / a) ^ e *
          (D * (1 + Real.log (1 / H τ) / a) ^ d) ^ i)
    {v : ι → ℕ → ℝ} (hv : ∀ τ, ∀ j ∈ scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (H τ),
      |v τ j| ≤ Cv * (w j)⁻¹ ^ q) :
    ∃ C > (0 : ℝ), ∀ τ θ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r (fun y ↦ vanishCloseGapSum
      (scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (H τ)) n w (v τ) cut (T θ)
        (fun j ↦ R τ j y) (k τ y)) x‖ ≤ C * H τ ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨C, hC, hbudget⟩ := narrow_log_pow_mul_inv_width_le
    (e + m + d * 30) (q + 30) hq hW.tendsto hW.strip_pos hW.const_pos hW.width
  let F : ℝ := ((30 : ℕ).factorial : ℝ)
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos 30)
  refine ⟨Cv * (F * A * (T₀ * (F * B)) * (4 * D) ^ 30) * C, by positivity, ?_⟩
  intro τ θ x r hr
  obtain ⟨hH₀, hH₁⟩ := hH τ
  let s := scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (H τ)
  let N := Real.log (1 / H τ) / a
  let W := 1 + N
  have hN : 0 ≤ N :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hH₀).2 (by simpa))) hW.strip_pos.le
  have hW₁ : 1 ≤ W := le_add_of_nonneg_right hN
  have hW₀ : 0 ≤ W := zero_le_one.trans hW₁
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let P (j : ℕ) (y : E) : ℝ := R τ j y • T θ j (k τ y)
  let G (j : ℕ) (y : E) : ℝ := v τ j • (cut ((k τ y - n j) / w j) • P j y)
  have hzero (j : ℕ) (hj : 3 * w j < |k τ x - n j|) (i : ℕ) : iteratedFDeriv ℝ i (G j) x = 0 := by
    have h := iteratedFDeriv_narrow_profile_smul_eq_zero (U := fun y ↦ v τ j • P j y)
      (hW.width_pos j) (hk τ).continuous.continuousAt hsupp hj i
    have he : G j = fun y ↦ cut ((k τ y - n j) / w j) • v τ j • P j y :=
      funext fun y ↦ smul_comm _ _ _
    rw [he, h]
  have hat {f : E → ℝ} (hf : ContDiff ℝ 30 f) {i : ℕ} (hi : i ≤ 30) : ContDiffAt ℝ i f x :=
    hf.contDiffAt.of_le (by exact_mod_cast hi)
  -- the payload on one strip
  have hpay (j : ℕ) (hj : j ∈ s) (hx : |k τ x - n j| ≤ 3 * w j) : ContDiffAt ℝ 30 (P j) x ∧
      ∀ i ≤ 30, ‖iteratedFDeriv ℝ i (P j) x‖ ≤
        (T₀ * (F * B)) * W ^ (e + m) * (2 * (D * W ^ d)) ^ i := by
    obtain ⟨hj₀, hjN⟩ := mem_scaledNarrowWindowActive.mp hj
    have hw := hW.width_pos j
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    obtain ⟨hf, hfB⟩ := hT θ j hj₀ (k τ x) ⟨by linarith only [hl, hw], by linarith only [hu, hw]⟩
    obtain ⟨hkB, hRB⟩ := hjet τ j hj x hx
    have hnW : n j ≤ N := hjN.trans (mul_le_of_le_one_left hN (by norm_num [narrowWindowB]))
    have hs : ContDiffAt ℝ 30 (fun y ↦ T θ j (k τ y)) x := hf.comp x (hk τ).contDiffAt
    refine ⟨(hR τ j).contDiffAt.smul hs, fun i hi ↦ ?_⟩
    have hsB (l : ℕ) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l (fun y ↦ T θ j (k τ y)) x‖ ≤
        (F * B * W ^ m) * (D * W ^ d) ^ l := by
      have hl₃₀ := hl.trans hi
      have hcomp := norm_iteratedFDeriv_comp_at_le (g := T θ j) (hat (hk τ) hl₃₀)
        (hf.of_le (by exact_mod_cast hl₃₀)) (C := B * W ^ m)
        (fun l' hl' ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact (hfB l' (hl'.trans hl₃₀)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith only [hW.center_nonneg j]) (add_le_add_right hnW 1) _)
              hB.le))
        (fun l' h₁ h₂ ↦ hkB l' h₁ (h₂.trans hl₃₀))
      refine hcomp.trans ?_
      have hfac : (l.factorial : ℝ) ≤ F := Nat.cast_le.mpr (Nat.factorial_le hl₃₀)
      rw [mul_assoc F]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity))
        (by positivity)
    have hi' : ContDiffAt ℝ i (fun y ↦ T θ j (k τ y)) x := hs.of_le (by exact_mod_cast hi)
    refine (norm_iteratedFDeriv_smul_at_le (hat (hR τ j) hi) hi' (by positivity) (by positivity)
      (fun l hl ↦ hRB l (hl.trans hi)) hsB).trans_eq ?_
    change T₀ * W ^ e * (F * B * W ^ m) * _ = _
    rw [pow_add]
    ring
  have hsmooth (j : ℕ) (hj : j ∈ s) : ContDiffAt ℝ r (G j) x := by
    by_cases hx : |k τ x - n j| ≤ 3 * w j
    · have h₁ : ContDiffAt ℝ 30 (fun y ↦ cut ((k τ y - n j) / w j)) x := hcut.contDiffAt.comp x
        (((hk τ).contDiffAt.sub contDiffAt_const).div_const (w j))
      exact ((h₁.smul (hpay j hj hx).1).const_smul _).of_le (by exact_mod_cast hr)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have habs : ContinuousAt (fun y ↦ |k τ y - n j|) x :=
        ((hk τ).continuous.continuousAt.sub continuousAt_const).abs
      filter_upwards [ContinuousAt.eventually_lt continuousAt_const habs (lt_of_not_ge hx)] with y hy
      have harg : 3 ≤ |(k τ y - n j) / w j| := by
        rw [abs_div, abs_of_pos (hW.width_pos j), le_div_iff₀ (hW.width_pos j)]
        exact hy.le
      simp only [G, hsupp _ harg, zero_smul, smul_zero]
  have hfun : (fun y ↦ vanishCloseGapSum s n w (v τ) cut (T θ) (fun j ↦ R τ j y) (k τ y)) =
      fun y ↦ ∑ j ∈ s, G j y := rfl
  change ‖iteratedFDeriv ℝ r (fun y ↦ vanishCloseGapSum s n w (v τ) cut (T θ) (fun j ↦ R τ j y) (k τ y)) x‖ ≤ _
  rw [hfun, iteratedFDeriv_fun_sum_apply fun j hj ↦ hsmooth j hj]
  by_cases hsome : ∃ j ∈ s, |k τ x - n j| ≤ 3 * w j
  · obtain ⟨j, hj, hx⟩ := hsome
    rw [Finset.sum_eq_single_of_mem j hj fun i _ hij ↦ hzero i (lt_of_not_ge fun hi ↦
      hij (hW.eq_of_abs_sub_le hi hx)) r]
    have hw := hW.width_pos j
    have hwj := hW.width_le j (mem_scaledNarrowWindowActive.mp hj).1
    let L := 2 * (D * W ^ d) / w j
    have hDW : 1 ≤ D * W ^ d := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hW₁)
    have hL₁ : D * W ^ d / w j ≤ L := div_le_div_of_nonneg_right (by linarith only [hDW]) hw.le
    have hL : 1 ≤ L := (one_le_div hw).2 (hwj.trans (by linarith only [hDW]))
    obtain ⟨hP, hPB⟩ := hpay j hj hx
    let f := fun y ↦ cut ((k τ y - n j) / w j)
    have hf : ContDiffAt ℝ r f x := ((hcut.contDiffAt.comp x
      (((hk τ).contDiffAt.sub contDiffAt_const).div_const (w j)))).of_le (by exact_mod_cast hr)
    have hfB (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i f x‖ ≤ F * A * L ^ i := by
      have hi₃₀ := hi.trans hr
      have h := norm_iteratedFDeriv_narrow_profile_le (k := k τ) (g := cut) (x := x)
        (n := n j) (r := i) (D := D * W ^ d) hw hwj (hat (hk τ) hi₃₀)
        (hcut.contDiffAt.of_le (by exact_mod_cast hi₃₀)) (fun l hl ↦ hcutB l (hl.trans hi₃₀) _)
        (fun l h₁ h₂ ↦ (hjet τ j hj x hx).1 l h₁ (h₂.trans hi₃₀))
      have hfac : (i.factorial : ℝ) ≤ F := Nat.cast_le.mpr (Nat.factorial_le hi₃₀)
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA.le)
        (pow_le_pow_left₀ (by positivity) hL₁ i) (by positivity) (by positivity))
    have hPB' (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i (P j) x‖ ≤
        (T₀ * (F * B)) * W ^ (e + m) * L ^ i := by
      refine (hPB i (hi.trans hr)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) hw hwj) _
    have hP' : ContDiffAt ℝ r (P j) x := hP.of_le (by exact_mod_cast hr)
    change ‖iteratedFDeriv ℝ r (fun y ↦ v τ j • (f y • P j y)) x‖ ≤ _
    have hp : ContDiffAt ℝ r (fun y ↦ f y • P j y) x := hf.smul hP'
    rw [iteratedFDeriv_const_smul_apply' hp, norm_smul, Real.norm_eq_abs]
    have hprod := norm_iteratedFDeriv_smul_at_le hf hP' (by positivity) (zero_le_one.trans hL) hfB hPB'
    have hwi : 0 ≤ (w j)⁻¹ ^ q := pow_nonneg (inv_nonneg.mpr hw.le) _
    calc
      _ ≤ (Cv * (w j)⁻¹ ^ q) * (F * A * ((T₀ * (F * B)) * W ^ (e + m)) * (2 * L) ^ 30) := by
        refine mul_le_mul (hv τ j hj) (hprod.trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hL]) hr)
          (by positivity)
      _ = Cv * (F * A * (T₀ * (F * B)) * (4 * D) ^ 30) *
          (W ^ (e + m + d * 30) * (w j)⁻¹ ^ (q + 30)) := by
        dsimp only [L]
        rw [show 2 * (2 * (D * W ^ d) / w j) = (4 * D) * W ^ d * (w j)⁻¹ by
          rw [div_eq_mul_inv]; ring]
        simp only [mul_pow, ← pow_mul, pow_add]
        ring
      _ ≤ Cv * (F * A * (T₀ * (F * B)) * (4 * D) ^ 30) * (C * H τ ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbudget hH₀ hH₁ hj) (by positivity)
      _ = _ := by ring
  · rw [Finset.sum_eq_zero (fun j hj ↦ hzero j (lt_of_not_ge fun hx ↦ hsome ⟨j, hj, hx⟩) r), norm_zero]
    positivity

end VanishCloseBandSumWindows
end NLW
