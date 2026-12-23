module

public import NLW.Scalar.NarrowGapSymbolJets
public import NLW.Scalar.NarrowTransition
public import NLW.Scalar.NarrowIntegrated
public import NLW.Scalar.WindowPhysicalSharp
public import NLW.Scalar.TwoMeasuresSymbol
public import NLW.Scalar.LevelGapCommutator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-! # Current tests in the logarithmic bands

The tests use the rescaling by the center of each band. Their derivatives
keep the full derivative of the original test in the rescaled covector.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology ComplexOrder

/-- The weight between two consecutive smooth band edges. -/
@[expose] noncomputable def logBandWeight (F₀ : ℝ → ℝ) (n w : ℕ → ℝ)
    (j : ℕ) (k : ℝ) : ℝ :=
  F₀ ((k - n j) / w j) - F₀ ((k - n (j + 1)) / w (j + 1))

/-- The rescaled band sum with the finite active set supplied by the logarithmic cutoff. -/
@[expose] noncomputable def logBandSymbol {X : Type*} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) (F₀ φ : ℝ → ℝ) (w : ℕ → ℝ)
    (H k : ℝ) (x : X) (z : Space) (Q : X × Space → ℝ) : ℝ :=
  ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
    φ (n j / (Real.log (1 / H) / a)) *
      (logBandWeight F₀ n w j k * Q (x, (n j)⁻¹ • z))

/-- The finite realization evaluates the sum over all bands from index `J`
because the logarithmic cutoff kills the other summands. -/
theorem logBandSymbol_eq_tsum {X : Type*} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) (F₀ : ℝ → ℝ) {φ : ℝ → ℝ} (w : ℕ → ℝ)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) (k : ℝ) (x : X) (z : Space)
    (Q : X × Space → ℝ) (hφ : ∀ u, narrowWindowB ≤ u → φ u = 0) :
    logBandSymbol hn ha J F₀ φ w H k x z Q =
      ∑' j : ℕ, if J ≤ j then φ (n j / (Real.log (1 / H) / a)) *
        (logBandWeight F₀ n w j k * Q (x, (n j)⁻¹ • z)) else 0 := by
  have hN : 0 < Real.log (1 / H) / a :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  rw [tsum_eq_sum (s := scaledNarrowWindowActive n hn ha J H)]
  · unfold logBandSymbol
    exact Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (mem_scaledNarrowWindowActive.mp hj).1])
  · intro j hj
    by_cases hJ : J ≤ j
    · have hcut : narrowWindowB * (Real.log (1 / H) / a) < n j :=
        lt_of_not_ge (fun h => hj (mem_scaledNarrowWindowActive.mpr ⟨hJ, h⟩))
      rw [ite_eq_left hJ, hφ _ ((le_div_iff₀ hN).2 hcut.le), zero_mul]
    · rw [ite_eq_right hJ]

/-- The exact derivative of the rescaled band sum along a slow curve.
The derivative of each sampled test is taken at the actual covector
`z / n j`, with the corresponding rescaled velocity. -/
theorem hasDerivAt_logBandSymbol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) {F₀ φ : ℝ → ℝ} {w : ℕ → ℝ}
    {H k : ℝ → ℝ} {x : ℝ → X} {z : ℝ → Space} {Q : X × Space → ℝ}
    {t δ κ Hmin : ℝ} {v : X} {ζ : Space}
    (hmin : 0 < Hmin) (hlo : Hmin < H t) (hhi : H t < 1)
    (hH : HasDerivAt H (-δ * H t) t) (hk : HasDerivAt k κ t)
    (hx : HasDerivAt x v t) (hz : HasDerivAt z ζ t)
    (hQ : Differentiable ℝ Q) (hF₀ : Differentiable ℝ F₀) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ u, narrowWindowB ≤ u → φ u = 0) :
    let s := scaledNarrowWindowActive n hn ha J Hmin
    let N := Real.log (1 / H t) / a
    HasDerivAt (fun u => logBandSymbol hn ha J F₀ φ w (H u) (k u) (x u) (z u) Q)
      (∑ j ∈ s, (
        deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
          (logBandWeight F₀ n w j (k t) * Q (x t, (n j)⁻¹ • z t)) +
        φ (n j / N) *
          ((deriv F₀ ((k t - n j) / w j) * (κ / w j) -
            deriv F₀ ((k t - n (j + 1)) / w (j + 1)) * (κ / w (j + 1))) *
              Q (x t, (n j)⁻¹ • z t) +
           logBandWeight F₀ n w j (k t) *
              fderiv ℝ Q (x t, (n j)⁻¹ • z t) (v, (n j)⁻¹ • ζ)))) t := by
  intro s N
  have hHt := hmin.trans hlo
  have hcut (j : ℕ) := hasDerivAt_narrow_center_cutoff (n := n j) ha hHt hhi hH (hφ _)
  have hF (j : ℕ) :
      HasDerivAt (fun u => F₀ ((k u - n j) / w j))
        (deriv F₀ ((k t - n j) / w j) * (κ / w j)) t :=
    (hF₀ _).hasDerivAt.comp t ((hk.sub_const (n j)).div_const (w j))
  have htest (j : ℕ) :
      HasDerivAt (fun u => Q (x u, (n j)⁻¹ • z u))
        (fderiv ℝ Q (x t, (n j)⁻¹ • z t) (v, (n j)⁻¹ • ζ)) t :=
    (hQ _).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hx (hz.const_smul (n j)⁻¹))
  have hsum := HasDerivAt.fun_sum (u := s) (fun (j : ℕ) _ =>
    (hcut j).mul (((hF j).sub (hF (j + 1))).mul (htest j)))
  have heq := narrow_active_sum_eventuallyEq hn ha J hH.continuousAt hmin hlo hhi hφ₀
    (fun u j => logBandWeight F₀ n w j (k u) * Q (x u, (n j)⁻¹ • z u))
  unfold logBandSymbol
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa only [logBandWeight, Pi.mul_apply, Pi.sub_apply, smul_eq_mul, N] using hsum

/-- Along a spatial Hamilton direction preserving the magnitude, the band
edges have zero derivative. The test still uses its full differential at
each rescaled covector. -/
theorem hasDerivAt_logBandSymbol_of_preserves_magnitude
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) {F₀ φ : ℝ → ℝ} {w : ℕ → ℝ} {H Hmin : ℝ}
    {k : ℝ → ℝ} {x : ℝ → X} {z : ℝ → Space} {Q : X × Space → ℝ}
    {t : ℝ} {v : X} {ζ : Space}
    (hmin : 0 < Hmin) (hlo : Hmin < H) (hhi : H < 1)
    (hk : HasDerivAt k 0 t) (hx : HasDerivAt x v t) (hz : HasDerivAt z ζ t)
    (hQ : Differentiable ℝ Q) (hF₀ : Differentiable ℝ F₀) (hφ : Differentiable ℝ φ)
    (hφ₀ : ∀ u, narrowWindowB ≤ u → φ u = 0) :
    HasDerivAt (fun u => logBandSymbol hn ha J F₀ φ w H (k u) (x u) (z u) Q)
      (∑ j ∈ scaledNarrowWindowActive n hn ha J Hmin,
        φ (n j / (Real.log (1 / H) / a)) * (logBandWeight F₀ n w j (k t) *
          fderiv ℝ Q (x t, (n j)⁻¹ • z t) (v, (n j)⁻¹ • ζ))) t := by
  have hconst : HasDerivAt (fun _ : ℝ => H) (-0 * H) t := by
    simpa only [neg_zero, zero_mul] using hasDerivAt_const t H
  simpa only [zero_div, mul_zero, neg_zero, zero_mul, sub_zero, zero_add] using
    hasDerivAt_logBandSymbol hn ha J hmin hlo hhi hconst hk hx hz hQ hF₀ hφ hφ₀

/-- A smooth edge derivative vanishes off the closed transition strip. -/
theorem logBand_edge_deriv_eq_zero {F₀ : ℝ → ℝ}
    (hleft : ∀ u ≤ -1, F₀ u = 0) (hright : ∀ u ≥ 1, F₀ u = 1)
    {k n w : ℝ} (hw : 0 < w) (h : w < |k - n|) :
    deriv F₀ ((k - n) / w) = 0 := by
  rcases lt_abs.mp h with h | h
  · have ht : 1 < (k - n) / w := (lt_div_iff₀ hw).2 (by simpa only [one_mul])
    have he : F₀ =ᶠ[𝓝 ((k - n) / w)] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hright u hu.le
    rw [he.deriv_eq, deriv_const]
  · have ht : (k - n) / w < -1 := (div_lt_iff₀ hw).2 (by linarith only [h])
    have he : F₀ =ᶠ[𝓝 ((k - n) / w)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact hleft u hu.le
    rw [he.deriv_eq, deriv_const]

/-- Reindexing the right edges gives the difference of the two adjacent
coefficients at every edge, with the first and last terms included. -/
theorem logBand_sum_edges (L : ℕ) (A d : ℕ → ℝ) :
    ∑ j ∈ Finset.range L, A j * (d j - d (j + 1)) =
      ∑ j ∈ Finset.range (L + 1),
        ((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) * d j := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (f := fun j => (if j < L then A j else 0) * d j),
    Finset.sum_range_succ' (f := fun j => (if j = 0 then 0 else A (j - 1)) * d j)]
  simp only [lt_irrefl, ite_false, ite_true, zero_mul, add_zero, Nat.succ_ne_zero,
    Nat.add_sub_cancel]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp only [Finset.mem_range.mp hj, ite_true]

/-- The differentiated band edges are a bounded quotient times the narrow
weight. The coefficient at a center is the difference of the full rescaled
test coefficients on the two adjacent bands. -/
theorem logBand_edges_factor_and_bound
    (L : ℕ) {n w ψ : ℕ → ℝ} (χ : ℝ → ℝ) {F₀ : ℝ → ℝ} (A : ℕ → ℝ)
    {k r C B D : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hl : ∀ u ≤ -1, F₀ u = 0)
    (hr : ∀ u ≥ 1, F₀ u = 1) (hd : ∀ u, |deriv F₀ u| ≤ D)
    (hA : ∀ j < L, |A j| ≤ B)
    (hw : ∀ j ≤ L, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : (↑(Finset.range (L + 1)) : Set ℕ).Pairwise fun i j =>
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hψ : ∀ j ≤ L, |k - n j| ≤ w j →
      (if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1)) ≠ 0 → ψ j = 1) :
    let d := fun j => deriv F₀ ((k - n j) / w j) * (k * r / w j)
    let T := fun j => ((if j < L then A j else 0) -
      (if j = 0 then 0 else A (j - 1))) * d j
    let R := ∑ j ∈ Finset.range (L + 1), w j ^ 2 * T j
    (∑ j ∈ Finset.range L, A j * (d j - d (j + 1))) =
      (∑ j ∈ Finset.range (L + 1), ψ j / w j ^ 2 * χ ((k - n j) / w j)) * R ∧
      |R| ≤ (2 * B * D * |r|) * (C + 1) := by
  intro d T R
  rw [logBand_sum_edges]
  have hbound (j : ℕ) (hj : j ∈ Finset.range (L + 1)) (ht : T j ≠ 0) :
      |k - n j| ≤ w j ∧ ψ j = 1 ∧ ‖T j‖ ≤ (2 * B * D * |r|) * (k / w j) := by
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hwj := (hw j hjL).2.1
    have hs : |k - n j| ≤ w j := by
      by_contra! hs
      exact ht (by simp [T, d, logBand_edge_deriv_eq_zero hl hr hwj hs])
    have hb₁ : |if j < L then A j else 0| ≤ B := by
      split_ifs with h
      · exact hA j h
      · simpa only [abs_zero] using hB
    have hb₂ : |if j = 0 then 0 else A (j - 1)| ≤ B := by
      split_ifs with h
      · simpa only [abs_zero] using hB
      · exact hA _ (by omega)
    refine ⟨hs, hψ j hjL hs (fun he => ht (by dsimp only [T]; rw [he, zero_mul])), ?_⟩
    have hab :
        |(if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))| ≤ B + B := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add hb₁ hb₂)
    simp only [T, d, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hk, abs_of_pos hwj]
    calc
      _ ≤ (B + B) * (D * (k * |r| / w j)) := by
        exact mul_le_mul hab (mul_le_mul_of_nonneg_right (hd _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  simpa only [T, R, smul_eq_mul, Real.norm_eq_abs] using
    narrow_transition_sum_factor_and_bound (Finset.range (L + 1)) χ T hC (by positivity)
      hχ hχ₁ (fun j hj => hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hdisj hbound

/-- Connect the edge part of the derivative of the rescaled sum to the
adjacent-coefficient formula. A coefficient outside the active set is zero,
so any prefix containing the active bands gives the same edge sum. -/
theorem logBand_active_edges_eq {X : Type*} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J L : ℕ) (F₀ φ : ℝ → ℝ) (w : ℕ → ℝ)
    (H Hmin k κ : ℝ) (x : X) (z : Space) (Q : X × Space → ℝ)
    (hL : scaledNarrowWindowActive n hn ha J Hmin ⊆ Finset.range L) :
    let s := scaledNarrowWindowActive n hn ha J Hmin
    let N := Real.log (1 / H) / a
    let A := fun j => if j ∈ s then φ (n j / N) * Q (x, (n j)⁻¹ • z) else 0
    let d := fun j => deriv F₀ ((k - n j) / w j) * (κ / w j)
    (∑ j ∈ s, φ (n j / N) * ((d j - d (j + 1)) * Q (x, (n j)⁻¹ • z))) =
      ∑ j ∈ Finset.range L, A j * (d j - d (j + 1)) := by
  intro s N A d
  calc
    _ = ∑ j ∈ s, A j * (d j - d (j + 1)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [show A j = φ (n j / N) * Q (x, (n j)⁻¹ • z) by
        exact ite_eq_left hj]
      ring
    _ = _ := Finset.sum_subset hL (fun j _ hj => by
      change (if j ∈ s then _ else 0) * _ = 0
      rw [ite_eq_right hj, zero_mul])

/-- Either adjacent nonzero coefficient places the edge in the plateau
of the common logarithmic cutoff. At the right edge the consecutive-center
ratio is the only extra factor. -/
theorem logBand_edge_center_le_of_adjacent_coeff
    {X : Type*} {n : ℕ → ℝ} {φ : ℝ → ℝ} {N b : ℝ}
    (hN : 0 < N) (hb : 0 ≤ b) (hφ : ∀ u ≥ b, φ u = 0)
    (hn : ∀ j, n (j + 1) ≤ 2 * n j)
    (s : Finset ℕ) (L j : ℕ) (Q : X × Space → ℝ) (x : X) (z : Space) :
    let A := fun i => if i ∈ s then φ (n i / N) * Q (x, (n i)⁻¹ • z) else 0
    ((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) ≠ 0 →
    n j ≤ 2 * b * N := by
  intro A h
  have hcenter (i : ℕ) (hi : A i ≠ 0) : n i < b * N := by
    by_contra! hcut
    apply hi
    by_cases his : i ∈ s
    · dsimp only [A]
      rw [ite_eq_left his, hφ _ ((le_div_iff₀ hN).2 hcut), zero_mul]
    · dsimp only [A]
      rw [ite_eq_right his]
  by_cases hj : A j = 0
  · have hj₀ : j ≠ 0 := by
      intro hz
      apply h
      rw [ite_eq_left hz, hj, ite_self, sub_self]
    have hprev : A (j - 1) ≠ 0 := by
      intro hp
      apply h
      simp only [hp, ite_self, hj, sub_self]
    have hr := hn (j - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj₀)] at hr
    linarith only [hr, hcenter _ hprev]
  · have hbN := mul_nonneg hb hN.le
    linarith only [hcenter _ hj, hbN]

/-- The actual differentiated edge part of the rescaled sum factors through
the narrow weight on a prefix containing all active bands and their right
edges. The quotient is bounded independently of the length of that prefix. -/
theorem logBand_active_edges_factor {X : Type*} {n w ψ : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J L : ℕ)
    {F₀ φ χ : ℝ → ℝ} {H Hmin k r b C B D : ℝ} (x : X) (z : Space) (Q : X × Space → ℝ)
    (hL : scaledNarrowWindowActive n hn ha J Hmin ⊆ Finset.range L)
    (hH : 0 < H) (hH₁ : H < 1) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hl : ∀ u ≤ -1, F₀ u = 0) (hr : ∀ u ≥ 1, F₀ u = 1)
    (hd : ∀ u, |deriv F₀ u| ≤ D) (hφ : ∀ u ≥ b, φ u = 0)
    (hnratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hA : ∀ j ∈ scaledNarrowWindowActive n hn ha J Hmin,
      |φ (n j / (Real.log (1 / H) / a)) * Q (x, (n j)⁻¹ • z)| ≤ B)
    (hw : ∀ j ≤ L, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : (↑(Finset.range (L + 1)) : Set ℕ).Pairwise fun i j =>
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hψ : ∀ j ≤ L, |k - n j| ≤ w j → n j ≤ 2 * b * (Real.log (1 / H) / a) → ψ j = 1) :
    let s := scaledNarrowWindowActive n hn ha J Hmin
    let N := Real.log (1 / H) / a
    let A := fun j => if j ∈ s then φ (n j / N) * Q (x, (n j)⁻¹ • z) else 0
    let d := fun j => deriv F₀ ((k - n j) / w j) * (k * r / w j)
    let R := ∑ j ∈ Finset.range (L + 1), w j ^ 2 *
      (((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) * d j)
    (∑ j ∈ s, φ (n j / N) * ((d j - d (j + 1)) * Q (x, (n j)⁻¹ • z))) =
      (∑ j ∈ Finset.range (L + 1), ψ j / w j ^ 2 * χ ((k - n j) / w j)) * R ∧
      |R| ≤ (2 * B * D * |r|) * (C + 1) := by
  intro s N A d R
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hAb (j : ℕ) (_ : j < L) : |A j| ≤ B := by
    by_cases hj : j ∈ s
    · rw [show A j = φ (n j / N) * Q (x, (n j)⁻¹ • z) from ite_eq_left hj]
      exact hA j hj
    · rw [show A j = 0 from ite_eq_right hj, abs_zero]
      exact hB
  rw [logBand_active_edges_eq hn ha J L F₀ φ w H Hmin k (k * r) x z Q hL]
  exact logBand_edges_factor_and_bound L χ A hk hC hB hD hχ hχ₁ hl hr hd hAb hw hdisj
    (fun j hj hs hc => hψ j hj hs
      (logBand_edge_center_le_of_adjacent_coeff hN hb hφ hnratio s L j Q x z hc))

/-- The moving top cutoff has an inverse-logarithmic derivative bound on
the support of its derivative. -/
theorem abs_logBand_center_deriv_le {φ : ℝ → ℝ} {a H δ n b D : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hH₁ : H < 1) (hn : 0 ≤ n)
    (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hφ₀ : ∀ u ≥ b, φ u = 0) (hφ' : ∀ u, |deriv φ u| ≤ D) :
    let N := Real.log (1 / H) / a
    |deriv φ (n / N) * (-(n * (δ / a)) / N ^ 2)| ≤ D * (b * |δ / a|) / N := by
  intro N
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  by_cases h : n / N ≤ b
  · rw [abs_mul, abs_div, abs_neg, abs_mul, abs_of_nonneg hn, abs_of_pos (pow_pos hN 2)]
    have hle : n ≤ b * N := (div_le_iff₀ hN).1 h
    calc
      _ ≤ D * ((b * N) * |δ / a| / N ^ 2) :=
        mul_le_mul (hφ' _) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (sq_nonneg _)) (by positivity) hD
      _ = _ := by field_simp
  · have hx : b < n / N := lt_of_not_ge h
    have he : φ =ᶠ[𝓝 (n / N)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact hφ₀ u hu.le
    rw [he.deriv_eq, deriv_const, zero_mul, abs_zero]
    positivity

/-- A sum over any finite collection of bands has total weight at most one. -/
theorem sum_logBandWeight_le_one {F₀ : ℝ → ℝ} {n w : ℕ → ℝ} {k : ℝ}
    (s : Finset ℕ) (hF₀ : ∀ u, 0 ≤ F₀ u) (hF₁ : ∀ u, F₀ u ≤ 1)
    (hl : ∀ u ≤ -1, F₀ u = 0) (hr : ∀ u ≥ 1, F₀ u = 1)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    ∑ j ∈ s, logBandWeight F₀ n w j k ≤ 1 := by
  let L := s.sup id + 1
  have hsub : s ⊆ Finset.range L := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hnonneg (j : ℕ) : 0 ≤ logBandWeight F₀ n w j k := by
    unfold logBandWeight
    by_cases hj : n j + w j ≤ k
    · rw [hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [hj]))]
      exact sub_nonneg.mpr (hF₁ _)
    · rw [hl _ ((div_le_iff₀ (hw (j + 1))).2 (by linarith only [horder j, lt_of_not_ge hj])),
        sub_zero]
      exact hF₀ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)).trans ?_
  unfold logBandWeight
  rw [Finset.sum_range_sub' (fun j => F₀ ((k - n j) / w j))]
  exact (sub_le_self _ (hF₀ _)).trans (hF₁ _)

/-- The zeroth Hill product cancels for the actual scalar band test
weighted by the Hill current, before division by the scale. -/
theorem logBand_current_zeroth_eq_zero (k V q : ℝ) :
    (complexScaledHillGenerator k V)ᴴ * (q • hillCurrentMatrix) +
      (q • hillCurrentMatrix) * complexScaledHillGenerator k V = 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, complexScaledHillGenerator_current, smul_zero]

/-- The two pieces of the current transport symbol are the diagonal Hill
frequency coefficient and the current-weighted slow derivative and drift. -/
theorem logBand_current_symbol_eq {k : ℝ} (hk : k ≠ 0) (V r c q slow bracket : ℝ) :
    slow • hillCurrentMatrix +
        (positiveHillDriftMatrix r c)ᴴ * (q • hillCurrentMatrix) +
        (q • hillCurrentMatrix) * positiveHillDriftMatrix r c -
        bracket • hillCurrentFrequencySymbol k V =
      (slow + (r - 2 * c) * q) • hillCurrentMatrix +
        bracket • !![(((V / k ^ 2 - 1) / 2 : ℝ) : ℂ), 0; 0, -(1 / 2)] := by
  rw [Matrix.mul_smul, Matrix.smul_mul, add_assoc, ← smul_add,
    positiveHillDriftMatrix_current, ← mul_smul, mul_comm q, ← add_smul,
    sub_eq_add_neg, ← smul_neg, neg_hillCurrentFrequencySymbol_eq hk]

/-- The scaled Fourier product, expanded at the angular midpoint, has the
quadratic shift error required before division by the semiclassical scale.
The two separate symbol bounds can depend on the shifts. -/
theorem norm_logBand_midpoint_product_remainder_le
    {q f : Space → ℂ} {Q F H : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    (hq₀ : ∀ z, ‖q z‖ ≤ Q) (hf₀ : ∀ z, ‖f z‖ ≤ F)
    (hq₁ : ∀ z, ‖fderiv ℝ q z‖ ≤ Q) (hf₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ F)
    (hq₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ Q)
    (hf₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ F)
    (z l s : Space) :
    ‖q (z + (H / 2) • s) * f (z - (H / 2) • l) -
        q z * f z - weylShiftCorrection q f z (H • l) (H • s)‖ ≤
      (Q * F / 8) * H ^ 2 * (‖l‖ + ‖s‖) ^ 2 := by
  have hQ := (norm_nonneg _).trans (hq₀ z)
  have hF := (norm_nonneg _).trans (hf₀ z)
  have he := norm_weyl_shift_remainder_le hq hf z (H • l) (H • s)
    (fun t _ => hq₁ _) (fun t _ => hq₂ _) (fun t _ => hf₁ _) (fun t _ => hf₂ _)
  simp only [smul_smul, show (1 / 2 : ℝ) * H = H / 2 by ring,
    neg_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hH] at he
  rw [neg_smul, ← sub_eq_add_neg] at he
  refine he.trans ?_
  calc
    _ ≤ (Q * (H * ‖s‖) ^ 2 * F + Q * F * (H * ‖l‖) ^ 2) / 8 +
        Q * F * (H * ‖s‖) * (H * ‖l‖) / 4 := by
      gcongr
      · exact hf₀ _
      · exact hq₀ _
    _ = _ := by ring

/-- With two logarithmic jet losses the divided quadratic midpoint error
is bounded by `H ^ (1 - 2/100)` times the quadratic shift weight. -/
theorem norm_logBand_divided_product_remainder_le
    {q f : Space → ℂ} {Q F H : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    (hq₀ : ∀ z, ‖q z‖ ≤ Q * H ^ (-(1 / 100 : ℝ)))
    (hf₀ : ∀ z, ‖f z‖ ≤ F * H ^ (-(1 / 100 : ℝ)))
    (hq₁ : ∀ z, ‖fderiv ℝ q z‖ ≤ Q * H ^ (-(1 / 100 : ℝ)))
    (hf₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ F * H ^ (-(1 / 100 : ℝ)))
    (hq₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ Q * H ^ (-(1 / 100 : ℝ)))
    (hf₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ F * H ^ (-(1 / 100 : ℝ)))
    (z l s : Space) :
    ‖(q (z + (H / 2) • s) * f (z - (H / 2) • l) -
        q z * f z - weylShiftCorrection q f z (H • l) (H • s)) / (H : ℂ)‖ ≤
      (Q * F / 8) * H ^ (1 - 2 / 100 : ℝ) * (‖l‖ + ‖s‖) ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  refine ((div_le_div_iff_of_pos_right hH).2
    (norm_logBand_midpoint_product_remainder_le hH hq hf hq₀ hf₀ hq₁ hf₁ hq₂ hf₂ z l s)).trans_eq ?_
  rw [show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
    Real.rpow_add hH, Real.rpow_one, Real.rpow_add hH]
  field_simp

/-- A separated displaced product is supported on a tail of the total
absolute shift, measured before any inverse scale is applied. -/
theorem logBand_separated_midpoint_shifts {H c : ℝ} (hH : 0 < H)
    {U V : Set Space} (hsep : ∀ x ∈ U, ∀ y ∈ V, c ≤ ‖x - y‖)
    {z l s : Space} (hx : z + (H / 2) • s ∈ U) (hy : z - (H / 2) • l ∈ V) :
    (2 * c) / H ≤ ‖l‖ + ‖s‖ := by
  have hb := hsep _ hx _ hy
  rw [show z + (H / 2) • s - (z - (H / 2) • l) = (H / 2) • (s + l) by
    rw [smul_add]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < H / 2)] at hb
  rw [div_le_iff₀ hH]
  have ht := mul_le_mul_of_nonneg_left (norm_add_le s l) (show 0 ≤ H / 2 by positivity)
  rw [add_comm ‖s‖ ‖l‖] at ht
  linarith only [hb, ht]

/-- The sixth moment bounds the separated product tail by four powers of
the scale, prior to division. This includes zero shifts from constant parts
when they are represented in the shift measures. -/
theorem logBand_tail_second_moment_le {μ ν : Measure Space} {H ρ : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ)
    (h₂ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (h₆ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 6) (μ.prod ν)) :
    (∫ p in {p : Space × Space | ρ / H < ‖p.1‖ + ‖p.2‖},
      (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ≤
      (H / ρ) ^ 4 * (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 6 ∂(μ.prod ν)) :=
  weyl_level_gap_tail_moment_le hH hρ 4 h₂ h₆

/-- The sum of the moving top-cutoff terms keeps the inverse-logarithmic
bound, since the nonnegative band weights have sum at most one. -/
theorem abs_logBand_sum_center_deriv_le {n : ℕ → ℝ} {φ : ℝ → ℝ}
    {a H δ b D M : ℝ} (s : Finset ℕ) (ω U : ℕ → ℝ)
    (ha : 0 < a) (hH : 0 < H) (hH₁ : H < 1) (hn : ∀ j ∈ s, 0 ≤ n j)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hφ₀ : ∀ u ≥ b, φ u = 0) (hφ' : ∀ u, |deriv φ u| ≤ D)
    (hω : ∀ j ∈ s, 0 ≤ ω j) (hsum : ∑ j ∈ s, ω j ≤ 1)
    (hU : ∀ j ∈ s, |U j| ≤ M) :
    let N := Real.log (1 / H) / a
    |∑ j ∈ s, deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) * (ω j * U j)| ≤
      (D * (b * |δ / a|) / N) * M := by
  intro N
  let C := D * (b * |δ / a|) / N
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∑ j ∈ s, |deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) * (ω j * U j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (C * M) * ω j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul (ω j), abs_of_nonneg (hω j hj), mul_comm (ω j), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (abs_logBand_center_deriv_le ha hH hH₁ (hn j hj) hb hD hφ₀ hφ')
          (hU j hj) (abs_nonneg _) hC) (hω j hj)
    _ = (C * M) * ∑ j ∈ s, ω j := by rw [Finset.mul_sum]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hM)

/-- A separated raw amplitude gives an operator bound before division by
`H`. Its value bound needs only a shift moment on the separated region. -/
theorem exists_logBand_separated_fourier_error
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H ρ C : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hC : 0 ≤ C)
    {e : Space × Space → Space → ℂ} (he : Measurable (Function.uncurry e))
    (hzero : ∀ p y, ‖p.1‖ + ‖p.2‖ ≤ ρ / H → e p y = 0)
    (hbound : ∀ p y, ‖e p y‖ ≤ C * (‖p.1‖ + ‖p.2‖) ^ 2)
    (h₂ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (h₆ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 6) (μ.prod ν)) :
    ∃ T : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space),
      (∀ u : Lp ℂ 2 (volume : Measure Space), T u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖T‖ ≤ C * (H / ρ) ^ 4 *
        (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 6 ∂(μ.prod ν)) := by
  let far := {p : Space × Space | ρ / H < ‖p.1‖ + ‖p.2‖}
  let m := fun p : Space × Space => C * (‖p.1‖ + ‖p.2‖) ^ 2
  have hfar : MeasurableSet far :=
    measurableSet_lt measurable_const (measurable_fst.norm.add measurable_snd.norm)
  have hm : Measurable m :=
    measurable_const.mul ((measurable_fst.norm.add measurable_snd.norm).pow_const (2 : ℕ))
  obtain ⟨T, hT, hn⟩ := exists_weyl_pair_integral_clm
    (μ := μ) (ν := ν) he (hm.indicator hfar) ((h₂.const_mul C).indicator hfar) (fun p y => by
      by_cases hp : p ∈ far
      · rw [indicator_of_mem hp]
        exact hbound p y
      · rw [indicator_of_notMem hp, hzero p y (le_of_not_gt hp), norm_zero])
  refine ⟨T, hT, hn.trans ?_⟩
  rw [integral_indicator hfar]
  change (∫ p in far, C * (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ≤ _
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (logBand_tail_second_moment_le hH hρ h₂ h₆) hC

/-- Fourier commutator errors at the logarithmic scale. The central error
has order `H ^ (1 - 2/100)`. The separated error has four additional
powers from the shift moment. The identity is on the actual Fourier
products in both orders. -/
theorem exists_logBand_fourier_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H Q F L ρ : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ} {G : Set Space}
    (hq : SemiclassicalWeylBounds H (Q * H ^ (-(1 / 100 : ℝ))) q)
    (hf : SemiclassicalWeylBounds H (F * H ^ (-(1 / 100 : ℝ))) f)
    (hH : 0 < H) (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hχ : Measurable χ) (hχ₁ : ∀ y, ‖χ y‖ ≤ 1)
    (hLip : ∀ y y', ‖χ y - χ y'‖ ≤ L * H * ‖y - y'‖)
    (hplateau : ∀ p y, weylPairPoissonAmplitude q f p y ≠ 0 → χ y = 1)
    (hG : MeasurableSet G)
    (hflat : ∀ y ∉ G, ∃ c : ℂ, ∀ l x : Space, ‖x - y‖ ≤ ρ / H →
      q l x = if l = 0 then c else 0)
    (hm₁ : Integrable (fun p : Space × Space => ‖p.1‖ + ‖p.2‖) (μ.prod ν))
    (hm₂ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (hm₆ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 6) (μ.prod ν)) :
    let FourierL2 := Lp ℂ 2 (volume : Measure Space)
    let C := Q * F * (1 / 4 + L / 2)
    ∃ A R E : FourierL2 →L[ℂ] FourierL2,
      ‖R‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) *
        (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ∧
      ‖E‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) * (H / ρ) ^ 4 *
        (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 6 ∂(μ.prod ν)) ∧
      ∀ (u z g : FourierL2), (∃ U : ℝ, ∀ x, ‖u x‖ ≤ U) →
        z =ᵐ[volume] (fun y => χ y * u y) → g =ᵐ[volume] G.indicator (⇑u) →
        (fun x => (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f u) x -
          weylFourierOp ν f (weylFourierOp μ q u) x)) =ᵐ[volume] ⇑(A z + R g + E u) := by
  intro FourierL2 C
  obtain ⟨A, R, E, _, hR, hE, heq⟩ := weyl_level_gap_cutoff_insertion
    hq hf hH hL hρ hχ hχ₁ hLip hplateau hG hflat hm₁ hm₂
  have hscale :
      H * (Q * H ^ (-(1 / 100 : ℝ)) * (F * H ^ (-(1 / 100 : ℝ))) *
        (1 / 4 + L / 2)) = C * H ^ (1 - 2 / 100 : ℝ) := by
    rw [show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
      Real.rpow_add hH, Real.rpow_one, Real.rpow_add hH]
    dsimp only [C]
    ring
  rw [hscale] at hR hE
  refine ⟨A, R, E, hR, hE.trans ?_, heq⟩
  rw [mul_assoc (C * H ^ (1 - 2 / 100 : ℝ)) ((H / ρ) ^ 4)]
  apply mul_le_mul_of_nonneg_left (logBand_tail_second_moment_le hH hρ hm₂ hm₆)
  dsimp only [C]
  positivity

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Physical Weyl realization with the logarithmic jet loss. The supremum
bound can be used for the band test, the edge quotient, or the moving top
cutoff term. The Fourier formula uses the angular midpoint. -/
theorem exists_logBand_weyl_of_jets {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Space → Space → Mat₂} {p : Space → Mat₂} {H L M : ℝ},
        0 < H → 0 ≤ L →
        (∀ i j, ContDiff ℝ 10 (fun t : Space × Space => a t.1 t.2 i j)) →
        (∀ z i j, tsupport (fun y => a y z i j) ⊆ K) →
        (∀ n ≤ 10, ∀ t i j,
          ‖iteratedFDeriv ℝ n (fun v : Space × Space => a v.1 v.2 i j) t‖ ≤
            L * H ^ (-(1 / 100 : ℝ))) →
        (∀ i j, ContDiff ℝ 2 (fun z => p z i j)) →
        (∀ z i j, ‖p z i j‖ ≤ L * H ^ (-(1 / 100 : ℝ))) →
        (∀ z i j, ‖fderiv ℝ (fderiv ℝ (fun w => p w i j)) z‖ ≤ L * H ^ (-(1 / 100 : ℝ))) →
        (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (a y z + p z)‖ ≤ M) →
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = windowMatrixWeylPairing
            (fun i j l z => windowMatrixSpatialFourier a z i j l) p (2 * Real.pi * H) u v) ∧
          ‖W‖ ≤ M + C * L * H ^ (1 - 1 / 100 : ℝ) ∧
          ((∀ y z, (a y z + p z).PosSemidef) →
            ∀ u, -(C * L * H ^ (1 - 1 / 100 : ℝ)) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re) := by
  obtain ⟨C, hC, hw⟩ := exists_window_physical_weyl_of_contDiff hK
  refine ⟨C, hC, ?_⟩
  intro a p H L M hH hL ha hs hder hp hp₀ hp₂ hsup
  obtain ⟨W, hW, hn, hg⟩ := hw hH (mul_nonneg hL (Real.rpow_nonneg hH.le _))
    ha hs hder hp hp₀ hp₂ hsup
  have he : C * H * (L * H ^ (-(1 / 100 : ℝ))) = C * L * H ^ (1 - 1 / 100 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_one]
    ring
  exact ⟨W, hW, he ▸ hn, he ▸ hg⟩

/-- The compactly supported current test is realized as the physical Weyl
operator of the rescaled band sum itself. Its frequency argument remains
the angular midpoint used by the matrix Fourier pairing. -/
theorem exists_logBand_current_weyl {K : Set Space} (hK : IsCompact K)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) (F₀ φ : ℝ → ℝ) (w : ℕ → ℝ) (k : Space → Space → ℝ)
    (Q : Space × Space → ℝ) {H L M : ℝ} (hH : 0 < H) (hL : 0 ≤ L) :
    let S := fun y z => logBandSymbol hn ha J F₀ φ w H (k y z) y z Q • hillCurrentMatrix
    (∀ i j, ContDiff ℝ 10 (fun t : Space × Space => S t.1 t.2 i j)) →
    (∀ z i j, tsupport (fun y => S y z i j) ⊆ K) →
    (∀ n ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space => S v.1 v.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
    (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (S y z)‖ ≤ M) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ W : PairL² →L[ℂ] PairL²,
      (∀ u v, ⟪v, W u⟫_ℂ = windowMatrixWeylPairing
        (fun i j l z => windowMatrixSpatialFourier S z i j l)
        (fun _ => 0) (2 * Real.pi * H) u v) ∧
      ‖W‖ ≤ M + C * L * H ^ (1 - 1 / 100 : ℝ) := by
  intro S hs hc hjet hM
  obtain ⟨C, hC, hw⟩ := exists_logBand_weyl_of_jets hK
  have hbound : 0 ≤ L * H ^ (-(1 / 100 : ℝ)) :=
    mul_nonneg hL (Real.rpow_nonneg hH.le _)
  obtain ⟨W, hW, hnorm, _⟩ := hw (a := S) (p := fun _ => 0) hH hL hs hc hjet
    (fun i j => by simpa only [Matrix.zero_apply] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : Space => (0 : ℂ))))
    (fun z i j => by simpa only [Matrix.zero_apply, norm_zero] using hbound)
    (fun z i j => by
      have hz : fderiv ℝ (fun _ : Space => (0 : ℂ)) = fun _ => 0 :=
        funext fun y => fderiv_const_apply (x := y) 0
      simp only [Matrix.zero_apply, hz]
      rw [fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
      exact hbound)
    (fun y z => by simpa only [add_zero] using hM y z)
  exact ⟨C, hC, W, hW, hnorm⟩

local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

section Integrated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

/-- Exact integration of the differentiated quadratic test for an
unweighted operator curve. This allows the Hill and transport products to
be expanded after the adjoint has been moved off the field. -/
theorem integral_logBand_current_derivative {a b : ℝ} {Z F : ℝ → E}
    {G S D : ℝ → Op}
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t (Z t) + F t) t)
    (hS : ∀ t ∈ uIcc a b, HasDerivAt S (D t) t)
    (hend₁ : ⟪Z a, S a (Z a)⟫_ℂ = 0) (hend₂ : ⟪Z b, S b (Z b)⟫_ℂ = 0)
    (hint : IntervalIntegrable (fun t =>
      ⟪Z t, D t (Z t) + (G t).adjoint (S t (Z t)) + S t (G t (Z t))⟫_ℂ +
        ⟪Z t, S t (F t)⟫_ℂ + ⟪F t, S t (Z t)⟫_ℂ) volume a b) :
    (∫ t in a..b,
      ⟪Z t, D t (Z t) + (G t).adjoint (S t (Z t)) + S t (G t (Z t))⟫_ℂ +
        ⟪Z t, S t (F t)⟫_ℂ + ⟪F t, S t (Z t)⟫_ℂ) = 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) := hasDerivAt_frozen_quadratic
    (H := fun _ => 1) (Q := S) (A := G t) (T := D t) (R := 0)
    (hasDerivAt_const t (1 : ℝ)) one_ne_zero
    (by simpa only [inv_one, one_smul] using hZ t ht)
    (by simpa only [inv_one, one_smul, add_zero] using hS t ht)
  have hd' (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun u => ⟪Z u, S u (Z u)⟫_ℂ)
        (⟪Z t, D t (Z t) + (G t).adjoint (S t (Z t)) + S t (G t (Z t))⟫_ℂ +
          ⟪Z t, S t (F t)⟫_ℂ + ⟪F t, S t (Z t)⟫_ℂ) t := by
    simpa only [one_smul, zero_smul, zero_apply, zero_add] using hd t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hint, hend₁, hend₂, sub_zero]

omit [CompleteSpace E] in
private theorem logBand_pairing_bound {a b : ℝ} (hab : a ≤ b) {Z W : ℝ → E}
    (hZ : MemLp Z 2 (μ[a,b])) (hW : MemLp W 2 (μ[a,b])) :
    IntervalIntegrable (fun t => ⟪Z t, W t⟫_ℂ) volume a b ∧
    ‖∫ t in a..b, ⟪Z t, W t⟫_ℂ‖ ≤
      (∫ t, ‖Z t‖ ^ 2 ∂μ[a,b]) ^ (1 / 2 : ℝ) *
        (∫ t, ‖W t‖ ^ 2 ∂μ[a,b]) ^ (1 / 2 : ℝ) := by
  have hprod := hZ.norm.integrable_mul hW.norm
  have hinner : Integrable (fun t => ⟪Z t, W t⟫_ℂ) (μ[a,b]) := hprod.mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hZ.aestronglyMeasurable.prodMk hW.aestronglyMeasurable))
    (Eventually.of_forall fun t => norm_inner_le_norm (Z t) (W t))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hinner, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hinner.norm hprod (fun t => norm_inner_le_norm (Z t) (W t))).trans ?_)
  have hpq : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simpa only [Real.rpow_two, one_div, Pi.mul_apply] using
    integral_mul_norm_le_Lp_mul_Lq hpq (hp.symm ▸ hZ) (hp.symm ▸ hW)

/-- The integrated narrow localization estimate makes the edge pairing
small against the same time-square-integrable field. -/
theorem norm_integral_logBand_edge_le {a b h c A Cg Cs Ct B M : ℝ}
    (hab : a ≤ b) (hh₀ : 0 ≤ h) (hh : h ≤ 1) (hc : 0 < c)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    {H : ℝ → ℝ} {Z : ℝ → E} {L S Q R T : ℝ → Op}
    (hH : ∀ t ∈ Ioc a b, 0 < H t ∧ H t ≤ h)
    (hZ : MemLp Z 2 (μ[a,b])) (hM : lpNorm Z 2 (μ[a,b]) ≤ M)
    (hL : MemLp (fun t => L t (Z t)) 2 (μ[a,b]))
    (hQm : AEStronglyMeasurable (fun t => Q t (Z t)) (μ[a,b]))
    (hTm : AEStronglyMeasurable (fun t => T t (Z t)) (μ[a,b]))
    (hQ : ∀ t ∈ Ioc a b, (Q t).adjoint = Q t)
    (hpair : (∫ t in a..b, (⟪Z t, L t (Z t)⟫_ℂ).re) ≤ A * h ^ (1 / 2 : ℝ))
    (hgard : ∀ t ∈ Ioc a b, -(Cg * H t ^ (1 - 1 / 100 : ℝ) * ‖Z t‖ ^ 2) ≤
      (⟪Z t, (L t - c • S t) (Z t)⟫_ℂ).re)
    (hcomp : ∀ t ∈ Ioc a b, ‖S t - (Q t).comp (Q t)‖ ≤ Cs * H t ^ (1 - 2 / 100 : ℝ))
    (hR : ∀ t ∈ Ioc a b, ‖R t‖ ≤ B)
    (hT : ∀ t ∈ Ioc a b, ‖T t - (R t).comp (Q t)‖ ≤ Ct * H t ^ (1 - 2 / 100 : ℝ)) :
    let K := (A + (Cg + c * Cs) * M ^ 2) / c
    IntervalIntegrable (fun t => ⟪Z t, T t (Z t)⟫_ℂ) volume a b ∧
    ‖∫ t in a..b, ⟪Z t, T t (Z t)⟫_ℂ‖ ≤
      M * ((2 * B ^ 2 * K + 2 * Ct ^ 2 * M ^ 2) * h ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  intro K
  obtain ⟨_, hT₂, hTsq⟩ := narrow_integrated_localization_and_transition
    hab hh₀ hh hc hCg hCs hCt hH hZ hM hL hQm hTm hQ hpair hgard hcomp hR hT
  rw [intervalIntegral.integral_of_le hab] at hTsq
  obtain ⟨hint, hb⟩ := logBand_pairing_bound hab hZ hT₂
  refine ⟨hint, hb.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
    (lpNorm_nonneg.trans hM))⟩
  · have heq : lpNorm Z 2 (μ[a,b]) = (∫ t, ‖Z t‖ ^ 2 ∂μ[a,b]) ^ (1 / 2 : ℝ) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hZ.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    exact heq ▸ hM
  · exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hTsq (by norm_num)

/-- Split the integrated current derivative into its retained operator, edge
and top-cutoff operators, the operator defect, and the two forcing pairings.
The defect is computed directly from the derivative and generator. -/
theorem integral_logBand_current_decomposition
    {a b : ℝ} (hab : a ≤ b) {Z F : ℝ → E} {G S D P T U : ℝ → Op}
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t (Z t) + F t) t)
    (hS : ∀ t ∈ uIcc a b, HasDerivAt S (D t) t)
    (hend₁ : ⟪Z a, S a (Z a)⟫_ℂ = 0) (hend₂ : ⟪Z b, S b (Z b)⟫_ℂ = 0)
    (hZ₂ : MemLp Z 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b]))
    (hSF : MemLp (fun t => S t (F t)) 2 (μ[a,b]))
    (hSZ : MemLp (fun t => S t (Z t)) 2 (μ[a,b]))
    (hP : MemLp (fun t => P t (Z t)) 2 (μ[a,b]))
    (hT : MemLp (fun t => T t (Z t)) 2 (μ[a,b]))
    (hU : MemLp (fun t => U t (Z t)) 2 (μ[a,b])) :
    let R := fun t => D t + (G t).adjoint.comp (S t) + (S t).comp (G t) - P t - T t - U t
    MemLp (fun t => R t (Z t)) 2 (μ[a,b]) →
    (∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ) =
      -((∫ t in a..b, ⟪Z t, T t (Z t)⟫_ℂ) +
        (∫ t in a..b, ⟪Z t, U t (Z t)⟫_ℂ) +
        (∫ t in a..b, ⟪Z t, R t (Z t)⟫_ℂ) +
        (∫ t in a..b, ⟪Z t, S t (F t)⟫_ℂ) +
        (∫ t in a..b, ⟪F t, S t (Z t)⟫_ℂ)) := by
  intro R hR
  have hPi := (logBand_pairing_bound hab hZ₂ hP).1
  have hTi := (logBand_pairing_bound hab hZ₂ hT).1
  have hUi := (logBand_pairing_bound hab hZ₂ hU).1
  have hRi := (logBand_pairing_bound hab hZ₂ hR).1
  have hSFi := (logBand_pairing_bound hab hZ₂ hSF).1
  have hSZi := (logBand_pairing_bound hab hF₂ hSZ).1
  have heq (t : ℝ) :
      ⟪Z t, D t (Z t) + (G t).adjoint (S t (Z t)) + S t (G t (Z t))⟫_ℂ =
      ⟪Z t, P t (Z t)⟫_ℂ + ⟪Z t, T t (Z t)⟫_ℂ +
        ⟪Z t, U t (Z t)⟫_ℂ + ⟪Z t, R t (Z t)⟫_ℂ := by
    simp only [R, add_apply, sub_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_sub_right]
    abel
  have hint := (((((hPi.add hTi).add hUi).add hRi).add hSFi).add hSZi)
  have hzero := integral_logBand_current_derivative hZ hS hend₁ hend₂
    (by simpa only [heq] using hint)
  simp_rw [heq] at hzero
  rw [intervalIntegral.integral_add ((((hPi.add hTi).add hUi).add hRi).add hSFi) hSZi,
    intervalIntegral.integral_add (((hPi.add hTi).add hUi).add hRi) hSFi,
    intervalIntegral.integral_add ((hPi.add hTi).add hUi) hRi,
    intervalIntegral.integral_add (hPi.add hTi) hUi, intervalIntegral.integral_add hPi hTi] at hzero
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hzero)

omit [CompleteSpace E] in
/-- Spacetime (L²) decay of one factor controls its pairing with a
bounded factor, even on varying time intervals. -/
theorem tendsto_logBand_pairing_of_sq_decay {ι : Type*} {l : Filter ι}
    {a b : ι → ℝ} {Z W : ι → ℝ → E} {M : ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hZ : ∀ i, MemLp (Z i) 2 (μ[a i,b i])) (hW : ∀ i, MemLp (W i) 2 (μ[a i,b i]))
    (hZb : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂μ[a i,b i]) ≤ M)
    (hWd : Tendsto (fun i => ∫ t, ‖W i t‖ ^ 2 ∂μ[a i,b i]) l (𝓝 0)) :
    Tendsto (fun i => ∫ t in a i..b i, ⟪Z i t, W i t⟫_ℂ) l (𝓝 0) := by
  let m := fun i => (∫ t, ‖W i t‖ ^ 2 ∂μ[a i,b i]) ^ (1 / 2 : ℝ)
  have hm : Tendsto m l (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp hWd
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), m] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun i => M ^ (1 / 2 : ℝ) * m i) (fun _ => norm_nonneg _)
    (fun i => ?_) ?_
  · exact (logBand_pairing_bound (hab i) (hZ i) (hW i)).2.trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) (hZb i) (by norm_num))
        (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _))
  · simpa only [mul_zero] using hm.const_mul (M ^ (1 / 2 : ℝ))

/-- Decay of the separate edge, top, operator-defect and localized forcing
fields implies decay of the retained integrated current pairing. The
defect uses the full generator appearing in the field derivative. -/
theorem tendsto_logBand_retained_pairing_of_sq_decay
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {Z F : ι → ℝ → E}
    {G S D P T U : ι → ℝ → Op} {M : ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hZ : ∀ i t, t ∈ uIcc (a i) (b i) → HasDerivAt (Z i) (G i t (Z i t) + F i t) t)
    (hS : ∀ i t, t ∈ uIcc (a i) (b i) → HasDerivAt (S i) (D i t) t)
    (ha : ∀ i, ⟪Z i (a i), S i (a i) (Z i (a i))⟫_ℂ = 0)
    (hb : ∀ i, ⟪Z i (b i), S i (b i) (Z i (b i))⟫_ℂ = 0)
    (hself : ∀ i t, (S i t).adjoint = S i t)
    (hZ₂ : ∀ i, MemLp (Z i) 2 (μ[a i,b i]))
    (hF₂ : ∀ i, MemLp (F i) 2 (μ[a i,b i]))
    (hZb : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂μ[a i,b i]) ≤ M)
    (hSF : ∀ i, MemLp (fun t => S i t (F i t)) 2 (μ[a i,b i]))
    (hSZ : ∀ i, MemLp (fun t => S i t (Z i t)) 2 (μ[a i,b i]))
    (hP : ∀ i, MemLp (fun t => P i t (Z i t)) 2 (μ[a i,b i]))
    (hT : ∀ i, MemLp (fun t => T i t (Z i t)) 2 (μ[a i,b i]))
    (hU : ∀ i, MemLp (fun t => U i t (Z i t)) 2 (μ[a i,b i]))
    (hTed : Tendsto (fun i => ∫ t, ‖T i t (Z i t)‖ ^ 2 ∂μ[a i,b i]) l (𝓝 0))
    (hUed : Tendsto (fun i => ∫ t, ‖U i t (Z i t)‖ ^ 2 ∂μ[a i,b i]) l (𝓝 0))
    (hFed : Tendsto (fun i => ∫ t, ‖S i t (F i t)‖ ^ 2 ∂μ[a i,b i]) l (𝓝 0)) :
    let R := fun i t =>
      D i t + (G i t).adjoint.comp (S i t) + (S i t).comp (G i t) - P i t - T i t - U i t
    (∀ i, MemLp (fun t => R i t (Z i t)) 2 (μ[a i,b i])) →
    Tendsto (fun i => ∫ t, ‖R i t (Z i t)‖ ^ 2 ∂μ[a i,b i]) l (𝓝 0) →
    Tendsto (fun i => ∫ t in a i..b i, ⟪Z i t, P i t (Z i t)⟫_ℂ) l (𝓝 0) := by
  intro R hR hRed
  have h₁ := tendsto_logBand_pairing_of_sq_decay hab hZ₂ hT hZb hTed
  have h₂ := tendsto_logBand_pairing_of_sq_decay hab hZ₂ hU hZb hUed
  have h₃ := tendsto_logBand_pairing_of_sq_decay hab hZ₂ hR hZb hRed
  have h₄ := tendsto_logBand_pairing_of_sq_decay hab hZ₂ hSF hZb hFed
  have h₅ : Tendsto (fun i => ∫ t in a i..b i, ⟪F i t, S i t (Z i t)⟫_ℂ) l (𝓝 0) := by
    have he (i : ι) :
        (∫ t in a i..b i, ⟪F i t, S i t (Z i t)⟫_ℂ) =
        star (∫ t in a i..b i, ⟪Z i t, S i t (F i t)⟫_ℂ) := by
      rw [intervalIntegral.integral_of_le (hab i), intervalIntegral.integral_of_le (hab i)]
      have hp (t : ℝ) : ⟪F i t, S i t (Z i t)⟫_ℂ = star ⟪Z i t, S i t (F i t)⟫_ℂ := by
        rw [show star ⟪Z i t, S i t (F i t)⟫_ℂ = ⟪S i t (F i t), Z i t⟫_ℂ from
          inner_conj_symm .., ← ContinuousLinearMap.adjoint_inner_right, hself]
      simp_rw [hp]
      exact integral_conj
    simpa only [← he, star_zero] using h₄.star
  have heq (i : ι) := integral_logBand_current_decomposition (hab i) (hZ i) (hS i)
    (ha i) (hb i) (hZ₂ i) (hF₂ i) (hSF i) (hSZ i) (hP i) (hT i) (hU i) (hR i)
  simp_rw [heq]
  simpa only [add_zero, neg_zero] using ((((h₁.add h₂).add h₃).add h₄).add h₅).neg

end Integrated

/-- An inverse logarithmic bound tends to zero along positive scales. -/
theorem tendsto_logBand_inv_window {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => (Real.log (1 / h i) / a)⁻¹) l (𝓝 0) := by
  have hlog : Tendsto (fun i => Real.log (1 / h i) / a) l atTop := by
    simp only [one_div, Real.log_inv]
    exact ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh))).atTop_div_const ha
  exact tendsto_inv_atTop_zero.comp hlog

/-- A pairing with a vanishing slice operator bound tends to zero when the
time-square-integral of the field is bounded. The intervals can vary with
the scale. -/
theorem tendsto_logBand_small_operator_pairing
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter ι} {a b ε : ι → ℝ} {Z : ι → ℝ → E}
    {T : ι → ℝ → E →L[ℂ] E} {M : ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hZ : ∀ i, MemLp (Z i) 2 (μ[a i,b i]))
    (hTm : ∀ i, AEStronglyMeasurable (fun t => T i t (Z i t)) (μ[a i,b i]))
    (hM : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂μ[a i,b i]) ≤ M)
    (hε : Tendsto ε l (𝓝 0)) (hε₀ : ∀ i, 0 ≤ ε i)
    (hT : ∀ i t, t ∈ Ioc (a i) (b i) → ‖T i t‖ ≤ ε i) :
    Tendsto (fun i => ∫ t in a i..b i, ⟪Z i t, T i t (Z i t)⟫_ℂ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun i => ε i * M) (fun _ => norm_nonneg _) (fun i => ?_) ?_
  · let τ := μ[a i,b i]
    let p := fun t => ⟪Z i t, T i t (Z i t)⟫_ℂ
    have hmajor : Integrable (fun t => ε i * ‖Z i t‖ ^ 2) τ :=
      (hZ i).norm.integrable_sq.const_mul _
    have hdom : ∀ᵐ t ∂τ, ‖p t‖ ≤ ε i * ‖Z i t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      calc
        _ ≤ ‖Z i t‖ * ‖T i t (Z i t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Z i t‖ * (ε i * ‖Z i t‖) := mul_le_mul_of_nonneg_left
          (((T i t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT i t ht) (norm_nonneg _)))
          (norm_nonneg _)
        _ = _ := by ring
    have hp : Integrable p τ := hmajor.mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((hZ i).aestronglyMeasurable.prodMk (hTm i))) hdom
    rw [intervalIntegral.integral_of_le (hab i)]
    calc
      _ ≤ ∫ t, ‖p t‖ ∂τ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ε i * ‖Z i t‖ ^ 2 ∂τ := integral_mono_ae hp.norm hmajor hdom
      _ ≤ ε i * M := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM i) (hε₀ i)
  · simpa only [zero_mul] using hε.mul_const M

end NLW
