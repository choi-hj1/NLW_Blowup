module

public import NLW.Acoustic.OutgoingResidualInputsFurther

/-! # Discharging continuity, integrability, residual-scaling, and linear coupling inputs

This module continues `NLW.Acoustic.OutgoingResidualInputsFurther` by
discharging the remaining regularity and pointwise-reduction hypotheses in
`outgoing_high_prefix_inequality_of_decomp_and_linear_coupling`: the continuity
of the square-root outgoing energy density, the interval integrability of the
quadratic densities on `[a, b]`, the elimination of the forcing pair `(f, h)`
in favor of `fr + fc` and `hr + hc`, the scaling factor in the continuity of
the iterated time derivatives of the residual data, and the reduction of the
lower-rank linear coupling bound from `|w k t| + √(t * w k t ^ 2 + v k t ^ 2)`
to `|w k t| + |v k t|`.
-/

public section

namespace NLW

open Function MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

/-- Section 4.4, (4.31): continuity of `w` and `v` on `[a, b]` implies continuity of the square-root
outgoing energy density on `[a, b]`. -/
theorem outgoing_high_sqrt_energy_continuousOn
    {a b : ℝ} {w v : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun t ↦ Real.sqrt (t * w t ^ 2 + v t ^ 2)) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn ((continuousOn_id.mul (hw.pow 2)).add (hv.pow 2))

/-- Section 4.4, (4.31): continuity of `w` on `[a, b]` implies interval integrability of `w ^ 2` on
`[a, b]`. -/
theorem outgoing_high_w_sq_intervalIntegrable
    {a b : ℝ} {w : ℝ → ℝ} (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) :
    IntervalIntegrable (fun t ↦ w t ^ 2) volume a b :=
  (hw.pow 2).intervalIntegrable_of_Icc hab

/-- Section 4.4, (4.31): continuity of `w` and `v` on `[a, b]` implies interval integrability of the
outgoing energy density `t * w ^ 2 + v ^ 2`. -/
theorem outgoing_high_energy_intervalIntegrable
    {a b : ℝ} {w v : ℝ → ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    IntervalIntegrable (fun t ↦ t * w t ^ 2 + v t ^ 2) volume a b :=
  ((continuousOn_id.mul (hw.pow 2)).add (hv.pow 2)).intervalIntegrable_of_Icc hab

/-- Section 4.4, (4.31): continuity of `f` and `h` on `[a, b]` implies interval integrability of `f
^ 2 + h ^ 2` on `[a, b]`. -/
theorem outgoing_high_pair_sq_intervalIntegrable
    {a b : ℝ} {f h : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    IntervalIntegrable (fun t ↦ f t ^ 2 + h t ^ 2) volume a b :=
  ((hf.pow 2).add (hh.pow 2)).intervalIntegrable_of_Icc hab

/-- Section 4.4, (4.31): multiplying a jointly continuous iterated time derivative on `[a, b] × X`
by `ε ^ (2 * k)` preserves joint continuity. -/
theorem outgoing_high_scaled_iteratedDeriv_continuousOn
    {a b ε : ℝ} (k : ℕ) {f₀ : ℝ → X → ℝ}
    (hf₀ : ContinuousOn (uncurry fun t x ↦ iteratedDeriv k (fun s ↦ f₀ s x) t)
      (Icc a b ×ˢ (univ : Set X))) :
    ContinuousOn
      (uncurry fun t x ↦ ε ^ (2 * k) * iteratedDeriv k (fun s ↦ f₀ s x) t)
      (Icc a b ×ˢ (univ : Set X)) :=
  continuousOn_const.mul hf₀

/-- Section 4.4, (4.31): for `0 ≤ t`, a linear lower-rank coupling bound in terms of `|w k| + |v k|`
implies the linear bound in terms of `|w k| + √(t * w k ^ 2 + v k ^ 2)`. -/
theorem outgoing_high_abs_sum_coupling_of_component_bounds
    {ι : Type*} (s : Finset ι) {t M c : ℝ} {w v : ι → ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hc : |c| ≤ M * ∑ k ∈ s, (|w k| + |v k|)) :
    |c| ≤ M * ∑ k ∈ s, (|w k| + Real.sqrt (t * w k ^ 2 + v k ^ 2)) := by
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ hM)
  refine Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg ht (sq_nonneg _)))

/-- Section 4.4, (4.24) and (4.31): restatement of
`outgoing_high_prefix_inequality_of_decomp_and_linear_coupling` with the forcing pair `(f, h)`
substituted as `(fr + fc, hr + hc)`, the continuity and interval-integrability inputs derived from
`ContinuousOn` on `[a, b]`, the scaled residual continuity derived from continuity of the unscaled
iterated time derivatives, and the linear coupling bounds stated in terms of `|w k t| + |v k t|`. -/
theorem outgoing_high_prefix_inequality_of_continuous_and_abs_coupling
    {ι : Type*} (j S : ℕ) (rank order : ι → ℕ) (s : ι → Finset ι)
    (hrank : ∀ i, rank i ≤ j) (horder : ∀ i, 1 ≤ order i)
    (hs_rank : ∀ i k, k ∈ s i → rank k < rank i)
    (hs_card : ∀ i, (s i).card ≤ S)
    {C V Uw Uv Ures K : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hUres : 0 ≤ Ures) (hK : 0 ≤ K) :
    ∃ C' ≥ (0 : ℝ), ∃ εmax > (0 : ℝ),
      ∀ {ε R₀ b : ℝ}, 0 < ε → ε < εmax → 1 ≤ R₀ →
      let a := ε ^ 2 * R₀
      a ≤ b → b ≤ 3 / 2 →
      ∀ {Hcut : ℝ → ℝ} {height ρ : X → ℝ},
      Continuous Hcut → Continuous height → Continuous ρ →
      (∀ x, 0 ≤ ρ x) → (∫ x, ρ x ∂μ) ≤ V →
      ∀ (N : ℕ) (f₀ h₀ : ι → ℝ → X → ℝ)
        (E E' B w v fr hr fc hc : ι → ℝ → ℝ),
      let H := 1 + Real.log R₀
      let L := outgoingBootstrapLog ε R₀ b
      let A := H * L ^ (j + 1)
      let rf (i : ι) (t : ℝ) (x : X) :=
        ε ^ (2 * order i) * iteratedDeriv (order i) (fun s ↦ f₀ i s x) t
      let rh (i : ι) (t : ℝ) (x : X) :=
        ε ^ (2 * order i) * iteratedDeriv (order i) (fun s ↦ h₀ i s x) t
      let If (i : ι) (t : ℝ) :=
        ∫ x, finiteAcousticDiskCutoff N Hcut height t x * (ρ x * rf i t x ^ 2) ∂μ
      let Ih (i : ι) (t : ℝ) :=
        ∫ x, finiteAcousticDiskCutoff N Hcut height t x * (ρ x * rh i t x ^ 2) ∂μ
      let Y (i : ι) := (ε ^ 3)⁻¹ *
        ((⨆ t : Icc a b, Real.sqrt (t.val * w i t ^ 2 + v i t ^ 2)) +
          Real.sqrt (∫ t in a..b, w i t ^ 2))
      (∀ i, ContinuousOn (E i) (Icc a b)) →
      (∀ i, ContinuousOn (w i) (Icc a b)) →
      (∀ i, ContinuousOn (v i) (Icc a b)) →
      (∀ i, ContinuousOn (fr i) (Icc a b)) →
      (∀ i, ContinuousOn (hr i) (Icc a b)) →
      (∀ i, ContinuousOn (fc i) (Icc a b)) →
      (∀ i, ContinuousOn (hc i) (Icc a b)) →
      (∀ i, ContinuousOn (uncurry fun t x ↦ iteratedDeriv (order i) (fun s ↦ f₀ i s x) t)
        (Icc a b ×ˢ (univ : Set X))) →
      (∀ i, ContinuousOn (uncurry fun t x ↦ iteratedDeriv (order i) (fun s ↦ h₀ i s x) t)
        (Icc a b ×ˢ (univ : Set X))) →
      (∀ i t, t ∈ Icc a b → ∀ x,
        |ε ^ order i * iteratedDeriv (order i) (fun s ↦ f₀ i s x) t| ≤ Ures * ε ^ 2) →
      (∀ i t, t ∈ Icc a b → ∀ x,
        |ε ^ order i * iteratedDeriv (order i) (fun s ↦ h₀ i s x) t| ≤ Ures * ε ^ 2) →
      (∀ i t, t ∈ Icc a b → fr i t ^ 2 ≤ If i t) →
      (∀ i t, t ∈ Icc a b → hr i t ^ 2 ≤ Ih i t) →
      (∀ i t, t ∈ Ioo a b → HasDerivAt (E i) (E' i t) t) →
      (∀ i t, t ∈ Ioo a b → w i t ^ 2 / 4 ≤ B i t) →
      (∀ i t, t ∈ Icc a b → (t * w i t ^ 2 + v i t ^ 2) / 4 ≤ E i t) →
      (∀ i, E i a ≤ 4 * (a * w i a ^ 2 + v i a ^ 2)) →
      (∀ i t, t ∈ Ioo a b → E' i t ≤ (1 - 2 * (order i : ℝ)) * B i t +
        C * (t * w i t ^ 2 + v i t ^ 2 + w i t * v i t + ε * w i t ^ 2 +
          w i t * (fr i t + fc i t) + v i t * (hr i t + hc i t))) →
      (∀ i, Real.sqrt a * |w i a| ≤ Uw * ε ^ 3 * H) →
      (∀ i, |v i a| ≤ Uv * ε ^ 3 * H) →
      (∀ i t, t ∈ Icc a b → |fc i t| ≤ K * A * ∑ k ∈ s i, (|w k t| + |v k t|)) →
      (∀ i t, t ∈ Icc a b → |hc i t| ≤ K * A * ∑ k ∈ s i, (|w k t| + |v k t|)) →
      ∀ i, Y i ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  obtain ⟨C', hC', εmax, hεmax, hmain⟩ :=
    outgoing_high_prefix_inequality_of_decomp_and_linear_coupling
      j S rank order s hrank horder hs_rank hs_card hC hV hUres hK
  refine ⟨C', hC', εmax, hεmax, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb Hcut height ρ hHcut hh hρ hρn hρV
    N f₀ h₀ E E' B w v fr hr fc hc H L A rf rh If Ih Y
    hE hw hv hfr hhr hfc hhc hrf₀ hrh₀ hf₀ hh₀ hfr_le hhr_le
    hd hB hlo hhi hout hwinit hvinit hfc_cpl hhc_cpl
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr hab))
  have hKA : 0 ≤ K * A :=
    mul_nonneg hK (mul_nonneg (zero_le_one.trans hH) (pow_nonneg (zero_le_one.trans hL) _))
  refine hmain hε hεs hR hab hb hHcut hh hρ hρn hρV N f₀ h₀ E E' B w v
    (fun i t ↦ fr i t + fc i t) (fun i t ↦ hr i t + hc i t) fr hr fc hc
    hE
    (fun i ↦ outgoing_high_sqrt_energy_continuousOn (hw i) (hv i))
    (fun i ↦ outgoing_high_w_sq_intervalIntegrable hab (hw i))
    (fun i ↦ outgoing_high_energy_intervalIntegrable hab (hw i) (hv i))
    (fun i ↦ outgoing_high_pair_sq_intervalIntegrable hab ((hfr i).add (hfc i)) ((hhr i).add (hhc i)))
    (fun i ↦ outgoing_high_pair_sq_intervalIntegrable hab (hfc i) (hhc i))
    (fun i ↦ outgoing_high_scaled_iteratedDeriv_continuousOn (order i) (hrf₀ i))
    (fun i ↦ outgoing_high_scaled_iteratedDeriv_continuousOn (order i) (hrh₀ i))
    hf₀ hh₀
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    hfr_le hhr_le hd hB hlo hhi hout hwinit hvinit
    (fun i t ht ↦ outgoing_high_abs_sum_coupling_of_component_bounds
      (s i) (ha.le.trans ht.1) hKA (hfc_cpl i t ht))
    (fun i t ht ↦ outgoing_high_abs_sum_coupling_of_component_bounds
      (s i) (ha.le.trans ht.1) hKA (hhc_cpl i t ht))

end NLW
