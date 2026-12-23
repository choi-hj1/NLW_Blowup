module

public import NLW.Acoustic.OutgoingResidualInputsNext

/-! # Discharging forcing-split, linear-coupling, and entry-slice inputs

This module continues `NLW.Acoustic.OutgoingResidualInputsNext` by discharging
three remaining pointwise reductions in
`outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling`:
the quadratic forcing split from an additive residual/coupling decomposition,
the squared lower-rank coupling estimate from linear pointwise bounds over a
uniformly bounded finite family of strictly lower-rank modes, and the squared
entry-slice initial energy bound from separate bounds on `√a * |w a|` and
`|v a|`.
-/

public section

namespace NLW

open Function MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

private theorem outgoingResidualInputsFurther_sq_add_le (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  linarith only [h]

private theorem outgoingResidualInputsFurther_two_mul_le_sq_add_sq (x y : ℝ) :
    2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  linarith only [h]

private theorem outgoingResidualInputsFurther_sq_sum_le_card_mul_sum_sq
    {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ k ∈ s, g k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, g k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert k u hku ih =>
    rw [Finset.sum_insert hku, Finset.sum_insert hku, Finset.card_insert_of_notMem hku,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * g k * ∑ j ∈ u, g j ≤
        (u.card : ℝ) * g k ^ 2 + ∑ j ∈ u, g j ^ 2 := by
      calc
        2 * g k * ∑ j ∈ u, g j
          = ∑ j ∈ u, 2 * g k * g j := by
            rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ u, (g k ^ 2 + g j ^ 2) :=
            Finset.sum_le_sum fun j _ ↦
              outgoingResidualInputsFurther_two_mul_le_sq_add_sq (g k) (g j)
        _ = (∑ _j ∈ u, g k ^ 2) + ∑ j ∈ u, g j ^ 2 := Finset.sum_add_distrib
        _ = (u.card : ℝ) * g k ^ 2 + ∑ j ∈ u, g j ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hexpand : (g k + ∑ j ∈ u, g j) ^ 2 =
        g k ^ 2 + (∑ j ∈ u, g j) ^ 2 + 2 * g k * ∑ j ∈ u, g j := by ring
    linarith only [hexpand, ih, hcross]

/-- Section 4.4, (4.31): an additive decomposition of the forcing pair into known residual and
lower-rank coupling parts implies the quadratic forcing-split inequality used in
`outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling`. -/
theorem outgoing_high_forcing_split_of_decomp
    {f h fr hr fc hc If Ih : ℝ}
    (hf : f = fr + fc) (hh : h = hr + hc)
    (hfr : fr ^ 2 ≤ If) (hhr : hr ^ 2 ≤ Ih) :
    f ^ 2 + h ^ 2 ≤ 2 * (If + Ih) + 2 * (fc ^ 2 + hc ^ 2) := by
  have h1 : f ^ 2 ≤ 2 * (If + fc ^ 2) := by
    rw [hf]
    exact (outgoingResidualInputsFurther_sq_add_le fr fc).trans (by linarith only [hfr])
  have h2 : h ^ 2 ≤ 2 * (Ih + hc ^ 2) := by
    rw [hh]
    exact (outgoingResidualInputsFurther_sq_add_le hr hc).trans (by linarith only [hhr])
  linarith only [h1, h2]

/-- Section 4.4, (4.24): separate entry-slice bounds on `√a * |w|` and `|v|` combine into the
squared initial-energy bound at `a`. -/
theorem outgoing_high_initial_sq_of_abs_bounds
    {ε a H Uw Uv w v : ℝ}
    (ha : 0 ≤ a)
    (hw : Real.sqrt a * |w| ≤ Uw * ε ^ 3 * H)
    (hv : |v| ≤ Uv * ε ^ 3 * H) :
    a * w ^ 2 + v ^ 2 ≤ (Real.sqrt (Uw ^ 2 + Uv ^ 2) * ε ^ 3 * H) ^ 2 := by
  have hws : a * w ^ 2 ≤ (Uw * ε ^ 3 * H) ^ 2 := by
    have hsq : (Real.sqrt a * |w|) ^ 2 = a * w ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, sq_abs]
    rw [← hsq]
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hw 2
  have hvs : v ^ 2 ≤ (Uv * ε ^ 3 * H) ^ 2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  calc
    a * w ^ 2 + v ^ 2
      ≤ (Uw * ε ^ 3 * H) ^ 2 + (Uv * ε ^ 3 * H) ^ 2 := add_le_add hws hvs
    _ = (Uw ^ 2 + Uv ^ 2) * (ε ^ 3 * H) ^ 2 := by ring
    _ = Real.sqrt (Uw ^ 2 + Uv ^ 2) ^ 2 * (ε ^ 3 * H) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ = (Real.sqrt (Uw ^ 2 + Uv ^ 2) * ε ^ 3 * H) ^ 2 := by ring

/-- Section 4.4, (4.31): linear pointwise bounds on the lower-rank coupling components `|fc|` and
`|hc|` over a finite family `s` of cardinality at most `S` imply the squared energy-sum bound
required by `outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling`. -/
theorem outgoing_high_coupling_sq_of_abs_sum
    {ι : Type*} (s : Finset ι) {S : ℕ} (hs_card : s.card ≤ S)
    {t K fc hc : ℝ} {w v : ι → ℝ}
    (ht : 0 ≤ t)
    (hfc : |fc| ≤ K * ∑ k ∈ s, (|w k| + Real.sqrt (t * w k ^ 2 + v k ^ 2)))
    (hhc : |hc| ≤ K * ∑ k ∈ s, (|w k| + Real.sqrt (t * w k ^ 2 + v k ^ 2))) :
    fc ^ 2 + hc ^ 2 ≤
      (2 * Real.sqrt (S : ℝ) * K) ^ 2 *
        ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
  let g (k : ι) : ℝ := |w k| + Real.sqrt (t * w k ^ 2 + v k ^ 2)
  have hfcs : fc ^ 2 ≤ (K * ∑ k ∈ s, g k) ^ 2 := by
    rw [← sq_abs fc]
    exact pow_le_pow_left₀ (abs_nonneg _) hfc 2
  have hhcs : hc ^ 2 ≤ (K * ∑ k ∈ s, g k) ^ 2 := by
    rw [← sq_abs hc]
    exact pow_le_pow_left₀ (abs_nonneg _) hhc 2
  have hgk_sq (k : ι) : g k ^ 2 ≤ 2 * (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
    have hnn : 0 ≤ t * w k ^ 2 + v k ^ 2 :=
      add_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)
    calc
      g k ^ 2 ≤ 2 * (|w k| ^ 2 + Real.sqrt (t * w k ^ 2 + v k ^ 2) ^ 2) :=
        outgoingResidualInputsFurther_sq_add_le _ _
      _ = 2 * (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
        rw [sq_abs, Real.sq_sqrt hnn]
  have hsum_nn : 0 ≤ ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) :=
    Finset.sum_nonneg fun k _ ↦
      add_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _))
  have hcs : (∑ k ∈ s, g k) ^ 2 ≤
      2 * (S : ℝ) * ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
    calc
      (∑ k ∈ s, g k) ^ 2
        ≤ (s.card : ℝ) * ∑ k ∈ s, g k ^ 2 :=
          outgoingResidualInputsFurther_sq_sum_le_card_mul_sum_sq s g
      _ ≤ (s.card : ℝ) * ∑ k ∈ s, 2 * (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hgk_sq k)
            (Nat.cast_nonneg _)
      _ = (2 * (s.card : ℝ)) * ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (2 * (S : ℝ)) * ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs_card) (by norm_num)) hsum_nn
  calc
    fc ^ 2 + hc ^ 2
      ≤ 2 * (K * ∑ k ∈ s, g k) ^ 2 := by linarith only [hfcs, hhcs]
    _ = (2 * K ^ 2) * (∑ k ∈ s, g k) ^ 2 := by ring
    _ ≤ (2 * K ^ 2) * (2 * (S : ℝ) * ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (4 * (S : ℝ) * K ^ 2) * ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by ring
    _ = (2 * Real.sqrt (S : ℝ) * K) ^ 2 *
          ∑ k ∈ s, (w k ^ 2 + (t * w k ^ 2 + v k ^ 2)) := by
        have hsq : (2 * Real.sqrt (S : ℝ) * K) ^ 2 = 4 * (S : ℝ) * K ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg S)]
          ring
        rw [hsq]

/-- Section 4.4, (4.24) and (4.31): restatement of
`outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling` with the quadratic
forcing-split input discharged from an additive residual/coupling decomposition, the squared
entry-slice initial energy bound discharged from separate bounds on `√a * |w a|` and `|v a|`, and
the squared lower-rank coupling bound discharged from linear pointwise bounds over `s i`. -/
theorem outgoing_high_prefix_inequality_of_decomp_and_linear_coupling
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
        (E E' B w v f h fr hr fc hc : ι → ℝ → ℝ),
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
      (∀ i, ContinuousOn (fun t ↦ Real.sqrt (t * w i t ^ 2 + v i t ^ 2)) (Icc a b)) →
      (∀ i, IntervalIntegrable (fun t ↦ w i t ^ 2) volume a b) →
      (∀ i, IntervalIntegrable (fun t ↦ t * w i t ^ 2 + v i t ^ 2) volume a b) →
      (∀ i, IntervalIntegrable (fun t ↦ f i t ^ 2 + h i t ^ 2) volume a b) →
      (∀ i, IntervalIntegrable (fun t ↦ fc i t ^ 2 + hc i t ^ 2) volume a b) →
      (∀ i, ContinuousOn (uncurry (rf i)) (Icc a b ×ˢ (univ : Set X))) →
      (∀ i, ContinuousOn (uncurry (rh i)) (Icc a b ×ˢ (univ : Set X))) →
      (∀ i t, t ∈ Icc a b → ∀ x,
        |ε ^ order i * iteratedDeriv (order i) (fun s ↦ f₀ i s x) t| ≤ Ures * ε ^ 2) →
      (∀ i t, t ∈ Icc a b → ∀ x,
        |ε ^ order i * iteratedDeriv (order i) (fun s ↦ h₀ i s x) t| ≤ Ures * ε ^ 2) →
      (∀ i t, t ∈ Icc a b → f i t = fr i t + fc i t) →
      (∀ i t, t ∈ Icc a b → h i t = hr i t + hc i t) →
      (∀ i t, t ∈ Icc a b → fr i t ^ 2 ≤ If i t) →
      (∀ i t, t ∈ Icc a b → hr i t ^ 2 ≤ Ih i t) →
      (∀ i t, t ∈ Ioo a b → HasDerivAt (E i) (E' i t) t) →
      (∀ i t, t ∈ Ioo a b → w i t ^ 2 / 4 ≤ B i t) →
      (∀ i t, t ∈ Icc a b → (t * w i t ^ 2 + v i t ^ 2) / 4 ≤ E i t) →
      (∀ i, E i a ≤ 4 * (a * w i a ^ 2 + v i a ^ 2)) →
      (∀ i t, t ∈ Ioo a b → E' i t ≤ (1 - 2 * (order i : ℝ)) * B i t +
        C * (t * w i t ^ 2 + v i t ^ 2 + w i t * v i t + ε * w i t ^ 2 +
          w i t * f i t + v i t * h i t)) →
      (∀ i, Real.sqrt a * |w i a| ≤ Uw * ε ^ 3 * H) →
      (∀ i, |v i a| ≤ Uv * ε ^ 3 * H) →
      (∀ i t, t ∈ Icc a b →
        |fc i t| ≤ K * A * ∑ k ∈ s i, (|w k t| + Real.sqrt (t * w k t ^ 2 + v k t ^ 2))) →
      (∀ i t, t ∈ Icc a b →
        |hc i t| ≤ K * A * ∑ k ∈ s i, (|w k t| + Real.sqrt (t * w k t ^ 2 + v k t ^ 2))) →
      ∀ i, Y i ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  let Uinit : ℝ := Real.sqrt (Uw ^ 2 + Uv ^ 2)
  let Ucpl : ℝ := 2 * Real.sqrt (S : ℝ) * K
  have hUinit : 0 ≤ Uinit := Real.sqrt_nonneg _
  have hUcpl : 0 ≤ Ucpl := by positivity
  obtain ⟨C', hC', εmax, hεmax, hmain⟩ :=
    outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling
      j S rank order s hrank horder hs_rank hs_card hC hV hUinit hUres hUcpl
  refine ⟨C', hC', εmax, hεmax, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb Hcut height ρ hHcut hh hρ hρn hρV
    N f₀ h₀ E E' B w v f h fr hr fc hc H L A rf rh If Ih Y
    hE hcont hw he hforce hfc hrf hrh hf₀ hh₀ hfdecomp hhdecomp hfr_le hhr_le
    hd hB hlo hhi hout hwinit hvinit hfc_cpl hhc_cpl
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  refine hmain hε hεs hR hab hb hHcut hh hρ hρn hρV N f₀ h₀ E E' B w v f h fc hc
    hE hcont hw he hforce hfc hrf hrh hf₀ hh₀ ?_ hd hB hlo hhi hout ?_ ?_
  · intro i t ht
    exact outgoing_high_forcing_split_of_decomp
      (hfdecomp i t ht) (hhdecomp i t ht) (hfr_le i t ht) (hhr_le i t ht)
  · intro i
    exact outgoing_high_initial_sq_of_abs_bounds ha.le (hwinit i) (hvinit i)
  · intro i t ht
    have hcoeff : 2 * Real.sqrt (S : ℝ) * (K * A) = Ucpl * A := by ring
    have hcpl := outgoing_high_coupling_sq_of_abs_sum (s i) (hs_card i)
      (ha.le.trans ht.1) (hfc_cpl i t ht) (hhc_cpl i t ht)
    rwa [hcoeff] at hcpl

end NLW
