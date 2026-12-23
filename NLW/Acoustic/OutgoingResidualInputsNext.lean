module

public import NLW.Acoustic.OutgoingResidualInputs

/-! # Discharging initial-norm and lower-rank coupling inputs

This module continues `NLW.Acoustic.OutgoingResidualInputs` by converting a
finite sum of lower-rank outgoing energy densities into the normalized
square-root coupling bound and by restating
`outgoing_high_prefix_inequality_of_residual_and_coupling` with both the
normalized initial-norm hypothesis and the abstract lower-rank coupling
hypothesis discharged from squared pointwise bounds.
-/

public section

namespace NLW

open Function MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

private theorem outgoingResidualInputsNext_intervalIntegral_finset_sum
    {ι : Type*} (s : Finset ι) {a b : ℝ} {g : ι → ℝ → ℝ} :
    (∀ k ∈ s, IntervalIntegrable (g k) volume a b) →
      IntervalIntegrable (fun t ↦ ∑ k ∈ s, g k t) volume a b ∧
        ∫ t in a..b, ∑ k ∈ s, g k t = ∑ k ∈ s, ∫ t in a..b, g k t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨?_, ?_⟩
    · simpa using (continuous_const.intervalIntegrable a b)
    · simp
  | @insert k u hku ih =>
    intro hg
    have hk : IntervalIntegrable (g k) volume a b := hg k (Finset.mem_insert_self k u)
    obtain ⟨hu_int, hu_eq⟩ := ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert hku] using hk.add hu_int
    · simp_rw [Finset.sum_insert hku]
      rw [intervalIntegral.integral_add hk hu_int, hu_eq]

/-- Section 4.4, (4.31): a pointwise squared bound by a finite sum of lower-rank outgoing energy
densities yields the normalized square-root coupling estimate on any prefix `[a, b]` with `0 ≤ a ≤ b
≤ 3 / 2`. -/
theorem outgoing_high_coupling_sum_sqrt_le
    {ι : Type*} (s : Finset ι)
    {ε a b M K : ℝ} {w v : ι → ℝ → ℝ} {fc hc : ℝ → ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 2)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcont : ∀ k ∈ s, ContinuousOn (fun t ↦ Real.sqrt (t * w k t ^ 2 + v k t ^ 2)) (Icc a b))
    (hw : ∀ k ∈ s, IntervalIntegrable (fun t ↦ w k t ^ 2) volume a b)
    (he : ∀ k ∈ s, IntervalIntegrable (fun t ↦ t * w k t ^ 2 + v k t ^ 2) volume a b)
    (hY : ∀ k ∈ s, (ε ^ 3)⁻¹ *
      ((⨆ t : Icc a b, Real.sqrt (t.val * w k t ^ 2 + v k t ^ 2)) +
        Real.sqrt (∫ t in a..b, w k t ^ 2)) ≤ M)
    (hfc : IntervalIntegrable (fun t ↦ fc t ^ 2 + hc t ^ 2) volume a b)
    (hpt : ∀ t ∈ Icc a b,
      fc t ^ 2 + hc t ^ 2 ≤ K ^ 2 * ∑ k ∈ s, (w k t ^ 2 + (t * w k t ^ 2 + v k t ^ 2))) :
    (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, fc t ^ 2 + hc t ^ 2) ≤
      K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M := by
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  let g (k : ι) (t : ℝ) : ℝ := w k t ^ 2 + (t * w k t ^ 2 + v k t ^ 2)
  have hg_int (k : ι) (hk : k ∈ s) : IntervalIntegrable (g k) volume a b :=
    (hw k hk).add (he k hk)
  obtain ⟨hsum_int, hsum_eq⟩ :=
    outgoingResidualInputsNext_intervalIntegral_finset_sum s hg_int
  have hgk_bound (k : ι) (hk : k ∈ s) :
      ∫ t in a..b, g k t ≤ ((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 := by
    have hsqrt : (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, g k t) ≤ (1 + Real.sqrt (3 / 2)) * M :=
      outgoing_high_lower_rank_energy_sqrt_le hε ha hab hb hM
        (hcont k hk) (hw k hk) (he k hk) (hY k hk)
    have hle : Real.sqrt (∫ t in a..b, g k t) ≤ (1 + Real.sqrt (3 / 2)) * M * ε ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt hε3.le
      calc
        Real.sqrt (∫ t in a..b, g k t)
          = ε ^ 3 * ((ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, g k t)) := by
            field_simp [hε3.ne']
        _ ≤ ε ^ 3 * ((1 + Real.sqrt (3 / 2)) * M) := hmul
        _ = (1 + Real.sqrt (3 / 2)) * M * ε ^ 3 := by ring
    have hnn : 0 ≤ ∫ t in a..b, g k t :=
      intervalIntegral.integral_nonneg hab fun t ht ↦
        add_nonneg (sq_nonneg _)
          (add_nonneg (mul_nonneg (ha.trans ht.1) (sq_nonneg _)) (sq_nonneg _))
    calc
      ∫ t in a..b, g k t = Real.sqrt (∫ t in a..b, g k t) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ ((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hmono := intervalIntegral.integral_mono_on hab hfc
    (hsum_int.const_mul (K ^ 2)) hpt
  rw [intervalIntegral.integral_const_mul, hsum_eq] at hmono
  have hsum_le : ∑ k ∈ s, ∫ t in a..b, g k t ≤
      (s.card : ℝ) * ((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 := by
    have := Finset.sum_le_card_nsmul s (fun k ↦ ∫ t in a..b, g k t)
      (((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2) hgk_bound
    simpa [nsmul_eq_mul] using this
  have hI : ∫ t in a..b, fc t ^ 2 + hc t ^ 2 ≤
      (K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 := by
    calc
      ∫ t in a..b, fc t ^ 2 + hc t ^ 2
        ≤ K ^ 2 * ∑ k ∈ s, ∫ t in a..b, g k t := hmono
      _ ≤ K ^ 2 * ((s.card : ℝ) * ((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg K)
      _ = K ^ 2 * (Real.sqrt (s.card : ℝ) ^ 2) *
            ((1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg s.card)]
        ring
      _ = (K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M * ε ^ 3) ^ 2 := by
        ring
  have hsq : Real.sqrt (∫ t in a..b, fc t ^ 2 + hc t ^ 2) ≤
      K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M * ε ^ 3 := by
    refine (Real.sqrt_le_sqrt hI).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  calc
    (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, fc t ^ 2 + hc t ^ 2)
      ≤ (ε ^ 3)⁻¹ * (K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M * ε ^ 3) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hε3.le)
    _ = K * Real.sqrt (s.card : ℝ) * (1 + Real.sqrt (3 / 2)) * M := by
      field_simp [hε3.ne']

/-- Section 4.4, (4.24) and (4.31): restatement of
`outgoing_high_prefix_inequality_of_residual_and_coupling` with the normalized initial-norm input
discharged via `outgoing_high_initial_norm_le_of_sq` and the lower-rank coupling norm input
discharged via `outgoing_high_coupling_sum_sqrt_le` from a pointwise squared bound over a uniformly
bounded finite family of strictly lower-rank modes. -/
theorem outgoing_high_prefix_inequality_of_sq_initial_and_lower_rank_coupling
    {ι : Type*} (j S : ℕ) (rank order : ι → ℕ) (s : ι → Finset ι)
    (hrank : ∀ i, rank i ≤ j) (horder : ∀ i, 1 ≤ order i)
    (hs_rank : ∀ i k, k ∈ s i → rank k < rank i)
    (hs_card : ∀ i, (s i).card ≤ S)
    {C V Uinit Ures Ucpl : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hUinit : 0 ≤ Uinit) (hUres : 0 ≤ Ures) (hUcpl : 0 ≤ Ucpl) :
    ∃ C' ≥ (0 : ℝ), ∃ εmax > (0 : ℝ),
      ∀ {ε R₀ b : ℝ}, 0 < ε → ε < εmax → 1 ≤ R₀ →
      let a := ε ^ 2 * R₀
      a ≤ b → b ≤ 3 / 2 →
      ∀ {Hcut : ℝ → ℝ} {height ρ : X → ℝ},
      Continuous Hcut → Continuous height → Continuous ρ →
      (∀ x, 0 ≤ ρ x) → (∫ x, ρ x ∂μ) ≤ V →
      ∀ (N : ℕ) (f₀ h₀ : ι → ℝ → X → ℝ)
        (E E' B w v f h fc hc : ι → ℝ → ℝ),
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
      (∀ i t, t ∈ Icc a b →
        f i t ^ 2 + h i t ^ 2 ≤ 2 * (If i t + Ih i t) + 2 * (fc i t ^ 2 + hc i t ^ 2)) →
      (∀ i t, t ∈ Ioo a b → HasDerivAt (E i) (E' i t) t) →
      (∀ i t, t ∈ Ioo a b → w i t ^ 2 / 4 ≤ B i t) →
      (∀ i t, t ∈ Icc a b → (t * w i t ^ 2 + v i t ^ 2) / 4 ≤ E i t) →
      (∀ i, E i a ≤ 4 * (a * w i a ^ 2 + v i a ^ 2)) →
      (∀ i t, t ∈ Ioo a b → E' i t ≤ (1 - 2 * (order i : ℝ)) * B i t +
        C * (t * w i t ^ 2 + v i t ^ 2 + w i t * v i t + ε * w i t ^ 2 +
          w i t * f i t + v i t * h i t)) →
      (∀ i, a * w i a ^ 2 + v i a ^ 2 ≤ (Uinit * ε ^ 3 * H) ^ 2) →
      (∀ i t, t ∈ Icc a b →
        fc i t ^ 2 + hc i t ^ 2 ≤
          (Ucpl * A) ^ 2 * ∑ k ∈ s i, (w k t ^ 2 + (t * w k t ^ 2 + v k t ^ 2))) →
      ∀ i, Y i ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  let UcplEff : ℝ := Ucpl * (1 + Real.sqrt (3 / 2)) * Real.sqrt (S : ℝ)
  have hUcplEff : 0 ≤ UcplEff := by positivity
  obtain ⟨C', hC', εmax, hεmax, hmain⟩ :=
    outgoing_high_prefix_inequality_of_residual_and_coupling j rank order hrank horder
      hC hV hUinit hUres hUcplEff
  refine ⟨C', hC', εmax, hεmax, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb Hcut height ρ hHcut hh hρ hρn hρV
    N f₀ h₀ E E' B w v f h fc hc H L A rf rh If Ih Y
    hE hcont hw he hforce hfc hrf hrh hf₀ hh₀ hsplit hd hB hlo hhi hout hinit hcouple
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr hab))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hL)
  refine hmain hε hεs hR hab hb hHcut hh hρ hρn hρV N f₀ h₀ E E' B w v f h fc hc
    hE hw hforce hfc hrf hrh hf₀ hh₀ hsplit hd hB hlo hhi hout ?_ ?_
  · intro i
    exact outgoing_high_initial_norm_le_of_sq hε hUinit (zero_le_one.trans hH) (hinit i)
  · intro i M hM hprev
    have hcpl := outgoing_high_coupling_sum_sqrt_le (s i) hε ha.le hab hb hM
      (mul_nonneg hUcpl (zero_le_one.trans hA))
      (fun k _ ↦ hcont k) (fun k _ ↦ hw k) (fun k _ ↦ he k)
      (fun k hk ↦ hprev k (hs_rank i k hk)) (hfc i) (hcouple i)
    have hcard : Real.sqrt ((s i).card : ℝ) ≤ Real.sqrt (S : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (hs_card i))
    calc
      (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2)
        ≤ Ucpl * A * Real.sqrt ((s i).card : ℝ) * (1 + Real.sqrt (3 / 2)) * M := hcpl
      _ ≤ Ucpl * A * Real.sqrt (S : ℝ) * (1 + Real.sqrt (3 / 2)) * M := by
        have h1 : 0 ≤ Ucpl * A := mul_nonneg hUcpl (zero_le_one.trans hA)
        have h2 : 0 ≤ 1 + Real.sqrt (3 / 2) := add_nonneg zero_le_one (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard h1) h2) hM
      _ = UcplEff * A * M := by ring

end NLW
