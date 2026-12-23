module

public import NLW.Acoustic.OutgoingFullSlab
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Outgoing high-order residual and coupling inputs

This module turns the weighted positive-time residual budget from
`NLW.Acoustic.OutgoingFullSlab` into the square-root spacetime source form
consumed by `outgoing_high_prefix_inequality_of_spacetime_source`, records
the corresponding initial-energy and lower-rank coupling estimates, and
restates the high-order prefix inequality with the known-residual source
input discharged.
-/

public section

namespace NLW

open Function MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

private theorem outgoingResidualInputs_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have h3 : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
    calc
      (Real.sqrt x + Real.sqrt y) ^ 2 =
          Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) := by ring
      _ = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by rw [h1, h2]
  linarith only [hsq, h3]

/-- Section 4.4, (4.31): the normalized square-root form of the weighted positive-time residual
budget. This directly supplies the known-residual contribution to the high-order spacetime forcing
norm. -/
theorem outgoing_high_weighted_time_residual_sqrt_le
    {m : ℕ} (hm : 1 ≤ m) {ε R₀ b U V : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 1 ≤ R₀)
    (hab : ε ^ 2 * R₀ ≤ b) (hb : b ≤ 3 / 2) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {H : ℝ → ℝ} {height ρ : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (N : ℕ) (f : ℝ → X → ℝ)
    (hf : ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x,
      |ε ^ m * iteratedDeriv m (fun s ↦ f s x) t| ≤ U * ε ^ 2) :
    let r (t : ℝ) (x : X) := ε ^ (2 * m) * iteratedDeriv m (fun s ↦ f s x) t
    ContinuousOn (uncurry r) (Icc (ε ^ 2 * R₀) b ×ˢ (univ : Set X)) →
      (ε ^ 3)⁻¹ * Real.sqrt (∫ t in (ε ^ 2 * R₀)..b, ∫ x,
        finiteAcousticDiskCutoff N H height t x * (ρ x * r t x ^ 2) ∂μ) ≤
        Real.sqrt (V * (3 / 2)) * U := by
  intro r hr
  let Q := (R₀ ^ (1 / 8 : ℝ)) ^ 2
  let I := ∫ t in (ε ^ 2 * R₀)..b, ∫ x,
    finiteAcousticDiskCutoff N H height t x * (ρ x * r t x ^ 2) ∂μ
  have hQ : 0 < Q := sq_pos_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _)
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  have hε6 : 0 < ε ^ 6 := pow_pos hε 6
  have hbudget : I / (ε ^ 6 * Q) ≤ V * U ^ 2 * (3 / 2) / Q :=
    outgoing_high_weighted_time_residual_budget hm hε hε₁ hR hab hb hV hH hh hρ hρn hρV N f hf hr
  have hdiv : I / ε ^ 6 ≤ V * U ^ 2 * (3 / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hbudget hQ.le
    calc
      I / ε ^ 6 = (I / (ε ^ 6 * Q)) * Q := by field_simp [hQ.ne', hε6.ne']
      _ ≤ (V * U ^ 2 * (3 / 2) / Q) * Q := hmul
      _ = V * U ^ 2 * (3 / 2) := by field_simp [hQ.ne']
  have hI : I ≤ (Real.sqrt (V * (3 / 2)) * U * ε ^ 3) ^ 2 := by
    calc
      I ≤ (V * U ^ 2 * (3 / 2)) * ε ^ 6 := (div_le_iff₀ hε6).mp hdiv
      _ = (V * (3 / 2)) * (U * ε ^ 3) ^ 2 := by ring
      _ = (Real.sqrt (V * (3 / 2))) ^ 2 * (U * ε ^ 3) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hV (by norm_num))]
      _ = (Real.sqrt (V * (3 / 2)) * U * ε ^ 3) ^ 2 := by ring
  have hsq : Real.sqrt I ≤ Real.sqrt (V * (3 / 2)) * U * ε ^ 3 := by
    refine (Real.sqrt_le_sqrt hI).trans_eq ?_
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hU) hε3.le)
  calc
    (ε ^ 3)⁻¹ * Real.sqrt I ≤ (ε ^ 3)⁻¹ * (Real.sqrt (V * (3 / 2)) * U * ε ^ 3) :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hε3.le)
    _ = Real.sqrt (V * (3 / 2)) * U := by field_simp [hε3.ne']

/-- Section 4.4, (4.24): convert a pointwise squared initial-energy bound at the entry slice `a = ε²
R₀` into the normalized initial input required by
`outgoing_high_prefix_inequality_of_spacetime_source`. -/
theorem outgoing_high_initial_norm_le_of_sq
    {ε a U H w v : ℝ} (hε : 0 < ε) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hinit : a * w ^ 2 + v ^ 2 ≤ (U * ε ^ 3 * H) ^ 2) :
    (ε ^ 3)⁻¹ * Real.sqrt (a * w ^ 2 + v ^ 2) ≤ U * H := by
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  have hsq : Real.sqrt (a * w ^ 2 + v ^ 2) ≤ U * ε ^ 3 * H :=
    (Real.sqrt_le_sqrt hinit).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg hU hε3.le) hH))
  calc
    (ε ^ 3)⁻¹ * Real.sqrt (a * w ^ 2 + v ^ 2) ≤ (ε ^ 3)⁻¹ * (U * ε ^ 3 * H) :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hε3.le)
    _ = U * H := by field_simp [hε3.ne']

/-- Section 4.4, (4.31): a single lower-rank energy norm `Y` controls the `L²` norm of both the
dissipation weight `w` and the energy density `√(t w² + v²)` on any prefix `[a, b]` with `0 ≤ a ≤ b
≤ 3 / 2`. -/
theorem outgoing_high_lower_rank_energy_sqrt_le
    {ε a b M : ℝ} {w v : ℝ → ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 2) (hM : 0 ≤ M)
    (hc : ContinuousOn (fun t ↦ Real.sqrt (t * w t ^ 2 + v t ^ 2)) (Icc a b))
    (hw : IntervalIntegrable (fun t ↦ w t ^ 2) volume a b)
    (he : IntervalIntegrable (fun t ↦ t * w t ^ 2 + v t ^ 2) volume a b)
    (hY : (ε ^ 3)⁻¹ *
      ((⨆ t : Icc a b, Real.sqrt (t.val * w t ^ 2 + v t ^ 2)) +
        Real.sqrt (∫ t in a..b, w t ^ 2)) ≤ M) :
    (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, (w t ^ 2 + (t * w t ^ 2 + v t ^ 2))) ≤
      (1 + Real.sqrt (3 / 2)) * M := by
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  have hbdd : BddAbove (range fun t : Icc a b ↦ Real.sqrt (t.val * w t ^ 2 + v t ^ 2)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨t.val, t.property, rfl⟩⟩
  have hsup_nonneg : 0 ≤ ⨆ t : Icc a b, Real.sqrt (t.val * w t ^ 2 + v t ^ 2) :=
    (Real.sqrt_nonneg _).trans (le_ciSup hbdd ⟨a, left_mem_Icc.mpr hab⟩)
  have hsum : (⨆ t : Icc a b, Real.sqrt (t.val * w t ^ 2 + v t ^ 2)) +
      Real.sqrt (∫ t in a..b, w t ^ 2) ≤ ε ^ 3 * M := by
    have hmul := mul_le_mul_of_nonneg_left hY hε3.le
    calc
      (⨆ t : Icc a b, Real.sqrt (t.val * w t ^ 2 + v t ^ 2)) +
          Real.sqrt (∫ t in a..b, w t ^ 2)
        = ε ^ 3 * ((ε ^ 3)⁻¹ * ((⨆ t : Icc a b, Real.sqrt (t.val * w t ^ 2 + v t ^ 2)) +
            Real.sqrt (∫ t in a..b, w t ^ 2))) := by field_simp [hε3.ne']
      _ ≤ ε ^ 3 * M := hmul
  have hws : Real.sqrt (∫ t in a..b, w t ^ 2) ≤ ε ^ 3 * M := by
    linarith only [hsum, hsup_nonneg]
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      t * w t ^ 2 + v t ^ 2 ≤ (ε ^ 3 * M) ^ 2 := by
    have hsqt : Real.sqrt (t * w t ^ 2 + v t ^ 2) ≤ ε ^ 3 * M := by
      have hle : Real.sqrt (t * w t ^ 2 + v t ^ 2) ≤
          ⨆ s : Icc a b, Real.sqrt (s.val * w s ^ 2 + v s ^ 2) :=
        le_ciSup hbdd ⟨t, ht⟩
      linarith only [hle, hsum, Real.sqrt_nonneg (∫ s in a..b, w s ^ 2)]
    have hnonneg : 0 ≤ t * w t ^ 2 + v t ^ 2 :=
      add_nonneg (mul_nonneg (ha.trans ht.1) (sq_nonneg _)) (sq_nonneg _)
    calc
      t * w t ^ 2 + v t ^ 2 = Real.sqrt (t * w t ^ 2 + v t ^ 2) ^ 2 :=
        (Real.sq_sqrt hnonneg).symm
      _ ≤ (ε ^ 3 * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqt 2
  have hint_e : ∫ t in a..b, (t * w t ^ 2 + v t ^ 2) ≤ (3 / 2) * (ε ^ 3 * M) ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hab he
      (continuous_const.intervalIntegrable a b) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right
      ((sub_le_self b ha).trans hb) (sq_nonneg _))
  have hes : Real.sqrt (∫ t in a..b, (t * w t ^ 2 + v t ^ 2)) ≤ Real.sqrt (3 / 2) * (ε ^ 3 * M) := by
    refine (Real.sqrt_le_sqrt hint_e).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_sq (mul_nonneg hε3.le hM)]
  have hw_nn : 0 ≤ ∫ t in a..b, w t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have he_nn : 0 ≤ ∫ t in a..b, (t * w t ^ 2 + v t ^ 2) :=
    intervalIntegral.integral_nonneg hab fun t ht ↦
      add_nonneg (mul_nonneg (ha.trans ht.1) (sq_nonneg _)) (sq_nonneg _)
  rw [intervalIntegral.integral_add hw he]
  have hcomb : Real.sqrt ((∫ t in a..b, w t ^ 2) + ∫ t in a..b, (t * w t ^ 2 + v t ^ 2)) ≤
      (1 + Real.sqrt (3 / 2)) * (ε ^ 3 * M) := by
    calc
      Real.sqrt ((∫ t in a..b, w t ^ 2) + ∫ t in a..b, (t * w t ^ 2 + v t ^ 2))
        ≤ Real.sqrt (∫ t in a..b, w t ^ 2) +
            Real.sqrt (∫ t in a..b, (t * w t ^ 2 + v t ^ 2)) :=
          outgoingResidualInputs_sqrt_add_le hw_nn he_nn
      _ ≤ ε ^ 3 * M + Real.sqrt (3 / 2) * (ε ^ 3 * M) := add_le_add hws hes
      _ = (1 + Real.sqrt (3 / 2)) * (ε ^ 3 * M) := by ring
  calc
    (ε ^ 3)⁻¹ * Real.sqrt ((∫ t in a..b, w t ^ 2) + ∫ t in a..b, (t * w t ^ 2 + v t ^ 2))
      ≤ (ε ^ 3)⁻¹ * ((1 + Real.sqrt (3 / 2)) * (ε ^ 3 * M)) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hε3.le)
    _ = (1 + Real.sqrt (3 / 2)) * M := by field_simp [hε3.ne']

/-- Section 4.4, (4.31) and induction in spatial degree: restatement of
`outgoing_high_prefix_inequality_of_spacetime_source` with the spacetime source input split into a
weighted positive-time known residual (discharged via `outgoing_high_weighted_time_residual_budget`)
and a lower-spatial-degree coupling norm. The constant and smallness threshold depend only on the
top spatial rank `j`, the bulk constant `C`, the disk weight bound `V`, and the component bounds
`Uinit`, `Ures`, and `Ucpl`. -/
theorem outgoing_high_prefix_inequality_of_residual_and_coupling
    {ι : Type*} (j : ℕ) (rank order : ι → ℕ)
    (hrank : ∀ i, rank i ≤ j) (horder : ∀ i, 1 ≤ order i)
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
      (∀ i, IntervalIntegrable (fun t ↦ w i t ^ 2) volume a b) →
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
      (∀ i, (ε ^ 3)⁻¹ * Real.sqrt (a * w i a ^ 2 + v i a ^ 2) ≤ Uinit * H) →
      (∀ i M, 0 ≤ M → (∀ k, rank k < rank i → Y k ≤ M) →
        (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2) ≤ Ucpl * A * M) →
      ∀ i, Y i ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  let U := max Uinit (2 * Real.sqrt (2 * V * (3 / 2)) * Ures + Real.sqrt 2 * Ucpl)
  have hU : 0 ≤ U := le_trans hUinit (le_max_left _ _)
  obtain ⟨C', hC', ε₀, hε₀, hmain⟩ :=
    outgoing_high_prefix_inequality_of_spacetime_source j rank order hrank horder hC hU
  refine ⟨C', hC', min ε₀ 1, lt_min hε₀ zero_lt_one, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb Hcut height ρ hHcut hh hρ hρn hρV
    N f₀ h₀ E E' B w v f h fc hc H L A rf rh If Ih Y
    hE hw hforce hfc hrf hrh hf₀ hh₀ hsplit hd hB hlo hhi hout hinit hcouple
  have hεlt : ε < ε₀ := hεs.trans_le (min_le_left _ _)
  have hε₁ : ε ≤ 1 := (hεs.trans_le (min_le_right _ _)).le
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr hab))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hL)
  refine hmain hε hεlt hR hab hb E E' B w v f h hE hw hforce hd hB hlo hhi hout ?_ ?_
  · intro i
    exact (hinit i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hH))
  · intro i M hM hprev
    have hIf_cont : ContinuousOn (If i) (Icc a b) :=
      disk_cutoff_continuousOn (e := fun t x ↦ ρ x * rf i t x ^ 2) hHcut hh
        (show ContinuousOn (uncurry fun t x ↦ ρ x * rf i t x ^ 2) (Icc a b ×ˢ (univ : Set X)) from
          (hρ.comp continuous_snd).continuousOn.mul ((hrf i).pow 2)) N
    have hIh_cont : ContinuousOn (Ih i) (Icc a b) :=
      disk_cutoff_continuousOn (e := fun t x ↦ ρ x * rh i t x ^ 2) hHcut hh
        (show ContinuousOn (uncurry fun t x ↦ ρ x * rh i t x ^ 2) (Icc a b ×ˢ (univ : Set X)) from
          (hρ.comp continuous_snd).continuousOn.mul ((hrh i).pow 2)) N
    have hIf_int : IntervalIntegrable (If i) volume a b := hIf_cont.intervalIntegrable_of_Icc hab
    have hIh_int : IntervalIntegrable (Ih i) volume a b := hIh_cont.intervalIntegrable_of_Icc hab
    have hmono := intervalIntegral.integral_mono_on hab (hforce i)
      (((hIf_int.add hIh_int).const_mul 2).add ((hfc i).const_mul 2)) (hsplit i)
    rw [intervalIntegral.integral_add ((hIf_int.add hIh_int).const_mul 2) ((hfc i).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hIf_int hIh_int] at hmono
    have hres_f : (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, If i t) ≤
        Real.sqrt (V * (3 / 2)) * Ures :=
      outgoing_high_weighted_time_residual_sqrt_le (horder i) hε hε₁ hR hab hb hUres hV
        hHcut hh hρ hρn hρV N (f₀ i) (hf₀ i) (hrf i)
    have hres_h : (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, Ih i t) ≤
        Real.sqrt (V * (3 / 2)) * Ures :=
      outgoing_high_weighted_time_residual_sqrt_le (horder i) hε hε₁ hR hab hb hUres hV
        hHcut hh hρ hρn hρV N (h₀ i) (hh₀ i) (hrh i)
    have hIf_nn : 0 ≤ ∫ t in a..b, If i t :=
      intervalIntegral.integral_nonneg hab fun t _ ↦
        integral_nonneg fun x ↦
          mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (hρn x) (sq_nonneg _))
    have hIh_nn : 0 ≤ ∫ t in a..b, Ih i t :=
      intervalIntegral.integral_nonneg hab fun t _ ↦
        integral_nonneg fun x ↦
          mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (hρn x) (sq_nonneg _))
    have hfc_nn : 0 ≤ ∫ t in a..b, fc i t ^ 2 + hc i t ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hε3 : 0 < ε ^ 3 := pow_pos hε 3
    have hsqrt_split :
        Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2) ≤
          Real.sqrt 2 * (Real.sqrt (∫ t in a..b, If i t) + Real.sqrt (∫ t in a..b, Ih i t) +
            Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2)) := by
      have h1 := Real.sqrt_le_sqrt hmono
      have h2 :
          2 * ((∫ t in a..b, If i t) + ∫ t in a..b, Ih i t) +
              2 * (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2) =
            2 * (((∫ t in a..b, If i t) + ∫ t in a..b, Ih i t) +
              ∫ t in a..b, fc i t ^ 2 + hc i t ^ 2) := by ring
      rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      calc
        Real.sqrt (((∫ t in a..b, If i t) + ∫ t in a..b, Ih i t) +
              ∫ t in a..b, fc i t ^ 2 + hc i t ^ 2)
          ≤ Real.sqrt ((∫ t in a..b, If i t) + ∫ t in a..b, Ih i t) +
              Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2) :=
            outgoingResidualInputs_sqrt_add_le (add_nonneg hIf_nn hIh_nn) hfc_nn
        _ ≤ (Real.sqrt (∫ t in a..b, If i t) + Real.sqrt (∫ t in a..b, Ih i t)) +
              Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2) :=
            add_le_add (outgoingResidualInputs_sqrt_add_le hIf_nn hIh_nn) le_rfl
    have hcoeff_res :
        Real.sqrt 2 * (2 * (Real.sqrt (V * (3 / 2)) * Ures)) =
          2 * Real.sqrt (2 * V * (3 / 2)) * Ures := by
      have hsq : Real.sqrt 2 * Real.sqrt (V * (3 / 2)) = Real.sqrt (2 * V * (3 / 2)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc
        Real.sqrt 2 * (2 * (Real.sqrt (V * (3 / 2)) * Ures)) =
            2 * (Real.sqrt 2 * Real.sqrt (V * (3 / 2))) * Ures := by ring
        _ = 2 * Real.sqrt (2 * V * (3 / 2)) * Ures := by rw [hsq]
    have hcpl := hcouple i M hM hprev
    have hsum_scaled :
        (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2) ≤
          2 * Real.sqrt (2 * V * (3 / 2)) * Ures + Real.sqrt 2 * (Ucpl * A * M) := by
      calc
        (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2)
          ≤ Real.sqrt 2 * (((ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, If i t) +
              (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, Ih i t)) +
              (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, fc i t ^ 2 + hc i t ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hsqrt_split (inv_nonneg.mpr hε3.le)
            exact this.trans_eq (by ring)
        _ ≤ Real.sqrt 2 * ((Real.sqrt (V * (3 / 2)) * Ures +
              Real.sqrt (V * (3 / 2)) * Ures) + Ucpl * A * M) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hres_f hres_h) hcpl)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * (2 * (Real.sqrt (V * (3 / 2)) * Ures)) +
              Real.sqrt 2 * (Ucpl * A * M) := by ring
        _ = 2 * Real.sqrt (2 * V * (3 / 2)) * Ures + Real.sqrt 2 * (Ucpl * A * M) := by
            rw [hcoeff_res]
    have hUres_le : 2 * Real.sqrt (2 * V * (3 / 2)) * Ures ≤
        (2 * Real.sqrt (2 * V * (3 / 2)) * Ures) * (A * (1 + M)) :=
      le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right hM))
    have hUcpl_le : Real.sqrt 2 * (Ucpl * A * M) ≤
        (Real.sqrt 2 * Ucpl) * (A * (1 + M)) := by
      have : M ≤ 1 + M := le_add_of_nonneg_left zero_le_one
      calc
        Real.sqrt 2 * (Ucpl * A * M) = (Real.sqrt 2 * Ucpl) * (A * M) := by ring
        _ ≤ (Real.sqrt 2 * Ucpl) * (A * (1 + M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (zero_le_one.trans hA))
            (by positivity)
    refine hsum_scaled.trans ?_
    calc
      2 * Real.sqrt (2 * V * (3 / 2)) * Ures + Real.sqrt 2 * (Ucpl * A * M)
        ≤ (2 * Real.sqrt (2 * V * (3 / 2)) * Ures + Real.sqrt 2 * Ucpl) * (A * (1 + M)) := by
          linarith only [hUres_le, hUcpl_le]
      _ ≤ U * (A * (1 + M)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans (le_add_of_nonneg_right hM)))
      _ = U * A * (1 + M) := by ring

end NLW
