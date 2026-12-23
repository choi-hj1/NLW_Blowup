module

public import NLW.Oscillator.SmallBloch

import NLW.Oscillator.SmallPhaseDerivative
import NLW.Oscillator.SmallPhaseBound
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Extension of the small-frequency Bloch data

The strict inequalities for the divided transfer entries persist on a larger
real interval. The phase quotient and the current-normalized initial vector
are smooth there, including at zero.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The discriminant after removing the square of the frequency. -/
@[expose] noncomputable def smallBlochDiscriminant (M : ℝ → Mat) (k : ℝ) : ℝ :=
  smallTransferB M k * smallTransferC M k - (smallTransferD M k)^2

/-- The divided Bloch phase, with its derivative as the value at zero. -/
@[expose] noncomputable def smallBlochPhaseDivided (M : ℝ → Mat) : ℝ → ℝ :=
  dslope (smallBlochPhase M) 0

/-- The positive Bloch column scaled to unit current with respect to the
current form multiplied by the positive constant `E`. -/
@[expose] noncomputable def smallBlochCurrentVector (M : ℝ → Mat) (E k : ℝ) : Fin 2 → ℂ :=
  (↑((Real.sqrt (E * (Real.sqrt (smallBlochDiscriminant M k) / smallTransferB M k)))⁻¹) : ℂ) •
    smallBlochVector M k

/-- Multiplying the extended quotient by frequency recovers the phase everywhere. -/
theorem mul_small_bloch_phase_divided (M : ℝ → Mat) (k : ℝ) :
    k * smallBlochPhaseDivided M k = smallBlochPhase M k := by
  simpa only [smallBlochPhaseDivided, sub_zero, smul_eq_mul, small_bloch_phase_zero]
    using sub_smul_dslope (smallBlochPhase M) 0 k

/-- Away from zero the extended quotient is the ordinary phase divided by frequency. -/
theorem small_bloch_phase_divided_eq_div (M : ℝ → Mat) {k : ℝ} (hk : k ≠ 0) :
    smallBlochPhaseDivided M k = smallBlochPhase M k / k := by
  rw [eq_div_iff hk, mul_comm, mul_small_bloch_phase_divided]

private theorem smooth_entries {M : ℝ → Mat} (hM : ContDiff ℝ ∞ M) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun k => M k i j) :=
  contDiff_pi.mp (contDiff_pi.mp hM i) j

private theorem deriv_entry {M : ℝ → Mat} (hM : ContDiff ℝ ∞ M) (k : ℝ) (i j : Fin 2) :
    deriv (fun x => M x i j) k = deriv M k i j :=
  (hasDerivAt_pi.mp (hasDerivAt_pi.mp
    ((hM.differentiable (by simp) k).hasDerivAt) i) j).deriv

/-- The first-derivative comparison used for the small Bloch branch implies
strict positivity of the three factors on the closed frequency interval. -/
theorem small_bloch_pos_of_deriv_compare {M : ℝ → Mat} {ε : ℝ}
    (hM : ContDiff ℝ ∞ M) (h₀ : M 0 = 1) (hε : ε ≤ 1 / 10)
    (hcompare : ∀ k ∈ Icc (0 : ℝ) (1 / 8), ∀ i j,
      |deriv M k i j -
        (!![-(Real.pi * Real.sin (Real.pi * k)), Real.pi * Real.cos (Real.pi * k);
            -(Real.pi * Real.cos (Real.pi * k)), -(Real.pi * Real.sin (Real.pi * k))] : Mat)
          i j| ≤ ε) :
    ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      0 < smallTransferB M k ∧ 0 < smallTransferTrace M k ∧ 0 < smallBlochDiscriminant M k := by
  intro k hk
  obtain ⟨hB, hC, hD, _, ht, hb, hc, hd⟩ :=
    small_transfer_factor_bounds h₀ (smooth_entries hM) hk
      (fun x hx i j => by rw [deriv_entry hM]; exact hcompare x hx i j)
  obtain ⟨hg₀, hg₁⟩ := small_rotation_slope_bounds hk
  obtain ⟨hs₀, hs₁⟩ := small_rotation_cos_bounds hk
  obtain ⟨hq, hBpos, htpos, _⟩ :=
    small_phase_ratio_bound hε hg₀ hg₁ hs₀ hs₁ hB hC hD ht hb hc hd
  exact ⟨hBpos, htpos, hq⟩

private theorem disc_identity {M : ℝ → Mat} (h₀ : M 0 = 1) {k : ℝ}
    (hdet : (M k).det = 1) :
    (smallTransferTrace M k)^2 + k^2 * smallBlochDiscriminant M k = 1 := by
  obtain ⟨hb, hc, hd⟩ := small_transfer_factorization h₀ k
  exact small_hill_trace_sq_add (Matrix.det_fin_two (M k) ▸ hdet) hd hb hc

private theorem exists_small_interval {U : Set ℝ} (hU : IsOpen U)
    (hsub : Icc (0 : ℝ) (1 / 8) ⊆ U) :
    ∃ δ kStar : ℝ, 0 < δ ∧ 1 / 8 < kStar ∧ kStar < 1 / 6 ∧
      Ioo (-δ) kStar ⊆ U := by
  have h₀ : (0 : ℝ) ∈ U := hsub ⟨le_rfl, by norm_num⟩
  have h₁ : (1 / 8 : ℝ) ∈ U ∩ Iio (1 / 6) := ⟨hsub ⟨by norm_num, le_rfl⟩, by norm_num⟩
  obtain ⟨l, r, hzero, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds h₀)
  obtain ⟨a, b, heighth, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hU.inter isOpen_Iio).mem_nhds h₁)
  obtain ⟨kStar, hk₁, hkb⟩ := exists_between heighth.2
  have hkU := hab (show kStar ∈ Ioo a b from ⟨heighth.1.trans hk₁, hkb⟩)
  refine ⟨-l, kStar, neg_pos.mpr hzero.1, hk₁, hkU.2, ?_⟩
  intro x hx
  by_cases hx₀ : x < 0
  · exact hlr ⟨by simpa only [neg_neg] using hx.1, hx₀.trans hzero.2⟩
  by_cases hx₁ : x ≤ 1 / 8
  · exact hsub ⟨le_of_not_gt hx₀, hx₁⟩
  · exact (hab ⟨heighth.1.trans (lt_of_not_ge hx₁), hx.2.trans hkb⟩).1

private theorem arctan_div_cos_eq_arcsin {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.arctan (x / Real.sqrt (1 - x^2)) = Real.arcsin x := by
  rw [← Real.tan_arcsin, Real.arctan_tan
    (Real.neg_pi_div_two_lt_arcsin.mpr hx.1) (Real.arcsin_lt_pi_div_two.mpr hx.2)]

private theorem mul_dslope_arctan (x : ℝ) : x * dslope Real.arctan 0 x = Real.arctan x := by
  simpa only [sub_zero, smul_eq_mul, Real.arctan_zero] using sub_smul_dslope Real.arctan 0 x

private theorem contDiffOn_small_phase_and_divided {M : ℝ → Mat} {s : Set ℝ}
    (hs : IsOpen s) (hzero : 0 ∈ s) (hq : ContDiff ℝ ∞ (smallBlochDiscriminant M))
    (hqpos : ∀ k ∈ s, 0 < smallBlochDiscriminant M k)
    (harg : ∀ k ∈ s, k * Real.sqrt (smallBlochDiscriminant M k) ∈ Ioo (-1 : ℝ) 1) :
    ContDiffOn ℝ ∞ (smallBlochPhase M) s ∧ ContDiffOn ℝ ∞ (smallBlochPhaseDivided M) s := by
  let R := fun k => Real.sqrt (smallBlochDiscriminant M k)
  let v := fun k => R k / Real.sqrt (1 - (k * R k)^2)
  let w := fun k => v k * dslope Real.arctan 0 (k * v k) / Real.pi
  have hR : ContDiffOn ℝ ∞ R s := hq.contDiffOn.sqrt (fun k hk => (hqpos k hk).ne')
  have hcos (k : ℝ) (hk : k ∈ s) : 0 < 1 - (k * R k)^2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (harg k hk)))
  have hv : ContDiffOn ℝ ∞ v s :=
    hR.div ((contDiffOn_const.sub ((contDiffOn_id.mul hR).pow 2)).sqrt
      (fun k hk => (hcos k hk).ne')) (fun k hk => (Real.sqrt_pos.2 (hcos k hk)).ne')
  have hw : ContDiffOn ℝ ∞ w s :=
    (hv.mul ((contDiff_dslope_zero Real.contDiff_arctan).comp_contDiffOn
      (contDiffOn_id.mul hv))).div_const Real.pi
  have hmul (k : ℝ) (hk : k ∈ s) : smallBlochPhase M k = k * w k := by
    change Real.arcsin (k * R k) / Real.pi =
      k * (v k * dslope Real.arctan 0 (k * v k) / Real.pi)
    rw [← arctan_div_cos_eq_arcsin (harg k hk)]
    change Real.arctan ((k * R k) / Real.sqrt (1 - (k * R k)^2)) / Real.pi = _
    rw [mul_div_assoc, ← mul_dslope_arctan (k * v k)]
    ring
  refine ⟨(contDiffOn_id.mul hw).congr hmul, hw.congr ?_⟩
  intro k hk
  by_cases hk₀ : k = 0
  · subst k
    have hw₀ := ((hw.contDiffAt (hs.mem_nhds hzero)).differentiableAt (by simp)).hasDerivAt
    have hd : HasDerivAt (fun x => x * w x) (w 0) 0 := by
      simpa only [id_eq, one_mul, zero_mul, add_zero] using (hasDerivAt_id (0 : ℝ)).fun_mul hw₀
    have heq : smallBlochPhase M =ᶠ[𝓝 0] fun x => x * w x :=
      Filter.mem_of_superset (hs.mem_nhds hzero) (fun k hk => hmul k hk)
    rw [smallBlochPhaseDivided, dslope_same, (hd.congr_of_eventuallyEq heq).deriv]
  · rw [small_bloch_phase_divided_eq_div M hk₀, hmul k hk, mul_comm, mul_div_cancel_right₀ _ hk₀]

private theorem small_bloch_vector_current (M : ℝ → Mat) (k : ℝ) :
    (conj (smallBlochVector M k 0) * smallBlochVector M k 1).im =
      Real.sqrt (smallBlochDiscriminant M k) / smallTransferB M k :=
  small_hill_current _ _ _

/-- The explicit normalization gives unit current wherever the upper-right
divided entry and the discriminant are positive. -/
theorem small_bloch_current_vector_current {M : ℝ → Mat} {E k : ℝ}
    (hE : 0 < E) (hB : 0 < smallTransferB M k) (hq : 0 < smallBlochDiscriminant M k) :
    E * (conj (smallBlochCurrentVector M E k 0) * smallBlochCurrentVector M E k 1).im = 1 := by
  let c := Real.sqrt (smallBlochDiscriminant M k) / smallTransferB M k
  let n := (Real.sqrt (E * c))⁻¹
  have hEc : 0 < E * c := mul_pos hE (div_pos (Real.sqrt_pos.2 hq) hB)
  have hsq : n^2 * (E * c) = 1 := by
    rw [show n^2 = ((Real.sqrt (E * c))^2)⁻¹ from inv_pow _ _, Real.sq_sqrt hEc.le,
      inv_mul_cancel₀ hEc.ne']
  change E * (conj ((n : ℂ) * smallBlochVector M k 0) *
    ((n : ℂ) * smallBlochVector M k 1)).im = 1
  rw [map_mul, Complex.conj_ofReal]
  rw [show (n : ℂ) * conj (smallBlochVector M k 0) * ((n : ℂ) * smallBlochVector M k 1) =
    ((n^2 : ℝ) : ℂ) * (conj (smallBlochVector M k 0) * smallBlochVector M k 1) by
    push_cast
    ring]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    small_bloch_vector_current]
  calc
    E * (n^2 * c) = n^2 * (E * c) := by ring
    _ = 1 := hsq

/-- At a determinant-one transfer with positive half-trace and divided
discriminant, the normalized column has the explicit Bloch multiplier. -/
theorem small_bloch_current_vector_mulVec {M : ℝ → Mat} {E k : ℝ}
    (h₀ : M 0 = 1) (hdet : (M k).det = 1) (ht : 0 < smallTransferTrace M k)
    (hB : 0 < smallTransferB M k) (hq : 0 < smallBlochDiscriminant M k) :
    (Complex.ofRealHom.mapMatrix (M k)) *ᵥ smallBlochCurrentVector M E k =
      Complex.exp ((↑(Real.pi * smallBlochPhase M k) : ℂ) * Complex.I) •
        smallBlochCurrentVector M E k := by
  obtain ⟨hb, hc, hd⟩ := small_transfer_factorization h₀ k
  obtain ⟨hr₀, hr₁, _⟩ :=
    small_hill_eigenpair (Matrix.det_fin_two (M k) ▸ hdet) ht hB hq hd hb hc
  have heigen : (Complex.ofRealHom.mapMatrix (M k)) *ᵥ smallBlochVector M k =
      Complex.exp ((↑(Real.pi * smallBlochPhase M k) : ℂ) * Complex.I) • smallBlochVector M k := by
    funext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul, smallBlochVector,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, smallBlochPhase]
    · change _ = _ * (1 : ℂ)
      rwa [mul_one]
    · exact hr₁
  rw [smallBlochCurrentVector, Matrix.mulVec_smul, heigen, smul_comm]

private theorem contDiffOn_small_bloch_current_vector {M : ℝ → Mat} {E : ℝ} {s : Set ℝ}
    (hE : 0 < E) (hM : ContDiff ℝ ∞ M)
    (hpos : ∀ k ∈ s, 0 < smallTransferB M k ∧ 0 < smallBlochDiscriminant M k) :
    ContDiffOn ℝ ∞ (smallBlochCurrentVector M E) s := by
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors (smooth_entries hM)
  have hq : ContDiffOn ℝ ∞ (smallBlochDiscriminant M) s :=
    ((hB.mul hC).sub (hD.pow 2)).contDiffOn
  have hS := hq.sqrt (fun k hk => (hpos k hk).2.ne')
  have hc := hS.div hB.contDiffOn (fun k hk => (hpos k hk).1.ne')
  have hcpos (k : ℝ) (hk : k ∈ s) := div_pos (Real.sqrt_pos.2 (hpos k hk).2) (hpos k hk).1
  have hn := ((contDiffOn_const.mul hc).sqrt
    (fun k hk => (mul_pos hE (hcpos k hk)).ne')).fun_inv
    (fun k hk => (Real.sqrt_pos.2 (mul_pos hE (hcpos k hk))).ne')
  have hofReal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hnum := (hofReal.comp_contDiffOn hD.contDiffOn).neg.add
    ((hofReal.comp_contDiffOn hS).mul (contDiffOn_const (c := Complex.I)))
  have hy : ContDiffOn ℝ ∞ (fun k => smallHillY (smallTransferB M k)
      (smallTransferC M k) (smallTransferD M k)) s := by
    simpa only [smallHillY, smallBlochDiscriminant, div_eq_mul_inv, Complex.ofReal_inv,
      Function.comp_apply] using
      hnum.mul (hofReal.comp_contDiffOn (hB.contDiffOn.fun_inv (fun k hk => (hpos k hk).1.ne')))
  have hn' : ContDiffOn ℝ ∞
      (fun k => (↑((Real.sqrt (E * (Real.sqrt (smallBlochDiscriminant M k) /
        smallTransferB M k)))⁻¹) : ℂ)) s := hofReal.comp_contDiffOn hn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun k => smallBlochCurrentVector M E k 0) s
    simpa only [smallBlochCurrentVector, Pi.smul_apply, smul_eq_mul, small_bloch_vector_first,
      mul_one] using hn'
  · exact hn'.mul hy

/-- Positivity on the closed small-frequency interval yields a larger open
interval on which the phase, its divided extension and the unit-current
initial vector are all smooth. The determinant identity on the closed
interval supplies the strict arcsine-domain inequality there. -/
theorem small_bloch_extension {M : ℝ → Mat} {E : ℝ}
    (hM : ContDiff ℝ ∞ M) (h₀ : M 0 = 1) (hE : 0 < E)
    (hdet : ∀ k ∈ Icc (0 : ℝ) (1 / 8), (M k).det = 1)
    (hpos : ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      0 < smallTransferB M k ∧ 0 < smallTransferTrace M k ∧ 0 < smallBlochDiscriminant M k) :
    ∃ δ kStar : ℝ, 0 < δ ∧ 1 / 8 < kStar ∧ kStar < 1 / 6 ∧
      (∀ k ∈ Ioo (-δ) kStar,
        0 < smallTransferB M k ∧ 0 < smallTransferTrace M k ∧ 0 < smallBlochDiscriminant M k) ∧
      ContDiffOn ℝ ∞ (smallBlochPhase M) (Ioo (-δ) kStar) ∧
      ContDiffOn ℝ ∞ (smallBlochPhaseDivided M) (Ioo (-δ) kStar) ∧
      ContDiffOn ℝ ∞ (smallBlochCurrentVector M E) (Ioo (-δ) kStar) ∧
      ∀ k ∈ Ioo (-δ) kStar,
        E * (conj (smallBlochCurrentVector M E k 0) * smallBlochCurrentVector M E k 1).im = 1 := by
  obtain ⟨hB, hC, hD, ht⟩ := contDiff_small_transfer_factors (smooth_entries hM)
  have hq : ContDiff ℝ ∞ (smallBlochDiscriminant M) := (hB.mul hC).sub (hD.pow 2)
  let S := fun k => k * Real.sqrt (smallBlochDiscriminant M k)
  have hS : Continuous S := continuous_id.mul (Real.continuous_sqrt.comp hq.continuous)
  let U := {k | 0 < smallTransferB M k} ∩ {k | 0 < smallTransferTrace M k} ∩
    {k | 0 < smallBlochDiscriminant M k} ∩ S ⁻¹' Ioo (-1) 1
  have hU : IsOpen U := by
    exact IsOpen.inter (IsOpen.inter
      ((isOpen_lt continuous_const hB.continuous).inter (isOpen_lt continuous_const ht.continuous))
      (isOpen_lt continuous_const hq.continuous)) (isOpen_Ioo.preimage hS)
  have hsub : Icc (0 : ℝ) (1 / 8) ⊆ U := by
    intro k hk
    obtain ⟨hBk, htk, hqk⟩ := hpos k hk
    exact ⟨⟨⟨hBk, htk⟩, hqk⟩, abs_lt.mp
      (abs_small_hill_phase_arg_lt_one htk hqk.le (disc_identity h₀ (hdet k hk)))⟩
  obtain ⟨δ, kStar, hδ, hlo, hhi, hI⟩ := exists_small_interval hU hsub
  have hzero : (0 : ℝ) ∈ Ioo (-δ) kStar := ⟨neg_lt_zero.mpr hδ, by linarith⟩
  have hpos' (k : ℝ) (hk : k ∈ Ioo (-δ) kStar) :=
    show 0 < smallTransferB M k ∧ 0 < smallTransferTrace M k ∧ 0 < smallBlochDiscriminant M k
      from ⟨(hI hk).1.1.1, (hI hk).1.1.2, (hI hk).1.2⟩
  obtain ⟨hβ, hdiv⟩ := contDiffOn_small_phase_and_divided isOpen_Ioo hzero hq
    (fun k hk => (hpos' k hk).2.2) (fun k hk => (hI hk).2)
  exact ⟨δ, kStar, hδ, hlo, hhi, hpos', hβ, hdiv,
    contDiffOn_small_bloch_current_vector hE hM (fun k hk => ⟨(hpos' k hk).1, (hpos' k hk).2.2⟩),
    fun k hk => small_bloch_current_vector_current hE (hpos' k hk).1 (hpos' k hk).2.2⟩

/-- The first transfer derivative determines both the value of the divided
phase and the unit-current initial column at zero. -/
theorem small_bloch_extension_zero {M : ℝ → Mat} {E α : ℝ}
    (hM : ContDiff ℝ ∞ M) (h₀ : M 0 = 1) (hα : 0 < 1 + 2 * α)
    (hjet : deriv M 0 = !![0, Real.pi; -(Real.pi / (1 + 2 * α)), 0]) :
    smallBlochPhaseDivided M 0 = 1 / Real.sqrt (1 + 2 * α) ∧
    smallBlochCurrentVector M E 0 =
      (↑((Real.sqrt (E * (1 / Real.sqrt (1 + 2 * α))))⁻¹) : ℂ) •
        ![1, (↑(1 / Real.sqrt (1 + 2 * α)) : ℂ) * Complex.I] := by
  obtain ⟨hB₀, hC₀, hD₀, _⟩ := small_transfer_factors_zero h₀ (smooth_entries hM)
    (fun i j => by rw [deriv_entry hM, hjet])
  obtain ⟨hB, hC, hD, _⟩ := contDiff_small_transfer_factors (smooth_entries hM)
  have hderiv : HasDerivAt (smallBlochPhase M) (1 / Real.sqrt (1 + 2 * α)) 0 :=
    hasDerivAt_smallPhase_zero (hB.differentiable (by simp) 0)
      (hC.differentiable (by simp) 0) (hD.differentiable (by simp) 0) hα hB₀ hC₀ hD₀
  refine ⟨(dslope_same _ _).trans hderiv.deriv, ?_⟩
  have hq₀ : smallBlochDiscriminant M 0 = Real.pi^2 / (1 + 2 * α) := by
    rw [smallBlochDiscriminant, hB₀, hC₀, hD₀]
    ring
  have hS₀ : Real.sqrt (smallBlochDiscriminant M 0) = Real.pi / Real.sqrt (1 + 2 * α) := by
    rw [hq₀, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hJ₀ : Real.sqrt (smallBlochDiscriminant M 0) / smallTransferB M 0 =
      1 / Real.sqrt (1 + 2 * α) := by
    rw [hS₀, hB₀]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hα).ne']
  have hy₀ : smallHillY (smallTransferB M 0) (smallTransferC M 0) (smallTransferD M 0) =
      (↑(1 / Real.sqrt (1 + 2 * α)) : ℂ) * Complex.I := by
    change (-(↑(smallTransferD M 0) : ℂ) +
      (↑(Real.sqrt (smallBlochDiscriminant M 0)) : ℂ) * Complex.I) /
      (↑(smallTransferB M 0) : ℂ) = _
    rw [hD₀, Complex.ofReal_zero, neg_zero, zero_add, mul_div_right_comm,
      ← Complex.ofReal_div, hJ₀]
  rw [smallBlochCurrentVector, hJ₀, smallBlochVector, hy₀]

end NLW
