module

public import NLW.Acoustic.OuterFinalKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds of the outgoing primitive

Section 4.1, (4.6). The clock primitive `Q^out` of all packets and `ε ∂_s Q^out` are bounded by one
constant for all packet constructions with the same angular parameters and a common bound for the
gradients of the envelopes. The number of the packets and the radius of the sphere do not enter,
since the tapers of different charts have disjoint supports.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The tapers of the charts add up to at most one. -/
theorem outerFinal_sum_taper_le (P : InwardPacketData N Λ aStar J D d) (v : Space) :
    ∑ k, radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space)) ≤ 1 := by
  let w := fun k ↦ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space))
  change ∑ k, w k ≤ 1
  by_cases hw : ∃ k, w k ≠ 0
  · obtain ⟨k, hk⟩ := hw
    have hnear (l : Fin P.count) (hl : w l ≠ 0) : dist v (P.centers l : Space) < 4 * D / J := by
      rw [dist_eq_norm]
      exact lt_of_not_ge fun h ↦ hl (radialCutoff_eq_zero P.taper_pos P.taper_lt h)
    have hkill (l : Fin P.count) (hlk : l ≠ k) : w l = 0 := by
      by_contra hl
      have hsep := P.geometry.outer_separated hlk
      change 20 * (D / J) ≤ dist (P.centers l : Space) (P.centers k : Space) at hsep
      have htri := dist_triangle (P.centers l : Space) v (P.centers k : Space)
      rw [dist_comm (P.centers l : Space) v] at htri
      have hp : 0 < D / J := by
        have ht := P.taper_pos
        rw [mul_div_assoc] at ht
        linarith only [ht]
      rw [mul_div_assoc] at hnear
      linarith only [hnear l hl, hnear k hk, hsep, htri, hp]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ hkill l hlk) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    exact (radialCutoff_mem_Icc P.taper_pos P.taper_lt (v - (P.centers k : Space))).2
  · push Not at hw
    simp only [hw, Finset.sum_const_zero, zero_le_one]

/-- A double sum of terms bounded by the tapers. -/
private theorem abs_sum_le (P : InwardPacketData N Λ aStar J D d) (v : Space) {B : ℝ} (hB : 0 ≤ B)
    {g : Fin P.count → AngularIndex N → ℝ}
    (hg : ∀ k i, |g k i| ≤ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space)) * B) :
    |∑ k, ∑ i, g k i| ≤ Fintype.card (AngularIndex N) * B := by
  have h₁ : |∑ k, ∑ i, g k i| ≤ ∑ k, ∑ _i : AngularIndex N,
      radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space)) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hg k i))
  refine h₁.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left hB (outerFinal_sum_taper_le P v)

/-- The derivative of a kernel along the path of one mode, for the envelope `lam` at a fixed position `y`. -/
private theorem path_bound {η : ℝ} (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N) (hΛ : 0 < Λ) (hη : 0 < η)
    (i : AngularIndex N) {C V K B₁ : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hK : 0 ≤ K) (hB₁ : 0 ≤ B₁)
    (hker : ∀ κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η), ∀ a ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ,
      ‖fderiv ℝ (outerFinalKernel N Λ i) (κ, a, φ)‖ ≤ C)
    (htr : ∀ κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η), ‖deriv (outgoingIncidentTranslation (angularTemporal N i)
      (angularWaveVector N Λ i)) κ‖ ≤ V)
    (hψ : ∀ κ, ‖deriv (outerGlobalRadialPhase N Λ η hη i) κ‖ ≤ K)
    {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (hB : ∀ y, ‖fderiv ℝ lam y‖ ≤ B₁)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (y : ℝ × ℝ) (A φ₀ κ : ℝ) :
    |ε * deriv (fun t : ℝ ↦ outerGlobalTimeMode N Λ lam i (outerGlobalCap η hη t, y,
      A + ε⁻¹ * (φ₀ - outerGlobalRadialPhase N Λ η hη i t))) κ| ≤ C * (1 + B₁ * V + K) := by
  let c := outerGlobalCap η hη
  let τ := outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
  let ψ := outerGlobalRadialPhase N Λ η hη i
  have hc₀ := outerGlobalCap_mem_Icc hη κ
  have hc : HasDerivAt c (deriv c κ) κ :=
    ((contDiff_outerGlobalCap hη).differentiable (by simp) κ).hasDerivAt
  have hc₁ : |deriv c κ| ≤ 1 := by
    have h := deriv_outerGlobalCap_mem_Icc hη κ
    rw [abs_of_nonneg h.1]
    exact h.2
  have hτ : HasDerivAt τ (deriv τ (c κ)) (c κ) :=
    ((outerFinal_contDiff_translation hN hΛ i).differentiable (by simp) _).hasDerivAt
  have hψ' : HasDerivAt ψ (deriv ψ κ) κ :=
    ((contDiff_outerGlobalRadialPhase hη hadm hN i).differentiable (by simp) κ).hasDerivAt
  have hfoot : HasDerivAt (fun t ↦ y - τ (c t)) (-(deriv c κ • deriv τ (c κ))) κ := (hτ.scomp κ hc).const_sub y
  have hlam' : HasDerivAt (fun t ↦ lam (y - τ (c t))) (fderiv ℝ lam (y - τ (c κ)) (-(deriv c κ • deriv τ (c κ)))) κ :=
    ((hlam.differentiable (by simp) (y - τ (c κ))).hasFDerivAt).comp_hasDerivAt κ hfoot
  have hph : HasDerivAt (fun t ↦ A + ε⁻¹ * (φ₀ - ψ t)) (ε⁻¹ * (-deriv ψ κ)) κ :=
    ((hψ'.const_sub φ₀).const_mul ε⁻¹).const_add A
  have hpath : HasDerivAt (fun t ↦ (c t, lam (y - τ (c t)), A + ε⁻¹ * (φ₀ - ψ t)))
      (deriv c κ, fderiv ℝ lam (y - τ (c κ)) (-(deriv c κ • deriv τ (c κ))), ε⁻¹ * (-deriv ψ κ)) κ :=
    HasDerivAt.prodMk hc (HasDerivAt.prodMk hlam' hph)
  have hd : DifferentiableAt ℝ (outerFinalKernel N Λ i) (c κ, lam (y - τ (c κ)), A + ε⁻¹ * (φ₀ - ψ κ)) :=
    (outerFinal_contDiffAt_kernel hadm hN hΛ i (outerGlobalCap_lt hη κ) (hr _) _).differentiableAt (by simp)
  have h : HasDerivAt (outerFinalKernel N Λ i ∘ fun t ↦ (c t, lam (y - τ (c t)), A + ε⁻¹ * (φ₀ - ψ t))) _ κ :=
    HasFDerivAt.comp_hasDerivAt κ hd.hasFDerivAt hpath
  have he : (fun t : ℝ ↦ outerGlobalTimeMode N Λ lam i (outerGlobalCap η hη t, y,
      A + ε⁻¹ * (φ₀ - outerGlobalRadialPhase N Λ η hη i t))) =
      outerFinalKernel N Λ i ∘ fun t ↦ (c t, lam (y - τ (c t)), A + ε⁻¹ * (φ₀ - ψ t)) :=
    funext fun t ↦ outerFinal_timeMode_eq i lam _ _ _
  rw [he, h.deriv, ← smul_eq_mul, ← map_smul]
  refine (Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hker _ hc₀ _ (hr _) _) ?_ (norm_nonneg _) hC))
  have hBV := mul_nonneg hB₁ hV
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · change ‖ε * deriv c κ‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
    have h₁ := mul_le_mul hε₁ hc₁ (abs_nonneg _) zero_le_one
    linarith only [h₁, hBV, hK]
  · change ‖ε * fderiv ℝ lam (y - τ (c κ)) (-(deriv c κ • deriv τ (c κ)))‖ ≤ _
    have h₁ : ‖-(deriv c κ • deriv τ (c κ))‖ ≤ V := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc₁ (htr _ hc₀) (norm_nonneg _) zero_le_one).trans_eq (one_mul V)
    have h₂ := ((fderiv ℝ lam (y - τ (c κ))).le_opNorm _).trans (mul_le_mul (hB (y - τ (c κ))) h₁ (norm_nonneg _) hB₁)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hε]
    have h₃ := mul_le_mul hε₁ h₂ (norm_nonneg _) zero_le_one
    linarith only [h₃, hK]
  · change ‖ε * (ε⁻¹ * (-deriv ψ κ))‖ ≤ _
    rw [mul_inv_cancel_left₀ hε.ne', norm_neg]
    have h₁ := hψ κ
    change ‖deriv ψ κ‖ ≤ K at h₁
    linarith only [h₁, hBV]

/-- (4.6) for the clock primitive, uniformly in the packet construction: for fixed angular
parameters, a fixed admissible extension `η` and a bound `B₁` of the gradients of the envelopes
there is a constant which bounds `Q^out` and `ε ∂_s Q^out` on the whole lifted section, for all `0 <
ε ≤ 1` and all packet constructions. -/
theorem exists_outerFinal_primitive_bound {η : ℝ} (hη : 0 < η) (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N)
    (hΛ : 0 < Λ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) : ∃ M ≥ (0 : ℝ), ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d),
      (∀ k y, ‖fderiv ℝ (P.envelope k) y‖ ≤ B₁) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Phys,
        |outerGlobalPrimitive P ε η hη x| ≤ M ∧
          |ε * fderiv ℝ (outerGlobalPrimitive P ε η hη) x (1, (0, 0), 0)| ≤ M := by
  obtain ⟨C, hC, hker⟩ := exists_outerFinal_kernel_bound hadm hN hΛ hη
  obtain ⟨K, hK, hψ⟩ := exists_bound_deriv_outerGlobalRadialPhase hη hadm hN
  choose V₀ hV₀ using fun i : AngularIndex N ↦
    (isCompact_Icc (a := -(1 / 2) - 2 * η) (b := 1 + 2 * η)).exists_bound_of_continuousOn
      ((outerFinal_contDiff_translation hN hΛ i).continuous_deriv (by simp)).continuousOn
  let V := ∑ i, max 0 (V₀ i)
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have htr (i : AngularIndex N) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η)) :
      ‖deriv (outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)) κ‖ ≤ V :=
    (hV₀ i κ hκ).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (f := fun i ↦ max 0 (V₀ i)) (fun i _ ↦ le_max_left _ _) (Finset.mem_univ i)))
  let B := C * (1 + B₁ * V + K)
  have hBV := mul_nonneg hB₁ hV
  have hCB : C ≤ B := le_mul_of_one_le_right hC (by linarith only [hBV, hK])
  have hB : 0 ≤ B := hC.trans hCB
  refine ⟨Fintype.card (AngularIndex N) * B, by positivity, fun {aStar J D d} P hP ε hε hε₁ x ↦ ?_⟩
  have htaper (k) := (radialCutoff_mem_Icc P.taper_pos P.taper_lt (x.2.2 - (P.centers k : Space))).1
  have hreg := fun (k : Fin P.count) (i : AngularIndex N) ↦ outerGlobalRegular_timeMode hadm hN hΛ
    (P.envelope_smooth k) (P.envelope_range k) i
  constructor
  · refine abs_sum_le P x.2.2 hB fun k i ↦ ?_
    change |radialCutoff P.taper_pos P.taper_lt (x.2.2 - (P.centers k : Space)) * outerGlobalTimeMode N Λ (P.envelope k) i
      (outerGlobalCap η hη (1 - x.1), _, _)| ≤ _
    rw [abs_mul, abs_of_nonneg (htaper k), outerFinal_timeMode_eq]
    exact mul_le_mul_of_nonneg_left (((hker i _ (outerGlobalCap_mem_Icc hη _) _ (P.envelope_range k _) _).1).trans hCB)
      (htaper k)
  · have h₀ : ((-(1 : ℝ), ((0, 0) : Angles), (0 : Space)) : Phys) = -(1, (0, 0), 0) := by simp
    rw [fderiv_outerGlobalPrimitive P hη hadm hN hΛ]
    change |ε * fderiv ℝ _ _ (-(1 : ℝ), ((0, 0) : Angles), (0 : Space))| ≤ _
    rw [h₀, map_neg, mul_neg, abs_neg, fderiv_outerGlobalModeSum P hη hadm hN hreg]
    simp only [Finset.mul_sum]
    refine abs_sum_le P x.2.2 hB fun k i ↦ ?_
    let z : Phys := (1 - x.1, x.2)
    have hd : DifferentiableAt ℝ (fun z ↦ outerGlobalChartMode P k (outerGlobalTimeMode N Λ (P.envelope k) i)
        (outerGlobalModePoint P ε η hη k i z)) z :=
      ((contDiffAt_outerGlobalChartMode_point P hη hreg ε k i z).comp z
        (contDiff_outerGlobalModePoint P hη hadm hN ε k i).contDiffAt).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ ((t, x.2) : Phys)) (1, (0, 0), 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 x.2)
    have h₁ := (hd.hasFDerivAt.comp_hasDerivAt z.1 hline).deriv
    let y := outerGlobalProjection (P.centers k) J x.2.2
    let a := (2 * Real.pi) • outerGlobalLabel (angularLabel N i)
    let b := ((Λ : ℝ) / (10 * (N : ℝ))) • (outerGlobalLabel (angularLabel N i)).comp (outerGlobalProjection (P.centers k) J)
    let F : ℝ → ℝ := fun t ↦ outerGlobalTimeMode N Λ (P.envelope k) i (outerGlobalCap η hη t, y,
      (a x.2.1 + angularOffset N i) + ε⁻¹ * (b x.2.2 - outerGlobalRadialPhase N Λ η hη i t))
    have h₂ : ((fun z ↦ outerGlobalChartMode P k (outerGlobalTimeMode N Λ (P.envelope k) i)
        (outerGlobalModePoint P ε η hη k i z)) ∘ fun t : ℝ ↦ ((t, x.2) : Phys)) =
        fun t ↦ radialCutoff P.taper_pos P.taper_lt (x.2.2 - (P.centers k : Space)) * F t := by
      funext t
      have h₃ : a x.2.1 + ε⁻¹ • (b x.2.2 - outerGlobalRadialPhase N Λ η hη i t) + angularOffset N i =
          (a x.2.1 + angularOffset N i) + ε⁻¹ * (b x.2.2 - outerGlobalRadialPhase N Λ η hη i t) := by
        rw [smul_eq_mul]
        ring
      change _ * outerGlobalTimeMode N Λ (P.envelope k) i (_, y,
        a x.2.1 + ε⁻¹ • (b x.2.2 - outerGlobalRadialPhase N Λ η hη i t) + angularOffset N i) = _
      rw [h₃]
      rfl
    rw [h₂, deriv_const_mul_field] at h₁
    change |ε * fderiv ℝ _ z (1, (0, 0), 0)| ≤ _
    rw [← h₁, mul_left_comm, abs_mul, abs_of_nonneg (htaper k)]
    exact mul_le_mul_of_nonneg_left (path_bound hadm hN hΛ hη i hC hV hK hB₁ (fun κ hκ a ha φ ↦ (hker i κ hκ a ha φ).2)
      (htr i) (hψ i) (P.envelope_smooth k) (P.envelope_range k) (hP k) hε hε₁ y _ _ z.1) (htaper k)

end NLW
