module

public import NLW.Acoustic.OuterPhaseSum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The description of one term of the leading primitive

Theorem 2 (Section 6.4). One term `ε² Φ(q, ϑ(q))` has the description by one wave with an error `4 ε
(K + K²)`, where `K` bounds the slow derivatives of the profile and the scaled first two derivatives
of the phase at the point.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- Bounds at one point `p` for the profile `Φ` and the phase `ϑ` of a term, in the directions
`(t, r, v)` with `v` measured at radius `J`: the slow derivatives of `Φ` through second order and its
derivatives in the phase, and the first two derivatives of `ε ϑ`. The direction `v` is arbitrary,
also normal to the sphere. -/
structure OuterPhaseTermBound (J ε K : ℝ) (Φ : Profile × ℝ → ℝ) (ϑ : Profile → ℝ) (p : Profile) :
    Prop where
  profile : ContDiffAt ℝ 2 Φ (p, ϑ p)
  phase : ContDiffAt ℝ 2 ϑ p
  first : |fderiv ℝ Φ (p, ϑ p) (0, 1)| ≤ K
  slow : ∀ (t r : ℝ) (v : Space),
    |fderiv ℝ Φ (p, ϑ p) ((t, r, J⁻¹ • v), 0)| ≤ K * (|t| + |r| + ‖v‖)
  mixed : ∀ (t r : ℝ) (v : Space),
    |fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) ((t, r, J⁻¹ • v), 0) (0, 1)| ≤ K * (|t| + |r| + ‖v‖)
  slow_second : ∀ (t r t' r' : ℝ) (v v' : Space),
    |fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) ((t, r, J⁻¹ • v), 0) ((t', r', J⁻¹ • v'), 0)| ≤
      K * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖))
  phase_first : ∀ (t r : ℝ) (v : Space),
    |ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v)| ≤ K * (|t| + |r| + ‖v‖)
  phase_second : ∀ (t r t' r' : ℝ) (v v' : Space),
    |ε * outerPhaseSecond ϑ p (t, r, J⁻¹ • v) (t', r', J⁻¹ • v')| ≤
      K * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖))

private theorem second_const_mul {F : Profile → ℝ} {p : Profile} (c : ℝ) (v v' : Profile)
    (hF : ContDiffAt ℝ 2 F p) :
    outerPhaseSecond (fun q ↦ c * F q) p v v' = c * outerPhaseSecond F p v v' := by
  have h₁ : fderiv ℝ (fun q ↦ c * F q) =ᶠ[𝓝 p] fun q ↦ c • fderiv ℝ F q :=
    (hF.eventually (by simp)).mono fun q hq ↦ fderiv_const_mul (hq.differentiableAt (by simp)) c
  have h₂ : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [outerPhaseSecond, h₁.fderiv_eq, fderiv_fun_const_smul h₂]
  rfl

/-- One term of the leading primitive, for `J ≥ 1`, `0 < ε ≤ 1`: the description by one wave, with
error `4 ε (K + K²)`. -/
theorem OuterPhaseTermBound.leading {ι : Type*} {J ε K κ : ℝ} {n : UnitSphere} {Φ : Profile × ℝ → ℝ}
    {ϑ : Profile → ℝ} (h : OuterPhaseTermBound J ε K Φ ϑ (0, κ, (n : Space))) (hJ : 1 ≤ J) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hK : 0 ≤ K) (i : ι) {w : ι → OuterPhaseWave}
    (hw : w i = outerPhaseWaveAt J ε Φ ϑ (0, κ, (n : Space))) :
    OuterPhaseLeading J ε (4 * ε * (K + K ^ 2)) 0 0 {i} w
      (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) κ n := by
  set p : Profile := (0, κ, (n : Space)) with hp
  have hF : ContDiffAt ℝ 2 (outerPhaseProfile Φ ϑ) p := h.profile.comp p (contDiffAt_id.prodMk h.phase)
  have hΦ := h.profile.differentiableAt (by simp)
  have hϑ := h.phase.differentiableAt (by simp)
  set A := fderiv ℝ Φ (p, ϑ p) (0, 1)
  set H := fderiv ℝ (fderiv ℝ Φ) (p, ϑ p)
  have hsym : ∀ x y, H x y = H y x := h.profile.isSymmSndFDerivAt (by simp)
  have hφ (t r : ℝ) (v : Space) : (w i).phase t r v = ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v) := by
    rw [hw]
    exact outerPhaseWaveAt_phase J ε Φ ϑ p t r v
  have hfirst : (w i).first = A := by rw [hw]; rfl
  have hsecond : (w i).second = H (0, 1) (0, 1) := by rw [hw]; rfl
  have hεK : ε ^ 2 * K ≤ ε * K := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hK hε₁) hε.le
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hεK₀ : 0 ≤ ε * K := by positivity
  have hεK2 : 0 ≤ ε * K ^ 2 := by positivity
  -- The first derivative.
  have hD (v : Profile) : fderiv ℝ (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p v =
      ε ^ 2 * fderiv ℝ Φ (p, ϑ p) (v, 0) + ε * (A * (ε * fderiv ℝ ϑ p v)) := by
    rw [fderiv_const_mul (hF.differentiableAt (by simp))]
    change ε ^ 2 * fderiv ℝ (outerPhaseProfile Φ ϑ) p v = _
    rw [fderiv_outerPhaseProfile hΦ hϑ]
    ring
  have hDb (t r : ℝ) (v : Space) :
      |fderiv ℝ (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p (t, r, J⁻¹ • v)| ≤
        ε * (K + K ^ 2) * (|t| + |r| + ‖v‖) := by
    rw [hD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2), abs_of_pos hε]
    have hN : 0 ≤ |t| + |r| + ‖v‖ := by positivity
    calc _ ≤ ε ^ 2 * (K * (|t| + |r| + ‖v‖)) + ε * (K * (K * (|t| + |r| + ‖v‖))) := by
          gcongr
          · exact h.slow t r v
          · exact h.first
          · exact h.phase_first t r v
      _ = (ε ^ 2 * K) * (|t| + |r| + ‖v‖) + ε * K ^ 2 * (|t| + |r| + ‖v‖) := by ring
      _ ≤ (ε * K) * (|t| + |r| + ‖v‖) + ε * K ^ 2 * (|t| + |r| + ‖v‖) := by gcongr
      _ = _ := by ring
  -- The second derivative.
  have hS (t r t' r' : ℝ) (v v' : Space) :
      |outerPhaseSecond (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p (t, r, J⁻¹ • v) (t', r', J⁻¹ • v') -
        (w i).second * ((w i).phase t r v * (w i).phase t' r' v')| ≤
          ε * (K + 3 * K ^ 2) * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖)) := by
    set N := |t| + |r| + ‖v‖
    set N' := |t'| + |r'| + ‖v'‖
    have hN : 0 ≤ N := by positivity
    have hN' : 0 ≤ N' := by positivity
    set e : Profile := (t, r, J⁻¹ • v)
    set e' : Profile := (t', r', J⁻¹ • v')
    have h₁ : outerPhaseSecond (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p e e' -
        (w i).second * ((w i).phase t r v * (w i).phase t' r' v') =
          ε ^ 2 * H (e, 0) (e', 0) + (ε * (H (e, 0) (0, 1) * (ε * fderiv ℝ ϑ p e')) +
            (ε * (H (e', 0) (0, 1) * (ε * fderiv ℝ ϑ p e)) +
              ε * (A * (ε * outerPhaseSecond ϑ p e e')))) := by
      rw [second_const_mul (ε ^ 2) e e' hF, outerPhaseSecond_profile h.profile h.phase, hsecond, hφ, hφ]
      change ε ^ 2 * (H (0, 1) (0, 1) * (fderiv ℝ ϑ p e * fderiv ℝ ϑ p e') +
        (H (e, 0) (e', 0) + H (e, 0) (0, 1) * fderiv ℝ ϑ p e' + H (0, 1) (e', 0) * fderiv ℝ ϑ p e +
          A * outerPhaseSecond ϑ p e e')) - H (0, 1) (0, 1) *
            (ε * fderiv ℝ ϑ p e * (ε * fderiv ℝ ϑ p e')) = _
      rw [hsym (0, 1) (e', 0)]
      ring
    have b₁ : |ε ^ 2 * H (e, 0) (e', 0)| ≤ ε * K * (N * N') := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2)]
      calc _ ≤ ε ^ 2 * (K * (N * N')) := by
            gcongr
            exact h.slow_second t r t' r' v v'
        _ = ε ^ 2 * K * (N * N') := by ring
        _ ≤ _ := by gcongr
    have b₂ {x y X Y : ℝ} (hx : |x| ≤ K * X) (hy : |y| ≤ K * Y) (hX : 0 ≤ X) :
        |ε * (x * y)| ≤ ε * K ^ 2 * (X * Y) := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      calc _ ≤ ε * (K * X * (K * Y)) := by gcongr
        _ = _ := by ring
    have c₁ := b₂ (h.mixed t r v) (h.phase_first t' r' v') hN
    have c₂ := b₂ (h.mixed t' r' v') (h.phase_first t r v) hN'
    have c₃ := b₂ (X := 1) (Y := N * N') (by simpa using h.first) (h.phase_second t r t' r' v v')
      zero_le_one
    rw [h₁]
    refine (abs_add_le _ _).trans ((add_le_add b₁ ((abs_add_le _ _).trans (add_le_add c₁
      ((abs_add_le _ _).trans (add_le_add c₂ c₃))))).trans_eq ?_)
    ring
  refine ⟨contDiffAt_const.mul hF, ?_, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · have h₁ := hDb 0 1 0
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one] at h₁
    rw [sub_zero]
    exact h₁.trans (by linarith only [hεK₀, hεK2])
  · rw [Finset.sum_singleton, hD, hfirst, hφ, add_sub_cancel_right, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ε ^ 2)]
    have h₁ := h.slow t 0 v
    rw [abs_zero, add_zero] at h₁
    have hN : 0 ≤ |t| + ‖v‖ := by positivity
    have h₂ : ε ^ 2 * (K * (|t| + ‖v‖)) ≤ ε ^ 2 * (4 * (K + K ^ 2) * (|t| + ‖v‖)) := by
      gcongr
      linarith only [hK, hK2]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (h₂.trans_eq (by ring))
  · rw [Finset.sum_singleton, zero_mul, zero_mul, zero_add]
    have h₁ := hS t r t' r' v 0
    simp only [smul_zero, norm_zero, add_zero] at h₁
    refine h₁.trans ?_
    have hN : 0 ≤ (|t| + |r| + ‖v‖) * (|t'| + |r'|) := by positivity
    calc _ ≤ 4 * ε * (K + K ^ 2) * ((|t| + |r| + ‖v‖) * (|t'| + |r'|)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hεK₀, hεK2]) hN
      _ = _ := by ring
  · have h₁ := hS 0 0 0 0 Y e
    simp only [abs_zero, zero_add] at h₁
    have h₂ := hDb 0 0 (n : Space)
    simp only [abs_zero, zero_add, norm_eq_of_mem_sphere, mul_one] at h₂
    have hreg : ContDiffAt ℝ 2 (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p := contDiffAt_const.mul hF
    rw [Finset.sum_singleton, inner_outerPhase_hessian hreg hY he, sub_right_comm]
    have h₃ : J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * fderiv ℝ (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p
        (0, 0, (n : Space)) = J⁻¹ * ⟪Y, e⟫_ℝ *
          fderiv ℝ (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p (0, 0, J⁻¹ • (n : Space)) := by
      have h₄ : ((0, 0, J⁻¹ • (n : Space)) : Profile) = J⁻¹ • ((0, 0, (n : Space)) : Profile) := by simp
      rw [h₄, map_smul, smul_eq_mul]
      ring
    have h₅ : |J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * fderiv ℝ (fun q ↦ ε ^ 2 * outerPhaseProfile Φ ϑ q) p
        (0, 0, (n : Space))| ≤ ‖Y‖ * ‖e‖ * (ε * (K + K ^ 2)) := by
      rw [h₃, abs_mul, abs_mul]
      refine mul_le_mul ?_ h₂ (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hJ))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hJ)).trans
        (abs_real_inner_le_norm _ _)
    refine (abs_sub _ _).trans ((add_le_add h₁ h₅).trans ?_)
    have hN : 0 ≤ ‖Y‖ * ‖e‖ := by positivity
    calc _ = ε * (2 * K + 4 * K ^ 2) * (‖Y‖ * ‖e‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hεK₀, hεK2]) hN

end NLW
