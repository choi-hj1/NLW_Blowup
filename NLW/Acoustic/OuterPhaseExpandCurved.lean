module

public import NLW.Acoustic.OuterPhaseExpandTerm
import all NLW.Acoustic.OuterPhaseExpandTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terms of the leading primitive with a phase curved in the height

Theorem 2 (Section 6.4). The phases of the outgoing waves are affine in the slow time and in the
position, and their derivative in `κ` is `-μᵢ(κ) / ε` with the outgoing root `μᵢ` (`λᵢ(κ)` in
(4.3)). The terms with such phases satisfy the bounds `OuterPhaseTermBound`, and the entries of
their waves are read from the derivatives of the phase and of the profile.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {J ε K₁ K₂ : ℝ} {F : ℝ × Space × ℝ → ℝ} {ϑ : Profile → ℝ} {p : Profile}

/-- The bounds of a term whose phase has scaled first and second derivatives of size `K₂`, for `J ≥ 1`. -/
theorem outerPhaseTermBound_of_phase (hJ : 1 ≤ J)
    (h : OuterPhaseExpandTwo K₁ F (p.2.1, J • p.2.2, ϑ p)) (hϑ : ContDiffAt ℝ 2 ϑ p)
    (h₁ : ∀ (t r : ℝ) (v : Space), |ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v)| ≤ K₂ * (|t| + |r| + ‖v‖))
    (h₂ : ∀ (t r t' r' : ℝ) (v v' : Space),
      |ε * outerPhaseSecond ϑ p (t, r, J⁻¹ • v) (t', r', J⁻¹ • v')| ≤
        K₂ * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖))) :
    OuterPhaseTermBound J ε (max K₁ K₂) (outerPhaseExpandTerm J F) ϑ p := by
  have hflat := outerPhaseTermBound_of_two (J := J) (ε := 0) (K₂ := 0) (L := 0) (e := ϑ p) hJ
    (by rw [zero_apply, zero_add]; exact h) (fun t r v ↦ by simp)
  have hz : (0 : Profile →L[ℝ] ℝ) p + ϑ p = ϑ p := by rw [zero_apply, zero_add]
  have hK : 0 ≤ K₁ := h.nonneg
  have hmax : max K₁ 0 ≤ max K₁ K₂ := max_le (le_max_left _ _) (hK.trans (le_max_left _ _))
  have hN (t r : ℝ) (v : Space) : 0 ≤ |t| + |r| + ‖v‖ := by positivity
  obtain ⟨a₁, -, a₂, a₃, a₄, a₅, -, -⟩ := hflat
  rw [hz] at a₁ a₂ a₃ a₄ a₅
  exact ⟨a₁, hϑ, a₂.trans hmax, fun t r v ↦ (a₃ t r v).trans (mul_le_mul_of_nonneg_right hmax (hN t r v)),
    fun t r v ↦ (a₄ t r v).trans (mul_le_mul_of_nonneg_right hmax (hN t r v)),
    fun t r t' r' v v' ↦ (a₅ t r t' r' v v').trans
      (mul_le_mul_of_nonneg_right hmax (mul_nonneg (hN t r v) (hN t' r' v'))),
    fun t r v ↦ (h₁ t r v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hN t r v)),
    fun t r t' r' v v' ↦ (h₂ t r t' r' v v').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hN t r v) (hN t' r' v')))⟩

/-- The entries of the wave of a term: the derivatives of the phase, and the derivatives of the profile in
the phase variable. -/
theorem outerPhaseWaveAt_phase_entries {f f' : ℝ → ℝ}
    (h : ContDiffAt ℝ 2 F (p.2.1, J • p.2.2, ϑ p))
    (hf : ∀ᶠ z in 𝓝 (ϑ p), HasDerivAt (fun z ↦ F (p.2.1, J • p.2.2, z)) (f z) z)
    (hf' : HasDerivAt f (f' (ϑ p)) (ϑ p)) :
    let w := outerPhaseWaveAt J ε (outerPhaseExpandTerm J F) ϑ p
    w.slope = ε * fderiv ℝ ϑ p (1, 0, 0) ∧ w.radial = ε * fderiv ℝ ϑ p (0, 1, 0) ∧
      (∀ v : Space, ⟪w.space, v⟫_ℝ = ε * fderiv ℝ ϑ p (0, 0, J⁻¹ • v)) ∧ w.first = f (ϑ p) ∧
        w.second = f' (ϑ p) := by
  intro w
  have hz : (0 : Profile →L[ℝ] ℝ) p + ϑ p = ϑ p := by rw [zero_apply, zero_add]
  -- The amplitudes depend on the value of the phase only.
  have h₀ := outerPhaseWaveAt_term (J := J) (ε := ε) (F := F) (L := 0) (e := ϑ p) (p := p) (f := f)
    (f' := f') (by rw [hz]; exact h) (by rw [hz]; exact hf) (by rw [hz]; exact hf')
  have hw (t r : ℝ) (v : Space) : w.phase t r v = ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v) :=
    outerPhaseWaveAt_phase J ε _ ϑ p t r v
  refine ⟨?_, ?_, fun v ↦ ?_, ?_, ?_⟩
  · simpa [OuterPhaseWave.phase] using hw 1 0 0
  · simpa [OuterPhaseWave.phase] using hw 0 1 0
  · simpa [OuterPhaseWave.phase] using hw 0 0 v
  · have h₁ := h₀.2.2.2.1
    change fderiv ℝ (outerPhaseExpandTerm J F) (p, (0 : Profile →L[ℝ] ℝ) p + ϑ p) (0, 1) = _ at h₁
    rw [hz] at h₁
    exact h₁
  · have h₁ := h₀.2.2.2.2
    change fderiv ℝ (fderiv ℝ (outerPhaseExpandTerm J F)) (p, (0 : Profile →L[ℝ] ℝ) p + ϑ p) (0, 1)
      (0, 1) = _ at h₁
    rw [hz] at h₁
    exact h₁

/-- The derivatives of a phase `L q + ψ(κ)`. -/
theorem outerPhaseExpand_curved_deriv {L : Profile →L[ℝ] ℝ} {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ p.2.1) :
    ContDiffAt ℝ 2 (fun q ↦ L q + ψ q.2.1) p ∧
      (∀ v, fderiv ℝ (fun q ↦ L q + ψ q.2.1) p v = L v + deriv ψ p.2.1 * v.2.1) ∧
        ∀ v v', outerPhaseSecond (fun q ↦ L q + ψ q.2.1) p v v' =
          deriv (deriv ψ) p.2.1 * v.2.1 * v'.2.1 := by
  let π : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hc : ContinuousAt (fun q : Profile ↦ q.2.1) p := by fun_prop
  have he : fderiv ℝ (fun q ↦ L q + ψ q.2.1) =ᶠ[𝓝 p] fun q ↦ L + deriv ψ q.2.1 • π := by
    filter_upwards [hc.eventually (hψ.eventually (by simp))] with q hq
    exact (L.hasFDerivAt.add
      ((hq.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q π.hasFDerivAt)).fderiv
  have hψ' : HasDerivAt (deriv ψ) (deriv (deriv ψ) p.2.1) p.2.1 := by
    have h : DifferentiableAt ℝ (fun x ↦ fderiv ℝ ψ x 1) p.2.1 :=
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    have he : deriv ψ = fun x ↦ fderiv ℝ ψ x 1 := funext fun x ↦ fderiv_apply_one_eq_deriv.symm
    rw [he]
    exact h.hasDerivAt
  refine ⟨L.contDiff.contDiffAt.add (ContDiffAt.comp p (f := fun q : Profile ↦ q.2.1) hψ
    contDiffAt_snd.fst), fun v ↦ ?_, fun v v' ↦ ?_⟩
  · rw [he.eq_of_nhds]
    rfl
  · have h := ((hψ'.comp_hasFDerivAt p π.hasFDerivAt).smul_const π).const_add L
    rw [outerPhaseSecond, he.fderiv_eq]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h.fderiv) v)) v'

end NLW
