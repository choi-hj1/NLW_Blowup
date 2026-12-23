module

public import NLW.Acoustic.OuterPhaseExpandTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terms of the leading primitive with an affine phase

Theorem 2 (Section 6.4). A term `Φ(q, ϑ(q))` of the leading primitive whose profile is a function
with bounded first two derivatives of `κ`, of the position `J y` and of the phase, and whose phase
is affine with a scaled linear part of bounded size, satisfies the bounds `OuterPhaseTermBound`. The
entries of its wave are read from the profile and from the linear part of the phase.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

section Affine

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The first two derivatives of the composition with an affine map. -/
theorem outerPhaseExpand_fderiv_affine {F : W → ℝ} (L : V →L[ℝ] W) (e : W) {x : V}
    (hF : ContDiffAt ℝ 2 F (L x + e)) :
    ContDiffAt ℝ 2 (fun q ↦ F (L q + e)) x ∧
      (∀ v, fderiv ℝ (fun q ↦ F (L q + e)) x v = fderiv ℝ F (L x + e) (L v)) ∧
        ∀ v w, fderiv ℝ (fderiv ℝ fun q ↦ F (L q + e)) x v w =
          fderiv ℝ (fderiv ℝ F) (L x + e) (L v) (L w) := by
  have hA (q : V) : HasFDerivAt (fun q ↦ L q + e) L q := L.hasFDerivAt.add_const e
  have he : fderiv ℝ (fun q ↦ F (L q + e)) =ᶠ[𝓝 x] fun q ↦ (fderiv ℝ F (L q + e)).comp L := by
    filter_upwards [(hA x).continuousAt.eventually (hF.eventually (by simp))] with q' hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q' (hA q')).fderiv
  refine ⟨hF.comp x (L.contDiff.contDiffAt.add contDiffAt_const), fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [he.eq_of_nhds]
    rfl
  · have h₁ : HasFDerivAt (fun q ↦ fderiv ℝ F (L q + e)) _ x :=
      (OuterPhaseExpandTwo.diff_fderiv hF).hasFDerivAt.comp x (hA x)
    have h₂ := h₁.clm_comp (hasFDerivAt_const L x)
    rw [he.fderiv_eq, h₂.fderiv]
    simp

end Affine

/-- The map `((a, κ, y), ϑ) ↦ (κ, J y, ϑ)`. -/
@[expose] def outerPhaseExpandRead (J : ℝ) : Profile × ℝ →L[ℝ] ℝ × Space × ℝ :=
  let P : Profile × ℝ →L[ℝ] Profile := ContinuousLinearMap.fst ℝ Profile ℝ
  ((ContinuousLinearMap.fst ℝ ℝ Space).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).comp P)).prod
    ((J • (ContinuousLinearMap.snd ℝ ℝ Space).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).comp
      P)).prod (ContinuousLinearMap.snd ℝ Profile ℝ))

theorem outerPhaseExpandRead_apply (J : ℝ) (x : Profile × ℝ) :
    outerPhaseExpandRead J x = (x.1.2.1, J • x.1.2.2, x.2) := rfl

/-- The profile of a term as a function of the profile variables and of the phase. -/
@[expose] def outerPhaseExpandTerm (J : ℝ) (F : ℝ × Space × ℝ → ℝ) (x : Profile × ℝ) : ℝ :=
  F (x.1.2.1, J • x.1.2.2, x.2)

section Term

variable {J ε K₁ K₂ e : ℝ} {F : ℝ × Space × ℝ → ℝ} {L : Profile →L[ℝ] ℝ} {p : Profile}

private theorem term_fderiv {z : ℝ} (hF : ContDiffAt ℝ 2 F (p.2.1, J • p.2.2, z)) :
    ContDiffAt ℝ 2 (outerPhaseExpandTerm J F) (p, z) ∧
      (∀ v, fderiv ℝ (outerPhaseExpandTerm J F) (p, z) v =
        fderiv ℝ F (p.2.1, J • p.2.2, z) (outerPhaseExpandRead J v)) ∧
        ∀ v w, fderiv ℝ (fderiv ℝ (outerPhaseExpandTerm J F)) (p, z) v w =
          fderiv ℝ (fderiv ℝ F) (p.2.1, J • p.2.2, z) (outerPhaseExpandRead J v)
            (outerPhaseExpandRead J w) := by
  have h₀ : outerPhaseExpandRead J (p, z) + 0 = (p.2.1, J • p.2.2, z) := add_zero _
  have h := outerPhaseExpand_fderiv_affine (F := F) (outerPhaseExpandRead J) 0 (x := (p, z))
    (by rw [h₀]; exact hF)
  rw [h₀] at h
  have h₁ : (fun q ↦ F (outerPhaseExpandRead J q + 0)) = outerPhaseExpandTerm J F :=
    funext fun q ↦ congrArg F (add_zero _)
  rwa [h₁] at h

private theorem read_norm_le (hJ : J ≠ 0) (t r : ℝ) (v : Space) :
    ‖outerPhaseExpandRead J ((t, r, J⁻¹ • v), 0)‖ ≤ |t| + |r| + ‖v‖ := by
  rw [outerPhaseExpandRead_apply]
  change ‖(r, J • J⁻¹ • v, (0 : ℝ))‖ ≤ _
  rw [smul_smul, mul_inv_cancel₀ hJ, one_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Real.norm_eq_abs]
    linarith only [abs_nonneg t, norm_nonneg v]
  · linarith only [abs_nonneg t, abs_nonneg r]
  · rw [norm_zero]
    positivity

private theorem read_angle_norm (J : ℝ) : ‖outerPhaseExpandRead J (0, 1)‖ ≤ 1 := by
  rw [outerPhaseExpandRead_apply]
  change ‖((0 : ℝ), J • (0 : Space), (1 : ℝ))‖ ≤ 1
  rw [smul_zero]
  refine max_le ?_ (max_le ?_ ?_) <;> simp

/-- The bounds of a term with an affine phase. -/
theorem outerPhaseTermBound_of_two (hJ : 1 ≤ J)
    (h : OuterPhaseExpandTwo K₁ F (p.2.1, J • p.2.2, L p + e))
    (hL : ∀ (t r : ℝ) (v : Space), |ε * L (t, r, J⁻¹ • v)| ≤ K₂ * (|t| + |r| + ‖v‖)) :
    OuterPhaseTermBound J ε (max K₁ K₂) (outerPhaseExpandTerm J F) (fun q ↦ L q + e) p := by
  have hJ₀ : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hK : 0 ≤ K₁ := h.nonneg
  obtain ⟨h₁, h₂, h₃⟩ := term_fderiv h.regular
  have hphase : fderiv ℝ (fun q ↦ L q + e) = fun _ ↦ L :=
    funext fun q ↦ (L.hasFDerivAt.add_const e).fderiv
  have hN (t r : ℝ) (v : Space) : 0 ≤ |t| + |r| + ‖v‖ := by positivity
  have hmax {x : ℝ} (hx : 0 ≤ x) : K₁ * x ≤ max K₁ K₂ * x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  refine ⟨h₁, L.contDiff.contDiffAt.add contDiffAt_const, ?_, fun t r v ↦ ?_, fun t r v ↦ ?_,
    fun t r t' r' v v' ↦ ?_, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [h₂]
    have h₄ := (h.first _).trans (mul_le_mul_of_nonneg_left (read_angle_norm J) hK)
    rw [mul_one] at h₄
    exact h₄.trans (le_max_left _ _)
  · rw [h₂]
    exact ((h.first _).trans (mul_le_mul_of_nonneg_left (read_norm_le hJ₀ t r v) hK)).trans
      (hmax (hN t r v))
  · rw [h₃]
    refine (h.second _ _).trans ?_
    calc _ ≤ K₁ * (|t| + |r| + ‖v‖) * 1 := by
          gcongr
          · exact read_norm_le hJ₀ t r v
          · exact read_angle_norm J
      _ ≤ _ := by
        rw [mul_one]
        exact hmax (hN t r v)
  · rw [h₃]
    refine (h.second _ _).trans ?_
    calc _ ≤ K₁ * (|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖) := by
          gcongr
          · exact read_norm_le hJ₀ t r v
          · exact read_norm_le hJ₀ t' r' v'
      _ = K₁ * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖)) := by ring
      _ ≤ _ := hmax (mul_nonneg (hN t r v) (hN t' r' v'))
  · rw [hphase]
    exact (hL t r v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hN t r v))
  · have h₄ : outerPhaseSecond (fun q ↦ L q + e) p (t, r, J⁻¹ • v) (t', r', J⁻¹ • v') = 0 := by
      rw [outerPhaseSecond, hphase, fderiv_fun_const]
      rfl
    rw [h₄, mul_zero, abs_zero]
    exact mul_nonneg (hK.trans (le_max_left _ _)) (mul_nonneg (hN t r v) (hN t' r' v'))

/-- The entries of the wave of a term with an affine phase: the derivatives of the phase are those of
its linear part, and the amplitudes are the derivatives of the profile in the phase. -/
theorem outerPhaseWaveAt_term {f f' : ℝ → ℝ} (h : ContDiffAt ℝ 2 F (p.2.1, J • p.2.2, L p + e))
    (hf : ∀ᶠ z in 𝓝 (L p + e), HasDerivAt (fun z ↦ F (p.2.1, J • p.2.2, z)) (f z) z)
    (hf' : HasDerivAt f (f' (L p + e)) (L p + e)) :
    let w := outerPhaseWaveAt J ε (outerPhaseExpandTerm J F) (fun q ↦ L q + e) p
    w.slope = ε * L (1, 0, 0) ∧ w.radial = ε * L (0, 1, 0) ∧
      (∀ v : Space, ⟪w.space, v⟫_ℝ = ε * L (0, 0, J⁻¹ • v)) ∧ w.first = f (L p + e) ∧
        w.second = f' (L p + e) := by
  intro w
  set z := L p + e with hz
  have hphase : fderiv ℝ (fun q ↦ L q + e) = fun _ ↦ L :=
    funext fun q ↦ (L.hasFDerivAt.add_const e).fderiv
  have hw (t r : ℝ) (v : Space) : w.phase t r v = ε * L (t, r, J⁻¹ • v) := by
    rw [outerPhaseWaveAt_phase, hphase]
  obtain ⟨-, h₂, h₃⟩ := term_fderiv h
  have hread : outerPhaseExpandRead J (0, 1) = (0, 0, 1) := by
    rw [outerPhaseExpandRead_apply]
    exact Prod.ext rfl (Prod.ext (smul_zero J) rfl)
  have hline (z' : ℝ) : HasDerivAt (fun z ↦ ((p.2.1, J • p.2.2, z) : ℝ × Space × ℝ)) (0, 0, 1) z' :=
    (hasDerivAt_const z' _).prodMk ((hasDerivAt_const z' _).prodMk (hasDerivAt_id' z'))
  have hcont : ContinuousAt (fun z ↦ ((p.2.1, J • p.2.2, z) : ℝ × Space × ℝ)) z :=
    (hline z).continuousAt
  have h₄ : ∀ᶠ z' in 𝓝 z, fderiv ℝ F (p.2.1, J • p.2.2, z') (0, 0, 1) = f z' := by
    filter_upwards [hcont.eventually (h.eventually (by simp)), hf] with z' h₅ h₆
    exact ((h₅.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z' (hline z')).unique h₆
  refine ⟨?_, ?_, fun v ↦ ?_, ?_, ?_⟩
  · have h₅ := hw 1 0 0
    simpa [OuterPhaseWave.phase] using h₅
  · have h₅ := hw 0 1 0
    simpa [OuterPhaseWave.phase] using h₅
  · have h₅ := hw 0 0 v
    simpa [OuterPhaseWave.phase] using h₅
  · change fderiv ℝ (outerPhaseExpandTerm J F) (p, z) (0, 1) = _
    rw [h₂, hread]
    exact h₄.self_of_nhds
  · change fderiv ℝ (fderiv ℝ (outerPhaseExpandTerm J F)) (p, z) (0, 1) (0, 1) = _
    rw [h₃, hread]
    let e₃ : ℝ × Space × ℝ := (0, 0, 1)
    have h₅ : HasFDerivAt (fun x ↦ fderiv ℝ F x e₃) ((ContinuousLinearMap.apply ℝ ℝ e₃).comp
        (fderiv ℝ (fderiv ℝ F) (p.2.1, J • p.2.2, z))) (p.2.1, J • p.2.2, z) :=
      (ContinuousLinearMap.apply ℝ ℝ e₃).hasFDerivAt.comp _
        (OuterPhaseExpandTwo.diff_fderiv h).hasFDerivAt
    have h₆ : HasDerivAt (fun z' ↦ fderiv ℝ F (p.2.1, J • p.2.2, z') e₃)
        (((ContinuousLinearMap.apply ℝ ℝ e₃).comp (fderiv ℝ (fderiv ℝ F) (p.2.1, J • p.2.2, z))) e₃)
          z :=
      HasFDerivAt.comp_hasDerivAt (l := fun x ↦ fderiv ℝ F x e₃) z h₅ (hline z)
    exact h₆.unique (hf'.congr_of_eventuallyEq h₄)

end Term

end NLW
