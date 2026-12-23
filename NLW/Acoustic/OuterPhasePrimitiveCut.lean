module

public import NLW.Acoustic.OuterPhaseExpandCurved
public import NLW.Acoustic.OuterPhaseSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Waves with a cutoff in the position

Theorem 2: the functions `Z^in` and `Z^out` are formed with the phases inserted and with the cutoffs
of the waves. A cutoff with values in `[-1, 1]` which does not depend on the phase multiplies the
two amplitudes of a wave and leaves its frequencies unchanged, so that the sizes of the waves are
kept.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {J ε c Λ M δ : ℝ} {F : ℝ × Space × ℝ → ℝ} {χ : Space → ℝ} {ϑ : Profile → ℝ} {p : Profile}

/-- The amplitudes of a term as derivatives of its profile in the phase. -/
theorem outerPhaseWaveAt_amplitudes (h : ContDiffAt ℝ 2 F (p.2.1, J • p.2.2, ϑ p)) :
    (outerPhaseWaveAt J ε (outerPhaseExpandTerm J F) ϑ p).first =
        deriv (fun z ↦ F (p.2.1, J • p.2.2, z)) (ϑ p) ∧
      (outerPhaseWaveAt J ε (outerPhaseExpandTerm J F) ϑ p).second =
        deriv (deriv (fun z ↦ F (p.2.1, J • p.2.2, z))) (ϑ p) := by
  set g : ℝ → ℝ := fun z ↦ F (p.2.1, J • p.2.2, z) with hg
  have hline : ContDiffAt ℝ 2 (fun z : ℝ ↦ ((p.2.1, J • p.2.2, z) : ℝ × Space × ℝ)) (ϑ p) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hg₂ : ContDiffAt ℝ 2 g (ϑ p) := ContDiffAt.comp (ϑ p) (g := F) h hline
  have h₁ : ∀ᶠ z in 𝓝 (ϑ p), HasDerivAt g (deriv g z) z :=
    (hg₂.eventually (by simp)).mono fun z hz ↦ (hz.differentiableAt (by simp)).hasDerivAt
  have h₂ : DifferentiableAt ℝ (deriv g) (ϑ p) := by
    have h₃ : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x 1) (ϑ p) :=
      ((hg₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    have he : deriv g = fun x ↦ fderiv ℝ g x 1 := funext fun x ↦ fderiv_apply_one_eq_deriv.symm
    rwa [he]
  obtain ⟨-, -, -, h₄, h₅⟩ := outerPhaseWaveAt_phase_entries (J := J) (ε := ε) (f := deriv g)
    (f' := deriv (deriv g)) h h₁ h₂.hasDerivAt
  exact ⟨h₄, h₅⟩

/-- A cutoff in the position multiplies the amplitudes. -/
theorem outerPhaseWaveAt_cut (hF : ContDiffAt ℝ 2 F (p.2.1, J • p.2.2, ϑ p))
    (hχ : ContDiffAt ℝ 2 χ (J • p.2.2)) :
    let w := outerPhaseWaveAt J ε (outerPhaseExpandTerm J F) ϑ p
    let w' := outerPhaseWaveAt J ε (outerPhaseExpandTerm J fun x ↦ χ x.2.1 * F x) ϑ p
    w'.slope = w.slope ∧ w'.radial = w.radial ∧ w'.space = w.space ∧
      w'.first = χ (J • p.2.2) * w.first ∧ w'.second = χ (J • p.2.2) * w.second := by
  intro w w'
  have h₁ : ContDiffAt ℝ 2 (fun x : ℝ × Space × ℝ ↦ χ x.2.1 * F x) (p.2.1, J • p.2.2, ϑ p) :=
    (ContDiffAt.comp (p.2.1, J • p.2.2, ϑ p) (f := fun x : ℝ × Space × ℝ ↦ x.2.1) hχ
      contDiffAt_snd.fst).mul hF
  obtain ⟨a₁, a₂⟩ := outerPhaseWaveAt_amplitudes (J := J) (ε := ε) hF
  obtain ⟨b₁, b₂⟩ := outerPhaseWaveAt_amplitudes (J := J) (ε := ε) h₁
  have h₂ : deriv (fun z ↦ χ (J • p.2.2) * F (p.2.1, J • p.2.2, z)) =
      fun z ↦ χ (J • p.2.2) * deriv (fun z ↦ F (p.2.1, J • p.2.2, z)) z :=
    funext fun z ↦ deriv_const_mul_field _
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · refine b₁.trans ?_
    change deriv (fun z ↦ χ (J • p.2.2) * F (p.2.1, J • p.2.2, z)) (ϑ p) = _
    rw [h₂]
    exact congrArg (χ (J • p.2.2) * ·) a₁.symm
  · refine b₂.trans ?_
    change deriv (deriv (fun z ↦ χ (J • p.2.2) * F (p.2.1, J • p.2.2, z))) (ϑ p) = _
    rw [h₂, deriv_const_mul_field]
    exact congrArg (χ (J • p.2.2) * ·) a₂.symm

/-- The sizes of waves whose amplitudes are multiplied by numbers in `[-1, 1]`. -/
theorem OuterPhaseWaveSize.of_cut {ι : Type*} {s : Finset ι} {w w' : ι → OuterPhaseWave} {a : ι → ℝ}
    (h : OuterPhaseWaveSize c Λ M δ s w) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hw : ∀ i ∈ s, (w' i).slope = (w i).slope ∧ (w' i).radial = (w i).radial ∧
      (w' i).space = (w i).space ∧ (w' i).first = a i * (w i).first ∧
        (w' i).second = a i * (w i).second) : OuterPhaseWaveSize c Λ M δ s w' := by
  have hmax (i : ι) (hi : i ∈ s) : max |(w' i).first| |(w' i).second| ≤
      max |(w i).first| |(w i).second| := by
    obtain ⟨-, -, -, h₁, h₂⟩ := hw i hi
    rw [h₁, h₂, abs_mul, abs_mul]
    exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) (ha i hi))
      (mul_le_of_le_one_left (abs_nonneg _) (ha i hi))
  refine ⟨h.card, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ (hmax i hi).trans (h.amplitude i hi), fun i hi ↦ ?_⟩
  · rw [(hw i hi).1]
    exact h.slope i hi
  · rw [(hw i hi).2.1]
    exact h.radial i hi
  · rw [(hw i hi).2.2.1]
    exact h.space i hi
  · rw [(hw i hi).2.1]
    exact (mul_le_mul_of_nonneg_left (hmax i hi) (abs_nonneg _)).trans (h.velocity i hi)

end NLW
