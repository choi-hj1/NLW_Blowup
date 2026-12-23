module

public import NLW.Acoustic.OuterPhaseAdd
public import NLW.Acoustic.OuterPhaseRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The description of a profile without waves from its rotation words

Theorem 2 (Section 6.4). The comparison estimates bound words in the time, in `κ` and in the three
rotations divided by `J`. Through second order they give the description `OuterPhaseLeading` without
waves. This is meant for the difference of the exact phase and a reference and for the slow
solution.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η g₁ g₂ κ : ℝ} {w : ι → OuterPhaseWave} {G : Profile → ℝ} {n : UnitSphere}

/-- A profile whose first and second derivatives in `a`, in `κ` and in the three rotations divided by
`J` are small, except for its first two derivatives in `κ`, which are `g₁` and `g₂` up to `η`. The first
derivatives in `a` and in the rotations are at most `ε η`. All hypotheses are at one point, and those
on rotations use the values on the sphere near this point. -/
theorem outerPhaseLeading_of_words (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (hr : |fderiv ℝ G (0, κ, (n : Space)) (0, 1, 0) - g₁| ≤ η)
    (ha : |fderiv ℝ G (0, κ, (n : Space)) (1, 0, 0)| ≤ ε * η)
    (hy : ∀ i : Fin 3, |scaledSphereWord J [(i, i + 1)] (fun z ↦ G (0, κ, (z : Space))) n| ≤
      ε * η / 3)
    (haa : |outerPhaseSecond G (0, κ, (n : Space)) (1, 0, 0) (1, 0, 0)| ≤ η)
    (har : |outerPhaseSecond G (0, κ, (n : Space)) (1, 0, 0) (0, 1, 0)| ≤ η)
    (hrr : |outerPhaseSecond G (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) - g₂| ≤ η)
    (hay : ∀ i : Fin 3, |scaledSphereWord J [(i, i + 1)]
      (fun z ↦ fderiv ℝ G (0, κ, (z : Space)) (1, 0, 0)) n| ≤ η / 3)
    (hry : ∀ i : Fin 3, |scaledSphereWord J [(i, i + 1)]
      (fun z ↦ fderiv ℝ G (0, κ, (z : Space)) (0, 1, 0)) n| ≤ η / 3)
    (hyy : ∀ i j : Fin 3, |scaledSphereWord J [(j, j + 1), (i, i + 1)]
      (fun z ↦ G (0, κ, (z : Space))) n| ≤ η / 9) :
    OuterPhaseLeading J ε η g₁ g₂ ∅ w G κ n := by
  set p : Profile := (0, κ, (n : Space)) with hp
  have hd := hG.differentiableAt (by norm_num)
  have hdir (e : Profile) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ G q e) p :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  have htan (e : Profile) {v : Space} (hv : ⟪(n : Space), v⟫_ℝ = 0)
      (h : ∀ i : Fin 3, |scaledSphereWord J [(i, i + 1)]
        (fun z ↦ fderiv ℝ G (0, κ, (z : Space)) e) n| ≤ η / 3) :
      |outerPhaseSecond G p (0, 0, J⁻¹ • v) e| ≤ η * ‖v‖ := by
    rw [← fderiv_outerPhase_first hG]
    exact (abs_fderiv_outerPhase_tangent_le (hdir e) h hv).trans_eq (by ring)
  refine ⟨hG, hr, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · have h₁ := abs_fderiv_outerPhase_tangent_le hd hy hv
    have h₂ : ((t, 0, J⁻¹ • v) : Profile) = t • ((1, 0, 0) : Profile) + (0, 0, J⁻¹ • v) := by simp
    rw [Finset.sum_empty, mul_zero, sub_zero, h₂, map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ |t| * (ε * η) + 3 * (ε * η / 3) * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg t)) h₁
      _ = _ := by ring
  · have h₁ := htan (1, 0, 0) hv hay
    have h₂ := htan (0, 1, 0) hv hry
    have hsym := outerPhaseSecond_symm hG (0, 1, 0) (1, 0, 0)
    have e₁ : ((t, r, J⁻¹ • v) : Profile) =
        t • ((1, 0, 0) : Profile) + r • ((0, 1, 0) : Profile) + (0, 0, J⁻¹ • v) := by simp
    have e₂ : ((t', r', 0) : Profile) = t' • ((1, 0, 0) : Profile) + r' • ((0, 1, 0) : Profile) := by
      simp
    set aa := outerPhaseSecond G p (1, 0, 0) (1, 0, 0)
    set ar := outerPhaseSecond G p (1, 0, 0) (0, 1, 0)
    set rr := outerPhaseSecond G p (0, 1, 0) (0, 1, 0)
    set va := outerPhaseSecond G p (0, 0, J⁻¹ • v) (1, 0, 0)
    set vr := outerPhaseSecond G p (0, 0, J⁻¹ • v) (0, 1, 0)
    have e₃ : outerPhaseSecond G p (t, r, J⁻¹ • v) (t', r', 0) =
        t * t' * aa + (t * r' + r * t') * ar + r * r' * rr + t' * va + r' * vr := by
      rw [e₁, e₂]
      simp only [outerPhaseSecond, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have hsym' : fderiv ℝ (fderiv ℝ G) p (0, 1, 0) (1, 0, 0) = ar := hsym
      rw [hsym']
      simp only [aa, ar, rr, va, vr, outerPhaseSecond]
      ring
    rw [Finset.sum_empty, add_zero, e₃]
    have h₃ : t * t' * aa + (t * r' + r * t') * ar + r * r' * rr + t' * va + r' * vr - g₂ * r * r' =
        t * t' * aa + (t * r' * ar + (r * t' * ar + (r * r' * (rr - g₂) + (t' * va + r' * vr)))) := by
      ring
    have b {x y z : ℝ} (h : |z| ≤ η) : |x * y * z| ≤ |x| * |y| * η := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have b' {x z : ℝ} (h : |z| ≤ η * ‖v‖) : |x * z| ≤ |x| * (η * ‖v‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg x)
    rw [h₃]
    calc _ ≤ |t| * |t'| * η + (|t| * |r'| * η + (|r| * |t'| * η + (|r| * |r'| * η +
          (|t'| * (η * ‖v‖) + |r'| * (η * ‖v‖))))) :=
          (abs_add_le _ _).trans (add_le_add (b haa) ((abs_add_le _ _).trans (add_le_add (b har)
            ((abs_add_le _ _).trans (add_le_add (b har) ((abs_add_le _ _).trans (add_le_add (b hrr)
              ((abs_add_le _ _).trans (add_le_add (b' h₁) (b' h₂))))))))))
      _ = _ := by ring
  · rw [Finset.sum_empty, sub_zero]
    exact (abs_inner_outerPhase_hessian_le hG hyy hY he).trans_eq (by ring)

end NLW
