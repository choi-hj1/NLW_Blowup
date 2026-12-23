module

public import NLW.Acoustic.OuterExactFootWords
public import NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the scaled two-jet

Section 6.2, for (6.9). Preparations for the bound of the words of the scaled two-jet in
`NLW.Acoustic.OuterExactJetBound`: the words of the coefficients of the first derivatives in a cap,
with constants independent of the radius `J ≥ 1`, and the smoothness of the coefficients.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The words of a constant. -/
private theorem abs_word_const_le (J c : ℝ) (w : List MixedLetter) (e : ℝ × E) :
    ‖dampingAmbientWord J (fun _ : ℝ × E ↦ c) w e‖ ≤ |c| := by
  have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : ℝ × E ↦ c) w = (fun _ ↦ c) ∨
      dampingAmbientWord J (fun _ : ℝ × E ↦ c) w = fun _ ↦ 0 := by
    induction w with
    | nil => exact Or.inl rfl
    | cons j w ih =>
      refine Or.inr ?_
      rcases ih with ih | ih <;>
      · funext z
        simp only [dampingAmbientWord, ih]
        simp
  rcases h w with h | h
  · rw [h, Real.norm_eq_abs]
  · rw [h, norm_zero]
    exact abs_nonneg c

section Coeff

variable {p : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}

private theorem contDiff_rotationVector (l : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space ↦ acousticOuterRotationVector y l) := contDiff_rotation l

private theorem contDiff_jetCoeff_inr (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (Ω : Angles) (i : Fin 4) (l : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space ↦ outerExactJetCoeff Ω p i (some (.inr l)) (ρ y)) := by
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun m ↦ ?_) i) i
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun y ↦ ⟪acousticOuterRotationVector (ρ y : Space) l,
      acousticCapFrame p (ρ y : Space) m⟫_ℝ)
    exact ((contDiff_rotationVector l).comp hρ).inner ℝ
      ((contDiffOn_acousticCapFrame p r m).comp_contDiff hρ hcap)

/-- The words of the coefficients of the first derivatives. -/
private theorem exists_jetCoeff_word (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J : ℝ}, 1 ≤ J → ∀ (Ω : Angles) (i : Fin 4) (j : MixedLetter) (t : ℝ) (θ : Angles)
      (y : UnitSphere) (w : List MixedLetter), w.length ≤ n →
        ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactJetCoeff Ω p i j (ρ z.2.2)) w
          (t, (θ, (y : Space)))‖ ≤ K * (1 + ‖Ω‖) := by
  choose K hK h using fun a : Fin 4 × Fin 3 ↦
    exists_coeff_bound (contDiff_jetCoeff_inr hρ hcap (0 : Angles) a.1 a.2) n
  refine ⟨1 + ∑ a, K a, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hK a), ?_⟩
  intro J hJ Ω i j t θ y w hw
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg _
  have hS : 0 ≤ ∑ a, K a := Finset.sum_nonneg fun a _ ↦ hK a
  have hone : 1 + ‖Ω‖ ≤ (1 + ∑ a, K a) * (1 + ‖Ω‖) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hS)
  have hc (c : ℝ) (hc : |c| ≤ 1 + ‖Ω‖) :
      ‖dampingAmbientWord J (fun _ : ℝ × E ↦ c) w (t, (θ, (y : Space)))‖ ≤ (1 + ∑ a, K a) * (1 + ‖Ω‖) :=
    (abs_word_const_le J c w _).trans (hc.trans hone)
  rcases j with _ | k | l
  · refine hc (if i = 0 then 1 else 0) ?_
    split_ifs
    · rw [abs_one]
      linarith only [hΩ]
    · rw [abs_zero]
      positivity
  · refine hc (if i = 1 then (if k = 0 then Ω.1 else Ω.2) else 0) ?_
    have h₁ : |Ω.1| ≤ ‖Ω‖ := norm_fst_le Ω
    have h₂ : |Ω.2| ≤ ‖Ω‖ := norm_snd_le Ω
    split_ifs
    · linarith only [h₁]
    · linarith only [h₂]
    · rw [abs_zero]
      positivity
  · refine (h (i, l) hJ t θ y w hw).trans ?_
    have h₁ : K (i, l) ≤ ∑ a, K a := Finset.single_le_sum (fun a _ ↦ hK a) (Finset.mem_univ _)
    nlinarith only [h₁, hS, hΩ, mul_nonneg hS hΩ]

private theorem contDiff_jetCoeff (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (Ω : Angles) (i : Fin 4) (j : MixedLetter) :
    ContDiff ℝ ∞ (fun z : ℝ × E ↦ outerExactJetCoeff Ω p i j (ρ z.2.2)) := by
  rcases j with _ | k | l
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_jetCoeff_inr hρ hcap Ω i l).comp contDiff_snd.snd

private theorem contDiff_jetBracket (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (l l' m : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space ↦ outerExactJetBracket l l' m (ρ y)) :=
  ((contDiff_rotationVector l).comp hρ).inner ℝ
    ((contDiff_rotationVector l').comp ((contDiff_rotationVector m).comp hρ))

private theorem exists_jetBracket_word (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J : ℝ}, 1 ≤ J → ∀ (l l' m : Fin 3) (t : ℝ) (θ : Angles)
      (y : UnitSphere) (w : List MixedLetter), w.length ≤ n →
        ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactJetBracket l l' m (ρ z.2.2)) w
          (t, (θ, (y : Space)))‖ ≤ K := by
  choose K hK h using fun a : Fin 3 × Fin 3 × Fin 3 ↦
    exists_coeff_bound (contDiff_jetBracket hρ a.1 a.2.1 a.2.2) n
  refine ⟨1 + ∑ a, K a, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hK a), ?_⟩
  intro J hJ l l' m t θ y w hw
  refine (h (l, l', m) hJ t θ y w hw).trans ?_
  have h₁ : K (l, l', m) ≤ ∑ a, K a := Finset.single_le_sum (fun a _ ↦ hK a) (Finset.mem_univ _)
  linarith only [h₁]

end Coeff

end NLW
