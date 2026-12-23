module

public import NLW.Acoustic.OuterSlowGraphEntries
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The factors of the connection of a nearly simple graph

Section 6.3, for the proof of (6.9). For a graph `κ = height (s, θ, y)` whose difference to `κ = 1 +
ε² c₀ - s` has words at most `a` at a point, the factors of the connection are of two kinds, read at
the retraction of a cap: the reciprocal speed and the tangential columns are at most `K / ε`, and
the shear, the derivatives of the speed and of the shear and the brackets of the rotations are at
most `K (a + 1 / (ε J))`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The words through order `M` of the factors of the geometry of the graph `κ = height`, read at
the retraction `ρ`: bounds `P` of the large ones and `η` of the small ones. -/
structure OuterSlowGraphWords (ε J : ℝ) (Ω : Angles) (M : ℕ) (P η : ℝ) (height : Phys → ℝ)
    (pole : UnitSphere) (ρ : Space → UnitSphere) (e : ℝ × E) : Prop where
  one_le : 1 ≤ P
  le_one : η ≤ 1
  speed_inv : OuterSlowWordLe J M e P (fun z ↦
    (acousticPhysicalHeightSpeed .outgoing ε height (outerSlowRetract ρ z))⁻¹)
  speed_sub : OuterSlowWordLe J M e η (fun z ↦
    acousticPhysicalHeightSpeed .outgoing ε height (outerSlowRetract ρ z) - 1)
  shear : ∀ k, OuterSlowWordLe J M e η (fun z ↦
    acousticPhysicalSectionGradient J Ω height (outerSlowRetract ρ z) k)
  speed_deriv : ∀ a, OuterSlowWordLe J M e η (fun z ↦
    fderiv ℝ (acousticPhysicalHeightSpeed .outgoing ε height) (outerSlowRetract ρ z)
      (acousticPhysicalSectionGenerators J Ω (ρ z.2.2 : Space) a))
  shear_deriv : ∀ a k, OuterSlowWordLe J M e η (fun z ↦
    fderiv ℝ (fun v ↦ acousticPhysicalSectionGradient J Ω height v k) (outerSlowRetract ρ z)
      (acousticPhysicalSectionGenerators J Ω (ρ z.2.2 : Space) a))
  weight_deriv : ∀ a, OuterSlowWordLe J M e (P * η) (fun z ↦
    fderiv ℝ (fun x ↦ FiniteGraphNormalization.b .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε height x)) (outerSlowRetract ρ z)
        (acousticPhysicalSectionGenerators J Ω (ρ z.2.2 : Space) a))
  tangent : ∀ j k, OuterSlowWordLe J M e P (fun z ↦ ε⁻¹ * outerSlowTangent k (ρ z.2.2 : Space)
    (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j))
  bracket : ∀ a k j, OuterSlowWordLe J M e η (fun z ↦ ε⁻¹ * (J⁻¹ *
    outerSlowBracket a k (ρ z.2.2 : Space) (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j).2))
  direction : OuterSlowWordLe J M e P (fun z ↦ (ρ z.2.2 : Space))

private theorem card_letter : (Fintype.card MixedLetter : ℝ) = 6 := by
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- The first derivatives of the shear along the section vectors. -/
private theorem shear_fderiv {ε J c₀ : ℝ} {Ω : Angles} {height : Phys → ℝ} (hh : ContDiff ℝ ∞ height)
    (x : Phys) (a : Fin 5) (k : Fin 4) :
    fderiv ℝ (fun v ↦ acousticPhysicalSectionGradient J Ω height v k) x
        (acousticPhysicalSectionGenerators J Ω x.2.2 a) =
      ∑ i : MixedLetter, -(outerSlowGen Ω k.succ i) * ∑ j : MixedLetter, outerSlowGen Ω a j *
        dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, i] x := by
  have hδ := contDiff_outerSlowDefect ε c₀ hh
  have h (i : MixedLetter) := (((contDiff_outerExactWord (J := J) hδ [i]).differentiable (by simp)
    x).hasFDerivAt).const_mul (-(outerSlowGen Ω k.succ i))
  have h₁ := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i).fderiv
  have h₂ : (fun v ↦ acousticPhysicalSectionGradient J Ω height v k) = fun v ↦ ∑ i : MixedLetter,
      -(outerSlowGen Ω k.succ i) * dampingAmbientWord J (outerSlowDefect ε c₀ height) [i] v :=
    funext fun v ↦ outerSlow_shear_eq hh v k
  rw [h₂, h₁, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change -(outerSlowGen Ω k.succ i) * fderiv ℝ (dampingAmbientWord J (outerSlowDefect ε c₀ height) [i]) x _ = _
  rw [outerSlow_fderiv_generator]
  rfl

/-- The first derivatives of the speed along the section vectors. -/
private theorem speed_fderiv {ε J c₀ : ℝ} {Ω : Angles} {height : Phys → ℝ} (hh : ContDiff ℝ ∞ height)
    (x : Phys) (a : Fin 5) :
    fderiv ℝ (acousticPhysicalHeightSpeed .outgoing ε height) x
        (acousticPhysicalSectionGenerators J Ω x.2.2 a) =
      ∑ j : MixedLetter, outerSlowGen Ω a j *
        dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, none] x := by
  have hδ := contDiff_outerSlowDefect ε c₀ hh
  have h := (((contDiff_outerExactWord (J := J) hδ [none]).differentiable (by simp)
    x).hasFDerivAt.const_add (1 : ℝ)).fderiv
  have h₂ : acousticPhysicalHeightSpeed .outgoing ε height =
      fun v ↦ 1 + dampingAmbientWord J (outerSlowDefect ε c₀ height) [none] v :=
    funext fun v ↦ outerSlow_speed_eq hh v
  rw [h₂, h, outerSlow_fderiv_generator]
  rfl

/-- The factors of the geometry of a graph at a point where the words through order `M + 2` of the
difference to the simple graph are at most `a`, for `0 < ε ≤ 1`, `J ≥ 1` and
`K (a + 1 / (ε J)) ≤ 1`. The constant `K` depends on the retraction, on `M` and on `Ω` only. -/
theorem exists_outerSlow_graphWords {pole : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {ε J c₀ a : ℝ} {height : Phys → ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ J →
      K * (a + J⁻¹ * ε⁻¹) ≤ 1 → ContDiff ℝ ∞ height →
      (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      (∀ w : List MixedLetter, w.length ≤ M + 2 →
        |dampingAmbientWord J (outerSlowDefect ε c₀ height) w (t, (θ, (ρ (y : Space) : Space)))| ≤ a) →
      OuterSlowGraphWords ε J Ω M (K * ε⁻¹) (K * (a + J⁻¹ * ε⁻¹)) height pole ρ (t, (θ, (y : Space))) := by
  obtain ⟨K₁, hK₁, hcoeff⟩ := exists_outerSlow_graph_coeff hρ hcap M
  obtain ⟨K₂, hK₂, hdef⟩ := exists_outerSlowWordLe_defect hρ M
  obtain ⟨K₃, hK₃, hinv⟩ := exists_outerSlowWordLe_inv M
  let O := 1 + ‖Ω‖
  have hO : 1 ≤ O := le_add_of_nonneg_right (norm_nonneg _)
  have hO₀ : 0 ≤ O := zero_le_one.trans hO
  have hK₂₀ : 0 ≤ K₂ := zero_le_one.trans hK₂
  let Q := 36 * O ^ 2 * K₂
  have hQ₀ : 0 ≤ Q := by positivity
  have hO2 : 1 ≤ O ^ 2 := one_le_pow₀ hO
  have hQK : 36 * K₂ ≤ Q := by
    have := mul_le_mul_of_nonneg_right hO2 hK₂₀
    simp only [Q]
    linarith only [this]
  have hQO : 6 * (O * K₂) ≤ Q := by
    have h₁ : O ≤ O ^ 2 := le_self_pow₀ hO two_ne_zero
    have h₂ := mul_le_mul_of_nonneg_right h₁ hK₂₀
    have h₃ : 0 ≤ O ^ 2 * K₂ := by positivity
    simp only [Q]
    linarith only [h₂, h₃]
  let K := K₁ + Q + K₃
  have hKK₁ : K₁ ≤ K := by simp only [K]; linarith only [hQ₀, hK₃]
  have hKQ : Q ≤ K := by simp only [K]; linarith only [hK₁, hK₃]
  have hKK₃ : K₃ ≤ K := by simp only [K]; linarith only [hQ₀, hK₁]
  have hK : 1 ≤ K := hK₁.trans hKK₁
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨K, hK, ?_⟩
  intro ε J c₀ a height hε hε₁ hJ hsmall hh hrate t θ y ha
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha [] (Nat.zero_le _))
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hi₀ : 0 ≤ ε⁻¹ := zero_le_one.trans hi
  have hji : 0 ≤ J⁻¹ * ε⁻¹ := mul_nonneg (inv_nonneg.mpr hJ₀.le) hi₀
  set η := K * (a + J⁻¹ * ε⁻¹) with hη
  have hη₀ : 0 ≤ η := by positivity
  have hQa : Q * a ≤ η := mul_le_mul hKQ (le_add_of_nonneg_right hji) ha₀ hK₀
  have hP : 1 ≤ K * ε⁻¹ := one_le_mul_of_one_le_of_one_le hK hi
  have hKP : K ≤ K * ε⁻¹ := le_mul_of_one_le_right hK₀ hi
  have hδ := contDiff_outerSlowDefect ε c₀ hh
  have hD := hdef hJ hδ t θ y ha
  obtain ⟨c₁, c₂, c₃⟩ := hcoeff hJ t θ y
  have hgen (b : Fin 5) (j v : MixedLetter) : OuterSlowWordLe J M (t, (θ, (y : Space))) (O * (K₂ * a))
      (fun z ↦ outerSlowGen Ω b j *
        dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, v] (outerSlowRetract ρ z)) :=
    ((hD [j, v] le_rfl).const_mul _).mono (mul_le_mul_of_nonneg_right (abs_outerSlowGen_le Ω b j)
      (by positivity))
  have hsum (b : Fin 5) (v : MixedLetter) : OuterSlowWordLe J M (t, (θ, (y : Space))) (6 * (O * (K₂ * a)))
      (fun z ↦ ∑ j : MixedLetter, outerSlowGen Ω b j *
        dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, v] (outerSlowRetract ρ z)) :=
    (OuterSlowWordLe.sum fun j ↦ hgen b j v).mono (by rw [card_letter])
  have h6 : 6 * (O * (K₂ * a)) ≤ η := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hQO ha₀).trans hQa)
    ring
  have hspeed : OuterSlowWordLe J M (t, (θ, (y : Space))) (K₂ * a) (fun z ↦
      acousticPhysicalHeightSpeed .outgoing ε height (outerSlowRetract ρ z) - 1) :=
    (hD [none] (by simp)).congr fun z ↦ by
      rw [outerSlow_speed_eq (J := J) (c₀ := c₀) hh, add_sub_cancel_left]
  have h36 : 36 * (K₂ * a) ≤ η := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hQK ha₀).trans hQa)
    ring
  have hKa₀ : 0 ≤ K₂ * a := by positivity
  refine
    { one_le := hP
      le_one := hsmall
      speed_inv := ?_
      speed_sub := hspeed.mono (by linarith only [h36, hKa₀])
      shear := fun k ↦ ?_
      speed_deriv := fun b ↦ ((hsum b none).mono h6).congr fun z ↦ speed_fderiv hh _ b
      shear_deriv := fun b k ↦ ?_
      weight_deriv := fun b ↦ ?_
      tangent := fun j k ↦ ?_
      bracket := fun b k j ↦ ?_
      direction := c₃.mono (hKK₁.trans hKP) }
  · refine (hinv (a := K₂ * a) (by linarith only [h36, hsmall]) (fun z ↦ ?_) hspeed).mono
      (hKK₃.trans hKP)
    exact neg_ne_zero.mpr (hrate _)
  · have h (j : MixedLetter) : OuterSlowWordLe J M (t, (θ, (y : Space))) (O * (K₂ * a))
        (fun z ↦ -(outerSlowGen Ω k.succ j) *
          dampingAmbientWord J (outerSlowDefect ε c₀ height) [j] (outerSlowRetract ρ z)) :=
      ((hD [j] (by simp)).const_mul _).mono (mul_le_mul_of_nonneg_right
        ((abs_neg _).le.trans (abs_outerSlowGen_le Ω k.succ j)) (by positivity))
    exact ((OuterSlowWordLe.sum h).mono (by rw [card_letter]; exact h6)).congr fun z ↦
      outerSlow_shear_eq hh _ k
  · have h (i : MixedLetter) : OuterSlowWordLe J M (t, (θ, (y : Space))) (O * (6 * (O * (K₂ * a))))
        (fun z ↦ -(outerSlowGen Ω k.succ i) * ∑ j : MixedLetter, outerSlowGen Ω b j *
          dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, i] (outerSlowRetract ρ z)) :=
      ((hsum b i).const_mul _).mono (mul_le_mul_of_nonneg_right
        ((abs_neg _).le.trans (abs_outerSlowGen_le Ω k.succ i)) (by positivity))
    refine ((OuterSlowWordLe.sum h).mono ?_).congr fun z ↦ shear_fderiv hh _ b k
    rw [card_letter]
    refine le_trans (le_of_eq ?_) hQa
    simp only [Q]
    ring
  · have h (j : MixedLetter) : OuterSlowWordLe J M (t, (θ, (y : Space))) (ε⁻¹ * (O * (K₂ * a)))
        (fun z ↦ (2 * ε)⁻¹ * (outerSlowGen Ω b j *
          dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, none] (outerSlowRetract ρ z))) := by
      refine ((hgen b j none).const_mul _).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ hε (by linarith only [hε])
    refine ((OuterSlowWordLe.sum h).mono ?_).congr fun z ↦
      outerSlow_weight_fderiv hh hε.ne' (outerSlowRetract ρ z) b
    rw [card_letter]
    calc _ = ε⁻¹ * (6 * (O * (K₂ * a))) := by ring
      _ ≤ ε⁻¹ * η := mul_le_mul_of_nonneg_left h6 hi₀
      _ ≤ K * ε⁻¹ * η := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hi₀ hK) hη₀
  · refine ((c₁ j k).const_mul ε⁻¹).mono ?_
    rw [abs_of_nonneg hi₀, mul_comm]
    exact mul_le_mul_of_nonneg_right hKK₁ hi₀
  · refine (((c₂ b k j).const_mul J⁻¹).const_mul ε⁻¹).mono ?_
    rw [abs_of_nonneg hi₀, abs_of_nonneg (inv_nonneg.mpr hJ₀.le)]
    calc _ = K₁ * (J⁻¹ * ε⁻¹) := by ring
      _ ≤ K * (a + J⁻¹ * ε⁻¹) := mul_le_mul hKK₁ (le_add_of_nonneg_left ha₀) hji hK₀

end NLW
