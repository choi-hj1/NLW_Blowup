module

public import NLW.Acoustic.OuterSlowGraphConnection
public import NLW.Acoustic.OuterSlowWordLe
public import NLW.Acoustic.OuterSlowWeight
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterSlowShift
import all NLW.Acoustic.OuterSlowGraphConnection
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the geometry of a nearly simple graph

Section 6.3, for the proof of (6.9). The coefficients which depend on the direction only have
bounded words for `J ≥ 1`. If the words of the difference `δ` to the simple graph through order `M +
2` are at most `a` at a point of the sphere, the words through order `M` of the derivatives of `δ`
through order two are at most a constant times `a`, in the coordinates of a smooth retraction to the
sphere. The speed and the shear are estimated in `OuterSlowGraphWords`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

variable {pole : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}

private theorem contDiff_direction (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (j : Fin 4) :
    ContDiff ℝ ∞ (fun y : Space ↦ acousticCapPhysicalDirections pole (ρ y : Space) j) := by
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun m ↦ ?_) j) j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.prodMk ((contDiffOn_acousticCapFrame pole r m).comp_contDiff hρ hcap)

private theorem contDiff_tangent (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (j k : Fin 4) :
    ContDiff ℝ ∞ (fun y : Space ↦ outerSlowTangent k (ρ y : Space)
      (acousticCapPhysicalDirections pole (ρ y : Space) j)) := by
  have h := contDiff_direction hρ hcap j
  refine Fin.cases ?_ (fun l ↦ ?_) k
  · exact h.fst.snd
  · exact ((contDiff_rotation l).comp hρ).inner ℝ h.snd

private theorem contDiff_bracket (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (a : Fin 5) (k j : Fin 4) :
    ContDiff ℝ ∞ (fun y : Space ↦ outerSlowBracket a k (ρ y : Space)
      (acousticCapPhysicalDirections pole (ρ y : Space) j).2) := by
  have h := contDiff_direction hρ hcap j
  refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun m ↦ Fin.cases ?_ (fun l ↦ ?_) k) a) a
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact ((contDiff_rotation l).comp ((contDiff_rotation m).comp hρ)).inner ℝ h.snd

/-- The words of a smooth function of the direction are bounded for `J ≥ 1`. -/
theorem exists_outerSlowWordLe_coeff {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (M : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      OuterSlowWordLe J M (t, (θ, (y : Space))) K (fun z ↦ c z.2.2) := by
  obtain ⟨K, hK, h⟩ := exists_coeff_bound hc M
  exact ⟨K, hK, fun hJ t θ y ↦ ⟨hc.comp contDiff_snd.snd, fun w hw ↦ h hJ t θ y w hw⟩⟩

/-- The coefficients of the geometry which depend on the direction only: the tangential columns and
their brackets in the frame of the cap, and the direction itself. -/
theorem exists_outerSlow_graph_coeff (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (M : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {J : ℝ}, 1 ≤ J → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      (∀ j k, OuterSlowWordLe J M (t, (θ, (y : Space))) K (fun z ↦ outerSlowTangent k (ρ z.2.2 : Space)
        (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j))) ∧
      (∀ a k j, OuterSlowWordLe J M (t, (θ, (y : Space))) K (fun z ↦
        outerSlowBracket a k (ρ z.2.2 : Space)
          (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j).2)) ∧
      OuterSlowWordLe J M (t, (θ, (y : Space))) K (fun z ↦ (ρ z.2.2 : Space)) := by
  choose K₁ hK₁ h₁ using fun p : Fin 4 × Fin 4 ↦
    exists_outerSlowWordLe_coeff (contDiff_tangent hρ hcap p.1 p.2) M
  choose K₂ hK₂ h₂ using fun p : Fin 5 × Fin 4 × Fin 4 ↦
    exists_outerSlowWordLe_coeff (contDiff_bracket hρ hcap p.1 p.2.1 p.2.2) M
  choose K₃ hK₃ h₃ using fun i : Fin 3 ↦ exists_outerSlowWordLe_coeff
    (c := fun y ↦ (ρ y : Space) i) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hρ) M
  have s₁ : 0 ≤ ∑ p, K₁ p := Finset.sum_nonneg fun p _ ↦ hK₁ p
  have s₂ : 0 ≤ ∑ p, K₂ p := Finset.sum_nonneg fun p _ ↦ hK₂ p
  have s₃ : 0 ≤ ∑ i, K₃ i := Finset.sum_nonneg fun p _ ↦ hK₃ p
  refine ⟨1 + ∑ p, K₁ p + ∑ p, K₂ p + 3 * ∑ i, K₃ i, by linarith only [s₁, s₂, s₃], ?_⟩
  intro J hJ t θ y
  refine ⟨fun j k ↦ (h₁ (j, k) hJ t θ y).mono ?_, fun a k j ↦ (h₂ (a, k, j) hJ t θ y).mono ?_, ?_⟩
  · have := Finset.single_le_sum (f := K₁) (fun p _ ↦ hK₁ p) (Finset.mem_univ (j, k))
    linarith only [this, s₂, s₃]
  · have := Finset.single_le_sum (f := K₂) (fun p _ ↦ hK₂ p) (Finset.mem_univ (a, k, j))
    linarith only [this, s₁, s₃]
  · let T (i : Fin 3) : ℝ →L[ℝ] Space :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
    have hT (i : Fin 3) : ‖T i‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i).le
    have h (i : Fin 3) : OuterSlowWordLe J M (t, (θ, (y : Space))) (∑ i, K₃ i)
        (fun z ↦ T i ((ρ z.2.2 : Space) i)) := by
      refine ((h₃ i hJ t θ y).clm (T i)).mono ((mul_le_of_le_one_left (hK₃ i) (hT i)).trans ?_)
      exact Finset.single_le_sum (f := K₃) (fun p _ ↦ hK₃ p) (Finset.mem_univ i)
    refine ((OuterSlowWordLe.sum h).mono ?_).congr fun z ↦ ?_
    · rw [Fintype.card_fin]
      push_cast
      linarith only [s₁, s₂]
    · exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ρ z.2.2 : Space)).symm

/-- The words of the derivatives of `δ`, read at the retraction. -/
theorem exists_outerSlowWordLe_defect (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {J a : ℝ} {δ : ℝ × E → ℝ}, 1 ≤ J → ContDiff ℝ ∞ δ →
      ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      (∀ w : List MixedLetter, w.length ≤ M + 2 →
        |dampingAmbientWord J δ w (t, (θ, (ρ (y : Space) : Space)))| ≤ a) →
      ∀ v : List MixedLetter, v.length ≤ 2 → OuterSlowWordLe J M (t, (θ, (y : Space))) (C * a)
        (fun z ↦ dampingAmbientWord J δ v (outerSlowRetract ρ z)) := by
  obtain ⟨C, hC, h⟩ := exists_outerSlowWord_retract hρ M
  refine ⟨C, hC, ?_⟩
  intro J a δ hJ hδ t θ y ha v hv
  have hs : ContDiff ℝ ∞ (dampingAmbientWord J δ v) := contDiff_outerExactWord hδ v
  refine ⟨hs.comp (contDiff_outerSlowRetract hρ), fun w hw ↦ ?_⟩
  have hω (w : List MixedLetter) : mixedWordWeight 1 1 w = 1 := weight_one w
  have h₁ := h (a := a) hJ one_pos le_rfl one_pos le_rfl hs t θ y (fun w hw ↦ ?_) w hw
  · rwa [hω, one_mul] at h₁
  · rw [hω, one_mul]
    have happ : dampingAmbientWord J (dampingAmbientWord J δ v) w = dampingAmbientWord J δ (w ++ v) := by
      clear hw
      induction w with
      | nil => rfl
      | cons j w ih => simp only [List.cons_append, dampingAmbientWord, ih]
    rw [happ]
    exact ha _ (by rw [List.length_append]; omega)

/-- The words of a reciprocal of a function close to one. -/
theorem exists_outerSlowWordLe_inv (M : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {J a : ℝ} {e : ℝ × E} {u : ℝ × E → ℝ},
    a ≤ 1 / 2 → (∀ z, u z ≠ 0) → OuterSlowWordLe J M e a (fun z ↦ u z - 1) →
    OuterSlowWordLe J M e C (fun z ↦ (u z)⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_outerSlowWord_inv_le M
  refine ⟨C + 2, by linarith only [hC], ?_⟩
  intro J a e u ha hne hu
  have hω (w : List MixedLetter) : mixedWordWeight 1 1 w = 1 := weight_one w
  have hus : ContDiff ℝ ∞ u := by
    have h₀ : u = fun z ↦ u z - 1 + 1 := funext fun z ↦ (sub_add_cancel _ _).symm
    rw [h₀]
    exact hu.smooth.add contDiff_const
  have hval : 1 / 2 ≤ u e := by
    have h₁ : |u e - 1| ≤ a := hu.word_le [] (Nat.zero_le _)
    linarith only [(abs_le.mp h₁).1, ha]
  refine ⟨hus.inv hne, fun w hw ↦ ?_⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨v, j, rfl⟩
  · change ‖(u e)⁻¹‖ ≤ _
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith only [hval])]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hval
    norm_num at this
    linarith only [this, hC]
  · have h₁ := h (J := J) (u := u) (q := e) (a := a) one_pos one_pos (by linarith only [ha])
      (Eventually.of_forall fun z ↦ hus.contDiffAt) hval (fun w hw₀ hw ↦ ?_) (v.concat j)
      (by simp) hw
    · rw [hω, one_mul] at h₁
      refine h₁.trans ?_
      nlinarith only [hC, ha]
    · rw [hω, one_mul]
      have h₂ := outerSlowWord_affine (J := J) (A := u) (q := e)
        (Eventually.of_forall fun z ↦ hus.contDiffAt) (-1 : ℝ) (1 : ℝ) w
      have h₃ : (fun z ↦ u z - 1) = fun z ↦ (-1 : ℝ) + u z • (1 : ℝ) := by
        funext z
        rw [smul_eq_mul]
        ring
      have h₄ := hu.word_le w hw
      rw [h₃, h₂, ite_eq_right (List.ne_nil_of_length_pos hw₀), zero_add, smul_eq_mul, mul_one] at h₄
      exact h₄

end NLW
