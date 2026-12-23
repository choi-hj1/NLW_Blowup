module

public import NLW.Acoustic.SeedInnerControl
public import NLW.Acoustic.OuterExactModel
public import NLW.Acoustic.SeedTaperResidual
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading equation on the section and in the charts

Sections 4.2, 6.2 and 6.3. The residual of the leading equation at a point of the section, on the
sphere of radius `ε J`, is the residual of the model equation in a chart with translated angles, if
the words of the potential through order two at the point are those of a function in the chart. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Plane" => Fin 3 × Fin 3
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The derivative along the clock with the frequencies `Ω` in the angles of period one. -/
theorem seedInner_clock_letters {Ω : Angles}
    (hΩ : (2 * Real.pi) • Ω = (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    Ω.1 * A.seedInnerLetter (some (.inl 0)) F k q + Ω.2 * A.seedInnerLetter (some (.inl 1)) F k q =
      seedTaperDir (seedTaperTimeDir A.time) F k q := by
  have h₁ : seedTaperTimeDir A.time = (2 * Real.pi * Ω.1) • ((0, (1, 0)) : Lift) + (2 * Real.pi * Ω.2) • ((0, (0, 1)) : Lift) := by
    have h₂ : seedTaperTimeDir A.time = (0, (2 * Real.pi) • Ω) := by
      rw [hΩ]
      rfl
    rw [h₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ × (ℝ × ℝ)) = _ • 0 + _ • 0
      rw [smul_zero, smul_zero, add_zero]
    · change 2 * Real.pi * Ω.1 = 2 * Real.pi * Ω.1 * 1 + 2 * Real.pi * Ω.2 * 0
      ring
    · change 2 * Real.pi * Ω.2 = 2 * Real.pi * Ω.1 * 0 + 2 * Real.pi * Ω.2 * 1
      ring
  change _ = fderiv ℝ (F k) q (seedTaperTimeDir A.time)
  rw [h₁, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change Ω.1 * (2 * Real.pi * fderiv ℝ (F k) q (0, (1, 0))) + Ω.2 * (2 * Real.pi * fderiv ℝ (F k) q (0, (0, 1))) = _
  ring

/-- The scaled spherical Laplacian in terms of the three rotations. -/
theorem seedInner_sum_rot_rot (F : K → Lift → ℝ) (k : K) (q : Lift) :
    1 / 2 * ∑ a : Plane, A.rot a (A.rot a F) k q = ∑ j : Fin 3, A.rot (j, j + 1) (A.rot (j, j + 1) F) k q := by
  have hs (a b : Fin 3) : A.rot (b, a) (A.rot (b, a) F) k q = A.rot (a, b) (A.rot (a, b) F) k q := by
    have h₁ : A.rot (b, a) F k = fun q ↦ -A.rot (a, b) F k q := funext (A.seedInner_rot_swap F a b k)
    rw [seedInner_rot_swap]
    change -fderiv ℝ (A.rot (b, a) F k) q _ = fderiv ℝ (A.rot (a, b) F k) q _
    rw [h₁]
    change -fderiv ℝ (-A.rot (a, b) F k) q _ = _
    rw [fderiv_neg]
    exact neg_neg _
  have h₀ (a : Fin 3) : A.rot (a, a) (A.rot (a, a) F) k q = 0 := by
    have h₁ : A.rot (a, a) F k = fun _ ↦ 0 := funext fun q ↦ by
      have := A.seedInner_rot_swap F a a k q
      linarith only [this]
    change fderiv ℝ (A.rot (a, a) F k) q _ = 0
    rw [h₁]
    simp
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, h₀]
  have e₁ : A.rot (0, 0 + 1) (A.rot (0, 0 + 1) F) k q = A.rot (0, 1) (A.rot (0, 1) F) k q := rfl
  have e₂ : A.rot (1, 1 + 1) (A.rot (1, 1 + 1) F) k q = A.rot (1, 2) (A.rot (1, 2) F) k q := rfl
  have e₃ : A.rot (2, 2 + 1) (A.rot (2, 2 + 1) F) k q = A.rot (2, 0) (A.rot (2, 0) F) k q := rfl
  rw [e₁, e₂, e₃, hs 0 1, hs 1 2, hs 2 0]
  ring

/-- Two rotations divided by another radius. -/
private theorem word_radius {ε J : ℝ} (hε : ε ≠ 0) (G : Phys → ℝ) (j : Fin 3) (z : Phys) :
    dampingAmbientWord (ε * J) G [some (.inr j), some (.inr j)] z =
      ε⁻¹ ^ 2 * dampingAmbientWord J G [some (.inr j), some (.inr j)] z := by
  have hv (z : Phys) : dampingVelocity (ε * J) (some (.inr j)) z = ε⁻¹ • dampingVelocity J (some (.inr j)) z := by
    change ((0 : ℝ), ((0 : Angles), (ε * J)⁻¹ • (z.2.2 j • EuclideanSpace.basisFun (Fin 3) ℝ (j + 1) -
      z.2.2 (j + 1) • EuclideanSpace.basisFun (Fin 3) ℝ j))) = ε⁻¹ • ((0 : ℝ), ((0 : Angles),
        J⁻¹ • (z.2.2 j • EuclideanSpace.basisFun (Fin 3) ℝ (j + 1) - z.2.2 (j + 1) • EuclideanSpace.basisFun (Fin 3) ℝ j)))
    refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm ?_)
    change _ = ε⁻¹ • J⁻¹ • _
    rw [mul_inv, mul_smul]
  have h₁ : dampingAmbientWord (ε * J) G [some (.inr j)] = ε⁻¹ • dampingAmbientWord J G [some (.inr j)] := by
    funext z
    change fderiv ℝ G z (dampingVelocity (ε * J) (some (.inr j)) z) = ε⁻¹ • fderiv ℝ G z (dampingVelocity J (some (.inr j)) z)
    rw [hv, map_smul]
  change fderiv ℝ (dampingAmbientWord (ε * J) G [some (.inr j)]) z (dampingVelocity (ε * J) (some (.inr j)) z) = _
  rw [h₁, hv, map_smul, fderiv_const_smul_field, smul_eq_mul]
  change ε⁻¹ * (ε⁻¹ * fderiv ℝ (dampingAmbientWord J G [some (.inr j)]) z (dampingVelocity J (some (.inr j)) z)) = _
  ring_nf
  rfl

variable {A}

/-- The residual of the leading equation at a point `z` of the section is that of the model equation
in the chart `k`, if the words of the potential `G` through order two at `z` are those of the
function `F k` at the point `p` of the chart, and `F k` is smooth at `p`. The first coordinates are
the null height. -/
theorem seedInner_model_eq {k : K} {J : ℝ} {Ω : Angles}
    (hΩ : (2 * Real.pi) • Ω = (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))) (L : ι → ℝ) {G : Phys → ℝ} {F : K → Lift → ℝ}
    {z : Phys} {p : Lift} (hp : p.1.1 = z.1) (hF : ContDiffAt ℝ ∞ (F k) p)
    (hw : ∀ w : List MixedLetter, w.length ≤ 2 → dampingAmbientWord J G w z = A.seedInnerWord F w k p) :
    outerExactModel (A.eps (A.base k) * J) (L (A.base k)) ((A.eps (A.base k))⁻¹ • Ω) G z = A.model L F k p := by
  have hε := (A.eps_pos (A.base k)).ne'
  let D : Lift → ℝ := fun p ↦ fderiv ℝ (F k) p seedTaperNull
  have hD : DifferentiableAt ℝ D p := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hR (d : Lift) : fderiv ℝ (fun p ↦ 2 * fderiv ℝ (F k) p seedTaperNull) p d = 2 * fderiv ℝ D p d :=
    DFunLike.congr_fun (hD.hasFDerivAt.const_mul 2).fderiv d
  have w₁ : dampingAmbientWord (A.eps (A.base k) * J) G [none] z = fderiv ℝ (F k) p seedTaperNull := hw [none] (by simp)
  have w₂ : dampingAmbientWord (A.eps (A.base k) * J) G [none, none] z = fderiv ℝ D p seedTaperNull := hw [none, none] (by simp)
  have w₃ (l : Fin 2) : dampingAmbientWord (A.eps (A.base k) * J) G [some (.inl l), none] z =
      A.seedInnerLetter (some (.inl l)) (seedTaperDir ((1, 0), 0) F) k p := hw [some (.inl l), none] (by simp)
  have w₄ (j : Fin 3) : dampingAmbientWord (A.eps (A.base k) * J) G [some (.inr j), some (.inr j)] z =
      (A.eps (A.base k))⁻¹ ^ 2 * A.rot (j, j + 1) (A.rot (j, j + 1) F) k p := by
    rw [word_radius hε, hw [some (.inr j), some (.inr j)] (by simp)]
    rfl
  have hc := A.seedInner_clock_letters hΩ (seedTaperDir ((1, 0), 0) F) k p
  have hc' : Ω.1 * A.seedInnerLetter (some (.inl 0)) (seedTaperDir ((1, 0), 0) F) k p +
      Ω.2 * A.seedInnerLetter (some (.inl 1)) (seedTaperDir ((1, 0), 0) F) k p = fderiv ℝ D p (seedTaperTimeDir A.time) := hc
  have hs := A.seedInner_sum_rot_rot F k p
  rw [outerExactModel, w₁, w₂, w₃, w₃]
  simp only [w₄]
  rw [← Finset.mul_sum, ← hs]
  change 2 * ((A.eps (A.base k))⁻¹ * Ω.1 * _ + (A.eps (A.base k))⁻¹ * Ω.2 * _) + (z.1 - 1 / (2 * fderiv ℝ (F k) p seedTaperNull)) *
      (2 * fderiv ℝ D p seedTaperNull) + (A.eps (A.base k))⁻¹ ^ 2 * (1 / 2 * ∑ a : Plane, A.rot a (A.rot a F) k p) / 2 +
        2 * L (A.base k) = fderiv ℝ (fun p ↦ 2 * fderiv ℝ (F k) p seedTaperNull) p (seedTaperTimeDir A.time) / A.eps (A.base k) +
    (p.1.1 - 1 / (2 * fderiv ℝ (F k) p seedTaperNull)) * fderiv ℝ (fun p ↦ 2 * fderiv ℝ (F k) p seedTaperNull) p seedTaperNull +
    1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * ∑ a, A.rot a (A.rot a F) k p) + 2 * L (A.base k)
  rw [hR, hR, ← hc', hp]
  field_simp

end SeedTaperAtlas

end NLW
