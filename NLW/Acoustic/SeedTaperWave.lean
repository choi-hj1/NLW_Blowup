module

public import NLW.Acoustic.SeedTaperGram
public import NLW.Acoustic.SeedTaperReduce
import NLW.Angular.GraphChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The scaled spherical Laplacian on the fast angles

Section 3.3: the half sum of the squares of the scaled rotations is `shear²` times the second
derivatives in the two fast angles with the metric coefficients `δ_ij - y_i y_j / J²`, up to `ε`
times `lapRest`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- A second derivative in the angles at fixed angular variables. -/
@[expose] def seedTaperFast {K : Type*} (e e' : Angles) (F : K → Lift → ℝ) : K → Lift → ℝ :=
  seedTaperDir (0, e) (seedTaperDir (0, e') F)

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ}

private theorem dir_rot (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) (e : Angles) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) : seedTaperDir (0, e) (A.rot a F) k q =
      A.eps (A.base k) * seedTaperDir (0, e) (A.slowRot a F) k q +
        A.shear * ((A.frame a k q).1 * seedTaperFast e (1, 0) F k q +
          (A.frame a k q).2 * seedTaperFast e (0, 1) F k q) := by
  have hf := A.frame_class a
  have hslow₁ : SeedTaperSlow A.toSeedTaperWindow fun k q ↦ (A.frame a k q).1 :=
    fun _ _ _ _ _ ↦ rfl
  have hslow₂ : SeedTaperSlow A.toSeedTaperWindow fun k q ↦ (A.frame a k q).2 :=
    fun _ _ _ _ _ ↦ rfl
  have hs : SeedTaperReg A.toSeedTaperWindow (A.slowRot a F) :=
    (hf.1.reg.mul (hF.dir _)).add (hf.2.reg.mul (hF.dir _))
  have h1 := hf.1.reg.mul (hF.dir ((0, (1, 0)) : Lift))
  have h2 := hf.2.reg.mul (hF.dir ((0, (0, 1)) : Lift))
  have hc (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have h3 : A.rot a F = fun k q ↦ A.eps (A.base k) * A.slowRot a F k q +
      A.shear * ((A.frame a k q).1 * seedTaperDir (0, (1, 0)) F k q +
        (A.frame a k q).2 * seedTaperDir (0, (0, 1)) F k q) := by
    funext k q
    exact A.rot_eq a F k q
  rw [h3, seedTaperDir_add ((hc _).mul hs) ((hc fun _ ↦ A.shear).mul (h1.add h2)) _ hq,
    seedTaperDir_const_mul hs (fun k ↦ A.eps (A.base k)) _ hq,
    seedTaperDir_const_mul (h1.add h2) (fun _ ↦ A.shear) _ hq, seedTaperDir_add h1 h2 _ hq,
    seedTaperDir_mul hf.1.reg (hF.dir _) _ hq, seedTaperDir_mul hf.2.reg (hF.dir _) _ hq,
    hslow₁.dir_fast hf.1.reg e hq, hslow₂.dir_fast hf.2.reg e hq, zero_mul, zero_mul, zero_add,
    zero_add]
  rfl

/-- The part of the scaled Laplacian which is divided by `ε`. -/
@[expose] def lapRest (A : SeedTaperAtlas ι K) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  1 / 2 * ∑ a, (A.slowRot a (A.rot a F) k q + A.shear * A.fastRot a (A.slowRot a F) k q)

/-- The scaled spherical Laplacian (Section 3.3). -/
theorem half_sum_rot_rot (hF : SeedTaperReg A.toSeedTaperWindow F) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) :
    let J := A.radius (A.base k)
    1 / 2 * ∑ a, A.rot a (A.rot a F) k q = A.eps (A.base k) * A.lapRest F k q + A.shear ^ 2 *
      ((1 - q.1.2.1 ^ 2 / J ^ 2) * seedTaperFast (1, 0) (1, 0) F k q -
        q.1.2.1 * q.1.2.2 / J ^ 2 * (seedTaperFast (1, 0) (0, 1) F k q +
          seedTaperFast (0, 1) (1, 0) F k q) +
        (1 - q.1.2.2 ^ 2 / J ^ 2) * seedTaperFast (0, 1) (0, 1) F k q) := by
  intro J
  obtain ⟨h11, h12, h22⟩ := A.half_sum_frame_mul hq.1.2
  have h1 (a : Plane) : A.rot a (A.rot a F) k q =
      A.eps (A.base k) * (A.slowRot a (A.rot a F) k q +
        A.shear * A.fastRot a (A.slowRot a F) k q) + A.shear ^ 2 *
          ((A.frame a k q).1 * (A.frame a k q).1 * seedTaperFast (1, 0) (1, 0) F k q +
            (A.frame a k q).1 * (A.frame a k q).2 * (seedTaperFast (1, 0) (0, 1) F k q +
              seedTaperFast (0, 1) (1, 0) F k q) +
            (A.frame a k q).2 * (A.frame a k q).2 * seedTaperFast (0, 1) (0, 1) F k q) := by
    rw [A.rot_eq a (A.rot a F)]
    simp only [fastRot]
    rw [dir_rot hF a (1, 0) hq, dir_rot hF a (0, 1) hq]
    ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, lapRest]
  have e11 : ∑ a, (A.frame a k q).1 * (A.frame a k q).1 = 2 * (1 - q.1.2.1 ^ 2 / J ^ 2) := by
    linarith only [h11]
  have e12 : ∑ a, (A.frame a k q).1 * (A.frame a k q).2 = 2 * -(q.1.2.1 * q.1.2.2 / J ^ 2) := by
    linarith only [h12]
  have e22 : ∑ a, (A.frame a k q).2 * (A.frame a k q).2 = 2 * (1 - q.1.2.2 ^ 2 / J ^ 2) := by
    linarith only [h22]
  rw [e11, e12, e22]
  ring

/-- The second derivatives in the angles on the slice `x = 0`. -/
theorem graphSecond_zero (hlo : ∀ k, A.lo k = -2) (hF : SeedTaperReg A.toSeedTaperWindow F)
    {k : K} {q : Lift} (hq : q ∈ A.dom k) (e : Angles) :
    graphSecond (fun z : Lift ↦ F k ((0, z.1.2), z.2)) q (0, e) =
      seedTaperZero (seedTaperFast e e F) k q := by
  let Z : Lift →L[ℝ] Lift := ((0 : Lift →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hmem (z : Lift) (hz : z ∈ A.dom k) : Z z ∈ A.dom k :=
    ⟨⟨⟨by rw [hlo]; exact neg_lt_zero.mpr two_pos, A.hi_pos⟩, hz.1.2⟩, mem_univ _⟩
  have h1 {G : K → Lift → ℝ} (hG : SeedTaperReg A.toSeedTaperWindow G) (z : Lift)
      (hz : z ∈ A.dom k) : fderiv ℝ (fun z : Lift ↦ G k ((0, z.1.2), z.2)) z (0, e) =
        seedTaperDir (0, e) G k (Z z) :=
    DFunLike.congr_fun (((hG.differentiableAt (hmem z hz)).hasFDerivAt.comp z
      Z.hasFDerivAt).fderiv) (0, e)
  have h2 : (fun y ↦ fderiv ℝ (fun z : Lift ↦ F k ((0, z.1.2), z.2)) y (0, e)) =ᶠ[𝓝 q]
      fun z ↦ seedTaperDir (0, e) F k ((0, z.1.2), z.2) := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with z hz
    exact h1 hF z hz
  unfold graphSecond
  rw [h2.fderiv_eq]
  exact h1 (hF.dir (0, e)) q hq

end SeedTaperAtlas

end NLW
