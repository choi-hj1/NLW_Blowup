module

public import NLW.Acoustic.SeedTaperExpansion
public import NLW.Acoustic.SeedTaperChain
import NLW.Angular.MeanDerivative
import NLW.Angular.SlowDerivative
import all NLW.Acoustic.SeedTaperMean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Angular means and scaled rotations

Section 3.4, proof of Lemma 3.10. The angular mean kills the derivatives in the angles and commutes
with the slow derivatives (for regular functions). So the mean of a scaled rotation is `ε` times a
slow derivative of the mean, and the scaled rotations can be integrated by parts.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Mean

variable {K : Type*} {W : SeedTaperWindow K} {F G : K → Lift → ℝ}

/-- The mean of an angular derivative vanishes. -/
theorem seedTaperMean_dir_fast (hF : SeedTaperReg W F) (w : Angles) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean (seedTaperDir (0, w) F) k q = 0 := by
  let h : Angles → ℝ := fun α ↦ F k (q.1, α)
  have hm (α : Angles) : ((q.1, α) : Lift) ∈ W.dom k := ⟨hq.1, mem_univ _⟩
  have hs : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro α
    exact ((hF.contDiffAt (hm α)).of_le (by simp)).comp α (contDiffAt_const.prodMk contDiffAt_id)
  have h1 := angularMean_fderiv_eq_zero hs (fun s t ↦ hF.per₁ k _ hq.1 t s)
    (fun s t ↦ hF.per₂ k _ hq.1 s t) w
  refine (congrArg angularMean (funext fun α ↦ ?_)).trans h1
  have h2 : HasFDerivAt (fun α : Angles ↦ ((q.1, α) : Lift))
      (ContinuousLinearMap.inr ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) α := hasFDerivAt_prodMk_right _ _
  exact (DFunLike.congr_fun (((hF.differentiableAt (hm α)).hasFDerivAt.comp α h2).fderiv) w).symm

/-- Differentiation of the angular mean in a parameter. -/
private theorem fderiv_mean {Φ : Lift → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (y z : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) y z =
      angularMean fun α ↦ fderiv ℝ (fun y ↦ Φ (y, α)) y z := by
  let e : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight z
  have he (s : ℝ × ℝ) : HasFDerivAt (fun s ↦ y + e s) e s := e.hasFDerivAt.const_add y
  have hy : y + e 0 = y := by rw [map_zero, add_zero]
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ Φ (y + e p.2, p.1)
  have hf : ContDiff ℝ 1 f :=
    (hΦ.comp ((contDiff_const.add (e.contDiff.comp contDiff_snd)).prodMk contDiff_fst)).of_le
      (by simp)
  have hmean : DifferentiableAt ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) y := by
    have h1 := (contDiff_mean hΦ).differentiable (by simp) (y, (0 : Angles))
    have h2 : HasFDerivAt (fun y : ℝ × (ℝ × ℝ) ↦ ((y, (0 : Angles)) : Lift))
        (ContinuousLinearMap.inl ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) y := hasFDerivAt_prodMk_left _ _
    exact (h1.hasFDerivAt.comp y h2).differentiableAt
  have h1 := angularMean_fderiv_snd hf 0 ((1, 0) : ℝ × ℝ)
  have h2 : fderiv ℝ (fun s ↦ angularMean fun α ↦ f (α, s)) 0 ((1, 0) : ℝ × ℝ) =
      fderiv ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) y z := by
    have h3 : HasFDerivAt (fun y ↦ angularMean fun α ↦ Φ (y, α))
        (fderiv ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) y) (y + e 0) := by
      rw [hy]
      exact hmean.hasFDerivAt
    refine (DFunLike.congr_fun (h3.comp 0 (he 0)).fderiv ((1, 0) : ℝ × ℝ)).trans ?_
    change fderiv ℝ _ y ((1 : ℝ) • z) = _
    rw [one_smul]
  rw [← h2, ← h1]
  refine congrArg angularMean (funext fun α ↦ ?_)
  have h4 : HasFDerivAt (fun y ↦ Φ (y, α)) (fderiv ℝ (fun y ↦ Φ (y, α)) y) (y + e 0) := by
    rw [hy]
    exact ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt
  have h5 := DFunLike.congr_fun (h4.comp 0 (he 0)).fderiv ((1, 0) : ℝ × ℝ)
  have h6 : HasFDerivAt (fun s : ℝ × ℝ ↦ (α, s))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) 0 := hasFDerivAt_prodMk_right _ _
  have h7 := DFunLike.congr_fun ((hf.differentiable (by simp) (α, 0)).hasFDerivAt.comp 0 h6).fderiv
    ((1, 0) : ℝ × ℝ)
  refine Eq.trans ?_ (h5.trans ?_)
  · exact h7.symm
  · change fderiv ℝ _ y ((1 : ℝ) • z) = _
    rw [one_smul]

/-- The mean commutes with the derivatives which fix the angles. -/
theorem seedTaperMean_dir_slow (hF : SeedTaperReg W F) (z : ℝ × (ℝ × ℝ)) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean (seedTaperDir (z, 0) F) k q =
      seedTaperDir (z, 0) (seedTaperMean F) k q := by
  obtain ⟨Φ, hΦ, -, -, he⟩ := hF.exists_global k hq.1
  have hslice (α : Angles) : F k =ᶠ[𝓝 (q.1, α)] Φ := by
    have h1 : ∀ᶠ p : Lift in 𝓝 (q.1, α), ∀ β : Angles, Φ (p.1, β) = F k (p.1, β) :=
      (continuous_fst.tendsto ((q.1, α) : Lift)).eventually he
    filter_upwards [h1] with p hp using (hp p.2).symm
  have h1 : seedTaperDir (z, 0) (seedTaperMean F) k q =
      fderiv ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) q.1 z := by
    have h2 : seedTaperMean F k =ᶠ[𝓝 q] (fun y ↦ angularMean fun α ↦ Φ (y, α)) ∘ Prod.fst := by
      have h3 : ∀ᶠ p : Lift in 𝓝 q, ∀ β : Angles, Φ (p.1, β) = F k (p.1, β) :=
        (continuous_fst.tendsto q).eventually he
      filter_upwards [h3] with p hp
      exact congrArg angularMean (funext fun α ↦ (hp α).symm)
    have h3 : DifferentiableAt ℝ (fun y ↦ angularMean fun α ↦ Φ (y, α)) q.1 := by
      have h4 := (hF.mean.differentiableAt hq).congr_of_eventuallyEq h2.symm
      have h5 : HasFDerivAt (fun y : ℝ × (ℝ × ℝ) ↦ ((y, q.2) : Lift))
          (ContinuousLinearMap.inl ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) q.1 := hasFDerivAt_prodMk_left _ _
      exact (h4.hasFDerivAt.comp q.1 h5).differentiableAt
    change fderiv ℝ (seedTaperMean F k) q (z, 0) = _
    rw [h2.fderiv_eq]
    exact DFunLike.congr_fun ((h3.hasFDerivAt.comp q hasFDerivAt_fst).fderiv) (z, 0)
  rw [h1, fderiv_mean hΦ q.1 z]
  refine congrArg angularMean (funext fun α ↦ ?_)
  have h2 : HasFDerivAt (fun y : ℝ × (ℝ × ℝ) ↦ ((y, α) : Lift))
      (ContinuousLinearMap.inl ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) q.1 := hasFDerivAt_prodMk_left _ _
  have h3 := ((hΦ.differentiable (by simp) (q.1, α)).hasFDerivAt.comp q.1 h2).fderiv
  change fderiv ℝ (F k) (q.1, α) (z, 0) = fderiv ℝ (fun y ↦ Φ (y, α)) q.1 z
  rw [(hslice α).fderiv_eq]
  exact (DFunLike.congr_fun h3 z).symm

theorem seedTaperMean_congr (h : ∀ k, EqOn (F k) (G k) (W.dom k)) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean F k q = seedTaperMean G k q :=
  congrArg angularMean (funext fun α ↦ h k (x := (q.1, α)) ⟨hq.1, mem_univ _⟩)

end Mean

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

theorem slowRot_eq (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    A.slowRot a F k q = seedTaperDir ((0, A.frame a k q), 0) F k q := by
  have h1 : (((0, A.frame a k q), 0) : Lift) = (A.frame a k q).1 • ((0, (1, 0)), 0) +
      (A.frame a k q).2 • ((0, (0, 1)), 0) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> simp
  rw [h1, seedTaperDir_add_dir, seedTaperDir_smul_dir, seedTaperDir_smul_dir]
  rfl

/-- The mean of a slow rotation is the slow rotation of the mean. -/
theorem mean_slowRot (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) : seedTaperMean (A.slowRot a F) k q = A.slowRot a (seedTaperMean F) k q := by
  rw [slowRot_eq, ← seedTaperMean_dir_slow hF _ hq]
  exact congrArg angularMean (funext fun α ↦ slowRot_eq a F k (q.1, α))

/-- The mean of a scaled rotation is `ε` times the slow rotation of the mean. -/
theorem mean_rot (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) :
    seedTaperMean (A.rot a F) k q = A.eps (A.base k) * A.slowRot a (seedTaperMean F) k q := by
  have hf := A.frame_class a
  have hs : SeedTaperReg A.toSeedTaperWindow (A.slowRot a F) :=
    (hf.1.reg.mul (hF.dir _)).add (hf.2.reg.mul (hF.dir _))
  have hw : SeedTaperReg A.toSeedTaperWindow (A.fastRot a F) :=
    (hf.1.reg.mul (hF.dir _)).add (hf.2.reg.mul (hF.dir _))
  have hc (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hsl (c : K → ℝ) : SeedTaperSlow A.toSeedTaperWindow fun k (_ : Lift) ↦ c k :=
    fun _ _ _ _ _ ↦ rfl
  have hs₁ : SeedTaperSlow A.toSeedTaperWindow fun k q ↦ (A.frame a k q).1 :=
    fun _ _ _ _ _ ↦ rfl
  have hs₂ : SeedTaperSlow A.toSeedTaperWindow fun k q ↦ (A.frame a k q).2 :=
    fun _ _ _ _ _ ↦ rfl
  have h0 : seedTaperMean (A.fastRot a F) k q = 0 := by
    refine (seedTaperMean_add (hf.1.reg.mul (hF.dir _)) (hf.2.reg.mul (hF.dir _)) hq).trans ?_
    rw [seedTaperMean_slow_mul hs₁ _ hq, seedTaperMean_slow_mul hs₂ _ hq,
      seedTaperMean_dir_fast hF _ hq, seedTaperMean_dir_fast hF _ hq, mul_zero, mul_zero, add_zero]
  have h1 : seedTaperMean (A.rot a F) k q = seedTaperMean (fun k q ↦
      A.eps (A.base k) * A.slowRot a F k q + A.shear * A.fastRot a F k q) k q :=
    congrArg angularMean (funext fun α ↦ A.rot_eq a F k (q.1, α))
  rw [h1, seedTaperMean_add ((hc _).mul hs) ((hc fun _ ↦ A.shear).mul hw) hq,
    seedTaperMean_slow_mul (hsl fun k ↦ A.eps (A.base k)) _ hq,
    seedTaperMean_slow_mul (hsl fun _ ↦ A.shear) _ hq, h0, mul_zero, add_zero,
    mean_slowRot hF a hq]

/-- Integration by parts for the scaled rotations. -/
theorem mean_mul_rot (hF : SeedTaperReg A.toSeedTaperWindow F)
    (hG : SeedTaperReg A.toSeedTaperWindow G) (a : Plane)
    (hF' : SeedTaperReg A.toSeedTaperWindow (A.rot a F))
    (hG' : SeedTaperReg A.toSeedTaperWindow (A.rot a G)) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperMean (fun k q ↦ F k q * A.rot a G k q) k q =
      A.eps (A.base k) * A.slowRot a (seedTaperMean fun k q ↦ F k q * G k q) k q -
        seedTaperMean (fun k q ↦ A.rot a F k q * G k q) k q := by
  have h1 := mean_rot (hF.mul hG) a hq
  have h2 : seedTaperMean (A.rot a fun k q ↦ F k q * G k q) k q =
      seedTaperMean (fun k q ↦ A.rot a F k q * G k q + F k q * A.rot a G k q) k q :=
    seedTaperMean_congr (fun k q hq ↦ A.rot_mul hF hG a hq) hq
  rw [h2, seedTaperMean_add (hF'.mul hG) (hF.mul hG') hq] at h1
  linarith only [h1]

/-- The time derivative commutes with the scaled rotations. -/
theorem dir_fast_rot (hF : SeedTaperReg A.toSeedTaperWindow F) (w : Angles) (a : Plane) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir (0, w) (A.rot a F) k q = A.rot a (seedTaperDir (0, w) F) k q := by
  have hc := hF.contDiffAt hq
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) q :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdir := (contDiffAt_rotDir (A := A) a k hq.1.2).differentiableAt (by simp)
  -- The rotation direction does not depend on the angles.
  have h1 : fderiv ℝ (A.rotDir a k) q (0, w) = 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ q + s • ((0, w) : Lift)) (0, w) 0 := by
      have h3 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((0, w) : Lift)).const_add q
      rwa [one_smul] at h3
    have h3 : HasFDerivAt (A.rotDir a k) (fderiv ℝ (A.rotDir a k) q)
        (q + (0 : ℝ) • ((0, w) : Lift)) := by
      rw [zero_smul, add_zero]
      exact hdir.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
    have h5 : (A.rotDir a k ∘ fun s : ℝ ↦ q + s • ((0, w) : Lift)) = fun _ ↦ A.rotDir a k q := by
      funext s
      have h6 : (q + s • ((0, w) : Lift)).1.2 = q.1.2 := by
        change q.1.2 + s • (0 : ℝ × ℝ) = _
        rw [smul_zero, add_zero]
      unfold rotDir frame
      simp only [Function.comp_apply, h6]
    rw [h5] at h4
    exact h4.unique (hasDerivAt_const _ _)
  have h2 : seedTaperDir (0, w) (A.rot a F) k q =
      fderiv ℝ (fderiv ℝ (F k)) q (0, w) (A.rotDir a k q) := by
    have h3 := (hD.hasFDerivAt.clm_apply hdir.hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ fderiv ℝ (F k) p (A.rotDir a k p)) q (0, w) = _
    rw [h3]
    change fderiv ℝ (F k) q (fderiv ℝ (A.rotDir a k) q (0, w)) + _ = _
    rw [h1, map_zero, zero_add]
    rfl
  have h3 : A.rot a (seedTaperDir (0, w) F) k q =
      fderiv ℝ (fderiv ℝ (F k)) q (A.rotDir a k q) (0, w) :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ ((0, w) : Lift)).hasFDerivAt.comp q
      hD.hasFDerivAt).fderiv (A.rotDir a k q)
  rw [h2, h3]
  exact (hc.isSymmSndFDerivAt (by simp)).eq _ _

end SeedTaperAtlas

end NLW
