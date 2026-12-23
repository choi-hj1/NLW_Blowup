module

public import NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The scaled two-jet of a comparison in the frame of a cap

Section 6.2, for (6.9). The coefficients of the finite system depend on the comparison potential
only through its value-free first and second derivatives at fixed height, in the scaled directions
of a cap: the radial, the clock and the two angular directions divided by the radius. Together with
the value they form the scaled two-jet. It is linear in the potential and satisfies a product rule
with fixed numerical coefficients. This makes partitions of unity possible without any loss in the
radius `J`.

The results summarized here hold under the hypotheses of `outerExactTwoJet_mul` and
`outerExactCapBackground_eq_add`.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Ambient" => (ℝ × ℝ) × Space

/-- The value, the four first and the ten second derivatives of the scaled equation. -/
abbrev OuterExactJetSpace := ℝ × (AcousticOuterFirstJet × AcousticOuterSecondJet)

/-- The point of the profile below a point of the section, at the retracted direction. -/
@[expose] def outerExactFoot (height : Phys → ℝ) (ρ : Space → UnitSphere) (e : ℝ × Ambient) : Phys :=
  (height (e.1, e.2.1, (ρ e.2.2 : Space)), e.2.1, (ρ e.2.2 : Space))

/-- The scaled two-jet of a function of the height, the angles and the direction, read on the
moving section at the retracted direction, in the frame of the cap about `p`. -/
@[expose] def outerExactTwoJet (ε J : ℝ) (Ω : ℝ × ℝ) (height : Phys → ℝ) (p : UnitSphere)
    (ρ : Space → UnitSphere) (w : Phys → ℝ) (e : ℝ × Ambient) : OuterExactJetSpace :=
  (w (outerExactFoot height ρ e),
    acousticCapComparisonFirst p (ρ e.2.2)
      (acousticPhysicalProfileDifferential ε J Ω w (outerExactFoot height ρ e)),
    acousticCapComparisonSecond p (ρ e.2.2)
      (acousticPhysicalProfileHessian ε J Ω w (outerExactFoot height ρ e)))

/-- A change of the first and second derivatives of the comparison as a change of the
background. -/
@[expose] def outerExactShift : (AcousticOuterFirstJet × AcousticOuterSecondJet) →L[ℝ] FiniteAcousticBackground :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)

theorem outerExactShift_apply (v : AcousticOuterFirstJet × AcousticOuterSecondJet) :
    outerExactShift v = (0, (v, 0)) := rfl

theorem norm_outerExactShift_apply (v : AcousticOuterFirstJet × AcousticOuterSecondJet) :
    ‖outerExactShift v‖ = ‖v‖ := by
  rw [outerExactShift_apply]
  refine (Prod.norm_mk _ _).trans ?_
  rw [Prod.norm_mk v (0 : ℝ), norm_zero, norm_zero, max_eq_left (norm_nonneg v),
    max_eq_right (norm_nonneg v)]

variable {mode : FiniteGraphNormalization} {ε J : ℝ} {Ω : ℝ × ℝ} {height : Phys → ℝ}
  {p : UnitSphere} {ρ : Space → UnitSphere} {w w' : Phys → ℝ}

theorem contDiff_outerExactFoot (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) : ContDiff ℝ ∞ (outerExactFoot height ρ) :=
  (hh.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd)))).prodMk
    (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

/-- The two-jet of a smooth function is smooth. -/
theorem contDiff_outerExactTwoJet (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (outerExactTwoJet ε J Ω height p ρ w) :=
  (hw.comp (contDiff_outerExactFoot hh hρ)).prodMk
    (contDiff_outerExactCapBackground (mode := .outgoing) (J := J) (Ω := Ω) hε hh hw hrate hρ
      hcap).snd.fst

private theorem profileDifferential_sub (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (q : Phys) :
    acousticPhysicalProfileDifferential ε J Ω (fun z ↦ w z - w' z) q =
      acousticPhysicalProfileDifferential ε J Ω w q -
        acousticPhysicalProfileDifferential ε J Ω w' q := by
  simp only [acousticPhysicalProfileDifferential]
  rw [fderiv_fun_sub (hw.differentiable (by simp) q) (hw'.differentiable (by simp) q)]
  exact ContinuousLinearMap.sub_comp _ _ _

private theorem profileHessian_sub (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (q : Phys)
    (u v : AcousticPhysicalDirection) :
    acousticPhysicalProfileHessian ε J Ω (fun z ↦ w z - w' z) q u v =
      acousticPhysicalProfileHessian ε J Ω w q u v -
        acousticPhysicalProfileHessian ε J Ω w' q u v := by
  have h₁ : fderiv ℝ (fun z ↦ w z - w' z) = fun z ↦ fderiv ℝ w z - fderiv ℝ w' z := by
    funext z
    exact fderiv_fun_sub (hw.differentiable (by simp) z) (hw'.differentiable (by simp) z)
  have h₂ : fderiv ℝ (fun z ↦ fderiv ℝ w z - fderiv ℝ w' z) q =
      fderiv ℝ (fderiv ℝ w) q - fderiv ℝ (fderiv ℝ w') q :=
    fderiv_fun_sub ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q)
      ((hw'.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q)
  simp only [acousticPhysicalProfileHessian, h₁, h₂, sub_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  ring

/-- The two-jet is linear in the function. -/
theorem outerExactTwoJet_sub (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (e : ℝ × Ambient) :
    outerExactTwoJet ε J Ω height p ρ (fun z ↦ w z - w' z) e =
      outerExactTwoJet ε J Ω height p ρ w e - outerExactTwoJet ε J Ω height p ρ w' e := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [outerExactTwoJet, profileDifferential_sub hw hw', acousticCapComparisonFirst, sub_apply,
      mul_sub]
    rfl
  · funext k
    simp only [outerExactTwoJet, acousticCapComparisonSecond, profileHessian_sub hw hw', Prod.snd_sub,
      Pi.sub_apply]
    fin_cases k <;> simp [acousticComparisonSecondEntries, mul_sub]

/-- The background of a comparison in a cap depends on the comparison only through its two-jet:
two comparisons on the same graphs have backgrounds which differ by the first and second
derivatives of the difference. -/
theorem outerExactCapBackground_eq_add (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w')
    (e : ℝ × Ambient) :
    outerExactCapBackground mode ε J Ω height w p ρ e =
      outerExactCapBackground mode ε J Ω height w' p ρ e +
        outerExactShift (outerExactTwoJet ε J Ω height p ρ (fun z ↦ w z - w' z) e).2 := by
  rw [outerExactTwoJet_sub hw hw', outerExactShift_apply]
  refine Prod.ext (add_zero _).symm (Prod.ext ?_ (add_zero _).symm)
  exact (add_sub_cancel _ _).symm

section Product

/-- The products of first derivatives in the second derivative of a product, in the order and
with the factors of the scaled equation. -/
private def outerExactCross (a b : AcousticOuterFirstJet) : AcousticOuterSecondJet :=
  ![a.1 * b.1, a.2.1 * b.1 + a.1 * b.2.1, 2 * (a.2.1 * b.2.1),
    (a.1 * b.2.2.1 + a.2.2.1 * b.1) / 2, (a.1 * b.2.2.2 + a.2.2.2 * b.1) / 2,
    a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1, a.2.1 * b.2.2.2 + a.2.2.2 * b.2.1,
    2 * (a.2.2.1 * b.2.2.1), a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1, 2 * (a.2.2.2 * b.2.2.2)]

private def outerExactLeibnizFun (a b : OuterExactJetSpace) : OuterExactJetSpace :=
  (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1, a.1 • b.2.2 + b.1 • a.2.2 + outerExactCross a.2.1 b.2.1)

private def outerExactLeibnizLinear :
    OuterExactJetSpace →ₗ[ℝ] OuterExactJetSpace →ₗ[ℝ] OuterExactJetSpace :=
  LinearMap.mk₂ ℝ outerExactLeibnizFun
    (fun a a' b ↦ by
      refine Prod.ext (by simp [outerExactLeibnizFun, add_mul]) (Prod.ext ?_ ?_)
      · simp only [outerExactLeibnizFun, Prod.fst_add, Prod.snd_add, add_smul, smul_add]
        abel
      · funext k
        simp only [outerExactLeibnizFun, outerExactCross, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        fin_cases k <;> simp <;> ring)
    (fun c a b ↦ by
      refine Prod.ext (by simp [outerExactLeibnizFun, mul_assoc]) (Prod.ext ?_ ?_)
      · simp only [outerExactLeibnizFun, Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul]
        rw [smul_comm b.1 c]
      · funext k
        simp only [outerExactLeibnizFun, outerExactCross, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        fin_cases k <;> simp <;> ring)
    (fun a b b' ↦ by
      refine Prod.ext (by simp [outerExactLeibnizFun, mul_add]) (Prod.ext ?_ ?_)
      · simp only [outerExactLeibnizFun, Prod.fst_add, Prod.snd_add, add_smul, smul_add]
        abel
      · funext k
        simp only [outerExactLeibnizFun, outerExactCross, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        fin_cases k <;> simp <;> ring)
    (fun c a b ↦ by
      refine Prod.ext (by simp [outerExactLeibnizFun, mul_left_comm]) (Prod.ext ?_ ?_)
      · simp only [outerExactLeibnizFun, Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul]
        rw [smul_comm a.1 c]
      · funext k
        simp only [outerExactLeibnizFun, outerExactCross, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        fin_cases k <;> simp <;> ring)

/-- The product rule for two-jets as a bilinear map with fixed numerical coefficients. -/
def outerExactLeibniz : OuterExactJetSpace →L[ℝ] OuterExactJetSpace →L[ℝ] OuterExactJetSpace :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (OuterExactJetSpace →ₗ[ℝ] OuterExactJetSpace) ≃ₗ[ℝ]
      (OuterExactJetSpace →L[ℝ] OuterExactJetSpace)).toLinearMap ∘ₗ outerExactLeibnizLinear)

private theorem outerExactLeibniz_apply (a b : OuterExactJetSpace) :
    outerExactLeibniz a b = outerExactLeibnizFun a b := rfl

private theorem fderiv_product (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (q u : Phys) :
    fderiv ℝ (fun z ↦ w z * w' z) q u = w q * fderiv ℝ w' q u + w' q * fderiv ℝ w q u := by
  rw [fderiv_fun_mul (hw.differentiable (by simp) q) (hw'.differentiable (by simp) q)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem fderiv_fderiv_product (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (q u v : Phys) :
    fderiv ℝ (fderiv ℝ (fun z ↦ w z * w' z)) q u v =
      w q * fderiv ℝ (fderiv ℝ w') q u v + w' q * fderiv ℝ (fderiv ℝ w) q u v +
        (fderiv ℝ w q u * fderiv ℝ w' q v + fderiv ℝ w' q u * fderiv ℝ w q v) := by
  have h₁ : fderiv ℝ (fun z ↦ w z * w' z) = fun z ↦ w z • fderiv ℝ w' z + w' z • fderiv ℝ w z := by
    funext z
    exact fderiv_fun_mul (hw.differentiable (by simp) z) (hw'.differentiable (by simp) z)
  have d₁ := (hw.differentiable (by simp) q).hasFDerivAt
  have d₂ := (hw'.differentiable (by simp) q).hasFDerivAt
  have d₃ := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q).hasFDerivAt
  have d₄ := ((hw'.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q).hasFDerivAt
  rw [h₁, ((d₁.fun_smul d₄).fun_add (d₂.fun_smul d₃)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

/-- The two-jet of a product. -/
theorem outerExactTwoJet_mul (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (e : ℝ × Ambient) :
    outerExactTwoJet ε J Ω height p ρ (fun z ↦ w z * w' z) e =
      outerExactLeibniz (outerExactTwoJet ε J Ω height p ρ w e)
        (outerExactTwoJet ε J Ω height p ρ w' e) := by
  let q := outerExactFoot height ρ e
  let D (f : Phys → ℝ) (i : Fin 4) : ℝ := acousticPhysicalProfileDifferential ε J Ω f q
    (acousticCapPhysicalDirections p (ρ e.2.2) i)
  let H (f : Phys → ℝ) (i j : Fin 4) : ℝ := acousticPhysicalProfileHessian ε J Ω f q
    (acousticCapPhysicalDirections p (ρ e.2.2) i) (acousticCapPhysicalDirections p (ρ e.2.2) j)
  have hD (i : Fin 4) : D (fun z ↦ w z * w' z) i = w q * D w' i + w' q * D w i :=
    fderiv_product hw hw' q _
  have hH (i j : Fin 4) : H (fun z ↦ w z * w' z) i j = w q * H w' i j + w' q * H w i j +
      (D w i * D w' j + D w' i * D w j) := by
    simp only [H, D, acousticPhysicalProfileHessian, acousticPhysicalProfileDifferential, sub_apply,
      smul_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      fderiv_fderiv_product hw hw', fderiv_product hw hw']
    ring
  rw [outerExactLeibniz_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change ((2 * D _ 0, D _ 1, D _ 2, D _ 3) : AcousticOuterFirstJet) =
      w q • ((2 * D w' 0, D w' 1, D w' 2, D w' 3) : AcousticOuterFirstJet) +
        w' q • ((2 * D w 0, D w 1, D w 2, D w 3) : AcousticOuterFirstJet)
    simp only [hD, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ rfl
    ring
  · funext k
    change acousticComparisonSecondEntries (Matrix.of fun i j ↦ H (fun z ↦ w z * w' z) i j) k =
      (w q • acousticComparisonSecondEntries (Matrix.of fun i j ↦ H w' i j) +
        w' q • acousticComparisonSecondEntries (Matrix.of fun i j ↦ H w i j) +
        outerExactCross (2 * D w 0, D w 1, D w 2, D w 3) (2 * D w' 0, D w' 1, D w' 2, D w' 3)) k
    fin_cases k <;> simp [acousticComparisonSecondEntries, outerExactCross, hH] <;> ring

end Product

end NLW
