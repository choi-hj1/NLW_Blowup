module

public import NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FieldSimp

/-! # From the transition normalization to the outgoing normalization

Section 6.3, the initial data beyond `s₀`. At `s₀ = ε² R₀` the solution through the transition gives
the Cauchy data of the outgoing normalization. The two arrays of the same profile on the same graph,
relative to the same comparison, differ by a fixed diagonal matrix. The identity holds for every `ε
≠ 0`, and the absolute values of the entries are at most `ε²` for `0 < ε ≤ 1`. Changing the
comparison adds the array of the difference of the two comparison functions. The interior solution
is not used here.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- Section 6.3: the normalized velocity of a profile `U` relative to the comparison, on the moving
graphs: `R - R^ref` with `R = 2 G_κ`, in the scale of the normalization. -/
@[expose] noncomputable def outerExactVelocity (mode : FiniteGraphNormalization) (ε : ℝ)
    (height U reference : Phys → ℝ) (x : Phys) : ℝ :=
  (mode.velocityVariationScale ε)⁻¹ *
    (2 * fderiv ℝ (U - reference) (height x, x.2) (1, (0, 0), 0))

/-- Section 6.3: the array of a profile relative to a comparison on the graph with parameter `t`. -/
@[expose] noncomputable def outerExactArray (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height U reference : Phys → ℝ) (t : ℝ) (z : Angles × Space) : Vec :=
  acousticPhysicalInitialArray mode ε J Ω t (outerExactPotential mode ε height U reference)
    (outerExactVelocity mode ε height U reference) z

section Solution

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

/-- Section 6.3: at an interior graph `t`, at a point where the height rate is nonzero and the
profile `U` of the solution is differentiable, the solution array is the array of `U` relative to
the comparison. This identifies the Cauchy array at that graph in the given normalization. -/
theorem OuterExactSolution.state_eq_array
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference) {U : Phys → ℝ}
    (hU : OuterExactProfile mode ε height reference a b G U)
    {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere)
    (hrate : fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) ≠ 0)
    (hUd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) :
    G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      outerExactArray mode ε J Ω height U reference t (θ, (y : Space)) := by
  let x : Phys := (t, θ, (y : Space))
  let z : Vec := G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let q : Fin 4 → ℝ := fun i ↦ (finiteGraphWeight ε i)⁻¹ * z i.succ.succ
  have hd := h.fderiv_potential_eq hε hJ hk hμ hh href hU ht θ y hUd
  have hσ : mode.potentialVariationScale ε ≠ 0 := by
    cases mode
    · exact pow_ne_zero _ hε
    · exact neg_ne_zero.mpr hε
  have hq (i : Fin 4) : acousticPhysicalSectionGradient J Ω
      (outerExactPotential mode ε height U reference) x i = q i := hd i.succ
  have hw (i : Fin 4) : finiteGraphWeight ε i ≠ 0 := by
    unfold finiteGraphWeight
    split_ifs
    · exact pow_ne_zero 2 hε
    · exact one_ne_zero
  have hb : mode.b ε (acousticPhysicalHeightSpeed mode ε height x) ≠ 0 := by
    have hs : acousticPhysicalHeightSpeed mode ε height x ≠ 0 := by
      cases mode
      · exact div_ne_zero (neg_ne_zero.mpr hrate) (pow_ne_zero 2 hε)
      · exact neg_ne_zero.mpr hrate
    cases mode
    · exact div_ne_zero hs two_ne_zero
    · exact div_ne_zero hs (mul_ne_zero two_ne_zero hε)
  have hv : outerExactVelocity mode ε height U reference x = z 1 - mode.eta ε * q 0 := by
    have h₁ := acousticPhysical_trace_potential_row mode hε height U reference x
      (hh.differentiable (by simp) x) hUd (href.differentiable (by simp) _)
    have h₂ : fderiv ℝ (outerExactPotential mode ε height U reference) x (1, (0, 0), 0) =
        mode.b ε (acousticPhysicalHeightSpeed mode ε height x) * (z 1 - mode.eta ε * q 0) := hd 0
    exact mul_left_cancel₀ hb (h₁.symm.trans h₂)
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · have h₀ := hU t (Ioo_subset_Icc_self ht) θ y
    change z 0 = (mode.potentialVariationScale ε)⁻¹ *
      (U (height x, x.2) - reference (height x, x.2))
    rw [show U (height x, x.2) = _ from h₀]
    change _ = (mode.potentialVariationScale ε)⁻¹ *
      (reference (height x, x.2) + mode.potentialVariationScale ε * z 0 - reference (height x, x.2))
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
  · change z 1 = outerExactVelocity mode ε height U reference x + mode.eta ε *
      acousticPhysicalSectionGradient J Ω (outerExactPotential mode ε height U reference) x 0
    rw [hv, hq]
    ring
  · change z i.succ.succ = finiteGraphWeight ε i *
      acousticPhysicalSectionGradient J Ω (outerExactPotential mode ε height U reference) x i
    rw [hq]
    change z i.succ.succ = finiteGraphWeight ε i * ((finiteGraphWeight ε i)⁻¹ * z i.succ.succ)
    rw [← mul_assoc, mul_inv_cancel₀ (hw i), one_mul]

end Solution

/-- Section 6.3: the diagonal factors from the transition normalization to the outgoing
normalization: `ε⁴ / (-ε)` on the potential and its derivatives, and `-ε²` on the velocity. -/
@[expose] def outerExactRowFactor (ε : ℝ) (i : Fin 6) : ℝ := if i = 1 then -ε ^ 2 else -ε ^ 3

theorem abs_outerExactRowFactor_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (i : Fin 6) :
    |outerExactRowFactor ε i| ≤ 1 := by
  unfold outerExactRowFactor
  split_ifs
  · rw [abs_neg, abs_of_nonneg (pow_nonneg hε 2)]
    exact pow_le_one₀ hε hε₁
  · rw [abs_neg, abs_of_nonneg (pow_nonneg hε 3)]
    exact pow_le_one₀ hε hε₁

/-- Section 6.3, the change of the normalization at one graph. With the graphs of the transition
parametrized by `r = s / ε²`, the outgoing array at `s = ε² r` relative to the comparison `ref₂` is
the diagonal multiple of the transition array at `r` relative to `ref₁`, plus the outgoing array of
`ref₁` relative to `ref₂`. Here `ε ≠ 0`, the height is smooth, and `U`, `ref₁`, `ref₂` are
differentiable at the point. -/
theorem outerExactArray_outgoing_eq {ε J : ℝ} (hε : ε ≠ 0) (Ω : Angles)
    {height U ref₁ ref₂ : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (r : ℝ) (z : Angles × Space)
    (hU : DifferentiableAt ℝ U (height (ε ^ 2 * r, z), z))
    (h₁ : DifferentiableAt ℝ ref₁ (height (ε ^ 2 * r, z), z))
    (h₂ : DifferentiableAt ℝ ref₂ (height (ε ^ 2 * r, z), z)) (i : Fin 6) :
    outerExactArray .outgoing ε J Ω height U ref₂ (ε ^ 2 * r) z i =
      outerExactRowFactor ε i * outerExactArray .transition ε J Ω
        (outerExactTransitionHeight ε height) U ref₁ r z i +
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * r) z i := by
  let x : Phys := (ε ^ 2 * r, z)
  let x' : Phys := (r, z)
  let P := outerExactPotential .outgoing ε height
  have hΦ : DifferentiableAt ℝ (fun s : Phys ↦ (height s, s.2)) x :=
    (hh.differentiable (by simp) x).prodMk differentiableAt_snd
  have hdP {f g : Phys → ℝ} (hf : DifferentiableAt ℝ f (height x, x.2))
      (hg : DifferentiableAt ℝ g (height x, x.2)) : DifferentiableAt ℝ (P f g) x :=
    ((hf.sub hg).comp x hΦ).const_mul _
  -- the potentials
  have hsplit : P U ref₂ = fun s ↦ P U ref₁ s + P ref₁ ref₂ s := by
    funext s
    simp only [P, outerExactPotential, Pi.sub_apply]
    ring
  have htr : outerExactPotential .transition ε (outerExactTransitionHeight ε height) U ref₁ =
      fun s ↦ -(ε ^ 3)⁻¹ * P U ref₁ (ε ^ 2 * s.1, s.2) := by
    funext s
    change (ε ^ 4)⁻¹ * _ = -(ε ^ 3)⁻¹ * ((-ε)⁻¹ * _)
    rw [← mul_assoc]
    congr 1
    field_simp
  have hS : HasFDerivAt (fun s : Phys ↦ ((ε ^ 2 * s.1, s.2) : Phys))
      ((ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) x' :=
    (hasFDerivAt_fst.const_mul (ε ^ 2)).prodMk hasFDerivAt_snd
  -- the tangential derivatives
  have hgrad (j : Fin 4) : acousticPhysicalSectionGradient J Ω
      (outerExactPotential .transition ε (outerExactTransitionHeight ε height) U ref₁) x' j =
      -(ε ^ 3)⁻¹ * acousticPhysicalSectionGradient J Ω (P U ref₁) x j := by
    have hd := ((hdP hU h₁).hasFDerivAt.comp x' hS).const_mul (-(ε ^ 3)⁻¹)
    simp only [acousticPhysicalSectionGradient]
    rw [htr]
    change fderiv ℝ (fun s ↦ -(ε ^ 3)⁻¹ * (P U ref₁ ∘ fun s : Phys ↦ (ε ^ 2 * s.1, s.2)) s) x' _ = _
    rw [hd.fderiv]
    have hz : (acousticPhysicalSectionGenerators J Ω x'.2.2 j.succ).1 = 0 :=
      Fin.cases rfl (fun _ ↦ rfl) j
    change -(ε ^ 3)⁻¹ * fderiv ℝ (P U ref₁) x
      (ε ^ 2 * (acousticPhysicalSectionGenerators J Ω x'.2.2 j.succ).1,
        (acousticPhysicalSectionGenerators J Ω x'.2.2 j.succ).2) = _
    rw [hz, mul_zero, ← hz]
  have hgrad₂ (j : Fin 4) : acousticPhysicalSectionGradient J Ω (P U ref₂) x j =
      acousticPhysicalSectionGradient J Ω (P U ref₁) x j +
        acousticPhysicalSectionGradient J Ω (P ref₁ ref₂) x j := by
    simp only [acousticPhysicalSectionGradient]
    rw [hsplit, fderiv_fun_add (hdP hU h₁) (hdP h₁ h₂)]
    rfl
  -- the velocity
  have hvel : outerExactVelocity .outgoing ε height U ref₂ x = -ε ^ 2 *
      outerExactVelocity .transition ε (outerExactTransitionHeight ε height) U ref₁ x' +
        outerExactVelocity .outgoing ε height ref₁ ref₂ x := by
    have e₁ : fderiv ℝ (U - ref₂) (height x, x.2) =
        fderiv ℝ (U - ref₁) (height x, x.2) + fderiv ℝ (ref₁ - ref₂) (height x, x.2) := by
      rw [fderiv_sub hU h₂, fderiv_sub hU h₁, fderiv_sub h₁ h₂]
      abel
    change (1 : ℝ)⁻¹ * (2 * fderiv ℝ (U - ref₂) (height x, x.2) _) = -ε ^ 2 *
      ((-ε ^ 2)⁻¹ * (2 * fderiv ℝ (U - ref₁) (height x, x.2) _)) +
        (1 : ℝ)⁻¹ * (2 * fderiv ℝ (ref₁ - ref₂) (height x, x.2) _)
    rw [e₁, ← mul_assoc (-ε ^ 2), mul_inv_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hε)), add_apply]
    ring
  have hε₃ : -ε ^ 3 * -(ε ^ 3)⁻¹ = 1 := by field_simp
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · change P U ref₂ x = -ε ^ 3 * outerExactPotential .transition ε
      (outerExactTransitionHeight ε height) U ref₁ x' + P ref₁ ref₂ x
    rw [hsplit, htr]
    change _ = -ε ^ 3 * (-(ε ^ 3)⁻¹ * P U ref₁ x) + _
    rw [← mul_assoc, hε₃, one_mul]
  · change outerExactVelocity .outgoing ε height U ref₂ x +
        ε ^ 4 * acousticPhysicalSectionGradient J Ω (P U ref₂) x 0 =
      -ε ^ 2 * (outerExactVelocity .transition ε (outerExactTransitionHeight ε height) U ref₁ x' +
        ε ^ 5 * acousticPhysicalSectionGradient J Ω (outerExactPotential .transition ε
          (outerExactTransitionHeight ε height) U ref₁) x' 0) +
      (outerExactVelocity .outgoing ε height ref₁ ref₂ x +
        ε ^ 4 * acousticPhysicalSectionGradient J Ω (P ref₁ ref₂) x 0)
    rw [hvel, hgrad₂, hgrad]
    field_simp
    ring
  · have hf : outerExactRowFactor ε i.succ.succ = -ε ^ 3 :=
      ite_eq_right fun h ↦ (Fin.succ_ne_zero i) (Fin.succ_injective _ h)
    rw [hf]
    change finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω (P U ref₂) x i =
      -ε ^ 3 * (finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω
        (outerExactPotential .transition ε (outerExactTransitionHeight ε height) U ref₁) x' i) +
      finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω (P ref₁ ref₂) x i
    rw [hgrad₂, hgrad]
    field_simp

end NLW
