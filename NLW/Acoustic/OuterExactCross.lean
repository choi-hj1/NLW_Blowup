module

public import NLW.Acoustic.OuterExactSphere
public import NLW.Acoustic.OuterExactHandover
public import NLW.Acoustic.OuterExactRetract
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Tactic.FieldSimp

/-! # Cauchy data of the outgoing interval from the transition

Section 6.3, the solution beyond `s₀` with the initial data furnished by the solution in the layer.
At `s₀ = ε² R₀` the state of the solution through the transition is rewritten in the normalization
`outgoing`, relative to the outgoing comparison. The new potential and velocity are explicit in the
state; no regularity beyond its words is used. The words of the new data in every cap are bounded by
the words of the state and by those of the difference of the two comparison functions. The region of
exactness of the interior solution does not enter.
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

local instance instCompactSpaceUnitSphereOuterExactCross : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The outgoing potential at `s₀ = ε² R₀` furnished by the state `u` of the
transition relative to `ref₁`, now relative to `ref₂`. -/
@[expose] noncomputable def outerExactCrossPotential (ε : ℝ) (height ref₁ ref₂ : Phys → ℝ)
    (u : C(X, Vec)) (x : Phys) : ℝ :=
  -ε ^ 3 * finiteAcousticAmbientLift u x.2 0 +
    outerExactPotential .outgoing ε height ref₁ ref₂ x

/-- The outgoing velocity at `s₀ = ε² R₀` furnished by the state `u`. -/
@[expose] noncomputable def outerExactCrossVelocity (ε : ℝ) (height ref₁ ref₂ : Phys → ℝ)
    (u : C(X, Vec)) (x : Phys) : ℝ :=
  -ε ^ 2 * (finiteAcousticAmbientLift u x.2 1 -
      ε ^ 5 * ((ε ^ 2)⁻¹ * finiteAcousticAmbientLift u x.2 2)) +
    outerExactVelocity .outgoing ε height ref₁ ref₂ x

/-- The diagonal change of row as a linear map. -/
noncomputable def outerExactRowMap (ε : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i ↦ outerExactRowFactor ε i • ContinuousLinearMap.proj i

theorem norm_outerExactRowMap_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖outerExactRowMap ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ ?_
  change ‖outerExactRowFactor ε i * z i‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_outerExactRowFactor_le hε hε₁ i)).trans
    (norm_le_pi_norm z i)

variable {ε α L δ J : ℝ} {Ω : Angles} {hgt height ref₁ ref₂ : Phys → ℝ} {a b μ R₀ : ℝ} {k : ℕ}
  {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

private theorem OuterExactSolution.differentiableAt_lift
    (h : OuterExactSolution .transition ε α L δ J Ω hgt ref₁ a b μ k G V)
    (hJ : J ≠ 0) (hk : 1 ≤ k) (ht : R₀ ∈ Icc a b) (z : Angles × Space) (hz : ‖z.2‖ = 1) :
    DifferentiableAt ℝ (fun z ↦ finiteAcousticAmbientLift (G [] R₀) z 0) z := by
  have hflow (j : Letter) : HasDerivAt
      (fun u ↦ (G [] R₀).comp (finiteAcousticTangentialFlow J j u)) (G [j] R₀) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h.flow_deriv R₀ ht [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) j 0
  have hz₀ : z.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let pr : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (pr.hasFDerivAt.comp _
    (hasFDerivAt_finiteAcousticAmbientLift hJ hz₀ hflow)).differentiableAt

/-- Section 6.3: the array of the furnished potential and velocity at `s₀` is the diagonal multiple
of the state of the transition plus the array of the difference of the two comparison functions. The
gradient components use the gradient constraint of the transition solution. -/
theorem OuterExactSolution.crossArray_eq
    (h : OuterExactSolution .transition ε α L δ J Ω hgt ref₁ a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (ht : R₀ ∈ Icc a b)
    (hh : ContDiff ℝ ∞ height) (href₁ : ContDiff ℝ ∞ ref₁) (href₂ : ContDiff ℝ ∞ ref₂)
    (θ : Angles) (y : UnitSphere) :
    acousticPhysicalInitialArray .outgoing ε J Ω (ε ^ 2 * R₀)
        (outerExactCrossPotential ε height ref₁ ref₂ (G [] R₀))
        (outerExactCrossVelocity ε height ref₁ ref₂ (G [] R₀)) (θ, (y : Space)) =
      outerExactRowMap ε (G [] R₀ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) +
        outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space)) := by
  let x : Phys := (ε ^ 2 * R₀, θ, (y : Space))
  let z : Vec := G [] R₀ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let P := outerExactPotential .outgoing ε height ref₁ ref₂
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hl := h.differentiableAt_lift hJ hk ht (θ, (y : Space)) hyn
  have hP : DifferentiableAt ℝ P x := by
    have h₁ : DifferentiableAt ℝ (fun s : Phys ↦ (height s, s.2)) x :=
      (hh.differentiable (by simp) x).prodMk differentiableAt_snd
    exact ((((href₁.sub href₂).differentiable (by simp)) (height x, x.2)).comp x h₁).const_mul _
  have hlift (i : Fin 6) : finiteAcousticAmbientLift (G [] R₀) (θ, (y : Space)) i = z i := by
    rw [finiteAcousticAmbientLift_unit]
  have hgrad (j : Fin 4) : acousticPhysicalSectionGradient J Ω
      (outerExactCrossPotential ε height ref₁ ref₂ (G [] R₀)) x j =
      -ε ^ 3 * ((finiteGraphWeight ε j)⁻¹ * z j.succ.succ) +
        acousticPhysicalSectionGradient J Ω P x j := by
    have h₁ : HasFDerivAt (fun s : Phys ↦ finiteAcousticAmbientLift (G [] R₀) s.2 0)
        ((fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] R₀) z 0) (θ, (y : Space))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) x :=
      HasFDerivAt.comp (g := fun z ↦ finiteAcousticAmbientLift (G [] R₀) z 0) x
        (show HasFDerivAt _ _ x.2 from hl.hasFDerivAt) hasFDerivAt_snd
    have h₂ := (h₁.const_mul (-ε ^ 3)).fun_add hP.hasFDerivAt
    simp only [acousticPhysicalSectionGradient]
    change fderiv ℝ (fun s : Phys ↦ -ε ^ 3 * finiteAcousticAmbientLift (G [] R₀) s.2 0 + P s) x _ = _
    rw [h₂.fderiv, h.gradient R₀ ht θ y j]
    rfl
  have hw (j : Fin 4) : finiteGraphWeight ε j ≠ 0 := by
    unfold finiteGraphWeight
    split_ifs
    · exact pow_ne_zero 2 hε
    · exact one_ne_zero
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · change -ε ^ 3 * finiteAcousticAmbientLift (G [] R₀) (θ, (y : Space)) 0 + P x =
      -ε ^ 3 * z 0 + P x
    rw [hlift]
  · change -ε ^ 2 * (finiteAcousticAmbientLift (G [] R₀) (θ, (y : Space)) 1 -
        ε ^ 5 * ((ε ^ 2)⁻¹ * finiteAcousticAmbientLift (G [] R₀) (θ, (y : Space)) 2)) +
        outerExactVelocity .outgoing ε height ref₁ ref₂ x +
        ε ^ 4 * acousticPhysicalSectionGradient J Ω
          (outerExactCrossPotential ε height ref₁ ref₂ (G [] R₀)) x 0 =
      -ε ^ 2 * z 1 + (outerExactVelocity .outgoing ε height ref₁ ref₂ x +
        ε ^ 4 * acousticPhysicalSectionGradient J Ω P x 0)
    rw [hgrad, hlift, hlift]
    change -ε ^ 2 * (z 1 - ε ^ 5 * ((ε ^ 2)⁻¹ * z 2)) + _ +
      ε ^ 4 * (-ε ^ 3 * ((ε ^ 2)⁻¹ * z 2) + _) = _
    field_simp
    ring
  · have hf : outerExactRowFactor ε i.succ.succ = -ε ^ 3 :=
      ite_eq_right fun h ↦ (Fin.succ_ne_zero i) (Fin.succ_injective _ h)
    change finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω
        (outerExactCrossPotential ε height ref₁ ref₂ (G [] R₀)) x i =
      outerExactRowFactor ε i.succ.succ * z i.succ.succ +
        finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω P x i
    rw [hgrad, hf, mul_add]
    congr 1
    calc
      _ = -ε ^ 3 * (finiteGraphWeight ε i * (finiteGraphWeight ε i)⁻¹) * z i.succ.succ := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hw i), mul_one]

/-- Section 6.3: the Cauchy data of the outgoing interval in every cap. The state of the transition
at `R₀` has words through order `l` at most `σ`, and so has the array of the difference of the two
comparison functions at `s₀ = ε² R₀`. Then the furnished data satisfy `OuterExactCauchyData` in the
outgoing normalization with bound `C σ`. The constant `C` depends on the retractions of the net and
on the order only, not on `ε` or on `J ≥ 1`. -/
theorem exists_outerExactCauchyData_outgoing {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (l : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε α L δ J : ℝ} {Ω : Angles} {hgt height ref₁ ref₂ : Phys → ℝ}
      {a b μ R₀ σ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
      {d : C(X, Vec)} {d₀ : List Letter → C(X, Vec)},
    0 < ε → ε ≤ 1 → 1 ≤ J → 1 ≤ k → l ≤ k →
    OuterExactSolution .transition ε α L δ J Ω hgt ref₁ a b μ k G V → R₀ ∈ Icc a b →
    ContDiff ℝ ∞ height → ContDiff ℝ ∞ ref₁ → ContDiff ℝ ∞ ref₂ →
    (∀ w : List Letter, w.length ≤ l → ‖G w R₀‖ ≤ σ) →
    (∀ (θ : Angles) (y : UnitSphere), d (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) →
    OuterExactData J σ l d d₀ →
    OuterExactCauchyData .outgoing ε J Ω (ε ^ 2 * R₀)
      (outerExactCrossPotential ε height ref₁ ref₂ (G [] R₀))
      (outerExactCrossVelocity ε height ref₁ ref₂ (G [] R₀)) (C * σ) l ρ := by
  choose C hC hret using fun i ↦ exists_outerExactData_retract (hnet.smooth i) l
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨2 * ∑ i, C i, by positivity, ?_⟩
  intro ε α L δ J Ω hgt height ref₁ ref₂ a b μ R₀ σ k G V d d₀ hε hε₁ hJ hk hlk h ht hh href₁ href₂ hG
    hd hdd
  have hJ₀ : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hstate : OuterExactData J σ l (G [] R₀) (fun w ↦ G w R₀) :=
    ⟨rfl, fun q hq j s ↦ h.flow_deriv R₀ ht q (hq.trans_le hlk) j s, hG⟩
  have hdata := (hstate.clm (outerExactRowMap ε) (norm_outerExactRowMap_le hε.le hε₁)).add hdd
  refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
  · have hl := h.differentiableAt_lift hJ₀ hk ht z hz
    let x : Phys := (ε ^ 2 * R₀, z)
    have h₁ : DifferentiableAt ℝ (fun s : Phys ↦ finiteAcousticAmbientLift (G [] R₀) s.2 0) x :=
      (show DifferentiableAt ℝ _ x.2 from hl).comp x differentiableAt_snd
    have h₂ : DifferentiableAt ℝ (fun s : Phys ↦ (height s, s.2)) x :=
      (hh.differentiable (by simp) x).prodMk differentiableAt_snd
    have h₃ : DifferentiableAt ℝ (outerExactPotential .outgoing ε height ref₁ ref₂) x :=
      (((href₁.sub href₂).differentiable (by simp) (height x, x.2)).comp x h₂).const_mul _
    exact (h₁.const_mul (-ε ^ 3)).fun_add h₃
  · obtain ⟨g, g₀, hg, hgd⟩ := hret i hJ hdata
    refine ⟨g, g₀, fun θ y ↦ ?_, hgd.mono ?_⟩
    · rw [hg, h.crossArray_eq hε.ne' hJ₀ hk ht hh href₁ href₂ θ (ρ i y), ← hd θ (ρ i y)]
      rfl
    · have h₁ := Finset.single_le_sum (f := C) (fun i _ ↦ hC i) (Finset.mem_univ i)
      have h₂ := mul_le_mul_of_nonneg_right h₁ hdd.nonneg
      linarith only [h₂]

end NLW
