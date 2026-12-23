module

public import NLW.Acoustic.BaseFamilyOuterFlux
public import NLW.Acoustic.SeedBufferedPatchBounds
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # Slow principal bounds from the mass and the height speed

Section 6.2, (6.9). Of the six conditions in `FiniteAcousticOutgoingSlowPrincipalBounds`, three are
structural: the rescaled clock coefficient `ε b₁ = d_B / 2` is at most `2` whenever the height speed
`d_B = -B_s` is at most `4` in absolute value, and the modified matrix `ℳ` is symmetric and
nonnegative whenever the completed normal mass is nonnegative, which holds along every local
evolution by its margin. The remaining conditions, `A' ≥ s/3`, the bound `4` on the spatial block of
`ℳ` and the transport bound, are the genuine coefficient estimates of (6.9).
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The three coefficient estimates of (6.9) that remain once the clock coefficient and the
nonnegativity of `ℳ` are known: `A' ≥ t/3`, the spatial block of `ℳ` at most `4`, and the transport
components bounded by `C`. -/
@[expose] def FiniteAcousticOutgoingCoefficientEstimates (ε α ℓ γ C t : ℝ)
    (p : FiniteAcousticPoint) : Prop :=
  let P := acousticOuterPhysicalSignedPrincipal .outgoing ε p.speed α ℓ p.height
    (finiteAcousticPointJet .outgoing ε γ p) p.shear (Matrix.of p.frame)
  let M := finiteGraphComplete (shiftedRotationKernel p.sphere) P.2.2
  let N := finiteGraphModifiedMatrix ε (FiniteGraphNormalization.outgoing.eta ε) P.1
    (FiniteGraphNormalization.outgoing.b ε p.speed) P.2.1 M
  t / 3 ≤ P.1 ∧
    (∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) ∧
    (∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * P.2.1 i.succ| ≤ C * Real.sqrt (∑ i : Fin 3, u i ^ 2))

/-- Section 6.2, (6.9): the slow principal bounds follow from the coefficient estimates, a
nonnegative completed mass and a height speed of absolute value at most `4`. -/
theorem finiteAcousticOutgoingSlowPrincipalBounds_of_mass
    {ε α ℓ δ γ C t μ : ℝ} (hε : 0 < ε) (p : FiniteAcousticPoint) (hd : |p.speed| ≤ 4)
    (hμ : 0 ≤ μ)
    (hmass : ∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).1 *ᵥ z))
    (hc : FiniteAcousticOutgoingCoefficientEstimates ε α ℓ γ C t p) :
    FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α ℓ γ C t p := by
  obtain ⟨hA, hS, hT⟩ := hc
  obtain ⟨hsymm, hnonneg⟩ := seedBuffered_modifiedMatrix_nonneg_of_mass .outgoing ε α ℓ δ γ p
    hμ hmass
  exact ⟨hA, outgoing_eps_mul_abs_b_le hε hd, hsymm, hnonneg, hS, hT⟩

/-- The completed mass along a local evolution: the margin `c` bounds the
point coefficients of the actual state from below. -/
theorem FiniteAcousticLocalEvolution.pointMass
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Vec)} {G : List ShiftedAcousticTangentialLetter → ℝ → C(X, Vec)}
    {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) (z : Vec) :
    c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).1 *ᵥ z) := by
  have hdom : ∀ y, ((B t).prodMk (G [] t)) y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun y ↦ ((h.2.2.2.2 t ht).2 y).1
  have he := congrArg Prod.fst
    (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ ((B t).prodMk (G [] t)) hdom x)
  have hm := ((h.2.2.2.2 t ht).2 x).2.1 z
  change c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
    (((B t).prodMk (G [] t)) x)).1 *ᵥ z)
  rw [← he]
  exact hm

/-- Section 6.2, (6.9) along an outgoing cap patch (the field `patch_principal` of
`BaseFamilyOuterSlab`): if the patch background is the cap reading of the physical tensor background
on its region, the height speed is at most `4` in absolute value, the state stays within `r` of the
background, and the coefficient estimates hold at all such states over the region, then the slow
principal bounds hold along the patch on `(ε² R₀, 3/2)`. -/
theorem FiniteAcousticPatchEvolution.slowPrincipalBounds
    {ε α ℓ δ J a C r : ℝ} {hε : 0 < ε} {Ω : ℝ × ℝ} {k : ℕ}
    (P : FiniteAcousticPatchEvolution .outgoing hε.ne' α ℓ δ 0 J Ω a k)
    (hstop : 3 / 2 ≤ P.stop) (pole : UnitSphere) (height reference : Phys → ℝ)
    (hbg : ∀ t ∈ Icc a (3 / 2), ∀ (θ : ℝ × ℝ) (y : UnitSphere), y ∈ P.region →
      P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground pole y
          (acousticPhysicalTensorBackground .outgoing ε J Ω height reference (t, θ, y)))
    (hspeed : ∀ t ∈ Ioo a (3 / 2), ∀ (θ : ℝ × ℝ) (y : UnitSphere), y ∈ P.region →
      |fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0)| ≤ 4)
    (htube : ∀ t ∈ Icc a (3 / 2), ∀ x : X, ‖P.words [] t x‖ ≤ r)
    (hcoef : ∀ t ∈ Ioo a (3 / 2), ∀ (θ : ℝ × ℝ) (y : UnitSphere), y ∈ P.region →
      ∀ u : Vec, ‖u‖ ≤ r →
      FiniteAcousticOutgoingCoefficientEstimates ε α ℓ 0 C t
        (acousticCapBackground pole y
          (acousticPhysicalTensorBackground .outgoing ε J Ω height reference (t, θ, y)), u)) :
    ∀ t ∈ Ioo a (3 / 2), ∀ x : X, x.2 ∈ P.region →
      FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α ℓ 0 C t
        (P.background t x, P.words [] t x) := by
  intro t ht x hx
  have htI : t ∈ Icc a P.stop := ⟨ht.1.le, ht.2.le.trans hstop⟩
  have hmass := P.equation.pointMass htI x
  obtain ⟨⟨u, v⟩, y⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective v
  have hb := hbg t (Ioo_subset_Icc_self ht) (s, s') y hx
  have hw := htube t (Ioo_subset_Icc_self ht) ((s, s'), y)
  have hcoef' := hcoef t ht (s, s') y hx _ hw
  rw [← hb] at hcoef'
  refine finiteAcousticOutgoingSlowPrincipalBounds_of_mass hε _ ?_ P.margin_pos.le
    hmass hcoef'
  change |(P.background t (((s : UnitAddCircle), (s' : UnitAddCircle)), y)).1.1.1.1| ≤ 4
  rw [hb]
  change |-(fderiv ℝ height (t, (s, s'), (y : Space)) (1, (0, 0), 0))| ≤ 4
  rw [abs_neg]
  exact hspeed t ht (s, s') y hx

end NLW
