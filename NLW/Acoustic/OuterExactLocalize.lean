module

public import NLW.Acoustic.OuterExactPoint
public import NLW.Acoustic.OuterExactSphere
public import NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterDampingReadback
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactSlab
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # A comparison from its bounds at every point

Section 6.2, (6.9). The structure `OuterExactComparison` follows from the bounds of the coefficients
at every point of the closed slab, read in the caps of the fixed net. No bound is integrated, so
that the statement is local.

The results summarized here hold under the hypotheses of `outerExactComparison_of_pointBounds`.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "L'" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Jet" => AcousticJet

local instance instCompactSpaceUnitSphereOuterExactLocalize : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The words of the background of a comparison in a cap at a point of the lifted slab. -/
@[expose] noncomputable def outerExactCapWord (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height reference : Phys → ℝ) (pole : UnitSphere) (ρ : Space → UnitSphere)
    (e : ℝ × (Angles × Space)) (p : List MixedLetter) : FiniteAcousticBackground :=
  dampingAmbientWord J (outerExactCapBackground mode ε J Ω height reference pole ρ) p e

variable {mode : FiniteGraphNormalization} {M p : ℕ} {C : ℝ} {m₀ : ℝ → ℝ}
  {lam tau w σ ε α L J : ℝ} {Ω : Angles} {height reference : Phys → ℝ} {a b c s₀ Ctr : ℝ} {n : ℕ}
  {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}

/-- The coefficient bounds in one cap from the bounds at its points. -/
private theorem exists_reference_of_pointBounds {pole : UnitSphere} {ρ : Space → UnitSphere}
    {Λ r : ℝ} (hε : ε ≠ 0) (hr : 0 ≤ r)
    (hF : ContDiff ℝ ∞ (outerExactCapBackground mode ε J Ω height reference pole ρ))
    (hFp : DampingPeriodic (outerExactCapBackground mode ε J Ω height reference pole ρ))
    (h : ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere),
      OuterExactPointBounds mode M C (m₀ t) Λ lam tau w r σ s₀ Ctr ε α L J Ω
        (outerExactCapWord mode ε J Ω height reference pole ρ (t, (θ, (y : Space)))))
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCapBackground mode ε J Ω height reference pole ρ (t, (θ, y))) :
    ∃ (bg : Jet FiniteAcousticBackground) (A₀ Rr : Jet Mat) (S₀ : L' → Jet Mat) (f₀ : Jet Vec),
      OuterExactReference mode M C m₀ Λ lam tau w r σ ε α L 0 0 J Ω B a b bg A₀ Rr S₀ f₀ := by
  let F := outerExactCapBackground mode ε J Ω height reference pole ρ
  let Φ := outerExactCoefficients mode ε α L 0 0 Ω
  let bg : Jet FiniteAcousticBackground := fun p t x ↦ dampingDescend (dampingAmbientWord J F p) t x
  have hbg : HasMixedJets 1 J a b M bg :=
    hasMixedJets_dampingDescend J a b (hF.of_le (by exact_mod_cast le_top)) hFp
  have hread (p : List MixedLetter) (t : ℝ) (θ : Angles) (y : UnitSphere) :
      bg p t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCapWord mode ε J Ω height reference pole ρ (t, (θ, (y : Space))) p :=
    (hFp.word p).descend_eq t θ y
  have hbgB (t : ℝ) (x : X) : bg [] t x = B t x := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hread [] t θ y).trans (hB t θ y).symm
  let P : Jet FiniteAcousticPoint := fun p t x ↦ (bg p t x, 0)
  have hP : HasMixedJets 1 J a b M P := fun v hv j t ht x ↦
    (hbg v hv j t ht x).prodMk (hasDerivAt_const _ _)
  let W := finiteAcousticCompositionJet Φ P
  have hWe (p : List MixedLetter) (t : ℝ) (θ : Angles) (y : UnitSphere) :
      W p t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = outerExactPointWord mode ε α L Ω
        (outerExactCapWord mode ε J Ω height reference pole ρ (t, (θ, (y : Space)))) p := by
    change finiteAcousticCompositionJet Φ P p t _ = _
    rw [finiteAcousticCompositionJet_eq_chain]
    refine congrArg (fun u ↦ dampingChain Φ u p) (funext fun q ↦ ?_)
    simp only [P, hread]
  have hz (v : FiniteAcousticBackground) : v + outerExactShift 0 = v := by rw [map_zero, add_zero]
  have h0v : ‖(0 : AcousticOuterFirstJet × AcousticOuterSecondJet)‖ ≤ r := by simpa using hr
  -- The bounds at a point of the slab over the torus and the sphere.
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) (x : X) : ∃ β : List MixedLetter → FiniteAcousticBackground,
      OuterExactPointBounds mode M C (m₀ t) Λ lam tau w r σ s₀ Ctr ε α L J Ω β ∧
        (∀ p, bg p t x = β p) ∧ ∀ p, W p t x = outerExactPointWord mode ε α L Ω β p := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact ⟨_, h t ht θ y, fun p ↦ hread p t θ y, fun p ↦ hWe p t θ y⟩
  have hdom (t : ℝ) (ht : t ∈ Ioo a b) (x : X) (u : Vec) (hu : ‖u‖ ≤ r) :
      (B t x, u) ∈ finiteAcousticPointDomain mode ε α L 0 := by
    obtain ⟨β, hβ, hb, -⟩ := hpt t ht x
    have h₁ := hβ.domain 0 u h0v hu
    rw [hz, ← hb, hbgB] at h₁
    exact h₁
  have hW : HasMixedJets 1 J a b M W := hP.comp fun t ht x ↦ by
    have hd : (bg [] t x, (0 : Vec)) ∈ finiteAcousticPointDomain mode ε α L 0 := by
      rw [hbgB]
      exact hdom t ht x 0 (by simpa using hr)
    exact (contDiffOn_outerExactCoefficients (δ := 0) (Ω := Ω) hε _ hd).contDiffAt
      ((isOpen_finiteAcousticPointDomain mode hε α L 0).mem_nhds hd)
  refine ⟨bg, fun p t x ↦ (W p t x).1, fun p t x ↦ (W p t x).2.2.1,
    fun j p t x ↦ (W p t x).2.1 j, fun p t x ↦ (W p t x).2.2.2, ?_⟩
  refine ⟨hbg, fun t _ x ↦ hbgB t x, fun t ht x q hq ↦ ?_, fun v hv j t ht x ↦ (hW v hv j t ht x).fst,
    fun v hv j t ht x ↦ (hW v hv j t ht x).snd.snd.fst,
    fun i v hv j t ht x ↦ hasDerivAt_pi.mp (hW v hv j t ht x).snd.fst i,
    fun v hv j t ht x ↦ (hW v hv j t ht x).snd.snd.snd, fun t ht x ↦ ?_, fun t ht x ↦ ?_,
    fun t ht x j ↦ ?_, fun t ht x q hq ↦ ?_, fun t ht x u hu ↦ hdom t ht x u hu,
    fun t ht x u hu i hi ↦ ?_, fun t ht x u hu z ↦ ?_⟩
  all_goals obtain ⟨β, hβ, hb, hw⟩ := hpt t ht x
  · rw [hb]
    exact hβ.background_le q hq
  · change W [] t x = _
    have h₁ : W [] t x = Φ (P [] t x) := finiteAcousticCompositionJet_nil Φ P t x
    rw [h₁]
    simp only [P, hbgB]
    rfl
  · refine ⟨fun q hq₀ hq ↦ ?_, fun j q hq₀ hq ↦ ?_, fun q hq ↦ ?_, fun j ↦ ?_⟩
    · simp only [hw]
      exact hβ.mass q hq₀ hq
    · simp only [hw]
      exact hβ.flux j q hq₀ hq
    · simp only [hw]
      exact hβ.reaction q hq
    · simp only [hw]
      exact hβ.rotation j
  · simp only [hw]
    exact hβ.angular j
  · simp only [hw]
    exact hβ.residual q hq
  · have h₁ := hβ.derivative_le 0 u h0v hu i hi
    rw [hz, ← hb, hbgB] at h₁
    exact h₁
  · have h₁ := hβ.mass_lower 0 u h0v hu z
    rw [hz, ← hb, hbgB] at h₁
    exact h₁

/-- Section 6.2: a comparison is given by its coefficient bounds at every point of the closed slab,
in the caps of the net. The margin `c` of the tube is any lower bound of `m₀`. -/
theorem outerExactComparison_of_pointBounds (hε : 0 < ε) (hnet : OuterExactNet pole ρ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (href : ContDiff ℝ ∞ reference)
    (hrefp : AcousticPhysicalPeriodic reference) (hc : ∀ t ∈ Icc a b, c ≤ m₀ t)
    (h : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      OuterExactPointBounds mode M C (m₀ t) (ε ^ p)⁻¹ lam tau w (ε ^ p) σ s₀ Ctr ε α L J Ω
        (outerExactCapWord mode ε J Ω height reference (pole i) (ρ i) (t, (θ, (y : Space))))) :
    OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height reference a b c s₀ Ctr pole ρ := by
  have hr : 0 ≤ ε ^ p := pow_nonneg hε.le p
  have h0v : ‖(0 : AcousticOuterFirstJet × AcousticOuterSecondJet)‖ ≤ ε ^ p := by simpa using hr
  have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω hhp hrefp
  have hz (v : FiniteAcousticBackground) : v + outerExactShift 0 = v := by rw [map_zero, add_zero]
  have hnil (i : Fin n) (t : ℝ) (θ : Angles) (y : UnitSphere)
      (hy : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)) :
      outerExactCapWord mode ε J Ω height reference (pole i) (ρ i) (t, (θ, (y : Space))) [] =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)) := by
    simp only [outerExactCapWord, dampingAmbientWord, outerExactCapBackground, hnet.eq_self i y hy]
  refine ⟨hh, hhp, hrate, href, hrefp, fun i B hB ↦ ?_, fun i t ht θ y hy u hu ↦ ?_,
    fun i t ht θ y hy u hu ↦ ?_⟩
  · exact exists_reference_of_pointBounds hε.ne' hr
      (contDiff_outerExactCapBackground hε.ne' hh href hrate (hnet.smooth i) (hnet.mem i))
      (fun t θ y ↦ ⟨congrArg (acousticCapBackground (pole i) (ρ i y))
          (acousticPhysicalPeriodic_firstAngle hper t θ.2 (ρ i y : Space) θ.1),
        congrArg (acousticCapBackground (pole i) (ρ i y))
          (acousticPhysicalPeriodic_secondAngle hper t θ.1 (ρ i y : Space) θ.2)⟩)
      (fun t ht θ y ↦ h i t (Ioo_subset_Icc_self ht) θ y) hB
  · -- The domain and the time matrix do not depend on the cap.
    obtain ⟨i', hi'⟩ := hnet.net y
    have hcap : (y : Space) ∈ acousticSphericalCap (pole i') (1 / 4) :=
      outerExact_ball_subset_cap (pole i') (ρ := 1 / 16) (by norm_num) hi'
    have hp := h i' t ht θ y
    have h₁ := hp.domain 0 u h0v hu
    have h₂ := hp.mass_lower 0 u h0v hu
    rw [hz, hnil i' t θ y hcap] at h₁ h₂
    obtain ⟨hd, hC⟩ := finiteAcousticPointCoefficients_cap_eq (mode := mode) (ε := ε) (α := α)
      (ℓ := L) (δ := 0) (γ := 0) hy hcap
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y))
      (fun u v ↦ acousticPhysicalProfileHessian_symmetric ε J Ω href _ u v) u
    refine ⟨hd.mpr h₁, fun z ↦ ?_⟩
    rw [hC h₁]
    exact (mul_le_mul_of_nonneg_right (hc t ht) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).trans
      (h₂ z)
  · have h₁ := (h i t (Ioo_subset_Icc_self ht) θ y).principal 0 u h0v hu
    rw [hz, hnil i t θ y hy] at h₁
    exact h₁

end NLW
