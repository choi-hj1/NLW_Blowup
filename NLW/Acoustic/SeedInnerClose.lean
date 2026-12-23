module

public import NLW.Acoustic.SeedInnerActual
public import NLW.Acoustic.SeedSourceActualPotential
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.SeedSourceActualBase
public import NLW.Acoustic.SeedSourceActualShell
import NLW.Acoustic.OuterExactGerm
import NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingSeedBase
import all NLW.Acoustic.GraphTrialSeedBackground
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The seed and the comparison potential near the first graph

Sections 4.2 and 6.1. The seed is the sum of the radial background, of the approximation with the
layer potential, and of `ε / 2` times a field in the ball. Near the graphs with radii between the
two tapers of the layer the sum of the first two is the comparison potential of the transition, over
the sphere. So the words of the difference of the seed phase and the comparison potential are there
the words of `ε / 2` times the field, under the hypotheses of `exists_seedInner_seed_word`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space
local notation "Slow" => Angles × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- A letter is tangent to the sphere: the derivative of the projection of the direction to the
sphere fixes it. -/
private theorem fderiv_retract_velocity {z : Phys} (hz : ‖z.2.2‖ = 1) (J : ℝ) (l : MixedLetter) :
    HasFDerivAt (fun z : Phys ↦ ((z.1, (z.2.1, (sphereNormalize z.2.2 : Space))) : Phys))
      (fderiv ℝ (fun z : Phys ↦ ((z.1, (z.2.1, (sphereNormalize z.2.2 : Space))) : Phys)) z) z ∧
    fderiv ℝ (fun z : Phys ↦ ((z.1, (z.2.1, (sphereNormalize z.2.2 : Space))) : Phys)) z (dampingVelocity J l z) =
      dampingVelocity J l z := by
  have hy : z.2.2 ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hn : (sphereNormalize z.2.2 : Space) = z.2.2 := by
    rw [coe_sphereNormalize_of_ne_zero hy, hz, inv_one, one_smul]
  have h₁ : HasFDerivAt (fun z : Phys ↦ z.2.2) ((ContinuousLinearMap.snd ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have h₂ : HasFDerivAt (fun z : Phys ↦ z.2.1) ((ContinuousLinearMap.fst ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.fst ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have h₃ := HasFDerivAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space)) (f := fun z : Phys ↦ z.2.2) z
    (hasFDerivAt_sphereNormalize hy) h₁
  have h₄ := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (h₂.prodMk h₃)
  refine ⟨h₄.differentiableAt.hasFDerivAt, ?_⟩
  refine (DFunLike.congr_fun h₄.fderiv _).trans (Prod.ext rfl (Prod.ext rfl ?_))
  -- The component along the direction vanishes.
  let v : Space := (dampingVelocity J l z).2.2
  have h₅ : ⟪z.2.2, v⟫ = 0 := by
    rcases l with _ | i | i
    · exact inner_zero_right _
    · exact inner_zero_right _
    · have h (j : Fin 3) : ⟪z.2.2, EuclideanSpace.basisFun (Fin 3) ℝ j⟫ = z.2.2 j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
        simp
      change ⟪z.2.2, J⁻¹ • (z.2.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        z.2.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i)⟫ = 0
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h, h,
        mul_comm (z.2.2 i), sub_self, mul_zero]
  change ‖z.2.2‖⁻¹ • (v - ⟪(sphereNormalize z.2.2 : Space), v⟫ • (sphereNormalize z.2.2 : Space)) = v
  rw [hn, h₅, zero_smul, sub_zero, hz, inv_one, one_smul]

/-- A function of class `C^n` at a point over the sphere which vanishes over the sphere near this
point has vanishing words through order `n` there, since all letters are tangent to the sphere. -/
theorem seedInner_word_eq_zero {D : Phys → ℝ} {n : ℕ} {z₀ : Phys} (hs : ContDiffAt ℝ n D z₀)
    (h : ∀ᶠ z in 𝓝 z₀, ‖z.2.2‖ = 1 → D z = 0) (J : ℝ) (w : List MixedLetter) (hw : w.length ≤ n) :
    ∀ᶠ z in 𝓝 z₀, ‖z.2.2‖ = 1 → dampingAmbientWord J D w z = 0 := by
  induction w with
  | nil => exact h
  | cons l w ih =>
    have hw' : w.length + 1 ≤ n := by simpa only [List.length_cons] using hw
    filter_upwards [(ih (by omega)).eventually_nhds, hs.eventually (by simp)] with z hz hsz hz₁
    let P : Phys → Phys := fun z ↦ (z.1, (z.2.1, (sphereNormalize z.2.2 : Space)))
    let F : Phys → ℝ := dampingAmbientWord J D w
    have hy : z.2.2 ≠ 0 := norm_ne_zero_iff.mp (hz₁.trans_ne one_ne_zero)
    have hPz : P z = z := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (sphereNormalize z.2.2 : Space) = z.2.2
      rw [coe_sphereNormalize_of_ne_zero hy, hz₁, inv_one, one_smul]
    obtain ⟨hP, hv⟩ := fderiv_retract_velocity hz₁ J l
    have hF : DifferentiableAt ℝ F z := (contDiffAt_outerExactWord hsz w (m := 1) hw').differentiableAt (by simp)
    have h₁ : F ∘ P =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have h₂ : Tendsto P (𝓝 z) (𝓝 z) := by
        have := hP.continuousAt.tendsto
        change Tendsto P (𝓝 z) (𝓝 (P z)) at this
        rwa [hPz] at this
      filter_upwards [h₂.eventually hz] with x hx
      exact hx (mem_sphere_zero_iff_norm.mp (sphereNormalize x.2.2).2)
    have hF' : HasFDerivAt F (fderiv ℝ F z) (P z) := by
      rw [hPz]
      exact hF.hasFDerivAt
    have h₂ := (hF'.comp z hP).fderiv
    rw [h₁.fderiv_eq] at h₂
    have h₃ := DFunLike.congr_fun h₂ (dampingVelocity J l z)
    change fderiv ℝ F z (dampingVelocity J l z) = 0
    have h₄ : fderiv ℝ (fun _ : Phys ↦ (0 : ℝ)) z (dampingVelocity J l z) = 0 := by simp
    rw [h₄] at h₃
    refine Eq.trans ?_ h₃.symm
    exact (congrArg (fderiv ℝ F z) hv).symm

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

local notation "𝔸" => H.family.atlas.layer M hi ε₀ hM hhi hε₀

/-- The seed of Section 6.1 for the history, the layer potential of the expansion `w` with the
interior taper at `-M₁ log (1/ε)`, the radial background `g` and the field `R` in the ball. -/
@[expose] def seedInnerSeed (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) (M₁ : ℝ) (u : H.Index) (g : ℝ → ℝ) (R : Slow → ℝ) : Cover → ℝ :=
  dampingSeed u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (radialCut u.eps) u.eps
    (seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g)
      (seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u))) R

/-- The radial background which is normalized at `κ = 1` is the one of the history. -/
theorem seedInner_background_eq (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x)
    (hg₁ : g (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1) = radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1) :
    ∀ κ > 0, seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g κ = H.radialPotential u κ := by
  obtain ⟨c₀, h⟩ := H.exists_seedSource_background_const hℓ u hg hge hode
  have h₁ := h 1 one_pos
  have h₂ : H.radialPotential u 1 = 0 := inwardRadialPotential_one _ _ _
  rw [seedRadialPotential, hg₁, sub_self, zero_div, h₂, zero_add] at h₁
  intro κ hκ
  rw [h κ hκ, ← h₁, add_zero]

/-- Sections 4.2 and 6.1, near the first graph. Let `ε` be small, and let `z` be a point over the
sphere on the moving graph over a point `Q` of a chart whose radius lies between the two tapers of
the layer. Then through order `n` the words of the difference of the seed phase and the comparison
potential at `z` are the words of `ε / 2` times the field `R`, if the field is of class `C^n` at the
point. The hypotheses are: the traces have the potential of the history, `3 < hi`, `ε₀ > 0`, `M₁ >
0`, and the radial background is smooth, even, solves the radial equation and is normalized at `κ =
1`. -/
theorem exists_seedInner_seed_word (hT : T.inward = H.potential) (hℓ : 0 < seedTaperEll N Λ aStar) (hhi₃ : 3 < hi)
    (hpos : 0 < ε₀) {M₁ : ℝ} (hM₁ : 0 < M₁) : ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g → (∀ x ≠ 0, HasDerivAt (deriv g) (radialField i.1.alpha x (deriv g x)) x) →
      g (radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1) = radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1 →
      ∀ (R : Slow → ℝ) (n : ℕ) (J : ℝ), ∀ k, (𝔸).base k = i → ∀ Q ∈ (𝔸).dom k, (𝔸).left i + 2 < Q.1.1 → Q.1.1 < hi - 3 / 2 →
        Q.1.1 < -M₁ * Real.log (i.1.eps)⁻¹ + 1 → ∀ z ∈ (𝔸).seedInnerDom k univ, ‖z.2.2‖ = 1 →
          (𝔸).seedInnerChart k z = hs.graph.map k Q →
          ContDiffAt ℝ n (fun z : Phys ↦ R (dampingBallMap i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) z)) z →
          ∀ v : List MixedLetter, v.length ≤ n →
            dampingAmbientWord J (fun z ↦ dampingSeedPhase (H.seedInnerSeed hs hw M₁ i.1 g R) z - H.seedInnerReference hs hw i z) v z =
              dampingAmbientWord J (fun z ↦ i.1.eps / 2 * R (dampingBallMap i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) z)) v z := by
  obtain ⟨e₁, he₁, hsmooth⟩ := hs.exists_seedSourceLayer_smooth hw hM₁ hhi₃ hpos
  obtain ⟨e₂, he₂, hrange⟩ := H.exists_seedInner_range
  refine ⟨min (e₁ / 2) e₂, by positivity, ?_⟩
  intro i hi' g hg hge hode hg₁ R n J k hk Q hQ hQ₁ hQ₂ hQ₃ z hz hz₁ hch hR v hv
  have hi₁ : i.1.eps < e₁ := by
    have := hi'.trans (min_le_left _ _)
    linarith only [this, he₁]
  have hra := hrange i.1 (hi'.trans (min_le_right _ _))
  have hGb := H.seedInner_background_eq hℓ i.1 hg hge hode hg₁
  let U : Cover → ℝ := H.seedSourceSum i.1 (hs.seedSourceLayer hw M₁ i.1)
  let f : Phys → ℝ := fun z ↦ i.1.eps / 2 * R (dampingBallMap i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) z)
  -- The part without the field.
  let D : Phys → ℝ := fun z ↦ H.radialPotential i.1 z.1 + (1 - acousticRamp (radialCut i.1.eps / 4) (radialCut i.1.eps / 2) z.1) *
    seedSourceCover U (z.2.1, z.1, z.2.2) - H.seedInnerReference hs hw i z
  have hκ₁ : |z.1 - 1| ≤ i.1.eps := by
    have h₁ : z.1 = hs.graph.height k Q := congrArg (fun p : Lift ↦ p.1.1) hch
    rw [h₁]
    have := H.abs_seedInner_height_sub_one_le hs hQ
    rwa [hk] at this
  have hκ₂ := abs_le.mp hκ₁
  have hst : i.1.start < 1 := (H.start_mem i.1).2
  have hst₀ : 1 / 2 ≤ i.1.start := (H.start_mem i.1).1
  have hzI : z.1 ∈ Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4) :=
    ⟨by linarith only [hra.1, hκ₂.1], by linarith only [hra.2, hκ₂.2]⟩
  have hκs : i.1.start < z.1 := by linarith only [hzI.1, hst]
  have hκ₀ : 0 < z.1 := by linarith only [hκs, hst₀]
  have hy : z.2.2 ≠ 0 := norm_ne_zero_iff.mp (hz₁.trans_ne one_ne_zero)
  have hIz : ∀ᶠ x : Phys in 𝓝 z, x ∈ (𝔸).seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4)) :=
    (isOpen_seedInnerDom isOpen_Ioo).mem_nhds ⟨hzI, hz.2⟩
  have heq : (fun z ↦ dampingSeedPhase (H.seedInnerSeed hs hw M₁ i.1 g R) z - H.seedInnerReference hs hw i z) =ᶠ[𝓝 z]
      fun z ↦ D z + f z := by
    filter_upwards [hIz] with x hx
    have hx₀ : 0 < x.1 := by linarith only [hx.1.1, hst₀]
    change (seedRadialPotential _ _ g x.1 + (1 - acousticRamp _ _ x.1) * seedSourceCover U (x.2.1, x.1, x.2.2) +
      (i.1.eps / 2) * R (x.2.1, _)) - _ = (H.radialPotential i.1 x.1 + _ * _ - _) + _
    rw [hGb x.1 hx₀]
    change _ = _ + i.1.eps / 2 * R (x.2.1, _)
    ring
  -- Smoothness of the part without the field.
  have hDs : ContDiffAt ℝ ∞ D z := by
    have h₁ : ContDiffAt ℝ ∞ (H.radialPotential i.1) z.1 :=
      (H.radialPotential_contDiffOn hℓ i.1).contDiffAt (Ici_mem_nhds hκs)
    have h₂ : ContDiff ℝ ∞ (acousticRamp (radialCut i.1.eps / 4) (radialCut i.1.eps / 2)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have h₃ : ContDiffAt ℝ ∞ U ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space)) :=
      H.seedSourceSum_contDiffAt hℓ hκs (hsmooth i.1 hi₁ _ _ _).1.self_of_nhds
    have h₄ : ContDiffAt ℝ ∞ (fun x : Phys ↦ (((2 * Real.pi) • x.2.1, x.1, (sphereNormalize x.2.2 : Space)) : Cover)) z := by
      refine (contDiffAt_snd.fst.const_smul (2 * Real.pi)).prodMk (contDiffAt_fst.prodMk ?_)
      exact ContDiffAt.comp (g := fun x : Space ↦ (sphereNormalize x : Space)) (f := fun x : Phys ↦ x.2.2) z
        (contDiffAt_sphereNormalize hy) contDiffAt_snd.snd
    exact ((h₁.comp z contDiffAt_fst).add ((contDiffAt_const.sub (h₂.contDiffAt.comp z contDiffAt_fst)).mul
      (ContDiffAt.comp (g := U) z h₃ h₄))).sub (H.contDiff_seedInnerReference hs hw hℓ i).contDiffAt
  -- It vanishes over the sphere.
  have hlift : (𝔸).chartLift hs.graph.height (hs.seedSourceTrace w M₁) k =ᶠ[𝓝 (hs.graph.map k Q)] hs.graph.seedInnerExt w k := by
    have h₁ := hs.seedSourceTrace_lift_eventuallyEq w M₁ hQ (by
      have : (𝔸).start k + 1 = (𝔸).left i + 2 := by
        rw [SeedTaperWindow.start, (𝔸).lo_eq, hk]
        ring
      rw [this]
      exact hQ₁) (by
        rw [← hk] at hQ₃
        exact hQ₃)
    have h₂ := SeedTaperGraph.seedInnerExt_eventuallyEq (g := hs.graph) hs.speed_le hw hQ (by
      rw [hk]
      linarith only [hQ₁]) (by
        change Q.1.1 < hi - 3 / 2
        exact hQ₂)
    exact h₁.trans h₂.symm
  have hD₀ : ∀ᶠ x in 𝓝 z, ‖x.2.2‖ = 1 → D x = 0 := by
    have hc : ContinuousAt ((𝔸).seedInnerChart k) z := (contDiffAt_seedInnerChart hy).continuousAt
    rw [← hch] at hlift
    filter_upwards [hc.eventually hlift, hIz] with x hx hxI hx₁
    have hxy : x.2.2 ≠ 0 := hxI.2.1
    have hn : (sphereNormalize x.2.2 : Space) = x.2.2 := by
      rw [coe_sphereNormalize_of_ne_zero hxy, hx₁, inv_one, one_smul]
    have hr : acousticRamp (radialCut i.1.eps / 4) (radialCut i.1.eps / 2) x.1 = 0 := by
      have hK : 0 < radialCut i.1.eps := radialCut_pos i.1.eps_pos
      exact acousticRamp_eq_zero (by linarith only [hK]) hxI.1.2.le
    -- The layer potential.
    have hl : hs.seedSourceLayer hw M₁ i.1 ((2 * Real.pi) • x.2.1, x.1, (sphereNormalize x.2.2 : Space)) =
        hs.graph.seedInnerExt w k ((𝔸).seedInnerChart k x) := by
      have hk' : k.1.1 = i.1 := congrArg Subtype.val hk
      have h₁ := (hs.seedSourceLayer_eventuallyEq hw M₁ k ((2 * Real.pi) • x.2.1) x.1 (sphereNormalize x.2.2)
        hxI.2.2.1 (by
          have h₂ : (𝔸).coverPosition k (sphereNormalize x.2.2 : Space) = (𝔸).coverPosition k x.2.2 := by
            rw [coverPosition, coverPosition, sphereNormalize_coe]
          exact hxI.2.2.2)).self_of_nhds
      rw [← hk']
      exact (h₁.trans (seedInner_scaledLift_eq _ _ k x)).trans hx
    have hin : H.seedInnerInward i.1 x = H.radialPotential i.1 x.1 +
        seedInwardCorrection (H.packet i.1) (H.stage i.1 r₀) (incidentLabels hN hΛ) r₀ i.1.eps ((2 * Real.pi) • x.2.1, x.1, x.2.2) :=
      H.seedInnerInward_eq hxI.1.1.le hxI.1.2
    have href : H.seedInnerReference hs hw i x = H.seedInnerInward i.1 x + hs.graph.seedInnerExt w k ((𝔸).seedInnerChart k x) :=
      congrArg (H.seedInnerInward i.1 x + ·) ((hs.graph.seedInnerLayer_spec hs.speed_le hw i).2.2 k hk x ⟨mem_univ _, hxI.2⟩ hx₁)
    have hU : seedSourceCover U (x.2.1, x.1, x.2.2) = seedInwardCorrection (H.packet i.1) (H.stage i.1 r₀) (incidentLabels hN hΛ) r₀ i.1.eps
        ((2 * Real.pi) • x.2.1, x.1, x.2.2) + hs.graph.seedInnerExt w k ((𝔸).seedInnerChart k x) := by
      change seedInwardCorrection _ _ _ _ _ ((2 * Real.pi) • x.2.1, x.1, (sphereNormalize x.2.2 : Space)) + _ = _
      rw [hl, hn]
    change H.radialPotential i.1 x.1 + (1 - acousticRamp _ _ x.1) * seedSourceCover U (x.2.1, x.1, x.2.2) - _ = 0
    rw [hr, hU, href, hin]
    ring
  have hf : ContDiffAt ℝ n f z := contDiffAt_const.mul hR
  have hDn : ContDiffAt ℝ n D z := hDs.of_le (by exact_mod_cast le_top)
  have h₁ := (seedInner_word_eq_zero hDn hD₀ J v hv).self_of_nhds hz₁
  have h₂ := (outerExactWord_congr (J := J) heq v).eq_of_nhds
  have h₃ := (outerExactWord_add_germ (J := J) hDn hf v hv).eq_of_nhds
  rw [h₂, h₃, h₁, zero_add]

end SeedTaperHistory

end NLW
