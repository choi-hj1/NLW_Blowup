module

public import NLW.Acoustic.BaseFamilySeedInputsPointwise
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits of the trial prescriptions along the smooth core

Section 6.1. The slots of the trial operator are known on smooth arguments. For a fixed trial field,
both prescriptions depend continuously on the first two derivatives of the argument at the point. An
`L²` limit of slots then has the values of the limiting prescription almost everywhere. The interior
residual of a graph is continuous at a point where the graph is `C²` near the point and
nondegenerate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

section Jets

private theorem tendsto_apply {ι E F : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ι → E →L[ℝ] F}
    {A₀ : E →L[ℝ] F} {x : ι → E} {x₀ : E} (hA : Tendsto A l (𝓝 A₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun k ↦ A k (x k)) l (𝓝 (A₀ x₀)) :=
  ((continuous_fst.clm_apply continuous_snd :
    Continuous fun q : (E →L[ℝ] F) × E ↦ q.1 q.2).tendsto (A₀, x₀)).comp (hA.prodMk_nhds hx)

private theorem tendsto_comp {ι E F G : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : ι → F →L[ℝ] G} {A₀ : F →L[ℝ] G} {B : ι → E →L[ℝ] F} {B₀ : E →L[ℝ] F}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun k ↦ (A k).comp (B k)) l (𝓝 (A₀.comp B₀)) :=
  ((continuous_fst.clm_comp continuous_snd :
    Continuous fun q : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ q.1.comp q.2).tendsto (A₀, B₀)).comp
      (hA.prodMk_nhds hB)

/-- The first two derivatives of a composition with a scalar function. -/
theorem seedInputs_comp_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : F → ℝ} {Φ : E → F} {q : E}
    (hh : ContDiffAt ℝ 2 h (Φ q)) (hΦ : ContDiffAt ℝ 2 Φ q) :
    fderiv ℝ (h ∘ Φ) q = (fderiv ℝ h (Φ q)).comp (fderiv ℝ Φ q) ∧
      fderiv ℝ (fderiv ℝ (h ∘ Φ)) q =
        (ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ h (Φ q))).comp (fderiv ℝ (fderiv ℝ Φ) q) +
          ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ Φ q)).comp
            ((fderiv ℝ (fderiv ℝ h) (Φ q)).comp (fderiv ℝ Φ q)) := by
  have hc {p : E} (h1 : ContDiffAt ℝ 2 h (Φ p)) (h2 : ContDiffAt ℝ 2 Φ p) :
      fderiv ℝ (h ∘ Φ) p = (fderiv ℝ h (Φ p)).comp (fderiv ℝ Φ p) :=
    fderiv_comp p (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  refine ⟨hc hh hΦ, ?_⟩
  have he : fderiv ℝ (h ∘ Φ) =ᶠ[𝓝 q] fun p ↦ (fderiv ℝ h (Φ p)).comp (fderiv ℝ Φ p) := by
    filter_upwards [hΦ.continuousAt.eventually (hh.eventually (by simp)),
      hΦ.eventually (by simp)] with p h1 h2
    exact hc h1 h2
  have h1 := (hh.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h2 := (hΦ.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h3 := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun p ↦ fderiv ℝ h (Φ p)) _ q := h1.comp q h3
  rw [he.fderiv_eq]
  exact (h4.clm_comp h2).fderiv

/-- Convergence of the first two derivatives at the image point passes to
compositions with a fixed regular map. -/
theorem seedInputs_tendsto_comp_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℕ → F → ℝ} {h₀ : F → ℝ} {Φ : E → F} {q : E}
    (hh : ∀ k, ContDiffAt ℝ 2 (h k) (Φ q)) (hh₀ : ContDiffAt ℝ 2 h₀ (Φ q))
    (hΦ : ContDiffAt ℝ 2 Φ q)
    (h1 : Tendsto (fun k ↦ fderiv ℝ (h k) (Φ q)) atTop (𝓝 (fderiv ℝ h₀ (Φ q))))
    (h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (h k)) (Φ q)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ h₀) (Φ q)))) :
    Tendsto (fun k ↦ fderiv ℝ (h k ∘ Φ) q) atTop (𝓝 (fderiv ℝ (h₀ ∘ Φ) q)) ∧
      Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (h k ∘ Φ)) q) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (h₀ ∘ Φ)) q)) := by
  rw [(seedInputs_comp_jet hh₀ hΦ).1, (seedInputs_comp_jet hh₀ hΦ).2]
  simp only [fun k ↦ (seedInputs_comp_jet (hh k) hΦ).1, fun k ↦ (seedInputs_comp_jet (hh k) hΦ).2]
  constructor
  · exact tendsto_comp h1 tendsto_const_nhds
  · exact (tendsto_comp (((ContinuousLinearMap.compL ℝ E F ℝ).continuous.tendsto _).comp h1)
      tendsto_const_nhds).add
        (tendsto_comp tendsto_const_nhds (tendsto_comp h2 tendsto_const_nhds))

/-- The linear part of the clock orbit. -/
@[expose] def seedInputsOrbitMap (ε : ℝ) (Ω : Angles) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (ε⁻¹ • Ω)).prod (ContinuousLinearMap.snd ℝ ℝ Space)

/-- The jets of a field on the clock orbit through a point. -/
theorem seedInputsOrbit_jet {ε : ℝ} {Ω : Angles} {f : Slow → ℝ} {z : Slow}
    (hf : ContDiffAt ℝ 2 f z) :
    let S := seedInputsOrbitMap ε Ω
    fderiv ℝ (seedInputsOrbit ε Ω f z.1) (0, z.2) = (fderiv ℝ f z).comp S ∧
      fderiv ℝ (fderiv ℝ (seedInputsOrbit ε Ω f z.1)) (0, z.2) =
        ((ContinuousLinearMap.compL ℝ ST Slow ℝ).flip S).comp ((fderiv ℝ (fderiv ℝ f) z).comp S) := by
  intro S
  let Φ : ST → Slow := fun q ↦ S q + (z.1, 0)
  have hΦ : seedInputsOrbit ε Ω f z.1 = f ∘ Φ := by
    funext q
    change f (q.1 • (ε⁻¹ • Ω) + z.1, q.2) = f (q.1 • (ε⁻¹ • Ω) + z.1, q.2 + 0)
    rw [add_zero]
  have hz : Φ (0, z.2) = z := by
    change ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, z.2 + 0) = z
    rw [zero_smul, zero_add, add_zero]
  have hd : fderiv ℝ Φ = fun _ ↦ S := funext fun q ↦ (S.hasFDerivAt.add_const _).fderiv
  have hc : ContDiffAt ℝ 2 Φ (0, z.2) := (S.contDiff.add contDiff_const).contDiffAt
  obtain ⟨h1, h2⟩ := seedInputs_comp_jet (hz.symm ▸ hf) hc
  rw [hΦ, h1, h2, hz, hd]
  refine ⟨rfl, ?_⟩
  rw [show fderiv ℝ (fun _ : ST ↦ S) (0, z.2) = 0 from (hasFDerivAt_const S _).fderiv,
    ContinuousLinearMap.comp_zero, zero_add]

end Jets

section Frames

variable {ι : Type*} {l : Filter ι}

/-- The interior first jet is continuous in the first derivative and the point. -/
theorem seedInputs_tendsto_interior_first (b : OrthonormalBasis (Fin 3) ℝ Space)
    {g : ι → ST → ℝ} {g₀ : ST → ℝ} {z : ι → ST} {z₀ : ST} (hz : Tendsto z l (𝓝 z₀))
    (h1 : Tendsto (fun k ↦ fderiv ℝ (g k) (z k)) l (𝓝 (fderiv ℝ g₀ z₀))) :
    Tendsto (fun k ↦ acousticInteriorCartesianFirst b (g k) (z k)) l
      (𝓝 (acousticInteriorCartesianFirst b g₀ z₀)) := by
  have hE (i : Fin 3) : Tendsto (fun k ↦ interiorHyperbolicFrameMap (z k).2 (b i)) l
      (𝓝 (interiorHyperbolicFrameMap z₀.2 (b i))) :=
    (((contDiff_interiorHyperbolicFrameMap (n := 0)).continuous.clm_apply
      continuous_const).tendsto z₀.2).comp ((continuous_snd.tendsto z₀).comp hz)
  exact (tendsto_apply h1 tendsto_const_nhds).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_apply h1 (tendsto_const_nhds.prodMk_nhds (hE i)))

/-- The interior second jet is continuous in the first two derivatives and
the point. -/
theorem seedInputs_tendsto_interior_second (b : OrthonormalBasis (Fin 3) ℝ Space)
    {g : ι → ST → ℝ} {g₀ : ST → ℝ} {z : ι → ST} {z₀ : ST} (hz : Tendsto z l (𝓝 z₀))
    (h1 : Tendsto (fun k ↦ fderiv ℝ (g k) (z k)) l (𝓝 (fderiv ℝ g₀ z₀)))
    (h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (g k)) (z k)) l (𝓝 (fderiv ℝ (fderiv ℝ g₀) z₀))) :
    Tendsto (fun k ↦ acousticInteriorCartesianSecond b (g k) (z k)) l
      (𝓝 (acousticInteriorCartesianSecond b g₀ z₀)) := by
  have hx : Tendsto (fun k ↦ (z k).2) l (𝓝 z₀.2) := (continuous_snd.tendsto z₀).comp hz
  have hE (i : Fin 3) : Tendsto (fun k ↦ interiorHyperbolicFrameMap (z k).2 (b i)) l
      (𝓝 (interiorHyperbolicFrameMap z₀.2 (b i))) :=
    (((contDiff_interiorHyperbolicFrameMap (n := 0)).continuous.clm_apply
      continuous_const).tendsto z₀.2).comp hx
  have hΓ (i j : Fin 3) : Tendsto (fun k ↦ interiorHyperbolicConnection (z k).2
      (interiorHyperbolicFrameMap (z k).2 (b i)) (interiorHyperbolicFrameMap (z k).2 (b j))) l
      (𝓝 (interiorHyperbolicConnection z₀.2 (interiorHyperbolicFrameMap z₀.2 (b i))
        (interiorHyperbolicFrameMap z₀.2 (b j)))) := by
    simp only [interiorHyperbolicConnection, interiorHyperbolicMetric_frameMap]
    exact hx.const_smul _
  have hs (i : Fin 3) : Tendsto (fun k ↦ ((0 : ℝ), interiorHyperbolicFrameMap (z k).2 (b i))) l
      (𝓝 ((0 : ℝ), interiorHyperbolicFrameMap z₀.2 (b i))) :=
    tendsto_const_nhds.prodMk_nhds (hE i)
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      (tendsto_apply (tendsto_apply h2 (hs i)) (hs j)).sub
        (tendsto_apply h1 (tendsto_const_nhds.prodMk_nhds (hΓ i j)))
  · exact tendsto_pi_nhds.mpr fun i ↦ tendsto_apply (tendsto_apply h2 tendsto_const_nhds) (hs i)
  · exact tendsto_apply (tendsto_apply h2 tendsto_const_nhds) tendsto_const_nhds

/-- The scaled section jet is continuous in the first two derivatives. -/
theorem seedInputs_tendsto_outer_jet {J a κ : ℝ} {y : UnitSphere}
    (e : OrthonormalBasis (Fin 3) ℝ Space) {G : ι → Chart → ℝ} {G₀ : Chart → ℝ}
    (h1 : Tendsto (fun k ↦ fderiv ℝ (G k) (a, κ, (y : Space))) l
      (𝓝 (fderiv ℝ G₀ (a, κ, (y : Space)))))
    (h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (G k)) (a, κ, (y : Space))) l
      (𝓝 (fderiv ℝ (fderiv ℝ G₀) (a, κ, (y : Space))))) :
    Tendsto (fun k ↦ acousticOuterFirst (scaledAcousticGraphJet J (G k) a κ y e)) l
        (𝓝 (acousticOuterFirst (scaledAcousticGraphJet J G₀ a κ y e))) ∧
      Tendsto (fun k ↦ acousticOuterSecond (scaledAcousticGraphJet J (G k) a κ y e)) l
        (𝓝 (acousticOuterSecond (scaledAcousticGraphJet J G₀ a κ y e))) := by
  have hD (w : Chart) := tendsto_apply h1 (tendsto_const_nhds (x := w))
  have hB (w w' : Chart) := tendsto_apply (tendsto_apply h2 (tendsto_const_nhds (x := w)))
    (tendsto_const_nhds (x := w'))
  constructor
  · exact ((hD _).const_mul 2).prodMk_nhds ((hD _).prodMk_nhds
      (((hD _).const_mul _).prodMk_nhds ((hD _).const_mul _)))
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · exact (hB _ _).const_mul 2
    · exact (hB _ _).const_mul 2
    · exact hB _ _
    · exact (hB _ _).const_mul _
    · exact (hB _ _).const_mul _
    · exact (hB _ _).const_mul _
    · exact (hB _ _).const_mul _
    · exact ((hB _ _).sub ((hD _).const_mul _)).const_mul _
    · exact ((hB _ _).sub ((hD _).const_mul _)).const_mul _
    · exact ((hB _ _).sub ((hD _).const_mul _)).const_mul _

end Frames

section Operators

/-- The nondegenerate first jets of the interior equation. -/
@[expose] def seedInputsDomain : Set (SeedFirstJet 3) := {p | seedSpacelike p ≠ 0 ∧ seedSlope p ≠ 0}

theorem isOpen_seedInputsDomain : IsOpen seedInputsDomain := by
  have h1 : Continuous (seedSpacelike (n := 3)) := by unfold seedSpacelike; fun_prop
  have h2 : Continuous (seedSlope (n := 3)) := by unfold seedSlope; fun_prop
  exact (isOpen_ne.preimage h1).inter (isOpen_ne.preimage h2)

theorem contDiffOn_seedTensor (α : ℝ) :
    ContDiffOn ℝ ∞ (seedTensor (n := 3) α) seedInputsDomain := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hW, hw⟩ := hp
  have dW : ContDiffAt ℝ ∞ (seedSpacelike (n := 3)) p := by unfold seedSpacelike; fun_prop
  have dw : ContDiffAt ℝ ∞ (seedSlope (n := 3)) p := by unfold seedSlope; fun_prop
  have hw₂ : seedSlope p ^ 2 ≠ 0 := pow_ne_zero 2 hw
  unfold seedTensor
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
    fun_prop (disch := assumption)
  · refine contDiffAt_pi.2 fun i ↦ ?_
    fun_prop (disch := assumption)
  · fun_prop (disch := assumption)

/-- Section 6.1: on a nondegenerate segment the physical trial operator is continuous in the
argument jets. -/
theorem seedInputs_tendsto_trialOperator {ι : Type*} {l : Filter ι} {α c : ℝ}
    {p v q₀ : SeedFirstJet 3} (H : SeedHessianJet 3) {K₀ : SeedHessianJet 3}
    {q : ι → SeedFirstJet 3} {K : ι → SeedHessianJet 3}
    (hseg : (p, v) ∈ seedChirpSegmentDomain seedInputsDomain c)
    (hq : Tendsto q l (𝓝 q₀)) (hK : Tendsto K l (𝓝 K₀)) :
    Tendsto (fun k ↦ seedTrialOperator α c p v (q k) H (K k)) l
      (𝓝 (seedTrialOperator α c p v q₀ H K₀)) := by
  let F : SeedFirstJet 3 → ℝ := fun p ↦ seedContract H (seedTensor α p)
  have hF : ContDiffOn ℝ ∞ F seedInputsDomain :=
    (seedContract H).contDiff.comp_contDiffOn (contDiffOn_seedTensor α)
  have he (q : SeedFirstJet 3) :
      (∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p v c t) q)) =
        seedChirpAverage F c (p, v) q := by
    rw [seedChirpAverage_apply isOpen_seedInputsDomain hF hseg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hW, hw⟩ := hseg t ht
    have hd := ((contDiffOn_seedTensor α).contDiffAt
      (isOpen_seedInputsDomain.mem_nhds (hseg t ht))).differentiableAt (by simp)
    change seedContract H (seedTensorVariation α (p + t • (c • v)) q) =
      fderiv ℝ F (p + t • (c • v)) q
    rw [show fderiv ℝ F (p + t • (c • v)) = _ from
      ((seedContract H).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_seedTensor_apply hW hw]
  simp only [seedTrialOperator, he]
  have hc : Continuous fun K : SeedHessianJet 3 ↦
      seedContract K (seedTensor α (seedJetSegment p v c 1)) := by
    simp only [seedContract_apply]
    fun_prop
  exact ((hc.tendsto K₀).comp hK).add (((seedChirpAverage F c (p, v)).continuous.tendsto q₀).comp hq)

/-- The outer trial operator is continuous in the argument jets. -/
theorem seedInputs_tendsto_outerTrialOperator {ι : Type*} {l : Filter ι} {α L κ c : ℝ}
    {p v q₀ : AcousticOuterFirstJet} (H : AcousticOuterSecondJet) {K₀ : AcousticOuterSecondJet}
    {q : ι → AcousticOuterFirstJet} {K : ι → AcousticOuterSecondJet}
    (hq : Tendsto q l (𝓝 q₀)) (hK : Tendsto K l (𝓝 K₀)) :
    Tendsto (fun k ↦ outerSeedTrialOperator α L κ c p v (q k) H (K k)) l
      (𝓝 (outerSeedTrialOperator α L κ c p v q₀ H K₀)) := by
  have hc : Continuous fun K : AcousticOuterSecondJet ↦
      acousticOuterPrincipal α L κ (p + c • v) K := by
    simp only [acousticOuterPrincipal, acousticOuterResidual, ScaledAcousticJet.scaledRhs,
      ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.numeratorA,
      ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa, ScaledAcousticJet.hessGG,
      ScaledAcousticJet.lapG, ScaledAcousticJet.numerator, ScaledAcousticJet.slope,
      ScaledAcousticJet.gradSq, acousticOuterJet, div_eq_mul_inv]
    fun_prop
  exact ((hc.tendsto K₀).comp hK).add (((seedChirpAverage _ c ((κ, p), (0, v))).continuous.tendsto
    (0, q₀)).comp (tendsto_const_nhds.prodMk_nhds hq))

/-- The damped interior residual is continuous at nondegenerate jets. -/
theorem seedInputs_tendsto_residual {ι : Type*} {l : Filter ι} (α δ : ℝ) {p₀ : SeedFirstJet 3}
    {H₀ : SeedHessianJet 3} {p : ι → SeedFirstJet 3} {H : ι → SeedHessianJet 3}
    (hp : Tendsto p l (𝓝 p₀)) (hH : Tendsto H l (𝓝 H₀)) (hd : p₀ ∈ seedInputsDomain) :
    Tendsto (fun k ↦ acousticInteriorResidual α δ (p k) (H k)) l
      (𝓝 (acousticInteriorResidual α δ p₀ H₀)) := by
  have hT : Tendsto (fun k ↦ seedTensor α (p k)) l (𝓝 (seedTensor α p₀)) :=
    ((contDiffOn_seedTensor α).contDiffAt
      (isOpen_seedInputsDomain.mem_nhds hd)).continuousAt.tendsto.comp hp
  have cW : Continuous (seedSpacelike (n := 3)) := by unfold seedSpacelike; fun_prop
  have cw : Continuous (seedSlope (n := 3)) := by unfold seedSlope; fun_prop
  have cC : Continuous (seedContract (n := 3)) := by unfold seedContract; fun_prop
  have hC : Tendsto (fun k ↦ seedContract (H k) (seedTensor α (p k))) l
      (𝓝 (seedContract H₀ (seedTensor α p₀))) :=
    tendsto_apply ((cC.tendsto H₀).comp hH) hT
  have hWw : Tendsto (fun k ↦ seedSpacelike (p k) / seedSlope (p k)) l
      (𝓝 (seedSpacelike p₀ / seedSlope p₀)) :=
    ((cW.tendsto p₀).comp hp).div ((cw.tendsto p₀).comp hp) hd.2
  simp only [acousticInteriorResidual, seedResidual]
  exact (hC.sub tendsto_const_nhds).add (hWw.const_mul _)

end Operators

section Prescriptions

variable {α L K ε δ : ℝ} {Ω : Angles}

/-- Section 6.1: for a fixed trial field the physical prescription is continuous in the derivatives
of the argument. -/
theorem seedInputs_tendsto_ballTrial {g : ℝ → ℝ} (b : OrthonormalBasis (Fin 3) ℝ Space)
    {f h₀ : Slow → ℝ} {h : ℕ → Slow → ℝ} {z : Slow}
    (hseg : (acousticInteriorCartesianFirst b
        (fun q : ST ↦ hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2))
    (hh : ∀ k, ContDiffAt ℝ 2 (h k) z) (hh₀ : ContDiffAt ℝ 2 h₀ z)
    (h1 : Tendsto (fun k ↦ fderiv ℝ (h k) z) atTop (𝓝 (fderiv ℝ h₀ z)))
    (h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (h k)) z) atTop (𝓝 (fderiv ℝ (fderiv ℝ h₀) z))) :
    Tendsto (fun k ↦ seedInputsBallTrial α ε δ Ω g b f (h k) z) atTop
      (𝓝 (seedInputsBallTrial α ε δ Ω g b f h₀ z)) := by
  have o1 : Tendsto (fun k ↦ fderiv ℝ (seedInputsOrbit ε Ω (h k) z.1) (0, z.2)) atTop
      (𝓝 (fderiv ℝ (seedInputsOrbit ε Ω h₀ z.1) (0, z.2))) := by
    rw [(seedInputsOrbit_jet hh₀).1]
    simp only [fun k ↦ (seedInputsOrbit_jet (ε := ε) (Ω := Ω) (hh k)).1]
    exact tendsto_comp h1 tendsto_const_nhds
  have o2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (seedInputsOrbit ε Ω (h k) z.1)) (0, z.2)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (seedInputsOrbit ε Ω h₀ z.1)) (0, z.2))) := by
    rw [(seedInputsOrbit_jet hh₀).2]
    simp only [fun k ↦ (seedInputsOrbit_jet (ε := ε) (Ω := Ω) (hh k)).2]
    exact tendsto_comp tendsto_const_nhds (tendsto_comp h2 tendsto_const_nhds)
  have j1 := seedInputs_tendsto_interior_first b tendsto_const_nhds o1
  have j2 := seedInputs_tendsto_interior_second b tendsto_const_nhds o1 o2
  exact (seedInputs_tendsto_trialOperator _ hseg j1 j2).add
    ((((seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 _ _).continuous.tendsto _).comp
      j1).const_mul δ)

/-- Section 6.1: for a fixed trial field the outer prescription is continuous in the derivatives of
the argument. -/
theorem seedInputs_tendsto_outerTrial (hα : 0 < α) (hL : 0 < L) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (f : Slow → ℝ) {h₀ : Slow → ℝ} {h : ℕ → Slow → ℝ}
    {z : Slow} (hz : z.2 ≠ 0) (hh : ∀ k, ContDiffAt ℝ 2 (h k) z) (hh₀ : ContDiffAt ℝ 2 h₀ z)
    (h1 : Tendsto (fun k ↦ fderiv ℝ (h k) z) atTop (𝓝 (fderiv ℝ h₀ z)))
    (h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (h k)) z) atTop (𝓝 (fderiv ℝ (fderiv ℝ h₀) z))) :
    Tendsto (fun k ↦ seedInputsOuterTrial α L K ε δ Ω Gb P e f (h k) z) atTop
      (𝓝 (seedInputsOuterTrial α L K ε δ Ω Gb P e f h₀ z)) := by
  let κ := seedInputsHeight α L z.2
  let q₀ : Chart := (0, κ, (sphereNormalize z.2 : Space))
  let Φ : Chart → Slow := fun q ↦
    (q.1 • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L q.2.1) • q.2.2)
  have hκ : 0 < κ := seedInputsHeight_pos hα hL z.2
  have hq : Φ q₀ = z := by
    change ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L (seedInputsHeight α L z.2)) •
      (sphereNormalize z.2 : Space)) = z
    rw [zero_smul, zero_add, sinh_radialXi_seedInputsHeight_smul hα hL hz]
  have hΦ : ContDiffAt ℝ 2 Φ q₀ := by
    have hξ : ContDiffAt ℝ 2 (fun q : Chart ↦ radialXi α L q.2.1) q₀ :=
      ContDiffAt.comp (g := radialXi α L) q₀
        ((contDiffAt_radial_xi hα hL hκ).of_le (by simp)) contDiffAt_snd.fst
    exact ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      (hξ.sinh.smul contDiffAt_snd.snd)
  obtain ⟨o1, o2⟩ := seedInputs_tendsto_comp_jet (h := h) (h₀ := h₀) (Φ := Φ) (q := q₀)
    (fun k ↦ hq.symm ▸ hh k) (hq.symm ▸ hh₀) hΦ (hq.symm ▸ h1) (hq.symm ▸ h2)
  obtain ⟨j1, j2⟩ := seedInputs_tendsto_outer_jet (J := nullSphereRadius (α * L)) (a := 0) (κ := κ)
    (y := sphereNormalize z.2) e o1 o2
  exact ((seedInputs_tendsto_outerTrialOperator _ j1 j2).add
    ((((seedChirpCoefficient (outerSeedChirp α L) (ε / 2) 1 1 _ _).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds j1)).const_mul δ)).const_mul (ε / 2)

/-- The interior residual of a graph on the orbit through a point. -/
@[expose] def seedInputsResidual (α ε δ : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (G : Slow → ℝ) (z : Slow) : ℝ :=
  acousticInteriorResidual α δ (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω G z.1) (0, z.2))
    (acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω G z.1) (0, z.2))

/-- The residual is continuous in the angles and the hyperboloid coordinate
at nondegenerate points near which the graph is `C²`. -/
theorem continuousAt_seedInputsResidual (b : OrthonormalBasis (Fin 3) ℝ Space) {G : Slow → ℝ}
    {z : Slow} (hG : ContDiffAt ℝ 2 G z)
    (hnd : acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω G z.1) (0, z.2) ∈
      seedInputsDomain) : ContinuousAt (seedInputsResidual α ε δ Ω b G) z := by
  have hD := (hG.fderiv_right (m := 1) le_rfl)
  have h1 : Tendsto (fderiv ℝ G) (𝓝 z) (𝓝 (fderiv ℝ G z)) := hD.continuousAt
  have h2 : Tendsto (fderiv ℝ (fderiv ℝ G)) (𝓝 z) (𝓝 (fderiv ℝ (fderiv ℝ G) z)) :=
    (hD.fderiv_right (m := 0) le_rfl).continuousAt
  have hev := hG.eventually (by simp)
  have o1 : Tendsto (fun w : Slow ↦ fderiv ℝ (seedInputsOrbit ε Ω G w.1) (0, w.2)) (𝓝 z)
      (𝓝 (fderiv ℝ (seedInputsOrbit ε Ω G z.1) (0, z.2))) := by
    rw [(seedInputsOrbit_jet hG).1]
    refine (tendsto_comp h1 (tendsto_const_nhds (x := seedInputsOrbitMap ε Ω))).congr' ?_
    filter_upwards [hev] with w hw
    exact (seedInputsOrbit_jet hw).1.symm
  have o2 : Tendsto (fun w : Slow ↦ fderiv ℝ (fderiv ℝ (seedInputsOrbit ε Ω G w.1)) (0, w.2)) (𝓝 z)
      (𝓝 (fderiv ℝ (fderiv ℝ (seedInputsOrbit ε Ω G z.1)) (0, z.2))) := by
    rw [(seedInputsOrbit_jet hG).2]
    refine (tendsto_comp tendsto_const_nhds
      (tendsto_comp h2 (tendsto_const_nhds (x := seedInputsOrbitMap ε Ω)))).congr' ?_
    filter_upwards [hev] with w hw
    exact (seedInputsOrbit_jet hw).2.symm
  have hz : Tendsto (fun w : Slow ↦ ((0 : ℝ), w.2)) (𝓝 z) (𝓝 (0, z.2)) :=
    tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto z)
  have j1 := seedInputs_tendsto_interior_first b hz o1
  have j2 := seedInputs_tendsto_interior_second b hz o1 o2
  exact seedInputs_tendsto_residual α δ j1 j2 hnd

end Prescriptions

section AlmostEverywhere

/-- An `L²` limit has the pointwise limit of its representatives on a set
where they converge. -/
theorem seedInputs_ae_eq_of_tendsto {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {t : ℕ → Lp ℝ 2 μ} {t₀ : Lp ℝ 2 μ} (ht : Tendsto t atTop (𝓝 t₀)) {F : ℕ → Y → ℝ}
    {F₀ : Y → ℝ} {S : Set Y} (hF : ∀ k, ∀ᵐ x ∂μ, x ∈ S → t k x = F k x)
    (hlim : ∀ x ∈ S, Tendsto (fun k ↦ F k x) atTop (𝓝 (F₀ x))) :
    ∀ᵐ x ∂μ, x ∈ S → t₀ x = F₀ x := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hF] with x hx hF hxS
  refine tendsto_nhds_unique hx ?_
  simp only [fun k ↦ hF (ns k) hxS]
  exact (hlim x hxS).comp hns.tendsto_atTop

end AlmostEverywhere

end NLW
