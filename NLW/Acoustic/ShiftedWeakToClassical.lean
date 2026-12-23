module

public import NLW.Acoustic.ShiftedNormalRegularity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring

/-! # Compact-test recovery of the shifted interior equation

The weak pairing uses Lebesgue volume in the Cartesian hyperboloid chart
and in the two angles. The divergence correction differentiates the
principal columns. The connection and shift contribute lower-order terms.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => (ℝ × ℝ)
local notation "Slow" => (Angles × Space)
local notation "ST" => (ℝ × Space)
local notation "Index" => Option (Fin 3)

local instance shiftedWeakToClassicalInst1 : (volume : Measure Slow).IsAddHaarMeasure := by
  change (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
    (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- The angular direction of the orbit and the constant spatial directions. -/
@[expose] def shiftedInteriorChartDirection (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) : Index → Slow
  | none => (rate, 0)
  | some i => (0, e i)

/-- The spatial hyperboloid frame lifted to the angular product. -/
@[expose] def shiftedInteriorChartFrame (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i : Fin 3) (z : Slow) : Slow :=
  (0, interiorHyperbolicFrameMap z.2 (e i))

/-- The Cartesian columns for the principal contraction. The mixed term is
taken in the angular direction and counts both mixed entries. -/
@[expose] def shiftedInteriorChartColumn (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (M : Slow → SeedHessianJet 3) :
    Index → Slow → Slow
  | none => fun z ↦
      (∑ j, (2 * (M z).2.1 j) • shiftedInteriorChartFrame e j z) +
        (M z).2.2 • ((rate, 0) : Slow)
  | some k => fun z ↦
      ∑ i, (inner ℝ (e k) (interiorHyperbolicFrameMap z.2 (e i))) •
        (∑ j, (M z).1 i j • shiftedInteriorChartFrame e j z)

/-- The graph first jet at the angular chart point. -/
@[expose] def shiftedInteriorChartGraphFirst (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) (z : Slow) : SeedFirstJet 3 :=
  acousticInteriorCartesianFirst e (g z.1) (0, z.2)

/-- The graph second jet at the angular chart point. -/
@[expose] def shiftedInteriorChartGraphSecond (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) (z : Slow) : SeedHessianJet 3 :=
  acousticInteriorCartesianSecond e (g z.1) (0, z.2)

/-- The first- and zeroth-order terms, including the spatial connection. -/
@[expose] def shiftedInteriorChartLower (α δ γ : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Angles → ST → ℝ)
    (u : Slow → ℝ) (z : Slow) : ℝ :=
  let p := shiftedInteriorChartGraphFirst e g z
  let H := shiftedInteriorChartGraphSecond e g z
  let M := seedTensor α p
  let D := fderiv ℝ u z
  let t := D (rate, 0)
  let v := fun i ↦ D (shiftedInteriorChartFrame e i z)
  let S : SeedHessianJet 3 := (0, fun i ↦ -γ * v i, -2 * γ * t + γ ^ 2 * u z)
  acousticInteriorVariation α δ p (t - γ * u z, v) H S -
    ∑ i, ∑ j, D (0, interiorHyperbolicConnection z.2
      (interiorHyperbolicFrameMap z.2 (e i))
      (interiorHyperbolicFrameMap z.2 (e j))) * M.1 i j

/-- The nondivergence expression in the Cartesian hyperboloid chart. -/
@[expose] def shiftedInteriorChartOperator (α δ γ : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Angles → ST → ℝ)
    (u : Slow → ℝ) (z : Slow) : ℝ :=
  let M := fun x ↦ seedTensor α (shiftedInteriorChartGraphFirst e g x)
  (∑ i : Index, fderiv ℝ (fderiv ℝ u) z (shiftedInteriorChartDirection rate e i)
    (shiftedInteriorChartColumn rate e M i z)) + shiftedInteriorChartLower α δ γ rate e g u z

/-- The compact-test integrand after integrating the principal part once. -/
@[expose] def shiftedInteriorWeakIntegrand (α δ γ : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Angles → ST → ℝ)
    (u F φ : Slow → ℝ) (z : Slow) : ℝ :=
  let M := fun x ↦ seedTensor α (shiftedInteriorChartGraphFirst e g x)
  let d := shiftedInteriorChartDirection rate e
  let B := shiftedInteriorChartColumn rate e M
  (shiftedInteriorChartLower α δ γ rate e g u z - F z -
    ∑ i : Index, fderiv ℝ u z (fderiv ℝ (B i) z (d i))) * φ z -
    ∑ i : Index, fderiv ℝ u z (B i z) * fderiv ℝ φ z (d i)

private theorem chartFrame_contDiff (e : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3) :
    ContDiff ℝ 1 (shiftedInteriorChartFrame e i) := by
  exact contDiff_const.prodMk
    ((contDiff_interiorHyperbolicFrameMap.comp contDiff_snd).clm_apply contDiff_const)

private theorem chartColumn_contDiffOn {U : Set Slow} {M : Slow → SeedHessianJet 3}
    (hM : ContDiffOn ℝ 1 M U) (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i : Index) : ContDiffOn ℝ 1 (shiftedInteriorChartColumn rate e M i) U := by
  cases i with
  | none =>
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro j _
      exact (contDiffOn_const.mul (contDiffOn_pi.1 hM.snd.fst j)).smul
        (chartFrame_contDiff e j).contDiffOn
    · exact hM.snd.snd.smul contDiffOn_const
  | some k =>
    apply ContDiffOn.sum
    intro i _
    have hE : ContDiff ℝ 1 (fun z : Slow ↦ interiorHyperbolicFrameMap z.2 (e i)) :=
      (chartFrame_contDiff e i).snd
    have ha : ContDiffOn ℝ 1
        (fun z : Slow ↦ inner ℝ (e k) (interiorHyperbolicFrameMap z.2 (e i))) U :=
      (ContDiff.inner ℝ contDiff_const hE).contDiffOn
    refine ha.smul (ContDiffOn.sum fun j _ ↦ ?_)
    exact (contDiffOn_pi.1 (contDiffOn_pi.1 hM.fst i) j).smul
      (chartFrame_contDiff e j).contDiffOn

private theorem chart_contract_continuousOn {U : Set Slow} {H M : Slow → SeedHessianJet 3}
    (hH : ContinuousOn H U) (hM : ContinuousOn M U) :
    ContinuousOn (fun z ↦ seedContract (H z) (M z)) U := by
  simp only [seedContract_apply]
  exact ((continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    (continuousOn_pi.1 (continuousOn_pi.1 hH.fst i) j).mul
      (continuousOn_pi.1 (continuousOn_pi.1 hM.fst i) j)).add
    (continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_const.mul (continuousOn_pi.1 hH.snd.fst i)).mul
        (continuousOn_pi.1 hM.snd.fst i))).add (hH.snd.snd.mul hM.snd.snd)

private theorem chart_variation_continuousOn {U : Set Slow} {α δ : ℝ}
    {p v : Slow → SeedFirstJet 3} {H S : Slow → SeedHessianJet 3}
    (hp : ContinuousOn p U) (hv : ContinuousOn v U) (hH : ContinuousOn H U)
    (hS : ContinuousOn S U) (hM : ContinuousOn (fun z ↦ seedTensor α (p z)) U)
    (hW₀ : ∀ z ∈ U, seedSpacelike (p z) ≠ 0)
    (hw₀ : ∀ z ∈ U, seedSlope (p z) ≠ 0) :
    ContinuousOn (fun z ↦ acousticInteriorVariation α δ (p z) (v z) (H z) (S z)) U := by
  have hpj (i : Fin 3) := continuousOn_pi.1 hp.snd i
  have hvj (i : Fin 3) := continuousOn_pi.1 hv.snd i
  have hw : ContinuousOn (fun z ↦ seedSlope (p z)) U :=
    continuousOn_const.add hp.fst
  have hW : ContinuousOn (fun z ↦ seedSpacelike (p z)) U :=
    continuousOn_const.sub (continuousOn_finsetSum _ fun i _ ↦ (hpj i).pow 2)
  have hdW : ContinuousOn (fun z ↦ seedSpacelikeVariation (p z) (v z)) U :=
    (continuousOn_finsetSum _ fun i _ ↦ (continuousOn_const.mul (hpj i)).mul (hvj i)).neg
  have hW₂ : ∀ z ∈ U, seedSpacelike (p z) ^ 2 ≠ 0 := fun z hz ↦ pow_ne_zero _ (hW₀ z hz)
  have hw₂ : ∀ z ∈ U, seedSlope (p z) ^ 2 ≠ 0 := fun z hz ↦ pow_ne_zero _ (hw₀ z hz)
  have hV : ContinuousOn (fun z ↦ seedTensorVariation α (p z) (v z)) U := by
    unfold seedTensorVariation
    refine (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_).prodMk
      ((continuousOn_pi.2 fun i ↦ ?_).prodMk ?_)
    · exact (continuousOn_const.mul
        (((((hvj i).mul (hpj j)).add ((hpj i).mul (hvj j))).mul hW).sub
          (((hpj i).mul (hpj j)).mul hdW))).div (hW.pow 2) hW₂
    · exact (continuousOn_const.mul (((hvj i).mul hw).sub ((hpj i).mul hv.fst))).div
        (hw.pow 2) hw₂
    · exact (continuousOn_const.mul
        ((hdW.mul (hw.pow 2)).sub (hW.mul
          ((continuousOn_const.mul hw).mul hv.fst)))).div ((hw.pow 2).pow 2)
        (fun z hz ↦ pow_ne_zero _ (hw₂ z hz))
  unfold acousticInteriorVariation
  exact ((chart_contract_continuousOn hS hM).add (chart_contract_continuousOn hH hV)).add
    (continuousOn_const.mul (((hdW.mul hw).sub (hW.mul hv.fst)).div (hw.pow 2) hw₂))

private theorem chartLower_continuousOn {U : Set Slow} (hU : IsOpen U)
    {α δ γ : ℝ} (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) {u : Slow → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e g) U)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e g) U)
    (hM : ContinuousOn (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) U)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0) :
    ContinuousOn (shiftedInteriorChartLower α δ γ rate e g u) U := by
  have hD := hu.continuousOn_fderiv_of_isOpen hU (by decide : (1 : ℕ∞ω) ≤ 2)
  have ht : ContinuousOn (fun z ↦ fderiv ℝ u z (rate, 0)) U :=
    hD.clm_apply continuousOn_const
  have hv (i : Fin 3) :
      ContinuousOn (fun z ↦ fderiv ℝ u z (shiftedInteriorChartFrame e i z)) U :=
    hD.clm_apply (chartFrame_contDiff e i).continuous.continuousOn
  have hE (i : Fin 3) :
      Continuous (fun z : Slow ↦ interiorHyperbolicFrameMap z.2 (e i)) :=
    (chartFrame_contDiff e i).continuous.snd
  have hx : Continuous (fun z : Slow ↦ z.2) := continuous_snd
  have hden (z : Slow) : 1 + ‖z.2‖ ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  have hconn (i j : Fin 3) : Continuous (fun z : Slow ↦ ((0, interiorHyperbolicConnection
      z.2 (interiorHyperbolicFrameMap z.2 (e i))
      (interiorHyperbolicFrameMap z.2 (e j))) : Slow)) := by
    unfold interiorHyperbolicConnection interiorHyperbolicMetric
    exact continuous_const.prodMk (((((hE i).inner (hE j)).sub
      (((hx.inner (hE i)).mul (hx.inner (hE j))).div
        (continuous_const.add (hx.norm.pow 2)) hden)).neg).smul hx)
  unfold shiftedInteriorChartLower
  dsimp only
  apply ContinuousOn.sub
  · apply chart_variation_continuousOn hp _ hH _ hM hW hw
    · exact (ht.sub (continuousOn_const.mul hu.continuousOn)).prodMk (continuousOn_pi.2 hv)
    · exact continuousOn_const.prodMk ((continuousOn_pi.2 fun i ↦
        continuousOn_const.mul (hv i)).prodMk
        ((continuousOn_const.mul ht).add (continuousOn_const.mul hu.continuousOn)))
  · exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hD.clm_apply (hconn i j).continuousOn).mul
        (continuousOn_pi.1 (continuousOn_pi.1 hM.fst i) j)

private theorem integrable_compact_test {U : Set Slow} (hU : IsOpen U)
    {f φ : Slow → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x ↦ f x * φ x) :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

private theorem integral_chart_columns {ι : Type*} [Fintype ι] {U : Set Slow}
    (hU : IsOpen U) (d : ι → Slow) (B : ι → Slow → Slow) {u q φ : Slow → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hB : ∀ i, ContDiffOn ℝ 1 (B i) U) (hq : ContinuousOn q U)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ z, (q z - ∑ i, fderiv ℝ u z (fderiv ℝ (B i) z (d i))) * φ z -
        ∑ i, fderiv ℝ u z (B i z) * fderiv ℝ φ z (d i)) =
      ∫ z, ((∑ i, fderiv ℝ (fderiv ℝ u) z (d i) (B i z)) + q z) * φ z := by
  let G := fun i z ↦ fderiv ℝ u z (B i z)
  let R := fun z ↦ (∑ i, fderiv ℝ (fderiv ℝ u) z (d i) (B i z)) + q z
  let I := fun i z ↦ fderiv ℝ (G i) z (d i) * φ z
  let J := fun i z ↦ G i z * fderiv ℝ φ z (d i)
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU le_rfl
  have hG (i) : ContDiffOn ℝ 1 (G i) U := hDu.clm_apply (hB i)
  have hR : ContinuousOn R U :=
    (continuousOn_finsetSum _ fun i _ ↦
      (((hDu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        continuousOn_const).clm_apply (hB i).continuousOn)).add hq
  have hI (i) : Integrable (I i) :=
    integrable_compact_test hU
      (((hG i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      hφ.continuous hc hs
  have hJ (i) : Integrable (J i) :=
    integrable_compact_test hU (hG i).continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (d i)) ((tsupport_fderiv_apply_subset ℝ (d i)).trans hs)
  have hparts (i) : (∫ z, J i z) = -(∫ z, I i z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI i) (hJ i)
      (integrable_compact_test hU (hG i).continuousOn hφ.continuous hc hs)
      (fun z hz ↦ ((hG i).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt_one)
      (fun z _ ↦ hφ.differentiable (by simp) z)
  have hterm (i) : (∫ z, I i z + J i z) = 0 := by
    rw [integral_add (hI i) (hJ i), hparts, add_neg_cancel]
  have hsum : Integrable (fun z ↦ ∑ i, (I i z + J i z)) :=
    integrable_finsetSum Finset.univ (f := fun i z ↦ I i z + J i z)
      (fun i _ ↦ (hI i).add (hJ i))
  have hrewrite :
      (fun z ↦ (q z - ∑ i, fderiv ℝ u z (fderiv ℝ (B i) z (d i))) * φ z - ∑ i, J i z) =
      fun z ↦ R z * φ z - ∑ i, (I i z + J i z) := by
    funext z
    have hprod (i) : I i z =
        (fderiv ℝ (fderiv ℝ u) z (d i) (B i z) +
          fderiv ℝ u z (fderiv ℝ (B i) z (d i))) * φ z := by
      by_cases hz : z ∈ U
      · unfold I G
        rw [fderiv_clm_apply ((hDu.contDiffAt (hU.mem_nhds hz)).differentiableAt_one)
          (((hB i).contDiffAt (hU.mem_nhds hz)).differentiableAt_one)]
        simp only [add_apply, ContinuousLinearMap.comp_apply, flip_apply]
        ring
      · simp only [I, image_eq_zero_of_notMem_tsupport (fun hz' ↦ hz (hs hz')), mul_zero]
    simp only [hprod, R, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  change (∫ z, (q z - ∑ i, fderiv ℝ u z (fderiv ℝ (B i) z (d i))) * φ z -
      ∑ i, J i z) = ∫ z, R z * φ z
  rw [hrewrite, integral_sub (integrable_compact_test hU hR hφ.continuous hc hs) hsum,
    integral_finsetSum Finset.univ (f := fun i z ↦ I i z + J i z)
      (fun i _ ↦ (hI i).add (hJ i))]
  simp only [hterm, Finset.sum_const_zero, sub_zero]

private def shiftedSliceLinear (rate : Angles) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)

private theorem shifted_slice_derivatives {rate η : Angles} {x : Space} {u : Slow → ℝ}
    (hu : ContDiffAt ℝ 2 u (η, x)) :
    let L := shiftedSliceLinear rate
    let v := graphTrialBallSlowSlice rate η u
    (∀ a, fderiv ℝ v (0, x) a = fderiv ℝ u (η, x) (L a)) ∧
    (∀ a b, fderiv ℝ (fderiv ℝ v) (0, x) a b =
      fderiv ℝ (fderiv ℝ u) (η, x) (L a) (L b)) := by
  intro L v
  let A : ST → Slow := fun q ↦ L q + (η, 0)
  have hA (q : ST) : HasFDerivAt A L q := L.hasFDerivAt.add_const (η, 0)
  have hA₀ : A (0, x) = (η, x) := by simp [A, L, shiftedSliceLinear]
  have hv : v = u ∘ A := by
    funext q
    simp [v, A, L, shiftedSliceLinear, graphTrialBallSlowSlice]
  have he : fderiv ℝ v =ᶠ[𝓝 (0, x)] fun q ↦ (fderiv ℝ u (A q)).comp L := by
    have hnear₀ : ∀ᶠ p in 𝓝 (A (0, x)), ContDiffAt ℝ 2 u p :=
      hA₀.symm ▸ hu.eventually (by simp)
    have hnear := (hA (0, x)).continuousAt.tendsto.eventually hnear₀
    filter_upwards [hnear] with q hq
    rw [hv, fderiv_comp q (hq.differentiableAt (by simp)) (hA q).differentiableAt,
      (hA q).fderiv]
  constructor
  · intro a
    rw [he.eq_of_nhds, hA₀, ContinuousLinearMap.comp_apply]
  · intro a b
    let P := (ContinuousLinearMap.compL ℝ ST Slow ℝ).flip L
    have hD : DifferentiableAt ℝ (fderiv ℝ u) (A (0, x)) := by
      rw [hA₀]
      exact (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
    have h := P.hasFDerivAt.comp (0, x) (hD.hasFDerivAt.comp (0, x) (hA (0, x)))
    rw [he.fderiv_eq]
    change fderiv ℝ (P ∘ (fderiv ℝ u ∘ A)) (0, x) a b = _
    rw [h.fderiv, hA₀]
    rfl

private theorem shifted_spatial_columns (e : OrthonormalBasis (Fin 3) ℝ Space)
    (rate : Angles) (M : Slow → SeedHessianJet 3) (z : Slow)
    (K : Slow →L[ℝ] Slow →L[ℝ] ℝ) :
    (∑ k : Fin 3, K (shiftedInteriorChartDirection rate e (some k))
      (shiftedInteriorChartColumn rate e M (some k) z)) =
      ∑ i, ∑ j, K (shiftedInteriorChartFrame e i z) (shiftedInteriorChartFrame e j z) *
        (M z).1 i j := by
  let d := fun k : Fin 3 ↦ shiftedInteriorChartDirection rate e (some k)
  let E := fun i ↦ shiftedInteriorChartFrame e i z
  let a := fun k i : Fin 3 ↦ inner ℝ (e k) (interiorHyperbolicFrameMap z.2 (e i))
  let V := fun i ↦ ∑ j, (M z).1 i j • E j
  have hE (i) : (∑ k, a k i • d k) = E i := by
    let J := ContinuousLinearMap.inr ℝ Angles Space
    change (∑ k, a k i • J (e k)) = J (interiorHyperbolicFrameMap z.2 (e i))
    calc
      _ = J (∑ k, a k i • e k) := by simp only [map_sum, map_smul]
      _ = _ := congrArg J (e.sum_repr' (interiorHyperbolicFrameMap z.2 (e i)))
  change (∑ k, K (d k) (∑ i, a k i • V i)) = _
  calc
    _ = ∑ k, ∑ i, a k i * K (d k) (V i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ k, a k i * K (d k) (V i) := Finset.sum_comm
    _ = ∑ i, K (E i) (V i) := by
      apply Finset.sum_congr rfl
      intro i _
      let A : Slow →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (V i)).comp K
      change (∑ k, a k i * A (d k)) = A (E i)
      calc
        _ = A (∑ k, a k i • d k) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := congrArg A (hE i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [V, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The Cartesian chart expression equals the normalized shifted operator
at the corresponding similarity point. -/
theorem shiftedInteriorChartOperator_eq_normalized {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) {u : Slow → ℝ} {η : Angles} {y : Space}
    (hu : ContDiffAt ℝ 2 u (η, similarityToHyperboloid y)) :
    shiftedInteriorChartOperator α δ γ rate e g u (η, similarityToHyperboloid y) =
      shiftedInteriorNormalizedOperator α δ γ ε e (g η) (graphTrialBallSlowSlice rate η u) y := by
  let x := similarityToHyperboloid y
  let z : Slow := (η, x)
  let s : ST := (0, x)
  let f := graphTrialBallSlowSlice rate η u
  let M := fun w ↦ seedTensor α (shiftedInteriorChartGraphFirst e g w)
  let D := fderiv ℝ u z
  let K := fderiv ℝ (fderiv ℝ u) z
  let T : Slow := (rate, 0)
  let E := fun i ↦ shiftedInteriorChartFrame e i z
  let C := fun i j ↦ ((0, interiorHyperbolicConnection x
    (interiorHyperbolicFrameMap x (e i)) (interiorHyperbolicFrameMap x (e j))) : Slow)
  obtain ⟨h₁, h₂⟩ := shifted_slice_derivatives (rate := rate) hu
  have hf₁ (a : ST) : fderiv ℝ f s a = D (shiftedSliceLinear rate a) := h₁ a
  have hf₂ (a b : ST) : fderiv ℝ (fderiv ℝ f) s a b =
      K (shiftedSliceLinear rate a) (shiftedSliceLinear rate b) := h₂ a b
  have hfirst : acousticInteriorCartesianFirst e f s = (D T, fun i ↦ D (E i)) := by
    simp [acousticInteriorCartesianFirst, hf₁, s, z, shiftedSliceLinear, T, E,
      shiftedInteriorChartFrame]
  have hsecond : acousticInteriorCartesianSecond e f s =
      (fun i j ↦ K (E i) (E j) - D (C i j), fun i ↦ K T (E i), K T T) := by
    simp [acousticInteriorCartesianSecond, hf₁, hf₂, s, z, shiftedSliceLinear, T, E, C,
      shiftedInteriorChartFrame]
  have htime : K T (shiftedInteriorChartColumn rate e M none z) =
      (∑ j, (2 * K T (E j)) * (M z).2.1 j) + K T T * (M z).2.2 := by
    change K T ((∑ j, (2 * (M z).2.1 j) • E j) + (M z).2.2 • T) = _
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hs : ContDiffAt ℝ 2 f s := contDiffAt_graphTrialBallSlowSlice hu
  have hp := shiftedInteriorNormalizedOperator_principalPart (γ := γ) (δ := δ)
    hα hε e (g η) f y hs
  change shiftedInteriorNormalizedOperator α δ γ ε e (g η) f y =
    seedContract (acousticInteriorCartesianSecond e f s) (M z) +
      acousticInteriorVariation α δ (shiftedInteriorChartGraphFirst e g z)
        ((acousticInteriorCartesianFirst e f s).1 - γ * f s,
          (acousticInteriorCartesianFirst e f s).2)
        (shiftedInteriorChartGraphSecond e g z)
        (0, fun i ↦ -γ * (acousticInteriorCartesianFirst e f s).2 i,
          -2 * γ * (acousticInteriorCartesianFirst e f s).1 + γ ^ 2 * f s) at hp
  have hf₀ : f s = u z := by simp [f, s, z, graphTrialBallSlowSlice]
  rw [hfirst, hsecond, hf₀] at hp
  rw [hp]
  change (∑ i : Index, K (shiftedInteriorChartDirection rate e i)
    (shiftedInteriorChartColumn rate e M i z)) + shiftedInteriorChartLower α δ γ rate e g u z = _
  rw [Fintype.sum_option]
  change K T (shiftedInteriorChartColumn rate e M none z) +
    (∑ k : Fin 3, K (shiftedInteriorChartDirection rate e (some k))
      (shiftedInteriorChartColumn rate e M (some k) z)) +
      shiftedInteriorChartLower α δ γ rate e g u z = _
  rw [shifted_spatial_columns, htime]
  unfold shiftedInteriorChartLower
  simp only [seedContract_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Integration by parts for the actual shifted interior coefficients. -/
theorem integral_shiftedInteriorWeakIntegrand {U : Set Slow} (hU : IsOpen U)
    {α δ γ : ℝ} (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) {u F φ : Slow → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hF : ContinuousOn F U)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e g) U)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e g) U)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) U)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ z, shiftedInteriorWeakIntegrand α δ γ rate e g u F φ z) =
      ∫ z, (shiftedInteriorChartOperator α δ γ rate e g u z - F z) * φ z := by
  have hq : ContinuousOn (fun z ↦ shiftedInteriorChartLower α δ γ rate e g u z - F z) U :=
    (chartLower_continuousOn hU rate e g hu hp hH hM.continuousOn hW hw).sub hF
  simpa only [shiftedInteriorWeakIntegrand, shiftedInteriorChartOperator, add_sub_assoc] using
    integral_chart_columns hU (shiftedInteriorChartDirection rate e)
      (shiftedInteriorChartColumn rate e _) hu (chartColumn_contDiffOn hM rate e) hq hφ hc hs

/-- Weak-to-pointwise recovery for Theorem 3(i). `F` is the source after multiplication by the
normalization weight, written in the Cartesian hyperboloid chart. -/
theorem shiftedInteriorNormalizedOperator_eq_of_weak {U : Set Slow} (hU : IsOpen U)
    {α δ γ ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) {u F : Slow → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hF : ContinuousOn F U)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e g) U)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e g) U)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) U)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0)
    (hweak : ∀ φ : Slow → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, shiftedInteriorWeakIntegrand α δ γ rate e g u F φ z) = 0)
    {η : Angles} {y : Space} (hz : (η, similarityToHyperboloid y) ∈ U) :
    shiftedInteriorNormalizedOperator α δ γ ε e (g η) (graphTrialBallSlowSlice rate η u) y =
      F (η, similarityToHyperboloid y) := by
  let r := fun z ↦ shiftedInteriorChartOperator α δ γ rate e g u z - F z
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU le_rfl
  have hB := chartColumn_contDiffOn hM rate e
  have hr : ContinuousOn r U := by
    unfold r shiftedInteriorChartOperator
    exact ((continuousOn_finsetSum _ fun i _ ↦
      (((hDu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        continuousOn_const).clm_apply (hB i).continuousOn)).add
      (chartLower_continuousOn hU rate e g hu hp hH hM.continuousOn hW hw)).sub hF
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := (volume : Measure Slow)) (hr.locallyIntegrableOn hU.measurableSet)
    (fun φ hφ hc hs ↦ by
      change (∫ z, φ z * r z) = 0
      have he : (fun z ↦ φ z * r z) = fun z ↦ r z * φ z :=
        funext fun z ↦ mul_comm _ _
      rw [he]
      exact (integral_shiftedInteriorWeakIntegrand hU rate e g hu hF hp hH hM hW hw
        hφ hc hs).symm.trans (hweak φ hφ hc hs))
  have hae' : r =ᵐ[(volume : Measure Slow).restrict U] (fun _ ↦ (0 : ℝ)) :=
    (ae_restrict_iff' hU.measurableSet).2 hae
  have hzero := (Measure.eqOn_open_of_ae_eq hae' hU hr continuousOn_const) hz
  rw [← shiftedInteriorChartOperator_eq_normalized hα hε rate e g
    (hu.contDiffAt (hU.mem_nhds hz))]
  exact sub_eq_zero.mp hzero

end NLW
