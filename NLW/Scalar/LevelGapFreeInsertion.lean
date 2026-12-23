module

public import NLW.Scalar.LevelGapScheduledError

import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapReverseAction
import all NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.LevelGapOperatorAssembly
import all NLW.Scalar.LevelGapCommonPlateau
import all NLW.Scalar.LevelGapCommutatorDecomposition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGapPhysicalLowerBound
import all NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Free physical commutator rows and their annular insertion -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "κ" => (2 * Real.pi)

private theorem fourier_level_gap_add {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space) : 𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem fourier_level_gap_sub {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space) : 𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem fourier_level_gap_const_mul (c : ℂ) (f : Space → ℂ) (ξ : Space) :
    𝓕 (fun x ↦ c * f x) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourier_eq', smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The Schwartz slice of the physical velocity coefficient is its
half-density drift plus its constant zeroth-order part. -/
theorem exists_scheduled_velocity_slice_fourier
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (a b : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (bs : Fin 3 → Sc) (hb : ∀ i x, bs i x = (B i (a, x) : ℂ)) :
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let f := fun x ↦ (physicalLevelVelocityCoefficient B b w (a, x) : ℂ)
    ∃ v : Sc, (v : Space → ℂ) = f ∧
      ∀ ξ, 𝓕 f ξ = 2 * weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1) u ξ +
        (2 * (b : ℂ)) * u ξ := by
  intro u f
  let s := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  have hs (x : Space) : s x = (w (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  let v : Sc := (2 : ℂ) • adjointSpatialDriftSlice bs s + (2 * (b : ℂ)) • s
  have hv : (v : Space → ℂ) = f := by
    funext x
    simp only [v, add_apply, smul_apply, smul_eq_mul,
      adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB hw bs s hb hs x,
      hs, f, physicalLevelVelocityCoefficient_eq_spatialTransport,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hu : ⇑(𝓕 s : Sc) = u := by
    rw [SchwartzMap.fourier_coe, funext hs]
    rfl
  refine ⟨v, hv, fun ξ ↦ ?_⟩
  have hD := fourier_levelScaledGraphDriftAmplitude B a 1 bs hb s ξ
  rw [Complex.ofReal_one, one_mul, hu] at hD
  rw [← hv, ← SchwartzMap.fourier_coe]
  simp only [v, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
    smul_apply, smul_eq_mul, hu, hD]


/-- The physical free velocity row is the first kernel time jet plus
the difference of the two compositions of the zero jet with the
velocity coefficient. All three terms are evaluated in cycles frequency. -/
theorem fourier_scheduled_free_velocity_row
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {lo hi a c h δ b : ℝ} (hh : 0 < h)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ)) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let F := physicalLevelVelocityCoefficient B b
    let v := fun x ↦ ((2 * physicalLevelKernelTest (levelMidpointTimeDerivative k) w (a, x) +
      (F (physicalLevelKernelTest k w) (a, x) - physicalLevelKernelTest k (F w) (a, x)) : ℝ) : ℂ)
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let Q := fun j : Fin 3 ↦ weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j)
    let V := fun f : Space → ℂ ↦ fun ξ ↦
      2 * weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1) f ξ + (2 * (b : ℂ)) * f ξ
    Integrable v ∧ MemLp (𝓕 v) 2 volume ∧
      ∀ ξ, 𝓕 v ξ = 2 * Q 1 u ξ + (V (Q 0 u) ξ - Q 0 (V u) ξ) := by
  intro H p k F v u Q V
  have hj₀ : levelPhysicalTimeJet (0 : Fin 3) k = k := rfl
  have hj₁ : levelPhysicalTimeJet (1 : Fin 3) k = levelMidpointTimeDerivative k := rfl
  obtain ⟨⟨s₁, hs₁, hFs₁⟩, _⟩ :=
    exists_schwartz_scheduled_free_kernel hS hy₀ hout
      (a := a) (δ := δ) hh hg hc hell hlo hhi hw hwc 1
  change ∀ x, s₁ x = (physicalLevelKernelTest (levelPhysicalTimeJet 1 k) w (a, x) : ℂ) at hs₁
  rw [hj₁] at hs₁
  obtain ⟨hFlI, hFlL, hFl⟩ := fourier_level_gap_velocity_comp_scheduled_time_jet
    hS hy₀ hout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi hw hwc hB bs hb 0
  obtain ⟨hFs, hFsub⟩ := levelVelocity_test_support hB hw b
  have hFwc : HasCompactSupport (F w) := hwc.of_isClosed_subset (isClosed_tsupport _) hFsub
  obtain ⟨⟨sF, hsF, hFsF⟩, _⟩ :=
    exists_schwartz_scheduled_free_kernel hS hy₀ hout (a := a) (δ := δ) hh hg hc hell hlo hhi hFs hFwc 0
  change ∀ x, sF x = (physicalLevelKernelTest (levelPhysicalTimeJet 0 k) (F w) (a, x) : ℂ) at hsF
  rw [hj₀] at hsF
  obtain ⟨_, _, hFw⟩ := exists_scheduled_velocity_slice_fourier a b hB hw hwc bs hb
  have hFi : (fun ξ ↦ weightedLevelTestFourier (F w) (a, ξ)) = V u := funext hFw
  let f₁ : Space → ℂ := s₁
  let f₂ : Space → ℂ := fun x ↦ (F (physicalLevelKernelTest k w) (a, x) : ℂ)
  let f₃ : Space → ℂ := sF
  have hv : v = ((2 : ℂ) • f₁) + (f₂ - f₃) := by
    funext x
    simp only [v, f₁, f₂, f₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hs₁, hsF, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h₁ : Integrable f₁ := s₁.integrable
  have h₃ : Integrable f₃ := sF.integrable
  change Integrable f₂ at hFlI
  change MemLp (𝓕 f₂) 2 volume at hFlL
  change ∀ ξ, 𝓕 f₂ ξ = V (Q 0 u) ξ at hFl
  have hFourier : (𝓕 v) = ((2 : ℂ) • 𝓕 f₁) + (𝓕 f₂ - 𝓕 f₃) := by
    funext x
    rw [hv]
    change 𝓕 ((fun y ↦ 2 * f₁ y) + (f₂ - f₃)) x = _
    rw [fourier_level_gap_add (h₁.const_mul _) (hFlI.sub h₃), fourier_level_gap_sub hFlI h₃]
    exact congrArg (fun z : ℂ ↦ z + (𝓕 f₂ x - 𝓕 f₃ x)) (fourier_level_gap_const_mul 2 f₁ x)
  have hf₁ : 𝓕 f₁ = Q 1 u := (SchwartzMap.fourier_coe s₁).symm.trans hFs₁
  have hf₃ : 𝓕 f₃ = Q 0 (V u) := by
    rw [← SchwartzMap.fourier_coe sF]
    exact hFsF.trans (congrArg (Q 0) hFi)
  have hL₁ : MemLp (𝓕 f₁) 2 volume := (SchwartzMap.fourier_coe s₁) ▸
    (𝓕 s₁ : Sc).memLp 2 (by norm_num) volume
  have hL₃ : MemLp (𝓕 f₃) 2 volume := (SchwartzMap.fourier_coe sF) ▸
    (𝓕 sF : Sc).memLp 2 (by norm_num) volume
  refine ⟨hv ▸ (h₁.const_mul (2 : ℂ)).add (hFlI.sub h₃),
    hFourier ▸ (hL₁.const_smul (2 : ℂ)).add (hFlL.sub hL₃), ?_⟩
  intro ξ
  rw [hFourier, hf₁, hf₃]
  exact congrArg (fun z : ℂ ↦ 2 * Q 1 u ξ + (z - Q 0 (V u) ξ)) (hFl ξ)


private theorem physical_level_displacement_test
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (b : ℝ) :
    ContDiff ℝ ∞ (physicalLevelDisplacementCoefficient B g W b w) ∧
      tsupport (physicalLevelDisplacementCoefficient B g W b w) ⊆ tsupport w := by
  let d := physicalLevelTimeDerivative w
  let dd := physicalLevelTimeDerivative d
  let F := physicalLevelVelocityCoefficient B b d
  let P := physicalLevelOperator B g W b w
  have he : physicalLevelDisplacementCoefficient B g W b w = P - (dd + F) := by
    funext z
    have h := physicalLevelOperator_eq_time_add_spatial_coefficients (V := W) hB hg hw b z
    change P z = dd z + F z + physicalLevelDisplacementCoefficient B g W b w z at h
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [h]
  rw [he]
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  obtain ⟨hdd, hdds⟩ := physicalLevelTimeDerivative_test hd
  obtain ⟨hF, hFs⟩ := levelVelocity_test_support hB hd b
  obtain ⟨hP, hPs⟩ := physicalLevelOperator_test hB hg hW b hw
  refine ⟨hP.sub (hdd.add hF), (tsupport_sub _ _).trans (union_subset hPs ?_)⟩
  exact (tsupport_add _ _).trans (union_subset (hdds.trans hds) (hFs.trans hds))

/-- Both orders of the second-order displacement coefficient and the
free cutoff use the same Fourier atoms from the actual compact
coefficient perturbations. -/
theorem fourier_scheduled_free_displacement_commutator
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let Q := weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0)
    let D := physicalLevelDisplacementCoefficient B g W b
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let v := fun x ↦ ((D (physicalLevelKernelTest k w) (a, x) -
      physicalLevelKernelTest k (D w) (a, x) : ℝ) : ℂ)
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let d := physicalLevelSpatialDerivative
      let dt := physicalLevelTimeDerivative
      let c₀ := physicalLevelTransportCorrection B b
      let M₂ := fun i j z ↦ B i z * B j z - g i j z
      let M₁ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) +
        2 * c₀ z * B i z - ∑ j, d j (g j i) z
      let M₀ := fun z ↦ dt c₀ z + (∑ i, B i z * d i c₀ z) + (c₀ z) ^ 2 + W z
      let A (f : Space → ℂ) (ξ : Space) :=
        (∑ i, ∑ j, weylFourierOp Σ (levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1) f ξ) +
        (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) f ξ) +
        weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) f ξ
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) = (M₂ i j (a, x) : ℂ)) ∧
      (∀ i x, q₁ i x = (M₁ i (a, x) : ℂ)) ∧
      (∀ x, q₀ x + (b ^ 2 : ℝ) = (M₀ (a, x) : ℂ)) ∧
      Integrable v ∧ MemLp (𝓕 v) 2 volume ∧
      ∀ ξ, 𝓕 v ξ = A (Q u) ξ - Q (A u) ξ := by
  intro H p k Q D u v
  have hj₀ : levelPhysicalTimeJet (0 : Fin 3) k = k := rfl
  let s := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  have hs (x : Space) : s x = (w (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  have hsu : ⇑(𝓕 s : Sc) = u := by
    rw [SchwartzMap.fourier_coe, funext hs]
    rfl
  obtain ⟨m₂, m₁, m₀, hm₂, hm₁, hm₀, _, _, hm⟩ :=
    exists_scheduled_displacement_slice_fourier hS a b hB hg hW hw hBout hgout hWout s hs
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hDZ, hDL, hD⟩ :=
    fourier_level_gap_displacement_comp_scheduled_time_jet hS hy₀ (a := a) (b := b) (δ := δ)
      hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell 0
  have h₂ : m₂ = q₂ := by
    funext i j
    ext x
    exact sub_left_injective ((hm₂ i j x).trans (hq₂ i j x).symm)
  have h₁ : m₁ = q₁ := by
    funext i
    ext x
    exact (hm₁ i x).trans (hq₁ i x).symm
  have h₀ : m₀ = q₀ := by
    ext x
    exact add_right_cancel ((hm₀ x).trans (hq₀ x).symm)
  rw [h₂, h₁, h₀, hsu] at hm
  refine ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, ?_⟩
  dsimp only
  obtain ⟨hDs, hDsub⟩ := physical_level_displacement_test hB hg hW hw b
  have hDwc : HasCompactSupport (D w) := hwc.of_isClosed_subset (isClosed_tsupport _) hDsub
  obtain ⟨⟨sD, hsD, hFsD⟩, _⟩ :=
    exists_schwartz_scheduled_free_kernel hS hy₀ hgout (a := a) (δ := δ) hh hg hc hell hlo hhi hDs hDwc 0
  change ∀ x, sD x = (physicalLevelKernelTest (levelPhysicalTimeJet 0 k) (D w) (a, x) : ℂ) at hsD
  rw [hj₀] at hsD
  let u₁ : Space → ℂ := fun x ↦ (D (physicalLevelKernelTest k w) (a, x) : ℂ)
  let u₂ : Space → ℂ := sD
  change Integrable u₁ at hDZ
  change MemLp (𝓕 u₁) 2 volume at hDL
  have hv : v = u₁ - u₂ := by
    funext x
    simp only [v, Pi.sub_apply, u₁, u₂, hsD, Complex.ofReal_sub]
  have hu₂ : Integrable u₂ := sD.integrable
  have hF : 𝓕 v = 𝓕 u₁ - 𝓕 u₂ := by
    funext ξ
    rw [hv]
    exact fourier_level_gap_sub hDZ hu₂ ξ
  have hLD : MemLp (𝓕 u₂) 2 volume := (SchwartzMap.fourier_coe sD) ▸
    (𝓕 sD : Sc).memLp 2 (by norm_num) volume
  refine ⟨hv ▸ hDZ.sub hu₂, hF ▸ hDL.sub hLD, fun ξ ↦ ?_⟩
  rw [hF, Pi.sub_apply, ← SchwartzMap.fourier_coe sD, hFsD]
  change 𝓕 u₁ ξ - Q (fun ξ ↦ weightedLevelTestFourier (D w) (a, ξ)) ξ = _
  change ∀ ξ, 𝓕 u₁ ξ = _ at hD
  rw [hD ξ, show (fun ξ ↦ weightedLevelTestFourier (D w) (a, ξ)) = _ from funext hm]
  rfl


private theorem physical_level_transport_test
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ContDiff ℝ ∞ (physicalLevelSpatialTransport B w) ∧
      HasCompactSupport (physicalLevelSpatialTransport B w) := by
  have he : physicalLevelSpatialTransport B w =
      fun z ↦ (1 / 2 : ℝ) * physicalLevelVelocityCoefficient B 0 w z := by
    funext z
    rw [physicalLevelVelocityCoefficient_eq_spatialTransport]
    ring
  rw [he]
  obtain ⟨hs, hsub⟩ := levelVelocity_test_support hB hw 0
  have hcompact : HasCompactSupport (physicalLevelVelocityCoefficient B 0 w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hsub
  exact ⟨contDiff_const.mul hs, hcompact.mul_left (f := fun _ ↦ (1 / 2 : ℝ))⟩

/-- The free physical commutator on the actual scaled displacement and
covariant velocity is the difference of the two Fourier rows. The
displacement includes the velocity row applied after the scaled
spatial drift, the second kernel jet and both displacement orderings. -/
theorem fourier_scheduled_free_gap_rows
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ)) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let R := fun f ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g W b
    let f := fun x ↦ ((P (R w) (a, x) - R (P w) (a, x) : ℝ) : ℂ)
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let Q := fun j : Fin 3 ↦ weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j)
    let V := fun f : Space → ℂ ↦ fun ξ ↦
      2 * weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1) f ξ + (2 * (b : ℂ)) * f ξ
    let Vrow := fun f ξ ↦ 2 * Q 1 f ξ + (V (Q 0 f) ξ - Q 0 (V f) ξ)
    let D := weylFourierOp volume (levelScaledGraphDriftAmplitude B a (H a))
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let G (f : Space → ℂ) (ξ : Space) :=
        (∑ i, ∑ j, weylFourierOp Σ (levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1) f ξ) +
        (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) f ξ) +
        weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) f ξ
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ = Vrow (D U₁) ξ -
        (H a : ℂ) * (Q 2 U₁ ξ + V (Q 1 U₁) ξ + (G (Q 0 U₁) ξ - Q 0 (G U₁) ξ)) - Vrow U₂ ξ := by
  intro H p k R P f U₁ U₂ Q V Vrow D
  let z₁ := fun z : ST ↦ (H a)⁻¹ * w z
  let z₂ := physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w
  let d₁ := fun z : ST ↦ H a * physicalLevelSpatialTransport B z₁ z
  have h₁ : ContDiff ℝ ∞ z₁ := contDiff_const.mul hw
  have h₁c : HasCompactSupport z₁ := hwc.mul_left (f := fun _ ↦ (H a)⁻¹)
  obtain ⟨hsp₁, hsp₁c⟩ := physical_level_transport_test hB h₁ h₁c
  have hd₁ : ContDiff ℝ ∞ d₁ := contDiff_const.mul hsp₁
  have hd₁c : HasCompactSupport d₁ := hsp₁c.mul_left (f := fun _ ↦ H a)
  obtain ⟨hsp, hspc⟩ := physical_level_transport_test hB hw hwc
  obtain ⟨hdt, hdts⟩ := physicalLevelTimeDerivative_test hw
  have h₂ : ContDiff ℝ ∞ z₂ := hdt.add hsp
  have hdtc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hdts
  have h₂c : HasCompactSupport z₂ := hdtc.add hspc
  let u₁ := weightedPhysicalTestSlice (fun z : ST ↦ (z₁ z : ℂ))
    (Complex.ofRealCLM.contDiff.comp h₁) (h₁c.comp_left Complex.ofReal_zero) a
  have hu₁ (x : Space) : u₁ x = (z₁ (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  have hU₁ : ⇑(𝓕 u₁ : Sc) = U₁ := by
    rw [SchwartzMap.fourier_coe, funext hu₁]
    rfl
  have hdFourier : (fun ξ ↦ weightedLevelTestFourier d₁ (a, ξ)) = D U₁ := by
    funext ξ
    have ht (x : Space) :
        adjointSpatialDriftSlice bs u₁ x = (physicalLevelSpatialTransport B z₁ (a, x) : ℂ) :=
      adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB h₁ bs u₁ hb hu₁ x
    have hDF := fourier_levelScaledGraphDriftAmplitude B a (H a) bs hb u₁ ξ
    rw [hU₁] at hDF
    change 𝓕 (fun x ↦ (d₁ (a, x) : ℂ)) ξ = _
    simp only [d₁, Complex.ofReal_mul, fourier_level_gap_const_mul, ← funext ht,
      ← SchwartzMap.fourier_coe, hDF]
    rfl
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hk : ContDiff ℝ ∞ k := contDiff_physicalLevelMetricWeylKernel
    contDiff_const hHs hHp hg hc hell hlo hhi
  let F := physicalLevelVelocityCoefficient B b
  let G₀ := physicalLevelDisplacementCoefficient B g W b
  let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
  let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
  let K₀ := physicalLevelKernelTest k
  let vel (z : ST → ℝ) (x : Space) : ℂ :=
    ((2 * K₁ z (a, x) + (F (K₀ z) (a, x) - K₀ (F z) (a, x)) : ℝ) : ℂ)
  let j₂ (x : Space) : ℂ := (K₂ z₁ (a, x) : ℂ)
  let j₁ (x : Space) : ℂ := (F (K₁ z₁) (a, x) : ℂ)
  let dc (x : Space) : ℂ := ((G₀ (K₀ z₁) (a, x) - K₀ (G₀ z₁) (a, x) : ℝ) : ℂ)
  obtain ⟨hvdI, hvdL, hvd⟩ := fourier_scheduled_free_velocity_row
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi hd₁ hd₁c hB bs hb
  obtain ⟨hv₂I, hv₂L, hv₂⟩ := fourier_scheduled_free_velocity_row
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi h₂ h₂c hB bs hb
  obtain ⟨⟨s₂, hs₂, hFs₂⟩, _⟩ := exists_schwartz_scheduled_free_kernel hS hy₀ hgout
    (a := a) (δ := δ) hh hg hc hell hlo hhi h₁ h₁c 2
  obtain ⟨hj₁I, hj₁L, hj₁⟩ := fourier_level_gap_velocity_comp_scheduled_time_jet
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi h₁ h₁c hB bs hb 1
  obtain ⟨q₂, q₁, q₀, _, _, _, hdcI, hdcL, hdc⟩ :=
    fourier_scheduled_free_displacement_commutator hS hy₀ (a := a) (b := b) (δ := δ)
      hh hc hlo hhi hB hg hW h₁ h₁c hBout hgout hWout hell
  refine ⟨q₂, q₁, q₀, ?_⟩
  dsimp only
  have he : f = vel d₁ - (fun x ↦ (H a : ℂ) * ((j₂ + j₁) + dc) x) - vel z₂ := by
    funext x
    have hx := physical_level_high_kernel_commutator_rows hB hg hW hw hwc hk (hHp a).ne' b a x
    have heq := congrArg Complex.ofReal hx
    dsimp only at heq
    simpa only [f, P, R, vel, K₀, K₁, K₂, F, G₀, z₁, z₂, d₁,
      j₂, j₁, dc, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Pi.sub_apply, Pi.add_apply] using heq
  have h₂s : (s₂ : Space → ℂ) = j₂ := funext hs₂
  have hj₂I : Integrable j₂ := h₂s ▸ s₂.integrable
  have hj₂L : MemLp (𝓕 j₂) 2 volume := by
    rw [← h₂s, ← SchwartzMap.fourier_coe]
    exact (𝓕 s₂ : Sc).memLp 2 (by norm_num) volume
  have hj₂ : 𝓕 j₂ = Q 2 U₁ := by
    rw [← h₂s, ← SchwartzMap.fourier_coe]
    exact hFs₂
  change Integrable j₁ at hj₁I
  change MemLp (𝓕 j₁) 2 volume at hj₁L
  change ∀ ξ, 𝓕 j₁ ξ = V (Q 1 U₁) ξ at hj₁
  change Integrable dc at hdcI
  change MemLp (𝓕 dc) 2 volume at hdcL
  change Integrable (vel d₁) at hvdI
  change MemLp (𝓕 (vel d₁)) 2 volume at hvdL
  change Integrable (vel z₂) at hv₂I
  change MemLp (𝓕 (vel z₂)) 2 volume at hv₂L
  let η := (j₂ + j₁) + dc
  have hηI : Integrable η := (hj₂I.add hj₁I).add hdcI
  have hη : 𝓕 η = ((𝓕 j₂ + 𝓕 j₁) + 𝓕 dc) := by
    funext x
    dsimp only [η]
    rw [fourier_level_gap_add (hj₂I.add hj₁I) hdcI, fourier_level_gap_add hj₂I hj₁I]
    rfl
  have hFourier : 𝓕 f = (𝓕 (vel d₁) - ((H a : ℂ) • 𝓕 η)) - 𝓕 (vel z₂) := by
    funext ξ
    rw [he, fourier_level_gap_sub (hvdI.sub (hηI.const_mul _)) hv₂I,
      fourier_level_gap_sub hvdI (hηI.const_mul _), fourier_level_gap_const_mul]
    rfl
  have hηL : MemLp (𝓕 η) 2 volume := hη ▸ (hj₂L.add hj₁L).add hdcL
  refine ⟨he ▸ (hvdI.sub (hηI.const_mul _)).sub hv₂I,
    hFourier ▸ (hvdL.sub (hηL.const_smul _)).sub hv₂L, ?_⟩
  intro ξ
  rw [hFourier, hη, hj₂]
  change 𝓕 (vel d₁) ξ - (H a : ℂ) * (Q 2 U₁ ξ + 𝓕 j₁ ξ + 𝓕 dc ξ) - 𝓕 (vel z₂) ξ = _
  change ∀ ξ, 𝓕 (vel d₁) ξ = Vrow (fun ξ ↦ weightedLevelTestFourier d₁ (a, ξ)) ξ at hvd
  change ∀ ξ, 𝓕 (vel z₂) ξ = Vrow U₂ ξ at hv₂
  rw [hvd ξ, hdFourier, hv₂ ξ, hj₁ ξ, hdc ξ]
  rfl


/-- The separation radius for the principal row can be fixed at the
annulus before the time and its physical scale are chosen. The upper
margin uses the largest permitted scale. -/
theorem exists_level_gap_uniform_principal_plateau
    {c C lo hi K Cb : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hK : 0 < K) (hCb : 0 < Cb) (houter : 0 < 2 * Cb * K - 1)
    (hlow : C * (K / (2 * Cb)) ^ 2 < lo ^ 2)
    (hhigh : hi ^ 2 < c * (2 * Cb * K - 1) ^ 2) :
    ∃ l r ρ : ℝ, 0 ≤ r ∧ 0 < ρ ∧ C * l ^ 2 ≤ lo ^ 2 ∧ hi ^ 2 ≤ c * r ^ 2 ∧
      ∀ H > 0, H ≤ 1 → ∀ x ∉ enlargedAnnularBand H K Cb,
        H * ‖x‖ + 2 * ρ < l ∨ r + 2 * ρ < H * ‖x‖ := by
  let L := K / (2 * Cb)
  let U := 2 * Cb * K - 1
  let l := (L + lo / Real.sqrt C) / 2
  let r := (U + hi / Real.sqrt c) / 2
  have hL : 0 < L := div_pos hK (mul_pos two_pos hCb)
  have hCpos := Real.sqrt_pos.mpr hC
  have hcpos := Real.sqrt_pos.mpr hc
  have hl₀ : L < lo / Real.sqrt C := by
    apply (lt_div_iff₀ hCpos).2
    apply lt_of_not_ge
    intro h
    have hs := pow_le_pow_left₀ hlo h 2
    rw [mul_pow, Real.sq_sqrt hC.le, mul_comm] at hs
    exact (not_le_of_gt hlow) hs
  have hu₀ : hi / Real.sqrt c < U := by
    apply (div_lt_iff₀ hcpos).2
    apply lt_of_not_ge
    intro h
    have hs := pow_le_pow_left₀ (mul_nonneg houter.le hcpos.le) h 2
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm] at hs
    exact (not_le_of_gt hhigh) hs
  have hl₁ : L < l := by dsimp only [l]; linarith only [hl₀]
  have hl₂ : l ≤ lo / Real.sqrt C := by dsimp only [l]; linarith only [hl₀]
  have hr₁ : r < U := by dsimp only [r]; linarith only [hu₀]
  have hr₂ : hi / Real.sqrt c ≤ r := by dsimp only [r]; linarith only [hu₀]
  have hr : 0 ≤ r := (div_nonneg (hlo.trans hhi.le) hcpos.le).trans hr₂
  have hls : C * l ^ 2 ≤ lo ^ 2 := by
    have h := pow_le_pow_left₀ (hL.le.trans hl₁.le) hl₂ 2
    rw [div_pow lo, Real.sq_sqrt hC.le, le_div_iff₀ hC, mul_comm] at h
    exact h
  have hrs : hi ^ 2 ≤ c * r ^ 2 := by
    have h := pow_le_pow_left₀ (div_nonneg (hlo.trans hhi.le) hcpos.le) hr₂ 2
    rw [div_pow hi, Real.sq_sqrt hc.le, div_le_iff₀ hc, mul_comm] at h
    exact h
  let ρ := min (l - L) (U - r) / 4
  have hρ : 0 < ρ := div_pos (lt_min (sub_pos.mpr hl₁) (sub_pos.mpr hr₁)) (by norm_num)
  refine ⟨l, r, ρ, hr, hρ, hls, hrs, fun H hH hH₁ x hx ↦ ?_⟩
  have he : H * japaneseBracket x < L ∨ 2 * Cb * K < H * japaneseBracket x := by
    change ¬ (L ≤ H * japaneseBracket x ∧ H * japaneseBracket x ≤ 2 * Cb * K) at hx
    by_cases hxL : L ≤ H * japaneseBracket x
    · exact Or.inr (lt_of_not_ge fun h ↦ hx ⟨hxL, h⟩)
    · exact Or.inl (lt_of_not_ge hxL)
  rcases he with hxL | hxU
  · have hx' := (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) hH.le).trans_lt hxL
    have hδ := min_le_left (l - L) (U - r)
    exact Or.inl (by dsimp only [ρ]; linarith only [hx', hδ, hl₁])
  · have hx' := mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le x) hH.le
    change H * japaneseBracket x ≤ H * (1 + ‖x‖) at hx'
    rw [mul_add, mul_one] at hx'
    have hδ := min_le_right (l - L) (U - r)
    exact Or.inr (by dsimp only [ρ, U] at *; linarith only [hx', hxU, hH₁, hδ, hr₁])

/-- Both physical principal rows vanish through the same uniform
scaled-covector buffer. The shift normalization may be chosen later. -/
theorem exists_level_gap_uniform_principal_row_buffer
    {c C lo hi K Cb : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hK : 0 < K) (hCb : 0 < Cb) (houter : 0 < 2 * Cb * K - 1)
    (hlow : C * (K / (2 * Cb)) ^ 2 < lo ^ 2)
    (hhigh : hi ^ 2 < c * (2 * Cb * K - 1) ^ 2) :
    ∃ ρ > (0 : ℝ), ∀ {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
      Continuous H → (∀ j k, Continuous (g j k)) → ∀ a, 0 < H a → H a ≤ 1 →
      (∀ y ν : Space,
        c * ‖ν‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ∧
          (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ≤ C * ‖ν‖ ^ 2) →
      ∀ (y₀ : Space) (F G D : Space × Space → ℂ) (W : Space → ℝ),
      let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
      let vel := fun y ξ ↦ (rs (κ • y) ξ).1
      let disp := fun y ξ ↦ (rs (κ • y) ξ).2
      ∀ x ∉ enlargedAnnularBand (H a) K Cb,
        ∀ p : Space × Space, ∀ ξ, ‖ξ - x‖ ≤ ρ / H a →
          levelGapShiftAmplitude vel (vel y₀) p.1 ξ / (W p.1 : ℂ) = 0 ∧
          levelGapShiftAmplitude disp (disp y₀) p.1 ξ / (W p.1 : ℂ) = 0 := by
  obtain ⟨l, r, ρ, hr, hρ, hl, hu, hx⟩ :=
    exists_level_gap_uniform_principal_plateau hc hC hlo hhi hK hCb houter hlow hhigh
  refine ⟨ρ, hρ, ?_⟩
  intro H g hH hg a hHa hH₁ hEll y₀ F G D W rs vel disp x hxG p ξ hξ
  have hscaled : H a * ‖ξ - x‖ ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ hHa).mp hξ
  have hop : H a * ‖ξ‖ < l ∨ r < H a * ‖ξ‖ := by
    rcases hx (H a) hHa hH₁ x hxG with h | h
    · have ht := mul_le_mul_of_nonneg_left (norm_add_le (ξ - x) x) hHa.le
      rw [sub_add_cancel, mul_add] at ht
      exact Or.inl (by linarith only [ht, hscaled, h, hρ])
    · have ht := mul_le_mul_of_nonneg_left (norm_add_le (x - ξ) ξ) hHa.le
      rw [sub_add_cancel, norm_sub_rev x ξ, mul_add] at ht
      exact Or.inr (by linarith only [ht, hscaled, h, hρ])
  have hm (y : Space) : levelMetricSq (levelScheduleMetric g a y) (H a • ξ) < lo ^ 2 ∨
      hi ^ 2 < levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
    rw [commonPlateau_metricSq_eq]
    rcases hop with h | h
    · left
      calc
        _ ≤ H a ^ 2 * (C * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hEll y ξ).2 (sq_nonneg _)
        _ = C * (H a * ‖ξ‖) ^ 2 := by ring
        _ < C * l ^ 2 := mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ h (mul_nonneg hHa.le (norm_nonneg _)) (by decide)) hC
        _ ≤ _ := hl
    · right
      calc
        _ ≤ c * r ^ 2 := hu
        _ < c * (H a * ‖ξ‖) ^ 2 := mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ h hr (by decide)) hc
        _ = H a ^ 2 * (c * ‖ξ‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hEll y ξ).1 (sq_nonneg _)
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hz (y : Space) : rs (κ • y) ξ = (0, 0) :=
    levelGapPrincipalRowSymbols_eq_zero_of_metric_plateau hH hg hlo hhi
      (by rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]; exact hm y) F G D
  have hv (y : Space) : vel y ξ = 0 := congrArg Prod.fst (hz y)
  have hd (y : Space) : disp y ξ = 0 := congrArg Prod.snd (hz y)
  simp only [levelGapShiftAmplitude_eq_atom_of_const hv (hv y₀),
    levelGapShiftAmplitude_eq_atom_of_const hd (hd y₀), ite_self, zero_div, and_self]


/-- The common physical cutoff can be inserted before either principal
row with one separation radius for the entire time tail. The high
shift moment leaves the required power at the actual active count. -/
theorem exists_scheduled_level_gap_principal_insertion
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ → ℝ)
    {c C Cb : ℝ} (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    0 < 2 * Cb * K i - 1 →
    C * (K i / (2 * Cb)) ^ 2 < lo ^ 2 →
    hi ^ 2 < c * (2 * Cb * K i - 1) ^ 2 →
    ∃ ρ > (0 : ℝ), ∀ {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
      Continuous H → (∀ j k, Continuous (g j k)) →
      ∀ a, 0 < H a → H a ≤ 1 →
      (∀ y ν : Space,
        c * ‖ν‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ∧
          (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ≤ C * ‖ν‖ ^ 2) →
      ∀ (y₀ : Space) (F G D : Space × Space → ℂ) (J : Space → ℝ),
      Measurable J → (∀ z, 0 < J z) → Integrable J Σ →
      let annulus := enlargedAnnularBand (H a) (K i) Cb
      let χ := levelGapCommonCutoff n w σ i V S H θ g a
      let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
      let vel := fun y ξ ↦ (rs (κ • y) ξ).1
      let disp := fun y ξ ↦ (rs (κ • y) ξ).2
      let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
      let amp := fun f z ξ ↦ levelGapShiftAmplitude f (f y₀) z ξ / (J z : ℂ)
      let q := amp χ
      let ν := Measure.dirac (0 : Space)
      let τ := (μ.prod ν).prod μ
      (∀ f ∈ ({χ, vel, disp} : Set (Space → Space → ℂ)), ∀ ξ,
        ContDiff ℝ 8 (fun x ↦ f x ξ - f y₀ ξ) ∧
          HasCompactSupport (fun x ↦ f x ξ - f y₀ ξ)) →
      ∀ (isDisplacement : Bool) (M : ℝ) (B L : Space × Space → ℝ),
      let A := fun p η ↦ amp (if isDisplacement then disp else vel) p.1 η
      let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
      let U := fun r : (Space × Space) × Space ↦
        M * (L r.1 * ‖r.2‖ + B r.1 * ‖r.1.1 + r.1.2‖) / 2
      Measurable (Function.uncurry A) → Measurable (Function.uncurry q) →
      Measurable B → Measurable L → Integrable B (μ.prod ν) →
      (∀ p y, ‖A p y‖ ≤ B p) → (∀ z y, ‖q z y‖ ≤ M) →
      (∀ p y y', ‖A p y - A p y'‖ ≤ H a * L p * ‖y - y'‖) →
      (∀ z y y', ‖q z y - q z y'‖ ≤ H a * M * ‖y - y'‖) →
      Integrable U τ →
      ∃ P R E : L² →L[ℂ] L²,
        ‖P‖ ≤ (∫ p, B p ∂(μ.prod ν)) ∧
        ‖R‖ ≤ H a * ∫ r, U r ∂τ ∧
        (∀ m : ℕ, ∀ Ctail : ℝ,
          Integrable (fun r ↦ U r * size r ^ (2 * (2 * m + 20))) τ →
          (∫ r, U r * size r ^ (2 * (2 * m + 20)) ∂τ) ≤ Ctail * (H a)⁻¹ ^ (2 * m + 20) →
          ‖E‖ ≤ (Ctail / ρ ^ (2 * (2 * m + 20))) * H a ^ (2 * m + 20)) ∧
        (∀ (v : Sc) (u z p : L²),
          u =ᵐ[volume] (v : Space → ℂ) → z =ᵐ[volume] weylFourierOp μ q v →
          p =ᵐ[volume] annulus.indicator (⇑u) →
          weylPairIntegral μ ν A v =ᵐ[volume] (P z - (R p + E u) : L²)) := by
  intro K width lo hi hout hlo hhi
  have hκ := mul_pos zero_lt_two Real.pi_pos
  have hK : 0 < K i := div_pos hn hκ
  have hwid : 0 < width i := div_pos hw hκ
  obtain ⟨hlo₀, hl, hh, _, _⟩ := levelTransition_bounds hK hwid
  have hlg : 0 ≤ lo := (half_pos hK).le.trans hlo₀.le
  have hhg : lo < hi := hl.trans hh
  obtain ⟨ρ, hρ, hbuffer⟩ :=
    exists_level_gap_uniform_principal_row_buffer hc hC hlg hhg hK hCb hout hlo hhi
  refine ⟨ρ, hρ, ?_⟩
  intro H g hH hg a hHa hH₁ hEll y₀ F G D J hJm hJ hJi annulus χ rs vel disp μ amp q ν τ hdata
    isDisplacement M B L A size U hAm hqm hBm hLm hBi hB hq hAL hqL hUi
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hJi.hasFiniteIntegral
  have hg₀ (y ξ : Space) : 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
    rw [levelScheduleMetric_sq]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hEll y (H a • ξ)).1
  have hsame := levelGapPrincipalRows_pair_symbol_insertion n w σ i hn hw V S θ hH hg
    a y₀ F G D hg₀ hJm hJ hdata
  have hz (x : Space) (hx : x ∉ annulus) (p ξ) (hξ : ‖ξ - x‖ ≤ ρ / H a) : A p ξ = 0 := by
    obtain ⟨hv, hd⟩ := hbuffer hH hg a hHa hH₁ hEll y₀ F G D J x hx p ξ hξ
    cases isDisplacement
    · exact hv
    · exact hd
  have hone (y ξ : Space) :
      weylPairShiftSymbol μ ν A y ξ ≠ 0 → weylShiftSymbol μ q y ξ = 1 := by
    obtain ⟨_, hv, hd⟩ := hsame y ξ
    cases isDisplacement
    · exact hv
    · exact hd
  obtain ⟨P, R, E, hP, hR, hE, hproj, hact⟩ := exists_level_pair_operator_gap_insertion
    hHa hρ (measurableSet_enlargedAnnularBand (H a) (K i) Cb) hAm hqm
      hBm hLm hBi hB hq hAL hqL hz hone hUi
  refine ⟨P, R, E, hP, hR, ?_, fun v u z p hu hza hp ↦ ?_⟩
  · intro m Ctail hmI hm
    let I := ∫ r, U r * size r ^ (2 * (2 * m + 20)) ∂τ
    have hEb := hE (2 * (2 * m + 20)) hmI
    have hv : 0 ≤ (H a / ρ) ^ (2 * (2 * m + 20)) * I :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hEb) hHa
    apply level_gap_tail_norm_le_of_half_scale_moment hHa hρ (2 * m + 20) hm
    exact hEb.trans (mul_le_of_le_one_left hv hH₁)
  · rw [← hproj u p hp]
    exact hact v u z hu hza


/-- Normalizing a Fourier shift measure by a positive weight preserves
the corresponding Weyl action on every input. -/
theorem weyl_fourier_op_normalize_gap_shift
    (J : Space → ℝ) (hJm : Measurable J) (hJ : ∀ z, 0 < J z)
    (a : Space → Space → ℂ) (f : Space → ℂ) :
    weylFourierOp (Σ.withDensity fun z ↦ ENNReal.ofReal (J z))
      (fun z ξ ↦ a z ξ / (J z : ℂ)) f = weylFourierOp Σ a f := by
  funext x
  simp only [weylFourierOp]
  rw [integral_withDensity_eq_integral_toReal_smul hJm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hJ z).le, Complex.real_smul, ← mul_assoc, mul_comm (J z : ℂ),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hJ z).ne')]

/-- The common scalar cutoff used by the principal insertion is exactly
the identity square factor of the physical Hill energy. This gives the
Fourier data for both rows of that physical vector, under any positive
normalization of the shift measure. -/
theorem fourier_scheduled_gap_identity_square_rows
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y₀ : Space)
    (J : Space → ℝ) (hJm : Measurable J) (hJ : ∀ z, 0 < J z)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z : WithLp 2 (L² × L²)) (f : Fin 2 → Sc)
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) :
    let p := levelGapPhysicalProfile V S (levelGapRadialCutoff (n (σ i)) (w (σ i))) 1
      (fun p ↦ levelScheduleMetric g p.1 p.2) H θ a
    let A := levelGapPhysicalMatrixKernel p y₀
    let χ := levelGapCommonCutoff n w σ i V S H θ g a
    let q := fun z ξ ↦ levelGapShiftAmplitude χ (χ y₀) z ξ / (J z : ℂ)
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    (∀ j k u, Q j k u =ᵐ[volume]
      weylFourierOp A.measure (fun z ξ ↦ A.amplitude z ξ j k) u) →
    ∀ j, (T (physicalGapRow (levelGapWeylBlock Q z) j) : L²) =ᵐ[volume]
      weylFourierOp μ q (f j) := by
  intro p A χ q μ hQ
  have hdiag (j : Fin 2) (y ξ : Space) : (p y ξ j j : ℂ) = χ y ξ := by
    change _ = levelGapCommonCutoff n w σ i V S H θ g a y ξ
    rw [levelGapCommonCutoff_eq_radial]
    simp only [p, levelGapPhysicalProfile, levelGapProfiles,
      show (1 : Fin 3) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hoff (j k : Fin 2) (hjk : j ≠ k) (y ξ : Space) : (p y ξ j k : ℂ) = 0 := by
    simp only [p, levelGapPhysicalProfile, levelGapProfiles,
      show (1 : Fin 3) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.smul_apply, Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero, Complex.ofReal_zero]
  have hq₁ (j : Fin 2) : (fun z ξ ↦ A.amplitude z ξ j j) = levelGapShiftAmplitude χ (χ y₀) := by
    change levelGapShiftAmplitude (fun y ξ ↦ (p y ξ j j : ℂ))
      (fun ξ ↦ (p y₀ ξ j j : ℂ)) = _
    rw [funext fun y ↦ funext (hdiag j y), funext (hdiag j y₀)]
  have hq₀ (j k : Fin 2) (hjk : j ≠ k) (z ξ : Space) : A.amplitude z ξ j k = 0 := by
    change levelGapShiftAmplitude (fun y ξ ↦ (p y ξ j k : ℂ))
      (fun ξ ↦ (p y₀ ξ j k : ℂ)) z ξ = _
    have he := levelGapShiftAmplitude_eq_atom_of_const
      (f := fun y ξ ↦ (p y ξ j k : ℂ)) (e := fun ξ ↦ (p y₀ ξ j k : ℂ))
      (fun y ↦ hoff j k hjk y ξ) (hoff j k hjk y₀ ξ) z
    simpa only [ite_self] using he
  have hrow := fourier_physical_gap_weyl_block_rows A Q hQ z
    (fun j ↦ (f j).continuous.measurable) hz
  intro j
  refine (hrow j).trans (.of_forall fun ξ ↦ ?_)
  rw [GapMatrixShiftKernel.action, Finset.sum_eq_single j]
  · rw [hq₁, weyl_fourier_op_normalize_gap_shift J hJm hJ]
    rfl
  · intro k _ hkj
    simp only [weylFourierOp, hq₀ j k (Ne.symm hkj), zero_mul, integral_zero]
  · intro h
    exact (h (Finset.mem_univ j)).elim


/-- The inhomogeneity inserted into the Hill evolution is the full
physical adjoint source. Its annular insertion is the indicator of
that same Fourier source used by the endpoint, while the multiplication
remainder uses the slow potential and the metric correction. -/
theorem exists_scheduled_gap_adjoint_source_insertion
    {S : Set Space} (hS : IsCompact S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ} {V₀ : ℝ → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (hsym : ∀ j k, g k j = g j k)
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (y₀ : Space) (hgout : ∀ t j k y, y ∉ S → g j k (t, y) = g j k (t, y₀))
    (hBout : ∀ j t y, y ∉ S → B j (t, y) = 0)
    (hWout : ∀ t y, y ∉ S → W (t, y) = 0)
    {h δ a b : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (θ z.1) + W z
    let P := physicalLevelOperator B g V b
    ∃ (g₁ : Fin 3 → Fin 3 → Sc) (bs : Fin 3 → Sc) (s st U m : Sc),
      (∀ j k, g₁ k j = g₁ j k) ∧
      (∀ j k y, (g j k (a, y) : ℂ) = (g j k (a, y₀) : ℂ) + g₁ j k y) ∧
      (∀ j y, bs j y = (B j (a, y) : ℂ)) ∧
      (∀ y, s y = (w (a, y) : ℂ)) ∧
      (∀ y, st y = (physicalLevelTimeDerivative w (a, y) : ℂ)) ∧
      (∀ y, U y = (P w (a, y) : ℂ)) ∧
      (∀ y, m y = (-(W (a, y) + (annularPhysicalMetricCorrection g₁ y).re) : ℝ)) ∧
      (∀ K C : ℝ, (T (enlargedThresholdProjection C (H a) K (U.toLp 2 volume)) : L²) =ᵐ[volume]
        (enlargedAnnularBand (H a) K C).indicator (fun ξ ↦ weightedLevelTestFourier (P w) (a, ξ))) ∧
      (∀ y, let Z := ((H a)⁻¹ * w (a, y), scalarTransport (E := ℝ)
        (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y))
        let f := levelGapLowerSourceSchwartz δ b (-(b ^ 2 : ℝ)) m
          ((((H a)⁻¹ : ℝ) : ℂ) • s) (st + adjointSpatialDriftSlice bs s) s U
        let r := annularPhysicalRemainder δ b (H a) (W (a, y))
          (annularPhysicalMetricCorrection g₁ y).re Z + (0, P w (a, y))
        f.1 y = (r.1 : ℂ) ∧ f.2 y = (r.2 : ℂ)) := by
  intro H θ V P
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHpos (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hVt : ContDiff ℝ ∞ (fun t ↦ (H t)⁻¹ ^ 2 * V₀ (θ t)) :=
    ((hH.inv fun t ↦ (hHpos t).ne').pow 2).mul (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
  have hV : ContDiff ℝ ∞ V := (hVt.comp contDiff_fst).add hW
  obtain ⟨g₁, hg₁sym, hg₁⟩ := exists_physical_gap_metric_schwartz hS hg hsym y₀ hgout
  have hBc (j : Fin 3) : HasCompactSupport (fun y ↦ B j (a, y)) :=
    HasCompactSupport.intro hS (hBout j a)
  let Wr (y : Space) : ℂ := W (a, y)
  have hWs : ContDiff ℝ ∞ Wr := Complex.ofRealCLM.contDiff.comp
    (hW.comp (contDiff_const.prodMk contDiff_id))
  have hWc : HasCompactSupport Wr := HasCompactSupport.intro hS fun y hy ↦ by
    simp only [Wr, hWout a y hy, Complex.ofReal_zero]
  let Ws := hWc.toSchwartzMap hWs
  have hWs' (y : Space) : Ws y = (V (a, y) - (H a)⁻¹ ^ 2 * V₀ (θ a) : ℝ) := by
    change (W (a, y) : ℂ) = (_ : ℝ)
    rw [show V (a, y) = (H a)⁻¹ ^ 2 * V₀ (θ a) + W (a, y) by rfl, add_sub_cancel_left]
  obtain ⟨bs, s, st, U, m, hb, hs, hst, hU, hm, hsrc⟩ :=
    exists_level_gap_physical_lower_source_slice hB hg hV hw hwc hh δ b a (V₀ (θ a)) hBc
      (g₁ a) Ws hWs'
  have hWdiff (y : Space) :
      V (a, y) - (sourceScheduleScale h δ a)⁻¹ ^ 2 * V₀ (θ a) = W (a, y) :=
    add_sub_cancel_left _ _
  refine ⟨g₁ a, bs, s, st, U, m, hg₁sym a, hg₁ a, hb, hs, ?_, hU, ?_, ?_, ?_⟩
  · intro y
    change st y = levelCoordinateTest (physicalLevelTimeDerivative w) (scalarSliceMap a y)
    exact (hst y).trans (congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y))
  · intro y
    simpa only [hWdiff y] using hm y
  · intro K C
    have hFourier : (T (U.toLp 2 volume) : L²) =ᵐ[volume]
        (fun ξ ↦ weightedLevelTestFourier (P w) (a, ξ)) := by
      change (𝓕 (U.toLp 2 volume) : L²) =ᵐ[volume] _
      rw [SchwartzMap.toLp_fourier_eq]
      refine ((𝓕 U : Sc).coeFn_toLp two_ne_zero volume).trans (.of_forall fun ξ ↦ ?_)
      rw [SchwartzMap.fourier_coe, funext hU]
      rfl
    refine (fourierTransform_enlargedThresholdProjection_ae C (H a) K (U.toLp 2 volume)).trans ?_
    filter_upwards [hFourier] with ξ hξ
    change Complex.ofReal ((enlargedAnnularBand (H a) K C).indicator (fun _ : Space ↦ (1 : ℝ)) ξ) •
      T (U.toLp 2 volume) ξ =
        (enlargedAnnularBand (H a) K C).indicator
          (fun x ↦ weightedLevelTestFourier (P w) (a, x)) ξ
    by_cases hξG : ξ ∈ enlargedAnnularBand (H a) K C
    · simp only [indicator_of_mem hξG, Complex.ofReal_one, one_smul, hξ]
    · simp only [indicator_of_notMem hξG, Complex.ofReal_zero, zero_smul]
  · intro y
    simpa only [hWdiff y] using hsrc y


/-- The two separated insertions act on the actual displacement and
covariant velocity. Their difference is a genuine Fourier L² vector
and its reciprocal-square scale loss is paid by the active-count
source density. -/
theorem level_gap_inserted_row_exterior_sq
    {B : Fin 3 → ST → ℝ} {a H F₀ F C D : ℝ}
    {K Δ : ℕ → ℝ} {levels : Finset ℕ} {n : ℕ}
    (hcard : levels.card = n) (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hD : 0 ≤ D) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (bs : Fin 3 → Sc) (hb : ∀ i x, bs i x = (B i (a, x) : ℂ)) (w wt U : Sc)
    (E₁ E₂ : L² →L[ℂ] L²) (hE₁ : ‖E₁‖ ≤ D * H ^ (2 * n + 20))
    (hE₂ : ‖E₂‖ ≤ D * H ^ (2 * n + 20)) :
    let w₀ := T (w.toLp 2 volume)
    let w₁ := T (wt.toLp 2 volume)
    let U₀ := T (U.toLp 2 volume)
    let e := E₁ (T ((((H : ℂ)⁻¹) • w : Sc).toLp 2 volume)) -
      E₂ (T ((wt + adjointSpatialDriftSlice bs w).toLp 2 volume))
    let M := 2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w₀ ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • w₁ ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U₀ ξ) 2 volume →
    MemLp (e : Space → ℂ) 2 volume ∧
      (Real.exp (-F) * (H ^ 2)⁻¹ * ‖e‖) ^ 2 ≤
        8 * (D * (1 + M)) ^ 2 * (H ^ (1 / 4 : ℝ) *
          (annularTailX levels K Δ F₀ C H w₀ w₁ ^ 2 + annularTailY levels K Δ F₀ C H U₀ ^ 2)) := by
  intro w₀ w₁ U₀ e M hw hwt hU
  have heN : lpNorm (e : Space → ℂ) 2 volume = ‖e‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  have hscale : ‖T ((((H : ℂ)⁻¹) • w : Sc).toLp 2 volume)‖ = H⁻¹ * ‖w.toLp 2 volume‖ := by
    rw [LinearIsometryEquiv.norm_map]
    change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume (((H : ℂ)⁻¹) • w)‖ = _
    rw [map_smul, norm_smul, SchwartzMap.toLpCLM_apply,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
  have hw₁ : ‖E₁ (T ((((H : ℂ)⁻¹) • w : Sc).toLp 2 volume))‖ ≤
      (D * H ^ (2 * n + 20)) * (H⁻¹ * ‖w.toLp 2 volume‖) :=
    ((E₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE₁ (norm_nonneg _))).trans_eq
      (congrArg (fun t ↦ (D * H ^ (2 * n + 20)) * t) hscale)
  have hw₂ : ‖E₂ (T ((wt + adjointSpatialDriftSlice bs w).toLp 2 volume))‖ ≤
      (D * H ^ (2 * n + 20)) * ‖(wt + adjointSpatialDriftSlice bs w).toLp 2 volume‖ := by
    exact ((E₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE₂ (norm_nonneg _))).trans_eq
      (congrArg (fun t ↦ (D * H ^ (2 * n + 20)) * t) (LinearIsometryEquiv.norm_map T _))
  have hbound : lpNorm (e : Space → ℂ) 2 volume ≤
      D * H ^ (2 * n + 20) * (H⁻¹ * ‖w.toLp 2 volume‖ +
        ‖(wt + adjointSpatialDriftSlice bs w).toLp 2 volume‖ + ‖U.toLp 2 volume‖) := by
    rw [heN]
    refine (norm_sub_le _ _).trans ((add_le_add hw₁ hw₂).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (mul_nonneg hD (pow_nonneg hH.le _))
  refine ⟨Lp.memLp e, ?_⟩
  rw [← heN]
  exact level_gap_lower_rows_separated_product_sq hcard hH hsmall hF hD hΔ bs hb w wt U hw hwt hU hbound


/-- The free velocity row contains the divided commutator with the
scaled drift. The two zero-shift copies of the constant coefficient
cancel exactly. -/
theorem fourier_scheduled_free_velocity_divided_commutator
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {lo hi a c h δ b : ℝ} (hh : 0 < h)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    {A : Space → ℝ} (hAi : Integrable A Σ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let F := physicalLevelVelocityCoefficient B b
    let v := fun x ↦ ((2 * physicalLevelKernelTest (levelMidpointTimeDerivative k) w (a, x) +
      (F (physicalLevelKernelTest k w) (a, x) - physicalLevelKernelTest k (F w) (a, x)) : ℝ) : ℂ)
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let q := fun j : Fin 3 ↦ levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
    let Q := fun j ↦ weylFourierOp Σ (q j)
    let D := weylFourierOp volume (levelScaledGraphDriftAmplitude B a (H a))
    Measurable (Function.uncurry (q 0)) →
    (∀ z ξ, ‖q 0 z ξ‖ ≤ A z) →
    Integrable v ∧ MemLp (𝓕 v) 2 volume ∧
      ∀ ξ, 𝓕 v ξ = 2 * (Q 1 u ξ - (H a : ℂ)⁻¹ * (Q 0 (D u) ξ - D (Q 0 u) ξ)) := by
  intro H p k F v u q Q D hqm hq
  let d := weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1)
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHc : (H a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hD (f : Space → ℂ) (x : Space) : D f x = (H a : ℂ) * d f x := by
    simp only [D, d, weylFourierOp, levelScaledGraphDriftAmplitude, Complex.ofReal_one, one_mul,
      mul_assoc, integral_const_mul]
  let s := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  have hs (x : Space) : s x = (w (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  have hsu : ⇑(𝓕 s : Sc) = u := by
    rw [SchwartzMap.fourier_coe, funext hs]
    rfl
  have hsd : ⇑(𝓕 (adjointSpatialDriftSlice bs s) : Sc) = d u := by
    funext x
    have hx := fourier_levelScaledGraphDriftAmplitude B a 1 bs hb s x
    rw [Complex.ofReal_one, one_mul, hsu] at hx
    rw [hx]
  have hi (f : Sc) (x : Space) :
      Integrable (fun z ↦ q 0 z (x - (1 / 2 : ℝ) • z) * f (x - z)) Σ := by
    have hm : Measurable (fun z ↦ q 0 z (x - (1 / 2 : ℝ) • z)) :=
      hqm.comp (measurable_id.prodMk ((measurable_const (a := x)).sub
        (measurable_id.const_smul (1 / 2 : ℝ))))
    refine (hAi.mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (hm.mul (f.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hq _ _) (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
      ((norm_nonneg _).trans (hq z 0))
  have hlin (f : Space → ℂ) (d₀ : ℂ) (x : Space) :
      Q 0 (fun y ↦ d₀ * f y) x = d₀ * Q 0 f x := by
    simp only [Q, weylFourierOp, mul_left_comm (q 0 _ _), integral_const_mul]
  have hcancel (x : Space) :
      Q 0 (fun y ↦ 2 * d u y + (2 * (b : ℂ)) * u y) x =
        2 * Q 0 (d u) x + (2 * (b : ℂ)) * Q 0 u x := by
    have h₁ := hi (𝓕 (adjointSpatialDriftSlice bs s)) x
    have h₀ := hi (𝓕 s) x
    have h₁' : Integrable (fun z ↦ q 0 z (x - (1 / 2 : ℝ) • z) * d u (x - z)) Σ :=
      hsd ▸ h₁
    have h₀' : Integrable (fun z ↦ q 0 z (x - (1 / 2 : ℝ) • z) * u (x - z)) Σ :=
      hsu ▸ h₀
    simp only [Q, weylFourierOp, mul_add, mul_left_comm (q 0 _ _)]
    rw [integral_add (h₁'.const_mul 2) (h₀'.const_mul (2 * (b : ℂ))), integral_const_mul, integral_const_mul]
  obtain ⟨hvI, hvL, hv⟩ := fourier_scheduled_free_velocity_row hS hy₀ hout
    (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi hw hwc hB bs hb
  refine ⟨hvI, hvL, fun x ↦ ?_⟩
  change ∀ x, 𝓕 v x = 2 * Q 1 u x +
    (2 * d (Q 0 u) x + (2 * (b : ℂ)) * Q 0 u x -
      Q 0 (fun y ↦ 2 * d u y + (2 * (b : ℂ)) * u y) x) at hv
  rw [hv, hcancel, funext (hD u), hlin, hD]
  have heq : (H a : ℂ)⁻¹ * ((H a : ℂ) * Q 0 (d u) x - (H a : ℂ) * d (Q 0 u) x) =
      Q 0 (d u) x - d (Q 0 u) x := by
    rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ hHc, one_mul]
  rw [heq]
  ring


universe u

/-- Midpoint actions with different numbers of shifts can be added
before Fourier synthesis. This identifies sums of the time-jet and
Poisson terms even when their shift measures differ. -/
theorem ae_level_gap_add_midpoint_action_eq_of_radian_synthesis
    {I J : Type u} {L : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace L]
    {μ : Measure I} {ν : Measure J} {τ : Measure L}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite τ]
    {s : I → Space} {t : J → Space} {r : L → Space}
    {a : I → Space → ℂ} {b : J → Space → ℂ} {c : L → Space → ℂ}
    {A : I → ℝ} {B : J → ℝ} {C : L → ℝ}
    (hs : Measurable s) (ht : Measurable t) (hr : Measurable r)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hAi : Integrable A μ) (hBi : Integrable B ν) (hCi : Integrable C τ)
    (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (hB : ∀ p ξ, ‖b p ξ‖ ≤ B p) (hC : ∀ p ξ, ‖c p ξ‖ ≤ C p)
    (he : ∀ ξ y, (∫ p, radianPhase y (s p) * a p ξ ∂μ) +
      (∫ p, radianPhase y (t p) * b p ξ ∂ν) = ∫ p, radianPhase y (r p) * c p ξ ∂τ)
    (u : Sc) :
    (levelMidpointShiftIntegral μ s a u + levelMidpointShiftIntegral ν t b u) =ᵐ[volume]
      levelMidpointShiftIntegral τ r c u := by
  let m := Measure.map (Sum.inl : I → I ⊕ J) μ + Measure.map (Sum.inr : J → I ⊕ J) ν
  let S := Sum.elim s t
  let F := Sum.elim a b
  let D := Sum.elim A B
  let : IsFiniteMeasure m := by unfold m; infer_instance
  have he₁ : MeasurableEmbedding (Sum.inl : I → I ⊕ J) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h ↦ h.inl_image⟩
  have he₂ : MeasurableEmbedding (Sum.inr : J → I ⊕ J) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h ↦ h.inr_image⟩
  have hS : Measurable S := hs.sumElim ht
  have hF : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = Sum.elim (Function.uncurry a) (Function.uncurry b) ∘
        MeasurableEquiv.sumProdDistrib I J Space := by
      funext p
      rcases p with ⟨p | p, ξ⟩ <;> rfl
    rw [heq]
    exact (ha.sumElim hb).comp (MeasurableEquiv.sumProdDistrib I J Space).measurable
  have hD : ∀ p ξ, ‖F p ξ‖ ≤ D p := by
    intro p ξ
    cases p with
    | inl p => exact hA p ξ
    | inr p => exact hB p ξ
  have hDi : Integrable D m :=
    ((he₁.integrable_map_iff (g := D)).2 hAi).add_measure ((he₂.integrable_map_iff (g := D)).2 hBi)
  have hInt (v : I ⊕ J → ℂ) (hv₁ : Integrable (v ∘ Sum.inl) μ)
      (hv₂ : Integrable (v ∘ Sum.inr) ν) :
      ∫ p, v p ∂m = (∫ p, v (Sum.inl p) ∂μ) + (∫ p, v (Sum.inr p) ∂ν) := by
    rw [integral_add_measure ((he₁.integrable_map_iff).2 hv₁) ((he₂.integrable_map_iff).2 hv₂),
      he₁.integral_map, he₂.integral_map]
  have hSynth (ξ y : Space) : (∫ p, radianPhase y (S p) * F p ξ ∂m) =
      ∫ p, radianPhase y (r p) * c p ξ ∂τ := by
    have hphase : Continuous (fun z : Space ↦ radianPhase y z) := by
      unfold radianPhase
      fun_prop
    have hi₁ : Integrable (fun p ↦ radianPhase y (s p) * a p ξ) μ := by
      refine hAi.mono' ((hphase.measurable.comp hs).mul
        (ha.comp measurable_prodMk_right)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_radianPhase, one_mul]
      exact hA p ξ
    have hi₂ : Integrable (fun p ↦ radianPhase y (t p) * b p ξ) ν := by
      refine hBi.mono' ((hphase.measurable.comp ht).mul
        (hb.comp measurable_prodMk_right)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_radianPhase, one_mul]
      exact hB p ξ
    exact (hInt (fun p ↦ radianPhase y (S p) * F p ξ) hi₁ hi₂).trans (he ξ y)
  have hEq := ae_level_gap_midpoint_action_eq_of_radian_synthesis hS hr hF hc
    (hAm.sumElim hBm) hCm hDi hCi hD hC hSynth u
  have hAct : levelMidpointShiftIntegral m S F u =
      levelMidpointShiftIntegral μ s a u + levelMidpointShiftIntegral ν t b u := by
    funext x
    have hi {P : Type u} [MeasurableSpace P] {η : Measure P} {s : P → Space}
        {a : P → Space → ℂ} {D : P → ℝ}
        (hs : Measurable s) (ha : Measurable (Function.uncurry a)) (hDi : Integrable D η)
        (hD : ∀ p ξ, ‖a p ξ‖ ≤ D p) :
        Integrable (fun p ↦ a p (x - (1 / 2 : ℝ) • s p) * u (x - s p)) η := by
      refine (hDi.mul_const (SchwartzMap.seminorm ℝ 0 0 u)).mono'
        (((ha.comp (measurable_id.prodMk ((measurable_const (a := x)).sub
          (hs.const_smul (1 / 2 : ℝ))))).mul
          (u.continuous.measurable.comp (measurable_const.sub hs))).aestronglyMeasurable)
        (.of_forall fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hD p _) (u.norm_le_seminorm ℝ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hD p x))
    exact hInt (fun p ↦ F p (x - (1 / 2 : ℝ) • S p) * u (x - S p))
      (hi hs ha hAi hA) (hi ht hb hBi hB)
  rwa [hAct] at hEq


/-- The time-jet and Poisson actions of the free velocity principal
operator synthesize the canonical physical row. This equality is on
the Schwartz core in the actual cycles-frequency variable. -/
theorem ae_scheduled_gap_velocity_principal_synthesis
    {ν : Measure Space} [IsFiniteMeasure ν]
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (lo hi a : ℝ) (y₀ : Space)
    {J : Space → ℝ} (hJm : Measurable J) (hJ : ∀ z, 0 < J z) (hJi : Integrable J Σ)
    {f : Space → Space → ℂ} {F : Space × Space → ℂ} {m : ℝ}
    (hf : WeylAmplitudeBounds f m) (hν : Integrable (fun z : Space ↦ ‖z‖) ν)
    (hF : Differentiable ℝ F) (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ)) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let q := fun j z ξ ↦ levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z ξ / (J z : ℂ)
    let a₁ (z ξ : Space) := (2 : ℂ) * q 1 z ξ
    let a₂ (p : Space × Space) (ξ : Space) := -(weylPairPoissonAmplitude (q 0) f p ξ / Complex.I)
    let row (y ξ : Space) := (levelGapPrincipalRowSymbols H g lo hi a F F F (κ • y) ξ).1
    let v (z ξ : Space) := levelGapShiftAmplitude row (row y₀) z ξ / (J z : ℂ)
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j y₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j y₀ ξ)) →
    WeylAmplitudeBounds (q 0) 0 → Integrable (fun z : Space ↦ ‖z‖) μ →
    (∀ ξ, ContDiff ℝ 8 (fun y ↦ row y ξ - row y₀ ξ) ∧
      HasCompactSupport (fun y ↦ row y ξ - row y₀ ξ)) →
    Measurable (Function.uncurry a₁) → Measurable (Function.uncurry a₂) →
    Measurable (Function.uncurry v) →
    ∀ (A C : Space → ℝ) (B : Space × Space → ℝ),
      Measurable A → Measurable B → Measurable C →
      Integrable A μ → Integrable B (μ.prod ν) → Integrable C μ →
      (∀ z ξ, ‖a₁ z ξ‖ ≤ A z) → (∀ p ξ, ‖a₂ p ξ‖ ≤ B p) →
      (∀ z ξ, ‖v z ξ‖ ≤ C z) →
      ∀ u : Sc,
        (fun ξ ↦ 2 * weylFourierOp μ (q 1) u ξ + weylPairIntegral μ ν a₂ u ξ) =ᵐ[volume]
          weylFourierOp μ v u := by
  intro μ jphys q a₁ a₂ row v hdata hq hμ hrow hma hmb hmv A C B hAm hBm hCm hAi hBi hCi hA hB hC u
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hJi.hasFiniteIntegral
  have hnκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hmul {P : Type} [MeasurableSpace P] {ω₀ : Measure P}
      (a b : P → ℂ) (c : ℂ) :
      (∫ p, a p * (c * b p) ∂ω₀) = c * ∫ p, a p * b p ∂ω₀ := by
    simp only [mul_left_comm (a _) c, integral_const_mul]
  have ha₂ (p : Space × Space) (ξ : Space) :
      a₂ p ξ = (-Complex.I⁻¹) * weylPairPoissonAmplitude (q 0) f p ξ := by
    dsimp only [a₂]
    ring
  have hrec (ξ Y : Space) :
      (∫ p, radianPhase Y p * a₁ p ξ ∂μ) +
        (∫ p : Space × Space, radianPhase Y (p.1 + p.2) * a₂ p ξ ∂(μ.prod ν)) =
        ∫ p, radianPhase Y p * v p ξ ∂μ := by
    let y := κ⁻¹ • Y
    have hY : κ • y = Y := by dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hnκ, one_smul]
    have hcoeff := congrArg Prod.fst (levelGapPrincipalRowSymbols_eq_synthesis hH hg lo hi a y₀
      hJm hJ hJi hf hf hν hF hF hfrec hfrec hfrec hdata hq hμ y ξ)
    change 2 * weylShiftSymbol μ (q 1) (κ • y) ξ -
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) f) (κ • y) ξ / Complex.I = row y ξ at hcoeff
    rw [← hY]
    calc
      _ = 2 * weylShiftSymbol μ (q 1) (κ • y) ξ -
          weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) f) (κ • y) ξ / Complex.I := by
        simp only [a₁, ha₂, weylShiftSymbol, weylPairShiftSymbol]
        rw [hmul (ω₀ := μ) (radianPhase (κ • y)) (fun z ↦ q 1 z ξ) 2,
          hmul (ω₀ := μ.prod ν) (fun p ↦ radianPhase (κ • y) (p.1 + p.2))
            (fun p ↦ weylPairPoissonAmplitude (q 0) f p ξ) (-Complex.I⁻¹)]
        ring
      _ = row y ξ := hcoeff
      _ = _ := (weylShiftSymbol_weighted_levelGapShiftAmplitude hJm hJ y ξ
        (hrow ξ).1 (hrow ξ).2).symm
  have huu := ae_level_gap_add_midpoint_action_eq_of_radian_synthesis
    (s := id) (t := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    measurable_id (measurable_fst.add measurable_snd) measurable_id hma hmb hmv
    hAm hBm hCm hAi hBi hCi hA hB hC hrec u
  filter_upwards [huu] with ξ hx
  change (∫ z, a₁ z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z) ∂μ) +
    weylPairIntegral μ ν a₂ u ξ = weylFourierOp μ v u ξ at hx
  rw [show (∫ z, a₁ z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z) ∂μ) =
      2 * weylFourierOp μ (q 1) u ξ by
    simp only [a₁, mul_assoc, integral_const_mul, weylFourierOp]] at hx
  exact hx


/-- For the displacement principal row the synthesized velocity is
composed with the scaled drift at the common midpoint. The other
two-shift terms and the second time jet synthesize the same canonical
displacement row as the physical insertion. -/
theorem ae_scheduled_gap_displacement_principal_synthesis
    {ν : Measure Space} [IsFiniteMeasure ν]
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (lo hi a : ℝ) (y₀ : Space)
    {J : Space → ℝ} (hJm : Measurable J) (hJ : ∀ z, 0 < J z) (hJi : Integrable J Σ)
    {f k d : Space → Space → ℂ} {F G D : Space × Space → ℂ} {m₁ m₂ : ℝ}
    (hf : WeylAmplitudeBounds f m₁) (hk : WeylAmplitudeBounds k m₂)
    (hν : Integrable (fun z : Space ↦ ‖z‖) ν)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ))
    (hkrec : ∀ y ξ, weylShiftSymbol ν k y ξ = G (y, ξ))
    (hdrec : ∀ y ξ, weylShiftSymbol ν d y ξ = D (y, ξ)) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let q := fun j z ξ ↦ levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z ξ / (J z : ℂ)
    let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
    let vel (y ξ : Space) := (rs (κ • y) ξ).1
    let disp (y ξ : Space) := (rs (κ • y) ξ).2
    let v (z ξ : Space) := levelGapShiftAmplitude vel (vel y₀) z ξ / (J z : ℂ)
    let a₁ (z ξ : Space) := (-(H a : ℂ)) * q 2 z ξ
    let b₁ (p : Space × Space) (ξ : Space) := v p.1 ξ * d p.2 ξ
    let b₂ (p : Space × Space) (ξ : Space) := q 1 p.1 ξ * f p.2 ξ
    let b₃ (p : Space × Space) (ξ : Space) := weylPairPoissonAmplitude (q 0) k p ξ
    let a₂ (p : Space × Space) (ξ : Space) :=
      b₁ p ξ - (H a : ℂ) * (b₂ p ξ - b₃ p ξ / Complex.I)
    let u₀ (z ξ : Space) := levelGapShiftAmplitude disp (disp y₀) z ξ / (J z : ℂ)
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j y₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j y₀ ξ)) →
    WeylAmplitudeBounds (q 0) 0 → Integrable (fun z : Space ↦ ‖z‖) μ →
    (∀ ξ, ContDiff ℝ 8 (fun y ↦ vel y ξ - vel y₀ ξ) ∧
      HasCompactSupport (fun y ↦ vel y ξ - vel y₀ ξ)) →
    (∀ ξ, ContDiff ℝ 8 (fun y ↦ disp y ξ - disp y₀ ξ) ∧
      HasCompactSupport (fun y ↦ disp y ξ - disp y₀ ξ)) →
    (∀ ξ, Integrable (fun p ↦ b₁ p ξ) (μ.prod ν) ∧
      Integrable (fun p ↦ b₂ p ξ) (μ.prod ν) ∧ Integrable (fun p ↦ b₃ p ξ) (μ.prod ν)) →
    Measurable (Function.uncurry a₁) → Measurable (Function.uncurry a₂) →
    Measurable (Function.uncurry u₀) →
    ∀ (A C : Space → ℝ) (B : Space × Space → ℝ),
      Measurable A → Measurable B → Measurable C →
      Integrable A μ → Integrable B (μ.prod ν) → Integrable C μ →
      (∀ z ξ, ‖a₁ z ξ‖ ≤ A z) → (∀ p ξ, ‖a₂ p ξ‖ ≤ B p) →
      (∀ z ξ, ‖u₀ z ξ‖ ≤ C z) →
      ∀ u : Sc,
        (weylFourierOp μ a₁ u + weylPairIntegral μ ν a₂ u) =ᵐ[volume] weylFourierOp μ u₀ u := by
  intro μ jphys q rs vel disp v a₁ b₁ b₂ b₃ a₂ u₀ hdata hq hμ hv hd hbi hma hmb hmc
    A C B hAm hBm hCm hAi hBi hCi hA hB hC u
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hJi.hasFiniteIntegral
  have hnκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hrec (ξ Y : Space) :
      (∫ p, radianPhase Y p * a₁ p ξ ∂μ) +
        (∫ p : Space × Space, radianPhase Y (p.1 + p.2) * a₂ p ξ ∂(μ.prod ν)) =
        ∫ p, radianPhase Y p * u₀ p ξ ∂μ := by
    let y := κ⁻¹ • Y
    have hY : κ • y = Y := by dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hnκ, one_smul]
    let pθ := fun p : Space × Space ↦ radianPhase Y (p.1 + p.2)
    have hpm : Measurable pθ := by unfold pθ radianPhase; fun_prop
    have hphase {b : Space × Space → ℂ} (hb : Integrable b (μ.prod ν)) :
        Integrable (fun p ↦ pθ p * b p) (μ.prod ν) := by
      refine hb.norm.mono' (hpm.aestronglyMeasurable.mul hb.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [norm_mul, show ‖pθ p‖ = 1 from norm_radianPhase _ _, one_mul]
    obtain ⟨hb₁, hb₂, hb₃⟩ := hbi ξ
    have hmul {P : Type} [MeasurableSpace P] {η : Measure P}
        (a b : P → ℂ) (c : ℂ) :
        (∫ p, a p * (c * b p) ∂η) = c * ∫ p, a p * b p ∂η := by
      simp only [mul_left_comm (a _) c, integral_const_mul]
    have hPair :
        (∫ p, pθ p * a₂ p ξ ∂(μ.prod ν)) =
          weylPairShiftSymbol μ ν b₁ Y ξ - (H a : ℂ) *
            (weylPairShiftSymbol μ ν b₂ Y ξ - weylPairShiftSymbol μ ν b₃ Y ξ / Complex.I) := by
      have he (p : Space × Space) : pθ p * a₂ p ξ = pθ p * b₁ p ξ -
          (H a : ℂ) * (pθ p * b₂ p ξ - (Complex.I⁻¹ * (pθ p * b₃ p ξ))) := by
        dsimp only [a₂]
        ring
      simp only [he, weylPairShiftSymbol]
      have hleft := hphase hb₁
      have hright := ((hphase hb₂).sub ((hphase hb₃).const_mul Complex.I⁻¹)).const_mul (H a : ℂ)
      refine (integral_sub hleft hright).trans ?_
      rw [integral_const_mul]
      simp only [Pi.sub_apply]
      have hright' := integral_sub (hphase hb₂) ((hphase hb₃).const_mul Complex.I⁻¹)
      rw [hright', integral_const_mul]
      dsimp only [pθ]
      ring
    have hJet :
        (∫ p, radianPhase Y p * a₁ p ξ ∂μ) =
          -(H a : ℂ) * weylShiftSymbol μ (q 2) Y ξ :=
      hmul (radianPhase Y) (fun z ↦ q 2 z ξ) (-(H a : ℂ))
    have hvY : weylShiftSymbol μ v Y ξ = vel y ξ := by
      rw [← hY]
      exact weylShiftSymbol_weighted_levelGapShiftAmplitude hJm hJ y ξ (hv ξ).1 (hv ξ).2
    have hdY : weylShiftSymbol μ u₀ Y ξ = disp y ξ := by
      rw [← hY]
      exact weylShiftSymbol_weighted_levelGapShiftAmplitude hJm hJ y ξ (hd ξ).1 (hd ξ).2
    have hProd : weylPairShiftSymbol μ ν b₁ Y ξ = vel y ξ * weylShiftSymbol ν d Y ξ := by
      dsimp only [b₁]
      rw [weyl_pair_shift_symbol_mul, hvY]
    have hcoeff := levelGapPrincipalRowSymbols_eq_synthesis hH hg lo hi a y₀
      hJm hJ hJi hf hk hν hF hG hfrec hkrec hdrec hdata hq hμ y ξ
    have hvel := congrArg Prod.fst hcoeff
    have hdisp := congrArg Prod.snd hcoeff
    change 2 * weylShiftSymbol μ (q 1) (κ • y) ξ -
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) f) (κ • y) ξ / Complex.I = vel y ξ at hvel
    change (2 * weylShiftSymbol μ (q 1) (κ • y) ξ -
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) f) (κ • y) ξ / Complex.I) *
      weylShiftSymbol ν d (κ • y) ξ - (H a : ℂ) * (weylShiftSymbol μ (q 2) (κ • y) ξ +
        weylPairShiftSymbol μ ν b₂ (κ • y) ξ - weylPairShiftSymbol μ ν b₃ (κ • y) ξ / Complex.I) =
          disp y ξ at hdisp
    rw [hvel, hY] at hdisp
    rw [hJet, hPair, hProd]
    change _ = weylShiftSymbol μ u₀ Y ξ
    calc
      _ = vel y ξ * weylShiftSymbol ν d Y ξ -
        (H a : ℂ) * (weylShiftSymbol μ (q 2) Y ξ + weylPairShiftSymbol μ ν b₂ Y ξ -
          weylPairShiftSymbol μ ν b₃ Y ξ / Complex.I) := by ring
      _ = disp y ξ := hdisp
      _ = _ := hdY.symm
  exact ae_level_gap_add_midpoint_action_eq_of_radian_synthesis
    (s := id) (t := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    measurable_id (measurable_fst.add measurable_snd) measurable_id hma hmb hmc
    hAm hBm hCm hAi hBi hCi hA hB hC hrec u

end NLW
