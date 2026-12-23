module

public import NLW.Acoustic.SeedInnerUniform
public import NLW.Acoustic.SeedInnerShift
public import NLW.Acoustic.OuterExactQuietCubic
public import NLW.Acoustic.OuterExactGraph
public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.BaseFamilyOuterGlobalPhase
import all NLW.Acoustic.BaseFamilyOuterGlobalProfile
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.SeedTaperOutgoingGood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs through the transition in the charts

Section 4.1, (4.8), with a further correction for `r < 0`. Over the sphere and for small `ε` the
height `outerExactGraphHeight` with the global outgoing primitive, the correction `B₁` and any
function `e` is `1 + ε² (b - ε² χ e)`, where `1 + ε² b` are the moving graphs and `χ` is the cutoff
in the graph parameter. If a small change `d` of the radius vanishes for `r ≥ -1`, there is an `e`
for which `ε² χ e` is the change of a given function of the algebra under `r ↦ r + ε² d`. Both
statements are for `left + 1 < r < hi - 1`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The capped null height is the null height up to `1 + η`. -/
private theorem cap_eq {η : ℝ} (hη : 0 < η) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) (1 + η)) : outerGlobalCap η hη κ = κ := by
  have h : ∫ t in (1 / 4 : ℝ)..κ, outerGlobalCapBump η hη t = ∫ _ in (1 / 4 : ℝ)..κ, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (-(1 / 2) : ℝ) (1 + η) :=
      (uIcc_subset_Icc (show (1 / 4 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 + η) from ⟨by norm_num, by linarith only [hη]⟩) hκ) ht
    apply (outerGlobalCapBump η hη).one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(3 / 4 + η) ≤ t - 1 / 4 ∧ t - 1 / 4 ≤ 3 / 4 + η
    constructor <;> linarith only [ht'.1, ht'.2, hη]
  rw [outerGlobalCap, h, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Section 4.1: for the graph parameters `-η ≤ s ≤ 3 / 2` the global primitive is the spherical
outgoing primitive of the packets. -/
theorem seedInner_globalPrimitive_eq {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d) {η : ℝ} (hη : 0 < η)
    {ε : ℝ} (hε : ε ≠ 0) {s : ℝ} (hs : s ∈ Icc (-η) (3 / 2)) (θ : Angles) (x : Space) :
    outerGlobalPrimitive P ε η hη (s, θ, x) = layerSphericalOutgoingPrimitive P ε (-s / ε) x ((2 * Real.pi) • θ) := by
  have hκ : 1 - s ∈ Icc (-(1 / 2) : ℝ) (1 + η) := by
    constructor <;> linarith only [hs.1, hs.2]
  have he : 1 + ε * (-s / ε) = 1 - s := by field_simp; ring
  simp only [outerGlobalPrimitive, outerGlobalModeSum, layerSphericalOutgoingPrimitive,
    outerExpansionSphereSum, layerActualOutgoingPrimitive, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [outerGlobalModePoint_eq]
  simp only [cap_eq hη hκ, outerGlobalChartMode, outerGlobalProjection_apply, outerGlobalTimeMode]

namespace SeedTaperAtlas

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀

/-- The further correction of the graphs (4.8) for `r < 0`. If `F` belongs to the algebra and the
small change `d` of the radius vanishes for `r ≥ -1`, there are smooth functions `e i` with unit
periods, such that over the sphere and for `left + 1 < r < hi - 1` the change of `F` under `r ↦ r +
ε² d` is `-ε² χ(r) e(ε² r, ·)`, where `χ` is the cutoff of the graphs. For small `ε` the functions
and their derivatives `ε² ∂_s = ∂_r` are at most `ε⁻¹` there. -/
theorem exists_seedInner_height_correction {F d : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hF : (𝔸).Good F)
    (hd : (𝔸).SeedInnerSmall d) (hd₀ : ∀ k q, -1 ≤ q.1.1 → d k q = 0) : ∃ e : {i // S.eps i ≤ ε₀} → Phys → ℝ,
      (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) ∧
      (∀ i, ∀ k, (𝔸).base k = i → ∀ z ∈ (𝔸).seedInnerDom k (Ioo ((𝔸).left i + 1) (hi - 1)), ‖z.2.2‖ = 1 →
        (𝔸).seedInnerShift d F k ((𝔸).seedInnerChart k z) = F k ((𝔸).seedInnerChart k z) - (𝔸).eps i ^ 2 *
          (outerExactGraphCutoff ((𝔸).eps i) ((𝔸).eps i ^ 2 * z.1) * e i ((𝔸).eps i ^ 2 * z.1, z.2))) ∧
      ∃ ε₁ > (0 : ℝ), ∀ i, (𝔸).eps i ≤ ε₁ → ∀ r ∈ Ioo ((𝔸).left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
        |e i ((𝔸).eps i ^ 2 * r, θ, (y : Space))| ≤ ((𝔸).eps i)⁻¹ ∧
          |(𝔸).eps i ^ 2 * fderiv ℝ (e i) ((𝔸).eps i ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ ((𝔸).eps i)⁻¹ := by
  obtain ⟨E, hE, he⟩ := hd.shift_eqMod hF
  have hrad (i) : (𝔸).eps i * ((𝔸).radius i / (𝔸).eps i) = (𝔸).radius i := mul_div_cancel₀ _ ((𝔸).eps_pos i).ne'
  choose f hf using fun i ↦ exists_seedInnerReading (A := 𝔸) (i := i) (I := Ioo ((𝔸).left i + 1) (hi - 1)) hE.neg isOpen_Ioo
    subset_rfl (hrad i)
  let T (i : {i // S.eps i ≤ ε₀}) : Phys → Phys := fun x ↦ (((𝔸).eps i ^ 2)⁻¹ * x.1, x.2)
  have hT (i) : ContDiff ℝ ∞ (T i) := (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hTr (i) (r : ℝ) (z : Angles × Space) : T i ((𝔸).eps i ^ 2 * r, z) = (r, z) :=
    Prod.ext (inv_mul_cancel_left₀ (pow_ne_zero 2 ((𝔸).eps_pos i).ne') r) rfl
  refine ⟨fun i ↦ f i ∘ T i, fun i ↦ ⟨(hf i).smooth.comp (hT i), fun j x ↦ ?_⟩, fun i k hk z hz hz₁ ↦ ?_, ?_⟩
  · have h₁ : T i (x + acousticPhysicalAnglePeriod j) = T i x + acousticPhysicalAnglePeriod j := by
      refine Prod.ext ?_ rfl
      change ((𝔸).eps i ^ 2)⁻¹ * (x.1 + 0) = ((𝔸).eps i ^ 2)⁻¹ * x.1 + 0
      rw [add_zero, add_zero]
    exact (congrArg (f i) h₁).trans ((hf i).periodic j (T i x))
  · have hq : (𝔸).seedInnerChart k z ∈ (𝔸).dom k := seedInnerChart_mem (fun r hr ↦ by
      rw [(𝔸).lo_eq, hk]
      exact ⟨by linarith only [hr.1], by
        change r < hi
        linarith only [hr.2]⟩) hz
    have h₁ : f i z = -E k ((𝔸).seedInnerChart k z) := (hf i).reads k hk z hz hz₁
    have h₂ : (f i ∘ T i) ((𝔸).eps i ^ 2 * z.1, z.2) = -E k ((𝔸).seedInnerChart k z) := by
      rw [Function.comp_apply, hTr]
      exact h₁
    have h₃ := he k _ hq
    beta_reduce
    rw [h₂]
    have hε := (𝔸).eps_pos i
    by_cases hr : -1 ≤ z.1
    · -- The change of the radius vanishes.
      have h₄ : (𝔸).seedInnerShift d F k ((𝔸).seedInnerChart k z) = F k ((𝔸).seedInnerChart k z) := by
        have h₅ : d k ((𝔸).seedInnerChart k z) = 0 := hd₀ k _ hr
        change F k (((_ + _ * d k ((𝔸).seedInnerChart k z), _), _)) = _
        rw [h₅, mul_zero, add_zero]
      rw [h₄] at h₃ ⊢
      have h₅ : E k ((𝔸).seedInnerChart k z) = 0 := by
        have h₆ : (𝔸).eps ((𝔸).base k) ^ 2 * E k ((𝔸).seedInnerChart k z) = 0 := by linarith only [h₃]
        exact (mul_eq_zero.mp h₆).resolve_left (pow_ne_zero 2 ((𝔸).eps_pos _).ne')
      rw [h₅, neg_zero, mul_zero, mul_zero, sub_zero]
    · have h₄ : outerExactGraphCutoff ((𝔸).eps i) ((𝔸).eps i ^ 2 * z.1) = 1 := by
        refine outerExactGraphCutoff_eq_one hε ?_
        have h₅ : (𝔸).eps i ^ 2 * z.1 ≤ (𝔸).eps i ^ 2 * (-1) :=
          mul_le_mul_of_nonneg_left (not_le.mp hr).le (pow_pos hε 2).le
        linarith only [h₅]
      rw [h₃, h₄, hk]
      ring
  · obtain ⟨C, hC, b, hw⟩ := hE.neg.exists_seedInner_word_le 1
    obtain ⟨ε₁, hε₁, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ C b
    refine ⟨ε₁, hε₁, fun i hi' r hr θ y ↦ ?_⟩
    have hε := (𝔸).eps_pos i
    have hbd (v : List AcousticMixedLetter) (hv : v.length ≤ 1) :
        |dampingAmbientWord ((𝔸).radius i / (𝔸).eps i) (f i) v (r, (θ, (y : Space)))| ≤ ((𝔸).eps i)⁻¹ := by
      refine (hw i _ (f i) _ (hf i).reads (hf i).smooth (hf i).periodic isOpen_Ioo subset_rfl (hrad i) v hv r hr θ y).trans ?_
      rw [← one_div, le_div_iff₀' hε]
      exact hsmall i hi' r (by linarith only [hr.1]) (by linarith only [hr.2])
    have h₀ := hbd [] (Nat.zero_le _)
    have h₁ := hbd [none] le_rfl
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, hTr]
      exact h₀
    · have h₂ : HasFDerivAt (T i) ((((𝔸).eps i ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
          (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) ((𝔸).eps i ^ 2 * r, θ, (y : Space)) :=
        ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul _).prodMk hasFDerivAt_snd
      have h₃ := (((hf i).smooth.differentiable (by simp)) (T i ((𝔸).eps i ^ 2 * r, θ, (y : Space)))).hasFDerivAt.comp _ h₂
      have h₄ : fderiv ℝ (f i ∘ T i) ((𝔸).eps i ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0) =
          ((𝔸).eps i ^ 2)⁻¹ * fderiv ℝ (f i) (r, θ, (y : Space)) (1, (0, 0), 0) := by
        refine (DFunLike.congr_fun h₃.fderiv (1, (0, 0), 0)).trans ?_
        rw [hTr]
        have h₅ : ((((𝔸).eps i ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
            (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) ((1, (0, 0), 0) : Phys) =
              ((𝔸).eps i ^ 2)⁻¹ • ((1, (0, 0), 0) : Phys) :=
          Prod.ext rfl (smul_zero _).symm
        refine (congrArg (fun v : Phys ↦ fderiv ℝ (f i) (r, θ, (y : Space)) v) h₅).trans ?_
        beta_reduce
        rw [map_smul, smul_eq_mul]
      rw [h₄, mul_inv_cancel_left₀ (pow_ne_zero 2 hε.ne')]
      exact h₁

end SeedTaperAtlas

/-- A packet family with fewer parameters. -/
private def restrict {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar) (s : ι → Prop) :
    SeedTaperPacketFamily {i // s i} N Λ aStar where
  J i := P.J i.1
  D i := P.D i.1
  d i := P.d i.1
  eps i := P.eps i.1
  packet i := P.packet i.1
  D_ge i := P.D_ge i.1
  J_ge i := P.J_ge i.1
  D_sq_le i := P.D_sq_le i.1
  eps_pos i := P.eps_pos i.1
  eps_le_one i := P.eps_le_one i.1
  N_pos := P.N_pos

/-- The outgoing primitive in the charts is the one on the sphere, for all parameters with small
`ε`. -/
private theorem exists_outgoing_eq {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (P : SeedTaperPacketFamily ι N Λ aStar) : ∃ η > (0 : ℝ), ∀ k : P.ChartIndex, P.eps k.1 ≤ η → ∀ q ∈ P.atlas.dom k,
      P.outgoing k q = layerSphericalOutgoingPrimitive (P.packet k.1) (P.eps k.1) q.1.1 (P.atlas.point k q.1.2 : Space)
        (q.2 - (P.atlas.shear / P.eps k.1) • q.1.2) := by
  obtain ⟨η, hη, h⟩ := SeedTaperPacketFamily.exists_outgoing_eq_pull (aStar := aStar) hN hΛ
  refine ⟨η, hη, fun k hk q hq ↦ ?_⟩
  obtain ⟨i, l | c⟩ := k
  · exact h (restrict P fun i ↦ P.eps i ≤ η) (fun i ↦ i.2) ⟨⟨i, hk⟩, .inl l⟩ hq
  · exact h (restrict P fun i ↦ P.eps i ≤ η) (fun i ↦ i.2) ⟨⟨i, hk⟩, .inr c⟩ hq

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

/-- Section 4.1, (4.8): over the sphere the graph height with the correction `e` is `1 + ε²` times
the moving graphs minus `ε⁴ χ e`, for all small `ε`, on the whole logarithmic interval. The traces
`T` have the outgoing primitive of the history; the function `Hs` is linked to their correction. The
number `η` is the extension of the outgoing profile. -/
theorem exists_seedInner_graphHeight_eq (hN₁ : 1 ≤ N) (hΛ₁ : 0 < Λ) {T : SeedTaperTraces H.family.atlas}
    (hTo : T.outgoing = H.family.outgoing) {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
    (hs : T.Small M hi ε₀ hM hhi hε₀) {η : ℝ} (hη : 0 < η) : ∃ ε₁ > (0 : ℝ),
      ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs →
        ∀ (e : Phys → ℝ) (k), (H.family.atlas.layer M hi ε₀ hM hhi hε₀).base k = i →
          ∀ z ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerDom k
            (Ioo ((H.family.atlas.layer M hi ε₀ hM hhi hε₀).left i + 1) (hi - 1)), ‖z.2.2‖ = 1 →
            outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
              (i.1.eps ^ 2 * z.1, z.2) = 1 + i.1.eps ^ 2 * (T.rise ε₀ k ((H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerChart k z) -
                i.1.eps ^ 2 * (outerExactGraphCutoff i.1.eps (i.1.eps ^ 2 * z.1) * e (i.1.eps ^ 2 * z.1, z.2))) := by
  let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  obtain ⟨η₁, hη₁, hpull⟩ := exists_outgoing_eq hN₁ hΛ₁ H.family
  refine ⟨min (min 1 η) η₁, by positivity, fun i hi' Hs hlink e k hk z hz hz₁ ↦ ?_⟩
  have hε := i.1.eps_pos
  have hεη : i.1.eps ≤ η := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₁ : i.1.eps ≤ 1 := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεη₁ : i.1.eps ≤ η₁ := hi'.trans (min_le_right _ _)
  obtain ⟨r, θ, x⟩ := z
  subst hk
  have hε : 0 < k.1.1.eps := hε
  have hεη : k.1.1.eps ≤ η := hεη
  have hε₁ : k.1.1.eps ≤ 1 := hε₁
  have hεη₁ : k.1.1.eps ≤ η₁ := hεη₁
  let q := A.seedInnerChart k (r, θ, x)
  have hq : q ∈ A.dom k := seedInnerChart_mem (fun r hr ↦ by
    rw [A.lo_eq]
    exact ⟨by linarith only [hr.1], by
      change r < hi
      linarith only [hr.2]⟩) hz
  have hy : q.1.2 ∈ H.family.atlas.disk k.1 := hq.1.2
  -- The direction in the chart.
  have hpt : (H.family.atlas.point k.1 q.1.2 : Space) = x := by
    have h₁ : H.family.atlas.point k.1 q.1.2 = sphereNormalize x := point_seedInnerChart (A := A) hz
    rw [h₁, coe_sphereNormalize_of_ne_zero hz.2.1, hz₁, inv_one, one_smul]
  have hang : q.2 - (H.family.atlas.shear / k.1.1.eps) • q.1.2 = (2 * Real.pi) • θ := add_sub_cancel_right _ _
  -- The outgoing primitive.
  have hout := hs.outArg_le k q hq
  have hx₀ : |k.1.1.eps * r| ≤ 1 := by
    change |-(k.1.1.eps * r)| ≤ 1 at hout
    rwa [abs_neg] at hout
  have hs₀ : k.1.1.eps ^ 2 * r ∈ Icc (-η) (3 / 2) := by
    have h₁ : |k.1.1.eps ^ 2 * r| ≤ k.1.1.eps := by
      have h₂ : k.1.1.eps ^ 2 * r = k.1.1.eps * (k.1.1.eps * r) := by ring
      rw [h₂, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hx₀
    have h₃ := abs_le.mp h₁
    exact ⟨by linarith only [h₃.1, hεη], by linarith only [h₃.2, hε₁]⟩
  have h₁ : outerGlobalPrimitive (H.packet k.1.1) k.1.1.eps η hη (k.1.1.eps ^ 2 * r, θ, x) =
      H.family.atlas.evalAt T.outgoing (SeedTaperTraces.outArg H.family.atlas) k q := by
    rw [seedInner_globalPrimitive_eq _ hη hε.ne' hs₀]
    have h₂ : -(k.1.1.eps ^ 2 * r) / k.1.1.eps = -(k.1.1.eps * r) := by
      field_simp
    have h₃ := hpull k.1 hεη₁ ((-(k.1.1.eps * r), q.1.2), q.2) ⟨⟨hs.outArg_mem k q hq, hy⟩, mem_univ _⟩
    rw [h₂]
    change _ = T.outgoing k.1 ((-(k.1.1.eps * r), q.1.2), q.2)
    rw [hTo, h₃]
    change _ = layerSphericalOutgoingPrimitive (H.packet k.1.1) k.1.1.eps (-(k.1.1.eps * r))
      (H.family.atlas.point k.1 q.1.2 : Space) (q.2 - (H.family.atlas.shear / k.1.1.eps) • q.1.2)
    rw [hpt, hang]
  have h₄ : Hs (θ, x) = H.family.atlas.traceAt ε₀ T.correction k q := by
    have h₅ := hlink k.1 rfl q.1.2 hy θ
    rw [hpt] at h₅
    exact h₅
  have h₆ : T.rise ε₀ k q = -r + H.family.atlas.evalAt T.outgoing (SeedTaperTraces.outArg H.family.atlas) k q + T.shift +
    k.1.1.eps * H.family.atlas.traceAt ε₀ T.correction k q := rfl
  change (1 - k.1.1.eps ^ 2 * r + k.1.1.eps ^ 2 * (outerGlobalPrimitive (H.packet k.1.1) k.1.1.eps η hη
    (k.1.1.eps ^ 2 * r, θ, x) + T.shift) + k.1.1.eps ^ 3 * Hs (θ, x)) - k.1.1.eps ^ 4 * (_ * _) =
      1 + k.1.1.eps ^ 2 * (T.rise ε₀ k q - k.1.1.eps ^ 2 * (_ * _))
  rw [h₁, h₄, h₆]
  ring

end SeedTaperHistory

end NLW
