module

public import NLW.Acoustic.SeedSourceActualSmall
public import NLW.Acoustic.SeedSourceActualBase
public import NLW.Acoustic.BaseFamilySeedEstRadial
import NLW.Acoustic.BaseFamilySeedEstApprox
import NLW.Acoustic.SeedSourceActualJet
import NLW.Acoustic.BaseFamilySeedEstInward
import NLW.Radial.WaveActualCoefficientNormalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first derivatives of the approximation

Corollary 4.4 and Section 6.1 for the actual histories. The approximation `G_b + (1 - χ)(U + Q)` has
the radial derivative `R^app ≥ 1 / (2 max(1, κ))`, and its first derivatives are bounded by a
number. The bound and the power of `ε`, which is zero, do not depend on the number of stages of the
histories, since the derivatives along the clock and along the sphere of radius `J` are taken of the
correction `ε² (H₀ + F₀ + ε (H₁ + F₁) + …)` in the variables `(x, R y, θ)`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space

section Chain

/-- The derivatives on the cover from those in the scaled variables. The angles are multiplied by `s`. -/
private theorem abs_fderiv_le {f : Cover → ℝ} {F : InwardSpherePoint → ℝ} {ε R s B : ℝ}
    (hf : ∀ x : Cover, f x = F ((x.2.1 - 1) / ε, R • x.2.2, s • x.1)) {x : Cover}
    (h : WaveActualJet 1 F ((x.2.1 - 1) / ε, R • x.2.2, s • x.1) B) (v : Cover) :
    |fderiv ℝ f x v| ≤ B * ‖((v.2.1 / ε, R • v.2.2, s • v.1) : InwardSpherePoint)‖ := by
  let G : Cover → InwardSpherePoint := fun x ↦ ((x.2.1 - 1) / ε, R • x.2.2, s • x.1)
  let T : Cover →L[ℝ] InwardSpherePoint :=
    (ε⁻¹ • (ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles (ℝ × Space))).prod
      ((R • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles (ℝ × Space))).prod
        (s • ContinuousLinearMap.fst ℝ Angles (ℝ × Space)))
  have hT : HasFDerivAt G T x := by
    have h₁ : G = fun x ↦ T x + (-ε⁻¹, 0, 0) := by
      funext x
      refine Prod.ext ?_ (Prod.ext (add_zero _).symm (add_zero _).symm)
      change (x.2.1 - 1) / ε = ε⁻¹ * x.2.1 + -ε⁻¹
      ring
    rw [h₁]
    exact T.hasFDerivAt.add_const _
  have h₂ : fderiv ℝ f x v = fderiv ℝ F (G x) (T v) := by
    rw [show f = F ∘ G from funext hf,
      (((h.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp x hT).fderiv]
    rfl
  have h₃ : T v = (v.2.1 / ε, R • v.2.2, s • v.1) := by
    refine Prod.ext ?_ rfl
    change ε⁻¹ * v.2.1 = v.2.1 / ε
    rw [div_eq_inv_mul]
  have h₄ : ‖fderiv ℝ F (G x)‖ ≤ B := by
    have h₅ := h.2 1 le_rfl
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h₅
  rw [h₂, ← h₃]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))

/-- The derivative in `κ` at a point of the unit sphere does not see the extension along the rays. -/
private theorem fderiv_cover_radial {U : Cover → ℝ} {θ : Angles} {κ : ℝ} {y : UnitSphere}
    (hP : DifferentiableAt ℝ (seedSourceCover U) (θ, κ, (y : Space)))
    (hU : DifferentiableAt ℝ U ((2 * Real.pi) • θ, κ, (y : Space))) :
    fderiv ℝ (seedSourceCover U) (θ, κ, (y : Space)) (0, 1, 0) =
      fderiv ℝ U ((2 * Real.pi) • θ, κ, (y : Space)) (0, 1, 0) := by
  have hl (θ : Angles) : HasDerivAt (fun k : ℝ ↦ ((θ, k, (y : Space)) : Cover)) (0, 1, 0) κ :=
    (hasDerivAt_const κ θ).prodMk ((hasDerivAt_id' κ).prodMk (hasDerivAt_const κ (y : Space)))
  have h₁ := hP.hasFDerivAt.comp_hasDerivAt κ (hl θ)
  have h₂ := hU.hasFDerivAt.comp_hasDerivAt κ (hl ((2 * Real.pi) • θ))
  refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun k ↦ ?_))
  change U ((2 * Real.pi) • θ, k, (sphereNormalize (y : Space) : Space)) =
    U ((2 * Real.pi) • θ, k, (y : Space))
  rw [sphereNormalize_coe]

end Chain

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The bounds of the last stage of a history in the form of `WaveActualBudget`. -/
theorem exists_seedSource_budget (n : ℕ) : ∃ B₀ ≥ (0 : ℝ), ∀ B ≥ B₀, ∀ u : H.Index,
    WaveActualBudget n r B u.eps (H.packet u) (H.stage u r) := by
  obtain ⟨C, hC, hf, hs⟩ := H.weighted n n 2 256
  refine ⟨C, hC, fun B hB u ↦ ?_⟩
  have hD : 0 < u.lossScale := Real.rpow_pos_of_pos u.eps_pos _
  refine ⟨fun k j hj ↦ H.rapid_fast u k hj, fun k j hj l hl w hw z ↦
    (hf r le_rfl u k j hj l hl w hw z).trans (mul_le_mul_of_nonneg_right hB (pow_pos hD _).le),
    fun j hj l w hlw t ht y ↦ (hs r le_rfl u j hj l w hlw t ht y).trans ((div_le_self
      (mul_nonneg hC (pow_pos hD _).le) ?_).trans (mul_le_mul_of_nonneg_right hB (pow_pos hD _).le))⟩
  refine one_le_pow₀ (le_add_of_nonneg_right (div_nonneg ?_ (sq_nonneg _)))
  exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((H.start_mem u).1.trans ht)

/-- The derivative of the inward correction in `κ`. -/
private theorem exists_radial_le : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (θ : Angles) (κ : ℝ) (y : UnitSphere),
    u.start < κ → κ ≤ radialCut u.eps / 2 →
      |fderiv ℝ (seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps)
        (θ, κ, (y : Space)) (0, 1, 0)| ≤ C * u.eps := by
  obtain ⟨C₃, hC₃, h₃⟩ := exists_seedInwardCorrection_bounds (incidentLabels hN hΛ) r
  obtain ⟨B₃, hB₃, hf, hs⟩ := H.weighted 2 2 1 0
  refine ⟨C₃ * B₃, by positivity, fun u θ κ y hκ hκK ↦ ?_⟩
  have h := h₃ (H.packet u) (H.stage u r) le_rfl u.eps_pos (H.scales u).eps_le_one
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1)
    ((by norm_num : (1 : ℝ) ≤ 20).trans (H.scales u).twenty_le) hB₃ (fun k j hj ↦ H.rapid_fast u k hj)
    (fun k j hj l hl w hw z ↦ hf r le_rfl u k j hj l hl w hw z)
    (fun j hj m w hw t ht y ↦ hs r le_rfl u j hj m w hw t ht y) 0
  exact h.radial θ κ ⟨hκ, hκK⟩ y

/-- For small `ε` the size `ε D₁²` of the derivatives is small. -/
private theorem exists_loss_le (C : ℝ) : ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η →
    C * (ε * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ 1 := by
  have h : Tendsto (fun ε : ℝ ↦ C * ε ^ (63 / 64 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuousAt_rpow_const 0 (63 / 64 : ℝ) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h₁
    have h₂ := (h₁.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
    rwa [mul_zero] at h₂
  obtain ⟨η, hη, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.eventually_lt_const zero_lt_one)
  refine ⟨η, hη, fun ε hε hεη ↦ ?_⟩
  have h₂ : ε * (ε ^ (-1 / 128 : ℝ)) ^ 2 = ε ^ (63 / 64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    nth_rewrite 1 [← Real.rpow_one ε]
    rw [← Real.rpow_add hε]
    norm_num
  rw [h₂]
  exact (h₁ ⟨hε, hεη⟩ : C * ε ^ (63 / 64 : ℝ) < 1).le

/-- The approximation as a function of the scaled variables `(x, R y, 2 π θ)`, `R = J / ε`, with the bound `b` of its
derivatives of order at most one: `b` is at most a multiple of `ε`, and `8 b ≤ ε` for small `ε`. -/
private theorem exists_cover_jet {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ q : Cover → ℝ,
      WaveActualLayer 1 c u.eps (u.radius / u.eps) (8 * radialCut u.eps) q →
      ∃ (F : InwardSpherePoint → ℝ) (b : ℝ), 0 ≤ b ∧ 8 * (b / u.eps) ≤ 1 ∧ b ≤ C * u.eps ∧
        (∀ x : Cover, seedSourceCover (H.seedSourceSum u q) x =
          F ((x.2.1 - 1) / u.eps, (u.radius / u.eps) • x.2.2, (2 * Real.pi) • x.1)) ∧
        ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), u.start < κ → κ ≤ radialCut u.eps →
          WaveActualJet 1 F ((κ - 1) / u.eps, (u.radius / u.eps) • (y : Space), (2 * Real.pi) • θ) b := by
  obtain ⟨B₀, hB₀, hbud⟩ := H.exists_seedSource_budget 2
  obtain ⟨C₁, hC₁, h₁⟩ := exists_seedSource_correction_jet (incidentLabels hN hΛ) 0 r
    (add_nonneg hB₀ hc)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_waveActualJet_comp_project 1
  obtain ⟨η, hη, hsm⟩ := exists_loss_le (8 * (C₂ * C₁))
  refine ⟨C₂ * C₁, by positivity, η, hη, fun u hu q hq ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hK : (1 : ℝ) ≤ radialCut u.eps :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hR₀ : 0 < u.radius / u.eps := div_pos hJ hε
  have hR : 1 ≤ u.radius / u.eps := by
    rw [le_div_iff₀ hε, one_mul]
    exact hε₁.trans (H.one_le_radius u)
  have hRJ : u.radius / u.eps * u.eps = u.radius := div_mul_cancel₀ _ hε.ne'
  have hD₁ : 1 ≤ u.eps ^ (-1 / 128 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hloss : u.eps * (u.eps ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    nth_rewrite 1 [← Real.rpow_one u.eps]
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hlossε := hsm u.eps hε hu
  have hx (κ : ℝ) : 1 + u.eps * ((κ - 1) / u.eps) = κ := by
    rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  have hj (θ : Angles) (κ : ℝ) (y : UnitSphere) (hκ : u.start < κ) (hκK : κ ≤ radialCut u.eps) :
      WaveActualJet 1 (fun w ↦ (seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r
          u.eps + q) (waveActualCover u.eps (u.radius / u.eps) (waveActualProject (u.radius / u.eps) w)))
        ((κ - 1) / u.eps, (u.radius / u.eps) • (y : Space), (2 * Real.pi) • θ)
        (C₂ * (C₁ * (u.eps ^ 2 * (u.eps ^ (-1 / 128 : ℝ)) ^ 2))) := by
    have hn : ‖(u.radius / u.eps) • (y : Space)‖ = u.radius / u.eps := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 y.property, mul_one, Real.norm_of_nonneg hR₀.le]
    exact h₂ hR (w := ((κ - 1) / u.eps, (u.radius / u.eps) • (y : Space), (2 * Real.pi) • θ)) hn
      (h₁ (H.packet u) (H.stage u r) le_rfl hε hε₁
        ((by norm_num : (1 : ℝ) ≤ 20).trans (H.scales u).twenty_le) hK hRJ rfl hloss
        (hbud _ (le_add_of_nonneg_right hc) u) (hq.mono (le_add_of_nonneg_left hB₀)) hn
        (hκ.trans_eq (hx κ).symm) ((hx κ).trans_le hκK))
  generalize u.eps ^ (-1 / 128 : ℝ) = D₁ at hD₁ hloss hlossε hj
  refine ⟨_, C₂ * (C₁ * (u.eps ^ 2 * D₁ ^ 2)), by positivity, ?_, ?_, fun x ↦ ?_, hj⟩
  · refine le_trans (le_of_eq ?_) hlossε
    field_simp
  · have h : C₂ * (C₁ * (u.eps ^ 2 * D₁ ^ 2)) = C₂ * C₁ * u.eps * (u.eps * D₁ ^ 2) := by ring
    rw [h]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD₁ (by norm_num)) hε.le).trans hloss)
  · refine congrArg (H.seedSourceSum u q) (Prod.ext rfl (Prod.ext (hx _).symm ?_))
    change (sphereNormalize x.2.2 : Space) = (u.radius / u.eps)⁻¹ • (u.radius / u.eps) •
      (sphereNormalize ((u.radius / u.eps)⁻¹ • (u.radius / u.eps) • x.2.2) : Space)
    rw [inv_smul_smul₀ hR₀.ne', inv_smul_smul₀ hR₀.ne']

/-- The derivative of the approximation in `κ` is at most a multiple of `ε`. -/
private theorem exists_cover_radial_le (hℓ : 0 < seedTaperEll N Λ aStar) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (q : Cover → ℝ),
      WaveActualLayer 1 c u.eps (u.radius / u.eps) (8 * radialCut u.eps) q →
      (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ q (θ, κ, (v : Space))) →
      ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), u.start < κ → κ ≤ radialCut u.eps / 2 →
        DifferentiableAt ℝ (seedSourceCover (H.seedSourceSum u q)) (θ, κ, (y : Space)) →
          |fderiv ℝ (seedSourceCover (H.seedSourceSum u q)) (θ, κ, (y : Space)) (0, 1, 0)| ≤ C * u.eps := by
  obtain ⟨C₃, hC₃, h₃⟩ := H.exists_radial_le
  refine ⟨C₃ + c, by positivity, fun u q hq hqs θ κ y hκ hκK hP ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hK₀ : 0 < radialCut u.eps := radialCut_pos hε
  set R : ℝ := u.radius / u.eps
  have hR₀ : 0 < R := div_pos (H.scales u).radius_pos hε
  have hx (κ : ℝ) : 1 + u.eps * ((κ - 1) / u.eps) = κ := by
    rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  have hq₁ := (hqs ((2 * Real.pi) • θ) κ y).differentiableAt (by simp)
  have hd := (H.seedSourceSum_contDiffAt hℓ hκ (hqs ((2 * Real.pi) • θ) κ y)).differentiableAt
    (by simp)
  have hc₁ : DifferentiableAt ℝ (seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ)
      r u.eps) ((2 * Real.pi) • θ, κ, (y : Space)) := by
    refine (hd.sub hq₁).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact (add_sub_cancel_right _ _).symm
  have e₁ : fderiv ℝ (H.seedSourceSum u q) ((2 * Real.pi) • θ, κ, (y : Space)) =
      fderiv ℝ (seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps)
        ((2 * Real.pi) • θ, κ, (y : Space)) + fderiv ℝ q ((2 * Real.pi) • θ, κ, (y : Space)) :=
    fderiv_add hc₁ hq₁
  have hn : ‖R • (y : Space)‖ = R := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 y.property, mul_one, Real.norm_of_nonneg hR₀.le]
  have e₂ := abs_fderiv_le (f := q) (F := fun w ↦ q (waveActualCover u.eps R w)) (ε := u.eps) (R := R)
    (s := 1) (fun x ↦ congrArg q (Prod.ext (one_smul _ _).symm (Prod.ext (hx _).symm
      (inv_smul_smul₀ hR₀.ne' _).symm))) (x := ((2 * Real.pi) • θ, κ, (y : Space)))
    (hq.jets _ hn (hκ.trans_eq (hx κ).symm) ((hx κ).trans_le (by linarith only [hκK, hK₀]))) (0, 1, 0)
  have e₃ : ‖(((1 : ℝ) / u.eps, R • (0 : Space), (1 : ℝ) • (0 : Angles)) : InwardSpherePoint)‖ ≤
      u.eps⁻¹ := by
    have hi : 0 ≤ u.eps⁻¹ := (inv_pos.2 hε).le
    rw [smul_zero, smul_zero, one_div]
    exact max_le (Real.norm_of_nonneg hi).le (max_le (norm_zero.trans_le hi) (norm_zero.trans_le hi))
  have e₄ : c * u.eps ^ 4 * u.eps⁻¹ ≤ c * u.eps := by
    have h : c * u.eps ^ 4 * u.eps⁻¹ = c * u.eps * u.eps ^ 2 := by
      field_simp
    rw [h]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hε.le hε₁)
  rw [fderiv_cover_radial hP hd, e₁, add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₃ u ((2 * Real.pi) • θ) κ y hκ hκK)
    (e₂.trans ((mul_le_mul_of_nonneg_left e₃ (by positivity)).trans e₄)))

/-- Section 6.1: the value and the radial derivative of the correction are at most a multiple of
`ε`, and its derivatives along the clock and along the sphere of radius `J` are at most one. -/
theorem exists_seedSource_correctionBounds (hℓ : 0 < seedTaperEll N Λ aStar) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ q : Cover → ℝ,
      WaveActualLayer 1 c u.eps (u.radius / u.eps) (8 * radialCut u.eps) q →
      (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ q (θ, κ, (v : Space))) →
      ∀ Ω : Angles, ‖Ω‖ ≤ 1 → ∀ low ≥ u.start, SeedCorrectionBounds (C * u.eps) 1 u.eps
        (radialCut u.eps) u.radius low Ω (seedSourceCover (H.seedSourceSum u q)) := by
  obtain ⟨C₁, hC₁, η, hη, h₁⟩ := H.exists_cover_jet hc
  obtain ⟨C₂, hC₂, h₂⟩ := H.exists_cover_radial_le hℓ hc
  refine ⟨C₁ + C₂, by positivity, η, hη, fun u hu q hq hqs Ω hΩ low hlow ↦ ?_⟩
  obtain ⟨F, b, hb₀, hbε, hbC, hP, hjet⟩ := h₁ u hu q hq
  have hε := u.eps_pos
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hK₀ : 0 < radialCut u.eps := radialCut_pos hε
  have hR₀ : 0 < u.radius / u.eps := div_pos hJ hε
  have hreg (θ : Angles) (κ : ℝ) (hκ : low < κ) (y : UnitSphere) :
      ContDiffAt ℝ ∞ (seedSourceCover (H.seedSourceSum u q)) (θ, κ, (y : Space)) :=
    contDiffAt_seedSourceCover (x := (θ, κ, (y : Space)))
      (norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 y.property).trans_ne one_ne_zero))
      (H.seedSourceSum_contDiffAt hℓ (hlow.trans_lt hκ) (hqs _ κ _))
  have hj (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioc low (radialCut u.eps / 2)) (y : UnitSphere) :=
    hjet θ κ y (hlow.trans_lt hκ.1) (hκ.2.trans (by linarith only [hK₀]))
  have hC₁ε : 0 ≤ C₁ * u.eps := by positivity
  have hC₂ε : 0 ≤ C₂ * u.eps := by positivity
  refine ⟨fun θ κ hκ y ↦ (hreg θ κ hκ.1 y).of_le (by simp), fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_,
    fun θ κ hκ y ↦ ?_, fun θ κ hκ y w hw _ ↦ ?_⟩
  · rw [hP, add_mul]
    linarith only [(hj θ κ hκ y).abs_le, hbC, hC₂ε]
  · rw [add_mul]
    linarith only [h₂ u q hq hqs θ κ y (hlow.trans_lt hκ.1) hκ.2
      ((hreg θ κ hκ.1 y).differentiableAt (by simp)), hC₁ε]
  · -- the derivative along the clock
    refine (abs_fderiv_le hP (x := (θ, κ, (y : Space))) (hj θ κ hκ y) _).trans ?_
    have h : ‖(((0 : ℝ) / u.eps, (u.radius / u.eps) • (0 : Space), (2 * Real.pi) • u.eps⁻¹ • Ω) :
        InwardSpherePoint)‖ ≤ 8 * u.eps⁻¹ := by
      have hi : 0 ≤ 8 * u.eps⁻¹ := by positivity
      rw [zero_div, smul_zero]
      refine max_le (norm_zero.trans_le hi) (max_le (norm_zero.trans_le hi) ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (inv_pos.2 hε).le]
      have hπ : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
      exact mul_le_mul hπ (mul_le_of_le_one_right (inv_pos.2 hε).le hΩ) (by positivity) (by norm_num)
    refine (mul_le_mul_of_nonneg_left h hb₀).trans (le_trans (le_of_eq ?_) hbε)
    rw [div_eq_mul_inv]
    ring
  · -- the derivatives along the sphere
    have h₅ := abs_fderiv_le hP (x := (θ, κ, (y : Space))) (hj θ κ hκ y) (0, 0, w)
    have h : ‖(((0 : ℝ) / u.eps, (u.radius / u.eps) • w, (2 * Real.pi) • (0 : Angles)) :
        InwardSpherePoint)‖ ≤ u.radius / u.eps := by
      rw [zero_div, smul_zero]
      refine max_le (norm_zero.trans_le hR₀.le) (max_le ?_ (norm_zero.trans_le hR₀.le))
      rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hR₀.le]
    rw [abs_mul, abs_of_pos (inv_pos.2 hJ)]
    refine (mul_le_mul_of_nonneg_left (h₅.trans (mul_le_mul_of_nonneg_left h hb₀))
      (inv_pos.2 hJ).le).trans ?_
    have h₆ : u.radius⁻¹ * (b * (u.radius / u.eps)) = b / u.eps := by
      field_simp
    have h₇ : 0 ≤ b / u.eps := by positivity
    rw [h₆]
    linarith only [hbε, h₇]

/-- Section 6.1, the premise on the first derivatives of the approximation for the actual histories:
with the clock rates `Ω`, `‖Ω‖ ≤ 1`, and for all points with `low < κ < 3 K / 2`, `low ≥ 1 -
ε^(1/8)`, the radial derivative of the approximation is at least `1 / (2 max(1, κ))` and its first
derivatives are at most `517`. The layer has the bounds `WaveActualLayer` of order one with the
constant `c`. The threshold for `ε` depends on the history and on `c`. -/
theorem exists_seedSource_first (hℓ : 0 < seedTaperEll N Λ aStar) {c : ℝ} (hc : 0 ≤ c) :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ q : Cover → ℝ,
      WaveActualLayer 1 c u.eps (u.radius / u.eps) (8 * radialCut u.eps) q →
      (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ q (θ, κ, (v : Space))) →
      ∀ Ω : Angles, ‖Ω‖ ≤ 1 → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
      ∀ low ≥ u.start, ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * radialCut u.eps), ∀ (y : UnitSphere)
        (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
        let a := acousticOuterFirst (scaledAcousticGraphJet u.radius (seedShellBase (radialCut u.eps) u.eps
          Ω (seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g)
            (seedSourceCover (H.seedSourceSum u q)) θ) 0 κ y e)
        1 / 2 / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ 517 := by
  obtain ⟨C, hC, η₁, hη₁, h₁⟩ := H.exists_seedSource_correctionBounds hℓ hc
  obtain ⟨η₂, hη₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_seedShellBase_first_jet (C := C) (T := 1) 0 hℓ zero_le_one)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun u hu q hq hqs Ω hΩ g hg hge hode low hlow θ κ hκ y e he ↦ ?_⟩
  have h := h₂ (show u.eps ∈ Ioo 0 η₂ from ⟨u.eps_pos, hu.trans_le (min_le_right _ _)⟩) u.exponent
    u.odd_exponent u.abs_exponent_sub_le g hg hge hode low Ω (seedSourceCover (H.seedSourceSum u q))
    ((H.start_mem u).1.trans hlow) ((h₁ u (hu.trans_le (min_le_left _ _)) q hq hqs Ω hΩ low hlow).mono
      le_rfl (by rw [pow_zero, div_one]) le_rfl) θ κ hκ y e he
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [pow_zero, div_one]
  norm_num

end SeedTaperHistory

end NLW
