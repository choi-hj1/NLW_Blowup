module

public import NLW.Acoustic.SeedSourceActualShell
import NLW.Acoustic.SeedSourceActualTail
import NLW.Acoustic.SeedTaperNear
import NLW.Radial.WaveActualCoefficientShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual of the approximation in the scaled equation

Section 6.1 for the actual histories, in two cases. For `κ < K/4` the residual in the scaled
equation (3.5) is the one in the model equation for the interior approximation up to the
exponentially small change of the coefficients. For `κ ≥ K/4` the correction is smaller than every
power of `ε`, and the radial background is an exact solution.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Section 6.1, the estimate for `K/4 ≤ κ ≤ K`: the residual of the approximation in the scaled
equation is at most `C ε ^ accuracy`. The correction has small derivatives, and the radial
background is an exact solution. The layer `q` is smooth on the unit sphere and vanishes near the
points with `κ ≥ 2`. -/
theorem exists_seedSource_tail_small (hℓ : 0 < seedTaperEll N Λ aStar) (accuracy : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ q : Cover → ℝ,
      (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ q (θ, κ, (v : Space)) ∧
        (2 ≤ κ → q =ᶠ[𝓝 (θ, κ, (v : Space))] fun _ ↦ 0)) →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
      ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), u.start < κ → κ ≤ radialCut u.eps →
        radialCut u.eps / 4 ≤ κ → ∀ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = (y : Space) →
          |(scaledAcousticGraphJet u.radius (H.seedSourceShell u q g θ) 0 κ y b).scaledRhs u.alpha
            (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤ C * u.eps ^ accuracy := by
  obtain ⟨C₁, hC₁, e, η₁, hη₁, h₁⟩ := H.exists_seedSource_slab_data hℓ
  obtain ⟨A, C₄, hC₄, η₄, hη₄, h₄⟩ := H.exists_seedSource_compare hℓ (seedTaperRates N)
    (show 0 < C₁ + 1 by positivity) e accuracy
  obtain ⟨C₅, hC₅, h₅⟩ := H.exists_seedSource_tail (A + 2)
  obtain ⟨η₆, hη₆, h₆⟩ := H.exists_seedSource_denominator hℓ 0 zero_lt_one 0
  obtain ⟨η₇, hη₇, h₇⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually_ge_atTop (8 : ℝ))
  replace hη₇ : 0 < η₇ := hη₇
  refine ⟨C₄ + C₄, by positivity, min (min η₁ η₄) (min (min η₆ η₇) (1 / (8 * C₅ + 1))),
    by positivity, fun u hu q hq g hg hge hode θ κ y hκ hκK hκ₄ b hb ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hi : 1 ≤ u.eps⁻¹ ^ e := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hκ₂ : 2 ≤ κ := by
    have h : 8 ≤ radialCut u.eps := h₇ (show u.eps ∈ Ioo 0 η₇ from
      ⟨hε, hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩)
    linarith only [h, hκ₄]
  have hκK₂ : κ ≤ 2 * radialCut u.eps := by linarith only [hκK, hK]
  have hsmall : 8 * (C₅ * u.eps) ≤ 1 := by
    have h : u.eps < 1 / (8 * C₅ + 1) := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h, hε]
  -- the size of the correction
  have hA : u.eps ^ A ≤ 1 := pow_le_one₀ hε.le hε₁
  have t₀ : C₅ * u.eps ^ (A + 2) = C₅ * u.eps * u.eps ^ A * u.eps := by ring
  have t₁ : C₅ * u.eps ^ (A + 2) ≤ u.eps / 8 := by
    rw [t₀]
    have h : C₅ * u.eps * u.eps ^ A ≤ 1 / 8 * 1 :=
      mul_le_mul (by linarith only [hsmall]) hA (by positivity) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h hε.le).trans_eq (by ring)
  have t₂ : C₅ * u.eps ^ (A + 2) ≤ (C₁ + 1) * u.eps ^ A := by
    have h : C₅ * u.eps * u.eps ^ A * u.eps ≤ 1 * u.eps ^ A * 1 := by
      gcongr
      linarith only [hsmall]
    rw [t₀]
    have h' : 0 ≤ C₁ * u.eps ^ A := by positivity
    linarith only [h, h']
  obtain ⟨j₁, v₁⟩ := h₁ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) θ κ y hκ hκK
  have j₅ := h₅ u κ hκ hκ₄ y θ
  let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
  -- the layer vanishes near the point
  have hq₀ : (fun w : InwardSpherePoint ↦ H.seedSourceFull u q w) =ᶠ[𝓝 z] H.slabPotential u := by
    have hc : ContinuousAt (fun w : InwardSpherePoint ↦
        ((w.2.2, w.1, u.radius⁻¹ • w.2.1) : Cover)) z := by fun_prop
    have h := (hq θ κ y).2 hκ₂
    have h' : ((z.2.2, z.1, u.radius⁻¹ • z.2.1) : Cover) = (θ, κ, (y : Space)) := by
      change (θ, κ, u.radius⁻¹ • u.radius • (y : Space)) = _
      rw [inv_smul_smul₀ (H.scales u).radius_pos.ne']
    rw [← h'] at h
    filter_upwards [hc.eventually h] with w hw
    exact (congrArg (H.slabPotential u w + ·) hw).trans (add_zero _)
  let V₂ : InwardSpherePoint → ℝ := fun w ↦ H.radialPotential u w.1
  have j₂ : WaveActualJet 2 V₂ z ((C₁ + 1) * u.eps⁻¹ ^ e) := by
    refine ((j₁.sub j₅).congr (Eventually.of_forall fun w ↦ (sub_sub_cancel _ _).symm)).mono ?_
    have h : u.eps / 8 ≤ u.eps⁻¹ ^ e := by linarith only [hε₁, hi, hε]
    linarith only [t₁, h]
  have j₁' : WaveActualJet 2 (H.seedSourceFull u q) z ((C₁ + 1) * u.eps⁻¹ ^ e) := by
    refine (j₁.congr hq₀).mono ?_
    linarith only [hi]
  have j₃ : WaveActualJet 2 (fun w ↦ H.seedSourceFull u q w - V₂ w) z ((C₁ + 1) * u.eps ^ A) :=
    (j₅.congr (hq₀.sub (EventuallyEq.refl _ V₂))).mono t₂
  have j₀ : WaveActualJet 2 (fun w ↦ V₂ w - V₂ w) z ((C₁ + 1) * u.eps ^ A) := by
    refine ((WaveActualJet.const 2 (0 : ℝ) z).congr
      (Eventually.of_forall fun w ↦ sub_self (V₂ w))).mono ?_
    rw [abs_zero]
    positivity
  have v₂ : u.eps / 8 ≤ 2 * fderiv ℝ V₂ z (1, 0) := by
    have h := seedSource_velocity_add j₁ (j₅.const_mul (-1)) v₁
    have h' : (fun w : InwardSpherePoint ↦ H.slabPotential u w +
        -1 * (H.slabPotential u w - H.radialPotential u w.1)) = V₂ := by
      funext w
      change _ = H.radialPotential u w.1
      ring
    rw [h', abs_neg, abs_one, one_mul] at h
    linarith only [h, t₁, hε]
  have v₁' : u.eps / 8 ≤ 2 * fderiv ℝ (H.seedSourceFull u q) z (1, 0) := by
    rw [hq₀.fderiv_eq]
    linarith only [v₁, hε]
  obtain ⟨c₀, hc₀⟩ := H.exists_seedSource_background_const hℓ u hg hge hode
  let G₂ : Chart → ℝ := fun x ↦ seedRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) g x.2.1
  have hG₂ : ContDiffAt ℝ 2 G₂ (0, κ, (y : Space)) :=
    ((contDiffAt_seedRadialPotential (H.scales u).alpha_pos (mul_pos (pow_pos hε 2) hℓ) hκ₀ hg).comp
      (f := fun x : Chart ↦ x.2.1) (0, κ, (y : Space)) contDiffAt_snd.fst).of_le (by simp)
  have e₂ : ∀ᶠ x : Chart in 𝓝 (0, κ, (y : Space)), ‖x.2.2‖ = 1 →
      G₂ x = seedSourceGraph (seedTaperRates N) u.eps u.radius V₂ θ x + c₀ := by
    have hp : ContinuousAt (fun x : Chart ↦ x.2.1) (0, κ, (y : Space)) := by fun_prop
    filter_upwards [hp.eventually (lt_mem_nhds hκ₀)] with x hx _
    exact hc₀ _ hx
  have e₁ := H.seedSourceShell_eq (q := q) (θ := θ) (y := y) hc₀ hκ₀ (((hq θ κ y).2 hκ₂).mono fun x hx ↦ by
    rw [hx, mul_zero])
  have hu₄ : u.eps < η₄ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r₁ := h₄ u hu₄ κ hκ hκK₂ y θ (H.seedSourceFull u q) V₂ j₁' j₂ j₃ v₁' v₂ c₀ c₀ _ G₂
    (H.seedSourceShell_contDiffAt hℓ hg hκ (hq θ κ y).1) hG₂ e₁ e₂ b hb
  have r₂ := h₄ u hu₄ κ hκ hκK₂ y θ V₂ V₂ j₂ j₂ j₀ v₂ v₂ c₀ c₀ G₂ G₂ hG₂ hG₂ e₂ e₂ b hb
  have hden := (h₆ u (hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))) κ hκ hκK₂).1
  rw [H.seedSource_radial_residual hℓ u hg hge hode hκ₀ hden y b, zero_sub, abs_neg] at r₂
  rw [add_mul]
  refine (abs_add_le _ _).trans' ?_ |>.trans (add_le_add r₁ r₂)
  rw [sub_add_cancel]

/-- Section 6.1, the estimate at one point with `1 - ε^(1/8) < κ < K/4`. The layer `q` has the
bounds `WaveActualLayer` of order two with the constant `c`, it is smooth at the point, and it is
assumed that the residual of `H.inward + q` in the model equation is at most `C₂ ε ^ accuracy`
there. Then the residual of the approximation in the scaled equation is at most `C ε ^ accuracy`.
The change of the coefficients is exponentially small in `1/ε`. -/
theorem exists_seedSource_near_small (hℓ : 0 < seedTaperEll N Λ aStar) (accuracy : ℝ) {c C₂ : ℝ}
    (hc : 0 ≤ c) (hC₂ : 0 ≤ C₂) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ q : Cover → ℝ,
      WaveActualLayer 2 c u.eps (u.radius / u.eps) (radialCut u.eps) q →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
      ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), ContDiffAt ℝ ∞ q (θ, κ, (y : Space)) →
        u.start < κ → κ < radialCut u.eps / 4 →
        |acousticModelGraphRhs u.radius (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
          (seedSourceOrbit (seedTaperRates N) u.eps (H.inward u + q) θ) 0 κ y| ≤
            C₂ * u.eps ^ accuracy →
        ∀ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = (y : Space) →
          |(scaledAcousticGraphJet u.radius (H.seedSourceShell u q g θ) 0 κ y b).scaledRhs u.alpha
            (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤ C * u.eps ^ accuracy := by
  obtain ⟨C₁, hC₁, e, η₁, hη₁, h₁⟩ := H.exists_seedSource_slab_data hℓ
  obtain ⟨A, C₄, hC₄, η₄, hη₄, h₄⟩ := H.exists_seedSource_compare hℓ (seedTaperRates N)
    (show 0 < C₁ + c + 1 by positivity) e accuracy
  refine ⟨C₄ + C₂, by positivity, min (min η₁ η₄) (1 / (8 * c + 1)),
    by positivity, fun u hu q hq g hg hge hode θ κ y hqs hκ hκK hmod b hb ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hi : 1 ≤ u.eps⁻¹ ^ e := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hκK₁ : κ ≤ radialCut u.eps := by linarith only [hκK, hK]
  have hκK₂ : κ ≤ 2 * radialCut u.eps := by linarith only [hκK, hK]
  have hsmall : 8 * (c * u.eps) ≤ 1 := by
    have h : u.eps < 1 / (8 * c + 1) := hu.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h, hε]
  obtain ⟨j₁, v₁⟩ := h₁ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) θ κ y hκ hκK₁
  have j₂ := seedSource_layer_jet hq hκ hκK₁ y θ
  let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
  have j : WaveActualJet 2 (H.seedSourceFull u q) z ((C₁ + c + 1) * u.eps⁻¹ ^ e) := by
    refine (j₁.add j₂).mono ?_
    have h : c * u.eps ^ 2 ≤ c * u.eps⁻¹ ^ e :=
      mul_le_mul_of_nonneg_left ((pow_le_one₀ hε.le hε₁).trans hi) hc
    linarith only [h, hi]
  have j₀ : WaveActualJet 2 (fun w ↦ H.seedSourceFull u q w - H.seedSourceFull u q w) z ((C₁ + c + 1) * u.eps ^ A) := by
    refine ((WaveActualJet.const 2 (0 : ℝ) z).congr
      (Eventually.of_forall fun w ↦ sub_self (H.seedSourceFull u q w))).mono ?_
    rw [abs_zero]
    positivity
  have v : u.eps / 8 ≤ 2 * fderiv ℝ (H.seedSourceFull u q) z (1, 0) := by
    refine le_trans ?_ (seedSource_velocity_add j₁ j₂ v₁)
    have h : c * u.eps ^ 2 ≤ 1 / 8 * u.eps := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hε.le
    linarith only [h, hε]
  obtain ⟨c₀, hc₀⟩ := H.exists_seedSource_background_const hℓ u hg hge hode
  have hcut {k : ℝ} (hk : k < radialCut u.eps / 4) : inwardRadialCutoff (k / radialCut u.eps) = 1 := by
    refine inwardRadialCutoff_eq_one ?_
    rw [div_le_iff₀ hK]
    linarith only [hk]
  have hp : ContinuousAt (fun x : Cover ↦ x.2.1) (θ, κ, (y : Space)) := by fun_prop
  have hp' : ContinuousAt (fun x : Chart ↦ x.2.1) (0, κ, (y : Space)) := by fun_prop
  have e₁ := H.seedSourceShell_eq (q := q) (θ := θ) (y := y) hc₀ hκ₀ ((hp.eventually (gt_mem_nhds hκK)).mono
    fun x hx ↦ by rw [hcut hx, one_mul])
  let G₂ : Chart → ℝ := seedSourceOrbit (seedTaperRates N) u.eps (H.inward u + q) θ
  have hG₂ : ContDiffAt ℝ 2 G₂ (0, κ, (y : Space)) := by
    have h₂ : ContDiffAt ℝ ∞ (fun x : Chart ↦
        ((x.1 • (u.eps⁻¹ • seedTaperRates N) + θ, x.2) : Cover)) (0, κ, (y : Space)) :=
      ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
    have h₃ : (((0 : ℝ) • (u.eps⁻¹ • seedTaperRates N) + θ, κ, (y : Space)) : Cover) =
        (θ, κ, (y : Space)) := by rw [zero_smul, zero_add]
    have h₅ := (h₃ ▸ (H.inward_contDiffAt hℓ u (q := (θ, κ, (y : Space))) hκ).add hqs :
      ContDiffAt ℝ ∞ (H.inward u + q) ((0 : ℝ) • (u.eps⁻¹ • seedTaperRates N) + θ, κ, (y : Space)))
    exact (h₅.comp (0, κ, (y : Space)) h₂).of_le (by simp)
  have e₂ : ∀ᶠ x : Chart in 𝓝 (0, κ, (y : Space)), ‖x.2.2‖ = 1 →
      G₂ x = seedSourceGraph (seedTaperRates N) u.eps u.radius (H.seedSourceFull u q) θ x + 0 := by
    filter_upwards [hp'.eventually (gt_mem_nhds hκK)] with x hx _
    have h₂ : x.1 • (u.eps⁻¹ • seedTaperRates N) = (x.1 / u.eps) • seedTaperRates N := by
      rw [smul_smul, ← div_eq_mul_inv]
    let w : InwardSpherePoint := (x.2.1, u.radius • x.2.2, (x.1 / u.eps) • seedTaperRates N + θ)
    have h₃ : seedSourceGraph (seedTaperRates N) u.eps u.radius (H.seedSourceFull u q) θ x =
        H.radialPotential u x.2.1 + inwardRadialCutoff (x.2.1 / radialCut u.eps) *
          (H.stage u r).physicalCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps w +
            q ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, u.radius⁻¹ • u.radius • x.2.2) := rfl
    have h₄ : G₂ x = H.radialPotential u x.2.1 + (H.stage u r).physicalCorrection (H.packet u)
        (incidentLabels hN hΛ) r u.eps w + q ((x.1 / u.eps) • seedTaperRates N + θ, x.2.1, x.2.2) := by
      change (H.inward u + q) (x.1 • (u.eps⁻¹ • seedTaperRates N) + θ, x.2) = _
      rw [h₂]
      rfl
    rw [h₃, h₄, hcut hx, one_mul, inv_smul_smul₀ (H.scales u).radius_pos.ne', add_zero]
  have r₁ := h₄ u (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))) κ hκ hκK₂ y θ
    (H.seedSourceFull u q) (H.seedSourceFull u q) j j j₀ v v c₀ 0 _ G₂ (H.seedSourceShell_contDiffAt hℓ hg hκ hqs) hG₂ e₁ e₂ b hb
  have r₂ : |(scaledAcousticGraphJet u.radius G₂ 0 κ y b).modelRhs
      (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤ C₂ * u.eps ^ accuracy := by
    rw [scaledAcousticGraphJet_modelRhs_eq hb hG₂]
    exact hmod
  rw [add_mul]
  refine (abs_add_le _ _).trans' ?_ |>.trans (add_le_add r₁ r₂)
  rw [sub_add_cancel]

end SeedTaperHistory

end NLW
