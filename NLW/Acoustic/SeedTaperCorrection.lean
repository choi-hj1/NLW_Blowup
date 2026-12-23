module

public import NLW.Acoustic.SeedTaperSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer part of the interior approximation is a seed correction

Corollary 4.4 and Section 6.1: the tapered layer potential on the angles, the null height and the
sphere satisfies the first-order bounds used for the approximation under the seed
(`SeedCorrectionBounds`). The bounds have size `ε^(2+l)`, with the factor `1 + ‖Ω‖` for the
derivative along the clock. The theorem assumes a `SeedTaperGraph`, `1/2 ≤ 1 + ε speed`, a weight
`w` in the algebra, `gap ≤ D`, `3 < hi` and `1 + l < M₁/D`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} {g : SeedTaperGraph C}

private theorem norm_frameProjection_le (c : UnitSphere) (w : Space) :
    ‖frameProjection c w‖ ≤ ‖w‖ := by
  have h := (lipschitzWith_frameProjection c).dist_le_mul w 0
  have h0 : frameProjection c 0 = 0 := by simp [frameProjection]
  rwa [h0, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h

/-- First derivatives of the layer potential at a point of the sphere, from the
first jet in a chart. -/
theorem SeedTaperGraph.abs_fderiv_coverLift_le
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    {S : K → Lift → ℝ} {b s : ι → ℝ → Angles → UnitSphere → ℝ}
    (hb : ∀ k, EqOn (g.height k) (A.pull b k) (A.dom k))
    (hs : ∀ k, EqOn (S k) (A.pull s k) (A.dom k)) {k : K} {X : ℝ}
    (hjet : ∀ p : Lift, p.1.2 ∈ A.disk k → ContDiffAt ℝ ∞ (A.scaledLift g.height S k) p ∧
      LayerMovingJetLE 1 p (A.scaledLift g.height S k) X) (θ : Angles) (κ : ℝ) {v : UnitSphere}
    (hv : A.radius (A.base k) • (v : Space) ∈
      frameChartHemisphere (A.center k) (A.radius (A.base k)))
    (hvd : frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k) :
    ContDiffAt ℝ ∞ (A.coverLift b s (A.base k)) (θ, κ, (v : Space)) ∧
      |A.coverLift b s (A.base k) (θ, κ, (v : Space))| ≤ X ∧
      ∀ (θ' : Angles) (κ' : ℝ) (w : Space), ⟪(v : Space), w⟫ = 0 →
        |fderiv ℝ (A.coverLift b s (A.base k)) (θ, κ, (v : Space)) (θ', κ', w)| ≤
          X * ‖(((κ' / A.eps (A.base k), A.radius (A.base k) • frameProjection (A.center k) w),
            θ' + (A.shear / A.eps (A.base k)) • A.radius (A.base k) •
              frameProjection (A.center k) w) : Lift)‖ := by
  have hv0 : (v : Space) ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp v.property).trans_ne one_ne_zero)
  have hnear := SeedTaperAtlas.coverLift_eventuallyEq hb hs g.height_good.reg
    (SeedTaperGraph.height_neg (g := g) hd) θ κ hv hvd
  have hdisk : (A.coverChart k (θ, κ, (v : Space))).1.2 ∈ A.disk k := by
    change frameProjection _ (_ • (sphereNormalize (v : Space) : Space)) ∈ _
    rwa [sphereNormalize_coe]
  obtain ⟨hF, hj⟩ := hjet _ hdisk
  have hΨ := SeedTaperAtlas.contDiffAt_coverChart (A := A) k (q := (θ, κ, (v : Space))) hv0
  refine ⟨(hF.comp _ hΨ).congr_of_eventuallyEq hnear, ?_, fun θ' κ' w hw ↦ ?_⟩
  · rw [hnear.self_of_nhds]
    have h1 := hj 0 zero_le_one
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    exact h1
  · rw [hnear.fderiv_eq, fderiv_comp _ (hF.differentiableAt (by simp))
      (hΨ.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      SeedTaperAtlas.fderiv_coverChart k θ κ v θ' κ' hw]
    have h1 := hj 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    exact ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-- Corollary 4.4 and Section 6.1: the layer part of the interior approximation satisfies the bounds
of a seed correction, on every range of null heights and with constants independent of `ε`, the
exponent and the frequency. The functions `b` and `s` on the sphere are the height of the graphs and
the tapered potential on the graphs. -/
theorem SeedTaperGraph.exists_seedCorrectionBounds
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {w : K → Lift → ℝ}
    (hw : A.Good w) {r₁ : ι → ℝ} {D M₁ l : ℝ} (hD : 0 < D) (hM₁ : 0 < M₁) (hl : 0 ≤ l)
    (hΓ : ∀ k, ∀ q ∈ A.dom k, C.gap k q ≤ D) (hr₁ : ∀ i, r₁ i = -M₁ * Real.log (A.eps i)⁻¹)
    (hhi : 3 < A.hi) (hm : 1 + l < M₁ / D) :
    ∃ c ≥ (0 : ℝ), ∀ b s : ι → ℝ → Angles → UnitSphere → ℝ,
      (∀ k, EqOn (g.height k) (A.pull b k) (A.dom k)) →
      (∀ k, EqOn (SeedTaperGraph.trace (C := C) 4 (C.seedPot w r₁) k) (A.pull s k) (A.dom k)) →
      ∀ (i : ι) (Ω : Angles) (R low : ℝ),
        SeedCorrectionBounds (c * A.eps i ^ (2 + l)) (c * A.eps i ^ (2 + l) * (1 + ‖Ω‖))
          (A.eps i) R (A.radius i) low Ω (A.coverLift b s i) := by
  obtain ⟨c, hc, hjet⟩ := SeedTaperGraph.exists_seedPot_jet_le (g := g) hd hw hD hM₁ hl hΓ hr₁ hhi 1
    (by rwa [Nat.cast_one])
  let σ := 1 + |A.shear|
  have hσ : 1 ≤ σ := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨c * σ, by positivity, fun b s hb hs i Ω R low ↦ ?_⟩
  -- The four bounds at one point of the sphere.
  have key (θ : Angles) (κ : ℝ) (v : UnitSphere) :
      ContDiffAt ℝ ∞ (A.coverLift b s i) (θ, κ, (v : Space)) ∧
        |A.coverLift b s i (θ, κ, (v : Space))| ≤ c * A.eps i ^ (4 + l) ∧
        ∀ (θ' : Angles) (κ' : ℝ) (w : Space), ⟪(v : Space), w⟫ = 0 →
          |fderiv ℝ (A.coverLift b s i) (θ, κ, (v : Space)) (θ', κ', w)| ≤
            c * A.eps i ^ (4 + l) * ((|κ'| + ‖θ'‖ + σ * (A.radius i * ‖w‖)) / A.eps i) := by
    obtain ⟨k, rfl, hv, hvd⟩ := A.cover i v
    obtain ⟨h1, h2, h3⟩ := SeedTaperGraph.abs_fderiv_coverLift_le hd hb hs (hjet k) θ κ hv hvd
    refine ⟨h1, h2, fun θ' κ' w hw ↦ (h3 θ' κ' w hw).trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · have he := A.eps_pos (A.base k)
      have he₁ := A.eps_le_one (A.base k)
      have hJ := A.radius_pos (A.base k)
      have hinv : 1 ≤ (A.eps (A.base k))⁻¹ := (one_le_inv₀ he).2 he₁
      have hp : ‖A.radius (A.base k) • frameProjection (A.center k) w‖ ≤
          A.radius (A.base k) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hJ]
        exact mul_le_mul_of_nonneg_left (norm_frameProjection_le _ _) hJ.le
      have hy : 0 ≤ A.radius (A.base k) * ‖w‖ := by positivity
      rw [div_eq_mul_inv]
      refine max_le (max_le ?_ ?_) ?_
      · change |κ' / A.eps (A.base k)| ≤ _
        rw [abs_div, abs_of_pos he, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr he.le)
        have : 0 ≤ ‖θ'‖ + σ * (A.radius (A.base k) * ‖w‖) := by positivity
        linarith only [this]
      · refine hp.trans ((le_mul_of_one_le_left hy hσ).trans ?_)
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hinv)
        have : 0 ≤ |κ'| + ‖θ'‖ := by positivity
        linarith only [this]
      · refine (norm_add_le _ _).trans ?_
        have h4 : ‖(A.shear / A.eps (A.base k)) • A.radius (A.base k) •
            frameProjection (A.center k) w‖ ≤
              |A.shear| * (A.radius (A.base k) * ‖w‖) * (A.eps (A.base k))⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he, div_eq_mul_inv,
            mul_right_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
            (inv_nonneg.mpr he.le)
        have h5 : ‖θ'‖ ≤ ‖θ'‖ * (A.eps (A.base k))⁻¹ := le_mul_of_one_le_right (norm_nonneg _) hinv
        refine (add_le_add h5 h4).trans ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr he.le)
        have h6 : 0 ≤ |κ'| := abs_nonneg _
        have h7 : σ * (A.radius (A.base k) * ‖w‖) = A.radius (A.base k) * ‖w‖ +
            |A.shear| * (A.radius (A.base k) * ‖w‖) := by
          simp only [σ]
          ring
        rw [h7]
        linarith only [h6, hy]
    · exact mul_nonneg hc (Real.rpow_nonneg (A.eps_pos _).le _)
  have he := A.eps_pos i
  have he₁ := A.eps_le_one i
  have hJ := A.radius_pos i
  have hpow : A.eps i ^ (4 + l) = A.eps i ^ (2 + l) * A.eps i ^ 2 := by
    rw [show 4 + l = (2 + l) + (2 : ℕ) by push_cast; ring, Real.rpow_add he, Real.rpow_natCast]
  have hq : 0 ≤ c * A.eps i ^ (2 + l) := mul_nonneg hc (Real.rpow_nonneg he.le _)
  -- One power of `ε` pays for the scaled coordinates.
  have hred (y : ℝ) (hy : 0 ≤ y) : c * A.eps i ^ (4 + l) * (y / A.eps i) ≤
      c * A.eps i ^ (2 + l) * y := by
    have h1 : c * A.eps i ^ (4 + l) * (y / A.eps i) =
        c * A.eps i ^ (2 + l) * y * A.eps i := by
      rw [hpow]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (mul_nonneg hq hy) he₁
  have hσc : c * A.eps i ^ (2 + l) ≤ c * σ * A.eps i ^ (2 + l) := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_right hq hσ
  refine ⟨fun θ κ _ y ↦ (key θ κ y).1.of_le (by simp), fun θ κ _ y ↦ ?_, fun θ κ _ y ↦ ?_,
    fun θ κ _ y ↦ ?_, fun θ κ _ y w hw hyw ↦ ?_⟩
  · refine (key θ κ y).2.1.trans (le_trans ?_ hσc)
    rw [hpow, ← mul_assoc]
    exact mul_le_of_le_one_right hq (pow_le_one₀ he.le he₁)
  · refine ((key θ κ y).2.2 0 1 0 (inner_zero_right _)).trans ?_
    rw [abs_one, norm_zero, norm_zero, mul_zero, mul_zero, add_zero, add_zero]
    refine (hred 1 zero_le_one).trans ?_
    rw [mul_one]
    exact hσc
  · refine ((key θ κ y).2.2 ((A.eps i)⁻¹ • Ω) 0 0 (inner_zero_right _)).trans ?_
    rw [abs_zero, norm_zero, mul_zero, mul_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr he)]
    have h1 : c * A.eps i ^ (4 + l) * ((A.eps i)⁻¹ * ‖Ω‖ / A.eps i) =
        c * A.eps i ^ (2 + l) * ‖Ω‖ := by
      rw [hpow]
      field_simp
    rw [h1]
    exact mul_le_mul hσc (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      (hq.trans hσc)
  · have h1 := (key θ κ y).2.2 0 0 w hyw
    rw [abs_zero, norm_zero, hw, mul_one, zero_add, zero_add] at h1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hJ), inv_mul_le_iff₀ hJ]
    refine (h1.trans (hred _ (by positivity))).trans ?_
    have h2 : c * A.eps i ^ (2 + l) * (σ * A.radius i) =
        A.radius i * (c * σ * A.eps i ^ (2 + l)) := by ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hJ.le
    exact le_mul_of_one_le_right (hq.trans hσc) (le_add_of_nonneg_right (norm_nonneg _))

end NLW
