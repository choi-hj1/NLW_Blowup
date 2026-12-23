module

public import NLW.Acoustic.OuterExactModelDisk
public import NLW.Acoustic.OuterExactBall
import all NLW.Acoustic.OuterExactModelDisk
import all NLW.Acoustic.OuterExactDiskEnergy
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import NLW.Angular.CapArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise smallness of the first derivatives of the difference

Section 6.3, the comparison on overlaps. The order-zero energy of the difference of two approximate
solutions of the leading equation on shrinking disks, and the embedding for functions with bounded
first derivatives, bound the first derivatives of the difference at every later time by a power of a
number which bounds them at the initial time and bounds the residuals. The cost involves the power
`(t / a) ^ (16 (2 + 12 Λ))` of the ratio of the times, where `Λ` bounds the second height
derivatives, and the bound `B` of the derivatives of the difference.

The results summarized here hold under the hypotheses of `OuterExactModelTube.first_le`.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

local instance instCompactSpaceUnitSphereOuterExactModelPoint : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {Q L : ℝ} {ν : Angles} {a b ρ Λ δ : ℝ} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ}

private theorem exists_lift (x : X) :
    ∃ θ : Angles, ((((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x.2) : X) = x := by
  obtain ⟨⟨x₁, x₂⟩, z⟩ := x
  obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  exact ⟨(r₁, r₂), rfl⟩

/-- The integral of the density over the initial disk. -/
private theorem initial_integral_le (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂) {σ : ℝ}
    (hQ : 0 < Q) (hab : a ≤ b) (hρ : 0 ≤ ρ) (hρQ : ρ ≤ 2 * Q) {e : Phys → ℝ} (he : Continuous e)
    (hep : DampingPeriodic e)
    (hde : ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ → e (a, (θ, (y : Space))) =
      outerExactModelDensity Q ν h G₁ (fun q ↦ G₁ q - G₂ q) (a, (θ, (y : Space))) + δ ^ 2)
    (hD : ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      |outerExactModelRate Q h (fun q ↦ G₁ q - G₂ q) (a, (θ, (y : Space)))| ≤ σ)
    (hT : ∀ (i : Fin 3) (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      |outerExactModelSlope Q h (fun q ↦ G₁ q - G₂ q) i (a, (θ, (y : Space)))| ≤ σ) :
    ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p a}, dampingDescend e a x ∂μ ≤
      (7 * σ ^ 2 + δ ^ 2) * (ρ ^ 2 / (4 * Q ^ 2)) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  let U : Set X := {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p a}
  have hUin (x : X) (hx : x ∈ U) : Q * ‖(x.2 : Space) - p‖ < ρ := by
    have h : Q * ‖(x.2 : Space) - p‖ < ρ - 6 * outerSlowReach a a := hx
    rwa [outerSlowReach_self, mul_zero, sub_zero] at h
  have hUeq : U = (univ : Set OuterTorus) ×ˢ ball p (ρ / Q) := by
    ext x
    simp only [U, outerExactShrunk, outerSlowReach_self, mul_zero, sub_zero, mem_prod, mem_univ, true_and,
      mem_ball, lt_div_iff₀ hQ, mul_comm Q]
    rfl
  have hUm : MeasurableSet U := by
    rw [hUeq]
    exact MeasurableSet.univ.prod measurableSet_ball
  have hμU : (μ).real U = ρ ^ 2 / (4 * Q ^ 2) := by
    rw [hUeq, outerTransverseMeasure, measureReal_prod_prod,
      sphereProb_real_ball_eq_sq_div_four p (by positivity) ((div_le_iff₀ hQ).mpr hρQ)]
    rw [probReal_univ, one_mul]
    field_simp
  have hle (x : X) (hx : x ∈ U) : dampingDescend e a x ≤ 7 * σ ^ 2 + δ ^ 2 := by
    obtain ⟨θ, hθ⟩ := exists_lift x
    have hy := hUin x hx
    have hval : dampingDescend e a x = e (a, (θ, (x.2 : Space))) := by
      conv_lhs => rw [← hθ]
      exact hep.descend_eq a θ x.2
    rw [hval, hde θ x.2 hy]
    refine add_le_add ((H.density haI θ hy _).2.trans ?_) le_rfl
    have hsq {u : ℝ} (hu : |u| ≤ σ) : u ^ 2 ≤ σ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h₁ := mul_le_mul (H.mass a haI θ x.2 hy).2 (hsq (hD θ x.2 hy)) (sq_nonneg _) (by norm_num)
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin 3) _ ↦ hsq (hT i θ x.2 hy)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    norm_num at h₂
    linarith only [h₁, h₂]
  have hec : Continuous (dampingDescend e a) := (hep.continuous_descend he).uncurry_left a
  calc ∫ x in U, dampingDescend e a x ∂μ ≤ ∫ _ in U, (7 * σ ^ 2 + δ ^ 2) ∂μ :=
        setIntegral_mono_on (disk_integrable hec).integrableOn (integrableOn_const (measure_ne_top _ _))
          hUm hle
    _ = _ := by rw [setIntegral_const, hμU, smul_eq_mul, mul_comm]

/-- Section 6.3, the comparison on overlaps. In the tube of radius `ρ ≥ 17` about `p`, for `0 < a <
b ≤ 3 / 2`, `1 ≤ Q`, `ρ ≤ 2 Q`, `Λ ≥ 0` and `B > 0`, let the rate `2 d_κ` and the rotations of the
difference `d = G₁ - G₂` be at most `σ` on the initial graph, let the bound `δ` of the residuals be
at most `σ`, and let the rate, the rotations and their first derivatives along the graphs be at most
`B`. Then at the points of slow distance less than one from `p` their sixth powers are at most
`4718592 B⁴ ρ² σ² (t / a) ^ (16 (2 + 12 Λ)) / a`. -/
theorem OuterExactModelTube.first_le (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂) {σ B : ℝ}
    (hQ : 1 ≤ Q) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 / 2) (hΛ : 0 ≤ Λ) (hρ : 17 ≤ ρ) (hρQ : ρ ≤ 2 * Q)
    (hB : 0 < B) (hδσ : δ ≤ σ) (hh : ContDiff ℝ 2 h) (h₁ : ContDiff ℝ 2 G₁) (h₂ : ContDiff ℝ 2 G₂)
    (hhp : DampingPeriodic h) (hp₁ : DampingPeriodic G₁) (hp₂ : DampingPeriodic G₂)
    {F : Phys → ℝ} (hF : F = outerExactModelRate Q h (fun q ↦ G₁ q - G₂ q) ∨
      ∃ i, F = outerExactModelSlope Q h (fun q ↦ G₁ q - G₂ q) i)
    (hD : ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      |outerExactModelRate Q h (fun q ↦ G₁ q - G₂ q) (a, (θ, (y : Space)))| ≤ σ)
    (hT : ∀ (i : Fin 3) (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      |outerExactModelSlope Q h (fun q ↦ G₁ q - G₂ q) i (a, (θ, (y : Space)))| ≤ σ)
    (hFB : ∀ w : List AcousticMixedLetter, w.length ≤ 1 → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      Q * ‖(y : Space) - p‖ < ρ → |dampingAmbientWord Q F w (t, (θ, (y : Space)))| ≤ B)
    {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles) {y : UnitSphere} (hy : Q * ‖(y : Space) - p‖ < 1) :
    F (t, (θ, (y : Space))) ^ 6 ≤
      4718592 * a⁻¹ * B ^ 4 * ρ ^ 2 * (t / a) ^ (16 * (2 + 12 * Λ)) * σ ^ 2 := by
  let d : Phys → ℝ := fun q ↦ G₁ q - G₂ q
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hd : ContDiff ℝ 2 d := h₁.sub h₂
  have hdp : DampingPeriodic d := fun t θ y ↦
    ⟨congrArg₂ (· - ·) (hp₁ t θ y).1 (hp₂ t θ y).1, congrArg₂ (· - ·) (hp₁ t θ y).2 (hp₂ t θ y).2⟩
  have hh₁ : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hreach (s : ℝ) (hs : s ∈ Icc a b) : 6 * outerSlowReach a s < 15 := by
    linarith only [outerSlowReach_lt (a := a) (hs.2.trans hb)]
  obtain ⟨e, he, hep, hde, hen⟩ := H.energy_le hQ₀ ha hab (hb.trans (by norm_num)) hΛ
    ((hreach b ⟨hab.le, le_rfl⟩).trans (by linarith only [hρ])) hh h₁ h₂ hhp hp₁ hp₂
  have hFs : ContDiff ℝ 1 F := by
    rcases hF with rfl | ⟨i, rfl⟩
    · exact contDiff_outerExactModelRate (k := 1) hh₁ hd
    · exact contDiff_outerExactModelSlope (k := 1) hh₁ hd i
  have hFp : DampingPeriodic F := by
    rcases hF with rfl | ⟨i, rfl⟩
    · exact periodic_outerExactModelRate hhp hdp
    · exact periodic_outerExactModelSlope hhp hdp i
  have hat : a ≤ t := ht.1
  have ht₀ : 0 < t := ha.trans_le hat
  -- The region at the time `t` contains the unit disk about the point.
  let U : Set X := {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p t}
  have hUin (x : X) (hx : x ∈ U) : Q * ‖(x.2 : Space) - p‖ < ρ := by
    have h₀ := outerSlowReach_mono a hat
    rw [outerSlowReach_self] at h₀
    have h : Q * ‖(x.2 : Space) - p‖ < ρ - 6 * outerSlowReach a t := hx
    linarith only [h, h₀]
  have hball (z : UnitSphere) (hz : Q * ‖(z : Space) - y‖ < 1) : z ∈ outerExactShrunk Q a ρ 6 p t := by
    have h := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (z : Space) y p) hQ₀.le
    change Q * ‖(z : Space) - p‖ < ρ - 6 * outerSlowReach a t
    linarith only [h, hz, hy, hreach t ht, hρ]
  have hball' (z : UnitSphere) (hz : Q * ‖(z : Space) - y‖ < 1) : Q * ‖(z : Space) - p‖ < ρ :=
    hUin ((0 : OuterTorus), z) (hball z hz)
  have hUm : MeasurableSet U := by
    have hc : Continuous fun x : X ↦ Q * ‖(x.2 : Space) - p‖ :=
      continuous_const.mul ((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm
    exact (isOpen_lt hc continuous_const).measurableSet
  have hval (x : X) (hx : Q * ‖(x.2 : Space) - p‖ < ρ) : ∃ θ : Angles,
      dampingDescend e t x = outerExactModelDensity Q ν h G₁ d (t, (θ, (x.2 : Space))) + δ ^ 2 ∧
        dampingDescend F t x = F (t, (θ, (x.2 : Space))) := by
    obtain ⟨θ, hθ⟩ := exists_lift x
    refine ⟨θ, ?_, ?_⟩
    · conv_lhs => rw [← hθ]
      exact (hep.descend_eq t θ x.2).trans (hde t ht θ x.2 hx)
    · conv_lhs => rw [← hθ]
      exact hFp.descend_eq t θ x.2
  -- The density bounds the square of the function.
  have hFe (θ : Angles) (z : UnitSphere) (hz : Q * ‖(z : Space) - p‖ < ρ) :
      a / 16 * F (t, (θ, (z : Space))) ^ 2 ≤
        outerExactModelDensity Q ν h G₁ d (t, (θ, (z : Space))) + δ ^ 2 := by
    refine le_trans ?_ ((H.density ht θ hz d).1.trans (le_add_of_nonneg_right (sq_nonneg δ)))
    have hm := (H.mass t ht θ z hz).1
    have hT₀ (i : Fin 3) : outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2 ≤
        ∑ i, outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hS₀ : 0 ≤ ∑ i, outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hD₀ := sq_nonneg (outerExactModelRate Q h d (t, (θ, (z : Space))))
    have hmD := mul_le_mul_of_nonneg_right (le_trans (by linarith only [hat] : a / 4 ≤ t / 4) hm) hD₀
    rcases hF with rfl | ⟨i, rfl⟩
    · linarith only [hmD, hS₀]
    · have h₃ := hT₀ i
      have h₄ : a / 16 * outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2 ≤
          1 / 4 * outerExactModelSlope Q h d i (t, (θ, (z : Space))) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hat, ht.2, hb]) (sq_nonneg _)
      have h₅ : 0 ≤ a / 4 * outerExactModelRate Q h d (t, (θ, (z : Space))) ^ 2 := by positivity
      linarith only [h₃, h₄, h₅, hmD]
  have hyρ : Q * ‖(y : Space) - p‖ < ρ := by linarith only [hy, hρ]
  have hsix := outerExact_pow_six_le (c := a / 16) (t := t) (e := dampingDescend e t) hQ hB (by positivity) hFs hFp θ y
    (fun θ z hz i ↦ hFB [some (.inr i)] le_rfl t ht θ z (hball' z hz))
    (fun θ z hz k ↦ hFB [some (.inl k)] le_rfl t ht θ z (hball' z hz))
    (hFB [] zero_le_one t ht θ y hyρ) ((hep.continuous_descend he.continuous).uncurry_left t) hUm
    (fun x hx ↦ by
      obtain ⟨θ', h₁', -⟩ := hval x (hUin x hx)
      rw [h₁']
      exact le_trans (by positivity) (hFe θ' x.2 (hUin x hx)))
    (fun x hx ↦ ⟨hball x.2 hx, by
      obtain ⟨θ', h₁', h₂'⟩ := hval x (hball' x.2 hx)
      rw [h₁', h₂']
      exact hFe θ' x.2 (hball' x.2 hx)⟩)
  have hini := initial_integral_le H hQ₀ hab.le (by linarith only [hρ]) hρQ he.continuous hep
    (hde a ⟨le_rfl, hab.le⟩) hD hT
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (H.equation₁ a ⟨le_rfl, hab.le⟩ 0 p (by
    rw [sub_self, norm_zero, mul_zero]
    linarith only [hρ]))
  have hini' := hini.trans (mul_le_mul_of_nonneg_right (by
    linarith only [pow_le_pow_left₀ hδ hδσ 2] : 7 * σ ^ 2 + δ ^ 2 ≤ 8 * σ ^ 2) (by positivity))
  have hpow : 0 ≤ (t / a) ^ (16 * (2 + 12 * Λ)) := Real.rpow_nonneg (by positivity) _
  have hE := (hen t ht).trans (mul_le_mul_of_nonneg_left hini' hpow)
  have hK : 0 ≤ 147456 * (B ^ 4 * Q ^ 2) := by positivity
  have hall := hsix.trans (mul_le_mul_of_nonneg_left hE hK)
  have hmul := mul_le_mul_of_nonneg_left hall (by positivity : 0 ≤ 16 * a⁻¹)
  calc F (t, (θ, (y : Space))) ^ 6 = 16 * a⁻¹ * (a / 16 * F (t, (θ, (y : Space))) ^ 6) := by
        field_simp
    _ ≤ _ := hmul
    _ = _ := by
      field_simp
      ring

end NLW
