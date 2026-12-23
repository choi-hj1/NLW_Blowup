module

public import NLW.Radial.JoinedCoefficientProfiles
public import NLW.Radial.OuterCoefficientExtension

import Mathlib.Topology.ContinuousMap.Units
import all NLW.Radial.JoinedCoefficientProfiles

/-! # The actual coefficient `P₁` of the joined radial operator

In Lemma 6.2 the large coefficient (`Υ₁` in the paper) is `P₁ = χ(κ) (1/R_b - 1/R^app)` in the
scaled radius `κ = 1 + εx`, with the left cutoff `χ` vanishing through `κ₀ = 1 - ε^{1/8}` and equal
to one from `1 - ε^{1/8}/2` on (`joinedPrincipalTransition`). Here `R_b` is the background radial
velocity and `R^app` the radial velocity of the approximation, a continuous function on `Y = 𝕋² ×
S²` for every `κ`; it agrees with `R_b` from `κ = K/2` on, by the right taper.

The coefficient is a curve `ℝ → C(Y, ℝ)`. We prove its `C²` regularity, its compact support in `1/2
≤ κ ≤ K/2`, hence in the shell interval `(a, b]`, and the bounds `|P₁| ≤ D ε`, `|∂ₓ P₁| ≤ D' ε` from
the size of `R^app - R_b` and of its radial derivative in the weight `κ²` (Lemma 6.2; by (3.28) the
waves absorb the powers of `κ`), together with `R_b, R^app ≍ 1/κ`.

Important: the weighted velocity estimates (`R_b, R^app ≥ m₀/κ`, `κ²|R^app - R_b| ≤ cε`,
`κ²|∂_κ(R^app - R_b)| ≤ c₁`, `κ²|∂_κ R_b| ≤ c₂`) are assumed hypotheses here. They are not derived
from the characteristic formulas or from the rapid phase.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private local instance instCompactSpaceUnitSphereBasicBCloseCoeffProfile :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local notation "Y" => OuterTorus × UnitSphere

/-- Lemma 6.2: the actual coefficient `P₁ = χ(κ) (1/R_b(κ) - 1/R^app(κ))`, `κ = 1 + εx`, as a curve
of continuous functions on `Y`. The reciprocal of `R^app(κ)` is the inverse in the Banach algebra
`C(Y, ℝ)`. -/
noncomputable def basicBCoeff (ε : ℝ) (Rb : ℝ → ℝ) (Ra : ℝ → C(Y, ℝ)) (x : ℝ) : C(Y, ℝ) :=
  (joinedPrincipalTransition ε x * (Rb (1 + ε * x))⁻¹) • (1 : C(Y, ℝ)) -
    joinedPrincipalTransition ε x • Ring.inverse (Ra (1 + ε * x))

theorem contDiff_joinedPrincipalTransition_infty (ε : ℝ) :
    ContDiff ℝ ∞ (joinedPrincipalTransition ε) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

theorem joinedPrincipalTransition_eq_zero {ε x : ℝ} (hε : 0 < ε)
    (hx : 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ)) : joinedPrincipalTransition ε x = 0 := by
  have hd : 0 ≤ ε ^ (1 / 8 : ℝ) / 2 := div_nonneg (Real.rpow_nonneg hε.le _) (by norm_num)
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd)

theorem joinedPrincipalTransition_mem_Icc (ε x : ℝ) :
    joinedPrincipalTransition ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Pointwise values of the reciprocal in `C(Y, ℝ)` for a nowhere vanishing
function. -/
theorem ringInverse_continuousMap_apply {f : C(Y, ℝ)} (hf : ∀ z, f z ≠ 0) (z : Y) :
    Ring.inverse f z = (f z)⁻¹ := by
  have hu : IsUnit f := (ContinuousMap.isUnit_iff_forall_ne_zero f).2 hf
  have h := congrArg (fun g : C(Y, ℝ) => g z) (Ring.mul_inverse_cancel f hu)
  simp only [mul_apply, one_apply] at h
  exact eq_inv_of_mul_eq_one_right h

variable {ε K : ℝ} {Rb : ℝ → ℝ} {Ra : ℝ → C(Y, ℝ)}

/-- Lemma 6.2: off the left cutoff region the coefficient vanishes. -/
theorem basicBCoeff_eq_zero_left (hε : 0 < ε) {x : ℝ}
    (hx : 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ)) : basicBCoeff ε Rb Ra x = 0 := by
  rw [basicBCoeff, joinedPrincipalTransition_eq_zero hε hx, zero_mul, zero_smul, zero_smul,
    sub_zero]

/-- Lemma 6.2: the pointwise formula `P₁ = χ (1/R_b - 1/R^app)` wherever `R^app` is positive past
`1/2`, using that the left cutoff vanishes below `1/2`. -/
theorem basicBCoeff_apply (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z) (x : ℝ) (z : Y) :
    basicBCoeff ε Rb Ra x z =
      joinedPrincipalTransition ε x * ((Rb (1 + ε * x))⁻¹ - (Ra (1 + ε * x) z)⁻¹) := by
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · rw [basicBCoeff_eq_zero_left hε (by linarith only [hx, hsmall]),
      joinedPrincipalTransition_eq_zero hε (by linarith only [hx, hsmall]), zero_mul]
    rfl
  · have h := ringInverse_continuousMap_apply (fun w => (hRa _ hx w).ne') z
    simp only [basicBCoeff, sub_apply, smul_apply,
      one_apply, smul_eq_mul, h]
    ring

/-- Lemma 6.2: the right taper makes the coefficient vanish from `κ = K/2` on. -/
theorem basicBCoeff_eq_zero_right (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) {x : ℝ} (hx : K / 2 ≤ 1 + ε * x) :
    basicBCoeff ε Rb Ra x = 0 := by
  ext z
  rw [basicBCoeff_apply hε hsmall hRa, hright _ hx, sub_self, mul_zero]
  rfl

/-- Lemma 6.2: the nonzero locus of the coefficient lies in `1 - ε^{1/8} < κ < K/2` (this is not a
statement about the topological support). -/
theorem basicBCoeff_ne_zero (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) {x : ℝ}
    (hx : basicBCoeff ε Rb Ra x ≠ 0) :
    1 - ε ^ (1 / 8 : ℝ) < 1 + ε * x ∧ 1 + ε * x < K / 2 := by
  constructor
  · by_contra! h
    exact hx (basicBCoeff_eq_zero_left hε h)
  · by_contra! h
    exact hx (basicBCoeff_eq_zero_right hε hsmall hRa hright h)

/-- Lemma 6.2 and (5.7): the support condition `1/2 ≤ κ ≤ K/2` of the coefficient. -/
theorem basicBCoeff_support (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) (x : ℝ)
    (hx : basicBCoeff ε Rb Ra x ≠ 0) :
    1 / 2 ≤ 1 + ε * x ∧ 1 + ε * x ≤ K / 2 := by
  obtain ⟨h₁, h₂⟩ := basicBCoeff_ne_zero hε hsmall hRa hright hx
  exact ⟨by linarith only [h₁, hsmall], h₂.le⟩

theorem tsupport_basicBCoeff_subset (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) :
    tsupport (basicBCoeff ε Rb Ra) ⊆ Icc (-ε ^ (1 / 8 : ℝ) / ε) ((K / 2 - 1) / ε) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  obtain ⟨h₁, h₂⟩ := basicBCoeff_ne_zero hε hsmall hRa hright hx
  constructor
  · rw [div_le_iff₀ hε]
    linarith only [h₁]
  · rw [le_div_iff₀ hε]
    linarith only [h₂]

theorem hasCompactSupport_basicBCoeff (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) :
    HasCompactSupport (basicBCoeff ε Rb Ra) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_basicBCoeff_subset hε hsmall hRa hright))

/-- (5.7): for `K ≥ 1` the support lies in the shell interval `(-3K/ε, (K - 1)/ε]`. -/
theorem tsupport_basicBCoeff_subset_Ioc (hε : 0 < ε) (hK : 1 ≤ K)
    (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) :
    tsupport (basicBCoeff ε Rb Ra) ⊆ Ioc (-3 * K / ε) ((K - 1) / ε) := by
  refine (tsupport_basicBCoeff_subset hε hsmall hRa hright).trans fun x hx => ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hx.1
    rw [div_lt_div_iff_of_pos_right hε]
    linarith only [hsmall, hK]
  · refine hx.2.trans ?_
    rw [div_le_div_iff_of_pos_right hε]
    linarith only [hK]

/-- The coefficient vanishes on a neighborhood of every point with `κ ≤ 1/2`. -/
theorem basicBCoeff_eventuallyEq_zero (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2)
    {x : ℝ} (hx : 1 + ε * x ≤ 1 / 2) : basicBCoeff ε Rb Ra =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous fun y : ℝ => 1 + ε * y := continuous_const.add (continuous_const.mul
    continuous_id)
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds
    (show 1 + ε * x < 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]))] with y hy
  exact basicBCoeff_eq_zero_left hε (le_of_lt hy)

/-- Lemma 6.2: the coefficient is a `C²` curve in `C(Y, ℝ)` when `R_b` and `R^app` are `C²` and
positive past `κ = 1/2`. -/
theorem contDiff_basicBCoeff (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2)
    (hRb : ∀ κ, 1 / 2 < κ → 0 < Rb κ) (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hRbD : ContDiffOn ℝ 2 Rb (Ioi (1 / 2))) (hRaD : ContDiffOn ℝ 2 Ra (Ioi (1 / 2))) :
    ContDiff ℝ 2 (basicBCoeff ε Rb Ra) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge (1 / 2) (1 + ε * x) with hx | hx
  · have hκ : ContDiffAt ℝ 2 (fun y : ℝ => 1 + ε * y) x :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    have hRa' : ContDiffAt ℝ 2 (fun y => Ra (1 + ε * y)) x :=
      (hRaD.contDiffAt (Ioi_mem_nhds hx)).comp x hκ
    have hRb' : ContDiffAt ℝ 2 (fun y => Rb (1 + ε * y)) x :=
      (hRbD.contDiffAt (Ioi_mem_nhds hx)).comp x hκ
    have hu : IsUnit (Ra (1 + ε * x)) :=
      (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun z => (hRa _ hx z).ne'
    have hinv : ContDiffAt ℝ 2 Ring.inverse (Ra (1 + ε * x)) := by
      simpa only [hu.unit_spec] using contDiffAt_ringInverse ℝ (n := 2) hu.unit
    have hχ : ContDiffAt ℝ 2 (joinedPrincipalTransition ε) x :=
      ((contDiff_joinedPrincipalTransition_infty ε).of_le (by simp)).contDiffAt
    have hcomp : ContDiffAt ℝ 2 (fun y => Ring.inverse (Ra (1 + ε * y))) x :=
      ContDiffAt.comp (g := Ring.inverse) x hinv hRa'
    exact ((hχ.mul (hRb'.inv (hRb _ hx).ne')).smul contDiffAt_const).sub (hχ.smul hcomp)
  · exact (contDiffAt_const (c := (0 : C(Y, ℝ)))).congr_of_eventuallyEq
      (basicBCoeff_eventuallyEq_zero hε hsmall hx)

/-- The derivative of the smooth transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le_basicBCoeff :
    ∃ M ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (f := fun t : ℝ ↦ |deriv Real.smoothTransition t|) hc.abs.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · have he : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp (show ¬ (0 ≤ t ∧ t ≤ 1) from ht) with h | h
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ ↦ (0 : ℝ)) (by
          filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with u hu
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt (show u < 0 from hu)))]
        exact deriv_const _ _
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ ↦ (1 : ℝ)) (by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with u hu
          exact Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < u from hu)))]
        exact deriv_const _ _
    simpa only [he, abs_zero] using (le_max_left (0 : ℝ) M)

/-- Lemma 6.2: the left cutoff has slope at most `2M` for `ε ≤ 1`, where `M` bounds the slope of the
unit transition. -/
theorem abs_deriv_joinedPrincipalTransition_le {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hε : 0 < ε) (hε₁ : ε ≤ 1) (x : ℝ) :
    |deriv (joinedPrincipalTransition ε) x| ≤ 2 * M := by
  set d := ε ^ (1 / 8 : ℝ) / 2
  have hd : 0 < d := div_pos (Real.rpow_pos_of_pos hε _) (by norm_num)
  have hL : HasDerivAt (fun y : ℝ => (1 + ε * y - (1 - ε ^ (1 / 8 : ℝ))) / d) (ε / d) x := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul ε).const_add 1).sub_const (1 - ε ^ (1 / 8 : ℝ))).div_const d
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((1 + ε * x - (1 - ε ^ (1 / 8 : ℝ))) / d)).hasDerivAt
  have hχ : HasDerivAt (joinedPrincipalTransition ε)
      (deriv Real.smoothTransition ((1 + ε * x - (1 - ε ^ (1 / 8 : ℝ))) / d) * (ε / d)) x :=
    hs.comp x hL
  rw [hχ.deriv, abs_mul]
  have hεd : |ε / d| ≤ 2 := by
    have h8 : ε ≤ ε ^ (1 / 8 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    rw [abs_of_pos (div_pos hε hd), div_le_iff₀ hd]
    change ε ≤ 2 * (ε ^ (1 / 8 : ℝ) / 2)
    linarith only [h8]
  calc _ ≤ M * 2 := mul_le_mul (hM _) hεd (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
    _ = 2 * M := mul_comm _ _

/-- The reciprocal difference `1/B - 1/A` is `O(ε)` when `A, B ≥ m₀/κ` and
`κ² |A - B| ≤ c ε`. -/
theorem abs_inv_sub_inv_le_basicBCoeff {κ A B m₀ c ε : ℝ} (hκ : 0 < κ) (hm₀ : 0 < m₀)
    (hA : m₀ ≤ κ * A) (hB : m₀ ≤ κ * B) (hd : κ ^ 2 * |A - B| ≤ c * ε) :
    |B⁻¹ - A⁻¹| ≤ c / m₀ ^ 2 * ε := by
  have hA0 : 0 < A := pos_of_mul_pos_right (hm₀.trans_le hA) hκ.le
  have hB0 : 0 < B := pos_of_mul_pos_right (hm₀.trans_le hB) hκ.le
  have hm : m₀ ^ 2 ≤ κ ^ 2 * (B * A) := by
    have := mul_le_mul hB hA hm₀.le (hm₀.le.trans hB)
    nlinarith only [this]
  rw [inv_sub_inv hB0.ne' hA0.ne', abs_div, abs_of_pos (mul_pos hB0 hA0),
    div_le_iff₀ (mul_pos hB0 hA0)]
  have hm2 : 0 < m₀ ^ 2 := by positivity
  calc |A - B| = |A - B| * m₀ ^ 2 / m₀ ^ 2 := by field_simp
    _ ≤ |A - B| * (κ ^ 2 * (B * A)) / m₀ ^ 2 := by gcongr
    _ = (κ ^ 2 * |A - B|) * (B * A) / m₀ ^ 2 := by ring
    _ ≤ (c * ε) * (B * A) / m₀ ^ 2 := by gcongr
    _ = c / m₀ ^ 2 * ε * (B * A) := by ring

/-- The radial derivative of the reciprocal difference. With `A, B ≥ m₀/κ`,
`κ²|A - B| ≤ cε`, `κ²|A' - B'| ≤ c₁` and `κ²|B'| ≤ c₂` for `κ > 1/2`,
`|A'/A² - B'/B²| ≤ c₁/m₀² + 4 c c₂ ε / m₀³`. -/
theorem abs_deriv_inv_sub_le_basicBCoeff {κ A B A' B' m₀ c c₁ c₂ ε : ℝ} (hκ : 1 / 2 < κ)
    (hm₀ : 0 < m₀) (hA : m₀ ≤ κ * A) (hB : m₀ ≤ κ * B) (hd : κ ^ 2 * |A - B| ≤ c * ε)
    (hd' : κ ^ 2 * |A' - B'| ≤ c₁) (hB' : κ ^ 2 * |B'| ≤ c₂) :
    |A' / A ^ 2 - B' / B ^ 2| ≤ c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3 * ε := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hA0 : 0 < A := pos_of_mul_pos_right (hm₀.trans_le hA) hκ0.le
  have hB0 : 0 < B := pos_of_mul_pos_right (hm₀.trans_le hB) hκ0.le
  have hAi : A⁻¹ ≤ κ / m₀ := by
    rw [inv_le_comm₀ hA0 (div_pos hκ0 hm₀), inv_div, div_le_iff₀' hκ0]
    exact hA
  have hBi : B⁻¹ ≤ κ / m₀ := by
    rw [inv_le_comm₀ hB0 (div_pos hκ0 hm₀), inv_div, div_le_iff₀' hκ0]
    exact hB
  have hrec := abs_inv_sub_inv_le_basicBCoeff hκ0 hm₀ hA hB hd
  have hsplit : A' / A ^ 2 - B' / B ^ 2 =
      (A' - B') * (A⁻¹) ^ 2 - B' * (A⁻¹ + B⁻¹) * (B⁻¹ - A⁻¹) := by
    field_simp
    ring
  have hκ2 : 0 < κ ^ 2 := by positivity
  have h₁ : |(A' - B') * (A⁻¹) ^ 2| ≤ c₁ / m₀ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (A⁻¹) ^ 2)]
    calc |A' - B'| * (A⁻¹) ^ 2 ≤ |A' - B'| * (κ / m₀) ^ 2 := by gcongr
      _ = (κ ^ 2 * |A' - B'|) / m₀ ^ 2 := by ring
      _ ≤ c₁ / m₀ ^ 2 := by gcongr
  have hc₂ : 0 ≤ c₂ := (mul_nonneg hκ2.le (abs_nonneg _)).trans hB'
  have hcε : 0 ≤ c / m₀ ^ 2 * ε := (abs_nonneg _).trans hrec
  have h₂ : |B' * (A⁻¹ + B⁻¹) * (B⁻¹ - A⁻¹)| ≤ 4 * c * c₂ / m₀ ^ 3 * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (add_pos (inv_pos.2 hA0) (inv_pos.2 hB0))]
    have hB'' : |B'| ≤ c₂ / κ ^ 2 := by rw [le_div_iff₀ hκ2, mul_comm]; exact hB'
    calc |B'| * (A⁻¹ + B⁻¹) * |B⁻¹ - A⁻¹| ≤ (c₂ / κ ^ 2) * (2 * (κ / m₀)) * (c / m₀ ^ 2 * ε) := by
          gcongr
          linarith only [hAi, hBi]
      _ = 2 * (1 / κ) * (c * ε * c₂ / m₀ ^ 3) := by field_simp
      _ ≤ 2 * 2 * (c * ε * c₂ / m₀ ^ 3) := by
          have h3 : 0 ≤ c * ε * c₂ / m₀ ^ 3 := by
            have : c * ε * c₂ / m₀ ^ 3 = (c / m₀ ^ 2 * ε) * c₂ / m₀ := by field_simp
            rw [this]; positivity
          gcongr
          rw [div_le_iff₀ hκ0]
          linarith only [hκ]
      _ = 4 * c * c₂ / m₀ ^ 3 * ε := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem pos_of_le_mul_basicBCoeff {κ A m₀ : ℝ} (hκ : 1 / 2 < κ) (hm₀ : 0 < m₀)
    (hA : m₀ ≤ κ * A) : 0 < A :=
  pos_of_mul_pos_right (hm₀.trans_le hA) (by linarith only [hκ])

/-- Lemma 6.2: `|P₁| ≤ (c/m₀²) ε` from `R_b, R^app ≥ m₀/κ` and `κ² |R^app - R_b| ≤ c ε` past `κ =
1/2`. -/
theorem abs_basicBCoeff_le (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2) {m₀ c : ℝ}
    (hm₀ : 0 < m₀) (hc : 0 ≤ c)
    (hRbl : ∀ κ, 1 / 2 < κ → m₀ ≤ κ * Rb κ) (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hd : ∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |Ra κ z - Rb κ| ≤ c * ε) (x : ℝ) (z : Y) :
    |basicBCoeff ε Rb Ra x z| ≤ c / m₀ ^ 2 * ε := by
  have hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z :=
    fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)
  rw [basicBCoeff_apply hε hsmall hRa]
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · rw [joinedPrincipalTransition_eq_zero hε (by linarith only [hx, hsmall]), zero_mul,
      abs_zero]
    positivity
  · have hχ := joinedPrincipalTransition_mem_Icc ε x
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans
      (abs_inv_sub_inv_le_basicBCoeff (by linarith only [hx]) hm₀ (hRal _ hx z) (hRbl _ hx)
        (hd _ hx z))

/-- Lemma 6.2: the radial derivative obeys `|∂ₓ P₁| ≤ (2Mc/m₀² + c₁/m₀² + 4cc₂/m₀³) ε` for `0 < ε <
2⁻⁸`, where `M` bounds the slope of the unit transition, `κ²|∂_κ(R^app - R_b)| ≤ c₁` and `κ²|∂_κ
R_b| ≤ c₂`; these weighted estimates are assumed hypotheses, not derived from the characteristic
formulas. Here `∂ₓ = ε ∂_κ`. -/
theorem abs_deriv_basicBCoeff_le (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2) {m₀ c c₁ c₂ M : ℝ}
    (hm₀ : 0 < m₀) (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hRbD : ContDiffOn ℝ 2 Rb (Ioi (1 / 2))) (hRaD : ContDiffOn ℝ 2 Ra (Ioi (1 / 2)))
    (hRbl : ∀ κ, 1 / 2 < κ → m₀ ≤ κ * Rb κ) (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hd : ∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |Ra κ z - Rb κ| ≤ c * ε)
    (hd' : ∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |deriv Ra κ z - deriv Rb κ| ≤ c₁)
    (hb' : ∀ κ, 1 / 2 < κ → κ ^ 2 * |deriv Rb κ| ≤ c₂) (x : ℝ) (z : Y) :
    |deriv (basicBCoeff ε Rb Ra) x z| ≤
      (2 * M * c / m₀ ^ 2 + c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3) * ε := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z :=
    fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)
  have hRb : ∀ κ, 1 / 2 < κ → 0 < Rb κ :=
    fun κ hκ => pos_of_le_mul_basicBCoeff hκ hm₀ (hRbl κ hκ)
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · rw [(basicBCoeff_eventuallyEq_zero hε hsmall hx).deriv_eq, deriv_const]
    simp only [zero_apply, abs_zero]
    positivity
  set κ := 1 + ε * x with hκdef
  have hpD := contDiff_basicBCoeff hε hsmall hRb hRa hRbD hRaD
  have hp : HasDerivAt (fun y => basicBCoeff ε Rb Ra y z) (deriv (basicBCoeff ε Rb Ra) x z) x := by
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
      (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp_hasDerivAt x
        ((hpD.differentiable (by norm_num) x).hasDerivAt)
  have hκ : HasDerivAt (fun y : ℝ => 1 + ε * y) ε x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul ε).const_add 1
  have hRbx : HasDerivAt (fun y => Rb (1 + ε * y)) (deriv Rb κ * ε) x :=
    ((hRbD.differentiableOn (by norm_num) κ hx).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt.comp x hκ
  have hRax : HasDerivAt (fun y => Ra (1 + ε * y) z) (deriv Ra κ z * ε) x := by
    have h := ((hRaD.differentiableOn (by norm_num) κ hx).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt.scomp x hκ
    have h' := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp_hasDerivAt x h
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, smul_apply,
      smul_eq_mul, mul_comm ε] using h'
  have hχ : HasDerivAt (joinedPrincipalTransition ε) (deriv (joinedPrincipalTransition ε) x) x :=
    (((contDiff_joinedPrincipalTransition ε).differentiable one_ne_zero) x).hasDerivAt
  have hf := hχ.mul ((hRbx.inv (hRb _ hx).ne').sub (hRax.inv (hRa _ hx z).ne'))
  have heq : (fun y => basicBCoeff ε Rb Ra y z) = fun y => joinedPrincipalTransition ε y *
      ((Rb (1 + ε * y))⁻¹ - (Ra (1 + ε * y) z)⁻¹) :=
    funext fun y => basicBCoeff_apply hε hsmall.le hRa y z
  rw [heq] at hp
  rw [hp.unique hf]
  simp only [Pi.sub_apply, Pi.inv_apply]
  set A := Ra κ z
  set B := Rb κ
  have hform : deriv (joinedPrincipalTransition ε) x * (B⁻¹ - A⁻¹) +
      joinedPrincipalTransition ε x * (-(deriv Rb κ * ε) / B ^ 2 - -(deriv Ra κ z * ε) / A ^ 2) =
      deriv (joinedPrincipalTransition ε) x * (B⁻¹ - A⁻¹) +
        joinedPrincipalTransition ε x * ε * (deriv Ra κ z / A ^ 2 - deriv Rb κ / B ^ 2) := by
    ring
  rw [hform]
  have hχ' := abs_deriv_joinedPrincipalTransition_le hM hε hε₁ x
  have hχb := joinedPrincipalTransition_mem_Icc ε x
  have hrec := abs_inv_sub_inv_le_basicBCoeff (by linarith only [hx]) hm₀ (hRal _ hx z)
    (hRbl _ hx) (hd _ hx z)
  have hder := abs_deriv_inv_sub_le_basicBCoeff hx hm₀ (hRal _ hx z) (hRbl _ hx) (hd _ hx z)
    (hd' _ hx z) (hb' _ hx)
  have h₁ : |deriv (joinedPrincipalTransition ε) x * (B⁻¹ - A⁻¹)| ≤ 2 * M * (c / m₀ ^ 2 * ε) := by
    rw [abs_mul]
    exact mul_le_mul hχ' hrec (abs_nonneg _) (by positivity)
  have h₂ : |joinedPrincipalTransition ε x * ε * (deriv Ra κ z / A ^ 2 - deriv Rb κ / B ^ 2)| ≤
      ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3 * ε) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hχb.1, abs_of_pos hε]
    calc joinedPrincipalTransition ε x * ε * |deriv Ra κ z / A ^ 2 - deriv Rb κ / B ^ 2|
        ≤ 1 * ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3 * ε) := by
          gcongr
          exact hχb.2
      _ = ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3 * ε) := by rw [one_mul]
  have h₃ : ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3 * ε) ≤
      ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3) := by
    gcongr
    exact mul_le_of_le_one_right (by positivity) hε₁
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * M * (c / m₀ ^ 2 * ε) + ε * (c₁ / m₀ ^ 2 + 4 * c * c₂ / m₀ ^ 3) :=
        add_le_add h₁ (h₂.trans h₃)
    _ = _ := by ring

end NLW
