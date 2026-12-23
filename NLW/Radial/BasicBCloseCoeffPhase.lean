module

public import NLW.Radial.BasicBCloseCoeffProfile

import Mathlib.Topology.ContinuousMap.Units

/-! # Phase derivatives of the actual coefficient `P₁`

Section 5.4, (5.36) differentiates the coefficient along the phase flow `θ ↦ θ + Ω t` of the outer
torus. For the actual coefficient `P₁ = χ (1/R_b - 1/R^app)` of Section 6.1 the phase derivative is
`dφ = χ (∂_φ R^app) / (R^app)²`, since the background `R_b` depends only on the radius. We prove
that `dφ` is a continuous compactly supported curve in `C(Y, ℝ)`, that it is the phase derivative of
`P₁` at every point, that the phase restrictions of `P₁` are `C²`, and the bounds `|dφ| ≤ (c₃/m₀²)
ε` and `|∂²_φ P₁| ≤ c₄/m₀² + 4c₃²/m₀³` from `κ²|∂_φ R^app| ≤ c₃ ε` and `κ²|∂²_φ R^app| ≤ c₄` (proof
of Lemma 6.2, where `R^app - R_b` has the factor `ε` also after phase derivatives).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private local instance instCompactSpaceUnitSphereBasicBCloseCoeffPhase :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local notation "Y" => OuterTorus × UnitSphere

/-- Section 5.4, (5.36): the phase derivative `dφ = χ(κ) (∂_φ R^app)(κ) / R^app(κ)²` of the actual
coefficient, `κ = 1 + εx`, given the phase derivative `dRa` of `R^app`. -/
noncomputable def basicBCoeffPhase (ε : ℝ) (Ra dRa : ℝ → C(Y, ℝ)) (x : ℝ) : C(Y, ℝ) :=
  joinedPrincipalTransition ε x • (Ring.inverse (Ra (1 + ε * x)) ^ 2 * dRa (1 + ε * x))

variable {ε K : ℝ} {Rb : ℝ → ℝ} {Ra dRa : ℝ → C(Y, ℝ)}

theorem basicBCoeffPhase_apply (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z) (x : ℝ) (z : Y) :
    basicBCoeffPhase ε Ra dRa x z =
      joinedPrincipalTransition ε x * (dRa (1 + ε * x) z / Ra (1 + ε * x) z ^ 2) := by
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · simp only [basicBCoeffPhase, joinedPrincipalTransition_eq_zero hε
      (show 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]), zero_smul, zero_mul,
      zero_apply]
  · have h := ringInverse_continuousMap_apply (fun w => (hRa _ hx w).ne') z
    simp only [basicBCoeffPhase, smul_apply, mul_apply, pow_apply, h, smul_eq_mul]
    ring

/-- `|P₁ / P²| ≤ (c₃/m₀²) ε` for `P ≥ m₀/κ` and `κ² |P₁| ≤ c₃ ε`. -/
theorem abs_div_sq_le_basicBCoeff {κ P P₁ m₀ c₃ ε : ℝ} (hκ : 0 < κ) (hm₀ : 0 < m₀)
    (hP : m₀ ≤ κ * P) (h₁ : κ ^ 2 * |P₁| ≤ c₃ * ε) : |P₁ / P ^ 2| ≤ c₃ / m₀ ^ 2 * ε := by
  have hP0 : 0 < P := pos_of_mul_pos_right (hm₀.trans_le hP) hκ.le
  have hm : m₀ ^ 2 ≤ (κ * P) ^ 2 := pow_le_pow_left₀ hm₀.le hP 2
  rw [abs_div, abs_of_pos (pow_pos hP0 2), div_le_iff₀ (pow_pos hP0 2)]
  calc |P₁| = |P₁| * m₀ ^ 2 / m₀ ^ 2 := by field_simp
    _ ≤ |P₁| * (κ * P) ^ 2 / m₀ ^ 2 := by gcongr
    _ = (κ ^ 2 * |P₁|) * P ^ 2 / m₀ ^ 2 := by ring
    _ ≤ (c₃ * ε) * P ^ 2 / m₀ ^ 2 := by gcongr
    _ = c₃ / m₀ ^ 2 * ε * P ^ 2 := by ring

/-- The second phase derivative of a reciprocal: with `P ≥ m₀/κ`,
`κ²|P₁| ≤ c₃ ε`, `κ²|P₂| ≤ c₄`, `κ > 1/2` and `0 ≤ ε ≤ 1`,
`|P₂/P² - 2P₁²/P³| ≤ c₄/m₀² + 4c₃²/m₀³`. -/
theorem abs_second_inv_le_basicBCoeff {κ P P₁ P₂ m₀ c₃ c₄ ε : ℝ} (hκ : 1 / 2 < κ)
    (hm₀ : 0 < m₀) (hP : m₀ ≤ κ * P) (h₁ : κ ^ 2 * |P₁| ≤ c₃ * ε) (h₂ : κ ^ 2 * |P₂| ≤ c₄)
    (hε₁ : ε ^ 2 ≤ 1) :
    |P₂ / P ^ 2 - 2 * P₁ ^ 2 / P ^ 3| ≤ c₄ / m₀ ^ 2 + 4 * c₃ ^ 2 / m₀ ^ 3 := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hP0 : 0 < P := pos_of_mul_pos_right (hm₀.trans_le hP) hκ0.le
  have hPi : P⁻¹ ≤ κ / m₀ := by
    rw [inv_le_comm₀ hP0 (div_pos hκ0 hm₀), inv_div, div_le_iff₀' hκ0]
    exact hP
  have hPi0 : 0 ≤ P⁻¹ := inv_nonneg.2 hP0.le
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hA : |P₂ / P ^ 2| ≤ c₄ / m₀ ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, ← inv_pow, abs_of_nonneg (pow_nonneg hPi0 2)]
    calc |P₂| * P⁻¹ ^ 2 ≤ |P₂| * (κ / m₀) ^ 2 := by gcongr
      _ = κ ^ 2 * |P₂| / m₀ ^ 2 := by ring
      _ ≤ c₄ / m₀ ^ 2 := by gcongr
  have hsq : (κ ^ 2 * |P₁|) ^ 2 ≤ c₃ ^ 2 := by
    have h0 : 0 ≤ κ ^ 2 * |P₁| := by positivity
    calc (κ ^ 2 * |P₁|) ^ 2 ≤ (c₃ * ε) ^ 2 := pow_le_pow_left₀ h0 h₁ 2
      _ = c₃ ^ 2 * ε ^ 2 := by ring
      _ ≤ c₃ ^ 2 * 1 := by gcongr
      _ = c₃ ^ 2 := mul_one _
  have hB : |2 * P₁ ^ 2 / P ^ 3| ≤ 4 * c₃ ^ 2 / m₀ ^ 3 := by
    rw [div_eq_mul_inv, abs_mul, ← inv_pow, abs_of_nonneg (pow_nonneg hPi0 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P₁ ^ 2)]
    calc 2 * P₁ ^ 2 * P⁻¹ ^ 3 ≤ 2 * P₁ ^ 2 * (κ / m₀) ^ 3 := by gcongr
      _ = 2 * (1 / κ) * ((κ ^ 2 * |P₁|) ^ 2 / m₀ ^ 3) := by
          field_simp
          rw [sq_abs]
      _ ≤ 2 * 2 * (c₃ ^ 2 / m₀ ^ 3) := by
          gcongr
          rw [div_le_iff₀ hκ0]
          linarith only [hκ]
      _ = 4 * c₃ ^ 2 / m₀ ^ 3 := by ring
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-- The second derivative of `t ↦ χ (B - 1/Φ(t))` for a nowhere vanishing
`C²` function `Φ`. -/
theorem deriv_deriv_mul_sub_inv_basicBCoeff {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hpos : ∀ t, Φ t ≠ 0) (χ B t : ℝ) :
    deriv (deriv fun s => χ * (B - (Φ s)⁻¹)) t =
      χ * (deriv (deriv Φ) t / Φ t ^ 2 - 2 * deriv Φ t ^ 2 / Φ t ^ 3) := by
  have hd1 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ' : ContDiff ℝ 1 (deriv Φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa only [one_add_one_eq_two] using hΦ)).2.2
  have hd2 : Differentiable ℝ (deriv Φ) := hΦ'.differentiable one_ne_zero
  have hg : deriv (fun s => χ * (B - (Φ s)⁻¹)) = fun s => χ * (deriv Φ s / Φ s ^ 2) := by
    funext s
    have h : HasDerivAt (fun s => χ * (B - (Φ s)⁻¹)) (χ * (0 - -deriv Φ s / Φ s ^ 2)) s :=
      ((hasDerivAt_const s B).sub ((hd1 s).hasDerivAt.inv (hpos s))).const_mul χ
    rw [h.deriv]
    ring
  have h : HasDerivAt (fun s => χ * (deriv Φ s / Φ s ^ 2))
      (χ * ((deriv (deriv Φ) t * Φ t ^ 2 - deriv Φ t * (2 * Φ t ^ (2 - 1) * deriv Φ t)) /
        (Φ t ^ 2) ^ 2)) t :=
    ((hd2 t).hasDerivAt.div ((hd1 t).hasDerivAt.pow 2) (pow_ne_zero 2 (hpos t))).const_mul χ
  rw [hg, h.deriv]
  have h0 := hpos t
  field_simp
  ring

theorem basicBCoeffPhase_eventuallyEq_zero (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2)
    {x : ℝ} (hx : 1 + ε * x ≤ 1 / 2) : basicBCoeffPhase ε Ra dRa =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous fun y : ℝ => 1 + ε * y :=
    continuous_const.add (continuous_const.mul continuous_id)
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds
    (show 1 + ε * x < 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]))] with y hy
  rw [basicBCoeffPhase, joinedPrincipalTransition_eq_zero hε (le_of_lt hy), zero_smul]

/-- Section 5.4, (5.36): the phase derivative of the actual coefficient is a continuous curve in
`C(Y, ℝ)`. -/
theorem continuous_basicBCoeffPhase (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2)
    (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z) (hRaC : ContinuousOn Ra (Ioi (1 / 2)))
    (hdRaC : ContinuousOn dRa (Ioi (1 / 2))) : Continuous (basicBCoeffPhase ε Ra dRa) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge (1 / 2) (1 + ε * x) with hx | hx
  · have hκ : ContinuousAt (fun y : ℝ => 1 + ε * y) x :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    have hRa' : ContinuousAt (fun y => Ra (1 + ε * y)) x :=
      ContinuousAt.comp (g := Ra) ((hRaC.continuousAt (Ioi_mem_nhds hx))) hκ
    have hdRa' : ContinuousAt (fun y => dRa (1 + ε * y)) x :=
      ContinuousAt.comp (g := dRa) ((hdRaC.continuousAt (Ioi_mem_nhds hx))) hκ
    have hu : IsUnit (Ra (1 + ε * x)) :=
      (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun z => (hRa _ hx z).ne'
    have hinv : ContinuousAt Ring.inverse (Ra (1 + ε * x)) := by
      simpa only [hu.unit_spec] using (contDiffAt_ringInverse ℝ (n := 0) hu.unit).continuousAt
    have hcomp : ContinuousAt (fun y => Ring.inverse (Ra (1 + ε * y))) x :=
      ContinuousAt.comp (g := Ring.inverse) hinv hRa'
    exact ((contDiff_joinedPrincipalTransition_infty ε).continuous.continuousAt).smul
      ((hcomp.pow 2).mul hdRa')
  · exact continuousAt_const.congr (basicBCoeffPhase_eventuallyEq_zero hε hsmall hx).symm

theorem outerPhaseShift_zero_basicBCoeff (Ω : ℝ × ℝ) (z : Y) :
    (z.1 + outerPhaseShift Ω 0, z.2) = z := by
  simp [outerPhaseShift, Prod.mk_zero_zero]

/-- Past the right taper `R^app = R_b` does not depend on the phase, so its phase derivative
vanishes. -/
theorem dRa_eq_zero_of_right (Ω : ℝ × ℝ) (hK : 1 < K)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ)
    (hdRa : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
      (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t)
    {κ : ℝ} (hκ : K / 2 ≤ κ) : dRa κ = 0 := by
  ext z
  have h := hdRa κ (by linarith only [hK, hκ]) z 0
  rw [outerPhaseShift_zero_basicBCoeff] at h
  have hc : (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) = fun _ => Rb κ :=
    funext fun s => hright κ hκ _
  rw [hc] at h
  exact h.unique (hasDerivAt_const _ _)

/-- Section 5.4, (5.36): the phase derivative is compactly supported in `1 - ε^{1/8} ≤ κ ≤ K/2`. -/
theorem tsupport_basicBCoeffPhase_subset (Ω : ℝ × ℝ) (hε : 0 < ε) (hK : 1 < K)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ)
    (hdRa : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
      (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t) :
    tsupport (basicBCoeffPhase ε Ra dRa) ⊆ Icc (-ε ^ (1 / 8 : ℝ) / ε) ((K / 2 - 1) / ε) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  constructor
  · rw [div_le_iff₀ hε]
    by_contra! h
    apply hx
    rw [basicBCoeffPhase, joinedPrincipalTransition_eq_zero hε (by linarith only [h]), zero_smul]
  · rw [le_div_iff₀ hε]
    by_contra! h
    apply hx
    rw [basicBCoeffPhase, dRa_eq_zero_of_right Ω hK hright hdRa (by linarith only [h]), mul_zero,
      smul_zero]

theorem hasCompactSupport_basicBCoeffPhase (Ω : ℝ × ℝ) (hε : 0 < ε) (hK : 1 < K)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ)
    (hdRa : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
      (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t) :
    HasCompactSupport (basicBCoeffPhase ε Ra dRa) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_basicBCoeffPhase_subset Ω hε hK hright hdRa))

/-- Section 5.4, (5.36): `dφ` is the phase derivative of the actual coefficient at every point. -/
theorem hasDerivAt_basicBCoeff_phase (Ω : ℝ × ℝ) (hε : 0 < ε)
    (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2) (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hdRa : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
      (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t) (x : ℝ) (z : Y) :
    HasDerivAt (fun t => basicBCoeff ε Rb Ra x (z.1 + outerPhaseShift Ω t, z.2))
      (basicBCoeffPhase ε Ra dRa x z) 0 := by
  rw [basicBCoeffPhase_apply hε hsmall hRa]
  simp only [basicBCoeff_apply hε hsmall hRa]
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · simp only [joinedPrincipalTransition_eq_zero hε
      (show 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]), zero_mul]
    exact hasDerivAt_const _ _
  · have h := hdRa _ hx z 0
    rw [outerPhaseShift_zero_basicBCoeff] at h
    have h₀ := hRa _ hx z
    have hinv := h.inv (by rw [outerPhaseShift_zero_basicBCoeff]; exact h₀.ne')
    rw [outerPhaseShift_zero_basicBCoeff] at hinv
    convert ((hasDerivAt_const (0 : ℝ) (Rb (1 + ε * x))⁻¹).sub hinv).const_mul
      (joinedPrincipalTransition ε x) using 1
    ring

/-- Section 5.4, (5.36): every phase restriction of the actual coefficient is `C²`. -/
theorem contDiff_basicBCoeff_phase (Ω : ℝ × ℝ) (hε : 0 < ε)
    (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2) (hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z)
    (hΦ : ∀ κ, 1 / 2 < κ → ∀ z : Y,
      ContDiff ℝ 2 fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) (x : ℝ) (z : Y) :
    ContDiff ℝ 2 fun t => basicBCoeff ε Rb Ra x (z.1 + outerPhaseShift Ω t, z.2) := by
  simp only [basicBCoeff_apply hε hsmall hRa]
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · simp only [joinedPrincipalTransition_eq_zero hε
      (show 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]), zero_mul]
    exact contDiff_const
  · exact contDiff_const.mul (contDiff_const.sub ((hΦ _ hx z).inv fun t => (hRa _ hx _).ne'))

/-- Section 6.1, (5.7): `|dφ| ≤ (c₃/m₀²) ε` from `κ² |∂_φ R^app| ≤ c₃ ε`. -/
theorem abs_basicBCoeffPhase_le (hε : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    {m₀ c₃ : ℝ} (hm₀ : 0 < m₀) (hc₃ : 0 ≤ c₃)
    (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hdRaB : ∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |dRa κ z| ≤ c₃ * ε) (x : ℝ) (z : Y) :
    |basicBCoeffPhase ε Ra dRa x z| ≤ c₃ / m₀ ^ 2 * ε := by
  have hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z :=
    fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)
  rw [basicBCoeffPhase_apply hε hsmall hRa]
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · rw [joinedPrincipalTransition_eq_zero hε (by linarith only [hx, hsmall]), zero_mul,
      abs_zero]
    positivity
  · have hχ := joinedPrincipalTransition_mem_Icc ε x
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans
      (abs_div_sq_le_basicBCoeff (by linarith only [hx]) hm₀ (hRal _ hx z) (hdRaB _ hx z))

/-- Section 5.4, (5.36) and Section 6.1: the second phase derivative of the actual coefficient obeys
`|∂²_φ P₁| ≤ c₄/m₀² + 4c₃²/m₀³` under the stated profile hypotheses, for `0 < ε ≤ 1` and `ε^(1/8) ≤
1/2`. -/
theorem abs_deriv_deriv_basicBCoeff_phase_le (Ω : ℝ × ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsmall : ε ^ (1 / 8 : ℝ) ≤ 1 / 2) {m₀ c₃ c₄ : ℝ} (hm₀ : 0 < m₀) (hc₄ : 0 ≤ c₄)
    (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hΦ : ∀ κ, 1 / 2 < κ → ∀ z : Y,
      ContDiff ℝ 2 fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
    (hdRa : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
      (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t)
    (hdRaB : ∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |dRa κ z| ≤ c₃ * ε)
    (hd2 : ∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
      κ ^ 2 * |deriv (deriv fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) t| ≤ c₄)
    (x : ℝ) (z : Y) (t : ℝ) :
    ‖deriv (deriv fun s => basicBCoeff ε Rb Ra x (z.1 + outerPhaseShift Ω s, z.2)) t‖ ≤
      c₄ / m₀ ^ 2 + 4 * c₃ ^ 2 / m₀ ^ 3 := by
  have hRa : ∀ κ, 1 / 2 < κ → ∀ z, 0 < Ra κ z :=
    fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)
  simp only [basicBCoeff_apply hε hsmall hRa, Real.norm_eq_abs]
  rcases le_or_gt (1 + ε * x) (1 / 2) with hx | hx
  · simp only [joinedPrincipalTransition_eq_zero hε
      (show 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ) by linarith only [hx, hsmall]), zero_mul,
      deriv_const', abs_zero]
    positivity
  · rw [deriv_deriv_mul_sub_inv_basicBCoeff (hΦ _ hx z) (fun s => (hRa _ hx _).ne'),
      (hdRa _ hx z t).deriv]
    have hχ := joinedPrincipalTransition_mem_Icc ε x
    rw [abs_mul, abs_of_nonneg hχ.1]
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans
      (abs_second_inv_le_basicBCoeff hx hm₀ (hRal _ hx _) (hdRaB _ hx _) (hd2 _ hx z t) hε2)

/-- The model profiles `Rb = Ra = 1/κ` satisfy the listed hypotheses, with `m₀ = 1`,
`c = c₁ = c₃ = c₄ = 0` and `c₂ = 1`. -/
theorem basicBCoeff_velocity_hypotheses_background (ε K : ℝ) (Ω : ℝ × ℝ) :
    let Rb : ℝ → ℝ := fun κ => κ⁻¹
    let Ra : ℝ → C(Y, ℝ) := fun κ => κ⁻¹ • (1 : C(Y, ℝ))
    let dRa : ℝ → C(Y, ℝ) := fun _ => 0
    ContDiffOn ℝ 2 Rb (Ioi (1 / 2)) ∧ ContDiffOn ℝ 2 Ra (Ioi (1 / 2)) ∧
      (∀ κ, 1 / 2 < κ → 1 ≤ κ * Rb κ) ∧ (∀ κ, 1 / 2 < κ → ∀ z, 1 ≤ κ * Ra κ z) ∧
      (∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) ∧
      (∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |Ra κ z - Rb κ| ≤ 0 * ε) ∧
      (∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |deriv Ra κ z - deriv Rb κ| ≤ 0) ∧
      (∀ κ, 1 / 2 < κ → κ ^ 2 * |deriv Rb κ| ≤ 1) ∧
      ContinuousOn dRa (Ioi (1 / 2)) ∧
      (∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
        HasDerivAt (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2))
          (dRa κ (z.1 + outerPhaseShift Ω t, z.2)) t) ∧
      (∀ κ, 1 / 2 < κ → ∀ z : Y, ContDiff ℝ 2 fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) ∧
      (∀ κ, 1 / 2 < κ → ∀ z, κ ^ 2 * |dRa κ z| ≤ 0 * ε) ∧
      (∀ κ, 1 / 2 < κ → ∀ (z : Y) t,
        κ ^ 2 * |deriv (deriv fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) t| ≤ 0) := by
  intro Rb Ra dRa
  have hRa : ∀ κ (z : Y), Ra κ z = κ⁻¹ := fun κ z => by simp [Ra]
  have hpos : ∀ κ : ℝ, 1 / 2 < κ → κ ≠ 0 := fun κ hκ => by linarith only [hκ]
  have hinv : ContDiffOn ℝ 2 (fun κ : ℝ => κ⁻¹) (Ioi (1 / 2)) := fun κ hκ =>
    (contDiffAt_inv ℝ (hpos κ hκ)).contDiffWithinAt
  have hdRb : ∀ κ, 1 / 2 < κ → deriv Rb κ = -(κ ^ 2)⁻¹ := fun κ hκ =>
    (hasDerivAt_inv (hpos κ hκ)).deriv
  have hdRa : ∀ κ, 1 / 2 < κ → ∀ z : Y, deriv Ra κ z = -(κ ^ 2)⁻¹ := fun κ hκ z => by
    rw [((hasDerivAt_inv (hpos κ hκ)).smul_const (1 : C(Y, ℝ))).deriv]
    simp
  have hconst : ∀ κ (z : Y), (fun s => Ra κ (z.1 + outerPhaseShift Ω s, z.2)) = fun _ => κ⁻¹ :=
    fun κ z => funext fun s => hRa κ _
  refine ⟨hinv, hinv.smul contDiffOn_const, fun κ hκ => ?_, fun κ hκ z => ?_,
    fun κ _ z => hRa κ z, fun κ _ z => ?_, fun κ hκ z => ?_, fun κ hκ => ?_,
    continuousOn_const, fun κ _ z t => ?_, fun κ _ z => ?_, fun κ _ z => ?_, fun κ _ z t => ?_⟩
  · simp only [Rb, mul_inv_cancel₀ (hpos κ hκ), le_refl]
  · rw [hRa, mul_inv_cancel₀ (hpos κ hκ)]
  · simp [hRa, Rb]
  · rw [hdRa κ hκ z, hdRb κ hκ, sub_self, abs_zero, mul_zero]
  · rw [hdRb κ hκ, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg κ),
      mul_inv_cancel₀ (pow_ne_zero 2 (hpos κ hκ))]
  · rw [hconst]
    exact hasDerivAt_const _ _
  · rw [hconst]
    exact contDiff_const
  · simp [dRa]
  · simp [hconst]

end NLW
