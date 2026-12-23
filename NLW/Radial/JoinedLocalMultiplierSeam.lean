module

public import NLW.Radial.PhysicalJoinedCollar
public import NLW.Radial.OuterPairingConversion
public import NLW.Radial.JoinedRegularizedErrorPairing
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Radial.RatioExpansion
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local multiplier on the common radial collar -/

public section

open Filter Set MeasureTheory
open scoped Interval ENNReal Topology

namespace NLW

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}

local notation "shell" => radialOuterCoefficients ε ℓ α v
local notation "R" => radialXi α (ε ^ 2 * ℓ) (radialCut ε)
local notation "clockSlope" => (fun y ↦ radialA α (v y))
local notation "clockAt" => (fun y ↦ ∫ u in (0 : ℝ)..y, (clockSlope u)⁻¹)

/-- The continued local ball test in shell coordinates, with the interface
density divided out. Its inputs are the shell radial, temporal and value jets. -/
@[expose] noncomputable def joinedBallLocalTest
    (ε P Pc ρc rc r t U D₀ F : ℝ) : ℝ :=
  (4 * P / ε ^ 2 * (ballRadialMultiplier ε Pc ρc rc r / ρc)) * U -
    (2 / ε ^ 2 * (t / ρc)) * D₀ + (2 / ε * (t / ρc)) * F

/-- The normalized ball test at the seam has the shell radial, temporal and
zeroth-order coefficients, with the sign of the joined energy identity. -/
theorem PhysicalJoinedCollarData.joined_ball_local_test_interface
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (z γ₀ : ℝ → ℝ) (hz : 0 ≤ z (clockAt R)) (U D₀ F : ℝ) :
    let rc := clockAt R
    let ρc := radialWeightRho z rc
    let t := radialWeight ((shell).lam * ε ^ 2 / 2) rc z γ₀ rc
    joinedBallLocalTest ε ((shell).P (shell).xc) ((shell).P (shell).xc) ρc rc rc t U D₀ F =
      U + (shell).eta (shell).xc * D₀ + ε * (shell).lam * F := by
  intro rc ρc t
  obtain ⟨_, hP, _⟩ := data.seam_coefficients hε.1 hℓ hα hα₁
  have hρ : 0 < ρc := inv_pos.mpr (by change 0 < 1 + z rc; positivity)
  have hlog : 0 < Real.log ε⁻¹ ^ 2 :=
    sq_pos_of_pos (Real.log_pos ((one_lt_inv₀ hε.1).2 hε.2))
  have ha : ballRadialMultiplier ε ((shell).P (shell).xc) ρc rc rc = ε ^ 2 / (4 * (shell).P (shell).xc) * ρc := by
    simp only [ballRadialMultiplier, ballRadialEnvelope, sub_self, mul_zero, Real.exp_zero,
      mul_one, ballRadialCutoff_eq_one hlog (neg_nonpos.mpr hlog.le)]
  have ht : t = (shell).lam * ε ^ 2 / 2 * ρc := by
    simp only [t, ρc, radialWeight, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
  have hη : (shell).eta (shell).xc = -(shell).lam := by
    simp only [OuterCoefficients.eta, sub_self, mul_zero, zero_div, add_zero, mul_one]
  rw [joinedBallLocalTest, ha, ht, hη]
  field_simp [hε.1.ne', hP.ne', hρ.ne']
  ring

/-- Pointwise transport of the signed ball pairing, including the radial
Jacobian. The temporal input of the ball test is at speed one over epsilon. -/
theorem radial_outer_signed_ball_local_pairing
    {r rc ρc t : ℝ} {ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hclock : HasDerivAt ξ (clockSlope (ξ r)) r) (hρ : ρc ≠ 0)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere) :
    let b := localizedBallCoefficients α ξ (clockSlope ∘ ξ)
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let f := outerOrbitFields (radialOuterRadius ε ℓ α) Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) (F ∘ X)
      (fun u θ' y' ↦ -(2 * (shell).P (X u) / ε) * U (X u) θ' y')
      (fun u θ' y' ↦ V (X u) θ' y' / ε) θ y
    OuterHasDerivatives shell f (X r) 0 →
      -(ballRadialMultiplier ε ((shell).P (shell).xc) ρc rc r * g.U r 0 +
          t * (g.V r 0 - g.F r 0)) * b.operator g r 0 =
        (ρc * joinedBallLocalTest ε ((shell).P (X r)) ((shell).P (shell).xc) ρc rc r t
          (U (X r) θ y) (V (X r) θ y) (F (X r) θ y) *
            (shell).operator f (X r) 0) * (2 * (shell).P (X r) / ε) := by
  intro b X f g hjet
  have hop : (shell).operator f (X r) 0 = ε ^ 2 / (4 * (shell).P (X r)) * b.operator g r 0 :=
    radial_outer_operator_eq_scaled_ball hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical hclock Ω F U V θ y hjet
  obtain ⟨_, _, hP, _, _⟩ := radial_outer_physical_coefficients hε hℓ hα hα₁
    hξ hξ₁ hv hv₁ hphysical
  change 0 < (shell).P (X r) at hP
  have hz : outerPhaseShift (ε⁻¹ • Ω) 0 = 0 := by simp [outerPhaseShift]
  have hU : g.U r 0 = -(2 * (shell).P (X r) / ε) * U (X r) θ y := by
    simp only [g, ballOrbitFields, hz, add_zero]
  have hV : g.V r 0 = V (X r) θ y / ε := by simp only [g, ballOrbitFields, hz, add_zero]
  have hF : g.F r 0 = F (X r) θ y := by
    simp only [g, ballOrbitFields, Function.comp_apply, hz, add_zero]
  rw [hop, hU, hV, hF, joinedBallLocalTest]
  field_simp [hε.ne', hP.ne', hρ]
  ring

/-- Splitting the collar integral at the seam cancels the two internal
boundary terms whenever the coefficient has the same trace on both sides. -/
theorem integral_mul_deriv_across_seam {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    {v v' l r l' r' : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b))
    (hvD : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hvI : IntervalIntegrable v' volume a b)
    (hl : ContinuousOn l (Icc a s)) (hr : ContinuousOn r (Icc s b))
    (hlD : ∀ x ∈ Ioo a s, HasDerivAt l (l' x) x)
    (hrD : ∀ x ∈ Ioo s b, HasDerivAt r (r' x) x)
    (hlI : IntervalIntegrable l' volume a s) (hrI : IntervalIntegrable r' volume s b)
    (hseam : l s = r s) :
    (∫ x in a..s, l x * v' x) + (∫ x in s..b, r x * v' x) =
      r b * v b - l a * v a -
        ((∫ x in a..s, l' x * v x) + (∫ x in s..b, r' x * v x)) := by
  have hleft : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hsb
  have hright : Icc s b ⊆ Icc a b := Icc_subset_Icc_left has
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := s) (u' := l') (v' := v')
    (by simpa only [uIcc_of_le has] using hl)
    (by simpa only [uIcc_of_le has] using (hv.mono hleft))
    (by simpa only [min_eq_left has, max_eq_right has] using hlD)
    (by rw [min_eq_left has, max_eq_right has]
        exact fun x hx ↦ hvD x ⟨hx.1, hx.2.trans_le hsb⟩)
    hlI (hvI.mono_set (by simpa only [uIcc_of_le has, uIcc_of_le (has.trans hsb)] using hleft))
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s) (b := b) (u' := r') (v' := v')
    (by simpa only [uIcc_of_le hsb] using hr)
    (by simpa only [uIcc_of_le hsb] using (hv.mono hright))
    (by simpa only [min_eq_left hsb, max_eq_right hsb] using hrD)
    (by rw [min_eq_left hsb, max_eq_right hsb]
        exact fun x hx ↦ hvD x ⟨has.trans_lt hx.1, hx.2⟩)
    hrI (hvI.mono_set (by simpa only [uIcc_of_le hsb, uIcc_of_le (has.trans hsb)] using hright))
  rw [h₁, h₂, hseam]
  ring

/-- Matching traces allow the two Lipschitz bounds to hold with the same
constant on the whole collar. -/
theorem lipschitzOnWith_joined_seam {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    {L : NNReal} {l r : ℝ → ℝ} (hl : LipschitzOnWith L l (Icc a s))
    (hr : LipschitzOnWith L r (Icc s b)) (hseam : l s = r s) :
    LipschitzOnWith L (fun x ↦ if x ≤ s then l x else r x) (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hsplit {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (if x ≤ s then l x else r x) (if y ≤ s then l y else r y) ≤
        (L : ℝ) * dist x y := by
    by_cases hys : y ≤ s
    · simp only [ite_eq_left (hxy.trans hys), ite_eq_left hys]
      exact hl.dist_le_mul _ ⟨hx.1, hxy.trans hys⟩ _ ⟨hy.1, hys⟩
    · by_cases hxs : x ≤ s
      · simp only [ite_eq_left hxs, ite_eq_right hys]
        calc
          _ ≤ dist (l x) (l s) + dist (r s) (r y) := by rw [hseam]; exact dist_triangle _ _ _
          _ ≤ (L : ℝ) * dist x s + (L : ℝ) * dist s y :=
            add_le_add (hl.dist_le_mul _ ⟨hx.1, hxs⟩ _ ⟨has, le_rfl⟩)
              (hr.dist_le_mul _ ⟨le_rfl, hsb⟩ _ ⟨le_of_not_ge hys, hy.2⟩)
          _ = _ := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr hxs), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hys)),
              abs_of_nonpos (sub_nonpos.mpr hxy)]
            ring
      · simp only [ite_eq_right hxs, ite_eq_right hys]
        exact hr.dist_le_mul _ ⟨le_of_not_ge hxs, hx.2⟩ _ ⟨le_of_not_ge hys, hy.2⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hsplit hx hy hxy
  · simpa only [dist_comm] using hsplit hy hx hyx

/-- Bounds for the normalized radial envelope and its clock derivative on the
ball side. The only cost beyond the envelope is the inverse cutoff scale. -/
theorem exists_ball_radial_multiplier_normalized_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Pc ρc rc r : ℝ}, 0 < Pc → 0 < ρc → r ≤ rc →
      let a := ballRadialMultiplier ε Pc ρc rc
      |a r / ρc| ≤ ε ^ 2 / (4 * Pc) ∧
      |deriv a r / ρc| ≤ (ε ^ 2 / (4 * Pc)) * (3 + C * (Real.log ε⁻¹ ^ 2)⁻¹) := by
  obtain ⟨C, hC, hcut⟩ := exists_abs_iteratedDeriv_ballRadialCutoff_le 1
  refine ⟨C, hC, ?_⟩
  intro ε Pc ρc rc r hP hρ hr a
  have ha : 0 ≤ a r := ballRadialMultiplier_nonneg hP.le hρ.le
  have hm : 0 ≤ ε ^ 2 / (4 * Pc) := by positivity
  have hexp : Real.exp (3 * (r - rc)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hr])
  have he : ballRadialEnvelope ε Pc ρc rc r / ρc ≤ ε ^ 2 / (4 * Pc) := by
    unfold ballRadialEnvelope
    calc
      _ = (ε ^ 2 / (4 * Pc)) * Real.exp (3 * (r - rc)) := by field_simp [hρ.ne']
      _ ≤ _ := mul_le_of_le_one_right hm hexp
  have hea : 0 ≤ ballRadialEnvelope ε Pc ρc rc r := by
    unfold ballRadialEnvelope
    positivity
  have h₁ : |a r / ρc| ≤ ε ^ 2 / (4 * Pc) := by
    rw [abs_of_nonneg (div_nonneg ha hρ.le)]
    apply le_trans _ he
    apply div_le_div_of_nonneg_right _ hρ.le
    exact mul_le_of_le_one_right hea (ballRadialCutoff_mem_Icc ε _).2
  have hd : |deriv (ballRadialCutoff ε) (r - rc)| ≤ C * (Real.log ε⁻¹ ^ 2)⁻¹ := by
    simpa only [iteratedDeriv_one, pow_one] using hcut ε (r - rc)
  refine ⟨h₁, ?_⟩
  dsimp only [a]
  rw [deriv_ballRadialMultiplier, add_div, mul_div_assoc,
    mul_comm (ballRadialEnvelope ε Pc ρc rc r), mul_div_assoc]
  calc
    _ ≤ |3 * (a r / ρc)| +
        |deriv (ballRadialCutoff ε) (r - rc) * (ballRadialEnvelope ε Pc ρc rc r / ρc)| :=
      abs_add_le _ _
    _ ≤ 3 * (ε ^ 2 / (4 * Pc)) + (C * (Real.log ε⁻¹ ^ 2)⁻¹) * (ε ^ 2 / (4 * Pc)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (div_nonneg hea hρ.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul hd he (div_nonneg hea hρ.le) (by positivity))
    _ = _ := by ring

/-- The clock weight and its first derivative divided by the interface density.
The value bound uses the physical density comparison and keeps the geometric
conversion back to the clock measure explicit. -/
theorem physical_joined_normalized_clock_weight_bounds
    {ε ℓ α K rc r lam B z₁ ρc : ℝ} {ξ A z q : ℝ → ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hlam : 0 < lam)
    (hB : radialConjugationB α ∈ Icc 0 2)
    (hr : r ∈ Icc 0 rc) (hpos : 0 < ξ r) (hz : 0 ≤ z r) (hρc : 0 < ρc)
    (hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = K)
    (hξ : Monotone ξ) (hξ₀ : ξ 0 = 0) (hξc : 1 / 2 ≤ ξ rc)
    (hA : Continuous A) (hclock : ∀ u, HasDerivAt ξ (A u) u)
    (hA₀ : ∀ u ∈ Icc 0 rc, A u ∈ Icc 0 1)
    (hcenter : ∀ u ∈ Icc 0 rc, ξ u ≤ 1 / 2 → 1 / 2 ≤ A u)
    (hq : ∀ u ∈ Icc r rc, q u =
      (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α)
    (hamp : |∫ u in r..rc, q u| ≤ B) (hzD : HasDerivAt z z₁ r)
    (hgeo : 0 < radialOuterRadius ε ℓ α ^ 2 *
      radialConjugationAmplitude α rc ξ r ^ 2 / Real.sinh (ξ r) ^ 2) :
    let γ₀ := joinedClockRate ε (radialConjugationB α) ξ A
    let t := radialWeight (lam * ε ^ 2 / 2) rc z γ₀
    let M := ((1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4 * (lam * K) / 2 *
        ((Real.exp (ξ rc) / Real.sinh (ξ rc)) * Real.exp B) ^ 2 *
        Real.exp (4 + ε ^ 3 * ξ rc + ε ^ 5 * rc) * (radialWeightRho z r / ρc)) /
      (radialOuterRadius ε ℓ α ^ 2 * radialConjugationAmplitude α rc ξ r ^ 2 /
        Real.sinh (ξ r) ^ 2)
    |t r / ρc| ≤ M ∧ |deriv t r / ρc| ≤ M * |γ₀ r - z₁ / (1 + z r)| := by
  intro γ₀ t M
  have hscale : 0 < lam * ε ^ 2 / 2 := div_pos (mul_pos hlam (pow_pos hε.1 _)) (by norm_num)
  have ht : 0 < t r := radial_weight_pos hscale hz
  have hg : Continuous γ₀ := (contDiff_joinedClockRate (ε := ε)
    (B := radialConjugationB α) (n := 0)
    (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u ↦ (hclock u).continuousAt))
    (contDiff_zero.mpr hA)).continuous
  have hd := (physical_joined_weight_density hε hℓ hα hlam.le hB hr hpos hz
    hκ hξ hξ₀ hξc hA hclock hA₀ hcenter hq hamp).2
  have htM : |t r / ρc| ≤ M := by
    rw [abs_of_pos (div_pos ht hρc)]
    dsimp only [M]
    apply (le_div_iff₀ hgeo).2
    convert div_le_div_of_nonneg_right hd hρc.le using 1 <;> ring
  have hγ : deriv t r = t r * (γ₀ r - z₁ / (1 + z r)) := by
    have he := radial_weight_gamma_eq (rc := rc) (c := lam * ε ^ 2 / 2)
      hscale hz hzD hg
    change deriv t r / t r = _ at he
    rw [div_eq_iff ht.ne'] at he
    rw [he, mul_comm]
  refine ⟨htM, ?_⟩
  rw [hγ, mul_comm (t r), mul_div_assoc, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right htM (abs_nonneg _)

/-- Constant extension at the collar endpoints preserves the Lipschitz
constant through the seam and supplies a bounded coefficient on the cylinder. -/
theorem joined_seam_acoustic_lipschitz {p a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (v w : ℝ × ℝ) {L : NNReal} {l r : ℝ → ℝ}
    (hl : LipschitzOnWith L l (Icc a s)) (hr : LipschitzOnWith L r (Icc s b))
    (hseam : l s = r s) :
    let m : AcousticCylinder p → ℝ := fun z ↦
      if max a (min z.1 b) ≤ s then l (max a (min z.1 b)) else r (max a (min z.1 b))
    Continuous m ∧ (∃ M : ℝ, ∀ z, |m z| ≤ M) ∧ AcousticDirectionalLipschitz v w L 0 0 m := by
  intro m
  let g : ℝ → ℝ := fun x ↦ if x ≤ s then l x else r x
  let clip : ℝ → ℝ := fun x ↦ max a (min x b)
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.min_const b).const_max a
  have hmem (x : ℝ) : clip x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le (has.trans hsb) (min_le_right _ _)⟩
  have hg : LipschitzOnWith L g (Icc a b) := lipschitzOnWith_joined_seam has hsb hl hr hseam
  have hLip : LipschitzWith L (g ∘ clip) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ (L : ℝ) * dist (clip x) (clip y) := hg.dist_le_mul _ (hmem x) _ (hmem y)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using hclip.dist_le_mul x y) L.coe_nonneg
  refine ⟨hLip.continuous.comp continuous_fst, ?_, ⟨fun _ ↦ hLip, ?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.continuousOn.abs
    exact ⟨M, fun z ↦ hM (mem_image_of_mem _ (hmem z.1))⟩
  · intro z u
    change |g (clip (z.1 + 0)) - g (clip z.1)| ≤ _
    rw [add_zero, sub_self, abs_zero, NNReal.coe_zero, zero_mul]
  · intro z u
    change |g (clip (z.1 + 0)) - g (clip z.1)| ≤ _
    rw [add_zero, sub_self, abs_zero, NNReal.coe_zero, zero_mul]

private theorem acoustic_average_aestronglyMeasurable
    {p : ℝ} [Fact (0 < p)] (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f : AcousticCylinder p → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (acousticDirectionalAverage k v w τ η f) (acousticCylinderMeasure p) := by
  have ha (u : ℝ × ℝ) : Continuous (acousticAngleStep p u) :=
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  have hs : Continuous (acousticAverageStep p v w τ η) := by
    unfold acousticAverageStep
    have hv := ha v
    have hw := ha w
    fun_prop
  have hk := k.contDiff.continuous
  have hG : Continuous (fun zq : AcousticCylinder p × AcousticAverageCoordinates ↦
      (k.toFun zq.2.1 * (k.toFun zq.2.2.1 * k.toFun zq.2.2.2)) *
        f (zq.1 + acousticAverageStep p v w τ η zq.2)) := by fun_prop
  exact hG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- The signed commutator contribution paired with an L² coefficient times
a first jet. The bound contains no inverse power of the averaging width. -/
theorem exists_abs_integral_acoustic_local_commutator_le
    (k : AcousticAverageProfile) : ∃ C > (0 : ℝ),
    ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ}, 0 < τ → 0 < η →
    ∀ {Lx Ll Lt : NNReal} {b f fx g : AcousticCylinder p → ℝ},
    Continuous b → (∃ M : ℝ, ∀ z, |b z| ≤ M) →
    Continuous f → Continuous fx →
    MemLp f 2 (acousticCylinderMeasure p) → MemLp g 2 (acousticCylinderMeasure p) →
    IsAcousticRadialDerivative f fx → AcousticDirectionalLipschitz v w Lx Ll Lt b →
    ∀ {ε B loss P N : ℝ}, 0 < ε → 0 ≤ P →
      (Lx : ℝ) + Ll + η * Lt ≤ P * ε ^ (-loss) →
      lpNorm f 2 (acousticCylinderMeasure p) ≤ N →
      lpNorm g 2 (acousticCylinderMeasure p) ≤ ε ^ B * N →
      |∫ z, g z * acousticAverageCommutator k v w τ η b fx z ∂acousticCylinderMeasure p| ≤
        (C * P) * ε ^ (B - loss) * N ^ 2 := by
  obtain ⟨C, hC, hcomm⟩ := exists_lpNorm_acoustic_error_commutator_radial_le k
  obtain ⟨_, _, hEcomm⟩ := exists_eLpNorm_acoustic_average_commutator_radial_le_of_lipschitz k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη Lx Ll Lt b f fx g hb hbM hf hfx hmf hmg hfD hbL ε B loss P N
    hε hP hbudget hfN hgN
  let μ := acousticCylinderMeasure p
  let d := acousticAverageCommutator k v w τ η b fx
  have hdM : AEStronglyMeasurable d μ := by
    unfold d acousticAverageCommutator
    exact (acoustic_average_aestronglyMeasurable k v w τ η (hb.mul hfx)).sub
      (hb.aestronglyMeasurable.mul (acoustic_average_aestronglyMeasurable k v w τ η hfx))
  have hd : MemLp d 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt
    (hEcomm v w hτ hη hb hbM hf hfx hfD hbL)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmf.eLpNorm_lt_top))
  have hcauchy : (∫ z, ‖g z‖ * ‖d z‖ ∂μ) ≤ lpNorm g 2 μ * lpNorm d 2 μ := by
    have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hmg
    have hd' : MemLp d (ENNReal.ofReal 2) μ := by simpa using hd
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg' hd'
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hmg.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hdM]
    simpa only [ENNReal.toReal_ofNat, one_div] using h
  have hn := lpNorm_nonneg (f := f) (p := 2) (μ := μ)
  have hdN : lpNorm d 2 μ ≤ C * (P * ε ^ (-loss)) * N :=
    (hcomm v w hτ hη hb hbM hf hfx hmf hfD hbL).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hbudget hC.le) hfN hn (by positivity))
  calc
    _ ≤ ∫ z, ‖g z‖ * ‖d z‖ ∂μ := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (μ := μ) (fun z ↦ g z * d z)
    _ ≤ _ := hcauchy
    _ ≤ (ε ^ B * N) * (C * (P * ε ^ (-loss)) * N) :=
      mul_le_mul hgN hdN lpNorm_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (hn.trans hfN))
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hε]; ring

/-- The ball clock as a function of the common shell coordinate. -/
@[expose] noncomputable def physicalJoinedClockOfShell
    (ε ℓ α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..radialXi α (ε ^ 2 * ℓ) (1 + ε * x), (radialA α (v u))⁻¹

/-- The physical shell coordinate of the seam gives precisely the endpoint
of the ball clock. -/
theorem physical_joined_clock_of_shell_interface (hε : ε ≠ 0) :
    physicalJoinedClockOfShell ε ℓ α v (shell).xc = clockAt R := by
  have h : 1 + ε * (shell).xc = radialCut ε := by
    change 1 + ε * ((radialCut ε - 1) / ε) = radialCut ε
    field_simp [hε]
    ring
  unfold physicalJoinedClockOfShell
  rw [h]

/-- The inverse clock has the reciprocal signed Jacobian on the physical
overlap, including at the seam. -/
theorem PhysicalJoinedCollarData.hasDerivAt_physicalJoinedClockOfShell
    (data : PhysicalJoinedCollarData ε ℓ α v) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hα : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : 1 / 2 ≤ 1 + ε * x) (hpos : 0 < radialXi α (ε ^ 2 * ℓ) (1 + ε * x)) :
    0 < (shell).P x ∧
      HasDerivAt (physicalJoinedClockOfShell ε ℓ α v) (-(2 * (shell).P x / ε))⁻¹ x := by
  let f := radialOuterCoordinate ε α (ε ^ 2 * ℓ) data.clock
  let g := physicalJoinedClockOfShell ε ℓ α v
  let y := radialXi α (ε ^ 2 * ℓ) (1 + ε * x)
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hκ : 0 < 1 + ε * x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx
  have hi (u : ℝ) : data.clock (g u) = radialXi α (ε ^ 2 * ℓ) (1 + ε * u) :=
    data.clock_left_inv _
  have hf (u : ℝ) (hu : 0 < 1 + ε * u) : f (g u) = u := by
    change (radialKappa α (ε ^ 2 * ℓ) (data.clock (g u)) - 1) / ε = u
    rw [hi, radialKappa_radialXi hα hL hu, add_sub_cancel_left, mul_comm ε, mul_div_cancel_right₀ _ hε.ne']
  have hy : data.clock (g x) = y := hi x
  have hk : radialKappa α (ε ^ 2 * ℓ) (data.clock (g x)) = 1 + ε * x := by
    rw [hi, radialKappa_radialXi hα hL hκ]
  have hξ : 0 < data.clock (g x) := hy.symm ▸ hpos
  obtain ⟨hv, hv₁⟩ := data.slope_bounds _ hξ
  obtain ⟨_, hP, hp, _, _⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ data.unit_radius_pos hv hv₁ (hk.symm ▸ hx)
  change (shell).P (f (g x)) =
    radialKappa α (ε ^ 2 * ℓ) (data.clock (g x)) * clockSlope (data.clock (g x)) at hP
  change 0 < (shell).P (f (g x)) at hp
  rw [hf x hκ] at hP hp
  have hD : HasDerivAt f (-(2 * (shell).P x / ε)) (g x) := by
    rw [hP]
    exact hasDerivAt_radialOuterCoordinate (data.clock_deriv (g x))
  have hA := physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds
  have hAc : Continuous clockSlope :=
    (continuous_const.sub (continuous_const.mul (data.slope_smooth.continuous.pow 2))).div
      (continuous_const.sub (data.slope_smooth.continuous.pow 2)) (fun y ↦ (hA y).1.ne')
  have hIc : Continuous clockAt :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hAc.inv₀ fun y ↦ (hA y).2.1.ne').intervalIntegrable a b) 0
  have hlin : Continuous (fun u : ℝ ↦ 1 + ε * u) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hyc : ContinuousAt (fun u ↦ radialXi α (ε ^ 2 * ℓ) (1 + ε * u)) x :=
    (contDiffAt_radial_xi hα hL hκ).continuousAt.comp (f := fun u ↦ 1 + ε * u) hlin.continuousAt
  have hg : ContinuousAt g x := hIc.continuousAt.comp hyc
  refine ⟨hp, HasDerivAt.of_local_left_inverse hg hD ?_ ?_⟩
  · exact (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hp.ne') hε.ne'))
  · have hnear : ∀ᶠ u : ℝ in 𝓝 x, 0 < 1 + ε * u :=
      hlin.continuousAt (Ioi_mem_nhds hκ)
    exact hnear.mono fun u hu ↦ hf u hu

/-- Differentiate all three normalized ball-side coefficients in the shell
coordinate. The jets are kept fixed, so the derivative is on the coefficients. -/
theorem hasDerivAt_joined_ball_local_test {P r t : ℝ → ℝ}
    {x P' r' t' Pc ρc rc U D₀ F : ℝ}
    (hP : HasDerivAt P P' x) (hr : HasDerivAt r r' x) (ht : HasDerivAt t t' (r x)) :
    let a := ballRadialMultiplier ε Pc ρc rc
    HasDerivAt (fun y ↦ joinedBallLocalTest ε (P y) Pc ρc rc (r y) (t (r y)) U D₀ F)
      ((4 / ε ^ 2) * (P' * (a (r x) / ρc) + P x * (deriv a (r x) / ρc) * r') * U -
        (2 / ε ^ 2) * (t' / ρc) * r' * D₀ + (2 / ε) * (t' / ρc) * r' * F) x := by
  intro a
  have ha : HasDerivAt a (deriv a (r x)) (r x) :=
    ((contDiff_ballRadialMultiplier ε Pc ρc rc (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hrad := ((hP.const_mul 4).div_const (ε ^ 2)).mul
    ((ha.comp x hr).div_const ρc) |>.mul_const U
  have htime := (((ht.comp x hr).div_const ρc).const_mul (2 / ε ^ 2)).mul_const D₀
  have hval := (((ht.comp x hr).div_const ρc).const_mul (2 / ε)).mul_const F
  convert (hrad.sub htime).add hval using 1
  · funext y
    simp only [a, joinedBallLocalTest, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  · simp only [Function.comp_apply]
    ring

/-- Quantitative one-sided derivative bounds for the transported test,
expressed in terms of the principal coefficient and inverse clock budgets.
The coefficients of the three independent jets can be read off by using
the corresponding coordinate vectors. -/
theorem abs_deriv_joined_ball_local_test_le {P r t : ℝ → ℝ}
    {x P' r' t' Pc ρc rc U D₀ F M₀ M₁ T₁ : ℝ}
    (hε : 0 < ε) (hP : HasDerivAt P P' x) (hr : HasDerivAt r r' x)
    (ht : HasDerivAt t t' (r x))
    (ha : |ballRadialMultiplier ε Pc ρc rc (r x) / ρc| ≤ M₀)
    (haD : |deriv (ballRadialMultiplier ε Pc ρc rc) (r x) / ρc| ≤ M₁)
    (htD : |t' / ρc| ≤ T₁) :
    |deriv (fun y ↦ joinedBallLocalTest ε (P y) Pc ρc rc (r y) (t (r y)) U D₀ F) x| ≤
      (4 / ε ^ 2) * (|P'| * M₀ + |P x| * M₁ * |r'|) * |U| +
        (2 / ε ^ 2) * T₁ * |r'| * |D₀| + (2 / ε) * T₁ * |r'| * |F| := by
  rw [(hasDerivAt_joined_ball_local_test (ε := ε) (Pc := Pc) (ρc := ρc) (rc := rc)
    (U := U) (D₀ := D₀) (F := F) hP hr ht).deriv]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    apply add_le_add
    · simp only [abs_mul, abs_of_nonneg (show 0 ≤ 4 / ε ^ 2 by positivity)]
      gcongr
      exact (abs_add_le _ _).trans (by simp only [abs_mul]; gcongr)
    · simp only [abs_mul, abs_of_nonneg (show 0 ≤ 2 / ε ^ 2 by positivity)]
      gcongr
  · simp only [abs_mul, abs_of_nonneg (show 0 ≤ 2 / ε by positivity)]
    gcongr

/-- The shell-side derivative is entirely in the coefficient of the time
jet. This estimate keeps the normalization by the interface weight. -/
theorem deriv_joined_shell_local_test (x U D₀ F : ℝ) :
    deriv (fun y ↦ U + (shell).eta y * D₀ + ε * (shell).lam * F) x =
      ((shell).eps * (shell).lam / (shell).K) * D₀ := by
  exact (((((shell).hasDerivAt_eta x).mul_const D₀).const_add U).add_const
    (ε * (shell).lam * F)).deriv

/-- The radial, temporal, and scalar coefficients of the actual physical test
have matching traces when written using the inverse shell clock. -/
theorem PhysicalJoinedCollarData.joined_local_test_shell_trace
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (z γ₀ : ℝ → ℝ) (hz : 0 ≤ z (clockAt R)) (U D₀ F : ℝ) :
    let rc := clockAt R
    let ρc := radialWeightRho z rc
    let t := radialWeight ((shell).lam * ε ^ 2 / 2) rc z γ₀
    let r := physicalJoinedClockOfShell ε ℓ α v (shell).xc
    joinedBallLocalTest ε ((shell).P (shell).xc) ((shell).P (shell).xc) ρc rc r (t r) U D₀ F =
      U + (shell).eta (shell).xc * D₀ + ε * (shell).lam * F := by
  intro rc ρc t r
  have hr : r = rc := physical_joined_clock_of_shell_interface hε.1.ne'
  rw [hr]
  exact data.joined_ball_local_test_interface hε hℓ hα hα₁ z γ₀ hz U D₀ F

/-- The joined physical coefficients are Lipschitz across the seam on any
collar where the one-sided derivative budgets hold. -/
theorem PhysicalJoinedCollarData.lipschitzOnWith_joined_local_test
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {a b : ℝ} (ha : a ≤ (shell).xc) (hb : (shell).xc ≤ b)
    (z γ₀ : ℝ → ℝ) (hz : 0 ≤ z (clockAt R)) (U D₀ F : ℝ) {L : NNReal} :
    let rc := clockAt R
    let ρc := radialWeightRho z rc
    let t := radialWeight ((shell).lam * ε ^ 2 / 2) rc z γ₀
    let r := physicalJoinedClockOfShell ε ℓ α v
    let left := fun x ↦ U + (shell).eta x * D₀ + ε * (shell).lam * F
    let right := fun x ↦ joinedBallLocalTest ε ((shell).P x) ((shell).P (shell).xc) ρc rc
      (r x) (t (r x)) U D₀ F
    (∀ x ∈ Icc (shell).xc b, DifferentiableAt ℝ right x ∧ ‖deriv right x‖₊ ≤ L) →
    ‖((shell).eps * (shell).lam / (shell).K) * D₀‖₊ ≤ L →
    LipschitzOnWith L (fun x ↦ if x ≤ (shell).xc then left x else right x) (Icc a b) := by
  intro rc ρc t r left right hright hleft
  have hL : LipschitzOnWith L left (Icc a (shell).xc) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
    · intro x _
      exact (((((shell).hasDerivAt_eta x).mul_const D₀).const_add U).add_const
        (ε * (shell).lam * F)).differentiableAt
    · intro x _
      change ‖deriv (fun y ↦ U + (shell).eta y * D₀ + ε * (shell).lam * F) x‖₊ ≤ L
      rw [deriv_joined_shell_local_test]
      exact hleft
  have hR : LipschitzOnWith L right (Icc (shell).xc b) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hright x hx).1) (fun x hx ↦ (hright x hx).2)
  exact lipschitzOnWith_joined_seam ha hb hL hR
    (data.joined_local_test_shell_trace hε hℓ hα hα₁ z γ₀ hz U D₀ F).symm

/-- Integration against a radial derivative in the actual joined test. The
seam traces cancel for each of the three coefficients in the test. -/
theorem PhysicalJoinedCollarData.integral_mul_deriv_joined_local_test
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {a b : ℝ} (ha : a ≤ (shell).xc) (hb : (shell).xc ≤ b)
    (z γ₀ : ℝ → ℝ) (hz : 0 ≤ z (clockAt R)) (U D₀ F : ℝ)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hgD : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hgI : IntervalIntegrable g' volume a b) :
    let rc := clockAt R
    let ρc := radialWeightRho z rc
    let t := radialWeight ((shell).lam * ε ^ 2 / 2) rc z γ₀
    let r := physicalJoinedClockOfShell ε ℓ α v
    let left := fun x ↦ U + (shell).eta x * D₀ + ε * (shell).lam * F
    let right := fun x ↦ joinedBallLocalTest ε ((shell).P x) ((shell).P (shell).xc) ρc rc
      (r x) (t (r x)) U D₀ F
    ContinuousOn right (Icc (shell).xc b) →
    (∀ x ∈ Ioo (shell).xc b, DifferentiableAt ℝ right x) →
    IntervalIntegrable (deriv right) volume (shell).xc b →
    (∫ x in a..(shell).xc, left x * g' x) +
      (∫ x in (shell).xc..b, right x * g' x) =
        right b * g b - left a * g a -
          ((∫ x in a..(shell).xc, (((shell).eps * (shell).lam / (shell).K) * D₀) * g x) +
            (∫ x in (shell).xc..b, deriv right x * g x)) := by
  intro rc ρc t r left right hr hrD hrI
  have hD (x : ℝ) : HasDerivAt left (((shell).eps * (shell).lam / (shell).K) * D₀) x :=
    (((((shell).hasDerivAt_eta x).mul_const D₀).const_add U).add_const (ε * (shell).lam * F))
  have hcont : Continuous left := continuous_iff_continuousAt.mpr fun x ↦ (hD x).continuousAt
  exact integral_mul_deriv_across_seam ha hb hg hgD hgI hcont.continuousOn hr
    (fun x _ ↦ hD x) (fun x hx ↦ (hrD x hx).hasDerivAt) (intervalIntegrable_const) hrI
    (data.joined_local_test_shell_trace hε hℓ hα hα₁ z γ₀ hz U D₀ F).symm

/-- On the physical collar, the shell derivative of the normalized test
uses the reciprocal of the actual radial Jacobian. The norm of the derivative
is controlled by the normalized ball weight and clock derivative budgets. -/
theorem PhysicalJoinedCollarData.abs_deriv_joined_local_ball_branch_le
    (data : PhysicalJoinedCollarData ε ℓ α v) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hα : 0 < α) (hα₁ : α < 1) {x : ℝ}
    (hx : 1 / 2 ≤ 1 + ε * x) (hpos : 0 < radialXi α (ε ^ 2 * ℓ) (1 + ε * x))
    {t : ℝ → ℝ} {t' ρc rc U D₀ F M₀ M₁ T₁ : ℝ}
    (hP : DifferentiableAt ℝ (shell).P x)
    (ht : HasDerivAt t t' (physicalJoinedClockOfShell ε ℓ α v x)) :
    let r := physicalJoinedClockOfShell ε ℓ α v
    let a := ballRadialMultiplier ε ((shell).P (shell).xc) ρc rc
    |a (r x) / ρc| ≤ M₀ →
    |deriv a (r x) / ρc| ≤ M₁ →
    |t' / ρc| ≤ T₁ →
    |deriv (fun y ↦ joinedBallLocalTest ε ((shell).P y) ((shell).P (shell).xc)
      ρc rc (r y) (t (r y)) U D₀ F) x| ≤
      (4 / ε ^ 2) * (|deriv (shell).P x| * M₀ + ε * M₁ / 2) * |U| +
        (2 / ε ^ 2) * T₁ * (ε / (2 * (shell).P x)) * |D₀| +
        (2 / ε) * T₁ * (ε / (2 * (shell).P x)) * |F| := by
  intro r a ha haD htD
  obtain ⟨hp, hr⟩ := data.hasDerivAt_physicalJoinedClockOfShell hε hℓ hα hα₁ hx hpos
  have hjac : |(-(2 * (shell).P x / ε))⁻¹| = ε / (2 * (shell).P x) := by
    rw [abs_inv, abs_neg, abs_of_pos (div_pos (mul_pos two_pos hp) hε), inv_div]
  refine (abs_deriv_joined_ball_local_test_le hε hP.hasDerivAt hr ht ha haD htD).trans_eq ?_
  rw [hjac, abs_of_pos hp]
  field_simp [hp.ne']


/-- The radial commutator term for a coefficient glued at the collar seam,
paired with a small tensor coefficient times another first derivative. -/
theorem exists_abs_integral_joined_seam_radial_commutator_le
    (k : AcousticAverageProfile) : ∃ C > (0 : ℝ),
    ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ}, 0 < τ → 0 < η →
    ∀ {a s b : ℝ}, a ≤ s → s ≤ b →
    ∀ {L : NNReal} {l r : ℝ → ℝ},
    LipschitzOnWith L l (Icc a s) → LipschitzOnWith L r (Icc s b) → l s = r s →
    ∀ {f fx g e : AcousticCylinder p → ℝ}, Continuous f → Continuous fx →
    MemLp f 2 (acousticCylinderMeasure p) → MemLp g 2 (acousticCylinderMeasure p) →
    AEStronglyMeasurable e (acousticCylinderMeasure p) → IsAcousticRadialDerivative f fx →
    ∀ {ε B loss P N : ℝ}, 0 < ε → 0 ≤ P → (L : ℝ) ≤ P * ε ^ (-loss) →
    (∀ z, |e z| ≤ ε ^ B) →
    lpNorm f 2 (acousticCylinderMeasure p) ≤ N → lpNorm g 2 (acousticCylinderMeasure p) ≤ N →
    let m : AcousticCylinder p → ℝ := fun z ↦
      if max a (min z.1 b) ≤ s then l (max a (min z.1 b)) else r (max a (min z.1 b))
    |∫ z, (e z * g z) * acousticAverageCommutator k v w τ η m fx z
        ∂acousticCylinderMeasure p| ≤ (C * P) * ε ^ (B - loss) * N ^ 2 := by
  obtain ⟨C, hC, hpair⟩ := exists_abs_integral_acoustic_local_commutator_le k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη a s b has hsb L l r hl hr hseam f fx g e hf hfx hmf hmg he hfD
    ε B loss P N hε hP hbudget heB hfN hgN m
  obtain ⟨hm, hmM, hmLip⟩ := joined_seam_acoustic_lipschitz (p := p) has hsb v w hl hr hseam
  let μ := acousticCylinderMeasure p
  have hdom : MemLp (ε ^ B • fun z ↦ |g z|) 2 μ :=
    hmg.norm.const_smul (ε ^ B)
  have hdom' (z : AcousticCylinder p) : ‖e z * g z‖ ≤ (ε ^ B • fun z ↦ |g z|) z := by
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (heB z) (abs_nonneg (g z))
  have hprod : MemLp (e * g) 2 μ :=
    hdom.mono' (he.mul hmg.aestronglyMeasurable) (Eventually.of_forall hdom')
  have hnorm : lpNorm (e * g) 2 μ ≤ ε ^ B * N := by
    refine (lpNorm_mono_real hdom hdom').trans ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hε.le _)]
    have hn : lpNorm (fun z ↦ |g z|) 2 μ = lpNorm g 2 μ := by
      simpa only [Real.norm_eq_abs] using (lpNorm_norm hmg.aestronglyMeasurable 2)
    rw [hn]
    exact mul_le_mul_of_nonneg_left hgN (Real.rpow_nonneg hε.le _)
  exact hpair v w hτ hη hm hmM hf hfx hmf hprod hfD hmLip hε hP
    (by simpa only [NNReal.coe_zero, mul_zero, add_zero] using hbudget) hfN hnorm

end NLW
