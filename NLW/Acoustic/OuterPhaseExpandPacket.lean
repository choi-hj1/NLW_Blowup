module

public import NLW.Acoustic.OuterPhaseExpandTerm
public import NLW.Acoustic.OuterPhaseExpandReal
public import NLW.Acoustic.OuterPhaseSizes
public import NLW.Angular.InwardRadialTaper
public import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The waves of an inward packet with their cutoffs

Proposition 3.9 and the proof of Theorem 2 (Section 6.4). In a packet chart the leading primitive is
the sum over the incident waves of the potential of the wave, multiplied by the radial and the
spatial cutoffs. The phase is affine in `a`, `κ` and in the position. The derivative of the phase in
`a` is the temporal frequency `nᵢ`, the one in `κ` is `-λᵢ`, and the one on the sphere is the wave
vector `ηᵢ`, all divided by `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {J ε K : ℝ} {c : UnitSphere}

/-- The potential of the wave `i` with the radial cutoff at `K` and the cutoff `χ` in the position, as
a function of `κ`, of the position `J y` and of the phase. -/
@[expose] def outerPhaseExpandPacket (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (K : ℝ) (χ : Space → ℝ) (c : UnitSphere)
    (i : AngularIndex N) (x : ℝ × Space × ℝ) : ℝ :=
  inwardRadialCutoff (x.1 / K) * χ x.2.1 *
    outerPhaseExpandPotential N Λ lam i (x.1, frameProjection c x.2.1, x.2.2)

/-- The linear part of the phase `mᵢ · (a Ω / ε + M y / ε) - sᵢ (κ - 1) / ε` in the chart with the
center `c`. -/
@[expose] def outerPhaseExpandLinear (N Λ : ℕ) (J ε : ℝ) (c : UnitSphere) (i : AngularIndex N) :
    Profile →L[ℝ] ℝ :=
  (angularTemporal N i / ε) • ContinuousLinearMap.fst ℝ ℝ (ℝ × Space) -
    (angularRadial N Λ i / ε) • (ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)) +
    ((Λ : ℝ) / ε * J) • (((angularVector N i).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (angularVector N i).2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((frameProjectionCLM c).comp
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))))

/-- The constant part of the phase. -/
@[expose] def outerPhaseExpandConstant (N Λ : ℕ) (ε : ℝ) (θ : Angles) (i : AngularIndex N) : ℝ :=
  angularPhase (angularLabel N i) (angularOffset N i) θ + angularRadial N Λ i / ε

theorem outerPhaseExpandLinear_apply (q : Profile) : outerPhaseExpandLinear N Λ J ε c i q =
    angularTemporal N i / ε * q.1 - angularRadial N Λ i / ε * q.2.1 +
      (Λ : ℝ) / ε * J * ((angularVector N i).1 * (frameProjection c q.2.2).1 +
        (angularVector N i).2 * (frameProjection c q.2.2).2) := rfl

/-- The phase of a wave on the orbit of the clock in a packet chart. -/
theorem outerPhaseExpandLinear_add_constant (hN : 1 ≤ N) (θ : Angles) (q : Profile) :
    outerPhaseExpandLinear N Λ J ε c i q + outerPhaseExpandConstant N Λ ε θ i =
      angularPhase (angularLabel N i) (angularOffset N i)
        (q.1 • (ε⁻¹ • angularTime N) + θ + ((Λ : ℝ) / (10 * N) / ε) • frameProjection c (J • q.2.2)) -
          angularRadial N Λ i * ((q.2.1 - 1) / ε) := by
  have hproj : frameProjection c (J • q.2.2) = J • frameProjection c q.2.2 := by
    rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]
  have hN₀ : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [outerPhaseExpandLinear_apply, outerPhaseExpandConstant, hproj]
  simp only [angularPhase, angularTemporal, angularVector, angularTime, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

section Sizes

theorem abs_angularVector_le (hN : 1 ≤ N) (i : AngularIndex N) (x : ℝ × ℝ) :
    |(angularVector N i).1 * x.1 + (angularVector N i).2 * x.2| ≤ 9 * ‖x‖ := by
  obtain ⟨-, -, h₂⟩ := angular_vector_bounds hN i
  rw [planarNormSq] at h₂
  have key {z w : ℝ} (h : z ^ 2 + w ^ 2 ≤ 20) : |z| ≤ 9 / 2 :=
    abs_le_of_sq_le_sq (by nlinarith only [h, sq_nonneg w]) (by norm_num)
  have h₃ := key h₂
  have h₄ : |(angularVector N i).2| ≤ 9 / 2 := key (by linarith only [h₂] :
    (angularVector N i).2 ^ 2 + (angularVector N i).1 ^ 2 ≤ 20)
  have h₅ : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h₆ : |x.2| ≤ ‖x‖ := norm_snd_le x
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ 9 / 2 * ‖x‖ + 9 / 2 * ‖x‖ := by gcongr
    _ = _ := by ring

/-- The scaled linear part of the phase in the directions `(t, r, J⁻¹ v)`. -/
theorem outerPhaseExpandLinear_scaled (hε : ε ≠ 0) (hJ : J ≠ 0) (t r : ℝ) (v : Space) :
    ε * outerPhaseExpandLinear N Λ J ε c i (t, r, J⁻¹ • v) =
      angularTemporal N i * t - angularRadial N Λ i * r +
        (Λ : ℝ) * ((angularVector N i).1 * (frameProjection c v).1 +
          (angularVector N i).2 * (frameProjection c v).2) := by
  have hproj : frameProjection c (J⁻¹ • v) = J⁻¹ • frameProjection c v := by
    rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]
  rw [outerPhaseExpandLinear_apply]
  simp only [hproj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

private theorem norm_projection_le (c : UnitSphere) (v : Space) : ‖frameProjection c v‖ ≤ ‖v‖ := by
  have h := (frameProjectionCLM c).le_opNorm v
  rw [frameProjectionCLM_apply] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg v) (norm_frameProjectionCLM_le_one c))

/-- The size of the scaled linear part of the phase. -/
theorem abs_outerPhaseExpandLinear_scaled_le (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hε : ε ≠ 0) (hJ : J ≠ 0)
    (t r : ℝ) (v : Space) : |ε * outerPhaseExpandLinear N Λ J ε c i (t, r, J⁻¹ • v)| ≤
      9 * (Λ : ℝ) ^ 2 * (|t| + |r| + ‖v‖) := by
  rw [outerPhaseExpandLinear_scaled hε hJ]
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ2 : (Λ : ℝ) ≤ (Λ : ℝ) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by positivity) hΛR
  have hΛ21 : (1 : ℝ) ≤ (Λ : ℝ) ^ 2 := one_le_pow₀ hΛR
  obtain ⟨h₁, h₂⟩ := angular_temporal_bounds hN i
  obtain ⟨h₃, h₄⟩ := angular_radial_bounds hN (Λ : ℝ) i
  have hs : 0 ≤ angularRadial N Λ i := (by positivity : (0 : ℝ) ≤ (Λ : ℝ) ^ 2 / 32).trans h₃
  have h₅ := (abs_angularVector_le hN i (frameProjection c v)).trans
    (mul_le_mul_of_nonneg_left (norm_projection_le c v) (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans h₁), abs_of_nonneg hs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Λ : ℝ))]
  calc _ ≤ 9 * (Λ : ℝ) ^ 2 * |t| + 9 * (Λ : ℝ) ^ 2 * |r| + (Λ : ℝ) ^ 2 * (9 * ‖v‖) := by
        gcongr
        · linarith only [h₂, hΛ21]
        · linarith only [h₄, hΛ21]
    _ = _ := by ring

end Sizes

/-- The size of an incident wave and of its derivative in the phase, before the crossing and for all
`κ` on the slab. -/
theorem abs_incidentWave_le (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {κ : ℝ}
    {y : ℝ × ℝ} (h : |outerPhaseExpandShift N Λ lam i κ y| ≤ 1 / 4) (z : ℝ) :
    HasDerivAt (fun z ↦ incidentWave N Λ lam i (κ, y, z))
        (deriv (fun z ↦ incidentWave N Λ lam i (κ, y, z)) z) z ∧
      max |incidentWave N Λ lam i (κ, y, z)| |deriv (fun z ↦ incidentWave N Λ lam i (κ, y, z)) z| ≤
        327680 / ((Λ : ℝ) ^ 2 * N) * Real.exp (-angularDamping N Λ i * (κ - 1)) := by
  have hden : (0 : ℝ) < (Λ : ℝ) ^ 2 * N :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hΛ) 2) (Nat.cast_pos.mpr hN)
  set A := outerPhaseExpandAmplitude N Λ lam i κ y with hA
  set E := Real.exp (-angularDamping N Λ i * (κ - 1)) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hA₁ : |A| ≤ 245760 / ((Λ : ℝ) ^ 2 * N) := by
    have h₁ := hr (y - (κ - 1) • incidentVelocity N Λ i)
    rw [hA, outerPhaseExpandAmplitude, incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg h₁.1]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h₁.2) hden.le
  have hd := ((hasDerivAt_burg_inverse_angle (h.trans_lt (by norm_num)) z).cos.const_mul A).mul_const E
  have hfun : (fun z ↦ incidentWave N Λ lam i (κ, y, z)) = fun z ↦
      A * Real.cos (burgInverse (outerPhaseExpandShift N Λ lam i κ y, z)) * E := rfl
  have hder := abs_deriv_cos_burg_inverse_angle_le h z
  have hd' := (hasDerivAt_burg_inverse_angle (h.trans_lt (by norm_num)) z).cos
  rw [hd'.deriv] at hder
  rw [hfun]
  refine ⟨by rw [hd.deriv]; exact hd, max_le ?_ ?_⟩
  · have hval : incidentWave N Λ lam i (κ, y, z) =
        A * Real.cos (burgInverse (outerPhaseExpandShift N Λ lam i κ y, z)) * E := congrFun hfun z
    rw [hval, abs_mul, abs_mul, abs_of_pos hE₀]
    calc _ ≤ 245760 / ((Λ : ℝ) ^ 2 * N) * 1 * E := by
          gcongr
          exact Real.abs_cos_le_one _
      _ ≤ _ := by
        rw [mul_one]
        gcongr
        norm_num
  · rw [hd.deriv, abs_mul, abs_mul, abs_of_pos hE₀]
    calc _ ≤ 245760 / ((Λ : ℝ) ^ 2 * N) * (4 / 3) * E := by gcongr
      _ = _ := by ring

end NLW
