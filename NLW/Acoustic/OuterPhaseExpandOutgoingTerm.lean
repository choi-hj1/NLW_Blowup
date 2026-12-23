module

public import NLW.Acoustic.OuterPhaseExpandCurved
public import NLW.Acoustic.OuterPhaseExpandPacket
public import NLW.Acoustic.OuterPhaseExpandOutgoing
public import NLW.Acoustic.OuterPhaseExpandOutgoingSize
import all NLW.Angular.OutgoingTrace
import NLW.Angular.OutgoingRootBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing waves as terms of the leading primitive

Section 4.1, (4.6) and the proof of Theorem 2 (Section 6.4). In a chart the leading outgoing
primitive is the sum of the primitives of the outgoing incident waves at the phases `mᵢ · Θ + φᵢ -
ε⁻¹ ∫₁^κ λᵢ`. For `-1/2 ≤ κ ≤ 1` the terms satisfy the bounds `OuterPhaseTermBound` with a constant
independent of `ε`, `J` and of the point, and their waves have the sizes `OuterPhaseWaveSize` with a
numerical constant and `δ = 1`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {J ε κ : ℝ} {c n : UnitSphere}

/-- The primitive of the outgoing wave `i` as a function of `κ`, of the position `J y` and of the phase. -/
@[expose] def outerPhaseExpandOut (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (c : UnitSphere) (i : AngularIndex N)
    (x : ℝ × Space × ℝ) : ℝ :=
  outgoingAngularPrimitive N Λ lam i (x.1, frameProjection c x.2.1, x.2.2)

/-- The difference of the outgoing phase and of the inward one, as a function of the height. -/
@[expose] def outerPhaseExpandBend (N Λ : ℕ) (ε : ℝ) (i : AngularIndex N) (κ : ℝ) : ℝ :=
  (angularRadial N Λ i * (κ - 1) - ∫ t in (1 : ℝ)..κ, outgoingAngularRoot N Λ i t) / ε

/-- The outgoing phase of the wave `i` on the orbit of the clock in the chart with the center `c`. -/
@[expose] def outerPhaseExpandOutPhase (N Λ : ℕ) (J ε : ℝ) (c : UnitSphere) (θ : Angles)
    (i : AngularIndex N) (q : Profile) : ℝ :=
  outerPhaseExpandLinear N Λ J ε c i q +
    (outerPhaseExpandConstant N Λ ε θ i + outerPhaseExpandBend N Λ ε i q.2.1)

/-- The outgoing phase is that of the outgoing profile. -/
theorem outerPhaseExpandOutPhase_eq (hN : 1 ≤ N) (θ : Angles) (q : Profile) :
    outerPhaseExpandOutPhase N Λ J ε c θ i q = outgoingAngularPhase N Λ ε i q.2.1
      (q.1 • (ε⁻¹ • angularTime N) + θ + ((Λ : ℝ) / (10 * N) / ε) • frameProjection c (J • q.2.2)) := by
  rw [outerPhaseExpandOutPhase, ← add_assoc, outerPhaseExpandLinear_add_constant hN, outgoingAngularPhase,
    outerPhaseExpandBend]
  ring

/-- The derivatives of the bend for `κ ≤ 1`: the first one is `(sᵢ - μᵢ) / ε` and the second one is
`-μᵢ' / ε`, where `μᵢ' = μᵢ² / (nᵢ - 2 (κ - 1) μᵢ)`. -/
private theorem bend_deriv (hN : 1 ≤ N) (hκ : κ ≤ 1) :
    ContDiffAt ℝ 2 (outerPhaseExpandBend N Λ ε i) κ ∧
      deriv (outerPhaseExpandBend N Λ ε i) κ = (angularRadial N Λ i - outgoingAngularRoot N Λ i κ) / ε ∧
        deriv (deriv (outerPhaseExpandBend N Λ ε i)) κ = -(outgoingAngularRoot N Λ i κ ^ 2 /
          (angularTemporal N i - 2 * (κ - 1) * outgoingAngularRoot N Λ i κ)) / ε := by
  have hn : angularTemporal N i ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
  have hD : 0 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ := by
    refine zero_lt_one.trans_le (one_le_outgoing_discriminant ?_ hκ)
    unfold planarNormSq
    positivity
  have hd (s : ℝ) : HasDerivAt (outerPhaseExpandBend N Λ ε i)
      ((angularRadial N Λ i - outgoingAngularRoot N Λ i s) / ε) s := by
    have h₁ : HasDerivAt (fun s ↦ ∫ t in (1 : ℝ)..s, outgoingAngularRoot N Λ i t)
        (outgoingAngularRoot N Λ i s) s :=
      ((continuous_outgoing_root _ _).integral_hasStrictDerivAt 1 s).hasDerivAt
    refine ((((hasDerivAt_id' s).sub_const 1).const_mul (angularRadial N Λ i)).sub h₁).div_const
      ε |>.congr_deriv ?_
    rw [mul_one]
  have he : deriv (outerPhaseExpandBend N Λ ε i) =
      fun s ↦ (angularRadial N Λ i - outgoingAngularRoot N Λ i s) / ε := funext fun s ↦ (hd s).deriv
  have hint : ContDiffAt ℝ ∞ (fun u ↦ ∫ t in (1 : ℝ)..u, outgoingAngularRoot N Λ i t) κ :=
    contDiffAt_outgoing_root_integral hn hD
  refine ⟨?_, (hd κ).deriv, ?_⟩
  · exact (((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).sub
      hint).div_const ε).of_le (by simp)
  · rw [he]
    exact (((hasDerivAt_outgoing_root hn hD).const_sub (angularRadial N Λ i)).div_const ε).deriv

/-- The size of the outgoing root and of its derivative for `κ ≤ 1`. -/
private theorem root_le (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hκ : κ ≤ 1) :
    0 < outgoingAngularRoot N Λ i κ ∧ outgoingAngularRoot N Λ i κ ≤ 5 * (Λ : ℝ) ^ 2 ∧
      |outgoingAngularRoot N Λ i κ ^ 2 /
        (angularTemporal N i - 2 * (κ - 1) * outgoingAngularRoot N Λ i κ)| ≤ 25 * (Λ : ℝ) ^ 4 := by
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hn := (angular_temporal_bounds hN i).1
  obtain ⟨hs₁, hs₂⟩ := angular_radial_bounds hN (Λ : ℝ) i
  have hs₀ : 0 < angularRadial N Λ i := (by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32).trans_le hs₁
  have hz : 1 ≤ outerPhaseExpandRoot N Λ i κ := by
    refine Real.one_le_sqrt.mpr (one_le_outgoing_discriminant ?_ hκ)
    unfold planarNormSq
    positivity
  have hroot : outgoingAngularRoot N Λ i κ = 2 * angularRadial N Λ i / (1 + outerPhaseExpandRoot N Λ i κ) :=
    outgoingAngularRoot_eq_outerPhaseExpandRoot i κ
  have h₁ : 0 < outgoingAngularRoot N Λ i κ := by
    rw [hroot]
    positivity
  have h₂ : outgoingAngularRoot N Λ i κ ≤ 5 * (Λ : ℝ) ^ 2 := by
    refine le_trans ?_ hs₂
    rw [hroot, div_le_iff₀ (by linarith only [hz])]
    have := mul_le_mul_of_nonneg_left hz hs₀.le
    linarith only [this]
  refine ⟨h₁, h₂, ?_⟩
  have h₃ : 1 ≤ angularTemporal N i - 2 * (κ - 1) * outgoingAngularRoot N Λ i κ := by
    have := mul_nonneg (by linarith only [hκ] : 0 ≤ 2 * (1 - κ)) h₁.le
    linarith only [this, hn]
  rw [abs_of_nonneg (by positivity)]
  refine (div_le_self (sq_nonneg _) h₃).trans ?_
  calc _ ≤ (5 * (Λ : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h₁.le h₂ 2
    _ = _ := by ring

/-- The derivatives of the outgoing phase, scaled by `ε`, for `κ ≤ 1`. -/
theorem outerPhaseExpandOutPhase_deriv (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hε : ε ≠ 0) (hJ : J ≠ 0) (hκ : κ ≤ 1)
    (θ : Angles) (y : Space) :
    ContDiffAt ℝ 2 (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y) ∧
      (∀ (t r : ℝ) (v : Space), ε * fderiv ℝ (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y)
        (t, r, J⁻¹ • v) = angularTemporal N i * t - outgoingAngularRoot N Λ i κ * r +
          (Λ : ℝ) * ((angularVector N i).1 * (frameProjection c v).1 +
            (angularVector N i).2 * (frameProjection c v).2)) ∧
      ∀ (t r t' r' : ℝ) (v v' : Space), |ε * outerPhaseSecond (outerPhaseExpandOutPhase N Λ J ε c θ i)
        (0, κ, y) (t, r, J⁻¹ • v) (t', r', J⁻¹ • v')| ≤ 25 * (Λ : ℝ) ^ 4 * (|r| * |r'|) := by
  obtain ⟨hb, hb₁, hb₂⟩ := bend_deriv (Λ := Λ) (ε := ε) (i := i) hN hκ
  let ψ : ℝ → ℝ := fun s ↦ outerPhaseExpandConstant N Λ ε θ i + outerPhaseExpandBend N Λ ε i s
  have hψ : ContDiffAt ℝ 2 ψ κ := contDiffAt_const.add hb
  have hψ₁ : deriv ψ = deriv (outerPhaseExpandBend N Λ ε i) := funext fun s ↦ deriv_const_add _
  obtain ⟨h₁, h₂, h₃⟩ := outerPhaseExpand_curved_deriv (L := outerPhaseExpandLinear N Λ J ε c i)
    (p := (0, κ, y)) (ψ := ψ) hψ
  refine ⟨h₁, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · change ε * fderiv ℝ (fun q ↦ outerPhaseExpandLinear N Λ J ε c i q + ψ q.2.1) (0, κ, y) _ = _
    rw [h₂, hψ₁]
    change ε * (_ + deriv (outerPhaseExpandBend N Λ ε i) κ * r) = _
    rw [mul_add, outerPhaseExpandLinear_scaled hε hJ, hb₁]
    field_simp
    ring
  · change |ε * outerPhaseSecond (fun q ↦ outerPhaseExpandLinear N Λ J ε c i q + ψ q.2.1) (0, κ, y)
      _ _| ≤ _
    rw [h₃, hψ₁]
    change |ε * (deriv (deriv (outerPhaseExpandBend N Λ ε i)) κ * r * r')| ≤ _
    rw [hb₂]
    have h₄ : ε * (-(outgoingAngularRoot N Λ i κ ^ 2 / (angularTemporal N i -
        2 * (κ - 1) * outgoingAngularRoot N Λ i κ)) / ε * r * r') =
          -(outgoingAngularRoot N Λ i κ ^ 2 / (angularTemporal N i -
            2 * (κ - 1) * outgoingAngularRoot N Λ i κ)) * (r * r') := by
      field_simp
    rw [h₄, abs_mul, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_right (root_le hN hΛ hκ).2.2 (by positivity)

private theorem norm_projection_le (c : UnitSphere) (v : Space) : ‖frameProjection c v‖ ≤ ‖v‖ := by
  have h := (frameProjectionCLM c).le_opNorm v
  rw [frameProjectionCLM_apply] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg v) (norm_frameProjectionCLM_le_one c))

/-- The terms of the outgoing waves satisfy `OuterPhaseTermBound` for `-1/2 ≤ κ ≤ 1`, with a constant which
depends on `N`, `Λ` and the bounds `B` of the derivatives of the envelope. The envelope is smooth with values
in `[0, 1]`, `J ≥ 1` and `ε ≠ 0`. -/
theorem exists_outerPhaseExpandOut_termBound (hN : 2457600 ≤ N) (hΛ : 1 ≤ Λ) (B : ℕ → ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ j x, ‖iteratedFDeriv ℝ j lam x‖ ≤ B j) → ∀ {J ε : ℝ}, 1 ≤ J → ε ≠ 0 →
        ∀ (c : UnitSphere) (θ : Angles) (i : AngularIndex N), ∀ κ ∈ Icc (-(1 / 2) : ℝ) 1, ∀ y : Space,
          OuterPhaseTermBound J ε K (outerPhaseExpandTerm J (outerPhaseExpandOut N Λ lam c i))
            (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y) := by
  obtain ⟨δ, hδ, K₁, hK₁, h⟩ := exists_outerPhaseExpandOutgoing_two hN hΛ B
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine ⟨max (K₁ * 4) (25 * (Λ : ℝ) ^ 4), le_max_of_le_left (by positivity), ?_⟩
  intro lam hlam hr hB J ε hJ hε c θ i κ hκ y
  have hJ₀ : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  obtain ⟨p₀, p₁, p₂⟩ := outerPhaseExpandOutPhase_deriv (c := c) (i := i) hN₁ hΛ hε hJ₀ hκ.2 θ y
  let P := ℝ × Space × ℝ
  let L : P →L[ℝ] ℝ × (ℝ × ℝ) × ℝ := (ContinuousLinearMap.fst ℝ ℝ (Space × ℝ)).prod
    (((frameProjectionCLM c).comp ((ContinuousLinearMap.fst ℝ Space ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).prod
        ((ContinuousLinearMap.snd ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have hL (w : P) : ‖L w‖ ≤ ‖w‖ := by
    change ‖(w.1, frameProjectionCLM c w.2.1, w.2.2)‖ ≤ _
    refine max_le (norm_fst_le w) (max_le ?_ ((norm_snd_le w.2).trans (norm_snd_le w)))
    exact (norm_projection_le c _).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  have hprof : OuterPhaseExpandTwo (K₁ * 4) (outerPhaseExpandOut N Λ lam c i)
      (κ, J • y, outerPhaseExpandOutPhase N Λ J ε c θ i (0, κ, y)) := by
    have h₁ := (h lam hlam hr hB i κ ⟨by linarith only [hκ.1], hκ.2.trans (by linarith only [hδ])⟩
      (frameProjection c (J • y)) (outerPhaseExpandOutPhase N Λ J ε c θ i (0, κ, y))).2
    have h₂ := OuterPhaseExpandTwo.comp (G := outgoingAngularPrimitive N Λ lam i) (F := fun q ↦ L q + 0)
      (p := (κ, J • y, outerPhaseExpandOutPhase N Λ J ε c θ i (0, κ, y))) (c := K₁)
      (by rw [add_zero]; exact h₁) (OuterPhaseExpandTwo.affine zero_le_one
        (fun v ↦ (hL v).trans_eq (one_mul _).symm) 0 _)
    refine (h₂.congr (Filter.Eventually.of_forall fun q ↦ ?_)).mono (by linarith only [hK₁])
    exact congrArg (outgoingAngularPrimitive N Λ lam i) (add_zero (L q)).symm
  have hΛ4 : (1 : ℝ) ≤ (Λ : ℝ) ^ 4 := one_le_pow₀ hΛR
  have hΛ2 : (Λ : ℝ) ^ 2 ≤ (Λ : ℝ) ^ 4 := pow_le_pow_right₀ hΛR (by norm_num)
  have hΛ1 : (Λ : ℝ) ≤ (Λ : ℝ) ^ 4 := by simpa using pow_le_pow_right₀ hΛR (by norm_num : 1 ≤ 4)
  refine outerPhaseTermBound_of_phase hJ hprof p₀ (fun t r v ↦ ?_) (fun t r t' r' v v' ↦ ?_)
  · rw [p₁]
    obtain ⟨h₁, h₂⟩ := angular_temporal_bounds hN₁ i
    obtain ⟨h₃, h₄, -⟩ := root_le (i := i) hN₁ hΛ hκ.2
    have h₅ := (abs_angularVector_le hN₁ i (frameProjection c v)).trans
      (mul_le_mul_of_nonneg_left (norm_projection_le c v) (by norm_num))
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans h₁), abs_of_pos h₃,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Λ : ℝ))]
    calc _ ≤ 25 * (Λ : ℝ) ^ 4 * |t| + 25 * (Λ : ℝ) ^ 4 * |r| + (Λ : ℝ) ^ 4 * (9 * ‖v‖) := by
          gcongr
          · linarith only [h₂, hΛ4]
          · linarith only [h₄, hΛ2, hΛ4]
      _ ≤ _ := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (Λ : ℝ) ^ 4) (norm_nonneg v)
        linarith only [this]
  · refine (p₂ t r t' r' v v').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (by linarith only [abs_nonneg t, norm_nonneg v])
      (by linarith only [abs_nonneg t', norm_nonneg v']) (abs_nonneg _) (by positivity)

/-- The sizes of the outgoing waves for `-1/2 ≤ κ ≤ 1`, with the numerical constant `491520³`, `M =
N` and `δ = 1`. The amplitude factor `ςᵢ^(-1/2)` of (4.6) pays for the smaller radial frequency `2
λᵢ(1) / (1 + ςᵢ)` up to `√Λ`, as in (2.9). The envelope is smooth with values in `[0, 1]`. -/
theorem outerPhaseExpandOut_waveSize (hN : 2457600 ≤ N) (hΛ : 1 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (hJ : J ≠ 0) (hε : ε ≠ 0) (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1)
    (θ : Angles) (y : Space) :
    OuterPhaseWaveSize (491520 ^ 3) (Λ : ℝ) (N : ℝ) 1 Finset.univ fun i : AngularIndex N ↦
      outerPhaseWaveAt J ε (outerPhaseExpandTerm J (outerPhaseExpandOut N Λ lam c i))
        (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y) := by
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ₀ : (0 : ℝ) < Λ := one_pos.trans_le hΛR
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN₁
  set x := frameProjection c (J • y) with hx
  let q (i : AngularIndex N) (z : ℝ) := outgoingIncidentWave (angularTemporal N i)
    (angularWaveVector N Λ i) (incidentAmplitude N Λ lam) (κ, x, z)
  let ϑ (i : AngularIndex N) := outerPhaseExpandOutPhase N Λ J ε c θ i (0, κ, y)
  let Z (i : AngularIndex N) := outerPhaseExpandRoot N Λ i κ
  have hZ (i : AngularIndex N) := outerPhaseExpandRoot_mem hN₁ hΛ i hκ.1 hκ.2
  have hs₀ (i : AngularIndex N) : 0 < angularRadial N Λ i :=
    (by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32).trans_le (angular_radial_bounds hN₁ (Λ : ℝ) i).1
  have hn (i : AngularIndex N) : angularTemporal N i ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds hN₁ i).1).ne'
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := (contDiff_const.mul hlam).div_const _
  have hline (z : ℝ) : HasDerivAt (fun z : ℝ ↦ ((κ, x, z) : ℝ × (ℝ × ℝ) × ℝ)) (0, 0, 1) z :=
    (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id' z))
  have hprim (i : AngularIndex N) (z : ℝ) : HasDerivAt
      (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, x, z)) (-(q i z * (1 + Z i) / (4 * angularRadial N Λ i)))
        z := by
    have h₁ : DifferentiableAt ℝ (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, x, z)) z :=
      ((contDiffAt_outgoingAngularPrimitive hN hΛ₀ hlam hr i hκ.2).differentiableAt (by simp)).comp z
        (hline z).differentiableAt
    have h₂ := mul_deriv_outgoingAngularPrimitive (y := x) (θ := z) hN hΛ₀ hlam hr i hκ.2
    have h₃ : outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ =
        2 * angularRadial N Λ i / (1 + Z i) := outgoingAngularRoot_eq_outerPhaseExpandRoot i κ
    dsimp only at h₂
    rw [h₃] at h₂
    refine h₁.hasDerivAt.congr_deriv ?_
    have hz₀ : 0 < 1 + Z i := by linarith only [(hZ i).1]
    have hs := hs₀ i
    change _ = -(outgoingIncidentWave _ _ _ (κ, x, z) * _ / _)
    rw [← h₂]
    field_simp
    ring
  have hwave (i : AngularIndex N) (z : ℝ) : HasDerivAt (q i) (deriv (q i) z) z :=
    (((contDiffAt_outgoingIncidentWave (hn i) hA
      (outgoingAngularWave_backward hN hΛ₀ hr i hκ.2 x z).1).differentiableAt (by simp)).comp z
        (hline z).differentiableAt).hasDerivAt
  have hreg (i : AngularIndex N) : ContDiffAt ℝ 2 (outerPhaseExpandOut N Λ lam c i) (κ, J • y, ϑ i) := by
    have h₁ : ContDiffAt ℝ ∞ (fun w : ℝ × Space × ℝ ↦ (w.1, frameProjection c w.2.1, w.2.2))
        (κ, J • y, ϑ i) := contDiffAt_fst.prodMk
      ((((contDiff_frameProjection c).contDiffAt).comp _ contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
    exact ((contDiffAt_outgoingAngularPrimitive hN hΛ₀ hlam hr i hκ.2).comp (κ, J • y, ϑ i) h₁).of_le
      (by simp)
  have hw (i : AngularIndex N) := outerPhaseWaveAt_phase_entries (J := J) (ε := ε)
    (F := outerPhaseExpandOut N Λ lam c i) (ϑ := outerPhaseExpandOutPhase N Λ J ε c θ i) (p := (0, κ, y))
    (f := fun z ↦ -(q i z * (1 + Z i) / (4 * angularRadial N Λ i)))
    (f' := fun z ↦ -(deriv (q i) z * (1 + Z i) / (4 * angularRadial N Λ i))) (hreg i)
    (Filter.Eventually.of_forall (hprim i))
    ((((hwave i (ϑ i)).mul_const _).div_const _).neg)
  have hd (i : AngularIndex N) := (outerPhaseExpandOutPhase_deriv (c := c) (i := i) hN₁ hΛ hε hJ hκ.2 θ y).2.1
  have hproj₀ : frameProjection c 0 = 0 := by
    rw [← frameProjectionCLM_apply, map_zero]
  refine outerPhaseWaveSize_outgoing (c := 491520) (σ := fun i ↦ angularRadial N Λ i) (z := Z)
    (q := fun i ↦ q i (ϑ i)) (q' := fun i ↦ deriv (q i) (ϑ i)) (by norm_num) hΛR hNR zero_le_one
      ?_ (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ⟨(hZ i).1, (hZ i).2.trans ?_⟩)
      (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ (hw i).2.2.2.1) (fun i _ ↦ (hw i).2.2.2.2)
  · rw [Finset.card_univ, card_angular_index hN₁]
    exact_mod_cast Nat.sub_le (4 * N) 1
  · have h₁ := hd i 1 0 0
    rw [smul_zero, hproj₀] at h₁
    obtain ⟨h₂, h₃⟩ := angular_temporal_bounds hN₁ i
    rw [(hw i).1, h₁]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, sub_zero, add_zero]
    rw [abs_of_nonneg (zero_le_one.trans h₂)]
    exact h₃.trans (by norm_num)
  · set w := (outerPhaseWaveAt J ε (outerPhaseExpandTerm J (outerPhaseExpandOut N Λ lam c i))
      (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y)).space
    have h₁ : ⟪w, w⟫_ℝ = ε * fderiv ℝ (outerPhaseExpandOutPhase N Λ J ε c θ i) (0, κ, y)
      (0, 0, J⁻¹ • w) := (hw i).2.2.1 w
    rw [hd i 0 0 w, mul_zero, mul_zero, sub_zero, zero_add, real_inner_self_eq_norm_sq] at h₁
    have h₂ : ‖w‖ ^ 2 ≤ 9 * Λ * ‖w‖ := by
      rw [h₁]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hΛ₀]
      calc _ ≤ (Λ : ℝ) * (9 * ‖w‖) := by
            gcongr
            exact (abs_angularVector_le hN₁ i _).trans
              (mul_le_mul_of_nonneg_left (norm_projection_le c w) (by norm_num))
        _ = _ := by ring
    have h₄ : ‖w‖ ≤ 9 * Λ := by
      rcases (norm_nonneg w).eq_or_lt with h | h
      · rw [← h]
        positivity
      · rw [sq] at h₂
        exact le_of_mul_le_mul_right h₂ h
    exact h₄.trans (by gcongr; norm_num)
  · obtain ⟨h₁, h₂⟩ := angular_radial_bounds hN₁ (Λ : ℝ) i
    refine ⟨le_trans ?_ h₁, h₂.trans (by gcongr; norm_num)⟩
    gcongr
    norm_num
  · gcongr
    norm_num
  · have h₁ := hd i 0 1 0
    rw [smul_zero, hproj₀] at h₁
    rw [(hw i).2.1, h₁]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, zero_sub, add_zero]
    exact congrArg Neg.neg (outgoingAngularRoot_eq_outerPhaseExpandRoot i κ)
  · rw [mul_one]
    exact outerPhaseExpandOutgoing_wave_le hN hΛ hr i hκ.2 x (ϑ i)

end NLW
