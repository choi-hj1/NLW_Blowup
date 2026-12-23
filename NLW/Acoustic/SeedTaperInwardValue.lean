module

public import NLW.Acoustic.SeedTaperInwardWave
public import NLW.Acoustic.SeedTaperReduce
import NLW.Acoustic.SeedTaperSlowTrace
import NLW.Acoustic.SeedTaperOutgoingWave
import NLW.Angular.FrameSupport
import NLW.Angular.LayerActualMotionJets
import NLW.Angular.LayerRoundCoefficientJets
import NLW.Angular.MovingTilt
import NLW.Angular.PacketBump
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The matching of the two profiles at `κ = 1`

Section 3.4, (3.33), and Section 4.2. At `κ = 1` the scaled inward velocity is the time derivative
of the outgoing primitive up to `O(ε)`, and its derivative in the scaled variable is `-1` plus the
charge up to `O(ε)`. If the outgoing primitive belongs to the class, `56033280 ≤ N` and `L₀ > 0`,
then the errors divided by `ε` belong to the class. This file proves it for the velocity. The slope
error is defined here and treated in `SeedTaperInwardSlope`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The incoming potential of a chart at `κ = 1`. -/
private def incoming : H.family.ChartIndex → ℝ × ℝ → Angles → ℝ
  | ⟨u, .inl k⟩, y => angularPotential N (incidentAmplitude N Λ ((H.packet u).envelope k) y)
  | ⟨_, .inr _⟩, _ => fun _ ↦ 0

theorem zero_mem_dom {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    (((0, q.1.2), q.2) : Lift) ∈ H.family.atlas.dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hq.1.2⟩, mem_univ _⟩

private theorem envelope_zero_or_taper {u : H.Index} {k : Fin (H.packet u).count} {q : Lift}
    (hq : q.1.2 ∈ H.family.atlas.disk ⟨u, .inl k⟩) :
    (H.packet u).envelope k q.1.2 = 0 ∨ H.family.taper ⟨u, .inl k⟩ q = 1 := by
  by_cases h : q.1.2 ∈ tsupport ((H.packet u).envelope k)
  · right
    have hJ : 0 < u.radius := (H.scales u).radius_pos
    have h1 := (H.packet u).envelope_inside_taper k q.1.2 h
    apply radialCutoff_eq_one
    have h2 : (H.family.atlas.point ⟨u, .inl k⟩ q.1.2 : Space) =
        (u.radius)⁻¹ • frameChart ((H.packet u).centers k) u.radius q.1.2 :=
      H.family.atlas.coe_point hq
    have h3 : (H.family.atlas.point ⟨u, .inl k⟩ q.1.2 : Space) -
        ((H.packet u).centers k : Space) = (u.radius)⁻¹ • (frameChart ((H.packet u).centers k)
          u.radius q.1.2 - u.radius • ((H.packet u).centers k : Space)) := by
      rw [h2, smul_sub, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
    change ‖(H.family.atlas.point ⟨u, .inl k⟩ q.1.2 : Space) -
      ((H.packet u).centers k : Space)‖ ≤ 3 * u.packetScale / u.radius
    rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le, inv_mul_le_iff₀ hJ,
      mul_div_cancel₀ _ hJ.ne', ← dist_eq_norm]
    exact h1.le
  · exact Or.inl (image_eq_zero_of_notMem_tsupport h)

private theorem incoming_eq_zero {u : H.Index} {k : Fin (H.packet u).count} {y : ℝ × ℝ}
    (h : (H.packet u).envelope k y = 0) : H.incoming ⟨u, .inl k⟩ y = fun _ ↦ 0 := by
  funext θ
  change angularPotential N (incidentAmplitude N Λ ((H.packet u).envelope k) y) θ = 0
  unfold angularPotential incidentAmplitude
  rw [h]
  simp only [mul_zero, zero_div, zero_mul, Finset.sum_const_zero]

private theorem taper_mul {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k)
    {X : (Angles → ℝ) → ℝ} (hX : X (fun _ ↦ 0) = 0) :
    H.family.taper k q * X (H.incoming k q.1.2) = X (H.incoming k q.1.2) := by
  obtain ⟨u, k | e⟩ := k
  · rcases H.envelope_zero_or_taper hq.1.2 with h | h
    · rw [H.incoming_eq_zero h, hX, mul_zero]
    · rw [h, one_mul]
  · change (0 : ℝ) * X (fun _ ↦ 0) = X fun _ ↦ 0
    rw [hX, mul_zero]

/-- The axial derivative of the first coefficient at `κ = 1`. -/
private theorem two_axial_first (hNl : 56033280 ≤ N) (k : H.family.ChartIndex) (q : Lift) :
    2 * H.axialEval (H.axialDir ((0, 1), 0) H.axialFirst) k ((0, q.1.2), q.2) =
      fderiv ℝ (H.incoming k q.1.2) q.2 (angularTime N) := by
  obtain ⟨u, k | e⟩ := k
  · have h1 := (History.fastTrace_matching_functions (P := H.packet) (S := H.stage) H.history hNl
      u (le_trans (by norm_num) (H.start_mem u).1) (H.start_mem u).2 r le_rfl k).1
    have h2 := congrFun h1 (q.1.2, q.2)
    have h3 : H.axialPoint ⟨u, .inl k⟩ ((0, q.1.2), q.2) = ((1, 0), (q.1.2, q.2)) := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change 1 + u.eps * 0 = 1
      rw [mul_zero, add_zero]
    unfold axialEval axialDir
    rw [h3]
    exact h2
  · change 2 * fderiv ℝ (fun _ : InwardTracePoint ↦ (0 : ℝ)) _ _ =
      fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) _ _
    rw [fderiv_fun_const, fderiv_fun_const]
    exact mul_zero _

/-- The second axial derivative of the first coefficient at `κ = 1`. -/
private theorem two_axial_second (hNl : 56033280 ≤ N) (k : H.family.ChartIndex) (q : Lift) :
    2 * H.axialEval (H.axialDir ((0, 1), 0) (H.axialDir ((0, 1), 0) H.axialFirst)) k
      ((0, q.1.2), q.2) = -(angularSecond (H.incoming k q.1.2) (angularX N Λ) q.2 +
        angularSecond (H.incoming k q.1.2) (angularY N Λ) q.2) / 4 := by
  obtain ⟨u, k | e⟩ := k
  · have ha := H.start_mem u
    have h1 := (History.fastTrace_matching_functions (P := H.packet) (S := H.stage) H.history hNl
      u (le_trans (by norm_num) ha.1) ha.2 r le_rfl k).2
    have h2 := congrFun h1 (q.1.2, q.2)
    have h3 : H.axialPoint ⟨u, .inl k⟩ ((0, q.1.2), q.2) = ((1, 0), (q.1.2, q.2)) := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change 1 + u.eps * 0 = 1
      rw [mul_zero, add_zero]
    unfold axialEval
    rw [h3]
    refine Eq.trans ?_ h2
    -- The factor two passes through the derivative.
    let F := H.axialFirst ⟨u, .inl k⟩
    have hF : ContDiffOn ℝ ∞ F (inwardAxialDomain u.start) :=
      ((((H.history u).bounds r le_rfl).rapid_sphere_fast (H.packet u) (H.stage u r)
        (le_trans (by norm_num) ha.1) k (Nat.zero_le _)
          ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
            (incidentLabels hN hΛ).d).1
    have hFz : ContDiffAt ℝ ∞ F ((1, 0), (q.1.2, q.2)) := hF.contDiffAt
      (prod_mem_nhds (prod_mem_nhds (Ici_mem_nhds ha.2) univ_mem) univ_mem)
    have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z ((0, 1), 0)) ((1, 0), (q.1.2, q.2)) :=
      ((hFz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    exact (DFunLike.congr_fun (hd.hasFDerivAt.const_mul 2).fderiv ((0, 1), 0)).symm
  · have h1 : H.axialDir ((0, 1), 0) H.axialFirst ⟨u, .inr e⟩ = fun _ ↦ 0 := by
      funext z
      change fderiv ℝ (fun _ : InwardTracePoint ↦ (0 : ℝ)) z _ = 0
      rw [fderiv_fun_const]
      rfl
    have h2 (v θ : Angles) : angularSecond (fun _ ↦ 0) v θ = 0 := by
      unfold angularSecond
      have h3 : (fun θ ↦ fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v) = fun _ ↦ 0 := by
        funext θ
        rw [fderiv_fun_const]
        rfl
      rw [h3, fderiv_fun_const]
      rfl
    change 2 * fderiv ℝ (H.axialDir ((0, 1), 0) H.axialFirst ⟨u, .inr e⟩) _ _ =
      -(angularSecond (fun _ ↦ 0) _ _ + angularSecond (fun _ ↦ 0) _ _) / 4
    rw [h1, h2, h2, fderiv_fun_const]
    change 2 * (0 : ℝ) = _
    ring

/-- The time derivative of the outgoing primitive at `κ = 1`. -/
private theorem outgoing_time (k : H.family.ChartIndex)
    (ho : SeedTaperReg H.family.atlas.toSeedTaperWindow H.family.outgoing) {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) :
    seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing) k q =
      fderiv ℝ (H.incoming k q.1.2) q.2 (angularTime N) := by
  have h0 := H.zero_mem_dom hq
  have h1 : HasFDerivAt (fun θ : Angles ↦ (((0, q.1.2), θ) : Lift))
      (ContinuousLinearMap.inr ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) q.2 := hasFDerivAt_prodMk_right _ _
  have h2 := ((ho.differentiableAt h0).hasFDerivAt.comp q.2 h1).fderiv
  have h3 : (H.family.outgoing k ∘ fun θ : Angles ↦ (((0, q.1.2), θ) : Lift)) =
      H.incoming k q.1.2 := by
    obtain ⟨u, k | e⟩ := k
    · funext θ
      exact layer_actual_outgoing_primitive_zero hN (by omega) _ _ _ _
    · rfl
  rw [h3] at h2
  have hΩ : (seedTaperTimeDir H.family.atlas.time : Lift) = (0, angularTime N) := by
    have h4 : ((H.family.atlas.time : ℕ) : ℝ) = 10 * (N : ℝ) := by
      change ((10 * N : ℕ) : ℝ) = _
      push_cast
      ring
    unfold seedTaperTimeDir angularTime
    rw [h4]
  rw [h2]
  change fderiv ℝ (H.family.outgoing k) ((0, q.1.2), q.2) (seedTaperTimeDir _) = _
  rw [hΩ]
  rfl

/-- The error of the velocity at `κ = 1`, divided by `ε`. -/
@[expose] def value (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  k.1.eps⁻¹ * (seedTaperZero H.wave k q -
    seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing) k q)

private theorem taper_zero (k : H.family.ChartIndex) (q : Lift) :
    H.family.taper k ((0, q.1.2), q.2) = H.family.taper k q := by
  obtain ⟨u, k | e⟩ := k <;> rfl

private theorem dir_taper {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    seedTaperDir ((1, 0), 0) H.family.taper k q = 0 :=
  seedTaperDir_radial_eq_zero (H.family.taper_class H.family_wide).reg (fun k s q ↦ by
    obtain ⟨u, k | e⟩ := k <;> rfl) hq

/-- The derivative of the first coefficient in the scaled variable. -/
private theorem dir_fastFirst {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : seedTaperDir ((1, 0), 0) H.fastFirst k q =
      H.family.taper k q * (H.axialEval (H.axialDir ((0, 1), 0) H.axialFirst) k q +
        k.1.eps * H.axialEval (H.axialDir ((1, 0), 0) H.axialFirst) k q) := by
  have h1 := seedTaperDir_mul (H.family.taper_class H.family_wide).reg
    H.axialFirst_class.eval.reg ((1, 0), 0) hq
  refine h1.trans ?_
  rw [H.dir_taper hq, H.axialFirst_class.dir_eval hq, zero_mul, zero_add]

/-- (3.33) for the velocity: the error at `κ = 1` divided by `ε` belongs to the class, if the
outgoing primitive does. -/
theorem value_good (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing) : H.family.atlas.Good H.value := by
  have hglob : H.family.atlas.Global H.value :=
    (H.family.atlas.global_const fun u ↦ u.eps⁻¹).mul
      ((H.wave_good hℓ).zero_slice.sub ho.dirT.zero_slice).2
  have hK := (H.axialFirst_class.dir ((1, 0), 0)).eval
  have ht := H.family.taper_class H.family_wide
  let E : H.family.ChartIndex → Lift → ℝ := fun k q ↦ H.radialDefect k q * H.recip k q +
    2 * (H.slowRateSum k q + seedTaperDir ((1, 0), 0) H.fastNext k q) +
      2 * (H.family.taper k q * H.axialEval (H.axialDir ((1, 0), 0) H.axialFirst) k q)
  have hC (c : ℝ) : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (_ : H.family.ChartIndex) (_ : Lift) ↦ c := seedTaperClass_const (C := |c|) fun _ ↦ le_rfl
  have hE : SeedTaperClass H.family.atlas.toSeedTaperWindow E :=
    (((H.radialDefect_good hℓ).1.mul H.recip_good.1).add ((hC 2).mul
      (H.slowRateSum_good.1.add H.fastNext_good.dirR.1))).add ((hC 2).mul (ht.mul hK))
  have hE0 : SeedTaperClass H.family.atlas.toSeedTaperWindow (seedTaperZero E) :=
    (hE.sub (H.family.atlas.good_radius.1.mul ((hE.dir ((1, 0), 0)).avg 0))).congr
      fun k q hq ↦ eq_sub_of_add_eq (hE.reg.eq_zero_add hq).symm
  refine ⟨hE0.congr fun k q hq ↦ ?_, hglob⟩
  have he := k.1.eps_pos.ne'
  have h0 := H.zero_mem_dom hq
  have h1 : seedTaperZero H.wave k q = _ := H.wave_eq h0
  have h2 := H.dir_fastFirst h0
  have h3 := H.two_axial_first hNl k q
  have h4 := H.taper_mul hq (X := fun f ↦ fderiv ℝ f q.2 (angularTime N)) (by
    rw [fderiv_fun_const]
    rfl)
  have h5 := H.outgoing_time k ho.1.reg hq
  have h6 := H.taper_zero k q
  unfold value
  rw [h1, h5, h2]
  simp only [seedTaperZero, E, h6] at h3 h4 ⊢
  field_simp
  linear_combination H.family.taper k q * h3 + h4

/-- The error of the slope at `κ = 1`, divided by `ε`. -/
@[expose] def slopeError (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  k.1.eps⁻¹ * (seedTaperZero (seedTaperDir ((1, 0), 0) H.wave) k q + 1 -
    seedTaperCharge H.family.atlas H.family.outgoing k q)

end SeedTaperHistory

end NLW
