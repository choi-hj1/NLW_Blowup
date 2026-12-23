module

public import NLW.Acoustic.SeedTaperInwardValue
public import NLW.Acoustic.SeedTaperOutgoingWave
import all NLW.Acoustic.SeedTaperInwardValue
import NLW.Acoustic.SeedTaperSlowTrace
import NLW.Angular.MovingTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The slope of the inward velocity at `κ = 1`

Section 3.4, (3.33). The derivative of the scaled inward velocity in the scaled variable is `-1`
plus the charge at `κ = 1`, with an error of `ε` times a function of the class. This assumes
`56033280 ≤ N`, `L₀ > 0` and that the outgoing primitive belongs to the class.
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

/-- The charge in terms of the incoming potential. -/
private theorem charge_eq_incoming (hNl : 56033280 ≤ N)
    (ho : SeedTaperReg H.family.atlas.toSeedTaperWindow H.family.outgoing)
    {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    seedTaperCharge H.family.atlas H.family.outgoing k q =
      -(angularSecond (H.incoming k q.1.2) (angularX N Λ) q.2 +
        angularSecond (H.incoming k q.1.2) (angularY N Λ) q.2) / 4 +
          k.1.eps * qOutSlowTrace N Λ (H.family.chartEnvelope k) q.1.2 q.2 := by
  obtain ⟨u, k | e⟩ := k
  · have h1 := H.family.charge_incoming hNl hΛ ho hq
    have h2 := deriv_qIn_one_zero_eq_angular_charge hNl hΛ ((H.packet u).envelope_smooth k)
      ((H.packet u).envelope_range k) q.1.2 q.2
    exact h1.trans (congrArg (· + u.eps * qOutSlowTrace N Λ ((H.packet u).envelope k)
      q.1.2 q.2) h2)
  · have hzero (d : Lift) : seedTaperDir d H.family.outgoing ⟨u, .inr e⟩ = fun _ ↦ 0 := by
      funext z
      change fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) z d = 0
      rw [fderiv_fun_const]
      rfl
    have hzero' : seedTaperCharge H.family.atlas H.family.outgoing ⟨u, .inr e⟩ q = 0 := by
      change fderiv ℝ (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing
        ⟨u, .inr e⟩) _ _ = 0
      rw [hzero, fderiv_fun_const]
      rfl
    have h2 (v θ : Angles) : angularSecond (fun _ ↦ 0) v θ = 0 := by
      unfold angularSecond
      have h3 : (fun θ ↦ fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v) = fun _ ↦ 0 := by
        funext θ
        rw [fderiv_fun_const]
        rfl
      rw [h3, fderiv_fun_const]
      rfl
    have hA : incidentAmplitude N Λ (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext y
      unfold incidentAmplitude
      rw [mul_zero, zero_div]
    have hT : qOutSlowTrace N Λ (fun _ ↦ 0) q.1.2 q.2 = 0 := by
      unfold qOutSlowTrace
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 : fderiv ℝ (incidentAmplitude N Λ fun _ ↦ 0) q.1.2 (incidentVelocity N Λ j) = 0 := by
        rw [hA, fderiv_fun_const]
        rfl
      have h2 : incidentAmplitude N Λ (fun _ ↦ 0) q.1.2 = 0 := congrFun hA _
      simp only [h1, h2]
      ring
    rw [hzero']
    change 0 = -(angularSecond (fun _ ↦ 0) _ _ + angularSecond (fun _ ↦ 0) _ _) / 4 +
      _ * qOutSlowTrace N Λ (fun _ ↦ 0) q.1.2 q.2
    rw [h2, h2, hT]
    ring

private def firstOrder (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.radialDefect k q * H.recip k q +
    2 * (H.slowRateSum k q + seedTaperDir ((1, 0), 0) H.fastNext k q)

private theorem firstOrder_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.atlas.Good H.firstOrder :=
  ((H.radialDefect_good hℓ).mul H.recip_good).add ((SeedTaperAtlas.Good.const _ 2).mul
    (H.slowRateSum_good.add H.fastNext_good.dirR))

private def mixedAxial (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.axialEval (H.axialDir ((1, 0), 0) (H.axialDir ((0, 1), 0) H.axialFirst)) k q +
    seedTaperDir ((1, 0), 0) (H.axialEval (H.axialDir ((1, 0), 0) H.axialFirst)) k q

private theorem mixedAxial_class :
    SeedTaperClass H.family.atlas.toSeedTaperWindow H.mixedAxial :=
  ((H.axialFirst_class.dir ((0, 1), 0)).dir ((1, 0), 0)).eval.add
    ((H.axialFirst_class.dir ((1, 0), 0)).eval.dir _)

/-- The second derivative of the first coefficient in the scaled variable. -/
private theorem dir_dir_fastFirst {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) :
    seedTaperDir ((1, 0), 0) (seedTaperDir ((1, 0), 0) H.fastFirst) k q =
      H.family.taper k q * (H.axialEval (H.axialDir ((0, 1), 0)
        (H.axialDir ((0, 1), 0) H.axialFirst)) k q + k.1.eps * H.mixedAxial k q) := by
  let X := H.axialDir ((0, 1), 0) H.axialFirst
  let Y := H.axialDir ((1, 0), 0) H.axialFirst
  have hX := H.axialFirst_class.dir ((0, 1), 0)
  have hY := H.axialFirst_class.dir ((1, 0), 0)
  have ht := (H.family.taper_class H.family_wide).reg
  have hc : SeedTaperReg H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hs : SeedTaperReg H.family.atlas.toSeedTaperWindow
      fun k q ↦ H.axialEval X k q + k.1.eps * H.axialEval Y k q :=
    hX.eval.reg.add (hc.mul hY.eval.reg)
  have h1 := seedTaperDir_congr (g := seedTaperDir ((1, 0), 0) H.fastFirst)
    (fun k q hq ↦ H.dir_fastFirst hq) ((1, 0), 0) k hq
  have h2 := seedTaperDir_mul ht hs ((1, 0), 0) hq
  have h3 := seedTaperDir_add hX.eval.reg (hc.mul hY.eval.reg) ((1, 0), 0) hq
  have h4 := seedTaperDir_const_mul hY.eval.reg (fun k ↦ k.1.eps) ((1, 0), 0) hq
  rw [h1]
  refine h2.trans ?_
  rw [H.dir_taper hq, zero_mul, zero_add]
  refine congrArg (H.family.taper k q * ·) (h3.trans ?_)
  rw [h4, hX.dir_eval hq]
  unfold mixedAxial
  ring

/-- The slope of the scaled inward velocity at `κ = 1`. -/
private theorem dir_wave_zero (hℓ : 0 < seedTaperEll N Λ aStar) {k : H.family.ChartIndex}
    {q : Lift} (hq : q ∈ H.family.atlas.dom k) (h0 : q.1.1 = 0) :
    seedTaperDir ((1, 0), 0) H.wave k q = -1 + 2 * (H.family.taper k q *
      (H.axialEval (H.axialDir ((0, 1), 0) (H.axialDir ((0, 1), 0) H.axialFirst)) k q +
        k.1.eps * H.mixedAxial k q)) +
          k.1.eps * seedTaperDir ((1, 0), 0) H.firstOrder k q := by
  have hx := H.family.atlas.good_radius
  have hR := H.recip_good
  have hF := H.fastFirst_good.dirR
  have hE := H.firstOrder_good hℓ
  have hc := SeedTaperAtlas.Good.const H.family.atlas
  have he := SeedTaperAtlas.Good.eps H.family.atlas
  have h1 := seedTaperDir_congr (g := H.wave) (fun k q hq ↦ H.wave_eq hq) ((1, 0), 0) k hq
  have h2 := seedTaperDir_add (((hx.mul hR).neg.add ((hc 2).mul hF)).1.reg)
    (he.mul hE).1.reg ((1, 0), 0) hq
  have h3 := seedTaperDir_add (hx.mul hR).neg.1.reg ((hc 2).mul hF).1.reg ((1, 0), 0) hq
  have h4 := seedTaperDir_const_mul hE.1.reg (fun k ↦ k.1.eps) ((1, 0), 0) hq
  have h5 := seedTaperDir_const_mul hF.1.reg (fun _ ↦ 2) ((1, 0), 0) hq
  have h6 := seedTaperDir_const_mul (hx.mul hR).1.reg (fun _ ↦ -1) ((1, 0), 0) hq
  have h7 := seedTaperDir_mul hx.1.reg hR.1.reg ((1, 0), 0) hq
  have h8 : seedTaperDir ((1, 0), 0) (fun (_ : H.family.ChartIndex) (q : Lift) ↦ q.1.1) k q =
      1 := by
    let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
    exact DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).fderiv ((1, 0), 0)
  have h9 : H.recip k q = 1 := by
    unfold recip
    rw [h0, mul_zero, add_zero, inv_one]
  have h10 : seedTaperDir ((1, 0), 0) (fun k q ↦ -(q.1.1 * H.recip k q)) k q =
      seedTaperDir ((1, 0), 0) (fun k q ↦ -1 * (q.1.1 * H.recip k q)) k q := by
    refine congrArg (fun F ↦ seedTaperDir ((1, 0), 0) F k q) ?_
    funext k q
    ring
  rw [h1]
  refine h2.trans ?_
  rw [h3, h10, h6, h7, h8, h9, h0, zero_mul, add_zero]
  refine (congrArg₂ (fun a b ↦ -1 * (1 * 1) + a + b) h5 h4).trans ?_
  rw [H.dir_dir_fastFirst hq]
  ring

/-- (3.33) for the derivative of the velocity: the error of the slope at `κ = 1` divided by `ε`
belongs to the class, if the outgoing primitive does. -/
theorem slopeError_good (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing) : H.family.atlas.Good H.slopeError := by
  have hglob : H.family.atlas.Global H.slopeError :=
    (H.family.atlas.global_const fun u ↦ u.eps⁻¹).mul
      (((H.wave_good hℓ).dirR.zero_slice.add (SeedTaperAtlas.Good.const _ 1)).sub
        (seedTaperCharge_good ho)).2
  obtain ⟨B, hB, henv⟩ := H.envelope_bound
  have hsm (k : H.family.ChartIndex) : ContDiff ℝ ∞ (H.family.chartEnvelope k) := by
    obtain ⟨u, k | e⟩ := k
    · exact (H.packet u).envelope_smooth k
    · exact contDiff_const
  have hjet (k : H.family.ChartIndex) (j : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ j (H.family.chartEnvelope k) y‖ ≤ B j := by
    obtain ⟨u, k | e⟩ := k
    · exact henv u k j y
    · change ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ B j
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (hB j)
  have hslow := seedTaperClass_slowTrace (W := H.family.atlas.toSeedTaperWindow) N Λ hsm hjet hB
  have ht := H.family.taper_class H.family_wide
  let E : H.family.ChartIndex → Lift → ℝ := fun k q ↦
    2 * (H.family.taper k q * H.mixedAxial k q) + seedTaperDir ((1, 0), 0) H.firstOrder k q
  have hC (c : ℝ) : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (_ : H.family.ChartIndex) (_ : Lift) ↦ c := seedTaperClass_const (C := |c|) fun _ ↦ le_rfl
  have hE : SeedTaperClass H.family.atlas.toSeedTaperWindow E :=
    ((hC 2).mul (ht.mul H.mixedAxial_class)).add (H.firstOrder_good hℓ).dirR.1
  have hE0 : SeedTaperClass H.family.atlas.toSeedTaperWindow (seedTaperZero E) :=
    (hE.sub (H.family.atlas.good_radius.1.mul ((hE.dir ((1, 0), 0)).avg 0))).congr
      fun k q hq ↦ eq_sub_of_add_eq (hE.reg.eq_zero_add hq).symm
  refine ⟨(hE0.sub hslow).congr fun k q hq ↦ ?_, hglob⟩
  have he := k.1.eps_pos.ne'
  have h0 := H.zero_mem_dom hq
  have h1 : seedTaperZero (seedTaperDir ((1, 0), 0) H.wave) k q = _ := H.dir_wave_zero hℓ h0 rfl
  have h2 := H.two_axial_second hNl k q
  have h3 := H.charge_eq_incoming hNl ho.1.reg hq
  have h4 := H.taper_mul hq (X := fun f ↦ -(angularSecond f (angularX N Λ) q.2 +
      angularSecond f (angularY N Λ) q.2) / 4) (by
    have h5 (v θ : Angles) : angularSecond (fun _ ↦ 0) v θ = 0 := by
      unfold angularSecond
      have h6 : (fun θ ↦ fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v) = fun _ ↦ 0 := by
        funext θ
        rw [fderiv_fun_const]
        rfl
      rw [h6, fderiv_fun_const]
      rfl
    rw [h5, h5]
    ring)
  have h6 := H.taper_zero k q
  unfold slopeError
  rw [h1, h3]
  simp only [seedTaperZero, E, h6] at h2 h4 ⊢
  field_simp
  linear_combination 4 * H.family.taper k q * h2 + 4 * h4

end SeedTaperHistory

end NLW
