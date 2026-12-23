module

public import NLW.Acoustic.SeedTaperMove
public import NLW.Acoustic.SeedTaperIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving graph satisfies the hypotheses of the layer

Section 4.1, (4.8) and (4.9). From the traces of the inward and outgoing profiles at `κ = 1`,
assumed to satisfy `SeedTaperTraces`, this file builds the coefficients of the layer equation and
the graph data on a logarithmic interval, given the smallness condition `Small` (which holds for all
small `ε`, `exists_small` in `SeedTaperMoving`).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- The coefficients of the layer equation on the moving graphs. -/
@[expose] def Small.coeff (h : T.Small M hi ε₀ hM hhi hε₀) : SeedTaperCoeff (𝔸) where
  gap := S.traceAt ε₀ T.gap
  charge := S.traceAt ε₀ T.charge
  speed := S.evalAt (seedTaperDir ((1, 0), 0) T.outgoing) (outArg S)
  velocity := moveVelocity T ε₀
  slope k q := S.traceAt ε₀ T.slope k q + T.rise ε₀ k q *
    S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (seedTaperDir ((1, 0), 0) T.wave)))
      (T.inArg ε₀) k q
  tilt := moveTilt T ε₀
  curvature k q := S.traceAt ε₀ T.curvature k q - 1 / 4 * (1 / 2 * ∑ a, rotRotRest T ε₀ a k q)
  transport a := (𝔸).rot a (T.rise ε₀)
  gap_prop := SeedTaperAtlas.traceAt_gap T.lo_eq T.gap_prop T.gap_global
  gap_global := (SeedTaperAtlas.Good.traceAt T.lo_eq ⟨T.gap_prop.cls, T.gap_global⟩).2
  charge_good := T.charge_good.traceAt T.lo_eq
  speed_good := h.out_good T.outgoing_good.dirR
  velocity_good := h.moveVelocity_good
  slope_good := (T.slope_good.traceAt T.lo_eq).add
    (h.rise_good.mul (h.in_good (T.wave_good.dirR.dirR.avg 0)))
  tilt_good := h.moveTilt_good
  curvature_good := (T.curvature_good.traceAt T.lo_eq).sub
    ((SeedTaperAtlas.Good.const _ (1 / 4)).mul ((SeedTaperAtlas.Good.const _ (1 / 2)).mul
      (SeedTaperAtlas.Good.sum _ fun a _ ↦ h.rotRotRest_good a)))
  transport_good a := h.rise_good.rot a
  charge_mean k q hq := T.charge_mean k.1 (((0, q.1.2), q.2) : Lift)
    ⟨⟨by rw [T.lo_eq]; exact ⟨by norm_num, S.hi_pos⟩, hq.1.2⟩, mem_univ _⟩

variable (h : T.Small M hi ε₀ hM hhi hε₀)
include h

theorem Small.in_mem {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    (((T.inArg ε₀ k q, q.1.2), q.2) : Lift) ∈ S.dom k.1 :=
  ⟨⟨h.inArg_mem k q hq, hq.1.2⟩, mem_univ _⟩

omit h in
theorem trace_mem_dom (T : SeedTaperTraces S) {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    (((0, q.1.2), q.2) : Lift) ∈ S.dom k.1 :=
  ⟨⟨by rw [T.lo_eq]; exact ⟨by norm_num, S.hi_pos⟩, hq.1.2⟩, mem_univ _⟩

omit h in
theorem graph_point_eq (k : 𝕂) (q : Lift) :
    (((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) : Lift) =
      seedTaperGraphMap (fun q ↦ 1 + S.eps (S.base k.1) ^ 2 * T.rise ε₀ k q) q := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change 1 + S.eps (S.base k.1) * (S.eps (S.base k.1) * T.rise ε₀ k q) = _
  rw [← mul_assoc, ← sq]
  rfl

/-- The slope of the inward velocity on the graphs. -/
theorem Small.slope_eq {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    2 * fderiv ℝ (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull)
      ((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) seedTaperNull =
        -1 + S.traceAt ε₀ T.charge k q + S.eps (S.base k.1) * h.coeff.slope k q := by
  have he := (S.eps_pos (S.base k.1)).ne'
  let B : Lift → ℝ := fun q ↦ 1 + S.eps (S.base k.1) * q.1.1
  let p : Lift := ((T.inArg ε₀ k q, q.1.2), q.2)
  have hp : p ∈ S.dom k.1 := h.in_mem hq
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hB : HasFDerivAt B (S.eps (S.base k.1) • ℓ) p := (ℓ.hasFDerivAt.const_mul _).const_add 1
  have hG : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull)
      (seedTaperGraphMap B p) :=
    (((T.inward_smooth k.1 p hp).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hnear : (fun q ↦ 1 / 2 * (1 + S.eps (S.base k.1) * T.wave k.1 q)) =ᶠ[𝓝 p]
      (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull) ∘ seedTaperGraphMap B := by
    filter_upwards [(S.isOpen_dom k.1).mem_nhds hp] with z hz
    have h1 := T.inward_eq k.1 z hz
    change 1 / 2 * (1 + S.eps (S.base k.1) * T.wave k.1 z) =
      fderiv ℝ (T.inward k.1) ((1 + S.eps (S.base k.1) * z.1.1, z.1.2), z.2) seedTaperNull
    linarith only [h1]
  have h1 := seedTaper_fderiv_comp_graph_radial hB.differentiableAt hG hnear
  have hw := (T.wave_good.reg.differentiableAt hp).hasFDerivAt
  have h2 : fderiv ℝ (fun q ↦ 1 / 2 * (1 + S.eps (S.base k.1) * T.wave k.1 q)) p ((1, 0), 0) =
      1 / 2 * (S.eps (S.base k.1) * seedTaperDir ((1, 0), 0) T.wave k.1 p) :=
    DFunLike.congr_fun (((hw.const_mul _).const_add 1).const_mul (1 / 2)).fderiv _
  have h3 : fderiv ℝ B p ((1, 0), 0) = S.eps (S.base k.1) := by
    rw [hB.fderiv]
    change S.eps (S.base k.1) * (1 : ℝ) = _
    rw [mul_one]
  rw [h2, h3] at h1
  have h4 : 2 * fderiv ℝ (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull)
      ((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) seedTaperNull =
        seedTaperDir ((1, 0), 0) T.wave k.1 p := by
    apply mul_left_cancel₀ he
    change S.eps (S.base k.1) * (2 * fderiv ℝ (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull)
      (seedTaperGraphMap B p) ((1, 0), 0)) = _
    linear_combination -2 * h1
  have h5 := SeedTaperAtlas.evalAt_eq_add T.wave_good.dirR h.inArg_mem hq
  have h6 : S.traceAt ε₀ (seedTaperDir ((1, 0), 0) T.wave) k q =
      -1 + S.traceAt ε₀ T.charge k q + S.eps (S.base k.1) * S.traceAt ε₀ T.slope k q :=
    T.slope_eq k.1 _ (trace_mem_dom T hq)
  rw [h4]
  change S.evalAt (seedTaperDir ((1, 0), 0) T.wave) (T.inArg ε₀) k q = _
  rw [h5, h6]
  simp only [Small.coeff, inArg]
  ring

/-- (4.9), the tilt of the moving graphs. -/
theorem Small.tilt_eq {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    1 + S.eps (S.base k.1) ^ 2 * T.rise ε₀ k q -
      1 / (1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q) -
        S.eps (S.base k.1) * seedTaperDir (seedTaperTimeDir S.time) (T.rise ε₀) k q +
          S.eps (S.base k.1) ^ 2 / 4 * (1 / 2 * ∑ a, (𝔸).rot a (T.rise ε₀) k q ^ 2) =
            -S.eps (S.base k.1) ^ 2 * (S.traceAt ε₀ T.gap k q +
              S.eps (S.base k.1) * moveTilt T ε₀ k q) := by
  have h0 := trace_mem_dom T hq
  have hdT : seedTaperDir (seedTaperTimeDir S.time) (T.rise ε₀) k q =
      S.evalAt (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) (outArg S) k q +
        S.eps (S.base k.1) * S.traceAt ε₀
          (seedTaperDir (seedTaperTimeDir S.time) T.correction) k q := by
    rw [h.dir_rise hq, SeedTaperAtlas.dir_traceAt T.lo_eq T.correction_good hq]
    have h1 : seedTaperDir (seedTaperTimeDir S.time) (outArg S) k q = 0 := by
      refine SeedTaperSlow.dir_fast (W := (𝔸).toSeedTaperWindow) (fun k z _ α β ↦ rfl)
        outArg_good.reg _ hq
    rw [SeedTaperAtlas.dir_evalAt_of_eq_zero T.outgoing_good outArg_good h.outArg_mem hq _ h1]
    change -(0 : ℝ) + _ + _ = _
    rw [neg_zero, zero_add]
    rfl
  have hrot (a : Plane) : (𝔸).rot a (T.rise ε₀) k q =
      S.traceAt ε₀ (S.rot a T.outgoing) k q + S.eps (S.base k.1) * rotRest T ε₀ a k q := by
    rw [h.rot_rise a hq, SeedTaperAtlas.evalAt_eq_add (T.outgoing_good.rot a) h.outArg_mem hq]
    simp only [rotRest, outArg]
    ring
  have hsum : 1 / 2 * ∑ a, (𝔸).rot a (T.rise ε₀) k q ^ 2 =
      1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2 + S.eps (S.base k.1) *
        (1 / 2 * ∑ a, (2 * S.traceAt ε₀ (S.rot a T.outgoing) k q * rotRest T ε₀ a k q +
          S.eps (S.base k.1) * rotRest T ε₀ a k q ^ 2)) := by
    have h1 (a : Plane) : (𝔸).rot a (T.rise ε₀) k q ^ 2 =
        S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2 + S.eps (S.base k.1) *
          (2 * S.traceAt ε₀ (S.rot a T.outgoing) k q * rotRest T ε₀ a k q +
            S.eps (S.base k.1) * rotRest T ε₀ a k q ^ 2) := by
      rw [hrot a]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hv1 : moveVelocity T ε₀ k q = S.traceAt ε₀ T.wave k q + S.eps (S.base k.1) *
      (T.rise ε₀ k q * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.wave))
        (T.inArg ε₀) k q) := by
    rw [moveVelocity, SeedTaperAtlas.evalAt_eq_add T.wave_good h.inArg_mem hq, inArg]
    ring
  have hv2 := SeedTaperAtlas.evalAt_eq_add_add T.wave_good h.inArg_mem hq
  have hs : S.traceAt ε₀ (seedTaperDir ((1, 0), 0) T.wave) k q =
      -1 + S.traceAt ε₀ T.charge k q + S.eps (S.base k.1) * S.traceAt ε₀ T.slope k q :=
    T.slope_eq k.1 _ h0
  rw [hs] at hv2
  have ho := SeedTaperAtlas.evalAt_eq_add_add T.outgoing_good.dirT h.outArg_mem hq
  have hos : S.traceAt ε₀ (seedTaperDir ((1, 0), 0)
      (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)) k q = S.traceAt ε₀ T.charge k q +
        S.eps (S.base k.1) * S.traceAt ε₀ T.outgoingSlope k q := T.outgoingSlope_eq k.1 _ h0
  rw [hos] at ho
  rw [ho] at hdT
  have hval : S.traceAt ε₀ T.wave k q -
      S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q =
        S.eps (S.base k.1) * S.traceAt ε₀ T.value k q := T.value_eq k.1 _ h0
  have hcor : S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.correction) k q =
      -(-S.traceAt ε₀ T.value k q - (S.traceAt ε₀ T.outgoing k q + T.shift) *
        S.traceAt ε₀ T.charge k q + S.traceAt ε₀ T.wave k q ^ 2 -
          1 / 4 * (1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2) -
            (S.traceAt ε₀ T.gap k q + S.eps (S.base k.1) * S.traceAt ε₀ T.mean k q)) :=
    T.dir_correction h0
  have hrise : T.rise ε₀ k q = -q.1.1 + (S.traceAt ε₀ T.outgoing k q +
      -(S.eps (S.base k.1) * q.1.1) * S.evalAt (seedTaperAvg 0
        (seedTaperDir ((1, 0), 0) T.outgoing)) (outArg S) k q) + T.shift +
          S.eps (S.base k.1) * S.traceAt ε₀ T.correction k q := by
    rw [rise, SeedTaperAtlas.evalAt_eq_add T.outgoing_good h.outArg_mem hq, outArg]
  have hvne : 1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (h.velocity_le k q hq)).ne'
  rw [hsum]
  exact seedTaper_tilt_algebra hvne hv1 hv2 hdT hval hcor hrise

/-- Section 4.1, (4.8) and (4.9): the moving graphs with the coefficients of the layer equation. -/
@[expose] def Small.graph : SeedTaperGraph h.coeff where
  rise := T.rise ε₀
  inward k := T.inward k.1
  rise_good := h.rise_good
  inward_smooth k q hq := by
    have h1 := T.inward_smooth k.1 _ (h.in_mem hq)
    exact graph_point_eq (T := T) k q ▸ h1
  speed_eq k q hq := h.dir_null_rise hq
  transport_eq _ _ _ _ := rfl
  curvature_eq k q hq := by
    have h0 := trace_mem_dom T hq
    have h1 (a : Plane) : (𝔸).rot a ((𝔸).rot a (T.rise ε₀)) k q =
        S.traceAt ε₀ (S.rot a (S.rot a T.outgoing)) k q +
          S.eps (S.base k.1) * rotRotRest T ε₀ a k q := by
      have ho := T.outgoing_good.rot a
      have hc := T.correction_good.rot a
      have h2 := SeedTaperAtlas.rot_congr (A := (𝔸)) (F := fun k q ↦
        S.evalAt (S.rot a T.outgoing) (outArg S) k q +
          S.eps (S.base k.1) * S.traceAt ε₀ (S.rot a T.correction) k q)
        (fun k q hq ↦ h.rot_rise a hq) a k hq
      have hg := h.out_good ho
      have hg' := hc.traceAt (hM := hM) (hhi := hhi) (hε₀ := hε₀) T.lo_eq
      have h3 := SeedTaperAtlas.rot_add (A := (𝔸)) hg.reg
        ((SeedTaperAtlas.Good.eps (𝔸)).mul hg').reg a hq
      have h4 := SeedTaperAtlas.rot_const_mul (A := (𝔸)) hg'.reg
        (fun k ↦ (𝔸).eps ((𝔸).base k)) a hq
      have h5 : (𝔸).rot a (outArg S) k q = 0 := by
        have h6 := SeedTaperAtlas.rot_eq_of_slow (A := (𝔸)) (F := outArg S)
          (fun _ _ _ _ _ ↦ rfl) outArg_good.reg a hq
        rw [h6, SeedTaperAtlas.slowRot]
        have h7 (d : Lift) (hd : d.1.1 = 0) : seedTaperDir d (outArg S (ε₀ := ε₀)) k q = 0 := by
          let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
          have h8 := DFunLike.congr_fun
            (((ℓ.hasFDerivAt (x := q)).const_mul (S.eps (S.base k.1))).neg.fderiv) d
          refine h8.trans ?_
          change -(S.eps (S.base k.1) * d.1.1) = 0
          rw [hd, mul_zero, neg_zero]
        rw [h7 _ rfl, h7 _ rfl, mul_zero, mul_zero, add_zero, mul_zero]
      refine h2.trans (h3.trans ((congrArg (fun x ↦
        (𝔸).rot a (S.evalAt (S.rot a T.outgoing) (outArg S)) k q + x) h4).trans ?_))
      rw [SeedTaperAtlas.rot_evalAt ho outArg_good h.outArg_mem hq a h5,
        SeedTaperAtlas.rot_traceAt T.lo_eq hc hq,
        SeedTaperAtlas.evalAt_eq_add (ho.rot a) h.outArg_mem hq]
      simp only [rotRotRest, outArg]
      change _ + S.eps (S.base k.1) * _ = _
      ring
    have h2 : -(1 / 4) * (1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a (S.rot a T.outgoing)) k q) =
        S.traceAt ε₀ T.charge k q + S.eps (S.base k.1) * S.traceAt ε₀ T.curvature k q :=
      T.curvature_eq k.1 _ h0
    simp only [Small.coeff, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = -4 * (_ + S.eps (S.base k.1) * _)
    linear_combination -4 * h2
  velocity_eq k q hq := by
    have h1 := T.inward_eq k.1 _ (h.in_mem hq)
    have h2 := graph_point_eq (T := T) k q
    change 2 * fderiv ℝ (T.inward k.1)
      (seedTaperGraphMap (fun q ↦ 1 + S.eps (S.base k.1) ^ 2 * T.rise ε₀ k q) q) seedTaperNull = _
    rw [← h2]
    exact h1
  slope_eq k q hq := by
    have h1 := h.slope_eq hq
    rw [graph_point_eq (T := T) k q] at h1
    exact h1
  tilt_eq k q hq := h.tilt_eq hq

end SeedTaperTraces

end NLW
