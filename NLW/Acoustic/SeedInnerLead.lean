module

public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Acoustic.SeedTaperSignGraph
public import NLW.Acoustic.SeedInnerControl
import NLW.Acoustic.SeedTaperSlice
import NLW.Acoustic.SeedTaperMeanRot
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the coefficients on the moving graphs

Section 4.1, (4.9). The function `(B - 1) / ε²` of the moving graphs, the normalized velocity, and
the remainder of the tilt without the trace of `T.mean` have explicit bounds for small `ε` on
bounded sets of radii. The bounds depend on the bounds of the traces in `SeedInnerBounds` and on the
bound of the radii, not on the length of the logarithmic interval. -/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

universe u v

namespace SeedTaperTraces

open SeedTaperAtlas

/-- Two derivatives with constant directions commute. -/
private theorem dir_comm {ι : Type u} {K : Type v} {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ}
    (hF : SeedTaperReg A.toSeedTaperWindow F) (d e : Lift) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir d (seedTaperDir e F) k q = seedTaperDir e (seedTaperDir d F) k q := by
  have hc := hF.contDiffAt hq
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) q := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ (d e : Lift) : seedTaperDir d (seedTaperDir e F) k q = fderiv ℝ (fderiv ℝ (F k)) q d e :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q hD.hasFDerivAt).fderiv d
  rw [h₁, h₁]
  exact (hc.isSymmSndFDerivAt (by simp)).eq d e

/-- The derivative in the first variable commutes with the scaled rotations. -/
private theorem dir_radial_rot {ι : Type u} {K : Type v} {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ}
    (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir ((1, 0), 0) (A.rot a F) k q = A.rot a (seedTaperDir ((1, 0), 0) F) k q := by
  have hc := hF.contDiffAt hq
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) q := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdir := (contDiffAt_rotDir (A := A) a k hq.1.2).differentiableAt (by simp)
  let e : Lift := ((1, 0), 0)
  -- The direction of the rotation does not depend on the first variable.
  have h₁ : fderiv ℝ (A.rotDir a k) q e = 0 := by
    have h₂ : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
      have h₃ := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q
      rwa [one_smul] at h₃
    have h₃ : HasFDerivAt (A.rotDir a k) (fderiv ℝ (A.rotDir a k) q) (q + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact hdir.hasFDerivAt
    have h₄ := h₃.comp_hasDerivAt (0 : ℝ) h₂
    have h₅ : (A.rotDir a k ∘ fun s : ℝ ↦ q + s • e) = fun _ ↦ A.rotDir a k q := by
      funext s
      have h₆ : (q + s • e).1.2 = q.1.2 := by
        change q.1.2 + s • (0 : ℝ × ℝ) = q.1.2
        rw [smul_zero, add_zero]
      unfold rotDir frame
      simp only [Function.comp_apply, h₆]
    rw [h₅] at h₄
    exact h₄.unique (hasDerivAt_const _ _)
  have h₂ : seedTaperDir e (A.rot a F) k q = fderiv ℝ (fderiv ℝ (F k)) q e (A.rotDir a k q) := by
    have h₃ := (hD.hasFDerivAt.clm_apply hdir.hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ fderiv ℝ (F k) p (A.rotDir a k p)) q e = _
    rw [h₃]
    change fderiv ℝ (F k) q (fderiv ℝ (A.rotDir a k) q e) + _ = _
    rw [h₁, map_zero, zero_add]
    rfl
  have h₃ : A.rot a (seedTaperDir e F) k q = fderiv ℝ (fderiv ℝ (F k)) q (A.rotDir a k q) e :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q hD.hasFDerivAt).fderiv (A.rotDir a k q)
  exact h₂.trans (((hc.isSymmSndFDerivAt (by simp)).eq _ _).trans h₃.symm)

section Pieces

variable {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1} {𝓡 : Set ℝ} {C : ℕ → ℝ} {G : K → Lift → ℝ}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀

/-- The trace of an averaged derivative. -/
private theorem trace_avg (hlo : ∀ k, S.lo k = -2) (hG : S.Good G) (h : S.SeedInnerTraceBound C G) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C (n + 1)) (S.traceAt ε₀ (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) G))) :=
  (h.dirR.controlled hlo hG.dirR).congr fun k q _ ↦ traceAt_avg _ k q

/-- The trace of the second difference quotient is one half of the second derivative. -/
private theorem trace_avg_avg (hlo : ∀ k, S.lo k = -2) (hG : S.Good G)
    (h : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ (seedTaperDir ((1, 0), 0) (seedTaperDir ((1, 0), 0) G)))) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ |(1 / 2 : ℝ)| * C n) (S.traceAt ε₀ (seedTaperAvg 0
      (seedTaperDir ((1, 0), 0) (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) G))))) := by
  refine (h.const_mul (1 / 2)).congr fun k q hq ↦ ?_
  rw [traceAt_avg]
  have hm : (((0, q.1.2), q.2) : Lift) ∈ S.dom k.1 := by
    refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩
  have h₁ := hG.dirR.reg.dir_avg (W := S.toSeedTaperWindow) 0 ((1, 0), 0) hm
  refine h₁.trans ?_
  have h₂ : seedTaperAvg 0 (seedTaperDir (seedTaperTangent ((1, 0), 0)) (seedTaperDir ((1, 0), 0) G)) k.1
      ((0, q.1.2), q.2) = 0 := by
    have h₃ : seedTaperDir (seedTaperTangent ((1, 0), 0)) (seedTaperDir ((1, 0), 0) G) = fun _ _ ↦ 0 :=
      funext fun k ↦ funext fun q ↦ map_zero (fderiv ℝ (seedTaperDir ((1, 0), 0) G k) q)
    rw [h₃]
    change ∫ t in (0 : ℝ)..1, t ^ 0 * (0 : ℝ) = 0
    simp only [mul_zero, intervalIntegral.integral_zero]
  rw [h₂, add_zero]
  change (1 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (0 + 1) * seedTaperDir ((1, 0), 0) (seedTaperDir ((1, 0), 0) G) k.1
    ((t * 0, q.1.2), q.2) = 1 / 2 * seedTaperDir ((1, 0), 0) (seedTaperDir ((1, 0), 0) G) k.1 ((0, q.1.2), q.2)
  simp only [mul_zero, zero_add, pow_one]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

/-- The trace of a rotation. -/
theorem seedInner_trace_rot (hlo : ∀ k, S.lo k = -2) (hG : S.Good G) (h : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ G))
    (a : Plane) : (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C (n + 1)) (S.traceAt ε₀ (S.rot a G)) :=
  (h.rot a).congr fun _ _ hq ↦ (rot_traceAt hlo hG hq a).symm

/-- The trace of the time derivative. -/
theorem seedInner_trace_dirT (hlo : ∀ k, S.lo k = -2) (hG : S.Good G) (h : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ G)) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C (n + 1)) (S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) G)) :=
  h.dirT.congr fun _ _ hq ↦ (dir_traceAt hlo hG hq (seedTaperTimeDir S.time)).symm

/-- The derivative in the first variable commutes with the time derivative and with the rotations at
`κ = 1`. -/
private theorem trace_dirR_comm (hlo : ∀ k, S.lo k = -2) (hG : S.Good G) :
    (∀ k, EqOn (S.traceAt ε₀ (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) G)) k)
      (S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) (seedTaperDir ((1, 0), 0) G)) k) ((𝔸).dom k)) ∧
    ∀ a, ∀ k, EqOn (S.traceAt ε₀ (seedTaperDir ((1, 0), 0) (S.rot a G)) k)
      (S.traceAt ε₀ (S.rot a (seedTaperDir ((1, 0), 0) G)) k) ((𝔸).dom k) := by
  have hm {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift} (hq : q ∈ (𝔸).dom k) : (((0, q.1.2), q.2) : Lift) ∈ S.dom k.1 := by
    refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩
  exact ⟨fun k q hq ↦ dir_comm hG.reg _ _ (hm hq), fun a k q hq ↦ dir_radial_rot hG.reg a (hm hq)⟩

variable (hs : T.Small M hi ε₀ hM hhi hε₀)
include hs

/-- A profile at the outgoing coordinate has the bounds of its trace, plus one. -/
theorem Small.seedInner_evalOut (hG : S.Good G) (h : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ G)) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C n + 1) (S.evalAt G (outArg S)) := by
  refine h.of_eqMod (hs.out_good hG) (EqMod.of_good_mul ((good_radius (𝔸)).neg.mul (hs.out_good (hG.dirR.avg 0))) fun k q hq ↦ ?_)
  rw [evalAt_eq_add hG hs.outArg_mem hq]
  change _ + -(S.eps (S.base k.1) * q.1.1) * _ = _ + S.eps (S.base k.1) * (-q.1.1 * _)
  ring

/-- A profile at the null coordinate of the graphs has the bounds of its trace, plus one. -/
theorem Small.seedInner_evalIn (hG : S.Good G) (h : (𝔸).SeedInnerControlled 𝓡 C (S.traceAt ε₀ G)) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C n + 1) (S.evalAt G (T.inArg ε₀)) := by
  refine h.of_eqMod (hs.in_good hG) (EqMod.of_good_mul (hs.rise_good.mul (hs.in_good (hG.dirR.avg 0))) fun k q hq ↦ ?_)
  rw [evalAt_eq_add hG hs.inArg_mem hq]
  change _ + S.eps (S.base k.1) * T.rise ε₀ k q * _ = _ + S.eps (S.base k.1) * (T.rise ε₀ k q * _)
  ring

private theorem inv_velocity : (𝔸).SeedInnerControlled 𝓡 (fun _ ↦ |(1 : ℝ)| + 1) fun k q ↦
    (1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q)⁻¹ := by
  have hg : (𝔸).Good fun k q ↦ (1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q)⁻¹ :=
    ((Good.const _ 1).add ((Good.eps _).mul hs.moveVelocity_good)).inv (c := 1 / 2) (by norm_num) hs.velocity_le
  refine (SeedInnerControlled.const 1).of_eqMod hg (EqMod.of_good_mul (hs.moveVelocity_good.mul hg).neg fun k q hq ↦ ?_)
  have h₁ : 1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs.velocity_le k q hq)).ne'
  have h₂ := mul_inv_cancel₀ h₁
  change _ = 1 + S.eps (S.base k.1) * -(moveVelocity T ε₀ k q * _)
  linear_combination h₂

variable {B : ℕ → ℝ} {c : ℝ} (hT : T.SeedInnerBounds B c)
include hT

/-- The function `(B - 1) / ε²` of the moving graphs, over a bounded set of radii. -/
theorem Small.seedInner_rise {ρ : ℝ} (hρ : ∀ r ∈ 𝓡, |r| ≤ ρ) :
    (𝔸).SeedInnerControlled 𝓡 (fun n ↦ ρ + 1 + (B n + 1) + B 0 + 1) (T.rise ε₀) := by
  have hlo := T.lo_eq
  have h₁ := hs.seedInner_evalOut T.outgoing_good (𝓡 := 𝓡) (hT.outgoing.controlled hlo T.outgoing_good)
  exact (((seedInnerControlled_radius hρ).neg.add h₁).add ((SeedInnerControlled.const T.shift).mono fun _ ↦ hT.shift)).add
    (T.correction_good.traceAt hlo).seedInnerControlled_eps_mul

theorem Small.seedInner_velocity : (𝔸).SeedInnerControlled 𝓡 (fun n ↦ B n + 1) (moveVelocity T ε₀) :=
  hs.seedInner_evalIn T.wave_good (hT.wave.controlled T.lo_eq T.wave_good)

private theorem rotRest_controlled {ρ : ℝ} (hρ : ∀ r ∈ 𝓡, |r| ≤ ρ) (a : Plane) : (𝔸).SeedInnerControlled 𝓡
    (fun n ↦ 2 ^ n * ((ρ + 1) * (B (n + 1 + 1) + 1)) + B (n + 1)) (rotRest T ε₀ a) := by
  have hlo := T.lo_eq
  have ho := T.outgoing_good
  have h₁ : (𝔸).SeedInnerControlled 𝓡 (fun n ↦ B (n + 1 + 1))
      (S.traceAt ε₀ (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (S.rot a T.outgoing)))) :=
    ((seedInner_trace_rot hlo ho.dirR (hT.outgoing.dirR.controlled hlo ho.dirR) a).congr
      ((trace_dirR_comm hlo ho).2 a)).congr fun k q _ ↦ traceAt_avg _ k q
  exact ((seedInnerControlled_radius hρ).neg.mul (hs.seedInner_evalOut ((ho.rot a).dirR.avg 0) h₁)).add
    (seedInner_trace_rot hlo T.correction_good (hT.correction.controlled hlo T.correction_good) a)

end Pieces

/-- Section 4.1, (4.9): the remainder of the tilt on the moving graphs is the trace of `T.mean`,
which has no angular dependence, plus a family with bounds `C` over the radii `|r| ≤ ρ`. The bounds
`C` depend on `ρ` and on the bounds `B` of the traces only. -/
theorem exists_seedInner_tilt (B : ℕ → ℝ) (ρ : ℝ) : ∃ C : ℕ → ℝ, ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K}
    {T : SeedTaperTraces S} {c M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1},
    T.SeedInnerBounds B c → T.Small M hi ε₀ hM hhi hε₀ → ∀ 𝓡 : Set ℝ, (∀ r ∈ 𝓡, |r| ≤ ρ) →
      ∃ G, (S.layer M hi ε₀ hM hhi hε₀).SeedInnerControlled 𝓡 C G ∧
        ∀ k q, moveTilt T ε₀ k q = S.traceAt ε₀ T.mean k q + G k q := by
  apply Exists.intro
  intro ι K S T c M hi ε₀ hM hhi hε₀ hT hs 𝓡 hρ
  refine ⟨fun k q ↦ moveTilt T ε₀ k q - S.traceAt ε₀ T.mean k q, ?_, fun k q ↦ by ring⟩
  have hlo := T.lo_eq
  have ho := T.outgoing_good
  have hw := T.wave_good
  have hr := seedInnerControlled_radius (S := S) (hM := hM) (hhi := hhi) (hε₀ := hε₀) hρ
  have hR := hs.seedInner_rise hT hρ
  have h₁ := hr.mul (hT.outgoingSlope.controlled hlo T.outgoingSlope_good)
  have h₂ := (hr.mul hr).mul (hs.seedInner_evalOut ((ho.dirT.dirR.avg 0).dirR.avg 0) (trace_avg_avg hlo ho.dirT
    ((seedInner_trace_dirT hlo ho.dirR.dirR (hT.outgoing.dirR.dirR.controlled hlo ho.dirR.dirR)).congr fun k q hq ↦ by
      have e₁ := (trace_dirR_comm (ε₀ := ε₀) (hM := hM) (hhi := hhi) (hε₀ := hε₀) hlo ho.dirR).1 k hq
      refine Eq.trans ?_ e₁
      have hm : ∀ᶠ p in 𝓝 (((0, q.1.2), q.2) : Lift), p ∈ S.dom k.1 := (S.isOpen_dom k.1).mem_nhds (by
        refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
        rw [hlo]
        exact ⟨by norm_num, S.hi_pos⟩)
      have e₂ : seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k.1 =ᶠ[𝓝 ((0, q.1.2), q.2)]
          seedTaperDir (seedTaperTimeDir S.time) (seedTaperDir ((1, 0), 0) T.outgoing) k.1 := by
        filter_upwards [hm] with p hp using dir_comm ho.reg _ _ hp
      exact congrArg (fun L : Lift →L[ℝ] ℝ ↦ L ((1, 0), 0)) e₂.fderiv_eq)))
  have h₃ := hR.mul (hT.slope.controlled hlo T.slope_good)
  have h₄ := (hR.mul hR).mul (hs.seedInner_evalIn ((hw.dirR.avg 0).dirR.avg 0) (trace_avg_avg hlo hw
    (hT.wave.dirR.dirR.controlled hlo hw.dirR.dirR)))
  have h₅ := (hT.charge.controlled (𝓡 := 𝓡) hlo T.charge_good).mul ((hT.correction.controlled hlo T.correction_good).sub
    (hr.mul (hs.seedInner_evalOut (ho.dirR.avg 0) (trace_avg hlo ho hT.outgoing))))
  have h₆ := hR.mul (hs.seedInner_evalIn (hw.dirR.avg 0) (trace_avg hlo hw hT.wave))
  have h₇ := ((hT.wave.controlled (𝓡 := 𝓡) hlo hw).const_mul 2).mul h₆
  have h₈ := (h₆.1.mul h₆.1).seedInnerControlled_eps_mul (𝓡 := 𝓡)
  have hv := hs.seedInner_velocity (𝓡 := 𝓡) hT
  have h₉ := ((hv.mul hv).mul hv).mul (inv_velocity hs)
  have h₀ := SeedInnerControlled.sum (Finset.univ : Finset Plane) fun a _ ↦
    (((seedInner_trace_rot hlo ho (hT.outgoing.controlled hlo ho) a).const_mul 2).mul (rotRest_controlled hs hT hρ a)).add
      ((rotRest_controlled hs hT hρ a).1.mul (rotRest_controlled hs hT hρ a).1).seedInnerControlled_eps_mul
  have h₀' : (S.layer M hi ε₀ hM hhi hε₀).SeedInnerControlled 𝓡 _ fun k q ↦ ∑ a, (2 * S.traceAt ε₀ (S.rot a T.outgoing) k q *
      rotRest T ε₀ a k q + S.eps (S.base k.1) * rotRest T ε₀ a k q ^ 2) :=
    h₀.congr fun k q _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [sq]
      rfl
  exact ((((((h₁.sub h₂).add h₃).add h₄).add h₅).sub (h₇.add h₈)).add h₉ |>.add
    ((h₀'.const_mul (1 / 2)).const_mul (1 / 4))).neg.congr fun k q _ ↦ by
      have he : (S.layer M hi ε₀ hM hhi hε₀).eps ((S.layer M hi ε₀ hM hhi hε₀).base k) = S.eps (S.base k.1) := rfl
      rw [moveTilt]
      beta_reduce
      rw [he]
      ring

end SeedTaperTraces

end NLW
