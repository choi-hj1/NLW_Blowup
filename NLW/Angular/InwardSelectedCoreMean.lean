module

public import NLW.Angular.InwardPacketMeanSign
public import NLW.Angular.InwardPacketCollarJets
public import NLW.Angular.InwardSelectedHeatTrace

import NLW.Angular.SlowSecond
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Inward packet core means

The chart mean extends to the boundary and agrees with the intrinsic mean
of the translated cubic graph.
-/

public section

open Set Filter Metric
open scoped ContDiff Interval Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

/-- Translating both phase variables preserves the normalized torus integral. -/
theorem angularMean_phase_translate {f : Plane → ℝ}
    (h₁ : ∀ t, Function.Periodic (fun s => f (s, t)) (2 * Real.pi))
    (h₂ : ∀ s, Function.Periodic (fun t => f (s, t)) (2 * Real.pi))
    (φ : Plane) : angularMean (fun θ => f (θ + φ)) = angularMean f := by
  have hshift {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
      (∫ t in (0 : ℝ)..2 * Real.pi, g (t + a)) = ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) a]
    simpa only [zero_add] using hg.intervalIntegral_add_eq a 0
  have hp : Function.Periodic (fun s : ℝ => ∫ t in (0 : ℝ)..2 * Real.pi, f (s, t))
      (2 * Real.pi) := fun s => by simp_rw [h₁ _ s]
  unfold angularMean
  change ((∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
    f (s + φ.1, t + φ.2)) / _) = _
  simp_rw [fun s : ℝ => hshift (h₂ (s + φ.1)) φ.2]
  rw [hshift hp φ.1]

/-- Smooth chart data and nonzero graph velocity make the signed mean
continuous, including at a chart boundary. -/
theorem continuous_inwardInitialGamma {J ε c : ℝ} {N Λ : ℕ}
    {R : Chart → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    Continuous (inwardInitialGamma J ε c N Λ R Q) := by
  let B := inwardInitialHeight ε c N Λ R Q
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hV : ContDiff ℝ ∞ (fun z => R (B z, z)) := hR.comp (hB.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have hr : ContDiff ℝ ∞ (fun z : Phase =>
      (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)) := by fun_prop
  have hf : ContDiff ℝ ∞ (inwardInitialRoundTilt J ε c N Λ R Q) := by
    show ContDiff ℝ ∞ (fun z => B z - 1 / R (B z, z) -
      fderiv ℝ B z (angularTime N, 0) / ε +
      ((fderiv ℝ B z (angularX N Λ, ε • (1, 0))) ^ 2 +
       (fderiv ℝ B z (angularY N Λ, ε • (0, 1))) ^ 2 -
        (J ^ 2)⁻¹ * (fderiv ℝ B z
          (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)) ^ 2) / (4 * ε ^ 2))
    exact ((hB.sub (contDiff_const.div hV hU)).sub
      ((hd.clm_apply contDiff_const).div_const _)).add
      (((((hd.clm_apply contDiff_const).pow 2).add ((hd.clm_apply contDiff_const).pow 2)).sub
        (contDiff_const.mul ((hd.clm_apply hr).pow 2))).div_const _)
  exact ((contDiff_inward_angularMean hf).continuous.div_const _).neg

/-- Both core inequalities extend from any open core to its closure. -/
theorem inwardInitialGamma_mem_Icc_of_mem_closure {J ε c b C : ℝ} {N Λ : ℕ}
    {R : Chart → ℝ} {Q : Phase → ℝ} {s : Set Plane} {x : Plane}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (h : ∀ y ∈ s, inwardInitialGamma J ε c N Λ R Q y ∈ Icc b C)
    (hx : x ∈ closure s) : inwardInitialGamma J ε c N Λ R Q x ∈ Icc b C :=
  closure_minimal (t := inwardInitialGamma J ε c N Λ R Q ⁻¹' Icc b C) h
    (isClosed_Icc.preimage (continuous_inwardInitialGamma hR hQ hH hU)) hx

/-- The signed mean of the translated cubic graph equals its chart mean.
The derivative in physical time is taken in the original torus phase, and
the angular energy is computed by the sphere rotation fields. -/
theorem inwardInitialGamma_eq_intrinsic_mean {J ε c : ℝ} {N Λ : ℕ}
    {R : Chart → ℝ} {Q : Phase → ℝ}
    (hε : ε ≠ 0) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q) (hRp : ∀ r, InwardPhasePeriodic (fun z => R (r, z)))
    (p s : UnitSphere) (hJ : 0 < J) (hs : J * dist s p < J) :
    let y := frameProjection p (J • (s : Space))
    let T := inwardInitialPhaseLift ε N Λ
    let A := fun (θ : Plane) (w : UnitSphere) =>
      T (frameProjection p (J • (w : Space))) + (θ, 0)
    let B := inwardInitialHeight ε c N Λ R Q
    let b := fun θ w => B (A θ w)
    inwardInitialGamma J ε c N Λ R Q y =
      -(angularMean (fun θ =>
        b θ s - 1 / R (b θ s, A θ s) -
          deriv (fun t : ℝ => b (θ + t • angularTime N) s) 0 / ε +
          (J ^ 2)⁻¹ / 8 * ∑ i : Fin 3, ∑ j : Fin 3,
            (sphereAngularDerivative i j (b θ) s) ^ 2) / ε ^ 2) := by
  intro y T A B b
  let f := fun θ => inwardInitialRoundTilt J ε c N Λ R Q (θ, y)
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hT (w : Plane) : (T w).2 = w := by
    have he := congrArg Prod.snd (inwardInitialPhaseLift_smul hε N Λ w)
    exact (smul_right_injective _ hε) he
  have hA (θ : Plane) : A θ s = (θ + (T y).1, y) := by
    change T y + (θ, 0) = _
    exact Prod.ext (add_comm _ _) (by simp [hT])
  have hBp : InwardPhasePeriodic B := by
    have hHp := inwardInitialCorrector_periodic ε c N Λ R Q
    exact ⟨fun z => by simp only [B, inwardInitialHeight, hQp.1 z, hHp.1 z],
      fun z => by simp only [B, inwardInitialHeight, hQp.2 z, hHp.2 z]⟩
  have hper {d : Phase} (h : Function.Periodic B d)
      (hr : ∀ r, Function.Periodic (fun z => R (r, z)) d) (z : Phase)
      (hd : d.2 = 0) :
      inwardInitialRoundTilt J ε c N Λ R Q (z + d) =
        inwardInitialRoundTilt J ε c N Λ R Q z := by
    unfold inwardInitialRoundTilt inwardRoundTilt
    change B (z + d) - 1 / R (B (z + d), z + d) - _ + _ = B z - 1 / R (B z, z) - _ + _
    have hderiv : fderiv ℝ B (z + d) = fderiv ℝ B z :=
      ContinuousLinearMap.ext fun v => periodic_fderiv_apply h v z
    simp only [Prod.snd_add, hd, add_zero, h z, hr (B z) z]
    change B z - 1 / R (B z, z) - fderiv ℝ B (z + d) _ / ε + _ = _
    rw [show fderiv ℝ (inwardInitialHeight ε c N Λ R Q) (z + d) = fderiv ℝ B z from hderiv]
  have hf₁ (t : ℝ) : Function.Periodic (fun a => f (a, t)) (2 * Real.pi) := fun a => by
    simpa only [f, Prod.mk_add_mk, add_zero] using hper hBp.1 (fun r => (hRp r).1) ((a, t), y) rfl
  have hf₂ (a : ℝ) : Function.Periodic (fun t => f (a, t)) (2 * Real.pi) := fun t => by
    simpa only [f, Prod.mk_add_mk, zero_add, add_zero] using
      hper hBp.2 (fun r => (hRp r).2) ((a, t), y) rfl
  have he (θ : Plane) :
      b θ s - 1 / R (b θ s, A θ s) -
        deriv (fun t : ℝ => b (θ + t • angularTime N) s) 0 / ε +
        (J ^ 2)⁻¹ / 8 * ∑ i : Fin 3, ∑ j : Fin 3,
          (sphereAngularDerivative i j (b θ) s) ^ 2 = f (θ + (T y).1) := by
    let z := (θ + (T y).1, y)
    have htime : deriv (fun t : ℝ => b (θ + t • angularTime N) s) 0 =
        fderiv ℝ B z (angularTime N, 0) := by
      have hline : (fun t : ℝ => b (θ + t • angularTime N) s) =
          fun t : ℝ => B (z + t • (angularTime N, (0 : Plane))) := by
        funext t
        dsimp only [b]
        rw [hA]
        simp only [z, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
        congr 2
        abel
      rw [hline]
      have hline' := (((hasDerivAt_id (0 : ℝ)).smul_const (angularTime N, (0 : Plane))).const_add z)
      have hB' := ((hB.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline'
        (by simp)
      simpa only [id, one_smul, Function.comp_def] using hB'.deriv
    have hphase (w : UnitSphere) :
        T (frameProjection p (J • (w : Space))) + (z - T y) = A θ w := by
      congr 1
      apply Prod.ext
      · change θ + (T y).1 - (T y).1 = θ
        exact add_sub_cancel_right _ _
      · change y - (T y).2 = 0
        rw [hT, sub_self]
    have hslope := inward_initial_round_slope_sq_eq_intrinsic hε hQ hH p s hJ hs
      (θ + (T y).1)
    dsimp only at hslope
    change _ = ε ^ 2 * (J ^ 2)⁻¹ * (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      (sphereAngularDerivative i j (fun w => B
        (T (frameProjection p (J • (w : Space))) + (z - T y))) s) ^ 2 at hslope
    simp_rw [hphase] at hslope
    rw [htime]
    simp only [f, inwardInitialRoundTilt, inwardRoundTilt]
    change b θ s - 1 / R (b θ s, A θ s) - _ + _ =
      B z - 1 / R (B z, z) - _ + _
    rw [show A θ s = z from hA θ, show b θ s = B z from congrArg B (hA θ), hslope]
    field_simp [hε]
    ring
  change -(angularMean f / ε ^ 2) = _
  simp_rw [he]
  rw [angularMean_phase_translate hf₁ hf₂]

private theorem core_norm_iteratedFDeriv_slice_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (θ x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y => f (θ, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (θ, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let g : Phase → ℝ := fun z => f ((θ, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y => f (θ, y)) = g ∘ L := by
    funext y
    change f (θ, y) = f (θ + 0, 0 + y)
    rw [add_zero, zero_add]
  rw [he, L.iteratedFDeriv_comp_right hg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left n (θ, 0) (L x)]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane)) (norm_nonneg _)).trans ?_
  rw [mul_one]
  simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, le_refl]

/-- The canceled trace and scaled radial collar budgets construct the smooth
corrector and control the velocity all along the cubic displacement. Taking
the order to be `n + 2` reserves the two orders needed by the round Laplacian. -/
theorem exists_uniform_inward_packet_cubic_segment_jets {ι : Type*}
    (ε c : ι → ℝ) {N Λ : ℕ} (hN : 0 < N) (R : ι → Chart → ℝ) (Q : ι → Phase → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hQp : ∀ i, InwardPhasePeriodic (Q i))
    (hRp : ∀ i r, InwardPhasePeriodic (fun z => R i (r, z)))
    (hc : ∃ C ≥ 0, ∀ i, |c i| ≤ C)
    (hQj : ∀ n, ∃ C ≥ 1, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q i) z‖ ≤ C)
    (hfit : ∀ i z, ε i * |Q i z + c i| ≤ 1)
    {b : ℝ} (hb : 0 < b)
    (hmargin : ∀ i r, |r| ≤ 1 → ∀ z, b ≤ R i (1 + ε i * r, z))
    (htrace : ∀ n, ∃ C ≥ 0, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y =>
      (R i (1, y) - (1 + ε i * fderiv ℝ (Q i) y (angularTime N, 0))) / ε i ^ 2) z‖ ≤ C)
    (hrad : ∀ n, ∃ C ≥ 0, ∀ i r, |r| ≤ 1 → ∀ z, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun p : Chart =>
        fderiv ℝ (R i) (1 + ε i * p.1, p.2) (1, 0)) (r, z)‖ ≤ C) :
    let H := fun i => inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)
    let A := fun i z => Q i z + c i + ε i * H i z
    (∀ i, ContDiff ℝ ∞ (H i) ∧ InwardPhasePeriodic (H i) ∧
      ∀ y, angularMean (fun θ => H i (θ, y)) = 0) ∧
    ∀ n, ∃ U ≥ 1, ∃ V ≥ 0, ∃ W ≥ 0, ∀ i, ε i * U ≤ 1 →
      (∀ z, b ≤ R i (inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i) z, z)) ∧
      ∀ x θ : Plane, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (fun y => A i (θ, y)) x‖ ≤ U ∧
        ‖iteratedFDeriv ℝ j (fun y => H i (θ, y)) x‖ ≤ W ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (fun y =>
          R i (1 + t * (ε i ^ 2 * A i (θ, y)), (θ, y)) - 1) x‖ ≤ V * ε i := by
  intro H A
  obtain ⟨hH, hHj⟩ := exists_uniform_inward_packet_initial_corrector ε c hN R Q hε hε₁ hR hQ
    hQp hRp hc hQj hfit hb hmargin htrace hrad
  refine ⟨fun i => ⟨(hH i).1, (hH i).2.1, fun y => ((hH i).2.2 y).1⟩, ?_⟩
  intro n
  choose K hK hKj using hHj
  let W := ∑ j ∈ Finset.range (n + 1), K j
  have hW : 0 ≤ W := Finset.sum_nonneg (fun j _ => hK j)
  have hHbound (i : ι) (z : Phase) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (H i) z‖ ≤ W :=
    (hKj j i z).trans (Finset.single_le_sum (fun k _ => hK k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨C, hC, hCj⟩ := hQj (n + 1)
  obtain ⟨Cc, hCc, hcb⟩ := hc
  obtain ⟨L, hL, hLj⟩ := htrace n
  obtain ⟨M, hM, hMj⟩ := hrad n
  let U := C + Cc + W
  let V₀ := L + ‖(angularTime N, (0 : Plane))‖ * C
  have hU : 1 ≤ U := by dsimp only [U]; linarith only [hC, hCc, hW]
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  refine ⟨U, hU, (2 : ℝ) ^ n * (U * ((n.factorial : ℝ) * M * U ^ n)) + V₀,
    by positivity, W, hW, fun i hi => ?_⟩
  have hAj (z : Phase) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (A i) z‖ ≤ U :=
    (norm_iteratedFDeriv_inward_initial_height_coefficient_le
      (abs_le.mpr ⟨by linarith only [hε i], hε₁ i⟩) (hQ i) j z (hH i).1
      (hCj i z j (hj.trans (Nat.le_succ _))) (hHbound i z j hj)).trans
      (by dsimp only [U]; gcongr; exact hcb i)
  have ht (z : Phase) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun y => R i (1, y) - 1) z‖ ≤ V₀ * ε i := by
    refine norm_iteratedFDeriv_inward_velocity_trace_sub_one_le (hε i) (hε₁ i) (hR i) (hQ i) N j z
      (hLj i z j hj) ?_
    refine (norm_iteratedFDeriv_clm_apply_const
      ((hQ i).fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hCj i z (j + 1) (Nat.succ_le_succ hj)) (norm_nonneg _)
  obtain ⟨_, hheight, hjets⟩ := inward_packet_cubic_segment_jets (N := N) (Λ := Λ) (c := c i)
    (a := 1 - ε i) (b := 1 + ε i) n (hε i) (hε₁ i) hU hM hi le_rfl le_rfl
    (hR i) (hQ i) (hH i).1 hAj ht (hMj i)
  have hAs : ContDiff ℝ ∞ (A i) :=
    ((hQ i).add contDiff_const).add (contDiff_const.mul (hH i).1)
  refine ⟨fun z => ?_, fun x θ j hj => ⟨
    (core_norm_iteratedFDeriv_slice_le hAs j θ x).trans (hAj (θ, x) j hj),
    (core_norm_iteratedFDeriv_slice_le (hH i).1 j θ x).trans (hHbound i (θ, x) j hj),
    hjets j hj x θ⟩⟩
  let r := (inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i) z - 1) / ε i
  have hr : |r| ≤ 1 := by
    rw [abs_div, abs_of_pos (hε i), div_le_iff₀ (hε i), one_mul, abs_le]
    exact ⟨by linarith only [(hheight z).1], by linarith only [(hheight z).2]⟩
  have he : 1 + ε i * r = inwardInitialHeight (ε i) (c i) N Λ (R i) (Q i) z := by
    dsimp only [r]
    field_simp [(hε i).ne']
    ring
  rw [← he]
  exact hmargin i r hr z

/-- For small enough epsilon the graph mean error and displaced heat trace
can be absorbed in the core margin. The heat discrepancy here is the
spherical one, and the upper bound uses the original rescaled correction. -/
theorem eventually_inward_packet_core_gamma_bounds
    {N Λ : ℕ} {aStar Benv CF Cflat Cr Ccurv Cd Cs : ℝ}
    (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (haStar : 0 < aStar) (hCs : 0 ≤ Cs)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * Benv / aStar ≤ Λ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {J D d c Gb : ℝ} (P : InwardPacketData N Λ aStar J D d),
        1 ≤ D → 12 * D ≤ J →
        ∀ {G R : Chart → ℝ} {Q : Phase → ℝ} {U : Space → ℝ} {H₀ : Plane → ℝ},
          ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ U →
          ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
          (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) → InwardPhasePeriodic Q →
          (∀ r, InwardPhasePeriodic (fun z => R (r, z))) →
          (∀ r, InwardPhasePeriodic (fun z => G (r, z))) →
          (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
          ∀ k (y : UnitSphere), dist y (P.centers k) ≤ 3 * D / J →
            let s := (Λ : ℝ) ^ 2 * N
            let ℓ := (aStar / 16) / s
            let x := frameProjection (P.centers k) (J • (y : Space))
            let W := fun w => angularMean (fun θ =>
              G (inwardInitialHeight ε c N Λ R Q (θ, w), (θ, w))) -
                (Gb + ε ^ 2 * (H₀ w + c / 2))
            ContDiff ℝ 2 H₀ →
            H₀ =ᶠ[𝓝 x] (fun z => U (J⁻¹ • frameChart (P.centers k) J z)) →
            (∀ w, (fun θ => Q (θ, w)) =
              angularPotential N (245760 * P.envelope k w / s)) →
            ‖iteratedFDeriv ℝ 1 (P.envelope k) x‖ ≤ Benv →
            |s * P.correction y| ≤ CF →
            let height := inwardInitialHeight ε c N Λ R Q
            let R₁ := fun z : Chart => fderiv ℝ R z (1, 0)
            let V (Y : Phase) (w : Plane) := angularMean (fun θ =>
              R (height (θ, w), (θ, w)) * fderiv ℝ height (θ, w) Y)
            let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
            let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
            |angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, x) *
                R₁ (height (θ, x), (θ, x))) / ε ^ 2 -
                  inwardInitialGamma 0 ε c N Λ R Q x| ≤ Cflat * ε →
            |inwardInitialTangentialHessianError 0 ε c N Λ R Q x| ≤ Cflat * ε →
            |(fderiv ℝ (V Y₁) x (1, 0) + fderiv ℝ (V Y₂) x (0, 1)) / (2 * ε ^ 3) -
                inwardLeadingFluxDiv N Λ Q x / 2| ≤ Cflat * ε →
            |angularMean (fun θ => inwardInitialFlatModelResidual ε ℓ N Λ G R
                (height (θ, x), (θ, x))) / ε ^ 2| ≤ Cr * ε →
            |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x -
                inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q x| ≤ Ccurv * ε →
            |inwardRoundLaplacian J 1 W x (1, 0) (0, 1) x / (2 * ε ^ 2)| ≤
              Cd * ε ^ (59 / 64 : ℝ) →
            (∀ z : UnitSphere, |P.correction z -
              (J ^ 2)⁻¹ * sphereLaplacian (fun w : UnitSphere => U w) z| ≤
                Cs * ε ^ (1 / 256 : ℝ)) →
            inwardInitialGamma J ε c N Λ R Q x ∈
              Icc ((aStar / 4) / s) (((245760 : ℝ) ^ 3 / 2 + CF / 2 + aStar / 2) / s) := by
  obtain ⟨K, hK, hchart⟩ := exists_inward_heatTrace_chart_jet_bound 0
  let s := (Λ : ℝ) ^ 2 * N
  have hΛp : 0 < (Λ : ℝ) := Nat.cast_pos.mpr (zero_lt_four.trans_le hΛ)
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := mul_pos (sq_pos_of_pos hΛp) hNp
  filter_upwards [eventually_inward_packet_mean_error_budget haStar hs
    (3 * Cflat + Cr + Ccurv) Cd (K * Cs),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hsmall hε
  intro J D d c Gb P hD hDJ G R Q U H₀ hG hR hQ hU hH hGR hQp hRp hGp hpos k y hy s' ℓ x W
    hH₀ heq hform henv hCF height R₁ V Y₁ Y₂ hn hh hf hr hk hdisp hword
  have hmean : |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x| ≤
      (3 * Cflat + Cr + Ccurv) * ε := by
    have hm := norm_iteratedFDeriv_inward_initial_graph_mean_error_le
      (J := J) (ℓ := ℓ) (n := 0) (C := Cflat) (Cr := Cr) (Ck := Ccurv)
      hε hG hR hQ hH hGR hQp hRp hGp hpos x
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hm
    exact hm hn hh hf hr hk
  let F := fun z => P.correction (J⁻¹ • frameChart (P.centers k) J z)
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hdist : J * dist y (P.centers k) < J := by
    have h := (le_div_iff₀ hJ).mp hy
    rw [mul_comm] at h
    linarith only [h, hD, hDJ]
  have hhem : J • (y : Space) ∈ frameChartHemisphere (P.centers k) J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ (P.centers k) (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hF : F x = P.correction y := by
    dsimp only [F, x]
    rw [frameChart_frameProjection hhem, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  have hb : 0 ≤ Cs * ε ^ (1 / 256 : ℝ) := mul_nonneg hCs (Real.rpow_nonneg hε.le _)
  have hj := hchart P.radius_ge_one hD hDJ hb (P.centers k) P.correction_smooth hU
    (fun w hw z => by
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      simpa only [scaledSphereWord] using hword z) y hy
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hj
  have hL : inwardRoundLaplacian J 1 H₀ x (1, 0) (0, 1) x =
      inwardRoundLaplacian J 1 (fun z => U (J⁻¹ • frameChart (P.centers k) J z)) x (1, 0) (0, 1) x := by
    have hD₁ := heq.fderiv (𝕜 := ℝ)
    have hD₂ (v : Plane) :
        graphSecond H₀ x v =
          graphSecond (fun z => U (J⁻¹ • frameChart (P.centers k) J z)) x v := by
      exact congrArg (fun L : Plane →L[ℝ] ℝ => L v)
        (hD₁.fun_comp (fun L : Plane →L[ℝ] ℝ => L v)).fderiv_eq
    unfold inwardRoundLaplacian
    rw [hD₂ (1, 0), hD₂ (0, 1), hD₂ x, hD₁.eq_of_nhds]
  have hheat : |inwardRoundLaplacian J 1 H₀ x (1, 0) (0, 1) x - F x| ≤
      (K * Cs) * ε ^ (1 / 256 : ℝ) := by
    rw [hL, abs_sub_comm, mul_assoc]
    exact hj
  exact P.inward_initial_gamma_bounds (Gb := Gb) hN hΛ haStar hlarge hε hG hR hQ hH hGR
    hQp hRp hGp hpos hH₀ k y hy hform henv hCF hF hmean hdisp hheat hsmall

/-- A strict core point has a chart neighborhood on the matching disk with
the same chordal cutoff. -/
theorem eventually_inward_packet_core_chart {J D : ℝ}
    (hD : 0 < D) (hDJ : 12 * D ≤ J) (p y : UnitSphere) (hy : dist y p < 3 * D / J) :
    let x := frameProjection p (J • (y : Space))
    ∀ᶠ w in 𝓝 x, w ∈ frameChartDisk J ∧ frameChartPlanarNorm w ≤ 5 * D ∧
      dist (frameChartDirection p J w) p ≤ 3 * D / J := by
  intro x
  have hJ : 0 < J := by linarith only [hD, hDJ]
  have hchord : J * dist y p < 3 * D := by
    rw [mul_comm]
    exact (lt_div_iff₀ hJ).mp hy
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rw [dist_sphereDilation hJ]
    linarith only [hchord, hD, hDJ]
  have hdist : dist (frameChart p J x) (J • (p : Space)) < 3 * D := by
    rw [frameChart_frameProjection hhem]
    exact (dist_sphereDilation hJ y p).trans_lt hchord
  have hx : x ∈ frameChartDisk J := frameProjection_mem_disk hhem
  have hc : ContinuousAt (frameChart p J) x :=
    (contDiffAt_frameChart (n := ∞) p hx).continuousAt
  filter_upwards [(hc.dist continuousAt_const).eventually_lt continuousAt_const hdist]
    with w hw
  have hn := frameChart_planarNorm_le_chord p J w
  rw [← dist_eq_norm] at hn
  have hd : w ∈ frameChartDisk J := hn.trans_lt (hw.trans (by linarith only [hD, hDJ]))
  refine ⟨hd, hn.trans (hw.le.trans (by linarith only [hD])), ?_⟩
  have hdir : J • (frameChartDirection p J w : Space) = frameChart p J w := by
    change J • (sphereNormalize (frameChart p J w) : Space) = _
    rw [coe_sphereNormalize_frameChart p hJ hd.le, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  have he := dist_sphereDilation hJ (frameChartDirection p J w) p
  change dist (J • (frameChartDirection p J w : Space)) (J • (p : Space)) =
    J * dist (frameChartDirection p J w) p at he
  rw [hdir] at he
  apply (le_div_iff₀ hJ).mpr
  rw [mul_comm, ← he]
  exact hw.le

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ ε : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- The raw collar jets yield the selected history's displaced round
Laplacian bound on the cubic graph. The radial integration uses the collar
through two more slow orders than the order of the output estimate. -/
theorem History.exists_inward_displaced_heatTrace_laplacian_le_rpow_of_collar
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hslow : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤ C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (hfast : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) {U Vr V₀ Hbound : ℝ} (hU : 1 ≤ U) (hVr : 0 ≤ Vr) (hV₀ : 0 ≤ V₀)
    (hHbound : 0 ≤ Hbound) :
    ∃ C ≥ 0, ∀ u (k : Fin (P u).count) (x : Plane) {K c₀ : ℝ} (Gb : ℝ → ℝ)
      {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}, 4 ≤ K →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      let A := incidentLabels hN hΛ
      let H := inwardInitialCorrector (ε u) c₀ N Λ R Q
      let B := inwardInitialHeight (ε u) c₀ N Λ R Q
      let Z := fun z => Q z + c₀ + ε u * H z
      let F := fun y => angularMean (fun θ => G (B (θ, y), (θ, y))) -
        (Gb 1 + ε u ^ 2 * (chartMatchingSlow P (S u M) k 0 y + c₀ / 2))
      ContDiff ℝ ∞ H →
      (∀ᶠ y in 𝓝 x, y ∈ frameChartDisk (J u) ∧ frameChartPlanarNorm y ≤ 5 * D u ∧
        dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤ 3 * D u / J u) →
      (∀ θ : Plane, ∀ᶠ y in 𝓝 x, G (1, (θ, y)) =
        (S u M).physicalPotential (P u) A M (ε u) K Gb
          (1, J u • (frameChartDirection ((P u).centers k) (J u) y : Space),
            θ - ((Λ : ℝ) / (A.P : ℝ) / ε u) • y)) →
      ε u * U ≤ 1 →
      (∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j Z z‖ ≤ U) →
      (∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j (fun y => R (1, y) - 1) z‖ ≤ V₀ * ε u) →
      (∀ r, |r| ≤ 1 → ∀ z, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j (fun p : Chart =>
        fderiv ℝ R (1 + ε u * p.1, p.2) (1, 0)) (r, z)‖ ≤ Vr) →
      (∀ θ : Plane, ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j H (θ, x)‖ ≤ Hbound) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian (J u) 1 F y (1, 0) (0, 1) y / (2 * ε u ^ 2)) x‖ ≤
        C * ε u ^ (59 / 64 : ℝ) := by
  let V := (2 : ℝ) ^ (n + 2) * (U * (((n + 2).factorial : ℝ) * Vr * U ^ (n + 2))) + V₀
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  obtain ⟨C, hC, htrace⟩ := History.exists_inward_displaced_heatTrace_laplacian_le_rpow
    P hist ha₀ ha hD hJ hε hε₁ hscale hslow hheat hfast n (zero_le_one.trans hU) hV hHbound
  refine ⟨C, hC, ?_⟩
  intro u k x K c₀ Gb G R Q hK hG hR hQ hGR hQm A H B Z F hH hchart hphys hfit hZj htrace₀ hrad hHj
  obtain ⟨_, _, hseg⟩ := inward_packet_cubic_segment_jets (N := N) (Λ := Λ) (c := c₀)
    (a := 1 - ε u) (b := 1 + ε u) (n + 2) (hε u) (hε₁ u) hU hVr hfit le_rfl le_rfl
    hR hQ hH hZj htrace₀ hrad
  have hZ : ContDiff ℝ ∞ Z :=
    (hQ.add contDiff_const).add (contDiff_const.mul hH)
  exact htrace u k x Gb hK hG hR hQ hGR hQm hH hchart hphys
    (fun j hj θ => (core_norm_iteratedFDeriv_slice_le hZ j θ x).trans (hZj (θ, x) j hj))
    (fun j hj θ => hseg j hj x θ)
    (fun j hj θ => (core_norm_iteratedFDeriv_slice_le hH j θ x).trans (hHj θ j hj))

/-- The cutoff chart trace of a slow history coefficient is smooth at the
matching slice, including when that slice is the endpoint of the slab. -/
theorem chartMatchingSlow_contDiff
    (u : ι) (T : InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
    (ha : a u ≤ 1) (k : Fin (P u).count) (m : ℕ) :
    ContDiff ℝ ∞ (chartMatchingSlow P T k m) := by
  have h := contDiffOn_inwardChartSlowPotential ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (T.slow () m).smooth)
  exact Complex.reCLM.contDiff.comp
    (h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ha, mem_univ x⟩))

/-- The heat coefficient in the history's displaced mean is the pullback of
the same ambient slow trace on a neighborhood of the closed packet core. -/
theorem chartMatchingSlow_eventuallyEq_core
    (u : ι) (T : InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
    (k : Fin (P u).count) (m : ℕ) (hD : 0 < D u) (hDJ : 12 * D u ≤ J u)
    (y : UnitSphere) (hy : dist y ((P u).centers k) ≤ 3 * D u / J u) :
    let x := frameProjection ((P u).centers k) (J u • (y : Space))
    chartMatchingSlow P T k m =ᶠ[𝓝 x] fun z =>
      (T.slow () m).value (1, (J u)⁻¹ • frameChart ((P u).centers k) (J u) z) := by
  intro x
  let pₖ := (P u).centers k
  have hJ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have hchord : J u * dist y pₖ ≤ 3 * D u := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp hy
  have hhem : J u • (y : Space) ∈ frameChartHemisphere pₖ (J u) := by
    apply mem_frameChartHemisphere_of_dist_lt hJ pₖ (sphereDilation hJ y)
    rw [dist_sphereDilation hJ]
    linarith only [hchord, hD, hDJ]
  have hx : frameChartPlanarNorm x < 5 * D u := by
    have hc := frameChart_planarNorm_le_chord pₖ (J u) x
    rw [← dist_eq_norm, frameChart_frameProjection hhem] at hc
    have hle := hc.trans ((dist_sphereDilation hJ y pₖ).trans_le hchord)
    linarith only [hle, hD]
  have hc : Continuous frameChartPlanarNorm := by
    unfold frameChartPlanarNorm
    fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with z hz
  change ((inwardPlanarCutoffFiveSix hD z : ℂ) *
    ((T.slow () m).value (1, (J u)⁻¹ • frameChart pₖ (J u) z) : ℂ)).re = _
  rw [inwardPlanarCutoffFiveSix_eq_one hD hz.le, Complex.ofReal_one, one_mul, Complex.ofReal_re]

/-- The packet potential built from the physical extension has the local
radius-one matching required by the displaced heat estimate. -/
theorem inwardPacketInitialPotential_eventuallyEq_history
    (u : ι) (T : InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
    (k : Fin (P u).count) (e K : ℝ) (r : ℕ) (ha : a u ≤ 1) (hD : 0 < D u)
    (g Gb : ℝ → ℝ) (V : Plane × ℝ × Space → ℝ)
    (hV : EqOn V (fun z : Plane × ℝ × Space =>
      T.physicalPotential (P u) (incidentLabels hN hΛ) r e K Gb
        (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)))
    {x : Plane} (hx : frameChartPlanarNorm x < 3 * D u)
    (θ : Plane) :
    let ρ := (Λ : ℝ) / ((incidentLabels hN hΛ).P : ℝ) / e
    ∀ᶠ y in 𝓝 x, inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ g V (1, (θ, y)) =
      T.physicalPotential (P u) (incidentLabels hN hΛ) r e K Gb (1,
        frameChart ((P u).centers k) (J u) y, θ - ρ • y) := by
  intro ρ
  have h := inwardPacketInitialPotential_eventuallyEq_core (J := J u) hD ((P u).centers k) ρ g V
    (z := (1, (θ, x))) hx
  have hc : ContinuousAt (fun y : Plane => ((1 : ℝ), (θ, y))) x :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  filter_upwards [hc.eventually h] with y hy
  change inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ g V (1, (θ, y)) =
    V (θ - ρ • y, 1, (J u)⁻¹ • frameChart ((P u).centers k) (J u) y) at hy
  rw [hy, hV (show (θ - ρ • y, (1 : ℝ), (J u)⁻¹ • frameChart ((P u).centers k) (J u) y) ∈
    univ ×ˢ (Ici (a u) ×ˢ univ) from ⟨mem_univ _, ha, mem_univ _⟩)]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans_le (P u).radius_ge_one).ne', one_smul]

end InwardSequenceStage

/-- Every point in the closed chordal core is approached in the chart by
points in the strict core. Radial contraction in the chart decreases the
chord length, including at the boundary of the core. -/
theorem frameProjection_mem_closure_inward_core {J r : ℝ} (hJ : 0 < J) (hr : 0 < r)
    (hrJ : r < J) (p y : UnitSphere) (hy : dist y p ≤ r / J) :
    frameProjection p (J • (y : Space)) ∈ closure
      {w | dist (frameChart p J w) (J • (p : Space)) < r} := by
  let x := frameProjection p (J • (y : Space))
  have hchord : J * dist y p ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp hy
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rw [dist_sphereDilation hJ]
    exact hchord.trans_lt hrJ
  have hx : frameChartPlanarNorm x ≤ J := (frameProjection_mem_disk hhem).le
  have hdist : dist (frameChart p J x) (J • (p : Space)) ≤ r := by
    rw [frameChart_frameProjection hhem]
    exact (dist_sphereDilation hJ y p).trans_le hchord
  let s := {w | dist (frameChart p J w) (J • (p : Space)) < r}
  by_cases hx₀ : x = 0
  · apply subset_closure
    change dist (frameChart p J x) (J • (p : Space)) < r
    rwa [hx₀, frameChart_zero p hJ.le, dist_self]
  have hq (w : Plane) (hw : frameChartPlanarNorm w ≤ J) :
      ‖frameChart p J w - J • (p : Space)‖ ^ 2 =
        2 * J * (J - projectionChartHeight J !₂[w.1, w.2]) := by
    rw [norm_frameChart_sub_center_sq]
    nlinarith only [projection_chart_sphere_identity hw]
  have himage : (fun t : ℝ => t • x) '' Ioo 0 1 ⊆ s := by
    rintro _ ⟨t, ht, rfl⟩
    have hn : frameChartPlanarNorm (t • x) = t * frameChartPlanarNorm x := by
      change ‖(!₂[(t • x).1, (t • x).2] : EuclideanSpace ℝ (Fin 2))‖ = _
      rw [show (!₂[(t • x).1, (t • x).2] : EuclideanSpace ℝ (Fin 2)) =
          t • (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) by
            apply PiLp.ext
            intro i
            fin_cases i <;> rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hnorm : ‖x‖ ≤ frameChartPlanarNorm x := by
      rw [Prod.norm_def]
      exact max_le (PiLp.norm_apply_le (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) 0)
        (PiLp.norm_apply_le (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) 1)
    have hp : 0 < frameChartPlanarNorm x :=
      (norm_pos_iff.mpr hx₀).trans_le hnorm
    have hlt : frameChartPlanarNorm (t • x) < frameChartPlanarNorm x := by
      rw [hn]
      exact mul_lt_of_lt_one_left hp ht.2
    have hh : projectionChartHeight J !₂[x.1, x.2] <
        projectionChartHeight J !₂[(t • x).1, (t • x).2] := by
      apply Real.sqrt_lt_sqrt
      · exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      · exact sub_lt_sub_left
          ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt) _
    have hc : ‖frameChart p J (t • x) - J • (p : Space)‖ <
        ‖frameChart p J x - J • (p : Space)‖ := by
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hq _ (hlt.le.trans hx), hq _ hx]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left hh J) (mul_pos (by norm_num) hJ)
    change dist (frameChart p J (t • x)) (J • (p : Space)) < r
    rw [dist_eq_norm] at hdist ⊢
    exact hc.trans_le hdist
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have ht : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hAt : ContinuousAt (fun t : ℝ => t • x) 1 := ht.continuousAt
  have h := mem_closure_image hAt h1
  simpa only [id, one_smul] using closure_mono himage h

/-- The chart phase lift restores the original physical angle by the common
incident phase translation. -/
theorem inwardInitialPhaseLift_eq_phase_translation {ε : ℝ} (hε : ε ≠ 0) (N Λ : ℕ) (x : Plane) :
    inwardInitialPhaseLift ε N Λ x = (((Λ : ℝ) / (10 * (N : ℝ)) / ε) • x, x) := by
  apply smul_right_injective _ hε
  change ε • inwardInitialPhaseLift ε N Λ x = ε • (((Λ : ℝ) / (10 * (N : ℝ)) / ε) • x, x)
  rw [inwardInitialPhaseLift_smul hε]
  change (_, _) = (ε • (((Λ : ℝ) / (10 * (N : ℝ)) / ε) • x), ε • x)
  rw [smul_smul, mul_comm ε, div_mul_cancel₀ _ hε]
  apply Prod.ext
  · ext <;> simp [angularX, angularY, smul_eq_mul, mul_comm]
  · rfl

/-- On the closed core the chart tilt mean is the physical cubic graph's
mean with the untranslated physical velocity and the intrinsic spherical
slope. The cutoff is identically one at the projected point. -/
theorem inwardInitialGamma_eq_physical_core_mean
    {J D ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0) (hD : 0 < D) (hDJ : 4 * D < J)
    (p y : UnitSphere) (hy : dist y p ≤ 3 * D / J)
    {Gb : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {Q : Phase → ℝ}
    (hGb : ContDiff ℝ ∞ Gb) (hV : ContDiff ℝ ∞ V) (hQ : ContDiff ℝ ∞ Q)
    (hQp : InwardPhasePeriodic Q)
    (hp₁ : ∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (hp₂ : ∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) :
    let ρ := (Λ : ℝ) / (10 * (N : ℝ)) / ε
    let R := inwardPacketInitialVelocity p J D ρ Gb V
    let H := inwardInitialCorrector ε c N Λ R Q
    let x := frameProjection p (J • (y : Space))
    let B := inwardInitialHeight ε c N Λ R Q
    let b := fun (θ : Plane) (w : UnitSphere) =>
      let z := frameProjection p (J • (w : Space))
      B (θ + ρ • z, z)
    ContDiff ℝ ∞ H →
    inwardInitialGamma J ε c N Λ R Q x =
      -(angularMean (fun θ =>
        b θ y - 1 / (2 * fderiv ℝ V (θ, b θ y, (y : Space)) (0, 1, 0)) -
          deriv (fun t : ℝ => b (θ + t • angularTime N) y) 0 / ε +
          (J ^ 2)⁻¹ / 8 * ∑ i : Fin 3, ∑ j : Fin 3,
            (sphereAngularDerivative i j (b θ) y) ^ 2) / ε ^ 2) := by
  intro ρ R H x B b hH
  have hJ : 0 < J := by linarith only [hD, hDJ]
  have hchord : J * dist y p ≤ 3 * D := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp hy
  have hshort : J * dist y p < J := hchord.trans_lt (by linarith only [hD, hDJ])
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hlift : frameChart p J x = J • (y : Space) := frameChart_frameProjection hhem
  have hx : frameChartPlanarNorm x ≤ 3 * D := by
    have hb := frameChart_planarNorm_le_chord p J x
    rw [← dist_eq_norm, hlift] at hb
    exact hb.trans ((dist_sphereDilation hJ y p).trans_le hchord)
  have hp := inwardPacketInitialVelocity_periodic p hD hDJ ρ hGb hV hp₁ hp₂
  let A := fun (θ : Plane) (w : UnitSphere) =>
    inwardInitialPhaseLift ε N Λ (frameProjection p (J • (w : Space))) + (θ, (0 : Plane))
  have he := inwardInitialGamma_eq_intrinsic_mean hε hQ hH hQp hp p y hJ hshort
  change inwardInitialGamma J ε c N Λ R Q x =
    -(angularMean (fun θ =>
      B (A θ y) - 1 / R (B (A θ y), A θ y) -
        deriv (fun t : ℝ => B (A (θ + t • angularTime N) y)) 0 / ε +
        (J ^ 2)⁻¹ / 8 * ∑ i : Fin 3, ∑ j : Fin 3,
          (sphereAngularDerivative i j (fun w => B (A θ w)) y) ^ 2) / ε ^ 2) at he
  have hphase : A = fun (θ : Plane) (w : UnitSphere) =>
      let z := frameProjection p (J • (w : Space))
      (θ + ρ • z, z) := by
    funext θ w
    dsimp only [A]
    rw [inwardInitialPhaseLift_eq_phase_translation hε, Prod.mk_add_mk, add_zero, add_comm _ θ]
  rw [hphase] at he
  have hvel (θ : Plane) : R (b θ y, (θ + ρ • x, x)) =
      2 * fderiv ℝ V (θ, b θ y, (y : Space)) (0, 1, 0) := by
    dsimp only [R]
    rw [inwardPacketInitialVelocity_eq hD hDJ p ρ hGb hV]
    change (1 - inwardSpatialTaper D x) * (2 * deriv Gb (b θ y)) +
      inwardSpatialTaper D x * (2 * fderiv ℝ V
        (θ + ρ • x - ρ • x, b θ y, J⁻¹ • frameChart p J x) (0, 1, 0)) = _
    rw [inwardSpatialTaper_eq_one hD hx, sub_self, zero_mul, one_mul, zero_add,
      add_sub_cancel_right, hlift, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  change inwardInitialGamma J ε c N Λ R Q x =
    -(angularMean (fun θ =>
      b θ y - 1 / R (b θ y, (θ + ρ • x, x)) -
        deriv (fun t : ℝ => b (θ + t • angularTime N) y) 0 / ε +
        (J ^ 2)⁻¹ / 8 * ∑ i : Fin 3, ∑ j : Fin 3,
          (sphereAngularDerivative i j (b θ) y) ^ 2) / ε ^ 2) at he
  simpa only [hvel] using he

/-- The strict-core estimates apply at the projected points of the closed
chordal core, with the same constants. -/
theorem inwardInitialGamma_mem_Icc_on_closed_core
    {J r ε c lo hi : ℝ} {N Λ : ℕ} {R : Chart → ℝ} {Q : Phase → ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hrJ : r < J) (p y : UnitSphere) (hy : dist y p ≤ r / J)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (hcore : ∀ w, dist (frameChart p J w) (J • (p : Space)) < r →
      inwardInitialGamma J ε c N Λ R Q w ∈ Icc lo hi) :
    inwardInitialGamma J ε c N Λ R Q (frameProjection p (J • (y : Space))) ∈ Icc lo hi :=
  inwardInitialGamma_mem_Icc_of_mem_closure hR hQ hH hU hcore
    (frameProjection_mem_closure_inward_core hJ hr hrJ p y hy)

end NLW
