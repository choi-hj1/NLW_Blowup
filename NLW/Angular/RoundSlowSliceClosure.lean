module

public import NLW.Angular.RoundSlowTameMass
public import NLW.Angular.RoundSlowNonlinearEnergy

import all NLW.Angular.RoundSlowCauchy
import NLW.Angular.SourceTime
import NLW.Angular.LowTransfer
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closing the nonlinear round slow energy estimate on a trial prefix -/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

private theorem area_word_eq_physical (J : ℝ) (v : Word) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    roundSlowAreaNorm J (scaledAngularWord J v f) = roundPhysicalWordL2 J v hf := by
  rw [roundSlowAreaNorm_scaledAngularWord J v hf, roundPhysicalWordL2_eq_localSquareNorm]

private theorem physicalSobolev_le_card {J e : ℝ} {m : ℕ} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ v : Word, v.length ≤ m → roundPhysicalWordL2 J v hf ≤ e) :
    roundPhysicalSobolev J m hf ≤ (roundPhysicalWords m).card * e := by
  unfold roundPhysicalSobolev
  calc
    _ ≤ ∑ _ ∈ roundPhysicalWords m, e :=
      Finset.sum_le_sum fun v hv => h v (mem_roundPhysicalWords.mp hv)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem coefficientSplits_length_le {m : ℕ} (v : Word) (hv : v.length ≤ m) :
    ((rotationCoefficientSplits v).length : ℝ) ≤ 2 ^ m := by
  have hcount (p : Word) : (rotationCoefficientSplits p).length + 1 = 2 ^ p.length := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      simp only [rotationCoefficientSplits, List.length_cons, List.length_append,
        List.length_map, pow_succ]
      omega
  have hb : (rotationCoefficientSplits v).length ≤ 2 ^ v.length := by
    rw [← hcount]
    omega
  exact_mod_cast hb.trans (Nat.pow_le_pow_right (by decide) hv)

/-- An ambient polynomial curve has polynomial time derivative at every
interior time, using closedness for pointwise convergence of difference quotients. -/
theorem deriv_mem_roundPolynomialSpace {n : ℕ} {t : ℝ} {w : ℝ → Space → ℝ}
    (htrial : ∀ᶠ s in 𝓝 t, w s ∈ roundPolynomialSpace n)
    (hd : ∀ x, DifferentiableAt ℝ (fun s => w s x) t) :
    (fun x => deriv (fun s => w s x) t) ∈ roundPolynomialSpace n := by
  let V := roundPolynomialSpace n
  let : FiniteDimensional ℝ V := by
    unfold V roundPolynomialSpace
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hlim : Tendsto (fun s : ℝ => (s - t)⁻¹ • (w s - w t)) (𝓝[≠] t)
      (𝓝 (fun x => deriv (fun s => w s x) t)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, slope_fun_def_field,
      div_eq_mul_inv, mul_comm] using (hd x).hasDerivAt.tendsto_slope
  have ht : t ∈ {s : ℝ | w s ∈ V} := mem_of_mem_nhds htrial
  apply (Submodule.isClosed_of_finiteDimensional V).mem_of_tendsto hlim
  exact (htrial.filter_mono nhdsWithin_le_nhds).mono fun s hs =>
    V.smul_mem _ (V.sub_mem hs ht)

/-- The projected slice equation controls the lower-order time velocity, the
mass commutator, and the reaction with constants uniform in degree and radius.
Here the ambient perturbation has a globally nonzero total velocity. -/
theorem exists_roundSlow_slice_estimates (m : ℕ) (hm : 8 ≤ m)
    (H L : ℝ) (hH : 1 ≤ H) (hL : 0 ≤ L) :
    ∃ δ C D B : ℝ, 0 < δ ∧ 0 < C ∧ 0 ≤ D ∧ 0 ≤ B ∧
      ∀ {n : ℕ} {J ε c₀ t r r' e F : ℝ} {w u g S : Space → ℝ}
        (hJ : 4 ≤ J) (ht : 0 < t) (htmax : t ≤ 3 / 2)
        (hw : ContDiff ℝ ∞ w) (hu : u ∈ roundPolynomialSpace n)
        (hg : ContDiff ℝ ∞ g) (hS : ContDiff ℝ ∞ S)
        (hr : 1 / 2 ≤ r) (hR : ∀ x, r + w x ≠ 0)
        (htrap : ∀ x : UnitSphere, 1 / 2 ≤ r + w x)
        (hspeed : ‖r'‖ ≤ L) (he₀ : 0 ≤ e) (hF₀ : 0 ≤ F)
        (hsmall : H * e ≤ δ * t) (hone : H * e ≤ 1)
        (hwE : roundPhysicalSobolev J m hw ≤ H * e)
        (hgE : ∀ v : Word, 0 < v.length → v.length ≤ m + 1 →
          roundPhysicalWordL2 J v hg ≤ H * e)
        (hSE : roundPhysicalSobolev J m hS ≤ F),
        let A := fun x => outgoingSlowA ε c₀ t (r + w x)
        let hA : ContDiff ℝ ∞ A :=
          (((contDiff_const.div (contDiff_const.add hw) hR).sub contDiff_const).add
            contDiff_const).sub contDiff_const
        let hQ : ContDiff ℝ ∞ (roundSlowReaction r r' w) :=
          (contDiff_const.div ((contDiff_const.add hw).mul contDiff_const)
            (fun x => mul_ne_zero (hR x) (by linarith only [hr]))).mul hw
        let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
        let hLap := (contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ))).mul
          (contDiff_sphericalLaplaceAt hg)
        (∀ x : UnitSphere, t / 2 ≤ A x) →
        (roundPolynomialTrial n).starProjection
          (roundSphereL2 ((hA.mul hu₀).add hLap).continuous) =
          (roundPolynomialTrial n).starProjection (roundSphereL2 (hS.add hQ).continuous) →
        t * roundPhysicalSobolev J (m - 1) hu₀ ≤ C * (e + F) ∧
        (∀ v : Word, v.length + 2 ≤ m - 1 → ∀ x : UnitSphere,
          |scaledAngularWord J v u x| ≤ 134 * C * (e + F) / t) ∧
        (∀ v : Word, v.length ≤ m →
          roundSlowAreaNorm J (roundSlowMassCommutator J v A u) ≤
            D * e * ((e + F) / t)) ∧
        (∀ v : Word, v.length ≤ m →
          roundSlowAreaNorm J (scaledAngularWord J v (roundSlowReaction r r' w)) ≤
            B * ‖r'‖ * e) := by
  obtain ⟨δ, C₀, hδ, hC₀, hvel⟩ :=
    exists_roundPolynomialTrial_slow_velocity_tame m (by omega) L hL
  obtain ⟨K, hK, hInv⟩ := exists_roundSlow_reciprocal_tame m (by omega)
  obtain ⟨B₀, hB₀, hreact⟩ := exists_roundSlow_reaction_tame m (by omega)
  let C := C₀ * H
  let D := (2 : ℝ) ^ m * (135 * K * H * C)
  let B := B₀ * H
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hC : 0 < C := mul_pos hC₀ (zero_lt_one.trans_le hH)
  have hK₀ : 0 ≤ K := by linarith only [hK]
  refine ⟨δ, C, D, B, hδ, hC, by dsimp [D]; positivity, mul_nonneg hB₀ hH₀, by
    intro n J ε c₀ t r r' e F w u g S hJ ht htmax hw hu hg hS hr hR htrap
      hspeed he₀ hF₀ hsmall hone hwE hgE hSE A hA hQ hu₀ hLap hpos he
    have hW (v : Word) (hv : v.length ≤ m) :
        roundPhysicalWordL2 J v hw ≤ H * e :=
      (roundPhysicalWordL2_le_sobolev J hw hv).trans hwE
    have huE : t * roundPhysicalSobolev J (m - 1) hu₀ ≤ C * (e + F) := by
      refine (hvel (ε := ε) (c₀ := c₀) hJ ht htmax hw hu hg hS hr hR htrap
        hspeed (hwE.trans hsmall) hwE hgE hpos he).trans (by
          calc
            _ ≤ C₀ * (H * e + F) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hSE _) hC₀.le
            _ ≤ C₀ * (H * e + H * F) :=
              mul_le_mul_of_nonneg_left (add_le_add_right
                (le_mul_of_one_le_left hF₀ hH) _) hC₀.le
            _ = _ := by dsimp only [C]; ring)
    let U := C * (e + F) / t
    have hU₀ : 0 ≤ U := by dsimp only [U]; positivity
    have hU (v : Word) (hv : v.length ≤ m - 1) : roundPhysicalWordL2 J v hu₀ ≤ U :=
      (roundPhysicalWordL2_le_sobolev J hu₀ hv).trans
        ((le_div_iff₀ ht).mpr (by rwa [mul_comm]))
    have hUsup (v : Word) (hv : v.length + 2 ≤ m - 1) (x : UnitSphere) :
        |scaledAngularWord J v u x| ≤ 134 * U := by
      simpa only [Real.norm_eq_abs] using
        norm_scaledAngularWord_le_roundPhysicalL2 hJ v hu₀
          (fun p hp => hU p (hp.trans hv)) x
    obtain ⟨hI₂, hIsup⟩ := hInv hJ hw hR htrap hone hW
    have hword (v : Word) (hv : 0 < v.length) :
        scaledAngularWord J v A = scaledAngularWord J v (fun x => (r + w x)⁻¹) :=
      scaledAngularWord_outgoingSlowA_add hw hR J ε c₀ t v hv
    let hI : ContDiff ℝ ∞ (fun x => (r + w x)⁻¹) := (contDiff_const.add hw).inv hR
    have hA₂ (v : Word) (hv : 0 < v.length) (hmv : v.length ≤ m) :
        roundSlowAreaNorm J (scaledAngularWord J v A) ≤ K * (H * e) := by
      rw [hword v hv, area_word_eq_physical J v hI]
      exact hI₂ v hv hmv
    have hAsup (v : Word) (hv : 0 < v.length) (hmv : v.length ≤ m - 2) (x : UnitSphere) :
        |scaledAngularWord J v A x| ≤ K * (H * e) := by
      rw [hword v hv, ← Real.norm_eq_abs]
      exact hIsup v hv (by omega) x
    have hKE : 0 ≤ K * (H * e) := by positivity
    refine ⟨huE, by
      intro v hv x
      exact (hUsup v hv x).trans_eq (by dsimp only [U]; ring), by
      intro v hv
      have hc := roundSlowAreaNorm_massCommutator_le hA hu₀ hKE hKE
        (mul_nonneg (by norm_num) hU₀) hU₀ hAsup hA₂
        (fun p hp => hUsup p (by omega)) (fun p hp => by
          rw [area_word_eq_physical J p hu₀]
          exact hU p (by omega)) hv
      refine hc.trans ((mul_le_mul_of_nonneg_right (coefficientSplits_length_le v hv)
        (add_nonneg (mul_nonneg hKE hU₀) (mul_nonneg hKE (mul_nonneg (by norm_num) hU₀)))).trans_eq (by
          dsimp only [D, U]
          ring)), by
      intro v hv
      rw [area_word_eq_physical J v hQ]
      refine (roundPhysicalWordL2_le_sobolev J hQ hv).trans
        ((hreact hJ hw hr hR htrap (hwE.trans hone)).trans (by
          calc
            _ ≤ B₀ * (‖r'‖ * (H * e)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hwE (norm_nonneg _)) hB₀
            _ = _ := by dsimp only [B]; ring))⟩⟩


private noncomputable def positiveVelocity (z : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (8 * z - 2) * (z - 1 / 4)

private theorem contDiff_positiveVelocity : ContDiff ℝ ∞ positiveVelocity :=
  contDiff_const.add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))

private theorem positiveVelocity_pos (z : ℝ) : 0 < positiveVelocity z := by
  unfold positiveVelocity
  by_cases h : (1 / 4 : ℝ) ≤ z
  · exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h)))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [le_of_not_ge h]),
      zero_mul, add_zero]
    norm_num

private theorem positiveVelocity_eq {z : ℝ} (hz : 3 / 8 ≤ z) : positiveVelocity z = z := by
  unfold positiveVelocity
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hz]), one_mul]
  ring

private theorem eventually_rpow_lt {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ p < d := by
  have ht : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hp.ne'] at h
  exact ht.eventually (gt_mem_nhds hd)

private theorem roundSphereL2_eq_toLp {f : Space → ℝ} (hf : Continuous f)
    (F : C(UnitSphere, ℝ)) (h : ∀ x : UnitSphere, f x = F x) :
    roundSphereL2 hf = ContinuousMap.toLp 2 sphereProb ℝ F := by
  unfold roundSphereL2
  congr 1
  ext x
  exact h x

private theorem sphere_eq_of_roundSphereL2_eq {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : roundSphereL2 hf = roundSphereL2 hg) :
    ∀ x : UnitSphere, f x = g x := by
  let : sphereProb.IsOpenPosMeasure := by
    unfold sphereProb
    apply Measure.isOpenPosMeasure_smul
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have he : (roundSphereL2 hf : UnitSphere → ℝ) =ᵐ[sphereProb] roundSphereL2 hg := by
    rw [h]
  have hae := (coe_roundSphereL2 hf).symm.trans (he.trans (coe_roundSphereL2 hg))
  exact congrFun (Measure.eq_of_ae_eq hae
    (hf.comp continuous_subtypeVal) (hg.comp continuous_subtypeVal))

private theorem sphere_word_eq (J : ℝ) (v : Word) {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x : UnitSphere, f x = g x) (x : UnitSphere) :
    scaledAngularWord J v f x = scaledAngularWord J v g x := by
  have hfg : (fun y : UnitSphere => f y) = fun y : UnitSphere => g y := funext h
  exact congrFun ((scaledSphereWord_restrict J v hf).symm.trans
    ((congrArg (scaledSphereWord J v) hfg).trans (scaledSphereWord_restrict J v hg))) x

/-- Two spare rotation orders give pointwise control of the perturbation
directly from the trapped kinetic energy. -/
theorem abs_roundSlow_velocity_word_le_energy {m : ℕ} {J t : ℝ}
    {A w g : ℝ → Space → ℝ} (hJ : 4 ≤ J) (ht : 0 < t)
    (hA : Continuous (A t)) (hw : ContDiff ℝ ∞ (w t)) (hg : ContDiff ℝ ∞ (g t))
    (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    (v : Word) (hv : v.length + 2 ≤ m) (x : UnitSphere) :
    |scaledAngularWord J v (w t) x| ≤ 268 * √(roundSlowProjectedEnergy J m A w g t / t) := by
  have hb := norm_scaledAngularWord_le_roundPhysicalL2 hJ v hw
    (B := 2 * √(roundSlowProjectedEnergy J m A w g t / t))
    (fun p hp => by
      rw [← area_word_eq_physical J p hw]
      exact roundSlowAreaNorm_word_le_energy ht hA hw hg hpos (hp.trans hv)) x
  rw [Real.norm_eq_abs] at hb
  exact hb.trans_eq (by ring)

/-- Under the nonlinear energy trap the actual projected round slow system
strictly improves its normalized energy at the endpoint of every trapped
prefix. The initial perturbation is the projected cutoff datum and the additive
source is the fixed cutoff source. The smallness threshold is independent of
the degree, sphere radius, and prefix endpoint. -/
theorem eventually_roundSlowProjectedEnergy_lt_of_trap
    {m : ℕ} (hm : 8 ≤ m) {R₀ ν K V N : ℝ}
    (hR₀ : 1 ≤ R₀) (hν : 0 < ν) (hK : 0 ≤ K) (hV : 0 ≤ V) (hN : 0 ≤ N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J c₀ : ℝ} {n : ℕ} (_hJ : 4 ≤ J)
      {f S : Space → ℝ} (hf : ContDiff ℝ ∞ f) (_hS : ContDiff ℝ ∞ S),
      (∀ v : Word, v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) ≤ N * ε ^ (2 + ν)) →
      (∀ v : Word, v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => S (x : Space))) ≤ N * ε ^ (2 + ν)) →
      ∀ b ∈ Icc (ε ^ 2 * R₀) (3 / 2 : ℝ),
        ∀ {r : ℝ → ℝ} {w g : ℝ → Space → ℝ},
        ContDiff ℝ ∞ r → ∀ hw : ContDiff ℝ ∞ (Function.uncurry w),
        ContDiff ℝ ∞ (Function.uncurry g) →
        let a := ε ^ 2 * R₀
        let A t x := outgoingSlowA ε c₀ t (r t + w t x)
        (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
          roundSphereL2 (contDiff_roundSlow_time_slice a hw).continuous →
        (∀ x : UnitSphere, g a x = 0) →
        (∀ x : UnitSphere, A a x ≤ 2 * a) →
        (∀ t ∈ Icc a b, 1 / 2 ≤ r t ∧ |deriv r t| ≤ V * ε ^ 2 / t ∧
          |outgoingSlowA ε c₀ t (r t) - t| ≤
            K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) →
        (∀ t ∈ Icc a b, (∀ x : UnitSphere, 1 / 2 ≤ r t + w t x ∧ t / 2 ≤ A t x) ∧
          √(roundSlowProjectedEnergy J m A w g t / t) ≤ ε ^ (2 + ν / 2)) →
        (∀ t ∈ Ioo a b, w t ∈ roundPolynomialSpace n) →
        (∀ t ∈ Ioo a b, ∀ x : UnitSphere,
          deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x) →
        (∀ t ∈ Ioo a b, ∃ l F : C(UnitSphere, ℝ),
          (∀ x : UnitSphere, l x = A t x * deriv (fun s => w s x) t +
            ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x) ∧
          (∀ x : UnitSphere, F x = S x + deriv r t / ((r t + w t x) * r t) * w t x) ∧
          (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ l) =
            (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ F)) →
        √(roundSlowProjectedEnergy J m A w g b / b) < ε ^ (2 + ν / 2) := by
  let c : ℝ := (roundSlowWords m).card
  let k : ℝ := (roundPhysicalWords m).card
  let H := 2 * (k + 1)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hH : 1 ≤ H := by dsimp only [H]; linarith only [hk]
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨δ, C, D, B, hδ, hC, hD, hB, hslice⟩ := exists_roundSlow_slice_estimates m hm H V hH hV
  let P : ℝ := 268
  let T := 1 + k * N
  let U := 134 * C * T
  let M := 4 * (V + U) + (K + 4 * P)
  let D' := D * T
  let B' := B * V
  let C' := 2 * c * (M + D' + B')
  let N' := (√(2 * c) + 2 * c) * N
  have hP : 0 ≤ P := by norm_num [P]
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD' : 0 ≤ D' := mul_nonneg hD hT
  have hB' : 0 ≤ B' := mul_nonneg hB hV
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hN' : 0 ≤ N' := by dsimp only [N']; positivity
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hε₁,
    eventually_rpow_lt (half_pos hν) (div_pos (lt_min hδ zero_lt_one) hH₀),
    eventually_outgoing_slow_normalized_energy_lt hR₀ hC' hN' hν]
    with ε hε hεlt hsmall himprove
  intro J c₀ n hJ f S hf hS hdata hcut
  let a := ε ^ 2 * R₀
  let F := k * (N * ε ^ (2 + ν))
  have hεp : 0 < ε := hε
  have ha : 0 < a := mul_pos (sq_pos_of_pos hεp) (zero_lt_one.trans_le hR₀)
  have hεa : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have hpw : 0 ≤ ε ^ (2 + ν) := Real.rpow_nonneg hεp.le _
  have hNε : 0 ≤ N * ε ^ (2 + ν) := mul_nonneg hN hpw
  have hF : 0 ≤ F := mul_nonneg hk hNε
  have hpw' : ε ^ (2 + ν) ≤ ε ^ 2 := by
    rw [Real.rpow_add hεp, Real.rpow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hεp.le hεlt.le hν.le)
  have hhalf : ε ^ (2 + ν / 2) = ε ^ 2 * ε ^ (ν / 2) := by
    rw [Real.rpow_add hεp, Real.rpow_two]
  have hsmall' : H * ε ^ (ν / 2) ≤ min δ 1 :=
    (mul_comm H _).le.trans ((lt_div_iff₀ hH₀).mp hsmall).le
  have hSE : roundPhysicalSobolev J m hS ≤ F :=
    physicalSobolev_le_card hS fun v hv => by
      rw [roundPhysicalWordL2_eq_localSquareNorm J v hS]
      exact hcut v hv
  have hsource (v : Word) (hv : v.length ≤ m) :
      roundSlowAreaNorm J (scaledAngularWord J v S) ≤ N * ε ^ (2 + ν) := by
    rw [roundSlowAreaNorm_scaledAngularWord J v hS]
    exact hcut v hv
  obtain ⟨p, hp, hproj, hinit⟩ :=
    exists_roundPolynomialTrial_initial_energy_le (n := n) ha hNε hf hdata
  intro b hb r w g hr hw hg a' A hwproj hg₀ hA₀ href htrap htrial hpot hprojEq
  have hw₀ := sphere_eq_of_roundSphereL2_eq (contDiff_roundSlow_time_slice a hw).continuous
    (contDiff_of_mem_roundPolynomialSpace hp).continuous (hwproj.symm.trans hproj)
  let R t x := r t + w t x
  let Z t x := positiveVelocity (R t x)
  let W t x := Z t x - r t
  let A₀ t x := outgoingSlowA ε c₀ t (r t + W t x)
  let Q t x := deriv r t / ((r t + W t x) * positiveVelocity (r t))
  let E := roundSlowProjectedEnergy J m A₀ w g
  have hR : ContDiff ℝ ∞ (Function.uncurry R) := (hr.comp contDiff_fst).add hw
  have hZ : ContDiff ℝ ∞ (Function.uncurry Z) := contDiff_positiveVelocity.comp hR
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := hZ.sub (hr.comp contDiff_fst)
  have hRW : ContDiff ℝ ∞ (Function.uncurry fun t x => r t + W t x) :=
    (hr.comp contDiff_fst).add hW
  have hRWn (s : ℝ) (x : Space) : r s + W s x ≠ 0 := by
    have heq : r s + W s x = Z s x := by dsimp only [W]; ring
    rw [heq]
    exact (positiveVelocity_pos _).ne'
  have hAc : ContDiff ℝ ∞ (Function.uncurry A₀) :=
    (((contDiff_const.div hRW (fun z => hRWn z.1 z.2)).sub contDiff_const).add
      contDiff_fst).sub contDiff_const
  have hrd : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have hQc : ContDiff ℝ ∞ (Function.uncurry Q) :=
    (hrd.comp contDiff_fst).div
      (hRW.mul (contDiff_positiveVelocity.comp (hr.comp contDiff_fst)))
      (fun z => mul_ne_zero (hRWn z.1 z.2) (positiveVelocity_pos _).ne')
  have hWlocal (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      W t =ᶠ[𝓝 (x : Space)] w t := by
    have hx : 3 / 8 < R t x := by
      have hh := (htrap t ht).1 x
      dsimp only [R]
      linarith only [hh.1]
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_roundSlow_time_slice t hR).continuous).mem_nhds hx] with y hy
    have hy' : 3 / 8 < R t y := hy
    change positiveVelocity (r t + w t y) - r t = w t y
    rw [positiveVelocity_eq hy'.le]
    ring
  have hAeq (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) : A₀ t x = A t x := by
    change outgoingSlowA ε c₀ t (r t + W t x) = outgoingSlowA ε c₀ t (r t + w t x)
    rw [(hWlocal t ht x).eq_of_nhds]
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) : t / 2 ≤ A₀ t x :=
    (hAeq t ht x).symm ▸ ((htrap t ht).1 x).2
  have hEeq (t : ℝ) (ht : t ∈ Icc a b) : E t = roundSlowProjectedEnergy J m A w g t := by
    unfold E roundSlowProjectedEnergy
    apply Finset.sum_congr rfl
    intro v _
    apply integral_congr_ae
    exact .of_forall fun x => by
      dsimp only
      rw [hAeq t ht x]
  have hEn (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ E t :=
    roundSlowProjectedEnergy_nonneg fun x =>
      (div_nonneg (ha.trans_le ht.1).le (by norm_num)).trans (hpos t ht x)
  have hQt (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      (fun z => Q t z * w t z) =ᶠ[𝓝 (x : Space)] roundSlowReaction (r t) (deriv r t) (W t) := by
    have hr' : 3 / 8 ≤ r t := by linarith only [(href t ht).1]
    filter_upwards [hWlocal t ht x] with y hy
    change deriv r t / ((r t + W t y) * positiveVelocity (r t)) * w t y =
      deriv r t / ((r t + W t y) * r t) * W t y
    rw [positiveVelocity_eq hr', hy]
  have heq (t : ℝ) (ht : t ∈ Ioo a b) :
      let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A₀ t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection
            (roundSphereL2 (hS.add ((contDiff_roundSlow_time_slice t hQc).mul
              (contDiff_roundSlow_time_slice t hw))).continuous) := by
    intro u
    have hcU : ContDiff ℝ ∞ u := by
      simpa only [iteratedDeriv_one] using contDiff_roundSlow_time_slice t
        (contDiff_uncurry_iteratedDeriv_time hw 1)
    have hleft := ((contDiff_roundSlow_time_slice t hAc).mul hcU).add
      ((contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ))).mul
        (contDiff_sphericalLaplaceAt (contDiff_roundSlow_time_slice t hg)))
    have hright := hS.add ((contDiff_roundSlow_time_slice t hQc).mul
      (contDiff_roundSlow_time_slice t hw))
    obtain ⟨l, Fₜ, hl, hFₜ, hp⟩ := hprojEq t ht
    have hti := Ioo_subset_Icc_self ht
    refine ⟨hleft.continuous, by
      rw [roundSphereL2_eq_toLp hleft.continuous l (fun x => by
        rw [hl x, hAeq t hti x]),
        roundSphereL2_eq_toLp hright.continuous Fₜ (fun x => by
          rw [hFₜ x]
          change S x + Q t x * w t x = _
          rw [(hQt t hti x).eq_of_nhds]
          unfold roundSlowReaction
          rw [(hWlocal t hti x).eq_of_nhds])]
      exact hp⟩
  have hinit' : √(E a / a) ≤ N' * ε ^ (2 + ν) := by
    have hai : a ∈ Icc a b := ⟨le_rfl, hb.1⟩
    have htrace : E a = roundSlowProjectedEnergy J m A₀ (fun _ => p) (fun _ _ => 0) a := by
      unfold E roundSlowProjectedEnergy
      apply Finset.sum_congr rfl
      intro v _
      apply integral_congr_ae
      exact .of_forall fun x => by
        dsimp only
        rw [sphere_word_eq J v (contDiff_roundSlow_time_slice a hw)
          (contDiff_of_mem_roundPolynomialSpace hp) hw₀ x]
        unfold roundSlowGradientSq
        simp_rw [sphere_word_eq J _ (contDiff_roundSlow_time_slice a hg)
          contDiff_const hg₀ x]
    rw [htrace]
    have hi := hinit (w := fun _ => p) (g := fun _ _ => 0)
      (contDiff_roundSlow_time_slice a hAc).continuous
      (fun x => (hAeq a hai x).trans_le (hA₀ x)) rfl rfl
    exact hi.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 2 * c by positivity) :
        √(2 * c) ≤ √(2 * c) + 2 * c) hNε).trans_eq (by dsimp only [N']; ring))
  rw [← hEeq b ⟨hb.1, le_rfl⟩]
  apply himprove b hb (E := E) (E' := deriv E)
    (continuous_roundSlowProjectedEnergy hAc hw hg).continuousOn hEn
  · intro t ht
    exact (hasDerivAt_roundSlowProjectedEnergy (m := m) hAc hw hg
      (hS.add ((contDiff_roundSlow_time_slice t hQc).mul (contDiff_roundSlow_time_slice t hw)))
      (htrial t ht) (hpot t ht) (heq t ht)).differentiableAt.hasDerivAt
  · exact hinit'
  · intro t ht
    let e := √(E t / t)
    let u x := deriv (fun s => w s x) t
    have he₀ : 0 ≤ e := Real.sqrt_nonneg _
    have hti := Ioo_subset_Icc_self ht
    have ht₀ := ha.trans ht.1
    have htmax := ht.2.le.trans hb.2
    have het : e ≤ ε ^ (2 + ν / 2) := by
      simpa only [e, hEeq t hti] using (htrap t hti).2
    have heε : e ≤ ε ^ 2 := het.trans (by
      rw [hhalf]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (Real.rpow_le_one hεp.le hεlt.le (half_pos hν).le))
    have hbudget : H * e ≤ ε ^ 2 * min δ 1 := by
      calc
        _ ≤ H * ε ^ (2 + ν / 2) := mul_le_mul_of_nonneg_left het hH₀.le
        _ = ε ^ 2 * (H * ε ^ (ν / 2)) := by rw [hhalf]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall' (sq_nonneg _)
    have hbudget₁ : H * e ≤ δ * t := by
      exact hbudget.trans ((mul_le_mul (hεa.trans ht.1.le) (min_le_left _ _)
        (le_min hδ.le zero_le_one) ht₀.le).trans_eq (mul_comm _ _))
    have hbudget₂ : H * e ≤ 1 := by
      exact hbudget.trans ((mul_le_mul (pow_le_one₀ hεp.le hεlt.le)
        (min_le_right _ _) (le_min hδ.le zero_le_one) zero_le_one).trans_eq (one_mul 1))
    have hsum : e + F ≤ T * ε ^ 2 := by
      calc
        _ ≤ ε ^ 2 + k * (N * ε ^ 2) :=
          add_le_add heε (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw' hN) hk)
        _ = _ := by dsimp only [T]; ring
    have hwₜ := contDiff_roundSlow_time_slice t hw
    have hgₜ := contDiff_roundSlow_time_slice t hg
    have hWₜ := contDiff_roundSlow_time_slice t hW
    have hAₜ := contDiff_roundSlow_time_slice t hAc
    have hQₜ := contDiff_roundSlow_time_slice t hQc
    have hwE : roundPhysicalSobolev J m hWₜ ≤ H * e := by
      refine (physicalSobolev_le_card hWₜ (e := 2 * e) (by
        intro v hv
        rw [roundPhysicalWordL2_eq_of_eventuallyEq_sphere J v hWₜ hwₜ (hWlocal t hti),
          ← area_word_eq_physical J v hwₜ]
        exact roundSlowAreaNorm_word_le_energy ht₀ hAₜ.continuous hwₜ hgₜ (hpos t hti) hv)).trans (by
          dsimp only [H, k]
          nlinarith only [he₀])
    have hgE (v : Word) (hv : 0 < v.length) (hvm : v.length ≤ m + 1) :
        roundPhysicalWordL2 J v hgₜ ≤ H * e := by
      rw [← area_word_eq_physical J v hgₜ]
      have hp := roundSlowAreaNorm_potential_word_le_energy (J := J) ht₀ htmax
        hAₜ.continuous hwₜ hgₜ
        (fun x => (div_nonneg ht₀.le (by norm_num)).trans (hpos t hti x)) hv hvm
      exact hp.trans (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith only [hk]) he₀)
    have hwd (x : Space) : DifferentiableAt ℝ (fun s => w s x) t :=
      (hw.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
    have hu : u ∈ roundPolynomialSpace n := deriv_mem_roundPolynomialSpace
      ((show ∀ᶠ s in 𝓝 t, s ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).mono
        fun s hs => htrial s hs) hwd
    have hrv := (href t hti).2.1
    have hrv₀ : ‖deriv r t‖ ≤ V := by
      rw [Real.norm_eq_abs]
      exact hrv.trans ((div_le_iff₀ ht₀).mpr
        (mul_le_mul_of_nonneg_left (hεa.trans ht.1.le) hV))
    have htrapW (x : UnitSphere) : 1 / 2 ≤ r t + W t x := by
      rw [(hWlocal t hti x).eq_of_nhds]
      exact ((htrap t hti).1 x).1
    have hReact : ContDiff ℝ ∞ (roundSlowReaction (r t) (deriv r t) (W t)) :=
      (contDiff_const.div ((contDiff_const.add hWₜ).mul contDiff_const)
        (fun x => mul_ne_zero (hRWn t x) (by linarith only [(href t hti).1]))).mul hWₜ
    have hL2 : roundSphereL2
        (hS.add (hQₜ.mul hwₜ)).continuous = roundSphereL2 (hS.add hReact).continuous := by
      apply Lp.ext
      filter_upwards [coe_roundSphereL2 (hS.add (hQₜ.mul hwₜ)).continuous,
        coe_roundSphereL2 (hS.add hReact).continuous] with x hx hy
      rw [hx, hy]
      exact congrArg (fun z => S x + z) (hQt t hti x).eq_of_nhds
    obtain ⟨_, huinf, hcomm, hreaction⟩ :=
      hslice (ε := ε) (c₀ := c₀) hJ ht₀ htmax hWₜ hu hgₜ hS (href t hti).1 (hRWn t)
        htrapW hrv₀ he₀ hF hbudget₁ hbudget₂ hwE hgE hSE (hpos t hti) (by
          obtain ⟨_, hprojₜ⟩ := heq t ht
          exact hprojₜ.trans (congrArg (roundPolynomialTrial n).starProjection hL2))
    have hwpoint (x : UnitSphere) : |w t x| ≤ P * ε ^ 2 :=
      (abs_roundSlow_velocity_word_le_energy hJ ht₀ hAₜ.continuous hwₜ hgₜ
        (hpos t hti) [] (by simpa using (show 2 ≤ m by omega)) x).trans
          (mul_le_mul_of_nonneg_left heε hP)
    have hupoint (x : UnitSphere) : |u x| ≤ U * ε ^ 2 / t :=
      (huinf [] (by simpa using (show 2 ≤ m - 1 by omega)) x).trans
        (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (by norm_num) hC.le)).trans_eq (by dsimp only [U]; ring)) ht₀.le)
    have hcoef (x : UnitSphere) : deriv (fun s => A₀ s x) t - A₀ t x / t ≤
        M * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) / t := by
      have hloc : (fun s => A₀ s x) =ᶠ[𝓝 t] fun s => A s x := by
        filter_upwards [(isOpen_Ioo.mem_nhds ht)] with s hs
        exact hAeq s (Ioo_subset_Icc_self hs) x
      rw [hloc.deriv_eq, hAeq t hti x]
      have hd := abs_roundSlow_mass_deriv_sub_div_le_of_reference hεp hR₀ ht.1.le hP hV hU
        (href t hti).1 ((htrap t hti).1 x).1 (hr.differentiable (by simp) t).hasDerivAt
        (hwd x).hasDerivAt hrv (hupoint x) (hwpoint x) (href t hti).2.2
      exact (le_abs_self _).trans hd
    have hcₜ (v : Word) (hv : v.length ≤ m) :
        roundSlowAreaNorm J (roundSlowMassCommutator J v (A₀ t) u) ≤ D' * ε ^ 2 / t * e := by
      refine (hcomm v hv).trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsum ht₀.le) (mul_nonneg hD he₀)).trans_eq (by
          dsimp only [D']; ring))
    have hbₜ (v : Word) (hv : v.length ≤ m) :
        roundSlowAreaNorm J (scaledAngularWord J v (fun x => Q t x * w t x)) ≤
          B' * ε ^ 2 / t * e := by
      rw [area_word_eq_physical J v (hQₜ.mul hwₜ),
        roundPhysicalWordL2_eq_of_eventuallyEq_sphere J v (hQₜ.mul hwₜ) hReact (hQt t hti),
        ← area_word_eq_physical J v hReact]
      rw [Real.norm_eq_abs] at hreaction
      exact (hreaction v hv).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrv hB) he₀).trans_eq (by dsimp only [B']; ring))
    have hdiff := deriv_roundSlowProjectedEnergy_le_outgoing hεp hR₀ ht.1.le
      hM hD' hB' hAc hw hg hQₜ hS (htrial t ht) (hpot t ht) (heq t ht)
      (hpos t hti) hcoef hcₜ hbₜ hsource
    have hgrad := div_nonneg (roundSlowProjectedGradientEnergy_nonneg J m (g t)) ht₀.le
    have hscale : 2 * c * (N * ε ^ (2 + ν)) ≤ N' * ε ^ (2 + ν) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg (2 * c))) hNε).trans_eq
        (by dsimp only [N']; ring)
    have hsource' := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2 * e by positivity)
    change deriv E t + _ ≤ E t / t + 2 * (C' * _) * E t + _ at hdiff
    change deriv E t ≤ E t / t + 2 * (C' * _) * E t + 2 * (N' * _) * e
    linarith only [hdiff, hgrad, hsource']

end NLW
