module

public import NLW.Angular.RoundSlowCauchy
public import NLW.Angular.ChartDilation
public import NLW.Angular.InverseWords
public import NLW.Angular.ShrinkingRoundEnergy

import all NLW.Angular.RoundSlowCauchy
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Angular.LaplaceWordCommute
import NLW.Angular.LowTransfer
import NLW.Angular.MixedLaplacian
import NLW.Angular.SourceTime
import NLW.Cauchy.CompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Bounds for polynomial projections of the round slow equation -/

public section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

/-- Compressed coercivity controls every scaled rotation of the velocity by the
rotated right-hand side and the exact mass commutator. -/
theorem roundPolynomialTrial_norm_scaledAngularWord_le {n : ℕ}
    {A u f : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : u ∈ roundPolynomialSpace n)
    (hf : ContDiff ℝ ∞ f) {d : ℝ} (hpos : ∀ x : UnitSphere, d ≤ A x)
    (h : (roundPolynomialTrial n).starProjection
      (roundSphereL2 (hA.mul (contDiff_of_mem_roundPolynomialSpace hu)).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (J : ℝ) (v : List (Fin 3 × Fin 3)) :
    let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
    let hv := contDiff_scaledAngularWord J v hu₀
    let hc := (contDiff_scaledAngularWord J v (hA.mul hu₀)).sub (hA.mul hv)
    d * ‖roundSphereL2 hv.continuous‖ ≤
      ‖roundSphereL2 (contDiff_scaledAngularWord J v hf).continuous‖ +
      ‖roundSphereL2 hc.continuous‖ := by
  dsimp only
  let V := roundPolynomialTrial n
  let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
  let hv := contDiff_scaledAngularWord J v hu₀
  let hAu := contDiff_scaledAngularWord J v (hA.mul hu₀)
  let hfv := contDiff_scaledAngularWord J v hf
  let hc := hAu.sub (hA.mul hv)
  obtain ⟨p, hp, heq⟩ := mem_roundPolynomialTrial_iff.mp
    (V.starProjection_apply_mem (roundSphereL2 hf.continuous))
  have he :=
    (roundPolynomialTrial_starProjection_scaledAngularWord (hA.mul hu₀) hp
      (h.trans heq.symm) J v).trans
      (roundPolynomialTrial_starProjection_scaledAngularWord hf hp heq.symm J v).symm
  let A₀ : C(UnitSphere, ℝ) := ⟨fun x => A x, hA.continuous.comp continuous_subtypeVal⟩
  let uv : V := ⟨roundSphereL2 hv.continuous, mem_roundPolynomialTrial_iff.mpr
    ⟨_, scaledAngularWord_mem_roundPolynomialSpace hu J v, rfl⟩⟩
  have hb := mul_norm_le_graphGalerkinCompression V (roundSphereMass A₀)
    (fun z => roundSphereMass_coercive A₀ hpos (z : Lp ℝ 2 sphereProb)) uv
  change d * ‖roundSphereL2 hv.continuous‖ ≤
    ‖V.starProjection (roundSphereMass A₀ (roundSphereL2 hv.continuous))‖ at hb
  rw [roundSphereMass_roundSphereL2 hA.continuous hv.continuous] at hb
  have hsplit : roundSphereL2 hAu.continuous =
      roundSphereL2 (hA.mul hv).continuous + roundSphereL2 hc.continuous := by
    rw [← roundSphereL2_add]
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  change V.starProjection (roundSphereL2 hAu.continuous) =
    V.starProjection (roundSphereL2 hfv.continuous) at he
  rw [hsplit, map_add] at he
  rw [eq_sub_of_add_eq he] at hb
  exact hb.trans ((norm_sub_le _ _).trans (add_le_add
    (V.norm_starProjection_apply_le _) (V.norm_starProjection_apply_le _)))

/-- A projected equality can be tested against any scaled rotation word of a
trial polynomial. -/
theorem integral_scaledAngularWord_mul_of_starProjection_eq {n : ℕ} {f g w : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : w ∈ roundPolynomialSpace n)
    (he : (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hg.continuous))
    (J : ℝ) (v : List (Fin 3 × Fin 3)) :
    (∫ x : UnitSphere, scaledAngularWord J v w x * scaledAngularWord J v f x ∂sphereProb) =
      ∫ x : UnitSphere, scaledAngularWord J v w x * scaledAngularWord J v g x ∂sphereProb := by
  let V := roundPolynomialTrial n
  obtain ⟨p, hp, hproj⟩ := mem_roundPolynomialTrial_iff.mp
    (V.starProjection_apply_mem (roundSphereL2 hg.continuous))
  have hword :=
    (roundPolynomialTrial_starProjection_scaledAngularWord hf hp (he.trans hproj.symm) J v).trans
      (roundPolynomialTrial_starProjection_scaledAngularWord hg hp hproj.symm J v).symm
  let hvw := contDiff_scaledAngularWord J v (contDiff_of_mem_roundPolynomialSpace hw)
  let z := roundSphereL2 hvw.continuous
  have hz : z ∈ V := mem_roundPolynomialTrial_iff.mpr
    ⟨_, scaledAngularWord_mem_roundPolynomialSpace hw J v, rfl⟩
  rw [← inner_roundSphereL2 hvw.continuous (contDiff_scaledAngularWord J v hf).continuous,
    ← inner_roundSphereL2 hvw.continuous (contDiff_scaledAngularWord J v hg).continuous]
  change inner ℝ z _ = inner ℝ z _
  rw [← V.starProjection_eq_self_iff.mpr hz, V.inner_starProjection_left_eq_right,
    V.inner_starProjection_left_eq_right, hword]

/-- The velocity test against the commuted Laplacian is the negative of the
angular gradient pairing. The one half accounts for ordered coordinate pairs. -/
theorem integral_roundSlowProjected_laplace_word (J : ℝ) (v : List (Fin 3 × Fin 3))
    {w g : Space → ℝ} (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) :
    (∫ x : UnitSphere, scaledAngularWord J v w x *
      (((J ^ 2)⁻¹ / 2) * scaledAngularWord J v (sphericalLaplaceAt g) x) ∂sphereProb) =
      -(1 / 4 : ℝ) * ∫ x : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        scaledAngularWord J (ij :: v) w x * scaledAngularWord J (ij :: v) g x ∂sphereProb := by
  let W := scaledAngularWord J v w
  let G := scaledAngularWord J v g
  have hW : ContDiff ℝ ∞ W := contDiff_scaledAngularWord J v hw
  have hG : ContDiff ℝ ∞ G := contDiff_scaledAngularWord J v hg
  have hleft (x : UnitSphere) : W x *
      (((J ^ 2)⁻¹ / 2) * scaledAngularWord J v (sphericalLaplaceAt g) x) =
      ((J ^ 2)⁻¹ / 2) * (W x * sphereLaplacian (fun z => G z) x) := by
    rw [← sphericalLaplaceAt_scaledAngularWord J v hg x, sphereLaplacian_restrict hG]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hleft), integral_const_mul,
    integral_mul_sphereLaplacian_eq_neg_dirichlet hW hG]
  have hright (x : UnitSphere) : (∑ ij : Fin 3 × Fin 3,
      scaledAngularWord J (ij :: v) w x * scaledAngularWord J (ij :: v) g x) =
      (J ^ 2)⁻¹ * ∑ ij : Fin 3 × Fin 3,
        angularDerivative ij.1 ij.2 W x * angularDerivative ij.1 ij.2 G x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [scaledAngularWord, mul_inv_rev, sq]
    change J⁻¹ * angularDerivative ij.1 ij.2 W x *
      (J⁻¹ * angularDerivative ij.1 ij.2 G x) =
      J⁻¹ * J⁻¹ * (angularDerivative ij.1 ij.2 W x * angularDerivative ij.1 ij.2 G x)
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hright), integral_const_mul]
  ring

private theorem norm_roundSphereL2_list_sum_le {ι : Type*}
    (l : List ι) (F : ι → Space → ℝ) (hF : ∀ i, Continuous (F i)) :
    ∃ hsum : Continuous (fun x => (l.map fun i => F i x).sum),
      ‖roundSphereL2 hsum‖ ≤ (l.map fun i => ‖roundSphereL2 (hF i)‖).sum := by
  induction l with
  | nil =>
    have hzero : roundSphereL2 (continuous_const (y := (0 : ℝ)) :
        Continuous (fun _ : Space => (0 : ℝ))) = 0 := by
      apply Lp.ext
      filter_upwards [coe_roundSphereL2 (continuous_const (y := (0 : ℝ)) :
        Continuous (fun _ : Space => (0 : ℝ))), (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := sphereProb))] with x hx hy
      rw [hx, hy, Pi.zero_apply]
    exact ⟨continuous_const, by simp only [hzero, norm_zero, List.map_nil, List.sum_nil, le_refl]⟩
  | cons i l ih =>
    obtain ⟨hs, hb⟩ := ih
    refine ⟨(hF i).add hs, ?_⟩
    change ‖roundSphereL2 ((hF i).add hs)‖ ≤
      ‖roundSphereL2 (hF i)‖ + (l.map fun j => ‖roundSphereL2 (hF j)‖).sum
    rw [roundSphereL2_add (hF i) hs]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hb)

/-- Ordered Leibniz splits give a triangular degree-independent bound for the
commuted velocity. The second factor in every term has smaller word length. -/
theorem roundPolynomialTrial_norm_scaledAngularWord_le_splits {n : ℕ}
    {A u f : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : u ∈ roundPolynomialSpace n)
    (hf : ContDiff ℝ ∞ f) {d : ℝ} (hpos : ∀ x : UnitSphere, d ≤ A x)
    (h : (roundPolynomialTrial n).starProjection
      (roundSphereL2 (hA.mul (contDiff_of_mem_roundPolynomialSpace hu)).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (J : ℝ) (v : List (Fin 3 × Fin 3)) :
    let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
    d * ‖roundSphereL2 (contDiff_scaledAngularWord J v hu₀).continuous‖ ≤
      ‖roundSphereL2 (contDiff_scaledAngularWord J v hf).continuous‖ +
        ((rotationCoefficientSplits v).map fun p =>
          ‖roundSphereL2 ((contDiff_scaledAngularWord J p.1 hA).mul
            (contDiff_scaledAngularWord J p.2 hu₀)).continuous‖).sum := by
  intro hu₀
  let F := fun p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3) => fun x =>
    scaledAngularWord J p.1 A x * scaledAngularWord J p.2 u x
  have hF (p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)) : Continuous (F p) :=
    ((contDiff_scaledAngularWord J p.1 hA).mul
      (contDiff_scaledAngularWord J p.2 hu₀)).continuous
  obtain ⟨hs, hb⟩ := norm_roundSphereL2_list_sum_le (rotationCoefficientSplits v) F hF
  let hc := (contDiff_scaledAngularWord J v (hA.mul hu₀)).sub
    (hA.mul (contDiff_scaledAngularWord J v hu₀))
  have hsplit : roundSphereL2 hc.continuous = roundSphereL2 hs := by
    congr 1
    funext x
    exact scaledAngularWord_mul_sub_eq_coefficient_sum J v hA hu₀ x
  have he := roundPolynomialTrial_norm_scaledAngularWord_le hA hu hf hpos h J v
  change _ ≤ _ + ‖roundSphereL2 hc.continuous‖ at he
  rw [hsplit] at he
  exact he.trans (add_le_add le_rfl hb)

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A product is bounded in spherical L² by the uniform norm of one factor
and the spherical L² norm of the other. -/
theorem norm_roundSphereL2_mul_le {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x : UnitSphere, ‖a x‖ ≤ B) :
    ‖roundSphereL2 (ha.mul hb)‖ ≤ B * ‖roundSphereL2 hb‖ := by
  let A : C(UnitSphere, ℝ) := ⟨fun x => a x, ha.comp continuous_subtypeVal⟩
  have hAn : ‖A‖ ≤ B := (ContinuousMap.norm_le _ hB₀).2 hB
  rw [← roundSphereMass_roundSphereL2 ha hb]
  exact (roundSphereMass A).le_of_opNorm_le ((norm_roundSphereMass_le A).trans hAn) _

/-- The constant mode of the potential has derivative minus one half the
constant mode of the velocity. -/
theorem hasDerivAt_roundSlowProjected_potential_mean {w g : ℝ → Space → ℝ}
    (hw : Continuous (Function.uncurry w)) (hg : Continuous (Function.uncurry g))
    (h : ∀ s (x : UnitSphere), HasDerivAt (fun t => g t x) (-(1 / 2 : ℝ) * w s x) s)
    (s : ℝ) :
    HasDerivAt (fun t => ∫ x : UnitSphere, g t x ∂sphereProb)
      (-(1 / 2 : ℝ) * ∫ x : UnitSphere, w s x ∂sphereProb) s := by
  have hc : Continuous (fun q : ℝ × UnitSphere => (q.1, (q.2 : Space))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hd := hasDerivAt_compact_integral (μ := sphereProb)
    (F := fun t (x : UnitSphere) => g t x)
    (F' := fun t (x : UnitSphere) => -(1 / 2 : ℝ) * w t x)
    (hg.comp hc) ((hw.comp hc).const_mul _) h s
  rwa [integral_const_mul] at hd

/-- Time integration controls the change of the constant mode up to either
endpoint of the slow interval. -/
theorem abs_roundSlowProjected_potential_mean_sub_le {a b M : ℝ} (hab : a ≤ b)
    {w g : ℝ → Space → ℝ}
    (hw : Continuous (Function.uncurry w)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ s (x : UnitSphere), HasDerivAt (fun t => g t x) (-(1 / 2 : ℝ) * w s x) s)
    (hM : ∀ s ∈ Icc a b, |∫ x : UnitSphere, w s x ∂sphereProb| ≤ M) :
    |(∫ x : UnitSphere, g b x ∂sphereProb) - ∫ x : UnitSphere, g a x ∂sphereProb| ≤
      (b - a) * (M / 2) := by
  let W (s : ℝ) := ∫ x : UnitSphere, w s x ∂sphereProb
  have hc : Continuous (fun q : ℝ × UnitSphere => (q.1, (q.2 : Space))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hW : Continuous W := continuous_compact_integral (hw.comp hc)
  have hG : Continuous (fun t => ∫ x : UnitSphere, g t x ∂sphereProb) :=
    continuous_compact_integral (hg.comp hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG.continuousOn
    (fun t _ => hasDerivAt_roundSlowProjected_potential_mean hw hg hd t)
    ((hW.const_mul (-(1 / 2 : ℝ))).intervalIntegrable a b)
  rw [← he, ← Real.norm_eq_abs]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M / 2) (f := fun t => -(1 / 2 : ℝ) * W t) (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩) (by norm_num)).trans_eq
        (by ring))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hn

private theorem integrable_roundSphere {f : Space → ℝ} (hf : Continuous f) :
    Integrable (fun x : UnitSphere => f x) sphereProb :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Testing the projected velocity equation yields the exact cancellation
partner for the time derivative of the angular potential energy. Here
the forcing includes the reaction term. -/
theorem integral_roundSlowProjected_word_balance {n : ℕ} {A w u g f : Space → ℝ}
    (hA : ContDiff ℝ ∞ A) (hw : w ∈ roundPolynomialSpace n) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (J : ℝ) (v : List (Fin 3 × Fin 3))
    (he : (roundPolynomialTrial n).starProjection
      (roundSphereL2 ((hA.mul hu).add
        (contDiff_const.mul (contDiff_sphericalLaplaceAt hg) :
          ContDiff ℝ ∞ (fun x => ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt g x))).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous)) :
    let W := scaledAngularWord J v w
    let U := scaledAngularWord J v u
    let F := scaledAngularWord J v f
    let C := fun x => scaledAngularWord J v (fun z => A z * u z) x - A x * U x
    2 * (∫ x : UnitSphere, W x * (A x * U x) ∂sphereProb) -
      (1 / 2 : ℝ) * (∫ x : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        scaledAngularWord J (ij :: v) w x * scaledAngularWord J (ij :: v) g x ∂sphereProb) =
      2 * ∫ x : UnitSphere, W x * (F x - C x) ∂sphereProb := by
  intro W U F C
  let L := sphericalLaplaceAt g
  let H := scaledAngularWord J v (fun z => A z * u z)
  let c : ℝ := (J ^ 2)⁻¹ / 2
  have hW : ContDiff ℝ ∞ W :=
    contDiff_scaledAngularWord J v (contDiff_of_mem_roundPolynomialSpace hw)
  have hU : ContDiff ℝ ∞ U := contDiff_scaledAngularWord J v hu
  have hF : ContDiff ℝ ∞ F := contDiff_scaledAngularWord J v hf
  have hH : ContDiff ℝ ∞ H := contDiff_scaledAngularWord J v (hA.mul hu)
  have hL : ContDiff ℝ ∞ L := contDiff_sphericalLaplaceAt hg
  have hcL : ContDiff ℝ ∞ (fun x => c * L x) := contDiff_const.mul hL
  have hLC : ContDiff ℝ ∞ (fun x => c * scaledAngularWord J v L x) :=
    contDiff_const.mul (contDiff_scaledAngularWord J v hL)
  have htest := integral_scaledAngularWord_mul_of_starProjection_eq
    ((hA.mul hu).add hcL) hf hw he J v
  rw [scaledAngularWord_add_const_mul J c v (hA.mul hu) hL] at htest
  change (∫ x : UnitSphere, W x * (H x + c * scaledAngularWord J v L x) ∂sphereProb) =
    ∫ x : UnitSphere, W x * F x ∂sphereProb at htest
  simp only [mul_add] at htest
  rw [integral_add (integrable_roundSphere (hW.mul hH).continuous)
    (integrable_roundSphere (hW.mul hLC).continuous),
    integral_roundSlowProjected_laplace_word J v (contDiff_of_mem_roundPolynomialSpace hw) hg]
    at htest
  change (∫ x : UnitSphere, W x * H x ∂sphereProb) + _ =
    (∫ x : UnitSphere, W x * F x ∂sphereProb) at htest
  have hdecomp (x : UnitSphere) :
      W x * (F x - C x) = W x * F x - W x * H x + W x * (A x * U x) := by
    dsimp only [C, H]
    ring
  have hadd := integral_add ((integrable_roundSphere (hW.mul hF).continuous).sub
    (integrable_roundSphere (hW.mul hH).continuous))
    (integrable_roundSphere (hW.mul (hA.mul hU)).continuous)
  simp only [Pi.sub_apply] at hadd
  rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp), hadd,
    integral_sub (integrable_roundSphere (hW.mul hF).continuous)
      (integrable_roundSphere (hW.mul hH).continuous)]
  linarith only [htest]

private theorem roundSlowProjected_time_slice {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => f s x) (deriv (fun s => f s x) t) t :=
  (hf.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
    (by simp) t |>.hasDerivAt

private theorem hasDerivAt_roundSphere_integral {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    HasDerivAt (fun s => ∫ x : UnitSphere, f s x ∂sphereProb)
      (∫ x : UnitSphere, deriv (fun s => f s x) t ∂sphereProb) t := by
  have hD : ContDiff ℝ ∞ (Function.uncurry (fun s x => deriv (fun q => f q x) s)) := by
    simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hf 1
  have hc : Continuous (fun q : ℝ × UnitSphere => (q.1, (q.2 : Space))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  exact hasDerivAt_compact_integral (μ := sphereProb)
    (F := fun s (x : UnitSphere) => f s x)
    (F' := fun s (x : UnitSphere) => deriv (fun q => f q x) s)
    (hf.continuous.comp hc) (hD.continuous.comp hc) (fun s x => roundSlowProjected_time_slice hf s x) t

/-- The differential energy identity on the whole sphere for one word of a
polynomial trial solution. The derivative includes only the time derivative
of the mass and forcing work after the projected principal terms cancel. -/
theorem hasDerivAt_roundSlowProjected_word_energy {n : ℕ}
    {A w g : ℝ → Space → ℝ} {f : Space → ℝ} {t : ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hf : ContDiff ℝ ∞ f)
    (htw : w t ∈ roundPolynomialSpace n)
    (hp : ∀ x : UnitSphere, deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x)
    (J : ℝ) (v : List (Fin 3 × Fin 3))
    (he : let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous)) :
    let W (s : ℝ) := scaledAngularWord J v (w s)
    let P (ij : Fin 3 × Fin 3) (s : ℝ) := scaledAngularWord J (ij :: v) (g s)
    let u x := deriv (fun s => w s x) t
    let C x := scaledAngularWord J v (fun z => A t z * u z) x -
      A t x * scaledAngularWord J v u x
    HasDerivAt (fun s => ∫ x : UnitSphere, A s x * W s x ^ 2 +
      (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, (P ij s x) ^ 2 ∂sphereProb)
      (∫ x : UnitSphere, deriv (fun s => A s x) t * W t x ^ 2 +
        2 * (W t x * (scaledAngularWord J v f x - C x)) ∂sphereProb) t := by
  intro W P u C
  let U := scaledAngularWord J v u
  let F := scaledAngularWord J v f
  have hslice (s : ℝ) {b : ℝ → Space → ℝ} (hb : ContDiff ℝ ∞ (Function.uncurry b)) :
      ContDiff ℝ ∞ (b s) := hb.comp (contDiff_const.prodMk contDiff_id)
  have hdslice (s : ℝ) {b : ℝ → Space → ℝ} (hb : ContDiff ℝ ∞ (Function.uncurry b)) :
      ContDiff ℝ ∞ (fun x => deriv (fun q => b q x) s) := by
    simpa only [iteratedDeriv_one] using hslice s (contDiff_uncurry_iteratedDeriv_time hb 1)
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := contDiff_uncurry_scaledAngularWord J v hw
  have hP (ij : Fin 3 × Fin 3) : ContDiff ℝ ∞ (Function.uncurry (P ij)) :=
    contDiff_uncurry_scaledAngularWord J (ij :: v) hg
  have henergy : ContDiff ℝ ∞ (Function.uncurry (fun s x => A s x * W s x ^ 2 +
      (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, (P ij s x) ^ 2)) :=
    (hA.mul (hW.pow 2)).add
      (contDiff_const.mul (ContDiff.sum fun ij _ => (hP ij).pow 2))
  have hp' (ij : Fin 3 × Fin 3) (x : UnitSphere) :
      HasDerivAt (fun s => P ij s x)
        (-(1 / 2 : ℝ) * scaledAngularWord J (ij :: v) (w t) x) t := by
    refine (roundSlowProjected_time_slice (hP ij) t x).congr_deriv ?_
    change deriv (fun s => scaledAngularWord J (ij :: v) (g s) x) t = _
    rw [deriv_scaledAngularWord hg]
    have hEq : EqOn (fun x => deriv (fun s => g s x) t) (fun x => -(1 / 2 : ℝ) * w t x)
        (Metric.sphere (0 : Space) 1) := fun x hx => hp ⟨x, hx⟩
    rw [scaledAngularWord_eqOn_unitSphere J (ij :: v) (hdslice t hg)
      (contDiff_const.mul (hslice t hw)) hEq x.property,
      scaledAngularWord_const_mul J _ (ij :: v) (hslice t hw)]
  have hderiv (x : UnitSphere) :
      deriv (fun s => A s x * W s x ^ 2 +
          (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, (P ij s x) ^ 2) t =
        deriv (fun s => A s x) t * W t x ^ 2 + 2 * (W t x * (A t x * U x)) -
          (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3,
            scaledAngularWord J (ij :: v) (w t) x * P ij t x := by
    have hWt := (roundSlowProjected_time_slice hW t x).congr_deriv
      (deriv_scaledAngularWord hw J v t x)
    have hPt := (HasDerivAt.sum fun ij (_ : ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3))) =>
      (hp' ij x).pow 2).const_mul (1 / 2 : ℝ)
    have h := ((roundSlowProjected_time_slice hA t x).mul (hWt.pow 2)).add hPt
    change HasDerivAt (fun s => A s x * W s x ^ 2 +
      (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, (P ij s x) ^ 2) _ t at h
    rw [h.deriv]
    have hsum : (∑ ij : Fin 3 × Fin 3, (2 : ℝ) * (P ij t x) ^ (2 - 1 : ℕ) *
          (-(1 / 2 : ℝ) * scaledAngularWord J (ij :: v) (w t) x)) =
        -(∑ ij : Fin 3 × Fin 3, scaledAngularWord J (ij :: v) (w t) x * P ij t x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      norm_num
      ring
    norm_num only [Nat.cast_ofNat] at *
    rw [hsum]
    simp only [Pi.pow_apply]
    dsimp only [U, u]
    ring
  obtain ⟨_, he⟩ := he
  have ht := integral_roundSlowProjected_word_balance (hslice t hA) htw (hdslice t hw)
    (hslice t hg) hf J v he
  dsimp only at ht
  change 2 * (∫ x : UnitSphere, W t x * (A t x * U x) ∂sphereProb) -
    (1 / 2 : ℝ) * (∫ x : UnitSphere, ∑ ij : Fin 3 × Fin 3,
      scaledAngularWord J (ij :: v) (w t) x * P ij t x ∂sphereProb) =
    2 * ∫ x : UnitSphere, W t x * (F x - C x) ∂sphereProb at ht
  have hMt : Integrable (fun x : UnitSphere =>
      deriv (fun s => A s x) t * W t x ^ 2) sphereProb :=
    integrable_roundSphere ((hdslice t hA).mul ((hslice t hW).pow 2)).continuous
  have hUt : Integrable (fun x : UnitSphere => W t x * (A t x * U x)) sphereProb :=
    integrable_roundSphere ((hslice t hW).mul
      ((hslice t hA).mul (contDiff_scaledAngularWord J v (hdslice t hw)))).continuous
  have hGt : Integrable (fun x : UnitSphere => ∑ ij : Fin 3 × Fin 3,
      scaledAngularWord J (ij :: v) (w t) x * P ij t x) sphereProb :=
    integrable_roundSphere (ContDiff.sum fun ij _ =>
      (contDiff_scaledAngularWord J (ij :: v) (hslice t hw)).mul (hslice t (hP ij))).continuous
  have hC : ContDiff ℝ ∞ C :=
    (contDiff_scaledAngularWord J v ((hslice t hA).mul (hdslice t hw))).sub
      ((hslice t hA).mul (contDiff_scaledAngularWord J v (hdslice t hw)))
  have hFt : Integrable (fun x : UnitSphere => W t x * (F x - C x)) sphereProb :=
    integrable_roundSphere ((hslice t hW).mul ((contDiff_scaledAngularWord J v hf).sub hC)).continuous
  refine (hasDerivAt_roundSphere_integral henergy t).congr_deriv ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall hderiv)]
  change _ = ∫ x : UnitSphere, deriv (fun s => A s x) t * W t x ^ 2 +
    2 * (W t x * (F x - C x)) ∂sphereProb
  have hsub := integral_sub (hMt.add (hUt.const_mul 2)) (hGt.const_mul (1 / 2 : ℝ))
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hMt (hUt.const_mul 2), integral_add hMt (hFt.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul]
  linarith only [ht]

/-- Use two spare rotation orders on physical unit caps to estimate one
factor of a product. The other factor stays in spherical L². -/
theorem norm_roundSphereL2_mul_rotationWord_le_unit_caps {J B : ℝ}
    (hJ : 1 ≤ J / 4) (hB : 0 ≤ B) {f b : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : Continuous b) (W : List (Space →L[ℝ] Space))
    (hcap : ∀ (p : UnitSphere) (E : Space ≃ₗᵢ[ℝ] Space), E (p : Space) = p →
      let A := transportedRoundDiskRotation p E false
      let D := transportedRoundDiskRotation p E true
      ∀ V ∈ [W, A :: W, D :: W, A :: D :: W],
        localSquareNorm (physicalSphereArea J) {x | J * sphericalArc x p < 1}
          (fun x => rotationWord J V f (J • (x : Space))) ≤ B) :
    let hW := (contDiff_rotationWord J W hf).continuous.comp
      (continuous_id.const_smul J : Continuous (fun x : Space => J • x))
    ‖roundSphereL2 (hW.mul hb)‖ ≤ (14 * B) * ‖roundSphereL2 hb‖ := by
  intro hW
  apply norm_roundSphereL2_mul_le hW hb (mul_nonneg (by norm_num) hB)
  intro p
  have hnorm : ‖(p : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hzero : sphericalArc p p = 0 := by
    rw [sphericalArc, real_inner_self_eq_norm_sq, hnorm, one_pow, Real.arccos_one]
  have hp : J * sphericalArc p p < 1 := by rw [hzero, mul_zero]; exact zero_lt_one
  obtain ⟨E, hE, h⟩ := norm_rotationWord_le_physicalArcBall_sobolev zero_lt_one hJ p p hp hf W
  dsimp only at h
  let A := transportedRoundDiskRotation p E false
  let D := transportedRoundDiskRotation p E true
  let N (V : List (Space →L[ℝ] Space)) :=
    localSquareNorm (physicalSphereArea J) {x | J * sphericalArc x p < 1}
      (fun x => rotationWord J V f (J • (x : Space)))
  have h' (V : List (Space →L[ℝ] Space)) (hv : V ∈ [W, A :: W, D :: W, A :: D :: W]) :
      N V ≤ B := hcap p E hE V hv
  have h₀ := h' W (by simp)
  have h₁ := h' (A :: W) (by simp)
  have h₂ := h' (D :: W) (by simp)
  have h₃ := h' (A :: D :: W) (by simp)
  change ‖rotationWord J W f (J • (p : Space))‖ ≤ 14 * B
  change ‖rotationWord J W f (J • (p : Space))‖ ≤
    (8 / 1 : ℝ) * N W + 2 * N (A :: W) + 3 * N (D :: W) + 1 * N (A :: D :: W) at h
  linarith only [h, h₀, h₁, h₂, h₃]

private theorem rotationCoefficientSplits_count {ι : Type*} (v : List ι) :
    (rotationCoefficientSplits v).length + 1 = 2 ^ v.length := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    simp only [rotationCoefficientSplits, List.length_cons, List.length_append, List.length_map, pow_succ]
    omega

private theorem sum_map_const_eq_length_mul {ι : Type*} (l : List ι) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_succ]
    ring

/-- Iterating coercivity gives an explicit bound for every word in a projected
linear mass solve with uniformly bounded coefficient derivatives. The estimate
depends on the order and mass margin and is uniform in the trial degree. -/
theorem roundPolynomialTrial_norm_scaledAngularWord_le_of_uniform_coefficient {n m : ℕ}
    {A u f : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : u ∈ roundPolynomialSpace n)
    (hf : ContDiff ℝ ∞ f) {d B N : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hpos : ∀ x : UnitSphere, d ≤ A x)
    (he : (roundPolynomialTrial n).starProjection
      (roundSphereL2 (hA.mul (contDiff_of_mem_roundPolynomialSpace hu)).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (J : ℝ)
    (hcoef : ∀ v : List (Fin 3 × Fin 3), 0 < v.length → v.length ≤ m →
      ∀ x : UnitSphere, ‖scaledAngularWord J v A x‖ ≤ B)
    (hforce : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      ‖roundSphereL2 (contDiff_scaledAngularWord J v hf).continuous‖ ≤ N)
    (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ m) :
    ‖roundSphereL2 (contDiff_scaledAngularWord J v
      (contDiff_of_mem_roundPolynomialSpace hu)).continuous‖ ≤
      (N / d) * (1 + (2 : ℝ) ^ m * B / d) ^ v.length := by
  let R := 1 + (2 : ℝ) ^ m * B / d
  let U (p : List (Fin 3 × Fin 3)) :=
    ‖roundSphereL2 (contDiff_scaledAngularWord J p
      (contDiff_of_mem_roundPolynomialSpace hu)).continuous‖
  let P (p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)) :=
    ‖roundSphereL2 ((contDiff_scaledAngularWord J p.1 hA).mul
      (contDiff_scaledAngularWord J p.2 (contDiff_of_mem_roundPolynomialSpace hu))).continuous‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (pow_nonneg (by norm_num) _) hB) hd.le)
  have hNd : 0 ≤ N / d := div_nonneg hN hd.le
  have hle (k : ℕ) (p : List (Fin 3 × Fin 3)) (hp : p.length = k) (hpm : k ≤ m) :
      U p ≤ (N / d) * R ^ k := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      have hb := roundPolynomialTrial_norm_scaledAngularWord_le_splits hA hu hf hpos he J p
      change d * U p ≤ _ + ((rotationCoefficientSplits p).map P).sum at hb
      cases k with
      | zero =>
        have hp0 : p = [] := List.length_eq_zero_iff.mp hp
        subst p
        simp only [rotationCoefficientSplits, List.map_nil, List.sum_nil, add_zero] at hb
        rw [pow_zero, mul_one, le_div_iff₀ hd, mul_comm]
        exact hb.trans (hforce [] (Nat.zero_le _))
      | succ k =>
        have hprod (q : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3))
            (hq : q ∈ rotationCoefficientSplits p) :
            P q ≤ B * ((N / d) * R ^ k) := by
          obtain ⟨hq₁, hqsum, hq₂⟩ := rotationCoefficientSplits_length hq
          have hq₂' : q.2.length ≤ k := by omega
          have hq₁' : q.1.length ≤ m := by omega
          have hbound := ih q.2.length (by omega) q.2 rfl (by omega)
          have hmul := norm_roundSphereL2_mul_le (contDiff_scaledAngularWord J q.1 hA).continuous
            (contDiff_scaledAngularWord J q.2 (contDiff_of_mem_roundPolynomialSpace hu)).continuous
            hB (hcoef q.1 hq₁ hq₁')
          exact hmul.trans
            (mul_le_mul_of_nonneg_left (hbound.trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hq₂') hNd)) hB)
        have hsum : ((rotationCoefficientSplits p).map P).sum ≤
            ((rotationCoefficientSplits p).length : ℝ) * (B * ((N / d) * R ^ k)) := by
          rw [← sum_map_const_eq_length_mul]
          exact List.sum_le_sum hprod
        have hcount : ((rotationCoefficientSplits p).length : ℝ) ≤ (2 : ℝ) ^ m := by
          have hn : (rotationCoefficientSplits p).length ≤ 2 ^ m := by
            calc
              _ ≤ 2 ^ p.length := by have hc := rotationCoefficientSplits_count p; omega
              _ ≤ 2 ^ m := pow_le_pow_right₀ (by decide) (hp.trans_le hpm)
          exact_mod_cast hn
        have hforce' := hforce p (hp.trans_le hpm)
        have hfirst : N ≤ N * R ^ k :=
          le_mul_of_one_le_right hN (one_le_pow₀ hR)
        have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hcount
          (mul_nonneg hB (mul_nonneg hNd (pow_nonneg (zero_le_one.trans hR) _))))
        have htot := hb.trans (add_le_add hforce' hsum')
        have hde : d * (N / d) = N := by rw [mul_comm, div_mul_cancel₀ _ hd.ne']
        apply (le_of_mul_le_mul_left ?_ hd)
        rw [pow_succ, ← mul_assoc d, hde, ← mul_assoc N]
        have hexp : N * R ^ k * R = N * R ^ k + (2 : ℝ) ^ m * (B * ((N / d) * R ^ k)) := by
          dsimp only [R]
          ring
        rw [hexp]
        exact htot.trans (add_le_add hfirst le_rfl)
  exact hle v.length v rfl hv

/-- The integrated outgoing energy inequality strictly improves the slow
bootstrap threshold, uniformly over all projected energies with the same
initial and forcing constants. -/
theorem eventually_outgoing_slow_normalized_energy_lt {R₀ C N ν : ℝ}
    (hR : 1 ≤ R₀) (hC : 0 ≤ C) (hN : 0 ≤ N) (hν : 0 < ν) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ Icc (ε ^ 2 * R₀) (3 / 2 : ℝ),
      ∀ {E E' : ℝ → ℝ},
        ContinuousOn E (Icc (ε ^ 2 * R₀) b) →
        (∀ t ∈ Icc (ε ^ 2 * R₀) b, 0 ≤ E t) →
        (∀ t ∈ Ioo (ε ^ 2 * R₀) b, HasDerivAt E (E' t) t) →
        √(E (ε ^ 2 * R₀) / (ε ^ 2 * R₀)) ≤ N * ε ^ (2 + ν) →
        (∀ t ∈ Ioo (ε ^ 2 * R₀) b,
          E' t ≤ E t / t + 2 * (C * (1 + ε ^ 2 *
            ((1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t ^ 2))) * E t +
            2 * (N * ε ^ (2 + ν)) * √(E t / t)) →
        √(E b / b) < ε ^ (2 + ν / 2) := by
  let D := Real.exp (C * (3 / 2 + (2 + Real.log R₀) / R₀))
  have hRp := zero_lt_one.trans_le hR
  have hD : 0 ≤ D := (Real.exp_pos _).le
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_outgoing_slow_log_small (half_pos hν) (mul_nonneg hD hN)
      (show 0 < (1 / 2 : ℝ) by norm_num) hRp] with ε hε hsmall
  intro b hb E E' hEc hEn hEd hinit hwork
  have hεp : 0 < ε := hε
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hεp) hRp
  have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa only [one_mul] using hb.1))
  have h1 : Real.exp (C * (b - ε ^ 2 * R₀ + (2 + Real.log R₀) / R₀)) ≤ D :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hb.2, ha]) hC)
  have hbound := outgoing_slow_normalized_energy_le hεp hR hC hN hb.1 hEc hEn hEd hinit hwork
  refine (hbound.trans (mul_le_mul_of_nonneg_right h1
    (mul_nonneg (mul_nonneg hN (Real.rpow_nonneg hεp.le _)) (by linarith only [hlog])))).trans_lt ?_
  have hsmall' := mul_le_mul_of_nonneg_right (hsmall b hb) (Real.rpow_nonneg hεp.le (ν / 2))
  have hpow : ε ^ (2 + ν) = ε ^ (2 + ν / 2) * ε ^ (ν / 2) := by
    rw [← Real.rpow_add hεp]
    congr 1
    ring
  have hhalf : ε ^ (2 + ν / 2) = ε ^ 2 * ε ^ (ν / 2) := by
    rw [Real.rpow_add hεp, Real.rpow_two]
  calc
    _ = (D * N * ε ^ (2 + ν / 2) * (1 + Real.log (b / (ε ^ 2 * R₀)))) *
        ε ^ (ν / 2) := by rw [hpow]; ring
    _ ≤ (1 / 2 : ℝ) * ε ^ (2 + ν / 2) := by rw [mul_assoc (1 / 2 : ℝ), ← hhalf] at hsmall'; exact hsmall'
    _ < _ := by
      exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hεp _) (by norm_num)

/-- A reference mass within a quarter of the slow time gives strict
bootstrap margins under a sufficiently small pointwise velocity perturbation. -/
theorem outgoingSlowA_strict_margins_of_reference {ε c₀ s R Rref : ℝ}
    (hs : 0 < s) (hs' : s ≤ 3 / 2) (href : 3 / 4 ≤ Rref)
    (hm : |outgoingSlowA ε c₀ s Rref - s| ≤ s / 4) (hw : |R - Rref| ≤ s / 32) :
    s / 2 < outgoingSlowA ε c₀ s R ∧ outgoingSlowA ε c₀ s R < 2 * s := by
  have hR : 1 / 2 ≤ R := by
    linarith only [(abs_le.mp hw).1, href, hs']
  have hRp : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR
  have hRrefp : 0 < Rref := (by norm_num : (0 : ℝ) < 3 / 4).trans_le href
  have hprod : 1 / 4 ≤ R * Rref := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ R * Rref := mul_le_mul hR (by linarith only [href]) (by norm_num) hRp.le
  have hd : outgoingSlowA ε c₀ s R - outgoingSlowA ε c₀ s Rref =
      (Rref - R) / (R * Rref) := by
    unfold outgoingSlowA
    field_simp [hRp.ne', hRrefp.ne']
    ring
  have habs : |outgoingSlowA ε c₀ s R - outgoingSlowA ε c₀ s Rref| ≤ s / 8 := by
    rw [hd, abs_div, abs_of_pos (mul_pos hRp hRrefp), abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hRp hRrefp)).mpr
    calc
      _ ≤ s / 32 := hw
      _ = (s / 8) * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  obtain ⟨hl, hr⟩ := abs_le.mp hm
  obtain ⟨hl', hr'⟩ := abs_le.mp habs
  constructor <;> linarith only [hl, hr, hl', hr', hs]

/-- The Laplacian forcing at a given rotation order requires only one
additional rotation of the potential gradient. -/
theorem norm_roundSphereL2_scaledAngularWord_laplace_le {J : ℝ} (hJ : 0 < J)
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (v : List (Fin 3 × Fin 3)) :
    let hL := (contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ))).mul
      (contDiff_scaledAngularWord J v (contDiff_sphericalLaplaceAt hg))
    ‖roundSphereL2 hL.continuous‖ ≤
      (1 / 4 : ℝ) * ∑ ij : Fin 3 × Fin 3,
        ‖roundSphereL2 (contDiff_scaledAngularWord J (v ++ [ij, ij]) hg).continuous‖ := by
  intro hL
  let F (ij : Fin 3 × Fin 3) := scaledAngularWord J (v ++ [ij, ij]) g
  let Z (ij : Fin 3 × Fin 3) :=
    roundSphereL2 (contDiff_scaledAngularWord J (v ++ [ij, ij]) hg).continuous
  have hZ (ij : Fin 3 × Fin 3) : Z ij =ᵐ[sphereProb] fun x : UnitSphere => F ij x :=
    coe_roundSphereL2 _
  have hsum : (fun x : UnitSphere => ∑ ij : Fin 3 × Fin 3, Z ij x) =ᵐ[sphereProb]
      fun x => ∑ ij : Fin 3 × Fin 3, F ij x := by
    have hall : ∀ᵐ x : UnitSphere ∂sphereProb, ∀ ij, Z ij x = F ij x :=
      ae_all_iff.mpr hZ
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl fun ij _ => hx ij
  have he : roundSphereL2 hL.continuous = (1 / 4 : ℝ) • ∑ ij : Fin 3 × Fin 3, Z ij := by
    apply Lp.ext
    filter_upwards [coe_roundSphereL2 hL.continuous,
      Lp.coeFn_smul (1 / 4 : ℝ) (∑ ij : Fin 3 × Fin 3, Z ij),
      (Lp.coeFn_finsetSum Finset.univ Z).trans hsum] with x hx hscalar hn
    rw [hx, hscalar, Pi.smul_apply, smul_eq_mul, hn]
    change ((J ^ 2)⁻¹ / 2) * scaledAngularWord J v (sphericalLaplaceAt g) x =
      (1 / 4 : ℝ) * ∑ ij : Fin 3 × Fin 3, F ij x
    have hh := inv_sq_mul_scaledAngularWord_sphericalLaplaceAt hJ hg v x
    change _ = (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, F ij x at hh
    linarith only [hh]
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)

private theorem roundSphereL2_sub {a b : Space → ℝ} (ha : Continuous a) (hb : Continuous b) :
    roundSphereL2 (ha.sub hb) = roundSphereL2 ha - roundSphereL2 hb := by
  apply Lp.ext
  filter_upwards [coe_roundSphereL2 (ha.sub hb), coe_roundSphereL2 ha, coe_roundSphereL2 hb,
    Lp.coeFn_sub (roundSphereL2 ha) (roundSphereL2 hb)] with x hx hy hz hs
  rw [hx, hs]
  change a x - b x = roundSphereL2 ha x - roundSphereL2 hb x
  rw [hy, hz]

/-- In the projected slow difference equation, a velocity time derivative
word of length k uses k derivatives of the source and one more order of the
potential gradient. The ordered mass commutator uses only shorter words of
the velocity time derivative. -/
theorem roundPolynomialTrial_slow_velocity_word_le {n : ℕ} {A u g f : Space → ℝ}
    (hA : ContDiff ℝ ∞ A) (hu : u ∈ roundPolynomialSpace n)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    {d J : ℝ} (hJ : 0 < J) (hpos : ∀ x : UnitSphere, d ≤ A x)
    (he : let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
      let hL := (contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ))).mul (contDiff_sphericalLaplaceAt hg)
      (roundPolynomialTrial n).starProjection (roundSphereL2 ((hA.mul hu₀).add hL).continuous) =
        (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous))
    (v : List (Fin 3 × Fin 3)) :
    let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
    d * ‖roundSphereL2 (contDiff_scaledAngularWord J v hu₀).continuous‖ ≤
      ‖roundSphereL2 (contDiff_scaledAngularWord J v hf).continuous‖ +
      (1 / 4 : ℝ) * (∑ ij : Fin 3 × Fin 3,
        ‖roundSphereL2 (contDiff_scaledAngularWord J (v ++ [ij, ij]) hg).continuous‖) +
      ((rotationCoefficientSplits v).map fun p =>
        ‖roundSphereL2 ((contDiff_scaledAngularWord J p.1 hA).mul
          (contDiff_scaledAngularWord J p.2 hu₀)).continuous‖).sum := by
  intro hu₀
  let L := sphericalLaplaceAt g
  let c : ℝ := (J ^ 2)⁻¹ / 2
  have hL : ContDiff ℝ ∞ L := contDiff_sphericalLaplaceAt hg
  have hcL : ContDiff ℝ ∞ (fun x => c * L x) := contDiff_const.mul hL
  have hF := hf.sub hcL
  have he' : (roundPolynomialTrial n).starProjection (roundSphereL2 (hA.mul hu₀).continuous) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hF.continuous) := by
    change (roundPolynomialTrial n).starProjection
      (roundSphereL2 ((hA.mul hu₀).add hcL).continuous) = _ at he
    rw [roundSphereL2_add (hA.mul hu₀).continuous hcL.continuous, map_add] at he
    rw [roundSphereL2_sub hf.continuous hcL.continuous, map_sub]
    exact eq_sub_of_add_eq he
  have hv := roundPolynomialTrial_norm_scaledAngularWord_le_splits hA hu hF hpos he' J v
  refine hv.trans (add_le_add ?_ le_rfl)
  have hvf := contDiff_scaledAngularWord J v hf
  have hvL : ContDiff ℝ ∞ (fun x => c * scaledAngularWord J v L x) :=
    contDiff_const.mul (contDiff_scaledAngularWord J v hL)
  have hsplit : roundSphereL2 (contDiff_scaledAngularWord J v hF).continuous =
      roundSphereL2 (hvf.sub hvL).continuous := by
    congr 1
    have hF' : (fun x => f x - c * L x) = fun x => f x + (-c) * L x := by
      funext x
      ring
    rw [hF', scaledAngularWord_add_const_mul J (-c) v hf hL]
    funext x
    ring
  rw [hsplit, roundSphereL2_sub hvf.continuous hvL.continuous]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    (norm_roundSphereL2_scaledAngularWord_laplace_le hJ hg v))

/-- Conversion from the probability normalization of the projection space to
the physical area normalization of the energy and data. -/
theorem localSquareNorm_physicalSphereArea_scaledSphereWord (J : ℝ)
    (v : List (Fin 3 × Fin 3)) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    localSquareNorm (physicalSphereArea J) univ
      (scaledSphereWord J v (fun x => f (x : Space))) =
      √(4 * Real.pi * J ^ 2) *
        ‖roundSphereL2 (contDiff_scaledAngularWord J v hf).continuous‖ := by
  let h := (contDiff_scaledAngularWord J v hf).continuous
  have harea : 0 ≤ 4 * Real.pi * J ^ 2 := by positivity
  have hn := (real_inner_self_eq_norm_sq (roundSphereL2 h)).symm
  rw [inner_roundSphereL2 h h] at hn
  rw [scaledSphereWord_restrict J v hf, localSquareNorm, Measure.restrict_univ,
    physicalSphereArea, integral_smul_measure, ENNReal.toReal_ofReal harea,
    smul_eq_mul, Real.sqrt_mul harea]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg (roundSphereL2 h)), hn]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, sq_abs] using sq (scaledAngularWord J v f (x : Space)))

/-- The spherical polynomial projection contracts every physical-area
rotation norm, so whole-sphere small data retain their size in every degree. -/
theorem exists_roundPolynomialTrial_projection_physical_bounds (J : ℝ) (n : ℕ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ (p : Space → ℝ) (hp : p ∈ roundPolynomialSpace n),
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
        roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous ∧
      ∀ v : List (Fin 3 × Fin 3),
        localSquareNorm (physicalSphereArea J) univ
          (scaledSphereWord J v (fun x => p (x : Space))) ≤
        localSquareNorm (physicalSphereArea J) univ
          (scaledSphereWord J v (fun x => f (x : Space))) := by
  let V := roundPolynomialTrial n
  obtain ⟨p, hp, he⟩ := mem_roundPolynomialTrial_iff.mp
    (V.starProjection_apply_mem (roundSphereL2 hf.continuous))
  refine ⟨p, hp, he.symm, fun v => ?_⟩
  rw [localSquareNorm_physicalSphereArea_scaledSphereWord J v
      (contDiff_of_mem_roundPolynomialSpace hp),
    localSquareNorm_physicalSphereArea_scaledSphereWord J v hf,
    ← roundPolynomialTrial_starProjection_scaledAngularWord hf hp he.symm J v]
  exact mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _) (Real.sqrt_nonneg _)

end NLW
