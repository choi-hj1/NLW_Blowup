module

public import NLW.Scalar.JoinReality
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Tactic.Module

/-! # Compact product tests for the backward wave -/

public section

noncomputable section

open Set
open scoped BigOperators ComplexConjugate ContDiff SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space

/-- A spacetime test formed from real temporal and complex spatial factors. -/
@[expose] def backwardProductTest (φ : ℝ → ℝ) (χ : Space → ℂ) (q : ST) : ℂ :=
  φ q.1 • χ q.2

/-- The product of smooth compactly supported temporal and spatial tests is a
smooth compactly supported spacetime test. -/
theorem backwardProductTest_smooth_compact {φ : ℝ → ℝ} {χ : Space → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (backwardProductTest φ χ) ∧ HasCompactSupport (backwardProductTest φ χ) := by
  refine ⟨(hφ.comp contDiff_fst).smul (hχ.comp contDiff_snd), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hφc.prod hχc)
  intro q hq
  refine ⟨subset_tsupport φ ?_, subset_tsupport χ ?_⟩
  · exact fun hz ↦ hq (by simp only [backwardProductTest, hz, zero_smul])
  · exact fun hz ↦ hq (by simp only [backwardProductTest, hz, smul_zero])

/-- The spatial part of the shifted transport, with the zeroth-order coefficient
given by the half divergence of the drift minus the shift. -/
@[expose] def backwardSpatialTransport (B : ST → Space) (c : ST → ℝ)
    (χ : Space → ℂ) (q : ST) : ℂ :=
  fderiv ℝ χ q.2 (B q) + c q • χ q.2

/-- The spatial divergence-form part of the backward wave. -/
@[expose] def backwardSpatialDivergence (b : Fin 3 → Fin 3 → ST → ℝ)
    (χ : Space → ℂ) (q : ST) : ℂ :=
  -(∑ i : Fin 3, fderiv ℝ (fun x : Space ↦ ∑ k : Fin 3,
    b i k (q.1, x) • fderiv ℝ χ x (EuclideanSpace.single k 1)) q.2 (EuclideanSpace.single i 1))

private theorem fderiv_eval_time {v : ST → ℂ} {q : ST} (hv : DifferentiableAt ℝ v q) :
    deriv (fun s : ℝ ↦ v (s, q.2)) q.1 = fderiv ℝ v q (1, 0) := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hv.hasFDerivAt.comp_hasDerivAt q.1 hp).deriv

private theorem fderiv_eval_space {v : ST → ℂ} {q : ST} (hv : DifferentiableAt ℝ v q)
    (e : Space) :
    fderiv ℝ (fun x : Space ↦ v (q.1, x)) q.2 e = fderiv ℝ v q (0, e) := by
  have hp : HasFDerivAt (fun x : Space ↦ (q.1, x))
      (ContinuousLinearMap.inr ℝ ℝ Space) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have h := (hv.hasFDerivAt.comp q.2 hp).fderiv
  exact congrArg (fun D : Space →L[ℝ] ℂ ↦ D e) h

private theorem fderiv_time_smul_apply {φ : ℝ → ℝ} {v : ST → ℂ} {q : ST}
    (hφ : DifferentiableAt ℝ φ q.1) (hv : DifferentiableAt ℝ v q) (e : ST) :
    fderiv ℝ (fun p : ST ↦ φ p.1 • v p) q e =
      (e.1 * deriv φ q.1) • v q + φ q.1 • fderiv ℝ v q e := by
  have hφ' : HasFDerivAt (fun p : ST ↦ φ p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ q.1)).comp (ContinuousLinearMap.fst ℝ ℝ Space)) q :=
    hφ.hasDerivAt.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt
  change fderiv ℝ ((fun p : ST ↦ φ p.1) • v) q e = _
  rw [(hφ'.smul hv.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  exact add_comm _ _

private theorem backwardShiftedTransport_time_smul
    {B : ST → Space} {φ : ℝ → ℝ} {v : ST → ℂ} {q : ST} {d : ST → ℝ}
    (hφ : DifferentiableAt ℝ φ q.1) (hv : DifferentiableAt ℝ v q) :
    backwardShiftedTransport B d (fun p : ST ↦ φ p.1 • v p) q =
      deriv φ q.1 • v q + φ q.1 • backwardShiftedTransport B d v q := by
  simp only [backwardShiftedTransport, fderiv_time_smul_apply hφ hv,
    one_mul, smul_add, smul_smul]
  rw [mul_comm (d q), add_assoc]

private theorem contDiff_backwardShiftedTransport {B : ST → Space} {c : ST → ℝ} {v : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (backwardShiftedTransport B c v) :=
  ((hv.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add (hc.smul hv)

private theorem backwardShiftedTransport_add {B : ST → Space} {c : ST → ℝ} {u v : ST → ℂ}
    {q : ST} (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q) :
    backwardShiftedTransport B c (fun p ↦ u p + v p) q =
      backwardShiftedTransport B c u q + backwardShiftedTransport B c v q := by
  change backwardShiftedTransport B c (u + v) q = _
  simp only [backwardShiftedTransport, fderiv_add hu hv, add_apply, Pi.add_apply, smul_add]
  abel

private theorem backwardShiftedTransport_space {B : ST → Space} {c : ST → ℝ}
    {χ : Space → ℂ} (hχ : Differentiable ℝ χ) :
    backwardShiftedTransport B c (χ ∘ Prod.snd) = backwardSpatialTransport B c χ := by
  funext q
  rw [backwardShiftedTransport, backwardSpatialTransport,
    ((hχ q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt).fderiv]
  rfl

private theorem backwardShiftedTransport_spatialTransport
    {B : ST → Space} {c : ST → ℝ} {χ : Space → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hχ : ContDiff ℝ ∞ χ) (q : ST) :
    backwardShiftedTransport B c (backwardSpatialTransport B c χ) q =
      backwardSpatialTransport (fun p ↦ fderiv ℝ B p (1, 0))
        (fun p ↦ fderiv ℝ c p (1, 0)) χ q +
      backwardSpatialTransport B c (fun x ↦ backwardSpatialTransport B c χ (q.1, x)) q := by
  have hw : DifferentiableAt ℝ (backwardSpatialTransport B c χ) q := by
    rw [← backwardShiftedTransport_space (hχ.differentiable (by simp))]
    exact (contDiff_backwardShiftedTransport hB hc (hχ.comp contDiff_snd)).differentiable (by simp) _
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hBt := ((hB.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hpath)
  have hct := ((hc.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hpath)
  have hdt : HasDerivAt (fun s ↦ backwardSpatialTransport B c χ (s, q.2))
      (backwardSpatialTransport (fun p ↦ fderiv ℝ B p (1, 0))
        (fun p ↦ fderiv ℝ c p (1, 0)) χ q) q.1 :=
    ((fderiv ℝ χ q.2).hasFDerivAt.comp_hasDerivAt q.1 hBt).add (hct.smul_const (χ q.2))
  change fderiv ℝ (backwardSpatialTransport B c χ) q (1, B q) + _ = _
  rw [show ((1 : ℝ), B q) = ((1 : ℝ), 0) + (0, B q) by simp, map_add,
    ← fderiv_eval_time hw, hdt.deriv, ← fderiv_eval_space hw]
  unfold backwardSpatialTransport
  abel

private theorem backwardSpatialDivergence_product {φ : ℝ → ℝ} {χ : Space → ℂ}
    {b : Fin 3 → Fin 3 → ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (hb : ∀ i k, ContDiff ℝ ∞ (b i k)) (q : ST) :
    -(∑ i : Fin 3, fderiv ℝ (fun p ↦ ∑ k : Fin 3,
      b i k p • fderiv ℝ (backwardProductTest φ χ) p (0, EuclideanSpace.single k 1)) q
        (0, EuclideanSpace.single i 1)) =
      φ q.1 • backwardSpatialDivergence b χ q := by
  have hχ' : ContDiff ℝ ∞ (χ ∘ (Prod.snd : ST → Space)) := hχ.comp contDiff_snd
  have hdir (p : ST) (e : Space) :
      fderiv ℝ (backwardProductTest φ χ) p (0, e) = φ p.1 • fderiv ℝ χ p.2 e := by
    change fderiv ℝ (fun q : ST ↦ φ q.1 • (χ ∘ Prod.snd) q) p (0, e) = _
    rw [fderiv_time_smul_apply (hφ.differentiable (by simp) _) (hχ'.differentiable (by simp) _),
      zero_mul, zero_smul, zero_add,
      ((hχ.differentiable (by simp) p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt).fderiv]
    rfl
  have hflux (i : Fin 3) (p : ST) :
      (∑ k : Fin 3, b i k p • fderiv ℝ (backwardProductTest φ χ) p
        (0, EuclideanSpace.single k 1)) =
      φ p.1 • (∑ k : Fin 3, b i k p • fderiv ℝ χ p.2 (EuclideanSpace.single k 1)) := by
    simp only [hdir, Finset.smul_sum, smul_comm (b i _ p) (φ p.1)]
  have hfluxd (i : Fin 3) :
      DifferentiableAt ℝ (fun p : ST ↦ ∑ k : Fin 3,
        b i k p • fderiv ℝ χ p.2 (EuclideanSpace.single k 1)) q := by
    have hs : ContDiff ℝ ∞ (fun p : ST ↦ ∑ k : Fin 3,
        b i k p • fderiv ℝ χ p.2 (EuclideanSpace.single k 1)) :=
      ContDiff.sum fun k _ ↦ (hb i k).smul
        (((hχ.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_const)
    exact hs.differentiable (by simp) _
  rw [backwardSpatialDivergence, smul_neg, Finset.smul_sum]
  simp only [hflux]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_time_smul_apply (hφ.differentiable (by simp) _) (hfluxd i), zero_mul, zero_smul,
    zero_add, ← fderiv_eval_space (hfluxd i)]

/-- The backward wave on a product test. The coefficient `c` already includes
the constant negative shift and the half spatial divergence. -/
theorem backwardTestWave_product {B : ST → Space} {c : ST → ℝ}
    {b : Fin 3 → Fin 3 → ST → ℝ} {φ : ℝ → ℝ} {χ : Space → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hb : ∀ i k, ContDiff ℝ ∞ (b i k))
    (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) (q : ST) :
    backwardTestWave B c b (backwardProductTest φ χ) q =
      deriv (deriv φ) q.1 • χ q.2 +
      (2 * deriv φ q.1) • backwardSpatialTransport B c χ q +
      φ q.1 • (backwardSpatialTransport (fun p ↦ fderiv ℝ B p (1, 0))
          (fun p ↦ fderiv ℝ c p (1, 0)) χ q +
        backwardSpatialTransport B c (fun x ↦ backwardSpatialTransport B c χ (q.1, x)) q +
        backwardSpatialDivergence b χ q) := by
  let v : ST → ℂ := χ ∘ Prod.snd
  let w := backwardShiftedTransport B c v
  have hv : ContDiff ℝ ∞ v := hχ.comp contDiff_snd
  have hw : ContDiff ℝ ∞ w := contDiff_backwardShiftedTransport hB hc hv
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have ht : backwardShiftedTransport B c (backwardProductTest φ χ) =
      (fun p ↦ deriv φ p.1 • v p + φ p.1 • w p) := by
    funext p
    exact backwardShiftedTransport_time_smul (hφ.differentiable (by simp) _)
      (hv.differentiable (by simp) _)
  have hws : w = backwardSpatialTransport B c χ :=
    backwardShiftedTransport_space (hχ.differentiable (by simp))
  have hfirst : ContDiff ℝ ∞ (fun p : ST ↦ deriv φ p.1 • v p) :=
    (hφd.comp contDiff_fst).smul hv
  have hsecond : ContDiff ℝ ∞ (fun p : ST ↦ φ p.1 • w p) :=
    (hφ.comp contDiff_fst).smul hw
  unfold backwardTestWave
  rw [sub_eq_add_neg, backwardSpatialDivergence_product hφ hχ hb, ht,
    backwardShiftedTransport_add (hfirst.differentiable (by simp) q)
      (hsecond.differentiable (by simp) q),
    backwardShiftedTransport_time_smul (hφd.differentiable (by simp) _)
      (hv.differentiable (by simp) _),
    backwardShiftedTransport_time_smul (hφ.differentiable (by simp) _)
      (hw.differentiable (by simp) _)]
  change _ + deriv φ q.1 • w q + (deriv φ q.1 • w q +
    φ q.1 • backwardShiftedTransport B c w q) + _ = _
  rw [hws, backwardShiftedTransport_spatialTransport hB hc hχ, two_mul, add_smul]
  simp only [v, Function.comp_apply, smul_add]
  abel

/-- Conjugating the spatial factor conjugates the spacetime test and its
real-coefficient wave image. -/
theorem backwardTestWave_product_conj (B : ST → Space) (c : ST → ℝ)
    (b : Fin 3 → Fin 3 → ST → ℝ) (φ : ℝ → ℝ) (χ : Space → ℂ) (q : ST) :
    backwardTestWave B c b (backwardProductTest φ (fun x ↦ conj (χ x))) q =
      conj (backwardTestWave B c b (backwardProductTest φ χ) q) := by
  have h : backwardProductTest φ (fun x ↦ conj (χ x)) =
      fun p ↦ conj (backwardProductTest φ χ p) := by
    funext p
    simp only [backwardProductTest, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [h, backwardTestWave_conj]

/-- The shifted zeroth-order coefficient, given by half the spatial divergence
of the drift minus the positive-shift parameter. -/
@[expose] def backwardHalfDivergenceShift (B : ST → Space) (shift : ℝ) (q : ST) : ℝ :=
  (∑ i : Fin 3, (fderiv ℝ B q (0, EuclideanSpace.single i 1)) i) / 2 - shift

/-- The shifted half-divergence of a smooth drift is smooth. -/
theorem contDiff_backwardHalfDivergenceShift {B : ST → Space} (hB : ContDiff ℝ ∞ B)
    (shift : ℝ) : ContDiff ℝ ∞ (backwardHalfDivergenceShift B shift) := by
  unfold backwardHalfDivergenceShift
  refine (ContDiff.div_const (ContDiff.sum fun i _ ↦ ?_) 2).sub contDiff_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hB.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem hasCompactSupport_fderiv_along {v : ST → ℂ}
    (hv : HasCompactSupport v) (D : ST → ST) :
    HasCompactSupport (fun q ↦ fderiv ℝ v q (D q)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hv.fderiv (𝕜 := ℝ))
  intro q hq
  refine subset_tsupport _ ?_
  exact fun hz ↦ hq (by
    change fderiv ℝ v q (D q) = 0
    rw [show fderiv ℝ v q = 0 from hz]
    rfl)

private theorem hasCompactSupport_backwardShiftedTransport {v : ST → ℂ}
    (hv : HasCompactSupport v) (B : ST → Space) (c : ST → ℝ) :
    HasCompactSupport (backwardShiftedTransport B c v) :=
  (hasCompactSupport_fderiv_along hv fun q ↦ (1, B q)).add (hv.smul_left (f := c))

private theorem hasCompactSupport_sum {ι : Type*} (s : Finset ι) (v : ι → ST → ℂ)
    (h : ∀ i ∈ s, HasCompactSupport (v i)) : HasCompactSupport (fun x ↦ ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change HasCompactSupport (0 : ST → ℂ)
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Smooth real coefficients give a smooth wave image of a smooth spacetime test. -/
theorem contDiff_backwardTestWave {B : ST → Space} {c : ST → ℝ}
    {b : Fin 3 → Fin 3 → ST → ℝ} {v : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hb : ∀ i k, ContDiff ℝ ∞ (b i k))
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (backwardTestWave B c b v) := by
  unfold backwardTestWave
  refine (contDiff_backwardShiftedTransport hB hc (contDiff_backwardShiftedTransport hB hc hv)).sub
    (ContDiff.sum fun i _ ↦ ?_)
  have hflux : ContDiff ℝ ∞ (fun p : ST ↦ ∑ k : Fin 3,
      b i k p • fderiv ℝ v p (0, EuclideanSpace.single k 1)) :=
    ContDiff.sum fun k _ ↦ (hb i k).smul ((hv.fderiv_right (by simp)).clm_apply contDiff_const)
  exact (hflux.fderiv_right (by simp)).clm_apply contDiff_const

/-- The wave image of a compactly supported spacetime test has compact support. -/
theorem hasCompactSupport_backwardTestWave (B : ST → Space) (c : ST → ℝ)
    (b : Fin 3 → Fin 3 → ST → ℝ) {v : ST → ℂ} (hv : HasCompactSupport v) :
    HasCompactSupport (backwardTestWave B c b v) := by
  unfold backwardTestWave
  refine (hasCompactSupport_backwardShiftedTransport
    (hasCompactSupport_backwardShiftedTransport hv B c) B c).sub
      (hasCompactSupport_sum Finset.univ _ fun i _ ↦ ?_)
  have hflux : HasCompactSupport (fun p : ST ↦ ∑ k : Fin 3,
      b i k p • fderiv ℝ v p (0, EuclideanSpace.single k 1)) :=
    hasCompactSupport_sum Finset.univ _ fun k _ ↦ (hv.fderiv_apply ℝ _).smul_left (f := b i k)
  exact hflux.fderiv_apply ℝ _

private theorem hasCompactSupport_time_slice {w : ST → ℂ} (hw : HasCompactSupport w) (s : ℝ) :
    HasCompactSupport (fun x ↦ w (s, x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hw.image continuous_snd)
  intro x hx
  exact ⟨(s, x), subset_tsupport w hx, rfl⟩

/-- The spatial wave image of a smooth compact test, packaged as a Schwartz map
at the specified time for distribution pairing. -/
def backwardTestWave_schwartzSlice {B : ST → Space} {c : ST → ℝ}
    {b : Fin 3 → Fin 3 → ST → ℝ} {v : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hb : ∀ i k, ContDiff ℝ ∞ (b i k))
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (s : ℝ) : 𝓢(Space, ℂ) :=
  (hasCompactSupport_time_slice (hasCompactSupport_backwardTestWave B c b hvc) s).toSchwartzMap
    ((contDiff_backwardTestWave hB hc hb hv).comp (contDiff_const.prodMk contDiff_id))

/-- Evaluation of a Schwartz wave slice is the original physical wave operator. -/
theorem backwardTestWave_schwartzSlice_apply {B : ST → Space} {c : ST → ℝ}
    {b : Fin 3 → Fin 3 → ST → ℝ} {v : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hb : ∀ i k, ContDiff ℝ ∞ (b i k))
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (s : ℝ) (x : Space) :
    backwardTestWave_schwartzSlice hB hc hb hv hvc s x = backwardTestWave B c b v (s, x) := by
  simp only [backwardTestWave_schwartzSlice, HasCompactSupport.toSchwartzMap_toFun]

/-- The conjugated Schwartz wave slice agrees with applying the wave to
the conjugated compact spacetime test. -/
theorem backwardTestWave_schwartzSlice_conj {B : ST → Space} {c : ST → ℝ}
    {b : Fin 3 → Fin 3 → ST → ℝ} {v : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hb : ∀ i k, ContDiff ℝ ∞ (b i k))
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hv' : ContDiff ℝ ∞ (fun p ↦ conj (v p)))
    (hvc' : HasCompactSupport (fun p ↦ conj (v p))) (s : ℝ) :
    backwardTestWave_schwartzSlice hB hc hb hv' hvc' s =
      (backwardTestWave_schwartzSlice hB hc hb hv hvc s).postcompCLM
        Complex.conjCLE.toContinuousLinearMap := by
  ext x
  simp only [backwardTestWave_schwartzSlice_apply, SchwartzMap.postcompCLM_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, backwardTestWave_conj]

end NLW
