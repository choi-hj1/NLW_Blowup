module

public import NLW.Angular.DampedWithin
public import NLW.Angular.IncidentGenerator
public import NLW.Angular.RealSeries

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Complex damped transport off the incident lines

The complex characteristic integral is assembled from the two real characteristic
integrals. Its off-line lattice version uses the resonance partition of the incident labels.
-/

public section

open Set
open scoped ContDiff ComplexConjugate

namespace NLW

/-- The damped characteristic integral of a complex source, integrated in real coordinates. -/
@[expose] noncomputable def complexDampedTransport (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℂ) (z : ProfilePoint) : ℂ :=
  Complex.equivRealProdCLM.symm
    (dampedTransport b κ₀ v (fun w ↦ (f w).re) z,
      dampedTransport b κ₀ v (fun w ↦ (f w).im) z)

/-- The real part of complex damped transport is the transport of the real part. -/
@[simp] theorem complexDampedTransport_re (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℂ) (z : ProfilePoint) :
    (complexDampedTransport b κ₀ v f z).re = dampedTransport b κ₀ v (fun w ↦ (f w).re) z := rfl

/-- The imaginary part of complex damped transport is the transport of the imaginary part. -/
@[simp] theorem complexDampedTransport_im (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℂ) (z : ProfilePoint) :
    (complexDampedTransport b κ₀ v f z).im = dampedTransport b κ₀ v (fun w ↦ (f w).im) z := rfl

/-- Complex damped transport has zero initial data. -/
@[simp] theorem complexDampedTransport_initial (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℂ) (y : ℝ × ℝ) : complexDampedTransport b κ₀ v f (κ₀, y) = 0 := by
  apply Complex.ext <;> simp only [complexDampedTransport_re, complexDampedTransport_im,
    dampedTransport_initial, Complex.zero_re, Complex.zero_im]

/-- Complex damped transport preserves joint smoothness up to the lower time boundary. -/
theorem contDiffOn_complexDampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    ContDiffOn ℝ ∞ (complexDampedTransport b κ₀ v f) (profileDomain a) :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((contDiffOn_dampedTransport h₀ b v (Complex.reCLM.contDiff.comp_contDiffOn hf)).prodMk
      (contDiffOn_dampedTransport h₀ b v (Complex.imCLM.contDiff.comp_contDiffOn hf)))

/-- The within derivative in the characteristic direction plus damping equals the source. -/
theorem fderivWithin_complexDampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    fderivWithin ℝ (complexDampedTransport b κ₀ v f) (profileDomain a) z (1, v) +
      b • complexDampedTransport b κ₀ v f z = f z := by
  have hre : ContDiffOn ℝ ∞ (fun w ↦ (f w).re) (profileDomain a) :=
    Complex.reCLM.contDiff.comp_contDiffOn hf
  have him : ContDiffOn ℝ ∞ (fun w ↦ (f w).im) (profileDomain a) :=
    Complex.imCLM.contDiff.comp_contDiffOn hf
  have hR := ((contDiffOn_dampedTransport h₀ b v hre).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hI := ((contDiffOn_dampedTransport h₀ b v him).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hD := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp_hasFDerivWithinAt
    (hR.prodMk hI)
  have heq := hD.fderivWithin (uniqueDiffOn_profile_domain a z hz)
  change fderivWithin ℝ (complexDampedTransport b κ₀ v f) (profileDomain a) z = _ at heq
  rw [heq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, complexDampedTransport_re]
    change fderivWithin ℝ (dampedTransport b κ₀ v (fun w ↦ (f w).re))
      (profileDomain a) z (1, v) + b * dampedTransport b κ₀ v (fun w ↦ (f w).re) z = (f z).re
    rw [fderivWithin_dampedTransport h₀ b v hre hz, sub_add_cancel]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, complexDampedTransport_im]
    change fderivWithin ℝ (dampedTransport b κ₀ v (fun w ↦ (f w).im))
      (profileDomain a) z (1, v) + b * dampedTransport b κ₀ v (fun w ↦ (f w).im) z = (f z).im
    rw [fderivWithin_dampedTransport h₀ b v him hz, sub_add_cancel]

private theorem dampedTransport_congr_on {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f g : ProfilePoint → ℝ} (h : EqOn f g (profileDomain a))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    dampedTransport b κ₀ v f z = dampedTransport b κ₀ v g z := by
  unfold dampedTransport dampedIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (Real.exp (-b * (z.1 - t)) * ·)
    (h (show (t, z.2 - (z.1 - t) • v) ∈ profileDomain a from
      ⟨(le_min h₀ hz.1).trans ht.1, mem_univ _⟩))

private theorem dampedTransport_neg_source (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℝ) (z : ProfilePoint) :
    dampedTransport b κ₀ v (fun w ↦ -f w) z = -dampedTransport b κ₀ v f z := by
  simp only [dampedTransport, dampedIntegral, mul_neg, intervalIntegral.integral_neg]

/-- The value of complex damped transport on the closed half-space uses only source
values on that half-space. -/
theorem complexDampedTransport_congr_on {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f g : ProfilePoint → ℂ} (h : EqOn f g (profileDomain a)) :
    EqOn (complexDampedTransport b κ₀ v f) (complexDampedTransport b κ₀ v g) (profileDomain a) := by
  intro z hz
  apply Complex.ext
  · simp only [complexDampedTransport_re]
    exact dampedTransport_congr_on h₀ b v (fun w hw ↦ congrArg Complex.re (h hw)) hz
  · simp only [complexDampedTransport_im]
    exact dampedTransport_congr_on h₀ b v (fun w hw ↦ congrArg Complex.im (h hw)) hz

/-- Complex conjugation commutes with the real characteristic kernel. -/
theorem complexDampedTransport_conj (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℂ) (z : ProfilePoint) :
    complexDampedTransport b κ₀ v (fun w ↦ conj (f w)) z = conj (complexDampedTransport b κ₀ v f z) := by
  apply Complex.ext
  · simp only [complexDampedTransport_re, Complex.conj_re]
  · simp only [complexDampedTransport_im, Complex.conj_im, dampedTransport_neg_source]

/-- Reversing an angular label reverses both frequencies in the velocity ratio. -/
theorem lattice_velocity_neg (Λ : ℕ) (m : ℤ × ℤ) :
    latticeVelocity Λ (-m) = latticeVelocity Λ m := by
  simpa only [neg_one_zsmul] using lattice_velocity_zsmul Λ m (a := -1) (by decide)

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- The off-line resonance mask is invariant under reversing a lattice label. -/
theorem neg_mem_off_incident_resonances_iff (q : WaveLattice) :
    -q ∈ labels.offIncidentResonances ↔ q ∈ labels.offIncidentResonances := by
  have hdet (i : AngularIndex N) : angularLabelDet (labels.q i).1 (-q.1) =
      -angularLabelDet (labels.q i).1 q.1 := by
    simp only [angularLabelDet, Prod.fst_neg, Prod.snd_neg]
    ring
  change ((_ ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ (-q) = 0) ∧
      ∀ i, angularLabelDet (labels.q i).1 (-q).1 ≠ 0) ↔
    ((_ ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ q = 0) ∧
      ∀ i, angularLabelDet (labels.q i).1 q.1 ≠ 0)
  simp only [Prod.fst_neg, lattice_inward_symbol_neg, hdet, neg_ne_zero]

/-- Solve each off-line resonance with its lattice velocity and squared Euclidean damping.
The indicator extends the solution by zero over the remaining lattice modes. -/
@[expose] noncomputable def offIncidentDampedTransport (κ₀ : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  labels.offIncidentResonances.indicator
    (fun r ↦ complexDampedTransport (planarNormSq (latticeVelocity Λ r.1)) κ₀
      (latticeVelocity Λ r.1) (fun w ↦ f w r) z) q

/-- The off-line coefficient is the characteristic integral with that mode's parameters. -/
theorem offIncidentDampedTransport_apply_of_mem (κ₀ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) {q : WaveLattice} (hq : q ∈ labels.offIncidentResonances) :
    labels.offIncidentDampedTransport κ₀ f z q =
      complexDampedTransport (planarNormSq (latticeVelocity Λ q.1)) κ₀
        (latticeVelocity Λ q.1) (fun w ↦ f w q) z :=
  indicator_of_mem hq _

/-- Coefficients outside the off-line resonance mask vanish. -/
theorem offIncidentDampedTransport_apply_of_notMem (κ₀ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) {q : WaveLattice} (hq : q ∉ labels.offIncidentResonances) :
    labels.offIncidentDampedTransport κ₀ f z q = 0 :=
  indicator_of_notMem hq _

/-- Each slow slice is supported on the off-line resonances. -/
theorem support_offIncidentDampedTransport_subset (κ₀ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) :
    Function.support (labels.offIncidentDampedTransport κ₀ f z) ⊆ labels.offIncidentResonances :=
  fun _ h ↦ Classical.byContradiction fun hq ↦
    h (labels.offIncidentDampedTransport_apply_of_notMem κ₀ f z hq)

/-- Projecting the source onto the off-line resonances before solving gives the same solution. -/
theorem offIncidentDampedTransport_indicator (κ₀ : ℝ) (f : ProfilePoint → WaveLattice → ℂ) :
    labels.offIncidentDampedTransport κ₀ (fun z ↦ labels.offIncidentResonances.indicator (f z)) =
      labels.offIncidentDampedTransport κ₀ f := by
  funext z q
  by_cases hq : q ∈ labels.offIncidentResonances
  · simp only [labels.offIncidentDampedTransport_apply_of_mem κ₀ _ _ hq, indicator_of_mem hq]
  · simp only [labels.offIncidentDampedTransport_apply_of_notMem κ₀ _ _ hq]

/-- The entire lattice family has zero data at the initial time. -/
@[simp] theorem offIncidentDampedTransport_initial (κ₀ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (y : ℝ × ℝ) (q : WaveLattice) : labels.offIncidentDampedTransport κ₀ f (κ₀, y) q = 0 := by
  by_cases hq : q ∈ labels.offIncidentResonances
  · rw [labels.offIncidentDampedTransport_apply_of_mem κ₀ f _ hq, complexDampedTransport_initial]
  · exact labels.offIncidentDampedTransport_apply_of_notMem κ₀ f _ hq

/-- Smoothness of the forcing on the retained modes gives coefficientwise smoothness
throughout the closed profile half-space. -/
theorem contDiffOn_offIncidentDampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    {f : ProfilePoint → WaveLattice → ℂ}
    (hf : ∀ q ∈ labels.offIncidentResonances, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a))
    (q : WaveLattice) :
    ContDiffOn ℝ ∞ (fun z ↦ labels.offIncidentDampedTransport κ₀ f z q) (profileDomain a) := by
  by_cases hq : q ∈ labels.offIncidentResonances
  · simp only [labels.offIncidentDampedTransport_apply_of_mem κ₀ f _ hq]
    exact contDiffOn_complexDampedTransport h₀ _ _ (hf q hq)
  · simp only [labels.offIncidentDampedTransport_apply_of_notMem κ₀ f _ hq]
    exact contDiffOn_const

/-- The off-line coefficients are jointly smooth on every forward closed time slab. -/
theorem contDiffOn_offIncidentDampedTransport_slab {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (κ₁ : ℝ)
    {f : ProfilePoint → WaveLattice → ℂ}
    (hf : ∀ q ∈ labels.offIncidentResonances, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a))
    (q : WaveLattice) :
    ContDiffOn ℝ ∞ (fun z ↦ labels.offIncidentDampedTransport κ₀ f z q)
      (Icc κ₀ κ₁ ×ˢ (univ : Set (ℝ × ℝ))) :=
  (labels.contDiffOn_offIncidentDampedTransport h₀ hf q).mono
    (fun _ hz ↦ ⟨h₀.trans hz.1.1, hz.2⟩)

/-- The coefficientwise damped equation holds on the closed half-space, with the same
projection on the forcing as on the solution. -/
theorem fderivWithin_offIncidentDampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    {f : ProfilePoint → WaveLattice → ℂ}
    (hf : ∀ q ∈ labels.offIncidentResonances, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (q : WaveLattice) :
    fderivWithin ℝ (fun w ↦ labels.offIncidentDampedTransport κ₀ f w q) (profileDomain a) z
        (1, latticeVelocity Λ q.1) +
      planarNormSq (latticeVelocity Λ q.1) • labels.offIncidentDampedTransport κ₀ f z q =
      labels.offIncidentResonances.indicator (f z) q := by
  by_cases hq : q ∈ labels.offIncidentResonances
  · simp only [labels.offIncidentDampedTransport_apply_of_mem κ₀ f _ hq, indicator_of_mem hq]
    exact fderivWithin_complexDampedTransport h₀ _ _ (hf q hq) hz
  · simp only [labels.offIncidentDampedTransport_apply_of_notMem κ₀ f _ hq,
      indicator_of_notMem hq, fderivWithin_const_apply, smul_zero, add_zero]
    rfl

/-- On the closed half-space, conjugate symmetry of the source passes to the transported
family because the mask and the velocity agree at opposite modes. -/
theorem latticeConjSymmetric_offIncidentDampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    {f : ProfilePoint → WaveLattice → ℂ}
    (hf : ∀ z ∈ profileDomain a, LatticeConjSymmetric (f z))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    LatticeConjSymmetric (labels.offIncidentDampedTransport κ₀ f z) := by
  intro q
  have hm := labels.neg_mem_off_incident_resonances_iff q
  by_cases hq : q ∈ labels.offIncidentResonances
  · rw [labels.offIncidentDampedTransport_apply_of_mem κ₀ f _ (hm.mpr hq),
      labels.offIncidentDampedTransport_apply_of_mem κ₀ f _ hq, Prod.fst_neg, lattice_velocity_neg,
      ← complexDampedTransport_conj]
    exact complexDampedTransport_congr_on h₀ _ _ (fun w hw ↦ hf w hw q) hz
  · rw [labels.offIncidentDampedTransport_apply_of_notMem κ₀ f _ (fun h ↦ hq (hm.mp h)),
      labels.offIncidentDampedTransport_apply_of_notMem κ₀ f _ hq, map_zero]

/-- Under the resonance splitting the off-line solution is zero on every incident harmonic. -/
@[simp] theorem offIncidentDampedTransport_resonance_inl (κ₀ : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint)
    (ik : AngularIndex N × {k : ℤ // k ≠ 0}) :
    labels.offIncidentDampedTransport κ₀ f z (labels.resonanceIndexEquiv (Sum.inl ik)).val = 0 := by
  rw [labels.resonance_index_equiv_apply_inl]
  apply labels.offIncidentDampedTransport_apply_of_notMem
  intro h
  exact h.2 ik.1 (labels.primitive_harmonic_mem_incident_resonances ik.1 ik.2.property).2

/-- Under the resonance splitting the off-line branch returns the original characteristic integral. -/
@[simp] theorem offIncidentDampedTransport_resonance_inr (κ₀ : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (q : ↥labels.offIncidentResonances) :
    labels.offIncidentDampedTransport κ₀ f z (labels.resonanceIndexEquiv (Sum.inr q)).val =
      complexDampedTransport (planarNormSq (latticeVelocity Λ q.val.1)) κ₀
        (latticeVelocity Λ q.val.1) (fun w ↦ f w q.val) z := by
  rw [labels.resonance_index_equiv_apply_inr]
  exact labels.offIncidentDampedTransport_apply_of_mem κ₀ f z q.property

end IncidentLabels
end NLW
