module

public import NLW.Angular.ComplexDamped
public import NLW.Angular.JetTransport

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted mixed slow jets for complex lattice transport

Real-linear coordinate projections commute with within derivatives and bound their
norms by the complex jet norm. Recombining the two transported jets gives weighted
coefficient estimates and an absolute lattice sum on the closed time slab.
-/

public section

open Set
open scoped ContDiff ComplexConjugate

namespace NLW

/-- The zero-data characteristic integral for a complex forcing on the wave lattice. -/
@[expose] noncomputable def complexLatticeDampedTransport (Λ : ℕ) (a : ℝ)
    (f : WaveLattice → ProfilePoint → ℂ) (m : WaveLattice) : ProfilePoint → ℂ :=
  complexDampedTransport (planarNormSq (latticeVelocity Λ m.1)) a (latticeVelocity Λ m.1) (f m)

private theorem norm_profile_jet_comp_le {a : ℝ} {f : ProfilePoint → ℂ} {z : ProfilePoint}
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, ‖L w‖ ≤ ‖w‖)
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (hz : z ∈ profileDomain a) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (L ∘ f) (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ k f (profileDomain a) z‖ := by
  have hnorm : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one (fun w ↦ by simpa only [one_mul] using hL w)
  calc
    _ ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ k f (profileDomain a) z‖ :=
      L.norm_iteratedFDerivWithin_comp_left (hf z hz) (uniqueDiffOn_profile_domain a) hz (by simp)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (one_mul _)

/-- The complex mixed jet norm is bounded by the sum of the two coordinate jet norms. -/
theorem norm_iteratedFDerivWithin_le_re_add_im {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k f (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ k (Complex.reCLM ∘ f) (profileDomain a) z‖ +
      ‖iteratedFDerivWithin ℝ k (Complex.imCLM ∘ f) (profileDomain a) z‖ := by
  let J := iteratedFDerivWithin ℝ k f (profileDomain a) z
  rw [Complex.reCLM.iteratedFDerivWithin_comp_left (hf z hz)
      (uniqueDiffOn_profile_domain a) hz (by simp),
    Complex.imCLM.iteratedFDerivWithin_comp_left (hf z hz)
      (uniqueDiffOn_profile_domain a) hz (by simp)]
  change ‖J‖ ≤ ‖Complex.reCLM.compContinuousMultilinearMap J‖ +
    ‖Complex.imCLM.compContinuousMultilinearMap J‖
  refine ContinuousMultilinearMap.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun v ↦ ?_)
  rw [add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im (J v)).trans
    (add_le_add
      (by simpa only [Real.norm_eq_abs, ContinuousLinearMap.compContinuousMultilinearMap_coe,
          Function.comp_apply, Complex.reCLM_apply] using
        (Complex.reCLM.compContinuousMultilinearMap J).le_opNorm v)
      (by simpa only [Real.norm_eq_abs, ContinuousLinearMap.compContinuousMultilinearMap_coe,
          Function.comp_apply, Complex.imCLM_apply] using
        (Complex.imCLM.compContinuousMultilinearMap J).le_opNorm v))

/-- Complex lattice damped transport preserves smoothness up to the initial slice. -/
theorem contDiffOn_complexLatticeDampedTransport {Λ : ℕ} {a : ℝ}
    {f : WaveLattice → ProfilePoint → ℂ} {m : WaveLattice}
    (hf : ContDiffOn ℝ ∞ (f m) (profileDomain a)) :
    ContDiffOn ℝ ∞ (complexLatticeDampedTransport Λ a f m) (profileDomain a) :=
  contDiffOn_complexDampedTransport le_rfl _ _ hf

/-- The characteristic integral preserves conjugate symmetry on the profile half-space.
Both velocity and squared damping agree at opposite lattice labels. -/
theorem latticeConjSymmetric_complexLatticeDampedTransport {Λ : ℕ} {a : ℝ}
    {f : WaveLattice → ProfilePoint → ℂ}
    (hf : ∀ z ∈ profileDomain a, LatticeConjSymmetric (fun m ↦ f m z))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    LatticeConjSymmetric (fun m ↦ complexLatticeDampedTransport Λ a f m z) := by
  intro m
  simp only [complexLatticeDampedTransport, Prod.fst_neg, lattice_velocity_neg,
    ← complexDampedTransport_conj]
  exact complexDampedTransport_congr_on le_rfl _ _ (fun w hw ↦ hf w hw m) hz

/-- Reversing a lattice label conjugates each mixed slow jet, including at the initial slice. -/
theorem iteratedFDerivWithin_complexLatticeDampedTransport_neg {Λ : ℕ} {a : ℝ}
    {f : WaveLattice → ProfilePoint → ℂ} (m : WaveLattice)
    (hf : ContDiffOn ℝ ∞ (f m) (profileDomain a))
    (hsym : ∀ z ∈ profileDomain a, LatticeConjSymmetric (fun r ↦ f r z))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (k : ℕ) :
    iteratedFDerivWithin ℝ k (complexLatticeDampedTransport Λ a f (-m)) (profileDomain a) z =
      Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ k (complexLatticeDampedTransport Λ a f m) (profileDomain a) z) := by
  have heq : EqOn (complexLatticeDampedTransport Λ a f (-m))
      (Complex.conjCLE.toContinuousLinearMap ∘ complexLatticeDampedTransport Λ a f m)
      (profileDomain a) := fun w hw ↦
    latticeConjSymmetric_complexLatticeDampedTransport (Λ := Λ) hsym hw m
  rw [iteratedFDerivWithin_congr heq hz]
  exact Complex.conjCLE.toContinuousLinearMap.iteratedFDerivWithin_comp_left
    (contDiffOn_complexLatticeDampedTransport hf z hz) (uniqueDiffOn_profile_domain a) hz (by simp)

/-- The unmasked lattice operator gives the inward coefficient on a retained off-line resonance. -/
theorem IncidentLabels.offIncidentDampedTransport_eq_complexLatticeDampedTransport
    {N Λ : ℕ} (labels : IncidentLabels N Λ) (a : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    {m : WaveLattice} (hm : m ∈ labels.offIncidentResonances) :
    (fun z ↦ labels.offIncidentDampedTransport a f z m) =
      complexLatticeDampedTransport Λ a (fun r z ↦ f z r) m :=
  funext (fun z ↦ labels.offIncidentDampedTransport_apply_of_mem a f z hm)

/-- Every mixed slow jet through order `n` of complex lattice damped transport obeys
the weighted real estimate with a factor of two. The constant `C` can be the same
as for real forcing and depends only on the two weight orders. -/
theorem exists_mul_norm_iteratedFDerivWithin_complexLatticeDampedTransport_le (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {a e M D₁ b : ℝ} {q : ℤ} {ρ : (ℝ × ℝ) → ℝ}
        {f : WaveLattice → ProfilePoint → ℂ} (n : ℕ),
        0 < Λ → 0 ≤ a → 0 ≤ M → 0 < D₁ → LipschitzWith 1 ρ →
        (∀ y, 0 ≤ ρ y) →
        (∀ m, m.1 ≠ 0 → ContDiffOn ℝ ∞ (f m) (profileDomain a)) →
        (∀ k ≤ n, ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h *
            latticeWeight m ^ (q + 4 * (n : ℤ) + 2 * (h : ℤ))) *
            ‖iteratedFDerivWithin ℝ k (f m) (profileDomain a) z‖ ≤ M * D₁ ^ b) →
        ∀ k ≤ n, ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h * latticeWeight m ^ q) *
            ‖iteratedFDerivWithin ℝ k (complexLatticeDampedTransport Λ a f m)
              (profileDomain a) z‖ ≤
            2 * ((3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) * (M * D₁ ^ b)) := by
  obtain ⟨C, hC, htransport⟩ :=
    exists_mul_norm_iteratedFDerivWithin_latticeDampedTransport_le j h
  refine ⟨C, hC, ?_⟩
  intro Λ a e M D₁ b q ρ f n hΛ ha hM hD₁ hρ hρ₀ hf hsource k hk m hm z hz
  have hweight (p : ℤ) (u : WaveLattice) (x : ProfilePoint) (hx : x.1 ∈ Icc a e) :
      0 ≤ (1 + x.1) ^ j * (1 + ρ x.2) ^ h * latticeWeight u ^ p := by
    have hx₀ := ha.trans hx.1
    have hy := hρ₀ x.2
    have hw : 0 < latticeWeight u := zero_lt_one.trans_le (one_le_lattice_weight u)
    positivity
  have hcomponent (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, ‖L w‖ ≤ ‖w‖) :=
    htransport (q := q) (f := fun u ↦ L ∘ f u) n hΛ ha hM hD₁ hρ hρ₀
      (fun u hu ↦ L.contDiff.comp_contDiffOn (hf u hu))
      (fun l hl u hu x hx ↦
        (mul_le_mul_of_nonneg_left
          (norm_profile_jet_comp_le L hL (hf u hu) ⟨hx.1, mem_univ _⟩ l)
          (hweight _ u x hx)).trans (hsource l hl u hu x hx))
      k hk m hm z hz
  have hR := hcomponent Complex.reCLM
    (fun w ↦ by simpa only [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm w)
  have hI := hcomponent Complex.imCLM
    (fun w ↦ by simpa only [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm w)
  have hu := norm_iteratedFDerivWithin_le_re_add_im
    (contDiffOn_complexLatticeDampedTransport (Λ := Λ) (a := a) (hf m hm))
    (z := z) ⟨hz.1, mem_univ _⟩ k
  have hRe : Complex.reCLM ∘ complexLatticeDampedTransport Λ a f m =
      latticeDampedTransport Λ a (fun u ↦ Complex.reCLM ∘ f u) m := by
    funext x
    simp only [Function.comp_apply, Complex.reCLM_apply, complexLatticeDampedTransport,
      complexDampedTransport_re, latticeDampedTransport, Function.comp_def]
  have hIm : Complex.imCLM ∘ complexLatticeDampedTransport Λ a f m =
      latticeDampedTransport Λ a (fun u ↦ Complex.imCLM ∘ f u) m := by
    funext x
    simp only [Function.comp_apply, Complex.imCLM_apply, complexLatticeDampedTransport,
      complexDampedTransport_im, latticeDampedTransport, Function.comp_def]
  rw [hRe, hIm] at hu
  have hweighted := mul_le_mul_of_nonneg_left hu (hweight q m z hz)
  rw [mul_add] at hweighted
  exact hweighted.trans ((add_le_add hR hI).trans_eq (two_mul _).symm)

/-- Eight extra lattice powers give an absolute sum of the complex mixed slow jets over
any collection of nonzero angular modes. Here the spatial weight is the distance
to `S`. Only the forcing on the summed modes enters the estimate. The factor `profileJetLatticeConstant` is universal for the wave lattice. -/
theorem exists_tsum_weighted_iteratedFDerivWithin_complexLatticeDampedTransport_le (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {a e M D₁ b : ℝ} {q : ℤ} {S : Set (ℝ × ℝ)}
        {f : WaveLattice → ProfilePoint → ℂ} (n : ℕ) (B : Set WaveLattice),
        0 < Λ → 0 ≤ a → 0 ≤ M → 0 < D₁ →
        (∀ m ∈ B, m.1 ≠ 0) →
        (∀ m ∈ B, ContDiffOn ℝ ∞ (f m) (profileDomain a)) →
        (∀ k ≤ n, ∀ m ∈ B, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h *
            latticeWeight m ^ (q + 8 + 4 * (n : ℤ) + 2 * (h : ℤ))) *
            ‖iteratedFDerivWithin ℝ k (f m) (profileDomain a) z‖ ≤ M * D₁ ^ b) →
        ∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          let term (m : B) :=
            ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h * latticeWeight m.val ^ q) *
              ‖iteratedFDerivWithin ℝ k (complexLatticeDampedTransport Λ a f m.val)
                (profileDomain a) z‖
          Summable term ∧ (∑' m, term m) ≤
            2 * ((3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) *
              (M * D₁ ^ b)) * profileJetLatticeConstant := by
  obtain ⟨C, hC, htransport⟩ := exists_mul_norm_iteratedFDerivWithin_complexLatticeDampedTransport_le j h
  refine ⟨C, hC, ?_⟩
  intro Λ a e M D₁ b q S f n B hΛ ha hM hD₁ hB hf hsource k hk z hz term
  classical
  let g := B.indicator f
  have hgf (m : WaveLattice) (hm : m ∈ B) : g m = f m := indicator_of_mem hm _
  have hg (m : WaveLattice) (_ : m.1 ≠ 0) : ContDiffOn ℝ ∞ (g m) (profileDomain a) := by
    by_cases hm : m ∈ B
    · rw [hgf m hm]
      exact hf m hm
    · rw [show g m = 0 from indicator_of_notMem hm _]
      exact contDiffOn_const
  have hsource' (l : ℕ) (hl : l ≤ n) (m : WaveLattice) (_ : m.1 ≠ 0)
      (x : ProfilePoint) (hx : x.1 ∈ Icc a e) :
      ((1 + x.1) ^ j * (1 + Metric.infDist x.2 S) ^ h *
        latticeWeight m ^ (q + 8 + 4 * (n : ℤ) + 2 * (h : ℤ))) *
        ‖iteratedFDerivWithin ℝ l (g m) (profileDomain a) x‖ ≤ M * D₁ ^ b := by
    by_cases hm : m ∈ B
    · rw [hgf m hm]
      exact hsource l hl m hm x hx
    · rw [show g m = 0 from indicator_of_notMem hm _, iteratedFDerivWithin_zero,
        Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg hM (Real.rpow_nonneg hD₁.le _)
  let A := 2 * ((3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) * (M * D₁ ^ b))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let major (m : WaveLattice) := A * (latticeWeight m)⁻¹ ^ 8
  have hmajor : Summable major := summable_inv_lattice_weight_pow_eight.mul_left A
  have hmajor₀ (m : WaveLattice) : 0 ≤ major m := by
    have hm : 0 < latticeWeight m := zero_lt_one.trans_le (one_le_lattice_weight m)
    dsimp only [major]
    positivity
  have hterm₀ (m : B) : 0 ≤ term m := by
    have hm : 0 < latticeWeight m.val := zero_lt_one.trans_le (one_le_lattice_weight m.val)
    have ht := ha.trans hz.1
    have hy : 0 ≤ Metric.infDist z.2 S := Metric.infDist_nonneg
    dsimp only [term]
    positivity
  have hle (m : B) : term m ≤ major m.val := by
    have hm : 0 < latticeWeight m.val := zero_lt_one.trans_le (one_le_lattice_weight m.val)
    have hpoint := htransport n hΛ ha hM hD₁ (Metric.lipschitz_infDist_pt S)
      (fun _ ↦ Metric.infDist_nonneg) hg hsource' k hk m.val (hB m.val m.property) z hz
    have heq : complexLatticeDampedTransport Λ a g m.val =
        complexLatticeDampedTransport Λ a f m.val := by
      rw [complexLatticeDampedTransport, complexLatticeDampedTransport, hgf m.val m.property]
    rw [heq] at hpoint
    simp only [zpow_add₀ hm.ne', zpow_ofNat] at hpoint
    have hweighted : term m * latticeWeight m.val ^ 8 ≤ A := by
      dsimp only [term]
      exact (le_of_eq (by ring)).trans hpoint
    dsimp only [major]
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hm 8)).2 hweighted
  have hs : Summable term := (hmajor.subtype (· ∈ B)).of_nonneg_of_le hterm₀ hle
  refine ⟨hs, (hs.tsum_le_tsum hle (hmajor.subtype (· ∈ B))).trans ?_⟩
  calc
    (∑' m : B, major m.val) ≤ ∑' m : WaveLattice, major m :=
      Summable.tsum_subtype_le major B hmajor₀ hmajor
    _ = _ := by rw [profileJetLatticeConstant, ← summable_inv_lattice_weight_pow_eight.tsum_mul_left]

/-- Weighted absolute summation of the actual inward coefficients on the off-line resonances.
The source estimates are required only on those resonances. -/
theorem IncidentLabels.exists_tsum_weighted_iteratedFDerivWithin_offIncidentDampedTransport_le
    (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N Λ : ℕ} (labels : IncidentLabels N Λ) {a e M D₁ b : ℝ} {q : ℤ}
        {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ} (n : ℕ),
        0 < Λ → 0 ≤ a → 0 ≤ M → 0 < D₁ →
        (∀ m ∈ labels.offIncidentResonances,
          ContDiffOn ℝ ∞ (fun z ↦ f z m) (profileDomain a)) →
        (∀ k ≤ n, ∀ m ∈ labels.offIncidentResonances, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h *
            latticeWeight m ^ (q + 8 + 4 * (n : ℤ) + 2 * (h : ℤ))) *
            ‖iteratedFDerivWithin ℝ k (fun w ↦ f w m) (profileDomain a) z‖ ≤ M * D₁ ^ b) →
        ∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          let term (m : labels.offIncidentResonances) :=
            ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h * latticeWeight m.val ^ q) *
              ‖iteratedFDerivWithin ℝ k (fun w ↦ labels.offIncidentDampedTransport a f w m.val)
                (profileDomain a) z‖
          Summable term ∧ (∑' m, term m) ≤
            2 * ((3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) *
              (M * D₁ ^ b)) * profileJetLatticeConstant := by
  obtain ⟨C, hC, hsum⟩ :=
    exists_tsum_weighted_iteratedFDerivWithin_complexLatticeDampedTransport_le j h
  refine ⟨C, hC, ?_⟩
  intro N Λ labels a e M D₁ b q S f n hΛ ha hM hD₁ hf hsource k hk z hz term
  have hB (m : WaveLattice) (hm : m ∈ labels.offIncidentResonances) : m.1 ≠ 0 := hm.1.1
  have hbound := hsum (f := fun m w ↦ f w m) n labels.offIncidentResonances
    hΛ ha hM hD₁ hB hf hsource k hk z hz
  have hterm : term = fun m : labels.offIncidentResonances ↦
      ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h * latticeWeight m.val ^ q) *
        ‖iteratedFDerivWithin ℝ k (complexLatticeDampedTransport Λ a (fun r w ↦ f w r) m.val)
          (profileDomain a) z‖ := by
    funext m
    dsimp only [term]
    rw [labels.offIncidentDampedTransport_eq_complexLatticeDampedTransport a f m.property]
  rw [hterm]
  exact hbound

end NLW
