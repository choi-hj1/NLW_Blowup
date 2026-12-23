module

public import NLW.Angular.LineWave

/-! # Finite superposition of resonant waves

Finite sums preserve rapid decay, conjugate symmetry, and resonant support.
Reconstruction commutes with these sums and with summation of their normalized
radial primitives.
-/

public section

open scoped BigOperators ComplexConjugate ContDiff

namespace NLW

variable {ι : Type*} {s : Finset ι} {c : ι → WaveLattice → ℂ}

/-- A finite sum of rapidly decaying coefficient families is rapidly decaying. -/
theorem rapid_lattice_finset_sum (hc : ∀ i ∈ s, RapidLattice (c i)) :
    RapidLattice (fun q ↦ ∑ i ∈ s, c i q) := by
  intro j
  have hs : Summable (fun q : WaveLattice ↦ ∑ i ∈ s, latticeWeight q ^ j * ‖c i q‖) :=
    summable_sum (fun i hi ↦ hc i hi j)
  refine hs.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)

/-- A finite sum of conjugate-symmetric coefficient families is conjugate symmetric. -/
theorem lattice_conj_symmetric_finset_sum (hc : ∀ i ∈ s, LatticeConjSymmetric (c i)) :
    LatticeConjSymmetric (fun q ↦ ∑ i ∈ s, c i q) := by
  intro q
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ hc i hi q)

/-- A common support bound on the summands also bounds the support of the sum. -/
theorem support_lattice_finset_sum_subset {S : Set WaveLattice}
    (hc : ∀ i ∈ s, Function.support (c i) ⊆ S) :
    Function.support (fun q ↦ ∑ i ∈ s, c i q) ⊆ S := by
  intro q hq
  by_contra h
  exact hq (Finset.sum_eq_zero fun i hi ↦ by
    by_contra hn
    exact h (hc i hi hn))

/-- Reconstructing a finite coefficient sum gives the sum of the reconstructed fields. -/
theorem lattice_reconstruct_finset_sum (hc : ∀ i ∈ s, RapidLattice (c i))
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (fun q ↦ ∑ i ∈ s, c i q) θ x =
      ∑ i ∈ s, latticeReconstruct d (c i) θ x := by
  simp only [latticeReconstruct, latticeSeries, Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun i hi ↦
    summable_lattice_series (hc i hi) (norm_lattice_char d θ x))

/-- The coefficientwise radial primitive commutes with finite sums. -/
theorem lattice_radial_primitive_finset_sum (d : ℕ) (s : Finset ι)
    (c : ι → WaveLattice → ℂ) (q : WaveLattice) :
    latticeRadialPrimitive d (fun r ↦ ∑ i ∈ s, c i r) q =
      ∑ i ∈ s, latticeRadialPrimitive d (c i) q := by
  simp only [latticeRadialPrimitive, Finset.sum_div]

/-- The primitive reconstructed from a finite coefficient sum is the sum of the
individually reconstructed primitives. -/
theorem lattice_reconstruct_radial_primitive_finset_sum (hc : ∀ i ∈ s, RapidLattice (c i))
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (latticeRadialPrimitive d (fun q ↦ ∑ i ∈ s, c i q)) θ x =
      ∑ i ∈ s, latticeReconstruct d (latticeRadialPrimitive d (c i)) θ x := by
  rw [show latticeRadialPrimitive d (fun q ↦ ∑ i ∈ s, c i q) =
    (fun q ↦ ∑ i ∈ s, latticeRadialPrimitive d (c i) q) from
      funext (lattice_radial_primitive_finset_sum d s c)]
  exact lattice_reconstruct_finset_sum (fun i hi ↦ (hc i hi).radial_primitive d) d θ x

/-- A finite family of rapidly decaying, conjugate-symmetric resonant waves with
nonzero angular and radial labels has a real reconstructed sum. Its normalized
radial primitive is real, solves the homogeneous inward principal equation, and
has radial derivative equal to half the sum of the reconstructed fields. -/
theorem resonant_wave_superposition [Fintype ι] {P d Λ : ℕ} (hd : 0 < d)
    (c : ι → WaveLattice → ℂ)
    (hrapid : ∀ i, RapidLattice (c i)) (hconj : ∀ i, LatticeConjSymmetric (c i))
    (hsupport : ∀ i, Function.support (c i) ⊆
      {q | latticeInwardSymbol P d Λ q = 0 ∧ q.1 ≠ 0 ∧ quadValue q.2 ≠ 0}) :
    let C : WaveLattice → ℂ := fun q ↦ ∑ i, c i q
    let F := latticeReconstruct d (latticeRadialPrimitive d C)
    RapidLattice C ∧ LatticeConjSymmetric C ∧
      Function.support C ⊆
        {q | latticeInwardSymbol P d Λ q = 0 ∧ q.1 ≠ 0 ∧ quadValue q.2 ≠ 0} ∧
      (∀ θ x, latticeReconstruct d C θ x = ∑ i, latticeReconstruct d (c i) θ x) ∧
      (∀ θ x, (latticeReconstruct d C θ x).im = 0) ∧
      RapidLattice (latticeRadialPrimitive d C) ∧
      LatticeConjSymmetric (latticeRadialPrimitive d C) ∧
      (∀ θ x, F θ x = ∑ i, latticeReconstruct d (latticeRadialPrimitive d (c i)) θ x) ∧
      (∀ θ x, (F θ x).im = 0) ∧
      latticePrincipalOperator P Λ F = 0 ∧
      (∀ θ x, HasDerivAt (F θ) ((∑ i, latticeReconstruct d (c i) θ x) / 2) x) := by
  dsimp only
  have hCrapid := rapid_lattice_finset_sum (s := Finset.univ) (fun i _ ↦ hrapid i)
  have hCconj := lattice_conj_symmetric_finset_sum (s := Finset.univ) (fun i _ ↦ hconj i)
  have hCsupport := support_lattice_finset_sum_subset (s := Finset.univ) (fun i _ ↦ hsupport i)
  have hzero : ∀ q, quadValue q.2 = 0 → (∑ i, c i q) = 0 := by
    intro q hq
    by_contra hn
    exact (hCsupport hn).2.2 hq
  have hreconstruct := lattice_reconstruct_finset_sum (s := Finset.univ)
    (fun i _ ↦ hrapid i) d
  have hFconj := hCconj.radial_primitive d
  refine ⟨hCrapid, hCconj, hCsupport, hreconstruct, hCconj.im_reconstruct d,
    hCrapid.radial_primitive d, hFconj,
    lattice_reconstruct_radial_primitive_finset_sum (fun i _ ↦ hrapid i) d,
    hFconj.im_reconstruct d,
    lattice_principal_operator_reconstruct_radial_primitive_eq_zero hCrapid
      (fun _ hq ↦ (hCsupport hq).1), ?_⟩
  intro θ x
  rw [← hreconstruct θ x]
  exact hasDerivAt_lattice_reconstruct_radial_primitive hd hCrapid hzero θ x

/-- Smooth, real-valued, zero-mean periodic profiles on finitely many resonant lines
give a real inward potential whose radial derivative is half their sum at the
respective lattice phases. -/
theorem resonant_line_wave_superposition [Fintype ι] {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) (hΛ : 0 < Λ) (q : ι → WaveLattice) (f : ι → ℝ → ℂ)
    (hq : ∀ i, (q i).1 ≠ 0) (hres : ∀ i, latticeInwardSymbol P d Λ (q i) = 0)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Function.Periodic (f i) (2 * Real.pi))
    (hreal : ∀ i t, (f i t).im = 0)
    (hmean : ∀ i, (∫ t in (0 : ℝ)..(2 * Real.pi), f i t) = 0) :
    let C : WaveLattice → ℂ := fun r ↦ ∑ i, lineWaveCoefficients (q i) (f i) r
    let F := latticeReconstruct d (latticeRadialPrimitive d C)
    (∀ θ x, (F θ x).im = 0) ∧ latticePrincipalOperator P Λ F = 0 ∧
    (∀ θ x, HasDerivAt (F θ) ((∑ i, f i (waveLatticePhase d θ x (q i))) / 2) x) := by
  have hsupport (i : ι) := support_line_wave_coefficients_subset (hq i) (hres i) (hmean i)
  obtain ⟨_, _, _, _, _, _, _, _, him, hoperator, hderiv⟩ := resonant_wave_superposition hd
    (fun i ↦ lineWaveCoefficients (q i) (f i))
    (fun i ↦ rapid_lattice_line_wave_coefficients (hq i) (hf i) (hp i))
    (fun i ↦ lattice_conj_symmetric_line_wave_coefficients (hq i) (hreal i))
    (fun i r hr ↦ ⟨(hsupport i hr).1, (hsupport i hr).2, fun hrad ↦
      hr (apply_eq_zero_of_radial_label_eq_zero_of_support_subset_resonances
        hP hΛ (hsupport i) hrad)⟩)
  refine ⟨him, hoperator, fun θ x ↦ ?_⟩
  simpa only [lattice_reconstruct_line_wave_coefficients (hq _) (hf _) (hp _)] using hderiv θ x

end NLW
