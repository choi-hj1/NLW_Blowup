module

public import NLW.Scalar.LogBandTransport

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

public section

namespace NLW

open scoped BigOperators

/-- The ordered principal-symbol bracket: the covector derivative of the
first symbol multiplies the spatial derivative of the second. -/
@[expose] noncomputable def logBandRadialBracket
    (f g : Space × Space → ℝ) (p : Space × Space) : ℝ :=
  ∑ j : Fin 3,
    (fderiv ℝ f p (0, EuclideanSpace.basisFun (Fin 3) ℝ j) *
        fderiv ℝ g p (EuclideanSpace.basisFun (Fin 3) ℝ j, 0) -
      fderiv ℝ f p (EuclideanSpace.basisFun (Fin 3) ℝ j, 0) *
        fderiv ℝ g p (0, EuclideanSpace.basisFun (Fin 3) ℝ j))

private theorem radial_fderiv_comp_apply
    {f : Space × Space → ℝ} {F : ℝ → ℝ} {p : Space × Space} {a : ℝ}
    (hf : DifferentiableAt ℝ f p) (hF : HasDerivAt F a (f p)) (d : Space × Space) :
    fderiv ℝ (fun x => F (f x)) p d = a * fderiv ℝ f p d := by
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
    congrArg (fun L : (Space × Space) →L[ℝ] ℝ => L d)
      (hF.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

private theorem radial_clm_add_apply
    (A B : (Space × Space) →L[ℝ] ℝ) (d : Space × Space) :
    (A + B) d = A d + B d := rfl

private theorem radial_clm_smul_apply
    (c : ℝ) (A : (Space × Space) →L[ℝ] ℝ) (d : Space × Space) :
    (c • A) d = c • A d := rfl

private theorem radial_fderiv_mul_apply
    {f g : Space × Space → ℝ} {p : Space × Space}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (d : Space × Space) :
    fderiv ℝ (fun x => f x * g x) p d =
      f p * fderiv ℝ g p d + g p * fderiv ℝ f p d := by
  change fderiv ℝ (f * g) p d = _
  simpa only [radial_clm_add_apply, radial_clm_smul_apply, smul_eq_mul, add_comm] using
    congrArg (fun L : (Space × Space) →L[ℝ] ℝ => L d)
      (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

/-- The derivative of the radial window cancels exactly. Only the radius at
the evaluation point needs to be nonzero. -/
theorem logBandRadialBracket_window
    {k q : Space × Space → ℝ} {ω : ℝ → ℝ} {p : Space × Space} {V : ℝ}
    (hk : DifferentiableAt ℝ k p) (hk₀ : k p ≠ 0)
    (hω : DifferentiableAt ℝ ω (k p)) (hq : DifferentiableAt ℝ q p) :
    logBandRadialBracket (fun x => V / k x) (fun x => ω (k x) * q x) p =
      -V / k p ^ 2 * ω (k p) * logBandRadialBracket k q p := by
  have hP : HasDerivAt (fun r : ℝ => V / r) (-V / k p ^ 2) (k p) := by
    change HasDerivAt ((fun _ : ℝ => V) / id) (-V / k p ^ 2) (k p)
    simpa using (hasDerivAt_const (k p) V).div (hasDerivAt_id (k p)) hk₀
  have hcomp : DifferentiableAt ℝ (fun x => ω (k x)) p := hω.comp p hk
  unfold logBandRadialBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [radial_fderiv_comp_apply hk hP, radial_fderiv_mul_apply hcomp hq,
    radial_fderiv_comp_apply hk hω.hasDerivAt]
  ring

private theorem radial_fderiv_add_apply
    {g h : Space × Space → ℝ} {p : Space × Space}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) (d : Space × Space) :
    fderiv ℝ (fun x => g x + h x) p d =
      fderiv ℝ g p d + fderiv ℝ h p d := by
  change fderiv ℝ (g + h) p d = _
  exact congrArg (fun L : (Space × Space) →L[ℝ] ℝ => L d)
    (hg.hasFDerivAt.add hh.hasFDerivAt).fderiv

private theorem radialBracket_add_right
    (f : Space × Space → ℝ) {g h : Space × Space → ℝ} {p : Space × Space}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    logBandRadialBracket f (fun x => g x + h x) p =
      logBandRadialBracket f g p + logBandRadialBracket f h p := by
  simp only [logBandRadialBracket, radial_fderiv_add_apply hg hh]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem radialBracket_sum_right
    {ι : Type*} (s : Finset ι) (f : Space × Space → ℝ)
    (g : ι → Space × Space → ℝ) {p : Space × Space}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) p) :
    DifferentiableAt ℝ (fun x => ∑ i ∈ s, g i x) p ∧
      logBandRadialBracket f (fun x => ∑ i ∈ s, g i x) p =
        ∑ i ∈ s, logBandRadialBracket f (g i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simp only [Finset.sum_empty]
        exact differentiableAt_const _
      · simp [logBandRadialBracket]
  | @insert i s hi ih =>
      have hgi := hg i (Finset.mem_insert_self i s)
      obtain ⟨hgs, he⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi]
      exact ⟨hgi.add hgs, (radialBracket_add_right f hgi hgs).trans
        (congrArg (fun r : ℝ => logBandRadialBracket f (g i) p + r) he)⟩

/-- A finite radial partition leaves only the brackets of the unwindowed
tests. Constant band cutoffs may be included in the tests. -/
theorem logBandRadialBracket_sum_windows
    {ι : Type*} (s : Finset ι)
    {k : Space × Space → ℝ} {ω : ι → ℝ → ℝ} {q : ι → Space × Space → ℝ}
    {p : Space × Space} {V : ℝ}
    (hk : DifferentiableAt ℝ k p) (hk₀ : k p ≠ 0)
    (hω : ∀ i ∈ s, DifferentiableAt ℝ (ω i) (k p))
    (hq : ∀ i ∈ s, DifferentiableAt ℝ (q i) p) :
    logBandRadialBracket (fun x => V / k x)
        (fun x => ∑ i ∈ s, (ω i (k x) * q i x)) p =
      -V / k p ^ 2 * ∑ i ∈ s, (ω i (k p) * logBandRadialBracket k (q i) p) := by
  calc
    _ = ∑ i ∈ s, logBandRadialBracket (fun x => V / k x)
        (fun x => ω i (k x) * q i x) p :=
      (radialBracket_sum_right s (fun x => V / k x)
        (fun i x => ω i (k x) * q i x)
        (fun i hi => ((hω i hi).comp p hk).mul (hq i hi))).2
    _ = ∑ i ∈ s, ((-V / k p ^ 2) *
        (ω i (k p) * logBandRadialBracket k (q i) p)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [logBandRadialBracket_window hk hk₀ (hω i hi) (hq i hi), mul_assoc]
    _ = _ := by rw [Finset.mul_sum]

/-- The bound uses only the mass of the nonnegative weights, not their
derivatives or the widths of their transition regions. -/
theorem abs_logBandRadialBracket_sum_windows_le
    {ι : Type*} (s : Finset ι)
    {k : Space × Space → ℝ} {ω : ι → ℝ → ℝ} {q : ι → Space × Space → ℝ}
    {p : Space × Space} {V J C : ℝ}
    (hk : DifferentiableAt ℝ k p) (hJ : 0 < J) (hJk : J ≤ k p)
    (hω : ∀ i ∈ s, DifferentiableAt ℝ (ω i) (k p))
    (hq : ∀ i ∈ s, DifferentiableAt ℝ (q i) p)
    (hweight : ∀ i ∈ s, 0 ≤ ω i (k p))
    (hmass : (∑ i ∈ s, ω i (k p)) ≤ 1)
    (hC₀ : 0 ≤ C) (hC : ∀ i ∈ s, |logBandRadialBracket k (q i) p| ≤ C) :
    |logBandRadialBracket (fun x => V / k x)
        (fun x => ∑ i ∈ s, (ω i (k x) * q i x)) p| ≤ C * |V| / J ^ 2 := by
  have hkpos : 0 < k p := hJ.trans_le hJk
  have hsq : J ^ 2 ≤ k p ^ 2 := by
    simpa only [pow_two] using mul_le_mul hJk hJk hJ.le hkpos.le
  have hcoef : |-V / k p ^ 2| ≤ |V| / J ^ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (k p))]
    exact div_le_div_of_nonneg_left (abs_nonneg V) (pow_pos hJ 2) hsq
  let b : ι → ℝ := fun i => ω i (k p) * logBandRadialBracket k (q i) p
  have htriangle : |∑ i ∈ s, b i| ≤ ∑ i ∈ s, |b i| := by
    apply abs_le.mpr
    constructor
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun i _ => neg_abs_le (b i))
    · exact Finset.sum_le_sum (fun i _ => le_abs_self (b i))
  have hsum : |∑ i ∈ s, b i| ≤ C := by
    calc
      _ ≤ ∑ i ∈ s, |b i| := htriangle
      _ ≤ ∑ i ∈ s, (ω i (k p) * C) := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp only [b]
        rw [abs_mul, abs_of_nonneg (hweight i hi)]
        exact mul_le_mul_of_nonneg_left (hC i hi) (hweight i hi)
      _ = (∑ i ∈ s, ω i (k p)) * C := by rw [Finset.sum_mul]
      _ ≤ C := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass hC₀
  rw [logBandRadialBracket_sum_windows s hk hkpos.ne' hω hq, abs_mul]
  change |-V / k p ^ 2| * |∑ i ∈ s, b i| ≤ C * |V| / J ^ 2
  calc
    _ ≤ (|V| / J ^ 2) * C :=
      mul_le_mul hcoef hsum (abs_nonneg _) (div_nonneg (abs_nonneg V) (sq_nonneg J))
    _ = _ := by ring

/-- Direct specialization to the logarithmic band weights. Differentiating
their affine arguments requires no lower bound on the widths. -/
theorem logBandRadialBracket_sum_logBandWeight
    (s : Finset ℕ) {F₀ : ℝ → ℝ} {n w : ℕ → ℝ}
    {k : Space × Space → ℝ} {q : ℕ → Space × Space → ℝ}
    {p : Space × Space} {V : ℝ}
    (hk : DifferentiableAt ℝ k p) (hk₀ : k p ≠ 0)
    (hF₀ : Differentiable ℝ F₀)
    (hq : ∀ j ∈ s, DifferentiableAt ℝ (q j) p) :
    logBandRadialBracket (fun x => V / k x)
        (fun x => ∑ j ∈ s, (logBandWeight F₀ n w j (k x) * q j x)) p =
      -V / k p ^ 2 *
        ∑ j ∈ s, (logBandWeight F₀ n w j (k p) * logBandRadialBracket k (q j) p) := by
  refine logBandRadialBracket_sum_windows (ω := logBandWeight F₀ n w) s hk hk₀ ?_ hq
  intro j _
  have harg (i : ℕ) :
      DifferentiableAt ℝ (fun r : ℝ => (r - n i) / w i) (k p) :=
    (differentiableAt_id.sub_const (n i)).div_const (w i)
  unfold logBandWeight
  exact (hF₀.differentiableAt.comp (k p) (harg j)).sub
    (hF₀.differentiableAt.comp (k p) (harg (j + 1)))

end NLW
