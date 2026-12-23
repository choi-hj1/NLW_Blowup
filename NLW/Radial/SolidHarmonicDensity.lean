module

public import NLW.Radial.ModeForcingHarmonic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import all NLW.Radial.ModeForcingParity
import NLW.Angular.InverseEquation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Solid harmonic decomposition and spherical density

The radial-power Laplacian identity gives a finite decomposition of each homogeneous
polynomial. On the sphere, the radial factors are one.
-/

public section

open Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NLW

/-- An ambient solid harmonic, with the smoothness, homogeneity and Laplacian
conditions used by the mode-forcing API. -/
def IsSolidHarmonic (n : ℕ) (P : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ P ∧ (∀ (t : ℝ) x, P (t • x) = t ^ n * P x) ∧
    ∀ x, Laplacian.laplacian P x = 0

/-- A solid harmonic is smooth on the entire ambient space. -/
theorem IsSolidHarmonic.contDiff {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) : ContDiff ℝ ∞ P := hP.1

/-- A solid harmonic scales by the corresponding natural power. -/
theorem IsSolidHarmonic.homogeneous {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) (t : ℝ) (x : Space) : P (t • x) = t ^ n * P x :=
  hP.2.1 t x

/-- The ambient Laplacian of a solid harmonic vanishes everywhere. -/
theorem IsSolidHarmonic.laplacian_eq_zero {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) (x : Space) : Laplacian.laplacian P x = 0 :=
  hP.2.2 x

private theorem norm_pow_homogeneous (k n : ℕ) {P : Space → ℝ}
    (hP : ∀ (t : ℝ) x, P (t • x) = t ^ n * P x) (t : ℝ) (x : Space) :
    ‖t • x‖ ^ (2 * k) * P (t • x) = t ^ (n + 2 * k) * (‖x‖ ^ (2 * k) * P x) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, hP, pow_add,
    pow_mul (|t|) 2 k, sq_abs, ← pow_mul]
  ring

private theorem contDiff_norm_pow (k : ℕ) :
    ContDiff ℝ ∞ (fun x : Space => ‖x‖ ^ (2 * k)) := by
  simpa only [pow_mul] using (contDiff_norm_sq ℝ (E := Space) (n := ∞)).pow k

/-- The Laplacian of a positive even radial power times a solid harmonic is
the preceding radial power times that harmonic, with the explicit degree factor. -/
theorem laplacian_norm_pow_mul_solidHarmonic {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) (k : ℕ) (x : Space) :
    Laplacian.laplacian (fun y : Space => ‖y‖ ^ (2 * (k + 1)) * P y) x =
      (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3)) *
        (‖x‖ ^ (2 * k) * P x) := by
  rcases hP with ⟨hP, hhom, hlap⟩
  let F (y : Space) := ‖y‖ ^ (2 * (k + 1)) * P y
  let G (y : Space) := ‖y‖ ^ (2 * k) * P y
  let c : ℝ := 2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3)
  have hF : ContDiff ℝ ∞ F := (contDiff_norm_pow _).mul hP
  have hG : ContDiff ℝ ∞ G := (contDiff_norm_pow _).mul hP
  have hFhom : ∀ (t : ℝ) y, F (t • y) = t ^ ((n + 2 * k) + 2) * F y := by
    simpa only [show n + 2 * (k + 1) = (n + 2 * k) + 2 by omega] using
      norm_pow_homogeneous (k + 1) n hhom
  have hΔhom := laplacian_homogeneous_add_two hF hFhom
  have hGhom := norm_pow_homogeneous k n hhom
  have hsphere : (fun y : UnitSphere => F y) = fun y : UnitSphere => P y := by
    funext y
    simp only [F, mem_sphere_zero_iff_norm.mp y.property, one_pow, one_mul]
  have hs (y : UnitSphere) : Laplacian.laplacian F y = c * G y := by
    have heq := congrFun (congrArg sphereLaplacian hsphere) y
    rw [sphereLaplacian_restrict hF, sphereLaplacian_restrict hP,
      sphericalLaplaceAt_of_homogeneous hF hFhom, sphericalLaplaceAt_of_homogeneous hP hhom,
      hlap] at heq
    have hn := mem_sphere_zero_iff_norm.mp y.property
    simp only [F, hn, one_pow, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at heq
    dsimp only [G, c]
    rw [hn, one_pow, one_mul]
    linear_combination heq
  change Laplacian.laplacian F x = c * G x
  apply congrFun (Continuous.ext_on (dense_compl_singleton (0 : Space))
    (contDiff_laplacian_mode hF).continuous (continuous_const.mul hG.continuous) ?_) x
  intro y hy
  have hy₀ : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (show y ≠ 0 from hy)
  let u : UnitSphere := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ hy₀])⟩
  have hu : ‖y‖ • (u : Space) = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hy₀, one_smul]
  rw [← hu]
  change Laplacian.laplacian F (‖y‖ • (u : Space)) = c * (‖‖y‖ • (u : Space)‖ ^ (2 * k) * P (‖y‖ • (u : Space)))
  rw [hΔhom, hs, hGhom]
  ring

private theorem laplacian_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → Space → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (x : Space) :
    Laplacian.laplacian (fun y => ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, Laplacian.laplacian (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := hF i (Finset.mem_insert_self i s)
    have h₂ : ∀ j ∈ s, ContDiff ℝ ∞ (F j) := fun j hj =>
      hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [show (fun y => F i y + ∑ j ∈ s, F j y) =
        F i + (fun y => ∑ j ∈ s, F j y) from rfl,
      (h₁.contDiffAt.of_le (by simp)).laplacian_add
        ((ContDiff.sum h₂).contDiffAt.of_le (by simp)), ih h₂]

/-- A smooth ambient function homogeneous of natural degree is a homogeneous
polynomial, with a finite expansion in coordinate products. -/
theorem exists_coordinate_expansion_of_homogeneous {n : ℕ} {P : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) (hhom : ∀ (t : ℝ) x, P (t • x) = t ^ n * P x) :
    ∃ a : (Fin n → Fin 3) → ℝ, ∀ x : Space,
      P x = ∑ b, a b * ∏ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (b j)) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := iteratedFDeriv ℝ n P 0
  let C : ℝ := n.factorial
  have hC : C ≠ 0 := by dsimp [C]; exact_mod_cast Nat.factorial_ne_zero n
  refine ⟨fun b => C⁻¹ * D (fun j => e (b j)), fun x => ?_⟩
  have hdiag : C * P x = D (fun _ => x) := by
    have h := iteratedDeriv_smul_line hP n x 0
    rw [show (fun t : ℝ => P (t • x)) = fun t => t ^ n * P x from funext fun t => hhom t x,
      iteratedDeriv_mul_const_field] at h
    simpa only [iteratedDeriv_fun_pow_zero, eq_self, ite_true, zero_smul] using h
  have hexpand : D (fun _ => x) =
      ∑ b : Fin n → Fin 3, (∏ j, inner ℝ (e (b j)) x) * D (fun j => e (b j)) := by
    calc
      D (fun _ => x) = D (fun _ => ∑ i, inner ℝ (e i) x • e i) := by
        simp only [e.sum_repr' x]
      _ = _ := by
        rw [show D (fun _ => ∑ i, inner ℝ (e i) x • e i) =
            ∑ b : Fin n → Fin 3, D (fun j => inner ℝ (e (b j)) x • e (b j)) from
          D.toMultilinearMap.map_sum (fun _ i => inner ℝ (e i) x • e i)]
        simp only [D.map_smul_univ, smul_eq_mul]
  calc
    P x = C⁻¹ * (C * P x) := by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    _ = _ := by
      rw [hdiag, hexpand, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- The finite harmonic decomposition of a degree-`n` homogeneous polynomial.
The summand with radial power `2*j` has harmonic degree `n-2*j`. -/
theorem exists_solidHarmonic_decomposition {n : ℕ} {P : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) (hhom : ∀ (t : ℝ) x, P (t • x) = t ^ n * P x) :
    ∃ H : ℕ → Space → ℝ, (∀ j ≤ n / 2, IsSolidHarmonic (n - 2 * j) (H j)) ∧
      ∀ x, P x = ∑ j ∈ Finset.range (n / 2 + 1), ‖x‖ ^ (2 * j) * H j x := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    rcases n with _ | _ | n
    · refine ⟨fun _ => P, fun j hj => ?_, fun x => by simp⟩
      have : j = 0 := by omega
      subst j
      exact ⟨hP, hhom, laplacian_eq_zero_of_homogeneous_small hP hhom (by decide)⟩
    · refine ⟨fun _ => P, fun j hj => ?_, fun x => by simp⟩
      have : j = 0 := by omega
      subst j
      exact ⟨hP, hhom, laplacian_eq_zero_of_homogeneous_small hP hhom (by decide)⟩
    · obtain ⟨H, hH, hsum⟩ := ih n (by omega) (contDiff_laplacian_mode hP)
        (laplacian_homogeneous_add_two hP hhom)
      let s := Finset.range (n / 2 + 1)
      let c (j : ℕ) : ℝ := 2 * ((j : ℝ) + 1) * (2 * (↑(n - 2 * j) : ℝ) + 2 * (j : ℝ) + 3)
      let F (j : ℕ) (x : Space) := (c j)⁻¹ * (‖x‖ ^ (2 * (j + 1)) * H j x)
      let Q (x : Space) := ∑ j ∈ s, F j x
      have hjle {j : ℕ} (hj : j ∈ s) : j ≤ n / 2 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc (j : ℕ) : c j ≠ 0 := by dsimp only [c]; positivity
      have hF (j : ℕ) (hj : j ∈ s) : ContDiff ℝ ∞ (F j) :=
        contDiff_const.mul ((contDiff_norm_pow _).mul (hH j (hjle hj)).1)
      have hQ : ContDiff ℝ ∞ Q := ContDiff.sum hF
      have hQhom (t : ℝ) (x : Space) : Q (t • x) = t ^ (n + 2) * Q x := by
        simp only [Q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hd : n - 2 * j + 2 * (j + 1) = n + 2 := by have := hjle hj; omega
        dsimp only [F]
        rw [norm_pow_homogeneous _ _ (hH j (hjle hj)).2.1, hd]
        ring
      have hQlap (x : Space) : Laplacian.laplacian Q x = Laplacian.laplacian P x := by
        rw [laplacian_finset_sum s F hF, hsum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hd : ContDiffAt ℝ 2 (fun y : Space => ‖y‖ ^ (2 * (j + 1)) * H j y) x :=
          (((contDiff_norm_pow _).mul (hH j (hjle hj)).1).contDiffAt.of_le (by simp))
        rw [show F j = (c j)⁻¹ • (fun y : Space => ‖y‖ ^ (2 * (j + 1)) * H j y) from rfl,
          InnerProductSpace.laplacian_smul _ hd,
          laplacian_norm_pow_mul_solidHarmonic (hH j (hjle hj))]
        change (c j)⁻¹ * (c j * _) = _
        rw [← mul_assoc, inv_mul_cancel₀ (hc j), one_mul]
      refine ⟨(fun j => match j with | 0 => P - Q | j + 1 => (c j)⁻¹ • H j), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          refine ⟨hP.sub hQ, fun t x => ?_, fun x => ?_⟩
          · simp only [Pi.sub_apply, hhom, hQhom, Nat.mul_zero, Nat.sub_zero, mul_sub]
          · rw [(hP.contDiffAt.of_le (by simp)).laplacian_sub (hQ.contDiffAt.of_le (by simp)),
              hQlap, sub_self]
        | succ j =>
          have hj' : j ≤ n / 2 := by omega
          have hd : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
          rw [hd]
          obtain ⟨h, hh, hl⟩ := hH j hj'
          refine ⟨contDiff_const.smul h, fun t x => ?_, fun x => ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul, hh]
            ring
          · rw [InnerProductSpace.laplacian_smul _ (h.contDiffAt.of_le (by simp)), hl, smul_zero]
      · intro x
        rw [show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega, Finset.sum_range_succ']
        have heq : (∑ j ∈ s, ‖x‖ ^ (2 * (j + 1)) * ((c j)⁻¹ • H j) x) = Q x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [F, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        simp only [Nat.mul_zero, pow_zero, one_mul, Pi.sub_apply]
        ring

/-- Restriction of a solid harmonic to the unit sphere as a continuous function. -/
@[expose] def solidHarmonicRestriction {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) : C(UnitSphere, ℝ) :=
  ⟨fun y => P y, hP.contDiff.continuous.comp continuous_subtypeVal⟩

/-- The family of continuous restrictions of solid harmonics of all degrees. -/
@[expose] def solidHarmonicRestrictions : Set C(UnitSphere, ℝ) :=
  {f | ∃ (n : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic n P),
    solidHarmonicRestriction hP = f}

private def sphereHomogeneousRestrictions : Set C(UnitSphere, ℝ) :=
  {f | ∃ (n : ℕ) (P : Space → ℝ), ContDiff ℝ ∞ P ∧
    (∀ (t : ℝ) x, P (t • x) = t ^ n * P x) ∧ ∀ y : UnitSphere, f y = P y}

private theorem sphereHomogeneousRestrictions_mul {f g : C(UnitSphere, ℝ)}
    (hf : f ∈ sphereHomogeneousRestrictions) (hg : g ∈ sphereHomogeneousRestrictions) :
    f * g ∈ sphereHomogeneousRestrictions := by
  obtain ⟨m, P, hP, hPhom, hPf⟩ := hf
  obtain ⟨n, Q, hQ, hQhom, hQg⟩ := hg
  exact ⟨m + n, fun x => P x * Q x, hP.mul hQ,
    fun t x => by
      change P (t • x) * Q (t • x) = _
      rw [hPhom, hQhom, pow_add]
      ring,
    fun y => by simp only [mul_apply, hPf, hQg]⟩

private def spherePolynomialAlgebra : Subalgebra ℝ C(UnitSphere, ℝ) where
  carrier := Submodule.span ℝ sphereHomogeneousRestrictions
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℝ sphereHomogeneousRestrictions at hf
    change g ∈ Submodule.span ℝ sphereHomogeneousRestrictions at hg
    change f * g ∈ Submodule.span ℝ sphereHomogeneousRestrictions
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      exact Submodule.subset_span (sphereHomogeneousRestrictions_mul hf hg)
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ ha hb => simpa only [add_mul] using add_mem ha hb
    | add_right _ _ _ _ _ _ ha hb => simpa only [mul_add] using add_mem ha hb
    | smul_left r _ _ _ _ h =>
      simpa only [smul_mul_assoc] using Submodule.smul_mem _ r h
    | smul_right r _ _ _ _ h =>
      simpa only [mul_smul_comm] using Submodule.smul_mem _ r h
  add_mem' := (Submodule.span ℝ sphereHomogeneousRestrictions).add_mem
  algebraMap_mem' r := Submodule.subset_span
    ⟨0, fun _ => r, contDiff_const, fun _ _ => by simp, fun _ => rfl⟩

private theorem spherePolynomialAlgebra_separatesPoints :
    spherePolynomialAlgebra.SeparatesPoints := by
  intro x y hxy
  let L : Space →L[ℝ] ℝ := innerSL ℝ ((x : Space) - (y : Space))
  let f : C(UnitSphere, ℝ) := ⟨fun z => L z, L.continuous.comp continuous_subtypeVal⟩
  have hf : f ∈ spherePolynomialAlgebra := Submodule.subset_span
    ⟨1, L, L.contDiff, fun t z => by simp only [map_smul, pow_one, smul_eq_mul], fun _ => rfl⟩
  refine ⟨f, ⟨f, hf, rfl⟩, ?_⟩
  intro h
  change L (x : Space) = L (y : Space) at h
  have hz : L ((x : Space) - (y : Space)) = 0 := by
    rw [map_sub, sub_eq_zero.mpr h]
  change inner ℝ ((x : Space) - (y : Space)) ((x : Space) - (y : Space)) = 0 at hz
  exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))

private theorem sphereHomogeneousRestrictions_subset_span :
    sphereHomogeneousRestrictions ⊆ Submodule.span ℝ solidHarmonicRestrictions := by
  intro f hf
  obtain ⟨n, P, hP, hhom, hf⟩ := hf
  obtain ⟨H, hH, hsum⟩ := exists_solidHarmonic_decomposition hP hhom
  classical
  let R (j : ℕ) : C(UnitSphere, ℝ) :=
    if hj : j ≤ n / 2 then solidHarmonicRestriction (hH j hj) else 0
  have heq : f = ∑ j ∈ Finset.range (n / 2 + 1), R j := by
    ext y
    rw [sum_apply, hf, hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [R, dite_eq_left hj', mem_sphere_zero_iff_norm.mp y.property, one_pow, one_mul]
    rfl
  rw [heq]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show R j = solidHarmonicRestriction (hH j hj') from dite_eq_left hj']
  exact Submodule.subset_span ⟨_, _, _, rfl⟩

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Finite linear combinations of the spherical restrictions of solid harmonics
are uniformly dense in the real continuous functions on the unit sphere. -/
theorem span_solidHarmonicRestrictions_closure_eq_top :
    (Submodule.span ℝ solidHarmonicRestrictions).topologicalClosure = ⊤ := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    spherePolynomialAlgebra spherePolynomialAlgebra_separatesPoints
  have h₁ : spherePolynomialAlgebra.toSubmodule ≤
      Submodule.span ℝ solidHarmonicRestrictions :=
    Submodule.span_le.mpr sphereHomogeneousRestrictions_subset_span
  have h₂ : spherePolynomialAlgebra.toSubmodule.topologicalClosure = ⊤ :=
    congrArg Subalgebra.toSubmodule h
  apply top_unique
  rw [← h₂]
  exact Submodule.topologicalClosure_mono h₁

open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The square-integrable class of a solid harmonic restricted to the round
unit sphere with the normalized measure. -/
noncomputable def solidHarmonicRestrictionL2 {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) : Lp ℝ 2 sphereProb :=
  ContinuousMap.toLp 2 sphereProb ℝ (solidHarmonicRestriction hP)

/-- The square-integrable representative agrees almost everywhere with the
original solid harmonic on the sphere. -/
theorem coe_solidHarmonicRestrictionL2 {n : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic n P) :
    solidHarmonicRestrictionL2 hP =ᵐ[sphereProb] fun y : UnitSphere => P y :=
  ContinuousMap.coeFn_toLp sphereProb (solidHarmonicRestriction hP)

/-- Solid harmonic restrictions linearly span a dense subspace of real
`L²(UnitSphere, sphereProb)`. -/
theorem span_solidHarmonicRestrictionL2_closure_eq_top :
    (Submodule.span ℝ {f : Lp ℝ 2 sphereProb |
      ∃ (n : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic n P),
        solidHarmonicRestrictionL2 hP = f}).topologicalClosure = ⊤ := by
  have hd := (ContinuousMap.toLp_denseRange ℝ sphereProb ℝ
    (p := 2) (by norm_num)).topologicalClosure_map_submodule
      span_solidHarmonicRestrictions_closure_eq_top
  have hset : (ContinuousMap.toLp 2 sphereProb ℝ) '' solidHarmonicRestrictions =
      {f : Lp ℝ 2 sphereProb | ∃ (n : ℕ) (P : Space → ℝ) (hP : IsSolidHarmonic n P),
        solidHarmonicRestrictionL2 hP = f} := by
    ext f
    constructor
    · rintro ⟨g, ⟨n, P, hP, rfl⟩, rfl⟩
      exact ⟨n, P, hP, rfl⟩
    · rintro ⟨n, P, hP, rfl⟩
      exact ⟨solidHarmonicRestriction hP, ⟨n, P, hP, rfl⟩, rfl⟩
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, hset] using hd

end NLW
