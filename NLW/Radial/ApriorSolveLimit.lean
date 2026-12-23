module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.Ultrafilter.Defs

import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Limits of solution operators

Section 5.6, step 3 of the proof of Proposition 5.3. Solution operators `S n` with a uniform bound
have a weak limit `S₀` along one ultrafilter, for all sources at once. The limit is linear in the
source, and every eventual upper bound on `‖R a (S n y)‖`, for a specified bounded linear map `R a`,
holds for `‖R a (S₀ y)‖`, for each `a` and `y`. The equation `T n (S n y) = κ y` passes to the limit
when it is tested against functionals `φ` for which `φ ∘ T n` converges in the norm of the dual
space. In the paper these are the smooth test functions, on which the adjoints converge strongly.
Norm convergence of `T n` is a special case.

Strong convergence `T n x → T₀ x` of uniformly bounded operators does not suffice. See
`NLW.Radial.ApriorSolveStrong`.
-/

public section

open Filter
open scoped InnerProductSpace InnerProduct Topology

namespace NLW

section Weak

variable {ι X Y Z : Type*} {l : Filter ι}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Weak lower semicontinuity of the norm, for weak convergence stated with functionals. -/
theorem norm_le_of_tendsto_functional [NormedSpace ℝ X] [l.NeBot] {u : ι → X} {x : X} {M : ℝ}
    (hu : ∀ φ : StrongDual ℝ X, Tendsto (fun n ↦ φ (u n)) l (𝓝 (φ x)))
    (hM : ∀ᶠ n in l, ‖u n‖ ≤ M) : ‖x‖ ≤ M := by
  obtain ⟨φ, hφ, hx⟩ := exists_dual_vector'' ℝ x
  have hx' : φ x = ‖x‖ := hx
  rw [← hx']
  refine le_of_tendsto (hu φ) (hM.mono fun n hn ↦ ?_)
  exact (le_abs_self _).trans ((φ.le_of_opNorm_le hφ (u n)).trans (by rwa [one_mul]))

/-- If the functionals `φ ∘ T n` converge in norm, they may be evaluated along a bounded weakly
convergent family. -/
theorem tendsto_functional_apply [NormedSpace ℝ X] {T : ι → X →L[ℝ] Z} {T₀ : X →L[ℝ] Z}
    {φ : StrongDual ℝ Z} {u : ι → X} {x : X} {M : ℝ}
    (hT : Tendsto (fun n ↦ φ.comp (T n)) l (𝓝 (φ.comp T₀)))
    (hu : Tendsto (fun n ↦ φ (T₀ (u n))) l (𝓝 (φ (T₀ x)))) (hM : ∀ᶠ n in l, ‖u n‖ ≤ M) :
    Tendsto (fun n ↦ φ (T n (u n))) l (𝓝 (φ (T₀ x))) := by
  have hnorm : Tendsto (fun n ↦ ‖φ.comp (T n) - φ.comp T₀‖ * M) l (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hT).mul_const M
  have herr : Tendsto (fun n ↦ (φ.comp (T n) - φ.comp T₀) (u n)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hM.mono fun n hn ↦ ?_) hnorm
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hsum := herr.add hu
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  change φ (T n (u n)) - φ (T₀ (u n)) + φ (T₀ (u n)) = φ (T n (u n))
  exact sub_add_cancel _ _

variable [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Operators with a uniform bound from a normed space to a Hilbert space converge weakly on every
vector along one ultrafilter. The limit is a bounded operator with the same bound. -/
theorem exists_ultrafilter_weakLimit_of_norm_le [l.NeBot] (S : ι → Y →L[ℝ] X) {K : ℝ}
    (hS : ∀ y, ∀ᶠ n in l, ‖S n y‖ ≤ K * ‖y‖) :
    ∃ (F : Ultrafilter ι) (S₀ : Y →L[ℝ] X), (F : Filter ι) ≤ l ∧ (∀ y, ‖S₀ y‖ ≤ K * ‖y‖) ∧
      ∀ (φ : StrongDual ℝ X) (y : Y), Tendsto (fun n ↦ φ (S n y)) F (𝓝 (φ (S₀ y))) := by
  let F := Ultrafilter.of l
  have hF : (F : Filter ι) ≤ l := Ultrafilter.of_le l
  have h (y : Y) : ∃ x : X, ‖x‖ ≤ K * ‖y‖ ∧
      ∀ φ : StrongDual ℝ X, Tendsto (fun n ↦ φ (S n y)) F (𝓝 (φ x)) := by
    obtain ⟨g, x, hg, hgF, hx, hw⟩ :=
      exists_weak_limit_of_eventually_norm_le ((hS y).filter_mono hF)
    have he : g = F := F.unique hgF
    refine ⟨x, hx, fun φ ↦ ?_⟩
    simpa only [InnerProductSpace.toDual_symm_apply, he] using
      tendsto_weakSpace_iff_inner.mp hw ((InnerProductSpace.toDual ℝ X).symm φ)
  choose G hGn hG using h
  let L : Y →ₗ[ℝ] X :=
    { toFun := G
      map_add' := fun a b ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ ↦ by
        refine tendsto_nhds_unique (hG (a + b) φ) ?_
        simpa only [map_add] using (hG a φ).add (hG b φ)
      map_smul' := fun c a ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ ↦ by
        refine tendsto_nhds_unique (hG (c • a) φ) ?_
        simpa only [map_smul, RingHom.id_apply] using (hG a φ).const_smul c }
  exact ⟨F, L.mkContinuous K hGn, hF, hGn, fun φ y ↦ hG y φ⟩

end Weak

section Solve

variable {ι X Y Z W : Type*} {l : Filter ι} [l.NeBot]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Limit of solution operators, tested form** (Section 5.6, `τ → 0`). The operators `S n` have a
uniform bound, and the equation `T n (S n y) = κ y` holds in `Z` in the limit against each
functional `φ q` of a family which separates the points of `Z`. For each `q` the functionals `φ q ∘
T n` converge to `φ q ∘ T₀` in norm, which means that the adjoints converge strongly on each fixed
test. No bound for `T n` is needed. Then there is one bounded operator `S₀` with the same bound,
with all bounds `‖R a (S₀ y)‖ ≤ r a y`, and with `T₀ (S₀ y) = κ y` for every `y`. -/
theorem exists_limit_solve_of_tests {Q : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H : W → Type*} [∀ a, NormedAddCommGroup (H a)] [∀ a, NormedSpace ℝ (H a)]
    (S : ι → Y →L[ℝ] X) (T : ι → X →L[ℝ] Z) (T₀ : X →L[ℝ] Z) (κ : Y →L[ℝ] Z)
    (R : (a : W) → X →L[ℝ] H a) (r : W → Y → ℝ) {K : ℝ} (φ : Q → StrongDual ℝ Z)
    (hφ : ∀ z, (∀ q, φ q z = 0) → z = 0) (hS : ∀ y, ∀ᶠ n in l, ‖S n y‖ ≤ K * ‖y‖)
    (hR : ∀ a y, ∀ᶠ n in l, ‖R a (S n y)‖ ≤ r a y)
    (hT : ∀ q, Tendsto (fun n ↦ (φ q).comp (T n)) l (𝓝 ((φ q).comp T₀)))
    (heq : ∀ q y, Tendsto (fun n ↦ φ q (T n (S n y))) l (𝓝 (φ q (κ y)))) :
    ∃ S₀ : Y →L[ℝ] X, (∀ y, ‖S₀ y‖ ≤ K * ‖y‖) ∧ (∀ a y, ‖R a (S₀ y)‖ ≤ r a y) ∧
      ∀ y, T₀ (S₀ y) = κ y := by
  obtain ⟨F, S₀, hF, hS₀, hw⟩ := exists_ultrafilter_weakLimit_of_norm_le S hS
  refine ⟨S₀, hS₀, fun a y ↦ ?_, fun y ↦ ?_⟩
  · exact norm_le_of_tendsto_functional (l := (F : Filter ι)) (u := fun n ↦ R a (S n y))
      (fun ψ ↦ hw (ψ.comp (R a)) y) ((hR a y).filter_mono hF)
  · refine sub_eq_zero.mp (hφ _ fun q ↦ ?_)
    rw [map_sub, sub_eq_zero]
    exact tendsto_nhds_unique
      (tendsto_functional_apply ((hT q).mono_left hF) (hw ((φ q).comp T₀) y)
        ((hS y).filter_mono hF))
      ((heq q y).mono_left hF)

/-- **Limit of solution operators** (Section 5.6, `τ → 0`). The operators `S n` have a uniform bound
and satisfy `T n (S n y) = κ y`, and `T n → T₀` in operator norm. Then there is a bounded operator
`S₀` with the same bound, with all bounds `‖R a (S₀ y)‖ ≤ r a y` for one and the same limit, and
with `T₀ (S₀ y) = κ y`. -/
theorem exists_limit_solve [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H : W → Type*} [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℝ (H a)]
    [∀ a, CompleteSpace (H a)]
    (S : ι → Y →L[ℝ] X) (T : ι → X →L[ℝ] Z) (T₀ : X →L[ℝ] Z) (κ : Y →L[ℝ] Z)
    (R : (a : W) → X →L[ℝ] H a) (r : W → Y → ℝ) {K : ℝ}
    (hS : ∀ᶠ n in l, ∀ y, ‖S n y‖ ≤ K * ‖y‖) (hR : ∀ᶠ n in l, ∀ a y, ‖R a (S n y)‖ ≤ r a y)
    (hT : Tendsto T l (𝓝 T₀)) (heq : ∀ᶠ n in l, ∀ y, T n (S n y) = κ y) :
    ∃ S₀ : Y →L[ℝ] X, (∀ y, ‖S₀ y‖ ≤ K * ‖y‖) ∧ (∀ a y, ‖R a (S₀ y)‖ ≤ r a y) ∧
      ∀ y, T₀ (S₀ y) = κ y := by
  refine exists_limit_solve_of_tests S T T₀ κ R r (fun φ : StrongDual ℝ Z ↦ φ)
    (fun z hz ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) hz)
    (fun y ↦ hS.mono fun n h ↦ h y) (fun a y ↦ hR.mono fun n h ↦ h a y) (fun φ ↦ ?_)
    (fun φ y ↦ tendsto_const_nhds.congr' (heq.mono fun n h ↦ (congrArg φ (h y)).symm))
  exact ((continuous_const.clm_comp continuous_id).tendsto T₀).comp hT

/-- **Limit of solution operators for equations in a larger space** (Section 5.6, `τ → 0`: the
adjoints converge strongly on each fixed smooth test). The equations `T n (S n y) = κ y` hold in a
Hilbert space `Z`, and the adjoints `(T n)†` converge strongly on a dense set `D` of tests. No norm
convergence and no bound for `T n` is assumed. Strong convergence of `T n` itself is not enough. -/
theorem exists_limit_solve_of_adjoint_tendsto [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] {H : W → Type*} [∀ a, NormedAddCommGroup (H a)] [∀ a, NormedSpace ℝ (H a)]
    (S : ι → Y →L[ℝ] X) (T : ι → X →L[ℝ] Z) (T₀ : X →L[ℝ] Z) (κ : Y →L[ℝ] Z)
    (R : (a : W) → X →L[ℝ] H a) (r : W → Y → ℝ) {K : ℝ} {D : Set Z} (hD : Dense D)
    (hS : ∀ᶠ n in l, ∀ y, ‖S n y‖ ≤ K * ‖y‖) (hR : ∀ᶠ n in l, ∀ a y, ‖R a (S n y)‖ ≤ r a y)
    (hT : ∀ z ∈ D, Tendsto (fun n ↦ ((T n)†) z) l (𝓝 ((T₀†) z)))
    (heq : ∀ᶠ n in l, ∀ y, T n (S n y) = κ y) :
    ∃ S₀ : Y →L[ℝ] X, (∀ y, ‖S₀ y‖ ≤ K * ‖y‖) ∧ (∀ a y, ‖R a (S₀ y)‖ ≤ r a y) ∧
      ∀ y, T₀ (S₀ y) = κ y := by
  have hcomp (A : X →L[ℝ] Z) (z : Z) : (innerSL ℝ z).comp A = innerSL ℝ ((A†) z) := by
    ext x
    exact (ContinuousLinearMap.adjoint_inner_left A x z).symm
  refine exists_limit_solve_of_tests S T T₀ κ R r (fun z : D ↦ innerSL ℝ (z : Z))
    (fun w hw ↦ hD.eq_zero_of_inner_right ℝ fun z hz ↦ hw ⟨z, hz⟩)
    (fun y ↦ hS.mono fun n h ↦ h y) (fun a y ↦ hR.mono fun n h ↦ h a y) (fun z ↦ ?_)
    (fun z y ↦ tendsto_const_nhds.congr'
      (heq.mono fun n h ↦ (congrArg (innerSL ℝ (z : Z)) (h y)).symm))
  simp only [hcomp]
  exact ((innerSL ℝ).continuous.tendsto _).comp (hT z z.property)

end Solve

end NLW
