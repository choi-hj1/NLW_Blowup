module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.AtTopBot.Finset
import NLW.Oscillator.LinearEvolution

/-! # Finite-mode Galerkin evolution

Compress an affine linear equation to finitely many modes, solve it on the finite
coordinate space, and extend the path by zero. The integrated equation is exact on
every retained mode, with the time restriction used by the Galerkin limit theorem.
-/

public section

namespace NLW

open Filter Set
open scoped Topology Interval

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "H" => lp (fun _ : ι => E) 2

/-- The projection on a finite set of modes in the square-summable coordinate space. -/
noncomputable def galerkinProjection (S : Finset ι) : H →L[ℝ] H := by
  classical
  exact ∑ k ∈ S, (lp.singleContinuousLinearMap ℝ (fun _ : ι => E) 2 k).comp
    (lp.evalCLM ℝ (fun _ : ι => E) 2 k)

open scoped Classical in
/-- The projection keeps the selected coordinates and sets the others to zero. -/
theorem galerkinProjection_apply (S : Finset ι) (x : H) (k : ι) :
    galerkinProjection S x k = if k ∈ S then x k else 0 := by
  classical
  simp only [galerkinProjection, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, Finset.sum_eq_single k, lp.single_apply_self]
    · exact fun j _ hj => lp.single_apply_ne _ _ _ (Ne.symm hj)
    · exact fun h => (h hk).elim
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun h => hk (h.symm ▸ hj))

/-- Coordinate truncation is contractive in the square-summable norm. -/
theorem norm_galerkinProjection_le (S : Finset ι) (x : H) :
    ‖galerkinProjection S x‖ ≤ ‖x‖ := by
  classical
  apply lp.norm_mono (by simp)
  intro k
  rw [galerkinProjection_apply]
  split
  · exact le_rfl
  · exact (norm_zero (E := E)).le.trans (norm_nonneg _)

/-- An increasing exhaustive family of finite mode projections converges strongly
to the identity. -/
theorem tendsto_galerkinProjection (S : ℕ → Finset ι) (hS : Monotone S)
    (hexhaust : ∀ k, ∃ n, k ∈ S n) (x : H) :
    Tendsto (fun n => galerkinProjection (S n) x) atTop (𝓝 x) := by
  classical
  have hx : Tendsto (fun s : Finset ι => ∑ k ∈ s, lp.single 2 k (x k)) atTop (𝓝 x) :=
    lp.hasSum_single (by simp) x
  have h := hx.comp (hS.tendsto_atTop_finset hexhaust)
  change Tendsto (fun n => ∑ k ∈ S n, lp.single 2 k (x k)) atTop (𝓝 x) at h
  simpa only [galerkinProjection, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
    using h

private noncomputable def restrictModes (S : Finset ι) : H →L[ℝ] (S → E) :=
  ContinuousLinearMap.pi fun k : S => lp.evalCLM ℝ (fun _ : ι => E) 2 k

private noncomputable def extendModes (S : Finset ι) : (S → E) →L[ℝ] H := by
  classical
  exact ∑ k : S, (lp.singleContinuousLinearMap ℝ (fun _ : ι => E) 2 k).comp
    (ContinuousLinearMap.proj k)

private theorem extendModes_restrictModes (S : Finset ι) (x : H) :
    extendModes S (restrictModes S x) = galerkinProjection S x := by
  classical
  simp only [extendModes, restrictModes, galerkinProjection, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
    lp.singleContinuousLinearMap_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
  exact Finset.sum_attach S (fun k => lp.single 2 k (x k))

private theorem extendModes_apply_of_notMem (S : Finset ι) (y : S → E) {k : ι}
    (hk : k ∉ S) : extendModes S y k = 0 := by
  classical
  simp only [extendModes, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, lp.singleContinuousLinearMap_apply]
  exact Finset.sum_eq_zero fun j _ => lp.single_apply_ne _ _ _
    (fun h : k = (j : ι) => hk (h.symm ▸ j.property))

variable [FiniteDimensional ℝ E]

/-- Solve the projected affine equation by evolving only its retained coordinates.
The embedded path has the stated derivative at both endpoints and stays supported
on the finite set. Each retained mode satisfies the unprojected integral identity. -/
theorem exists_galerkin_solution {a b : ℝ} (hab : a ≤ b) (S : Finset ι)
    (A : Icc a b → H →L[ℝ] H) (f : Icc a b → H) (x₀ : H)
    (hA : ∀ x, Continuous (fun t => A t x)) (hf : Continuous f) :
    ∃ u : ℝ → H, ContDiff ℝ 1 u ∧ u a = galerkinProjection S x₀ ∧
      (∀ t k, k ∉ S → u t k = 0) ∧
      (∀ t : Icc a b, HasDerivAt u
        (galerkinProjection S (A t (u t) + f t)) (t : ℝ)) ∧
      ∀ (t : Icc a b) k, k ∈ S →
        u t k = u a k +
          ∫ s in a..(t : ℝ), (A (projIcc a b hab s) (u (projIcc a b hab s)) + f (projIcc a b hab s)) k := by
  classical
  let p := projIcc a b hab
  let R := restrictModes (E := E) S
  let I := extendModes (E := E) S
  let B (t : ℝ) := (A (p t)).comp I
  have hB : Continuous B := continuous_clm_apply.mpr fun y =>
    (hA (I y)).comp continuous_projIcc
  let L (t : ℝ) := R.comp (B t)
  have hL : Continuous L := continuous_clm_apply.mpr fun y =>
    R.continuous.comp ((hA (I y)).comp continuous_projIcc)
  have hg : Continuous (fun t => R (f (p t))) :=
    R.continuous.comp (hf.comp continuous_projIcc)
  obtain ⟨y, ⟨hy₀, hy⟩, _⟩ := existsUnique_global_affine_ode hL hg a (R x₀)
  let u (t : ℝ) := I (y t)
  let F (t : ℝ) := A (p t) (u t) + f (p t)
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hF : Continuous F := (hB.clm_apply hyc).add (hf.comp continuous_projIcc)
  have hd (t : ℝ) : HasDerivAt u (galerkinProjection S (F t)) t := by
    have h := I.hasFDerivAt.comp_hasDerivAt t (hy t)
    change HasDerivAt u (I (R (B t (y t)) + R (f (p t)))) t at h
    rw [← map_add] at h
    exact h.congr_deriv (extendModes_restrictModes S (F t))
  refine ⟨u, contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, ?_,
    fun t k hk => extendModes_apply_of_notMem S (y t) hk, ?_, ?_⟩
  · rw [show deriv u = fun t => galerkinProjection S (F t) from funext fun t => (hd t).deriv]
    exact (galerkinProjection S).continuous.comp hF
  · change I (y a) = _
    rw [hy₀]
    exact extendModes_restrictModes S x₀
  · intro t
    simpa only [F, p, projIcc_of_mem hab t.property] using hd (t : ℝ)
  · intro t k hk
    let e := lp.evalCLM ℝ (fun _ : ι => E) 2 k
    have hmode (s : ℝ) : HasDerivAt (fun r => u r k) (F s k) s := by
      have h := e.hasFDerivAt.comp_hasDerivAt s (hd s)
      change HasDerivAt (fun r => u r k) (galerkinProjection S (F s) k) s at h
      simpa only [galerkinProjection_apply, ite_eq_left hk] using h
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hmode s)
      ((e.continuous.comp hF).intervalIntegrable a t)
    have hclamp : (∫ s in a..(t : ℝ), (A (p s) (u (p s)) + f (p s)) k) =
        ∫ s in a..(t : ℝ), F s k := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have hmem : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      simp only [F, p, projIcc_of_mem hab hmem]
    rw [hclamp, hi, add_sub_cancel]

/-- An increasing exhaustive family admits finite-mode Galerkin paths with strongly
convergent initial projections. The integrated defect is eventually zero for every
fixed mode, simultaneously at all times in the interval. The coefficient identity
uses clamped paths as in the Galerkin limit theorem. -/
theorem exists_galerkin_family {a b : ℝ} (hab : a ≤ b) (S : ℕ → Finset ι)
    (hS : Monotone S) (hexhaust : ∀ k, ∃ n, k ∈ S n)
    (A : Icc a b → H →L[ℝ] H) (f : Icc a b → H) (x₀ : H)
    (hA : ∀ x, Continuous (fun t => A t x)) (hf : Continuous f) :
    ∃ (u : ℕ → ℝ → H) (d : ℕ → Icc a b → ι → E),
      (∀ n, ContDiff ℝ 1 (u n)) ∧
      (∀ n, u n a = galerkinProjection (S n) x₀) ∧
      (∀ n t k, k ∉ S n → u n t k = 0) ∧
      (∀ n (t : Icc a b), HasDerivAt (u n)
        (galerkinProjection (S n) (A t (u n t) + f t)) (t : ℝ)) ∧
      Tendsto (fun n => u n a) atTop (𝓝 x₀) ∧
      (∀ n (t : Icc a b) k, u n t k = u n a k +
        (∫ s in a..(t : ℝ),
          (A (projIcc a b hab s) (u n (projIcc a b hab s)) + f (projIcc a b hab s)) k) +
        d n t k) ∧
      ∀ k, ∀ᶠ n in atTop, ∀ t : Icc a b, d n t k = 0 := by
  choose u hreg hinit hsupp hd hmode using
    fun n => exists_galerkin_solution hab (S n) A f x₀ hA hf
  let G (n : ℕ) (s : ℝ) := A (projIcc a b hab s) (u n (projIcc a b hab s)) + f (projIcc a b hab s)
  let d (n : ℕ) (t : Icc a b) (k : ι) := u n t k - (u n a k + ∫ s in a..(t : ℝ), G n s k)
  refine ⟨u, d, hreg, hinit, hsupp, hd, ?_, ?_, ?_⟩
  · simpa only [hinit] using tendsto_galerkinProjection S hS hexhaust x₀
  · intro n t k
    dsimp only [d]
    rw [add_sub_cancel]
  · intro k
    obtain ⟨N, hN⟩ := hexhaust k
    filter_upwards [eventually_ge_atTop N] with n hn t
    change u n t k - (u n a k + ∫ s in a..(t : ℝ), G n s k) = 0
    rw [← hmode n t k (hS hn hN), sub_self]

end NLW
