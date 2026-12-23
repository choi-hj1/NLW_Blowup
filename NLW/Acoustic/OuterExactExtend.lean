module

public import NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.BaseFamilyOuterGraphBackground
import NLW.Scalar.SmoothRamp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Graph data on the whole lifted section

Section 4.1, (4.8). The profiles of the graphs are defined for the graph parameter in an interval
and for directions on the sphere, while the finite system uses a smooth height on the whole lifted
section whose derivative along the graph parameter vanishes nowhere. A function on the lifted
section is replaced by one with the same values on the graphs of a smaller interval; its derivative
along the graph parameter is bounded everywhere by a numerical multiple of the bound on the given
interval, whatever the width of the margin.

The results summarized here hold under the hypotheses of `exists_outerExact_extension`.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- The identity on `[A, B]`, constant outside `[A - δ, B + δ]`. -/
private def outerExactClamp (A B δ s : ℝ) : ℝ :=
  s + Real.smoothTransition ((A - s) / δ) * (A - s) +
    Real.smoothTransition ((s - B) / δ) * (B - s)

private theorem contDiff_outerExactClamp (A B δ : ℝ) : ContDiff ℝ ∞ (outerExactClamp A B δ) := by
  have h (c d : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((c * s + d) / δ)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)
  have h₁ : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((A - s) / δ)) := by
    convert h (-1) A using 3
    ring
  have h₂ : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((s - B) / δ)) := by
    convert h 1 (-B) using 3
    ring
  exact (contDiff_id.add (h₁.mul (contDiff_const.sub contDiff_id))).add
    (h₂.mul (contDiff_const.sub contDiff_id))

private theorem outerExactClamp_eq {A B δ s : ℝ} (hδ : 0 < δ) (hs : s ∈ Icc A B) :
    outerExactClamp A B δ s = s := by
  rw [outerExactClamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.1]) hδ.le),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) hδ.le)]
  ring

private theorem outerExactClamp_mem {A B δ : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (s : ℝ) :
    outerExactClamp A B δ s ∈ Icc (A - δ) (B + δ) := by
  have n₁ := Real.smoothTransition.nonneg ((A - s) / δ)
  have l₁ := Real.smoothTransition.le_one ((A - s) / δ)
  have n₂ := Real.smoothTransition.nonneg ((s - B) / δ)
  have l₂ := Real.smoothTransition.le_one ((s - B) / δ)
  rcases le_or_gt A s with hA | hA
  · have h₁ : Real.smoothTransition ((A - s) / δ) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hA]) hδ.le)
    rcases le_or_gt s B with hB | hB
    · rw [outerExactClamp_eq hδ ⟨hA, hB⟩]
      exact ⟨by linarith only [hA, hδ], by linarith only [hB, hδ]⟩
    · simp only [outerExactClamp, h₁, zero_mul, add_zero]
      rcases le_or_gt (B + δ) s with hs | hs
      · rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ hδ).mpr (by linarith only [hs]))]
        exact ⟨by linarith only [hAB, hδ], by linarith only [hδ]⟩
      · exact ⟨by nlinarith only [n₂, l₂, hA, hB, hAB, hδ], by nlinarith only [n₂, l₂, hB, hs]⟩
  · have h₂ : Real.smoothTransition ((s - B) / δ) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hA, hAB]) hδ.le)
    simp only [outerExactClamp, h₂, zero_mul, add_zero]
    rcases le_or_gt s (A - δ) with hs | hs
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ hδ).mpr (by linarith only [hs]))]
      exact ⟨by linarith only [hδ], by linarith only [hAB, hδ]⟩
    · exact ⟨by nlinarith only [n₁, l₁, hA, hs], by nlinarith only [n₁, l₁, hA, hAB, hδ]⟩

private theorem abs_deriv_outerExactClamp_le {D : ℝ}
    (hD : ∀ r : ℝ, |deriv Real.smoothTransition r| ≤ D) {A B δ : ℝ} (s : ℝ) :
    |deriv (outerExactClamp A B δ) s| ≤ 3 + 2 * D := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  let τ := Real.smoothTransition
  have hτ (r : ℝ) : HasDerivAt τ (deriv τ r) r :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) r).hasDerivAt
  -- The derivative of the transition function vanishes outside `[0, 1]`.
  have hz (r : ℝ) : |deriv τ r * r| ≤ D := by
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg hr.1]; exact hr.2)).trans
        (hD r)
    · have h₀ : deriv τ r = 0 := by
        rcases lt_or_ge r 0 with h | h
        · exact deriv_smoothTransition_of_neg h
        · have h₁ : 1 < r := by
            by_contra hn
            exact hr ⟨h, not_lt.mp hn⟩
          refine (Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_).trans (deriv_const _ _)
          filter_upwards [Ioi_mem_nhds h₁] with z hz
          exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
      rw [h₀, zero_mul, abs_zero]
      exact hD₀
  have h₁ : HasDerivAt (fun s ↦ τ ((A - s) / δ) * (A - s))
      (deriv τ ((A - s) / δ) * (-1 / δ) * (A - s) + τ ((A - s) / δ) * -1) s :=
    ((hτ _).comp s (((hasDerivAt_id s).const_sub A).div_const δ)).mul ((hasDerivAt_id s).const_sub A)
  have h₂ : HasDerivAt (fun s ↦ τ ((s - B) / δ) * (B - s))
      (deriv τ ((s - B) / δ) * (1 / δ) * (B - s) + τ ((s - B) / δ) * -1) s :=
    ((hτ _).comp s (((hasDerivAt_id s).sub_const B).div_const δ)).mul ((hasDerivAt_id s).const_sub B)
  have h := (((hasDerivAt_id s).add h₁).add h₂).deriv
  have he : deriv (outerExactClamp A B δ) s = 1 - deriv τ ((A - s) / δ) * ((A - s) / δ) -
      τ ((A - s) / δ) - deriv τ ((s - B) / δ) * ((s - B) / δ) - τ ((s - B) / δ) := by
    refine Eq.trans h ?_
    ring
  have a₁ := abs_le.mp (hz ((A - s) / δ))
  have a₂ := abs_le.mp (hz ((s - B) / δ))
  have n₁ : 0 ≤ τ ((A - s) / δ) := Real.smoothTransition.nonneg _
  have l₁ : τ ((A - s) / δ) ≤ 1 := Real.smoothTransition.le_one _
  have n₂ : 0 ≤ τ ((s - B) / δ) := Real.smoothTransition.nonneg _
  have l₂ : τ ((s - B) / δ) ≤ 1 := Real.smoothTransition.le_one _
  rw [he, abs_le]
  exact ⟨by linarith only [a₁.2, a₂.2, l₁, l₂], by linarith only [a₁.1, a₂.1, n₁, n₂]⟩

/-- A cutoff of the origin of the direction space, equal to one on the sphere. -/
private def outerExactRadial (y : Space) : ℝ := Real.smoothTransition (4 * ‖y‖ ^ 2 - 1)

/-- The function read at the clamped parameter and at the projected direction. -/
private def outerExactExtension (A B δ : ℝ) (f : Phys → ℝ) (x : Phys) : ℝ :=
  outerExactRadial x.2.2 * f (outerExactClamp A B δ x.1, x.2.1, ‖x.2.2‖⁻¹ • x.2.2)

private theorem outerExactRadial_eq_zero {y : Space} (hy : ‖y‖ ^ 2 ≤ 1 / 4) :
    outerExactRadial y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hy])

private theorem contDiff_outerExactExtension (A B δ : ℝ) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (outerExactExtension A B δ f) := by
  have hy : ContDiff ℝ ∞ (fun x : Phys ↦ x.2.2) := contDiff_snd.snd
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x.2.2 = 0
  · have he : outerExactExtension A B δ f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hc : ContinuousAt (fun x : Phys ↦ ‖x.2.2‖ ^ 2) x := (hy.continuous.norm.pow 2).continuousAt
      have hlt : ‖x.2.2‖ ^ 2 < 1 / 4 := by rw [hx]; norm_num
      filter_upwards [hc.eventually_lt_const hlt] with z hz
      rw [outerExactExtension, outerExactRadial_eq_zero hz.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have h₁ : ContDiffAt ℝ ∞ (fun x : Phys ↦ outerExactRadial x.2.2) x :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
        (hy.norm_sq ℝ)).sub contDiff_const)).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun x : Phys ↦ ‖x.2.2‖⁻¹ • x.2.2) x :=
      ((hy.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hy.contDiffAt
    exact h₁.mul (hf.contDiffAt.comp x
      (((contDiff_outerExactClamp A B δ).comp contDiff_fst).contDiffAt.prodMk
        (contDiff_snd.fst.contDiffAt.prodMk h₂)))

private theorem outerExactExtension_eq {A B δ : ℝ} (hδ : 0 < δ) (f : Phys → ℝ) {s : ℝ}
    (hs : s ∈ Icc A B) (θ : Angles) (y : UnitSphere) :
    outerExactExtension A B δ f (s, θ, (y : Space)) = f (s, θ, (y : Space)) := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have h₁ : outerExactRadial (y : Space) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [hy]; norm_num)
  simp only [outerExactExtension, h₁, outerExactClamp_eq hδ hs, hy, inv_one, one_smul, one_mul]

/-- Section 4.1, (4.8): a smooth periodic function on the lifted section can be replaced by one with
the same values on the graphs with parameter in `[A, B]`, such that the bounds of the values and of
the derivative along the graph parameter on `[A - δ, B + δ]` times the sphere hold on the whole
lifted section, the second one up to the numerical factor `D`. The factor does not depend on the
margin `δ`. -/
theorem exists_outerExact_extension :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {A B δ : ℝ} {f : Phys → ℝ}, 0 < δ → A ≤ B → ContDiff ℝ ∞ f →
      AcousticPhysicalPeriodic f →
      ∃ g : Phys → ℝ, ContDiff ℝ ∞ g ∧ AcousticPhysicalPeriodic g ∧
        (∀ s ∈ Icc A B, ∀ (θ : Angles) (y : UnitSphere),
          g (s, θ, (y : Space)) = f (s, θ, (y : Space))) ∧
        (∀ N : ℝ, (∀ s ∈ Icc (A - δ) (B + δ), ∀ (θ : Angles) (y : UnitSphere),
          |f (s, θ, (y : Space))| ≤ N) → ∀ x, |g x| ≤ N) ∧
        ∀ N : ℝ, (∀ s ∈ Icc (A - δ) (B + δ), ∀ (θ : Angles) (y : UnitSphere),
          |fderiv ℝ f (s, θ, (y : Space)) (1, (0, 0), 0)| ≤ N) →
          ∀ x, |fderiv ℝ g x (1, (0, 0), 0)| ≤ D * N := by
  obtain ⟨D, hD₀, hD⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨3 + 2 * D, by linarith only [hD₀], ?_⟩
  intro A B δ f hδ hAB hf hfp
  let y₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hsph (y : Space) (hy : y ≠ 0) : ∃ v : UnitSphere, (v : Space) = ‖y‖⁻¹ • y :=
    ⟨⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩, rfl⟩
  have hA : A ∈ Icc (A - δ) (B + δ) := ⟨by linarith only [hδ], by linarith only [hAB, hδ]⟩
  have hr (y : Space) : 0 ≤ outerExactRadial y ∧ outerExactRadial y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨outerExactExtension A B δ f, contDiff_outerExactExtension A B δ hf, ?_,
    fun s hs θ y ↦ outerExactExtension_eq hδ f hs θ y, fun N hN x ↦ ?_, fun N hN x ↦ ?_⟩
  · intro i x
    have h₁ : (x + acousticPhysicalAnglePeriod i).1 = x.1 := by simp [acousticPhysicalAnglePeriod]
    have h₂ : (x + acousticPhysicalAnglePeriod i).2.2 = x.2.2 := by simp [acousticPhysicalAnglePeriod]
    have h₃ := hfp i (outerExactClamp A B δ x.1, x.2.1, ‖x.2.2‖⁻¹ • x.2.2)
    simp only [outerExactExtension, h₁, h₂]
    refine congrArg (fun z ↦ outerExactRadial x.2.2 * z) (Eq.trans (congrArg f ?_) h₃)
    ext <;> simp [acousticPhysicalAnglePeriod]
  · have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN A hA (0, 0) y₀)
    by_cases hy : x.2.2 = 0
    · rw [outerExactExtension, outerExactRadial_eq_zero (by rw [hy]; norm_num), zero_mul, abs_zero]
      exact hN₀
    · obtain ⟨v, hv⟩ := hsph x.2.2 hy
      rw [outerExactExtension, abs_mul, abs_of_nonneg (hr _).1, ← hv]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hr _).2).trans
        (hN _ (outerExactClamp_mem hδ hAB x.1) x.2.1 v)
  · have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN A hA (0, 0) y₀)
    let w : Space := ‖x.2.2‖⁻¹ • x.2.2
    have hψ : HasDerivAt (outerExactClamp A B δ) (deriv (outerExactClamp A B δ) x.1) x.1 :=
      ((contDiff_outerExactClamp A B δ).differentiable (by simp) x.1).hasDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ ((s, x.2) : Phys)) (1, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    have h₁ := ((contDiff_outerExactExtension A B δ hf).differentiable (by simp)
      x).hasFDerivAt.comp_hasDerivAt x.1 hline
    have hcurve : HasDerivAt (fun s : ℝ ↦ ((outerExactClamp A B δ s, x.2.1, w) : Phys))
        (deriv (outerExactClamp A B δ) x.1, 0) x.1 :=
      hψ.prodMk (hasDerivAt_const x.1 (x.2.1, w))
    have h₂ := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x.1 hcurve).const_mul
      (outerExactRadial x.2.2)
    have he : fderiv ℝ (outerExactExtension A B δ f) x (1, (0, 0), 0) = outerExactRadial x.2.2 *
        fderiv ℝ f (outerExactClamp A B δ x.1, x.2.1, w) (deriv (outerExactClamp A B δ) x.1, 0) :=
      h₁.unique h₂
    have hs : ((deriv (outerExactClamp A B δ) x.1, 0) : Phys) =
        deriv (outerExactClamp A B δ) x.1 • ((1, (0, 0), 0) : Phys) := by
      ext <;> simp
    rw [he, hs, map_smul, smul_eq_mul]
    have hDN : 0 ≤ (3 + 2 * D) * N := mul_nonneg (by linarith only [hD₀]) hN₀
    by_cases hy : x.2.2 = 0
    · rw [outerExactRadial_eq_zero (by rw [hy]; norm_num), zero_mul, abs_zero]
      exact hDN
    · obtain ⟨v, hv⟩ := hsph x.2.2 hy
      rw [abs_mul, abs_of_nonneg (hr _).1, abs_mul]
      refine (mul_le_of_le_one_left (by positivity) (hr _).2).trans ?_
      refine mul_le_mul (abs_deriv_outerExactClamp_le hD x.1) ?_ (abs_nonneg _)
        (by linarith only [hD₀])
      change |fderiv ℝ f (_, x.2.1, ‖x.2.2‖⁻¹ • x.2.2) _| ≤ N
      rw [← hv]
      exact hN _ (outerExactClamp_mem hδ hAB x.1) x.2.1 v

end NLW
