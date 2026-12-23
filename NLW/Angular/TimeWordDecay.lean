module

public import NLW.Angular.HigherDecay
public import NLW.Angular.HeatTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.InverseHigher
import NLW.Angular.SourceTime
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity

/-! # Rapid decay of time derivatives of spherical rotation words -/

public section

open Function Set
open scoped ContDiff BigOperators

namespace NLW

private theorem hasRapidTimeJets_deriv_time_ofReal {a : ℝ} {S : Set Space}
    {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (h : HasRapidTimeJets a S (fun z ↦ (f z.1 z.2 : ℂ))) :
    HasRapidTimeJets a S (fun z ↦ ((deriv (fun t ↦ f t z.2) z.1 : ℝ) : ℂ)) := by
  let F : ℝ × Space → ℂ := fun z ↦ (f z.1 z.2 : ℂ)
  let s : Set (ℝ × Space) := Ici a ×ˢ univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have he : (fun z : ℝ × Space ↦ ((deriv (fun t ↦ f t z.2) z.1 : ℝ) : ℂ)) =
      (fun z ↦ fderiv ℝ F z (1, 0)) := by
    funext z
    have hline : HasDerivAt (fun t : ℝ ↦ (t, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have hslice : ContDiff ℝ ∞ (fun t ↦ f t z.2) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    have hleft := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1
      ((hslice.differentiable (by simp) z.1).hasDerivAt)
    have hright := (hF.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hline
    exact hleft.deriv.symm.trans hright.deriv
  rw [he]
  intro p
  have hG := hD.clm_apply (contDiff_const (c := ((1, 0) : ℝ × Space)))
  refine ⟨hG.contDiffOn, fun n ↦ ?_⟩
  obtain ⟨M, hM, hbound⟩ := (h p).2 (n + 1)
  refine ⟨M, hM, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ s := ⟨ht, mem_univ _⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hG.contDiffAt.of_le (by simp)) hz]
  have hjet := norm_iteratedFDeriv_clm_apply_const (c := ((1, 0) : ℝ × Space))
    (x := (t, x)) (n := n) hD.contDiffAt (by simp)
  rw [norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_eq_iteratedFDeriv hs
    (hF.contDiffAt.of_le (by simp)) hz] at hjet
  simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] at hjet
  exact hjet.trans (hbound t ht x hx)

private theorem hasRapidTimeJets_iteratedDeriv_time_ofReal {a : ℝ} {S : Set Space}
    {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (h : HasRapidTimeJets a S (fun z ↦ (f z.1 z.2 : ℂ))) (m : ℕ) :
    HasRapidTimeJets a S (fun z ↦ ((iteratedDeriv m (fun t ↦ f t z.2) z.1 : ℝ) : ℂ)) := by
  induction m generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    exact ih (by simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hf 1)
      (hasRapidTimeJets_deriv_time_ofReal hf h)

/-- Rapid joint jets of a smooth real source control each scaled spherical word
and each time derivative, uniformly on the unit sphere up to the initial time. -/
theorem HasRapidTimeJets.exists_abs_iteratedDerivWithin_scaledSphereWord_le
    {f : ℝ → Space → ℝ} {J a b : ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a) (hb : 0 < b)
    (m j : ℕ) (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |iteratedDerivWithin m
        (fun s ↦ scaledSphereWord J w (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
        M * ((1 + t / b) ^ j)⁻¹ := by
  let g : ℝ → Space → ℝ := fun t z ↦ iteratedDeriv m (fun s ↦ f s z) t
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_uncurry_iteratedDeriv_time hf m
  have hdec : HasScaledSphereSourceDecay J a b g := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      (hasRapidTimeJets_iteratedDeriv_time_ofReal hf h m).hasScaledSphereSourceDecay
        hJ ha hb Complex.reCLM
  obtain ⟨M, hM, hbound⟩ := hdec w j
  refine ⟨M, hM, fun t ht y ↦ ?_⟩
  have he : (fun s ↦ scaledSphereWord J w (fun z ↦ f s (z : Space)) y) =
      (fun s ↦ scaledAngularWord J w (f s) (y : Space)) :=
    funext fun s ↦ congrFun (scaledSphereWord_restrict J w
      (hf.comp (contDiff_const.prodMk contDiff_id))) y
  have hcurve : ContDiff ℝ ∞ (fun s ↦ scaledAngularWord J w (f s) (y : Space)) :=
    (contDiff_uncurry_scaledAngularWord J w hf).comp (contDiff_id.prodMk contDiff_const)
  rw [he, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
    (hcurve.contDiffAt.of_le (by simp)) ht, iteratedDeriv_scaledAngularWord hf]
  have hslice : ContDiff ℝ ∞ (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
  change |scaledAngularWord J w (g t) (y : Space)| ≤ _
  rw [← congrFun (scaledSphereWord_restrict J w hslice) y]
  exact hbound t ht y

/-- A single constant controls the source time derivatives and scaled spherical
words up to prescribed orders. -/
theorem HasRapidTimeJets.exists_uniform_iteratedDerivWithin_scaledSphereWord_le
    {f : ℝ → Space → ℝ} {J a b : ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a) (hb : 0 < b)
    (N L j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ N, ∀ w : List (Fin 3 × Fin 3), w.length ≤ L →
      ∀ t ≥ a, ∀ y : UnitSphere,
        |iteratedDerivWithin m
          (fun s ↦ scaledSphereWord J w (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
          M * ((1 + t / b) ^ j)⁻¹ := by
  classical
  choose A hA hbound using fun m w ↦
    h.exists_abs_iteratedDerivWithin_scaledSphereWord_le hf hJ ha hb m j w
  let ι := Fin (N + 1) × (Σ k : Fin (L + 1), Fin k.val → Fin 3 × Fin 3)
  let B : ι → ℝ := fun q ↦ A q.1.val (List.ofFn q.2.2)
  have hB (q : ι) : 0 ≤ B q := hA _ _
  refine ⟨∑ q : ι, B q, Finset.sum_nonneg (fun q _ ↦ hB q), ?_⟩
  intro m hm w hw t ht y
  let q : ι := (⟨m, Nat.lt_succ_of_le hm⟩, ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩)
  have hq : B q = A m w := by
    change A m (List.ofFn w.get) = A m w
    rw [List.ofFn_get]
  have hmax : A m w ≤ ∑ p : ι, B p := by
    rw [← hq]
    exact Finset.single_le_sum (fun p _ ↦ hB p) (Finset.mem_univ q)
  have ht₀ := ha.trans ht
  exact (hbound m w t ht y).trans (mul_le_mul_of_nonneg_right hmax (by positivity))

/-- The spherical heat inverse of a smooth source with rapid joint jets has
rapid decay in every time derivative of every scaled spherical word on scale
`b`, including the initial time. -/
theorem HasRapidTimeJets.exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le
    {f : ℝ → Space → ℝ} {J a b : ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (m j : ℕ) (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |iteratedDerivWithin m
        (fun s ↦ scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) b a f s) y)
        (Ici a) t| ≤ M * ((1 + t / b) ^ j)⁻¹ := by
  have hb₀ := zero_lt_one.trans_le hb
  have hdec : HasScaledSphereSourceDecay J a b f := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h.hasScaledSphereSourceDecay hJ ha hb₀ Complex.reCLM
  obtain ⟨A, hA, hbound⟩ := h.exists_uniform_iteratedDerivWithin_scaledSphereWord_le
    hf hJ ha hb₀ m (w.length + 2 * m) (j + 2)
  obtain ⟨C, hC, hinverse⟩ :=
    NLW.exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le m j
  exact ⟨C * A * b, mul_nonneg (mul_nonneg hC hA) hb₀.le, fun t ht y ↦
    hinverse hf hJ ha hb le_rfl hdec ht w hbound y⟩

end NLW
