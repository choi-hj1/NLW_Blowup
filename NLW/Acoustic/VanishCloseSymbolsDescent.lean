module

public import NLW.Scalar.TorusRay
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Descent of periodic functions to ambient torus coordinates

Sections 7.1 and 7.8: the two slow angles are carried by their sines and cosines. A phase which is
periodic in the real angles has no expression through a continuous angle on the torus, so its
regularity in the embedded coordinates needs an argument. Here a function of class `C^n`, periodic
in both angles, is written as a function of class `C^n` of the ambient coordinates `((sin, cos),
(sin, cos))`.

* `circleDescent f` uses the principal angle and a cutoff which vanishes near the origin.
* `contDiff_circleDescent`: the principal angle jumps by a period, hence the composition is
  `C^n` across the cut.
* `torusDescent g` and `contDiff_torusDescent`, `torusDescent_sin_cos`: the two-angle version.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The descent of a function of a real angle to the ambient coordinates `(sin, cos)`. -/
@[expose] def circleDescent (f : ℝ × E → ℝ) (q : (ℝ × ℝ) × E) : ℝ :=
  Real.smoothTransition (4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1) * f (Complex.arg ⟨q.1.2, q.1.1⟩, q.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem eq_of_angle_eq {f : ℝ × E → ℝ}
    (hper : ∀ t e, f (t + 2 * Real.pi, e) = f (t, e)) {s t : ℝ}
    (h : (s : Real.Angle) = (t : Real.Angle)) (e : E) : f (s, e) = f (t, e) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hp : Function.Periodic (fun t ↦ f (t, e)) (2 * Real.pi) := fun t ↦ hper t e
  have hz := hp.int_mul k t
  have hs : s = t + k * (2 * Real.pi) := by linarith only [hk]
  rw [hs]
  exact hz

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On the unit circle the descent has the original values. -/
theorem circleDescent_sin_cos {f : ℝ × E → ℝ}
    (hper : ∀ t e, f (t + 2 * Real.pi, e) = f (t, e)) (t : ℝ) (e : E) :
    circleDescent f ((Real.sin t, Real.cos t), e) = f (t, e) := by
  have hc : (4 * (Real.sin t ^ 2 + Real.cos t ^ 2) - 1 : ℝ) = 3 := by
    rw [Real.sin_sq_add_cos_sq]; norm_num
  have hz : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.cos t + Complex.sin t * Complex.I := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have ha : ((Complex.arg ⟨Real.cos t, Real.sin t⟩ : ℝ) : Real.Angle) = (t : Real.Angle) := by
    rw [hz]
    simpa using Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)
  simp only [circleDescent, hc]
  rw [Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  exact eq_of_angle_eq hper ha e

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Symmetries in the remaining variables pass to the descent. -/
theorem circleDescent_congr_snd {f : ℝ × E → ℝ} {e e' : E}
    (h : ∀ t, f (t, e) = f (t, e')) (p : ℝ × ℝ) :
    circleDescent f (p, e) = circleDescent f (p, e') := by
  simp only [circleDescent, h]

private theorem contDiffAt_arg_pair {n : ℕ∞ω} {p : ℝ × ℝ}
    (hp : (⟨p.2, p.1⟩ : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Complex.arg ⟨p.2, p.1⟩) p := by
  have hl : ContDiffAt ℝ n (fun z : ℂ ↦ (Complex.log z).im) (⟨p.2, p.1⟩ : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log hp).restrict_scalars ℝ)
  have hm : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (⟨p.2, p.1⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.2, p.1⟩ : ℂ)) =
        fun p ↦ Complex.equivRealProdCLM.symm (p.2, p.1) := by
      funext p
      apply Complex.ext <;> simp
    rw [h]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  simpa only [Function.comp_def, Complex.log_im] using hl.comp p hm.contDiffAt

/-- The descent has the regularity of the periodic function, jointly in the ambient circle
coordinates and the other variables. -/
theorem contDiff_circleDescent {n : ℕ∞ω} (hn : n ≤ ∞) {f : ℝ × E → ℝ} (hf : ContDiff ℝ n f)
    (hper : ∀ t e, f (t + 2 * Real.pi, e) = f (t, e)) : ContDiff ℝ n (circleDescent f) := by
  have hrad : ContDiff ℝ n (fun q : (ℝ × ℝ) × E ↦ 4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1) :=
    (contDiff_const.mul ((contDiff_fst.fst.pow 2).add (contDiff_fst.snd.pow 2))).sub contDiff_const
  rw [contDiff_iff_contDiffAt]
  rintro ⟨p, e⟩
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ q : (ℝ × ℝ) × E in 𝓝 (0, e), 4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1 < 0 :=
      hrad.continuous.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h] with q hq
    simp only [circleDescent, Real.smoothTransition.zero_of_nonpos hq.le, zero_mul]
  · have hz : (⟨p.2, p.1⟩ : ℂ) ≠ 0 := by
      intro h
      apply hp
      exact Prod.ext (by simpa using congrArg Complex.im h) (by simpa using congrArg Complex.re h)
    have hcut : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E ↦
        Real.smoothTransition (4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1)) (p, e) :=
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le hn).comp hrad).contDiffAt
    refine hcut.mul ?_
    by_cases hs : (⟨p.2, p.1⟩ : ℂ) ∈ Complex.slitPlane
    · exact hf.contDiffAt.comp (p, e)
        (((contDiffAt_arg_pair hs).comp (p, e) contDiffAt_fst).prodMk contDiffAt_snd)
    · have hneg : (⟨(-p).2, (-p).1⟩ : ℂ) ∈ Complex.slitPlane := by
        have he : (⟨(-p).2, (-p).1⟩ : ℂ) = -⟨p.2, p.1⟩ := by
          apply Complex.ext <;> simp
        rw [he]
        exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hz).resolve_left hs
      have ha : ContDiffAt ℝ n
          (fun q : (ℝ × ℝ) × E ↦ Complex.arg ⟨(-q.1).2, (-q.1).1⟩ + Real.pi) (p, e) :=
        ((contDiffAt_arg_pair hneg).comp (p, e) contDiffAt_fst.neg).add contDiffAt_const
      refine (hf.contDiffAt.comp (p, e) (ha.prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ q : (ℝ × ℝ) × E in 𝓝 (p, e), q.1 ≠ 0 :=
        continuousAt_fst.eventually_ne hp
      filter_upwards [hne] with q hq
      have hqz : (⟨q.1.2, q.1.1⟩ : ℂ) ≠ 0 := by
        intro h
        apply hq
        exact Prod.ext (by simpa using congrArg Complex.im h) (by simpa using congrArg Complex.re h)
      refine eq_of_angle_eq hper ?_ q.2
      have he : (⟨(-q.1).2, (-q.1).1⟩ : ℂ) = -⟨q.1.2, q.1.1⟩ := by
        apply Complex.ext <;> simp
      rw [he, Real.Angle.coe_add, Complex.arg_neg_coe_angle hqz, add_assoc,
        Real.Angle.coe_pi_add_coe_pi, add_zero]

end Circle

section Torus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The descent of a function of two real angles to the embedded torus coordinates
`((sin, cos), (sin, cos))` of `TorusPhase`. -/
@[expose] def torusDescent (g : (ℝ × ℝ) × X → ℝ) (q : TorusPhase × X) : ℝ :=
  circleDescent (fun s : ℝ × ((ℝ × ℝ) × X) ↦
    circleDescent (fun w : ℝ × (ℝ × X) ↦ g ((w.2.1, w.1), w.2.2)) (s.2.1, (s.1, s.2.2)))
    (q.1.1, (q.1.2, q.2))

/-- A doubly periodic function of class `C^n` descends to a function of class `C^n` of the
ambient torus coordinates. -/
theorem contDiff_torusDescent {n : ℕ∞ω} (hn : n ≤ ∞) {g : (ℝ × ℝ) × X → ℝ}
    (hg : ContDiff ℝ n g)
    (h₁ : ∀ s t x, g ((s + 2 * Real.pi, t), x) = g ((s, t), x))
    (h₂ : ∀ s t x, g ((s, t + 2 * Real.pi), x) = g ((s, t), x)) :
    ContDiff ℝ n (torusDescent g) := by
  have hin : ContDiff ℝ n
      (circleDescent (fun w : ℝ × (ℝ × X) ↦ g ((w.2.1, w.1), w.2.2))) :=
    contDiff_circleDescent hn (hg.comp ((contDiff_snd.fst.prodMk contDiff_fst).prodMk
      contDiff_snd.snd)) (fun t e ↦ h₂ e.1 t e.2)
  have hout := contDiff_circleDescent hn
    (f := fun s : ℝ × ((ℝ × ℝ) × X) ↦
      circleDescent (fun w : ℝ × (ℝ × X) ↦ g ((w.2.1, w.1), w.2.2)) (s.2.1, (s.1, s.2.2)))
    (hin.comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)))
    (fun t e ↦ circleDescent_congr_snd (fun s ↦ h₁ t s e.2) e.1)
  exact hout.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- On the embedded torus the descent has the original values. -/
theorem torusDescent_sin_cos {g : (ℝ × ℝ) × X → ℝ}
    (h₁ : ∀ s t x, g ((s + 2 * Real.pi, t), x) = g ((s, t), x))
    (h₂ : ∀ s t x, g ((s, t + 2 * Real.pi), x) = g ((s, t), x)) (s t : ℝ) (x : X) :
    torusDescent g (((Real.sin s, Real.cos s), (Real.sin t, Real.cos t)), x) = g ((s, t), x) := by
  unfold torusDescent
  rw [circleDescent_sin_cos (fun t e ↦ circleDescent_congr_snd (fun s ↦ h₁ t s e.2) e.1),
    circleDescent_sin_cos (fun t e ↦ h₂ e.1 t e.2)]

end Torus

end NLW
