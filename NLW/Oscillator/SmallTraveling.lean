module

public import NLW.Oscillator.SmallConjugacy
public import NLW.Oscillator.SmallFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Small-frequency traveling columns of the oscillator

The translation and scaling change sends a positive-current eigenvector of the
regular transfer to an eigenvector of the actual Hill transfer. The minus sign
of the change over the oscillator's antiperiod gives antiperiodic columns
after removing the Bloch phase.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

private theorem oscillator_profile_contDiff {P g : ℝ → ℝ} {p : ℕ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) :
    ContDiff ℝ ∞ P := by
  have hdP : Differentiable ℝ P := fun t => (hP t).differentiableAt
  have hdg : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hderP : deriv P = g := funext fun t => (hP t).deriv
  have hderg : deriv g = fun t => -(P t ^ p) := funext fun t => (hg t).deriv
  apply contDiff_infty.mpr
  have hfinite (n : ℕ) : ContDiff ℝ n P ∧ ContDiff ℝ n g := by
    induction n with
    | zero =>
        exact ⟨contDiff_zero.mpr hdP.continuous, contDiff_zero.mpr hdg.continuous⟩
    | succ n ih =>
        constructor
        · rw [Nat.cast_succ, contDiff_succ_iff_deriv, hderP]
          exact ⟨hdP, by simp, ih.2⟩
        · rw [Nat.cast_succ, contDiff_succ_iff_deriv, hderg]
          exact ⟨hdg, by simp, (ih.1.pow p).neg⟩
  exact fun n => (hfinite n).1

private theorem contDiffAt_small_hill_initial_vector {P g : ℝ → ℝ} {α k : ℝ}
    {z : ℝ → Fin 2 → ℂ} (hk : k ≠ 0) (hz : ContDiffAt ℝ ∞ z k) :
    ContDiffAt ℝ ∞ (fun u => Complex.ofRealHom.mapMatrix (smallHillChange P g α u 0) *ᵥ z u) k := by
  have hS (i j : Fin 2) :
      ContDiffAt ℝ ∞ (fun u => smallHillChange P g α u 0 i j) k := by
    revert i j
    simp only [Fin.forall_fin_two, smallHillChange, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨⟨contDiffAt_const, contDiffAt_id.mul contDiffAt_const⟩,
      ⟨contDiffAt_const.div contDiffAt_id hk, contDiffAt_const⟩⟩
  apply contDiffAt_pi.mpr
  intro i
  have hterm (j : Fin 2) :
      ContDiffAt ℝ ∞ (fun u => (↑(smallHillChange P g α u 0 i j) : ℂ) * z u j) k :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp k (hS i j)).mul (contDiffAt_pi.mp hz j)
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe] using (hterm 0).add (hterm 1)

/-- The actual Hill evolution of the transported initial vector equals the regular
evolution with the oscillator change of coordinates applied at time `t`. -/
theorem hill_evolved_vector_small_hill_change {P g : ℝ → ℝ} {p : ℕ} {k : ℝ}
    (hp : 1 < p) (hodd : Odd p) (hk : 0 < k)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (z : Fin 2 → ℂ) (t : ℝ) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) := continuous_const.mul (hPc.pow _)
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
    let S := smallHillChange P g (oscillatorAlpha p) k
    hillEvolvedVector k hV (Complex.ofRealHom.mapMatrix (S 0) *ᵥ z) t =
      Complex.ofRealHom.mapMatrix (S t) *ᵥ
        (Complex.ofRealHom.mapMatrix (smallHillTransfer hPc hgc (oscillatorAlpha p) E k t) *ᵥ z) := by
  intro hPc hgc hV E S
  have h : normalizedHillTransfer k hV 0 t * S 0 =
      S t * smallHillTransfer hPc hgc (oscillatorAlpha p) E k t :=
    small_hill_transfer_intertwine hp hodd hk hP hg h₀ t
  have hc := congrArg Complex.ofRealHom.mapMatrix h
  rw [map_mul, map_mul] at hc
  change Complex.ofRealHom.mapMatrix (normalizedHillTransfer k hV 0 t) *ᵥ
      (Complex.ofRealHom.mapMatrix (S 0) *ᵥ z) = _
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec]

/-- The positive traveling column obtained from the regular initial eigenvector.
The initial oscillator change is applied before the actual evolution, phase
removal, and current normalization. -/
@[expose] noncomputable def smallHillTravelingColumn {P g : ℝ → ℝ} {p : ℕ}
    (hP : ∀ t, HasDerivAt P (g t) t) (β : ℝ → ℝ) (z : ℝ → Fin 2 → ℂ)
    (k t : ℝ) : Fin 2 → ℂ :=
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) := continuous_const.mul (hPc.pow _)
  smallHillFrame k hV (β k)
    (Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k 0) *ᵥ z k) t

/-- A smooth positive-current eigenpair of the regular transfer on `(0, 1/8)`
yields the normalized traveling columns of the actual oscillator. The columns
are antiperiodic over the half period, satisfy the opposite phase-twisted
Hill equations, and have full-period mean squared position equal to the
derivative of the phase. -/
theorem small_hill_traveling_columns {P g : ℝ → ℝ} {p : ℕ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (hπ : Function.Antiperiodic P Real.pi)
    {β : ℝ → ℝ} {z : ℝ → Fin 2 → ℂ}
    (hβ : ContDiffOn ℝ ∞ β (Ioo 0 (1 / 8 : ℝ)))
    (hz : ContDiffOn ℝ ∞ z (Ioo 0 (1 / 8 : ℝ)))
    (hc : ∀ k ∈ Ioo 0 (1 / 8 : ℝ), 0 < (conj (z k 0) * z k 1).im)
    (heig :
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
      let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
      ∀ k ∈ Ioo 0 (1 / 8 : ℝ),
        Complex.ofRealHom.mapMatrix (smallHillTransfer hPc hgc (oscillatorAlpha p) E k Real.pi) *ᵥ z k =
          Complex.exp ((↑(β k * Real.pi) : ℂ) * Complex.I) • z k) :
    let Rplus := smallHillTravelingColumn (p := p) hP β z
    let Rminus := fun k t i => conj (Rplus k t i)
    let V := fun t => (p : ℝ) * P t ^ (p - 1)
    ∀ k ∈ Ioo 0 (1 / 8 : ℝ),
      (∀ t, ContDiffAt ℝ ∞ (Function.uncurry Rplus) (k, t) ∧
        ContDiffAt ℝ ∞ (Function.uncurry Rminus) (k, t)) ∧
      Function.Antiperiodic (Rplus k) Real.pi ∧ Function.Antiperiodic (Rminus k) Real.pi ∧
      Function.Periodic (Rplus k) (2 * Real.pi) ∧ Function.Periodic (Rminus k) (2 * Real.pi) ∧
      (∀ t, (conj (Rplus k t 0) * Rplus k t 1).im = 1 ∧
        (conj (Rminus k t 0) * Rminus k t 1).im = -1 ∧
        hillCurrentPairing (Rplus k t 0) (Rplus k t 1) (Rplus k t 0) (Rplus k t 1) = 1 ∧
        hillCurrentPairing (Rminus k t 0) (Rminus k t 1) (Rminus k t 0) (Rminus k t 1) = -1 ∧
        hillCurrentPairing (Rplus k t 0) (Rplus k t 1) (Rminus k t 0) (Rminus k t 1) = 0 ∧
        hillCurrentPairing (Rminus k t 0) (Rminus k t 1) (Rplus k t 0) (Rplus k t 1) = 0) ∧
      (∀ t,
        HasDerivAt (fun s => Rplus k s 0)
          ((k : ℂ) * Rplus k t 1 - (β k : ℂ) * Complex.I * Rplus k t 0) t ∧
        HasDerivAt (fun s => Rplus k s 1)
          (-(↑(k + V t / k) : ℂ) * Rplus k t 0 - (β k : ℂ) * Complex.I * Rplus k t 1) t ∧
        HasDerivAt (fun s => Rminus k s 0)
          ((k : ℂ) * Rminus k t 1 + (β k : ℂ) * Complex.I * Rminus k t 0) t ∧
        HasDerivAt (fun s => Rminus k s 1)
          (-(↑(k + V t / k) : ℂ) * Rminus k t 0 + (β k : ℂ) * Complex.I * Rminus k t 1) t) ∧
      (∫ t in 0..(2 * Real.pi), ‖Rplus k t 0‖ ^ 2) / (2 * Real.pi) = deriv β k ∧
      (∫ t in 0..(2 * Real.pi), ‖Rminus k t 0‖ ^ 2) / (2 * Real.pi) = deriv β k := by
  intro Rplus Rminus V k hk
  let U := Ioo 0 (1 / 8 : ℝ)
  let w (u : ℝ) := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) u 0) *ᵥ z u
  have hU : IsOpen U := isOpen_Ioo
  have hpos (u : ℝ) (hu : u ∈ U) : 0 < u := hu.1
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul ((oscillator_profile_contDiff hP hg).pow _)
  have hper : Function.Periodic V Real.pi := oscillator_hill_potential_periodic_of_antiperiodic hodd hπ
  have hw (u : ℝ) (hu : u ∈ U) : ContDiffAt ℝ ∞ w u :=
    contDiffAt_small_hill_initial_vector (hpos u hu).ne' (hz.contDiffAt (hU.mem_nhds hu))
  have hwdata (u : ℝ) (hu : u ∈ U) :
      hillEvolvedVector u hV.continuous (w u) Real.pi =
        (-Complex.exp ((↑(β u * Real.pi) : ℂ) * Complex.I)) • w u ∧
      0 < (conj (w u 0) * w u 1).im :=
    small_hill_transfer_positive_current_eigenvector hp hodd (hpos u hu) hP hg h₀ hπ
      (z u) (hc u hu) (heig u hu)
  have hVp : ContDiffOn ℝ ∞ (Function.uncurry (fun _ : ℝ => V)) (U ×ˢ (univ : Set ℝ)) :=
    (hV.comp contDiff_snd).contDiffOn
  have hanti : Function.Antiperiodic (Rplus k) Real.pi :=
    small_hill_frame_add_pi hV.continuous hk.1 hper (w k) (hwdata k hk).1
  have havg : (∫ t in 0..(2 * Real.pi), ‖Rplus k t 0‖ ^ 2) / (2 * Real.pi) = deriv β k :=
    (deriv_small_hill_phase_eq_average_norm_sq hU hpos hV hper hβ
      (fun u hu => (hw u hu).contDiffWithinAt) (fun u hu => (hwdata u hu).2)
      (fun u hu => (hwdata u hu).1) hk).symm
  refine ⟨?_, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hplus : ContDiffAt ℝ ∞ (Function.uncurry Rplus) (k, t) :=
      contDiffAt_smallHillFrame_family hU (fun _ => hV.continuous) hVp hk hk.1
        (hβ.contDiffAt (hU.mem_nhds hk)) (hw k hk) (hwdata k hk).2 t
    refine ⟨hplus, contDiffAt_pi.mpr fun i => ?_⟩
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp (k, t)
      (contDiffAt_pi.mp hplus i)
  · intro t
    funext i
    change conj (Rplus k (t + Real.pi) i) = -conj (Rplus k t i)
    rw [congrFun (hanti t) i, Pi.neg_apply, map_neg]
  · exact periodic_smallHillFrame hV.continuous hk.1 hper (w k) (hwdata k hk).1
  · exact periodic_smallHillFrame_conj hV.continuous hk.1 hper (w k) (hwdata k hk).1
  · intro t
    have hcur : (conj (Rplus k t 0) * Rplus k t 1).im = 1 :=
      small_hill_frame_current hV.continuous hk.1 (w k) (hwdata k hk).2 t
    refine ⟨hcur, ?_, small_hill_frame_current_pairing hV.continuous hk.1 (w k) (hwdata k hk).2 t⟩
    change (conj (conj (Rplus k t 0)) * conj (Rplus k t 1)).im = -1
    rw [← map_mul, Complex.conj_im, hcur]
  · intro t
    exact ⟨hasDerivAt_smallHillFrame_zero hV.continuous hk.1 (w k) t,
      hasDerivAt_smallHillFrame_one hV.continuous hk.1 (w k) t,
      hasDerivAt_smallHillFrame_conj hV.continuous hk.1 (w k) t⟩
  · exact havg
  · change (∫ t in 0..(2 * Real.pi), ‖conj (Rplus k t 0)‖ ^ 2) / (2 * Real.pi) = deriv β k
    simpa only [Complex.norm_conj] using havg

end NLW
