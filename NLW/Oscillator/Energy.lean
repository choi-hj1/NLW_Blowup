module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy and linearized modes of the power oscillator

We use an explicit velocity `g` with `P' = g` and `g' = -P^p`.
The translation and scaling modes have a Wronskian proportional to the conserved energy.
-/

public section

namespace NLW

/-- The conserved energy of the power oscillator at position `u` and velocity `v`. -/
@[expose] noncomputable def oscillatorEnergy (p : ℕ) (u v : ℝ) : ℝ :=
  v ^ 2 + (2 / ((p : ℝ) + 1)) * u ^ (p + 1)

/-- The exponent in the amplitude rescaling of the power oscillator. -/
@[expose] noncomputable def oscillatorAlpha (p : ℕ) : ℝ :=
  2 / ((p : ℝ) - 1)

/-- The mode obtained by differentiating amplitude and time rescaling together. -/
@[expose] noncomputable def oscillatorScalingMode (p : ℕ) (P g : ℝ → ℝ) (t : ℝ) : ℝ :=
  oscillatorAlpha p * P t + t * g t

private theorem oscillator_alpha_mul_sub_one {p : ℕ} (hp : 1 < p) :
    oscillatorAlpha p * ((p : ℝ) - 1) = 2 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hp'.ne')

variable {p : ℕ} {P g : ℝ → ℝ}

private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (s t : ℝ) :
    f t = f s := by
  have hm := monotone_of_hasDerivAt_nonneg hf le_rfl
  have ha := antitone_of_hasDerivAt_nonpos hf le_rfl
  rcases le_total s t with hst | hts
  · exact le_antisymm (ha hst) (hm hst)
  · exact le_antisymm (hm hts) (ha hts)

/-- Differentiating the energy along the oscillator gives zero. -/
theorem hasDerivAt_oscillatorEnergy {t : ℝ} (hP : HasDerivAt P (g t) t)
    (hg : HasDerivAt g (-(P t ^ p)) t) :
    HasDerivAt (fun s => oscillatorEnergy p (P s) (g s)) 0 t := by
  have h := (hg.fun_pow 2).add ((hP.fun_pow (p + 1)).const_mul (2 / ((p : ℝ) + 1)))
  change HasDerivAt (fun s => oscillatorEnergy p (P s) (g s)) _ t at h
  convert h using 1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  have hp' : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- The oscillator energy agrees at any two times. -/
theorem oscillatorEnergy_conserved (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (s t : ℝ) :
    oscillatorEnergy p (P t) (g t) = oscillatorEnergy p (P s) (g s) :=
  eq_of_hasDerivAt_zero (fun x => hasDerivAt_oscillatorEnergy (hP x) (hg x)) s t

/-- For odd powers, the conserved energy is positive as soon as the phase data are
nonzero at one time. -/
theorem oscillatorEnergy_pos (hp : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) {s : ℝ}
    (h₀ : P s ≠ 0 ∨ g s ≠ 0) (t : ℝ) :
    0 < oscillatorEnergy p (P t) (g t) := by
  rw [oscillatorEnergy_conserved hP hg s t, oscillatorEnergy]
  have hc : 0 < (2 : ℝ) / ((p : ℝ) + 1) := by positivity
  rcases h₀ with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (hp.add_one.pow_pos h))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h)
      (mul_nonneg hc.le (hp.add_one.pow_nonneg _))

/-- Differentiating the oscillator equation gives the second derivative of its
translation mode, `g = P'`. -/
theorem hasDerivAt_oscillator_translation_velocity {t : ℝ} (hP : HasDerivAt P (g t) t) :
    HasDerivAt (fun s => -(P s ^ p)) (-((p : ℝ) * P t ^ (p - 1) * g t)) t :=
  (hP.fun_pow p).neg

/-- The first derivative of the scaling mode. -/
theorem hasDerivAt_oscillatorScalingMode {t : ℝ} (hP : HasDerivAt P (g t) t)
    (hg : HasDerivAt g (-(P t ^ p)) t) :
    HasDerivAt (oscillatorScalingMode p P g)
      ((1 + oscillatorAlpha p) * g t - t * P t ^ p) t := by
  unfold oscillatorScalingMode
  convert (hP.const_mul (oscillatorAlpha p)).add ((hasDerivAt_id t).mul hg) using 1
  · rfl
  · simp only [id_eq]
    ring

/-- The scaling mode satisfies the zero-frequency linearized oscillator equation. -/
theorem hasDerivAt_oscillator_scaling_velocity (hp : 1 < p) {t : ℝ}
    (hP : HasDerivAt P (g t) t) (hg : HasDerivAt g (-(P t ^ p)) t) :
    HasDerivAt (fun s => (1 + oscillatorAlpha p) * g s - s * P s ^ p)
      (-((p : ℝ) * P t ^ (p - 1) * oscillatorScalingMode p P g t)) t := by
  have hα : (p : ℝ) * oscillatorAlpha p = oscillatorAlpha p + 2 := by
    linarith only [oscillator_alpha_mul_sub_one hp]
  have hpow : P t ^ (p - 1) * P t = P t ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.le_of_lt hp)]
  convert (hg.const_mul (1 + oscillatorAlpha p)).sub
    ((hasDerivAt_id t).mul (hP.fun_pow p)) using 1
  · rfl
  · simp only [id_eq]
    calc
      _ = -(((p : ℝ) * oscillatorAlpha p) * (P t ^ (p - 1) * P t) +
            t * ((p : ℝ) * P t ^ (p - 1) * g t)) := by unfold oscillatorScalingMode; ring
      _ = _ := by rw [hα, hpow]; ring

/-- The translation mode solves the linearized equation in second-order form. -/
theorem oscillator_translation_ode (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (t : ℝ) :
    deriv (deriv g) t + (p : ℝ) * P t ^ (p - 1) * g t = 0 := by
  rw [show deriv g = fun x => -(P x ^ p) from funext fun x => (hg x).deriv,
    (hasDerivAt_oscillator_translation_velocity (p := p) (hP t)).deriv, neg_add_cancel]

/-- The scaling mode solves the linearized equation in second-order form. -/
theorem oscillator_scaling_ode (hp : 1 < p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (t : ℝ) :
    deriv (deriv (oscillatorScalingMode p P g)) t +
      (p : ℝ) * P t ^ (p - 1) * oscillatorScalingMode p P g t = 0 := by
  have hderiv : deriv (oscillatorScalingMode p P g) =
      fun x => (1 + oscillatorAlpha p) * g x - x * P x ^ p :=
    funext fun x => (hasDerivAt_oscillatorScalingMode (hP x) (hg x)).deriv
  rw [hderiv, (hasDerivAt_oscillator_scaling_velocity hp (hP t) (hg t)).deriv, neg_add_cancel]

/-- The Wronskian equals the Hill energy `(1 + α) g² + α P^(p+1)`. -/
theorem oscillator_wronskian_eq_hill_energy {t : ℝ}
    (hP : HasDerivAt P (g t) t) (hg : HasDerivAt g (-(P t ^ p)) t) :
    g t * deriv (oscillatorScalingMode p P g) t - deriv g t * oscillatorScalingMode p P g t =
      (1 + oscillatorAlpha p) * g t ^ 2 + oscillatorAlpha p * P t ^ (p + 1) := by
  rw [(hasDerivAt_oscillatorScalingMode hP hg).deriv, hg.deriv, oscillatorScalingMode, pow_succ]
  ring

/-- The Hill energy is `(1 + α)` times the oscillator energy. -/
theorem oscillator_wronskian_eq_energy (hp : 1 < p) {t : ℝ}
    (hP : HasDerivAt P (g t) t) (hg : HasDerivAt g (-(P t ^ p)) t) :
    g t * deriv (oscillatorScalingMode p P g) t - deriv g t * oscillatorScalingMode p P g t =
      (1 + oscillatorAlpha p) * oscillatorEnergy p (P t) (g t) := by
  have hc : (1 + oscillatorAlpha p) * (2 / ((p : ℝ) + 1)) = oscillatorAlpha p := by
    have hp' : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [← mul_div_assoc, div_eq_iff hp']
    linarith only [oscillator_alpha_mul_sub_one hp]
  rw [oscillator_wronskian_eq_hill_energy hP hg, oscillatorEnergy, mul_add, ← mul_assoc, hc]

/-- The Wronskian of the translation and scaling modes is strictly positive. -/
theorem oscillator_wronskian_pos (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {s : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0) (t : ℝ) :
    0 < g t * deriv (oscillatorScalingMode p P g) t -
      deriv g t * oscillatorScalingMode p P g t := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : 0 < oscillatorAlpha p := div_pos (by norm_num) (sub_pos.mpr hp')
  rw [oscillator_wronskian_eq_energy hp (hP t) (hg t)]
  exact mul_pos (by positivity) (oscillatorEnergy_pos hodd hP hg h₀ t)

/-- The two modes are linearly independent, as certified by their positive Wronskian. -/
theorem oscillator_modes_linearIndependent (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {s : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0) :
    LinearIndependent ℝ ![g, oscillatorScalingMode p P g] := by
  have hW := oscillator_wronskian_pos hp hodd hP hg h₀ s
  rw [linearIndependent_fin2]
  change oscillatorScalingMode p P g ≠ 0 ∧
    ∀ a : ℝ, a • oscillatorScalingMode p P g ≠ g
  constructor
  · intro h
    rw [h] at hW
    simp at hW
  · intro a h
    have hvalue : a * oscillatorScalingMode p P g s = g s := congrFun h s
    have hderiv : a * deriv (oscillatorScalingMode p P g) s = deriv g s := by
      have hs := (hasDerivAt_oscillatorScalingMode (hP s) (hg s)).deriv
      rw [hs]
      have hscaled := (hasDerivAt_oscillatorScalingMode (hP s) (hg s)).const_mul a
      change HasDerivAt (a • oscillatorScalingMode p P g) _ s at hscaled
      rw [h] at hscaled
      exact hscaled.deriv.symm
    rw [← hvalue, ← hderiv] at hW
    linarith only [show
      a * oscillatorScalingMode p P g s * deriv (oscillatorScalingMode p P g) s -
        a * deriv (oscillatorScalingMode p P g) s * oscillatorScalingMode p P g s = 0 by ring, hW]

/-- The derivative of a differentiable periodic function has the same period. -/
theorem periodic_of_hasDerivAt {T : ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hT : Function.Periodic P T) : Function.Periodic g T := by
  have hshift : (fun t => P (t + T)) = P := funext hT
  intro t
  have h := (hP (t + T)).comp_add_const t T
  rw [hshift] at h
  exact h.unique (hP t)

/-- Across a period of the oscillator, the scaling mode gains `T` times the
translation mode. -/
theorem oscillatorScalingMode_period_shift {T : ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hT : Function.Periodic P T) (t : ℝ) :
    oscillatorScalingMode p P g (t + T) = oscillatorScalingMode p P g t + T * g t := by
  rw [oscillatorScalingMode, hT t, periodic_of_hasDerivAt hP hT t, oscillatorScalingMode]
  ring

/-- The period shift of the scaling mode also holds for its derivative. -/
theorem deriv_oscillatorScalingMode_period_shift {T : ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (hT : Function.Periodic P T) (t : ℝ) :
    deriv (oscillatorScalingMode p P g) (t + T) =
      deriv (oscillatorScalingMode p P g) t + T * deriv g t := by
  rw [(hasDerivAt_oscillatorScalingMode (hP _) (hg _)).deriv,
    (hasDerivAt_oscillatorScalingMode (hP t) (hg t)).deriv, (hg t).deriv,
    hT t, periodic_of_hasDerivAt hP hT t]
  ring

/-- The derivative of a differentiable antiperiodic function has the same antiperiod. -/
theorem antiperiodic_of_hasDerivAt {T : ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hT : Function.Antiperiodic P T) : Function.Antiperiodic g T := by
  have hshift : (fun t => P (t + T)) = fun t => -P t := funext hT
  intro t
  have h := (hP (t + T)).comp_add_const t T
  rw [hshift] at h
  exact h.unique (hP t).neg

/-- Across an antiperiod, the scaling mode takes the negative of its old value
and gains `-T` times the translation mode. -/
theorem oscillatorScalingMode_antiperiod_shift {T : ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hT : Function.Antiperiodic P T) (t : ℝ) :
    oscillatorScalingMode p P g (t + T) = -(oscillatorScalingMode p P g t + T * g t) := by
  rw [oscillatorScalingMode, hT t, antiperiodic_of_hasDerivAt hP hT t, oscillatorScalingMode]
  ring

/-- The velocity of a nonzero odd-power oscillator is nonzero at some time. -/
theorem exists_oscillator_velocity_ne_zero (hp : Odd p)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) {s : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0) :
    ∃ t, g t ≠ 0 := by
  by_contra! hg₀
  have h := hg s
  rw [show g = fun _ => 0 from funext hg₀] at h
  have hz := neg_eq_zero.mp (h.unique (hasDerivAt_const s (0 : ℝ)))
  have hp₀ : p ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hp
  have hPs : P s = 0 := hp.pow_injective (hz.trans (zero_pow hp₀).symm)
  exact h₀.elim (fun hne => hne hPs) (fun hne => hne (hg₀ s))

/-- A nonzero oscillator with odd power and a nonzero period has a scaling mode
with no nonzero period. -/
theorem oscillatorScalingMode_not_periodic (hp : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {s : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0)
    {T S : ℝ} (hT : Function.Periodic P T) (hT₀ : T ≠ 0) (hS₀ : S ≠ 0) :
    ¬ Function.Periodic (oscillatorScalingMode p P g) S := by
  intro hS
  have hgS : Function.Periodic g S := by
    intro t
    apply mul_left_cancel₀ hT₀
    have hshift := oscillatorScalingMode_period_shift (p := p) hP hT (t + S)
    rw [add_right_comm, hS (t + T), hS t, oscillatorScalingMode_period_shift hP hT t] at hshift
    exact (add_left_cancel hshift).symm
  have hPS : Function.Periodic P S := by
    intro t
    have hpow := periodic_of_hasDerivAt hg hgS t
    exact hp.pow_injective (neg_injective hpow)
  obtain ⟨t, ht⟩ := exists_oscillator_velocity_ne_zero hp hg h₀
  have hshift := oscillatorScalingMode_period_shift (p := p) hP hPS t
  rw [hS t, left_eq_add] at hshift
  exact mul_ne_zero hS₀ ht hshift

/-- The Wronskian of two solutions of `y'' + q y = 0` is constant. -/
theorem wronskian_conserved {q y v z w : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (-(q t * y t)) t)
    (hz : ∀ t, HasDerivAt z (w t) t) (hw : ∀ t, HasDerivAt w (-(q t * z t)) t)
    (s t : ℝ) :
    y t * w t - v t * z t = y s * w s - v s * z s := by
  apply eq_of_hasDerivAt_zero (f := fun x => y x * w x - v x * z x) (s := s) (t := t)
  intro x
  convert ((hy x).mul (hw x)).sub ((hv x).mul (hz x)) using 1
  ring

/-- Every solution at zero frequency is a constant linear combination of the
translation and scaling modes. -/
theorem oscillator_linearized_eq_combination (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {s : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0) {y v : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-((p : ℝ) * P t ^ (p - 1) * y t)) t) :
    ∃ a b : ℝ, ∀ t, y t = a * g t + b * oscillatorScalingMode p P g t := by
  let z := oscillatorScalingMode p P g
  let w : ℝ → ℝ := fun t => (1 + oscillatorAlpha p) * g t - t * P t ^ p
  let u : ℝ → ℝ := fun t => -(P t ^ p)
  have hz t : HasDerivAt z (w t) t := hasDerivAt_oscillatorScalingMode (hP t) (hg t)
  have hw t := hasDerivAt_oscillator_scaling_velocity hp (hP t) (hg t)
  have hu t := hasDerivAt_oscillator_translation_velocity (hP t) (p := p)
  let W := g s * w s - u s * z s
  have hW : W ≠ 0 := by
    have hpos := oscillator_wronskian_pos hp hodd hP hg h₀ s
    rw [(hz s).deriv, (hg s).deriv] at hpos
    exact hpos.ne'
  let a := (y s * w s - v s * z s) / W
  let b := (g s * v s - u s * y s) / W
  refine ⟨a, b, fun t => ?_⟩
  have hWconst : g t * w t - u t * z t = W := wronskian_conserved hg hu hz hw s t
  have ha : W * a = y t * w t - v t * z t := by
    unfold a
    rw [mul_div_cancel₀ _ hW]
    exact (wronskian_conserved hy hv hz hw s t).symm
  have hb : W * b = g t * v t - u t * y t := by
    unfold b
    rw [mul_div_cancel₀ _ hW]
    exact (wronskian_conserved hg hu hy hv s t).symm
  change y t = a * g t + b * z t
  apply mul_left_cancel₀ hW
  calc
    W * y t = (y t * w t - v t * z t) * g t + (g t * v t - u t * y t) * z t := by
      rw [← hWconst]
      ring
    _ = W * (a * g t + b * z t) := by rw [← ha, ← hb]; ring

/-- The kernel of the linearized oscillator on functions with a given nonzero
period of `P` is spanned by the translation mode. -/
theorem oscillator_periodic_linearized_eq_smul (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {s T : ℝ} (h₀ : P s ≠ 0 ∨ g s ≠ 0) (hT : Function.Periodic P T) (hT₀ : T ≠ 0)
    {y v : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-((p : ℝ) * P t ^ (p - 1) * y t)) t)
    (hyT : Function.Periodic y T) :
    ∃ a : ℝ, ∀ t, y t = a * g t := by
  obtain ⟨a, b, hab⟩ := oscillator_linearized_eq_combination hp hodd hP hg h₀ hy hv
  obtain ⟨t, ht⟩ := exists_oscillator_velocity_ne_zero hodd hg h₀
  have hshift := hab (t + T)
  rw [hyT t, hab t, periodic_of_hasDerivAt hP hT t,
    oscillatorScalingMode_period_shift hP hT t] at hshift
  have hb : b * (T * g t) = 0 := by linarith only [hshift]
  have hb₀ := (mul_eq_zero.mp hb).resolve_right (mul_ne_zero hT₀ ht)
  refine ⟨a, fun x => ?_⟩
  rw [hab x, hb₀, zero_mul, add_zero]

end NLW
