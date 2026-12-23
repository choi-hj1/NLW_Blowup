module

public import NLW.Radial.JoinedLinearBaseWeier
public import NLW.Radial.JoinedLinearDefsMaps
public import NLW.Radial.SolidHarmonicDensity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite sums of Fourier modes with spherical harmonics

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). A mode is the product of
a coefficient, for instance a function of the radial variable, the real part of a character of the
torus times a constant, an even power of the norm and a solid harmonic. The finite sums of modes
form an algebra, which contains the coordinates and the cosines and sines of the torus variables.
The density of these sums is proved in `JoinedLinearBaseModesDense`. The paper separates only the
time variable and solves an elliptic problem in space for each time frequency; here the angular
variable is separated as well, and the equation of a mode is an ordinary differential equation. -/

public section

open Set
open scoped ContDiff ComplexConjugate

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

/-- The character of frequency `m` on the cover of the torus of period one. -/
@[expose] noncomputable def joinedLinearBasePhase (m : ℤ × ℤ) (Θ : ℝ × ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m.1 * Θ.1 + m.2 * Θ.2) : ℝ) : ℂ) * Complex.I)

section Phase

theorem contDiff_joinedLinearBasePhase (m : ℤ × ℤ) : ContDiff ℝ ∞ (joinedLinearBasePhase m) := by
  unfold joinedLinearBasePhase
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
    (contDiff_const.mul contDiff_snd)))).mul contDiff_const).cexp

theorem joinedLinearBasePhase_add (m n : ℤ × ℤ) (Θ : ℝ × ℝ) :
    joinedLinearBasePhase (m + n) Θ = joinedLinearBasePhase m Θ * joinedLinearBasePhase n Θ := by
  rw [joinedLinearBasePhase, joinedLinearBasePhase, joinedLinearBasePhase, ← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

theorem conj_joinedLinearBasePhase (m : ℤ × ℤ) (Θ : ℝ × ℝ) :
    conj (joinedLinearBasePhase m Θ) = joinedLinearBasePhase (-m) Θ := by
  rw [joinedLinearBasePhase, joinedLinearBasePhase, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

theorem joinedLinearBasePhase_zero (Θ : ℝ × ℝ) : joinedLinearBasePhase 0 Θ = 1 := by
  simp [joinedLinearBasePhase]

/-- The product of two real waves is a sum of two real waves. -/
theorem joinedLinearBasePhase_mul_re (m n : ℤ × ℤ) (a b : ℂ) (Θ : ℝ × ℝ) :
    (a * joinedLinearBasePhase m Θ).re * (b * joinedLinearBasePhase n Θ).re =
      (a * b / 2 * joinedLinearBasePhase (m + n) Θ).re +
        (a * conj b / 2 * joinedLinearBasePhase (m + -n) Θ).re := by
  rw [joinedLinearBasePhase_add, joinedLinearBasePhase_add, ← conj_joinedLinearBasePhase]
  set p := joinedLinearBasePhase m Θ
  set q := joinedLinearBasePhase n Θ
  have h₁ : a * b / 2 * (p * q) = (((1 / 2 : ℝ) : ℂ)) * ((a * p) * (b * q)) := by
    push_cast
    ring
  have h₂ : a * conj b / 2 * (p * conj q) = (((1 / 2 : ℝ) : ℂ)) * ((a * p) * conj (b * q)) := by
    rw [map_mul]
    push_cast
    ring
  rw [h₁, h₂, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_re (a * p),
    Complex.mul_re (a * p), Complex.conj_re, Complex.conj_im]
  ring

theorem joinedLinearBasePhase_periodic (m : ℤ × ℤ) (Θ : ℝ × ℝ) (i : Fin 2) :
    joinedLinearBasePhase m (Θ + if i = 0 then (1, 0) else (0, 1)) = joinedLinearBasePhase m Θ := by
  have h (k : ℤ) : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  have h₁ (k : ℤ) {s t : ℝ} (hst : s = t + 2 * Real.pi * k) :
      Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
    have h₂ : (s : ℂ) * Complex.I = (t : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hst]
      push_cast
      ring
    rw [h₂, Complex.exp_add, h, mul_one]
  fin_cases i
  · refine h₁ m.1 ?_
    change 2 * Real.pi * (m.1 * (Θ.1 + 1) + m.2 * (Θ.2 + 0)) = _
    ring
  · refine h₁ m.2 ?_
    change 2 * Real.pi * (m.1 * (Θ.1 + 0) + m.2 * (Θ.2 + 1)) = _
    ring

end Phase

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The modes: products of a coefficient, a real wave, an even power of the norm and a solid
harmonic. -/
@[expose] def joinedLinearBaseModeSet (R : Subalgebra ℝ (joinedSmoothAlgebra E))
    (τ : E →L[ℝ] ℝ × ℝ) (σ : E →L[ℝ] Space) : Set (joinedSmoothAlgebra E) :=
  {f | ∃ a ∈ R, ∃ (m : ℤ × ℤ) (c : ℂ) (k l : ℕ) (H : Space → ℝ), IsSolidHarmonic l H ∧
    ∀ z, (f : E → ℝ) z = (a : E → ℝ) z * (c * joinedLinearBasePhase m (τ z)).re *
      (‖σ z‖ ^ (2 * k) * H (σ z))}

variable {R : Subalgebra ℝ (joinedSmoothAlgebra E)} {τ : E →L[ℝ] ℝ × ℝ} {σ : E →L[ℝ] Space}

private theorem contDiff_wave (m : ℤ × ℤ) (c : ℂ) :
    ContDiff ℝ ∞ fun z : E => (c * joinedLinearBasePhase m (τ z)).re :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul
    ((contDiff_joinedLinearBasePhase m).comp τ.contDiff))

/-- A coefficient times a wave times a homogeneous smooth function is a sum of modes. -/
theorem mem_span_joinedLinearBaseModeSet {a : joinedSmoothAlgebra E} (ha : a ∈ R) (m : ℤ × ℤ)
    (c : ℂ) {n : ℕ} {Q : Space → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hhom : ∀ (t : ℝ) x, Q (t • x) = t ^ n * Q x) {f : joinedSmoothAlgebra E}
    (hf : ∀ z, (f : E → ℝ) z = (a : E → ℝ) z * (c * joinedLinearBasePhase m (τ z)).re * Q (σ z)) :
    f ∈ Submodule.span ℝ (joinedLinearBaseModeSet R τ σ) := by
  obtain ⟨H, hH, hsum⟩ := exists_solidHarmonic_decomposition hQ hhom
  have hc (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) : ContDiff ℝ ∞ fun z : E =>
      (a : E → ℝ) z * (c * joinedLinearBasePhase m (τ z)).re * (‖σ z‖ ^ (2 * j) * H j (σ z)) := by
    have h₁ : ContDiff ℝ ∞ fun z : E => ‖σ z‖ ^ (2 * j) := by
      simp only [pow_mul]
      exact (σ.contDiff.norm_sq ℝ).pow j
    exact ((joinedSmoothAlgebra_contDiff a).mul (contDiff_wave m c)).mul (h₁.mul
      ((hH j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).contDiff.comp σ.contDiff))
  let g : ℕ → joinedSmoothAlgebra E := fun j => if hj : j ∈ Finset.range (n / 2 + 1) then
    ⟨_, mem_joinedSmoothAlgebra (hc j hj)⟩ else 0
  have hfg : f = ∑ j ∈ Finset.range (n / 2 + 1), g j := Subtype.ext <| funext fun z => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hf, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [g, dite_eq_left hj]
  rw [hfg]
  refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨a, ha, m, c, j, n - 2 * j, H j,
    hH j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), fun z => ?_⟩
  simp only [g, dite_eq_left hj]

/-- The product of two modes is a sum of modes. -/
private theorem mode_mul_mem {f g : joinedSmoothAlgebra E} (hf : f ∈ joinedLinearBaseModeSet R τ σ)
    (hg : g ∈ joinedLinearBaseModeSet R τ σ) :
    f * g ∈ Submodule.span ℝ (joinedLinearBaseModeSet R τ σ) := by
  obtain ⟨a, ha, m, c, k, l, H, hH, hf⟩ := hf
  obtain ⟨a', ha', m', c', k', l', H', hH', hg⟩ := hg
  let Q : Space → ℝ := fun x => ‖x‖ ^ (2 * k) * H x * (‖x‖ ^ (2 * k') * H' x)
  have hpow (j : ℕ) : ContDiff ℝ ∞ fun x : Space => ‖x‖ ^ (2 * j) := by
    simpa only [pow_mul] using (contDiff_norm_sq ℝ (E := Space) (n := ∞)).pow j
  have hQ : ContDiff ℝ ∞ Q := ((hpow k).mul hH.contDiff).mul ((hpow k').mul hH'.contDiff)
  have hhom (t : ℝ) (x : Space) : Q (t • x) = t ^ (2 * k + l + (2 * k' + l')) * Q x := by
    have h (j : ℕ) : ‖t • x‖ ^ (2 * j) = t ^ (2 * j) * ‖x‖ ^ (2 * j) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, pow_mul |t|, sq_abs, ← pow_mul]
    change ‖t • x‖ ^ (2 * k) * H (t • x) * (‖t • x‖ ^ (2 * k') * H' (t • x)) = _ * (_ * _)
    rw [h, h, hH.homogeneous, hH'.homogeneous]
    ring
  let w (d : ℂ) (n : ℤ × ℤ) : joinedSmoothAlgebra E :=
    ⟨fun z => ((a * a' : joinedSmoothAlgebra E) : E → ℝ) z * (d * joinedLinearBasePhase n (τ z)).re
        *
      Q (σ z), mem_joinedSmoothAlgebra (((joinedSmoothAlgebra_contDiff _).mul
        (contDiff_wave n d)).mul (hQ.comp σ.contDiff))⟩
  have h : f * g = w (c * c' / 2) (m + m') + w (c * conj c' / 2) (m + -m') :=
    Subtype.ext <| funext fun z => by
      change (f : E → ℝ) z * (g : E → ℝ) z = (a : E → ℝ) z * (a' : E → ℝ) z * _ * Q (σ z) +
        (a : E → ℝ) z * (a' : E → ℝ) z * _ * Q (σ z)
      rw [hf, hg]
      have h₁ := joinedLinearBasePhase_mul_re m m' c c' (τ z)
      change _ = _ * _ * (‖σ z‖ ^ (2 * k) * H (σ z) * (‖σ z‖ ^ (2 * k') * H' (σ z))) +
        _ * _ * (‖σ z‖ ^ (2 * k) * H (σ z) * (‖σ z‖ ^ (2 * k') * H' (σ z)))
      linear_combination ((a : E → ℝ) z * (a' : E → ℝ) z *
        (‖σ z‖ ^ (2 * k) * H (σ z) * (‖σ z‖ ^ (2 * k') * H' (σ z)))) * h₁
  rw [h]
  exact Submodule.add_mem _
    (mem_span_joinedLinearBaseModeSet (R.mul_mem ha ha') _ _ hQ hhom fun _ => rfl)
    (mem_span_joinedLinearBaseModeSet (R.mul_mem ha ha') _ _ hQ hhom fun _ => rfl)

variable (R τ σ) in
/-- The algebra of the finite sums of modes. -/
@[expose] def joinedLinearBaseModeAlgebra : Subalgebra ℝ (joinedSmoothAlgebra E) where
  carrier := Submodule.span ℝ (joinedLinearBaseModeSet R τ σ)
  add_mem' := Submodule.add_mem _
  mul_mem' {f g} hf hg := by
    change f * g ∈ Submodule.span ℝ (joinedLinearBaseModeSet R τ σ)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      induction hg using Submodule.span_induction with
      | mem g hg => exact mode_mul_mem hf hg
      | zero =>
        rw [mul_zero]
        exact Submodule.zero_mem _
      | add g g' _ _ h h' =>
        rw [mul_add]
        exact Submodule.add_mem _ h h'
      | smul c g _ h =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c h
    | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | add f f' _ _ h h' =>
      rw [add_mul]
      exact Submodule.add_mem _ h h'
    | smul c f _ h =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c h
  algebraMap_mem' c := by
    refine mem_span_joinedLinearBaseModeSet (R.algebraMap_mem c) 0 1 (n := 0) (Q := fun _ => 1)
      contDiff_const (fun t x => by rw [pow_zero, one_mul]) fun z => ?_
    simp [joinedLinearBasePhase_zero]

theorem mem_joinedLinearBaseModeAlgebra {f : joinedSmoothAlgebra E} :
    f ∈ joinedLinearBaseModeAlgebra R τ σ ↔
      f ∈ Submodule.span ℝ (joinedLinearBaseModeSet R τ σ) := Iff.rfl

theorem toSubmodule_joinedLinearBaseModeAlgebra :
    Subalgebra.toSubmodule (joinedLinearBaseModeAlgebra R τ σ) =
      Submodule.span ℝ (joinedLinearBaseModeSet R τ σ) := rfl

/-- The coefficients are sums of modes. -/
theorem le_joinedLinearBaseModeAlgebra : R ≤ joinedLinearBaseModeAlgebra R τ σ := fun a ha => by
  refine mem_span_joinedLinearBaseModeSet ha 0 1 (n := 0) (Q := fun _ => 1)
    contDiff_const (fun t x => by rw [pow_zero, one_mul]) fun z => ?_
  simp [joinedLinearBasePhase_zero]

/-- The coordinates of the space variable are modes. -/
theorem coordinate_mem_joinedLinearBaseModeAlgebra (i : Fin 3) {f : joinedSmoothAlgebra E}
    (hf : ∀ z, (f : E → ℝ) z = σ z i) : f ∈ joinedLinearBaseModeAlgebra R τ σ := by
  refine mem_span_joinedLinearBaseModeSet R.one_mem 0 1 (n := 1) (Q := fun x => x i)
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff (fun t x => ?_) fun z => ?_
  · rw [pow_one]
    rfl
  · rw [hf, joinedLinearBasePhase_zero, mul_one, Complex.one_re, mul_one]
    exact (one_mul _).symm

/-- The cosine and the sine of a torus variable are modes. -/
theorem exists_wave_mem_joinedLinearBaseModeAlgebra (i : Fin 2) {φ : E → ℝ}
    (hφ : ∀ z, φ z = if i = 0 then (τ z).1 else (τ z).2) :
    ∃ C ∈ joinedLinearBaseModeAlgebra R τ σ, ∃ S ∈ joinedLinearBaseModeAlgebra R τ σ,
      (∀ z, (C : E → ℝ) z = Real.cos (2 * Real.pi * φ z)) ∧
        ∀ z, (S : E → ℝ) z = Real.sin (2 * Real.pi * φ z) := by
  let m : ℤ × ℤ := if i = 0 then (1, 0) else (0, 1)
  have h (z : E) : joinedLinearBasePhase m (τ z) = Complex.exp (((2 * Real.pi * φ z : ℝ) : ℂ) *
      Complex.I) := by
    rw [hφ]
    fin_cases i <;> simp [m, joinedLinearBasePhase]
  refine ⟨⟨fun z => (1 * joinedLinearBasePhase m (τ z)).re, mem_joinedSmoothAlgebra
      (contDiff_wave m 1)⟩, ?_, ⟨fun z => (-Complex.I * joinedLinearBasePhase m (τ z)).re,
        mem_joinedSmoothAlgebra (contDiff_wave m _)⟩, ?_, fun z => ?_, fun z => ?_⟩
  · refine mem_span_joinedLinearBaseModeSet R.one_mem m 1 (n := 0) (Q := fun _ => 1)
      contDiff_const (fun t x => by rw [pow_zero, one_mul]) fun z => ?_
    rw [mul_one]
    exact (one_mul _).symm
  · refine mem_span_joinedLinearBaseModeSet R.one_mem m (-Complex.I) (n := 0) (Q := fun _ => 1)
      contDiff_const (fun t x => by rw [pow_zero, one_mul]) fun z => ?_
    rw [mul_one]
    exact (one_mul _).symm
  · change (1 * joinedLinearBasePhase m (τ z)).re = _
    rw [h, one_mul, Complex.exp_ofReal_mul_I_re]
  · change (-Complex.I * joinedLinearBasePhase m (τ z)).re = _
    rw [h, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.exp_ofReal_mul_I_im]

end Algebra

end NLW
