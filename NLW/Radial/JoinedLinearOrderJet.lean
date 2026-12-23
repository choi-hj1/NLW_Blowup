module

public import NLW.Radial.JoinedHighOrderActualJets
public import NLW.Radial.JoinedLinearDefs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions of the radial variable with polynomially bounded derivatives

Proposition 5.8, step 2 of the proof (the changes between the norms cost at most polynomial
factors). A family `f q` of functions of `x` is of class `JoinedLinearOrderPoly m G` if at all
points `x` with `G q x` its derivatives of order at most `m` are bounded by one power of `ε⁻¹`,
whose exponent does not depend on `q` or `x`. Where `ε⁻¹ ≥ 2`, the class is stable under sums,
products and quotients with a polynomial lower bound, and contains the smooth solutions of `f' = h
f` with `h` in the class and `f` polynomially bounded. The square root of a function with a
polynomial lower bound is in the class, with the loss of one order.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

/-- A solution of `g' = h g` with derivatives of `h` at most `Λ`. -/
theorem JoinedJetLe.of_deriv_eq_mul {m : ℕ} {g h : ℝ → ℝ} {x Λ B : ℝ} (hg : ContDiffAt ℝ ∞ g x)
    (heq : ∀ᶠ y in 𝓝 x, deriv g y = h y * g y) (hh : JoinedJetLe m h x Λ) (hΛ : 1 ≤ Λ)
    (hB : |g x| ≤ B) : JoinedJetLe m g x ((2 ^ m * Λ) ^ m * B) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have hR : 1 ≤ 2 ^ m * Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hΛ
  have key : ∀ i ≤ m, JoinedJetLe i g x ((2 ^ m * Λ) ^ i * B) := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨hg, fun j hj => ?_⟩
      obtain rfl := Nat.le_zero.1 hj
      rw [iteratedDeriv_zero, pow_zero, one_mul]
      exact hB
    | succ i ih =>
      intro hi
      have h₁ := ih (Nat.le_of_succ_le hi)
      have h₂ : JoinedJetLe i h x Λ := ⟨hh.smooth, fun j hj => hh.le j (by omega)⟩
      have h₃ := (h₂.mul h₁).congr heq
      refine ⟨hg, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
      · refine (h₁.le j (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hB₀)
        exact pow_le_pow_right₀ hR (Nat.le_succ i)
      · obtain rfl : j = i + 1 := by omega
        rw [iteratedDeriv_succ']
        refine (h₃.le i le_rfl).trans ?_
        have h₄ : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
        have h₅ : 0 ≤ Λ * ((2 ^ m * Λ) ^ i * B) := by positivity
        calc
          _ ≤ 2 ^ m * (Λ * ((2 ^ m * Λ) ^ i * B)) := mul_le_mul_of_nonneg_right h₄ h₅
          _ = _ := by ring
  exact key m le_rfl

/-- At all points `x` with `G q x` the derivatives of `f q` of order at most `m` are at most a
fixed power of `ε⁻¹`. -/
@[expose] def JoinedLinearOrderPoly (m : ℕ) (G : JoinedParams → ℝ → Prop)
    (f : JoinedParams → ℝ → ℝ) : Prop :=
  ∃ c : ℕ, ∀ q x, G q x → JoinedJetLe m (f q) x (q.ε⁻¹ ^ c)

namespace JoinedLinearOrderPoly

variable {m : ℕ} {G : JoinedParams → ℝ → Prop} {f g h : JoinedParams → ℝ → ℝ}
  (hG : ∀ q x, G q x → 2 ≤ q.ε⁻¹)

include hG

theorem add (hf : JoinedLinearOrderPoly m G f) (hg : JoinedLinearOrderPoly m G g) :
    JoinedLinearOrderPoly m G fun q x => f q x + g q x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun q x hx => ((ha q x hx).add (hb q x hx)).mono ?_⟩
  have ht := hG q x hx
  have h₁ : (1 : ℝ) ≤ q.ε⁻¹ := one_le_two.trans ht
  have h₂ : q.ε⁻¹ ^ a ≤ q.ε⁻¹ ^ (a + b) := pow_le_pow_right₀ h₁ (Nat.le_add_right _ _)
  have h₃ : q.ε⁻¹ ^ b ≤ q.ε⁻¹ ^ (a + b) := pow_le_pow_right₀ h₁ (Nat.le_add_left _ _)
  have h₄ : 0 ≤ q.ε⁻¹ ^ (a + b) := pow_nonneg (zero_le_one.trans h₁) _
  rw [pow_succ]
  nlinarith only [h₂, h₃, mul_le_mul_of_nonneg_left ht h₄]

theorem mul (hf : JoinedLinearOrderPoly m G f) (hg : JoinedLinearOrderPoly m G g) :
    JoinedLinearOrderPoly m G fun q x => f q x * g q x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨m + (a + b), fun q x hx => ((ha q x hx).mul (hb q x hx)).mono ?_⟩
  have ht := hG q x hx
  rw [pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two ht m)
    (mul_nonneg (pow_nonneg (zero_le_two.trans ht) _) (pow_nonneg (zero_le_two.trans ht) _))

omit hG in
theorem const {c : JoinedParams → ℝ} {a : ℕ} (hc : ∀ q x, G q x → |c q| ≤ q.ε⁻¹ ^ a) :
    JoinedLinearOrderPoly m G fun q _ => c q :=
  ⟨a, fun q x hx => .const (hc q x hx)⟩

theorem sub (hf : JoinedLinearOrderPoly m G f) (hg : JoinedLinearOrderPoly m G g) :
    JoinedLinearOrderPoly m G fun q x => f q x - g q x := by
  obtain ⟨c, h⟩ := hf.add hG ((const (c := fun _ => -1) (a := 0) fun q x _ => by
    rw [abs_neg, abs_one, pow_zero]).mul hG hg)
  exact ⟨c, fun q x hx => (h q x hx).congr (Eventually.of_forall fun t => by ring)⟩

omit hG in
theorem congr (hf : JoinedLinearOrderPoly m G f) (h : ∀ q x, G q x → g q =ᶠ[𝓝 x] f q) :
    JoinedLinearOrderPoly m G g := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun q x hx => (ha q x hx).congr (h q x hx)⟩

omit hG in
theorem mono {G' : JoinedParams → ℝ → Prop} (hf : JoinedLinearOrderPoly m G f)
    (h : ∀ q x, G' q x → G q x) : JoinedLinearOrderPoly m G' f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun q x hx => ha q x (h q x hx)⟩

/-- The reciprocal of a function with a polynomial lower bound. -/
theorem inv (hf : JoinedLinearOrderPoly m G f) {b : ℕ} (hb : ∀ q x, G q x → q.ε ^ b ≤ |f q x|) :
    JoinedLinearOrderPoly m G fun q x => (f q x)⁻¹ := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨b + (m + a + b) * m, fun q x hx => ?_⟩
  have ht := hG q x hx
  have ht₀ : (0 : ℝ) ≤ q.ε⁻¹ := zero_le_two.trans ht
  have hc : 0 < q.ε ^ b := pow_pos q.eps_pos b
  have hca : q.ε ^ b ≤ q.ε⁻¹ ^ a := (pow_le_one₀ q.eps_pos.le q.eps_lt_one.le).trans
    (one_le_pow₀ (one_le_two.trans ht))
  refine ((ha q x hx).inv hc hca (hb q x hx)).mono ?_
  rw [div_eq_mul_inv, ← inv_pow, pow_add _ b, pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (pow_nonneg ht₀ b)
  rw [pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ zero_le_two ht m) (pow_nonneg ht₀ a)) (pow_nonneg ht₀ b)

/-- A smooth, polynomially bounded solution of `g' = h g`, with `h` of the class, is of the class.
-/
theorem of_deriv_eq_mul (hh : JoinedLinearOrderPoly m G h) {b : ℕ}
    (hs : ∀ q x, G q x → ContDiffAt ℝ ∞ (g q) x)
    (heq : ∀ q x, G q x → ∀ᶠ y in 𝓝 x, deriv (g q) y = h q y * g q y)
    (hb : ∀ q x, G q x → |g q x| ≤ q.ε⁻¹ ^ b) : JoinedLinearOrderPoly m G g := by
  obtain ⟨a, ha⟩ := hh
  refine ⟨(m + a) * m + b, fun q x hx => ?_⟩
  have ht := hG q x hx
  have ht₀ : (0 : ℝ) ≤ q.ε⁻¹ := zero_le_two.trans ht
  refine (JoinedJetLe.of_deriv_eq_mul (hs q x hx) (heq q x hx) (ha q x hx)
    (one_le_pow₀ (one_le_two.trans ht)) (hb q x hx)).mono ?_
  rw [pow_add, pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ m) (pow_nonneg ht₀ b)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two ht m) (pow_nonneg ht₀ a)

omit hG in
/-- The derivative loses one order. -/
theorem deriv (hf : JoinedLinearOrderPoly (m + 1) G f) :
    JoinedLinearOrderPoly m G fun q x => deriv (f q) x := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun q x hx => ⟨((ha q x hx).smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const, fun i hi => ?_⟩⟩
  have h := (ha q x hx).le (i + 1) (by omega)
  rwa [iteratedDeriv_succ'] at h

omit hG in
theorem of_succ (hf : JoinedLinearOrderPoly (m + 1) G f) : JoinedLinearOrderPoly m G f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun q x hx => ⟨(ha q x hx).smooth, fun i hi => (ha q x hx).le i (by omega)⟩⟩

/-- The square root of a function with a polynomial lower bound. -/
theorem sqrt (hf : JoinedLinearOrderPoly (m + 1) G f) {b : ℕ}
    (hb : ∀ q x, G q x → q.ε ^ b ≤ f q x) : JoinedLinearOrderPoly m G fun q x => √(f q x) := by
  have hpos (q : JoinedParams) (x : ℝ) (hx : G q x) : 0 < f q x :=
    (pow_pos q.eps_pos b).trans_le (hb q x hx)
  have hinv := hf.of_succ.inv hG fun q x hx => (hb q x hx).trans (le_abs_self _)
  have hh := (hf.deriv.mul hG hinv).mul hG (const (c := fun _ => 1 / 2) (a := 0) fun q x _ => by
    rw [pow_zero]
    norm_num)
  obtain ⟨a, ha⟩ := hf
  refine hh.of_deriv_eq_mul hG (b := a + 1) (fun q x hx => (ha q x hx).smooth.sqrt (hpos q x hx).ne')
    (fun q x hx => ?_) fun q x hx => ?_
  · have hs := (ha q x hx).smooth
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f q) y := by
      filter_upwards [(hs.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
      exact hy.differentiableAt one_ne_zero
    filter_upwards [hd, hs.continuousAt.eventually (lt_mem_nhds (hpos q x hx))] with y hy hy₀
    rw [(hy.hasDerivAt.sqrt hy₀.ne').deriv]
    have h₁ : √(f q y) ≠ 0 := (Real.sqrt_pos.2 hy₀).ne'
    have h₂ := Real.sq_sqrt hy₀.le
    field_simp
    rw [h₂]
  · have ht := hG q x hx
    have h₁ : |f q x| ≤ q.ε⁻¹ ^ a := by
      have h := (ha q x hx).le 0 (Nat.zero_le _)
      rwa [iteratedDeriv_zero] at h
    have h₂ : (1 : ℝ) ≤ q.ε⁻¹ ^ a := one_le_pow₀ (one_le_two.trans ht)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_succ]
    refine (Real.sqrt_le_sqrt ((le_abs_self _).trans h₁)).trans ?_
    refine (Real.sqrt_le_iff.2 ⟨zero_le_one.trans h₂, le_self_pow₀ h₂ two_ne_zero⟩).trans ?_
    exact le_mul_of_one_le_right (zero_le_one.trans h₂) (one_le_two.trans ht)

end JoinedLinearOrderPoly

end NLW
