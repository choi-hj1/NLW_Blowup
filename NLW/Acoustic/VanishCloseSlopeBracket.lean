module

public import NLW.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Evolution of the hyperbolic scalars of a controlled ray

The passage from (7.23) to (7.25). In the similarity variable `y` the inverse hyperbolic metric is
`(1 - |y|²)(⟪p, q⟫ - ⟪y, p⟫⟪y, q⟫)`. With `a` the differential of the graph and `e` the differential
of the hyperbolic radius, the symbols and the direction cosine are functions of the pairings `A =
(a, ζ)`, `B = (ζ, ζ)`, `E = (e, ζ)`, `W = 1 - (a, a)`, `V = (a, e)`. Along a controlled Hamiltonian
ray their derivatives are given exactly by covariant Hessians and by the time derivative of `a`; no
error is lost in powers of `1 / W`.

* `kleinPair`, `kleinDual`, `kleinVar`: the inverse metric, the raised covector
  and the variation of the metric with the base point.
* `kleinHess`: the covariant Hessian on raised covectors.
* `hasDerivAt_kleinPair`: the derivative of a pairing along curves.
* `klein_ray_evolution`: the five exact evolution identities.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

/-- The inverse hyperbolic metric in the similarity variable. -/
@[expose] def kleinPair (y p q : Space) : ℝ :=
  (1 - ‖y‖ ^ 2) * (⟪p, q⟫_ℝ - ⟪y, p⟫_ℝ * ⟪y, q⟫_ℝ)

/-- The covector `p` raised with the inverse hyperbolic metric. -/
@[expose] def kleinDual (y p : Space) : Space := (1 - ‖y‖ ^ 2) • (p - ⟪y, p⟫_ℝ • y)

/-- The derivative of the inverse hyperbolic metric in the base direction `u`. -/
@[expose] def kleinVar (y u p q : Space) : ℝ :=
  -2 * ⟪y, u⟫_ℝ * (⟪p, q⟫_ℝ - ⟪y, p⟫_ℝ * ⟪y, q⟫_ℝ) -
    (1 - ‖y‖ ^ 2) * (⟪u, p⟫_ℝ * ⟪y, q⟫_ℝ + ⟪y, p⟫_ℝ * ⟪u, q⟫_ℝ)

/-- The covariant Hessian, on raised covectors, of a function with differential
`a` and second derivative `S` in the similarity variable. -/
@[expose] def kleinHess (S : Space →L[ℝ] Space) (y a p q : Space) : ℝ :=
  ⟪S (kleinDual y p), kleinDual y q⟫_ℝ -
    (1 - ‖y‖ ^ 2) * (⟪y, p⟫_ℝ * kleinPair y a q + ⟪y, q⟫_ℝ * kleinPair y a p)

theorem kleinPair_comm (y p q : Space) : kleinPair y p q = kleinPair y q p := by
  rw [kleinPair, kleinPair, real_inner_comm q p]
  ring

theorem inner_kleinDual (y p q : Space) : ⟪kleinDual y p, q⟫_ℝ = kleinPair y p q := by
  rw [kleinDual, kleinPair, real_inner_smul_left, inner_sub_left, real_inner_smul_left]

theorem inner_kleinDual_right (y p q : Space) : ⟪p, kleinDual y q⟫_ℝ = kleinPair y p q := by
  rw [real_inner_comm, inner_kleinDual, kleinPair_comm]

theorem kleinPair_add_left (y p p' q : Space) :
    kleinPair y (p + p') q = kleinPair y p q + kleinPair y p' q := by
  simp only [← inner_kleinDual_right, inner_add_left]

theorem kleinPair_smul_left (y : Space) (c : ℝ) (p q : Space) :
    kleinPair y (c • p) q = c * kleinPair y p q := by
  simp only [← inner_kleinDual_right, real_inner_smul_left]

theorem kleinDual_add (y p q : Space) : kleinDual y (p + q) = kleinDual y p + kleinDual y q := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_add_left, inner_kleinDual, inner_kleinDual, inner_kleinDual, kleinPair_add_left]

theorem kleinDual_smul (y : Space) (c : ℝ) (p : Space) :
    kleinDual y (c • p) = c • kleinDual y p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [real_inner_smul_left, inner_kleinDual, inner_kleinDual, kleinPair_smul_left]

theorem inner_base_kleinDual (y p : Space) :
    ⟪y, kleinDual y p⟫_ℝ = (1 - ‖y‖ ^ 2) ^ 2 * ⟪y, p⟫_ℝ := by
  rw [kleinDual, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- The variation of the metric in a raised direction. -/
theorem kleinVar_kleinDual (y r p q : Space) :
    kleinVar y (kleinDual y r) p q =
      -2 * (1 - ‖y‖ ^ 2) * ⟪y, r⟫_ℝ * kleinPair y p q -
        (1 - ‖y‖ ^ 2) * (kleinPair y r p * ⟪y, q⟫_ℝ + ⟪y, p⟫_ℝ * kleinPair y r q) := by
  rw [kleinVar, inner_base_kleinDual, inner_kleinDual, inner_kleinDual, kleinPair, kleinPair,
    kleinPair]
  ring

/-- The covariant Hessian of a function with symmetric second derivative is symmetric. -/
theorem kleinHess_comm {S : Space →L[ℝ] Space} (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ)
    (y a p q : Space) : kleinHess S y a p q = kleinHess S y a q p := by
  rw [kleinHess, kleinHess, hS, real_inner_comm]
  ring

/-- The derivative of a pairing along curves of base points and covectors. -/
theorem hasDerivAt_kleinPair {Y P Q : ℝ → Space} {y' p' q' : Space} {s : ℝ}
    (hY : HasDerivAt Y y' s) (hP : HasDerivAt P p' s) (hQ : HasDerivAt Q q' s) :
    HasDerivAt (fun s ↦ kleinPair (Y s) (P s) (Q s))
      (kleinPair (Y s) p' (Q s) + kleinPair (Y s) (P s) q' +
        kleinVar (Y s) y' (P s) (Q s)) s := by
  have h1 : HasDerivAt (fun s ↦ 1 - ‖Y s‖ ^ 2) (-(2 * ⟪Y s, y'⟫_ℝ)) s :=
    HasDerivAt.const_sub 1 hY.norm_sq
  have h2 : HasDerivAt (fun s ↦ ⟪P s, Q s⟫_ℝ) (⟪P s, q'⟫_ℝ + ⟪p', Q s⟫_ℝ) s := hP.inner ℝ hQ
  have h3 : HasDerivAt (fun s ↦ ⟪Y s, P s⟫_ℝ) (⟪Y s, p'⟫_ℝ + ⟪y', P s⟫_ℝ) s := hY.inner ℝ hP
  have h4 : HasDerivAt (fun s ↦ ⟪Y s, Q s⟫_ℝ) (⟪Y s, q'⟫_ℝ + ⟪y', Q s⟫_ℝ) s := hY.inner ℝ hQ
  refine (HasDerivAt.mul h1 (HasDerivAt.sub h2 (HasDerivAt.mul h3 h4))).congr_deriv ?_
  simp only [kleinPair, kleinVar, Pi.sub_apply, Pi.mul_apply]
  ring

/-- **Exact evolution along a controlled ray** (for step 3 of the proof of Lemma 7.6). The
Hamiltonian is a function of `A`, `B`, `W` and the slope `w` with partial derivatives `FA`, `FB`,
`FW`, `Fw`. The base point moves with velocity `FA a + 2 FB ζ` raised by the metric, the time with
velocity `-v`, and the covector with minus the base derivative of the Hamiltonian plus the dilation
`d ζ`. Here `ω` is the time derivative of the differential `a`, and `T`, `e` describe the second
function. The derivatives of the five pairings are given by covariant Hessians. -/
theorem klein_ray_evolution {S T : Space →L[ℝ] Space} {y a e ζ ω ζ' : Space}
    {FA FB FW Fw v d : ℝ} (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ)
    (hζ : ∀ x, ⟪ζ', x⟫_ℝ =
      -(FA * (kleinPair y (S x) ζ + kleinVar y x a ζ) + FB * kleinVar y x ζ ζ +
        FW * -(2 * kleinPair y (S x) a + kleinVar y x a a) + Fw * ⟪ω, x⟫_ℝ) + d * ⟪ζ, x⟫_ℝ) :
    let u := kleinDual y (FA • a + (2 * FB) • ζ)
    let a' := S u - v • ω
    let e' := T u
    let H := kleinHess S y a
    let N := kleinHess T y e
    (kleinPair y a' ζ + kleinPair y a ζ' + kleinVar y u a ζ =
        -v * kleinPair y ω ζ + 2 * FB * H ζ ζ + 2 * FW * H a a - Fw * kleinPair y ω a +
          d * kleinPair y a ζ) ∧
      (2 * kleinPair y ζ ζ' + kleinVar y u ζ ζ =
        -2 * FA * H ζ ζ + 4 * FW * H ζ a - 2 * Fw * kleinPair y ω ζ +
          2 * d * kleinPair y ζ ζ) ∧
      (kleinPair y e' ζ + kleinPair y e ζ' + kleinVar y u e ζ =
        FA * (N a ζ - H e ζ) + 2 * FB * N ζ ζ + 2 * FW * H e a - Fw * kleinPair y ω e +
          d * kleinPair y e ζ) ∧
      (-(2 * kleinPair y a' a + kleinVar y u a a) =
        2 * v * kleinPair y ω a - 2 * FA * H a a - 4 * FB * H ζ a) ∧
      kleinPair y a' e + kleinPair y a e' + kleinVar y u a e =
        -v * kleinPair y ω e + FA * (H a e + N a a) + 2 * FB * (H ζ e + N ζ a) := by
  intro u a' e' H N
  have hu : u = FA • kleinDual y a + (2 * FB) • kleinDual y ζ := by
    change kleinDual y _ = _
    rw [kleinDual_add, kleinDual_smul, kleinDual_smul]
  -- the pairing with the covector velocity
  have hpair (q : Space) : kleinPair y q ζ' =
      -(FA * (⟪S (kleinDual y q), kleinDual y ζ⟫_ℝ + kleinVar y (kleinDual y q) a ζ) +
        FB * kleinVar y (kleinDual y q) ζ ζ +
        FW * -(2 * ⟪S (kleinDual y q), kleinDual y a⟫_ℝ + kleinVar y (kleinDual y q) a a) +
        Fw * kleinPair y ω q) + d * kleinPair y q ζ := by
    rw [← inner_kleinDual, real_inner_comm, hζ, inner_kleinDual_right, inner_kleinDual_right,
      inner_kleinDual_right, inner_kleinDual_right, kleinPair_comm y ζ q]
  have hvar (p q : Space) : kleinVar y u p q =
      -2 * (1 - ‖y‖ ^ 2) * (FA * ⟪y, a⟫_ℝ + 2 * FB * ⟪y, ζ⟫_ℝ) * kleinPair y p q -
        (1 - ‖y‖ ^ 2) * ((FA * kleinPair y a p + 2 * FB * kleinPair y ζ p) * ⟪y, q⟫_ℝ +
          ⟪y, p⟫_ℝ * (FA * kleinPair y a q + 2 * FB * kleinPair y ζ q)) := by
    change kleinVar y (kleinDual y _) p q = _
    rw [kleinVar_kleinDual, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      kleinPair_add_left, kleinPair_add_left, kleinPair_smul_left, kleinPair_smul_left,
      kleinPair_smul_left, kleinPair_smul_left]
  have ha' (q : Space) : kleinPair y a' q = FA * ⟪S (kleinDual y a), kleinDual y q⟫_ℝ +
      2 * FB * ⟪S (kleinDual y ζ), kleinDual y q⟫_ℝ - v * kleinPair y ω q := by
    change kleinPair y (S u - v • ω) q = _
    rw [← inner_kleinDual_right, hu, map_add, map_smul, map_smul, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_kleinDual_right y ω]
  have he' (q : Space) : kleinPair y e' q = FA * ⟪T (kleinDual y a), kleinDual y q⟫_ℝ +
      2 * FB * ⟪T (kleinDual y ζ), kleinDual y q⟫_ℝ := by
    change kleinPair y (T u) q = _
    rw [← inner_kleinDual_right, hu, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  have hsym (p q : Space) : ⟪S (kleinDual y p), kleinDual y q⟫_ℝ =
      ⟪S (kleinDual y q), kleinDual y p⟫_ℝ := by rw [hS, real_inner_comm]
  have c₁ := kleinPair_comm y ζ a
  have c₂ := kleinPair_comm y ζ e
  have c₃ := kleinPair_comm y a e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha', hpair, hvar]
    simp only [kleinVar_kleinDual, H, kleinHess, c₁]
    ring
  · rw [hpair, hvar]
    simp only [kleinVar_kleinDual, H, kleinHess, c₁]
    ring
  · rw [he', hpair, hvar]
    simp only [kleinVar_kleinDual, H, N, kleinHess, c₂, c₃]
    ring
  · rw [ha', hvar]
    simp only [H, kleinHess, c₁]
    ring
  · rw [ha', kleinPair_comm y a e', he', hvar]
    simp only [H, N, kleinHess, c₁, c₂, c₃]
    ring

end NLW
