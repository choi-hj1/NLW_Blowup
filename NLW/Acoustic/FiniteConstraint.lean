module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import NLW.Acoustic.FiniteGraphSystem
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! # Persistence of the finite-graph constraint

After (6.6) the errors of the constraints are transported along the time-angle direction. Here this
is done on the torus lift. The characteristic can be constructed by solving a scalar terminal-value
ODE for its displacement in that direction. The sphere coordinate plays the role of a fixed
parameter.
-/

public section

open Set
open scoped NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A characteristic ending at `x` at time `t` is of the form
`x + γ s • d`. A uniform bound on the speed lets Picard–Lindelöf construct it
on the full interval, and a bound on the directional derivative gives the
uniform Lipschitz constant in the scalar displacement. -/
theorem exists_finite_constraint_characteristic
    {a t η : ℝ} (hat : a ≤ t) (d x : E) (b : ℝ × E → ℝ)
    (hb : ∀ s ∈ Icc a t, ∀ y, DifferentiableAt ℝ b (s, y))
    {B L : ℝ≥0}
    (hB : ∀ s ∈ Icc a t, ∀ y, ‖b (s, y)‖ ≤ B)
    (hL : ∀ s ∈ Icc a t, ∀ y, ‖fderiv ℝ b (s, y) (0, d)‖ ≤ L) :
    ∃ γ : ℝ → ℝ, γ t = 0 ∧ ∀ s ∈ Icc a t,
      HasDerivWithinAt γ (η * b (s, x + γ s • d)) (Icc a t) s := by
  let speed : ℝ → ℝ → ℝ := fun s r => η * b (s, x + r • d)
  let V : ℝ≥0 := ‖η‖₊ * B
  let K : ℝ≥0 := ‖η‖₊ * L
  let radius : ℝ≥0 := V * Real.toNNReal (t - a)
  let endpoint : Icc a t := ⟨t, hat, le_rfl⟩
  have hlip (s : ℝ) (hs : s ∈ Icc a t) : LipschitzWith K (speed s) := by
    have hder (r : ℝ) : HasDerivAt (speed s)
        (η * fderiv ℝ b (s, x + r • d) (0, d)) r := by
      have hline : HasDerivAt (fun q : ℝ => (s, x + q • d)) (0, d) r := by
        have hspace := ((hasDerivAt_id' r).smul_const d).const_add x
        rw [one_smul] at hspace
        exact (hasDerivAt_const r s).prodMk hspace
      exact ((hb s hs _).hasFDerivAt.comp_hasDerivAt r hline).const_mul η
    apply lipschitzWith_of_nnNorm_deriv_le (fun r => (hder r).differentiableAt)
    intro r
    rw [(hder r).deriv]
    change ‖η * fderiv ℝ b (s, x + r • d) (0, d)‖ ≤ (K : ℝ)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hL s hs _) (norm_nonneg η)
  have hpicard : IsPicardLindelof speed endpoint 0 radius 0 V K := by
    constructor
    · exact fun s hs => (hlip s hs).lipschitzOnWith
    · intro r _ s hs
      have hline : Continuous (fun q : ℝ => (q, x + r • d)) :=
        continuous_id.prodMk continuous_const
      have hcomp : ContinuousAt (fun q : ℝ => b (q, x + r • d)) s :=
        (hb s hs (x + r • d)).continuousAt.comp (f := fun q : ℝ => (q, x + r • d))
          hline.continuousAt
      exact (continuousAt_const.mul hcomp).continuousWithinAt
    · intro s hs r _
      exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB s hs _) (norm_nonneg η))
    · change (V : ℝ) * max (t - t) (t - a) ≤ (radius : ℝ) - 0
      rw [sub_self, max_eq_right (sub_nonneg.mpr hat), sub_zero]
      simp only [radius, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hat), le_refl]
  exact hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A differentiable scalar constraint with zero initial data vanishes on the whole slab if `∂ₜ z =
-η X₀(b z)`. Here `X₀` is differentiation in the constant direction `d` on the lift. No sign
condition on `b` or `η` is needed. -/
theorem finite_constraint_eq_zero
    {a T η : ℝ} (d : E) (b z : ℝ × E → ℝ)
    (hb : ∀ s ∈ Icc a T, ∀ y, DifferentiableAt ℝ b (s, y))
    (hz : ∀ s ∈ Icc a T, ∀ y, DifferentiableAt ℝ z (s, y))
    {B L : ℝ≥0}
    (hB : ∀ s ∈ Icc a T, ∀ y, ‖b (s, y)‖ ≤ B)
    (hL : ∀ s ∈ Icc a T, ∀ y, ‖fderiv ℝ b (s, y) (0, d)‖ ≤ L)
    (htransport : ∀ s ∈ Icc a T, ∀ y,
      fderiv ℝ z (s, y) (1, 0) =
        -η * fderiv ℝ (fun q => b q * z q) (s, y) (0, d))
    (hzero : ∀ y, z (a, y) = 0) :
    ∀ t ∈ Icc a T, ∀ x, z (t, x) = 0 := by
  intro t ht x
  have hsub : Icc a t ⊆ Icc a T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨γ, hγt, hγ⟩ := exists_finite_constraint_characteristic (η := η) ht.1 d x b
    (fun s hs => hb s (hsub hs)) (fun s hs => hB s (hsub hs)) (fun s hs => hL s (hsub hs))
  let y : ℝ → E := fun s => x + γ s • d
  let w : ℝ → ℝ := fun s => z (s, y s)
  have hw (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivWithinAt w (-η * fderiv ℝ b (s, y s) (0, d) * w s) (Icc a t) s := by
    have hpath : HasDerivWithinAt (fun r => (r, y r)) (1, (η * b (s, y s)) • d) (Icc a t) s :=
      (hasDerivAt_id' s).hasDerivWithinAt.prodMk (((hγ s hs).smul_const d).const_add x)
    have hw' := (hz s (hsub hs) (y s)).hasFDerivAt.comp_hasDerivWithinAt s hpath
    change HasDerivWithinAt w (fderiv ℝ z (s, y s) (1, (η * b (s, y s)) • d)) (Icc a t) s at hw'
    have hsplit : ((1, (η * b (s, y s)) • d) : ℝ × E) =
        (1, 0) + (η * b (s, y s)) • (0, d) := by simp
    have hmul := ((hb s (hsub hs) (y s)).hasFDerivAt.mul
      (hz s (hsub hs) (y s)).hasFDerivAt).fderiv
    change fderiv ℝ (fun q => b q * z q) (s, y s) = _ at hmul
    rw [hsplit, map_add, map_smul, htransport s (hsub hs), hmul] at hw'
    convert hw' using 1
    simp [w, smul_eq_mul]
    ring
  have hzeroPath := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := ‖η‖ * L) (fun s hs => (hw s hs).continuousWithinAt)
    (fun s hs => (hw s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (hzero (y a))
    (fun s hs => by
      rw [norm_mul, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hL s (hsub (mem_Icc_of_Ico hs)) _) (norm_nonneg η))
        (norm_nonneg _))
  simpa only [w, y, hγt, zero_smul, add_zero] using hzeroPath t ⟨ht.1, le_rfl⟩

/-- Once the constraint component vanishes, the evolution of `p'` and
that of the corresponding component of `Yh` have the same time derivative.
Matching them at the initial time gives equality on the full slab. -/
theorem finite_constraint_eq_gradient
    {a T η : ℝ} (d : E) (b z p Yh Ybu : ℝ × E → ℝ)
    (hb : ∀ s ∈ Icc a T, ∀ x, DifferentiableAt ℝ b (s, x))
    (hz : ∀ s ∈ Icc a T, ∀ x, DifferentiableAt ℝ z (s, x))
    {B L : ℝ≥0}
    (hB : ∀ s ∈ Icc a T, ∀ x, ‖b (s, x)‖ ≤ B)
    (hL : ∀ s ∈ Icc a T, ∀ x, ‖fderiv ℝ b (s, x) (0, d)‖ ≤ L)
    (htransport : ∀ s ∈ Icc a T, ∀ x,
      fderiv ℝ z (s, x) (1, 0) =
        -η * fderiv ℝ (fun q => b q * z q) (s, x) (0, d))
    (hz0 : ∀ x, z (a, x) = 0)
    (hp : ∀ s ∈ Icc a T, ∀ x, HasDerivAt (fun r => p (r, x))
      (Ybu (s, x) - η * b (s, x) * z (s, x)) s)
    (hYh : ∀ s ∈ Icc a T, ∀ x, HasDerivAt (fun r => Yh (r, x)) (Ybu (s, x)) s)
    (hinit : ∀ x, p (a, x) = Yh (a, x)) :
    ∀ t ∈ Icc a T, ∀ x, p (t, x) = Yh (t, x) := by
  have hvanish := finite_constraint_eq_zero d b z hb hz hB hL htransport hz0
  intro t ht x
  have hp' (s : ℝ) (hs : s ∈ Icc a T) : HasDerivAt (fun r => p (r, x)) (Ybu (s, x)) s := by
    simpa only [hvanish s hs x, mul_zero, sub_zero] using hp s hs x
  exact eq_of_has_deriv_right_eq
    (fun s hs => (hp' s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    (fun s hs => (hYh s (mem_Icc_of_Ico hs) x).hasDerivWithinAt)
    (fun s hs => (hp' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hYh s hs x).continuousAt.continuousWithinAt) (hinit x) t ht

/-- The second transformed equation recovers the full gradient on the slab.
Here `ev` evaluates fields on a torus lift with the sphere coordinate fixed.
The derivative evaluation rules identify the time derivation and `Y 0` with
actual differentiation in time and in the fixed time-angle direction. -/
theorem finite_graph_eq_potential_gradient_of_gradient_eq
    {R : Type*} [CommRing R] [Algebra ℝ R] {a T ε η : ℝ}
    (d : E) (ev : ℝ × E → R →ₐ[ℝ] ℝ)
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (p : Fin 4 → R) (hε : ε ≠ 0)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (ht : Dₜ h = b * u)
    (hgradient :
      let v := u + η • p 0
      let q := fun i => finiteGraphWeight ε i • p i
      ∀ i, Dₜ (q i) + η • (b * Y 0 (q i)) - b * (finiteGraphWeight ε i • Y i v) =
        (finiteGraphWeight ε i • Y i b) * u)
    (hdiff : ∀ (f : R), ∀ s ∈ Icc a T, ∀ x, DifferentiableAt ℝ (fun q => ev q f) (s, x))
    (hevalTime : ∀ (f : R), ∀ s ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (s, x) (1, 0) = ev (s, x) (Dₜ f))
    (hevalAngle : ∀ (f : R), ∀ s ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (s, x) (0, d) = ev (s, x) (Y 0 f))
    {B L : ℝ≥0}
    (hB : ∀ s ∈ Icc a T, ∀ x, ‖ev (s, x) b‖ ≤ B)
    (hL : ∀ s ∈ Icc a T, ∀ x, ‖ev (s, x) (Y 0 b)‖ ≤ L)
    (hz0 : ∀ i x, ev (a, x) (Y 0 (p i) - Y i (p 0)) = 0)
    (hinit : ∀ i x, ev (a, x) (p i) = ev (a, x) (Y i h)) :
    ∀ t ∈ Icc a T, ∀ x i, ev (t, x) (p i) = ev (t, x) (Y i h) := by
  have htime (f : R) (s : ℝ) (hs : s ∈ Icc a T) (x : E) :
      HasDerivAt (fun r => ev (r, x) f) (ev (s, x) (Dₜ f)) s := by
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    have hcomp := (hdiff f s hs x).hasFDerivAt.comp_hasDerivAt s hline
    change HasDerivAt (fun r => ev (r, x) f)
      (fderiv ℝ (fun q => ev q f) (s, x) (1, 0)) s at hcomp
    rwa [hevalTime f s hs x] at hcomp
  intro t htT x i
  let z := Y 0 (p i) - Y i (p 0)
  have hz : Dₜ z = -η • Y 0 (b * z) :=
    finite_graph_constraint_transport_of_gradient_eq Dₜ Y b u p hε htY hY hgradient i
  have hP (e : R →ₐ[ℝ] ℝ) :
      e (Dₜ (p i)) = e (Y i (b * u)) - η * e b * e z := by
    let P := Matrix.of fun j k => e (Y j (p k))
    have heq := (finite_graph_gradient_eq_iff (η := η) (b := e b) (u := e u) hε
      (fun j => e (Dₜ (p j))) (fun j => e (Y j u)) (fun j => e (Y j b)) P i).1
    have he := congrArg e (hgradient i)
    have hproduct : e (Y i (b * u)) = e b * e (Y i u) + e (Y i b) * e u := by
      rw [(Y i).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (e u)]
    rw [hproduct]
    simpa only [P, Matrix.of_apply, z, map_sub] using heq (by
      simpa only [P, Matrix.of_apply, finite_graph_j_mulVec, Derivation.map_smul, map_add,
        map_sub, map_mul, map_smul, smul_eq_mul, mul_assoc] using he)
  refine finite_constraint_eq_gradient (η := η) d (fun q => ev q b) (fun q => ev q z)
    (fun q => ev q (p i)) (fun q => ev q (Y i h)) (fun q => ev q (Y i (b * u)))
    (hdiff b) (hdiff z) hB
    (fun s hs y => (hevalAngle b s hs y) ▸ hL s hs y)
    ?_ (hz0 i) ?_ ?_ (hinit i) t htT x
  · intro s hs y
    have hmul : (fun q => ev q b * ev q z) = (fun q => ev q (b * z)) :=
      funext fun q => (map_mul (ev q) b z).symm
    rw [hmul, hevalTime z s hs y, hevalAngle (b * z) s hs y, hz, map_smul, smul_eq_mul]
  · intro s hs y
    rw [← hP (ev (s, y))]
    exact htime (p i) s hs y
  · intro s hs y
    have hcomm : Dₜ (Y i h) = Y i (b * u) := by
      rw [htY i h, ht]
    simpa only [hcomm] using htime (Y i h) s hs y

end NLW
