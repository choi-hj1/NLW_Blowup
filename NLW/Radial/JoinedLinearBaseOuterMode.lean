module

public import NLW.Radial.JoinedLinearBaseBallMode
public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.ShellModeContinuation
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedHighOrderActualFields
import all NLW.Radial.JoinedLinearDefsKernel
import NLW.Radial.HarmonicCenter
import NLW.Radial.JoinedLinearDefsConjugate
import NLW.Radial.SmallProductRotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The outer operator on one mode

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). On the unit sphere a mode
of the outer interval is `Re (X(x) e^{2 π i m · Θ}) H(y)`. The radial derivative and the torus
derivatives act on `X`, and the angular Laplacian on a solid harmonic of degree `l` is the
multiplication by `- l (l + 1)`. Only the values on the unit sphere enter, because all these fields
are tangential to it. So the outer operator is the ordinary differential operator of the shell mode.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- On the unit sphere and for `x ∈ I` the function `F` is the mode with frequency `m`, angular
function `Q` and radial function `X`. -/
@[expose] def IsJoinedLinearBaseOuterMode (m : ℤ × ℤ) (Q : Space → ℝ) (I : Set ℝ) (X : ℝ → ℂ)
    (F : Outer → ℝ) : Prop :=
  ∀ (Θ : ℝ × ℝ) (y : Space), ‖y‖ = 1 → ∀ x ∈ I, F (x, Θ, y) =
    (X x * joinedLinearBasePhase m Θ).re * Q y

private theorem hasDerivAt_wave {p a : ℂ} {w : ℝ → ℂ} {s : ℝ} (hw : HasDerivAt w a s) :
    HasDerivAt (fun s => (w s * p).re) (a * p).re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hw.mul_const p)

private theorem hasDerivAt_curve (F : Smooth) {γ : ℝ → Outer} {V : Outer} {z : Outer} {t : ℝ}
    (hγ : HasDerivAt γ V t) (hz : γ t = z) :
    HasDerivAt (fun t => (F : Outer → ℝ) (γ t)) (fderiv ℝ (F : Outer → ℝ) z V) t := by
  subst hz
  exact ((joinedSmoothAlgebra_contDiff F).differentiable (by simp) (γ
      t)).hasFDerivAt.comp_hasDerivAt
    t hγ

namespace IsJoinedLinearBaseOuterMode

variable {m : ℤ × ℤ} {Q : Space → ℝ} {I : Set ℝ} {X X' : ℝ → ℂ} {F : Smooth}

/-- The radial derivative of a mode. -/
theorem radial (hF : IsJoinedLinearBaseOuterMode m Q I X F) (hI : IsOpen I)
    (hX : ∀ x ∈ I, HasDerivAt X (X' x) x) :
    IsJoinedLinearBaseOuterMode m Q I X' (joinedSmoothRadial F : Outer → ℝ) := fun Θ y hy x hx => by
  have h₀ : HasDerivAt (fun x : ℝ => ((x, Θ, y) : Outer)) ((1 : ℝ), (0 : Cell)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (Θ, y))
  have h := hasDerivAt_curve F h₀ rfl
  have h₁ := (hasDerivAt_wave (p := joinedLinearBasePhase m Θ) (hX x hx)).mul_const (Q y)
  have h₂ := h.unique (h₁.congr_of_eventuallyEq
    (Filter.Eventually.mono (hI.mem_nhds hx) fun t ht => hF Θ y hy t ht))
  change fderiv ℝ (F : Outer → ℝ) (x, Θ, y) ((1, 0) + 0) = _
  rw [add_zero, h₂]

/-- The torus derivatives of a mode. -/
theorem torus (hF : IsJoinedLinearBaseOuterMode m Q I X F) (S : ℝ) (i : Fin 2) :
    IsJoinedLinearBaseOuterMode m Q I
      (fun x => ((2 * Real.pi * (if i = 0 then (m.1 : ℝ) else m.2) : ℝ) : ℂ) * Complex.I * X x)
      (joinedSmoothLetter S (Sum.inl i) F : Outer → ℝ) := fun Θ y hy x hx => by
  let V : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)
  have h₀ : HasDerivAt (fun t : ℝ => ((x, Θ + t • V, y) : Outer)) (0, V, 0) 0 := by
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add Θ
  have h := hasDerivAt_curve F h₀ (z := (x, Θ, y)) (by rw [zero_smul, add_zero])
  have h₁ := (hasDerivAt_wave (p := X x) (hasDerivAt_joinedLinearBasePhase m Θ V)).mul_const (Q y)
  have h₂ := h.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change (F : Outer → ℝ) (x, Θ + t • V, y) = _
    rw [hF _ y hy x hx, mul_comm (X x)]))
  change fderiv ℝ (F : Outer → ℝ) (x, Θ, y) ((0, V, 0) + 0) = _
  rw [add_zero, h₂]
  have h₃ : (m.1 : ℝ) * V.1 + m.2 * V.2 = if i = 0 then (m.1 : ℝ) else m.2 := by
    by_cases hi : i = 0 <;> simp [V, hi]
  rw [h₃]
  congr 2
  ring

/-- The scaled rotations of a mode. -/
theorem rotation (hF : IsJoinedLinearBaseOuterMode m Q I X F) (hQ : ContDiff ℝ ∞ Q) (S : ℝ)
    (i : Fin 3) : IsJoinedLinearBaseOuterMode m
      (fun y => S⁻¹ * fderiv ℝ Q y (joinedRotation i y)) I X
      (joinedSmoothLetter S (Sum.inr i) F : Outer → ℝ) := fun Θ y hy x hx => by
  have hflow : HasDerivAt (fun s => smallFlow i s y) (joinedRotation i y) 0 := by
    refine (hasDerivAt_smallFlow i 0 y).congr_deriv ?_
    simp
  have hzero : smallFlow i 0 y = y := by
    rw [smallFlow_apply]
    simp
  have hnorm (s : ℝ) : ‖smallFlow i s y‖ = 1 := (norm_flow i s y).trans hy
  have h₀ : HasDerivAt (fun s : ℝ => ((x, Θ, smallFlow i s y) : Outer)) (0, 0, joinedRotation i y)
      0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hflow)
  have h := hasDerivAt_curve F h₀ (z := (x, Θ, y)) (by rw [hzero])
  have hd := ((hQ.differentiable (by simp)) (smallFlow i 0 y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hflow
  rw [hzero] at hd
  have h₂ := h.unique ((hd.const_mul ((X x * joinedLinearBasePhase m Θ).re)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => hF Θ _ (hnorm s) x hx))
  change fderiv ℝ (F : Outer → ℝ) (x, Θ, y) (0 + joinedOuterRotation S i (x, Θ, y)) = _
  have h₃ : (0 : Outer) + joinedOuterRotation S i (x, Θ, y) = S⁻¹ • ((0, 0, joinedRotation i y) :
      Outer) := by
    rw [zero_add, joinedOuterRotation_apply]
    refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)
  rw [h₃, map_smul, h₂, smul_eq_mul]
  ring

end IsJoinedLinearBaseOuterMode

private theorem ballLetter_snd {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) {g : Ball}
    (hg : ∀ y : Cell, (g : Cell → ℝ) y = G y.2) (i : Fin 3) (y : Cell) :
    (joinedBallLetter 1 (Sum.inr i) g : Cell → ℝ) y = fderiv ℝ G y.2 (joinedRotation i y.2) := by
  have h₁ : (g : Cell → ℝ) = G ∘ Prod.snd := funext hg
  have h₂ : HasFDerivAt (g : Cell → ℝ) ((fderiv ℝ G y.2).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)) y := by
    rw [h₁]
    exact ((hG.differentiable (by simp)) y.2).hasFDerivAt.comp y hasFDerivAt_snd
  change fderiv ℝ (g : Cell → ℝ) y (0 + joinedBallRotation 1 i y) = _
  rw [h₂.fderiv, zero_add, joinedBallRotation_apply, inv_one, one_smul]
  rfl

/-- The sum of the squares of the rotations on a solid harmonic of degree `l` is the multiplication
by `-l (l + 1)`. -/
theorem IsSolidHarmonic.sum_rotation_sq {l : ℕ} {H : Space → ℝ} (hH : IsSolidHarmonic l H)
    (y : Space) : ∑ i, fderiv ℝ (fun x => fderiv ℝ H x (joinedRotation i x)) y (joinedRotation i y)
        =
      -((l : ℝ) * (l + 1)) * H y := by
  let f : Ball := ⟨fun y => H y.2, mem_joinedSmoothAlgebra (hH.contDiff.comp contDiff_snd)⟩
  have hR (i : Fin 3) : ContDiff ℝ ∞ fun x => fderiv ℝ H x (joinedRotation i x) :=
    (hH.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply (joinedRotation i).contDiff
  have h₁ (i : Fin 3) (y : Cell) := ballLetter_snd hH.contDiff (g := f) (fun _ => rfl) i y
  have h₂ (i : Fin 3) (y : Cell) := ballLetter_snd (hR i) (h₁ i) i y
  have hE (c : ℝ) (g : Ball) (hg : ∀ y : Cell, (g : Cell → ℝ) y = c * H y.2) (y : Cell) :
      (ballEulerField g : Cell → ℝ) y = c * l * H y.2 := by
    have h₃ := congrFun (ballSlice_eulerField g y.1) y.2
    have h₄ : ballSlice g y.1 = fun x => c * H x := funext fun x => hg (y.1, x)
    change ballSlice (ballEulerField g) y.1 y.2 = _
    rw [h₃, h₄, fderiv_const_mul ((hH.contDiff.differentiable (by simp)) y.2), smul_apply,
      fderiv_apply_self_of_homogeneous ((hH.contDiff.differentiable (by simp)) y.2)
        fun r x _ => hH.homogeneous r x, smul_eq_mul, mul_assoc]
  have hΔ : (ballFlatLaplacian f : Cell → ℝ) (0, y) = 0 :=
    (IsJoinedLinearBaseBallMode.slice_laplacian f 0 y).trans (hH.laplacian_eq_zero y)
  have h := congrArg (fun g : Ball => (g : Cell → ℝ) (0, y))
    (sum_joinedBallLetter_rotation_sq one_ne_zero f)
  change (1 : ℝ) ^ 2 * ((∑ i, joinedBallLetter 1 (Sum.inr i) (joinedBallLetter 1 (Sum.inr i) f) :
      Ball) :
    Cell → ℝ) (0, y) = _ * (ballFlatLaplacian f : Cell → ℝ) (0, y) -
      (ballEulerField (ballEulerField f) : Cell → ℝ) (0, y) - (ballEulerField f : Cell → ℝ) (0, y)
          at h
  rw [hΔ, hE (1 * l) _ (hE 1 f fun _ => (one_mul _).symm), hE 1 f fun _ => (one_mul _).symm,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h
  simp only [h₂] at h
  linear_combination h

section Operator

variable (q : JoinedParams) {m : ℤ × ℤ} {H : Space → ℝ} {l : ℕ} {I : Set ℝ} {X J g : ℝ → ℂ}
  {F : Smooth}

/-- The drift of the shell equation of a mode. -/
@[expose] noncomputable def JoinedParams.modeDrift (m : ℤ × ℤ) : ℂ :=
  shellFourierDrift q.ε (joinedLinearBaseFrequency m q.ε q.Ω) (Real.sqrt (1 + 2 * q.α))
    (radialConjugationB q.α)

/-- The potential of the shell equation of a mode. -/
@[expose] noncomputable def JoinedParams.modePotential (l : ℕ) : ℝ → ℂ :=
  shellFourierPotential l q.S (joinedOuterB q.ε q.ℓ q.α) (joinedOuterQ q.ε q.ℓ q.α q.v)

private theorem re_shell (a b c : ℝ) (z₀ z₁ z₂ g p : ℂ)
    (h : z₂ = g - (Complex.I * ((a : ℝ) : ℂ) - ((b : ℝ) : ℂ)) * z₁ + ((c : ℝ) : ℂ) * z₀) :
    (z₂ * p).re + (Complex.I * ((a : ℝ) : ℂ) * z₁ * p).re - b * (z₁ * p).re - c * (z₀ * p).re =
      (g * p).re := by
  have h₁ : g * p = z₂ * p + Complex.I * ((a : ℝ) : ℂ) * z₁ * p - ((b : ℝ) : ℂ) * (z₁ * p) -
      ((c : ℝ) : ℂ) * (z₀ * p) := by
    rw [h]
    ring
  rw [h₁, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

/-- Proposition 5.3, step 1 of the proof (the inverse of the radial operator): a solution of the
shell equation is a mode of `L_x F = g` on the unit sphere. -/
theorem IsJoinedLinearBaseOuterMode.operator (hF : IsJoinedLinearBaseOuterMode m H I X F)
    (hH : IsSolidHarmonic l H) (hI : IsOpen I) (P₁ : Smooth) (τ : ℝ)
    (hP : ∀ x ∈ I, joinedOuterP q.ε q.ℓ q.α q.v x ≠ 0)
    (hX : ∀ x ∈ I, HasDerivAt X (J x / (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ)) x)
    (hJ : ∀ x ∈ I, HasDerivAt J (g x - q.modeDrift m * (J x / (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ))
        +
      q.modePotential l x * X x) x) :
    IsJoinedLinearBaseOuterMode m H I g ((q.calculus P₁ τ).L F : Outer → ℝ) := by
  let P := joinedOuterP q.ε q.ℓ q.α q.v
  let X₁ : ℝ → ℂ := fun x => J x / (P x : ℂ)
  have h₁ : IsJoinedLinearBaseOuterMode m H I X₁ (joinedSmoothRadial F : Outer → ℝ) := hF.radial hI
      hX
  have h₂ : IsJoinedLinearBaseOuterMode m H I J
      ((joinedSmoothRadialFunction P q.contDiff_outerP * joinedSmoothRadial F : Smooth) : Outer →
          ℝ) :=
    fun Θ y hy x hx => by
      change P x * (joinedSmoothRadial F : Outer → ℝ) (x, Θ, y) = _
      rw [h₁ Θ y hy x hx, ← mul_assoc, ← Complex.re_ofReal_mul]
      congr 2
      have := Complex.ofReal_ne_zero.2 (hP x hx)
      change (P x : ℂ) * (J x / (P x : ℂ) * _) = _
      rw [← mul_assoc, mul_div_cancel₀ _ this]
  have h₃ := h₂.radial hI hJ
  intro Θ y hy x hx
  set p := joinedLinearBasePhase m Θ with hp
  have h₄ : ((q.calculus P₁ τ).D₀ (joinedSmoothRadial F) : Outer → ℝ) (x, Θ, y) =
      q.ε * joinedLinearBaseFrequency m q.ε q.Ω * (Complex.I * X₁ x * p).re * H y := by
    have h := congrArg (fun G : Smooth => (G : Outer → ℝ) (x, Θ, y))
      (LinearMap.congr_fun (q.calculus_frame P₁ τ (some none)) (joinedSmoothRadial F))
    refine Eq.trans h ?_
    change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) (joinedSmoothRadial F) : Outer → ℝ) (x, Θ,
        y) +
      q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) (joinedSmoothRadial F) : Outer → ℝ) (x, Θ, y) = _
    rw [h₁.torus q.S 0 Θ y hy x hx, h₁.torus q.S 1 Θ y hy x hx]
    have h₆ (r : ℝ) : ((r : ℂ) * Complex.I * X₁ x * p).re = r * (Complex.I * X₁ x * p).re := by
      rw [mul_assoc (r : ℂ), mul_assoc (r : ℂ), Complex.re_ofReal_mul]
    rw [h₆, h₆, ite_eq_left rfl, ite_eq_right one_ne_zero, joinedLinearBaseFrequency]
    have := q.eps_pos.ne'
    field_simp
  have h₅ : ((q.calculus P₁ τ).lap F : Outer → ℝ) (x, Θ, y) =
      (X x * p).re * (-((l : ℝ) * (l + 1)) / q.S ^ 2 * H y) := by
    have hd (i : Fin 3) : ContDiff ℝ ∞ fun y => fderiv ℝ H y (joinedRotation i y) :=
      (hH.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply (joinedRotation i).contDiff
    have h (i : Fin 3) := ((hF.rotation hH.contDiff q.S i).rotation (contDiff_const.mul (hd i))
      q.S i) Θ y hy x hx
    have h₆ : (q.calculus P₁ τ).lap F = ∑ i : Fin 3, joinedSmoothLetter q.S (Sum.inr i)
        (joinedSmoothLetter q.S (Sum.inr i) F) := by
      rw [JoinedOuterCalculus.lap_apply]
      simp [JoinedParams.calculus, joinedSmoothCalculus]
    rw [h₆, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    simp only [h]
    have h₇ (i : Fin 3) : fderiv ℝ (fun y => q.S⁻¹ * fderiv ℝ H y (joinedRotation i y)) y
        (joinedRotation i y) = q.S⁻¹ * fderiv ℝ (fun y => fderiv ℝ H y (joinedRotation i y)) y
          (joinedRotation i y) := by
      rw [fderiv_const_mul ((hd i).differentiable (by simp) y), smul_apply, smul_eq_mul]
    simp only [h₇, ← Finset.mul_sum, hH.sum_rotation_sq, ← hp]
    have := q.S_pos.ne'
    field_simp
  change (joinedSmoothRadial (joinedSmoothRadialFunction P q.contDiff_outerP * joinedSmoothRadial
      F) :
      Outer → ℝ) (x, Θ, y) + Real.sqrt (1 + 2 * q.α) *
        ((q.calculus P₁ τ).D₀ (joinedSmoothRadial F) : Outer → ℝ) (x, Θ, y) -
      q.ε * radialConjugationB q.α * (joinedSmoothRadial F : Outer → ℝ) (x, Θ, y) +
    1 / 4 * (joinedOuterB q.ε q.ℓ q.α x * ((q.calculus P₁ τ).lap F : Outer → ℝ) (x, Θ, y)) -
      joinedOuterQ q.ε q.ℓ q.α q.v x * (F : Outer → ℝ) (x, Θ, y) = _
  rw [h₃ Θ y hy x hx, h₄, h₅, h₁ Θ y hy x hx, hF Θ y hy x hx, ← hp]
  have h := re_shell (Real.sqrt (1 + 2 * q.α) * (q.ε * joinedLinearBaseFrequency m q.ε q.Ω))
    (q.ε * radialConjugationB q.α) (joinedOuterB q.ε q.ℓ q.α x * (l : ℝ) * ((l : ℝ) + 1) /
      (4 * q.S ^ 2) + joinedOuterQ q.ε q.ℓ q.α q.v x) (X x) (X₁ x)
        (g x - q.modeDrift m * X₁ x + q.modePotential l x * X x) (g x) p rfl
  have h₆ (r : ℝ) : (Complex.I * ((r : ℝ) : ℂ) * X₁ x * p).re = r * (Complex.I * X₁ x * p).re := by
    rw [mul_comm Complex.I, mul_assoc (r : ℂ), mul_assoc (r : ℂ), Complex.re_ofReal_mul]
  rw [h₆] at h
  rw [← h]
  ring

end Operator

end NLW
