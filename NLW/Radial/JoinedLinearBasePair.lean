module

public import NLW.Radial.JoinedLinearBaseTransition
import NLW.Radial.MatchedBallPair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Regular solutions of one mode on the ball and on the outer interval

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). For a source of one mode,
given on the ball and on the outer interval with the change of representation between them, for
every value at the center there is a regular solution on the ball. It continues by the ordinary
equation to an open interval which contains `[x_-, x_c]`, and near the interface the two radial
functions represent the same field. The boundary condition at `x_-` is not imposed here.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- A smooth function on a closed interval agrees on a smaller interval with a smooth function on
the line. -/
theorem exists_joinedLinearBase_extension {a a' b b' : ℝ} (ha : a < a') (hb : b' < b) {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc a b)) :
    ∃ X : ℝ → ℂ, ContDiff ℝ ∞ X ∧ ∀ x ∈ Icc a' b', X x = F x := by
  have hda : 0 < a' - a := sub_pos.2 ha
  have hdb : 0 < b - b' := sub_pos.2 hb
  let θ : ℝ → ℝ := fun x => Real.smoothTransition (2 * (x - a) / (a' - a) - 1) *
    Real.smoothTransition (2 * (b - x) / (b - b') - 1)
  have hθ : ContDiff ℝ ∞ θ :=
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul (contDiff_id.sub
      contDiff_const)).div_const _).sub contDiff_const)).mul (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _).sub contDiff_const))
  have hzero (x : ℝ) (hx : x ≤ (a + a') / 2 ∨ (b + b') / 2 ≤ x) : θ x = 0 := by
    rcases hx with hx | hx
    · have h : 2 * (x - a) / (a' - a) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hda]
        linarith
      simp only [θ, Real.smoothTransition.zero_of_nonpos h, zero_mul]
    · have h : 2 * (b - x) / (b - b') - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hdb]
        linarith
      simp only [θ, Real.smoothTransition.zero_of_nonpos h, mul_zero]
  refine ⟨fun x => (θ x : ℂ) * F x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : a < x ∧ x < b
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hθ.contDiffAt).mul
        ((hF x ⟨hx.1.le, hx.2.le⟩).contDiffAt (Icc_mem_nhds hx.1 hx.2))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h : ∀ᶠ y in 𝓝 x, y ≤ (a + a') / 2 ∨ (b + b') / 2 ≤ y := by
        rcases not_and_or.1 hx with h | h
        · exact (gt_mem_nhds (show x < (a + a') / 2 by linarith [not_lt.1 h])).mono
            fun y hy => Or.inl (le_of_lt hy)
        · exact (lt_mem_nhds (show (b + b') / 2 < x by linarith [not_lt.1 h])).mono
            fun y hy => Or.inr (le_of_lt hy)
      filter_upwards [h] with y hy
      rw [hzero y hy, Complex.ofReal_zero, zero_mul]
  · have h₁ : 1 ≤ 2 * (x - a) / (a' - a) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hda]
      linarith [hx.1]
    have h₂ : 1 ≤ 2 * (b - x) / (b - b') - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hdb]
      linarith [hx.2]
    simp only [θ, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂,
      mul_one, Complex.ofReal_one, one_mul]

namespace JoinedParams

variable (q : JoinedParams)

/-- The open interval on which the shell equation of a mode is solved. It contains
`[x_-, x_c]`. -/
@[expose] noncomputable def shellInterval : Set ℝ := Ioo (q.left - 1 / 2) ((8 / 5 * q.K - 1) / q.ε)

theorem isOpen_shellInterval : IsOpen q.shellInterval := isOpen_Ioo

theorem mem_shellInterval {x : ℝ} : x ∈ q.shellInterval ↔ q.left - 1 / 2 < x ∧
    1 + q.ε * x < 8 / 5 * q.K := by
  rw [shellInterval, mem_Ioo, lt_div_iff₀ q.eps_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

theorem Icc_subset_shellInterval : Icc q.left q.right ⊆ q.shellInterval := fun x hx => by
  refine q.mem_shellInterval.2 ⟨by linarith [hx.1], ?_⟩
  have h₁ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
  have h₂ := mul_le_mul_of_nonneg_left hx.2 q.eps_pos.le
  linarith [q.K_pos]

/-- The regular solutions of the equation of one mode with the radial sources `β` on the ball and
`g` on the outer interval. -/
structure IsModePair (m : ℤ × ℤ) (l : ℕ) (β g w X : ℝ → ℂ) : Prop where
  smooth_ball : ContDiff ℝ ∞ w
  even_ball : Function.Even w
  ball : IsJoinedLinearBaseBallSolution l q.α (joinedLinearBaseFrequency m q.ε q.Ω) q.v
    q.modeRadius β w
  smooth_shell : ContDiff ℝ ∞ X
  shell : q.IsShellSolution m l q.shellInterval g X
  transition : ∀ x, 4 / 5 * q.K < 1 + q.ε * x → 1 + q.ε * x < 8 / 5 * q.K →
    X x = q.modeTransition m l q.amplitude w x

variable {q} {m : ℤ × ℤ} {l : ℕ} {β β' g g' w w' X X' : ℝ → ℂ}

/-- Superposition of regular solutions. -/
theorem IsModePair.add_mul (h : q.IsModePair m l β g w X) (h' : q.IsModePair m l β' g' w' X') (a :
    ℂ) :
    q.IsModePair m l (fun s => β s + a * β' s) (fun x => g x + a * g' x)
      (fun s => w s + a * w' s) (fun x => X x + a * X' x) where
  smooth_ball := h.smooth_ball.add (contDiff_const.mul h'.smooth_ball)
  even_ball s := by
    change w (-s) + a * w' (-s) = _
    rw [h.even_ball s, h'.even_ball s]
  ball := h.ball.add_mul h'.ball h.smooth_ball h'.smooth_ball a
  smooth_shell := h.smooth_shell.add (contDiff_const.mul h'.smooth_shell)
  shell x hx := by
    have hd {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) : Differentiable ℝ u ∧ ContDiff ℝ ∞ (deriv u) :=
      contDiff_infty_iff_deriv.1 hu
    have hJ {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
        Differentiable ℝ fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv u x :=
      ((Complex.ofRealCLM.contDiff.comp q.contDiff_outerP).mul (hd hu).2).differentiable (by simp)
    have h₁ : deriv (fun x => X x + a * X' x) = fun x => deriv X x + a * deriv X' x :=
      funext fun x => ((((hd h.smooth_shell).1 x).hasDerivAt).add
        (((hd h'.smooth_shell).1 x).hasDerivAt.const_mul a)).deriv
    have h₂ : (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv (fun x => X x + a * X' x) x) =
        fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x +
          a * ((joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X' x) := by
      rw [h₁]
      funext x
      ring
    rw [h₂]
    refine (((hJ h.smooth_shell x).hasDerivAt).add
      ((hJ h'.smooth_shell x).hasDerivAt.const_mul a)).deriv.trans ?_
    rw [h₁, h.shell x hx, h'.shell x hx]
    ring
  transition x h₁ h₂ := by
    rw [modeTransition_add_mul, ← h.transition x h₁ h₂, ← h'.transition x h₁ h₂]

private theorem isComplexShellMode_of_shell {I : Set ℝ} (hX : ContDiff ℝ ∞ X)
    (h : q.IsShellSolution m l I g X) {a b : ℝ} (hI : Icc a b ⊆ I) :
    IsComplexShellMode a b (joinedOuterP q.ε q.ℓ q.α q.v) (q.modeDrift m) (q.modePotential l) g X
      (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) := by
  have hd := contDiff_infty_iff_deriv.1 hX
  have hP (x : ℝ) : (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (outerP_pos x).ne'
  have hJ := ((Complex.ofRealCLM.contDiff.comp q.contDiff_outerP).mul hd.2).differentiable
    (by simp)
  constructor <;> intro x hx
  · rw [mul_div_cancel_left₀ _ (hP x)]
    exact (hd.1 x).hasDerivAt.hasDerivWithinAt
  · rw [mul_div_cancel_left₀ _ (hP x), ← h x (hI hx)]
    exact (hJ x).hasDerivAt.hasDerivWithinAt

theorem contDiff_modePotential (l : ℕ) : ContDiff ℝ ∞ (q.modePotential l) :=
  Complex.ofRealCLM.contDiff.comp ((((q.contDiff_outerB.mul contDiff_const).mul
    contDiff_const).div_const _).add q.contDiff_outerQ)

/-- Proposition 5.3, step 1 of the proof (the inverse of the radial operator): regular solutions of
the equation of one mode with every value at the center, for sources related by the change of
representation. -/
theorem exists_isModePair {H : Space → ℝ} (hH : IsSolidHarmonic l H) {y : Space} (hy : ‖y‖ = 1)
    (hHy : H y ≠ 0) (hβ : ContDiff ℝ ∞ β) (heven : Function.Even β) (hg : ContDiff ℝ ∞ g)
    (hβg : ∀ x ∈ q.clampInterval, g x = q.modeTransition m l q.sourceFactor β x) (a : ℂ) :
    ∃ w X : ℝ → ℂ, q.IsModePair m l β g w X ∧ w 0 = a := by
  have hK := q.K_pos
  have hK₁ := q.one_le_K
  have hε := q.eps_pos
  obtain ⟨w, hw, he, hw₀, hball⟩ := exists_joinedLinearBaseBallSolution q.isBallProfile
    (fun s => (q.coefficient_bounds s).2.1.ne') l (joinedLinearBaseFrequency m q.ε q.Ω)
    q.modeRadius_pos hβ heven a
  let X₀ := q.modeTransition m l q.amplitude w
  have hX₀ : ContDiff ℝ ∞ X₀ := contDiff_modeTransition q.contDiff_amplitude hw
  have hshell₀ : q.IsShellSolution m l q.clampInterval g X₀ := fun x hx => by
    rw [hβg x hx]
    exact isShellSolution_modeTransition hH hy hHy hw he hball x hx
  let P := joinedOuterP q.ε q.ℓ q.α q.v
  let b := (33 / 20 * q.K - 1) / q.ε
  have hb : 1 + q.ε * b = 33 / 20 * q.K := by
    rw [mul_div_cancel₀ _ hε.ne']
    ring
  have hbc : b ∈ q.clampInterval := q.mem_clampInterval.2 (by rw [hb]; constructor <;> linarith)
  have hleft : 1 + q.ε * q.left = 1 - 3 * q.K := by
    rw [left, mul_div_cancel₀ _ hε.ne']
    ring
  have hcmp {x x' : ℝ} (h : 1 + q.ε * x ≤ 1 + q.ε * x') : x ≤ x' :=
    le_of_mul_le_mul_left (by linarith) hε
  have hcmp' {x x' : ℝ} (h : 1 + q.ε * x < 1 + q.ε * x') : x < x' :=
    lt_of_mul_lt_mul_left (by linarith) hε.le
  have hlb : q.left < b := hcmp' (by rw [hleft, hb]; linarith)
  have hP : ContDiff ℝ ∞ P := q.contDiff_outerP
  have hP₀ (x : ℝ) : P x ≠ 0 := (outerP_pos x).ne'
  have hV := contDiff_modePotential (q := q) l
  obtain ⟨F, J, hFJ, hFb, hJb⟩ := exists_complexShellMode (xMinus := q.left - 1) (xc := b)
    (by linarith) (P := P) (D := q.modeDrift m) (V := q.modePotential l) (g := g)
    hP.continuous.continuousOn (fun x _ => hP₀ x) hV.continuous.continuousOn
    hg.continuous.continuousOn (X₀ b) ((P b : ℂ) * deriv X₀ b)
  obtain ⟨hFs, -⟩ := hFJ.contDiffOn (by linarith) hP.contDiffOn (fun x _ => hP₀ x) hV.contDiffOn
    hg.contDiffOn
  -- near the interface the continuation is the representation of the solution on the ball
  have hFX (x : ℝ) (hx : 4 / 5 * q.K < 1 + q.ε * x) (hxb : x ≤ b) : F x = X₀ x := by
    have hsub : Icc x b ⊆ q.clampInterval := fun t ht => by
      have h₁ := mul_le_mul_of_nonneg_left ht.1 hε.le
      have h₂ := mul_le_mul_of_nonneg_left ht.2 hε.le
      exact q.mem_clampInterval.2 ⟨by linarith, by linarith⟩
    have hsub' : Icc x b ⊆ Icc (q.left - 1) b := Icc_subset_Icc_left (by
      have h₁ : q.left ≤ x := hcmp (by rw [hleft]; linarith)
      linarith)
    have h₁ : IsComplexShellMode x b P (q.modeDrift m) (q.modePotential l) g F J :=
      ⟨fun t ht => (hFJ.hasDerivWithinAt_position t (hsub' ht)).mono hsub',
        fun t ht => (hFJ.hasDerivWithinAt_flux t (hsub' ht)).mono hsub'⟩
    exact (h₁.eqOn hxb (isComplexShellMode_of_shell hX₀ hshell₀ hsub) hP.continuous.continuousOn
      (fun x _ => hP₀ x) hV.continuous.continuousOn hFb hJb).1 ⟨le_rfl, hxb⟩
  let b' := (8 / 5 * q.K - 1) / q.ε
  have hb' : 1 + q.ε * b' = 8 / 5 * q.K := by
    rw [mul_div_cancel₀ _ hε.ne']
    ring
  have hb'b : b' < b := hcmp' (by rw [hb, hb']; linarith)
  obtain ⟨X, hX, hXF⟩ := exists_joinedLinearBase_extension (a := q.left - 1) (a' := q.left - 1 / 2)
    (b := b) (b' := b') (by linarith) hb'b hFs
  refine ⟨w, X, ⟨hw, he, hball, hX, fun x hx => ?_, fun x h₁ h₂ => ?_⟩, hw₀⟩
  · have hx' : x ∈ Ioo (q.left - 1 / 2) b' := hx
    have hnear : ∀ t ∈ Ioo (q.left - 1 / 2) b', HasDerivAt X (J t / (P t : ℂ)) t := fun t ht => by
      have h₁ := (hFJ.hasDerivWithinAt_position t ⟨by linarith [ht.1], by linarith
          [ht.2]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hXF s ⟨hs.1.le, hs.2.le⟩
    have h₂ : (fun x => (P x : ℂ) * deriv X x) =ᶠ[𝓝 x] J := by
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with t ht
      rw [(hnear t ht).deriv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hP₀ t))]
    have h₃ := (hFJ.hasDerivWithinAt_flux x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hx'.1]) (by linarith [hx'.2]))
    rw [h₂.deriv_eq, h₃.deriv, (hnear x hx').deriv, hXF x ⟨hx'.1.le, hx'.2.le⟩]
  · have h₃ : q.left - 1 / 2 ≤ x := by
      have h₄ : q.left ≤ x := hcmp (by rw [hleft]; linarith)
      linarith
    have h₄ : x < b' := hcmp' (by rwa [hb'])
    rw [hXF x ⟨h₃, h₄.le⟩, hFX x h₁ (by linarith)]

end JoinedParams

end NLW
