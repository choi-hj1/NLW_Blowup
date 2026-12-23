module

public import NLW.Acoustic.PhaseOperator
public import NLW.Physical.Transfer
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Transfer from a negative-time wave to forward Cauchy data -/

public section

open Filter Function Metric Set
open scoped ContDiff

namespace NLW

/-- Translating time by a constant translates the value of the Cartesian wave operator
by the same amount. The spatial function on each slice is identical. -/
theorem wave_operator_time_translate (f : ℝ → Space → ℝ) (T t : ℝ) (x : Space) :
    waveOperator (fun s => f (s - T)) t x = waveOperator f (t - T) x := by
  have hderiv : deriv (fun s => f (s - T) x) = fun s => deriv (f · x) (s - T) :=
    funext fun s => deriv_comp_sub_const (f · x) T s
  unfold waveOperator
  change deriv (deriv (fun s => f (s - T) x)) t -
      Laplacian.laplacian (f (t - T)) x =
    deriv (deriv (f · x)) (t - T) - Laplacian.laplacian (f (t - T)) x
  rw [hderiv, deriv_comp_sub_const]

/-- A smooth negative-time wave on a cone of radius factor greater than one,
with the oscillatory axis profile, yields compactly supported smooth Cauchy data
matching its traces at time `-exp (-(s₀ + 1))` on the closed cone base.
The forward solution has positive lifespan at most `exp (-(s₀ + 1))`, has no
longer smooth extension, and has unbounded spatial supremum limsup. -/
theorem exists_forward_blowup_of_negative_time_axis_profile
    {p : ℕ} (hp : 1 ≤ p) {s₀ R : ℝ} (hR : 1 < R) {f : ℝ → Space → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) {y : ℝ × Space |
      -Real.exp (-s₀) < y.1 ∧ y.1 < 0 ∧ ‖y.2‖ < -y.1 * R})
    (hfPDE : ∀ t x, -Real.exp (-s₀) < t → t < 0 → ‖x‖ < -t * R →
      waveOperator f t x + f t x ^ p = 0)
    {δ h α c τ Cs C : ℝ} {P m error s : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hm : ∀ᶠ a in atTop, c * Real.exp a ≤ m a)
    (hC : 0 ≤ C)
    (herror : ∀ᶠ a in atTop, |error a| ≤
      C * ((h * Real.exp (-δ * a)) ^ 2 +
        (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a)))
    (hs : ∀ᶠ a in atTop, a - Cs ≤ s a)
    (hrealized : ∀ᶠ a in atTop, f (-Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)) :
    let T := Real.exp (-(s₀ + 1))
    ∃ (u₀ u₁ : Space → ℝ) (S : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      EqOn u₀ (f (-T)) (closedBall 0 T) ∧
      EqOn u₁ (fun x => deriv (f · x) (-T)) (closedBall 0 T) ∧
      0 < S ∧ S ≤ T ∧ IsForwardSolution p u₀ u₁ S u ∧
      (¬ ∃ (A : ℝ) (v : ℝ → Space → ℝ),
        S < A ∧ IsForwardSolution p u₀ u₁ A v ∧
        ∀ t ∈ Ico 0 S, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 S, S - ε < t ∧ ∃ x, M < |u t x|) := by
  dsimp only
  let T := Real.exp (-(s₀ + 1))
  let V : Set (ℝ × Space) := {y | -Real.exp (-s₀) < y.1 ∧ y.1 < 0 ∧ ‖y.2‖ < -y.1 * R}
  let shift : ℝ × Space → ℝ × Space := fun y => (y.1 - T, y.2)
  let g : ℝ → Space → ℝ := fun t => f (t - T)
  have hT : 0 < T := Real.exp_pos _
  have hTlt : T < Real.exp (-s₀) := Real.exp_lt_exp.mpr (by linarith)
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm (continuous_fst.neg.mul continuous_const)))
  have hshift : ContDiff ℝ ∞ shift :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hU : IsOpen (shift ⁻¹' V) := hshift.continuous.isOpen_preimage V hV
  have hcone : {y : ℝ × Space | y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} ⊆ shift ⁻¹' V := by
    rintro ⟨t, x⟩ ⟨⟨ht₀, htT⟩, hx⟩
    change -Real.exp (-s₀) < t - T ∧ t - T < 0 ∧ ‖x‖ < -(t - T) * R
    have hmargin : T - t < (T - t) * R := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hR (sub_pos.mpr htT)
    exact ⟨by linarith only [hTlt, ht₀], sub_neg.mpr htT,
      by simpa only [neg_sub] using hx.trans_lt hmargin⟩
  have hg : ContDiffOn ℝ ∞ (uncurry g) (shift ⁻¹' V) :=
    hf.comp hshift.contDiffOn (fun _ hy => hy)
  have hgPDE : ∀ t ∈ Ioo 0 T, ∀ x, ‖x‖ < T - t →
      deriv (fun r => deriv (g · x) r) t - Laplacian.laplacian (g t) x + g t x ^ p = 0 := by
    intro t ht x hx
    have hmem := hcone (show (t, x) ∈ {y : ℝ × Space |
        y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} from ⟨⟨ht.1.le, ht.2⟩, hx.le⟩)
    change -Real.exp (-s₀) < t - T ∧ t - T < 0 ∧ ‖x‖ < -(t - T) * R at hmem
    change waveOperator (fun r => f (r - T)) t x + f (t - T) x ^ p = 0
    rw [wave_operator_time_translate]
    exact hfPDE (t - T) x hmem.1 hmem.2.1 hmem.2.2
  have hgrealized : ∀ᶠ a in atTop, g (T - Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a) := by
    refine hrealized.mono fun a ha => ?_
    have htime : T - Real.exp (-s a) - T = -Real.exp (-s a) := by ring
    simpa only [g, htime] using ha
  have htrace (x : Space) : deriv (g · x) 0 = deriv (f · x) (-T) := by
    simpa only [g, zero_sub] using deriv_comp_sub_const (f · x) T 0
  simpa only [g, zero_sub, htrace] using
    exists_forward_blowup_of_local_axis_profile hp hT hU hcone hg hgPDE
      hδ hh hα hc hτ hperiod hP hm hC herror hs hgrealized

end NLW

end
