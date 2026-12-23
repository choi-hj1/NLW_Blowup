module

public import NLW.Acoustic.GraphBasicPhysicalCoercivity
public import NLW.Acoustic.GraphCarrierTimeLineInverse
import all NLW.Scalar.AdjointWeightedPairing
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Backward weights and transposition on the graph carrier

The backward time weight uses the opposite sign to the forward weight. The
oscillator term of the extended Cartesian operator is not a bounded lower
order error on the time line, even outside the spatial cutoff.

## Obstruction to an unscaled uniform inverse on all space

On the exterior the drift and remainder vanish and the spatial matrix is the
identity. Write `θ' = 1/H`, `P' = g`, `g' = -P^p` (the last two derivatives
are in the fast phase). For a fixed smooth time cutoff `α`, put
`b = (2 α' + (2 c + δ) α)/(p-1)` and use the adjoint test
`w = χ(x) (α(t) g(θ(t)) + H(t) b(t) P(θ(t)))`, where `χ` is a fixed exterior
spatial bump. The cutoff cancellation below makes its residual a sum of a
fixed smooth amplitude times `g(θ)` and an `O(h)` term on the fixed support.
This includes the spatial Laplacian term. The fast-velocity primitive identity
writes the first term as a time derivative of an `O(h)` function plus another
`O(h)` function, so the residual is `O(h)` in unscaled `H⁻¹`. The averaging
identity gives a positive lower bound for the test's `L²` norm on any interval
where `α = 1`, since the oscillator has positive energy. A fixed exponential
weight does not change these orders on that support.

A uniform `L² → H¹` right inverse would imply a test estimate from `H⁻¹`
residual to `L²` test: take the test itself as source, test the weak equation,
and apply the `H¹` bound and dual pairing. Thus the exterior tests obstruct
such an inverse, not just the naive bounded-potential proof. The module proves
the time identities and averaging bound in this argument; it does not package
the entire spacetime counterexample as a Lean theorem. The causal `L²`
transposition lemma is independent of that obstruction and requires its own
localized adjoint estimate.
-/

public section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "ST" => ℝ × Space

/-- Reflect the weighted Grönwall estimate about time zero to treat zero terminal data. The energy
differential inequality is an input to this scalar time-integration step. -/
theorem sq_sub_mul_integral_exp_backward_weight_le
    {E E' g : ℝ → ℝ} {a T κ μ : ℝ} (hκμ : κ < μ) (haT : a ≤ T)
    (hE : ∀ t, HasDerivAt E (E' t) t) (hg : Continuous g)
    (hT : E T = 0) (hnn : ∀ t, 0 ≤ E t)
    (hineq : ∀ t ∈ Ioo a T, -E' t ≤ 2 * κ * E t + 2 * Real.sqrt (E t) * g t) :
    (μ - κ) ^ 2 * ∫ t in a..T, Real.exp (2 * μ * t) * E t ≤
      ∫ t in a..T, Real.exp (2 * μ * t) * g t ^ 2 := by
  have h := sq_sub_mul_integral_exp_weight_le (E := fun t ↦ E (-t))
    (E' := fun t ↦ -E' (-t)) (g := fun t ↦ g (-t)) hκμ (neg_le_neg haT)
    (fun t ↦ ((hE (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
    (hg.comp continuous_neg) (by simpa only [neg_neg] using hT) (fun t ↦ hnn (-t))
    (fun t ht ↦ hineq (-t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  have he (t : ℝ) : -(2 * μ) * t = 2 * μ * (-t) := by ring
  simp only [he] at h
  rw [intervalIntegral.integral_comp_neg (f := fun t ↦ Real.exp (2 * μ * t) * E t),
    intervalIntegral.integral_comp_neg (f := fun t ↦ Real.exp (2 * μ * t) * g t ^ 2),
    neg_neg, neg_neg] at h
  exact h

/-- Proposition 2.1(iv), (2.18): the real backward weight at rate `101 * δ` subtracts that rate from
the constant in the conjugated Cartesian operator. This identity does not use a bound on the
potential. -/
theorem graphBasicPhysicalOperator_backward_weight
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (c δ : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘
      graphTrialProductChart.symm))
    (hg : ∀ i j, ContDiff ℝ ∞ (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘
      graphTrialProductChart.symm))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    graphBasicPhysicalOperator t₀ hr hrR p ψ V H P (c - 101 * δ)
        (scalarTimeWeight (fun t ↦ Real.exp (101 * δ * t)) w) =
      scalarTimeWeight (fun t ↦ Real.exp (101 * δ * t))
        (graphBasicPhysicalOperator t₀ hr hrR p ψ V H P c w) := by
  have he : carrierScale 1 (-(101 * δ)) = fun t ↦ Real.exp (101 * δ * t) := by
    funext t
    rw [carrierScale, one_mul, neg_neg]
  simpa only [he, sub_eq_add_neg, graphBasicPhysicalOperator]
    using scalarShiftedOperator_carrierScale hB hg hw hc
      (fun x ↦ graphTrialOscillatorPotential p H P (graphTrialProductChart.symm x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (graphTrialProductChart.symm x))
      1 (-(101 * δ)) c

/-- Proposition 2.1(iv), (2.18): transposition of the Cartesian operator with smooth extended metric
and drift. The two shifts are opposite, including the shift contributed by the exponential weight.
-/
theorem integral_graphBasicPhysicalOperator_mul_conj_eq
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘
      graphTrialProductChart.symm))
    (hg : ∀ i j, ContDiff ℝ ∞ (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘
      graphTrialProductChart.symm))
    (hV : Continuous (fun x : CT ↦ graphTrialOscillatorPotential p H P (graphTrialProductChart.symm x) +
      graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (graphTrialProductChart.symm x)))
    {u v : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (c : ℝ) :
    (∫ x, graphBasicPhysicalOperator t₀ hr hrR p ψ V H P c u x * star (v x)) =
      ∫ x, u x * star (graphBasicPhysicalOperator t₀ hr hrR p ψ V H P (-c) v x) :=
  integral_scalarShiftedOperator_mul_conj_eq _ hV hB hg
    (fun i j ↦ funext fun x ↦ graph_adjoint_extended_matrix_symm hr hrR ψ i j
      (graphTrialProductChart.symm x)) hu huc hv hvc c

/-- The leading potential is unbounded on every forward tail when the fast
profile is periodic and nonzero at phase zero, even with `h` fixed. A bound
on the *extended remainder potential* is not a bound on this coefficient. -/
theorem graphTrialOscillatorPotential_unbounded_on_tail
    {p : ℕ} (hp : 0 < p) {h δ L : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hL : 0 < L)
    {P : ℝ → ℝ} (hper : Function.Periodic P L) (hP : P 0 ≠ 0)
    (a K : ℝ) (x : Space) :
    ∃ t > a, K < |graphTrialOscillatorPotential p (carrierScale h δ)
      (P ∘ acousticFastPhase h δ) (t, x)| := by
  let q := |(p : ℝ) * P 0 ^ (p - 1)|
  have hq : 0 < q := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hp.ne') (pow_ne_zero _ hP))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.exp (δ * a) / (δ * h * L))
    (max 1 (max K 0 / (q * (δ * L) ^ 2))))
  have hnT : Real.exp (δ * a) / (δ * h * L) < (n : ℝ) :=
    (le_max_left ..).trans_lt hn
  have hn1 : 1 < (n : ℝ) := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnK : max K 0 / (q * (δ * L) ^ 2) < (n : ℝ) :=
    (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hX : Real.exp (δ * a) < δ * h * ((n : ℝ) * L) := by
    convert (div_lt_iff₀ (mul_pos (mul_pos hδ hh) hL)).mp hnT using 1; ring
  let t := Real.log (δ * h * ((n : ℝ) * L)) / δ
  have het : Real.exp (δ * t) = δ * h * ((n : ℝ) * L) := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ hδ.ne', Real.exp_log ((Real.exp_pos _).trans hX)]
  have ht : a < t := lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp (het ▸ hX)) hδ.le
  have hphase : acousticFastPhase h δ t = (n : ℝ) * L := by
    rw [acousticFastPhase, ite_eq_right hδ.ne', het, mul_div_cancel_left₀ _ (mul_pos hδ hh).ne']
  have hval : P (acousticFastPhase h δ t) = P 0 := by
    rw [hphase]
    simpa only [zero_add, nsmul_eq_mul] using hper.nsmul n 0
  have hscale : carrierScale h δ t = (δ * ((n : ℝ) * L))⁻¹ := by
    rw [carrierScale, neg_mul, Real.exp_neg, het]
    field_simp [hh.ne', hδ.ne', hL.ne', (zero_lt_one.trans hn1).ne']
  refine ⟨t, ht, ?_⟩
  change K < |(p : ℝ) * P (acousticFastPhase h δ t) ^ (p - 1) / carrierScale h δ t ^ 2|
  rw [hval, hscale, abs_div, abs_of_nonneg (a := (_ : ℝ)⁻¹ ^ 2) (sq_nonneg _),
    inv_pow, div_inv_eq_mul]
  change K < q * (δ * ((n : ℝ) * L)) ^ 2
  have hK := (div_lt_iff₀ (mul_pos hq (sq_pos_of_pos (mul_pos hδ hL)))).mp hnK
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hn1.le (Nat.cast_nonneg n)
  calc
    K ≤ max K 0 := le_max_left ..
    _ < (n : ℝ) * (q * (δ * L) ^ 2) := hK
    _ ≤ (n : ℝ) ^ 2 * (q * (δ * L) ^ 2) :=
      mul_le_mul_of_nonneg_right hnn (mul_nonneg hq.le (sq_nonneg _))
    _ = _ := by ring

/-- The full multiplication coefficient of `graphBasicPhysicalOperator`
is unbounded even on an exterior spatial line, where the extended remainder
vanishes. This obstruction applies separately to each positive `h`. -/
theorem graphBasicPhysicalOperator_potential_unbounded_exterior
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {p : ℕ} (hp : 0 < p)
    (ψ V : ST → ℝ) {h δ L : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hL : 0 < L)
    {P : ℝ → ℝ} (hper : Function.Periodic P L) (hP : P 0 ≠ 0)
    (a K : ℝ) {x : Space} (hx : x ∉ tsupport (graphSourceCutoff hr hrR)) :
    let H := carrierScale h δ
    let F := P ∘ acousticFastPhase h δ
    ∃ t > a, K < |graphTrialOscillatorPotential p H F (t, x) +
      graphAdjointExtendedPotential t₀ hr hrR p ψ V H F (t, x)| := by
  intro H F
  obtain ⟨t, ht, hK⟩ := graphTrialOscillatorPotential_unbounded_on_tail hp hh hδ hL hper hP a K x
  have hzero : graphAdjointExtendedPotential t₀ hr hrR p ψ V H F (t, x) = 0 :=
    graph_adjoint_extend_eq_const hx
  exact ⟨t, ht, by simpa only [hzero, add_zero] using hK⟩

/-- For an oscillator on the exterior, a correction proportional to `H * P`
cancels the large residual of a slow cutoff of the translation mode `g`.
Here `α` is the cutoff and `b` is its normalized correction amplitude.
This is the time part of the adjoint calculation; `c` can include any fixed
real exponential shift. -/
theorem graph_carrier_oscillator_cutoff_cancellation
    {p : ℕ} {h δ c : ℝ} (hh : 0 < h)
    {P g : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {α α₁ α₂ b b₁ b₂ : ℝ → ℝ}
    (hα : ∀ t, HasDerivAt α (α₁ t) t) (hα₁ : ∀ t, HasDerivAt α₁ (α₂ t) t)
    (hb : ∀ t, HasDerivAt b (b₁ t) t) (hb₁ : ∀ t, HasDerivAt b₁ (b₂ t) t)
    (hcancel : ∀ t, ((p : ℝ) - 1) * b t = 2 * α₁ t + (2 * c + δ) * α t)
    (hp : 0 < p) (t : ℝ) :
    let H := carrierScale h δ
    let θ := acousticFastPhase h δ
    let w := fun s ↦ α s * g (θ s) + H s * b s * P (θ s)
    deriv (deriv w) t + 2 * c * deriv w t + c ^ 2 * w t +
      ((p : ℝ) * P (θ t) ^ (p - 1) / H t ^ 2) * w t =
        (α₂ t + 2 * c * α₁ t + c ^ 2 * α t + 2 * b₁ t + (2 * c - δ) * b t) * g (θ t) +
        H t * (b₂ t + 2 * (c - δ) * b₁ t + (c - δ) ^ 2 * b t) * P (θ t) := by
  intro H θ w
  have hH (s : ℝ) : HasDerivAt H (-δ * H s) s := hasDerivAt_carrierScale h δ s
  have hHne (s : ℝ) : H s ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hθ (s : ℝ) : HasDerivAt θ (H s)⁻¹ s := hasDerivAt_acoustic_fast_phase hh s
  have hPc (s : ℝ) := (hP (θ s)).comp s (hθ s)
  have hgc (s : ℝ) := (hg (θ s)).comp s (hθ s)
  let d := fun s ↦ (α₁ s + b s) * g (θ s) - α s * (H s)⁻¹ * P (θ s) ^ p +
    H s * (b₁ s - δ * b s) * P (θ s)
  have hd (s : ℝ) : HasDerivAt w (d s) s := by
    have he := ((hα s).mul (hgc s)).add (((hH s).mul (hb s)).mul (hPc s))
    apply he.congr_deriv
    simp only [d, Function.comp_apply, Pi.mul_apply]
    field_simp [hHne s]
    ring
  have hinv : HasDerivAt (fun s ↦ (H s)⁻¹) (δ * (H t)⁻¹) t := by
    apply ((hH t).inv (hHne t)).congr_deriv
    field_simp [hHne t]
  have hpow : P (θ t) ^ p = P (θ t) ^ (p - 1) * P (θ t) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
  have hd' := (((hα₁ t).add (hb t)).mul (hgc t)).sub
    (((hα t).mul hinv).mul ((hPc t).pow p)) |>.add
      (((hH t).mul ((hb₁ t).sub ((hb t).const_mul δ))).mul (hPc t))
  have heq : deriv w = d := funext fun s ↦ (hd s).deriv
  rw [heq, show deriv d t = _ from hd'.deriv]
  simp only [d, w, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [hpow]
  field_simp [hHne t]
  linear_combination H t * P (θ t) ^ (p - 1) * P (θ t) * hcancel t

/-- The bounded-amplitude term in the cutoff residual has a small primitive
up to a term with an explicit factor `H`. This is the cancellation used
when measuring that residual in a negative Sobolev norm. -/
theorem graph_carrier_fast_velocity_mul_eq_deriv
    {h δ : ℝ} (hh : 0 < h) {P g R R' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hR : ∀ t, HasDerivAt R (R' t) t) (t : ℝ) :
    let H := carrierScale h δ
    let θ := acousticFastPhase h δ
    R t * g (θ t) = deriv (fun s ↦ H s * R s * P (θ s)) t -
      H t * (R' t - δ * R t) * P (θ t) := by
  intro H θ
  have h := ((hasDerivAt_carrierScale h δ t).mul (hR t)).mul
    ((hP (θ t)).comp t (hasDerivAt_acoustic_fast_phase hh t))
  have he : deriv (fun s ↦ H s * R s * P (θ s)) t =
      (-δ * H t * R t + H t * R' t) * P (θ t) + H t * R t * (g (θ t) * (H t)⁻¹) :=
    h.deriv
  rw [he]
  have hne : H t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  field_simp [hne]
  ring

/-- Exact time averaging of the squared translation mode, up to terms
carrying the small scale `H`. The constant term is strictly positive for
a nonzero defocusing oscillator by `smallHillEnergy_pos`. -/
theorem integral_graph_carrier_fast_velocity_sq
    {p : ℕ} (hp : 1 < p) {h δ : ℝ} (hh : 0 < h) {P g : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (a T : ℝ) :
    let H := carrierScale h δ
    let θ := acousticFastPhase h δ
    let F := fun t ↦ H t * P (θ t) * g (θ t)
    (1 + 2 * oscillatorAlpha p) * (∫ t in a..T, g (θ t) ^ 2) =
      (T - a) * smallHillEnergy p P g + oscillatorAlpha p *
        (F T - F a + δ * ∫ t in a..T, F t) := by
  intro H θ F
  let α := oscillatorAlpha p
  let E := smallHillEnergy p P g
  have hF (t : ℝ) : HasDerivAt F
      (-δ * F t + (g (θ t) ^ 2 - P (θ t) ^ (p + 1))) t := by
    have hθ : HasDerivAt θ (H t)⁻¹ t := hasDerivAt_acoustic_fast_phase hh t
    have h := ((hasDerivAt_carrierScale h δ t).mul ((hP (θ t)).comp t hθ)).mul
      ((hg (θ t)).comp t hθ)
    apply h.congr_deriv
    simp only [F, Pi.mul_apply, Function.comp_apply, pow_succ' _ p]
    have hne : H t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
    change (-δ * H t * P (θ t) + H t * (g (θ t) * (H t)⁻¹)) * g (θ t) +
      H t * P (θ t) * (-P (θ t) ^ p * (H t)⁻¹) = _
    field_simp [hne]
    ring
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_acoustic_fast_phase hh t).continuousAt
  have hgc : Continuous (g ∘ θ) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt).comp hθc
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  have hsq : Continuous (fun t ↦ g (θ t) ^ 2) := hgc.pow 2
  have hD (t : ℝ) : HasDerivAt (fun s ↦ α * F s)
      ((1 + 2 * α) * g (θ t) ^ 2 - E - α * δ * F t) t := by
    apply ((hF t).const_mul α).congr_deriv
    rw [show E = (1 + α) * g (θ t) ^ 2 + α * P (θ t) ^ (p + 1) from smallHillEnergy_eq hp hP hg _]
    ring
  have hl : Continuous (fun t ↦ (1 + 2 * α) * g (θ t) ^ 2 - E) :=
    (hsq.const_mul _).sub continuous_const
  have hr : Continuous (fun t ↦ α * δ * F t) := hFc.const_mul _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
    ((hl.sub hr).intervalIntegrable a T)
  rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hsq.const_mul _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hi
  change (1 + 2 * α) * (∫ t in a..T, g (θ t) ^ 2) = _
  calc
    _ = (T - a) * E + α * (F T - F a + δ * ∫ t in a..T, F t) := by linarith only [hi]
    _ = _ := rfl

/-- On every fixed positive-time interval the squared translation mode has a
positive leading average and a quantitative `O(h)` error. -/
theorem abs_integral_graph_carrier_fast_velocity_sq_sub_le
    {p : ℕ} (hp : 1 < p) {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) {P g : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    {M a T : ℝ} (hPg : ∀ t, |P t * g t| ≤ M)
    (ha : 0 ≤ a) (haT : a ≤ T) :
    |(1 + 2 * oscillatorAlpha p) * (∫ t in a..T, g (acousticFastPhase h δ t) ^ 2) -
      (T - a) * smallHillEnergy p P g| ≤ oscillatorAlpha p * (h * M * (2 + δ * (T - a))) := by
  let H := carrierScale h δ
  let θ := acousticFastPhase h δ
  let F := fun t ↦ H t * P (θ t) * g (θ t)
  have hF (t : ℝ) (ht : 0 ≤ t) : |F t| ≤ h * M := by
    rw [show F t = H t * (P (θ t) * g (θ t)) by simp only [F, mul_assoc], abs_mul,
      abs_of_nonneg (carrierScale_mem_Icc hh.le hδ ht).1]
    exact mul_le_mul (carrierScale_mem_Icc hh.le hδ ht).2 (hPg _) (abs_nonneg _) hh.le
  have hi : |∫ t in a..T, F t| ≤ h * M * (T - a) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr haT)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le haT] at ht
    exact hF t (ha.trans ht.1.le)
  have hα : 0 ≤ oscillatorAlpha p :=
    div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_of_lt hp)))
  rw [integral_graph_carrier_fast_velocity_sq hp hh hP hg a T, add_sub_cancel_left,
    abs_mul, abs_of_nonneg hα]
  apply mul_le_mul_of_nonneg_left _ hα
  calc
    |F T - F a + δ * ∫ t in a..T, F t| ≤ |F T| + |F a| + δ * |∫ t in a..T, F t| := by
      have hs : |F T - F a| ≤ |F T| + |F a| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (F T) (-F a)
      calc
        _ ≤ |F T - F a| + |δ * ∫ t in a..T, F t| := abs_add_le ..
        _ ≤ |F T| + |F a| + |δ * ∫ t in a..T, F t| := add_le_add hs le_rfl
        _ = _ := by rw [abs_mul δ, abs_of_nonneg hδ]
    _ ≤ h * M + h * M + δ * (h * M * (T - a)) :=
      add_le_add (add_le_add (hF T (ha.trans haT)) (hF a ha)) (mul_le_mul_of_nonneg_left hi hδ)
    _ = _ := by ring

private def graphCarrierCutLpFun {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 m) : Lp ℝ 2 m :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp (s.indicator u)

private theorem graphCarrierCutLpFun_ae {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 m) :
    graphCarrierCutLpFun hs u =ᵐ[m] s.indicator u :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).coeFn_toLp

private def graphCarrierCutLp {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) : Lp ℝ 2 m →ₗ[ℝ] Lp ℝ 2 m where
  toFun := graphCarrierCutLpFun hs
  map_add' u v := by
    apply Lp.ext
    filter_upwards [graphCarrierCutLpFun_ae hs (u + v), graphCarrierCutLpFun_ae hs u,
      graphCarrierCutLpFun_ae hs v, Lp.coeFn_add u v,
      Lp.coeFn_add (graphCarrierCutLpFun hs u) (graphCarrierCutLpFun hs v)]
      with x ha hu hv huv hadd
    rw [ha, hadd, Pi.add_apply, hu, hv]
    by_cases hx : x ∈ s
    · simpa only [indicator_of_mem hx, Pi.add_apply] using huv
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [graphCarrierCutLpFun_ae hs (r • u), graphCarrierCutLpFun_ae hs u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (graphCarrierCutLpFun hs u)] with x ha hu hru hsmul
    rw [ha, RingHom.id_apply, hsmul, Pi.smul_apply, hu]
    by_cases hx : x ∈ s <;> simp [hx, hru]

private theorem graphCarrierCutLp_ae {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 m) :
    graphCarrierCutLp hs u =ᵐ[m] s.indicator u :=
  graphCarrierCutLpFun_ae hs u

private theorem norm_graphCarrierCutLp_le {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 m) :
    ‖graphCarrierCutLp hs u‖ ≤ ‖u‖ := by
  change ‖((Lp.memLp u).indicator hs.nullMeasurableSet).toLp (s.indicator u)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _ hs.nullMeasurableSet)

private theorem inner_graphCarrierCutLp_swap {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) (u v : Lp ℝ 2 m) :
    ⟪graphCarrierCutLp hs u, v⟫ = ⟪u, graphCarrierCutLp hs v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [graphCarrierCutLp_ae hs u, graphCarrierCutLp_ae hs v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ s <;> simp [hx]

private theorem exists_dual_representative
    {T H : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : T →ₗ[ℝ] H) (b : T →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t, ‖b t‖ ≤ M * ‖A t‖) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∀ t, ⟪A t, v⟫ = b t := by
  let a := A.rangeRestrict
  let k := b.extendOfNorm a
  have hk (t : T) : k (a t) = b t :=
    LinearMap.extendOfNorm_eq A.surjective_rangeRestrict.denseRange ⟨M, hb⟩ t
  have hkB : ‖k‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro y
    obtain ⟨t, rfl⟩ := A.surjective_rangeRestrict y
    rw [hk]
    exact hb t
  obtain ⟨g, hg, hgN⟩ := exists_extension_norm_eq (LinearMap.range A) k
  let v := (InnerProductSpace.toDual ℝ H).symm g
  refine ⟨v, ?_, fun t ↦ ?_⟩
  · rw [show ‖v‖ = ‖g‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map g, hgN]
    exact hkB
  · rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ H v) (A t) = _
    rw [LinearIsometryEquiv.apply_symm_apply, ← hk t]
    exact hg (a t)

/-- The causal `L²` transposition step. The test estimate must bound the test restricted to the
future set by the adjoint image restricted to the same set, even for tests crossing the initial
section. Duality then produces a solution extended by zero before the section, with no boundary term
in the test equation. The maps are the test image and test inclusion after any weight conjugation.
-/
theorem exists_causal_l2_transposition
    {X T : Type*} [MeasurableSpace X] [AddCommGroup T] [Module ℝ T]
    {m : Measure X} {s : Set X} (hs : MeasurableSet s)
    (A Q : T →ₗ[ℝ] Lp ℝ 2 m) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t, lpNorm (s.indicator (Q t)) 2 m ≤ C * lpNorm (s.indicator (A t)) 2 m)
    (f : Lp ℝ 2 m) (hf : s.indicator f =ᵐ[m] f) :
    ∃ u : Lp ℝ 2 m, ‖u‖ ≤ C * ‖f‖ ∧
      u =ᵐ[m.restrict sᶜ] (0 : X → ℝ) ∧ ∀ t, ⟪A t, u⟫ = ⟪Q t, f⟫ := by
  let J := graphCarrierCutLp (m := m) hs
  let b := (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) f).comp ((innerₗ (Lp ℝ 2 m)).comp (J.comp Q))
  have hb (t : T) : ‖b t‖ ≤ (C * ‖f‖) * ‖(J.comp A) t‖ := by
    change ‖⟪J (Q t), f⟫‖ ≤ (C * ‖f‖) * ‖J (A t)‖
    rw [Real.norm_eq_abs, mul_right_comm C ‖f‖]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [J, graphCarrierCutLp, graphCarrierCutLpFun, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      toReal_eLpNorm] using hbound t
  obtain ⟨v, hv, he⟩ := exists_dual_representative (J.comp A) b
    (mul_nonneg hC (norm_nonneg _)) hb
  refine ⟨J v, (norm_graphCarrierCutLp_le hs v).trans hv, ?_, fun t ↦ ?_⟩
  · apply (ae_restrict_iff' hs.compl).mpr
    filter_upwards [graphCarrierCutLp_ae hs v] with x hx hxs
    exact hx.trans (indicator_of_notMem hxs _)
  · have hJf : J f = f := Lp.ext ((graphCarrierCutLp_ae hs f).trans hf)
    change ⟪A t, J v⟫ = ⟪Q t, f⟫
    rw [← inner_graphCarrierCutLp_swap hs]
    exact (he t).trans ((inner_graphCarrierCutLp_swap hs (Q t) f).trans
      (congrArg (fun y ↦ ⟪Q t, y⟫) hJf))

end

end NLW
