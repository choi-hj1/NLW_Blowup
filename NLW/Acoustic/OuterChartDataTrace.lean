module

public import NLW.Acoustic.OuterChartDataLinear

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The free traces of the outgoing potential, uniformly in the family

Section 4.3, (4.18): a free trace whose coefficients have common moment bounds has bounded
derivatives in the scaled coordinates, uniformly over the family, and the linear flat operator maps
it to `ε` times such a function.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n J Λ : ℕ} {ε : P → ℝ} {c : P → (ℝ × ℝ) → OutgoingLabel → ℂ}

/-- A family of trace coefficients with rapid decrease in the label, for all
slow derivatives and uniformly over the family. -/
structure OuterChartTraces (c : P → (ℝ × ℝ) → OutgoingLabel → ℂ) : Prop where
  smooth : ∀ i m, ContDiff ℝ ∞ fun y ↦ c i y m
  moments : ∃ M : ℕ → ℕ → OutgoingLabel → ℝ, (∀ j d, Summable (M j d)) ∧
    (∀ j d m, 0 ≤ M j d m) ∧ ∀ i j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z ↦ c i z m) y‖ ≤ M j d m

/-- The real free trace in the scaled coordinates. -/
@[expose] noncomputable def outerChartTrace (J Λ : ℕ) (ε : ℝ) (c : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (x : OutgoingJetPoint) : ℝ :=
  (outgoingTraceSeries J Λ ε (1 + ε * x.1) x.2.2 (c x.2.1)).re

/-- The free trace weighted with the radial derivatives of the roots. -/
@[expose] noncomputable def outerChartTraceBend (J Λ : ℕ) (ε : ℝ) (c : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (x : OutgoingJetPoint) : ℝ :=
  (∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot J Λ m) (1 + ε * x.1) : ℝ) : ℂ) *
    outgoingTraceMode J Λ m ε (1 + ε * x.1) x.2.2 * c x.2.1 m).im

/-- The slow part of the flat operator on a function of the scaled coordinates. -/
@[expose] noncomputable def outerChartFlatSlow (J Λ : ℕ) (ε : ℝ) (T : OutgoingJetPoint → ℝ)
    (x : OutgoingJetPoint) : ℝ :=
  (∑ k : Fin 2, (outgoingFlatD (outgoingFlatAngular J Λ k)
      (outgoingFlatD (outgoingFlatSlow k) T) x +
    outgoingFlatD (outgoingFlatSlow k) (outgoingFlatD (outgoingFlatAngular J Λ k) T) x +
    ε * outgoingFlatD (outgoingFlatSlow k) (outgoingFlatD (outgoingFlatSlow k) T) x)) / 2

/-- The image of a free trace under the linear flat operator, divided by `ε`. -/
@[expose] noncomputable def outerChartTraceSource (J Λ : ℕ) (ε : ℝ)
    (c : (ℝ × ℝ) → OutgoingLabel → ℂ) (x : OutgoingJetPoint) : ℝ :=
  outerChartFlatSlow J Λ ε (outerChartTrace J Λ ε c) x + 2 * (1 + ε * x.1 + -1) * outerChartTraceBend J Λ ε c x

private theorem real_part_bounded
    {f : P → OutgoingJetPoint → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hf : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ContDiffOn ℝ ∞ (f i) (outgoingJetDomain (ε i) 1) ∧
      ∀ x ∈ outgoingJetDomain (ε i) 1, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C) :
    OuterChartScaledBounded n ε fun i x ↦ L (f i x) := by
  choose C hC hb using hf
  refine ⟨fun i ↦ L.contDiff.comp_contDiffOn
    ((hb 0 i).1.mono (outerChartJetDomain_subset _)), ‖L‖ * ∑ m ∈ Finset.range (n + 1), C m,
      fun m hm i x hx ↦ ?_⟩
  have hs : ContDiffAt ℝ ∞ (f i) x := ((hb 0 i).1.mono (outerChartJetDomain_subset _)).contDiffAt
    ((isOpen_outerChartJetDomain _).mem_nhds hx)
  refine (L.norm_iteratedFDeriv_comp_left hs (by simp)).trans
    (mul_le_mul_of_nonneg_left (((hb m i).2 x (outerChartJetDomain_subset _ hx)).trans ?_)
      (norm_nonneg L))
  exact Finset.single_le_sum (f := C) (fun m _ ↦ hC m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

variable (hc : OuterChartTraces c)
include hc

/-- The free traces are bounded with all derivatives, uniformly over the family. -/
theorem scaledBounded_outerChartTrace (hJ : 0 < J) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    OuterChartScaledBounded n ε fun i ↦ outerChartTrace J Λ (ε i) (c i) := by
  obtain ⟨M, hM, hM₀, hb⟩ := hc.moments
  refine real_part_bounded Complex.reCLM fun m ↦ ?_
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hJ Λ
    hc.smooth hM hM₀ hb m
  exact ⟨C, hC, fun i ↦ h i (ε i) 1 (hε i).1.ne' (by rw [abs_of_pos (hε i).1]; exact (hε i).2)⟩

/-- The traces weighted with the derivatives of the roots are bounded with all
derivatives. -/
theorem scaledBounded_outerChartTraceBend (hJ : 0 < J) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    OuterChartScaledBounded n ε fun i ↦ outerChartTraceBend J Λ (ε i) (c i) := by
  obtain ⟨M, hM, hM₀, hb⟩ := hc.moments
  refine real_part_bounded Complex.imCLM fun m ↦ ?_
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_outgoing_trace_root_deriv_series_scaled_le hJ Λ
    hc.smooth hM hM₀ hb m
  exact ⟨C, hC, fun i ↦ h i (ε i) 1 (hε i).1.ne' (by rw [abs_of_pos (hε i).1]; exact (hε i).2)⟩

/-- The normalized images of the traces are bounded with all derivatives. -/
theorem scaledBounded_outerChartTraceSource (hJ : 0 < J) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    OuterChartScaledBounded n ε fun i ↦ outerChartTraceSource J Λ (ε i) (c i) := by
  have hT : OuterChartScaledBounded (n + 2) ε fun i ↦ outerChartTrace J Λ (ε i) (c i) :=
    scaledBounded_outerChartTrace hc hJ hε
  have hd (v w : OutgoingJetPoint) : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD v
      (outgoingFlatD w (outerChartTrace J Λ (ε i) (c i))) :=
    (hT.dir (n := n + 1) (fun _ ↦ w) fun _ ↦ le_rfl).dir (fun _ ↦ v) fun _ ↦ le_rfl
  have hε' (i : P) : |ε i| ≤ 1 := by rw [abs_of_pos (hε i).1]; exact (hε i).2
  have hr : OuterChartScaledBounded n ε fun i x ↦ 1 + ε i * x.1 + -1 :=
    outerChartScaledBounded_radial hε isOpen_univ (subset_univ _) (g := fun t ↦ t + -1)
      (contDiff_id.add contDiff_const).contDiffOn
  have hs := OuterChartScaledBounded.sum' (Finset.univ : Finset (Fin 2)) fun k _ ↦
    ((hd (outgoingFlatAngular J Λ k) (outgoingFlatSlow k)).add'
      (hd (outgoingFlatSlow k) (outgoingFlatAngular J Λ k))).add'
        ((hd (outgoingFlatSlow k) (outgoingFlatSlow k)).const_mul' hε')
  have h2 (a : ℝ) : OuterChartScaledBounded n ε fun (_ : P) (_ : OutgoingJetPoint) ↦ a :=
    OuterChartScaledBounded.const' fun _ ↦ le_rfl
  have hB : OuterChartScaledBounded n ε fun i ↦ outerChartTraceBend J Λ (ε i) (c i) :=
    scaledBounded_outerChartTraceBend hc hJ hε
  refine ((hs.mul' (h2 (1 / 2))).add' (((h2 2).mul' hr).mul' hB)).congr' fun i x _ ↦ ?_
  unfold outerChartTraceSource outerChartFlatSlow
  dsimp only
  rw [div_eq_mul_one_div]

omit hc in
private theorem flatD_re {f : OutgoingJetPoint → ℂ} {x : OutgoingJetPoint}
    (hf : DifferentiableAt ℝ f x) (v : OutgoingJetPoint) :
    outgoingFlatD v (fun p ↦ (f p).re) x = (outgoingFlatD v f x).re :=
  congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v)
    (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

omit hc in
private theorem flatD_two_re {f : OutgoingJetPoint → ℂ} {x : OutgoingJetPoint}
    (hf : ContDiffAt ℝ ∞ f x) (v w : OutgoingJetPoint) :
    outgoingFlatD v (outgoingFlatD w fun p ↦ (f p).re) x =
      (outgoingFlatD v (outgoingFlatD w f) x).re := by
  have h₁ : (outgoingFlatD w fun p ↦ (f p).re) =ᶠ[𝓝 x] fun p ↦ (outgoingFlatD w f p).re := by
    filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with p hp
    exact flatD_re (hp.differentiableAt (by simp)) w
  have h₂ : DifferentiableAt ℝ (outgoingFlatD w f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)
  exact (congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) h₁.fderiv_eq).trans (flatD_re h₂ v)

/-- The linear flat operator gains one power of `ε` on a free trace. -/
theorem outerChartLinear_trace (hJ : 0 < J) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (i : P)
    {x : OutgoingJetPoint} (hx : x ∈ outgoingJetDomain (ε i) 1) :
    outgoingParticularLinear J Λ (ε i) 1 (outerChartTrace J Λ (ε i) (c i)) x =
      ε i * outerChartTraceSource J Λ (ε i) (c i) x := by
  obtain ⟨M, hM, hM₀, hb⟩ := hc.moments
  have hε' : |ε i| ≤ 1 := by rw [abs_of_pos (hε i).1]; exact (hε i).2
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hJ Λ
    hc.smooth hM hM₀ hb 0
  have hf := (h i (ε i) 1 (hε i).1.ne' hε').1.contDiffAt
    ((isOpen_outgoingJetDomain (ε i) 1).mem_nhds hx)
  have hl := outgoing_flat_linear_trace_series hJ Λ (hε i).1.ne' hε' (hc.smooth i) hM hM₀
    (hb i) hx
  dsimp only at hl hf
  have hl' := congrArg Complex.re hl
  unfold outgoingParticularLinear outerChartTraceSource outerChartFlatSlow outerChartTrace
  simp only [flatD_two_re hf]
  unfold outgoingFlatSlowCorrection at hl'
  dsimp only at hl'
  rw [Complex.re_ofReal_mul] at hl'
  simp only [Fin.sum_univ_two] at hl' ⊢
  unfold outerChartTraceBend
  generalize (∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot J Λ m) (1 + ε i * x.1) : ℝ) : ℂ) *
    outgoingTraceMode J Λ m (ε i) (1 + ε i * x.1) x.2.2 * c i x.2.1 m) = V at hl' ⊢
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hl'
  rw [hl']
  ring

end NLW
