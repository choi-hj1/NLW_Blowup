module

public import NLW.Acoustic.AcousticTubeLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted energy inequality on the time line

Lemma 6.5 and Theorem 3(ii), continuation across the light cone, with the energy inequality (B.9) on
shrinking sets. A second-order operator whose levels of `‖y‖²` are spacelike satisfies an energy
inequality with the weight `κ(a) exp(-l ‖y‖²) χ(‖y‖²)`. The function `χ` is nonincreasing and
vanishes at the outer sphere, so the flux through that sphere has the favourable sign and no
boundary condition is used. The weight `κ` decays in time with `|κ'| ≤ κ`, which gives constants
independent of the length of the time line.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial

section Partial

variable {f g : ST → ℝ} {z : ST} {i : Fin 4}

theorem outwardFoliation_partial_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ∂ i (fun z ↦ f z + g z) z = ∂ i f z + ∂ i g z := by
  have h : HasFDerivAt (fun z ↦ f z + g z) _ z := hf.hasFDerivAt.add hg.hasFDerivAt
  rw [spacetimeBasisPartial, h.fderiv]
  rfl

theorem outwardFoliation_partial_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ∂ i (fun z ↦ f z - g z) z = ∂ i f z - ∂ i g z := by
  have h : HasFDerivAt (fun z ↦ f z - g z) _ z := hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [spacetimeBasisPartial, h.fderiv]
  rfl

theorem outwardFoliation_partial_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ∂ i (fun z ↦ f z * g z) z = ∂ i f z * g z + f z * ∂ i g z := by
  have h : HasFDerivAt (fun z ↦ f z * g z) _ z := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [spacetimeBasisPartial, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, spacetimeBasisPartial]
  ring

theorem outwardFoliation_partial_sum {ι : Type*} (s : Finset ι) {f : ι → ST → ℝ}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) z) :
    ∂ i (fun z ↦ ∑ j ∈ s, f j z) z = ∑ j ∈ s, ∂ i (f j) z := by
  have h : HasFDerivAt (fun z ↦ ∑ j ∈ s, f j z) _ z :=
    HasFDerivAt.fun_sum fun j hj ↦ (hf j hj).hasFDerivAt
  rw [spacetimeBasisPartial, h.fderiv, _root_.sum_apply]
  rfl

theorem outwardFoliation_partial_const (c : ℝ) : ∂ i (fun _ : ST ↦ c) z = 0 := by
  rw [spacetimeBasisPartial, fderiv_fun_const]
  rfl

end Partial

section Tame

/-- A continuously differentiable function bounded with its first derivatives
on the closed cylinder of radius `R`. -/
@[expose] def OutwardFoliationTame (R : ℝ) (f : ST → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ B : ℝ, ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B ∧ ∀ i, |∂ i f z| ≤ B

variable {R : ℝ} {f g : ST → ℝ}

theorem OutwardFoliationTame.differentiableAt (h : OutwardFoliationTame R f) (z : ST) :
    DifferentiableAt ℝ f z := h.1.differentiable (by simp) z

theorem outwardFoliationTame_const (c : ℝ) : OutwardFoliationTame R fun _ ↦ c :=
  ⟨contDiff_const, |c|, fun z _ ↦ ⟨le_rfl, fun i ↦ by
    rw [outwardFoliation_partial_const, abs_zero]; exact abs_nonneg c⟩⟩

theorem OutwardFoliationTame.add (hf : OutwardFoliationTame R f) (hg : OutwardFoliationTame R g) :
    OutwardFoliationTame R fun z ↦ f z + g z := by
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.add hg.1, B + D, fun z hz ↦ ⟨(abs_add_le _ _).trans
    (add_le_add (hB z hz).1 (hD z hz).1), fun i ↦ ?_⟩⟩
  rw [outwardFoliation_partial_add (hf.differentiableAt z) (hg.differentiableAt z)]
  exact (abs_add_le _ _).trans (add_le_add ((hB z hz).2 i) ((hD z hz).2 i))

theorem OutwardFoliationTame.mul (hf : OutwardFoliationTame R f) (hg : OutwardFoliationTame R g) :
    OutwardFoliationTame R fun z ↦ f z * g z := by
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, |B| * |D| + |B| * |D|, fun z hz ↦ ?_⟩
  have h₁ := (hB z hz).1.trans (le_abs_self B)
  have h₂ := (hD z hz).1.trans (le_abs_self D)
  have h₃ : |f z * g z| ≤ |B| * |D| := by
    rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) (abs_nonneg _)
  refine ⟨h₃.trans (le_add_of_nonneg_left (by positivity)), fun i ↦ ?_⟩
  rw [outwardFoliation_partial_mul (hf.differentiableAt z) (hg.differentiableAt z)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (((hB z hz).2 i).trans (le_abs_self B)) h₂ (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul h₁ (((hD z hz).2 i).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _)

theorem OutwardFoliationTame.sub (hf : OutwardFoliationTame R f) (hg : OutwardFoliationTame R g) :
    OutwardFoliationTame R fun z ↦ f z - g z := by
  have h := hf.add ((outwardFoliationTame_const (-1)).mul hg)
  have he : (fun z ↦ f z + -1 * g z) = fun z ↦ f z - g z := funext fun z ↦ by ring
  rwa [he] at h

theorem outwardFoliationTame_sum {ι : Type*} (s : Finset ι) {f : ι → ST → ℝ}
    (hf : ∀ j ∈ s, OutwardFoliationTame R (f j)) :
    OutwardFoliationTame R fun z ↦ ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using outwardFoliationTame_const (R := R) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end Tame

section Weight

/-- The integrable weight in the time variable. -/
@[expose] def outwardFoliationTimeWeight (ε t : ℝ) : ℝ := (1 + (ε * t) ^ 2)⁻¹

theorem outwardFoliationTimeWeight_pos (ε t : ℝ) : 0 < outwardFoliationTimeWeight ε t := by
  unfold outwardFoliationTimeWeight; positivity

theorem outwardFoliationTimeWeight_le_one (ε t : ℝ) : outwardFoliationTimeWeight ε t ≤ 1 := by
  unfold outwardFoliationTimeWeight
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (ε * t)])

theorem contDiff_outwardFoliationTimeWeight (ε : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (outwardFoliationTimeWeight ε) := by
  unfold outwardFoliationTimeWeight
  exact ContDiff.inv (by fun_prop) fun t ↦ by positivity

theorem integrable_outwardFoliationTimeWeight {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (outwardFoliationTimeWeight ε) := by
  have h : Integrable fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq
  exact h.comp_mul_left' hε

theorem abs_deriv_outwardFoliationTimeWeight_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (t : ℝ) :
    |deriv (outwardFoliationTimeWeight ε) t| ≤ outwardFoliationTimeWeight ε t := by
  have h₀ : 0 < 1 + (ε * t) ^ 2 := by positivity
  have h : HasDerivAt (outwardFoliationTimeWeight ε)
      (-(2 * (ε * t) * ε) / (1 + (ε * t) ^ 2) ^ 2) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ 1 + (ε * t) ^ 2) (2 * (ε * t) * ε) t := by
      have := (((hasDerivAt_id t).const_mul ε).pow 2).const_add 1
      simpa using this
    exact h₁.inv h₀.ne'
  rw [h.deriv, abs_div, abs_neg, abs_of_pos (pow_pos h₀ 2), outwardFoliationTimeWeight,
    div_le_iff₀ (pow_pos h₀ 2), sq (1 + (ε * t) ^ 2), inv_mul_cancel_left₀ h₀.ne', abs_mul,
    abs_of_nonneg hε]
  have h₂ : |2 * (ε * t)| ≤ 1 + (ε * t) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ε * t + 1), sq_nonneg (ε * t - 1)]
  calc |2 * (ε * t)| * ε ≤ |2 * (ε * t)| * 1 := mul_le_mul_of_nonneg_left hε₁ (abs_nonneg _)
    _ ≤ _ := by rwa [mul_one]

local instance outwardFoliationEnergy_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

/-- Continuous functions carried by the cylinder and dominated by the time
weight are integrable. -/
theorem integrable_of_outwardFoliationTimeWeight {ε R B : ℝ} (hε : ε ≠ 0) {f : ST → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hB : ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B * outwardFoliationTimeWeight ε z.1)
    (h0 : ∀ z : ST, R < ‖z.2‖ → f z = 0) : Integrable f := by
  have h₁ : Integrable ((Metric.closedBall (0 : Space) R).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall (0 : Space) R).measure_lt_top.ne)
  have h₂ : Integrable (fun z : ST ↦ B * (outwardFoliationTimeWeight ε z.1 *
      (Metric.closedBall (0 : Space) R).indicator (fun _ ↦ (1 : ℝ)) z.2)) volume :=
    ((integrable_outwardFoliationTimeWeight hε).mul_prod h₁).const_mul B
  refine h₂.mono' hf (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_or_gt ‖z.2‖ R with hz | hz
  · have hm : z.2 ∈ Metric.closedBall (0 : Space) R := by simpa using hz
    rw [indicator_of_mem hm, mul_one]
    exact hB z hz
  · have hm : z.2 ∉ Metric.closedBall (0 : Space) R := by simpa using hz
    rw [indicator_of_notMem hm, mul_zero, mul_zero, h0 z hz, abs_zero]

/-- The integral of a derivative vanishes for functions carried by the
cylinder and dominated by the time weight. -/
theorem integral_partial_eq_zero_of_timeWeight {ε R B : ℝ} (hε : ε ≠ 0) {f : ST → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin 4)
    (hB : ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B * outwardFoliationTimeWeight ε z.1 ∧
      |∂ i f z| ≤ B * outwardFoliationTimeWeight ε z.1)
    (h0 : ∀ z : ST, R < ‖z.2‖ → f z = 0) :
    Integrable (∂ i f) ∧ ∫ z, ∂ i f z = 0 := by
  have hd : Continuous (∂ i f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd0 (z : ST) (hz : R < ‖z.2‖) : ∂ i f z = 0 := by
    have h : f =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz] with x hx
      exact h0 x hx
    rw [spacetimeBasisPartial, h.fderiv_eq, fderiv_fun_const]
    rfl
  have h₁ := integrable_of_outwardFoliationTimeWeight hε hf.continuous.aestronglyMeasurable
    (fun z hz ↦ (hB z hz).1) h0
  have h₂ := integrable_of_outwardFoliationTimeWeight hε hd.aestronglyMeasurable
    (fun z hz ↦ (hB z hz).2) hd0
  refine ⟨h₂, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure ST))
    (f := fun _ : ST ↦ (1 : ℝ)) (g := f) (v := spacetimeBasisDirection i)
    (by simp) (h₂.congr (Eventually.of_forall fun z ↦ (one_mul _).symm)) (by simpa using h₁)
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hf.differentiable (by simp) x)
  simp only [one_mul, fderiv_fun_const, _root_.zero_apply, zero_mul,
    integral_zero, neg_zero] at h
  exact h

end Weight

section Algebra

/-- Pointwise divergence identity for the energy current with multiplier `X`.
The second derivatives `H` occur only through the principal part. -/
private theorem outwardFoliation_divergence_identity (A : Fin 4 → Fin 4 → ℝ)
    (dA : Fin 4 → Fin 4 → Fin 4 → ℝ) (X p : Fin 4 → ℝ) (dX H : Fin 4 → Fin 4 → ℝ) (w : ℝ)
    (hA : ∀ i j, A i j = A j i) (hH : ∀ i j, H i j = H j i) :
    ∑ i, ((2 * ((∑ j, (dA i i j * p j + A i j * H i j)) * (∑ k, X k * p k) +
        (∑ j, A i j * p j) * (∑ k, (dX i k * p k + X k * H i k))) -
      (dX i i * (∑ k, ∑ l, A k l * (p k * p l)) +
        X i * (∑ k, ∑ l, (dA i k l * (p k * p l) +
          A k l * (H i k * p l + p k * H i l))))) -
      (dX i i * w ^ 2 + X i * (2 * w * p i))) =
    2 * (∑ i, ∑ j, A i j * H i j) * (∑ k, X k * p k) +
      ∑ i, (2 * ((∑ j, dA i i j * p j) * (∑ k, X k * p k) +
          (∑ j, A i j * p j) * (∑ k, dX i k * p k)) -
        (dX i i * (∑ k, ∑ l, A k l * (p k * p l)) +
          X i * (∑ k, ∑ l, dA i k l * (p k * p l))) -
        (dX i i * w ^ 2 + X i * (2 * w * p i))) := by
  have h₁ : ∑ i, X i * ∑ k, ∑ l, A k l * (H i k * p l) =
      ∑ i, (∑ j, A i j * p j) * ∑ k, X k * H i k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hH i k]
    ring
  have h₂ : ∑ i, X i * ∑ k, ∑ l, A k l * (p k * H i l) =
      ∑ i, (∑ j, A i j * p j) * ∑ k, X k * H i k := by
    rw [← h₁]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (X i * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hA l k]
    ring
  have h₃ : 2 * (∑ i, ∑ j, A i j * H i j) * (∑ k, X k * p k) =
      ∑ i, 2 * ((∑ j, A i j * H i j) * (∑ k, X k * p k)) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  rw [h₃, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h₄ : ∑ i, (2 * ((∑ j, A i j * p j) * ∑ k, X k * H i k) -
      X i * ∑ k, ∑ l, A k l * (H i k * p l) - X i * ∑ k, ∑ l, A k l * (p k * H i l)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h₁, h₂, ← Finset.mul_sum]
    ring
  rw [← h₄]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem outwardFoliation_abs_sum_le {f : Fin 4 → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 4 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  simp

private theorem outwardFoliation_abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The terms of the divergence without second derivatives are quadratic. -/
private theorem outwardFoliation_lower_le {A : Fin 4 → Fin 4 → ℝ}
    {dA : Fin 4 → Fin 4 → Fin 4 → ℝ} {X p : Fin 4 → ℝ} {dX : Fin 4 → Fin 4 → ℝ} {w M q : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (hdA : ∀ k i j, |dA k i j| ≤ M) (hX : ∀ i, |X i| ≤ M)
    (hdX : ∀ k i, |dX k i| ≤ M) (hp : ∀ i, |p i| ≤ q) (hw : |w| ≤ q) (hM : 1 ≤ M) :
    |∑ i, (2 * ((∑ j, dA i i j * p j) * (∑ k, X k * p k) +
          (∑ j, A i j * p j) * (∑ k, dX i k * p k)) -
        (dX i i * (∑ k, ∑ l, A k l * (p k * p l)) +
          X i * (∑ k, ∑ l, dA i k l * (p k * p l))) -
        (dX i i * w ^ 2 + X i * (2 * w * p i)))| ≤ 400 * M ^ 2 * q ^ 2 := by
  have hq : 0 ≤ q := (abs_nonneg _).trans hw
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hquad (B : Fin 4 → Fin 4 → ℝ) (hB : ∀ i j, |B i j| ≤ M) :
      |∑ k, ∑ l, B k l * (p k * p l)| ≤ 4 * (4 * (M * (q * q))) :=
    outwardFoliation_abs_sum_le fun k ↦ outwardFoliation_abs_sum_le fun l ↦
      outwardFoliation_abs_mul_le (hB k l) (outwardFoliation_abs_mul_le (hp k) (hp l))
  have hlin (B : Fin 4 → ℝ) (hB : ∀ i, |B i| ≤ M) : |∑ j, B j * p j| ≤ 4 * (M * q) :=
    outwardFoliation_abs_sum_le fun j ↦ outwardFoliation_abs_mul_le (hB j) (hp j)
  have hterm (i : Fin 4) : |2 * ((∑ j, dA i i j * p j) * (∑ k, X k * p k) +
          (∑ j, A i j * p j) * (∑ k, dX i k * p k)) -
        (dX i i * (∑ k, ∑ l, A k l * (p k * p l)) +
          X i * (∑ k, ∑ l, dA i k l * (p k * p l))) -
        (dX i i * w ^ 2 + X i * (2 * w * p i))| ≤ 100 * M ^ 2 * q ^ 2 := by
    have a₁ := outwardFoliation_abs_mul_le (hlin _ (hdA i i)) (hlin _ hX)
    have a₂ := outwardFoliation_abs_mul_le (hlin _ (hA i)) (hlin _ (hdX i))
    have a₃ := outwardFoliation_abs_mul_le (hdX i i) (hquad _ hA)
    have a₄ := outwardFoliation_abs_mul_le (hX i) (hquad _ (hdA i))
    have a₅ : |dX i i * w ^ 2| ≤ M * (q * q) := by
      rw [sq]; exact outwardFoliation_abs_mul_le (hdX i i) (outwardFoliation_abs_mul_le hw hw)
    have a₆ : |X i * (2 * w * p i)| ≤ M * (2 * (q * q)) := by
      refine outwardFoliation_abs_mul_le (hX i) ?_
      rw [mul_assoc]
      exact outwardFoliation_abs_mul_le (by norm_num) (outwardFoliation_abs_mul_le hw (hp i))
    have hMM : M * (q * q) ≤ M * M * (q * q) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM0 hM) (by positivity)
    rw [abs_le] at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
    constructor <;> nlinarith
  refine (outwardFoliation_abs_sum_le hterm).trans_eq ?_
  ring

/-- Pointwise bounds of the energy current: its time component, its flux
through the levels and its divergence. -/
private theorem outwardFoliation_current_bounds {A : Fin 4 → Fin 4 → ℝ}
    {dA : Fin 4 → Fin 4 → Fin 4 → ℝ} {X p ν b G D : Fin 4 → ℝ} {dX H : Fin 4 → Fin 4 → ℝ}
    {w c N q e f F μ : ℝ} (hsymm : ∀ i j, A i j = A j i) (hHs : ∀ i j, H i j = H j i)
    (hA : ∀ i j, |A i j| ≤ N) (hdA : ∀ k i j, |dA k i j| ≤ N) (hX : ∀ i, |X i| ≤ N)
    (hdX : ∀ k i, |dX k i| ≤ N) (hb : ∀ i, |b i| ≤ N) (hc : |c| ≤ N)
    (hp : ∀ i, |p i| ≤ q) (hw : |w| ≤ q) (hN : 1 ≤ N) (hq2 : q ^ 2 = e)
    (he : e = w ^ 2 + ∑ i, p i ^ 2)
    (hf : f = (∑ i, ∑ j, A i j * H i j) + (∑ i, b i * p i) + c * w) (hF : f ^ 2 ≤ F)
    (hXdef : ∀ i, X i = ∑ j, A i j * ν j)
    (hG : ∀ i, G i = 2 * ((∑ j, A i j * p j) * (∑ k, X k * p k)) -
      X i * (∑ k, ∑ m, A k m * (p k * p m)) - X i * (w * w))
    (hD : ∀ i, D i = (2 * ((∑ j, (dA i i j * p j + A i j * H i j)) * (∑ k, X k * p k) +
        (∑ j, A i j * p j) * (∑ k, (dX i k * p k + X k * H i k))) -
      (dX i i * (∑ k, ∑ l, A k l * (p k * p l)) +
        X i * (∑ k, ∑ l, (dA i k l * (p k * p l) +
          A k l * (H i k * p l + p k * H i l))))) -
      (dX i i * w ^ 2 + X i * (2 * w * p i)))
    (htime : ∑ i, ∑ j, A i j * ν i * ν j ≤ -μ)
    (hcoer : μ * ∑ i, p i ^ 2 ≤ 2 * (∑ i, ∑ j, A i j * ν i * p j) ^ 2 -
      (∑ i, ∑ j, A i j * ν i * ν j) * ∑ i, ∑ j, A i j * p i * p j) :
    |G 0| ≤ 100 * N ^ 2 * e ∧ μ * e ≤ ∑ i, ν i * G i ∧ ∑ i, D i ≤ 500 * N ^ 2 * (e + F) := by
  have hq : 0 ≤ q := (abs_nonneg _).trans hw
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hXp : |∑ k, X k * p k| ≤ 4 * (N * q) := outwardFoliation_abs_sum_le fun k ↦
    outwardFoliation_abs_mul_le (hX k) (hp k)
  have hee : N ^ 2 * e = N * N * (q * q) := by rw [← hq2]; ring
  have hpos : 0 ≤ N * N * (q * q) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : |∑ j, A 0 j * p j| ≤ 4 * (N * q) := outwardFoliation_abs_sum_le fun k ↦
      outwardFoliation_abs_mul_le (hA 0 k) (hp k)
    have h₂ := outwardFoliation_abs_mul_le h₁ hXp
    have h₃ : |∑ k, ∑ m, A k m * (p k * p m)| ≤ 4 * (4 * (N * (q * q))) :=
      outwardFoliation_abs_sum_le fun k ↦ outwardFoliation_abs_sum_le fun m ↦
        outwardFoliation_abs_mul_le (hA k m) (outwardFoliation_abs_mul_le (hp k) (hp m))
    have h₄ := outwardFoliation_abs_mul_le (hX 0) h₃
    have h₅ := outwardFoliation_abs_mul_le (hX 0) (outwardFoliation_abs_mul_le hw hw)
    have h₆ : N * (q * q) ≤ N * N * (q * q) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN0 hN) (by positivity)
    rw [hG, mul_assoc 100, hee]
    generalize (∑ j, A 0 j * p j) * (∑ k, X k * p k) = t₁ at h₂ ⊢
    generalize X 0 * (∑ k, ∑ m, A k m * (p k * p m)) = t₂ at h₄ ⊢
    generalize X 0 * (w * w) = t₃ at h₅ ⊢
    rw [show 4 * (N * q) * (4 * (N * q)) = 16 * (N * N * (q * q)) by ring] at h₂
    rw [show N * (4 * (4 * (N * (q * q)))) = 16 * (N * N * (q * q)) by ring] at h₄
    rw [show N * (q * q) = N * (q * q) from rfl] at h₅
    rw [show N * (q * q) = N * (q * q) from rfl] at h₆
    rw [abs_le] at h₂ h₄ h₅ ⊢
    constructor <;> linarith [h₂.1, h₂.2, h₄.1, h₄.2, h₅.1, h₅.2]
  · have h₁ : ∑ i, ν i * ∑ j, A i j * p j = ∑ k, X k * p k := by
      simp only [hXdef, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsymm i j]; ring
    have h₂ : ∑ i, ν i * X i = ∑ i, ∑ j, A i j * ν i * ν j := by
      simp only [hXdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h₃ : ∑ i, ∑ j, A i j * ν i * p j = ∑ k, X k * p k := by
      rw [← h₁]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h₆ : ∑ k, ∑ m, A k m * (p k * p m) = ∑ k, ∑ m, A k m * p k * p m :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h₄ : ∑ i, ν i * G i = 2 * (∑ k, X k * p k) ^ 2 -
        (∑ i, ∑ j, A i j * ν i * ν j) * (∑ k, ∑ m, A k m * p k * p m) -
        (∑ i, ∑ j, A i j * ν i * ν j) * w ^ 2 := by
      rw [← h₂, ← h₆]
      calc _ = ∑ i, (2 * (∑ k, X k * p k) * (ν i * ∑ j, A i j * p j) -
            ν i * X i * (∑ k, ∑ m, A k m * (p k * p m)) -
            ν i * X i * w ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
              rw [hG]
              ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.sum_mul, h₁]
          ring
    rw [h₃] at hcoer
    rw [h₄, he, mul_add]
    have h₇ : μ * w ^ 2 ≤ -(∑ i, ∑ j, A i j * ν i * ν j) * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · rw [Finset.sum_congr rfl fun i _ ↦ hD i,
      outwardFoliation_divergence_identity A dA X p dX H w hsymm hHs]
    have hlow := (le_abs_self _).trans
      (outwardFoliation_lower_le (w := w) hA hdA hX hdX hp hw hN)
    have hprin : |∑ i, ∑ j, A i j * H i j| ≤ |f| + 5 * (N * q) := by
      have h₂ : |∑ i, b i * p i| ≤ 4 * (N * q) := outwardFoliation_abs_sum_le fun k ↦
        outwardFoliation_abs_mul_le (hb k) (hp k)
      have h₃ : |c * w| ≤ N * q := outwardFoliation_abs_mul_le hc hw
      have h₁ : ∑ i, ∑ j, A i j * H i j = f - ∑ i, b i * p i - c * w := by
        rw [hf]
        ring
      rw [h₁]
      have := abs_sub (f - ∑ i, b i * p i) (c * w)
      have := abs_sub f (∑ i, b i * p i)
      linarith
    have h₂ : 2 * (∑ i, ∑ j, A i j * H i j) * (∑ k, X k * p k) ≤
        2 * ((|f| + 5 * (N * q)) * (4 * (N * q))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (outwardFoliation_abs_mul_le hprin hXp)) two_pos.le
    refine (add_le_add h₂ hlow).trans ?_
    have hF0 : 0 ≤ F := (sq_nonneg f).trans hF
    have h₃ : 2 * (|f| * (N * q)) ≤ f ^ 2 + (N * q) ^ 2 := by
      nlinarith [sq_nonneg (|f| - N * q), sq_abs f]
    have h₄ : (N * q) ^ 2 = N ^ 2 * e := by rw [mul_pow, hq2]
    have h₆ : F ≤ N ^ 2 * F := le_mul_of_one_le_left hF0 (one_le_pow₀ hN)
    have h₇ : 0 ≤ N ^ 2 * e := by rw [hee]; exact hpos
    have h₉ : 2 * ((|f| + 5 * (N * q)) * (4 * (N * q))) + 400 * N ^ 2 * q ^ 2 =
        4 * (2 * (|f| * (N * q))) + 440 * (N ^ 2 * e) := by rw [← h₄]; ring
    rw [h₉, mul_assoc 500, mul_add]
    rw [h₄] at h₃
    linarith

/-- Assembly of the pointwise inequality from the weight and the current. -/
private theorem outwardFoliation_assemble {κ κ' θ θ' l μ e F N G₀ S D : ℝ} (hκ : 0 ≤ κ)
    (hθ : 0 ≤ θ) (hκ' : |κ'| ≤ κ) (hθ' : θ' ≤ -l * θ) (hl : 0 ≤ l) (hμ : 0 ≤ μ) (he : 0 ≤ e)
    (hF : 0 ≤ F) (hG : |G₀| ≤ 100 * N ^ 2 * e) (hS : μ * e ≤ S)
    (hD : D ≤ 500 * N ^ 2 * (e + F)) :
    κ' * θ * G₀ + κ * θ' * S + κ * θ * D ≤
      1000 * N ^ 2 * (κ * θ * e + κ * θ * F) - l * μ * (κ * θ * e) := by
  have hS0 : 0 ≤ S := (mul_nonneg hμ he).trans hS
  have p₁ : κ' * θ * G₀ ≤ κ * θ * (100 * N ^ 2 * e) :=
    (le_abs_self _).trans (outwardFoliation_abs_mul_le (outwardFoliation_abs_mul_le
      hκ' (abs_of_nonneg hθ).le) hG)
  have p₂ : κ * θ' * S ≤ -(l * μ * (κ * θ * e)) := by
    calc κ * θ' * S ≤ κ * (-l * θ) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ' hκ) hS0
      _ = -(κ * (l * θ) * S) := by ring
      _ ≤ -(κ * (l * θ) * (μ * e)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hS (by positivity))
      _ = _ := by ring
  have p₃ : κ * θ * D ≤ κ * θ * (500 * N ^ 2 * (e + F)) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have p₄ : 0 ≤ κ * θ * (N ^ 2 * e) := by positivity
  have p₅ : 0 ≤ κ * θ * (N ^ 2 * F) := by positivity
  linarith

end Algebra

/-- The energy density of a function with its first derivatives. -/
@[expose] def outwardFoliationDensity (w : ST → ℝ) (z : ST) : ℝ := w z ^ 2 + ∑ i, ∂ i w z ^ 2

theorem outwardFoliationDensity_nonneg (w : ST → ℝ) (z : ST) : 0 ≤ outwardFoliationDensity w z :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A second-order operator in the Cartesian directions of the time line. -/
@[expose] def outwardFoliationOperator (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ)
    (c : ST → ℝ) (u : ST → ℝ) (z : ST) : ℝ :=
  (∑ i, ∑ j, a i j z * ∂ i (∂ j u) z) + (∑ i, b i z * ∂ i u z) + c z * u z

/-- The covector `d‖y‖²`. -/
@[expose] def outwardFoliationCovector (i : Fin 4) (z : ST) : ℝ :=
  2 * ⟪z.2, (spacetimeBasisDirection i).2⟫_ℝ

/-- The spatial weight of the energy inequality. -/
@[expose] def outwardFoliationSpaceWeight (l : ℝ) (χ : ℝ → ℝ) (y : Space) : ℝ :=
  Real.exp (-(l * ‖y‖ ^ 2)) * χ (‖y‖ ^ 2)

private theorem outwardFoliation_norm_direction_snd (i : Fin 4) :
    ‖(spacetimeBasisDirection i).2‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [spacetimeBasisDirection_zero]
  · rw [spacetimeBasisDirection_succ]
    simp

private theorem outwardFoliation_abs_direction_fst (i : Fin 4) :
    |(spacetimeBasisDirection i).1| ≤ 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [spacetimeBasisDirection_zero]
  · rw [spacetimeBasisDirection_succ]
    simp

private theorem outwardFoliation_partial_covector (k i : Fin 4) (z : ST) :
    ∂ k (outwardFoliationCovector i) z =
      2 * ⟪(spacetimeBasisDirection k).2, (spacetimeBasisDirection i).2⟫_ℝ := by
  have h : HasFDerivAt (outwardFoliationCovector i)
      ((2 : ℝ) • ((innerSL ℝ (spacetimeBasisDirection i).2).comp
        (ContinuousLinearMap.snd ℝ ℝ Space))) z := by
    have h₁ := ((2 : ℝ) • ((innerSL ℝ (spacetimeBasisDirection i).2).comp
      (ContinuousLinearMap.snd ℝ ℝ Space))).hasFDerivAt (x := z)
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    simp [outwardFoliationCovector, real_inner_comm]
  rw [spacetimeBasisPartial, h.fderiv]
  simp [real_inner_comm]

theorem outwardFoliationTame_covector (R : ℝ) (i : Fin 4) :
    OutwardFoliationTame R (outwardFoliationCovector i) := by
  refine ⟨contDiff_const.mul (contDiff_snd.inner ℝ contDiff_const), 2 * R + 2, fun z hz ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · rw [outwardFoliationCovector, abs_mul, abs_two]
    have := (abs_real_inner_le_norm z.2 (spacetimeBasisDirection i).2).trans
      (mul_le_mul hz (outwardFoliation_norm_direction_snd i) (norm_nonneg _)
        ((norm_nonneg _).trans hz))
    linarith
  · rw [outwardFoliation_partial_covector, abs_mul, abs_two]
    have := (abs_real_inner_le_norm (spacetimeBasisDirection k).2
      (spacetimeBasisDirection i).2).trans (mul_le_mul (outwardFoliation_norm_direction_snd k)
        (outwardFoliation_norm_direction_snd i) (norm_nonneg _) zero_le_one)
    have : 0 ≤ R := (norm_nonneg _).trans hz
    linarith

/-- The derivative of the weight: a time part of size at most the weight and a
multiple of `d‖y‖²` with coefficient at most `-l` times the weight. -/
private theorem outwardFoliation_weight_partial {l ε : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (i : Fin 4) (z : ST) :
    ∂ i (fun z : ST ↦ outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight l χ z.2) z =
      deriv (outwardFoliationTimeWeight ε) z.1 * outwardFoliationSpaceWeight l χ z.2 *
        (spacetimeBasisDirection i).1 +
      outwardFoliationTimeWeight ε z.1 * (-l * outwardFoliationSpaceWeight l χ z.2 +
        Real.exp (-(l * ‖z.2‖ ^ 2)) * deriv χ (‖z.2‖ ^ 2)) * outwardFoliationCovector i z := by
  have hκ : HasFDerivAt (fun z : ST ↦ outwardFoliationTimeWeight ε z.1)
      (deriv (outwardFoliationTimeWeight ε) z.1 • ContinuousLinearMap.fst ℝ ℝ Space) z :=
    (((contDiff_outwardFoliationTimeWeight ε (n := 1)).differentiable (by simp) _).hasDerivAt
      ).comp_hasFDerivAt z hasFDerivAt_fst
  have hθ : HasDerivAt (fun r : ℝ ↦ Real.exp (-(l * r)) * χ r)
      (Real.exp (-(l * ‖z.2‖ ^ 2)) * (-(l * 1)) * χ (‖z.2‖ ^ 2) +
        Real.exp (-(l * ‖z.2‖ ^ 2)) * deriv χ (‖z.2‖ ^ 2)) (‖z.2‖ ^ 2) :=
    (((hasDerivAt_id _).const_mul l).neg.exp).mul ((hχ.differentiable (by simp) _).hasDerivAt)
  have hr : HasFDerivAt (fun z : ST ↦ ‖z.2‖ ^ 2) _ z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  have hs := HasDerivAt.comp_hasFDerivAt z hθ hr
  have h :HasFDerivAt (fun z : ST ↦ outwardFoliationTimeWeight ε z.1 *
    outwardFoliationSpaceWeight l χ z.2) _ z := hκ.mul hs
  rw [spacetimeBasisPartial, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
    outwardFoliationSpaceWeight, outwardFoliationCovector, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone: the weighted energy inequality
for the operator with principal part `a`, uniformly in the time weight, in the cutoff `χ` at the
outer sphere and in `l ≥ 0`. The constant depends only on the coefficient bound `M` and the outer
radius `R`. -/
theorem exists_outwardFoliation_energy_inequality {M R : ℝ} (hM : 1 ≤ M) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ) (c : ST → ℝ) (s μ : ℝ),
      0 ≤ μ → (∀ i j, OutwardFoliationTame R (a i j)) → (∀ i j z, a i j z = a j i z) →
      (∀ z : ST, s ≤ ‖z.2‖ → ‖z.2‖ ≤ R → (∀ i j, |a i j z| ≤ M ∧ ∀ k, |∂ k (a i j) z| ≤ M) ∧
        (∀ i, |b i z| ≤ M) ∧ |c z| ≤ M ∧
        (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z ≤ -μ) ∧
        ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
          2 * (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * p j) ^ 2 -
            (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z) *
              ∑ i, ∑ j, a i j z * p i * p j) →
      ∀ (ε l : ℝ) (χ : ℝ → ℝ), 0 < ε → ε ≤ 1 → 0 ≤ l → ContDiff ℝ 1 χ → (∀ r, 0 ≤ χ r) →
      (∀ r, deriv χ r ≤ 0) → (∀ r, R ^ 2 ≤ r → χ r = 0) →
      ∀ w : ST → ℝ, ContDiff ℝ 2 w → OutwardFoliationTame R w →
      (∀ i, OutwardFoliationTame R (∂ i w)) → (∀ z : ST, ‖z.2‖ < s → w z = 0) →
      let Φ : ST → ℝ := fun z ↦
        outwardFoliationTimeWeight ε z.1 * outwardFoliationSpaceWeight l χ z.2
      ∀ F : ST → ℝ, Continuous F → (∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |F z| ≤ B) →
      (∀ z : ST, s ≤ ‖z.2‖ → ‖z.2‖ < R →
        (outwardFoliationOperator a b c w z) ^ 2 ≤ F z) → (∀ z, 0 ≤ F z) →
      l * μ * ∫ z, Φ z * outwardFoliationDensity w z ≤
        C * ((∫ z, Φ z * outwardFoliationDensity w z) + ∫ z, Φ z * F z) := by
  set N : ℝ := 4 * (M * (2 * R + 2)) + 4 * (M * (2 * R + 2)) with hN
  have hMN : M ≤ N := by nlinarith
  have hN1 : 1 ≤ N := hM.trans hMN
  have hN0 : 0 < N := by linarith
  refine ⟨1000 * N ^ 2, by positivity, ?_⟩
  intro a b c s μ hμ hat hsymm hreg ε l χ hε hε₁ hl hχ hχ0 hχd hχR w hw hwt hwd hw0 Φ F hF hFb hFP hF0
  set ν := outwardFoliationCovector with hν
  let X (i : Fin 4) (z : ST) : ℝ := ∑ j, a i j z * ν j z
  have hXt (i) : OutwardFoliationTame R (X i) :=
    outwardFoliationTame_sum _ fun j _ ↦ (hat i j).mul (outwardFoliationTame_covector R j)
  let J (i : Fin 4) (z : ST) : ℝ := 2 * ((∑ j, a i j z * ∂ j w z) * (∑ k, X k z * ∂ k w z)) -
    X i z * (∑ k, ∑ m, a k m z * (∂ k w z * ∂ m w z)) - X i z * (w z * w z)
  have hlin (g : Fin 4 → ST → ℝ) (hg : ∀ i, OutwardFoliationTame R (g i)) :
      OutwardFoliationTame R fun z ↦ ∑ j, g j z * ∂ j w z :=
    outwardFoliationTame_sum _ fun j _ ↦ (hg j).mul (hwd j)
  have hquadt : OutwardFoliationTame R fun z ↦ ∑ k, ∑ m, a k m z * (∂ k w z * ∂ m w z) :=
    outwardFoliationTame_sum _ fun k _ ↦ outwardFoliationTame_sum _ fun m _ ↦
      (hat k m).mul ((hwd k).mul (hwd m))
  have hJt (i) : OutwardFoliationTame R (J i) :=
    (((outwardFoliationTame_const 2).mul ((hlin _ (hat i)).mul (hlin _ hXt))).sub
      ((hXt i).mul hquadt)).sub ((hXt i).mul (hwt.mul hwt))
  -- the weight
  have hθ0 (y : Space) : 0 ≤ outwardFoliationSpaceWeight l χ y :=
    mul_nonneg (Real.exp_pos _).le (hχ0 _)
  have hΦ0 (z : ST) : 0 ≤ Φ z := mul_nonneg (outwardFoliationTimeWeight_pos _ _).le (hθ0 _)
  have hΦs : ContDiff ℝ 1 Φ := by
    refine ((contDiff_outwardFoliationTimeWeight ε).comp contDiff_fst).mul ?_
    have h₁ : ContDiff ℝ 1 fun z : ST ↦ ‖z.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
    exact (Real.contDiff_exp.comp (contDiff_const.mul h₁).neg).mul (hχ.comp h₁)
  have hΦR (z : ST) (hz : R ≤ ‖z.2‖) : Φ z = 0 := by
    have : χ (‖z.2‖ ^ 2) = 0 := hχR _ (pow_le_pow_left₀ hR.le hz 2)
    simp only [Φ, outwardFoliationSpaceWeight, this, mul_zero]
  have hθb : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Space, ‖y‖ ≤ R → outwardFoliationSpaceWeight l χ y ≤ B ∧
      |-l * outwardFoliationSpaceWeight l χ y + Real.exp (-(l * ‖y‖ ^ 2)) * deriv χ (‖y‖ ^ 2)| ≤
        B := by
    have hr : Continuous fun y : Space ↦ ‖y‖ ^ 2 := by fun_prop
    have h₁ : Continuous (outwardFoliationSpaceWeight l χ) :=
      (Real.continuous_exp.comp (continuous_const.mul hr).neg).mul (hχ.continuous.comp hr)
    have h₂ : Continuous fun y : Space ↦ -l * outwardFoliationSpaceWeight l χ y +
        Real.exp (-(l * ‖y‖ ^ 2)) * deriv χ (‖y‖ ^ 2) :=
      (continuous_const.mul h₁).add ((Real.continuous_exp.comp (continuous_const.mul hr).neg).mul
        ((hχ.continuous_deriv (by simp)).comp hr))
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
      h₁.continuousOn
    obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
      h₂.continuousOn
    refine ⟨|B₁| + |B₂|, by positivity, fun y hy ↦ ⟨?_, ?_⟩⟩
    · exact ((le_abs_self _).trans (hB₁ y (by simpa using hy))).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · exact (hB₂ y (by simpa using hy)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨B, hB0, hB⟩ := hθb
  -- the divergence theorem in each direction
  have hdiv (i : Fin 4) : Integrable (∂ i fun z ↦ Φ z * J i z) ∧
      ∫ z, ∂ i (fun z ↦ Φ z * J i z) z = 0 := by
    obtain ⟨D, hD⟩ := (hJt i).2
    refine integral_partial_eq_zero_of_timeWeight (R := R)
      (B := (B + B * (2 * R + 2)) * |D| + B * |D|) hε.ne' (hΦs.mul (hJt i).1) i
      (fun z hz ↦ ?_) (fun z hz ↦ by rw [hΦR z hz.le, zero_mul])
    have hκ := outwardFoliationTimeWeight_pos ε z.1
    have hD0 := abs_nonneg D
    have h₁ : |J i z| ≤ |D| := ((hD z hz).1).trans (le_abs_self _)
    have h₂ : |∂ i (J i) z| ≤ |D| := ((hD z hz).2 i).trans (le_abs_self _)
    have h₃ : |Φ z| ≤ outwardFoliationTimeWeight ε z.1 * B := by
      rw [abs_of_nonneg (hΦ0 z)]
      exact mul_le_mul_of_nonneg_left (hB z.2 hz).1 hκ.le
    have h₄ : |∂ i Φ z| ≤ outwardFoliationTimeWeight ε z.1 * (B + B * (2 * R + 2)) := by
      rw [show ∂ i Φ z = _ from outwardFoliation_weight_partial hχ i z]
      refine (abs_add_le _ _).trans ?_
      have e₁ := outwardFoliation_abs_mul_le (outwardFoliation_abs_mul_le
        (abs_deriv_outwardFoliationTimeWeight_le hε.le hε₁ z.1)
        ((abs_of_nonneg (hθ0 z.2)).le.trans (hB z.2 hz).1)) (outwardFoliation_abs_direction_fst i)
      have hcov : |outwardFoliationCovector i z| ≤ 2 * R + 2 := by
        rw [outwardFoliationCovector, abs_mul, abs_two]
        have := (abs_real_inner_le_norm z.2 (spacetimeBasisDirection i).2).trans
          (mul_le_mul hz (outwardFoliation_norm_direction_snd i) (norm_nonneg _) hR.le)
        linarith
      have e₂ := outwardFoliation_abs_mul_le (outwardFoliation_abs_mul_le
        (abs_of_pos hκ).le (hB z.2 hz).2) hcov
      linarith
    constructor
    · refine (outwardFoliation_abs_mul_le h₃ h₁).trans ?_
      have : 0 ≤ outwardFoliationTimeWeight ε z.1 * ((B + B * (2 * R + 2)) * |D|) := by positivity
      linarith
    · rw [outwardFoliation_partial_mul (hΦs.differentiable (by simp) z) ((hJt i).differentiableAt z)]
      refine (abs_add_le _ _).trans ?_
      have e₁ := outwardFoliation_abs_mul_le h₄ h₁
      have e₂ := outwardFoliation_abs_mul_le h₃ h₂
      linarith
  -- integrability of the densities
  have hrow (f : ST → ℝ) (hf : Continuous f) (hfb : ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B) :
      Integrable fun z ↦ Φ z * f z := by
    obtain ⟨D, hD⟩ := hfb
    refine integrable_of_outwardFoliationTimeWeight (R := R) (B := B * |D|) hε.ne'
      (hΦs.continuous.mul hf).aestronglyMeasurable (fun z hz ↦ ?_)
      (fun z hz ↦ by rw [hΦR z hz.le, zero_mul])
    have h₃ : |Φ z| ≤ outwardFoliationTimeWeight ε z.1 * B := by
      rw [abs_of_nonneg (hΦ0 z)]
      exact mul_le_mul_of_nonneg_left (hB z.2 hz).1 (outwardFoliationTimeWeight_pos ε z.1).le
    refine (outwardFoliation_abs_mul_le h₃ ((hD z hz).trans (le_abs_self _))).trans_eq ?_
    ring
  have het : OutwardFoliationTame R (outwardFoliationDensity w) := by
    have h := (hwt.mul hwt).add (outwardFoliationTame_sum Finset.univ
      fun i _ ↦ (hwd i).mul (hwd i))
    have he : (fun z ↦ w z * w z + ∑ i, ∂ i w z * ∂ i w z) = outwardFoliationDensity w := by
      funext z
      simp only [outwardFoliationDensity, sq]
    rwa [he] at h
  have hei : Integrable fun z ↦ Φ z * outwardFoliationDensity w z :=
    hrow _ het.1.continuous ⟨_, fun z hz ↦ (het.2.choose_spec z hz).1⟩
  have hFi : Integrable fun z ↦ Φ z * F z := hrow F hF hFb
  -- the pointwise inequality
  have hpoint (z : ST) : ∑ i, ∂ i (fun z ↦ Φ z * J i z) z ≤
      1000 * N ^ 2 * (Φ z * outwardFoliationDensity w z + Φ z * F z) -
        l * μ * (Φ z * outwardFoliationDensity w z) := by
    rcases lt_or_ge ‖z.2‖ s with hz | hz
    · have hwz : w =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with x hx
        exact hw0 x hx
      have hdw : ∀ i, ∂ i w =ᶠ[𝓝 z] fun _ ↦ 0 := fun i ↦ by
        filter_upwards [hwz.eventually_nhds] with x hx
        have hx' : w =ᶠ[𝓝 x] fun _ ↦ 0 := hx
        rw [spacetimeBasisPartial, hx'.fderiv_eq, fderiv_fun_const]
        rfl
      have hJ0 (i) : (fun z ↦ Φ z * J i z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hwz, eventually_all.mpr hdw] with x h₁ h₂
        simp [J, h₁, h₂]
      have h₁ (i) : ∂ i (fun z ↦ Φ z * J i z) z = 0 := by
        rw [spacetimeBasisPartial, (hJ0 i).fderiv_eq, fderiv_fun_const]
        rfl
      have h₂ : outwardFoliationDensity w z = 0 := by
        simp [outwardFoliationDensity, hwz.eq_of_nhds, fun i ↦ (hdw i).eq_of_nhds]
      rw [Finset.sum_eq_zero fun i _ ↦ h₁ i, h₂]
      have := mul_nonneg (hΦ0 z) (hF0 z)
      simp only [mul_zero, zero_add, sub_zero]
      positivity
    rcases lt_or_ge ‖z.2‖ R with hzR | hzR
    swap
    · -- outside the cylinder the weight vanishes to first order
      have hmin : IsLocalMin Φ z := Eventually.of_forall fun x ↦ by
        rw [hΦR z hzR]; exact hΦ0 x
      have h₁ (i) : ∂ i (fun z ↦ Φ z * J i z) z = 0 := by
        rw [outwardFoliation_partial_mul (hΦs.differentiable (by simp) z)
          ((hJt i).differentiableAt z), hΦR z hzR, zero_mul, add_zero, spacetimeBasisPartial,
          hmin.fderiv_eq_zero]
        simp
      rw [Finset.sum_eq_zero fun i _ ↦ h₁ i, hΦR z hzR]
      simp
    obtain ⟨hab, hbb, hcb, htime, hcoer⟩ := hreg z hz hzR.le
    set κ := outwardFoliationTimeWeight ε z.1 with hκdef
    set θ := outwardFoliationSpaceWeight l χ z.2 with hθdef
    have hκ : 0 < κ := outwardFoliationTimeWeight_pos ε z.1
    have hθ : 0 ≤ θ := hθ0 z.2
    set e := outwardFoliationDensity w z with he
    have he0 : 0 ≤ e := outwardFoliationDensity_nonneg w z
    let q := √e
    have hq2 : q ^ 2 = e := Real.sq_sqrt he0
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hwq : |w z| ≤ q := Real.abs_le_sqrt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hpq (i) : |∂ i w z| ≤ q := Real.abs_le_sqrt
      ((Finset.single_le_sum (f := fun i ↦ ∂ i w z ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _)))
    have hνb (j) : |ν j z| ≤ 2 * R + 2 ∧ ∀ k, |∂ k (ν j) z| ≤ 2 * R + 2 := by
      constructor
      · rw [hν, outwardFoliationCovector, abs_mul, abs_two]
        have := (abs_real_inner_le_norm z.2 (spacetimeBasisDirection j).2).trans
          (mul_le_mul hzR.le (outwardFoliation_norm_direction_snd j) (norm_nonneg _) hR.le)
        linarith
      · intro k
        rw [hν, outwardFoliation_partial_covector, abs_mul, abs_two]
        have := (abs_real_inner_le_norm (spacetimeBasisDirection k).2
          (spacetimeBasisDirection j).2).trans (mul_le_mul (outwardFoliation_norm_direction_snd k)
            (outwardFoliation_norm_direction_snd j) (norm_nonneg _) zero_le_one)
        linarith
    have hXb (i) : |X i z| ≤ N := by
      have h : |X i z| ≤ 4 * (M * (2 * R + 2)) := outwardFoliation_abs_sum_le fun j ↦
        outwardFoliation_abs_mul_le (hab i j).1 (hνb j).1
      have : 0 ≤ 4 * (M * (2 * R + 2)) := by positivity
      linarith
    have hdXb (k i) : |∂ k (X i) z| ≤ N := by
      have h₁ : ∂ k (X i) z = ∑ j, (∂ k (a i j) z * ν j z + a i j z * ∂ k (ν j) z) := by
        rw [show X i = fun z ↦ ∑ j, a i j z * ν j z from rfl, outwardFoliation_partial_sum _
          fun j _ ↦ ((hat i j).mul (outwardFoliationTame_covector R j)).differentiableAt z]
        exact Finset.sum_congr rfl fun j _ ↦ outwardFoliation_partial_mul
          ((hat i j).differentiableAt z) ((outwardFoliationTame_covector R j).differentiableAt z)
      rw [h₁]
      refine (outwardFoliation_abs_sum_le (B := M * (2 * R + 2) + M * (2 * R + 2)) fun j ↦
        (abs_add_le _ _).trans (add_le_add
          (outwardFoliation_abs_mul_le ((hab i j).2 k) (hνb j).1)
          (outwardFoliation_abs_mul_le (hab i j).1 ((hνb j).2 k)))).trans_eq ?_
      rw [hN]; ring
    have haN (i j) : |a i j z| ≤ N := (hab i j).1.trans hMN
    -- the derivative of the current
    let H (i j : Fin 4) : ℝ := ∂ i (∂ j w) z
    have hHs (i j) : H i j = H j i := by
      have hf (i j) : H i j = fderiv ℝ (fderiv ℝ w) z (spacetimeBasisDirection i)
          (spacetimeBasisDirection j) := by
        have h₁ : HasFDerivAt (∂ j w) ((ContinuousLinearMap.apply ℝ ℝ
            (spacetimeBasisDirection j)).comp (fderiv ℝ (fderiv ℝ w) z)) z :=
          (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection j)).hasFDerivAt.comp z
            (((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) z).hasFDerivAt
        change fderiv ℝ (∂ j w) z (spacetimeBasisDirection i) = _
        rw [h₁.fderiv]
        rfl
      rw [hf, hf]
      exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    have hdJ (i) : ∂ i (J i) z =
        (2 * ((∑ j, (∂ i (a i j) z * ∂ j w z + a i j z * H i j)) * (∑ k, X k z * ∂ k w z) +
            (∑ j, a i j z * ∂ j w z) * (∑ k, (∂ i (X k) z * ∂ k w z + X k z * H i k))) -
          (∂ i (X i) z * (∑ k, ∑ m, a k m z * (∂ k w z * ∂ m w z)) +
            X i z * (∑ k, ∑ m, (∂ i (a k m) z * (∂ k w z * ∂ m w z) +
              a k m z * (H i k * ∂ m w z + ∂ k w z * H i m))))) -
          (∂ i (X i) z * w z ^ 2 + X i z * (2 * w z * ∂ i w z)) := by
      have d₁ (g : Fin 4 → ST → ℝ) (hg : ∀ i, OutwardFoliationTame R (g i)) :
          ∂ i (fun z ↦ ∑ j, g j z * ∂ j w z) z =
            ∑ j, (∂ i (g j) z * ∂ j w z + g j z * H i j) := by
        rw [outwardFoliation_partial_sum _ fun j _ ↦ ((hg j).mul (hwd j)).differentiableAt z]
        exact Finset.sum_congr rfl fun j _ ↦ outwardFoliation_partial_mul
          ((hg j).differentiableAt z) ((hwd j).differentiableAt z)
      have d₂ : ∂ i (fun z ↦ ∑ k, ∑ m, a k m z * (∂ k w z * ∂ m w z)) z =
          ∑ k, ∑ m, (∂ i (a k m) z * (∂ k w z * ∂ m w z) +
            a k m z * (H i k * ∂ m w z + ∂ k w z * H i m)) := by
        rw [outwardFoliation_partial_sum _ fun k _ ↦ (outwardFoliationTame_sum _ fun m _ ↦
          (hat k m).mul ((hwd k).mul (hwd m))).differentiableAt z]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [outwardFoliation_partial_sum _ fun m _ ↦
          ((hat k m).mul ((hwd k).mul (hwd m))).differentiableAt z]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [outwardFoliation_partial_mul ((hat k m).differentiableAt z)
          (((hwd k).mul (hwd m)).differentiableAt z), outwardFoliation_partial_mul
          ((hwd k).differentiableAt z) ((hwd m).differentiableAt z)]
      have t₁ := (hlin _ (hat i)).mul (hlin _ hXt)
      have t₂ := (hXt i).mul hquadt
      have t₃ := (hXt i).mul (hwt.mul hwt)
      rw [show J i = fun z ↦ 2 * ((∑ j, a i j z * ∂ j w z) * (∑ k, X k z * ∂ k w z)) -
          X i z * (∑ k, ∑ m, a k m z * (∂ k w z * ∂ m w z)) - X i z * (w z * w z) from rfl,
        outwardFoliation_partial_sub
          ((((outwardFoliationTame_const 2).mul t₁).sub t₂).differentiableAt z)
          (t₃.differentiableAt z),
        outwardFoliation_partial_sub (((outwardFoliationTame_const 2).mul t₁).differentiableAt z)
          (t₂.differentiableAt z),
        outwardFoliation_partial_mul ((outwardFoliationTame_const (R := R) 2).differentiableAt z)
          (t₁.differentiableAt z),
        outwardFoliation_partial_const,
        outwardFoliation_partial_mul ((hlin _ (hat i)).differentiableAt z)
          ((hlin _ hXt).differentiableAt z), d₁ _ (hat i), d₁ _ hXt,
        outwardFoliation_partial_mul ((hXt i).differentiableAt z) (hquadt.differentiableAt z), d₂,
        outwardFoliation_partial_mul ((hXt i).differentiableAt z)
          ((hwt.mul hwt).differentiableAt z),
        outwardFoliation_partial_mul (hwt.differentiableAt z) (hwt.differentiableAt z)]
      ring
    obtain ⟨hJ0, hflux, hdivJ⟩ := outwardFoliation_current_bounds (A := fun i j ↦ a i j z)
      (dA := fun k i j ↦ ∂ k (a i j) z) (X := fun i ↦ X i z) (p := fun i ↦ ∂ i w z)
      (ν := fun i ↦ ν i z) (b := fun i ↦ b i z) (G := fun i ↦ J i z)
      (D := fun i ↦ ∂ i (J i) z) (dX := fun k i ↦ ∂ k (X i) z) (H := H) (w := w z) (c := c z)
      (N := N) (q := q) (e := e) (f := outwardFoliationOperator a b c w z) (F := F z) (μ := μ)
      (fun i j ↦ hsymm i j z) hHs haN (fun k i j ↦ ((hab i j).2 k).trans hMN) hXb hdXb
      (fun i ↦ (hbb i).trans hMN) (hcb.trans hMN) hpq hwq hN1 hq2 rfl rfl (hFP z hz hzR)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hdJ htime (hcoer fun i ↦ ∂ i w z)
    -- assembling
    have hprod (i) : ∂ i (fun z ↦ Φ z * J i z) z = ∂ i Φ z * J i z + Φ z * ∂ i (J i) z :=
      outwardFoliation_partial_mul (hΦs.differentiable (by simp) z) ((hJt i).differentiableAt z)
    set θ' := -l * θ + Real.exp (-(l * ‖z.2‖ ^ 2)) * deriv χ (‖z.2‖ ^ 2) with hθ'
    have hθ'le : θ' ≤ -l * θ := by
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(l * ‖z.2‖ ^ 2))).le (hχd (‖z.2‖ ^ 2))
      linarith
    have hweight (i) : ∂ i Φ z = deriv (outwardFoliationTimeWeight ε) z.1 * θ *
        (spacetimeBasisDirection i).1 + κ * θ' * ν i z :=
      outwardFoliation_weight_partial hχ i z
    have htimepart : ∑ i, deriv (outwardFoliationTimeWeight ε) z.1 * θ *
        (spacetimeBasisDirection i).1 * J i z =
        deriv (outwardFoliationTimeWeight ε) z.1 * θ * J 0 z := by
      rw [Fin.sum_univ_succ, spacetimeBasisDirection_zero]
      simp [spacetimeBasisDirection_succ]
    have hsum : ∑ i, ∂ i (fun z ↦ Φ z * J i z) z =
        deriv (outwardFoliationTimeWeight ε) z.1 * θ * J 0 z + κ * θ' * (∑ i, ν i z * J i z) +
          κ * θ * ∑ i, ∂ i (J i) z := by
      rw [← htimepart, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hprod, hweight]
      change _ + κ * θ * _ = _
      ring
    rw [hsum]
    exact outwardFoliation_assemble hκ.le hθ
      (abs_deriv_outwardFoliationTimeWeight_le hε.le hε₁ z.1) hθ'le hl hμ he0 (hF0 z) hJ0 hflux
      hdivJ
  have hint : ∫ z, ∑ i, ∂ i (fun z ↦ Φ z * J i z) z = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hdiv i).1]
    exact Finset.sum_eq_zero fun i _ ↦ (hdiv i).2
  have h₁ : Integrable fun z ↦ 1000 * N ^ 2 * (Φ z * outwardFoliationDensity w z + Φ z * F z) :=
    (hei.add hFi).const_mul _
  have h₂ : Integrable fun z ↦ l * μ * (Φ z * outwardFoliationDensity w z) := hei.const_mul _
  have hle := integral_mono (integrable_finsetSum _ fun i _ ↦ (hdiv i).1) (h₁.sub h₂) hpoint
  have hval : ∫ z, (1000 * N ^ 2 * (Φ z * outwardFoliationDensity w z + Φ z * F z) -
      l * μ * (Φ z * outwardFoliationDensity w z)) =
      1000 * N ^ 2 * ((∫ z, Φ z * outwardFoliationDensity w z) + ∫ z, Φ z * F z) -
        l * μ * ∫ z, Φ z * outwardFoliationDensity w z := by
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, integral_add hei hFi]
  have hle' : ∫ z, ∑ i, ∂ i (fun z ↦ Φ z * J i z) z ≤
      ∫ z, (1000 * N ^ 2 * (Φ z * outwardFoliationDensity w z + Φ z * F z) -
        l * μ * (Φ z * outwardFoliationDensity w z)) := hle
  rw [hint, hval] at hle'
  linarith

end NLW
