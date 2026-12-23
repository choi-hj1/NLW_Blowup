module

public import NLW.Acoustic.OuterChartDataApproxCompare
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families with derivatives of polynomial growth in `1 / ε`

Section 3: polynomial bounds are those by `C ε^(-C)`. Families on the bands near an initial section
whose derivatives of each order have such bounds form an algebra which is closed under derivatives.
Their products with factors which are smaller than every power of `ε` are bounded with all
derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {P : Type*} {ε : P → ℝ} {R : ℝ} {Y : P → Set (ℝ × ℝ)} {f g : P → OuterChartPoint → ℝ}

/-- For each order `n` the derivatives through order `n` are at most `C ε^(-a)` on the bands,
with `C` and `a` depending on `n` only. -/
@[expose] def OuterChartBandGrowth (R : ℝ) (ε : P → ℝ) (Y : P → Set (ℝ × ℝ))
    (f : P → OuterChartPoint → ℝ) : Prop :=
  ∀ n, ∃ a : ℕ, OuterChartJetBounded n (fun i ↦ outerChartBand R (Y i))
    (fun i ↦ outerChartBand R (Y i)) fun i q ↦ ε i ^ a * f i q

section Bounded

variable (hY : ∀ i, IsOpen (Y i))
include hY

theorem OuterChartBandBounded.add (hf : OuterChartBandBounded R Y f)
    (hg : OuterChartBandBounded R Y g) : OuterChartBandBounded R Y fun i q ↦ f i q + g i q :=
  fun n ↦ (hf n).add (hg n) (fun i ↦ isOpen_outerChartBand (hY i)) fun _ ↦ subset_rfl

theorem OuterChartBandBounded.mul (hf : OuterChartBandBounded R Y f)
    (hg : OuterChartBandBounded R Y g) : OuterChartBandBounded R Y fun i q ↦ f i q * g i q :=
  fun n ↦ (hf n).mul (hg n) (fun i ↦ isOpen_outerChartBand (hY i)) fun _ ↦ subset_rfl

theorem OuterChartBandBounded.const_mul (hf : OuterChartBandBounded R Y f) {c : P → ℝ} {C : ℝ}
    (hc : ∀ i, |c i| ≤ C) : OuterChartBandBounded R Y fun i q ↦ c i * f i q :=
  fun n ↦ (hf n).const_mul (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) hc

theorem OuterChartBandBounded.sub (hf : OuterChartBandBounded R Y f)
    (hg : OuterChartBandBounded R Y g) : OuterChartBandBounded R Y fun i q ↦ f i q - g i q := by
  have h := hf.add hY (hg.const_mul hY (c := fun _ ↦ -1) (C := 1) fun _ ↦ by simp)
  refine fun n ↦ (h n).congr (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl)
    fun i q _ ↦ ?_
  change f i q - g i q = f i q + -1 * g i q
  ring

theorem OuterChartBandBounded.congr (hf : OuterChartBandBounded R Y f)
    (he : ∀ i, EqOn (g i) (f i) (outerChartBand R (Y i))) : OuterChartBandBounded R Y g :=
  fun n ↦ (hf n).congr (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) he

/-- Derivatives in a bounded family of directions. -/
theorem OuterChartBandBounded.dir (hf : OuterChartBandBounded R Y f) {b : P → OuterChartPoint}
    {D : ℝ} (hb : ∀ i, ‖b i‖ ≤ D) :
    OuterChartBandBounded R Y fun i q ↦ fderiv ℝ (f i) q (b i) := fun n ↦
  (hf (n + 1)).slope.directional (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) b hb

end Bounded

theorem outerChartBandBounded_const {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    OuterChartBandBounded R Y fun i _ ↦ c i := fun _ ↦ OuterChartJetBounded.const hc

theorem OuterChartBandBounded.growth (hf : OuterChartBandBounded R Y f) :
    OuterChartBandGrowth R ε Y f := fun n ↦ ⟨0, by simpa using hf n⟩

namespace OuterChartBandGrowth

variable (hY : ∀ i, IsOpen (Y i)) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
include hY

omit hY in
theorem smooth (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hf : OuterChartBandGrowth R ε Y f) (i : P) :
    ContDiffOn ℝ ∞ (f i) (outerChartBand R (Y i)) := by
  obtain ⟨a, ha⟩ := hf 0
  refine ((contDiffOn_const (c := (ε i ^ a)⁻¹)).mul (ha.1 i)).congr fun q _ ↦ ?_
  exact (inv_mul_cancel_left₀ (pow_ne_zero a (hε i).1.ne') _).symm

include hε

/-- A larger power of `ε` may be used. -/
private theorem raise {n a b : ℕ} (hab : a ≤ b) (hf : OuterChartJetBounded n
    (fun i ↦ outerChartBand R (Y i)) (fun i ↦ outerChartBand R (Y i)) fun i q ↦ ε i ^ a * f i q) :
    OuterChartJetBounded n (fun i ↦ outerChartBand R (Y i)) (fun i ↦ outerChartBand R (Y i))
      fun i q ↦ ε i ^ b * f i q := by
  refine (hf.const_mul (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl)
    (c := fun i ↦ ε i ^ (b - a)) (C := 1) fun i ↦ ?_).congr
      (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) fun i q _ ↦ ?_
  · rw [abs_of_nonneg (pow_nonneg (hε i).1.le _)]
    exact pow_le_one₀ (hε i).1.le (hε i).2
  · change ε i ^ b * f i q = ε i ^ (b - a) * (ε i ^ a * f i q)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]

theorem add (hf : OuterChartBandGrowth R ε Y f) (hg : OuterChartBandGrowth R ε Y g) :
    OuterChartBandGrowth R ε Y fun i q ↦ f i q + g i q := fun n ↦ by
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨b, hb⟩ := hg n
  refine ⟨max a b, ((raise hY hε (le_max_left a b) ha).add (raise hY hε (le_max_right a b) hb)
    (fun i ↦ isOpen_outerChartBand (hY i)) fun _ ↦ subset_rfl).congr
      (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) fun _ _ _ ↦ mul_add _ _ _⟩

omit hε in
theorem mul (hf : OuterChartBandGrowth R ε Y f) (hg : OuterChartBandGrowth R ε Y g) :
    OuterChartBandGrowth R ε Y fun i q ↦ f i q * g i q := fun n ↦ by
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨b, hb⟩ := hg n
  refine ⟨a + b, (ha.mul hb (fun i ↦ isOpen_outerChartBand (hY i)) fun _ ↦ subset_rfl).congr
    (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) fun i q _ ↦ ?_⟩
  dsimp only
  rw [pow_add]
  ring

theorem sub (hf : OuterChartBandGrowth R ε Y f) (hg : OuterChartBandGrowth R ε Y g) :
    OuterChartBandGrowth R ε Y fun i q ↦ f i q - g i q := by
  have h₁ : OuterChartBandGrowth R ε Y fun i q ↦ -1 * g i q :=
    mul hY (outerChartBandBounded_const (c := fun _ : P ↦ (-1 : ℝ)) (C := 1)
      fun _ ↦ by simp).growth hg
  intro n
  obtain ⟨a, ha⟩ := hf.add hY hε h₁ n
  refine ⟨a, ha.congr (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl)
    fun i q _ ↦ ?_⟩
  dsimp only
  ring

omit hε in
theorem congr (hf : OuterChartBandGrowth R ε Y f)
    (he : ∀ i, EqOn (g i) (f i) (outerChartBand R (Y i))) : OuterChartBandGrowth R ε Y g :=
  fun n ↦ (hf n).imp fun _ ha ↦ ha.congr (fun i ↦ isOpen_outerChartBand (hY i))
    (fun _ ↦ subset_rfl) fun i q hq ↦ congrArg (_ * ·) (he i hq)

/-- Derivatives in a bounded family of directions. -/
theorem dir (hf : OuterChartBandGrowth R ε Y f) {b : P → OuterChartPoint} {D : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ D) : OuterChartBandGrowth R ε Y fun i q ↦ fderiv ℝ (f i) q (b i) := by
  intro n
  obtain ⟨a, ha⟩ := hf (n + 1)
  refine ⟨a, (ha.slope.directional (fun i ↦ isOpen_outerChartBand (hY i))
    (fun _ ↦ subset_rfl) b hb).congr (fun i ↦ isOpen_outerChartBand (hY i))
      (fun _ ↦ subset_rfl) fun i q hq ↦ ?_⟩
  have h₁ := ((hf.smooth hε i).contDiffAt
    ((isOpen_outerChartBand (hY i)).mem_nhds hq)).differentiableAt (by simp)
  exact (DFunLike.congr_fun (fderiv_const_mul h₁ (ε i ^ a)) (b i)).symm

/-- A family with polynomial growth times a factor smaller than every power of `ε` is
bounded with all derivatives. -/
theorem small (hf : OuterChartBandGrowth R ε Y f) {c : P → ℝ}
    (hc : ∀ a : ℕ, ∃ C, ∀ i, |c i| ≤ C * ε i ^ a) :
    OuterChartBandBounded R Y fun i q ↦ c i * f i q := by
  intro n
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨C, hC⟩ := hc a
  refine (ha.const_mul (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl)
    (c := fun i ↦ c i / ε i ^ a) (C := C) fun i ↦ ?_).congr
      (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) fun i q _ ↦ ?_
  · have h₁ := pow_pos (hε i).1 a
    rw [abs_div, abs_of_pos h₁, div_le_iff₀ h₁]
    exact hC i
  · have h₁ := (pow_pos (hε i).1 a).ne'
    dsimp only
    rw [← mul_assoc, div_mul_cancel₀ _ h₁]

end OuterChartBandGrowth

end NLW
