module

public import NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear second order readings of a scalar field

Section 6.2: the coefficients of the finite system depend on the comparison potential through its
first and second derivatives at the moving section. Here we record operators which read a field in
this way, with smooth coefficients. They lose two derivatives, and at the points of a compact set
their derivatives through order `k` are bounded by those of the field through order `k + 2` at the
image points, with one constant for all fields.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint

variable {Y A : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A]
  [NormedSpace ℝ A]

/-- An operator from scalar fields to fields with values in `Y` reads two
derivatives at the points `ζ q`: it maps fields of class `C^(k+2)` to fields
of class `C^k`, and at the points `q ∈ S` the derivatives through order `k` are
bounded by the derivatives of the field through order `k + 2` at `ζ q`. -/
structure DampingControlled (k : ℕ) (ζ : P → P) (S : Set P) (T : (P → ℝ) → P → Y) : Prop where
  smooth : ∀ f : P → ℝ, ContDiff ℝ (k + 2 : ℕ) f → ContDiff ℝ k (T f)
  bound : ∃ C ≥ (0 : ℝ), ∀ f : P → ℝ, ContDiff ℝ (k + 2 : ℕ) f → ∀ q ∈ S, ∀ B ≥ (0 : ℝ),
    (∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i f (ζ q)‖ ≤ B) →
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (T f) q‖ ≤ C * B

/-- Composition with a smooth map is bounded at the points of a compact set. -/
private theorem exists_comp_bound {k : ℕ} {ζ : P → P} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hS : IsCompact S) :
    ∃ C ≥ (0 : ℝ), ∀ g : P → Y, ContDiff ℝ k g → ∀ q ∈ S, ∀ B ≥ (0 : ℝ),
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i g (ζ q)‖ ≤ B) →
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q ↦ g (ζ q)) q‖ ≤ C * B := by
  have hb (i : ℕ) : ∃ D, ∀ q ∈ S, ‖iteratedFDeriv ℝ i ζ q‖ ≤ D :=
    hS.exists_bound_of_continuousOn
      ((hζ.of_le (m := i) (by simp)).continuous_iteratedFDeriv le_rfl).continuousOn
  choose D hD using hb
  let Z := 1 + ∑ i ∈ Finset.range (k + 1), |D i|
  have hZ₁ : 1 ≤ Z := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hZ (i : ℕ) (hi : i ≤ k) : |D i| ≤ Z :=
    (Finset.single_le_sum (f := fun i ↦ |D i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ₁
  refine ⟨(k.factorial : ℝ) * Z ^ k, by positivity, fun g hg q hq B hB h i hi ↦ ?_⟩
  have hc := norm_iteratedFDeriv_comp_le (n := i) (N := (i : ℕ∞ω)) (C := B) (D := Z)
    (hg.of_le (by exact_mod_cast hi)) (hζ.of_le (by simp)) le_rfl q
    (fun l hl ↦ h l (hl.trans hi)) (fun l hl hli ↦ by
      refine ((hD l q hq).trans (le_abs_self _)).trans ((hZ l (hli.trans hi)).trans ?_)
      exact le_self_pow₀ hZ₁ (by omega))
  refine (show ‖iteratedFDeriv ℝ i (fun q ↦ g (ζ q)) q‖ ≤ _ from hc).trans ?_
  have h₁ : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
  have h₂ : Z ^ i ≤ Z ^ k := pow_le_pow_right₀ hZ₁ hi
  calc
    _ ≤ (k.factorial : ℝ) * B * Z ^ k :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ hB) h₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- The first derivative of the field at the image points. -/
theorem dampingControlled_fderiv {k : ℕ} {ζ : P → P} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hS : IsCompact S) : DampingControlled k ζ S (fun f q ↦ fderiv ℝ f (ζ q)) where
  smooth f hf := (hf.fderiv_right (m := k) (by exact_mod_cast Nat.le_succ _)).comp
    (hζ.of_le (by simp))
  bound := by
    obtain ⟨C, hC, h⟩ := exists_comp_bound (Y := P →L[ℝ] ℝ) (k := k) hζ hS
    refine ⟨C, hC, fun f hf q hq B hB hf' ↦ h (fderiv ℝ f)
      (hf.fderiv_right (m := k) (by exact_mod_cast Nat.le_succ _)) q hq B hB fun i hi ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hf' (i + 1) (by omega)

/-- The second derivative of the field at the image points. -/
theorem dampingControlled_fderiv₂ {k : ℕ} {ζ : P → P} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hS : IsCompact S) : DampingControlled k ζ S (fun f q ↦ fderiv ℝ (fderiv ℝ f) (ζ q)) where
  smooth f hf := ((hf.fderiv_right (m := (k + 1 : ℕ)) (by exact_mod_cast le_rfl)).fderiv_right
    (m := k) (by exact_mod_cast le_rfl)).comp (hζ.of_le (by simp))
  bound := by
    obtain ⟨C, hC, h⟩ := exists_comp_bound (Y := P →L[ℝ] P →L[ℝ] ℝ) (k := k) hζ hS
    refine ⟨C, hC, fun f hf q hq B hB hf' ↦ h (fderiv ℝ (fderiv ℝ f))
      ((hf.fderiv_right (m := (k + 1 : ℕ)) (by exact_mod_cast le_rfl)).fderiv_right
        (m := k) (by exact_mod_cast le_rfl)) q hq B hB fun i hi ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hf' (i + 1 + 1) (by omega)

variable {k : ℕ} {ζ : P → P} {S : Set P}

/-- Evaluation of a reading with linear values at a smooth field of vectors. -/
theorem DampingControlled.clm_apply {T : (P → ℝ) → P → A →L[ℝ] Y}
    (hT : DampingControlled k ζ S T) (hS : IsCompact S) {v : P → A} (hv : ContDiff ℝ ∞ v) :
    DampingControlled k ζ S (fun f q ↦ T f q (v q)) where
  smooth f hf := (hT.smooth f hf).clm_apply (hv.of_le (by simp))
  bound := by
    obtain ⟨C, hC, h⟩ := hT.bound
    have hb (i : ℕ) : ∃ D, ∀ q ∈ S, ‖iteratedFDeriv ℝ i v q‖ ≤ D :=
      hS.exists_bound_of_continuousOn
        ((hv.of_le (m := i) (by simp)).continuous_iteratedFDeriv le_rfl).continuousOn
    choose D hD using hb
    let Z := ∑ i ∈ Finset.range (k + 1), |D i|
    have hZ₀ : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hZ (i : ℕ) (hi : i ≤ k) : |D i| ≤ Z :=
      Finset.single_le_sum (f := fun i ↦ |D i|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    refine ⟨2 ^ k * (C * Z), by positivity, fun f hf q hq B hB hf' i hi ↦ ?_⟩
    have hf₁ := h f hf q hq B hB hf'
    refine (norm_iteratedFDeriv_clm_apply (𝕜 := ℝ) (n := i) (N := (i : ℕ∞ω))
      ((hT.smooth f hf).of_le (by exact_mod_cast hi)) (hv.of_le (by simp)) q le_rfl).trans ?_
    calc
      _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (C * B * Z) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hf₁ l (hl'.trans hi)) ?_ (norm_nonneg _)
          (mul_nonneg hC hB)) (Nat.cast_nonneg _)
        exact ((hD _ q hq).trans (le_abs_self _)).trans (hZ _ (by omega))
      _ = 2 ^ i * (C * B * Z) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
      _ ≤ 2 ^ k * (C * B * Z) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two hi) (mul_nonneg (mul_nonneg hC hB) hZ₀)
      _ = _ := by ring

/-- A fixed linear map applied to a reading. -/
theorem DampingControlled.clm {T : (P → ℝ) → P → A} (hT : DampingControlled k ζ S T)
    (Q : A →L[ℝ] Y) : DampingControlled k ζ S (fun f q ↦ Q (T f q)) where
  smooth f hf := Q.contDiff.comp (hT.smooth f hf)
  bound := by
    obtain ⟨C, hC, h⟩ := hT.bound
    refine ⟨‖Q‖ * C, by positivity, fun f hf q hq B hB hf' i hi ↦ ?_⟩
    have h₁ := Q.norm_iteratedFDeriv_comp_left (x := q) (n := i) (N := (k : ℕ∞ω))
      (hT.smooth f hf).contDiffAt (by exact_mod_cast hi)
    refine (show ‖iteratedFDeriv ℝ i (fun q ↦ Q (T f q)) q‖ ≤ _ from h₁).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h f hf q hq B hB hf' i hi) (norm_nonneg _)

theorem DampingControlled.add {T T' : (P → ℝ) → P → Y} (hT : DampingControlled k ζ S T)
    (hT' : DampingControlled k ζ S T') : DampingControlled k ζ S (fun f q ↦ T f q + T' f q) where
  smooth f hf := (hT.smooth f hf).add (hT'.smooth f hf)
  bound := by
    obtain ⟨C, hC, h⟩ := hT.bound
    obtain ⟨C', hC', h'⟩ := hT'.bound
    refine ⟨C + C', add_nonneg hC hC', fun f hf q hq B hB hf' i hi ↦ ?_⟩
    have hle : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
    have hc : ContDiffAt ℝ i (T f) q := ((hT.smooth f hf).of_le hle).contDiffAt
    have hc' : ContDiffAt ℝ i (T' f) q := ((hT'.smooth f hf).of_le hle).contDiffAt
    rw [show (fun q ↦ T f q + T' f q) = T f + T' f from rfl, iteratedFDeriv_add_apply hc hc',
      add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h f hf q hq B hB hf' i hi)
      (h' f hf q hq B hB hf' i hi))

theorem DampingControlled.sum {ι : Type} (s : Finset ι) {T : ι → (P → ℝ) → P → Y}
    (hT : ∀ i ∈ s, DampingControlled k ζ S (T i)) :
    DampingControlled k ζ S (fun f q ↦ ∑ i ∈ s, T i f q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun f _ ↦ contDiff_const, 0, le_rfl, fun f _ q _ B hB _ i _ ↦ ?_⟩
    have h : iteratedFDeriv ℝ i (fun _ : P ↦ (0 : Y)) q = 0 := by simp
    rw [h, norm_zero, zero_mul]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))

/-- A scalar reading times a smooth function. -/
theorem DampingControlled.mul_smooth {T : (P → ℝ) → P → ℝ} (hT : DampingControlled k ζ S T)
    (hS : IsCompact S) {v : P → ℝ} (hv : ContDiff ℝ ∞ v) :
    DampingControlled k ζ S (fun f q ↦ T f q * v q) := by
  have h := (hT.clm (ContinuousLinearMap.mul ℝ ℝ)).clm_apply hS hv
  exact h

/-- A scalar reading times a fixed vector. -/
theorem DampingControlled.smul_const {T : (P → ℝ) → P → ℝ} (hT : DampingControlled k ζ S T)
    (v : Y) : DampingControlled k ζ S (fun f q ↦ T f q • v) :=
  hT.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

end NLW
