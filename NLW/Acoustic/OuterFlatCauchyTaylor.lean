module

public import NLW.Acoustic.OuterFlatCauchyCone
public import NLW.Acoustic.OuterFlatCauchyLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor polynomials in the slow variables

Lemma B.4(iii), shrinking domains: the extension of the data at a restart uses Taylor polynomials in
the slow variables about the center of a disk, with coefficients depending on the angles. The
remainder and its derivatives are small in powers of the distance to the center.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The slow coordinates relative to `s₀`, made periodic. -/
@[expose] noncomputable def slowOffset (s₀ : ℝ × ℝ) (i : Fin 2) (x : FlatPoint) : ℝ :=
  if i = 0 then flatSaw x.1.1 + (1 / 2 - s₀.1) else flatSaw x.1.2 + (1 / 2 - s₀.2)

/-- The homogeneous Taylor polynomials, not divided by the factorials. -/
@[expose] noncomputable def slowTaylor (s₀ : ℝ × ℝ) : ℕ → (FlatPoint → ℝ) → FlatPoint → ℝ
  | 0, f => fun x ↦ f (s₀, x.2)
  | k + 1, f => fun x ↦ ∑ i, slowOffset s₀ i x * slowTaylor s₀ k (flatWord [Sum.inr i] f) x

/-- The remainder after `n` terms. -/
@[expose] noncomputable def slowRemainder (s₀ : ℝ × ℝ) (n : ℕ) (f : FlatPoint → ℝ) (x : FlatPoint) : ℝ :=
  f x - ∑ k ∈ Finset.range n, ((k.factorial : ℝ))⁻¹ * slowTaylor s₀ k f x

variable {s₀ : ℝ × ℝ} {f : FlatPoint → ℝ}

theorem isFlat_slowOffset (s₀ : ℝ × ℝ) (i : Fin 2) : IsFlat (slowOffset s₀ i) := by
  have h₁ := periodic_flatSaw
  fin_cases i
  · refine ⟨(contDiff_flatSaw.comp (by fun_prop : ContDiff ℝ ∞ fun x : FlatPoint ↦ x.1.1)).add
      contDiff_const, fun l x ↦ ?_⟩
    have := h₁ x.1.1
    rcases l with i | i <;> fin_cases i <;> simp [slowOffset, flatDir, this]
  · refine ⟨(contDiff_flatSaw.comp (by fun_prop : ContDiff ℝ ∞ fun x : FlatPoint ↦ x.1.2)).add
      contDiff_const, fun l x ↦ ?_⟩
    have := h₁ x.1.2
    rcases l with i | i <;> fin_cases i <;> simp [slowOffset, flatDir, this]

theorem slowOffset_eq {x : FlatPoint} (hx : x ∈ flatInner) (i : Fin 2) :
    slowOffset s₀ i x = if i = 0 then x.1.1 - s₀.1 else x.1.2 - s₀.2 := by
  unfold slowOffset
  rw [flatSaw_eq hx.1.le, flatSaw_eq hx.2.le]
  split_ifs <;> ring

private theorem isFlat_base (hf : IsFlat f) (s₀ : ℝ × ℝ) : IsFlat fun x : FlatPoint ↦ f (s₀, x.2) := by
  refine ⟨hf.smooth.comp (by fun_prop), fun l x ↦ ?_⟩
  rcases l with i | i
  · have h := hf.periodic (Sum.inl i) (s₀, x.2)
    have e : ((s₀, (x + flatDir (Sum.inl i)).2) : FlatPoint) = (s₀, x.2) + flatDir (Sum.inl i) := by
      simp [flatDir]
    change f (s₀, (x + flatDir (Sum.inl i)).2) = _
    rw [e, h]
  · simp [flatDir]

theorem isFlat_slowTaylor (s₀ : ℝ × ℝ) (k : ℕ) (hf : IsFlat f) : IsFlat (slowTaylor s₀ k f) := by
  induction k generalizing f with
  | zero => exact isFlat_base hf s₀
  | succ k ih =>
    exact IsFlat.sum _ fun i ↦ (isFlat_slowOffset s₀ i).mul (ih (hf.word [Sum.inr i]))

theorem isFlat_slowRemainder (s₀ : ℝ × ℝ) (n : ℕ) (hf : IsFlat f) : IsFlat (slowRemainder s₀ n f) :=
  hf.sub (IsFlat.sum _ fun k ↦ (isFlat_slowTaylor s₀ k hf).const_mul _)

private theorem word_single_mul {f g : FlatPoint → ℝ} (hf : IsFlat f) (hg : IsFlat g) (l : BootLetter)
    (x : FlatPoint) : flatWord [l] (fun x ↦ f x * g x) x =
      f x * flatWord [l] g x + flatWord [l] f x * g x := by
  rw [flatWord_mul hf hg]
  simp [outerChartSplits]

private theorem offset_angle (i m : Fin 2) (x : FlatPoint) :
    flatWord [Sum.inl m] (slowOffset s₀ i) x = 0 := by
  refine flatWord_single_eq (isFlat_slowOffset s₀ i) _ x ?_
  have e : (fun s : ℝ ↦ slowOffset s₀ i (x + s • flatDir (Sum.inl m))) =
      fun _ ↦ slowOffset s₀ i x := by
    funext s
    simp [slowOffset, flatDir]
  rw [e]
  exact hasDerivAt_const _ _

private theorem offset_slow (i m : Fin 2) {x : FlatPoint} (hx : x ∈ flatInner) :
    flatWord [Sum.inr m] (slowOffset s₀ i) x = if i = m then 1 else 0 := by
  refine flatWord_single_eq (isFlat_slowOffset s₀ i) _ x ?_
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, x + s • flatDir (Sum.inr m) ∈ flatInner := by
    have hc : Continuous fun s : ℝ ↦ x + s • flatDir (Sum.inr m) := by fun_prop
    exact hc.continuousAt.eventually_mem (isOpen_flatInner.mem_nhds (by simpa using hx))
  have hlin : HasDerivAt (fun s : ℝ ↦ (if i = 0 then x.1.1 - s₀.1 else x.1.2 - s₀.2) +
      s * (if i = m then 1 else 0)) (if i = m then 1 else 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (if i = m then (1 : ℝ) else 0)).const_add
      (if i = 0 then x.1.1 - s₀.1 else x.1.2 - s₀.2)
    exact this.congr_deriv (one_mul _)
  refine hlin.congr_of_eventuallyEq (hnear.mono fun s hs ↦ ?_)
  change slowOffset s₀ i (x + s • flatDir (Sum.inr m)) = _
  rw [slowOffset_eq hs]
  fin_cases i <;> fin_cases m <;> simp [flatDir] <;> ring

/-- Derivatives in the angles act on the coefficients. -/
theorem slowTaylor_angle (k : ℕ) (hf : IsFlat f) (m : Fin 2) (x : FlatPoint) :
    flatWord [Sum.inl m] (slowTaylor s₀ k f) x = slowTaylor s₀ k (flatWord [Sum.inl m] f) x := by
  induction k generalizing f with
  | zero =>
    refine flatWord_single_eq (isFlat_base hf s₀) _ x ?_
    have h := hasDerivAt_flatWord hf (Sum.inl m) (s₀, x.2) 0
    rw [zero_smul, add_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change f (s₀, (x + s • flatDir (Sum.inl m)).2) = f ((s₀, x.2) + s • flatDir (Sum.inl m))
    congr 1
    simp [flatDir]
  | succ k ih =>
    have hF (i : Fin 2) := (isFlat_slowOffset s₀ i).mul
      (isFlat_slowTaylor s₀ k (hf.word [Sum.inr i]))
    have e : flatWord [Sum.inl m] (slowTaylor s₀ (k + 1) f) x = ∑ i, flatWord [Sum.inl m]
        (fun x ↦ slowOffset s₀ i x * slowTaylor s₀ k (flatWord [Sum.inr i] f) x) x :=
      congrFun (flatWord_sum _ hF [Sum.inl m]) x
    rw [e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [word_single_mul (isFlat_slowOffset s₀ i) (isFlat_slowTaylor s₀ k (hf.word [Sum.inr i])),
      offset_angle, zero_mul, add_zero, ih (hf.word [Sum.inr i]), flatWord_comm hf]

/-- Derivatives in the slow variables lower the degree. -/
theorem slowTaylor_slow (k : ℕ) (hf : IsFlat f) (m : Fin 2) {x : FlatPoint} (hx : x ∈ flatInner) :
    flatWord [Sum.inr m] (slowTaylor s₀ 0 f) x = 0 ∧
      flatWord [Sum.inr m] (slowTaylor s₀ (k + 1) f) x =
        (k + 1) * slowTaylor s₀ k (flatWord [Sum.inr m] f) x := by
  have hzero {f : FlatPoint → ℝ} (hf : IsFlat f) :
      flatWord [Sum.inr m] (slowTaylor s₀ 0 f) x = 0 := by
    refine flatWord_single_eq (isFlat_base hf s₀) _ x ?_
    have e : (fun s : ℝ ↦ slowTaylor s₀ 0 f (x + s • flatDir (Sum.inr m))) =
        fun _ ↦ f (s₀, x.2) := by
      funext s
      simp [slowTaylor, flatDir]
    exact e ▸ hasDerivAt_const _ _
  refine ⟨hzero hf, ?_⟩
  induction k generalizing f with
  | zero =>
    have hF (i : Fin 2) := (isFlat_slowOffset s₀ i).mul
      (isFlat_slowTaylor s₀ 0 (hf.word [Sum.inr i]))
    have e : flatWord [Sum.inr m] (slowTaylor s₀ (0 + 1) f) x = ∑ i, flatWord [Sum.inr m]
        (fun x ↦ slowOffset s₀ i x * slowTaylor s₀ 0 (flatWord [Sum.inr i] f) x) x :=
      congrFun (flatWord_sum _ hF [Sum.inr m]) x
    rw [e]
    have e₂ (i : Fin 2) : flatWord [Sum.inr m]
        (fun x ↦ slowOffset s₀ i x * slowTaylor s₀ 0 (flatWord [Sum.inr i] f) x) x =
          (if i = m then 1 else 0) * slowTaylor s₀ 0 (flatWord [Sum.inr i] f) x := by
      rw [word_single_mul (isFlat_slowOffset s₀ i) (isFlat_slowTaylor s₀ 0 (hf.word [Sum.inr i])),
        hzero (hf.word [Sum.inr i]), offset_slow i m hx, mul_zero, zero_add]
    simp only [e₂, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
  | succ k ih =>
    have hF (i : Fin 2) := (isFlat_slowOffset s₀ i).mul
      (isFlat_slowTaylor s₀ (k + 1) (hf.word [Sum.inr i]))
    have e : flatWord [Sum.inr m] (slowTaylor s₀ (k + 1 + 1) f) x = ∑ i, flatWord [Sum.inr m]
        (fun x ↦ slowOffset s₀ i x * slowTaylor s₀ (k + 1) (flatWord [Sum.inr i] f) x) x :=
      congrFun (flatWord_sum _ hF [Sum.inr m]) x
    rw [e]
    have e₂ (i : Fin 2) : flatWord [Sum.inr m]
        (fun x ↦ slowOffset s₀ i x * slowTaylor s₀ (k + 1) (flatWord [Sum.inr i] f) x) x =
          (k + 1) * (slowOffset s₀ i x * slowTaylor s₀ k
            (flatWord [Sum.inr i] (flatWord [Sum.inr m] f)) x) +
              (if i = m then 1 else 0) * slowTaylor s₀ (k + 1) (flatWord [Sum.inr i] f) x := by
      rw [word_single_mul (isFlat_slowOffset s₀ i)
        (isFlat_slowTaylor s₀ (k + 1) (hf.word [Sum.inr i])), ih (hf.word [Sum.inr i]),
        offset_slow i m hx, flatWord_comm hf [Sum.inr m] [Sum.inr i]]
      ring
    have e₃ : slowTaylor s₀ (k + 1) (flatWord [Sum.inr m] f) x = ∑ i, slowOffset s₀ i x *
        slowTaylor s₀ k (flatWord [Sum.inr i] (flatWord [Sum.inr m] f)) x := rfl
    simp only [e₂, Finset.sum_add_distrib, ← Finset.mul_sum, ← e₃, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring

/-- The number of slow letters of a word. -/
@[expose] def slowCount : List BootLetter → ℕ
  | [] => 0
  | Sum.inl _ :: w => slowCount w
  | Sum.inr _ :: w => slowCount w + 1

theorem slowCount_le (w : List BootLetter) : slowCount w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih => rcases l with i | i <;> simp only [slowCount, List.length_cons] <;> omega

/-- Derivatives of the remainder are remainders of the derivatives. -/
theorem slowRemainder_word (n : ℕ) (hf : IsFlat f) (w : List BootLetter) :
    EqOn (flatWord w (slowRemainder s₀ n f)) (slowRemainder s₀ (n - slowCount w) (flatWord w f))
      flatInner := by
  have single {f : FlatPoint → ℝ} (hf : IsFlat f) (n : ℕ) (l : BootLetter) {x : FlatPoint}
      (hx : x ∈ flatInner) : flatWord [l] (slowRemainder s₀ n f) x =
        slowRemainder s₀ (n - slowCount [l]) (flatWord [l] f) x := by
    have hF (k : ℕ) := (isFlat_slowTaylor s₀ k hf).const_mul ((k.factorial : ℝ))⁻¹
    have e : flatWord [l] (slowRemainder s₀ n f) x = flatWord [l] f x -
        ∑ k ∈ Finset.range n, ((k.factorial : ℝ))⁻¹ * flatWord [l] (slowTaylor s₀ k f) x := by
      have h₁ := congrFun (flatWord_sub hf (IsFlat.sum (Finset.range n) hF) [l]) x
      have h₂ := congrFun (flatWord_sum (Finset.range n) hF [l]) x
      refine h₁.trans ?_
      rw [h₂]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦
        congrFun (flatWord_const_mul _ (isFlat_slowTaylor s₀ k hf) [l]) x
    rw [e]
    unfold slowRemainder
    rcases l with m | m
    · simp only [slowCount, Nat.sub_zero, slowTaylor_angle _ hf]
    · simp only [slowCount, zero_add]
      congr 1
      rcases n with _ | n
      · simp
      · rw [Finset.sum_range_succ', (slowTaylor_slow 0 hf m hx).1, mul_zero, add_zero,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(slowTaylor_slow k hf m hx).2, Nat.factorial_succ]
        have hk : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        push_cast
        field_simp
  induction w with
  | nil =>
    intro x _
    rfl
  | cons l w ih =>
    intro x hx
    have h₁ := outerChartWord_congr_of_isOpen (δ := flatDir) isOpen_flatInner ih [l] hx
    rw [flatWord_cons, flatWord_cons l w f]
    refine h₁.trans ((single (hf.word w) (n - slowCount w) l hx).trans ?_)
    have e : n - slowCount w - slowCount [l] = n - slowCount (l :: w) := by
      rcases l with i | i <;> simp only [slowCount] <;> omega
    rw [e]

/-- The remainder is small near the center. -/
theorem abs_slowRemainder_le (hs : |s₀.1 - 1 / 2| < 1 / 8 ∧ |s₀.2 - 1 / 2| < 1 / 8) {r M : ℝ}
    (hr : 0 < r) (n : ℕ) (hf : IsFlat f)
    (hM : ∀ w : List BootLetter, slowCount w = n → w.length = n → ∀ x ∈ flatInner,
      planarNormSq (x.1 - s₀) < r ^ 2 → |flatWord w f x| ≤ M) :
    ∀ x ∈ flatInner, planarNormSq (x.1 - s₀) < r ^ 2 → |slowRemainder s₀ n f x| ≤ (2 * r) ^ n * M := by
  induction n generalizing f with
  | zero =>
    intro x hx hxr
    rw [pow_zero, one_mul]
    have := hM [] rfl rfl x hx hxr
    simpa [slowRemainder] using this
  | succ n ih =>
    intro x hx hxr
    -- The segment to the center.
    let v : FlatPoint := (x.1 - s₀, 0)
    let γ : ℝ → FlatPoint := fun τ ↦ (s₀, x.2) + τ • v
    have hγ₁ : γ 1 = x := by
      refine Prod.ext ?_ ?_
      · change s₀ + (1 : ℝ) • (x.1 - s₀) = x.1
        rw [one_smul, add_sub_cancel]
      · change x.2 + (1 : ℝ) • (0 : ℝ × ℝ) = x.2
        rw [smul_zero, add_zero]
    have hslow (τ : ℝ) : (γ τ).1 - s₀ = τ • (x.1 - s₀) := by
      change s₀ + τ • (x.1 - s₀) - s₀ = _
      rw [add_sub_cancel_left]
    have hin (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : γ τ ∈ flatInner ∧
        planarNormSq ((γ τ).1 - s₀) < r ^ 2 := by
      have hconv {a b : ℝ} (ha : |a - 1 / 2| < 1 / 8) (hb : |b - 1 / 2| < 1 / 8) :
          |a + τ * (b - a) - 1 / 2| < 1 / 8 := by
        have e : a + τ * (b - a) - 1 / 2 = (1 - τ) * (a - 1 / 2) + τ * (b - 1 / 2) := by ring
        rw [e]
        have k₁ := abs_lt.mp ha
        have k₂ := abs_lt.mp hb
        rcases hτ.1.eq_or_lt with h | h
        · rw [← h]
          simpa using ha
        · have hτ' := sub_nonneg.mpr hτ.2
          rw [abs_lt]
          have m₁ := mul_le_mul_of_nonneg_left k₁.1.le hτ'
          have m₂ := mul_le_mul_of_nonneg_left k₁.2.le hτ'
          have m₃ := mul_lt_mul_of_pos_left k₂.1 h
          have m₄ := mul_lt_mul_of_pos_left k₂.2 h
          constructor <;> linarith only [m₁, m₂, m₃, m₄]
      refine ⟨⟨hconv hs.1 hx.1, hconv hs.2 hx.2⟩, ?_⟩
      rw [hslow]
      have e : planarNormSq (τ • (x.1 - s₀)) = τ ^ 2 * planarNormSq (x.1 - s₀) := by
        unfold planarNormSq
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e]
      exact (mul_le_of_le_one_left (planarNormSq_nonneg' _)
        (pow_le_one₀ hτ.1 hτ.2)).trans_lt hxr
    have hflat := isFlat_slowRemainder s₀ (n + 1) hf
    let g : ℝ → ℝ := fun τ ↦ slowRemainder s₀ (n + 1) f (γ τ)
    have hd (τ : ℝ) : HasDerivAt g ((x.1 - s₀).1 * flatWord [Sum.inr 0] (slowRemainder s₀ (n + 1) f)
        (γ τ) + (x.1 - s₀).2 * flatWord [Sum.inr 1] (slowRemainder s₀ (n + 1) f) (γ τ)) τ := by
      have k₁ := (hflat.smooth.differentiable (by simp) (γ τ)).hasFDerivAt
      have k₂ : HasDerivAt γ v τ :=
        (((hasDerivAt_id τ).smul_const v).const_add ((s₀, x.2) : FlatPoint)).congr_deriv
          (one_smul ℝ v)
      refine (k₁.comp_hasDerivAt τ k₂).congr_deriv ?_
      have e : v = (x.1 - s₀).1 • flatDir (Sum.inr 0) + (x.1 - s₀).2 • flatDir (Sum.inr 1) := by
        simp [v, flatDir]
        rfl
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    have hb (i : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        |flatWord [Sum.inr i] (slowRemainder s₀ (n + 1) f) (γ τ)| ≤ (2 * r) ^ n * M := by
      obtain ⟨h₁, h₂⟩ := hin τ hτ
      rw [slowRemainder_word (n + 1) hf [Sum.inr i] h₁]
      have e : n + 1 - slowCount [Sum.inr i] = n := by simp [slowCount]
      rw [e]
      refine ih (hf.word [Sum.inr i]) (fun w hw hwl y hy hyr ↦ ?_) _ h₁ h₂
      rw [flatWord_comm hf, ← flatWord_cons]
      exact hM (Sum.inr i :: w) (by simp only [slowCount, hw]) (by simp [hwl]) y hy hyr
    have hc₁ : |(x.1 - s₀).1| ≤ r := abs_le_of_sq_le_sq (by
      have : (x.1 - s₀).1 ^ 2 ≤ planarNormSq (x.1 - s₀) := le_add_of_nonneg_right (sq_nonneg _)
      exact this.trans hxr.le) hr.le
    have hc₂ : |(x.1 - s₀).2| ≤ r := abs_le_of_sq_le_sq (by
      have : (x.1 - s₀).2 ^ 2 ≤ planarNormSq (x.1 - s₀) := le_add_of_nonneg_left (sq_nonneg _)
      exact this.trans hxr.le) hr.le
    have hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(x.1 - s₀).1 * flatWord [Sum.inr 0]
        (slowRemainder s₀ (n + 1) f) (γ τ) + (x.1 - s₀).2 * flatWord [Sum.inr 1]
          (slowRemainder s₀ (n + 1) f) (γ τ)‖ ≤ (2 * r) ^ (n + 1) * M := by
      intro τ hτ
      refine (norm_add_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      have k₁ := mul_le_mul hc₁ (hb 0 τ hτ) (abs_nonneg _) hr.le
      have k₂ := mul_le_mul hc₂ (hb 1 τ hτ) (abs_nonneg _) hr.le
      refine (add_le_add k₁ k₂).trans_eq ?_
      ring
    have h₃ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1) (x := 0)
      (y := 1) (fun τ _ ↦ (hd τ).hasDerivWithinAt) hbd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hz : g 0 = 0 := by
      have hc : ((s₀, x.2) : FlatPoint) ∈ flatInner := hs
      have e : γ 0 = (s₀, x.2) := by
        change ((s₀, x.2) : FlatPoint) + (0 : ℝ) • v = _
        rw [zero_smul, add_zero]
      have hoff (i : Fin 2) : slowOffset s₀ i (s₀, x.2) = 0 := by
        rw [slowOffset_eq hc]
        split_ifs <;> exact sub_self _
      change slowRemainder s₀ (n + 1) f (γ 0) = 0
      rw [e]
      unfold slowRemainder
      rw [Finset.sum_range_succ']
      have hk (k : ℕ) : slowTaylor s₀ (k + 1) f (s₀, x.2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hoff i, zero_mul]
      simp only [hk, mul_zero, Finset.sum_const_zero, zero_add]
      simp [slowTaylor]
    rw [hz, sub_zero] at h₃
    simp only [g, hγ₁, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h₃
    exact h₃

end NLW
