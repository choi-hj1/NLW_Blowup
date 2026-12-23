module

public import NLW.Acoustic.OuterChartDataRepresents

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Torus means of the coefficients with their scaled derivatives

Section 4.4, after (4.21): the means of `c₁⁰` and of `T₁` are `O(ε)`, also after scaled derivatives.
Assuming bounds of the profiles of a higher order, periodicity and phase tubes (and for `T₁` the
slow variation of the mean height), the means divided by `ε` have bounded scaled derivatives.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}

/-- The torus mean of a family with bounded scaled derivatives is again of this kind. The proof goes
through the primitive for `∂_Ω`; `3n + 21` orders of the function are used for `n` orders of the
mean. -/
theorem OuterBounded.mean {f : P → OuterChartPoint → ℝ}
    (hf : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω f) (hp : ∀ i, OuterChartPeriodic (f i))
    (hε : ∀ i, ε i ≠ 0) (hΩ : ∀ i, IsPhaseTube (Ω i)) :
    OuterBounded n ε Ω fun i ↦ outerMean (f i) := by
  let V : InwardTraceParameters := (0, (1 / ((1 : ℕ) : ℝ), √2 / ((1 : ℕ) : ℝ)))
  have h := (hf.primitive hp hε hΩ 1).dir (V := fun _ ↦ V) (C := ∑ j, |outerCoeff V j|)
    fun _ j ↦ Finset.single_le_sum (f := fun j ↦ |outerCoeff V j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
  have e : (fun i ↦ outerMean (f i)) =
      fun i z ↦ f i z - outerDir V (outerPrimitive 1 (ε i) (f i)) z := by
    funext i z
    rw [outerDir_outerPrimitive one_pos (hε i) (hf.1 i) (hp i), sub_sub_cancel]
  rw [e]
  exact (hf.mono (by omega)).sub h

theorem outerMean_mean (f : OuterChartPoint → ℝ) (z : OuterChartPoint) :
    outerMean (outerMean f) z = outerMean f z := angularMean_const (outerMean f z)

/-- The mean of a linear combination. -/
theorem outerMean_linear {f g : OuterChartPoint → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (z : OuterChartPoint) :
    outerMean (fun q ↦ a * f q + b * g q) z = a * outerMean f z + b * outerMean g z := by
  have h := outerMean_add (f := fun q ↦ a * f q) (g := fun q ↦ b * g q)
    (continuous_const.mul hf) (continuous_const.mul hg) z
  rwa [outerMean_const_mul, outerMean_const_mul] at h

theorem outerMean_sum {κ : Type*} (s : Finset κ) {f : κ → OuterChartPoint → ℝ}
    (hf : ∀ k, Continuous (f k)) (z : OuterChartPoint) :
    outerMean (fun q ↦ ∑ k ∈ s, f k q) z = ∑ k ∈ s, outerMean (f k) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact angularMean_const 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [outerMean_add (hf k) (continuous_finsetSum _ fun k _ ↦ hf k), ih]

/-- If `f = g + ε h` with `g` of zero torus mean and `h` in the class, the mean
of `f` divided by `ε` is in the class. -/
theorem OuterBounded.mean_div_of_split {f g h : P → OuterChartPoint → ℝ}
    (hg : ∀ i, Continuous (g i)) (hg₀ : ∀ i z, outerMean (g i) z = 0)
    (hh : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω h) (hp : ∀ i, OuterChartPeriodic (h i))
    (hε : ∀ i, ε i ≠ 0) (hΩ : ∀ i, IsPhaseTube (Ω i))
    (e : ∀ i z, f i z = g i z + ε i * h i z) :
    OuterBounded n ε Ω fun i z ↦ (ε i)⁻¹ * outerMean (f i) z := by
  have hm : (fun i z ↦ (ε i)⁻¹ * outerMean (f i) z) = fun i ↦ outerMean (h i) := by
    funext i z
    have hf : f i = fun q ↦ 1 * g i q + ε i * h i q := funext fun q ↦ by rw [e, one_mul]
    rw [hf, outerMean_linear (hg i) (hh.1 i).continuous, hg₀, mul_zero, zero_add,
      inv_mul_cancel_left₀ (hε i)]
  rw [hm]
  exact hh.mean hp hε hΩ

/-- A derivative in a component of `ε ∇_ω = 𝒦 + ε ∂_ω`. -/
theorem outerDir_lift (F : OuterFrame) (ε : ℝ) (v : Fin 2) (f : OuterChartPoint → ℝ)
    (z : OuterChartPoint) : outerDir (F.Y ε v) f z =
      outerDir (0, F.fast v) f z + ε * outerChartSpace (Sum.inr v) f z := by
  have hv : ((0 : ℝ), F.Y ε v) = (0, (0, F.fast v)) +
      ε • ((0 : ℝ), outerChartDirection (Sum.inr v)) := by
    fin_cases v <;> simp [OuterFrame.Y, outerChartDirection]
  unfold outerDir outerChartSpace inwardTraceDirectional
  rw [hv, map_add, map_smul, smul_eq_mul]

/-- The outgoing profiles are periodic, and the evolution derivative of the torus mean of `Q` is
bounded with its scaled derivatives. For the paper's graph the mean of `Q` is `c₀` plus `ε` times a
function of `y`. -/
structure OuterProfileSlow (n : ℕ) (ε : P → ℝ) (Ω : P → Set OuterChartPoint)
    (O : P → OuterProfile) : Prop where
  Q : ∀ i, OuterChartPeriodic (O i).Q
  r : ∀ i, OuterChartPeriodic (O i).r
  e : ∀ i, OuterChartPeriodic (O i).e
  tube : ∀ i, IsPhaseTube (Ω i)
  slow : OuterBounded n ε Ω fun i ↦ outerMean (outerChartTime (O i).Q)

namespace OuterProfileBounds

variable {O : P → OuterProfile} {F : P → OuterFrame}

/-- The torus mean of `T₁` divided by `ε` has bounded scaled derivatives. -/
theorem bounded_mean_T₁ (h : OuterProfileBounds (n + 1 + 2 * (n + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (n + 1 + 2 * (n + 1 + 9)) ε Ω O) (j : BootLetter) :
    OuterBounded n ε Ω fun i z ↦ (ε i)⁻¹ * outerMean ((O i).T₁ (F i) (ε i) j) z := by
  obtain ⟨C, hC⟩ := h.frame
  have hT (i) := contDiff_outerChartTime (h.Q.1 i)
  let g : P → OuterChartPoint → ℝ := fun i z ↦
    (-(outerCoeff (F i).D j * ε i) * (outerChartTime (O i).Q z +
      (-1) * outerMean (outerChartTime (O i).Q) z)) +
    (-1 / 2) * ∑ v, outerCoeff ((F i).Y (ε i) v) j * outerDir (0, (F i).fast v) (O i).Q z
  let k : P → OuterChartPoint → ℝ := fun i z ↦
    (-outerCoeff (F i).D j) * outerMean (outerChartTime (O i).Q) z +
    (-1 / 2) * ((∑ v, outerCoeff ((F i).Y (ε i) v) j * outerChartSpace (Sum.inr v) (O i).Q z) +
      (O i).d₁ (ε i) z * ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerDir ((F i).Y (ε i) v) (O i).Q z)
  have hc₁ (i) (v : Fin 2) : Continuous fun z ↦ outerCoeff ((F i).Y (ε i) v) j *
      outerDir (0, (F i).fast v) (O i).Q z :=
    continuous_const.mul (contDiff_outerDir (h.Q.1 i) _).continuous
  have hc₂ (i) : Continuous fun z ↦ outerChartTime (O i).Q z +
      (-1) * outerMean (outerChartTime (O i).Q) z :=
    (hT i).continuous.add (continuous_const.mul (hm.slow.1 i).continuous)
  have hc₃ (i) := continuous_finsetSum Finset.univ fun v _ ↦ hc₁ i v
  refine OuterBounded.mean_div_of_split (g := g) (h := k)
    (fun i ↦ (continuous_const.mul (hc₂ i)).add (continuous_const.mul (hc₃ i)))
    (fun i z ↦ ?_) ?_ (fun i ↦ ?_) (fun i ↦ (h.small i).1.ne') hm.tube fun i z ↦ ?_
  · have h₀ : outerMean (fun z ↦ outerChartTime (O i).Q z +
        (-1) * outerMean (outerChartTime (O i).Q) z) z = 0 := by
      have h₁ := outerMean_linear (hT i).continuous (hm.slow.1 i).continuous 1 (-1) z
      simp only [one_mul] at h₁
      rw [h₁, outerMean_mean]
      ring
    have h₁ : outerMean (fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerDir (0, (F i).fast v) (O i).Q z) z = 0 := by
      rw [outerMean_sum _ (hc₁ i)]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [outerMean_const_mul, outerMean_fast (h.Q.1 i) (hm.Q i), mul_zero]
    refine (outerMean_linear (hc₂ i) (hc₃ i) _ _ z).trans ?_
    rw [h₀, h₁, mul_zero, mul_zero, add_zero]
  · have hhalf : ∀ i : P, |(fun _ ↦ (-1 / 2 : ℝ)) i| ≤ 1 / 2 := fun _ ↦ by norm_num
    have h₁ := hm.slow.const_mul (c := fun i ↦ -outerCoeff (F i).D j) (C := C) fun i ↦ by
      rw [abs_neg]
      exact (hC i j).1
    have h₂ := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ fun v : Fin 2 ↦
      ((h.Q.space (Sum.inr v)).mono (show n + 1 + 2 * (n + 1 + 9) ≤ _ by omega)).const_mul
        fun i ↦ (hC i j).2 v
    have h₃ := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ fun v : Fin 2 ↦
      ((h.slope_space v).mono (show n + 1 + 2 * (n + 1 + 9) ≤ _ by omega)).const_mul
        fun i ↦ (hC i j).2 v
    exact h₁.add ((h₂.add ((h.bounded_d₁.mono (by omega)).mul h₃)).const_mul hhalf)
  · have hd : OuterChartPeriodic ((O i).d₁ (ε i)) :=
      ((hm.Q i).directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ))
        fun a _ ↦ -(ε i * a)
    have hmean : OuterChartPeriodic (outerMean (outerChartTime (O i).Q)) :=
      ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    have h₂ : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerChartSpace (Sum.inr v) (O i).Q z := OuterChartPeriodic.sum _ fun v ↦
      ((hm.Q i).directional (0, outerChartDirection (Sum.inr v))).map₂
        (outerChartPeriodic_const (0 : ℝ)) fun b _ ↦ outerCoeff ((F i).Y (ε i) v) j * b
    have h₃ : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerDir ((F i).Y (ε i) v) (O i).Q z := OuterChartPeriodic.sum _ fun v ↦
      ((hm.Q i).directional (0, (F i).Y (ε i) v)).map₂ (outerChartPeriodic_const (0 : ℝ))
        fun b _ ↦ outerCoeff ((F i).Y (ε i) v) j * b
    exact (hmean.map₂ h₂ fun a b ↦ (a, b)).map₂ (hd.map₂ h₃ (· * ·)) fun a b ↦
      (-outerCoeff (F i).D j) * a.1 + (-1 / 2) * (a.2 + b)
  · have hs : ∑ v, outerCoeff ((F i).Y (ε i) v) j * outerDir ((F i).Y (ε i) v) (O i).Q z =
        (∑ v, outerCoeff ((F i).Y (ε i) v) j * outerDir (0, (F i).fast v) (O i).Q z) +
          ε i * ∑ v, outerCoeff ((F i).Y (ε i) v) j *
            outerChartSpace (Sum.inr v) (O i).Q z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [outerDir_lift]; ring
    have hd : (O i).d₁ (ε i) z = -(ε i * outerChartTime (O i).Q z) := rfl
    simp only [OuterProfile.T₁, OuterProfile.d, g, k]
    rw [hd]
    linear_combination (-1 / 2) * hs

/-- The torus mean of `c₁⁰` divided by `ε` has bounded scaled derivatives. -/
theorem bounded_mean_reaction (h : OuterProfileBounds (n + 1 + 2 * (n + 1 + 9)) ε Ω O F)
    (hQ : ∀ i, OuterChartPeriodic (O i).Q) (hr : ∀ i, OuterChartPeriodic (O i).r)
    (hΩ : ∀ i, IsPhaseTube (Ω i)) :
    OuterBounded n ε Ω fun i z ↦ (ε i)⁻¹ * outerMean ((O i).reaction (F i) (ε i)) z := by
  obtain ⟨C, hC⟩ := h.frame
  have hT (i) := contDiff_outerChartTime (h.Q.1 i)
  have hY (i) (v) := contDiff_outerDir (h.Q.1 i) ((F i).Y (ε i) v)
  have hpY (i) (v) : OuterChartPeriodic (outerDir ((F i).Y (ε i) v) (O i).Q) :=
    (hQ i).directional _
  let S : P → OuterChartPoint → ℝ := fun i z ↦
    ∑ v, outerDir ((F i).Y (ε i) v) (outerDir ((F i).Y (ε i) v) (O i).Q) z
  let U : P → OuterChartPoint → ℝ := fun i ↦ (O i).speed (F i) (ε i)
  let g : P → OuterChartPoint → ℝ := fun i z ↦
    (-1 / 4) * (∑ v, outerDir (0, (F i).fast v) (outerDir ((F i).Y (ε i) v) (O i).Q) z) +
      (-ε i) * outerDir (F i).D (outerChartTime (O i).Q) z
  let k : P → OuterChartPoint → ℝ := fun i z ↦
    (-1 / 4) * ((∑ v, outerChartSpace (Sum.inr v) (outerDir ((F i).Y (ε i) v) (O i).Q) z) +
      (O i).d₁ (ε i) z * S i z) + (-1) * (ε i * outerChartTime (O i).r z) +
    outerChartTime (U i) z * ((outerDir (F i).D (O i).Q z + ε i * (O i).r z) *
      ((U i z + 1) * ((U i z)⁻¹ * (U i z)⁻¹)))
  have hc₁ (i) (v : Fin 2) : Continuous
      (outerDir (0, (F i).fast v) (outerDir ((F i).Y (ε i) v) (O i).Q)) :=
    (contDiff_outerDir (hY i v) _).continuous
  have hc₂ (i) := continuous_finsetSum Finset.univ fun v _ ↦ hc₁ i v
  have hc₃ (i) := (contDiff_outerDir (hT i) (F i).D).continuous
  have hU : OuterBounded (n + 1 + 2 * (n + 1 + 9) + 1) ε Ω U := h.bounded_speed
  have hUs : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω fun i ↦ outerChartTime (U i) :=
    h.bounded_speed_time
  refine OuterBounded.mean_div_of_split (g := g) (h := k)
    (fun i ↦ (continuous_const.mul (hc₂ i)).add (continuous_const.mul (hc₃ i)))
    (fun i z ↦ ?_) ?_ (fun i ↦ ?_) (fun i ↦ (h.small i).1.ne') hΩ fun i z ↦ ?_
  · have h₀ : outerMean (outerDir (F i).D (outerChartTime (O i).Q)) z = 0 :=
      outerMean_fast (hT i) ((hQ i).directional _) _ z
    have h₁ : outerMean (fun z ↦ ∑ v, outerDir (0, (F i).fast v)
        (outerDir ((F i).Y (ε i) v) (O i).Q) z) z = 0 := by
      rw [outerMean_sum _ (hc₁ i)]
      exact Finset.sum_eq_zero fun v _ ↦ outerMean_fast (hY i v) (hpY i v) _ z
    refine (outerMean_linear (hc₂ i) (hc₃ i) _ _ z).trans ?_
    rw [h₀, h₁, mul_zero, mul_zero, add_zero]
  · have hquarter : ∀ i : P, |(fun _ ↦ (-1 / 4 : ℝ)) i| ≤ 1 / 4 := fun _ ↦ by norm_num
    have hneg : ∀ i : P, |(fun _ ↦ (-1 : ℝ)) i| ≤ 1 := fun _ ↦ by norm_num
    have hone : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω fun _ _ ↦ (1 : ℝ) :=
      OuterBounded.const (c := fun _ ↦ 1) (C := 1) fun _ ↦ abs_one.le
    have h₁ := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ fun v : Fin 2 ↦
      ((h.slope_space v).mono (show n + 1 + 2 * (n + 1 + 9) + 1 ≤ _ by omega)).space (Sum.inr v)
    have h₂ : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω S := OuterBounded.sum _ fun v ↦
      ((h.slope_space v).mono (show n + 1 + 2 * (n + 1 + 9) + 1 ≤ _ by omega)).dir
        fun i j ↦ (hC i j).2 v
    have h₃ : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω fun i z ↦
        outerDir (F i).D (O i).Q z + ε i * (O i).r z :=
      (h.slope_time.mono (by omega)).add ((h.r.mono (by omega)).const_mul h.abs_small)
    have hI : OuterBounded (n + 1 + 2 * (n + 1 + 9)) ε Ω fun i z ↦ (U i z)⁻¹ :=
      h.bounded_speed_inv.mono (by omega)
    exact (((h₁.add ((h.bounded_d₁.mono (by omega)).mul h₂)).const_mul hquarter).add
      (h.r.time.const_mul hneg)).add
        (hUs.mul (h₃.mul (((hU.mono (by omega)).add hone).mul (hI.mul hI))))
  · have hd : OuterChartPeriodic ((O i).d₁ (ε i)) :=
      ((hQ i).directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ -(ε i * a)
    have h₁ : OuterChartPeriodic fun z ↦ ∑ v, outerChartSpace (Sum.inr v)
        (outerDir ((F i).Y (ε i) v) (O i).Q) z := OuterChartPeriodic.sum _ fun v ↦
      (hpY i v).directional _
    have h₂ : OuterChartPeriodic (S i) := OuterChartPeriodic.sum _ fun v ↦
      (hpY i v).directional _
    have hpU : OuterChartPeriodic (U i) :=
      ((hQ i).directional (0, (F i).D)).map₂ (hr i) fun a b ↦ 1 + ε i * a + ε i ^ 2 * b
    have h₃ := ((hQ i).directional (0, (F i).D)).map₂ (hr i) fun a b ↦ a + ε i * b
    exact ((h₁.map₂ (hd.map₂ h₂ (· * ·)) fun a b ↦ (-1 / 4) * (a + b)).map₂
      ((hr i).directional (1, 0)) fun a b ↦ a + (-1) * (ε i * b)).map₂
        ((hpU.directional (1, 0)).map₂ (h₃.map₂ hpU fun a b ↦ a * ((b + 1) * (b⁻¹ * b⁻¹)))
          (· * ·)) (· + ·)
  · have hs : S i z = (∑ v, outerDir (0, (F i).fast v) (outerDir ((F i).Y (ε i) v) (O i).Q) z) +
        ε i * ∑ v, outerChartSpace (Sum.inr v) (outerDir ((F i).Y (ε i) v) (O i).Q) z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ outerDir_lift _ _ _ _ _
    have hD := contDiff_outerDir (h.Q.1 i) (F i).D
    have ht := (hasDerivAt_outerChartTime (h.smooth i).speed z).unique
      (((hasDerivAt_outerChartTime hD z).const_mul (ε i)).const_add 1 |>.add
        ((hasDerivAt_outerChartTime (h.r.1 i) z).const_mul (ε i ^ 2)))
    have hcomm : outerChartTime (outerDir (F i).D (O i).Q) =
        outerDir (F i).D (outerChartTime (O i).Q) := outerChartDirectional_swap _ _ (h.Q.1 i)
    rw [hcomm] at ht
    have hinv : U i z * (U i z)⁻¹ = 1 := mul_inv_cancel₀ (h.ne_zero i z)
    have hdef : U i z = 1 + ε i * outerDir (F i).D (O i).Q z + ε i ^ 2 * (O i).r z := rfl
    change -(1 / 4 * ((1 + ε i * (O i).d₁ (ε i) z) * S i z)) -
      outerChartTime (U i) z * ((U i z)⁻¹ * (U i z)⁻¹) = g i z + ε i * k i z
    change outerChartTime (U i) z = _ at ht
    simp only [g, k]
    have hx : ε i * (outerDir (F i).D (O i).Q z + ε i * (O i).r z) = U i z - 1 := by
      rw [hdef]; ring
    generalize outerDir (F i).D (O i).Q z + ε i * (O i).r z = X at hx ⊢
    generalize outerChartTime (U i) z = T at ht ⊢
    generalize (U i z)⁻¹ = y at hinv ⊢
    generalize U i z = u at hinv hx ⊢
    linear_combination (-1 / 4) * hs - ht - T * ((u + 1) * (y * y)) * hx - T * (u * y + 1) * hinv

end OuterProfileBounds

end NLW
