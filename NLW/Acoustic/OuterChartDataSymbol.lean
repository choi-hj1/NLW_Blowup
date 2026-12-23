module

public import NLW.Acoustic.OuterChartDataMean
public import NLW.Acoustic.BaseFamilyOuterBootReaction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symmetric correction of the outgoing energy

Section 4.4, before (4.30): the matrix `M_l = 2 c₁⁰ I + Y_l + Y_lᵗ - (div T₁) I`. Assuming
`OuterProfileBounds` and `OuterProfileMeans`, it is bounded with its scaled derivatives and has
torus mean `O(ε)`. The correction `K_l` is defined here; the identity `∂_Ω K_l = M_l - ⟨M_l⟩` and
the bounds of `K_l` are in `OuterChartDataRepresents`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

namespace OuterProfile

variable (O : OuterProfile) (F : OuterFrame) (ε : ℝ) {l : ℕ}

/-- The reaction matrix `c₁⁰ I + Y_l` of (4.29). -/
@[expose] noncomputable def reactionMatrix (I K : Fin l → BootLetter) (z : OuterChartPoint) : ℝ :=
  O.reaction F ε z * bootUnit I K +
    ∑ k, ∑ j, if K = Function.update I k j then outerChartSpace (I k) (O.T₁ F ε j) z else 0

/-- The divergence of `T₁` in the chart variables. -/
@[expose] noncomputable def divergence (z : OuterChartPoint) : ℝ :=
  ∑ j, outerChartSpace j (O.T₁ F ε j) z

/-- The symmetric matrix `M_l = 2 c₁⁰ I + Y_l + Y_lᵗ - (div T₁) I`. -/
@[expose] noncomputable def symbol (I K : Fin l → BootLetter) (z : OuterChartPoint) : ℝ :=
  O.reactionMatrix F ε I K z + O.reactionMatrix F ε K I z - O.divergence F ε z * bootUnit I K

/-- The correction `K_l` of the energy. The natural number `J` is the
denominator of the time frequencies. -/
@[expose] noncomputable def correction (J : ℕ) (I K : Fin l → BootLetter) :
    OuterChartPoint → ℝ := outerPrimitive J ε (O.symbol F ε I K)

theorem symbol_symm (I K : Fin l → BootLetter) : O.symbol F ε I K = O.symbol F ε K I := by
  funext z
  have h : bootUnit I K = bootUnit K I := if_congr eq_comm rfl rfl
  unfold symbol
  rw [h]
  ring

end OuterProfile

namespace OuterProfileBounds

variable {P : Type*} {n l : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

private theorem abs_unit_le (I K : Fin l → BootLetter) : |bootUnit I K| ≤ 1 := by
  unfold bootUnit
  split_ifs <;> norm_num

private theorem bounded_ite (p : Prop) [Decidable p] {f : P → OuterChartPoint → ℝ}
    (hf : OuterBounded n ε Ω f) : OuterBounded n ε Ω fun i z ↦ if p then f i z else 0 := by
  by_cases h : p
  · simpa only [h, ite_true] using hf
  · simp only [h, ite_false]
    exact OuterBounded.const (c := fun _ ↦ 0) (C := 0) fun _ ↦ abs_zero.le

private theorem mean_ite (p : Prop) [Decidable p] {f : P → OuterChartPoint → ℝ}
    (hf : OuterMeanSmall ε Ω f) : OuterMeanSmall ε Ω fun i z ↦ if p then f i z else 0 := by
  by_cases h : p
  · simpa only [h, ite_true] using hf
  · simp only [h, ite_false]
    exact OuterMeanSmall.zero

theorem bounded_reactionMatrix (h : OuterProfileBounds n ε Ω O F) (I K : Fin l → BootLetter) :
    OuterBounded n ε Ω fun i ↦ (O i).reactionMatrix (F i) (ε i) I K := by
  refine (h.bounded_reaction.mul (OuterBounded.const (c := fun _ ↦ bootUnit I K) (C := 1)
    fun _ ↦ abs_unit_le I K)).add ?_
  refine OuterBounded.sum _ fun k ↦ OuterBounded.sum _ fun j ↦ bounded_ite _ ?_
  exact ((h.bounded_T₁ j).mono (show n + 1 ≤ n + 2 by omega)).space (I k)

theorem bounded_divergence (h : OuterProfileBounds n ε Ω O F) :
    OuterBounded n ε Ω fun i ↦ (O i).divergence (F i) (ε i) :=
  OuterBounded.sum _ fun j ↦ ((h.bounded_T₁ j).mono (show n + 1 ≤ n + 2 by omega)).space j

theorem bounded_symbol (h : OuterProfileBounds n ε Ω O F) (I K : Fin l → BootLetter) :
    OuterBounded n ε Ω fun i ↦ (O i).symbol (F i) (ε i) I K :=
  ((h.bounded_reactionMatrix I K).add (h.bounded_reactionMatrix K I)).sub
    (h.bounded_divergence.mul (OuterBounded.const (c := fun _ ↦ bootUnit I K) (C := 1)
      fun _ ↦ abs_unit_le I K))

/-- The slow derivatives of the transport coefficients have torus mean `O(ε)`. -/
theorem mean_space_T₁ (h : OuterProfileBounds n ε Ω O F) (hm : OuterProfileMeans Ω O)
    (a j : BootLetter) :
    OuterMeanSmall ε Ω fun i ↦ outerChartSpace a ((O i).T₁ (F i) (ε i) j) := by
  have hε (i) := (h.small i).1
  have hT := h.bounded_T₁ j
  rcases a with a | a
  · have hper (i : P) : OuterChartPeriodic ((O i).T₁ (F i) (ε i) j) := by
      have hd : OuterChartPeriodic ((O i).d₁ (ε i)) :=
        ((hm.Q i).directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ))
          fun a _ ↦ -(ε i * a)
      have hs : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
          outerDir ((F i).Y (ε i) v) (O i).Q z := OuterChartPeriodic.sum _ fun v ↦
        ((hm.Q i).directional (0, (F i).Y (ε i) v)).map₂ (outerChartPeriodic_const (0 : ℝ))
          fun b _ ↦ outerCoeff ((F i).Y (ε i) v) j * b
      exact hd.map₂ hs fun x y ↦ outerCoeff (F i).D j * x - 1 / 2 * ((1 + ε i * x) * y)
    refine ⟨fun i ↦ (contDiff_outerChartSpace (hT.1 i) _).continuous, 0, le_rfl, fun i z _ ↦ ?_⟩
    have h₀ := outerMean_fast (hT.1 i) (hper i) (outerChartDirection (Sum.inl a)).2 z
    change |outerMean (outerDir (0, (outerChartDirection (Sum.inl a)).2)
      ((O i).T₁ (F i) (ε i) j)) z| ≤ 0 * ε i
    rw [h₀, abs_zero, zero_mul]
  · obtain ⟨C, hC⟩ := h.frame
    obtain ⟨D, hD⟩ := hm.slow
    have hQa : OuterBounded (n + 2) ε Ω fun i ↦ outerChartSpace (Sum.inr a) (O i).Q :=
      h.Q.space (Sum.inr a)
    -- The leading terms with their means.
    have h₁ : OuterMeanSmall ε Ω fun i ↦ outerChartSpace (Sum.inr a) ((O i).d₁ (ε i)) := by
      refine ⟨fun i ↦ (contDiff_outerChartSpace (h.smooth i).d₁ _).continuous, |D|, abs_nonneg D,
        fun i z hz ↦ ?_⟩
      have hs := contDiff_outerChartTime (h.Q.1 i)
      have e : outerChartSpace (Sum.inr a) ((O i).d₁ (ε i)) =
          fun z ↦ -ε i * outerChartSpace (Sum.inr a) (outerChartTime (O i).Q) z := by
        have e₀ : (O i).d₁ (ε i) = fun z ↦ -ε i * outerChartTime (O i).Q z :=
          funext fun z ↦ (neg_mul _ _).symm
        unfold outerChartSpace
        rw [e₀, outerChartDirectional_mul' contDiff_const hs, outerChartDirectional_const']
        simp only [zero_mul, zero_add]
      change |outerMean (outerChartSpace (Sum.inr a) ((O i).d₁ (ε i))) z| ≤ |D| * ε i
      rw [e, outerMean_const_mul, abs_mul, abs_neg, abs_of_pos (hε i), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hD i z hz a).trans (le_abs_self D)) (hε i).le
    have h₂ (v : Fin 2) := OuterMeanSmall.of_lift (n := n + 1) hQa
      (fun i ↦ (hm.Q i).directional _) hε hm.tube F v
    have h₃ := OuterMeanSmall.sum (ε := ε) (Ω := Ω) Finset.univ fun v ↦
      (h₂ v).const_mul fun i ↦ (hC i j).2 v
    have hS := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ fun v ↦
      (h.slope_space v).const_mul fun i ↦ (hC i j).2 v
    have hSa := hS.space (Sum.inr a)
    have hda := h.bounded_d₁.space (Sum.inr a)
    have h₄ := OuterMeanSmall.of_bounded ((hda.mul (hS.mono (by omega))).add
      ((h.bounded_d₁.mono (by omega)).mul hSa)) hε hm.tube
    have hhalf : ∀ i : P, |(fun _ ↦ (-1 / 2 : ℝ)) i| ≤ 1 / 2 := fun _ ↦ by norm_num
    refine ((h₁.const_mul fun i ↦ (hC i j).1).add ((h₃.add h₄).const_mul hhalf)).congr
      fun i z ↦ ?_
    have hd := (h.smooth i).d₁ (ε := ε i)
    have hSi := hS.1 i
    have hcomm (v : Fin 2) : outerChartSpace (Sum.inr a) (outerDir ((F i).Y (ε i) v) (O i).Q) =
        outerDir ((F i).Y (ε i) v) (outerChartSpace (Sum.inr a) (O i).Q) :=
      outerChartDirectional_swap _ _ (h.Q.1 i)
    have hSe : outerChartSpace (Sum.inr a) (fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerDir ((F i).Y (ε i) v) (O i).Q z) z = ∑ v, outerCoeff ((F i).Y (ε i) v) j *
          outerDir ((F i).Y (ε i) v) (outerChartSpace (Sum.inr a) (O i).Q) z := by
      have hY (v) := contDiff_outerDir (h.Q.1 i) ((F i).Y (ε i) v)
      have hs := congrFun (outerChartWord_sum (δ := fun _ : Unit ↦
        ((0 : ℝ), outerChartDirection (Sum.inr a))) Finset.univ
        (F := fun v z ↦ outerCoeff ((F i).Y (ε i) v) j * outerDir ((F i).Y (ε i) v) (O i).Q z)
        (fun v ↦ contDiff_const.mul (hY v)) [()]) z
      refine hs.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [outerChartWord_const_mul _ (hY v), ← hcomm v]
      rfl
    have hT₁ : HasFDerivAt ((O i).T₁ (F i) (ε i) j)
        (outerCoeff (F i).D j • fderiv ℝ ((O i).d₁ (ε i)) z - (1 / 2 : ℝ) •
          ((O i).d (ε i) z • fderiv ℝ (fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
            outerDir ((F i).Y (ε i) v) (O i).Q z) z +
          (∑ v, outerCoeff ((F i).Y (ε i) v) j * outerDir ((F i).Y (ε i) v) (O i).Q z) •
            (ε i • fderiv ℝ ((O i).d₁ (ε i)) z))) z :=
      ((hd.differentiable (by simp) z).hasFDerivAt.const_mul _).sub
        ((((hd.differentiable (by simp) z).hasFDerivAt.const_mul (ε i)).const_add 1 |>.mul
          (hSi.differentiable (by simp) z).hasFDerivAt).const_mul (1 / 2))
    have hval := congrArg (fun D : OuterChartPoint →L[ℝ] ℝ ↦
      D (0, outerChartDirection (Sum.inr a))) hT₁.fderiv
    change outerChartSpace (Sum.inr a) ((O i).T₁ (F i) (ε i) j) z =
      outerCoeff (F i).D j * outerChartSpace (Sum.inr a) ((O i).d₁ (ε i)) z - 1 / 2 *
        ((1 + ε i * (O i).d₁ (ε i) z) * outerChartSpace (Sum.inr a) (fun z ↦ ∑ v,
          outerCoeff ((F i).Y (ε i) v) j * outerDir ((F i).Y (ε i) v) (O i).Q z) z +
        (∑ v, outerCoeff ((F i).Y (ε i) v) j * outerDir ((F i).Y (ε i) v) (O i).Q z) *
          (ε i * outerChartSpace (Sum.inr a) ((O i).d₁ (ε i)) z)) at hval
    rw [hval, hSe]
    ring

/-- The torus mean of `M_l` is `O(ε)`. -/
theorem mean_symbol (h : OuterProfileBounds n ε Ω O F) (hm : OuterProfileMeans Ω O)
    (I K : Fin l → BootLetter) :
    OuterMeanSmall ε Ω fun i ↦ (O i).symbol (F i) (ε i) I K := by
  have hR (I K : Fin l → BootLetter) :
      OuterMeanSmall ε Ω fun i ↦ (O i).reactionMatrix (F i) (ε i) I K := by
    have h₁ := (h.mean_reaction hm).const_mul (c := fun _ ↦ bootUnit I K) (D := 1)
      fun _ ↦ abs_unit_le I K
    have h₂ := OuterMeanSmall.sum (ε := ε) (Ω := Ω) Finset.univ fun k : Fin l ↦
      OuterMeanSmall.sum Finset.univ fun j ↦
        mean_ite (K = Function.update I k j) (h.mean_space_T₁ hm (I k) j)
    exact (h₁.add h₂).congr fun i z ↦ congrArg (· + _) (mul_comm _ _)
  have hdiv := (OuterMeanSmall.sum (ε := ε) (Ω := Ω) Finset.univ fun j ↦
    h.mean_space_T₁ hm j j).const_mul (c := fun _ ↦ -bootUnit I K) (D := 1)
      fun _ ↦ by rw [abs_neg]; exact abs_unit_le I K
  refine (((hR I K).add (hR K I)).add hdiv).congr fun i z ↦ ?_
  unfold OuterProfile.symbol OuterProfile.divergence
  ring

end OuterProfileBounds

end NLW
