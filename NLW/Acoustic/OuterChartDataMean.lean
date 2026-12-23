module

public import NLW.Acoustic.OuterChartDataCoefficients
public import NLW.Acoustic.OuterChartDataPrimitive
import NLW.Angular.MeanDerivative
import NLW.Angular.TiltStability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Torus means of the outgoing coefficients

Section 4.4, after (4.21): for profiles satisfying `OuterProfileBounds` and `OuterProfileMeans`, the
torus mean of `c₁⁰` is `O(ε)`, because its leading terms are angle derivatives and a torus
Laplacian. The mean of a derivative in a component of `ε ∇_ω` is `O(ε)` as well. The slow
derivatives of `T₁` are treated in `OuterChartDataSymbol` (`mean_space_T₁`).
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- A family of continuous functions with torus mean `O(ε)` on the regions `Ω i`. -/
@[expose] def OuterMeanSmall {P : Type*} (ε : P → ℝ) (Ω : P → Set OuterChartPoint)
    (f : P → OuterChartPoint → ℝ) : Prop :=
  (∀ i, Continuous (f i)) ∧ ∃ C, 0 ≤ C ∧ ∀ i, ∀ z ∈ Ω i, |outerMean (f i) z| ≤ C * ε i

private theorem slice_continuous {f : OuterChartPoint → ℝ} (hf : Continuous f)
    (z : OuterChartPoint) : Continuous fun θ : ℝ × ℝ ↦ f (z.1, (z.2.1, θ)) := by fun_prop

theorem outerMean_add {f g : OuterChartPoint → ℝ} (hf : Continuous f) (hg : Continuous g)
    (z : OuterChartPoint) : outerMean (fun q ↦ f q + g q) z = outerMean f z + outerMean g z :=
  angularMean_add (slice_continuous hf z) (slice_continuous hg z)

theorem outerMean_const_mul (c : ℝ) (f : OuterChartPoint → ℝ) (z : OuterChartPoint) :
    outerMean (fun q ↦ c * f q) z = c * outerMean f z := angularMean_const_mul c _

theorem abs_outerMean_le {f : OuterChartPoint → ℝ} (hf : Continuous f) {z : OuterChartPoint}
    {C : ℝ} (hC : ∀ θ, |f (z.1, (z.2.1, θ))| ≤ C) : |outerMean f z| ≤ C := by
  have hs := slice_continuous hf z
  exact (abs_angularMean_le hs).trans
    ((angularMean_mono hs.abs continuous_const hC).trans_eq (angularMean_const C))

/-- The mean of an angle derivative vanishes. -/
theorem outerMean_fast {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : OuterChartPeriodic f) (v : ℝ × ℝ) (z : OuterChartPoint) :
    outerMean (outerDir (0, v) f) z = 0 := by
  have hslice : ContDiff ℝ 1 fun θ : ℝ × ℝ ↦ f (z.1, (z.2.1, θ)) :=
    (hf.of_le (by simp)).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h := angularMean_fderiv_eq_zero hslice (fun x y ↦ hp.first _ _ y x)
    (fun x y ↦ hp.second _ _ x y) v
  rw [← h]
  unfold outerMean
  congr 1
  funext θ
  have hd := ((hf.differentiable (by simp) (z.1, (z.2.1, θ))).hasFDerivAt).comp θ
    ((hasFDerivAt_const z.1 θ).prodMk ((hasFDerivAt_const z.2.1 θ).prodMk (hasFDerivAt_id θ)))
  exact (congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ ↦ D v) hd.fderiv).symm

namespace OuterMeanSmall

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {f g : P → OuterChartPoint → ℝ}

theorem congr (hf : OuterMeanSmall ε Ω f) (h : ∀ i z, g i z = f i z) : OuterMeanSmall ε Ω g := by
  have e : g = f := funext fun i ↦ funext fun z ↦ h i z
  rwa [e]

theorem add (hf : OuterMeanSmall ε Ω f) (hg : OuterMeanSmall ε Ω g) :
    OuterMeanSmall ε Ω fun i z ↦ f i z + g i z := by
  obtain ⟨C, hC₀, hC⟩ := hf.2
  obtain ⟨D, hD₀, hD⟩ := hg.2
  refine ⟨fun i ↦ (hf.1 i).add (hg.1 i), C + D, add_nonneg hC₀ hD₀, fun i z hz ↦ ?_⟩
  rw [outerMean_add (hf.1 i) (hg.1 i), add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC i z hz) (hD i z hz))

theorem const_mul (hf : OuterMeanSmall ε Ω f) {c : P → ℝ} {D : ℝ} (hc : ∀ i, |c i| ≤ D) :
    OuterMeanSmall ε Ω fun i z ↦ c i * f i z := by
  obtain ⟨C, hC₀, hC⟩ := hf.2
  refine ⟨fun i ↦ continuous_const.mul (hf.1 i), |D| * C, by positivity, fun i z hz ↦ ?_⟩
  rw [outerMean_const_mul, abs_mul, mul_assoc]
  exact mul_le_mul ((hc i).trans (le_abs_self D)) (hC i z hz) (abs_nonneg _) (abs_nonneg _)

theorem zero : OuterMeanSmall ε Ω fun _ _ ↦ 0 := by
  refine ⟨fun _ ↦ continuous_const, 0, le_rfl, fun i z _ ↦ ?_⟩
  have h : outerMean (fun _ ↦ 0) z = 0 := angularMean_const 0
  rw [h, abs_zero, zero_mul]

theorem sum {κ : Type*} (s : Finset κ) {F : κ → P → OuterChartPoint → ℝ}
    (hF : ∀ k, OuterMeanSmall ε Ω (F k)) : OuterMeanSmall ε Ω fun i z ↦ ∑ k ∈ s, F k i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k).add ih

/-- A bounded family with a factor `ε` has mean `O(ε)`. -/
theorem of_bounded {n : ℕ} (hf : OuterBounded n ε Ω f) (hε : ∀ i, 0 < ε i)
    (hΩ : ∀ i, IsPhaseTube (Ω i)) : OuterMeanSmall ε Ω fun i z ↦ ε i * f i z := by
  obtain ⟨C, hC₀, hC⟩ := hf.bound
  refine ⟨fun i ↦ continuous_const.mul (hf.1 i).continuous, C, hC₀, fun i z hz ↦ ?_⟩
  rw [outerMean_const_mul, abs_mul, abs_of_pos (hε i), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_outerMean_le (hf.1 i).continuous fun θ ↦ hC i _ (hΩ i z hz θ)) (hε i).le

/-- The mean of a derivative in a component of `ε ∇_ω = 𝒦 + ε ∂_ω` is `O(ε)`. -/
theorem of_lift {n : ℕ} (hf : OuterBounded (n + 1) ε Ω f) (hp : ∀ i, OuterChartPeriodic (f i))
    (hε : ∀ i, 0 < ε i) (hΩ : ∀ i, IsPhaseTube (Ω i)) (F : P → OuterFrame) (v : Fin 2) :
    OuterMeanSmall ε Ω fun i ↦ outerDir ((F i).Y (ε i) v) (f i) := by
  have e : (fun i ↦ outerDir ((F i).Y (ε i) v) (f i)) = fun i z ↦
      outerDir (0, (F i).fast v) (f i) z + ε i * outerChartSpace (Sum.inr v) (f i) z := by
    funext i z
    have hv : ((0 : ℝ), (F i).Y (ε i) v) = (0, (0, (F i).fast v)) +
        ε i • ((0 : ℝ), outerChartDirection (Sum.inr v)) := by
      fin_cases v <;> simp [OuterFrame.Y, outerChartDirection]
    unfold outerDir outerChartSpace inwardTraceDirectional
    rw [hv, map_add, map_smul, smul_eq_mul]
  rw [e]
  have h₁ : OuterMeanSmall ε Ω fun i ↦ outerDir (0, (F i).fast v) (f i) :=
    ⟨fun i ↦ (contDiff_outerDir (hf.1 i) _).continuous, 0, le_rfl, fun i z _ ↦ by
      rw [outerMean_fast (hf.1 i) (hp i), abs_zero, zero_mul]⟩
  exact h₁.add (of_bounded (hf.space (Sum.inr v)) hε hΩ)

end OuterMeanSmall

/-- The outgoing profiles are periodic, and the torus mean of `Q` varies slowly in `s`: its
evolution derivative is of order one instead of `ε⁻¹`. For the paper's graph the mean of `Q` is `c₀`
up to `O(ε)`. -/
structure OuterProfileMeans {P : Type*} (Ω : P → Set OuterChartPoint) (O : P → OuterProfile) :
    Prop where
  Q : ∀ i, OuterChartPeriodic (O i).Q
  r : ∀ i, OuterChartPeriodic (O i).r
  e : ∀ i, OuterChartPeriodic (O i).e
  tube : ∀ i, IsPhaseTube (Ω i)
  slow : ∃ C, ∀ i, ∀ z ∈ Ω i, ∀ a : Fin 2,
    |outerMean (outerChartSpace (Sum.inr a) (outerChartTime (O i).Q)) z| ≤ C

namespace OuterProfileBounds

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- The torus mean of `c₁⁰` is `O(ε)`. -/
theorem mean_reaction (h : OuterProfileBounds n ε Ω O F) (hm : OuterProfileMeans Ω O) :
    OuterMeanSmall ε Ω fun i ↦ (O i).reaction (F i) (ε i) := by
  have hε (i) := (h.small i).1
  have hpY (i) (v) : OuterChartPeriodic (outerDir ((F i).Y (ε i) v) (O i).Q) :=
    (hm.Q i).directional _
  obtain ⟨C, hC⟩ := h.frame
  have hYY (v : Fin 2) : OuterBounded n ε Ω fun i ↦ outerDir ((F i).Y (ε i) v)
      (outerDir ((F i).Y (ε i) v) (O i).Q) :=
    ((h.slope_space v).mono (show n + 1 ≤ n + 2 by omega)).dir fun i j ↦ (hC i j).2 v
  have hsum := OuterBounded.sum (ε := ε) (Ω := Ω) Finset.univ hYY
  have hlead := OuterMeanSmall.sum (ε := ε) (Ω := Ω) Finset.univ fun v ↦
    OuterMeanSmall.of_lift (n := n) ((h.slope_space v).mono (by omega)) (fun i ↦ hpY i v) hε hm.tube F v
  have h₁ := hlead.add (OuterMeanSmall.of_bounded ((h.bounded_d₁.mono (by omega)).mul hsum) hε
    hm.tube)
  have hquarter : ∀ i : P, |(fun _ ↦ (-1 / 4 : ℝ)) i| ≤ 1 / 4 := fun _ ↦ by norm_num
  have hU := h.bounded_speed_inv.mono (show n ≤ n + 1 by omega)
  have hUs := h.bounded_speed_time
  have hS := h.bounded_speed.mono (show n ≤ n + 1 by omega)
  have hone : OuterBounded n ε Ω fun _ _ ↦ (1 : ℝ) :=
    OuterBounded.const (c := fun _ ↦ 1) (C := 1) fun _ ↦ abs_one.le
  have hrest : OuterBounded n ε Ω fun i z ↦ outerDir (F i).D (O i).Q z + ε i * (O i).r z :=
    (h.slope_time.mono (by omega)).add ((h.r.mono (by omega)).const_mul h.abs_small)
  have h₂ := OuterMeanSmall.of_bounded (hUs.mul (hrest.mul ((hS.add hone).mul (hU.mul hU)))) hε
    hm.tube
  have h₃ := OuterMeanSmall.of_bounded (h.r.time) hε hm.tube
  have h₄ : OuterMeanSmall ε Ω fun i z ↦ ε i * outerDir (F i).D (outerChartTime (O i).Q) z := by
    refine ⟨fun i ↦ continuous_const.mul (contDiff_outerDir
      (contDiff_outerChartTime (h.Q.1 i)) _).continuous, 0, le_rfl, fun i z _ ↦ ?_⟩
    rw [outerMean_const_mul, OuterFrame.D, outerMean_fast (contDiff_outerChartTime (h.Q.1 i))
      ((hm.Q i).directional _), mul_zero, abs_zero, zero_mul]
  have hfin := ((h₁.const_mul hquarter).add ((h₃.add h₄).const_mul (c := fun _ ↦ -1) (D := 1)
    fun _ ↦ by norm_num)).add h₂
  refine hfin.congr fun i z ↦ ?_
  have hD := contDiff_outerDir (h.Q.1 i) (F i).D
  have hs := (hasDerivAt_outerChartTime (h.smooth i).speed z).unique
    (((hasDerivAt_outerChartTime hD z).const_mul (ε i)).const_add 1 |>.add
      ((hasDerivAt_outerChartTime (h.r.1 i) z).const_mul (ε i ^ 2)))
  have hcomm : outerChartTime (outerDir (F i).D (O i).Q) =
      outerDir (F i).D (outerChartTime (O i).Q) := outerChartDirectional_swap _ _ (h.Q.1 i)
  rw [hcomm] at hs
  have hne := h.ne_zero i z
  have hinv : (O i).speed (F i) (ε i) z * ((O i).speed (F i) (ε i) z)⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  have hdef : (O i).speed (F i) (ε i) z = 1 + ε i * outerDir (F i).D (O i).Q z +
      ε i ^ 2 * (O i).r z := rfl
  show (O i).reaction (F i) (ε i) z = ((-1 / 4) * ((∑ v, outerDir ((F i).Y (ε i) v)
    (outerDir ((F i).Y (ε i) v) (O i).Q) z) + ε i * ((O i).d₁ (ε i) z *
      ∑ v, outerDir ((F i).Y (ε i) v) (outerDir ((F i).Y (ε i) v) (O i).Q) z)) +
    (-1) * (ε i * (ε i * outerChartTime (O i).r z) +
      ε i * outerDir (F i).D (outerChartTime (O i).Q) z)) +
    ε i * (outerChartTime ((O i).speed (F i) (ε i)) z *
      ((outerDir (F i).D (O i).Q z + ε i * (O i).r z) *
        (((O i).speed (F i) (ε i) z + 1) * (((O i).speed (F i) (ε i) z)⁻¹ *
          ((O i).speed (F i) (ε i) z)⁻¹))))
  have hsplit : (-1 : ℝ) * (ε i * (ε i * outerChartTime (O i).r z) +
      ε i * outerDir (F i).D (outerChartTime (O i).Q) z) =
      -outerChartTime ((O i).speed (F i) (ε i)) z := by rw [hs]; ring
  rw [hsplit]
  unfold OuterProfile.reaction OuterProfile.d
  set s := (O i).speed (F i) (ε i) z
  set y := s⁻¹
  have hx : ε i * (outerDir (F i).D (O i).Q z + ε i * (O i).r z) = s - 1 := by
    rw [hdef]; ring
  generalize outerChartTime ((O i).speed (F i) (ε i)) z = T
  have hy : (s - 1) * ((s + 1) * (y * y)) = 1 - y * y := by
    have : s * y * (s * y) = 1 := by rw [hinv, one_mul]
    linear_combination this
  linear_combination (-T) * hy - T * ((s + 1) * (y * y)) * hx

end OuterProfileBounds

end NLW
