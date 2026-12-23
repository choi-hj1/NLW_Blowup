module

public import NLW.Acoustic.JoinedLinearSeedLocalRates
public import NLW.Radial.JoinedLinearBridgeTorus
public import NLW.Radial.JoinedLinearOrderTangent
public import NLW.Radial.JoinedLinearOrderPoint
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The letters of the ball as operators in the outer variables

Section 5.1. The file defines operators of first order on functions of the outer variables which
represent a torus derivative and a vector of the frame of the ball; `JoinedLinearSeedLocalWord`
proves that they do. The coefficients are cut off to `0.8 < κ < 1.2 K`. Under the conditions
`SeedPullGood N`, at the points of the unit sphere with `0.85 < κ < K` their derivatives are
polynomially bounded. So the operator loses one derivative and a power of `ε⁻¹`. -/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The conditions on the parameters for the change of variables through the order `N`, on the whole
interval `3 / 4 < κ < 1.5 K`. -/
structure SeedPullGood (N : ℕ) (q : JoinedParams) : Prop where
  range : JoinedLinearOrderRange q
  omega : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹
  far : ∀ x : ℝ, 3 / 4 < 1 + q.ε * x → 1 + q.ε * x < 3 / 2 * q.K → SeedTrialOpFar (N + 1) q x

/-- A point `(x, Θ, y)` with `|y| = 1` and `0.85 < κ < K`. -/
structure SeedPullPoint (q : JoinedParams) (z : Outer) : Prop where
  norm : ‖z.2.2‖ = 1
  lower : 17 / 20 < 1 + q.ε * z.1
  upper : 1 + q.ε * z.1 < q.K

section Cutoff

/-- The cutoff to `0.8 < κ < 1.2 K`. -/
@[expose] noncomputable def seedPullCut (q : JoinedParams) (x : ℝ) : ℝ :=
  Real.smoothTransition (20 * (1 + q.ε * x) - 16) *
    Real.smoothTransition (6 - 5 * ((1 + q.ε * x) / q.K))

private theorem contDiff_cut (q : JoinedParams) : ContDiff ℝ ∞ (seedPullCut q) := by
  unfold seedPullCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem cut_eq_one {q : JoinedParams} {x : ℝ} (h₁ : 17 / 20 ≤ 1 + q.ε * x)
    (h₂ : 1 + q.ε * x ≤ q.K) : seedPullCut q x = 1 := by
  have h₃ : (1 + q.ε * x) / q.K ≤ 1 := (div_le_one q.K_pos).2 h₂
  rw [seedPullCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem cut_eq_zero {q : JoinedParams} {x : ℝ}
    (h : 1 + q.ε * x ≤ 4 / 5 ∨ 6 / 5 * q.K ≤ 1 + q.ε * x) : seedPullCut q x = 0 := by
  rcases h with h | h
  · rw [seedPullCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h₃ : 6 / 5 ≤ (1 + q.ε * x) / q.K := (le_div_iff₀ q.K_pos).2 h
    rw [seedPullCut, Real.smoothTransition.zero_of_nonpos (x := 6 - 5 * _) (by linarith), mul_zero]

private theorem contDiff_cut_mul {N : ℕ} {f : JoinedParams → ℝ → ℝ}
    (hf : JoinedLinearOrderPoly N (SeedTrialOpFar (N + 1)) f) {q : JoinedParams}
    (hq : SeedPullGood N q) : ContDiff ℝ ∞ fun x => seedPullCut q x * f q x := by
  obtain ⟨c, hc⟩ := hf
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hcont : ContinuousAt (fun x : ℝ => 1 + q.ε * x) x := by fun_prop
  have hK := q.K_pos
  by_cases h₁ : 1 + q.ε * x < 4 / 5
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (gt_mem_nhds h₁)] with y hy
    rw [cut_eq_zero (Or.inl hy.le), zero_mul]
  by_cases h₂ : 6 / 5 * q.K < 1 + q.ε * x
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (lt_mem_nhds h₂)] with y hy
    rw [cut_eq_zero (Or.inr hy.le), zero_mul]
  · exact (contDiff_cut q).contDiffAt.mul
      (hc q x (hq.far x (by linarith only [h₁]) (by linarith only [h₂, hK]))).smooth

end Cutoff

namespace JoinedParams

variable (q : JoinedParams)

open Classical in
/-- A coefficient of the frame, cut off to `0.8 < κ < 1.2 K`, as a function of the outer variables.
The value for a coefficient which is not smooth is zero. -/
@[expose] noncomputable def seedPullRate (f : JoinedParams → ℝ → ℝ) : Smooth :=
  if h : ContDiff ℝ ∞ fun x => seedPullCut q x * f q x then joinedSmoothRadialFunction _ h else 0

/-- The letters of the ball on the outer function of a joined field. -/
@[expose] noncomputable def seedPullLetter : Letters → Smooth → Smooth
  | Sum.inl i, F => joinedSmoothLetter q.S (Sum.inl i) F
  | Sum.inr i, F => joinedLinearOrderCoordinate i *
        (q.seedPullRate seedStretchRate * joinedSmoothRadial F +
          q.seedPullRate seedPhaseRate * (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
            q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F) - q.seedPullRate seedGrowthRate * F) +
      q.seedPullRate seedSpinRate *
        ∑ k, joinedLinearOrderCoordinate k * joinedLinearAngular q.S (k, i) F

/-- The words of the ball on the outer function of a joined field. -/
@[expose] noncomputable def seedPullWord : List Letters → Smooth → Smooth
  | [], F => F
  | j :: b, F => q.seedPullLetter j (seedPullWord b F)

end JoinedParams

open JoinedParams

section Coefficients

variable {N : ℕ}

/-- The value of a coefficient at a point with `0.85 < κ < K`. -/
theorem coe_seedPullRate {f : JoinedParams → ℝ → ℝ}
    (hf : JoinedLinearOrderPoly N (SeedTrialOpFar (N + 1)) f) {q : JoinedParams}
    (hq : SeedPullGood N q) {z : Outer} (h : SeedPullPoint q z) :
    (q.seedPullRate f : Outer → ℝ) z = f q z.1 := by
  rw [JoinedParams.seedPullRate, dite_eq_left (contDiff_cut_mul hf hq)]
  change seedPullCut q z.1 * f q z.1 = _
  rw [cut_eq_one h.lower.le h.upper.le, one_mul]

/-- A smooth coefficient with polynomially bounded derivatives. -/
private def Coef (N : ℕ) (a : JoinedParams → Smooth) : Prop :=
  ∃ c : ℕ, ∀ q z, SeedPullGood N q → SeedPullPoint q z → q.orderJet z N (a q) ≤ q.ε⁻¹ ^ c

/-- An operator which loses one derivative and a power of `ε⁻¹`. -/
private def First (N : ℕ) (T : JoinedParams → Smooth → Smooth) : Prop :=
  ∃ c : ℕ, ∀ q z, SeedPullGood N q → SeedPullPoint q z → ∀ F,
    q.orderJet z N (T q F) ≤ q.ε⁻¹ ^ c * q.orderJet z (N + 1) F

private theorem coef_rate {f : JoinedParams → ℝ → ℝ}
    (hf : JoinedLinearOrderPoly N (SeedTrialOpFar (N + 1)) f) : Coef N fun q => q.seedPullRate f := by
  obtain ⟨c, hc⟩ := id hf
  refine ⟨(N + 1) + c, fun q z hq hz => ?_⟩
  have hK := q.K_pos
  have hs := contDiff_cut_mul hf hq
  have hj : JoinedJetLe N (fun x => seedPullCut q x * f q x) z.1 (q.ε⁻¹ ^ c) := by
    refine (hc q z.1 (hq.far z.1 (by linarith only [hz.lower]) (by linarith only [hz.upper, hK]))).congr ?_
    have hcont : ContinuousAt (fun x : ℝ => 1 + q.ε * x) z.1 := by fun_prop
    filter_upwards [hcont.eventually (lt_mem_nhds hz.lower), hcont.eventually (gt_mem_nhds hz.upper)]
      with y h₁ h₂
    rw [cut_eq_one (le_of_lt h₁) (le_of_lt h₂), one_mul]
  have ht := hq.range.four_le_inv
  dsimp only
  rw [JoinedParams.seedPullRate, dite_eq_left hs]
  refine (joinedLinearOrder_jet_radial hs hj).trans ?_
  rw [pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₁ : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ (N + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  push_cast at h₁
  exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [ht]) _)

private theorem coef_coord (i : Fin 3) : Coef N fun _ => joinedLinearOrderCoordinate i := by
  refine ⟨2 * N, fun q z hq hz => ?_⟩
  refine (joinedLinearOrder_jet_coordinate hq.range.one_le_S N i hz.norm).trans ?_
  have h7 : (7 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [hq.range.four_le_inv]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h7 N

namespace First

variable {T T' : JoinedParams → Smooth → Smooth}

private theorem mul {a : JoinedParams → Smooth} (ha : Coef N a) (hT : First N T) :
    First N fun q F => a q * T q F := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hT
  refine ⟨2 * N + (c + d), fun q z hq hz F => ?_⟩
  have ht := hq.range.four_le_inv
  have ht₀ : (0 : ℝ) ≤ q.ε⁻¹ := by linarith only [ht]
  have h₁ := smallJet_mul_le_of_bound (p := joinedLinearPoint z) (D := joinedLinearOrderLetter q.S)
    (joinedLinearPoint_mul_le z) (hc q z hq hz) (T q F)
  have hcard : (1 + 2 * (Fintype.card (Option Letters) : ℝ)) = 13 := by
    simp
    norm_num
  rw [hcard] at h₁
  refine h₁.trans ?_
  have h13 : (13 : ℝ) ^ N ≤ q.ε⁻¹ ^ (2 * N) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith only [ht]) N
  calc
    _ ≤ q.ε⁻¹ ^ (2 * N) * (q.ε⁻¹ ^ c * (q.ε⁻¹ ^ d * q.orderJet z (N + 1) F)) :=
      mul_le_mul h13 (mul_le_mul_of_nonneg_left (hd q z hq hz F) (by positivity))
        (mul_nonneg (by positivity) (smallJet_nonneg _ _ _ _)) (by positivity)
    _ = _ := by rw [pow_add, pow_add]; ring

private theorem add (hT : First N T) (hT' : First N T') : First N fun q F => T q F + T' q F := by
  obtain ⟨c, hc⟩ := hT
  obtain ⟨d, hd⟩ := hT'
  refine ⟨c + d + 1, fun q z hq hz F => ?_⟩
  have ht := hq.range.four_le_inv
  have ht₁ : (1 : ℝ) ≤ q.ε⁻¹ := by linarith only [ht]
  have h₂ : q.ε⁻¹ ^ c ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ ht₁ (by omega)
  have h₃ : q.ε⁻¹ ^ d ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ ht₁ (by omega)
  refine (smallJet_add_le _ _ _ _ _).trans ((add_le_add (hc q z hq hz F) (hd q z hq hz F)).trans ?_)
  rw [← add_mul, pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (smallJet_nonneg _ _ _ _)
  nlinarith only [h₂, h₃, ht, pow_nonneg (zero_le_one.trans ht₁) (c + d)]

private theorem smul (hT : First N T) {r : JoinedParams → ℝ}
    (hr : ∀ q, SeedPullGood N q → |r q| ≤ q.ε⁻¹) : First N fun q F => r q • T q F := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨c + 1, fun q z hq hz F => ?_⟩
  have ht := hq.range.four_le_inv
  rw [JoinedParams.orderJet, smallJet_smul, pow_succ', mul_assoc]
  exact mul_le_mul (hr q hq) (hc q z hq hz F) (smallJet_nonneg _ _ _ _) (by linarith only [ht])

private theorem sub (hT : First N T) (hT' : First N T') : First N fun q F => T q F - T' q F := by
  have h := hT.add (hT'.smul (r := fun _ => -1) fun q hq => by
    rw [abs_neg, abs_one]
    linarith only [hq.range.four_le_inv])
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

private theorem sum {T : Fin 3 → JoinedParams → Smooth → Smooth} (hT : ∀ k, First N (T k)) :
    First N fun q F => ∑ k, T k q F := by
  simpa only [Fin.sum_univ_three] using ((hT 0).add (hT 1)).add (hT 2)

private theorem of_le (h : ∀ (q : JoinedParams) (z : Outer) (F : Smooth),
    q.orderJet z N (T q F) ≤ q.orderJet z (N + 1) F) : First N T :=
  ⟨0, fun q z _ _ F => (h q z F).trans_eq (by rw [pow_zero, one_mul])⟩

end First

/-- The rotation in any coordinate plane is a letter, up to the sign, or zero. -/
private theorem angular_le (S : ℝ) (z : Outer) (n : ℕ) (k i : Fin 3) (F : Smooth) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n (joinedLinearAngular S (k, i) F) ≤
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + 1) F := by
  have h₀ (i : Fin 3) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
      (joinedLinearAngular S (i, i) F) ≤
        smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + 1) F := by
    rw [joinedLinearAngular_self, smallJet_zero]
    exact smallJet_nonneg _ _ _ _
  have h₁ (i : Fin 3) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
      (joinedLinearAngular S (i, i + 1) F) ≤
        smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + 1) F := by
    rw [joinedLinearAngular_succ]
    exact smallJet_field_le _ (joinedLinearOrderLetter S) n (some (Sum.inr i)) F
  have h₂ (i : Fin 3) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
      (joinedLinearAngular S (i + 1, i) F) ≤
        smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + 1) F := by
    rw [joinedLinearAngular_swap, ← neg_one_smul ℝ, smallJet_smul, abs_neg, abs_one, one_mul]
    exact h₁ i
  fin_cases k <;> fin_cases i
  exacts [h₀ 0, h₁ 0, h₂ 2, h₂ 0, h₀ 1, h₁ 1, h₁ 2, h₂ 1, h₀ 2]

/-- Section 5.1. A letter of the ball loses one derivative and a power of `ε⁻¹`. -/
theorem exists_seedPullLetter_le (N : ℕ) : ∃ c : ℕ, ∀ q z, SeedPullGood N q → SeedPullPoint q z →
    ∀ (j : Letters) (F : Smooth),
      q.orderJet z N (q.seedPullLetter j F) ≤ q.ε⁻¹ ^ c * q.orderJet z (N + 1) F := by
  have hθ (i : Fin 2) : First N fun q F => joinedSmoothLetter q.S (Sum.inl i) F :=
    .of_le fun q z F => smallJet_field_le _ (joinedLinearOrderLetter q.S) N (some (Sum.inl i)) F
  have hx : First N fun _ F => joinedSmoothRadial F :=
    .of_le fun q z F => smallJet_field_le _ (joinedLinearOrderLetter q.S) N none F
  have hΩ : First N fun q F => q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F :=
    ((hθ 0).smul (r := fun q => q.Ω.1) fun q hq =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans hq.omega).add
        ((hθ 1).smul (r := fun q => q.Ω.2) fun q hq =>
          (le_add_of_nonneg_left (abs_nonneg _)).trans hq.omega)
  have hletter (j : Letters) : First N fun q F => q.seedPullLetter j F := by
    match j with
    | Sum.inl i => exact hθ i
    | Sum.inr i =>
      have h₁ := ((First.mul (coef_rate (seedStretchRate_poly N (N + 1))) hx).add
        (.mul (coef_rate (seedPhaseRate_poly N)) hΩ)).sub (.mul (coef_rate (seedGrowthRate_poly N))
          (.of_le (T := fun _ F => F) fun q z F => smallJet_le_succ _ _ _ _))
      exact (h₁.mul (coef_coord i)).add (.mul (coef_rate (seedSpinRate_poly N (N + 1)))
        (.sum fun k => .mul (coef_coord k) (.of_le fun q z F => angular_le q.S z N k i F)))
  choose c hc using hletter
  refine ⟨∑ j, c j, fun q z hq hz j F => (hc j q z hq hz F).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (smallJet_nonneg _ _ _ _)
  exact pow_le_pow_right₀ (by linarith only [hq.range.four_le_inv])
    (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem SeedPullGood.of_le {q : JoinedParams} (h : SeedPullGood N q) {n : ℕ} (hn : n ≤ N) :
    SeedPullGood n q :=
  ⟨h.range, h.omega, fun x h₁ h₂ => (h.far x h₁ h₂).of_le (Nat.succ_le_succ hn)⟩

/-- A word of length at most `N` in the letters of the ball loses `N` derivatives and a power of
`ε⁻¹`. -/
theorem exists_seedPullWord_le (N : ℕ) : ∃ c : ℕ, ∀ q z, SeedPullGood N q → SeedPullPoint q z →
    ∀ (b : List Letters), b.length ≤ N → ∀ F : Smooth,
      |(q.seedPullWord b F : Outer → ℝ) z| ≤ q.ε⁻¹ ^ c * q.orderJet z N F := by
  choose c hc using exists_seedPullLetter_le
  set d := ∑ n ∈ range (N + 1), c n with hd
  have hcd {n : ℕ} (hn : n ≤ N) : c n ≤ d := Finset.single_le_sum (f := c)
    (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le hn))
  refine ⟨d * N, fun q z hq hz b hb F => ?_⟩
  have h₁ : (1 : ℝ) ≤ q.ε⁻¹ := by linarith only [hq.range.four_le_inv]
  have h₀ : (0 : ℝ) ≤ q.ε⁻¹ := zero_le_one.trans h₁
  have key : ∀ b : List Letters, ∀ n, n + b.length ≤ N →
      q.orderJet z n (q.seedPullWord b F) ≤ (q.ε⁻¹ ^ d) ^ b.length * q.orderJet z (n + b.length) F := by
    intro b
    induction b with
    | nil =>
      intro n _
      rw [List.length_nil, pow_zero, one_mul]
      exact le_rfl
    | cons j b ih =>
      intro n hn
      rw [List.length_cons] at hn ⊢
      have h₂ := ih (n + 1) (by omega)
      refine (hc n q z (hq.of_le (by omega)) hz j _).trans ?_
      refine (mul_le_mul (pow_le_pow_right₀ h₁ (hcd (by omega))) h₂ (smallJet_nonneg _ _ _ _)
        (by positivity)).trans_eq ?_
      rw [← mul_assoc, pow_succ', show n + 1 + b.length = n + (b.length + 1) by omega]
  have h₂ := key b 0 (by omega)
  refine h₂.trans (mul_le_mul ?_ (smallJet_mono _ _ (by omega) _) (smallJet_nonneg _ _ _ _)
    (by positivity))
  rw [← pow_mul]
  exact pow_le_pow_right₀ h₁ (Nat.mul_le_mul_left _ hb)

end Coefficients

end NLW
