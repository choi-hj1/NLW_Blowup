module

public import NLW.Acoustic.SeedTrialOpHat
public import NLW.Acoustic.SeedTrialOpFarGap
public import NLW.Acoustic.SeedTrialOpLetterSmooth
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the operator of a trial field on the outer interval

Proof of Lemma 6.2 on the outer interval. The coefficients of the operator with the base `G^app =
G_b + A` and the trial field `(ε / 2) d_b⁻¹ V` are functions on the unit sphere. If `A` is
polynomially bounded and `R^app` is at least a power of `ε`, and `α` and the low derivatives of `V`
are smaller than a fixed power of `ε`, their derivatives are polynomially bounded and depend on `α`
and `V` with a polynomial Lipschitz constant.
-/

public section

set_option linter.concreteInstances false

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

open SeedTrialOpWeight (weight)

section Defs

variable (q : JoinedParams)

/-- The first derivatives of `G^app` at a point. -/
@[expose] noncomputable def seedTrialOpFirstAt (A : Smooth) (z : Outer) (n : Frame) : ℝ :=
  (seedTrialOpShellFirst q A n : Outer → ℝ) z

/-- The second derivatives of `G^app` at a point. -/
@[expose] noncomputable def seedTrialOpSecondAt (A : Smooth) (z : Outer) (k n : Frame) : ℝ :=
  (seedTrialOpShellSecond q A k n : Outer → ℝ) z

/-- The first derivatives of the trial part at a point. -/
@[expose] noncomputable def seedTrialOpTrialAt (V : Smooth) (z : Outer) (n : Frame) : ℝ :=
  (seedTrialOpShellTrial q V n : Outer → ℝ) z

/-- The coefficients of second order for the equation with the parameter `α`. -/
@[expose] noncomputable def seedTrialOpFarC₂ (α : ℝ) (A V : Smooth) (k n : Frame) (z : Outer) : ℝ :=
  seedTrialOpC₂ α q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z + seedTrialOpTrialAt q V z) k n

/-- The coefficients of first order for the equation with the parameter `α`. -/
@[expose] noncomputable def seedTrialOpFarC₁ (α : ℝ) (A V : Smooth) (k : Frame) (z : Outer) : ℝ :=
  seedTrialOpC₁ α q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z) (seedTrialOpTrialAt q V z)
    (seedTrialOpSecondAt q A z) k

end Defs

/-- The conditions on the base at a point of the unit sphere with `0.85 ≤ κ ≤ K`: the correction `A`
is bounded by a power of `ε⁻¹` and `R^app` is at least a power of `ε`. -/
structure SeedTrialOpFarPlace (m a : ℕ) (q : JoinedParams) (A : Smooth) (z : Outer) : Prop where
  spot : SeedTrialOpSpot q z
  far : SeedTrialOpFarIn (m + 2) q z.1
  edge : 17 / 20 ≤ 1 + q.ε * z.1
  threshold : seedTrialOpThreshold m ≤ q.ε⁻¹
  corr : q.orderJet z (m + 2) A ≤ q.ε⁻¹ ^ a
  low : 1 ≤ q.ε⁻¹ ^ a * (2 * seedTrialOpFirstAt q A z none)

theorem SeedTrialOpFarIn.of_le {k m : ℕ} {q : JoinedParams} {x : ℝ} (h : SeedTrialOpFarIn m q x)
    (hk : k ≤ m) : SeedTrialOpFarIn k q x :=
  ⟨fun y h₁ h₂ => (h.all y h₁ h₂).of_le hk, h.lower, h.upper⟩

/-- One exponent for the members of a finite family. -/
theorem seedTrialOp_exists_uniform {ι : Type*} [Finite ι] {p : ι → ℕ → Prop}
    (hp : ∀ i a b, a ≤ b → p i a → p i b) (h : ∀ i, ∃ n, p i n) : ∃ n, ∀ i, p i n := by
  have := Fintype.ofFinite ι
  choose f hf using h
  exact ⟨univ.sup f, fun i => hp i _ _ (le_sup (mem_univ i)) (hf i)⟩

variable {m a : ℕ}

/-- The point, in the coordinates near it. -/
private noncomputable def near (q : JoinedParams) (z w : Outer) : Outer :=
  seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)

private theorem near_point {q : JoinedParams} {z : Outer} (hz : ‖z.2.2‖ = 1) :
    near q z (seedTrialOpZoomPoint z) = z := by
  rw [near, seedTrialOpZoom_point, seedTrialOpProj_eq hz]

private theorem mild_jet {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {F : Frame → JoinedParams → X → Smooth}
    (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    (h : ∀ k, SeedTrialOpMild P N s (F k)) :
    ∃ c : ℕ, ∀ k q x z, P q x z → SeedTrialOpJet N (fun w => (F k q x : Outer → ℝ) (near q z w))
      (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c * s q x z) :=
  seedTrialOp_exists_uniform (p := fun k c => ∀ q x z, P q x z →
    SeedTrialOpJet N (fun w => (F k q x : Outer → ℝ) (near q z w)) (seedTrialOpZoomPoint z)
      (q.ε⁻¹ ^ c * s q x z)) (fun _ _ _ hab h q x z hz => (h q x z hz).mono
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hP q x z hz).one_le hab) (hs q x z hz)))
          fun k => (h k).jet hP

/-- The jets of the base in the coordinates near a point. -/
private theorem exists_base_jet (m a : ℕ) : ∃ c : ℕ, ∀ q A z, SeedTrialOpFarPlace m a q A z →
    SeedTrialOpJet m (fun w : Outer => 1 + q.ε * (near q z w).1) (seedTrialOpZoomPoint z)
        (q.ε⁻¹ ^ c) ∧
      (∀ n, SeedTrialOpJet m (fun w => seedTrialOpFirstAt q A (near q z w) n)
        (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c)) ∧
      ∀ k n, SeedTrialOpJet m (fun w => seedTrialOpSecondAt q A (near q z w) k n)
        (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c) := by
  let P (q : JoinedParams) (A : Smooth) (z : Outer) : Prop := SeedTrialOpFarPlace m a q A z
  have hP (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) : SeedTrialOpSpot q z := h.spot
  have hF' (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) :
      SeedTrialOpFarIn (m + 1 + 1) q z.1 := h.far
  have hF (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) :
      SeedTrialOpFarIn (m + 1) q z.1 := h.far.of_le (Nat.le_succ _)
  have hs (q : JoinedParams) (A : Smooth) (z : Outer) (_ : P q A z) : (0 : ℝ) ≤ 1 := zero_le_one
  have hA : SeedTrialOpMild P (m + 2) (fun _ _ _ => 1) fun _ A => A :=
    ⟨a, fun q A z h => by
      rw [mul_one]
      exact h.corr⟩
  obtain ⟨c₀, h₀⟩ := SeedTrialOpMild.jet (N := m) hP (SeedTrialOpMild.radial hP
    (g := seedTrialOpFarHeight) (fun q A z _ => contDiff_const.add (contDiff_const.mul contDiff_id))
      (fun q A z h => (hF q A z h).far) (seedTrialOpFarPoly_height m (m + 1)))
  obtain ⟨c₁, h₁⟩ := mild_jet hP hs fun k => seedTrialOpMild_shellFirst hP hF
    (hA.order_le (Nat.le_succ (m + 1))) k
  obtain ⟨c₂, h₂⟩ := seedTrialOp_exists_uniform (p := fun (k : Frame) c => ∀ (n : Frame) q A z, P q A z →
      SeedTrialOpJet m (fun w => (seedTrialOpShellSecond q A k n : Outer → ℝ) (near q z w))
        (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c * 1))
    (fun k a b hab h n q A z hz => (h n q A z hz).mono (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hP q A z hz).one_le hab) zero_le_one)) fun k => mild_jet hP hs fun n =>
        seedTrialOpMild_shellSecond hP hF hF' hA k n
  refine ⟨c₀ + c₁ + c₂, fun q A z hz => ?_⟩
  have hle {c : ℕ} (hc : c ≤ c₀ + c₁ + c₂) : q.ε⁻¹ ^ c * 1 ≤ q.ε⁻¹ ^ (c₀ + c₁ + c₂) := by
    rw [mul_one]
    exact pow_le_pow_right₀ hz.spot.one_le hc
  refine ⟨?_, fun n => (h₁ n q A z hz).mono (hle (by omega)),
    fun k n => (h₂ k n q A z hz).mono (hle (by omega))⟩
  have h := (h₀ q A z hz).mono (hle (by omega))
  have he : (seedTrialOpRadialOf (seedTrialOpFarHeight q) : Outer → ℝ) = fun z => 1 + q.ε * z.1 :=
    funext fun z => coe_seedTrialOpRadialOf
      (contDiff_const.add (contDiff_const.mul contDiff_id)) z
  rw [he] at h
  exact h

/-- The jet of a function in the coordinates near a point, with the weights of the orders. -/
private theorem exists_near_jet (m a : ℕ) : ∃ c : ℕ, ∀ [SeedTrialOpWeight] q A (U : Smooth) z (η : ℝ),
    SeedTrialOpFarPlace m a q A z → (∀ i ≤ m, q.orderJet z i U ≤ η * weight i) →
      SeedTrialOpJet m (fun w => (U : Outer → ℝ) (near q z w)) (seedTrialOpZoomPoint z)
        (q.ε⁻¹ ^ c * η) := by
  choose C hC₀ hC using exists_seedTrialOpProj_le
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ i ∈ range (m + 1), C i)
  refine ⟨n, fun [SeedTrialOpWeight] q A U z η hz h => ⟨?_, fun i hi => ?_⟩⟩
  · have h₁ : seedTrialOpZoom q.S z.2.2 (seedTrialOpZoomPoint z) ∈ seedTrialOpPunctured := by
      rw [seedTrialOpZoom_point]
      exact mem_seedTrialOpPunctured hz.spot.norm
    exact ((joinedSmoothAlgebra_contDiff U).contDiffAt.comp _
      ((contDiffAt_seedTrialOpProj h₁).comp _ (contDiff_seedTrialOpZoom _ _).contDiffAt)).of_le
        (by exact_mod_cast le_top)
  · refine (hC i q.S hz.spot.one_le_S U z hz.spot.norm i le_rfl).trans ?_
    rw [mul_assoc]
    exact mul_le_mul ((single_le_sum (f := C) (fun j _ => hC₀ j) (mem_range.2 (Nat.lt_succ_of_le hi))).trans
      (hn.trans (hz.spot.natCast_le n))) (h i hi) (smallJet_nonneg _ _ _ _)
        (pow_nonneg hz.spot.inv_nonneg _)

/-- Two trial fields and two values of the parameter at a point. The fields and their difference are
measured by the derivatives of their first derivatives along the fields of the equation, with the
weights of the orders. For the weight one these are the derivatives of order at most `m`. -/
structure SeedTrialOpFarTwo [SeedTrialOpWeight] (m a M : ℕ) (q : JoinedParams) (A V V' : Smooth)
    (α α' η : ℝ) (z : Outer) : Prop where
  place : SeedTrialOpFarPlace m a q A z
  alpha : 0 ≤ α ∧ α ≤ q.α
  alpha' : 0 ≤ α' ∧ α' ≤ q.α
  alpha_le : q.α * q.ε⁻¹ ^ M ≤ 1
  alpha_sub : |α - α'| ≤ η
  left : ∀ n, ∀ i ≤ m, q.orderJet z i (seedTrialOpShellTrial q V n) * q.ε⁻¹ ^ M ≤ weight i
  right : ∀ n, ∀ i ≤ m, q.orderJet z i (seedTrialOpShellTrial q V' n) * q.ε⁻¹ ^ M ≤ weight i
  sub : ∀ n, ∀ i ≤ m, q.orderJet z i (seedTrialOpShellTrial q (V - V') n) ≤ η * weight i

private theorem gap_data {c M : ℕ} (hM : 2 * c + a + 6 ≤ M) {q : JoinedParams} {A : Smooth} {z : Outer}
    (hz : SeedTrialOpFarPlace m a q A z) (hα : q.α * q.ε⁻¹ ^ M ≤ 1) {β : ℝ}
    (hβ : 0 ≤ β ∧ β ≤ q.α) (h₁ : ∀ n, |seedTrialOpFirstAt q A z n| ≤ q.ε⁻¹ ^ c) {U : Smooth}
    (h₂ : ∀ n, |seedTrialOpTrialAt q U z n| * q.ε⁻¹ ^ M ≤ 1) :
    SeedTrialOpGapData a c q.ε⁻¹ β q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z)
      (seedTrialOpTrialAt q U z) := by
  have hs := hz.spot
  have h1 := hs.one_le
  have hf := hz.far.far
  have hκ := hf.height_pos
  have hαL : β * q.L ≤ q.α * q.L := mul_le_mul_of_nonneg_right hβ.2 q.L_pos.le
  have hsc : q.α * q.L ≤ 1 := by
    have h₃ := mul_le_mul_of_nonneg_left hf.range.four_le_K (mul_pos q.alpha_pos q.L_pos).le
    linarith only [h₃, hf.scale, mul_pos q.alpha_pos q.L_pos]
  have hp : 0 ≤ q.ε⁻¹ ^ (2 * c + a + 6) := pow_nonneg hs.inv_nonneg _
  refine ⟨hs.four_le, hβ.1, ?_, q.L_pos.le, hαL.trans hsc, ?_, hκ, hf.height_le, h₁,
    fun n => ?_, hz.low⟩
  · exact (mul_le_mul hβ.2 (pow_le_pow_right₀ h1 hM) hp q.alpha_pos.le).trans hα
  · exact (mul_le_mul_of_nonneg_right hαL hκ.le).trans hf.small_scale
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)).trans (h₂ n)

/-- The first derivatives of the base and of two trial fields, the second derivatives of the base and the
denominators at a point: polynomial bounds in the coordinates near the point, and the bound of the
differences. -/
structure SeedTrialOpFarLetters [SeedTrialOpWeight] (m a c : ℕ) (q : JoinedParams) (A V V' : Smooth)
    (α α' η : ℝ) (z : Outer) : Prop where
  scale : SeedTrialOpOuterScale m q.ε⁻¹ η α α' q.L
  height : SeedTrialOpJet m (fun w : Outer => 1 + q.ε * (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)).1)
    (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c)
  first : ∀ n, SeedTrialOpPair m q.ε⁻¹ η c
    (fun w => seedTrialOpFirstAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) n)
    (fun w => seedTrialOpFirstAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) n) (seedTrialOpZoomPoint z)
  trial : ∀ n, SeedTrialOpPair m q.ε⁻¹ η c
    (fun w => seedTrialOpTrialAt q V (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) n)
    (fun w => seedTrialOpTrialAt q V' (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) n) (seedTrialOpZoomPoint z)
  second : ∀ k n, SeedTrialOpPair m q.ε⁻¹ η c
    (fun w => seedTrialOpSecondAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) k n)
    (fun w => seedTrialOpSecondAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) k n) (seedTrialOpZoomPoint z)
  gap : ∀ (H : Frame → Frame → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap a q.ε⁻¹ α q.L (1 + q.ε * z.1)
    (seedTrialOpInvOf (seedTrialOpFirstAt q A z + t • seedTrialOpTrialAt q V z) H)
  gap' : ∀ (H : Frame → Frame → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap a q.ε⁻¹ α' q.L (1 + q.ε * z.1)
    (seedTrialOpInvOf (seedTrialOpFirstAt q A z + t • seedTrialOpTrialAt q V' z) H)

/-- Proof of Lemma 6.2 on the outer interval: the bounds of the first derivatives and of the
denominators for two trial fields. The exponents depend only on `m` and `a`. -/
theorem exists_seedTrialOpFar_letters (m a : ℕ) : ∃ c M : ℕ, ∀ [SeedTrialOpWeight] q A V V' α α' η z,
    SeedTrialOpFarTwo m a M q A V V' α α' η z → SeedTrialOpFarLetters m a c q A V V' α α' η z := by
  obtain ⟨c₁, h₁⟩ := exists_base_jet m a
  obtain ⟨c₂, h₂⟩ := exists_near_jet m a
  refine ⟨c₁ + c₂, 2 * (c₁ + c₂) + a + 6, fun [SeedTrialOpWeight] q A V V' α α' η z h => ?_⟩
  set c := c₁ + c₂ with hc
  have hs := h.place.spot
  have h1 := hs.one_le
  have h0 := hs.inv_nonneg
  have hη : 0 ≤ η := (abs_nonneg _).trans h.alpha_sub
  have hpt : near q z (seedTrialOpZoomPoint z) = z := near_point hs.norm
  have hle {l l' : ℕ} (hl : l ≤ l') : q.ε⁻¹ ^ l ≤ q.ε⁻¹ ^ l' := pow_le_pow_right₀ h1 hl
  obtain ⟨b₀', b₁', b₂'⟩ := h₁ q A z h.place
  have b₀ : SeedTrialOpJet m (fun w : Outer => 1 + q.ε * (near q z w).1) (seedTrialOpZoomPoint z)
    (q.ε⁻¹ ^ c₁) := .weighted b₀'
  have b₁ (n : Frame) : SeedTrialOpJet m (fun w => seedTrialOpFirstAt q A (near q z w) n)
    (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c₁) := .weighted (b₁' n)
  have b₂ (k n : Frame) : SeedTrialOpJet m (fun w => seedTrialOpSecondAt q A (near q z w) k n)
    (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c₁) := .weighted (b₂' k n)
  have hα₁ (β : ℝ) (hβ : 0 ≤ β ∧ β ≤ q.α) : |β| ≤ 1 := by
    rw [abs_of_nonneg hβ.1]
    linarith only [hβ.2, q.alpha_lt]
  have hsc : SeedTrialOpOuterScale m q.ε⁻¹ η α α' q.L :=
    ⟨h.place.threshold, hη, hα₁ α h.alpha, hα₁ α' h.alpha', h.alpha_sub, by
      have hf := h.place.far.far
      have h₃ := mul_le_mul_of_nonneg_left hf.range.four_le_K q.L_pos.le
      rw [abs_of_pos q.L_pos]
      linarith only [h₃, hf.L_le, q.L_pos]⟩
  -- the trial fields
  have hjet {U : Smooth} (hU : ∀ n, ∀ i ≤ m,
      q.orderJet z i (seedTrialOpShellTrial q U n) * q.ε⁻¹ ^ (2 * c + a + 6) ≤ weight i) (n : Frame) :
      SeedTrialOpJet m (fun w => seedTrialOpTrialAt q U (near q z w) n) (seedTrialOpZoomPoint z)
        (q.ε⁻¹ ^ c) := by
    refine (h₂ q A (seedTrialOpShellTrial q U n) z 1 h.place fun i hi => ?_).mono ?_
    · rw [one_mul]
      exact (le_mul_of_one_le_right (smallJet_nonneg _ _ _ _) (one_le_pow₀ h1)).trans (hU n i hi)
    · rw [mul_one]
      exact hle (by omega)
  -- the denominators
  have habs {U : Smooth} (hU : ∀ n, ∀ i ≤ m,
      q.orderJet z i (seedTrialOpShellTrial q U n) * q.ε⁻¹ ^ (2 * c + a + 6) ≤ weight i) (n : Frame) :
      |seedTrialOpTrialAt q U z n| * q.ε⁻¹ ^ (2 * c + a + 6) ≤ 1 :=
    (hU n 0 (Nat.zero_le _)).trans_eq SeedTrialOpWeight.zero
  have habs' (n : Frame) : |seedTrialOpFirstAt q A z n| ≤ q.ε⁻¹ ^ c := by
    have h₃ := (b₁ n).abs_le
    rw [hpt] at h₃
    exact h₃.trans (hle (by omega))
  refine ⟨hsc, b₀.mono (hle (by omega)), fun n => .same ((b₁ n).mono (hle (by omega))) h0 hη, fun n => ?_,
    fun k n => .same ((b₂ k n).mono (hle (by omega))) h0 hη,
    fun H t ht => (gap_data le_rfl h.place h.alpha_le h.alpha habs' (habs h.left)).gap H ht,
    fun H t ht => (gap_data le_rfl h.place h.alpha_le h.alpha' habs' (habs h.right)).gap H ht⟩
  refine ⟨hjet h.left n, hjet h.right n, ?_⟩
  have h₄ := (h₂ q A (seedTrialOpShellTrial q (V - V') n) z η h.place (h.sub n)).mono
    (mul_le_mul_of_nonneg_right (hle (show c₂ ≤ c by omega)) hη)
  refine h₄.congr (Filter.Eventually.of_forall fun w => ?_)
  change _ = (seedTrialOpShellTrial q (V - V') n : Outer → ℝ) (near q z w)
  rw [seedTrialOpShellTrial_sub]
  rfl

/-- Proof of Lemma 6.2 on the outer interval: the coefficients of the operator of a trial field for
two trial fields and two values of the parameter `α`, in the coordinates near a point. The
derivatives of order at most `m` are polynomially bounded, and those of the differences are at most
`ε^(-N) η`, times the weights of the orders. Here `η` bounds the difference of the parameters and
the derivatives, with the weights, of the first derivatives of the difference of the trial fields
along the fields of the equation. The coefficients are smooth functions of `(x, Θ, y / |y|)`. -/
theorem exists_seedTrialOpFar_pair (m a : ℕ) : ∃ N M : ℕ, ∀ [SeedTrialOpWeight] q A V V' α α' η z,
    SeedTrialOpFarTwo m a M q A V V' α α' η z →
    (∀ k n, SeedTrialOpPair m q.ε⁻¹ η N
      (fun w => seedTrialOpFarC₂ q α A V k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (fun w => seedTrialOpFarC₂ q α' A V' k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z)) ∧
    (∀ k, SeedTrialOpPair m q.ε⁻¹ η N
      (fun w => seedTrialOpFarC₁ q α A V k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (fun w => seedTrialOpFarC₁ q α' A V' k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z)) ∧
    (∀ k n, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarC₂ q α A V k n (seedTrialOpProj z)) z) ∧
    ∀ k, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarC₁ q α A V k (seedTrialOpProj z)) z := by
  obtain ⟨c, M, hM⟩ := exists_seedTrialOpFar_letters m a
  obtain ⟨N₂, hN₂⟩ := exists_seedTrialOpC₂_pair (D := Outer) m a (2 * c + 1)
  obtain ⟨N₁, hN₁⟩ := exists_seedTrialOpC₁_pair (E := Outer) m a (2 * c + 1)
  refine ⟨N₁ + N₂, M, fun [SeedTrialOpWeight] q A V V' α α' η z h => ?_⟩
  obtain ⟨hsc, b₀, hp, hw, hH, hgap, hgap'⟩ := hM q A V V' α α' η z h
  have hs := h.place.spot
  have h1 := hs.one_le
  have h0 := hs.inv_nonneg
  have h2 : 2 ≤ q.ε⁻¹ := (by norm_num : (2 : ℝ) ≤ 4).trans hs.four_le
  have hη : 0 ≤ η := (abs_nonneg _).trans h.alpha_sub
  have hpt : near q z (seedTrialOpZoomPoint z) = z := near_point hs.norm
  have hle {l l' : ℕ} (hl : l ≤ l') : q.ε⁻¹ ^ l ≤ q.ε⁻¹ ^ l' := pow_le_pow_right₀ h1 hl
  have hup {f g : Outer → ℝ} (hf : SeedTrialOpPair m q.ε⁻¹ η c f g (seedTrialOpZoomPoint z)) :
      SeedTrialOpPair m q.ε⁻¹ η (2 * c + 1) f g (seedTrialOpZoomPoint z) := hf.mono h1 hη (by omega)
  -- smoothness
  have hsm (u : Smooth) : ContDiffAt ℝ ∞ (fun z => (u : Outer → ℝ) (seedTrialOpProj z)) z :=
    (joinedSmoothAlgebra_contDiff u).contDiffAt.comp z
      (contDiffAt_seedTrialOpProj (mem_seedTrialOpPunctured hs.norm))
  have hκs : ContDiffAt ℝ ∞ (fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hpz : seedTrialOpProj z = z := seedTrialOpProj_eq hs.norm
  refine ⟨?_, ?_, fun k n => ?_, fun k => ?_⟩
  rotate_left 2
  · refine contDiffAt_seedTrialOpC₂ (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (u := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z) +
        seedTrialOpTrialAt q V (seedTrialOpProj z)) (j := a) hsc.alpha hsc.scale h0 hκs
          (fun n => (hsm _).add (hsm _)) ?_ k n
    have h₄ := hgap 0 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at h₄
    rwa [hpz]
  · refine contDiffAt_seedTrialOpC₁ (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (p := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z))
      (w := fun z => seedTrialOpTrialAt q V (seedTrialOpProj z))
      (H := fun z => seedTrialOpSecondAt q A (seedTrialOpProj z)) (j := a) hsc.alpha hsc.scale h0
        hκs (fun n => hsm _) (fun n => hsm _) (fun n l => hsm _) (fun t ht => ?_) k
    rw [hpz]
    exact hgap _ t ht
  · intro k n
    refine ((hN₂ (κ := fun w : Outer => 1 + q.ε * (near q z w).1)
      (u := fun w => seedTrialOpFirstAt q A (near q z w) + seedTrialOpTrialAt q V (near q z w))
      (u' := fun w => seedTrialOpFirstAt q A (near q z w) + seedTrialOpTrialAt q V' (near q z w))
      ⟨hsc, b₀.mono (hle (by omega)), fun n => ((hp n).add (hw n) h2 hη).mono h1 hη (by omega),
        fun n l => .const (abs_zero.trans_le (pow_nonneg h0 _)) h0 hη, ?_, ?_⟩ k n)).mono h1 hη (by omega)
    all_goals rw [hpt]
    · have h₄ := hgap 0 1 ⟨zero_le_one, le_rfl⟩
      rwa [one_smul] at h₄
    · have h₄ := hgap' 0 1 ⟨zero_le_one, le_rfl⟩
      rwa [one_smul] at h₄
  · intro k
    refine ((hN₁ (κ := fun w : Outer => 1 + q.ε * (near q z w).1)
      (p := fun w => seedTrialOpFirstAt q A (near q z w))
      (p' := fun w => seedTrialOpFirstAt q A (near q z w))
      (w := fun w => seedTrialOpTrialAt q V (near q z w))
      (w' := fun w => seedTrialOpTrialAt q V' (near q z w))
      (H := fun w => seedTrialOpSecondAt q A (near q z w))
      (H' := fun w => seedTrialOpSecondAt q A (near q z w))
      hsc (b₀.mono (hle (by omega))) (fun n => hup (hp n)) (fun n => hup (hw n))
      (fun n l => hup (hH n l)) ?_ ?_ k)).mono h1 hη (by omega)
    all_goals intro t ht; rw [hpt]
    · exact hgap _ t ht
    · exact hgap' _ t ht

/-- The radial base satisfies the conditions if `G^app` does. -/
theorem SeedTrialOpFarPlace.zero {q : JoinedParams} {A : Smooth} {z : Outer}
    (h : SeedTrialOpFarPlace m a q A z) (ha : 2 ≤ a) : SeedTrialOpFarPlace m a q 0 z := by
  have h1 := h.spot.one_le
  have h0 := h.spot.inv_nonneg
  have hf := h.far.far
  have he : q.orderJet z (m + 2) 0 = 0 := smallJet_zero _ _ _
  refine ⟨h.spot, h.far, h.edge, h.threshold, he.trans_le (pow_nonneg h0 _), ?_⟩
  have h₁ : 2 * seedTrialOpFirstAt q 0 z none = seedTrialOpFarRatio q z.1 := by
    have h₂ : (seedTrialOpRatioField q : Outer → ℝ) z =
        seedTrialOpFarCut q z.1 * seedTrialOpFarRatio q z.1 := coe_seedTrialOpRadialOf
          (contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio 0) fun x h₁ h₂ =>
            (h.far.all x h₁ h₂).of_le (by omega)) z
    rw [seedTrialOpFarCut_eq_one h.edge h.far.upper, one_mul] at h₂
    rw [seedTrialOpFirstAt, seedTrialOpShellFirst, ite_eq_left rfl, map_zero, smul_zero, add_zero]
    change 2 * (1 / 2 * (seedTrialOpRatioField q : Outer → ℝ) z) = _
    rw [h₂]
    ring
  rw [h₁]
  have h₃ : 1 / 2 * q.ε ≤ seedTrialOpFarRatio q z.1 := by
    refine le_trans ?_ hf.ratio_ge
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_inv_comm₀ q.eps_pos hf.height_pos]
    exact hf.height_le
  have h₄ : q.ε⁻¹ ^ 2 * (1 / 2 * q.ε) = 1 / 2 * q.ε⁻¹ := by
    have := q.eps_pos.ne'
    field_simp
  have h₅ : q.ε⁻¹ ^ 2 * (1 / 2 * q.ε) ≤ q.ε⁻¹ ^ a * seedTrialOpFarRatio q z.1 :=
    mul_le_mul (pow_le_pow_right₀ h1 ha) h₃ (mul_pos (by norm_num) q.eps_pos).le (pow_nonneg h0 _)
  rw [h₄] at h₅
  linarith only [h₅, h.spot.four_le]

end NLW
