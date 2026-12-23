module

public import NLW.Acoustic.SeedLinearizedCorrBound
public import NLW.Acoustic.SeedTrialOpOuterOnly
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Acoustic.SeedTrialOpFarSmall
import NLW.Acoustic.SeedTrialOpFarTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction of the coefficients of first order as an operator

Section 6.5. The operator `seedLinearizedFarCorr` on the outer interval is symmetric, periodic, and
has no part on the ball. The derivatives of its coefficients through order `m` at the points of the
unit sphere with `0.85 ≤ κ ≤ K` are at most `ε ^ (-c)` times the size of the trial field, of the
damping and of the shift. The same holds for the change of the operator.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The conditions of `SeedLinearizedTwoAt` at all points of the region of the outer prescription. -/
structure SeedLinearizedTwoAll (m a M : ℕ) (q : JoinedParams) (A V V' : Smooth) (δ δ' γ γ' η : ℝ) : Prop where
  edge : q.ε ^ (1 / 8 : ℝ) < 3 / 20
  point : ∀ z, SeedTrialOpFarRegion q z → SeedLinearizedTwoAt m a M q A V V' δ δ' γ γ' η z

theorem SeedLinearizedTwoAt.of_le {m a M M' : ℕ} {q : JoinedParams} {A V V' : Smooth} {δ δ' γ γ' η : ℝ}
    {z : Outer} (h : SeedLinearizedTwoAt m a M' q A V V' δ δ' γ γ' η z) (hM : M ≤ M') :
    SeedLinearizedTwoAt m a M q A V V' δ δ' γ γ' η z := by
  have hle : q.ε⁻¹ ^ M ≤ q.ε⁻¹ ^ M' := pow_le_pow_right₀ h.place.spot.one_le hM
  exact ⟨h.place, (mul_le_mul_of_nonneg_left hle q.alpha_pos.le).trans h.alpha_le,
    (mul_le_mul_of_nonneg_left hle (seedTrialOpFarJet_nonneg _ _ _ _)).trans h.left,
    (mul_le_mul_of_nonneg_left hle (seedTrialOpFarJet_nonneg _ _ _ _)).trans h.right, h.nonneg, h.sub, h.delta,
    h.delta', h.gamma, h.gamma', h.delta_sub, h.gamma_sub⟩

/-- The second trial field compared with itself. -/
theorem SeedLinearizedTwoAt.self_right {m a M : ℕ} {q : JoinedParams} {A V V' : Smooth} {δ δ' γ γ' η : ℝ}
    {z : Outer} (h : SeedLinearizedTwoAt m a M q A V V' δ δ' γ γ' η z) :
    SeedLinearizedTwoAt m a M q A V' V' δ' δ' γ' γ' η z :=
  ⟨h.place, h.alpha_le, h.right, h.right, h.nonneg, by
    rw [sub_self, seedTrialOpFarJet_zero]
    exact h.nonneg, h.delta', h.delta', h.gamma', h.gamma', by
    rw [sub_self, abs_zero]
    exact h.nonneg, by
    rw [sub_self, abs_zero]
    exact h.nonneg⟩

/-- The coefficients of the correction define, with the cutoff, smooth functions. -/
theorem exists_seedLinearizedCorr_spreadable (m a : ℕ) : ∃ M : ℕ, ∀ q A V V' δ δ' γ γ' η,
    SeedLinearizedTwoAll m a M q A V V' δ δ' γ γ' η →
      (∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
        (seedLinearizedCorr₁ q A V δ γ k)) ∧
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedLinearizedCorr₀ q A V δ γ) := by
  obtain ⟨N, M, hN⟩ := exists_seedLinearizedCorr_pair m a
  refine ⟨M, fun q A V V' δ δ' γ γ' η H => ?_⟩
  have h (z : Outer) (hz : z.1 ∈ seedTrialOpFarSet q) (hy : ‖z.2.2‖ = 1) :=
    (hN q A V V' δ δ' γ γ' η z (H.point z (.of_mem hz hy))).2.2
  exact ⟨fun k => ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.edge,
    fun z hz hy => (h z hz hy).1 k⟩, ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.edge,
      fun z hz hy => (h z hz hy).2⟩⟩

/-- Section 6.5: the change of the correction with the trial field, the damping and the shift, at a
point of the region. -/
theorem exists_seedLinearizedFarCorr_sub_point (m a : ℕ) : ∃ c M : ℕ,
    ∀ (q : JoinedParams) (A V V' : Smooth) (δ δ' γ γ' η : ℝ), SeedLinearizedTwoAll m a M q A V V' δ δ' γ γ' η →
      ∀ z : Outer, SeedTrialOpFarRegion q z → (seedLinearizedFarCorr q A V δ γ +
        (-1 : ℝ) • seedLinearizedFarCorr q A V' δ' γ').OuterForall fun e =>
          q.orderJet z m e ≤ q.ε⁻¹ ^ c * η := by
  obtain ⟨N, M₁, hN⟩ := exists_seedLinearizedCorr_pair m a
  obtain ⟨M₂, hM₂⟩ := exists_seedLinearizedCorr_spreadable m a
  let X := (Smooth × Smooth × Smooth) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ
  let P (q : JoinedParams) (x : X) (z : Outer) : Prop := SeedLinearizedTwoAll m a (M₁ + M₂) q x.1.1 x.1.2.1 x.1.2.2
    x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2 ∧ SeedTrialOpFarRegion q z
  let s (_ : JoinedParams) (x : X) (_ : Outer) : ℝ := x.2.2.2
  have hpl (q : JoinedParams) (x : X) (z : Outer) (h : P q x z) : SeedTrialOpFarPlace m a q x.1.1 z :=
    (h.1.point z h.2).place
  have hP (q : JoinedParams) (x : X) (z : Outer) (h : P q x z) : SeedTrialOpSpot q z := (hpl q x z h).spot
  have hF (q : JoinedParams) (x : X) (z : Outer) (h : P q x z) : SeedTrialOpFarIn (m + 1 + 1) q z.1 :=
    (hpl q x z h).far
  have hs (q : JoinedParams) (x : X) (z : Outer) (h : P q x z) : 0 ≤ s q x z := (h.1.point z h.2).nonneg
  have hle {M : ℕ} (hM : M ≤ M₁ + M₂) {q : JoinedParams} {x : X} {z : Outer} (h : P q x z) :
      SeedLinearizedTwoAll m a M q x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2 :=
    ⟨h.1.edge, fun z hz => (h.1.point z hz).of_le hM⟩
  have left {q : JoinedParams} {x : X} {z : Outer} (h : P q x z) := hM₂ _ _ _ _ _ _ _ _ _ (hle (by omega) h)
  have right {q : JoinedParams} {x : X} {z : Outer} (h : P q x z) := hM₂ q x.1.1 x.1.2.2 x.1.2.2 x.2.1.2 x.2.1.2
    x.2.2.1.2 x.2.2.1.2 x.2.2.2 ⟨h.1.edge, fun z hz => ((h.1.point z hz).of_le (by omega)).self_right⟩
  have pair {q : JoinedParams} {x : X} {z : Outer} (h : P q x z) := hN _ _ _ _ _ _ _ _ _ z
    ((h.1.point z h.2).of_le (Nat.le_add_right M₁ M₂))
  have sub {c c' : Outer → ℝ} {q : JoinedParams}
      (h : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) c)
      (h' : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) c') :
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) fun z => c z - c' z :=
    ⟨h.cutoff, h.support, fun z hz hy => (h.smooth z hz hy).sub (h'.smooth z hz hy)⟩
  have h₁ (k : Frame) : SeedTrialOpMild P m s fun q x =>
      seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q x.1.1 x.1.2.1 x.2.1.1 x.2.2.1.1 k) -
        seedTrialOpSpread (seedTrialOpFarWeight q)
          (seedLinearizedCorr₁ q x.1.1 x.1.2.2 x.2.1.2 x.2.2.1.2 k) :=
    (SeedTrialOpMild.spread (P := P) (k := m + 2) hP (fun q x z h => (hpl q x z h).far.far)
      (fun q x z h => sub ((left h).1 k) ((right h).1 k)) ⟨N, fun q x z h => ((pair h).1 k).diff⟩).congr_of
        fun q x z h => ((left h).1 k).sub_eq ((right h).1 k) (sub ((left h).1 k) ((right h).1 k)) fun _ => rfl
  have h₀ : SeedTrialOpMild P m s fun q x =>
      seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q x.1.1 x.1.2.1 x.2.1.1 x.2.2.1.1) -
        seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q x.1.1 x.1.2.2 x.2.1.2 x.2.2.1.2) :=
    (SeedTrialOpMild.spread (P := P) (k := m + 2) hP (fun q x z h => (hpl q x z h).far.far)
      (fun q x z h => sub (left h).2 (right h).2) ⟨N, fun q x z h => (pair h).2.1.diff⟩).congr_of
        fun q x z h => (left h).2.sub_eq (right h).2 (sub (left h).2 (right h).2) fun _ => rfl
  have hlift := seedTrialOpMild_lift hP hF hs (a₂ := fun _ _ _ _ => 0) (fun _ _ => .zero hs) h₁
  obtain ⟨c, hc⟩ := seedTrialOpMild_outerForall
    (E := fun q x => seedLinearizedFarCorr q x.1.1 x.1.2.1 x.2.1.1 x.2.2.1.1 +
      (-1 : ℝ) • seedLinearizedFarCorr q x.1.1 x.1.2.2 x.2.1.2 x.2.2.1.2) hP hs
    (fun _ _ => (SeedTrialOpMild.zero hs).congr fun q x =>
      (congrArg (0 + ·) (smul_zero (-1 : ℝ))).trans (add_zero (0 : Smooth)))
    (fun p => (hlift.2.1 p).congr fun q x => by
      change (seedLinearizedFarCorr q x.1.1 x.1.2.1 x.2.1.1 x.2.2.1.1).outer₁ p +
        (-1 : ℝ) • (seedLinearizedFarCorr q x.1.1 x.1.2.2 x.2.1.2 x.2.2.1.2).outer₁ p = _
      rw [seedLinearizedFarCorr_outer₁, seedLinearizedFarCorr_outer₁]
      simp only [seedTrialOpLift₁, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib, neg_smul,
        one_smul]
      abel)
    ((SeedTrialOpMild.add hP hs hlift.2.2 h₀).congr fun q x => by
      change (seedLinearizedFarCorr q x.1.1 x.1.2.1 x.2.1.1 x.2.2.1.1).outer₀ +
        (-1 : ℝ) • (seedLinearizedFarCorr q x.1.1 x.1.2.2 x.2.1.2 x.2.2.1.2).outer₀ = _
      rw [seedLinearizedFarCorr_outer₀, seedLinearizedFarCorr_outer₀]
      simp only [seedTrialOpLift₀, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib, neg_smul,
        one_smul]
      abel)
  exact ⟨c, M₁ + M₂, fun q A V V' δ δ' γ γ' η H z hz => hc q ((A, V, V'), (δ, δ'), (γ, γ'), η) z ⟨H, hz⟩⟩

/-- Without trial field, damping and shift there is no correction. -/
theorem seedLinearizedFarCorr_zero (q : JoinedParams) (A : Smooth) :
    (seedLinearizedFarCorr q A 0 0 0).OuterForall (· = 0) := by
  have hA : seedLinearizedBase q A 0 = A := by rw [seedLinearizedBase, mul_zero, smul_zero, add_zero]
  have h₁ (k : Frame) : seedLinearizedCorr₁ q A 0 0 0 k = fun _ => 0 := by
    funext z
    rw [seedLinearizedCorr₁, hA]
    ring
  have h₀ : seedLinearizedCorr₀ q A 0 0 0 = fun _ => 0 := by
    funext z
    rw [seedLinearizedCorr₀]
    ring
  have hz : seedTrialOpSpread (seedTrialOpFarWeight q) (fun _ : Outer => (0 : ℝ)) = 0 := by
    have hs : SeedTrialOpSpreadable (seedTrialOpFarWeight q) univ (fun _ : Outer => (0 : ℝ)) :=
      ⟨contDiff_seedTrialOpFarWeight q, fun x => .inl (mem_univ x), fun _ _ _ => contDiffAt_const⟩
    refine Subtype.ext (funext fun z => ?_)
    rw [hs.coe_eq, mul_zero, mul_zero]
    rfl
  refine ⟨fun _ _ => rfl, fun p => ?_, ?_⟩
  · change (seedLinearizedFarCorr q A 0 0 0).outer₁ p = 0
    rw [seedLinearizedFarCorr_outer₁]
    simp only [h₁, hz, zero_mul, sum_const_zero]
  · change (seedLinearizedFarCorr q A 0 0 0).outer₀ = 0
    rw [seedLinearizedFarCorr_outer₀]
    simp only [h₁, h₀, hz, zero_mul, sum_const_zero, add_zero]

/-- Section 6.5: the correction at a point of the region is bounded by the size of the trial field,
of the damping and of the shift. -/
theorem exists_seedLinearizedFarCorr_point (m a : ℕ) : ∃ c M : ℕ,
    ∀ (q : JoinedParams) (A V : Smooth) (δ γ η : ℝ), SeedLinearizedTwoAll m a M q A V 0 δ 0 γ 0 η →
      ∀ z : Outer, SeedTrialOpFarRegion q z → (seedLinearizedFarCorr q A V δ γ).OuterForall fun e =>
          q.orderJet z m e ≤ q.ε⁻¹ ^ c * η := by
  obtain ⟨c, M, h⟩ := exists_seedLinearizedFarCorr_sub_point m a
  refine ⟨c, M, fun q A V δ γ η H z hz => ?_⟩
  obtain ⟨h₂, h₁, h₀⟩ := h q A V 0 δ 0 γ 0 η H z hz
  obtain ⟨z₂, z₁, z₀⟩ := seedLinearizedFarCorr_zero q A
  have key {e e' : Smooth} (he : e' = 0) (h : q.orderJet z m (e + (-1 : ℝ) • e') ≤ q.ε⁻¹ ^ c * η) :
      q.orderJet z m e ≤ q.ε⁻¹ ^ c * η := by
    rwa [he, smul_zero, add_zero] at h
  exact ⟨fun k n => key (z₂ k n) (h₂ k n), fun k => key (z₁ k) (h₁ k), key z₀ h₀⟩

/-- The correction is an operator on the outer interval only, with periodic coefficients. -/
theorem seedLinearizedFarCorr_outerOnly {q : JoinedParams} {A V : Smooth} {δ γ : ℝ}
    (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20) (hA : A ∈ smallPeriodic) (hV : V ∈ smallPeriodic)
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedLinearizedCorr₁ q A V δ γ k))
    (h₀ : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedLinearizedCorr₀ q A V δ γ)) : SeedTrialOpOuterOnly q (seedLinearizedFarCorr q A V δ γ) := by
  have hB : seedLinearizedBase q A V ∈ smallPeriodic :=
    add_mem hA (Subalgebra.smul_mem _ (mul_mem (seedTrialOpRadialOf_mem_smallPeriodic _) hV) _)
  have first {A : Smooth} (hA : A ∈ smallPeriodic) (i : Fin 2) (z : Outer) :
      seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
    funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
  have second {A : Smooth} (hA : A ∈ smallPeriodic) (i : Fin 2) (z : Outer) :
      seedTrialOpSecondAt q A (z + smallTorusUnit i) = seedTrialOpSecondAt q A z :=
    funext fun k => funext fun n => seedTrialOpShellSecond_mem_smallPeriodic q hA k n i z
  have trial {V : Smooth} (hV : V ∈ smallPeriodic) (i : Fin 2) (z : Outer) :
      seedTrialOpTrialAt q V (z + smallTorusUnit i) = seedTrialOpTrialAt q V z :=
    funext fun k => seedTrialOpShellTrial_mem_smallPeriodic q hV k i z
  have fst (i : Fin 2) (z : Outer) : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  have p₂ (k n : Frame) (i : Fin 2) (z : Outer) : seedTrialOpFarC₂ q q.α A V k n (z + smallTorusUnit i) =
      seedTrialOpFarC₂ q q.α A V k n z := by
    simp only [seedTrialOpFarC₂, first hA, trial hV, fst]
  have p₁ (k : Frame) (i : Fin 2) (z : Outer) : seedTrialOpFarC₁ q q.α A V k (z + smallTorusUnit i) =
      seedTrialOpFarC₁ q q.α A V k z := by
    simp only [seedTrialOpFarC₁, first hA, trial hV, second hA, fst]
  have p₁' (k : Frame) (i : Fin 2) (z : Outer) :
      seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k (z + smallTorusUnit i) =
        seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k z := by
    simp only [seedTrialOpFarC₁, first hB, trial (zero_mem _), second hB, fst]
  have pD (k : Frame) (i : Fin 2) (z : Outer) : seedLinearizedDampAt q A V k (z + smallTorusUnit i) =
      seedLinearizedDampAt q A V k z := by
    simp only [seedLinearizedDampAt, first hB, fst]
  have m₁ (k : Frame) := (h₁ k).periodic fun i z => by
    simp only [seedLinearizedCorr₁, p₂, p₁, p₁', pD]
  have m₀ := h₀.periodic fun i z => by simp only [seedLinearizedCorr₀, p₂, p₁', pD]
  have q₁ (p : Frame) : (seedLinearizedFarCorr q A V δ γ).outer₁ p ∈ smallPeriodic := by
    rw [seedLinearizedFarCorr_outer₁]
    exact sum_mem fun k _ => mul_mem (m₁ k) (seedTrialOpHatFrame_mem_smallPeriodic q k p)
  have q₀ : (seedLinearizedFarCorr q A V δ γ).outer₀ ∈ smallPeriodic := by
    rw [seedLinearizedFarCorr_outer₀]
    exact add_mem (sum_mem fun k _ => mul_mem (m₁ k) (seedTrialOpHatRate_mem_smallPeriodic q k)) m₀
  refine ⟨fun _ _ => rfl, ⟨fun _ _ => zero_mem _, q₁, q₀⟩, ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩, fun w hw => ?_⟩
  have hz : seedTrialOpFarWeight q w.1 = 0 := by
    rcases hw with hw | hw
    · refine seedTrialOpFarWeight_eq_zero (.inl ?_)
      linarith
    · exact seedTrialOpFarWeight_eq_zero (.inr hw.le)
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
  have e₁ (k : Frame) : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k)) = 0 :=
    (h₁ k).eq_zero hz
  have e₀ : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ)) = 0 :=
    h₀.eq_zero hz
  refine ⟨fun _ _ => rfl, fun p => ?_, ?_⟩
  · change ev ((seedLinearizedFarCorr q A V δ γ).outer₁ p) = 0
    rw [seedLinearizedFarCorr_outer₁]
    simp only [map_sum, map_mul, e₁, zero_mul, sum_const_zero]
  · change ev (seedLinearizedFarCorr q A V δ γ).outer₀ = 0
    rw [seedLinearizedFarCorr_outer₀]
    simp only [map_add, map_sum, map_mul, e₁, e₀, zero_mul, sum_const_zero, add_zero]

end NLW
