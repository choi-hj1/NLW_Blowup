module

public import NLW.Acoustic.SeedTrialOpFarDampPart
public import NLW.Acoustic.SeedTrialOpFarOperator
public import NLW.Acoustic.SeedTrialOpOuterOnly
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Acoustic.SeedTrialOpLocalSup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the outer prescription on the trial ball

Lemma 6.2 on the outer interval. On the smooth joined fields whose localized norms `𝒳_m` are at most
`r ≤ ε ^ c`, the coefficients of the small operator and of the damping operator of the outer
prescription, the construction (6.1) for the scaled equation (3.5), are bounded through every order
`k ≤ m - 5`, and their differences are bounded pointwise by the derivatives of the difference of the
fields. The damping operator is small of the same order `m` with the bound `ε ^ (-c) (1 + r)`; the
factor `δ` is not included.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The conditions on the correction of the base for a lower order. -/
theorem SeedTrialOpCorrection.of_le {m k a : ℕ} {q : JoinedParams} {A : Smooth} (h : SeedTrialOpCorrection m a q A)
    (hk : k ≤ m) : SeedTrialOpCorrection k a q A :=
  ⟨h.periodic, fun z hz => (smallJet_mono _ _ hk A).trans (h.jet_le z hz), h.low⟩

/-- The algebraic conditions hold for the two operators of the outer prescription. -/
theorem exists_seedTrialOpFar_outerOnly (m h a : ℕ) (ha : 2 ≤ a) : ∃ M : ℕ, ∀ q A V,
    SeedTrialOpFarGood m h a M q A V → A ∈ smallPeriodic → V ∈ smallPeriodic →
      SeedTrialOpOuterOnly q (seedTrialOpFarE q A V) ∧ SeedTrialOpOuterOnly q (seedTrialOpFarDamping q A V) := by
  obtain ⟨M₁, h₁⟩ := exists_seedTrialOpFar_spreadable m h a ha
  obtain ⟨M₂, h₂⟩ := exists_seedTrialOpHatDamp_spreadable m h a
  refine ⟨M₁ + M₂, fun q A V H hA hV => ?_⟩
  obtain ⟨s₂, s₁, sW, sR⟩ := h₁ q A V (H.of_le (by omega))
  have sD := h₂ q A V (H.of_le (by omega))
  refine ⟨⟨seedTrialOpFarE_comm q A V, seedTrialOpFarE_mem_smallPeriodic q s₂ s₁ sW sR hA hV,
    ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩, seedTrialOpFarE_eq_zero_of_good H.edge s₂ s₁ sW sR⟩,
    ⟨fun _ _ => rfl, ?_, ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩, fun w hw => ?_⟩⟩
  · have hD (k : Option (Option (Fin 3))) : seedTrialOpHatDamp q A V k ∈ smallPeriodic := by
      refine (sD k).periodic fun i z => ?_
      have e₁ : seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
        funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
      have e₂ : seedTrialOpTrialAt q V (z + smallTorusUnit i) = seedTrialOpTrialAt q V z :=
        funext fun k => seedTrialOpShellTrial_mem_smallPeriodic q hV k i z
      have e₃ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
      simp only [seedTrialOpFarDamp₁, e₁, e₂, e₃]
    have p₁ (p : Option (Option (Fin 3))) :
        ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatFrame q k p ∈ smallPeriodic :=
      sum_mem fun k _ => mul_mem (hD k) (seedTrialOpHatFrame_mem_smallPeriodic q k p)
    have p₀ : ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatRate q k ∈ smallPeriodic :=
      sum_mem fun k _ => mul_mem (hD k) (seedTrialOpHatRate_mem_smallPeriodic q k)
    exact ⟨fun _ _ => zero_mem _, p₁, p₀⟩
  · have hz : seedTrialOpFarWeight q w.1 = 0 := by
      rcases hw with hw | hw
      · refine seedTrialOpFarWeight_eq_zero (.inl ?_)
        linarith [H.edge]
      · exact seedTrialOpFarWeight_eq_zero (.inr hw.le)
    let ev : Smooth →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
    have hD (k : Option (Option (Fin 3))) : ev (seedTrialOpHatDamp q A V k) = 0 := (sD k).eq_zero hz
    refine ⟨fun _ _ => rfl, fun p => ?_, ?_⟩
    · change ev (∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatFrame q k p) = 0
      rw [map_sum]
      exact sum_eq_zero fun k _ => by rw [map_mul, hD, zero_mul]
    · change ev (∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatRate q k) = 0
      rw [map_sum]
      exact sum_eq_zero fun k _ => by rw [map_mul, hD, zero_mul]

private theorem bound_nonneg {q : JoinedParams} {m : ℕ} {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) : 0 ≤ r := by
  refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
  rw [q.fieldNorm_eq]
  exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _) (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)

/-- Lemma 5.2(i): the smooth joined fields with localized norms at most `ε ^ c` satisfy the
smallness conditions of the outer prescription, with every fixed power `M`, and their derivatives of
order at most `k`, `k + 5 ≤ m`, are bounded in its region. -/
theorem exists_seedTrialOpFarGood (N k a M : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, k ≤ N → SeedTrialOpCorrection (N + 2) a q A →
          JoinedLinearOrderRange q ∧ 4 ≤ q.ε⁻¹ ∧ ∀ {m : ℕ}, k + 5 ≤ m → ∀ (i₀ : Option UnitSphere)
            (z : q.fieldSpace) {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
              r ≤ ε ^ c → SeedTrialOpFarGood N k a M q A (z : Ball × Smooth).2 ∧
                ∀ w : Outer, SeedTrialOpFarRegion q w → seedTrialOpFieldJet q k (z : Ball × Smooth).2 w ≤ 1 := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpFarJet_low k M
  obtain ⟨C, hC, h₂⟩ := exists_seedTrialOpFieldJet_le k
  obtain ⟨c₂, hc₂⟩ := exists_nat_ge C
  refine ⟨c₁ + c₂, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [eventually_seedTrialOpFar_place N a M Ω₀ hℓ] with ε hplace p hp hpε q hε hq hα hΩ A hkN hA
  obtain ⟨hrange, hed, hαM, hpl⟩ := hplace p hp hpε q hε hq hα hΩ A hA
  subst hε
  have hε := q.eps_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hrange.eps_le
    norm_num at this ⊢
    exact this)
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  refine ⟨hrange, h4, fun {m} hm i₀ z r hr hrε => ⟨⟨hed, hpl, hαM, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact h₁ hrange hm i₀ z hr (hrε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega))) w hw
      (hpl w hw).spot ((hpl w hw).far.of_le (by omega))
  · have hl : q.left + 1 ≤ w.1 := by
      have h₃ : q.left = -3 * q.K / q.ε := rfl
      have h₄ : q.left + 1 ≤ -(3 / 20) / q.ε := by
        rw [h₃, div_add_one hε.ne']
        refine div_le_div_of_nonneg_right ?_ hε.le
        linarith only [hrange.four_le_K, q.eps_lt_one]
      refine h₄.trans ?_
      rw [div_le_iff₀ hε, mul_comm]
      linarith only [hw.lower]
    have hr' : w.1 ≤ q.right := by
      refine (le_div_iff₀ hε).2 ?_
      rw [mul_comm]
      linarith only [hw.upper]
    refine (h₂ hrange hm i₀ z hr w hl hr' hw.norm).trans ?_
    have hC' : C ≤ q.ε⁻¹ ^ c₂ := by
      have h₅ : (c₂ : ℝ) ≤ 4 ^ c₂ := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      exact hc₂.trans (h₅.trans (pow_le_pow_left₀ (by norm_num) h4 _))
    have hr₂ : r ≤ q.ε ^ c₂ := hrε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega))
    refine (mul_le_mul hC' hr₂ (bound_nonneg hr) (pow_nonneg h0 _)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]

/-- Proof of Lemma 6.2 on the outer interval: the coefficients of the small operator and of the
damping operator of the outer prescription are bounded through the order `k ≤ m
- 5` on the trial ball. -/
theorem exists_seedTrialOpFar_sup {k m a : ℕ} (hk : k + 5 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (k + 3) a q A → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpCoeffSup q k (seedTrialOpFarE q A (z : Ball × Smooth).2) (ε⁻¹ ^ c) ∧
              SeedTrialOpCoeffSup q k (seedTrialOpFarDamping q A (z : Ball × Smooth).2) (ε⁻¹ ^ c) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarE_point (m := k) (h := k) (a := a) le_rfl (by omega) ha
  obtain ⟨c₂, M₂, h₂⟩ := exists_seedTrialOpFarDamping_point (m := k) (h := k) (a := a) le_rfl (by omega)
  obtain ⟨M₃, h₃⟩ := exists_seedTrialOpFar_outerOnly (k + 1) k a ha
  obtain ⟨c₄, h₄⟩ := exists_seedTrialOpFarGood (k + 1) k a (M₁ + M₂ + M₃)
  refine ⟨c₁ + c₂ + c₄ + 1, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₄ ℓ Ω₀ hℓ] with ε h₄ p hp hpε q hε hq hα hΩ A hA i₀ z r hr hrε
  obtain ⟨-, h4, hgood⟩ := h₄ p hp hpε q hε hq hα hΩ A (Nat.le_succ k) hA
  subst hε
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  obtain ⟨H, hF⟩ := hgood hk i₀ z hr
    (hrε.trans (pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (by omega)))
  obtain ⟨o₁, o₂⟩ := h₃ q A _ (H.of_le (by omega)) hA.periodic z.2.2.1
  have hle {c : ℕ} (hc : c ≤ c₁ + c₂ + c₄) {b : ℝ} (hb : b ≤ 2) :
      q.ε⁻¹ ^ c * b ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₄ + 1) := by
    refine (mul_le_mul_of_nonneg_left (hb.trans (show (2 : ℝ) ≤ q.ε⁻¹ by linarith only [h4]))
      (pow_nonneg h0 c)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h1 (by omega)
  refine ⟨o₁.coeffSup (pow_nonneg h0 _) fun w hw hw₁ hw₂ => ?_,
    o₂.coeffSup (pow_nonneg h0 _) fun w hw hw₁ hw₂ => ?_⟩
  · obtain ⟨e₂, e₁, e₀⟩ := h₁ q A _ (H.of_le (by omega)) w ⟨hw, hw₁, hw₂⟩
    have h₅ := hle (c := c₁) (by omega) (b := q.α + seedTrialOpFieldJet q k (z : Ball × Smooth).2 w)
      (by linarith only [hF w ⟨hw, hw₁, hw₂⟩, q.alpha_lt])
    exact ⟨fun n p => (e₂ n p).trans h₅, fun p => (e₁ p).trans h₅, e₀.trans h₅⟩
  · obtain ⟨e₂, e₁, e₀⟩ := h₂ q A _ ((H.order_le (Nat.le_succ k)).of_le (by omega)) w ⟨hw, hw₁, hw₂⟩
    have h₅ := hle (c := c₂) (by omega) (b := 1 + seedTrialOpFieldJet q k (z : Ball × Smooth).2 w)
      (by linarith only [hF w ⟨hw, hw₁, hw₂⟩])
    exact ⟨fun n p => (e₂ n p).trans h₅, fun p => (e₁ p).trans h₅, e₀.trans h₅⟩

/-- Proof of Lemma 6.2 on the outer interval: the changes of the coefficients of the small operator
and of the damping operator of the outer prescription are bounded pointwise by the derivatives of
the change of the field. -/
theorem exists_seedTrialOpFar_sub_field {k m a : ℕ} (hk : k + 5 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (k + 2) a q A → ∀ (i₀ : Option UnitSphere) (z w : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ w) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpCoeffField q k (seedTrialOpFarE q A (z : Ball × Smooth).2 +
              (-1 : ℝ) • seedTrialOpFarE q A (w : Ball × Smooth).2) (ε⁻¹ ^ c)
                ((z - w : q.fieldSpace) : Ball × Smooth) ∧
            SeedTrialOpCoeffField q k (seedTrialOpFarDamping q A (z : Ball × Smooth).2 +
              (-1 : ℝ) • seedTrialOpFarDamping q A (w : Ball × Smooth).2) (ε⁻¹ ^ c)
                ((z - w : q.fieldSpace) : Ball × Smooth) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarE_sub_point k a ha
  obtain ⟨c₂, M₂, h₂⟩ := exists_seedTrialOpFarDamping_sub_point k a
  obtain ⟨M₃, h₃⟩ := exists_seedTrialOpFar_outerOnly k k a ha
  obtain ⟨c₄, h₄⟩ := exists_seedTrialOpFarGood k k a (M₁ + M₂ + M₃)
  refine ⟨c₁ + c₂ + c₄, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₄ ℓ Ω₀ hℓ] with ε h₄ p hp hpε q hε hq hα hΩ A hA i₀ z w r hz hw hrε
  obtain ⟨-, h4, hgood⟩ := h₄ p hp hpε q hε hq hα hΩ A le_rfl hA
  subst hε
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hrc := hrε.trans (pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (show c₄ ≤ c₁ + c₂ + c₄ by omega))
  obtain ⟨Hz, -⟩ := hgood hk i₀ z hz hrc
  obtain ⟨Hw, -⟩ := hgood hk i₀ w hw hrc
  obtain ⟨oz, dz⟩ := h₃ q A _ (Hz.of_le (by omega)) hA.periodic z.2.2.1
  obtain ⟨ow, dw⟩ := h₃ q A _ (Hw.of_le (by omega)) hA.periodic w.2.2.1
  have hle {c : ℕ} (hc : c ≤ c₁ + c₂ + c₄) (y : Outer) :
      q.ε⁻¹ ^ c * seedTrialOpFieldJet q k ((z - w : q.fieldSpace) : Ball × Smooth).2 y ≤
        q.ε⁻¹ ^ (c₁ + c₂ + c₄) * seedTrialOpFieldJet q k ((z - w : q.fieldSpace) : Ball × Smooth).2 y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hc) (seedTrialOpFieldJet_nonneg _ _ _ _)
  refine ⟨(oz.sub ow).coeffField (pow_nonneg h0 _) fun y hy hy₁ hy₂ => ?_,
    (dz.sub dw).coeffField (pow_nonneg h0 _) fun y hy hy₁ hy₂ => ?_⟩
  · obtain ⟨e₂, e₁, e₀⟩ := h₁ q A _ _ (Hz.of_le (by omega)) (Hw.of_le (by omega)) y ⟨hy, hy₁, hy₂⟩
    have h₅ := hle (show c₁ ≤ c₁ + c₂ + c₄ by omega) y
    exact ⟨fun n p => (e₂ n p).trans h₅, fun p => (e₁ p).trans h₅, e₀.trans h₅⟩
  · obtain ⟨e₂, e₁, e₀⟩ := h₂ q A _ _ (Hz.of_le (by omega)) (Hw.of_le (by omega)) y ⟨hy, hy₁, hy₂⟩
    have h₅ := hle (show c₂ ≤ c₁ + c₂ + c₄ by omega) y
    exact ⟨fun n p => (e₂ n p).trans h₅, fun p => (e₁ p).trans h₅, e₀.trans h₅⟩

/-- Lemma 6.2, the terms with `δ` on the outer interval: for a joined field whose localized norms
`𝒳_m` are at most `r ≤ ε ^ c` the damping operator of the outer prescription, without the factor
`δ`, is a small operator of the same order `m` with the bound `ε ^ (-c) (1 + r)`.
-/
theorem exists_seedTrialOpFarDamping_small {m a : ℕ} (hm : 10 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (m + 2) a q A → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ ε ^ c →
            (seedTrialOpFarDamping q A (z : Ball × Smooth).2).Small q m (ε⁻¹ ^ c * (1 + r)) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarDamping_point (m := m) (h := m - 5) (a := a) (by omega) (by omega)
  obtain ⟨M₂, h₂⟩ := exists_seedTrialOpFar_outerOnly m (m - 5) a ha
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpFarGood m (m - 5) a (M₁ + M₂)
  refine ⟨c₁ + 3 + c₃, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₃ ℓ Ω₀ hℓ] with ε h₃ p hp hpε q hε hq hα hΩ A hA i₀ z r hr hrε
  obtain ⟨hrange, h4, hgood⟩ := h₃ p hp hpε q hε hq hα hΩ A (by omega) hA
  subst hε
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ := bound_nonneg hr
  obtain ⟨H, -⟩ := hgood (by omega) i₀ z hr
    (hrε.trans (pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (by omega)))
  obtain ⟨-, o⟩ := h₂ q A _ (H.of_le (by omega)) hA.periodic z.2.2.1
  exact (o.small hrange h4 hr hr₀ zero_le_one fun w hw hw₁ hw₂ => h₁ q A _ (H.of_le (by omega)) w
    ⟨hw, hw₁, hw₂⟩).of_le (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega))
      (by linarith only [hr₀]))

end NLW
