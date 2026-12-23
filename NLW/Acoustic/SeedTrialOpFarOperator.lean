module

public import NLW.Acoustic.SeedTrialOpFarTame
public import NLW.Acoustic.SeedTrialOpOuterSmall
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Acoustic.SeedTrialOpLocalSup
import NLW.Radial.JoinedLinearOrderNorm
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.ScaleLimit
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator of the outer prescription in the localized norms

Lemma 6.2 on the outer interval. Let `A` be the outer representation of the correction of the base,
with polynomially bounded derivatives and with `∂_κ G^app` bounded below by a power of `ε`. For a
smooth joined field `(v, V)` whose localized norms `𝒳_m` are at most `r ≤ ε ^ c` the small part
`seedTrialOpFarE` of the outer prescription (see `smallOuter_seedTrialOpFarE`), with its cutoff, is
a small operator of the same order `m` with the bound `ε ^ (-c) (α + r)`. For two such fields the
difference of the operators is a small operator of order `k`, `k + 5 ≤ m`, with the bound `ε ^ (-c)
η`, where `η` bounds the norms `𝒳_k` of the difference of the fields.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The conditions on the outer representation `A` of the correction of the base: it has period one
in the angles, its derivatives of order at most `m` are at most `ε ^ (-a)`, and `∂_κ G^app ≥ ε ^ a /
2`. -/
structure SeedTrialOpCorrection (m a : ℕ) (q : JoinedParams) (A : Smooth) : Prop where
  periodic : A ∈ smallPeriodic
  jet_le : ∀ z, SeedTrialOpFarRegion q z → q.orderJet z m A ≤ q.ε⁻¹ ^ a
  low : ∀ z, SeedTrialOpFarRegion q z → 1 ≤ q.ε⁻¹ ^ a * (2 * seedTrialOpFirstAt q A z none)

/-- The conditions of the outer prescription which do not contain the fields hold for all small `ε`. -/
theorem eventually_seedTrialOpFar_place (m a M : ℕ) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (m + 2) a q A →
          JoinedLinearOrderRange q ∧ q.ε ^ (1 / 8 : ℝ) < 3 / 20 ∧ q.α * q.ε⁻¹ ^ M ≤ 1 ∧
            ∀ z, SeedTrialOpFarRegion q z → SeedTrialOpFarPlace m a q A z := by
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, seedTrialOpThreshold m ≤ ε⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  have hedge : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 8 : ℝ) < 3 / 20 := by
    have h : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ := (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [eventually_joinedLinearOrderSmall 0 (2 * Ω₀) hℓ, eventually_seedTrialOpFar (m + 2) hℓ,
    eventually_joinedActual_rounding hℓ, eventually_rounded_radial_scale_le_pow hℓ M, hlim, hedge]
    with ε hsm hfar hround hpow hthr hed p hp hpε q hε hq hα hΩ A hA
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hs := hsm p hp hpε q hε hq hα hΩ'
  have hf := hfar p hp hpε q hε hq hα
  obtain ⟨hα₀, -, hr, -⟩ := hround p hp hpε
  have hαM := hpow _ hα₀ hr
  rw [← hα] at hαM
  subst hε
  have hrange := hs.range
  have hK := hrange.four_le_K
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hrange.eps_le
    norm_num at this ⊢
    exact this)
  refine ⟨hrange, hed, ?_, fun z hz => ⟨⟨h4, ?_, hs.omega.trans hs.omega_le, hz.norm⟩,
    ⟨hf, ?_, hz.upper⟩, hz.lower, hthr, hA.jet_le z hz, hA.low z hz⟩⟩
  · rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hαM (pow_nonneg q.eps_pos.le _)
  · linarith only [hrange.four_le_S]
  · linarith only [hz.lower]

private theorem fieldNorm_bound_nonneg {q : JoinedParams} {m : ℕ} {i₀ : Option UnitSphere}
    {z : q.fieldSpace} {r : ℝ} (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :
    0 ≤ r := by
  refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
  rw [q.fieldNorm_eq]
  exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
    (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)

/-- Lemma 5.2(i): in the region of the outer prescription the derivatives of order at most `h`, `h +
5 ≤ m`, of a joined field are bounded by its localized norms of order `m`. -/
theorem exists_seedTrialOpFarJet_low (h M : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams}, JoinedLinearOrderRange q →
    ∀ {m : ℕ}, h + 5 ≤ m → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
      (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ q.ε ^ c → ∀ w : Outer,
        SeedTrialOpFarRegion q w → SeedTrialOpSpot q w → SeedTrialOpFarIn (h + 2) q w.1 →
          seedTrialOpFarJet h q (z : Ball × Smooth).2 w * q.ε⁻¹ ^ M ≤ 1 := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpFarJet_le h
  obtain ⟨C, hC, h₂⟩ := exists_seedTrialOpFieldJet_le h
  obtain ⟨c₂, hc₂⟩ := exists_nat_ge C
  refine ⟨c₁ + c₂ + M, fun {q} hq {m} hm i₀ z {r} hr hrε w hw hs hf => ?_⟩
  have hε := q.eps_pos
  have h0 := hs.inv_nonneg
  have hK := hq.four_le_K
  have hr₀ := fieldNorm_bound_nonneg hr
  have hl : q.left + 1 ≤ w.1 := by
    have h₃ : q.left = -3 * q.K / q.ε := rfl
    have h₄ : q.left + 1 ≤ -(3 / 20) / q.ε := by
      rw [h₃, div_add_one hε.ne']
      refine div_le_div_of_nonneg_right ?_ hε.le
      linarith only [hK, q.eps_lt_one]
    refine h₄.trans ?_
    rw [div_le_iff₀ hε, mul_comm]
    linarith only [hw.lower]
  have hr' : w.1 ≤ q.right := by
    refine (le_div_iff₀ hε).2 ?_
    rw [mul_comm]
    linarith only [hw.upper]
  have h₃ := h₂ hq hm i₀ z hr w hl hr' hw.norm
  have hC' : C ≤ q.ε⁻¹ ^ c₂ := hc₂.trans (hs.natCast_le c₂)
  have h₅ : seedTrialOpFarJet h q (z : Ball × Smooth).2 w ≤ q.ε⁻¹ ^ (c₁ + c₂) * q.ε ^ (c₁ + c₂ + M) := by
    refine (h₁ q _ w hs hf).trans ?_
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul hC' hrε hr₀ (pow_nonneg h0 _)))
      (pow_nonneg h0 _)
  refine (mul_le_mul_of_nonneg_right h₅ (pow_nonneg h0 M)).trans_eq ?_
  rw [mul_right_comm, ← pow_add, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]

/-- The small operator of the outer prescription vanishes where its cutoff vanishes. -/
theorem seedTrialOpFarE_eq_zero_of_good {q : JoinedParams} {A V : Smooth} (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)
    (h₂ : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₂ q A V k n))
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₁ q A V k))
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGap q A))
    (hR : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGapRate q A)) (w : Outer)
    (hw : 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1) :
    (seedTrialOpFarE q A V).OuterForall fun e => (e : Outer → ℝ) w = 0 := by
  refine seedTrialOpFarE_eq_zero h₂ h₁ hW hR ?_
  rcases hw with hw | hw
  · refine (seedTrialOpFarWeight_support hed w.1).resolve_left fun h => ?_
    exact absurd (mem_seedTrialOpFarSet.1 h).1 hw.not_gt
  · have hc : Continuous fun x : ℝ => 1 + q.ε * x := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with x hx
    exact seedTrialOpFarWeight_eq_zero (.inr hx.le)

/-- Lemma 6.2 on the outer interval: for a joined field whose localized norms `𝒳_m` are at most `r ≤
ε ^ c` the small part of the outer prescription is a small operator of the same order `m` with the
bound `ε ^ (-c) (α + r)`. The exponent depends only on `m` and on the exponent `a` in the conditions
on the correction `A` of the base. -/
theorem exists_seedTrialOpFarE_small {m a : ℕ} (hm : 10 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (m + 3) a q A → ∀ (i₀ : Option UnitSphere)
          (z : q.fieldSpace) {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
            r ≤ ε ^ c →
              (seedTrialOpFarE q A (z : Ball × Smooth).2).Small q m (ε⁻¹ ^ c * (q.α + r)) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarE_point (m := m) (h := m - 5) (a := a) (by omega)
    (by omega) ha
  obtain ⟨M₂, h₂⟩ := exists_seedTrialOpFar_spreadable (m + 1) (m - 5) a ha
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpFarJet_low (m - 5) (M₁ + M₂)
  refine ⟨c₁ + c₃ + 3, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [eventually_seedTrialOpFar_place (m + 1) a (M₁ + M₂) Ω₀ hℓ, self_mem_nhdsWithin]
    with ε hplace hε₀ p hp hpε q hε hq hα hΩ A hA i₀ z r hr hrε
  obtain ⟨hrange, hed, hαM, hpl⟩ := hplace p hp hpε q hε hq hα hΩ A hA
  subst hε
  have hε := q.eps_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hrange.eps_le
    norm_num at this ⊢
    exact this)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ := fieldNorm_bound_nonneg hr
  have hrc : r ≤ q.ε ^ c₃ :=
    hrε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega))
  have hgood : SeedTrialOpFarGood (m + 1) (m - 5) a (M₁ + M₂) q A (z : Ball × Smooth).2 :=
    ⟨hed, hpl, hαM, fun w hw => h₃ hrange (by omega) i₀ z hr hrc w hw (hpl w hw).spot
      ((hpl w hw).far.of_le (by omega))⟩
  obtain ⟨s₂, s₁, sW, sR⟩ := h₂ q A _ (hgood.of_le (by omega))
  have hsmall := small_of_outer hrange hr q.alpha_pos.le (pow_nonneg h0 c₁)
    (E := seedTrialOpFarE q A (z : Ball × Smooth).2) (seedTrialOpFarE_comm q A _)
    (seedTrialOpFarE_mem_smallPeriodic q s₂ s₁ sW sR hA.periodic z.2.2.1)
    ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩ (seedTrialOpFarE_eq_zero_of_good hed s₂ s₁ sW sR)
    fun w hw hw₁ hw₂ => h₁ q A _ (hgood.of_le (by omega)) w ⟨hw, hw₁, hw₂⟩
  refine hsmall.of_le (by have := q.alpha_pos.le; positivity) ?_
  have h₅ : (25 : ℝ) ≤ q.ε⁻¹ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) h4 3
    linarith only [this]
  have h₆ : 0 ≤ q.α + r := add_nonneg q.alpha_pos.le hr₀
  calc 25 * (q.ε⁻¹ ^ c₁ * (q.α + r)) ≤ q.ε⁻¹ ^ 3 * (q.ε⁻¹ ^ c₁ * (q.α + r)) := by gcongr
    _ = q.ε⁻¹ ^ (c₁ + 3) * (q.α + r) := by ring
    _ ≤ q.ε⁻¹ ^ (c₁ + c₃ + 3) * (q.α + r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) h₆

/-- Lemma 6.2 on the outer interval: the small operator of the outer prescription depends on the
trial field in a Lipschitz way in the localized norms of order `k`, `k + 5 ≤ m`. -/
theorem exists_seedTrialOpFarE_sub {k m a : ℕ} (hk : k + 5 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (k + 2) a q A → ∀ (i₀ : Option UnitSphere)
          (z w : q.fieldSpace) {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
            (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ w) ≤ r) → r ≤ ε ^ c → ∀ {η : ℝ},
              (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet k i₀ (z - w)) ≤ η) →
                (seedTrialOpFarE q A (z : Ball × Smooth).2 +
                  (-1 : ℝ) • seedTrialOpFarE q A (w : Ball × Smooth).2).Small q k (ε⁻¹ ^ c * η) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarE_sub_point k a ha
  obtain ⟨M₂, h₂⟩ := exists_seedTrialOpFar_spreadable k k a ha
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpFarJet_low k (M₁ + M₂)
  refine ⟨c₁ + c₃ + 3, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [eventually_seedTrialOpFar_place k a (M₁ + M₂) Ω₀ hℓ, self_mem_nhdsWithin]
    with ε hplace hε₀ p hp hpε q hε hq hα hΩ A hA i₀ z w r hz hw hrε η hη
  obtain ⟨hrange, hed, hαM, hpl⟩ := hplace p hp hpε q hε hq hα hΩ A hA
  subst hε
  have hε := q.eps_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hrange.eps_le
    norm_num at this ⊢
    exact this)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hη₀ := fieldNorm_bound_nonneg hη
  have hrc : r ≤ q.ε ^ c₃ :=
    hrε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega))
  have hgood (z : q.fieldSpace) (hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :
      SeedTrialOpFarGood k k a (M₁ + M₂) q A (z : Ball × Smooth).2 :=
    ⟨hed, hpl, hαM, fun w hw => h₃ hrange hk i₀ z hz hrc w hw (hpl w hw).spot (hpl w hw).far⟩
  have hs (z : q.fieldSpace) (hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :=
    h₂ q A _ ((hgood z hz).of_le (M' := M₂) (by omega))
  have hper (z : q.fieldSpace) (hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :=
    seedTrialOpFarE_mem_smallPeriodic q (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2.1 (hs z hz).2.2.2
      hA.periodic z.2.2.1
  have hzero (z : q.fieldSpace) (hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :=
    seedTrialOpFarE_eq_zero_of_good hed (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2.1 (hs z hz).2.2.2
  have hsub {e e' : Smooth} {y : Outer} (h : (e : Outer → ℝ) y = 0) (h' : (e' : Outer → ℝ) y = 0) :
      ((e + (-1 : ℝ) • e' : Smooth) : Outer → ℝ) y = 0 := by
    change (e : Outer → ℝ) y + (-1 : ℝ) * (e' : Outer → ℝ) y = 0
    rw [h, h', mul_zero, add_zero]
  have hsmall := small_of_outer hrange hη le_rfl (pow_nonneg h0 c₁)
    (E := seedTrialOpFarE q A (z : Ball × Smooth).2 +
      (-1 : ℝ) • seedTrialOpFarE q A (w : Ball × Smooth).2)
    (fun k n => congrArg₂ (fun u v => u + (-1 : ℝ) • v) (seedTrialOpFarE_comm q A _ k n)
      (seedTrialOpFarE_comm q A _ k n))
    ⟨fun k n => add_mem ((hper z hz).1 k n) (Subalgebra.smul_mem _ ((hper w hw).1 k n) _),
      fun k => add_mem ((hper z hz).2.1 k) (Subalgebra.smul_mem _ ((hper w hw).2.1 k) _),
      add_mem (hper z hz).2.2 (Subalgebra.smul_mem _ (hper w hw).2.2 _)⟩
    ⟨fun _ _ => (congrArg (0 + ·) (smul_zero _)).trans (add_zero _),
      fun _ => (congrArg (0 + ·) (smul_zero _)).trans (add_zero _),
      (congrArg (0 + ·) (smul_zero _)).trans (add_zero _)⟩
    (fun y hy => ⟨fun k n => hsub ((hzero z hz y hy).1 k n) ((hzero w hw y hy).1 k n),
      fun k => hsub ((hzero z hz y hy).2.1 k) ((hzero w hw y hy).2.1 k),
      hsub (hzero z hz y hy).2.2 (hzero w hw y hy).2.2⟩)
    fun y hy hy₁ hy₂ => by
      rw [zero_add]
      exact h₁ q A _ _ ((hgood z hz).of_le (by omega)) ((hgood w hw).of_le (by omega)) y ⟨hy, hy₁, hy₂⟩
  refine hsmall.of_le (by positivity) ?_
  have h₅ : (25 : ℝ) ≤ q.ε⁻¹ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) h4 3
    linarith only [this]
  rw [zero_add]
  calc 25 * (q.ε⁻¹ ^ c₁ * η) ≤ q.ε⁻¹ ^ 3 * (q.ε⁻¹ ^ c₁ * η) := by gcongr
    _ = q.ε⁻¹ ^ (c₁ + 3) * η := by ring
    _ ≤ q.ε⁻¹ ^ (c₁ + c₃ + 3) * η :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hη₀

end NLW
