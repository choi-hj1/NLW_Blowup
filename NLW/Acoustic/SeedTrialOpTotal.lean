module

public import NLW.Acoustic.SeedTrialOpBallPoint
public import NLW.Acoustic.SeedTrialOpFarCoeff
public import NLW.Acoustic.SeedTrialOpSolver
public import NLW.Acoustic.SeedTrialOpWaveShift
import NLW.Acoustic.SeedTrialOpSum
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operators of the trial fields of the seed

Lemma 6.2, for the contraction in the proof of Proposition 6.1. For a smooth joined field `z = (v,
V)` the operator `seedTrialOpTotal` is the sum of the part of the physical prescription at `v`, of
the small part of the outer prescription at `V`, and of the change of `∂_x (P₁ ∂_x)` between the
angles of the two representations. The operator `seedTrialOpTotalDamping` is the averaged variation
of the damping term, without the factor `δ`. Both extend to all fields in the trial ball of radius
`ε ^ Br`, and the extensions satisfy the conditions `SeedTrialBounds` of the solver of the seed,
under the hypotheses of `exists_eventually_seedTrialBounds`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The small operator of a smooth trial field: the two prescriptions with their partition and the change of the
large coefficient between the angles of the two representations. -/
@[expose] noncomputable def seedTrialOpTotal (q : JoinedParams) (g : ℝ → ℝ) (A P₁ : Smooth) (z : q.fieldSpace) :
    JoinedSmallOperator :=
  seedTrialOpBallPart q g (z : Ball × Smooth).1 +
    (seedTrialOpFarE q A (z : Ball × Smooth).2 + seedTrialOpWaveShift q A P₁)

/-- The damping operator of a smooth trial field, without the factor `δ`. -/
@[expose] noncomputable def seedTrialOpTotalDamping (q : JoinedParams) (g : ℝ → ℝ) (A : Smooth)
    (z : q.fieldSpace) : JoinedSmallOperator :=
  seedTrialOpDampingPart q g (z : Ball × Smooth).1 + seedTrialOpFarDamping q A (z : Ball × Smooth).2

/-- Lemma 6.2: on the smooth joined fields whose localized norms `𝒳_m` are at most `r ≤ ε ^ c` the
operators of the trial fields are small of the same order `m` with the bound `ε ^ (-c) (α + r)`, the
damping operators are small with the bound `ε ^ (-c) (1 + r)`, and the coefficients of both depend
on the field in a Lipschitz way with the constant `ε ^ (-c)`. The exponent depends only on the
orders and on the exponent `a` in the conditions on the base. -/
theorem exists_seedTrialOpTotal_family {m mid a : ℕ} (hm : 10 ≤ m) (hmid : mid + 5 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (m + 3) a q A →
          SeedTrialOpWaveBase (m + 2) a q A P₁ → ∀ (y₀ : UnitSphere) {r : ℝ}, 0 ≤ r → r ≤ ε ^ c →
            SeedTrialOpFamily q m mid y₀ r (ε⁻¹ ^ c * (q.α + r)) (ε⁻¹ ^ c) (seedTrialOpTotal q g A P₁) ∧
              SeedTrialOpFamily q m mid y₀ r (ε⁻¹ ^ c * (1 + r)) (ε⁻¹ ^ c) (seedTrialOpTotalDamping q g A) := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpBallPart_small (m := m) (by omega)
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpBallPart_sup (k := mid) hmid
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpBallPart_sub_field (k := mid) hmid
  obtain ⟨c₄, h₄⟩ := exists_seedTrialOpBallPart_sub_field (k := 0) (m := m) (by omega)
  obtain ⟨c₅, h₅⟩ := exists_seedTrialOpFarE_small (a := a) hm ha
  obtain ⟨c₆, h₆⟩ := exists_seedTrialOpFarDamping_small (a := a) hm ha
  obtain ⟨c₇, h₇⟩ := exists_seedTrialOpFar_sup (k := mid) (a := a) hmid ha
  obtain ⟨c₈, h₈⟩ := exists_seedTrialOpFar_sub_field (k := mid) (a := a) hmid ha
  obtain ⟨c₉, h₉⟩ := exists_seedTrialOpFar_sub_field (k := 0) (m := m) (a := a) (by omega) ha
  obtain ⟨c₀, h₀⟩ := exists_seedTrialOpWaveShift_small m a
  obtain ⟨M, hM⟩ := exists_seedTrialOpFar_spreadable 0 0 a ha
  obtain ⟨c', hgood⟩ := exists_seedTrialOpFarGood 0 0 a M
  let N : ℕ := c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + c₀ + c'
  refine ⟨N + 2, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, h₃ ℓ Ω₀ hℓ, h₄ ℓ Ω₀ hℓ, h₅ ℓ Ω₀ hℓ, h₆ ℓ Ω₀ hℓ, h₇ ℓ Ω₀ hℓ, h₈ ℓ Ω₀ hℓ,
    h₉ ℓ Ω₀ hℓ, h₀ ℓ Ω₀ hℓ, hgood ℓ Ω₀ hℓ, self_mem_nhdsWithin] with ε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hgood hε₀
      p hp hpε q hε hq hα hΩ g hg A P₁ hA hP y₀ r hr hrε
  have hε₀ : 0 < ε := hε₀
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hA' {k : ℕ} (hk : k ≤ m + 3) : SeedTrialOpCorrection k a q A := hA.of_le hk
  have e₁ := h₁ p hp hpε q hε hq hα hΩ g hg (some y₀)
  have e₂ := h₂ p hp hpε q hε hq hα hΩ g hg (some y₀)
  have e₃ := h₃ p hp hpε q hε hq hα hΩ g hg (some y₀)
  have e₄ := h₄ p hp hpε q hε hq hα hΩ g hg (some y₀)
  have e₅ := h₅ p hp hpε q hε hq hα hΩ A hA (some y₀)
  have e₆ := h₆ p hp hpε q hε hq hα hΩ A (hA' (by omega)) (some y₀)
  have e₇ := h₇ p hp hpε q hε hq hα hΩ A (hA' (by omega)) (some y₀)
  have e₈ := h₈ p hp hpε q hε hq hα hΩ A (hA' (by omega)) (some y₀)
  have e₉ := h₉ p hp hpε q hε hq hα hΩ A (hA' (by omega)) (some y₀)
  obtain ⟨-, h4, hgood⟩ := hgood p hp hpε q hε hq hα hΩ A le_rfl (hA' (by omega))
  rw [hε] at h4
  have h1 : 1 ≤ ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ ε⁻¹ := by linarith only [h4]
  have hrle {c : ℕ} (hc : c ≤ N) : r ≤ ε ^ c :=
    hrε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by omega))
  have hα₀ := q.alpha_pos.le
  have hα₁ : q.α ≤ 1 := by linarith only [q.alpha_lt]
  let Λ : ℝ := ε⁻¹ ^ N
  have hΛ : 0 ≤ Λ := pow_nonneg h0 N
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ h1
  have hup {c : ℕ} (hc : c ≤ N) : ε⁻¹ ^ c ≤ Λ := pow_le_pow_right₀ h1 hc
  have hup' {c : ℕ} (hc : c ≤ N) {x : ℝ} (hx : 0 ≤ x) : ε⁻¹ ^ c * x ≤ Λ * x :=
    mul_le_mul_of_nonneg_right (hup hc) hx
  have hpos {c : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ε⁻¹ ^ c * x := mul_nonneg (pow_nonneg h0 c) hx
  have hr1 : 0 ≤ 1 + r := by linarith only [hr]
  have hαr : 0 ≤ q.α + r := add_nonneg hα₀ hr
  have one₁ : ∀ _ : Outer, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have one₂ : ∀ _ : Cell, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hJ₁ (k : ℕ) (F : Smooth) := seedTrialOpFieldJet_nonneg q k F
  have hJ₂ (k : ℕ) (f : Ball) := smallCenterFrameJet_nonneg smallCoordinates q.Ω k f
  -- the four families and the constant one
  have F₁ : SeedTrialOpFamily q m mid y₀ r (Λ * r) Λ fun z => seedTrialOpBallPart q g (z : Ball × Smooth).1 :=
    { size_nonneg := mul_nonneg hΛ hr
      bound_nonneg := hΛ
      small := fun z hz => (e₁ z hz (hrle (by omega))).2.1.of_le (hpos hr) (hup' (by omega) hr)
      sup := fun z hz => (e₂ z hz (hrle (by omega))).1.mono (hup (by omega)) one₁ one₂
      low := fun z w hz hw => (e₄ w z hw hz (hrle (by omega))).1.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _)
      step := fun z w hz hw => (e₃ w z hw hz (hrle (by omega))).1.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _) }
  have F₂ : SeedTrialOpFamily q m mid y₀ r (Λ * (1 + r)) Λ fun z => seedTrialOpDampingPart q g (z : Ball × Smooth).1 :=
    { size_nonneg := mul_nonneg hΛ hr1
      bound_nonneg := hΛ
      small := fun z hz => (e₁ z hz (hrle (by omega))).2.2.of_le (hpos hr1) (hup' (by omega) hr1)
      sup := fun z hz => (e₂ z hz (hrle (by omega))).2.mono (hup (by omega)) one₁ one₂
      low := fun z w hz hw => (e₄ w z hw hz (hrle (by omega))).2.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _)
      step := fun z w hz hw => (e₃ w z hw hz (hrle (by omega))).2.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _) }
  have F₃ : SeedTrialOpFamily q m mid y₀ r (Λ * (q.α + r)) Λ fun z => seedTrialOpFarE q A (z : Ball × Smooth).2 :=
    { size_nonneg := mul_nonneg hΛ hαr
      bound_nonneg := hΛ
      small := fun z hz => (e₅ z hz (hrle (by omega))).of_le (hpos hαr) (hup' (by omega) hαr)
      sup := fun z hz => (e₇ z hz (hrle (by omega))).1.mono (hup (by omega)) one₁ one₂
      low := fun z w hz hw => (e₉ w z hw hz (hrle (by omega))).1.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _)
      step := fun z w hz hw => (e₈ w z hw hz (hrle (by omega))).1.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _) }
  have F₄ : SeedTrialOpFamily q m mid y₀ r (Λ * (1 + r)) Λ fun z => seedTrialOpFarDamping q A (z : Ball × Smooth).2 :=
    { size_nonneg := mul_nonneg hΛ hr1
      bound_nonneg := hΛ
      small := fun z hz => (e₆ z hz (hrle (by omega))).of_le (hpos hr1) (hup' (by omega) hr1)
      sup := fun z hz => (e₇ z hz (hrle (by omega))).2.mono (hup (by omega)) one₁ one₂
      low := fun z w hz hw => (e₉ w z hw hz (hrle (by omega))).2.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _)
      step := fun z w hz hw => (e₈ w z hw hz (hrle (by omega))).2.mono (hup (by omega)) (hJ₁ _ _) (hJ₂ _ _) }
  have F₅ : SeedTrialOpFamily q m mid y₀ r (Λ * q.α) Λ fun _ => seedTrialOpWaveShift q A P₁ := by
    have hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet 5 none 0) ≤ 0 := fun y => by
      rw [map_zero]
      exact (q.slotNorm_zero (some y)).le
    have H := (hgood (m := 5) le_rfl none 0 hz (pow_nonneg hε₀.le _)).1
    obtain ⟨s₁, s₂⟩ := h₀ p hp hpε q hε hq hα hΩ A P₁ hA.periodic hP (hM q A _ H).2.2.1
    have hle := hup' (c := c₀) (by omega) hα₀
    refine .const (mul_nonneg hΛ hα₀) hΛ (s₁.of_le (hpos hα₀) hle) ((s₂.order_le (by omega)).mono ?_ one₁ one₂)
    exact hle.trans (mul_le_of_le_one_right hΛ hα₁)
  have h16 : (16 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith only [h4]
  have hN {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ 16 * y) : Λ * x ≤ ε⁻¹ ^ (N + 2) * y := by
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hxy.trans (mul_le_mul_of_nonneg_right h16 hy)) hΛ
  have hN₁ {x : ℝ} (hx : x ≤ 16) : Λ * x ≤ ε⁻¹ ^ (N + 2) := by
    have h := hN (x := x) (y := 1) zero_le_one (by linarith only [hx])
    rwa [mul_one] at h
  refine ⟨(F₁.add (F₃.add F₅)).mono ?_ ?_, (F₂.add F₄).mono ?_ ?_⟩
  · refine (le_of_eq ?_).trans (hN (x := 2 * (r + 2 * (q.α + r + q.α))) hαr (by linarith only [hr, hα₀]))
    ring
  · refine (le_of_eq ?_).trans (hN₁ (x := 3) (by norm_num))
    ring
  · refine (le_of_eq ?_).trans (hN (x := 4 * (1 + r)) hr1 (by linarith only [hr1]))
    ring
  · refine (le_of_eq ?_).trans (hN₁ (x := 2) (by norm_num))
    ring

/-- Lemma 6.2, for the contraction in the proof of Proposition 6.1: the hypotheses of the solver of
the seed on the trial operators. Let `32 ≤ mid`, `mid + 7 ≤ m`. There is an exponent `c'`, which
depends only on the orders and on the exponent `a` in the conditions on the base, such that for
every `Br > c'` and all small `ε` the operators of the smooth trial fields extend to the trial ball
of radius `r = ε ^ Br`, and the extensions satisfy `SeedTrialBounds` with the size `ε ^ (-c') r` of
the small operator, the size `ε ^ (-c')` of the damping and the Lipschitz constants `ε ^ (-c') r`.
The extensions are the limits, in the operator norm, of the operators of smooth fields which
converge to the trial field in the norm of order `m`. The source `chirp` of the damping is an
arbitrary source of order `m`.

The base enters through `g`, whose derivative is the radial solution `q.v`, through the correction `A` of the
outer potential, and through the large coefficient `P₁`. -/
theorem exists_eventually_seedTrialBounds {m mid a : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m) (h₇ : mid + 7 ≤ m)
    (ha : 2 ≤ a) : ∃ c' : ℕ, ∀ Br : ℕ, c' + 1 ≤ Br → ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (m + 3) a q A →
          SeedTrialOpWaveBase (m + 2) a q A P₁ → ∀ y₀ : UnitSphere,
            ∃ Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀),
              SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotal q g A P₁) Ev ∧
              SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotalDamping q g A) Ed ∧
              ∀ chirp : q.SupSource m y₀, ∃ b : ℝ,
                JoinedParams.SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp (q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br)
                  (q.ε⁻¹ ^ c') (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) b := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpTotal_family (m := m) (mid := mid) (a := a) (by omega) (by omega) ha
  obtain ⟨c₂, h₂⟩ := exists_seedTrialBounds_of_family h₃₂ hmid h₇
  refine ⟨c₁ + c₂ + 1, fun Br hBr ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall (m + 1) (2 * Ω₀) hℓ,
    eventually_joinedActual_rounding hℓ, eventually_rounded_radial_scale_le_pow hℓ Br]
    with ε h₁ hsm hround hpow p hp hpε q hε hq hα hΩ g hg A P₁ hA hP y₀
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hs := hsm p hp hpε q hε hq hα hΩ'
  obtain ⟨hα₀, -, hr, -⟩ := hround p hp hpε
  have hαr := hpow _ hα₀ hr
  rw [← hα] at hαr
  have h₁ := h₁ p hp hpε q hε hq hα hΩ g hg A P₁ hA hP y₀ (r := 2 * ε ^ Br)
  subst hε
  have hε := q.eps_pos
  have h4 := hs.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ : 0 < q.ε ^ Br := pow_pos hε _
  have hε4 : 4 * q.ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h4 hε.le
    rwa [inv_mul_cancel₀ hε.ne'] at this
  have h2r : 2 * q.ε ^ Br ≤ q.ε ^ c₁ := by
    have h₃ : q.ε ^ Br ≤ q.ε ^ (c₁ + 1) := pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega)
    have h₄ : 2 * q.ε ^ (c₁ + 1) ≤ q.ε ^ c₁ := by
      rw [pow_succ]
      nlinarith only [hε4, pow_pos hε c₁]
    linarith only [h₃, h₄]
  obtain ⟨F, G⟩ := h₁ (by positivity) h2r
  have hsize : q.ε⁻¹ ^ c₁ * (q.α + 2 * q.ε ^ Br) ≤ q.ε⁻¹ ^ (c₁ + c₂ + 1) * q.ε ^ Br := by
    refine (mul_le_mul_of_nonneg_left (show q.α + 2 * q.ε ^ Br ≤ q.ε⁻¹ * q.ε ^ Br by
      have := mul_le_mul_of_nonneg_right h4 hr₀.le
      linarith only [hαr, this, hr₀]) (pow_nonneg h0 _)).trans ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hr₀.le
  have hdamp : q.ε⁻¹ ^ c₁ * (1 + 2 * q.ε ^ Br) ≤ q.ε⁻¹ ^ (c₁ + c₂ + 1) := by
    have hr₁ : q.ε ^ Br ≤ 1 := pow_le_one₀ hε.le q.eps_lt_one.le
    refine (mul_le_mul_of_nonneg_left (show 1 + 2 * q.ε ^ Br ≤ q.ε⁻¹ by linarith only [h4, hr₁])
      (pow_nonneg h0 _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h1 (by omega)
  obtain ⟨Ev, Ed, hEv, hEd, hb⟩ := h₂ hs hr₀ (F.mono hsize le_rfl) (G.mono hdamp le_rfl)
  refine ⟨Ev, Ed, hEv, hEd, fun chirp => ?_⟩
  obtain ⟨b, hb⟩ := hb chirp
  have hlip : q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ c₁ * q.ε ^ Br) ≤ q.ε⁻¹ ^ (c₁ + c₂ + 1) * q.ε ^ Br := by
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hr₀.le
  have hη : 0 ≤ q.ε⁻¹ ^ (c₁ + c₂ + 1) * q.ε ^ Br := by positivity
  have h := hb.mono hη le_rfl hlip hlip
  exact ⟨b, { h with
    damping_lipschitz := fun v hv w hw u hu y => (h.damping_lipschitz v hv w hw u hu y).trans
      (mul_le_mul_of_nonneg_right hlip (JoinedParams.supNorm_nonneg _)) }⟩

end NLW
