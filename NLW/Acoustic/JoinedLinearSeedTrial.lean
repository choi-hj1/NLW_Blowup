module

public import NLW.Acoustic.JoinedLinearSeedOperator
public import NLW.Acoustic.JoinedLinearSeedSolver
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearDefsWave

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solver of the seed for small parameters

Lemma 6.2 and Proposition 6.1. Assume that the operator of each trial field is a limit of small
operators with smooth coefficients of size `ε ^ (-c') r`, where `r` is the radius of the trial ball,
with the other bounds of `SeedTrialBounds`, assume the conclusion of Proposition 5.3
(`SeedLinearTheory`), and let the source be small. If `r` is a sufficiently high power of `ε`,
Proposition 5.3 applies to the operator of every trial field, with the damping up to a positive
bound which depends on all parameters, and all smallness conditions of the contraction hold. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

namespace JoinedParams

/-- Lemma 6.2, the assumed properties of the operators of the trial fields in the ball of radius
`r`. `Ev v` is the small part of the operator of `v` and `Ed v` the damping term, on fields of order
`32`.

* Both are limits in norm, at fixed parameters, of small operators with smooth coefficients. The
size   of the coefficients is at most `η` for `Ev v`, and at most `M` for `Ed v`.
* The coefficients depend on the trial field with the Lipschitz constant `t`, respectively `d`, in
the   localized norms of order zero, and with the constant `t'` in the norm of order `mid`. The
field `u`   to which the difference is applied belongs to the ball.
* The difference of the damping source and the damping term is a source of order `mid` of size `b`.

The numbers `M ≥ 0`, `d` and `b ≥ 0` are arbitrary. -/
structure SeedTrialBounds (q : JoinedParams) {m mid : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m)
    (y₀ : UnitSphere)
    (Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
    (chirp : q.SupSource m y₀) (r η M t t' d b : ℝ) : Prop where
  size_nonneg : 0 ≤ M
  bound_nonneg : 0 ≤ b
  trial_limit : ∀ v ∈ q.seedBall m y₀ r, ∃ E : ℕ → JoinedSmallOperator, (∀ n, (E n).Small q m η) ∧
    Tendsto (fun n => q.smallField (E n) (some y₀)) atTop (𝓝 (Ev v))
  damping_limit : ∀ v ∈ q.seedBall m y₀ r, ∃ E : ℕ → JoinedSmallOperator, (∀ n, (E n).Small q m M) ∧
    Tendsto (fun n => q.smallField (E n) (some y₀)) atTop (𝓝 (Ed v))
  trial_lipschitz : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∀ y : UnitSphere, q.sourceNorm (some y)
        ((Ev w - Ev v) (q.lowerField (h₃₂.trans hmid) (some y₀) u)) ≤
          t * q.supNorm (q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w))
  damping_lipschitz : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∀ y : UnitSphere, q.sourceNorm (some y)
        ((Ed w - Ed v) (q.lowerField (h₃₂.trans hmid) (some y₀) u)) ≤
          d * q.supNorm (q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w))
  trial_mid : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∃ g : q.Source mid (some y₀),
        (Ev w - Ev v) (q.lowerField (h₃₂.trans hmid) (some y₀) u) =
            q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧
          ‖g‖ ≤ t' * ‖q.lowerFieldSlots hmid (some y₀) (v - w)‖
  chirp_mid : ∀ v ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∃ g : q.Source mid (some y₀),
        q.lowerSourceSlots (Nat.zero_le m) (some y₀) (q.ofSupSource m y₀ chirp) -
            Ed v (q.lowerField (h₃₂.trans hmid) (some y₀) u) =
          q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧ ‖g‖ ≤ b

variable {q : JoinedParams} {m mid : ℕ} {h₃₂ : 32 ≤ mid} {hmid : mid ≤ m} {y₀ : UnitSphere}
  {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
  {src chirp : q.SupSource m y₀} {r η M t t' d b : ℝ}

/-- The conditions with larger size and larger Lipschitz constants of the undamped operators. -/
theorem SeedTrialBounds.mono (h : SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp r η M t t' d b) (hη₀ : 0 ≤ η)
    {η₁ t₁ t₂ : ℝ} (hη : η ≤ η₁) (ht : t ≤ t₁) (ht' : t' ≤ t₂) :
    SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp r η₁ M t₁ t₂ d b where
  size_nonneg := h.size_nonneg
  bound_nonneg := h.bound_nonneg
  trial_limit v hv := by
    obtain ⟨E, hE, hEt⟩ := h.trial_limit v hv
    exact ⟨E, fun n => (hE n).of_le hη₀ hη, hEt⟩
  damping_limit := h.damping_limit
  trial_lipschitz v hv w hw u hu y := (h.trial_lipschitz v hv w hw u hu y).trans
    (mul_le_mul_of_nonneg_right ht (supNorm_nonneg _))
  damping_lipschitz := h.damping_lipschitz
  trial_mid v hv w hw u hu := by
    obtain ⟨g, hg, hgb⟩ := h.trial_mid v hv w hw u hu
    exact ⟨g, hg, hgb.trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))⟩
  chirp_mid := h.chirp_mid

/-- Section 6.1: for damping at most a positive number the operator with the damping term is a limit
of small operators of size `2 η`, if `η > 0` bounds the size for the undamped ones. -/
theorem SeedTrialBounds.exists_damped_limit (h : SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp r η M t t' d b)
    (hη : 0 < η) : ∃ cap > (0 : ℝ), ∀ δ ∈ Icc 0 cap, ∀ v ∈ q.seedBall m y₀ r,
      ∃ E : ℕ → JoinedSmallOperator, (∀ n, (E n).Small q m (2 * η)) ∧
        Tendsto (fun n => q.smallField (E n) (some y₀)) atTop (𝓝 (Ev v + δ • Ed v)) := by
  have hM₀ := h.size_nonneg
  have hM : 0 < M + 1 := by linarith
  refine ⟨min 1 (η / (M + 1)), lt_min one_pos (by positivity), fun δ hδ v hv => ?_⟩
  obtain ⟨E, hE, hEt⟩ := h.trial_limit v hv
  obtain ⟨D, hD, hDt⟩ := h.damping_limit v hv
  refine ⟨fun n => E n + δ • D n, fun n => (hE n).add hη.le ?_, ?_⟩
  · have hM₁ : (D n).Small q m (M + 1) := (hD n).of_le hM₀ (by linarith)
    refine (hM₁.smul_size hδ.1 (hδ.2.trans (min_le_left _ _))).of_le (mul_nonneg hδ.1 hM.le) ?_
    exact (le_div_iff₀ hM).1 (hδ.2.trans (min_le_right _ _))
  · simp only [smallField_add_smul]
    exact hEt.add (hDt.const_smul δ)

end JoinedParams

/-- The conditions on `ε` for the budgets of the contraction. -/
private theorem budgets {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {N B c c' : ℕ} (hN : 4 * ((N : ℝ) + 1) * ε ≤ 1) :
    let r := ε ^ (B + c + c' + 1)
    let t := ε⁻¹ ^ c' * r
    2 * t ≤ ε ^ B ∧ ε⁻¹ ^ c * ε ^ (B + c + c' + 1 + (c + 1)) ≤ r / 2 ∧ ε⁻¹ ^ c * t ≤ 1 / 4 ∧
      ε⁻¹ ^ c * N * t ≤ 1 / 2 := by
  intro r t
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have hNε : 0 ≤ (N : ℝ) * ε := by positivity
  have hcancel (a b : ℕ) : ε⁻¹ ^ a * ε ^ (a + b) = ε ^ b := by
    rw [inv_pow, pow_add, inv_mul_cancel_left₀ (pow_ne_zero a hε.ne')]
  have hB₁ : ε ^ B ≤ 1 := pow_le_one₀ hε.le hε₁
  have hB₀ : 0 < ε ^ B := pow_pos hε B
  have hc₁ : ε ^ c ≤ 1 := pow_le_one₀ hε.le hε₁
  have hc₀ : 0 < ε ^ c := pow_pos hε c
  have ht : t = ε ^ c * ε * ε ^ B := by
    change ε⁻¹ ^ c' * ε ^ (B + c + c' + 1) = _
    rw [show B + c + c' + 1 = c' + (c + 1 + B) by omega, hcancel, pow_add, pow_succ]
  have hct : ε⁻¹ ^ c * t = ε * ε ^ B := by
    change ε⁻¹ ^ c * (ε⁻¹ ^ c' * ε ^ (B + c + c' + 1)) = _
    rw [show B + c + c' + 1 = c' + (c + (1 + B)) by omega, hcancel, hcancel, pow_add, pow_one]
  have hεB : ε * ε ^ B ≤ ε := mul_le_of_le_one_right hε.le hB₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht]
    have h : ε ^ c * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hc₁ hε.le
    have h₁ := mul_le_mul_of_nonneg_right h hB₀.le
    have h₂ : 2 * ε * ε ^ B ≤ 1 * ε ^ B := mul_le_mul_of_nonneg_right (by linarith) hB₀.le
    linarith
  · have hr : 0 < r := pow_pos hε _
    have h : ε⁻¹ ^ c * ε ^ (B + c + c' + 1 + (c + 1)) = r * ε := by
      rw [show B + c + c' + 1 + (c + 1) = c + (B + c + c' + 1 + 1) by omega, hcancel, pow_succ]
    rw [h]
    have h₂ : r * ε ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    linarith
  · rw [hct]
    linarith
  · have h : ε⁻¹ ^ c * N * t = N * (ε⁻¹ ^ c * t) := by ring
    rw [h, hct]
    have h₁ : (N : ℝ) * (ε * ε ^ B) ≤ N * ε := mul_le_mul_of_nonneg_left hεB hN₀
    linarith

/-- Proposition 5.3(i), as a statement, for small operators which are limits of small operators with
smooth coefficients: the conclusion of `exists_joinedLinearAt` for the order `m` and the constant
`cW` of the wave class. Nothing is proved here about its validity. -/
@[expose] def SeedLinearTheory (m : ℕ) (cW : ℝ) : Prop :=
  ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : ℕ → JoinedSmallOperator,
          (∀ n, (E n).Small q m (ε ^ B)) → ∀ (i₀ : Option UnitSphere)
            (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀),
            Tendsto (fun n => q.smallField (E n) i₀) atTop (𝓝 A) →
              Nonempty (JoinedLinearAt q P₁ m c i₀ A)

open JoinedParams in
/-- The contraction in the proof of Proposition 6.1, in the order of the parameters of Proposition
5.3. Let `32 ≤ mid ≤ m`. The hypothesis on the linear theory is Proposition 5.3, in the form
`SeedLinearTheory`. Let `c'` be the exponent of the bounds of the trial operators, given before the
angular construction. Then there are exponents `c`, `Br`, `A` and thresholds for `N₀` and `N`, which
depend on `m, mid, cW, c'` only, with `c' < Br`, such that for all small `ε` the following holds.
The radius of the trial ball is `r = ε ^ Br`. If the operators of the trial fields satisfy
`SeedTrialBounds` with the size and the Lipschitz constants `ε ^ (-c') r`, and the source is at most
`ε ^ A` in the localized norms of order `m`, then the hypotheses `SeedTheory` of the solver hold for
some positive bound of the damping, which may depend on all the data. -/
theorem exists_eventually_seedTheory {m mid : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m) {cW : ℝ}
    (hap : SeedLinearTheory m cW) (c' : ℕ) :
    ∃ c Br A N₀min Nmin : ℕ, c' + 1 ≤ Br ∧
      ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ (y₀ : UnitSphere)
            (Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
            (src chirp : q.SupSource m y₀) (M d b : ℝ),
            SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp (q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) M
              (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) d b → ‖src‖ ≤ q.ε ^ A →
            ∃ cap > (0 : ℝ), SeedTheory q P₁ m mid c y₀ Ev Ed src chirp (q.ε ^ Br) cap
              (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) d b := by
  obtain ⟨c, B, N₀min, Nmin, h⟩ := hap
  let K : ℕ := Fintype.card (JoinedLinearWord (Fin 2 ⊕ Fin 3) mid ⊕
    JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) mid)
  refine ⟨c, B + c + c' + 1, B + c + c' + 1 + (c + 1), N₀min, Nmin, by omega,
    fun N₀ hN₀ N hN w ℓ hℓ => ?_⟩
  filter_upwards [h N₀ hN₀ N hN w ℓ hℓ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (4 * ((K : ℝ) + 1)) by positivity)] with ε hε hεI
  rintro p hp hpr q rfl hqℓ hα hqN P₁ hP y₀ Ev Ed src chirp M d b hb hsrc
  have hε₀ := q.eps_pos
  have hKε : 4 * ((K : ℝ) + 1) * q.ε ≤ 1 := by
    have h₁ := (le_div_iff₀ (show (0 : ℝ) < 4 * ((K : ℝ) + 1) by positivity)).1 hεI.2.le
    linarith
  obtain ⟨b₁, b₂, b₃, b₄⟩ := budgets (B := B) (c := c) (c' := c') hε₀ q.eps_lt_one.le hKε
  have hr : 0 < q.ε ^ (B + c + c' + 1) := pow_pos hε₀ _
  have hη : 0 < q.ε⁻¹ ^ c' * q.ε ^ (B + c + c' + 1) := mul_pos (pow_pos (inv_pos.2 hε₀) _) hr
  obtain ⟨cap, hcap, hlim⟩ := hb.exists_damped_limit hη
  refine ⟨cap, hcap,
    { le_mid := h₃₂
      mid_le := hmid
      radius_pos := hr
      cap_pos := hcap
      linear := fun δ hδ v hv => ?_
      source_small := (mul_le_mul_of_nonneg_left hsrc (pow_nonneg (inv_nonneg.2 hε₀.le) c)).trans b₂
      trial_small := b₃
      mid_small := b₄
      bound_nonneg := hb.bound_nonneg
      trial_lipschitz := hb.trial_lipschitz
      damping_lipschitz := hb.damping_lipschitz
      trial_mid := hb.trial_mid
      chirp_mid := hb.chirp_mid }⟩
  obtain ⟨E, hE, hEt⟩ := hlim δ hδ v hv
  exact hε p hp hpr q rfl hqℓ hα hqN P₁ hP E
    (fun n => (hE n).of_le (by positivity) b₁) (some y₀) _ hEt

end NLW
