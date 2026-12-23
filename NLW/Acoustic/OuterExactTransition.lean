module

public import NLW.Acoustic.OuterExactSmall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The exact solution through the transition and on the outgoing interval

Section 6.3, the layer and the region beyond `s₀`. The two intervals differ in the normalization, in
the word weights and in the lower bound of the time matrix.

The transition runs in `r = s / ε²` on the tilted graphs `κ = B(ε² r)`, from a graph `r = a` with `a
≥ -M₁ log (1 / ε)`, to be taken inside the region of exactness of the interior solution, to the
fixed `R₀`. The time matrix there is bounded below by a constant, `A' ~ Γ + R̂₀`, and not by a
multiple of `s`. The growth of the energies is `C ε ^ (-C M₁)`.

The outgoing interval runs in `s` from `ε² R₀` to `3 / 2`, with a time matrix
bounded below by a multiple of `s`, and with logarithmic rate.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet

local instance instCompactSpaceUnitSphereOuterExactTransition : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The length of the transition interval is less than any inverse power. -/
private theorem eventually_transition_length (M₁ R₀ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), R₀ + M₁ * Real.log (1 / ε) ≤ ε⁻¹ := by
  have h₁ : Tendsto (fun x : ℝ ↦ R₀ / x + M₁ * (Real.log x / x)) atTop (𝓝 (0 + M₁ * 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      (((Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero).const_mul M₁)
  rw [mul_zero, add_zero] at h₁
  have h₂ := (h₁.eventually (ge_mem_nhds zero_lt_one)).and (eventually_gt_atTop (0 : ℝ))
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually h₂] with ε ⟨h, hε⟩
  have h₃ := mul_le_mul_of_nonneg_right h hε.le
  rw [one_div]
  calc
    _ = (R₀ / ε⁻¹ + M₁ * (Real.log ε⁻¹ / ε⁻¹)) * ε⁻¹ := by
      have hne := hε.ne'
      rw [add_mul, div_mul_cancel₀ _ hne, mul_assoc, div_mul_cancel₀ _ hne]
    _ ≤ 1 * ε⁻¹ := h₃
    _ = _ := one_mul _

/-- Section 6.2, Step 4 of the proof of Proposition 6.3: on `[-M₁ log (1 / ε), R₀]` the exponential
in Gronwall's inequality costs at most a fixed power of `ε⁻¹`. -/
private theorem eventually_transition_growth {q M₁ R₀ : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (hn : q * M₁ ≤ n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ a t : ℝ, -(M₁ * Real.log (1 / ε)) ≤ a → t ≤ R₀ →
        Real.exp (q * (t - a)) ≤ (ε ^ (n + 1))⁻¹ := by
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (q * R₀) ≤ ε⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [h₁, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε hR hε hε₁ a t ha ht
  have hε₀ : (0 : ℝ) < ε := hε
  have hlog : 0 ≤ Real.log (1 / ε) := by
    refine Real.log_nonneg ?_
    rw [one_div]
    exact (one_le_inv₀ hε₀).mpr hε₁.le
  have he : q * (t - a) ≤ q * R₀ + (n : ℝ) * Real.log (1 / ε) := by
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [ha, ht] :
      t - a ≤ R₀ + M₁ * Real.log (1 / ε)) hq
    have h₃ := mul_le_mul_of_nonneg_right hn hlog
    linarith only [h₂, h₃]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity), one_div, inv_pow, pow_succ,
    mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hR (by positivity)

/-- Section 6.3, the layer: the exact solution of (6.6) in the normalization `transition`, on the
whole torus times the sphere, from the tilted graph `r = a` to `r = R₀`. The comparison (the
functions of Proposition 4.3) enters through `OuterExactReference` with the weights `lam = 1`, `tau
= ε`, `θ = 1` and the constant lower bound `μ₀` of the time matrix. The start `a` is any number in
`[-M₁ log (1 / ε), R₀)`; it is to be taken inside the region of exactness of the interior solution.
The data have finite regularity. For every accuracy `B₀` there is an exponent `N` for the residual
and the data, chosen before `ε`, and independent of the radius `J`. -/
theorem eventually_outerExact_transition {m : ℕ} (hm : 12 ≤ m) {C μ₀ : ℝ} (hC : 0 < C)
    (hμ₀ : 0 < μ₀) (M₁ R₀ : ℝ) {p : ℕ} (hp : 1 ≤ p) (B₀ : ℕ) :
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
      {B : ℝ → C(X, FiniteAcousticBackground)} {a c : ℝ} {g : C(X, Vec)} {g₀ : List L → C(X, Vec)}
      {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
    4 ≤ J → -(M₁ * Real.log (1 / ε)) ≤ a → a < R₀ → ε ^ p ≤ c →
    OuterExactReference .transition (2 * (m - 1)) C (fun _ ↦ μ₀) (ε ^ p)⁻¹ 1 ε 1 (ε ^ p) (ε ^ N)
      ε α ℓ δ γ J Ω B a R₀ bg A₀ Rr S₀ f₀ →
    ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
    OuterExactTube .transition ε α ℓ δ γ B a R₀ c (ε ^ p) →
    OuterExactData J (ε ^ N) (2 * m + 3) g g₀ →
    ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution .transition hε.ne' α ℓ δ γ J Ω B a R₀ c (2 * (m - 1)) g G V ∧
      (∀ t ∈ Icc a R₀, ∀ w : List L, w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      ∀ t ∈ Ioo a R₀, ∀ v : List MixedLetter, v.length ≤ m - 5 → ∀ x,
        ‖mixedJet 1 G v t x‖ ≤ ε ^ B₀ := by
  let q := outerExactRate (m - 1) C * μ₀⁻¹
  have hq : 0 ≤ q := mul_nonneg (outerExactRate_nonneg _ hC.le) (inv_nonneg.mpr hμ₀.le)
  obtain ⟨n, hn⟩ := exists_nat_ge (q * M₁)
  obtain ⟨N, hN⟩ := eventually_outerExact_evolution hm hC hp (n + 1) B₀
  refine ⟨N, ?_⟩
  filter_upwards [hN, eventually_transition_length M₁ R₀, eventually_transition_growth (R₀ := R₀) hq hn,
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε h hlen hgr hε₁
  intro hε α ℓ δ γ J Ω B a c g g₀ bg A₀ Rr S₀ f₀ hJ ha haR hcε hE F hF hB hTube hg
  have hpow : ε ^ p ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε₁.le hp
  refine h hε (Ψ := fun t ↦ μ₀⁻¹ * t) hJ haR ?_ hcε (hpow.trans hε₁.le) le_rfl hpow hε₁.le
    (hpow.trans hε₁.le) le_rfl hE F hF hB hTube (fun _ _ ↦ hμ₀) (by fun_prop)
    (fun t _ ↦ by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul μ₀⁻¹)
    (fun t ht ↦ ?_) hg
  · refine (by linarith only [ha] : R₀ - a ≤ R₀ + M₁ * Real.log (1 / ε)).trans (hlen.trans ?_)
    exact inv_anti₀ (pow_pos hε p) hpow
  · have h₁ := hgr a t ha ht.2
    rwa [show q * (t - a) = outerExactRate (m - 1) C * (μ₀⁻¹ * t - μ₀⁻¹ * a) by
      dsimp only [q]; ring] at h₁

/-- Section 6.3, the region beyond `s₀`: the exact solution of (6.6) in the normalization `outgoing`
on `[ε² R₀, 3 / 2]`. The comparison enters through (6.9) with the word weights `lam`, `tau` (in the
paper `ε ^ (1 / 2)`, `ε ^ (9 / 4)`) and the weight `θ` of order `ε` on the potential. The time
matrix is at least `μ₀ s`. -/
theorem eventually_outerExact_outgoing {m : ℕ} (hm : 12 ≤ m) {C μ₀ : ℝ} (hC : 0 < C)
    (hμ₀ : 0 < μ₀) {p : ℕ} (hp : 1 ≤ p) (B₀ : ℕ) :
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {R₀ : ℝ}, 1 ≤ R₀ → ε ^ 2 * R₀ < 3 / 2 →
    ∀ {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {c lam tau θ : ℝ}
      {g : C(X, Vec)} {g₀ : List L → C(X, Vec)}
      {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
    4 ≤ J → ε ^ p ≤ c → ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ θ → θ ≤ 1 →
    OuterExactReference .outgoing (2 * (m - 1)) C (fun s ↦ μ₀ * s) (ε ^ p)⁻¹ lam tau θ (ε ^ p)
      (ε ^ N) ε α ℓ δ γ J Ω B (ε ^ 2 * R₀) (3 / 2) bg A₀ Rr S₀ f₀ →
    ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
    OuterExactTube .outgoing ε α ℓ δ γ B (ε ^ 2 * R₀) (3 / 2) c (ε ^ p) →
    OuterExactData J (ε ^ N) (2 * m + 3) g g₀ →
    ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B (ε ^ 2 * R₀) (3 / 2) c
        (2 * (m - 1)) g G V ∧
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ w : List L, w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ v : List MixedLetter, v.length ≤ m - 5 → ∀ x,
        ‖mixedJet 1 G v t x‖ ≤ ε ^ B₀ := by
  let q := outerExactRate (m - 1) C * μ₀⁻¹
  have hq : 0 ≤ q := mul_nonneg (outerExactRate_nonneg _ hC.le) (inv_nonneg.mpr hμ₀.le)
  obtain ⟨n, hn⟩ := exists_nat_ge q
  obtain ⟨N, hN⟩ := eventually_outerExact_evolution hm hC hp (3 * n) B₀
  refine ⟨N, ?_⟩
  filter_upwards [hN, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (3 / 2 : ℝ),
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε h h32 hε₁
  intro hε R₀ hR₀ haD α ℓ δ γ J Ω B c lam tau θ g g₀ bg A₀ Rr S₀ f₀ hJ hcε hlε hl₁ hτε hτ₁ hθε hθ₁ hE
    F hF hB hTube hg
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have hpow : ε ^ p ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε₁.le hp
  refine h hε (Ψ := fun s ↦ μ₀⁻¹ * Real.log s) hJ haD ?_ hcε hlε hl₁ hτε hτ₁ hθε hθ₁ hE F hF hB hTube
    (fun s hs ↦ mul_pos hμ₀ (ha.trans hs.1))
    (continuousOn_const.mul (Real.continuousOn_log.mono fun s hs ↦ (ha.trans_le hs.1).ne'))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) hg
  · refine (by linarith only [ha] : 3 / 2 - ε ^ 2 * R₀ ≤ 3 / 2).trans (h32.trans ?_)
    exact inv_anti₀ (pow_pos hε p) hpow
  · rw [mul_inv]
    exact (Real.hasDerivAt_log (ha.trans hs.1).ne').const_mul μ₀⁻¹
  · have hs₀ : 0 < s := ha.trans_le hs.1
    have hr : 1 ≤ s / (ε ^ 2 * R₀) := (one_le_div ha).mpr hs.1
    have hle : s / (ε ^ 2 * R₀) ≤ (ε ^ 3)⁻¹ := by
      have h₁ : (ε ^ 2 * R₀)⁻¹ ≤ (ε ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hε 2) (le_mul_of_one_le_right (sq_nonneg ε) hR₀)
      calc
        _ = s * (ε ^ 2 * R₀)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ε⁻¹ * (ε ^ 2)⁻¹ := mul_le_mul (hs.2.trans h32) h₁ (by positivity) (by positivity)
        _ = _ := by rw [← mul_inv]; ring_nf
    have hlog := Real.log_nonneg hr
    calc
      _ = Real.exp (q * Real.log (s / (ε ^ 2 * R₀))) := by
        rw [Real.log_div hs₀.ne' ha.ne']
        dsimp only [q]
        ring_nf
      _ ≤ Real.exp ((n : ℝ) * Real.log (s / (ε ^ 2 * R₀))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hlog)
      _ = (s / (ε ^ 2 * R₀)) ^ n := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ ((ε ^ 3)⁻¹) ^ n := pow_le_pow_left₀ (by positivity) hle n
      _ = _ := by rw [inv_pow, ← pow_mul]

end NLW
