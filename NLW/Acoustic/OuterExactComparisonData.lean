module

public import NLW.Acoustic.OuterExactPieces
public import NLW.Acoustic.OuterExactMono
public import NLW.Acoustic.OuterExactBudgetClose
public import NLW.Acoustic.OuterDampingLaterComparison
public import NLW.Acoustic.OuterExactPlacement
import all NLW.Acoustic.OuterExactPieces
import all NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterDampingRadius
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison data of the undamped phase from the pieces

Section 6.3. The comparison functions used for the continuation of the undamped seed are obtained
from the comparison in the layer, the solution of Lemma 4.7 between the packets and the solutions of
Proposition 4.6 in the charts. The positions of the graphs are `OuterExactGraphPlacement`, which
holds for the graphs of (4.8). The part up to the graph `s = ε² R₀` is `OuterExactInnerData`; the
outgoing part is constructed from `OuterExactOutgoingPieces`. The result is
`DampingLaterComparisonData`, which contains the two graphs for the start of the damped evolution.
The theorem is conditional: the positions, the data, the pieces and their signs are hypotheses.

The results summarized here hold under the hypotheses of
`eventually_nonempty_dampingLaterComparisonData_of_outerExact`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The part of `DampingComparisonData` which concerns the seed and the comparison
`ref₁` through the transition, with polynomial bounds of the numbers of its propagation. The
gap of the signs and sizes is `gap`. -/
structure OuterExactInnerData {n : ℕ} (pole : Fin n → UnitSphere) (ρ : Fin n → Space → UnitSphere)
    (m q N₁ N₃ : ℕ) (C₁ μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J : ℝ) (Ω : Angles) (S : Cover → ℝ)
    (height ref₁ : Phys → ℝ) (a low₁ gap margin₁ time₁ speed₁ : ℝ) : Prop where
  radius_eq : nullSphereRadius (α * L) = ε * J
  start_log : -(M₁ * Real.log (1 / ε)) ≤ a
  start_lt : a ≤ R₁
  margin₁_ge : ε ^ q ≤ margin₁
  gap_ge : ε ^ q ≤ gap
  transition : OuterExactComparison .transition (2 * (2 * m + 8 - 1)) C₁ (fun _ ↦ μ₁) 1 ε 1 q
    (ε ^ N₁) ε α L J Ω (outerExactTransitionHeight ε height) ref₁ a R₁ margin₁ time₁ speed₁ pole ρ
  time₁_ge : ε ^ q ≤ time₁
  speed₁_nonneg : 0 ≤ speed₁
  speed₁_le : speed₁ ≤ (ε ^ q)⁻¹
  height_words : ∀ r, r = a ∨ r = R₀ → ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter),
    OuterExactTangential w → 0 < w.length → w.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (outerExactTransitionHeight ε height) w (r, (θ, (y : Space)))‖ ≤ H
  seed_close : ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
    ‖dampingAmbientWord J (fun z ↦ dampingSeedPhase S z - ref₁ z) w
      (height (ε ^ 2 * a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ N₃
  budget_transition : ∀ t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
    -(1 / 4) ≤ height (t, θ, (y : Space)) →
      DampingBudget ε α L cb Cb A gap Ω ref₁ θ (height (t, θ, (y : Space))) y
  budget_seed : ∀ θ : Angles, ∀ κ ∈ Ioc low₁ K, ∀ y : UnitSphere,
    DampingBudget ε α L cb Cb A (gap / 2) Ω (dampingSeedPhase S) θ κ y

/-- What is used about one solution `G` of the leading equation over a set `U` of directions in the
composition: it is close to the transition comparison `ref₁` on the graph `s = ε² R₀`, and it has
the signs and sizes of Theorem 2 with the gap `ς` on the outgoing graphs. -/
structure OuterExactPieceSigns (ε α L J cb Cb A ς σ R₀ : ℝ) (m : ℕ) (Ω : Angles) (height ref₁ G : Phys → ℝ)
    (U : Set UnitSphere) : Prop where
  handover : ∀ y ∈ U, ∀ (θ : Angles) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
    ‖dampingAmbientWord J (fun z ↦ ref₁ z - G z) w
      (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ σ
  budget : ∀ y ∈ U, ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ θ : Angles, -(1 / 4) ≤ height (t, θ, (y : Space)) →
    DampingBudget ε α L cb Cb A ς Ω G θ (height (t, θ, (y : Space))) y

/-- The generator radius exceeds the travelled distance, for numbers of polynomial size. -/
private theorem eventually_reach (q : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {s v l J : ℝ}, ε ^ q ≤ s → 0 ≤ v →
    v ≤ (ε ^ q)⁻¹ → 0 ≤ l → l ≤ ε⁻¹ → (ε ^ (2 * q + 4))⁻¹ ≤ J →
    let K := (16 + 3 * v) / ε
    16 ≤ ε * K ∧ 3 * v ≤ ε * K ∧ outgoingReachSpeed K ε s * l < J / 16 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with ε hε s v l J hs hv₀ hv hl₀ hl hJ
  intro K
  have hε₀ := hε.1
  have hε₁ : ε ≤ 1 := hε.2.le.trans (by norm_num)
  have hK : ε * K = 16 + 3 * v := by
    simp only [K]
    field_simp
  refine ⟨by rw [hK]; linarith only [hv₀], by rw [hK]; linarith only, ?_⟩
  have hq : 0 < ε ^ q := pow_pos hε₀ q
  have hqi : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ hq).mpr (pow_le_one₀ hε₀.le hε₁)
  have hs₀ : 0 < s := hq.trans_le hs
  have hsi : s⁻¹ ≤ (ε ^ q)⁻¹ := inv_anti₀ hq hs
  have hroot : 1 / (2 * Real.sqrt s) ≤ (ε ^ q)⁻¹ := by
    have hr := Real.sqrt_pos.mpr hs₀
    by_cases h1 : s ≤ 1
    · have h : s ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith only [hs₀, h1])
      rw [one_div]
      refine le_trans (inv_anti₀ hs₀ ?_) hsi
      linarith only [h, hr]
    · have h : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (not_le.mp h1).le
      rw [one_div]
      refine le_trans (inv_le_one_of_one_le₀ ?_) hqi
      linarith only [h]
  have hεs : ε / s ≤ (ε ^ q)⁻¹ := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hε₁ hsi (inv_nonneg.mpr hs₀.le) zero_le_one).trans_eq (one_mul _)
  have hKle : K ≤ 19 * (ε ^ q)⁻¹ * ε⁻¹ := by
    simp only [K]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hv, hqi]) (inv_nonneg.mpr hε₀.le)
  have hK₀ : 0 ≤ K := by positivity
  have hsum : 1 / (2 * Real.sqrt s) + ε / s ≤ 2 * (ε ^ q)⁻¹ := by linarith only [hroot, hεs]
  have hmain : outgoingReachSpeed K ε s * l ≤ 38 * (ε ^ (2 * q + 2))⁻¹ := by
    rw [outgoingReachSpeed]
    calc K * (1 / (2 * Real.sqrt s) + ε / s) * l ≤
          (19 * (ε ^ q)⁻¹ * ε⁻¹) * (2 * (ε ^ q)⁻¹) * ε⁻¹ := by gcongr
      _ = 38 * ((ε ^ q)⁻¹ * ε⁻¹ * (ε ^ q)⁻¹ * ε⁻¹) := by ring
      _ = _ := by
        rw [← mul_inv, ← mul_inv, ← mul_inv]
        congr 2
        ring
  have hpow : (ε ^ (2 * q + 4))⁻¹ = (ε ^ (2 * q + 2))⁻¹ * (ε ^ 2)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have h2 : 1000 ≤ (ε ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos hε₀ 2)]
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1000⁻¹ * 1 := mul_le_mul (by simpa using hε.2.le) hε₁ hε₀.le (by norm_num)
      _ = _ := mul_one _
  have hX : 0 < (ε ^ (2 * q + 2))⁻¹ := inv_pos.mpr (pow_pos hε₀ _)
  rw [hpow] at hJ
  nlinarith only [hmain, hJ, mul_le_mul_of_nonneg_left h2 hX.le, hX]

private theorem eventually_log_le (M₁ R : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, R + M₁ * Real.log (1 / ε) ≤ ε⁻¹ := by
  have ho := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (2 * (|M₁| + 1)) by positivity)
  have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [hinv.eventually ho, hinv.eventually (eventually_ge_atTop (2 * |R| + 1))] with ε h₁ h₂
  have hx : 0 < ε⁻¹ := by linarith only [h₂, abs_nonneg R]
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hx] at h₁
  rw [one_div]
  have hM : 0 < |M₁| + 1 := by positivity
  have h₃ : (|M₁| + 1) * |Real.log ε⁻¹| ≤ ε⁻¹ / 2 := by
    have := mul_le_mul_of_nonneg_left h₁ hM.le
    refine this.trans_eq ?_
    field_simp
  have h₄ : M₁ * Real.log ε⁻¹ ≤ (|M₁| + 1) * |Real.log ε⁻¹| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
  linarith only [h₂, h₃, h₄, le_abs_self R]

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the comparison data of the undamped phase.
The net of caps, the frequencies `Ω`, the order `m`, the exponent `q` of the polynomial bounds, the
constants `C₀` of Lemma 4.7, `Cc`, `Cr`, `μ` of the charts, the bound `Λ`, the numbers `ℓ > 0`, `R₀
≥ 2`, `R₁`, `M₁` are fixed, with `C₀, Λ ≥ 0`, `0 < μ ≤ 1 / 8` and `Cr ≥ 1`. Then there are a
constant `C₂` and `p₀` such that for `p ≥ p₀` and all accuracies `N₁`, `N₂`, `N₃` there are
accuracies `Hr`, `N`, `A₀` as follows, for all small `ε` and every odd `p'` in the rounding
interval. From the positions of the graphs, the data up to the graph `s = ε² R₀`, the pieces of the
outgoing interval `[ε² R₀, 3 / 2]` with words through order `4 m + 22`, and the signs of every piece
with twice the gap, one obtains `DampingLaterComparisonData` with the constants `C₂`, `μ` and the
exponent `p + 1`. -/
theorem eventually_nonempty_dampingLaterComparisonData_of_outerExact {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (m q : ℕ)
    {C₀ Cc Cr μ Λ ℓ R₀ : ℝ} (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hμ₀ : 0 < μ) (hμ : μ ≤ 1 / 8) (hCr : 1 ≤ Cr) (hℓ : 0 < ℓ) (hR₀ : 2 ≤ R₀) (R₁ M₁ : ℝ) :
    ∃ C₂ > (0 : ℝ), ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ N₁ N₂ N₃ : ℕ, ∃ Hr N A₀ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p' : ℕ, Odd p' → |(p' : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p' : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → ∀ {κ : Type} [Fintype κ] {k : ℕ} {C₁ μ₁ H K low cb Cb A J R c₀ a' b' Γ Rs : ℝ}
        {S : Cover → ℝ} {height ref₁ : Phys → ℝ}
        {a a₂ t₀ s₀ later start low₁ level gap margin₁ time₁ speed₁ : ℝ}
        {cen : κ → UnitSphere} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}
        {Gs : Phys → ℝ} {Gc : κ → Phys → ℝ},
      ε ^ 2 ≤ a' →
      OuterExactGraphPlacement ε K low R₀ height a a₂ t₀ s₀ later start low₁ level →
      OuterExactInnerData pole ρ m (p + 1) N₁ N₃ C₁ μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J Ω S height ref₁
        a low₁ gap margin₁ time₁ speed₁ →
      OuterExactOutgoingPieces pole ρ (4 * m + 18) q p Hr N A₀ k C₀ Cc Cr μ Λ ε α ℓ c₀ J R a' b' (ε ^ 2 * R₀)
        (3 / 2) (ε ^ 2 * R₀ / 2) Γ Rs Ω height cen D Ri Gi V P Gs Gc →
      OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ Gs
        (outerExactSlowSet (ε * J) R cen) →
      (∀ k, OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ (Gc k)
        {y | (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k))}) →
      Nonempty (DampingLaterComparisonData pole ρ m (p + 1) N₁ N₂ N₃ C₁ C₂ μ₁ μ M₁ R₀ R₁ H ε α L K low
        cb Cb A Ω S) := by
  obtain ⟨C₂, hC₂, p₁, hmain⟩ :=
    eventually_exists_outerExact_outgoing_reference hnet Ω (4 * m + 18) q (Cc := Cc) hC₀ hΛ hμ hμ₀.le hCr
  refine ⟨C₂, hC₂, p₁ + 3, fun p hp N₁ N₂ N₃ ↦ ?_⟩
  obtain ⟨Hr, N, A₀, hmain⟩ := hmain p (by omega) N₂ (N₃ + 1 + (p + 3))
  refine ⟨Hr, N, A₀, ?_⟩
  have hR₀₀ : 0 < R₀ := two_pos.trans_le hR₀
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * R₀ ≤ 1 / 4 ∧ |ε ^ 2 * ℓ| ≤ 1 := by
    have h₁ : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝[>] 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_id.pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun ε : ℝ ↦ |ε ^ 2 * ℓ|) (𝓝[>] 0) (𝓝 |0 ^ 2 * ℓ|) :=
      ((continuous_id.pow 2).mul continuous_const).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (h₁.eventually (ge_mem_nhds (by norm_num))).and (h₂.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [hmain, hsmall, eventually_reach (p + 1), eventually_log_le M₁ R₁,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ N,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0,
    eventually_pow_inv_le_dampingRadius hℓ (2 * (p + 1) + 4),
    eventually_le_inv (by positivity : 0 < 24 * (1 + ‖Ω‖)),
    eventually_le_inv (zero_lt_one.trans_le hCr), Ioo_mem_nhdsGT hμ₀,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hmain hsmall hreach hlog hαN hα1 hJε hΩε hCrε hμε hε16
  intro p' hodd hp' α L hα κ _ k C₁ μ₁ H K low cb Cb A J R c₀ a' b' Γ Rs S height ref₁ a a₂ t₀ s₀ later start
    low₁ level gap margin₁ time₁ speed₁ cen D Ri Gi V P Gs Gc ha' T I Pc Ss Sc
  have hε := hε16.1
  have hε₁ : ε ≤ 1 := hε16.2.le.trans (by norm_num)
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hinvp (m : ℕ) : 1 ≤ (ε ^ m)⁻¹ := (one_le_inv₀ (pow_pos hε m)).mpr (pow_le_one₀ hε.le hε₁)
  have hαle : |α| ≤ ε ^ N := by
    rw [abs_of_pos hα]
    exact (hαN p' hodd hp').trans (div_le_self (by positivity) (by norm_num))
  have hα₁ : α ≤ 1 := (hα1 p' hodd hp').trans (by rw [pow_zero]; norm_num)
  have hJ := hJε p' hodd hp' J I.radius_eq hα
  have hJε' : ε⁻¹ ≤ J := by
    refine le_trans ?_ hJ
    refine inv_anti₀ (pow_pos hε _) ((hpow (by omega : 1 ≤ 2 * (p + 1) + 4)).trans_eq (pow_one ε))
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hεR : 2 * ε ^ 2 ≤ ε ^ 2 * R₀ := by
    have := mul_le_mul_of_nonneg_left hR₀ hε2.le
    linarith only [this]
  have hε16' : ε ≤ 1 / 16 := hε16.2.le
  have hle32 : ε ^ 2 * R₀ ≤ 3 / 2 := hsmall.1.trans (by norm_num)
  obtain ⟨ref, hcomp, hnearS, hnearC⟩ := hmain hε hαle hsmall.2 hJε' ha' hεR
    (by linarith only [hsmall.1, hε16']) le_rfl le_rfl Pc
  let U (o : Option κ) : Set UnitSphere := {y | (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen o)}
  let G (o : Option κ) : Phys → ℝ := o.elim Gs Gc
  have hG (o : Option κ) : ContDiff ℝ (4 * m + 20 : ℕ) (G o) := by
    cases o with
    | none => exact Pc.slow_smooth.of_le (by exact_mod_cast (by omega : 4 * m + 20 ≤ 4 * m + 18 + 4))
    | some k => exact (Pc.chart_smooth k).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsigns (o : Option κ) :
      OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ (G o) (U o) := by
    cases o with
    | none => exact Ss
    | some k => exact Sc k
  have hnear (o : Option κ) (y : UnitSphere) (hy : y ∈ U o) (t : ℝ) (ht : t ∈ Icc (ε ^ 2 * R₀) (3 / 2)) (θ : Angles)
      (v : List MixedLetter) (hv : v.length ≤ 4 * m + 20) :
      ‖dampingAmbientWord J (fun x ↦ ref x - G o x) v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤
        ε ^ (N₃ + 1 + (p + 3)) := by
    cases o with
    | none => exact hnearS y hy t ht θ v hv
    | some k => exact hnearC k y hy t ht θ v hv
  -- Every direction is in the support of some cutoff.
  have hcover (y : UnitSphere) : ∃ o, y ∈ U o := by
    by_contra h
    push Not at h
    have h₀ : ∑ o, outerExactPartition (ε * J) R cen o (y : Space) = 0 :=
      Finset.sum_eq_zero fun o _ ↦ image_eq_zero_of_notMem_tsupport (h o)
    rw [sum_outerExactPartition] at h₀
    exact one_ne_zero h₀
  have hr₁ : ContDiff ℝ (4 * m + 20 : ℕ) ref₁ :=
    I.transition.reference_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hr₂ : ContDiff ℝ (4 * m + 20 : ℕ) ref := hcomp.reference_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hstart : ε ^ 2 * R₀ ∈ Icc (ε ^ 2 * R₀) (3 / 2) := ⟨le_rfl, hle32⟩
  have hhalf : 0 < ε ^ 2 * R₀ / 2 := by positivity
  have hmargin₀ : ε ^ (p + 1) ≤ ε ^ 2 * R₀ / 2 := by
    have h₁ : ε ^ (p + 1) ≤ ε ^ 2 := hpow (by omega)
    linarith only [h₁, hεR]
  have hmargin : ε ^ (p + 1) ≤ μ * (ε ^ 2 * R₀) := by
    have h₁ : ε ^ (p + 1) ≤ ε ^ 3 := hpow (by omega)
    have h₂ : ε ^ 3 ≤ μ * ε ^ 2 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hμε.2.le hε2.le
    have h₃ : μ * ε ^ 2 ≤ μ * (ε ^ 2 * R₀) := mul_le_mul_of_nonneg_left (by linarith only [hεR, hε2]) hμ₀.le
    exact h₁.trans (h₂.trans h₃)
  have hreach₁ := hreach (s := time₁) (v := speed₁) (l := R₁ - a) (J := J) I.time₁_ge I.speed₁_nonneg I.speed₁_le
    (sub_nonneg.mpr I.start_lt) (by linarith only [hlog, I.start_log]) hJ
  have hεi : 16 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    exact hε16'.trans (by norm_num)
  have hreach₂ := hreach (s := ε ^ 2 * R₀ / 2) (v := Cr) (l := 3 / 2 - ε ^ 2 * R₀) (J := J)
    hmargin₀ (zero_le_one.trans hCr) (hCrε.trans (by
      rw [← pow_one ε⁻¹, inv_pow]
      exact inv_anti₀ (pow_pos hε _) (hpow (by omega)))) (sub_nonneg.mpr hle32)
    (by linarith only [hεi, hεR, hε2]) hJ
  have hrpow {x : ℝ} (hx : x ≤ (p + 1 : ℕ)) : ε ^ (p + 1) ≤ ε ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hx
  have hp4 : (4 : ℝ) ≤ (p + 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ p + 1)
  have hout : OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ * s) (ε ^ (1 / 2 : ℝ))
      (ε ^ (9 / 4 : ℝ)) ε (p + 1) (ε ^ N₂) ε α L J Ω height ref (ε ^ 2 * R₀) (3 / 2) (μ * (ε ^ 2 * R₀))
        (ε ^ 2 * R₀ / 2) Cr pole ρ :=
    hcomp.outerExact_mono (M' := 2 * (m - 1)) (C' := C₂) (p' := p + 1) (σ' := ε ^ N₂)
      (c' := μ * (ε ^ 2 * R₀)) hε hε₁ (by omega) le_rfl le_rfl le_rfl le_rfl (Real.rpow_nonneg hε.le _)
        (Real.rpow_nonneg hε.le _)
  have hgap : 0 < gap := (pow_pos hε _).trans_le I.gap_ge
  refine ⟨{
    J := J
    height := height
    ref₁ := ref₁
    ref₂ := ref
    a := a
    a₂ := a₂
    t₀ := t₀
    s₀ := s₀
    low₁ := low₁
    gap := gap
    margin₁ := margin₁
    margin₂ := μ * (ε ^ 2 * R₀)
    lam := ε ^ (1 / 2 : ℝ)
    tau := ε ^ (9 / 4 : ℝ)
    weight := ε
    time₁ := time₁
    time₂ := ε ^ 2 * R₀ / 2
    speed₁ := speed₁
    speed₂ := Cr
    reach₁ := (16 + 3 * speed₁) / ε
    reach₂ := (16 + 3 * Cr) / ε
    radius_eq := I.radius_eq
    height_rate := T.height_rate
    start_le := T.start_le
    start_log := I.start_log
    exact_le := T.exact_le
    slab_start := T.slab_start
    height_first := T.height_first
    height_exact := T.height_exact
    height_level := T.height_level
    height_slab := T.height_slab
    height_slab_lt := T.height_slab_lt
    height_stop := T.height_stop
    margin₁_ge := I.margin₁_ge
    margin₂_ge := hmargin
    lam_mem := ⟨hrpow (by linarith only [hp4]), Real.rpow_le_one hε.le hε₁ (by norm_num)⟩
    tau_mem := ⟨hrpow (by linarith only [hp4]), Real.rpow_le_one hε.le hε₁ (by norm_num)⟩
    weight_mem := ⟨(hpow (by omega : 1 ≤ p + 1)).trans_eq (pow_one ε), hε₁⟩
    gap_ge := I.gap_ge
    transition := I.transition
    outgoing := hout
    time₁_pos := (pow_pos hε _).trans_le I.time₁_ge
    time₂_pos := hhalf
    speed₁_nonneg := I.speed₁_nonneg
    speed₂_nonneg := zero_le_one.trans hCr
    reach₁_ge := hreach₁.1
    speed₁_le := hreach₁.2.1
    reach₂_ge := hreach₂.1
    speed₂_le := hreach₂.2.1
    reach₁_lt := hreach₁.2.2
    reach₂_lt := hreach₂.2.2
    height_words := I.height_words
    seed_close := I.seed_close
    handover := fun θ y w hw ↦ ?_
    budget_transition := I.budget_transition
    budget_outgoing := fun t ht θ y hκ ↦ ?_
    budget_seed := I.budget_seed
    later := later
    start := start
    level := level
    lt_later := T.lt_later
    later_lt := T.later_lt
    start_lt := T.start_lt
    height_start := T.height_start
    height_start_le := T.height_start_le
    height_later := T.height_later }⟩
  · obtain ⟨o, ho⟩ := hcover y
    have h₁ := (hsigns o).handover y ho θ w hw
    have h₂ := (hnear o y ho (ε ^ 2 * R₀) hstart θ w hw).trans (hpow (Nat.le_add_right (N₃ + 1) (p + 3)))
    rw [congrFun (dampingAmbientWord_sub J hr₁ (hG o) w hw) _] at h₁
    rw [congrFun (dampingAmbientWord_sub J hr₂ (hG o) w hw) _] at h₂
    rw [congrFun (dampingAmbientWord_sub J hr₁ hr₂ w hw) _]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dampingAmbientWord J (G o) w
      (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))) _).trans ?_
    rw [norm_sub_rev] at h₂
    have hpN : 0 ≤ ε ^ N₃ := by positivity
    calc _ ≤ ε ^ (N₃ + 1) + ε ^ (N₃ + 1) := add_le_add h₁ h₂
      _ = (2 * ε) * ε ^ N₃ := by ring
      _ ≤ 1 * ε ^ N₃ := mul_le_mul_of_nonneg_right (by linarith only [hε16']) hpN
      _ = _ := one_mul _
  · obtain ⟨o, ho⟩ := hcover y
    have hb := (hsigns o).budget y ho t ht θ hκ
    refine hb.outerExact_of_words (σ := ε ^ (p + 3)) hα.le hα₁ hε hε₁ I.radius_eq
      (hcomp.reference_smooth.of_le (by simp)) ((hG o).of_le (by exact_mod_cast (by omega : 1 ≤ 4 * m + 20)))
      (fun v hv ↦ (hnear o y ho t (Ioo_subset_Icc_self ht) θ v (by omega)).trans
        (hpow (Nat.le_add_left (p + 3) (N₃ + 1)))) ?_
    have h₁ : 24 * (ε⁻¹ * (1 + ‖Ω‖) * ε ^ (p + 3)) ≤ ε ^ (p + 1) := by
      calc 24 * (ε⁻¹ * (1 + ‖Ω‖) * ε ^ (p + 3)) = (24 * (1 + ‖Ω‖)) * (ε⁻¹ * ε ^ (p + 3)) := by ring
        _ ≤ ε⁻¹ * (ε⁻¹ * ε ^ (p + 3)) := mul_le_mul_of_nonneg_right hΩε (by positivity)
        _ = _ := by
          field_simp
          ring
    linarith only [h₁, I.gap_ge]

end NLW
