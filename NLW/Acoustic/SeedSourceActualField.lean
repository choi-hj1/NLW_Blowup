module

public import NLW.Acoustic.SeedSourceActualRhs
public import NLW.Acoustic.SeedTrialOpSpread
public import NLW.Acoustic.SeedTrialOpFarPair
import NLW.Acoustic.SeedTrialOpHat
import NLW.Acoustic.SeedSourceActualFlow
import NLW.Acoustic.SeedTrialOpFarGap
import NLW.Acoustic.SeedTrialOpOuterLocal
import NLW.Radial.WaveActualCoefficientJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The source of the seed problem as a function of the outer variables

Section 6.1. The source is the negative normalized residual of the approximation `G^app = G_b + A`
times a cutoff. On the outer interval the normalization of the scaled equation is the factor `d_b
ε`. The cutoff is a function of the null height: it is one for `low ≤ κ ≤ K/2` and zero for `κ ≤ low
- ε²` and for `κ ≥ 3K/4`. The source is a smooth function whose derivatives of every fixed order are
bounded by a power of `1/ε`. So they are small if the values are small.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The cutoff of the source as a function of `x`, with `κ = 1 + ε x`. -/
@[expose] noncomputable def seedSourceCut (q : JoinedParams) (low x : ℝ) : ℝ :=
  Real.smoothTransition ((1 + q.ε * x - low) / q.ε ^ 2 + 1) *
    Real.smoothTransition (3 - 4 * ((1 + q.ε * x) / q.K))

/-- The normalized source at a point of the outer interval: the negative residual of `G_b + A` in the
scaled equation times the factor `d_b ε`. -/
@[expose] noncomputable def seedSourceAt (q : JoinedParams) (A : Smooth) (z : Outer) : ℝ :=
  -(q.ε * ((seedTrialOpFarDamp q z.1)⁻¹ * seedSourceRhs q.α q.L (1 + q.ε * z.1)
    (seedTrialOpFirstAt q A z) (seedTrialOpSecondAt q A z)))

/-- The source on the outer interval as a smooth function. -/
@[expose] noncomputable def seedSourceField (q : JoinedParams) (A : Smooth) (low : ℝ) : Smooth :=
  seedTrialOpSpread (seedSourceCut q low) (seedSourceAt q A)

/-- The open interval `0.85 < κ < K` of the outer variable `x`. -/
@[expose] noncomputable def seedSourceWindow (q : JoinedParams) : Set ℝ :=
  Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε)

section Cut

variable {q : JoinedParams} {low x : ℝ}

theorem mem_seedSourceWindow : x ∈ seedSourceWindow q ↔ 17 / 20 < 1 + q.ε * x ∧ 1 + q.ε * x < q.K := by
  rw [seedSourceWindow, Set.mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos, mul_comm x]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem seedSourceCut_mem (q : JoinedParams) (low x : ℝ) : seedSourceCut q low x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem seedSourceCut_eq_one (h₁ : low ≤ 1 + q.ε * x) (h₂ : 1 + q.ε * x ≤ q.K / 2) :
    seedSourceCut q low x = 1 := by
  have h₃ : (1 + q.ε * x) / q.K ≤ 1 / 2 := by
    rw [div_le_iff₀ q.K_pos]
    linarith only [h₂]
  have h₄ : 0 ≤ (1 + q.ε * x - low) / q.ε ^ 2 := div_nonneg (sub_nonneg.2 h₁) (sq_nonneg _)
  rw [seedSourceCut, Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left h₄),
    Real.smoothTransition.one_of_one_le (by linarith only [h₃]), one_mul]

theorem seedSourceCut_eq_zero (h : 1 + q.ε * x ≤ low - q.ε ^ 2 ∨ 3 / 4 * q.K ≤ 1 + q.ε * x) :
    seedSourceCut q low x = 0 := by
  rcases h with h | h
  · have h₁ : (1 + q.ε * x - low) / q.ε ^ 2 ≤ -1 := by
      rw [div_le_iff₀ (pow_pos q.eps_pos 2)]
      linarith only [h]
    rw [seedSourceCut, Real.smoothTransition.zero_of_nonpos (by linarith only [h₁]), zero_mul]
  · have h₁ : 3 / 4 ≤ (1 + q.ε * x) / q.K := by
      rw [le_div_iff₀ q.K_pos]
      exact h
    rw [seedSourceCut, Real.smoothTransition.zero_of_nonpos (x := 3 - _) (by linarith only [h₁]),
      mul_zero]

theorem contDiff_seedSourceCut (q : JoinedParams) (low : ℝ) : ContDiff ℝ ∞ (seedSourceCut q low) := by
  unfold seedSourceCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cutoff vanishes near every point outside the interval `0.85 < κ < K`. -/
theorem seedSourceCut_support (hlow : 17 / 20 + q.ε ^ 2 < low) (x : ℝ) :
    x ∈ seedSourceWindow q ∨ seedSourceCut q low =ᶠ[𝓝 x] 0 := by
  have hc : ContinuousAt (fun x : ℝ => 1 + q.ε * x) x := by fun_prop
  have hK := q.K_pos
  by_cases h₁ : 1 + q.ε * x ≤ 17 / 20
  · refine Or.inr ?_
    filter_upwards [hc.eventually (gt_mem_nhds
      (show 1 + q.ε * x < low - q.ε ^ 2 by linarith only [h₁, hlow]))] with y hy
    exact seedSourceCut_eq_zero (Or.inl hy.le)
  by_cases h₂ : q.K ≤ 1 + q.ε * x
  · refine Or.inr ?_
    filter_upwards [hc.eventually (lt_mem_nhds
      (show 3 / 4 * q.K < 1 + q.ε * x by linarith only [h₂, hK]))] with y hy
    exact seedSourceCut_eq_zero (Or.inr (le_of_lt hy))
  · exact Or.inl (mem_seedSourceWindow.2 ⟨not_le.1 h₁, not_le.1 h₂⟩)

/-- The derivatives of the cutoff are bounded by a power of `1/ε`, uniformly in `low`. -/
private theorem exists_cut_jet (m : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) (low x : ℝ), 4 ≤ q.ε⁻¹ →
    JoinedJetLe m (seedSourceCut q low) x (q.ε⁻¹ ^ c) := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe m
  obtain ⟨n, hn⟩ := exists_nat_ge (2 ^ m * (D * D))
  refine ⟨2 * m + n, fun q low x h4 => ?_⟩
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have hK := q.one_le_K
  have h₁ := hD q.ε⁻¹ ((1 - low) / q.ε ^ 2 + 1) x q.ε⁻¹ (abs_of_pos (inv_pos.2 hε)).le h1
  have h₂ := hD (-(4 * (q.ε / q.K))) (3 - 4 / q.K) x q.ε⁻¹ (by
    have h₃ : q.ε / q.K ≤ q.ε := div_le_self hε.le hK
    rw [abs_neg, abs_of_pos (by have := q.K_pos; positivity)]
    have h₄ := q.eps_lt_one
    linarith only [h₃, h₄, h4]) h1
  refine ((h₁.mul h₂).congr (Eventually.of_forall fun t => ?_)).mono ?_
  · have h₃ := hε.ne'
    have h₄ := q.K_pos.ne'
    unfold seedSourceCut
    congr 2
    · field_simp
      ring
    · field_simp
      ring
  · have h₃ : (n : ℝ) ≤ q.ε⁻¹ ^ n := by
      have h₄ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h₄.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n)
    calc _ = q.ε⁻¹ ^ (2 * m) * (2 ^ m * (D * D)) := by ring
      _ ≤ q.ε⁻¹ ^ (2 * m) * q.ε⁻¹ ^ n :=
        mul_le_mul_of_nonneg_left (hn.trans h₃) (pow_nonneg (inv_pos.2 hε).le _)
      _ = _ := (pow_add _ _ _).symm

end Cut

section Amplitude

/-- The reciprocal amplitude is at least `ε` for `3/4 < κ ≤ K`, if `α` is small. -/
theorem exists_eps_le_seedTrialOpFarDamp : ∃ M : ℕ, ∀ (q : JoinedParams) (x : ℝ),
    SeedTrialOpFarIn 1 q x → q.α * q.ε⁻¹ ^ M ≤ 1 → q.ε ≤ seedTrialOpFarDamp q x := by
  have two (q : JoinedParams) (x : ℝ) (h : SeedTrialOpFar 1 q x) : 2 ≤ q.ε⁻¹ := h.two_le_inv
  obtain ⟨c, hc⟩ := (seedTrialOpFarPoly_cut 0 1).mul two (seedTrialOpFarPoly_growth 0)
  refine ⟨c + 2, fun q x h hα => ?_⟩
  have hε := q.eps_pos
  have hfar := h.far
  have h₀ : 0 ≤ q.ε⁻¹ := (inv_pos.2 hε).le
  have hright : 1 + q.ε * q.right = q.K := by
    rw [JoinedParams.right, mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  have hx : x ≤ q.right := by
    rw [JoinedParams.right, le_div_iff₀ hε]
    linarith only [h.upper]
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := q.right) (b := x)
    (C := q.α * q.ε⁻¹ ^ c) (f := fun s => q.α * (seedTrialOpFarCut q s * seedTrialOpFarGrowth q s))
    fun t ht => by
      rw [uIoc_of_ge hx] at ht
      have h₃ := mul_le_mul_of_nonneg_left ht.1.le hε.le
      have h₄ := mul_le_mul_of_nonneg_left ht.2 hε.le
      have h₅ := (hc q t (h.all t (by linarith only [h.lower, h₃])
        (by linarith only [h₄, hright, q.K_pos]))).le 0 le_rfl
      rw [iteratedDeriv_zero] at h₅
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos q.alpha_pos]
      exact mul_le_mul_of_nonneg_left h₅ q.alpha_pos.le
  have h₃ : |x - q.right| ≤ q.ε⁻¹ ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx)]
    have h₄ : q.ε * (q.right - x) ≤ q.ε⁻¹ := by
      have h₅ := hfar.two_K_le
      have h₆ := q.K_pos
      linarith only [h.lower, hright, h₅, h₆]
    have h₅ := mul_le_mul_of_nonneg_left h₄ h₀
    rwa [inv_mul_cancel_left₀ hε.ne', ← pow_two] at h₅
  have h₄ : -1 ≤ ∫ s in q.right..x, q.α * (seedTrialOpFarCut q s * seedTrialOpFarGrowth q s) := by
    refine (abs_le.1 (h₂.trans ?_)).1
    calc q.α * q.ε⁻¹ ^ c * |x - q.right| ≤ q.α * q.ε⁻¹ ^ c * q.ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left h₃ (mul_nonneg q.alpha_pos.le (pow_nonneg h₀ _))
      _ = q.α * q.ε⁻¹ ^ (c + 2) := by rw [mul_assoc, ← pow_add]
      _ ≤ 1 := hα
  have h₅ : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h₆ := Real.add_one_le_exp (-(1 / 2) : ℝ)
    have h₇ : Real.exp (-1) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
      rw [← Real.exp_add]
      norm_num
    rw [h₇]
    nlinarith only [h₆]
  have h₆ : q.ε ≤ 1 / 4 := by
    have h₇ := hfar.range.four_le_inv
    rw [le_inv_comm₀ (by norm_num) hε] at h₇
    linarith only [h₇]
  exact h₆.trans (h₅.trans (Real.exp_le_exp.2 h₄))

end Amplitude

section Bound

/-- A function of `x` in the coordinates near a point. -/
private theorem radial_near {n : ℕ} {f : ℝ → ℝ} {z : Outer} {B : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : JoinedJetLe n f z.1 B) :
    SeedTrialOpJet n (fun w : Outer => f w.1) (seedTrialOpZoomPoint z) B := by
  have h₁ := WaveActualJet.of_iteratedDeriv (F := Cell) (t := seedTrialOpZoomPoint z)
    (Eventually.of_forall fun _ => hf.contDiffAt) h.le
  exact .of_forall_le (h₁.contDiffAt.of_le (by exact_mod_cast le_top)) h₁.2

/-- The derivatives of the base in the coordinates near a point. -/
private theorem exists_base_near (m a : ℕ) : ∃ c : ℕ, ∀ q A z, SeedTrialOpFarPlace m a q A z →
    (∀ n, SeedTrialOpJet m (fun w => seedTrialOpFirstAt q A
      (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) n) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c)) ∧
    ∀ k n, SeedTrialOpJet m (fun w => seedTrialOpSecondAt q A
      (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) k n) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c) := by
  let P (q : JoinedParams) (A : Smooth) (z : Outer) : Prop := SeedTrialOpFarPlace m a q A z
  have hP (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) : SeedTrialOpSpot q z := h.spot
  have hF' (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) :
      SeedTrialOpFarIn (m + 1 + 1) q z.1 := h.far
  have hF (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) :
      SeedTrialOpFarIn (m + 1) q z.1 := h.far.of_le (Nat.le_succ _)
  have hA : SeedTrialOpMild P (m + 2) (fun _ _ _ => 1) fun _ A => A :=
    ⟨a, fun q A z h => by
      rw [mul_one]
      exact h.corr⟩
  have key {F : JoinedParams → Smooth → Smooth} (h : SeedTrialOpMild P m (fun _ _ _ => 1) F) :
      ∃ c : ℕ, ∀ q A z, P q A z → SeedTrialOpJet m (fun w => (F q A : Outer → ℝ)
        (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c) := by
    obtain ⟨c, hc⟩ := h.jet hP
    exact ⟨c, fun q A z hz => (hc q A z hz).mono (mul_one _).le⟩
  have mono (f : JoinedParams → Smooth → Outer → ℝ) (c c' : ℕ) (hc : c ≤ c')
      (h : ∀ q A z, P q A z → SeedTrialOpJet m (fun w => f q A
        (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c)) :
      ∀ q A z, P q A z → SeedTrialOpJet m (fun w => f q A
        (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c') :=
    fun q A z hz => (h q A z hz).mono (pow_le_pow_right₀ (hP q A z hz).one_le hc)
  obtain ⟨c₁, h₁⟩ := seedTrialOp_exists_uniform (fun k => mono fun q A z => seedTrialOpFirstAt q A z k)
    fun k => key (seedTrialOpMild_shellFirst hP hF (hA.order_le (Nat.le_succ (m + 1))) k)
  obtain ⟨c₂, h₂⟩ := seedTrialOp_exists_uniform
    (fun k : Frame × Frame => mono fun q A z => seedTrialOpSecondAt q A z k.1 k.2)
    fun k => key (seedTrialOpMild_shellSecond hP hF hF' hA k.1 k.2)
  exact ⟨c₁ + c₂, fun q A z hz => ⟨fun n => mono (fun q A z => seedTrialOpFirstAt q A z n) c₁ _
    (Nat.le_add_right _ _) (h₁ n) q A z hz, fun k n => mono (fun q A z => seedTrialOpSecondAt q A z k n)
      c₂ _ (Nat.le_add_left _ _) (h₂ (k, n)) q A z hz⟩⟩

/-- The denominators of the scaled residual at the base. -/
private theorem exists_base_gap (m a : ℕ) : ∃ M : ℕ, ∀ q A z, SeedTrialOpFarPlace m a q A z →
    q.α * q.ε⁻¹ ^ M ≤ 1 → |q.L| ≤ 1 ∧ SeedTrialOpInvGap a q.ε⁻¹ q.α q.L (1 + q.ε * z.1)
      (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0) := by
  obtain ⟨c, hc⟩ := exists_base_near m a
  refine ⟨2 * c + a + 6, fun q A z hz hα => ?_⟩
  have hs := hz.spot
  have hf := hz.far.far
  have hL : q.L ≤ 1 := by
    have h₃ := mul_le_mul_of_nonneg_left hf.range.four_le_K q.L_pos.le
    linarith only [h₃, hf.L_le, q.L_pos]
  have hsc : q.α * q.L ≤ 1 := by
    have h₃ := mul_le_mul_of_nonneg_left hf.range.four_le_K (mul_pos q.alpha_pos q.L_pos).le
    linarith only [h₃, hf.scale, mul_pos q.alpha_pos q.L_pos]
  have hbase (n : Frame) : |seedTrialOpFirstAt q A z n| ≤ q.ε⁻¹ ^ c := by
    have h₁ := ((hc q A z hz).1 n).abs_le
    rwa [seedTrialOpZoom_point, seedTrialOpProj_eq hs.norm] at h₁
  have data : SeedTrialOpGapData a c q.ε⁻¹ q.α q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z) 0 :=
    ⟨hs.four_le, q.alpha_pos.le, hα, q.L_pos.le, hsc, hf.small_scale, hf.height_pos, hf.height_le,
      hbase, fun n => by simp, hz.low⟩
  have h := data.gap 0 (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [zero_smul, add_zero] at h
  exact ⟨by rwa [abs_of_pos q.L_pos], h⟩

/-- Section 6.1: the coordinate changes in the normalized expression and the derivatives of the
cutoff cost only fixed powers of `1/ε`. Let `G_b + A` satisfy the conditions `SeedTrialOpFarPlace m
a` at the points of the unit sphere with `0.85 ≤ κ ≤ K`, let `α` be at most a power of `ε`, and let
`0.85 + ε² < low`. Then the source is smooth, and its derivatives through order `m` on the unit
sphere are at most `ε ^ (-N)`. The exponents depend on `m` and `a` only. No smallness of the
residual is used or claimed here. -/
theorem exists_seedSourceField_bound (m a : ℕ) : ∃ N M : ℕ, ∀ (q : JoinedParams) (A : Smooth) (low : ℝ),
    (∀ z : Outer, ‖z.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * z.1 → 1 + q.ε * z.1 ≤ q.K →
      SeedTrialOpFarPlace m a q A z) → q.α * q.ε⁻¹ ^ M ≤ 1 → 17 / 20 + q.ε ^ 2 < low → 4 ≤ q.ε⁻¹ →
      SeedTrialOpSpreadable (seedSourceCut q low) (seedSourceWindow q) (seedSourceAt q A) ∧
      ∀ z : Outer, ‖z.2.2‖ = 1 → q.orderJet z m (seedSourceField q A low) ≤ q.ε⁻¹ ^ N := by
  obtain ⟨c, hc⟩ := exists_base_near m a
  obtain ⟨M₁, hM₁⟩ := exists_base_gap m a
  obtain ⟨M₂, hM₂⟩ := exists_eps_le_seedTrialOpFarDamp
  obtain ⟨c₁, hc₁⟩ := exists_cut_jet m
  obtain ⟨c₂, hc₂⟩ := seedTrialOpFarPoly_height m (m + 2)
  obtain ⟨c₃, hc₃⟩ := ((seedTrialOpFarPoly_damp m).mono (G' := fun q x => SeedTrialOpFarIn (m + 1) q x ∧
    q.α * q.ε⁻¹ ^ M₂ ≤ 1) fun q x h => h.1).inv (fun q x h => h.1.far.two_le_inv) (b := 1)
      fun q x h => by
        rw [pow_one]
        have h₁ : SeedTrialOpFarIn 1 q x := h.1.of_le (by omega)
        exact (hM₂ q x h₁ h.2).trans (le_abs_self _)
  obtain ⟨N₀, hN₀⟩ := exists_seedSourceRhs_jet (D := Outer) m a (c + c₂)
  obtain ⟨n, hn⟩ := exists_nat_ge ((8 * 2 ^ m : ℝ) ^ m * (2 ^ m * 2 ^ m))
  refine ⟨n + (c₁ + (c₃ + N₀)), M₁ + M₂, fun q A low hA hα hlow h4 => ?_⟩
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hαM {M : ℕ} (hM : M ≤ M₁ + M₂) : q.α * q.ε⁻¹ ^ M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hM) q.alpha_pos.le).trans hα
  have hα₁ : |q.α| ≤ 1 := by
    rw [abs_of_pos q.alpha_pos]
    linarith only [q.alpha_lt]
  have hplace {z : Outer} (hz : z.1 ∈ seedSourceWindow q) (hy : ‖z.2.2‖ = 1) :
      SeedTrialOpFarPlace m a q A z :=
    hA z hy (mem_seedSourceWindow.1 hz).1.le (mem_seedSourceWindow.1 hz).2.le
  have hspread : SeedTrialOpSpreadable (seedSourceCut q low) (seedSourceWindow q)
      (seedSourceAt q A) := by
    refine ⟨contDiff_seedSourceCut q low, seedSourceCut_support hlow, fun z hz hy => ?_⟩
    have hp := hplace hz hy
    obtain ⟨hL, hg⟩ := hM₁ q A z hp (hαM (Nat.le_add_right _ _))
    have hpz : seedTrialOpProj z = z := seedTrialOpProj_eq hy
    have hsm (u : Smooth) : ContDiffAt ℝ ∞ (fun z => (u : Outer → ℝ) (seedTrialOpProj z)) z :=
      (joinedSmoothAlgebra_contDiff u).contDiffAt.comp z
        (contDiffAt_seedTrialOpProj (mem_seedTrialOpPunctured hy))
    have hκ : ContDiffAt ℝ ∞ (fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1) z :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
    have hd : ContDiffAt ℝ ∞ (fun z : Outer => (seedTrialOpFarDamp q (seedTrialOpProj z).1)⁻¹) z := by
      have h₁ : ContDiff ℝ ∞ fun x => (seedTrialOpFarDamp q x)⁻¹ :=
        (contDiff_seedTrialOpFarDamp (M := m + 1) hp.far.all).inv fun x => (Real.exp_pos _).ne'
      exact h₁.contDiffAt.comp z (contDiffAt_fst (p := z))
    exact (contDiffAt_const.mul (hd.mul (contDiffAt_seedSourceRhs (j := a) (Λ := q.ε⁻¹)
      (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (p := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z))
      (H := fun z => seedTrialOpSecondAt q A (seedTrialOpProj z)) hα₁ hL h0 hκ (fun n => hsm _)
        (fun n l => hsm _) (by rw [hpz]; exact hg)))).neg
  refine ⟨hspread, fun z hy => ?_⟩
  refine seedTrialOp_jet_le_of_Ioo (a := -(3 / 20) / q.ε) (b := (q.K - 1) / q.ε) (pow_nonneg h0 _)
    (fun w hw => ?_) (fun w hw hy => ?_) z hy
  · refine hspread.eq_zero ?_
    rcases seedSourceCut_support hlow w.1 with h | h
    · exact absurd h hw
    · exact h.self_of_nhds
  · have hp := hplace hw hy
    obtain ⟨hL, hg⟩ := hM₁ q A w hp (hαM (Nat.le_add_right _ _))
    obtain ⟨hf, hs⟩ := hc q A w hp
    have hpt : seedTrialOpProj (seedTrialOpZoom q.S w.2.2 (seedTrialOpZoomPoint w)) = w := by
      rw [seedTrialOpZoom_point, seedTrialOpProj_eq hy]
    have hle {k : ℕ} (hk : k ≤ c + c₂) : q.ε⁻¹ ^ k ≤ q.ε⁻¹ ^ (c + c₂) := pow_le_pow_right₀ h1 hk
    have hκ := radial_near (contDiff_const.add (contDiff_const.mul contDiff_id))
      (hc₂ q w.1 hp.far.far)
    have hrhs := hN₀ (Λ := q.ε⁻¹) (α := q.α) (L := q.L)
      (κ := fun u : Outer => 1 + q.ε * (seedTrialOpProj (seedTrialOpZoom q.S w.2.2 u)).1)
      (p := fun u => seedTrialOpFirstAt q A (seedTrialOpProj (seedTrialOpZoom q.S w.2.2 u)))
      (H := fun u => seedTrialOpSecondAt q A (seedTrialOpProj (seedTrialOpZoom q.S w.2.2 u)))
      (x := seedTrialOpZoomPoint w) hp.threshold hα₁ hL (hκ.mono (hle (Nat.le_add_left _ _)))
      (fun n => (hf n).mono (hle (Nat.le_add_right _ _)))
      (fun k n => (hs k n).mono (hle (Nat.le_add_right _ _))) (by rw [hpt]; exact hg)
    have hdamp := radial_near (n := m) (z := w)
      ((contDiff_seedTrialOpFarDamp (M := m + 1) hp.far.all).inv fun x => (Real.exp_pos _).ne')
      (hc₃ q w.1 ⟨hp.far.of_le (Nat.le_succ _), hαM (Nat.le_add_left _ _)⟩)
    have hcut := radial_near (contDiff_seedSourceCut q low) (hc₁ q low w.1 h4)
    have hprod := hcut.mul ((hdamp.mul hrhs).const_mul q.ε).neg
    refine (hspread.jet_le hp.spot.one_le_S m hy hprod).trans ?_
    have hε₁ : |q.ε| ≤ 1 := by
      rw [abs_of_pos q.eps_pos]
      exact q.eps_lt_one.le
    have h₃ : 0 ≤ q.ε⁻¹ ^ c₃ * q.ε⁻¹ ^ N₀ := by positivity
    calc _ ≤ (8 * 2 ^ m : ℝ) ^ m * (2 ^ m * (q.ε⁻¹ ^ c₁ * (1 * (2 ^ m * (q.ε⁻¹ ^ c₃ * q.ε⁻¹ ^ N₀))))) := by
          gcongr
      _ = (8 * 2 ^ m : ℝ) ^ m * (2 ^ m * 2 ^ m) * (q.ε⁻¹ ^ c₁ * (q.ε⁻¹ ^ c₃ * q.ε⁻¹ ^ N₀)) := by ring
      _ ≤ q.ε⁻¹ ^ n * (q.ε⁻¹ ^ c₁ * (q.ε⁻¹ ^ c₃ * q.ε⁻¹ ^ N₀)) :=
        mul_le_mul_of_nonneg_right (hn.trans (hp.spot.natCast_le n)) (by positivity)
      _ = _ := by rw [pow_add, pow_add, pow_add]

/-- Section 6.1: the derivatives of the source are small if its values are. For every order `m`,
every exponent `a` of the conditions of the base and every accuracy `B` there are `E` and `M`, such
that the following holds. If `G_b + A` satisfies `SeedTrialOpFarPlace (m + 1) a` at the points of
the unit sphere with `0.85 ≤ κ ≤ K`, `α ≤ ε ^ M`, `0.85 + ε² < low` and the values of the source on
the unit sphere are at most `ε ^ E`, then the derivatives of the source through order `m` on the
unit sphere are at most `ε ^ B`. -/
theorem exists_seedSourceField_small (m a B : ℕ) : ∃ E M : ℕ, ∀ (q : JoinedParams) (A : Smooth) (low : ℝ),
    (∀ z : Outer, ‖z.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * z.1 → 1 + q.ε * z.1 ≤ q.K →
      SeedTrialOpFarPlace (m + 1) a q A z) → q.α * q.ε⁻¹ ^ M ≤ 1 → 17 / 20 + q.ε ^ 2 < low → 4 ≤ q.ε⁻¹ →
      (∀ z : Outer, ‖z.2.2‖ = 1 → |seedSourceCut q low z.1 * seedSourceAt q A z| ≤ q.ε ^ E) →
      ∀ z : Outer, ‖z.2.2‖ = 1 → q.orderJet z m (seedSourceField q A low) ≤ q.ε ^ B := by
  obtain ⟨N, M, h⟩ := exists_seedSourceField_bound (m + 1) a
  obtain ⟨C, -, hC⟩ := exists_seedSource_interpolation m
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨(N + n + B) * 2 ^ m, M, fun q A low hA hα hlow h4 hsmall z hz => ?_⟩
  obtain ⟨hspread, hbound⟩ := h q A low hA hα hlow h4
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have hinv (k : ℕ) : q.ε⁻¹ ^ k * q.ε ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  have h₁ := hC q.S (seedSourceField q A low) (b := q.ε⁻¹ ^ N) (δ := q.ε ^ (N + n + B))
    (pow_pos hε _) (pow_le_one₀ hε.le q.eps_lt_one.le) (fun w hw => ?_) hbound z hz
  · refine h₁.trans ?_
    have h₂ : (n : ℝ) ≤ q.ε⁻¹ ^ n := by
      have h₃ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h₃.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n)
    calc C * (q.ε⁻¹ ^ N * q.ε ^ (N + n + B)) ≤ q.ε⁻¹ ^ n * (q.ε⁻¹ ^ N * q.ε ^ (N + n + B)) :=
          mul_le_mul_of_nonneg_right (hn.trans h₂) (by positivity)
      _ = (q.ε⁻¹ ^ n * q.ε ^ n) * (q.ε⁻¹ ^ N * q.ε ^ N) * q.ε ^ B := by ring
      _ = q.ε ^ B := by rw [hinv, hinv, one_mul, one_mul]
  · rw [seedSourceField, hspread.apply hw]
    refine (hsmall w hw).trans ?_
    rw [pow_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)

end Bound

end NLW
