module

public import NLW.Acoustic.OuterPhaseChart
public import NLW.Acoustic.BaseFamilySeedInputsPointwise
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball correction on the collar of the overlap

Proposition 6.1. On the overlap of the ball and of the outer interval the correction of the seed is
estimated in `κ`, the time angles and the round metric of `S_J`. Its derivatives of order at most
two in the regular hyperbolic charts are bounded by these, with the factor `2 (C (1 + κ + J / sinh
ξ))²`, for `sinh ξ ≥ 1`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Nat Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

private theorem normalize_smul {r : ℝ} (hr : 0 < r) {v : Space} (hv : v ≠ 0) :
    sphereNormalize (r • v) = sphereNormalize v := by
  refine Subtype.ext ?_
  rw [coe_sphereNormalize_of_ne_zero (smul_ne_zero hr.ne' hv), coe_sphereNormalize_of_ne_zero hv,
    norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne',
    one_mul]

variable {S : ℝ} {u q : Space}

/-- The point `q` of the hyperbolic chart centered at `S u`, split along `u`. -/
private theorem boost_split (hS : 0 < S) (hu : ‖u‖ = 1) (q : Space) :
    let T := Real.sqrt (1 + S ^ 2)
    joinedHyperboloidBoost q (-(S • u)) = (q - ⟪q, u⟫_ℝ • u) +
      (S * Real.sqrt (1 + ‖q‖ ^ 2) + T * ⟪q, u⟫_ℝ) • u := by
  intro T
  have hT : T ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have h₁ : joinedHyperboloidTime (-(S • u)) = T := by
    rw [joinedHyperboloidTime, norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg hS.le]
  have h₂ : S ^ 2 / (1 + T) = T - 1 := by
    rw [div_eq_iff (by linarith only [hT₀])]
    linear_combination -hT
  rw [joinedHyperboloidBoost, h₁, joinedHyperboloidTime, inner_neg_right, real_inner_smul_right,
    smul_neg, ← neg_smul, smul_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  congr 2
  have h₃ : -(-(S * ⟪q, u⟫_ℝ) / (1 + T) - Real.sqrt (1 + ‖q‖ ^ 2)) * S =
      S ^ 2 / (1 + T) * ⟪q, u⟫_ℝ + S * Real.sqrt (1 + ‖q‖ ^ 2) := by ring
  rw [h₃, h₂]
  ring

/-- The derivatives of a composition at a point where both functions are smooth. -/
private theorem comp_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : Y → ℝ} {f : X → Y} {x : X} {n : ℕ} {C D : ℝ}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨U, hU, hxU, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨V, hV, hxV, hfV⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hgU hfV
  have hW : IsOpen (V ∩ f ⁻¹' U) := hfV.continuousOn.isOpen_inter_preimage hV hU
  have hxW : x ∈ V ∩ f ⁻¹' U := ⟨hxV, hxU⟩
  have h := norm_iteratedFDerivWithin_comp_le (N := n) (C := C) (D := D) hgU (hfV.mono inter_subset_left)
    le_rfl hU.uniqueDiffOn hW.uniqueDiffOn (fun y hy ↦ hy.2) hxW
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hU hxU]; exact hC i hi)
    (fun i h₁ hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hW hxW]; exact hD i h₁ hi)
  rwa [iteratedFDerivWithin_of_isOpen n hW hxW] at h

/-- The null height and the direction at the point `q` of the hyperbolic chart centered at `S u`, near
the center. -/
private theorem chart_read {α L : ℝ} (hS : 0 < S) (hu : ‖u‖ = 1) :
    let p : ℝ × ℝ × Space := (Real.sqrt (1 + S ^ 2) / S, S⁻¹, u)
    ∀ᶠ q in 𝓝 (0 : Space),
      seedInputsHeight α L (joinedHyperboloidBoost q (-(S • u))) =
          seedInputsHeight α L (S • u) * outerPhaseHeightRatio p q ∧
        sphereNormalize (joinedHyperboloidBoost q (-(S • u))) =
          sphereNormalize (u + S⁻¹ • outerPhaseDirection p q) := by
  intro p
  set T := Real.sqrt (1 + S ^ 2) with hTdef
  have hT : T ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hST : S < T := by
    rw [hTdef]
    exact Real.lt_sqrt_of_sq_lt (by linarith only)
  have hc : ContinuousAt (fun q : Space ↦ Real.sqrt (1 + ‖q‖ ^ 2) + T / S * ⟪q, u⟫_ℝ) 0 := by fun_prop
  have hc₀ : (0 : ℝ) < Real.sqrt (1 + ‖(0 : Space)‖ ^ 2) + T / S * ⟪(0 : Space), u⟫_ℝ := by simp
  filter_upwards [hc.eventually (lt_mem_nhds hc₀)] with q hm
  set t := Real.sqrt (1 + ‖q‖ ^ 2) with ht
  set l := ⟪q, u⟫_ℝ with hl
  set m := t + T / S * l with hmdef
  have ht2 : t ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ht₀ : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hSm : S * t + T * l = S * m := by
    rw [hmdef]
    field_simp
  have hsplit : joinedHyperboloidBoost q (-(S • u)) = (q - l • u) + (S * m) • u := by
    rw [← hSm]
    exact boost_split hS hu q
  set z := joinedHyperboloidBoost q (-(S • u))
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- The direction.
  have hdir : z = (S * m) • (u + S⁻¹ • outerPhaseDirection p q) := by
    rw [hsplit]
    change _ = (S * m) • (u + S⁻¹ • m⁻¹ • (q - l • u))
    rw [smul_add, smul_smul, smul_smul, show S * m * S⁻¹ * m⁻¹ = 1 by field_simp, one_smul, add_comm]
  have hSm₀ : 0 < S * m := mul_pos hS hm
  have hzu : ⟪z, u⟫_ℝ = S * m := by
    rw [hsplit, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, huu]
    simp [← hl]
  have hz : z ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hzu
    exact hSm₀.ne hzu
  have hv : u + S⁻¹ • outerPhaseDirection p q ≠ 0 := by
    intro h
    rw [h, smul_zero] at hdir
    exact hz hdir
  refine ⟨?_, by rw [hdir, normalize_smul hSm₀ hv]⟩
  -- The height.
  have hlq : |l| ≤ ‖q‖ := by
    have := abs_real_inner_le_norm q u
    rwa [hu, mul_one] at this
  have hlt : |l| < t := hlq.trans_lt (by
    rw [ht]
    exact Real.lt_sqrt_of_sq_lt (by linarith only))
  have hzn : ‖z‖ ^ 2 = ‖q‖ ^ 2 - l ^ 2 + (S * m) ^ 2 := by
    have h₁ : ⟪q - l • u, u⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, huu, mul_one, sub_self]
    have h₂ : ‖q - l • u‖ ^ 2 = ‖q‖ ^ 2 - l ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_smul_right, h₁, mul_zero,
        sub_zero, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm, ← hl]
      ring
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_add_self, real_inner_self_eq_norm_sq, h₂,
      real_inner_smul_right, h₁, real_inner_smul_left, real_inner_comm, h₁, real_inner_smul_left,
      real_inner_smul_right, huu]
    ring
  have hq2 : 0 ≤ ‖q‖ ^ 2 - l ^ 2 := by
    have := sq_le_sq' (by linarith only [(abs_le.mp hlq).1]) (abs_le.mp hlq).2
    linarith only [this]
  set ρ := Real.sqrt (m ^ 2 + S⁻¹ ^ 2 * (‖q‖ ^ 2 - l ^ 2)) with hρ
  have hρ₀ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hnorm : ‖z‖ = S * ρ := by
    refine (sq_eq_sq₀ (norm_nonneg z) (by positivity)).mp ?_
    rw [mul_pow, hρ, Real.sq_sqrt (by positivity), hzn]
    field_simp
    ring
  have hTt : 0 < T * t + S * l := by
    have h₁ : S * |l| < T * t := mul_lt_mul'' hST hlt hS.le (abs_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_left (neg_abs_le l) hS.le
    linarith only [h₁, h₂]
  have htime : Real.sqrt (1 + ‖z‖ ^ 2) = T * t + S * l := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hTt.le, hzn, ← hSm]
    linear_combination -(t ^ 2 - l ^ 2) * hT - ht2
  have hexp (y : Space) : seedInputsHeight α L y =
      ((‖y‖ + Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2)⁻¹ / (α * L) := by
    rw [seedInputsHeight, radialKappa, neg_mul, Real.exp_neg, two_mul, Real.exp_add,
      Real.exp_arsinh, ← pow_two]
  have hx : ‖S • u‖ = S := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hS.le]
  rw [hexp, hexp, hx, ← hTdef, htime, hnorm]
  change _ = ((S + T) ^ 2)⁻¹ / (α * L) * ((1 + T / S) / (ρ + T / S * t + l)) ^ 2
  have h₁ : S * ρ + (T * t + S * l) = S * (ρ + T / S * t + l) := by
    field_simp
    ring
  have h₂ : S + T = S * (1 + T / S) := by field_simp
  have h₃ : 0 < ρ + T / S * t + l := by
    have : 0 < S * (ρ + T / S * t + l) := by
      rw [← h₁]
      positivity
    exact (mul_pos_iff_of_pos_left hS).mp this
  have h₄ : 0 < 1 + T / S := by positivity
  rw [h₁, h₂, mul_pow, mul_pow, div_pow]
  field_simp

/-- The derivatives of order at most two in the hyperbolic chart at `S u` with `S = sinh ξ ≥ 1`, from those
in the outer chart at the height `κ` of this point and at the direction `u`. The field `f` on the ball
and the field `h` on the outer interval are related near the point by the null height and the
direction, and `h` is twice continuously differentiable in the outer chart. If the derivatives of `h`
through order two are at most `σ`, those of `f` are at most `2 σ (C (1 + κ + J / S))²`, with a numerical
constant `C`. -/
theorem exists_ball_jets_of_outer_jets : ∃ C ≥ (1 : ℝ), ∀ {α L J S σ : ℝ} {f : Slow → ℝ}
    {h : Angles × ℝ × Space → ℝ} {θ : Angles} {u : UnitSphere}, 0 < α → 0 < L → 0 < J → 1 ≤ S →
    let x := S • (u : Space)
    let κ := seedInputsHeight α L x
    ContDiffAt ℝ 2 (seedOuterChart J h θ κ u) 0 →
    (∀ᶠ y in 𝓝 ((θ, x) : Slow), f y = h (y.1, seedInputsHeight α L y.2, (sphereNormalize y.2 : Space))) →
    (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (seedOuterChart J h θ κ u) 0‖ ≤ σ) →
    ContDiffAt ℝ 2 (seedBallChart f θ x) 0 ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (seedBallChart f θ x) 0‖ ≤ 2 * σ * (C * (1 + κ + J / S)) ^ 2 := by
  obtain ⟨C, hC, hchart⟩ := exists_outerPhase_chart_bound
  refine ⟨2 * C, by linarith only [hC], ?_⟩
  intro α L J S σ f h θ u hα hL hJ hS₁ x κ hh hf hσ
  have hS : 0 < S := one_pos.trans_le hS₁
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hu : ‖(u : Space)‖ = 1 := norm_eq_of_mem_sphere u
  have hκ : 0 < κ := seedInputsHeight_pos hα hL x
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans (hσ 0 (Nat.zero_le _))
  set T := Real.sqrt (1 + S ^ 2) with hTdef
  let p : ℝ × ℝ × Space := (T / S, S⁻¹, (u : Space))
  have hτ : T / S ∈ Icc (1 : ℝ) 2 := by
    constructor
    · rw [le_div_iff₀ hS, one_mul]
      exact Real.le_sqrt_of_sq_le (by linarith only)
    · rw [div_le_iff₀ hS]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have := one_le_pow₀ hS₁ (n := 2)
      linarith only [this]
  have hs : S⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hS₁⟩
  obtain ⟨hM, hMb⟩ := hchart (T / S) S⁻¹ (u : Space) hτ hs hu
  -- The change of charts.
  let Λ : ℝ × Space →L[ℝ] ℝ × Space := (κ • ContinuousLinearMap.fst ℝ ℝ Space).prod
    ((J / S) • ContinuousLinearMap.snd ℝ ℝ Space)
  let m : Space → ℝ × Space := fun q ↦ (outerPhaseHeightRatio p q, outerPhaseDirection p q)
  let Ψ₂ : Space → ℝ × Space := fun q ↦ Λ (m q) + (-κ, 0)
  let Ψ : Slow → Angles × ℝ × Space := fun w ↦ (w.1, Ψ₂ w.2)
  have hΨ₂ : ContDiffAt ℝ ∞ Ψ₂ 0 := (Λ.contDiff.contDiffAt.comp 0 hM).add contDiffAt_const
  have hΨ : ContDiffAt ℝ ∞ Ψ 0 := contDiffAt_fst.prodMk (ContDiffAt.comp (0 : Slow) hΨ₂ contDiffAt_snd)
  have hΨ0 : Ψ 0 = 0 := by
    have h₁ : outerPhaseHeightRatio p 0 = 1 := outerPhaseHeightRatio_zero (zero_le_one.trans hτ.1)
    have h₂ : outerPhaseDirection p 0 = 0 := outerPhaseDirection_zero p
    change ((0 : Angles), (κ * outerPhaseHeightRatio p 0 + -κ, (J / S) • outerPhaseDirection p 0 + 0)) = 0
    rw [h₁, h₂, mul_one, add_neg_cancel, smul_zero, add_zero]
    rfl
  -- The two charts agree near the center.
  have hread : seedBallChart f θ x =ᶠ[𝓝 0] seedOuterChart J h θ κ u ∘ Ψ := by
    have hb : ContinuousAt (fun w : Slow ↦ ((θ + w.1, joinedHyperboloidBoost w.2 (-x)) : Slow)) 0 :=
      ((contDiff_const.add contDiff_fst).prodMk
        ((contDiff_joinedHyperboloidBoost_fixed (-x)).comp contDiff_snd)).continuous.continuousAt
    have hb₀ : ((θ + (0 : Slow).1, joinedHyperboloidBoost (0 : Slow).2 (-x)) : Slow) = (θ, x) := by
      rw [Prod.fst_zero, Prod.snd_zero, add_zero, joinedHyperboloidBoost_zero_neg]
    rw [ContinuousAt, hb₀] at hb
    have h₁ := (continuous_snd.tendsto (0 : Slow)).eventually (chart_read (α := α) (L := L) hS hu)
    filter_upwards [hb.eventually hf, h₁] with w hw hw₁
    obtain ⟨e₁, e₂⟩ := hw₁
    change f (θ + w.1, joinedHyperboloidBoost w.2 (-x)) =
      h (θ + w.1, κ + (κ * outerPhaseHeightRatio p w.2 + -κ),
        (sphereNormalize ((u : Space) + J⁻¹ • ((J / S) • outerPhaseDirection p w.2 + 0)) : Space))
    have e₃ : J⁻¹ • ((J / S) • outerPhaseDirection p w.2 + (0 : Space)) =
        S⁻¹ • outerPhaseDirection p w.2 := by
      rw [add_zero, smul_smul, show J⁻¹ * (J / S) = S⁻¹ by field_simp]
    rw [hw, e₃, show κ + (κ * outerPhaseHeightRatio p w.2 + -κ) = κ * outerPhaseHeightRatio p w.2 by ring]
    change h (θ + w.1, seedInputsHeight α L (joinedHyperboloidBoost w.2 (-(S • (u : Space)))),
      (sphereNormalize (joinedHyperboloidBoost w.2 (-(S • (u : Space)))) : Space)) = _
    rw [e₁, e₂]
  -- The derivatives of the change of charts.
  set B := 1 + κ + J / S with hB
  have hJS : 0 < J / S := div_pos hJ hS
  have hB₁ : 1 ≤ B := by linarith only [hB, hκ, hJS]
  have hΛ : ‖Λ‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hB₁) fun v ↦ ?_
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · change ‖κ * v.1‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hκ.le]
      exact mul_le_mul (by linarith only [hB, hJS]) (norm_fst_le v) (norm_nonneg _)
        (zero_le_one.trans hB₁)
    · change ‖(J / S) • v.2‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hJS.le]
      exact mul_le_mul (by linarith only [hB, hκ]) (norm_snd_le v) (norm_nonneg _)
        (zero_le_one.trans hB₁)
  have hΨ₂b (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ 2) : ‖iteratedFDeriv ℝ i Ψ₂ 0‖ ≤ B * C := by
    have e₁ : iteratedFDeriv ℝ i Ψ₂ 0 = iteratedFDeriv ℝ i (Λ ∘ m) 0 := by
      have hc : ContDiffAt ℝ i (Λ ∘ m) 0 := (Λ.contDiff.contDiffAt.comp 0 hM).of_le (by simp)
      have h₃ := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) hc
        (contDiffAt_const (c := ((-κ, 0) : ℝ × Space)))
      have h₄ : iteratedFDeriv ℝ i (fun _ : Space ↦ ((-κ, 0) : ℝ × Space)) 0 = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp h₁) _) 0
      rw [h₄, add_zero] at h₃
      exact h₃
    rw [e₁, Λ.iteratedFDeriv_comp_left (hM.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact mul_le_mul hΛ (hMb i h₁ h₂) (norm_nonneg _) (zero_le_one.trans hB₁)
  have hBC₁ : 1 ≤ B * C := one_le_mul_of_one_le_of_one_le hB₁ hC
  set D := 2 * C * B with hD
  have hDB : D = 2 * (B * C) := by rw [hD]; ring
  have hD₁ : 1 ≤ D := by linarith only [hDB, hBC₁]
  have hΨb (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ 2) : ‖iteratedFDeriv ℝ i Ψ 0‖ ≤ D ^ i := by
    have hi : (i : ℕ∞ω) ≤ ∞ := by simp
    have hfst : ‖iteratedFDeriv ℝ i (fun w : Slow ↦ w.1) 0‖ ≤ 1 := by
      have hd : fderiv ℝ (fun w : Slow ↦ w.1) = fun _ ↦ ContinuousLinearMap.fst ℝ Angles Space :=
        funext fun w ↦ fderiv_fst
      interval_cases i
      · rw [norm_iteratedFDeriv_one, hd]
        exact ContinuousLinearMap.norm_fst_le ..
      · rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_const_of_ne one_ne_zero]
        simp
    have hsnd : ‖iteratedFDeriv ℝ i (fun w : Slow ↦ Ψ₂ w.2) 0‖ ≤ B * C := by
      have h₃ := seedTaper_norm_iteratedFDeriv_comp_affine_le (ContinuousLinearMap.snd ℝ Angles Space)
        (ContinuousLinearMap.norm_snd_le ..) 0 (f := Ψ₂) (x := 0) (by simpa using hΨ₂) i
      simp only [add_zero, map_zero] at h₃
      exact h₃.trans (hΨ₂b i h₁ h₂)
    have h₃ : iteratedFDeriv ℝ i Ψ 0 = (iteratedFDeriv ℝ i (fun w : Slow ↦ w.1) 0).prod
        (iteratedFDeriv ℝ i (fun w : Slow ↦ Ψ₂ w.2) 0) :=
      iteratedFDeriv_prodMk (contDiffAt_fst.of_le hi)
        ((ContDiffAt.comp (0 : Slow) hΨ₂ contDiffAt_snd).of_le hi) le_rfl
    rw [h₃, ContinuousMultilinearMap.opNorm_prod]
    calc _ ≤ D := max_le (hfst.trans hD₁) (hsnd.trans (by linarith only [hDB, hBC₁]))
      _ ≤ D ^ i := le_self_pow₀ hD₁ (Nat.one_le_iff_ne_zero.mp h₁)
  have hΨ2 : ContDiffAt ℝ 2 Ψ 0 := hΨ.of_le (by simp)
  have hhΨ : ContDiffAt ℝ 2 (seedOuterChart J h θ κ u) (Ψ 0) := by rwa [hΨ0]
  refine ⟨(hhΨ.comp 0 hΨ2).congr_of_eventuallyEq hread, fun i hi ↦ ?_⟩
  rw [(hread.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  have hle : (i : ℕ∞ω) ≤ 2 := by exact_mod_cast hi
  refine (comp_bound (hhΨ.of_le hle) (hΨ2.of_le hle)
    (fun j hj ↦ by rw [hΨ0]; exact hσ j (hj.trans hi))
    (fun j h₁ hj ↦ hΨb j h₁ (hj.trans hi))).trans ?_
  have hfac : (i ! : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hi
  have hpow : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ hD₁ hi
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hσ₀) hpow (by positivity) (by positivity)

end NLW
