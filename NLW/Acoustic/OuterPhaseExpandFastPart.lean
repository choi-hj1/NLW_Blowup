module

public import NLW.Acoustic.OuterPhaseExpandRemainder
import NLW.Acoustic.OuterPhaseExpandFast
import NLW.Angular.TaperJets
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fast coefficients of higher order in the phase expansion

Section 3.4, (3.30) and the proof of Theorem 2 (Section 6.4). A derivative of a fast coefficient in
`a`, in `κ` or in the position costs at most `ε⁻¹`. The coefficient of order `m ≥ 1` has the factor
`ε^(m + 2)` and the loss `D₁^(8 m) = ε^(-m / 16)`, so its first two derivatives are small.
-/

public section

noncomputable section

open Filter Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The spatial cutoffs of the charts and their first two derivatives in the position `J y`. The bound
is numerical. -/
theorem exists_outerPhaseExpandCut_two : ∃ b ≥ (1 : ℝ), ∀ (N Λ : ℕ) (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (aStar d : ℝ) (r : ℕ) (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index)
    (k : Fin (H.packet u).count) (Y : Space),
      |H.outerPhaseExpandCut u k Y| ≤ 1 ∧ OuterPhaseExpandTwo b (H.outerPhaseExpandCut u k) Y := by
  let f : Space → ℝ := radialCutoff (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
  have hf : ContDiff ℝ ∞ f := contDiff_radialCutoff _ _
  have hcompact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 4)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun hx' ↦ hx (radialCutoff_eq_zero _ _ hx')
  obtain ⟨B, hB, hb⟩ := hcompact.exists_bound_iteratedFDeriv hf 2
  have hf₂ (x : Space) : OuterPhaseExpandTwo (1 + B) f x :=
    (OuterPhaseExpandTwo.of_iterated hB (hf.contDiffAt.of_le (by simp)) (hb 1 (by norm_num) x)
      (hb 2 le_rfl x)).mono (le_add_of_nonneg_left zero_le_one)
  refine ⟨(1 + B) * (1 + 1) ^ 2, by linarith only [hB], fun N Λ hN hΛ aStar d r H u k Y ↦
    ⟨?_, ?_⟩⟩
  · have h := radialCutoff_mem_Icc (H.packet u).taper_pos (H.packet u).taper_lt
      (u.radius⁻¹ • Y - ((H.packet u).centers k : Space))
    rw [outerPhaseExpandCut, abs_of_nonneg h.1]
    exact h.2
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hD₁ : 1 ≤ u.packetScale := (by norm_num : (1 : ℝ) ≤ 20).trans (H.scales u).twenty_le
  have hD : 0 < u.packetScale := zero_lt_one.trans_le hD₁
  let L : Space →L[ℝ] Space := u.packetScale⁻¹ • ContinuousLinearMap.id ℝ Space
  let e : Space := -((u.radius / u.packetScale) • ((H.packet u).centers k : Space))
  have hL (v : Space) : ‖L v‖ ≤ 1 * ‖v‖ := by
    change ‖u.packetScale⁻¹ • v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD.le)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hD₁) (norm_nonneg v)
  refine ((hf₂ (L Y + e)).comp (F := fun q ↦ L q + e)
    (OuterPhaseExpandTwo.affine zero_le_one hL e Y)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  change radialCutoff _ _ _ = f (u.packetScale⁻¹ • q + e)
  rw [radialCutoff_three_four_apply hJ hD]
  refine congrArg f ?_
  rw [smul_sub, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hJ.ne', one_div]
  exact sub_eq_add_neg _ _

/-- The linear part of the independent variables and of the position in the chart `k`. -/
private def pointLinear (u : H.Index) (k : Fin (H.packet u).count) :
    Profile →L[ℝ] ((ℝ × ℝ) × InwardTraceParameters) × Space :=
  let R : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let A : Profile →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)
  let Y : Profile →L[ℝ] Space := u.radius • (ContinuousLinearMap.snd ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let y : Profile →L[ℝ] ℝ × ℝ := (frameProjectionCLM ((H.packet u).centers k)).comp Y
  ((R.prod (u.eps⁻¹ • R)).prod (y.prod (A.smulRight (u.eps⁻¹ • seedTaperRates N) +
    ((Λ : ℝ) / (10 * N) / u.eps) • y))).prod Y

private theorem pointLinear_add (u : H.Index) (k : Fin (H.packet u).count) (θ : Angles) (q : Profile) :
    H.pointLinear u k q + (((0, -u.eps⁻¹), (0, θ)), 0) =
      (H.outerPhaseExpandPoint u k θ q, u.radius • q.2.2) := by
  refine Prod.ext (Prod.ext (Prod.ext (add_zero _) ?_) (Prod.ext (add_zero _) ?_)) (add_zero _)
  · change u.eps⁻¹ * q.2.1 + -u.eps⁻¹ = (q.2.1 - 1) / u.eps
    ring
  · change q.1 • (u.eps⁻¹ • seedTaperRates N) + ((Λ : ℝ) / (10 * N) / u.eps) •
      frameProjection ((H.packet u).centers k) (u.radius • q.2.2) + θ = _
    exact add_right_comm _ _ _

private theorem pointLinear_le (u : H.Index) (k : Fin (H.packet u).count) (t s : ℝ) (v : Space) :
    ‖H.pointLinear u k (t, s, u.radius⁻¹ • v)‖ ≤
      (1 + ‖seedTaperRates N‖ + Λ) / u.eps * outerPhaseExpandSize t s v := by
  have he := u.eps_pos
  have he₁ : 1 ≤ u.eps⁻¹ := (one_le_inv₀ he).mpr (H.scales u).eps_le_one
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  set S := outerPhaseExpandSize t s v with hS
  have hS₀ : 0 ≤ S := outerPhaseExpandSize_nonneg t s v
  have hs : |s| ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg t, norm_nonneg v]
  have ht : |t| ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg s, norm_nonneg v]
  have hv : ‖v‖ ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg s, abs_nonneg t]
  set c := 1 + ‖seedTaperRates N‖ + (Λ : ℝ) with hc
  have hΛ₀ : (0 : ℝ) ≤ Λ := Nat.cast_nonneg Λ
  have hΩ := norm_nonneg (seedTaperRates N)
  have hc₁ : 1 ≤ c := by linarith only [hc, hΩ, hΛ₀]
  have hone : S ≤ c / u.eps * S := by
    refine le_mul_of_one_le_left hS₀ ?_
    rw [div_eq_mul_inv]
    exact one_le_mul_of_one_le_of_one_le hc₁ he₁
  have hinv : u.eps⁻¹ * S ≤ c / u.eps * S := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (inv_nonneg.mpr he.le) hc₁) hS₀
  have hY : u.radius • (u.radius⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hJ, one_smul]
  have hy : ‖frameProjectionCLM ((H.packet u).centers k) v‖ ≤ ‖v‖ :=
    ((frameProjectionCLM _).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v)
      (norm_frameProjectionCLM_le_one _))
  have hform : H.pointLinear u k (t, s, u.radius⁻¹ • v) =
      (((s, u.eps⁻¹ * s), (frameProjectionCLM ((H.packet u).centers k) v,
        t • (u.eps⁻¹ • seedTaperRates N) + ((Λ : ℝ) / (10 * N) / u.eps) •
          frameProjectionCLM ((H.packet u).centers k) v)), v) := by
    change (((s, u.eps⁻¹ * s), (frameProjectionCLM _ (u.radius • (u.radius⁻¹ • v)),
      t • (u.eps⁻¹ • seedTaperRates N) + ((Λ : ℝ) / (10 * N) / u.eps) •
        frameProjectionCLM _ (u.radius • (u.radius⁻¹ • v)))), u.radius • (u.radius⁻¹ • v)) = _
    rw [hY]
  rw [hform]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (hv.trans hone)
  · exact hs.trans hone
  · change |u.eps⁻¹ * s| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr he.le)]
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr he.le)).trans hinv
  · exact (hy.trans hv).trans hone
  · refine (norm_add_le _ _).trans ?_
    have hN₁ : (1 : ℝ) ≤ 10 * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [this]
    have hρ : 0 ≤ (Λ : ℝ) / (10 * N) / u.eps := by positivity
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr he.le), abs_of_nonneg hρ]
    calc _ ≤ S * (u.eps⁻¹ * ‖seedTaperRates N‖) + (Λ : ℝ) / u.eps * S := by
          gcongr
          · exact div_le_self hΛ₀ hN₁
          · exact hy.trans hv
      _ = (‖seedTaperRates N‖ + Λ) / u.eps * S := by ring
      _ ≤ c / u.eps * S := by
        gcongr
        linarith only [hc]

/-- The fast coefficients of the orders `1, …, r + 2` with the cutoffs of the chart `k`, for
`κ > 1 - ε^(1/8)`: a description without waves and with the error `C ε^(1/2)`. -/
theorem exists_outerPhaseExpandFastPart_leading {ι : Type*} : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (κ : ℝ),
    u.start < κ → ∀ (n : UnitSphere) (k : Fin (H.packet u).count) (θ : Angles) (w : ι → OuterPhaseWave),
      OuterPhaseLeading u.radius u.eps (C * u.eps ^ (1 / 2 : ℝ)) 0 0 ∅ w
        (H.outerPhaseExpandFastPart u k θ) κ n := by
  obtain ⟨b₀, hb₀, hcut⟩ := exists_outerPhaseExpand_cutoff_two
  obtain ⟨b₁, hb₁, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨C, hC, hfast⟩ := H.exists_outerPhaseExpand_fast_two
  have hb₀' : 0 ≤ b₀ := zero_le_one.trans hb₀
  have hb₁' : 0 ≤ b₁ := zero_le_one.trans hb₁
  set c := 1 + ‖seedTaperRates N‖ + (Λ : ℝ) with hc
  have hc₁ : 1 ≤ c := by
    linarith only [hc, norm_nonneg (seedTaperRates N), (Nat.cast_nonneg Λ : (0 : ℝ) ≤ Λ)]
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  -- The constant of the product of the three factors, without the loss.
  let B := 4 * (4 * (b₀ * 4 * (b₁ * 4)) * (C * 4))
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * ∑ _j ∈ Finset.range (r + 2), B * c ^ 2,
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ by positivity), fun u κ hκ n k θ w ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hloss : 0 ≤ u.lossScale := Real.rpow_nonneg he.le _
  have hpow : 0 ≤ u.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg he.le _
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  let P := ((ℝ × ℝ) × InwardTraceParameters) × Space
  let e : P := (((0, -u.eps⁻¹), (0, θ)), 0)
  let p : Profile := (0, κ, (n : Space))
  suffices hjet : ∀ j ∈ Finset.range (r + 2), OuterPhaseExpandJet u.radius
      (u.eps * (B * c ^ 2 * u.eps ^ (1 / 2 : ℝ))) (B * c ^ 2 * u.eps ^ (1 / 2 : ℝ))
        (fun q ↦ u.eps ^ (j + 3) * (inwardRadialCutoff (q.2.1 / radialCut u.eps) *
          H.outerPhaseExpandCut u k (u.radius • q.2.2) *
            fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k (j + 1)
              (H.outerPhaseExpandPoint u k θ q))) p by
    have h₁ := OuterPhaseExpandJet.sum _ hjet
    rw [← Finset.mul_sum, ← Finset.sum_mul] at h₁
    refine (h₁.mono (le_of_eq ?_) (le_of_eq ?_)).leading hJ he.le he₁ (by positivity)
    · ring
    · ring
  intro j hj
  have hj' : j + 1 ≤ r + 2 := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  set X := C * u.lossScale ^ (8 * (j + 1)) with hX
  have hX₀ : 0 ≤ X := by positivity
  let T : (ℝ × ℝ) × InwardTraceParameters → ℝ :=
    fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k (j + 1)
  let F : P → ℝ := fun z ↦
    inwardRadialCutoff (z.1.1.1 / radialCut u.eps) * H.outerPhaseExpandCut u k z.2 * T z.1
  let z : P := H.pointLinear u k p + e
  have hz : z = (H.outerPhaseExpandPoint u k θ p, u.radius • p.2.2) := H.pointLinear_add u k θ p
  -- The three factors as functions of all independent variables.
  let L₁ : P →L[ℝ] ℝ := (radialCut u.eps)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) InwardTraceParameters).comp (ContinuousLinearMap.fst ℝ _ Space))
  have l₁ (v : P) : ‖L₁ v‖ ≤ ‖v‖ := by
    change ‖(radialCut u.eps)⁻¹ * v.1.1.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hK))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK)).trans
      ((norm_fst_le v.1.1).trans ((norm_fst_le v.1).trans (norm_fst_le v)))
  have t₁ : OuterPhaseExpandTwo (b₀ * 4) (fun v : P ↦ inwardRadialCutoff (v.1.1.1 / radialCut u.eps)) z :=
    ((hcut (L₁ z)).2.comp_clm L₁ l₁).congr (Filter.Eventually.of_forall fun v ↦
      congrArg inwardRadialCutoff (div_eq_inv_mul _ _))
  have t₂ : OuterPhaseExpandTwo (b₁ * 4) (fun v : P ↦ H.outerPhaseExpandCut u k v.2) z :=
    OuterPhaseExpandTwo.comp_clm (F := H.outerPhaseExpandCut u k) (p := z)
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × InwardTraceParameters) Space) (fun v ↦ norm_snd_le v)
        (hspace N Λ hN hΛ aStar d r H u k z.2).2
  have hzκ : u.start < z.1.1.1 := by
    rw [hz]
    exact hκ
  obtain ⟨v₃, s₃⟩ := hfast u k (j + 1) hj' z.1 hzκ
  have t₃ : OuterPhaseExpandTwo (X * 4) (fun v : P ↦ T v.1) z :=
    OuterPhaseExpandTwo.comp_clm (F := T) (p := z)
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × InwardTraceParameters) Space) (fun v ↦ norm_fst_le v) s₃
  have hfour {x : ℝ} (hx : 0 ≤ x) : x ≤ x * 4 := by linarith only [hx]
  have v₁ : |inwardRadialCutoff (z.1.1.1 / radialCut u.eps)| ≤ b₀ * 4 :=
    (hcut _).1.trans (hb₀.trans (hfour hb₀'))
  have v₂ : |H.outerPhaseExpandCut u k z.2| ≤ b₁ * 4 :=
    (hspace N Λ hN hΛ aStar d r H u k z.2).1.trans (hb₁.trans (hfour hb₁'))
  have v₁₂ : |inwardRadialCutoff (z.1.1.1 / radialCut u.eps) * H.outerPhaseExpandCut u k z.2| ≤
      4 * (b₀ * 4 * (b₁ * 4)) := by
    rw [abs_mul]
    have h₁ := mul_le_mul v₁ v₂ (abs_nonneg _) (by positivity)
    have h₂ : 0 ≤ b₀ * 4 * (b₁ * 4) := by positivity
    linarith only [h₁, h₂]
  have tF : OuterPhaseExpandTwo (B * u.lossScale ^ (8 * (j + 1))) F z :=
    ((t₁.mul t₂ v₁ v₂).mul t₃ v₁₂ (v₃.trans (hfour hX₀))).mono (le_of_eq (by
      simp only [B, hX]
      ring))
  have hJet := (OuterPhaseExpandTwo.jet (J := u.radius) (s := c / u.eps) (H.pointLinear u k) e
    (q := p) (by positivity) tF (H.pointLinear_le u k)).const_mul (u.eps ^ (j + 3))
  have hfun : (fun q ↦ u.eps ^ (j + 3) * F (H.pointLinear u k q + e)) = fun q ↦ u.eps ^ (j + 3) *
      (inwardRadialCutoff (q.2.1 / radialCut u.eps) * H.outerPhaseExpandCut u k (u.radius • q.2.2) *
        T (H.outerPhaseExpandPoint u k θ q)) := by
    funext q
    rw [H.pointLinear_add u k θ q]
    rfl
  rw [hfun] at hJet
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- The loss is paid for by the powers of `ε`.
  have hp : u.eps ^ (j + 1) * u.lossScale ^ (8 * (j + 1)) ≤ u.eps ^ (1 / 2 : ℝ) := by
    refine H.outerPhaseExpand_pow_mul_loss u ?_
    push_cast
    linarith only [hj₀]
  have hcc : c ≤ c ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hc₀ hc₁
  rw [abs_of_nonneg (pow_nonneg he.le _)] at hJet
  refine hJet.mono ?_ ?_
  · calc _ = u.eps * (B * c * (u.eps ^ (j + 1) * u.lossScale ^ (8 * (j + 1)))) := by
          field_simp
          ring
      _ ≤ u.eps * (B * c ^ 2 * u.eps ^ (1 / 2 : ℝ)) := by gcongr
  · calc _ = B * c ^ 2 * (u.eps ^ (j + 1) * u.lossScale ^ (8 * (j + 1))) := by
          field_simp
          ring
      _ ≤ _ := by gcongr

end SeedTaperHistory

end NLW
