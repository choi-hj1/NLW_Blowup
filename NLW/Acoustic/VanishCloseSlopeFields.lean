module

public import NLW.Acoustic.VanishClosePathEstOuter
public import NLW.Acoustic.VanishCloseSlopeCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Path estimate fields from the seed proposition

The fields `core_slope`, `core_slope_overlap` and `outer_motion` of `VanishClosePathEstimates`, for
the frozen symbols of the glued base and the seed interface of Proposition 6.1. The overlap lies
between the null coordinates `K` and `3K/4`, as in `overlap_width_ratio_le`. The approximation of
Proposition 6.1 is the radial graph for `κ ≥ K/2`, so its jet bounds hold up to `3K/4`.

* `eventually_core_slope_budgets`: the smallness conditions, after the numerical
  and angular constants and uniformly in the exponent parameter.
* `eventually_core_slope_fields`: the two core fields with `γ₀ = 1/32`.
* `glued_outer_motion_of_jetData`: the outer motion, with `b = 1 + O(α)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "RayT" => TorusRayPhase Space

theorem interiorSimilarityRadius_lt {α L κ κ' : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (h : κ < κ') : interiorSimilarityRadius α L κ' < interiorSimilarityRadius α L κ := by
  have h₁ : 0 < α * L := mul_pos hα hL
  have h₂ : α * L * κ < α * L * κ' := mul_lt_mul_of_pos_left h h₁
  have h₃ : 0 < α * L * κ := mul_pos h₁ hκ
  rw [interiorSimilarityRadius, interiorSimilarityRadius, div_lt_div_iff₀ (by linarith only [h₂, h₃])
    (by linarith only [h₃])]
  linarith only [h₂]

/-- The smallness conditions of `glued_core_slope` at seed accuracy `ε ^ n`, `n ≥ 3`. -/
theorem eventually_core_slope_budgets {n : ℕ} (hn : 3 ≤ n) {ℓ ϖ C₀ : ℝ} (hℓ : 0 < ℓ)
    (hϖ : 0 ≤ ϖ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (α : ℝ) (Ω : Angles), 0 < α → α ≤ ε → ‖Ω‖ ≤ ϖ →
      ε * ε ^ n * (1 + ‖ε⁻¹ • Ω‖) ≤ 1 / 8 ∧
      (1 + C₀) * (ε * ε ^ n * (1 + ‖ε⁻¹ • Ω‖)) *
        (3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α) ≤ 1 / 6000 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let C := (1 + C₀) * (1 + ϖ) * (4 / ℓ + 2)
  filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds one_pos),
    (hid.const_mul (1 + ϖ)).eventually (Iio_mem_nhds (by simp : (1 + ϖ) * 0 < 1 / 8)),
    (hid.const_mul C).eventually (Iio_mem_nhds (by simp : C * 0 < 1 / 6000)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1] with ε hε h1 h2 h3 hK
  simp only [mem_Ioi] at hε h1 h2 h3
  intro α Ω hα hαε hΩ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 0 ≤ ε ^ m := pow_nonneg hε.le m
  have hm₁ : ε ^ m ≤ 1 := pow_le_one₀ hε.le h1.le
  have hr : ε * (1 + ‖ε⁻¹ • Ω‖) ≤ 1 + ϖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, mul_add, mul_inv_cancel_left₀ hε.ne']
    linarith only [h1, hΩ]
  have hr₀ : 0 ≤ ε * (1 + ‖ε⁻¹ • Ω‖) := by positivity
  have e : ε * ε ^ (3 + m) * (1 + ‖ε⁻¹ • Ω‖) = ε ^ 3 * (ε ^ m * (ε * (1 + ‖ε⁻¹ • Ω‖))) := by ring
  have hS : ε * ε ^ (3 + m) * (1 + ‖ε⁻¹ • Ω‖) ≤ ε ^ 3 * (1 + ϖ) := by
    rw [e]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hr₀ hm₁).trans hr) (by positivity)
  have hS₀ : 0 ≤ ε * ε ^ (3 + m) * (1 + ‖ε⁻¹ • Ω‖) := by positivity
  have h3' : ε ^ 3 ≤ ε := pow_le_of_le_one hε.le h1.le (by norm_num)
  have hϖ' : 0 < 1 + ϖ := by positivity
  refine ⟨hS.trans ((mul_le_mul_of_nonneg_right h3' hϖ'.le).trans
    (by linarith only [h2])), ?_⟩
  have hX : ε ^ 2 * (3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α) ≤ 4 / ℓ + 2 := by
    have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
    have e₁ : ε ^ 2 * (3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α) =
        4 / ℓ / radialCut ε + 2 * (ε ^ 2 * α) := by
      field_simp
    rw [e₁]
    have h₄ : 4 / ℓ / radialCut ε ≤ 4 / ℓ := div_le_self (by positivity) hK
    have h₅ : ε ^ 2 * α ≤ 1 :=
      (mul_le_of_le_one_left hα.le (pow_le_one₀ hε.le h1.le)).trans (hαε.trans h1.le)
    linarith only [h₄, h₅]
  have hX₀ : 0 ≤ 3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α := by
    have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
    positivity
  calc _ ≤ (1 + C₀) * (ε ^ 3 * (1 + ϖ)) *
        (3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) hX₀
    _ = (1 + C₀) * (1 + ϖ) * ε *
        (ε ^ 2 * (3 / (ε ^ 2 * ℓ * (3 * radialCut ε / 4)) + 2 * α)) := by ring
    _ ≤ (1 + C₀) * (1 + ϖ) * ε * (4 / ℓ + 2) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C * ε := by ring
    _ ≤ 1 / 6000 := h3.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **The core slope fields of the path estimates** (Lemma 7.6). Fix `ℓ`, a bound for the
frequencies, the control bound and `n₀`. For all small `ε`, every exponent parameter `α ≤ ε` and
every glued base whose ball correction has second-order jets at most `ε ^ n` up to the null
coordinate `3K/4`, the fields `core_slope` and `core_slope_overlap` hold with `γ₀ = 1/32` and `γ = 3
L K / (64 B²)`, on every box of positive magnitudes. -/
theorem eventually_core_slope_fields (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {n : ℕ} (hn : 3 ≤ n)
    {ℓ ϖ C₀ n₀ : ℝ} (hℓ : 0 < ℓ) (hϖ : 0 ≤ ϖ) (hC₀ : 0 ≤ C₀) (hn₀ : 4 * n₀ ≤ 1)
    (hn₁ : 20 * C₀ * n₀ ≤ 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (α : ℝ) (Ω : Angles), 0 < α → α ≤ ε → ‖Ω‖ ≤ ϖ →
      let rate := ε⁻¹ • Ω
      let K := radialCut ε
      let Ln := ε ^ 2 * ℓ
      let a := interiorSimilarityRadius α Ln K
      let b := interiorSimilarityRadius α Ln (3 * K / 4)
      ∀ {L₁ L₂ : ℝ} (δ : ℝ) {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q)
        (hqr : q < r) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
        (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
        (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
          ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
        (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
          Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
        (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
          Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
        (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
          (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
           ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
          w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
        (R : ℝ) {s₀ B Δ lo hi : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
        {Gc : Angles × ℝ × Space → ℝ},
        1 ≤ q → 0 < B → Δ ≤ n₀ → 0 < lo →
        base ∘ eG.symm = graphTrialGluedBase α Ln K ε (hyperboloidReferenceHeight g) fb Gc →
        ContDiff ℝ 2 g → 0 < s₀ → ContDiffOn ℝ ∞ (deriv g) (Ioi (-s₀)) →
        deriv (deriv g) 0 = 2 * (1 - α) / 3 →
        (∀ x > 0, 0 < deriv g x ∧ deriv g x < 1 - α ∧
          HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        (∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
          hyperboloidReferenceHeight g (Real.sinh (radialXi α Ln κ) • (y : Space)) +
              (α * ε / 2) * fb (θ', Real.sinh (radialXi α Ln κ) • (y : Space)) =
            radialXi α Ln κ + α * Gc (θ', κ, (y : Space))) →
        (∀ ξ ∈ Icc (vanishCloseHyperbolic a) (vanishCloseHyperbolic b),
          |1 - deriv g ξ| ≤ B * α) →
        (∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ b →
          let F := seedBallChart fb θ (similarityToHyperboloid y)
          ContDiffAt ℝ 2 fb (θ, similarityToHyperboloid y) ∧ ‖fderiv ℝ F 0‖ ≤ ε ^ n ∧
            ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ ε ^ n) →
        let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
        let nc := Ls.pathCosine pathCoreCoordinate
        0 < 3 * Ln * K / (64 * B ^ 2) ∧ ∀ δ' : ℝ,
        (∀ q ∈ vanishCloseTorusBox Ls lo hi, q.2.1 ≠ 0 → ‖q.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
          |nc q| ≤ n₀ + Δ → 1 / 32 ≤ fderiv ℝ nc q (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' q v)) ∧
        ∀ q ∈ vanishCloseTorusBox Ls lo hi, ‖q.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
          |nc q| ≤ n₀ + Δ → 3 * Ln * K / (64 * B ^ 2) / α ≤
            fderiv ℝ nc q (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' q v) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds one_half_pos),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds one_half_pos),
    eventually_core_slope_budgets hn hℓ hϖ hC₀] with ε hε h1 hLK hsm
  simp only [mem_Ioi] at hε h1 hLK
  intro α Ω hα hαε hΩ
  obtain ⟨hsm₁, hsm₂⟩ := hsm α Ω hα hαε hΩ
  intro rate K Ln a b L₁ L₂ δ margin q r base corr hq hqr hL₁ hL₂ η w₀ hmar hη hmη hw₀ hf h₁ h₂
    hgeom R s₀ B Δ lo hi g fb Gc hq₁ hB hΔ hlo hbase hg hs₀ hv hzero hfield hmatch hclose hjets Ls nc
  have hK : 0 < K := radialCut_pos hε
  have hLn : 0 < Ln := by positivity
  have hα₁ : α ≤ 1 / 2 := hαε.trans h1.le
  have hscale : α * Ln * K ≤ 1 / 2 := by
    have h : Ln * K ≤ 1 / 2 := hLK.le
    have h₀ : 0 ≤ Ln * K := by positivity
    rw [mul_assoc]
    exact (mul_le_of_le_one_left h₀ (by linarith only [hα₁])).trans h
  have hκ₀ : 0 < 3 * K / 4 := by positivity
  have hb : b < interiorSimilarityRadius α Ln (K / 2) :=
    interiorSimilarityRadius_lt hα hLn (half_pos hK) (by linarith only [hK])
  have hb₁ : b < 1 := interiorSimilarityRadius_lt_one hα hLn hκ₀
  have ha₀ : 0 < a := div_pos (by linarith only [hscale]) (by positivity)
  have hmain (δ' : ℝ) {x : RayT} (hx : x ∈ vanishCloseTorusBox Ls lo hi) (hx₀ : x.2.1 ≠ 0)
      (hxb : ‖x.2.1‖ ≤ b) {v : ℝ} (hvC : |v| ≤ C₀) (hcos : |nc x| ≤ n₀ + Δ) := by
    have hbx := vanishCloseTorusBox_base hlo hx
    exact glued_core_slope eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hq₁ hbase hα
      hα₁ hLn hK hscale hε.le hg hs₀ hv hzero hfield hmatch hb hκ₀ le_rfl hjets hC₀ hsm₁ hsm₂ hn₀ hn₁
      hbx.1 hbx.2.1 hx₀ hxb hbx.2.2 δ' hvC (hcos.trans (by linarith only [hΔ]))
  refine ⟨by positivity, fun δ' ↦ ⟨fun x hx hx₀ hxb v hvC hcos ↦
    (hmain δ' hx hx₀ hxb hvC hcos).1, fun x hx hxab v hvC hcos ↦ ?_⟩⟩
  have hx₀ : 0 < ‖x.2.1‖ := ha₀.trans_le hxab.1
  have hx₁ : ‖x.2.1‖ < 1 := hxab.2.trans_lt hb₁
  obtain ⟨hu₀, hu₁, -⟩ := hfield _ (vanishCloseHyperbolic_pos hx₀ hx₁)
  have h := (hmain δ' hx (norm_pos_iff.mp hx₀) hxab.2 hvC hcos).2
  rw [mul_assoc α Ln] at h
  have h' := overlap_slope_scale (s := Ln * (3 * K / 4)) hα hB (by positivity) hu₀.le
    (hu₁.trans (sub_lt_self _ hα)) (hclose _ ⟨vanishCloseHyperbolic_mono ha₀.le hxab.1 hx₁,
      vanishCloseHyperbolic_mono (norm_nonneg _) hxab.2 hb₁⟩) h
  refine le_trans (le_of_eq ?_) h'
  congr 1
  field_simp
  ring

/-- `b = 1 + O(α)` and the outer motion from the seed proposition ((7.18), (7.12)): the slow
derivative bound is the one of `GluedSeedJetData.abs_slow_deriv_le`. -/
theorem glued_outer_motion_of_jetData (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {J : ℕ} (hJ : 1 ≤ J)
    {α L K ε δ₁ σ c₁ C₁ A A₁ B : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {fb : Angles × Space → ℝ} {Gc F Ga : Angles × ℝ × Space → ℝ} {L₁ L₂ : ℝ}
    (h : GluedSeedJetData J α L K ε δ₁ σ c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga) (δ : ℝ)
    {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
    (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
      (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
       ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (base ∘ eG.symm)) (0, y))
    (R : ℝ) (hRq : R ≤ q)
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε gb fb Gc)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hαLK : α * L * K ≤ 1 / 2) (hK : 1 / 4 ≤ K)
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA₁ : 0 ≤ A₁) (hσ : 0 ≤ σ) (hσs : 4 * σ * max 1 K ≤ c₁)
    (hB : σ ≤ B) (hBt : σ * ‖ε⁻¹ • Ω‖ ≤ B) (htime : α * (A₁ + σ * ‖ε⁻¹ • Ω‖) ≤ 1 / 2)
    (hsmall : α * (K * (C₁ + c₁ / 2) ^ 2 + 4 * (A + σ) ^ 2) ≤ c₁ / 2 / max 1 K)
    (hcone : q ≤ fullConeSimilarityRadius α L)
    (herr : pathOuterError α K (c₁ / 2 / max 1 K) (C₁ + c₁ / 2) (A + σ)
      (A₁ + σ * ‖ε⁻¹ • Ω‖) ≤ 1) :
    let Ls := graphJoinFrozenSymbols eG (ε⁻¹ • Ω) δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    ∀ {x : RayT}, x.1 ∈ torusPhaseSet → x.2.1 ∈ closedBall (0 : Space) R →
      interiorSimilarityRadius α L K ≤ ‖x.2.1‖ → x.2.2 ≠ 0 → ∀ (δ' C₀ v : ℝ), |v| ≤ C₀ →
      |fderiv ℝ (graphBandOuterPrimitive f) x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' x v) + v -
          Ls.pathCosine (pathOuterCoordinate f) x| ≤
        (1 + C₀) * pathOuterError α K (c₁ / 2 / max 1 K) (C₁ + c₁ / 2) (A + σ)
          (A₁ + σ * ‖ε⁻¹ • Ω‖) := by
  intro Ls f x hp hx hxa hζ δ' C₀ v hvC
  have hs := h.toGluedSeedScaledCorrectionData hJ hα.le hσs hB hBt htime
  have hm₁ : 1 ≤ max 1 K := le_max_left _ _
  have hm : 0 < c₁ / 2 / max 1 K := div_pos (half_pos hc₁) (one_pos.trans_le hm₁)
  have hC : 0 ≤ C₁ + c₁ / 2 := by positivity
  refine glued_outer_motion_le eG (ε⁻¹ • Ω) δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hRq
    hbase hα hL hαL hαLK hK hm (by positivity) hsmall hcone
    (fun θ' κ hκ y ↦ h.seam_match hGb θ' hκ y) (fun θ κ hκ ang ↦ ?_)
    (fun θ κ hκ ang ↦ h.abs_slow_deriv_le hJ θ hκ ang) herr hp hx hxa hζ δ' v hvC
  obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := hs.outer_budget θ κ hκ ang
  have hκ₁ : 1 ≤ max 1 κ := le_max_left _ _
  refine ⟨g₀, le_trans ?_ g₁, g₂.trans (div_le_self hC hκ₁), g₃, g₄⟩
  exact div_le_div_of_nonneg_left (half_pos hc₁).le (one_pos.trans_le hκ₁)
    (max_le_max le_rfl hκ.2)

end NLW
