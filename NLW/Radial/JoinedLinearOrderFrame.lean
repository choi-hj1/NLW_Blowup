module

public import NLW.Radial.JoinedLinearOrderCalculus
public import NLW.Radial.JoinedLinearOrderCollar

import all NLW.Radial.Asymptotic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frame words on the collar in the outer norms

Proposition 5.8, step 2 of the proof (the two representations on the overlap). Let `9 / 10 < b ≤ 1`.
The square integral over `{κ ≥ b K}` of the words of length at most `N` in the torus derivatives and
the frame of a periodic function on the ball is at most the one over `{κ ≥ K}` plus the square of `ε
^ (-c)` times the norm of order `N` of its outer representation over the outer interval. The
representation may be the one of fields or the one of sources. The parameters satisfy the conditions
`JoinedLinearOrderSmall (N + 1)`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The conditions on the parameters used in the estimates of order `m` with `|Ω₁| + |Ω₂| ≤ Ω₀`. -/
structure JoinedLinearOrderSmall (m : ℕ) (Ω₀ : ℝ) (q : JoinedParams) : Prop where
  range : JoinedLinearOrderRange q
  good : ∀ x ∈ q.clampInterval, JoinedLinearOrderGood m q x
  two_le_xiCut : 2 ≤ q.xiCut
  omega : |q.Ω.1| + |q.Ω.2| ≤ Ω₀
  omega_le : Ω₀ ≤ q.ε⁻¹

/-- The conditions hold for all small `ε`, every odd exponent rounding the exponent parameter and
all parameters with `|Ω₁| + |Ω₂| ≤ Ω₀`. -/
theorem eventually_joinedLinearOrderSmall (m : ℕ) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        JoinedLinearOrderSmall m Ω₀ q := by
  filter_upwards [eventually_joinedLinearOrderRange hℓ, eventually_joinedLinearOrderGood m hℓ,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (gt_mem_nhds (Real.exp_pos (-4))),
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop Ω₀] with ε hrange hgood hK hΩε
  rintro pexp hodd hp q rfl rfl hα hΩ
  refine ⟨hrange pexp hodd hp q rfl rfl hα, hgood pexp hodd hp q rfl rfl hα, ?_, hΩ, hΩε⟩
  have hα₀ := q.alpha_pos
  have h₁ : 0 < q.α * q.L * q.K := mul_pos (mul_pos hα₀ q.L_pos) q.K_pos
  have h₂ : q.α * q.L * q.K ≤ Real.exp (-4) := by
    rw [mul_assoc]
    have h₃ : q.L * q.K < Real.exp (-4) := hK
    exact (mul_le_of_le_one_left (mul_pos q.L_pos q.K_pos).le
      (by linarith only [q.alpha_lt])).trans h₃.le
  have h₃ : 4 ≤ Real.log (1 / (q.α * q.L * q.K)) := by
    rw [one_div, Real.log_inv, le_neg, ← Real.log_exp (-4)]
    exact Real.log_le_log h₁ h₂
  change 2 ≤ Real.log (1 / (q.α * q.L * q.K)) / 2
  linarith only [h₃]

section Norm

variable {μ : Measure Outer} (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 μ)

private theorem continuous_jet (S : ℝ) (N : ℕ) (G : Smooth) :
    Continuous fun z => smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) N G := by
  induction N generalizing G with
  | zero => exact (joinedSmoothAlgebra_contDiff G).continuous.abs
  | succ N ih =>
    exact (joinedSmoothAlgebra_contDiff G).continuous.abs.add
      (continuous_finsetSum _ fun j _ => ih _)

/-- Minkowski's inequality for the derivatives at the points of the outer interval. -/
theorem lintegral_orderJet_sq_le (S : ℝ) (N : ℕ) (G : Smooth) :
    ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) N G ^ 2) ∂μ ≤
      ENNReal.ofReal (smallJet (joinedWeightedSeminorm hμ) (joinedLinearOrderLetter S) N G ^ 2) := by
  have hbase (G : Smooth) : eLpNorm (fun z => |(G : Outer → ℝ) z|) 2 μ =
      ENNReal.ofReal (joinedWeightedSeminorm hμ G) := by
    rw [joinedWeightedSeminorm_apply, Lp.norm_toLp, ENNReal.ofReal_toReal (hμ G).eLpNorm_ne_top]
    exact eLpNorm_norm (G : Outer → ℝ) (joinedSmoothAlgebra_contDiff G).continuous.aestronglyMeasurable
  have key (N : ℕ) (G : Smooth) :
      eLpNorm (fun z => smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) N G) 2 μ ≤
        ENNReal.ofReal (smallJet (joinedWeightedSeminorm hμ) (joinedLinearOrderLetter S) N G) := by
    induction N generalizing G with
    | zero => exact (hbase G).le
    | succ N ih =>
      calc
        _ ≤ eLpNorm (fun z => |(G : Outer → ℝ) z|) 2 μ + eLpNorm (∑ j, fun z =>
            smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) N
              (joinedLinearOrderLetter S j G)) 2 μ := by
          have h := eLpNorm_add_le (p := 2) (μ := μ) one_le_two (f := fun z => |(G : Outer → ℝ) z|)
            (g := ∑ j, fun z => smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) N
              (joinedLinearOrderLetter S j G))
          refine le_trans (le_of_eq (congrArg (fun φ => eLpNorm φ 2 μ) (funext fun z => ?_))) h
          rw [Pi.add_apply, Finset.sum_apply]
          rfl
        _ ≤ ENNReal.ofReal (joinedWeightedSeminorm hμ G) + ∑ j, ENNReal.ofReal (smallJet
            (joinedWeightedSeminorm hμ) (joinedLinearOrderLetter S) N (joinedLinearOrderLetter S j G)) :=
          add_le_add (hbase G).le ((eLpNorm_sum_le one_le_two).trans
            (Finset.sum_le_sum fun j _ => ih _))
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => smallJet_nonneg _ _ _ _,
            ← ENNReal.ofReal_add (apply_nonneg _ _) (Finset.sum_nonneg fun j _ =>
              smallJet_nonneg _ _ _ _)]
          rfl
  have h := pow_le_pow_left (key N G) 2
  rw [← ENNReal.ofReal_pow (smallJet_nonneg _ _ _ _)] at h
  refine le_trans (le_of_eq ?_) h
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero
    (continuous_jet S N G).aestronglyMeasurable
  have h₂ : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h₂] at h₁
  simp only [ENNReal.rpow_natCast] at h₁
  refine Eq.trans (lintegral_congr fun z => ?_) h₁.symm
  rw [ENNReal.ofReal_pow (smallJet_nonneg _ _ _ _), Real.eNorm_of_nonneg (smallJet_nonneg _ _ _ _)]

end Norm

section Words

private theorem affine_mem {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (v : Cell)
    {T : Cell →L[ℝ] Cell} (hT : ∀ k, T (joinedLinearTorusUnit k) = 0) :
    joinedAffineDerivation v T u ∈ joinedLinearBallPeriodic := fun k y => by
  have h : (fun y => (u : Cell → ℝ) (y + joinedLinearTorusUnit k)) = (u : Cell → ℝ) := funext (hu k)
  have h₁ : fderiv ℝ (u : Cell → ℝ) (y + joinedLinearTorusUnit k) = fderiv ℝ (u : Cell → ℝ) y := by
    rw [← fderiv_comp_add_right, h]
  change fderiv ℝ (u : Cell → ℝ) (y + joinedLinearTorusUnit k) (v + T (y + joinedLinearTorusUnit k)) = _
  rw [h₁, map_add T, hT, add_zero]
  rfl

/-- The torus derivatives and the frame preserve the functions of period one. -/
theorem joinedLinearBallLetter_mem_periodic (j : Letters) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) : joinedLinearBallLetter j u ∈ joinedLinearBallPeriodic := by
  rcases j with k | i
  · exact affine_mem hu _ fun _ => rfl
  · refine add_mem (affine_mem hu _ fun _ => rfl) (mul_mem (fun k y => ?_) (affine_mem hu _ fun _ => rfl))
    change (y.2 + 0) i / (1 + joinedHyperboloidTime (y.2 + 0)) = _
    rw [add_zero]
    rfl

theorem ballFieldWord_mem_periodic (b : List Letters) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) :
    ballFieldWord joinedLinearBallLetter b u ∈ joinedLinearBallPeriodic := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact joinedLinearBallLetter_mem_periodic j ih

end Words

variable {q : JoinedParams} {b : ℝ}

/-- The square integral of a periodic function on `{κ ≥ b K}`, from a pointwise bound of its values
at the points of the outer interval by a function `φ` with a given weighted norm there. -/
theorem ballJetIntegral_collar_le (hb : 4 / 5 < b) (hb₁ : b ≤ 1) (hq : JoinedLinearOrderRange q)
    (h₂ : 2 ≤ q.xiCut) (i : Option UnitSphere) {v : Ball} (hv : v ∈ joinedLinearBallPeriodic)
    {φ : Outer → ℝ} (hφ : Continuous φ) {X : ℝ}
    (hX : ∫⁻ z, ENNReal.ofReal (φ z ^ 2) ∂q.outerMeasure i ≤ ENNReal.ofReal (X ^ 2)) {B : ℝ}
    (h : ∀ z : Outer, z.1 ∈ Icc (q.orderPoint b) q.right →
      ‖z.2.2‖ = 1 → |(v : Cell → ℝ) (q.outerPoint z)| ≤ B * φ z) :
    ballJetIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi b) 0 v ≤
      ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0 v +
        ENNReal.ofReal ((B * X) ^ 2) := by
  have hvc := (joinedSmoothAlgebra_contDiff v).continuous
  have hjet (θ : ℝ × ℝ) (x : Space) : ballJetSq 0 (ballSlice v θ) x = ‖(v : Cell → ℝ) (θ, x)‖ₑ ^ 2 := by
    rw [ballJetSq, Finset.sum_range_one, ballIntrinsicJet, ← ofReal_norm,
      norm_iteratedFDeriv_zero_ballBoost, ← Real.norm_eq_abs, ofReal_norm]
    rfl
  have hw : Measurable fun Y => ENNReal.ofReal (q.ballWeight i Y) :=
    (q.measurable_ballWeight i).ennreal_ofReal
  have hH : Measurable fun y : Cell => ‖(v : Cell → ℝ) y‖ₑ ^ 2 := hvc.measurable.eNorm.pow_const 2
  have hm : Measurable fun p : Cell => ENNReal.ofReal (q.ballWeight i p.2) *
      ‖(v : Cell → ℝ) p‖ₑ ^ 2 := (hw.comp measurable_snd).mul hH
  unfold ballJetIntegral
  simp only [hjet]
  -- the ball splits into the ball of the norms and the collar
  have hsplit (θ : ℝ × ℝ) : ∫⁻ x in hyperbolicChartClosedBall 0 (q.orderXi b),
      ENNReal.ofReal (q.ballWeight i x) * ‖(v : Cell → ℝ) (θ, x)‖ₑ ^ 2 ∂hyperbolicChartVolume ≤
      ∫⁻ x in hyperbolicChartClosedBall 0 q.xiCut, ENNReal.ofReal (q.ballWeight i x) *
          ‖(v : Cell → ℝ) (θ, x)‖ₑ ^ 2 ∂hyperbolicChartVolume +
        ∫⁻ x in q.orderCollar b, ENNReal.ofReal (q.ballWeight i x) *
          ‖(v : Cell → ℝ) (θ, x)‖ₑ ^ 2 ∂hyperbolicChartVolume := by
    refine (lintegral_mono_set fun x hx => ?_).trans (lintegral_union_le _ _ _)
    by_cases h : x ∈ hyperbolicChartClosedBall 0 q.xiCut
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  refine (lintegral_mono hsplit).trans ?_
  have hmeas : Measurable fun θ : ℝ × ℝ => ∫⁻ x in hyperbolicChartClosedBall 0 q.xiCut,
      ENNReal.ofReal (q.ballWeight i x) * ‖(v : Cell → ℝ) (θ, x)‖ₑ ^ 2 ∂hyperbolicChartVolume :=
    hm.lintegral_prod_right'
  rw [lintegral_add_left hmeas]
  refine add_le_add le_rfl ?_
  refine (JoinedParams.lintegral_orderCollar_le hb hb₁ hq h₂ i hH fun k y => by rw [hv k y]).trans ?_
  have hae : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
  have hsub : Icc (q.orderPoint b) q.right ⊆ Icc q.left q.right := by
    refine Icc_subset_Icc_left (div_le_div_of_nonneg_right ?_ q.eps_pos.le)
    have hK := hq.four_le_K
    nlinarith only [hb, hK]
  have hwo : Measurable fun z : Outer => q.outerWeight i z.2 :=
    ((q.continuous_outerWeight i).comp continuous_snd).measurable
  have hjm : Measurable fun z => ENNReal.ofReal (φ z ^ 2) :=
    (hφ.pow 2).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ z in Icc (q.orderPoint b) q.right ×ˢ Set.univ, ENNReal.ofReal (B ^ 2) *
        (ENNReal.ofReal (q.outerWeight i z.2) * ENNReal.ofReal (φ z ^ 2))
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ), ae_restrict_of_ae hae]
        with z hz hz'
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow
        (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (h z hz.1 (mem_sphere_zero_iff_norm.1 hz'.2)) 2)
    _ ≤ ENNReal.ofReal (B ^ 2) * ∫⁻ z, ENNReal.ofReal (φ z ^ 2) ∂q.outerMeasure i := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ?_ _
      rw [JoinedParams.outerMeasure, joinedOuterMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hwo.ennreal_ofReal hjm]
      exact lintegral_mono_set (prod_mono hsub subset_rfl)
    _ ≤ _ := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg B)]
      exact mul_le_mul_right hX _

/-- The words of length at most `N` on `{κ ≥ b K}` from the pointwise bounds. -/
private theorem frame_integral_le (hb : 4 / 5 < b) (hb₁ : b ≤ 1) (hq : JoinedLinearOrderRange q)
    (h₂ : 2 ≤ q.xiCut) (i : Option UnitSphere) {N c : ℕ} {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) {G : Smooth}
    (h : ∀ z : Outer, z.1 ∈ Icc (q.orderPoint b) q.right → ‖z.2.2‖ = 1 →
      ∀ b : List Letters, b.length ≤ N →
        |(ballFieldWord joinedLinearBallLetter b u : Cell → ℝ) (q.outerPoint z)| ≤
          q.ε⁻¹ ^ c * q.orderJet z N G) :
    ballFrameIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi b) ballCoordinate N u ≤
      ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate N u +
        ENNReal.ofReal ((q.ε⁻¹ ^ (c + 3 * N) *
          smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) N G) ^ 2) := by
  have ht := hq.four_le_inv
  have ht₁ := hq.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  set J := smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) N G
  set X := ENNReal.ofReal ((q.ε⁻¹ ^ c * J) ^ 2)
  have h₁ : ∀ k ∈ range (N + 1),
      ballWordSum joinedLinearBallLetter (ballJetIntegral ballTorusMeasure (q.ballWeight i)
        (q.orderXi b) 0) k u ≤ ballWordSum joinedLinearBallLetter (ballJetIntegral ballTorusMeasure
          (q.ballWeight i) q.xiCut 0) k u + (5 : ℝ≥0∞) ^ N * X := by
    intro k hk
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine (Finset.sum_le_sum fun w _ => ballJetIntegral_collar_le hb hb₁ hq h₂ i
      (ballFieldWord_mem_periodic (List.ofFn w) hu) (continuous_jet q.S N G)
      (lintegral_orderJet_sq_le (q.outerMeasure_memLp i) q.S N G) fun z hz hy =>
        h z hz hy (List.ofFn w) (by rwa [List.length_ofFn])).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have h₃ : Fintype.card Letters = 5 := by simp
    rw [h₃]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hk
  rw [ballFrameIntegral, ballFrameIntegral, ballFrameLetter_ballCoordinate]
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have h₄ : ((N + 1 : ℕ) : ℝ≥0∞) * 5 ^ N = ENNReal.ofReal ((N + 1 : ℝ) * 5 ^ N) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [h₄, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₅ : (N + 1 : ℝ) * 5 ^ N ≤ (q.ε⁻¹ ^ (3 * N)) ^ 2 := by
    have h₆ : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    calc
      _ ≤ (2 : ℝ) ^ N * 5 ^ N := mul_le_mul_of_nonneg_right h₆ (by positivity)
      _ = 10 ^ N := by rw [← mul_pow]; norm_num
      _ ≤ (q.ε⁻¹ ^ 6) ^ N := by
        refine pow_le_pow_left₀ (by norm_num) ?_ N
        exact (by norm_num : (10 : ℝ) ≤ 4 ^ 6).trans (pow_le_pow_left₀ (by norm_num) ht 6)
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf
  calc
    _ ≤ (q.ε⁻¹ ^ (3 * N)) ^ 2 * (q.ε⁻¹ ^ c * J) ^ 2 := mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)
    _ = _ := by rw [pow_add]; ring

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). For every `N`
there is an exponent `c` such that, for all parameters with the conditions of order `N + 1` and `9 /
10 < b ≤ 1`, the square integral on `{κ ≥ b K}` of the words of length at most `N` in the torus
derivatives and the frame of a periodic field `f` on the ball is at most the one on `{κ ≥ K}` plus
the square of `ε ^ (-c)` times the norm of order `N` of `F`, if `F` is the outer representation of
`f` for `0.9 K < κ < 1.5 K`. -/
theorem exists_frame_collar_field (N : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ},
    JoinedLinearOrderSmall (N + 1) Ω₀ q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 →
      ∀ (i : Option UnitSphere) {f : Ball} {F : Smooth}, f ∈ joinedLinearBallPeriodic →
        (∀ z : Outer, z.1 ∈ q.overlap → ‖z.2.2‖ = 1 →
          (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi b) ballCoordinate N f ≤
          ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate N f +
            ENNReal.ofReal ((q.ε⁻¹ ^ c *
              smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) N F) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_word_le_transition N
  refine ⟨c + 3 * N, fun {q Ω₀} hq {b} hb hb₁ i {f F} hf hF => ?_⟩
  refine frame_integral_le (by linarith only [hb]) hb₁ hq.range hq.two_le_xiCut i hf
    fun z hz hy w hw => ?_
  have hmem := JoinedParams.Icc_orderPoint_subset (by linarith only [hb]) hz
  have hz' : z.1 ∈ q.overlap := by
    have h₁ := (div_le_iff₀ q.eps_pos).1 hz.1
    have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
    rw [q.mem_overlap]
    constructor <;> nlinarith only [h₁, h₂, q.K_pos, hb]
  have hxi : q.xiCut ≤ q.xi z.1 := by
    refine JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) ?_
    rw [JoinedParams.kappa_eq_of_mem hmem]
    have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
    linarith only [h₂, mul_comm z.1 q.ε]
  have h₁ : q.orderJet z N (q.transition f) = q.orderJet z N F :=
    joinedLinearOrder_jet_congr isOpen_Ioo ⟨hz', hy⟩ N fun w hw => (hF w hw.1 hw.2).symm
  rw [← h₁]
  exact hc q z (hq.good _ hmem) (hq.omega.trans hq.omega_le) hy hxi f w hw

/-- The same comparison for sources: `H` agrees with the outer representation of `h` as a source on
the unit sphere, for `0.9 K < κ < 1.5 K`. -/
theorem exists_frame_collar_source (N : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ},
    JoinedLinearOrderSmall (N + 1) Ω₀ q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 →
      ∀ (i : Option UnitSphere) {h : Ball} {H : Smooth}, h ∈ joinedLinearBallPeriodic →
        (∀ z : Outer, z.1 ∈ q.overlap → ‖z.2.2‖ = 1 →
          (H : Outer → ℝ) z = (q.sourceTransition h : Outer → ℝ) z) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi b) ballCoordinate N h ≤
          ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate N h +
            ENNReal.ofReal ((q.ε⁻¹ ^ c *
              smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) N H) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_word_le_sourceTransition N
  refine ⟨c + 3 * N, fun {q Ω₀} hq {b} hb hb₁ i {h H} hh hH => ?_⟩
  refine frame_integral_le (by linarith only [hb]) hb₁ hq.range hq.two_le_xiCut i hh
    fun z hz hy w hw => ?_
  have hmem := JoinedParams.Icc_orderPoint_subset (by linarith only [hb]) hz
  have hz' : z.1 ∈ q.overlap := by
    have h₁ := (div_le_iff₀ q.eps_pos).1 hz.1
    have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
    rw [q.mem_overlap]
    constructor <;> nlinarith only [h₁, h₂, q.K_pos, hb]
  have hxi : q.xiCut ≤ q.xi z.1 := by
    refine JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) ?_
    rw [JoinedParams.kappa_eq_of_mem hmem]
    have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
    linarith only [h₂, mul_comm z.1 q.ε]
  exact hc q isOpen_Ioo q.overlap_subset_clampInterval z ⟨hz', hy⟩ (hq.good _ hmem)
    (hq.omega.trans hq.omega_le) hxi h H (fun w hw => hH w hw.1 hw.2) w hw

end NLW
