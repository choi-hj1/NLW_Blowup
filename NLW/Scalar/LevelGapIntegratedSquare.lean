module

public import NLW.Scalar.LevelGapActualAnnulus

import NLW.Scalar.LevelGapSquareIdentification
import all NLW.Scalar.LevelGapPhysicalEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated square estimates at a level gap

Scalar weight bounds and estimates for spatial localization in the physical
Hill evolution with the adjoint source.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NLW

/-- The differentiated squared ramp is bounded by the exponential scale
weight, including at a zero of the ramp. -/
theorem abs_level_gap_weight_derivative_le {r r' F F' H δ M L : ℝ}
    (hH : 0 ≤ H) (hr : |r| ≤ 1) (hr' : |r'| ≤ M) (hF' : |F'| ≤ L) :
    |(2 * r * r' - r ^ 2 * (2 * F' + δ / 2)) *
      (Real.exp (-2 * F) * H ^ (1 / 2 : ℝ))| ≤
      (2 * M + 2 * L + |δ| / 2) * (Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) := by
  have hscale := mul_nonneg (Real.exp_pos (-2 * F)).le (Real.rpow_nonneg hH (1 / 2))
  have hr₂ : r ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hfirst : |2 * r * r'| ≤ 2 * M := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * 1) * |r'| := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hr' (by norm_num)
  have hsecond : |2 * F' + δ / 2| ≤ 2 * L + |δ| / 2 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hF' (show (0 : ℝ) ≤ 2 by norm_num)) _
  rw [abs_mul, abs_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_right _ hscale
  have htriangle := abs_add_le (2 * r * r') (-(r ^ 2 * (2 * F' + δ / 2)))
  rw [← sub_eq_add_neg, abs_neg] at htriangle
  refine htriangle.trans ?_
  rw [abs_mul (r ^ 2), abs_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ 2 * M + (1 : ℝ) * |2 * F' + δ / 2| :=
      add_le_add hfirst (mul_le_mul_of_nonneg_right hr₂ (abs_nonneg _))
    _ ≤ _ := by rw [one_mul, add_assoc]; exact add_le_add_right hsecond _

local notation "norm₂" => (fun f : Space → ℂ ↦ lpNorm f 2 volume)

/-- The weighted exterior input contribution is quadratic in the original
displacement, ordinary velocity, and source norms. Squaring permits a loss
of two reciprocal powers in each factor and still leaves two scale powers. -/
theorem annularTransitionExterior_reweight_square {S₀ : Set Space} (hS : IsCompact S₀)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n d : ℕ} (hd : n + 10 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ},
      levels.card = n → 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ j ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w dw U : Space → ℂ}, Measurable w → Measurable dw → Measurable U →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      let E := annularTransitionExterior H K₀ C₀ q
      (Real.exp (-F) * (H ^ 2)⁻¹ * (norm₂ (E w) + norm₂ (E dw) + norm₂ (E U))) ^ 2 ≤
        8 * (D * B) ^ 2 * (H ^ 2 *
          (annularTailX levels K Δ F₀ C H w dw ^ 2 + annularTailY levels K Δ F₀ C H U ^ 2)) := by
  obtain ⟨D, hD, hExterior⟩ := annularTransitionExterior_reweight hS hK₀ hC₀ hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F C levels K Δ hcard hH hsmall hB hF hΔ q hq hqd hqs hder
    w dw U hw hdw hU hw₂ hdw₂ hU₂ E
  obtain ⟨_, _, _, hnorm⟩ :=
    hExterior hcard hH hsmall hB hF hΔ hq hqd hqs hder hw hdw hU hw₂ hdw₂ hU₂
  let X := annularTailX levels K Δ F₀ C H w dw
  let Y := annularTailY levels K Δ F₀ C H U
  let N := norm₂ (E w) + norm₂ (E dw) + norm₂ (E U)
  change Real.exp (-F) * N ≤ 2 * D * B * H ^ 3 * (X + Y) at hnorm
  change (Real.exp (-F) * (H ^ 2)⁻¹ * N) ^ 2 ≤ 8 * (D * B) ^ 2 * (H ^ 2 * (X ^ 2 + Y ^ 2))
  have hfirst : Real.exp (-F) * (H ^ 2)⁻¹ * N ≤ 2 * D * B * H * (X + Y) := by
    calc
      _ = (H ^ 2)⁻¹ * (Real.exp (-F) * N) := by ring
      _ ≤ (H ^ 2)⁻¹ * (2 * D * B * H ^ 3 * (X + Y)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by field_simp [hH.ne']
  have hN : 0 ≤ N := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  calc
    _ ≤ (2 * D * B * H * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfirst 2
    _ = (4 * (D * B) ^ 2 * H ^ 2) * (X + Y) ^ 2 := by ring
    _ ≤ (4 * (D * B) ^ 2 * H ^ 2) * (2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)]) (by positivity)
    _ = _ := by ring

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- The strong derivative of the actual Hill pair separates the ordinary
spatial drift from the lower-order terms and the physical adjoint source. -/
theorem hasDerivAt_physical_gap_separated_drift
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (v z₂ : S) (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (hz₂ : ∀ y, z₂ y = p₂ (a, y)) :
    let H := sourceScheduleScale h δ a
    let Z : ℝ → GapL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let A := annularPhysicalHillAction H (V₀ a) g₀ g₁ (((H⁻¹ : ℝ) : ℂ) • v, z₂)
    let A₂ : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart A.1).toLp 2,
      (annularRealSchwartzPart A.2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : ScalarCoordinates 3 ↦
      (sourceScheduleScale h δ x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let D (y : Space) : ℝ × ℝ :=
      (annularPhysicalDrift B' Z₁ (scalarSliceMap a y),
        annularPhysicalDrift B' Z₂ (scalarSliceMap a y))
    let R (y : Space) : ℝ × ℝ :=
      let x := scalarSliceMap a y
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (a, y))
    ∀ (d : L² × L²), (d.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).1 : ℂ)) →
      (d.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).2 : ℂ)) →
      ∃ u : L² × L², (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).1 : ℂ)) ∧
        (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).2 : ℂ)) ∧
        HasDerivAt Z (H⁻¹ • A₂ + WithLp.toLp 2 u - WithLp.toLp 2 d) a := by
  intro H Z A A₂ B' Z₁ Z₂ D R d hd₁ hd₂
  obtain ⟨e, he₁, he₂, hZ⟩ := hasDerivAt_compressed_physical_gap
    (V := V) (b := b) (δ := δ) hh hB hg hw V₀ a (ContinuousLinearMap.id ℝ GapL²)
    g₀ g₁ v z₂ hsym hg₁ hv p₁ p₂ hp₁ hp₂ hz₂
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)))
  have hZ' : HasDerivAt Z (H⁻¹ • A₂ + WithLp.toLp 2 e) a := by
    simpa only [ContinuousLinearMap.id_apply, one_smul, deriv_const, zero_smul, add_zero] using hZ
  refine ⟨e + d, ?_, ?_, ?_⟩
  · filter_upwards [he₁, hd₁, Lp.coeFn_add e.1 d.1] with y he hd hadd
    change e.1 y = (↑((R y - D y).1) : ℂ) at he
    change (e.1 + d.1 : L²) y = _
    rw [hadd, Pi.add_apply, he, hd, Prod.fst_sub, Complex.ofReal_sub, sub_add_cancel]
  · filter_upwards [he₂, hd₂, Lp.coeFn_add e.2 d.2] with y he hd hadd
    change e.2 y = (↑((R y - D y).2) : ℂ) at he
    change (e.2 + d.2 : L²) y = _
    rw [hadd, Pi.add_apply, he, hd, Prod.snd_sub, Complex.ofReal_sub, sub_add_cancel]
  rw [WithLp.toLp_add, ← add_assoc, add_sub_cancel_right]
  exact hZ'

/-- The normalized drift and a scalar metric entry have the same
common-midpoint product in either order. The physical commutator therefore
retains a bounded shift envelope after division by the semiclassical scale. -/
theorem norm_level_gap_divided_drift_commutator_le
    {H K C Q F : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hCK : 0 ≤ C * K) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    {d q : Space → Space → ℂ} (p : Space × Space) (y : Space)
    (hd : ∀ x, ‖d p.1 x‖ ≤ Q * (1 + H * ‖x‖) ^ 2)
    (hq : ∀ x, ‖q p.2 x‖ ≤ F * (1 + H * ‖x‖) ^ 2)
    (hdLip : ∀ x y, ‖d p.1 x - d p.1 y‖ ≤ H * Q * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hqLip : ∀ x y, ‖q p.2 x - q p.2 y‖ ≤ H * F * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hsupp : ∀ x, q p.2 x ≠ 0 → x ∈ annularBand H K C) :
    ‖((H : ℂ)⁻¹) * weylPairCommutatorAmplitude d q p y‖ ≤
      2 * (Q * F * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) := by
  let M := Q * F * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
  have h₁ : ‖weylComposeAmplitude d q p.1 p.2 y - d p.1 y * q p.2 y‖ ≤ H * M :=
    norm_level_gap_product_defect_le hH hH₁ hCK hQ hF p y hd hq hdLip hqLip (.inr hsupp)
  have h₂ : ‖weylComposeAmplitude q d p.2 p.1 y - q p.2 y * d p.1 y‖ ≤ H * M := by
    have he := norm_level_gap_product_defect_le hH hH₁ hCK hF hQ p.swap y
      hq hd hqLip hdLip (.inl hsupp)
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm ‖p.2‖ ‖p.1‖, mul_comm F Q, M] using he
  have hcancel : weylPairCommutatorAmplitude d q p y =
      (weylComposeAmplitude d q p.1 p.2 y - d p.1 y * q p.2 y) -
        (weylComposeAmplitude q d p.2 p.1 y - q p.2 y * d p.1 y) := by
    simp only [weylPairCommutatorAmplitude]
    ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, hcancel]
  calc
    _ ≤ H⁻¹ * (H * M + H * M) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
    _ = _ := by change _ = 2 * M; field_simp [hH.ne']; ring

/-- Every scalar entry of the four differentiated Weyl products has a
quadratic estimate after division by the scale. The moment order remains
available for stage-dependent reweighting. -/
theorem level_gap_divided_product_quadratic_bound {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} {Q F : Space → ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    (hQM : Measurable Q) (hFM : Measurable F) (hQ : ∀ z, 0 ≤ Q z) (hF : ∀ z, 0 ≤ F z)
    {q f : Space → Space → ℂ}
    (hqM : Measurable (Function.uncurry q)) (hfM : Measurable (Function.uncurry f))
    (hq : ∀ z x, ‖q z x‖ ≤ Q z * (1 + H * ‖x‖) ^ 2)
    (hf : ∀ z x, ‖f z x‖ ≤ F z * (1 + H * ‖x‖) ^ 2)
    (hqLip : ∀ z x y, ‖q z x - q z y‖ ≤ H * Q z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hfLip : ∀ z x y, ‖f z x - f z y‖ ≤ H * F z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hsupp : (∀ z x, q z x ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, f z x ≠ 0 → x ∈ annularBand H K C))
    (h₀ : Integrable (fun p : Space × Space ↦ Q p.1 * F p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)
      (μ.prod ν))
    (n : ℕ) (hn : Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n * (Q p.1 * F p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (μ.prod ν)) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let B := fun p : Space × Space ↦
      Q p.1 * F p.2 * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
    let a := fun p : Space × Space ↦ fun y ↦
      weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y
    ∃ R E : L² →L[ℂ] L²,
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      ∀ u v : L², H⁻¹ * ‖inner ℂ v (R u + E u)‖ ≤
        (∫ p, B p ∂(μ.prod ν)) * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
        ((K / (2 * C))⁻¹ ^ n * ∫ p, (‖p.1‖ + ‖p.2‖) ^ n * B p ∂(μ.prod ν)) *
          H ^ n * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 := by
  intro P B a
  obtain ⟨R, E, hRE, _, hbound⟩ :=
    level_gap_product_quadratic_bound hH hH₁ hK hC hQM hFM hQ hF hqM hfM
      hq hf hqLip hfLip hsupp h₀ n hn
  refine ⟨R, E, hRE, fun u v ↦ ?_⟩
  calc
    _ ≤ H⁻¹ * ((∫ p, B p ∂(μ.prod ν)) * H * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
        ((K / (2 * C))⁻¹ ^ n * ∫ p, (‖p.1‖ + ‖p.2‖) ^ n * B p ∂(μ.prod ν)) *
          H ^ (n + 1) * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (hbound u v) (inv_nonneg.mpr hH.le)
    _ = _ := by rw [pow_succ]; field_simp [hH.ne']; ring

/-- A compactly supported time curve has zero endpoints on an interval
whose interior contains its support. -/
theorem exists_level_gap_time_endpoints {E : Type*} [Zero E] {z : ℝ → E}
    (hz : HasCompactSupport z) :
    ∃ a b : ℝ, a < b ∧ tsupport z ⊆ Ioo a b ∧ z a = 0 ∧ z b = 0 := by
  obtain ⟨l, hl⟩ := hz.bddBelow
  obtain ⟨u, hu⟩ := hz.bddAbove
  let a := min l u - 1
  let b := max l u + 1
  have hab : a < b := by
    dsimp only [a, b]
    linarith only [(min_le_left l u).trans (le_max_left l u)]
  have hs : tsupport z ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_lt_of_le (show a < l from sub_lt_self _ zero_lt_one |>.trans_le (min_le_left _ _))
      (hl ht), lt_of_le_of_lt (hu ht)
      (show u < b from (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one))⟩
  refine ⟨a, b, hab, hs, ?_, ?_⟩
  · by_contra ha
    exact (lt_irrefl a) (hs (subset_tsupport z ha)).1
  · by_contra hb
    exact (lt_irrefl b) (hs (subset_tsupport z hb)).2

section Integrated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Op" => E →L[ℝ] E
local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- On a compact-time interval the exact differentiated pairing bounds
both neighboring weighted cutoff squares by the signed error integral
at the smaller exponent. -/
theorem integral_level_gap_neighboring_squares_le
    {a b δ : ℝ} {r F G H r' F' : ℝ → ℝ}
    {z Az AstarQz Bz BQz u pAQ pQA pCC pRR : ℝ → E}
    {Q Q' Qfast Qslow C R : ℝ → Op}
    (hab : a ≤ b) (ha : z a = 0) (hb : z b = 0)
    (hFG : ∀ t ∈ Icc a b, F t ≤ G t)
    (hH : ∀ t ∈ uIcc a b, 0 < H t)
    (hHd : ∀ t ∈ uIcc a b, HasDerivAt H (-δ * H t) t)
    (hr : ∀ t ∈ uIcc a b, HasDerivAt r (r' t) t)
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (F' t) t)
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q (Q' t) t)
    (hQ' : ∀ t ∈ uIcc a b, Q' t (z t) = (H t)⁻¹ • Qfast t (z t) + Qslow t (z t))
    (hA : ∀ t ∈ uIcc a b, ⟪Az t, Q t (z t)⟫ = ⟪z t, AstarQz t⟫)
    (hB : ∀ t ∈ uIcc a b, ⟪Bz t, Q t (z t)⟫ = -⟪z t, BQz t⟫)
    (hp : ∀ t ∈ uIcc a b,
      ⟪z t, Qfast t (z t) + pAQ t + pQA t⟫ = ⟪z t, pCC t + pRR t⟫) :
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * r' t - r t ^ 2 * (2 * F' t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let square (J : ℝ → ℝ) (t : ℝ) :=
      (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2
    let errors (t : ℝ) :=
      (W t * (H t)⁻¹) * (⟪z t, AstarQz t - pAQ t⟫ + ⟪z t, Q t (Az t) - pQA t⟫ -
        ⟪z t, (C t).adjoint (C t (z t)) - pCC t⟫ -
        ⟪z t, (R t).adjoint (R t (z t)) - pRR t⟫) +
      W t * (⟪z t, BQz t - Q t (Bz t)⟫ + ⟪z t, Qslow t (z t)⟫ +
        ⟪u t, Q t (z t)⟫ + ⟪z t, Q t (u t)⟫) + W' t * ⟪z t, Q t (z t)⟫
    IntervalIntegrable (fun t ↦ square F t * (‖C t (z t)‖ ^ 2 + ‖R t (z t)‖ ^ 2)) volume a b →
    IntervalIntegrable (fun t ↦ square F t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable (fun t ↦ square G t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable errors volume a b →
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, square J t * ‖C t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  intro W W' square errors hboth hleft hright herr
  have heq : (∫ t in a..b, square F t * (‖C t (z t)‖ ^ 2 + ‖R t (z t)‖ ^ 2)) =
      -(∫ t in a..b, errors t) :=
    integral_annular_gap_weighted_squares_eq
      (Or.inr (by rw [ha, inner_zero_left])) (Or.inr (by rw [hb, inner_zero_left]))
      hH hHd hr hF hz hQ hQ' hA hB hp hboth herr
  have hleftBound : (∫ t in a..b, square F t * ‖C t (z t)‖ ^ 2) ≤
      -(∫ t in a..b, errors t) := by
    rw [← heq]
    exact intervalIntegral.integral_mono_on hab hleft hboth (fun t _ ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  intro J hJ
  rcases (show J = F ∨ J = G by simpa only [mem_insert_iff, mem_singleton_iff] using hJ) with hJ | hJ
  · rw [hJ]
    exact hleftBound
  · rw [hJ]
    refine (intervalIntegral.integral_mono_on hab hright hleft fun t ht ↦ ?_).trans hleftBound
    have he := Real.exp_le_exp.mpr (neg_le_neg (hFG t ht))
    have hs : square G t ≤ square F t := by
      dsimp only [square]
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _))
        (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

end Integrated

/-- An annular Weyl action on the three ordinary inputs is controlled by
their enlarged projections and the weighted exterior contribution. The
symbol envelope can include a scaled spatial derivative of the displacement. -/
theorem level_gap_weighted_transition_input_le {S₀ : Set Space} (hS : IsCompact S₀)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n d : ℕ} (hd : n + 10 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ},
      levels.card = n → 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {q : Space → Space → ℂ} {A : Space → ℝ},
      Measurable (Function.uncurry q) →
      (∀ y z, z ∉ annularBand H K₀ C₀ → q y z = 0) →
      (∀ᵐ ζ ∂(volume : Measure Space), ∀ z, ‖windowSpatialFourier q ζ z‖ ≤ A ζ) →
      Integrable A →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ j ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ w dw U : L²,
      let T := Lp.fourierTransformₗᵢ Space ℂ
      let P := enlargedThresholdProjection C₀ H K₀
      let Q := weylFourierOp volume (windowSpatialFourier q)
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • T w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • T dw ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • T U ξ) 2 volume →
      Real.exp (-F) * (norm₂ (Q (T w)) + norm₂ (Q (T dw)) + norm₂ (Q (T U))) ≤
        Real.exp (-F) * ((∫ ζ, A ζ) * (‖P w‖ + ‖P dw‖ + ‖P U‖)) +
        2 * D * B * H ^ 3 *
          (annularTailX levels K Δ F₀ C H (T w) (T dw) + annularTailY levels K Δ F₀ C H (T U)) := by
  obtain ⟨D, hD, hExterior⟩ := annularTransitionExterior_reweight hS hK₀ hC₀ hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F C levels K Δ hcard hH hsmall hB hF hΔ q A hq hband hA hAi
    hqd hqs hder w dw U T P Q hw hdw hU
  let E := annularTransitionExterior H K₀ C₀ q
  obtain ⟨_, _, _, htail⟩ := hExterior hcard hH hsmall hB hF hΔ hq hqd hqs hder
    (Lp.stronglyMeasurable (T w)).measurable (Lp.stronglyMeasurable (T dw)).measurable
    (Lp.stronglyMeasurable (T U)).measurable hw hdw hU
  have hlocal (v : L²) : norm₂ (Q (T v)) ≤ (∫ ζ, A ζ) * ‖P v‖ + norm₂ (E (T v)) := by
    obtain ⟨heq, hmem, hnorm⟩ :=
      annularTransition_projection_and_local_bound hq hband hA hAi v
    calc
      _ = norm₂ (Q (T (P v)) + E (T v)) := by
        change lpNorm (Q (T v)) 2 volume = lpNorm (Q (T (P v)) + E (T v)) 2 volume
        rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae heq]
      _ ≤ norm₂ (Q (T (P v))) + norm₂ (E (T v)) := lpNorm_add_le hmem (by norm_num)
      _ ≤ _ := add_le_add hnorm le_rfl
  calc
    _ ≤ Real.exp (-F) * (((∫ ζ, A ζ) * ‖P w‖ + norm₂ (E (T w))) +
        ((∫ ζ, A ζ) * ‖P dw‖ + norm₂ (E (T dw))) +
        ((∫ ζ, A ζ) * ‖P U‖ + norm₂ (E (T U)))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hlocal w) (hlocal dw)) (hlocal U))
        (Real.exp_pos _).le
    _ = Real.exp (-F) * ((∫ ζ, A ζ) * (‖P w‖ + ‖P dw‖ + ‖P U‖)) +
        Real.exp (-F) * (norm₂ (E (T w)) + norm₂ (E (T dw)) + norm₂ (E (T U))) := by ring
    _ ≤ _ := add_le_add le_rfl htail

/-- Left multiplication of an annular Weyl action by a scalar coefficient
has an annular part and a separated part. The local bound uses the product
of the zeroth shift moments and the separated bound uses a higher absolute
shift moment. -/
theorem level_gap_mul_weyl_shift_bound {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {m : Space → ℂ} {q : Space → Space → ℂ} {A : Space → ℝ}
    (hm : Measurable m) (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hqA : ∀ z y, ‖q z y‖ ≤ A z)
    (hband : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (hmi : Integrable (fun z ↦ ‖m z‖) μ) (hAi : Integrable A ν)
    (n : ℕ)
    (hn : Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n * (‖m p.1‖ * A p.2)) (μ.prod ν)) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let a : Space × Space → Space → ℂ := fun p y ↦ m p.1 * q p.2 (y - (1 / 2 : ℝ) • p.1)
    ∃ R E : L² →L[ℂ] L²,
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      (∀ u v : L², inner ℂ v (R u) = inner ℂ (P v) (R (P u))) ∧
      ‖R‖ ≤ (∫ z, ‖m z‖ ∂μ) * (∫ z, A z ∂ν) ∧
      ‖E‖ ≤ (H / (K / (2 * C))) ^ n *
        ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (‖m p.1‖ * A p.2) ∂(μ.prod ν) := by
  intro P a
  let B : Space × Space → ℝ := fun p ↦ H⁻¹ * (‖m p.1‖ * A p.2)
  have hB : Measurable B :=
    measurable_const.mul ((hm.norm.comp measurable_fst).mul (hA.comp measurable_snd))
  have hBi : Integrable B (μ.prod ν) := (hmi.mul_prod hAi).const_mul _
  have ha : Measurable (Function.uncurry a) := by
    have hargs : Measurable (fun p : (Space × Space) × Space ↦
        (p.1.2, p.2 - (1 / 2 : ℝ) • p.1.1)) := by fun_prop
    exact (hm.comp (measurable_fst.comp measurable_fst)).mul (hq.comp hargs)
  have hbound (p y) : ‖a p y‖ ≤ H * B p := by
    dsimp only [a, B]
    rw [← mul_assoc H, mul_inv_cancel₀ hH.ne', one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hqA _ _) (norm_nonneg _)
  have hsupport (p y) (hne : a p y ≠ 0) :
      y ∈ annularBand H K C ∨ y + (1 / 2 : ℝ) • p.2 ∈ annularBand H K C ∨
        y - (1 / 2 : ℝ) • p.1 ∈ annularBand H K C :=
    .inr (.inr (hband _ _ (show q p.2 (y - (1 / 2 : ℝ) • p.1) ≠ 0 by
      intro hzero
      exact hne (by simp only [a, hzero, mul_zero]))))
  obtain ⟨R, E, hRE, hP, hR, hE⟩ :=
    exists_level_gap_annular_split hH hK hC ha hB hBi hbound hsupport
  refine ⟨R, E, hRE, hP, ?_, ?_⟩
  · refine hR.trans_eq ?_
    simp only [B, integral_const_mul, ← mul_assoc H, mul_inv_cancel₀ hH.ne', one_mul]
    exact integral_prod_mul (fun z ↦ ‖m z‖) A
  · have hBn : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ n * B p)
        (μ.prod ν) := by
      convert hn.const_mul H⁻¹ using 1
      ext p
      dsimp only [B]
      ring
    refine (hE n hBn).trans_eq ?_
    have hfactor (p : Space × Space) :
        (‖p.1‖ + ‖p.2‖) ^ n * B p =
          H⁻¹ * ((‖p.1‖ + ‖p.2‖) ^ n * (‖m p.1‖ * A p.2)) := by
      dsimp only [B]
      ring
    simp_rw [hfactor, integral_const_mul]
    field_simp [hH.ne']

end NLW
