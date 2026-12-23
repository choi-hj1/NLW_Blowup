module

public import NLW.Scalar.LevelGapCommonPlateau
public import NLW.Scalar.LevelGapNeighborSpacetime
public import NLW.Scalar.LevelGapSeparatedProductTails
public import NLW.Scalar.LevelLowerTimeJetEnvelopes

import NLW.Scalar.HighSignedWeakAssembly
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Operator assembly for the physical level gap -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "L²₂" => WithLp 2 (L² × L²)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac 0)

/-- A time-only potential cancels in the commutator with the physical high cutoff. -/
theorem physical_level_gap_sub_time_potential
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V w : ST → ℝ)
    (v₀ : ℝ → ℝ) (b : ℝ) (k : ST × Space → ℝ)
    (hv₀ : ContDiff ℝ ∞ v₀)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hks : ContDiff ℝ ∞ k)
    (hVs : ContDiff ℝ ∞ V) :
    let Q := fun u ↦ u - physicalLevelKernelTest k u
    let P := physicalLevelOperator B g V b
    let P₀ := physicalLevelOperator B g (fun z ↦ V z - v₀ z.1) b
    P (Q w) - Q (P w) = P₀ (Q w) - Q (P₀ w) := by
  intro Q P P₀
  have hQ : ContDiff ℝ ∞ (Q w) :=
    hw.sub (contDiff_physicalLevelKernelTest hks hw hwc)
  have hdiff (u : ST → ℝ) (hu : ContDiff ℝ ∞ u) :
      P u = P₀ u + fun z ↦ v₀ z.1 * u z := by
    funext z
    dsimp only [P, P₀, Pi.add_apply]
    rw [physicalLevelOperator_eq_time_add_spatial_coefficients hB hg hu,
      physicalLevelOperator_eq_time_add_spatial_coefficients hB hg hu]
    simp only [physicalLevelDisplacementCoefficient]
    ring
  have hi {u : ST → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) (z : ST) :
      Integrable (fun x ↦ k (z, x) * u (z.1, x)) := by
    refine ((hks.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hu.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (huc.image continuous_snd)
    intro x hx
    change k (z, x) * u (z.1, x) ≠ 0 at hx
    exact ⟨(z.1, x), subset_tsupport u (right_ne_zero_of_mul hx), rfl⟩
  obtain ⟨hP₀w, hP₀s⟩ := physicalLevelOperator_test hB hg
    (hVs.sub (hv₀.comp contDiff_fst)) b hw
  have hP₀c : HasCompactSupport (P₀ w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hP₀s
  funext z
  have hkernel : physicalLevelKernelTest k (P w) z =
      physicalLevelKernelTest k (P₀ w) z + v₀ z.1 * physicalLevelKernelTest k w z := by
    rw [hdiff w hw]
    simp only [physicalLevelKernelTest, Pi.add_apply]
    have he (x : Space) : k (z, x) * (P₀ w (z.1, x) + v₀ z.1 * w (z.1, x)) =
        k (z, x) * P₀ w (z.1, x) + v₀ z.1 * (k (z, x) * w (z.1, x)) := by ring
    simp_rw [he]
    have hp := hi (u := P₀ w) hP₀w.continuous hP₀c z
    rw [integral_add hp ((hi hw.continuous hwc z).const_mul (v₀ z.1)), integral_const_mul]
  simp only [Pi.sub_apply, Q]
  rw [show P (w - physicalLevelKernelTest k w) = P₀ (w - physicalLevelKernelTest k w) +
      fun y ↦ v₀ y.1 * (w y - physicalLevelKernelTest k w y) from hdiff (Q w) hQ,
    hkernel, congrFun (hdiff w hw) z]
  simp only [Pi.add_apply]
  ring

/-- The signed operator row on the ordered displacement and velocity input. -/
@[expose] def levelGapSignedRow (A₁ A₂ : L² →L[ℂ] L²) : L²₂ →L[ℂ] L² :=
  A₁.comp (WithLp.fstL 2 ℂ L² L²) - A₂.comp (WithLp.sndL 2 ℂ L² L²)

/-- The signed row is controlled by the sum of its two component norms. -/
theorem norm_levelGapSignedRow_le (A₁ A₂ : L² →L[ℂ] L²) :
    ‖levelGapSignedRow A₁ A₂‖ ≤ ‖A₁‖ + ‖A₂‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro u
  have hf : ‖u.fst‖ ≤ ‖u‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs : ‖u.snd‖ ≤ ‖u‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  change ‖A₁ u.fst - A₂ u.snd‖ ≤ _
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (A₁.le_opNorm_of_le hf) (A₂.le_opNorm_of_le hs))


/-- Quantize either principal row using the same right Hill cutoff. The
coordinates of the symbol synthesis are angular, while the cutoff operator
and the exterior annulus both act on cycles frequencies. The flag selects
the displacement row when true and the velocity row when false. -/
theorem exists_level_gap_physical_principal_row_insertion
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ j k, Continuous (g j k))
    (a : ℝ) (y₀ : Space) (F G D : Space × Space → ℂ)
    {c C Cb : ℝ} (hHa : 0 < H a) (hc : 0 < c) (hC : 0 < C)
    (hEll : ∀ y ν : Space,
      c * ‖ν‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ∧
        (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ≤ C * ‖ν‖ ^ 2)
    {W : Space → ℝ} (hWm : Measurable W) (hW : ∀ z, 0 < W z)
    (hWi : Integrable W Σ) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let annulus := enlargedAnnularBand (H a) (K i) Cb
    let χ := levelGapCommonCutoff n w σ i V S H θ g a
    let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
    let vel := fun y ξ ↦ (rs (κ • y) ξ).1
    let disp := fun y ξ ↦ (rs (κ • y) ξ).2
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (W z)
    let amp := fun f z ξ ↦ levelGapShiftAmplitude f (f y₀) z ξ / (W z : ℂ)
    let q := amp χ
    let ν := Measure.dirac (0 : Space)
    let τ := (μ.prod ν).prod μ
    (0 < 2 * Cb * K i - H a) →
    (C * (K i / (2 * Cb)) ^ 2 < lo ^ 2) →
    (hi ^ 2 < c * (2 * Cb * K i - H a) ^ 2) →
    (∀ f ∈ ({χ, vel, disp} : Set (Space → Space → ℂ)), ∀ ξ,
      ContDiff ℝ 8 (fun x ↦ f x ξ - f y₀ ξ) ∧
        HasCompactSupport (fun x ↦ f x ξ - f y₀ ξ)) →
    ∃ ρ > (0 : ℝ), ∀ (isDisplacement : Bool) (M : ℝ) (B L : Space × Space → ℝ),
      let A := fun p η ↦ amp (if isDisplacement then disp else vel) p.1 η
      let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
      let U := fun r : (Space × Space) × Space ↦
        M * (L r.1 * ‖r.2‖ + B r.1 * ‖r.1.1 + r.1.2‖) / 2
      Measurable (Function.uncurry A) → Measurable (Function.uncurry q) →
      Measurable B → Measurable L → Integrable B (μ.prod ν) →
      (∀ p y, ‖A p y‖ ≤ B p) → (∀ z y, ‖q z y‖ ≤ M) →
      (∀ p y y', ‖A p y - A p y'‖ ≤ H a * L p * ‖y - y'‖) →
      (∀ z y y', ‖q z y - q z y'‖ ≤ H a * M * ‖y - y'‖) →
      Integrable U τ →
      ∃ P R E : L² →L[ℂ] L², ‖P‖ ≤ (∫ p, B p ∂(μ.prod ν)) ∧
        ‖R‖ ≤ H a * ∫ r, U r ∂τ ∧
        (∀ m : ℕ, Integrable (fun r ↦ U r * size r ^ m) τ →
          ‖E‖ ≤ H a * ((H a / ρ) ^ m * ∫ r, U r * size r ^ m ∂τ)) ∧
        (∀ (v : SchwartzMap Space ℂ) (u z p : L²),
          u =ᵐ[volume] (v : Space → ℂ) → z =ᵐ[volume] weylFourierOp μ q v →
          p =ᵐ[volume] annulus.indicator (⇑u) →
          weylPairIntegral μ ν A v =ᵐ[volume] (P z - (R p + E u) : L²)) := by
  intro K width lo hi annulus χ rs vel disp μ amp q ν τ hout hlo hhi hdata
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hκ : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨hlo₀, hl, hh, _, _⟩ :=
    levelTransition_bounds (i := i) (K := K) (width := width) (div_pos hn hκ) (div_pos hw hκ)
  have hlg : 0 ≤ lo := (half_pos (div_pos hn hκ)).le.trans hlo₀.le
  have hhg : lo < hi := hl.trans hh
  obtain ⟨ρ, hρ, hbuffer⟩ :=
    exists_levelGapPrincipalRows_pair_buffer hH hg hHa hlg hhg hc hC hEll hout hlo hhi y₀ F G D W
  have hg₀ (y ξ : Space) : 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
    rw [levelScheduleMetric_sq]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hEll y (H a • ξ)).1
  have hsame := levelGapPrincipalRows_pair_symbol_insertion n w σ i hn hw V S θ hH hg
    a y₀ F G D hg₀ hWm hW hdata
  refine ⟨ρ, hρ, ?_⟩
  intro isDisplacement M B L A size U hAm hqm hBm hLm hBi hB hq hAL hqL hUi
  have hz (x : Space) (hx : x ∉ annulus) (p ξ) (hξ : ‖ξ - x‖ ≤ ρ / H a) : A p ξ = 0 := by
    obtain ⟨hv, hd⟩ := hbuffer x hx p ξ hξ
    cases isDisplacement
    · exact hv
    · exact hd
  have hone (y ξ : Space) :
      weylPairShiftSymbol μ ν A y ξ ≠ 0 → weylShiftSymbol μ q y ξ = 1 := by
    obtain ⟨_, hv, hd⟩ := hsame y ξ
    cases isDisplacement
    · exact hv
    · exact hd
  obtain ⟨P, R, E, hP, hR, hE, hproj, hact⟩ :=
    exists_level_pair_operator_gap_insertion hHa hρ
      (measurableSet_enlargedAnnularBand (H a) (K i) Cb) hAm hqm hBm hLm
      hBi hB hq hAL hqL hz hone hUi
  refine ⟨P, R, E, hP, hR, hE, fun v u z p hu hza hp ↦ ?_⟩
  rw [← hproj u p hp]
  exact hact v u z hu hza


/-- The signed action after the two right insertions. Each input to the
leading row has already passed through the common scalar cutoff. -/
theorem level_gap_signed_row_action
    {d v : Space → ℂ} {z p u : L²₂}
    {A₁ A₂ R₁ R₂ E₁ E₂ : L² →L[ℂ] L²}
    (hd : d =ᵐ[volume] (A₁ z.fst - (R₁ p.fst + E₁ u.fst) : L²))
    (hv : v =ᵐ[volume] (A₂ z.snd - (R₂ p.snd + E₂ u.snd) : L²)) :
    d - v =ᵐ[volume] (levelGapSignedRow A₁ A₂ z -
      (levelGapSignedRow R₁ R₂ p + levelGapSignedRow E₁ E₂ u) : L²) := by
  have ha : A₁ z.fst - (R₁ p.fst + E₁ u.fst) -
      (A₂ z.snd - (R₂ p.snd + E₂ u.snd)) =
      levelGapSignedRow A₁ A₂ z - (levelGapSignedRow R₁ R₂ p + levelGapSignedRow E₁ E₂ u) := by
    change _ = (A₁ z.fst - A₂ z.snd) -
      ((R₁ p.fst - R₂ p.snd) + (E₁ u.fst - E₂ u.snd))
    abel
  rw [← ha]
  exact (hd.sub hv).trans (Lp.coeFn_sub _ _).symm

/-- Integrate a compact transition using its two operator bounds and its
Hill square. The slice error may include the separated operator action
and the proper diagonal truncation, both already in the weighted norm. -/
theorem compact_level_gap_transition_sq_le_of_hill_square
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {a b M C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hend : ∀ t > b, ∀ x : Space, f (t, x) = 0)
    {H F θ X Y T₁ T₂ e : ℝ → ℝ} {z p : ℝ → L²₂}
    {A R : ℝ → L²₂ →L[ℂ] L²}
    (hH : ∀ t ∈ Icc a b, 0 < H t ∧ H t ≤ 1)
    (hθ : ∀ t ∈ Icc a b, |θ t| ≤ 1)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hR : ∀ t ∈ Icc a b, ‖R t‖ ≤ H t * M)
    (he : ∀ t ∈ Icc a b, e t ^ 2 ≤ T₂ t)
    (hcost : ∀ t ∈ Icc a b, Real.exp (-F t) * ‖p t‖ ≤
      2 * ((Real.log (H t)⁻¹) ^ (1 / 4 : ℝ) * H t ^ (-(1 / 32) : ℝ)) * (X t + Y t))
    (hslice : ∀ t ∈ Icc a b,
      lpNorm (fun ξ ↦ weightedLevelTestFourier f (t, ξ)) 2 volume ≤
        |θ t| * Real.exp (-F t) * (‖A t (z t)‖ + ‖R t (p t)‖) + e t) :
    let mass := fun t ↦ Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) * ‖p t‖ ^ 2
    let square := fun t ↦ θ t ^ 2 * Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) *
      (H t)⁻¹ * ‖z t‖ ^ 2
    let density := fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)
    IntervalIntegrable mass volume a b →
    IntervalIntegrable square volume a b →
    IntervalIntegrable density volume a b →
    IntervalIntegrable T₁ volume a b →
    IntervalIntegrable T₂ volume a b →
    (∫ t in a..b, square t) ≤ ∫ t in a..b, C * mass t + T₁ t →
    lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 ≤
      ∫ t in a..b, 48 * M ^ 2 * (C + 1) * density t + 3 * M ^ 2 * T₁ t + 3 * T₂ t := by
  intro mass square density hm hs hd ht₁ ht₂ hhill
  obtain ⟨hi, hfourier⟩ := compact_gap_fourier_sq_eq_interval hf hfc hab hend
  have hmass : (∫ t in a..b, mass t) ≤ 16 * ∫ t in a..b, density t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hm (hd.const_mul 16) fun t ht ↦
      annular_gap_local_cost (hH t ht).1 (hH t ht).2 (Real.exp_pos _).le
        (norm_nonneg _) (hcost t ht)
  have hmono :
      lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 ≤
        ∫ t in a..b, (3 * M ^ 2) * (square t + mass t) + 3 * T₂ t := by
    rw [hfourier]
    apply intervalIntegral.integral_mono_on hab hi
      (((hs.add hm).const_mul (3 * M ^ 2)).add (ht₂.const_mul 3))
    intro t ht
    let s := weightedPhysicalTestSlice (fun y : ST ↦ (f y : ℂ))
      (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) t
    have hsval : (s : Space → ℂ) = fun x ↦ (f (t, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ t)
    have hpl : lpNorm (fun ξ ↦ weightedLevelTestFourier f (t, ξ)) 2 volume =
        lpNorm (fun x : Space ↦ (f (t, x) : ℂ)) 2 volume := by
      change lpNorm (𝓕 (fun x : Space ↦ (f (t, x) : ℂ))) 2 volume = _
      simpa only [hsval] using
        (memLp_fourier_and_lpNorm_eq s.integrable (s.memLp 2 (by norm_num) volume)).2
    rw [← hpl]
    let x := |θ t| * Real.exp (-F t) * ‖A t (z t)‖
    let y := |θ t| * Real.exp (-F t) * ‖R t (p t)‖
    have hle := hslice t ht
    rw [mul_add] at hle
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hy0 : 0 ≤ y := by dsimp only [y]; positivity
    have hx : x ≤ |θ t| * Real.exp (-F t) * (M * ‖z t‖) :=
      mul_le_mul_of_nonneg_left (((A t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))) (by positivity)
    have hy : y ≤ |θ t| * Real.exp (-F t) * ((H t * M) * ‖p t‖) :=
      mul_le_mul_of_nonneg_left (((R t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))) (by positivity)
    have hpos := (hH t ht).1
    have hsmall := (hH t ht).2
    have hscale : 1 ≤ H t ^ (1 / 2 : ℝ) * (H t)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hsmall
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have hx₂ : x ^ 2 ≤ M ^ 2 * square t := by
      refine (pow_le_pow_left₀ hx0 hx 2).trans ?_
      have hxy := mul_le_mul_of_nonneg_left hscale
        (show 0 ≤ M ^ 2 * θ t ^ 2 * Real.exp (-F t) ^ 2 * ‖z t‖ ^ 2 by positivity)
      dsimp only [square]
      rw [mul_one] at hxy
      rw [mul_pow, mul_pow, mul_pow, sq_abs]
      convert hxy using 1 <;> ring
    have hscale₂ : H t ^ (2 : ℕ) ≤ H t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hsmall (by norm_num)
    have hθ₂ : |θ t| ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hθ t ht) 2
    have hy₂ : y ^ 2 ≤ M ^ 2 * mass t := by
      refine (pow_le_pow_left₀ hy0 hy 2).trans ?_
      have hh := mul_le_mul hθ₂ hscale₂ (sq_nonneg _) zero_le_one
      have hm' := mul_le_mul_of_nonneg_left hh
        (show 0 ≤ M ^ 2 * Real.exp (-F t) ^ 2 * ‖p t‖ ^ 2 by positivity)
      dsimp only [mass]
      rw [one_mul] at hm'
      convert hm' using 1 <;> ring
    calc
      _ ≤ (x + y + e t) ^ 2 := pow_le_pow_left₀ lpNorm_nonneg hle 2
      _ ≤ 3 * (x ^ 2 + y ^ 2 + e t ^ 2) := by
        nlinarith only [sq_nonneg (x - y), sq_nonneg (x - e t), sq_nonneg (y - e t)]
      _ ≤ 3 * (M ^ 2 * square t + M ^ 2 * mass t + T₂ t) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx₂ hy₂) (he t ht)) (by norm_num)
      _ = _ := by ring
  rw [intervalIntegral.integral_add (hm.const_mul C) ht₁,
    intervalIntegral.integral_const_mul] at hhill
  rw [intervalIntegral.integral_add ((hs.add hm).const_mul _) (ht₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hs hm,
    intervalIntegral.integral_const_mul] at hmono
  rw [intervalIntegral.integral_add ((hd.const_mul _).add (ht₁.const_mul _))
    (ht₂.const_mul _), intervalIntegral.integral_add (hd.const_mul _) (ht₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have htotal := add_le_add (hhill.trans
    (add_le_add (mul_le_mul_of_nonneg_left hmass hC)
      (le_refl (∫ t in a..b, T₁ t)))) hmass
  refine hmono.trans (add_le_add ?_ (le_refl (3 * ∫ t in a..b, T₂ t)))
  exact (mul_le_mul_of_nonneg_left htotal (show 0 ≤ 3 * M ^ 2 by positivity)).trans_eq (by ring)


/-- The Fourier representative of the physical slice is the displacement
action minus the velocity action. The scaled drift is inside the
displacement composition before taking the Fourier transform. -/
theorem fourier_physical_level_gap_eq_signed_rows
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {H : ℝ → ℝ} {lo hi c b a : ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ t, 0 < H t)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    {z p u : L²₂} {A₁ A₂ R₁ R₂ E₁ E₂ : L² →L[ℂ] L²} :
    let k := physicalLevelWeylKernel (fun _ ↦ 1) (physicalLevelMetricComplement H g lo hi)
    let P := physicalLevelOperator B g V b
    let K := physicalLevelKernelTest k
    let Q := fun f ↦ f - K f
    let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
    let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
    let F := physicalLevelVelocityCoefficient B b
    let G := physicalLevelDisplacementCoefficient B g V b
    let S := physicalLevelSpatialTransport B
    let Z₁ := fun y ↦ (H a)⁻¹ * w y
    let Z₂ := physicalLevelTimeDerivative w + S w
    let velocity := fun v x ↦ 2 * K₁ v (a, x) + (F (K v) (a, x) - K (F v) (a, x))
    let displacement := fun v x ↦ velocity (fun y ↦ H a * S v y) x -
      H a * (K₂ v (a, x) + F (K₁ v) (a, x) + (G (K v) (a, x) - K (G v) (a, x)))
    let d := fun x ↦ ((displacement Z₁ x : ℝ) : ℂ)
    let v := fun x ↦ ((velocity Z₂ x : ℝ) : ℂ)
    Integrable d → Integrable v →
    (𝓕 d =ᵐ[volume] (A₁ z.fst - (R₁ p.fst + E₁ u.fst) : L²)) →
    (𝓕 v =ᵐ[volume] (A₂ z.snd - (R₂ p.snd + E₂ u.snd) : L²)) →
    let free := fun x ↦ ((P (Q w) (a, x) - Q (P w) (a, x) : ℝ) : ℂ)
    Integrable free ∧ 𝓕 free =ᵐ[volume]
      (levelGapSignedRow A₁ A₂ z - (levelGapSignedRow R₁ R₂ p + levelGapSignedRow E₁ E₂ u) : L²) := by
  intro k P K Q K₁ K₂ F G S Z₁ Z₂ velocity displacement d v hdi hvi hd hv free
  have hk : ContDiff ℝ ∞ k :=
    contDiff_physicalLevelMetricWeylKernel contDiff_const hH hHp hg hc hell hlo hhi
  have he : free = d - v := by
    funext x
    have hh := physical_level_high_kernel_commutator_rows hB hg hV hw hwc hk (hHp a).ne' b a x
    exact (congrArg Complex.ofReal hh).trans (Complex.ofReal_sub _ _)
  rw [he]
  refine ⟨hdi.sub hvi, ?_⟩
  have hsub : 𝓕 (d - v) = 𝓕 d - 𝓕 v := by
    funext ξ
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hdi)
      ((Real.fourierIntegral_convergent_iff ξ).2 hvi)
  rw [hsub]
  exact level_gap_signed_row_action hd hv

/-- Bound a proper Fourier slice using the signed operator identities and
the separately estimated diagonal truncation. The two row norms stay
separate from the exterior and truncation errors used in the integral. -/
theorem level_gap_slice_le_of_signed_rows
    {proper : Space → ℂ} {free : L²} {z p u : L²₂}
    {A R E : L²₂ →L[ℂ] L²} {θ F e : ℝ} (hθ : 0 ≤ θ)
    (hfree : free = A z - (R p + E u))
    (hproper : lpNorm proper 2 volume ≤ θ * Real.exp (-F) * ‖free‖ + e) :
    lpNorm proper 2 volume ≤
      |θ| * Real.exp (-F) * (‖A z‖ + ‖R p‖) + (θ * Real.exp (-F) * ‖E u‖ + e) := by
  have hnorm : ‖free‖ ≤ ‖A z‖ + ‖R p‖ + ‖E u‖ := by
    rw [hfree, add_assoc]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl ‖A z‖) (norm_add_le _ _))
  calc
    _ ≤ θ * Real.exp (-F) * (‖A z‖ + ‖R p‖ + ‖E u‖) + e :=
      hproper.trans (add_le_add
        (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hθ (Real.exp_pos _).le)) (le_refl e))
    _ = _ := by rw [abs_of_nonneg hθ]; ring


/-- For the scheduled metric complement the proper-kernel error constant is
fixed using the actual time jets. The Fourier slice keeps the same cycles
variable before and after truncation. -/
theorem exists_level_gap_graph_truncation_reweight
    {r c R D J : ℝ} (hr : 0 < r) (hc : 0 < c) (hR : 0 ≤ R) (hD : 1 ≤ D)
    {lo hi : ℕ → ℝ} (i : ℕ) (hlo : 0 ≤ lo i) (hhi : lo i < hi i)
    (hrad : hi i ^ 2 ≤ c * R ^ 2) (δ : ℝ)
    (n d loss : ℕ) (hd : n + 2 * loss + 15 ≤ 2 * d) :
    ∃ Ctrunc : ℝ, 0 ≤ Ctrunc ∧
      ∀ {h a b : ℝ} (hh : 0 < h),
      let H := sourceScheduleScale h δ
      H a ≤ Real.exp (-1) →
      ∀ {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ j, ContDiff ℝ ∞ (B j)) → (∀ j k, ContDiff ℝ ∞ (g j k)) →
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ j ≤ 2 * d + 2, ∀ x, ‖iteratedFDeriv ℝ j jet x‖ ≤
        D ^ j * D / Real.sqrt (H a) ^ j) →
      ∀ {M : ℝ → ℝ}, (∀ s, 1 ≤ M s) → M a ≤ J * ((H a) ^ loss)⁻¹ →
      (∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1)) →
      (∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1)) →
      (∀ z, ‖V z‖ ≤ M z.1) → (∀ s, ‖b‖ ≤ M s) →
      ∀ {levels : Finset ℕ}, levels.card = n →
      ∀ {K Δ A : ℕ → ℝ} {F₀ C : ℝ} {F : ℝ → ℝ}, F₀ ≤ F a →
      (∀ j ∈ levels, Δ j ≤ Real.log (H a)⁻¹ / 32) →
      ∀ {U : Space → ℂ} (vfree : L²),
      let u := fun x ↦ (w (a, x) : ℂ)
      let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C (H a) ξ •
        (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C (H a) ξ • 𝓕 v ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C (H a) ξ • U ξ) 2 volume →
      let p := physicalLevelMetricComplement H g (lo i) (hi i)
      let P := physicalLevelOperator B g V b
      let Qfree := fun f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) f
      let free := fun x ↦ ((P (Qfree w) (a, x) - Qfree (P w) (a, x) : ℝ) : ℂ)
      let Q := fun f ↦ f - physicalLevelKernelTest (levelPhysicalCutoffKernels r H g lo hi i) f
      let θ := levelRamp (A i) (Real.sqrt (A i))
      let gap := fun z : ST ↦ θ z.1 * (P (Q w) z - Q (P w) z)
      Integrable free → (𝓕 free =ᵐ[volume] (vfree : Space → ℂ)) →
      lpNorm (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F gap) (a, ξ)) 2 volume ≤
        θ a * Real.exp (-F a) * ‖vfree‖ +
          Ctrunc * (H a) ^ 3 * (annularTailX levels K Δ F₀ C (H a) (𝓕 u) (𝓕 v) +
            annularTailY levels K Δ F₀ C (H a) U) := by
  obtain ⟨L, hL, hjets⟩ :=
    exists_levelPhysicalTimeJet_full_truncation_jets hr hlo hhi hc hR hrad hD δ d
  let S : Set Space := Metric.closedBall 0 R
  refine ⟨3840 * J ^ 2 * (compactFourierDecayConstant d S * L *
    (min (r / 2) 1)⁻¹ ^ (n + 2 * loss + 10)) * weylMomentConstant, ?_, ?_⟩
  · have hW := weylMomentConstant_nonneg
    unfold compactFourierDecayConstant
    positivity
  intro h a b hh H hsmall B g V w hB hg hV hw hwc hell htime jet hj hjb
    M hM hMa hBs hgs hVs hbs levels hn K Δ A F₀ C F hF hcap U vfree
    u v hu hv hU p P Qfree free Q θ gap hfree hrep
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hsmall₁ : H a ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hell' (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    exact hell (a, x) ξ
  obtain ⟨hsupport, hbound⟩ := hjets g h a hh hsmall₁ hg htime hell' hj hjb
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact physical_level_metric_gap_reweight hr hHs hHp hsmall
    hB hg hV hw hwc hc hell hM hMa hBs hgs hVs hbs (isCompact_closedBall 0 R) hd hL hn
    i hlo hhi hF hcap vfree hsupport hbound hu hv hU hfree hrep


/-- Assemble the physical neighboring gap on a compact time window from
the component slice bounds and the integrated Hill squares. The previous
transition is absent at level zero. The same physical Fourier transform is
used in the slice bounds and the source-tail norm. -/
theorem physical_level_gap_neighbor_fourier_sq_le_of_hill_squares
    {r R c b γ δ a₀ a₁ : ℝ} {x₀ : Space} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (ha : a₀ ≤ a₁) (hH : ContDiff ℝ ∞ H)
    (hsmall : ∀ a ∈ Icc a₀ a₁, H a ≤ 1) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ Icc a₀ a₁ ×ˢ Metric.closedBall x₀ R)
    {X Y : ℝ → ℝ} {C M : ℕ → ℝ} {D₁ D₂ : ℕ → ℝ → ℝ}
    {e : ℕ → ℝ → ℝ} {Z G : ℕ → ℝ → L²₂}
    {P₁ R₁ : ℕ → ℝ → L²₂ →L[ℂ] L²} (j : ℕ) :
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let kernels := levelPhysicalCutoffKernels r H g lo hi
    let P := physicalLevelOperator B g V b
    let F := smoothLevel γ (δ / 32) A t j
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let θ := fun i ↦ levelRamp (A i) (Real.sqrt (A i))
    let gap := fun i (z : ST) ↦ θ i z.1 * (P (Q i w) z - Q i (P w) z)
    let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) * (X a ^ 2 + Y a ^ 2)
    let mass := fun i a ↦ Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * ‖G i a‖ ^ 2
    let square := fun i a ↦ θ i a ^ 2 * Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) *
      (H a)⁻¹ * ‖Z i a‖ ^ 2
    let cost := fun i a ↦ 48 * M i ^ 2 * (C i + 1) + 3 * M i ^ 2 * D₁ i a + 3 * D₂ i a
    IntervalIntegrable density volume a₀ a₁ →
    (∀ i, (j = i ∨ j = i + 1) →
      0 ≤ C i ∧
      IntervalIntegrable (mass i) volume a₀ a₁ ∧
      IntervalIntegrable (square i) volume a₀ a₁ ∧
      IntervalIntegrable (fun a ↦ D₁ i a * density a) volume a₀ a₁ ∧
      IntervalIntegrable (fun a ↦ D₂ i a * density a) volume a₀ a₁ ∧
      (∫ a in a₀..a₁, square i a) ≤ ∫ a in a₀..a₁, C i * mass i a + D₁ i a * density a) →
    (∀ i, (j = i ∨ j = i + 1) → ∀ a ∈ Icc a₀ a₁,
      ‖P₁ i a‖ ≤ M i ∧ ‖R₁ i a‖ ≤ H a * M i ∧
      e i a ^ 2 ≤ D₂ i a * density a ∧
      Real.exp (-F a) * ‖G i a‖ ≤
        2 * ((Real.log (H a)⁻¹) ^ (1 / 4 : ℝ) * H a ^ (-(1 / 32) : ℝ)) *
          (X a + Y a) ∧
      lpNorm (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F (gap i))
        (a, ξ)) 2 volume ≤
        |θ i a| * Real.exp (-F a) * (‖P₁ i a (Z i a)‖ + ‖R₁ i a (G i a)‖) + e i a) →
    lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F gapPart))
      2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a in a₀..a₁, (2 * ((if j = 0 then 0 else cost (j - 1) a) + cost j a)) * density a := by
  intro lo hi kernels P F Q θ gap gapPart density mass square cost hd hhill hrow
  apply physical_level_gap_neighbor_fourier_sq_le (X := X) (Y := Y) (C := cost)
    hr ha hH hHp hg hc hell hK hwid hB hV hw hwc hws j
  intro i hnear
  obtain ⟨hCi, hm, hs, ht₁, ht₂, henergy⟩ := hhill i hnear
  have hFi : ContDiff ℝ ∞ F := contDiff_smoothLevel γ (δ / 32) A t j
  have hθi : ContDiff ℝ ∞ (θ i) := contDiff_levelRamp _ _
  have hlo' : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwid i)).1.le
  have hhi' : lo i < hi i :=
    let h := levelTransition_bounds (hK i) (hwid i)
    h.2.1.trans h.2.2.1
  have hk : ContDiff ℝ ∞ (kernels i) :=
    contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo' hhi'
  have hkr : ∀ z x, r < dist z.2 x → kernels i (z, x) = 0 :=
    levelMidpointLowKernel_eq_zero_of_lt_dist hr H g (lo i) (hi i)
  let f := physicalLevelWeightedTest F (gap i)
  have hf : f = fun z ↦ (Real.exp (-F z.1) * θ i z.1) *
      (P (Q i w) z - Q i (P w) z) := funext fun _ ↦ (mul_assoc _ _ _).symm
  obtain ⟨hfs, hfc, hft⟩ := physical_level_gap_commutator_test (b := b) hr.le
    isCompact_Icc hk hkr hB hg hV hw hwc hws _ (hFi.neg.exp.mul hθi)
  rw [← hf] at hfs hfc hft
  have hend (a : ℝ) (h : a > a₁) (x : Space) : f (a, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz ↦ (not_le_of_gt h) (hft hz).1.2)
  have hθ (a : ℝ) (_ : a ∈ Icc a₀ a₁) : |θ i a| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hbound := compact_level_gap_transition_sq_le_of_hill_square hfs hfc ha hCi hend
      (fun a h ↦ ⟨hHp a, hsmall a h⟩) hθ
      (fun a h ↦ (hrow i hnear a h).1) (fun a h ↦ (hrow i hnear a h).2.1)
      (fun a h ↦ (hrow i hnear a h).2.2.1) (fun a h ↦ (hrow i hnear a h).2.2.2.1)
      (fun a h ↦ (hrow i hnear a h).2.2.2.2) hm hs hd ht₁ ht₂ henergy
  have heq : (fun a ↦ cost i a * density a) =
      fun a ↦ 48 * M i ^ 2 * (C i + 1) * density a +
        3 * M i ^ 2 * (D₁ i a * density a) + 3 * (D₂ i a * density a) := by
    funext a
    dsimp only [cost]
    ring
  rw [heq]
  exact ⟨((hd.const_mul _).add (ht₁.const_mul _)).add (ht₂.const_mul _), hbound⟩


/-- Combine the separated product error with the proper truncation before
integrating in time. The two permitted losses are the reciprocal square
in the separated estimate and the explicit cubic truncation scale. -/
theorem level_gap_slice_error_sq_le_quarter_density
    {n : ℕ} {levels : Finset ℕ} (hcard : levels.card = n)
    {H F₀ F C D T θ : ℝ} {K Δ : ℕ → ℝ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hD : 0 ≤ D) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {w dw U u v : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    (hu : lpNorm u 2 volume ≤ annularTailMass w dw U)
    (hv : lpNorm v 2 volume ≤ D * H ^ (2 * n + 20) * lpNorm u 2 volume)
    {sep : L²} (hsep : ‖sep‖ ≤ (H ^ 2)⁻¹ * lpNorm v 2 volume) :
    let X := annularTailX levels K Δ F₀ C H w dw
    let Y := annularTailY levels K Δ F₀ C H U
    (θ * Real.exp (-F) * ‖sep‖ + T * H ^ 3 * (X + Y)) ^ 2 ≤
      (16 * D ^ 2 + 4 * T ^ 2) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro X Y
  let x := θ * Real.exp (-F) * ‖sep‖
  let y := T * H ^ 3 * (X + Y)
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hx : x ^ 2 ≤ 8 * D ^ 2 * (H ^ 2 * (X ^ 2 + Y ^ 2)) := by
    have hx' : x ≤ Real.exp (-F) * (H ^ 2)⁻¹ * lpNorm v 2 volume := by
      calc
        _ ≤ 1 * Real.exp (-F) * ((H ^ 2)⁻¹ * lpNorm v 2 volume) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hθ.2 (Real.exp_pos _).le) hsep
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hx₀ : 0 ≤ x := mul_nonneg (mul_nonneg hθ.1 (Real.exp_pos _).le) (norm_nonneg _)
    exact (pow_le_pow_left₀ hx₀ hx' 2).trans
      (level_gap_product_tail_reweight_square hcard hH hsmall hF hD hΔ hw hdw hU hu hv)
  have hy : y ^ 2 ≤ 2 * T ^ 2 * (H ^ 6 * (X ^ 2 + Y ^ 2)) := by
    have hs : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith only [sq_nonneg (X - Y)]
    calc
      _ = T ^ 2 * H ^ 6 * (X + Y) ^ 2 := by dsimp only [y]; ring
      _ ≤ T ^ 2 * H ^ 6 * (2 * (X ^ 2 + Y ^ 2)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hpow (k : ℕ) (hk : 1 ≤ k) : H ^ k ≤ H ^ (1 / 4 : ℝ) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans hk')
  have hxy : 0 ≤ X ^ 2 + Y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow 2 (by decide)) hxy)
    (show 0 ≤ 8 * D ^ 2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow 6 (by decide)) hxy)
    (show 0 ≤ 2 * T ^ 2 by positivity)
  change (x + y) ^ 2 ≤ _
  calc
    _ ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith only [sq_nonneg (x - y)]
    _ ≤ 2 * (8 * D ^ 2 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) +
        2 * T ^ 2 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hx.trans h₂) (hy.trans h₆)) (by norm_num)
    _ = _ := by ring

/-- The neighboring gap Fourier slice is supported at the exact active
count used in the graph join. At index zero only the first ramp occurs. -/
theorem physical_level_gap_part_fourier_eq_zero_of_inactive_count
    {A : ℕ → ℝ} (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    {a : ℝ} (j : ℕ) (ha : delayedLevelCount A hstart a < max j 1)
    (F : ℝ → ℝ) (commutator : ℕ → ST → ℝ) :
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 * commutator i z
    let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
    (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F gapPart) (a, ξ)) = 0 := by
  intro gap gapPart
  let N := delayedLevelCount A hstart a
  have hzero (i : ℕ) (hi : N ≤ i) (x : Space) : gap i (a, x) = 0 := by
    have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hstart a := by
      rw [sourceActiveLevels_eq_range hstart hmono, Finset.mem_range]
      exact not_lt_of_ge hi
    have hleft : a ≤ A i - Real.sqrt (A i) :=
      (lt_of_not_ge (fun h ↦ hinactive (mem_sourceActiveLevels.mpr h))).le
    dsimp only [gap]
    rw [levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) hleft, zero_mul]
  have hboth (x : Space) : gapPart (a, x) = 0 := by
    by_cases hj : j = 0
    · have hn : N = 0 := by simpa only [hj, zero_le, max_eq_right, Nat.lt_one_iff] using ha
      have hright := hzero j (by omega) x
      simp only [gapPart, hj, ite_true, Pi.sub_apply, Pi.zero_apply, hj ▸ hright, sub_zero]
    · have hn : N < j := by simpa only [max_eq_left (Nat.one_le_iff_ne_zero.mpr hj)] using ha
      simp only [gapPart, hj, ite_false, Pi.sub_apply, hzero j hn.le x,
        hzero (j - 1) (by omega) x, sub_zero]
  funext ξ
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, hboth, mul_zero,
    Complex.ofReal_zero, Real.fourier_eq, smul_zero, integral_zero, Pi.zero_apply]


/-- The principal time, drift and Poisson contributions synthesize the two
rows before insertion. In the displacement row the velocity symbol is
multiplied by the scaled drift symbol, and the time jet is followed on the
left by the velocity coefficient. Both products use the common midpoint. -/
theorem level_gap_synthesized_rows_insert_common_cutoff
    {ν : Measure Space} [IsFiniteMeasure ν]
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (y₀ : Space)
    {W : Space → ℝ} (hWm : Measurable W) (hW : ∀ z, 0 < W z) (hWi : Integrable W Σ)
    {f k d : Space → Space → ℂ} {F G D : Space × Space → ℂ} {m₁ m₂ : ℝ}
    (hf : WeylAmplitudeBounds f m₁) (hk : WeylAmplitudeBounds k m₂)
    (hν : Integrable (fun z : Space ↦ ‖z‖) ν)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ))
    (hkrec : ∀ y ξ, weylShiftSymbol ν k y ξ = G (y, ξ))
    (hdrec : ∀ y ξ, weylShiftSymbol ν d y ξ = D (y, ξ))
    (hell : ∀ y ξ, 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ)) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (W z)
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let q := fun j z ξ ↦ levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z ξ / (W z : ℂ)
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j y₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j y₀ ξ)) →
    WeylAmplitudeBounds (q 0) 0 → Integrable (fun z : Space ↦ ‖z‖) μ →
    ∀ y ξ,
      let Y := κ • y
      let J := fun j ↦ weylShiftSymbol μ (q j) Y ξ
      let P := fun b ↦ weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) b) Y ξ / Complex.I
      let v := 2 * J 1 - P f
      let u := v * weylShiftSymbol ν d Y ξ - (H a : ℂ) *
        (J 2 + weylPairShiftSymbol μ ν (fun p η ↦ q 1 p.1 η * f p.2 η) Y ξ - P k)
      let χ := levelGapCommonCutoff n w σ i V S H θ g a y ξ
      v * χ = v ∧ u * χ = u := by
  intro K width lo hi μ jphys q hdata hq hμ y ξ Y J P v u χ
  have hrows : (v, u) = levelGapPrincipalRowSymbols H g lo hi a F G D Y ξ :=
    levelGapPrincipalRowSymbols_eq_synthesis hH hg lo hi a y₀ hWm hW hWi
      hf hk hν hF hG hfrec hkrec hdrec hdata hq hμ y ξ
  have hcut := (levelGapPrincipalRowSymbols_mul_commonCutoff n w σ i hn hw V S θ
    hH.continuous (fun i j ↦ (hg i j).continuous) a y ξ (hell y ξ) F G D).1
  change ((v, u).1 * χ = (v, u).1) ∧ ((v, u).2 * χ = (v, u).2)
  rw [hrows]
  exact hcut

/-- Relate the unscaled cycles-frequency time-jet amplitude used by the
principal rows to the envelope in scaled covectors. The time derivative is
taken at fixed cycles frequency, including in the exterior atom. -/
theorem levelMetricComplementTimeJetAmplitude_eq_scaled_covector
    {H : ℝ → ℝ} {a : ℝ} (hH : H a ≠ 0) {K : Set Space} {x₀ : Space} (hx : x₀ ∉ K)
    {g : Fin 3 → Fin 3 → ST → ℝ} (g₀ : Fin 3 → Fin 3 → ℝ)
    (hout : ∀ t x, x ∉ K → ∀ i j, g i j (t, x) = g₀ i j)
    (lo hi : ℝ) (j : Fin 3) (z ξ : Space) :
    let p := levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
    let e := levelPhysicalTimeJet j (physicalLevelMetricComplement H (fun i l _ ↦ g₀ i l) lo hi)
    levelMetricComplementTimeJetAmplitude H g lo hi a x₀ (j : ℕ) z ξ =
      levelGapShiftAmplitude (fun y η ↦ (p ((a, y), (H a)⁻¹ • η) : ℂ))
        (fun η ↦ (e ((a, 0), (H a)⁻¹ • η) : ℂ)) z (H a • ξ) := by
  intro p e
  have hfreq : (H a)⁻¹ • (H a • ξ) = ξ := by rw [smul_smul, inv_mul_cancel₀ hH, one_smul]
  have hext : (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x₀), ξ)) =
      fun t ↦ physicalLevelMetricComplement H (fun i l _ ↦ g₀ i l) lo hi ((t, 0), ξ) := by
    funext t
    simp only [physicalLevelMetricComplement, hout t x₀ hx]
  unfold levelMetricComplementTimeJetAmplitude levelGapShiftAmplitude compactWeylShiftAmplitude
  dsimp only [p, e, Prod.snd, Prod.fst]
  simp only [hfreq, levelPhysicalTimeJet_eq_iteratedDeriv, hext]


/-- The actual Fourier shift amplitude of each fixed-frequency time jet
has controlled fifth moment and a separated tail. The moment measure
includes the exterior atom and the cutoff scale is frozen at the slice. -/
theorem exists_level_gap_physical_time_jet_shift_envelope
    {K : Set Space} (hK : IsCompact K) {x₀ : Space} (hx₀ : x₀ ∉ K)
    {lo hi c R D₀ D ρ : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D)
    (hρ : 0 < ρ) (δ : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ C₀ C : ℝ, ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (g₀ : Fin 3 → Fin 3 → ℝ) (h a : ℝ),
      0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ t x, x ∉ K → ∀ i k, g i k (t, x) = g₀ i k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ
      let jet := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ i ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i jet x‖ ≤ D₀ ^ i * D₀) →
      (∀ i ≤ 2 * (m + 9), ∀ x,
        ‖iteratedFDeriv ℝ i jet x‖ ≤ D ^ i * D / Real.sqrt (H a) ^ i) →
      ∃ A : Space → ℝ, Measurable A ∧ (∀ q, 0 ≤ A q) ∧
        (∀ q ξ, ‖levelMetricComplementTimeJetAmplitude H g lo hi a x₀ (j : ℕ) q ξ‖ ≤ A q) ∧
        Integrable (fun q ↦ A q * (1 + ‖q‖) ^ 5) Σ ∧
        (∫ q, A q * (1 + ‖q‖) ^ 5 ∂Σ) ≤ C₀ ∧
        (∫ q in {q : Space | ρ / H a ≤ ‖q‖}, A q * (1 + ‖q‖) ^ 5 ∂Σ) ≤ C * (H a) ^ m := by
  obtain ⟨C₀, C, henv⟩ := exists_levelPhysicalTimeJet_shift_envelope hK hx₀
    hlo hhi hc hR hrad hD₀ hD hρ δ m j
  refine ⟨C₀, C, ?_⟩
  intro g g₀ h a hh hsmall hg hout htime hell H jet hjet hlow hhigh
  obtain ⟨A, hAm, hAn, hAb, hAi, hA₀, hAt⟩ :=
    henv g g₀ h a hh hsmall hg hout htime hell hjet hlow hhigh
  refine ⟨A, hAm, hAn, fun q ξ ↦ ?_, hAi, hA₀, hAt⟩
  have hHa : 0 < H a := mul_pos hh (Real.exp_pos _)
  rw [levelMetricComplementTimeJetAmplitude_eq_scaled_covector hHa.ne' hx₀ g₀ hout lo hi j]
  exact hAb q (H a • ξ)

/-- The innermost operator in the displacement composition is the physical
scaled spatial drift. Its Fourier output is fed into the unchanged
velocity pair action in cycles frequency. -/
theorem level_gap_pair_action_comp_physical_drift
    (μ ν : Measure Space) (velocity : Space × Space → Space → ℂ)
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (b : Fin 3 → SchwartzMap Space ℂ)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (u : SchwartzMap Space ℂ) :
    weylPairIntegral μ ν velocity
      (𝓕 ((H : ℂ) • adjointSpatialDriftSlice b u) : SchwartzMap Space ℂ) =
    weylPairIntegral μ ν velocity
      (weylFourierOp volume (levelScaledGraphDriftAmplitude B a H)
        (𝓕 u : SchwartzMap Space ℂ)) := by
  congr 1
  funext ξ
  rw [FourierTransform.fourier_smul]
  exact fourier_levelScaledGraphDriftAmplitude B a H b hb u ξ


/-- A zero second shift introduces neither a frequency dilation nor a
Jacobian in the cycles-frequency Weyl action. -/
theorem level_gap_pair_action_dirac_zero (μ : Measure Space) [SFinite μ]
    (q : Space → Space → ℂ) (u : Space → ℂ) :
    weylPairIntegral μ (Measure.dirac 0) (fun p ξ ↦ q p.1 ξ) u =
      weylFourierOp μ q u := by
  funext x
  rw [weylPairIntegral, Measure.prod_dirac,
    (measurableEmbedding_prod_mk_right (0 : Space)).integral_map]
  simp only [weylFourierOp, add_zero]

/-- A paired principal action may be replaced on Fourier L² by the compact
representation of its synthesized row. This transports the common-cutoff
insertion from the compact symbol to the composed principal action. -/
theorem level_gap_pair_action_eq_compact_row
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hBm : Measurable B)
    (hBi : Integrable B (μ.prod ν)) (hBa : ∀ p ξ, ‖a p ξ‖ ≤ B p)
    {row : Space → Space → ℂ} (y₀ : Space)
    (hrec : ∀ y ξ, weylPairShiftSymbol μ ν a (κ • y) ξ = row y ξ)
    (hrow : ∀ ξ, ContDiff ℝ 8 (fun y ↦ row y ξ - row y₀ ξ) ∧
      HasCompactSupport (fun y ↦ row y ξ - row y₀ ξ))
    {W : Space → ℝ} (hWm : Measurable W) (hW : ∀ z, 0 < W z) (hWi : Integrable W Σ)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let τ := Σ.withDensity fun z ↦ ENNReal.ofReal (W z)
    let q := fun z ξ ↦ levelGapShiftAmplitude row (row y₀) z ξ / (W z : ℂ)
    ∀ {V : Space → ℝ}, Measurable (Function.uncurry q) → Integrable V τ →
      (∀ z ξ, ‖q z ξ‖ ≤ V z) →
      weylPairIntegral μ ν a u =ᵐ[volume]
        weylPairIntegral τ (Measure.dirac 0) (fun p ξ ↦ q p.1 ξ) u := by
  intro τ q V hq hVi hVq
  let : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hsame (Y ξ : Space) : weylPairShiftSymbol μ ν a Y ξ = weylShiftSymbol τ q Y ξ := by
    let y := κ⁻¹ • Y
    have hY : κ • y = Y := by dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
    rw [← hY, hrec y ξ]
    exact (weylShiftSymbol_weighted_levelGapShiftAmplitude hWm hW y ξ
      (hrow ξ).1 (hrow ξ).2).symm
  rw [level_gap_pair_action_dirac_zero]
  exact ae_high_signed_pair_eq_weyl_of_radian_symbols_eq ha hq hBm hBi hVi hBa hVq hsame hu hu₂


private theorem level_gap_midpoint_action_integrability
    {I : Type*} [MeasurableSpace I] {μ : Measure I} [SFinite μ]
    {s : I → Space} {a : I → Space → ℂ} {B : I → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a)) (hBm : Measurable B)
    (hBi : Integrable B μ) (hB : ∀ p ξ, ‖a p ξ‖ ≤ B p) (u : SchwartzMap Space ℂ) :
    MemLp (levelMidpointShiftIntegral μ s a u) 2 volume ∧
      (∀ ξ, Integrable (fun p ↦ a p ξ) μ) ∧
      ∀ v : SchwartzMap Space ℂ,
        Integrable (fun p : I × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
          (u (p.2 - s p.1) * star (v p.2))) (μ.prod volume) := by
  have hB₀ (p : I) : 0 ≤ B p := (norm_nonneg _).trans (hB p 0)
  have hmid : Measurable (fun xp : Space × I ↦
      a xp.2 (xp.1 - (1 / 2 : ℝ) • s xp.2)) :=
    ha.comp (measurable_snd.prodMk
      (measurable_fst.sub ((hs.comp measurable_snd).fun_const_smul _)))
  have hu : Measurable (fun xp : Space × I ↦ u (xp.1 - s xp.2)) :=
    u.continuous.measurable.comp (measurable_fst.sub (hs.comp measurable_snd))
  have hm := memLp_integral_of_norm_le_parametric_shift (σ := μ)
    (s := s) (g := (u : Space → ℂ))
    (K := fun x p ↦ a p (x - (1 / 2 : ℝ) • s p) * u (x - s p))
    hs (hmid.mul hu) hBm hBi hB₀
    u.continuous.measurable (u.memLp 2 (by norm_num) volume)
    (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _))
  refine ⟨hm.2.1, fun ξ ↦ hBi.mono' (ha.comp measurable_prodMk_right).aestronglyMeasurable
    (.of_forall fun p ↦ hB p ξ), fun v ↦ ?_⟩
  let U := SchwartzMap.seminorm ℝ 0 0 u
  have hU := u.norm_le_seminorm ℝ
  have hprod := (hBi.mul_prod (v.integrable (μ := (volume : Measure Space))).norm).const_mul U
  refine hprod.mono' ?_ (.of_forall fun p ↦ ?_)
  · exact ((ha.comp (measurable_fst.prodMk
      (measurable_snd.sub ((hs.comp measurable_fst).fun_const_smul _)))).mul
      ((u.continuous.measurable.comp (measurable_snd.sub (hs.comp measurable_fst))).mul
        ((Complex.continuous_conj.comp v.continuous).measurable.comp measurable_snd))).aestronglyMeasurable
  · simp only [norm_mul, norm_star]
    change _ ≤ U * (B p.1 * ‖v p.2‖)
    exact (mul_le_mul (hB _ _) (mul_le_mul_of_nonneg_right (hU _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB₀ _)).trans_eq (by ring)

/-- Equality of the reconstructed symbols identifies the two bounded
midpoint actions on the Schwartz core. The parameter of either action can
store every shift of a composition, including the third shift in the
velocity action followed by the scaled drift. -/
theorem ae_level_gap_midpoint_action_eq_of_radian_synthesis
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} [SFinite μ] [SFinite ν]
    {s : I → Space} {r : J → Space} {a : I → Space → ℂ} {b : J → Space → ℂ}
    {U : I → ℝ} {V : J → ℝ}
    (hs : Measurable s) (hr : Measurable r)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hUm : Measurable U) (hVm : Measurable V) (hU : Integrable U μ) (hV : Integrable V ν)
    (hUa : ∀ p ξ, ‖a p ξ‖ ≤ U p) (hVb : ∀ p ξ, ‖b p ξ‖ ≤ V p)
    (heq : ∀ ξ y, (∫ p, radianPhase y (s p) * a p ξ ∂μ) =
      ∫ p, radianPhase y (r p) * b p ξ ∂ν)
    (u : SchwartzMap Space ℂ) :
    levelMidpointShiftIntegral μ s a u =ᵐ[volume] levelMidpointShiftIntegral ν r b u := by
  obtain ⟨haL, haI, haTest⟩ := level_gap_midpoint_action_integrability hs ha hUm hU hUa u
  obtain ⟨hbL, hbI, hbTest⟩ := level_gap_midpoint_action_integrability hr hb hVm hV hVb u
  apply ae_eq_of_integral_contDiff_smul_eq (haL.locallyIntegrable (by norm_num))
    (hbL.locallyIntegrable (by norm_num))
  intro g hg hgc
  let v := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hv (x : Space) : star (v x) = (g x : ℂ) := Complex.conj_ofReal _
  have he := integral_weyl_pairing_eq_of_radian_symbols_eq hs hr haI hbI heq u v
    (haTest v) (hbTest v)
  simp only [hv] at he
  simpa only [Complex.real_smul, levelMidpointShiftIntegral, mul_comm (↑(g _) : ℂ)] using he


/-- The common-midpoint term of the ordered drift composition synthesizes
to the product of the velocity and scaled drift symbols. The Taylor and
separated terms are furnished by the physical drift composition estimate. -/
theorem level_gap_drift_midpoint_synthesis
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [SFinite τ]
    (v : Space × Space → Space → ℂ) (d : Space → Space → ℂ) (Y ξ : Space) :
    (∫ p : (Space × Space) × Space,
      radianPhase Y (p.1.1 + p.1.2 + p.2) * (v p.1 ξ * d p.2 ξ) ∂((μ.prod ν).prod τ)) =
      weylPairShiftSymbol μ ν v Y ξ * weylShiftSymbol τ d Y ξ := by
  simp only [weylPairShiftSymbol, weylShiftSymbol, ← integral_prod_mul]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  dsimp only
  rw [radianPhase_add]
  ring

end NLW
