module

public import NLW.Scalar.LevelGapSymbolCurves
public import NLW.Scalar.LevelGapCommutatorDecomposition
public import NLW.Scalar.LevelGapMatrixDefects
public import NLW.Acoustic.GraphLevelPotentialBounds

/-! # Separated products at a fixed active level

A large shift supplies the high moment. The other shifts use uniform low
moments, including their atoms at zero.
-/

public section

noncomputable section

open Set MeasureTheory FourierTransform
open scoped ContDiff FourierTransform Matrix SchwartzMap

namespace NLW

local notation "Σ" => ((volume : Measure Space) + Measure.dirac 0)
local notation "norm₂" => fun f : Space → ℂ ↦ lpNorm f 2 volume

private theorem three_shifts_large {H ρ : ℝ} (a b c : Space)
    (h : ρ / H < ‖a‖ + ‖b‖ + ‖c‖) :
    (ρ / 3) / H ≤ ‖a‖ ∨ (ρ / 3) / H ≤ ‖b‖ ∨ (ρ / 3) / H ≤ ‖c‖ := by
  by_contra! hn
  have he : 3 * ((ρ / 3) / H) = ρ / H := by ring
  linarith only [h, hn.1, hn.2.1, hn.2.2, he]

/-- The stage-`n` compact symbol tail uses ten uniform spatial derivatives
and spatial derivatives through order `4*n+58` at the half-scale rate. -/
theorem exists_level_gap_symbol_stage_tail
    {ι : Type*} {K : Set Space} (hK : IsCompact K)
    {L₀ L ρ : ℝ} (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (hρ : 0 < ρ) (n : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {H : ℝ}, 0 < H →
      ∀ {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ},
      (∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ)) →
      (∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ K) →
      (∀ i j, j ≤ 10 → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L₀) →
      (∀ i j, j ≤ 2 * (2 * n + 29) → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L * H⁻¹ ^ (2 * n + 29)) →
      (∀ i ξ, ‖e i ξ‖ ≤ L₀) →
      (∀ i ξ, ‖e i ξ‖ ≤ L * H⁻¹ ^ (2 * n + 29)) →
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ i z ξ, ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ C₀ ∧
        (∫ z in {z : Space | (ρ / 3) / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
          C * H ^ (2 * n + 20) := by
  let m := 2 * n + 20
  let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  let C₀ := ((2 : ℝ) ^ 5 * compactFourierDecayConstant 5 K * L₀) * I + L₀
  let C := ((2 : ℝ) ^ (m + (m + 9) + 5) * compactFourierDecayConstant (m + 9) K * I + 1) *
    L * (ρ / 3)⁻¹ ^ (m + (m + 9))
  have hI : 0 ≤ I := integral_nonneg fun q ↦ zpow_nonneg (japaneseBracket_pos q).le _
  refine ⟨C₀, C, ?_, ?_, ?_⟩
  · dsimp only [C₀, compactFourierDecayConstant]
    positivity
  · dsimp only [C, compactFourierDecayConstant]
    positivity
  · intro H hH f e hf hs hlo hhi he₀ he
    have hm : m + 9 = 2 * n + 29 := rfl
    exact exists_levelGapShiftEnvelope_moment_tail hK hH (div_pos hρ (by norm_num : (0 : ℝ) < 3))
      hL₀ hL m hf hs hlo (hm.symm ▸ hhi) he₀ (hm.symm ▸ he)

/-- For a coefficient Fourier transform the fifth-moment tail at stage
`n` uses moment `4*n+52`, hence spatial derivatives through `4*n+54`.
The uniform fifth moment requires only seven spatial derivatives. -/
theorem graph_level_fourier_stage_tail {v : Space → ℂ} {H ρ C : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (n : ℕ)
    (h₀ : Integrable (fun q ↦ japaneseBracket q ^ 5 * ‖v q‖))
    (hi : Integrable (fun q ↦ japaneseBracket q ^ (4 * n + 52) * ‖v q‖))
    (hb : (∫ q, japaneseBracket q ^ (4 * n + 52) * ‖v q‖) ≤
      C * H ^ (-(((4 * n + 54 : ℕ) : ℝ) / 2))) :
    (∫ q in {q : Space | (ρ / 3) / H ≤ ‖q‖}, (1 + ‖q‖) ^ 5 * ‖v q‖) ≤
      (2 ^ 5 * (C / (ρ / 3) ^ (4 * n + 47))) * H ^ (2 * n + 20) := by
  have hw (q : Space) : 1 + ‖q‖ ≤ 2 * japaneseBracket q := by
    linarith only [one_le_japaneseBracket q, norm_le_japaneseBracket q]
  have hd (q : Space) :
      (1 + ‖q‖) ^ 5 * ‖v q‖ ≤ 2 ^ 5 * (japaneseBracket q ^ 5 * ‖v q‖) := by
    calc
      _ ≤ (2 * japaneseBracket q) ^ 5 * ‖v q‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hw q) 5) (norm_nonneg _)
      _ = _ := by rw [mul_pow, mul_assoc]
  have hInt : Integrable (fun q ↦ (1 + ‖q‖) ^ 5 * ‖v q‖) volume := by
    refine (h₀.const_mul (2 ^ 5)).mono' ?_ (.of_forall fun q ↦ ?_)
    · have hp : Continuous (fun q : Space ↦ (japaneseBracket q ^ 5)⁻¹) :=
        ((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 5).inv₀
          (fun q ↦ pow_ne_zero _ (japaneseBracket_pos q).ne')
      have hv : AEStronglyMeasurable (fun q ↦ ‖v q‖) volume := by
        refine (h₀.1.mul hp.aestronglyMeasurable).congr (.of_forall fun q ↦ ?_)
        change japaneseBracket q ^ 5 * ‖v q‖ * (japaneseBracket q ^ 5)⁻¹ = ‖v q‖
        rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos q).ne'), one_mul]
      have hw' : Measurable (fun q : Space ↦ (1 + ‖q‖) ^ 5) :=
        (measurable_const.add continuous_norm.measurable).pow_const 5
      exact hw'.aestronglyMeasurable.mul hv
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hd q
  have he : 5 + (2 * (2 * n + 20) + 5 + 2) = 4 * n + 52 := by omega
  have he' : 2 * (2 * n + 20) + 5 + 2 = 4 * n + 47 := by omega
  have ht := graph_level_fourier_tail_le_power hH (div_pos hρ (by norm_num : (0 : ℝ) < 3)) 5 (2 * n + 20)
    h₀ (he.symm ▸ hi) (by simpa only [he, show 4 * n + 52 + 2 = 4 * n + 54 by omega] using hb)
  calc
    _ ≤ ∫ q in {q : Space | (ρ / 3) / H ≤ ‖q‖}, 2 ^ 5 * (japaneseBracket q ^ 5 * ‖v q‖) :=
      setIntegral_mono_on hInt.integrableOn (h₀.const_mul _).integrableOn
        (measurableSet_le measurable_const continuous_norm.measurable) (fun q _ ↦ hd q)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (he' ▸ ht) (by positivity)


/-- The exterior part of a triple-shift midpoint action uses the sum of
three bounds, one for each choice of the large shift. The three measures
may each carry an exterior atom. -/
theorem level_gap_three_shift_exterior_bound
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [SFinite τ]
    {H ρ D : ℝ} (hD : 0 ≤ D)
    {G : Set Space} (hG : MeasurableSet G)
    {a : (Space × Space) × Space → Space → ℂ} (ha : Measurable (Function.uncurry a))
    {A B C : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hC : ∀ x, 0 ≤ C x)
    (hAi : Integrable A μ) (hBi : Integrable B ν) (hCi : Integrable C τ)
    (hdom : ∀ p y, ‖a p y‖ ≤ D * (A p.1.1 * B p.1.2 * C p.2))
    (hflat : ∀ p y, ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖ ≤ ρ / H →
      (y - (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G ∨
        y + (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G) → a p y = 0)
    {u : Space → ℂ} (hu : Measurable u) (hui : MemLp u 2 volume) :
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    let s := fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2
    let v := levelMidpointShiftIntegral ((μ.prod ν).prod τ) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G}.indicator (a p)) u
    MemLp v 2 volume ∧
      norm₂ v ≤ D * (
        (∫ z in J, A z ∂μ) * (∫ z, B z ∂ν) * (∫ z, C z ∂τ) +
        (∫ z, A z ∂μ) * (∫ z in J, B z ∂ν) * (∫ z, C z ∂τ) +
        (∫ z, A z ∂μ) * (∫ z, B z ∂ν) * (∫ z in J, C z ∂τ)) * norm₂ u := by
  classical
  intro J s v
  have hJ : MeasurableSet J := measurableSet_le measurable_const continuous_norm.measurable
  let T (p : (Space × Space) × Space) :=
    J.indicator A p.1.1 * B p.1.2 * C p.2 +
      A p.1.1 * J.indicator B p.1.2 * C p.2 +
      A p.1.1 * B p.1.2 * J.indicator C p.2
  have hT₀ : ∀ p, 0 ≤ T p := fun p ↦ add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (indicator_nonneg (fun x _ ↦ hA x) _) (hB _)) (hC _))
      (mul_nonneg (mul_nonneg (hA _) (indicator_nonneg (fun x _ ↦ hB x) _)) (hC _)))
    (mul_nonneg (mul_nonneg (hA _) (hB _)) (indicator_nonneg (fun x _ ↦ hC x) _))
  have hT : Measurable T := by
    have h₁ : Measurable (fun p : (Space × Space) × Space ↦ J.indicator A p.1.1) :=
      (hAm.indicator hJ).comp measurable_fst.fst
    have h₂ : Measurable (fun p : (Space × Space) × Space ↦ J.indicator B p.1.2) :=
      (hBm.indicator hJ).comp measurable_fst.snd
    have h₃ : Measurable (fun p : (Space × Space) × Space ↦ J.indicator C p.2) :=
      (hCm.indicator hJ).comp measurable_snd
    exact (((h₁.mul (hBm.comp measurable_fst.snd)).mul (hCm.comp measurable_snd)).add
      (((hAm.comp measurable_fst.fst).mul h₂).mul (hCm.comp measurable_snd))).add
        (((hAm.comp measurable_fst.fst).mul (hBm.comp measurable_fst.snd)).mul h₃)
  have hi₁ := ((hAi.indicator hJ).mul_prod hBi).mul_prod hCi
  have hi₂ := (hAi.mul_prod (hBi.indicator hJ)).mul_prod hCi
  have hi₃ := (hAi.mul_prod hBi).mul_prod (hCi.indicator hJ)
  have hTi : Integrable T ((μ.prod ν).prod τ) := (hi₁.add hi₂).add hi₃
  have hs : Measurable s := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  let e (p : (Space × Space) × Space) (y : Space) :=
    {y | y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G}.indicator (a p) y
  have he : Measurable (Function.uncurry e) :=
    ha.indicator
      (((measurable_snd.sub ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ))) hG).compl.union
        ((measurable_snd.add ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ))) hG).compl)
  have hbound (p y) : ‖e p y‖ ≤ D * T p := by
    by_cases hout : y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G
    · dsimp only [e]
      rw [indicator_of_mem (show y ∈ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
          y + (1 / 2 : ℝ) • s p ∉ G} from hout)]
      by_cases hshort : ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖ ≤ ρ / H
      · rw [hflat p y hshort hout, norm_zero]
        exact mul_nonneg hD (hT₀ p)
      apply (hdom p y).trans
      apply mul_le_mul_of_nonneg_left _ hD
      rcases three_shifts_large p.1.1 p.1.2 p.2 (lt_of_not_ge hshort) with h | h | h
      · change p.1.1 ∈ J at h
        dsimp only [T]
        rw [indicator_of_mem h]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hA _)
          (indicator_nonneg (fun z _ ↦ hB z) _)) (hC _)) |>.trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hA _) (hB _))
            (indicator_nonneg (fun z _ ↦ hC z) _)))
      · change p.1.2 ∈ J at h
        dsimp only [T]
        rw [indicator_of_mem h]
        exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg
          (indicator_nonneg (fun z _ ↦ hA z) _) (hB _)) (hC _))).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hA _) (hB _))
            (indicator_nonneg (fun z _ ↦ hC z) _)))
      · change p.2 ∈ J at h
        dsimp only [T]
        rw [indicator_of_mem h]
        exact le_add_of_nonneg_left (add_nonneg
          (mul_nonneg (mul_nonneg (indicator_nonneg (fun z _ ↦ hA z) _) (hB _)) (hC _))
          (mul_nonneg (mul_nonneg (hA _) (indicator_nonneg (fun z _ ↦ hB z) _)) (hC _)))
    · dsimp only [e]
      rw [indicator_of_notMem (show y ∉ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
          y + (1 / 2 : ℝ) • s p ∉ G} from hout), norm_zero]
      exact mul_nonneg hD (hT₀ p)
  have hm := (he.comp (measurable_snd.prodMk
    (measurable_fst.sub ((hs.comp measurable_snd).const_smul (1 / 2 : ℝ))))).mul
      (hu.comp (measurable_fst.sub (hs.comp measurable_snd)))
  obtain ⟨_, hv, hnorm⟩ := memLp_integral_of_norm_le_parametric_shift
    (K := fun x p ↦ e p (x - (1 / 2 : ℝ) • s p) * u (x - s p)) hs hm
    (measurable_const.mul hT) (hTi.const_mul D) (fun p ↦ mul_nonneg hD (hT₀ p)) hu hui
    (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbound p _) (norm_nonneg _))
  refine ⟨hv, hnorm.trans_eq ?_⟩
  congr 1
  change (∫ p, D * T p ∂((μ.prod ν).prod τ)) = _
  rw [integral_const_mul]
  congr 1
  have hadd₁ := integral_add (hi₁.add hi₂) hi₃
  have hadd₂ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at hadd₁ hadd₂
  dsimp only [T]
  rw [hadd₁, hadd₂, integral_prod_mul (fun z : Space × Space ↦ J.indicator A z.1 * B z.2) C,
    integral_prod_mul (fun z : Space × Space ↦ A z.1 * J.indicator B z.2) C,
    integral_prod_mul (fun z : Space × Space ↦ A z.1 * B z.2) (J.indicator C),
    integral_prod_mul (J.indicator A) B, integral_prod_mul A (J.indicator B),
    integral_prod_mul A B, integral_indicator hJ, integral_indicator hJ, integral_indicator hJ]


/-- The exterior cutoff-insertion defect of the actual scaled Poisson
amplitude can only use a triple of shifts with one length at least
`ρ/(3H)`. The adjoining constant plateaus include the identity atom. -/
theorem level_gap_large_shift_of_poisson_insertion
    {H ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) {G : Set Space}
    {q f χ : Space → Space → ℂ}
    (hflat : ∀ x ∉ G, ∃ c : ℂ, ∀ z t, ‖t - x‖ ≤ 2 * (ρ / H) →
      q z t = if z = 0 then c else 0)
    (p : Space × Space) (z y : Space)
    (hx : y - (1 / 2 : ℝ) • (p.1 + p.2 + z) ∉ G ∨
      y + (1 / 2 : ℝ) • (p.1 + p.2 + z) ∉ G)
    (hne : weylPairCutoffProductRemainder (levelScaledWeylPoissonAmplitude H q f) χ p z y ≠ 0) :
    (ρ / 3) / H ≤ ‖p.1‖ ∨ (ρ / 3) / H ≤ ‖p.2‖ ∨ (ρ / 3) / H ≤ ‖z‖ := by
  apply three_shifts_large
  apply lt_of_not_ge
  intro hs
  exact hne (weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer
    (fun x h p' _t ht ↦ levelScaledWeylPoissonAmplitude_eq_zero_of_plateau_buffer
      (div_pos hρ hH) ht (hflat x h) p') p z y hs hx)

private theorem midpoint_scaled_norm_le {H R : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hR : 0 ≤ R) {x y : Space} {d : ℝ}
    (hx : H * ‖x‖ ≤ R) (hd : ‖y - x‖ ≤ d) :
    1 + H * ‖y‖ ≤ (1 + R) * (1 + d) := by
  have hdy := (norm_add_le (y - x) x)
  rw [sub_add_cancel] at hdy
  have h := mul_le_mul_of_nonneg_left (hdy.trans (add_le_add hd le_rfl)) hH
  have hd₀ := (norm_nonneg _).trans hd
  nlinarith only [h, hx, mul_le_of_le_one_left hd₀ hH₁, mul_nonneg hR hd₀]

/-- In either ordering of a compact factor and a degree-two factor,
the compact midpoint controls the differential midpoint. The bound
separates into low shift weights for integration. -/
theorem norm_level_gap_compact_quadratic_mul_le
    {H R A B : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {q f : Space → ℂ} (hq : ∀ y, ‖q y‖ ≤ A)
    (hs : ∀ y, q y ≠ 0 → H * ‖y‖ ≤ R)
    (hf : ∀ y, ‖f y‖ ≤ B * (1 + H * ‖y‖) ^ 2)
    (p z x y : Space) (hxy : ‖y - x‖ ≤ ‖p‖ + ‖z‖) :
    ‖q x * f y‖ ≤ (1 + R) ^ 2 * (A * (1 + ‖p‖) ^ 5 * (B * (1 + ‖z‖) ^ 5)) := by
  by_cases hq₀ : q x = 0
  · rw [hq₀, zero_mul, norm_zero]
    positivity
  have ht : 1 + H * ‖y‖ ≤ (1 + R) * ((1 + ‖p‖) * (1 + ‖z‖)) := by
    refine (midpoint_scaled_norm_le hH hH₁ hR (hs x hq₀) hxy).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (norm_nonneg p) (norm_nonneg z)]
  have hp (w : Space) : (1 + ‖w‖) ^ 2 ≤ (1 + ‖w‖) ^ 5 :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg w)) (by decide)
  rw [norm_mul]
  calc
    _ ≤ A * (B * ((1 + R) * ((1 + ‖p‖) * (1 + ‖z‖))) ^ 2) :=
      mul_le_mul (hq _) ((hf _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ht 2) hB)) (norm_nonneg _) hA
    _ = ((1 + R) ^ 2 * (A * B)) * ((1 + ‖p‖) ^ 2 * (1 + ‖z‖) ^ 2) := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ ((1 + R) ^ 2 * (A * B)) * ((1 + ‖p‖) ^ 5 * (1 + ‖z‖) ^ 5) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp p) (hp z) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

/-- An operator bound of order `2n+20` gives the stage density after two
weights and up to fourteen reciprocal powers. -/
theorem level_gap_product_tail_reweight
    {n loss : ℕ} {levels : Finset ℕ} (hcard : levels.card = n) (hloss : loss ≤ 14)
    {H F₀ F G C D : ℝ} {K Δ : ℕ → ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hG : F₀ ≤ G) (hD : 0 ≤ D)
    (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {w dw U u v : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    (hu : norm₂ u ≤ annularTailMass w dw U)
    (hv : norm₂ v ≤ D * H ^ (2 * n + 20) * norm₂ u) :
    Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹ *
        (norm₂ v * annularTailMass w dw U) ≤
      8 * D * H ^ 2 * (annularTailX levels K Δ F₀ C H w dw ^ 2 +
        annularTailY levels K Δ F₀ C H U ^ 2) := by
  have hM := lpNorm_nonneg.trans hu
  have hquad := annular_tail_weighted_quadratic hloss hH hsmall hF hG hΔ hw hdw hU
  rw [hcard] at hquad
  calc
    _ ≤ Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹ *
        ((D * H ^ (2 * n + 20) * annularTailMass w dw U) * annularTailMass w dw U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hv.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hM) (by positivity)
    _ = D * (Real.exp (-F) * Real.exp (-G) * H ^ (2 * n + 20) *
        (H ^ loss)⁻¹ * annularTailMass w dw U ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hquad hD).trans_eq (by ring)


/-- The true Hill generator entry has a degree-two frequency bound with
the full atomic row at zero, including the potential and the upper entry. -/
theorem norm_annular_hill_matrix_kernel_le (H V₀ : ℝ) (hH : 0 ≤ H)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (q η : Space) (i j : Fin 2) :
    ‖(annularHillMatrixKernel H V₀ g₀ g₁).amplitude q η i j‖ ≤
      (if q = 0 then 1 + |V₀| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
        else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) q‖) * (1 + H * ‖η‖) ^ 2 := by
  let T := 2 * Real.pi
  have hT : 0 ≤ T := Real.two_pi_pos.le
  have hcoord (k : Fin 3) : |H * (T • η) k| ≤ T * (H * ‖η‖) := by
    rw [abs_mul, abs_of_nonneg hH]
    have hk : |(T • η) k| ≤ ‖T • η‖ := PiLp.norm_apply_le (T • η) k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT] at hk
    exact (mul_le_mul_of_nonneg_left hk hH).trans_eq (by ring)
  have hmon (k l : Fin 3) :
      ‖((H * (T • η) k : ℝ) : ℂ) * ((H * (T • η) l : ℝ) : ℂ)‖ ≤
        T ^ 2 * (1 + H * ‖η‖) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := mul_le_mul (hcoord k) (hcoord l) (abs_nonneg _) (by positivity)
    refine h.trans ?_
    rw [← sq, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)
  have hsum (g : Fin 3 → Fin 3 → ℂ) :
      ‖∑ k : Fin 3, ∑ l : Fin 3, ((H * (T • η) k : ℝ) : ℂ) *
        ((H * (T • η) l : ℝ) : ℂ) * g k l‖ ≤
        (T ^ 2 * ∑ k, ∑ l, ‖g k l‖) * (1 + H * ‖η‖) ^ 2 := by
    calc
      _ ≤ ∑ k : Fin 3, ∑ l : Fin 3,
          ‖((H * (T • η) k : ℝ) : ℂ) * ((H * (T • η) l : ℝ) : ℂ) * g k l‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, (T ^ 2 * (1 + H * ‖η‖) ^ 2) * ‖g k l‖ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hmon k l) (norm_nonneg _)
      _ = _ := by simp only [← Finset.mul_sum]; ring
  have hone : 1 ≤ (1 + H * ‖η‖) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg _)))
  have hconst : 0 ≤ 1 + |V₀| + T ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖ := by positivity
  by_cases hq : q = 0
  · have hlow : ‖-(∑ k : Fin 3, ∑ l : Fin 3,
        g₀ k l * ((H * (T • η) k : ℝ) : ℂ) * ((H * (T • η) l : ℝ) : ℂ) + (V₀ : ℂ))‖ ≤
        (1 + |V₀| + T ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖) * (1 + H * ‖η‖) ^ 2 := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have he (k l : Fin 3) : g₀ k l * ((H * (T • η) k : ℝ) : ℂ) * ((H * (T • η) l : ℝ) : ℂ) =
          ((H * (T • η) k : ℝ) : ℂ) * ((H * (T • η) l : ℝ) : ℂ) * g₀ k l := by ring
      simp_rw [he]
      have hv := le_mul_of_one_le_right (abs_nonneg V₀) hone
      nlinarith only [hsum g₀, hv, hone]
    fin_cases i <;> fin_cases j <;>
      simp only [annularHillMatrixKernel, Matrix.of_apply, hq, ite_true]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hconst (sq_nonneg _)
    · change ‖(1 : ℂ)‖ ≤ _
      rw [norm_one]
      have hh : 1 ≤ 1 + |V₀| + T ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖ := by
        have hs₀ : 0 ≤ T ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖ := by positivity
        linarith only [hs₀, abs_nonneg V₀]
      exact hone.trans (le_mul_of_one_le_left (sq_nonneg _) hh)
    · exact hlow
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hconst (sq_nonneg _)
  · have hn : 0 ≤ T ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) q‖ := by positivity
    fin_cases i <;> fin_cases j <;>
      simp only [annularHillMatrixKernel, Matrix.of_apply, hq, ite_false]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hn (sq_nonneg _)
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hn (sq_nonneg _)
    · change ‖-(∑ k : Fin 3, ∑ l : Fin 3, ((H * (T • η) k : ℝ) : ℂ) *
          ((H * (T • η) l : ℝ) : ℂ) * 𝓕 (g₁ k l) q)‖ ≤ _
      rw [norm_neg]
      exact hsum (fun k l ↦ 𝓕 (g₁ k l) q)
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hn (sq_nonneg _)

/-- The scalar ordered Hill product and its common-midpoint term both
retain the generator atom and pay for the quadratic generator from the
compact cutoff midpoint. -/
theorem norm_level_gap_ordered_hill_defect_le
    {H R : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hR : 0 ≤ R)
    (V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (i j : Fin 2) {q : Space → Space → ℂ} {A : Space → ℝ}
    (hA : ∀ v, 0 ≤ A v) (hq : ∀ v y, ‖q v y‖ ≤ A v)
    (hs : ∀ v y, q v y ≠ 0 → H * ‖y‖ ≤ R) (p z y : Space) :
    let f := fun v η ↦ (annularHillMatrixKernel H V₀ g₀ g₁).amplitude v η i j
    let B := if z = 0 then 1 + |V₀| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
      else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) z‖
    let W := 2 * (1 + R) ^ 2 * (A p * (1 + ‖p‖) ^ 5 * (B * (1 + ‖z‖) ^ 5))
    ‖weylComposeAmplitude q f p z y - q p y * f z y‖ ≤ W ∧
      ‖weylComposeAmplitude f q z p y - f z y * q p y‖ ≤ W := by
  intro f B W
  have hB : 0 ≤ B := by
    dsimp only [B]
    split <;> positivity
  have hb := norm_level_gap_compact_quadratic_mul_le hH hH₁ hR (hA p) hB
    (hq p) (hs p) (fun η ↦ norm_annular_hill_matrix_kernel_le H V₀ hH g₀ g₁ z η i j) p z
  have hmid : ‖y - y‖ ≤ ‖p‖ + ‖z‖ := by rw [sub_self, norm_zero]; positivity
  have hd₁ : ‖(y - (1 / 2 : ℝ) • p) - (y + (1 / 2 : ℝ) • z)‖ ≤ ‖p‖ + ‖z‖ := by
    rw [show (y - (1 / 2 : ℝ) • p) - (y + (1 / 2 : ℝ) • z) =
      -((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • z) by abel, norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith only [norm_nonneg p, norm_nonneg z]
  have hd₂ : ‖(y + (1 / 2 : ℝ) • p) - (y - (1 / 2 : ℝ) • z)‖ ≤ ‖p‖ + ‖z‖ := by
    rw [show (y + (1 / 2 : ℝ) • p) - (y - (1 / 2 : ℝ) • z) =
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • z by abel]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith only [norm_nonneg p, norm_nonneg z]
  constructor
  · rw [weylComposeAmplitude]
    exact (norm_sub_le _ _).trans ((add_le_add (hb _ _ hd₁) (hb y y hmid)).trans_eq (by dsimp only [W]; ring))
  · rw [weylComposeAmplitude, mul_comm (f z _), mul_comm (f z y)]
    exact (norm_sub_le _ _).trans ((add_le_add (hb _ _ hd₂) (hb y y hmid)).trans_eq (by dsimp only [W]; ring))

/-- The genuine Poisson insertion defect vanishes at an exterior endpoint
for short total shift. This is the support premise of the triple-shift
exterior estimate. -/
theorem level_gap_poisson_insertion_short_shift_zero
    {H ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) {G : Set Space}
    {q f χ : Space → Space → ℂ}
    (hflat : ∀ x ∉ G, ∃ c : ℂ, ∀ z t, ‖t - x‖ ≤ 2 * (ρ / H) →
      q z t = if z = 0 then c else 0)
    (p : (Space × Space) × Space) (y : Space)
    (hs : ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖ ≤ ρ / H)
    (hx : y - (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G ∨
      y + (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G) :
    weylPairCutoffProductRemainder (levelScaledWeylPoissonAmplitude H q f) χ p.1 p.2 y = 0 :=
  weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer
    (fun x h p' _t ht ↦ levelScaledWeylPoissonAmplitude_eq_zero_of_plateau_buffer
      (div_pos hρ hH) ht (hflat x h) p') p.1 p.2 y hs hx


/-- Fubini's three single-tail terms give a fixed stage constant once the
low moments and the three tail constants have been fixed. -/
theorem level_gap_three_tail_stage_constant {H D L₁ L₂ L₃ T₁ T₂ T₃ a b c a' b' c' : ℝ}
    (n : ℕ) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (h₁ : a ≤ L₁) (h₂ : b ≤ L₂) (h₃ : c ≤ L₃)
    (ht₁ : a' ≤ T₁ * H ^ (2 * n + 20)) (ht₂ : b' ≤ T₂ * H ^ (2 * n + 20))
    (ht₃ : c' ≤ T₃ * H ^ (2 * n + 20)) :
    D * (a' * b * c + a * b' * c + a * b * c') ≤
      (D * (T₁ * L₂ * L₃ + L₁ * T₂ * L₃ + L₁ * L₂ * T₃)) * H ^ (2 * n + 20) := by
  have h₁' := ha'.trans ht₁
  have h₂' := hb'.trans ht₂
  have hL₁ := ha.trans h₁
  have hL₂ := hb.trans h₂
  have h₁₂ := mul_le_mul ht₁ h₂ hb h₁'
  have h₂₂ := mul_le_mul h₁ ht₂ hb' hL₁
  have h₃₂ := mul_le_mul h₁ h₂ hb hL₁
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul h₁₂ h₃ hc (mul_nonneg h₁' hL₂))
    (mul_le_mul h₂₂ h₃ hc (mul_nonneg hL₁ h₂')))
    (mul_le_mul h₃₂ ht₃ hc' (mul_nonneg hL₁ hL₂))) hD).trans_eq ?_
  ring

/-- The actual Poisson cutoff insertion has exterior norm controlled
by three single large-shift tails. The local frequency window suffices for
the differentiated factor, including a Hill entry of degree two. -/
theorem level_gap_poisson_insertion_exterior
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [SFinite τ]
    {H ρ R : ℝ} (hH : 0 < H) (hρ : 0 < ρ) {G : Set Space} (hG : MeasurableSet G)
    {q f χ : Space → Space → ℂ} {A B C : Space → ℝ}
    (hflat : ∀ x ∉ G, ∃ c : ℂ, ∀ z t, ‖t - x‖ ≤ 2 * (ρ / H) →
      q z t = if z = 0 then c else 0)
    (hq : ∀ z y, H * ‖y‖ > R → q z y = 0)
    (hq₀ : ∀ z y, ‖q z y‖ ≤ A z) (hq₁ : ∀ z y, ‖fderiv ℝ (q z) y‖ ≤ A z * H)
    (hf₀ : ∀ z y, H * ‖y‖ ≤ R → ‖f z y‖ ≤ B z)
    (hf₁ : ∀ z y, H * ‖y‖ ≤ R → ‖fderiv ℝ (f z) y‖ ≤ B z * H)
    (hχ : ∀ z y, ‖χ z y‖ ≤ C z)
    (ha : Measurable (Function.uncurry (fun p : (Space × Space) × Space ↦
      weylPairCutoffProductRemainder (levelScaledWeylPoissonAmplitude H q f) χ p.1 p.2)))
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hC : ∀ x, 0 ≤ C x)
    {u : Space → ℂ} (hu : Measurable u) (hui : MemLp u 2 volume)
    (n : ℕ) {L₁ L₂ L₃ T₁ T₂ T₃ : ℝ} :
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    let U₁ := fun z ↦ A z * (1 + ‖z‖) ^ 5
    let U₂ := fun z ↦ B z * (1 + ‖z‖) ^ 5
    let U₃ := fun z ↦ C z * (1 + ‖z‖) ^ 5
    Integrable U₁ μ → Integrable U₂ ν → Integrable U₃ τ →
    (∫ z, U₁ z ∂μ) ≤ L₁ → (∫ z, U₂ z ∂ν) ≤ L₂ → (∫ z, U₃ z ∂τ) ≤ L₃ →
    (∫ z in J, U₁ z ∂μ) ≤ T₁ * H ^ (2 * n + 20) →
    (∫ z in J, U₂ z ∂ν) ≤ T₂ * H ^ (2 * n + 20) →
    (∫ z in J, U₃ z ∂τ) ≤ T₃ * H ^ (2 * n + 20) →
    let s := fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2
    let v := levelMidpointShiftIntegral ((μ.prod ν).prod τ) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G}.indicator
        (weylPairCutoffProductRemainder (levelScaledWeylPoissonAmplitude H q f) χ p.1 p.2)) u
    MemLp v 2 volume ∧
      norm₂ v ≤ (2 * (T₁ * L₂ * L₃ + L₁ * T₂ * L₃ + L₁ * L₂ * T₃)) *
        H ^ (2 * n + 20) * norm₂ u := by
  intro J U₁ U₂ U₃ hi₁ hi₂ hi₃ h₁ h₂ h₃ ht₁ ht₂ ht₃ s v
  have hm : Measurable (fun z : Space ↦ (1 + ‖z‖) ^ 5) :=
    (measurable_const.add continuous_norm.measurable).pow_const 5
  have hn₁ (z) : 0 ≤ U₁ z := mul_nonneg (hA z) (by positivity)
  have hn₂ (z) : 0 ≤ U₂ z := mul_nonneg (hB z) (by positivity)
  have hn₃ (z) : 0 ≤ U₃ z := mul_nonneg (hC z) (by positivity)
  have hp (p : Space × Space) (y : Space) :=
    norm_levelScaledWeylPoissonAmplitude_le_of_frequency_window (p := p) (y := y)
      (q := fun _ ↦ q p.1) (f := fun _ ↦ f p.2) hH (hA p.1) (hB p.2)
      (fun _ t ↦ hq p.1 t) (fun _ t ↦ hq₀ p.1 t) (fun _ t ↦ hq₁ p.1 t)
      (fun _ t ↦ hf₀ p.2 t) (fun _ t ↦ hf₁ p.2 t)
  have hdom (p : (Space × Space) × Space) (y : Space) :
      ‖weylPairCutoffProductRemainder (levelScaledWeylPoissonAmplitude H q f) χ p.1 p.2 y‖ ≤
        2 * (U₁ p.1.1 * U₂ p.1.2 * U₃ p.2) := by
    let c := A p.1.1 * B p.1.2 * (‖p.1.1‖ + ‖p.1.2‖)
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (hA _) (hB _)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmult (x t : Space) :
        ‖levelScaledWeylPoissonAmplitude H q f p.1 x * χ p.2 t‖ ≤ c * C p.2 := by
      rw [norm_mul]
      exact mul_le_mul (hp p.1 x) (hχ p.2 t) (norm_nonneg _) hc
    refine (norm_sub_le _ _).trans ((add_le_add (hmult _ _) (hmult _ _)).trans ?_)
    have hpow (z : Space) : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 5 := by
      conv_lhs => rw [← pow_one (1 + ‖z‖)]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide)
    have hs₀ : ‖p.1.1‖ + ‖p.1.2‖ ≤
        (1 + ‖p.1.1‖) * (1 + ‖p.1.2‖) := by
      nlinarith only [mul_nonneg (norm_nonneg p.1.1) (norm_nonneg p.1.2)]
    have hs₁ := hs₀.trans (mul_le_mul (hpow p.1.1) (hpow p.1.2) (by positivity) (by positivity))
    have hs₂ := le_mul_of_one_le_right (by positivity : 0 ≤ (1 + ‖p.1.1‖) ^ 5 *
      (1 + ‖p.1.2‖) ^ 5) (one_le_pow₀ (n := 5) (le_add_of_nonneg_right (norm_nonneg p.2)))
    calc
      _ = (2 * A p.1.1 * B p.1.2 * C p.2) * (‖p.1.1‖ + ‖p.1.2‖) := by dsimp only [c]; ring
      _ ≤ (2 * A p.1.1 * B p.1.2 * C p.2) *
          (((1 + ‖p.1.1‖) ^ 5 * (1 + ‖p.1.2‖) ^ 5) * (1 + ‖p.2‖) ^ 5) :=
        mul_le_mul_of_nonneg_left (hs₁.trans hs₂) (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (hA _)) (hB _)) (hC _))
      _ = _ := by dsimp only [U₁, U₂, U₃]; ring
  obtain ⟨hv, hb⟩ := level_gap_three_shift_exterior_bound (H := H) (ρ := ρ)
    (by norm_num : (0 : ℝ) ≤ 2) hG ha (hAm.mul hm) (hBm.mul hm) (hCm.mul hm)
    hn₁ hn₂ hn₃ hi₁ hi₂ hi₃ hdom (level_gap_poisson_insertion_short_shift_zero hH hρ hflat) hu hui
  refine ⟨hv, hb.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  exact level_gap_three_tail_stage_constant n (by norm_num)
    (integral_nonneg hn₁) (integral_nonneg hn₂) (integral_nonneg hn₃)
    (integral_nonneg hn₁) (integral_nonneg hn₂) (integral_nonneg hn₃)
    h₁ h₂ h₃ ht₁ ht₂ ht₃


/-- In a two-factor product, the two actual shifted midpoints and their
common midpoint lie within the total shift length of either endpoint.
A compact factor with a buffer therefore removes all short exterior
terms, whether the differential factor occurs on the left or the right. -/
theorem level_gap_ordered_defect_eq_zero_of_buffer
    {q f : Space → Space → ℂ} {G : Set Space} {r : ℝ}
    (hbuffer : ∀ x ∉ G, ∀ z t, ‖t - x‖ ≤ r → q z t = 0)
    (p z y : Space) (hs : ‖p‖ + ‖z‖ ≤ r)
    (hx : y - (1 / 2 : ℝ) • (p + z) ∉ G ∨ y + (1 / 2 : ℝ) • (p + z) ∉ G) :
    weylComposeAmplitude q f p z y - q p y * f z y = 0 ∧
      weylComposeAmplitude f q z p y - f z y * q p y = 0 := by
  obtain ⟨x, hox, hxe⟩ : ∃ x, x ∉ G ∧
      (x = y - (1 / 2 : ℝ) • (p + z) ∨ x = y + (1 / 2 : ℝ) • (p + z)) := by
    rcases hx with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hmid : ‖y - x‖ ≤ (‖p‖ + ‖z‖) / 2 := by
    have hh : ‖(1 / 2 : ℝ) • (p + z)‖ ≤ (‖p‖ + ‖z‖) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [norm_add_le p z]
    rcases hxe with rfl | rfl
    · rw [show y - (y - (1 / 2 : ℝ) • (p + z)) = (1 / 2 : ℝ) • (p + z) by abel]
      exact hh
    · rw [show y - (y + (1 / 2 : ℝ) • (p + z)) = -((1 / 2 : ℝ) • (p + z)) by abel,
        norm_neg]
      exact hh
  have hplus : ‖y + (1 / 2 : ℝ) • z - x‖ ≤ r := by
    rw [show y + (1 / 2 : ℝ) • z - x = (y - x) + (1 / 2 : ℝ) • z by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hmid, hs, norm_nonneg p]
  have hminus : ‖y - (1 / 2 : ℝ) • z - x‖ ≤ r := by
    rw [show y - (1 / 2 : ℝ) • z - x = (y - x) - (1 / 2 : ℝ) • z by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hmid, hs, norm_nonneg p]
  have hz := hbuffer x hox p y (by linarith only [hmid, hs, norm_nonneg p, norm_nonneg z])
  simp only [weylComposeAmplitude, hbuffer x hox p _ hplus, hbuffer x hox p _ hminus,
    hz, mul_zero, zero_mul, sub_self, and_self]

/-- The direct transition exterior uses the same stage-dependent spatial
order as the product calculation. Its squared norm includes the
reciprocal second-order factor before reweighting. -/
theorem annular_transition_exterior_stage_square {S₀ : Set Space} (hS : IsCompact S₀)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ},
      levels.card = n → 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * (2 * n + 29) : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ j ≤ 2 * (2 * n + 29), ∀ y z,
        ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ B * H ^ (-((2 * n + 29 : ℕ) : ℤ))) →
      ∀ {w dw U : Space → ℂ}, Measurable w → Measurable dw → Measurable U →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      let E := annularTransitionExterior H K₀ C₀ q
      (Real.exp (-F) * (H ^ 2)⁻¹ * (norm₂ (E w) + norm₂ (E dw) + norm₂ (E U))) ^ 2 ≤
        8 * (D * B) ^ 2 * (H ^ 2 *
          (annularTailX levels K Δ F₀ C H w dw ^ 2 + annularTailY levels K Δ F₀ C H U ^ 2)) :=
  annularTransitionExterior_reweight_square hS hK₀ hC₀ (by omega)


/-- The ordered two-factor exterior has the two single-tail terms. This
is the three-shift estimate with a unit atom as the third factor. -/
theorem level_gap_two_shift_exterior_bound
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H ρ D : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hD : 0 ≤ D)
    {G : Set Space} (hG : MeasurableSet G)
    {a : Space × Space → Space → ℂ} (ha : Measurable (Function.uncurry a))
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (hAi : Integrable A μ) (hBi : Integrable B ν)
    (hdom : ∀ p y, ‖a p y‖ ≤ D * (A p.1 * B p.2))
    (hflat : ∀ p y, ‖p.1‖ + ‖p.2‖ ≤ ρ / H →
      (y - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨ y + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) → a p y = 0)
    {u : Space → ℂ} (hu : Measurable u) (hui : MemLp u 2 volume) :
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    let s := fun p : Space × Space ↦ p.1 + p.2
    let v := levelMidpointShiftIntegral (μ.prod ν) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G}.indicator (a p)) u
    MemLp v 2 volume ∧
      norm₂ v ≤ D * ((∫ z in J, A z ∂μ) * (∫ z, B z ∂ν) +
        (∫ z, A z ∂μ) * (∫ z in J, B z ∂ν)) * norm₂ u := by
  intro J s v
  let C : Space → ℝ := ({0} : Set Space).indicator (fun _ ↦ 1)
  have hCm : Measurable C := measurable_const.indicator (measurableSet_singleton 0)
  have hC : ∀ z, 0 ≤ C z := fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hCi : Integrable C (Measure.dirac 0) := integrable_dirac (by simp [C])
  let aa (p : (Space × Space) × Space) (y : Space) := ({0} : Set Space).indicator (fun _ ↦ a p.1 y) p.2
  have ha' : Measurable (Function.uncurry aa) := by
    exact (ha.comp (measurable_fst.fst.prodMk measurable_snd)).indicator
      (measurable_fst.snd (measurableSet_singleton 0))
  have hdom' (p : (Space × Space) × Space) (y : Space) :
      ‖aa p y‖ ≤ D * (A p.1.1 * B p.1.2 * C p.2) := by
    by_cases h : p.2 = 0
    · simpa only [aa, C, indicator_of_mem (show p.2 ∈ ({0} : Set Space) from h), mul_one]
        using hdom p.1 y
    · simp only [aa, C, indicator_of_notMem (show p.2 ∉ ({0} : Set Space) from h),
        mul_zero, norm_zero, le_refl]
  have hflat' (p : (Space × Space) × Space) (y : Space)
      (hh : ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖ ≤ ρ / H)
      (hx : y - (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G ∨
        y + (1 / 2 : ℝ) • (p.1.1 + p.1.2 + p.2) ∉ G) : aa p y = 0 := by
    by_cases h : p.2 = 0
    · simp only [h, add_zero, norm_zero] at hh hx
      simpa only [aa, indicator_of_mem (show p.2 ∈ ({0} : Set Space) from h)] using hflat p.1 y hh hx
    · exact indicator_of_notMem (show p.2 ∉ ({0} : Set Space) from h) _
  let ss (p : (Space × Space) × Space) := p.1.1 + p.1.2 + p.2
  let vv := levelMidpointShiftIntegral ((μ.prod ν).prod (Measure.dirac 0)) ss
    (fun p ↦ {y | y - (1 / 2 : ℝ) • ss p ∉ G ∨ y + (1 / 2 : ℝ) • ss p ∉ G}.indicator (aa p)) u
  have hEq : vv = v := by
    funext x
    unfold vv v levelMidpointShiftIntegral
    have hmap : Measurable (fun p : Space × Space ↦ (p, (0 : Space))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac, integral_map hmap.aemeasurable]
    · simp only [ss, s, add_zero, aa,
        indicator_of_mem (show (0 : Space) ∈ ({0} : Set Space) from rfl)]
    · apply Measurable.aestronglyMeasurable
      have hm : Measurable ss := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
      have hy : Measurable (fun p ↦ x - (1 / 2 : ℝ) • ss p) :=
        measurable_const.sub (hm.const_smul (1 / 2 : ℝ))
      exact ((ha'.comp (measurable_id.prodMk hy)).indicator
        (((hy.sub (hm.const_smul (1 / 2 : ℝ))) hG).compl.union
          ((hy.add (hm.const_smul (1 / 2 : ℝ))) hG).compl)).mul (hu.comp (measurable_const.sub hm))
  have hJ : MeasurableSet J := measurableSet_le measurable_const continuous_norm.measurable
  have hJ₀ : (0 : Space) ∉ J := by
    change ¬ (ρ / 3) / H ≤ ‖(0 : Space)‖
    rw [norm_zero]
    exact not_le.mpr (div_pos (div_pos hρ (by norm_num)) hH)
  have hC₀ : (∫ z, C z ∂Measure.dirac 0) = 1 := by rw [integral_dirac]; simp [C]
  have hCJ : (∫ z in J, C z ∂Measure.dirac 0) = 0 := by
    rw [← integral_indicator hJ, integral_dirac, indicator_of_notMem hJ₀]
  obtain ⟨hv, hb⟩ := level_gap_three_shift_exterior_bound (H := H) (ρ := ρ)
    hD hG ha' hAm hBm hCm hA hB hC hAi hBi hCi hdom' hflat' hu hui
  change MemLp vv 2 volume at hv
  change norm₂ vv ≤ D * (
    (∫ z in J, A z ∂μ) * (∫ z, B z ∂ν) * (∫ z, C z ∂Measure.dirac 0) +
    (∫ z, A z ∂μ) * (∫ z in J, B z ∂ν) * (∫ z, C z ∂Measure.dirac 0) +
    (∫ z, A z ∂μ) * (∫ z, B z ∂ν) * (∫ z in J, C z ∂Measure.dirac 0)) * norm₂ u at hb
  rw [hEq] at hv hb
  exact ⟨hv, by simpa only [hC₀, hCJ, mul_one, mul_zero, add_zero] using hb⟩


/-- Each ordered Hill defect has an exterior operator of stage order
`2n+20`, with a common constant for the two orderings. The Hill measure
in both cases is the full volume-plus-atom measure. -/
theorem level_gap_ordered_hill_exterior
    {μ : Measure Space} [SFinite μ] {H ρ R : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hR : 0 ≤ R)
    {G : Set Space} (hG : MeasurableSet G)
    (V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (i j : Fin 2) (reverse : Bool)
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hqM : Measurable (Function.uncurry q)) (hAm : Measurable A)
    (hA : ∀ z, 0 ≤ A z) (hq : ∀ z y, ‖q z y‖ ≤ A z)
    (hs : ∀ z y, q z y ≠ 0 → H * ‖y‖ ≤ R)
    (hbuffer : ∀ x ∉ G, ∀ z t, ‖t - x‖ ≤ ρ / H → q z t = 0)
    {u : Space → ℂ} (hu : Measurable u) (hui : MemLp u 2 volume)
    (n : ℕ) {L₁ L₂ T₁ T₂ : ℝ} :
    let f := fun z η ↦ (annularHillMatrixKernel H V₀ g₀ g₁).amplitude z η i j
    Measurable (Function.uncurry f) →
    let B := fun z ↦
      if z = 0 then 1 + |V₀| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
      else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) z‖
    let P := fun z ↦ A z * (1 + ‖z‖) ^ 5
    let Q := fun z ↦ B z * (1 + ‖z‖) ^ 5
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    Integrable P μ → Integrable Q Σ →
    (∫ z, P z ∂μ) ≤ L₁ → (∫ z, Q z ∂Σ) ≤ L₂ →
    (∫ z in J, P z ∂μ) ≤ T₁ * H ^ (2 * n + 20) →
    (∫ z in J, Q z ∂Σ) ≤ T₂ * H ^ (2 * n + 20) →
    let a : Space × Space → Space → ℂ := fun p y ↦
      if reverse then weylComposeAmplitude f q p.2 p.1 y - f p.2 y * q p.1 y
      else weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y
    let s := fun p : Space × Space ↦ p.1 + p.2
    let v := levelMidpointShiftIntegral (μ.prod Σ) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G}.indicator (a p)) u
    MemLp v 2 volume ∧
      norm₂ v ≤ (2 * (1 + R) ^ 2 * (T₁ * L₂ + L₁ * T₂)) * H ^ (2 * n + 20) * norm₂ u := by
  intro f hfM B P Q J hPi hQi hL₁ hL₂ hT₁ hT₂ a s v
  let D := 2 * (1 + R) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB (z : Space) : 0 ≤ B z := by dsimp only [B]; split <;> positivity
  have hBm : Measurable B := by
    apply Measurable.ite (measurableSet_singleton 0) measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun l _ ↦ (𝓕 (g₁ k l)).continuous.measurable.norm)
  have hm : Measurable (fun z : Space ↦ (1 + ‖z‖) ^ 5) :=
    (measurable_const.add continuous_norm.measurable).pow_const 5
  have hP₀ (z : Space) : 0 ≤ P z := mul_nonneg (hA z) (by positivity)
  have hQ₀ (z : Space) : 0 ≤ Q z := mul_nonneg (hB z) (by positivity)
  have h₁ : Measurable (fun p : (Space × Space) × Space ↦ p.1.1) := measurable_fst.fst
  have h₂ : Measurable (fun p : (Space × Space) × Space ↦ p.1.2) := measurable_fst.snd
  have hy : Measurable (fun p : (Space × Space) × Space ↦ p.2) := measurable_snd
  have ha : Measurable (Function.uncurry a) := by
    cases reverse
    · exact ((hqM.comp (h₁.prodMk (hy.add (h₂.const_smul (1 / 2 : ℝ))))).mul
        (hfM.comp (h₂.prodMk (hy.sub (h₁.const_smul (1 / 2 : ℝ)))))).sub
        ((hqM.comp (h₁.prodMk hy)).mul (hfM.comp (h₂.prodMk hy)))
    · exact ((hfM.comp (h₂.prodMk (hy.add (h₁.const_smul (1 / 2 : ℝ))))).mul
        (hqM.comp (h₁.prodMk (hy.sub (h₂.const_smul (1 / 2 : ℝ)))))).sub
        ((hfM.comp (h₂.prodMk hy)).mul (hqM.comp (h₁.prodMk hy)))
  have hdom (p : Space × Space) (y : Space) : ‖a p y‖ ≤ D * (P p.1 * Q p.2) := by
    have hb := norm_level_gap_ordered_hill_defect_le hH.le hH₁ hR V₀ g₀ g₁ i j hA hq hs p.1 p.2 y
    cases reverse
    · exact hb.1
    · exact hb.2
  have hflat (p : Space × Space) (y : Space) (hsmall : ‖p.1‖ + ‖p.2‖ ≤ ρ / H)
      (hx : y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G) : a p y = 0 := by
    have hz := level_gap_ordered_defect_eq_zero_of_buffer (f := f) hbuffer p.1 p.2 y hsmall hx
    cases reverse
    · exact hz.1
    · exact hz.2
  obtain ⟨hv, hb⟩ := level_gap_two_shift_exterior_bound hH hρ hD hG ha
    (hAm.mul hm) (hBm.mul hm) hP₀ hQ₀ hPi hQi hdom hflat hu hui
  have hPb := (integral_nonneg hP₀).trans hL₁
  refine ⟨hv, hb.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  calc
    _ ≤ D * ((T₁ * H ^ (2 * n + 20)) * L₂ + L₁ * (T₂ * H ^ (2 * n + 20))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hT₁ hL₂ (integral_nonneg hQ₀) ((integral_nonneg hP₀).trans hT₁))
        (mul_le_mul hL₁ hT₂ (integral_nonneg hQ₀) hPb)) hD
    _ = _ := by dsimp only [D]; ring


/-- A coefficient with a fixed support and the uniform and half-scale jet
bounds supplies low and high Fourier constants on the whole time tail.
Both constants are chosen before any activation time. -/
theorem GraphAdjointGlobalJets.exists_level_gap_stage_fourier_moments
    {s₀ ρ : ℝ} {H : ℝ → ℝ} {W : ℝ × Space → ℝ} {K : Set Space}
    (hρ : 0 < ρ) (hK : IsCompact K) (hKo : ∀ s x, x ∉ K → W (s, x) = 0)
    (hH : ∀ s > s₀, H s ∈ Ioc (0 : ℝ) 1)
    (hlo : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 7 W)
    (hhi : GraphAdjointGlobalJets s₀ (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ W) (n : ℕ) :
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ s > s₀,
      let v := 𝓕 (fun x : Space ↦ (W (s, x) : ℂ))
      Integrable (fun q ↦ (1 + ‖q‖) ^ 5 * ‖v q‖) volume ∧
      (∫ q, (1 + ‖q‖) ^ 5 * ‖v q‖) ≤ L ∧
      (∫ q in {q : Space | (ρ / 3) / H s ≤ ‖q‖}, (1 + ‖q‖) ^ 5 * ‖v q‖) ≤
        T * H s ^ (2 * n + 20) := by
  obtain ⟨L, hL, hlo'⟩ := hlo.exists_uniform_fourier_shift_moments hK hKo
  obtain ⟨_, T, _, hT, hhi'⟩ := hhi.exists_fourier_shift_bounds hK hKo hH
  refine ⟨2 ^ 5 * L 5, 2 ^ 5 * (T (4 * n + 52) / (ρ / 3) ^ (4 * n + 47)),
    mul_nonneg (by positivity) (hL 5), mul_nonneg (by positivity)
      (div_nonneg (hT _) (by positivity)), ?_⟩
  intro s hs v
  obtain ⟨hi, hb⟩ := hlo' 5 (by norm_num) s hs
  obtain ⟨_, hj, hc⟩ := hhi' s hs (4 * n + 52)
  have hw (q : Space) : 1 + ‖q‖ ≤ 2 * japaneseBracket q := by
    linarith only [one_le_japaneseBracket q, norm_le_japaneseBracket q]
  have hd (q : Space) :
      (1 + ‖q‖) ^ 5 * ‖v q‖ ≤ 2 ^ 5 * (japaneseBracket q ^ 5 * ‖v q‖) := by
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hw q) 5) (norm_nonneg _)
  have hp : Continuous (fun q : Space ↦ (japaneseBracket q ^ 5)⁻¹) :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 5).inv₀
      (fun q ↦ pow_ne_zero _ (japaneseBracket_pos q).ne')
  have hvM : AEStronglyMeasurable (fun q ↦ ‖v q‖) volume := by
    refine (hi.1.mul hp.aestronglyMeasurable).congr (.of_forall fun q ↦ ?_)
    change japaneseBracket q ^ 5 * ‖v q‖ * (japaneseBracket q ^ 5)⁻¹ = ‖v q‖
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos q).ne'), one_mul]
  have hwM : Measurable (fun q : Space ↦ (1 + ‖q‖) ^ 5) :=
    (measurable_const.add continuous_norm.measurable).pow_const 5
  have hvI : Integrable (fun q ↦ (1 + ‖q‖) ^ 5 * ‖v q‖) volume :=
    (hi.const_mul (2 ^ 5)).mono' (hwM.aestronglyMeasurable.mul hvM) (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hd q)
  refine ⟨hvI, ?_, graph_level_fourier_stage_tail (hH s hs).1 hρ n hi hj ?_⟩
  · exact (integral_mono hvI (hi.const_mul _) hd).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hb (by positivity)))
  · simpa only [show 4 * n + 52 + 2 = 4 * n + 54 by omega] using hc


/-- The low moment includes the complete exterior atom. The high tail
equals the tail of the continuous density because the threshold is positive. -/
theorem level_gap_atomic_fifth_moment {v : Space → ℝ} {E H ρ : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ)
    (hi : Integrable (fun z ↦ v z * (1 + ‖z‖) ^ 5) volume) :
    let A := fun z : Space ↦ (if z = 0 then E else v z) * (1 + ‖z‖) ^ 5
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    Integrable A Σ ∧
      (∫ z, A z ∂Σ) = (∫ z, v z * (1 + ‖z‖) ^ 5) + E ∧
      (∫ z in J, A z ∂Σ) = ∫ z in J, v z * (1 + ‖z‖) ^ 5 := by
  classical
  intro A J
  have hne : ∀ᵐ z : Space ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hcongr : (fun z ↦ v z * (1 + ‖z‖) ^ 5) =ᵐ[volume] A := by
    filter_upwards [hne] with z hz
    simp only [A, hz, ite_false]
  have hvol := hi.congr hcongr
  have hdir : Integrable A (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  have hJ₀ : (0 : Space) ∉ J := by
    change ¬ (ρ / 3) / H ≤ ‖(0 : Space)‖
    rw [norm_zero]
    exact not_le.mpr (div_pos (div_pos hρ (by norm_num)) hH)
  refine ⟨hvol.add_measure hdir, ?_, ?_⟩
  · rw [integral_add_measure hvol hdir, integral_congr_ae hcongr.symm, integral_dirac]
    simp [A]
  · rw [Measure.restrict_add, integral_add_measure hvol.integrableOn hdir.integrableOn,
      restrict_dirac, ite_eq_right hJ₀]
    rw [integral_zero_measure, add_zero]
    exact integral_congr_ae (ae_restrict_of_ae hcongr.symm)


/-- A stage-`n` separated product also has the squared one-weight
estimate after paying the reciprocal second-order factor. -/
theorem level_gap_product_tail_reweight_square
    {n : ℕ} {levels : Finset ℕ} (hcard : levels.card = n)
    {H F₀ F C D : ℝ} {K Δ : ℕ → ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hD : 0 ≤ D)
    (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {w dw U u v : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    (hu : norm₂ u ≤ annularTailMass w dw U)
    (hv : norm₂ v ≤ D * H ^ (2 * n + 20) * norm₂ u) :
    (Real.exp (-F) * (H ^ 2)⁻¹ * norm₂ v) ^ 2 ≤
      8 * D ^ 2 * (H ^ 2 * (annularTailX levels K Δ F₀ C H w dw ^ 2 +
        annularTailY levels K Δ F₀ C H U ^ 2)) := by
  let X := annularTailX levels K Δ F₀ C H w dw
  let Y := annularTailY levels K Δ F₀ C H U
  let M := annularTailMass w dw U
  have hM : 0 ≤ M := lpNorm_nonneg.trans hu
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hp : (H ^ 2)⁻¹ * H ^ (2 * n + 20) ≤ H ^ (n + 3) := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hH 2), ← pow_add]
    exact pow_le_pow_of_le_one hH.le hH₁ (by omega)
  have hmass := (annular_tail_reweight 1 hH hsmall hF hΔ hw hdw hU).2.2.2
  rw [hcard] at hmass
  have hreweighted : Real.exp (-F) * (H ^ 2)⁻¹ * norm₂ v ≤ 2 * D * H * (X + Y) := by
    calc
      _ ≤ Real.exp (-F) * (H ^ 2)⁻¹ * (D * H ^ (2 * n + 20) * M) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
          (by positivity)
      _ = (D * Real.exp (-F) * M) * ((H ^ 2)⁻¹ * H ^ (2 * n + 20)) := by ring
      _ ≤ (D * Real.exp (-F) * M) * H ^ (n + 3) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = D * (Real.exp (-F) * H ^ (n + 2 + 1) * M) := by
        rw [show n + 2 + 1 = n + 3 by omega]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmass hD).trans_eq (by rw [pow_one]; ring)
  calc
    _ ≤ (2 * D * H * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) lpNorm_nonneg) hreweighted 2
    _ = (4 * D ^ 2 * H ^ 2) * (X + Y) ^ 2 := by ring
    _ ≤ (4 * D ^ 2 * H ^ 2) * (2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)]) (by positivity)
    _ = _ := by ring

end NLW
