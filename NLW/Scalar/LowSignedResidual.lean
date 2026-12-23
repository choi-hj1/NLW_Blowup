module

public import NLW.Scalar.LowPhysicalForcingAssembly

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated Weyl products for the low signed residual

The estimates retain every coefficient shift, including those of the left
localization and of the inverse frame. The time measure enters only through
the norm of the input.
-/

public section

open Filter MeasureTheory
open scoped ContDiff NNReal Topology

namespace NLW

/-- Two scaled frequency plateaus with a positive margin cannot both be
active along a shift path shorter than the margin divided by the scale. -/
theorem scaled_frequency_gap_le_shift {lam : Space → ℝ} {H a b S : ℝ} {x y : Space}
    (hlam : LipschitzWith 1 lam) (hH : 0 < H)
    (hx : H * lam x ≤ a) (hy : b ≤ H * lam y) (hxy : ‖y - x‖ ≤ S) :
    (b - a) / H ≤ S := by
  have hd := hlam.dist_le_mul y x
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hd
  apply (div_le_iff₀ hH).2
  calc
    b - a ≤ H * lam y - H * lam x := sub_le_sub hy hx
    _ = (lam y - lam x) * H := by ring
    _ ≤ S * H := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hd.trans hxy)) hH.le

/-- For two ordered Weyl factors supported on opposite sides of a
scaled frequency gap, the exact product kernel vanishes at small shifts. -/
theorem weyl_composeAmplitude_eq_zero_of_scaled_frequency_gap {q f : Space → Space → ℂ}
    {lam : Space → ℝ} {H a b : ℝ} {x z w : Space}
    (hlam : LipschitzWith 1 lam) (hH : 0 < H)
    (hq : ∀ z ξ, q z ξ ≠ 0 → H * lam ξ ≤ a)
    (hf : ∀ w ξ, f w ξ ≠ 0 → b ≤ H * lam ξ)
    (hshift : ‖z‖ + ‖w‖ < (b - a) / H) :
    weylComposeAmplitude q f z w (x - (1 / 2 : ℝ) • (z + w)) = 0 := by
  let ξq := x - (1 / 2 : ℝ) • (z + w) + (1 / 2 : ℝ) • w
  let ξf := x - (1 / 2 : ℝ) • (z + w) - (1 / 2 : ℝ) • z
  change q z ξq * f w ξf = 0
  by_contra hn
  have hqz : q z ξq ≠ 0 := fun hz ↦ hn (by rw [hz, zero_mul])
  have hfw : f w ξf ≠ 0 := fun hw ↦ hn (by rw [hw, mul_zero])
  have hd : ‖ξf - ξq‖ ≤ ‖z‖ + ‖w‖ := by
    have he : ξf - ξq = -((1 / 2 : ℝ) • (z + w)) := by
      dsimp only [ξq, ξf]
      rw [smul_add]
      abel
    rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * (‖z‖ + ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le z w) (by norm_num)
      _ ≤ _ := by linarith only [norm_nonneg z, norm_nonneg w]
  exact (not_lt_of_ge (scaled_frequency_gap_le_shift hlam hH (hq _ _ hqz)
    (hf _ _ hfw) hd)) hshift

/-- A chain of independent shifts with a positive scaled frequency gap
has an interval-independent spacetime operator bound. This applies to
forcing inputs controlled only in square norm. -/
theorem memLp_low_signed_measure_product_tail {ι : Type*} [Fintype ι]
    {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {τ : Measure ℝ} [SFinite τ] {H : ℝ → ℝ} {h c C : ℝ}
    {u : ℝ × Space → ℂ} {K : (ℝ × Space) × (ι → Space) → ℂ} {d m : ℕ}
    (hh : 0 ≤ h) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : ∀ᵐ a ∂τ, 0 < H a ∧ H a ≤ h)
    (hK : Measurable K) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hM : ∀ i, Integrable (fun z ↦ japaneseBracket z ^ (d + m)) (μ i))
    (hs : ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < c / H a → K ((a, x), z) = 0)
    (hdom : ∀ᵐ a ∂τ, ∀ x z, ‖K ((a, x), z)‖ ≤
      (C * (1 + totalShiftSize z) ^ d) * ‖u (a, x - ∑ i, z i)‖) :
    let E := fun ax ↦ ∫ z, K (ax, z) ∂(Measure.pi μ)
    let M := ((Fintype.card ι : ℝ) + 1) ^ (d + m) *
      ∏ i, ∫ z, japaneseBracket z ^ (d + m) ∂(μ i)
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤ (C * ((h / c) ^ m * M)) * lpNorm u 2 (τ.prod volume) := by
  intro E M
  have hM₀ : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun z ↦
      pow_nonneg (japaneseBracket_pos z).le _)
  have hhc : 0 ≤ h / c := div_nonneg hh hc.le
  apply spacetime_memLp_two_of_slice_bound
    (mul_nonneg hC (mul_nonneg (pow_nonneg hhc _) hM₀)) hu₂
    hK.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hH, hs, hdom] with a ha hsa hda
  intro hua
  have ht := memLp_lowCarrier_measure_product_tail (K := fun x z ↦ K ((a, x), z))
    ha.1 hc hC
    (hK.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd))
    (hu.comp measurable_prodMk_left) hua hM hsa hda
  refine ⟨ht.2.1, ht.2.2.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg ha.1.le hc.le) (div_le_div_of_nonneg_right ha.2 hc.le) _) hM₀) hC

/-- Spending at least one additional shift moment makes a separated
product converge strongly to zero for any bounded family of inputs. -/
theorem tendsto_low_signed_measure_product_tail {ι : Type*} [Fintype ι]
    {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {τ : Measure ℝ} [SFinite τ] {H : ℕ → ℝ → ℝ} {h : ℕ → ℝ} {c C B : ℝ}
    {u : ℕ → ℝ × Space → ℂ} {K : ℕ → (ℝ × Space) × (ι → Space) → ℂ} {d m : ℕ}
    (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0)) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : m ≠ 0) (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n)
    (hK : ∀ n, Measurable (K n)) (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (huB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hM : ∀ i, Integrable (fun z ↦ japaneseBracket z ^ (d + m)) (μ i))
    (hs : ∀ n, ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < c / H n a → K n ((a, x), z) = 0)
    (hdom : ∀ n, ∀ᵐ a ∂τ, ∀ x z, ‖K n ((a, x), z)‖ ≤
      (C * (1 + totalShiftSize z) ^ d) * ‖u n (a, x - ∑ i, z i)‖) :
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi μ)
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro E
  let M := ((Fintype.card ι : ℝ) + 1) ^ (d + m) *
    ∏ i, ∫ z, japaneseBracket z ^ (d + m) ∂(μ i)
  have hM₀ : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun z ↦
      pow_nonneg (japaneseBracket_pos z).le _)
  have hb n := memLp_low_signed_measure_product_tail (hh n) hc hC (hH n)
    (hK n) (hu n) (hu₂ n) hM (hs n) (hdom n)
  refine ⟨fun n ↦ (hb n).1, squeeze_zero (g := fun n ↦ C * ((h n / c) ^ m * M) * B)
    (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hb n).2.trans (mul_le_mul_of_nonneg_left
      (huB n) (mul_nonneg hC (mul_nonneg (pow_nonneg (div_nonneg (hh n) hc.le) _) hM₀)))) ?_⟩
  have hh' : Tendsto (fun n ↦ (h n / c) ^ m) atTop (𝓝 0) := by
    simpa only [zero_div, zero_pow hm] using (hlim.div_const c).pow m
  simpa only [zero_mul, mul_zero] using ((hh'.mul_const M).const_mul C).mul_const B


local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Synthesis of the order-one part of the two physical carrier rows.
The common-midpoint powers are synthesized before applying the inverse frame. -/
theorem low_physical_principal_rows_symbol {ν : Measure Space} [IsFiniteMeasure ν]
    {q : Space → Space → ℂ} {y ξ : Space} {freq : ℝ}
    (hq : weylShiftSymbol ν q y ξ = (freq : ℂ))
    (P g : ℝ → ℝ) (α E H θ : ℝ) :
    let ell := α * P θ
    let sq := weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * q z.2 x) y ξ
    let cb := ∫ z : Fin 3 → Space, radianPhase y (∑ i, z i) *
      weylCubeMidpointProduct q ξ (z 0) (z 1) (z 2) 0 ∂(Measure.pi fun _ ↦ ν)
    !![((H * ell * g θ / E : ℝ) : ℂ) * sq,
       weylShiftSymbol ν q y ξ + ((H ^ 2 * ell ^ 2 / E : ℝ) : ℂ) * cb;
       ((-(g θ ^ 2 / E) : ℝ) : ℂ) * weylShiftSymbol ν q y ξ,
       ((-(H * ell * g θ / E) : ℝ) : ℂ) * sq] =
      (freq • smallHillReducedGenerator P g α E (H * freq) θ).map Complex.ofReal := by
  dsimp only
  rw [low_carrier_square_principal_symbol, integral_weylCube_principal_symbol]
  change !![_, _ + _ * (weylShiftSymbol ν q y ξ) ^ 3; _, _] = _
  rw [hq, frequency_mul_smallHillReducedGenerator]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]

/-- The physical principal rows cancel against the fast frame
derivative and the signed generators on the frame plateau. -/
theorem exists_low_physical_signed_plateau_cancellation :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let E := smallHillEnergy p P g
      let M := smallHillPeriodMatrix p hPc hgc
      let R := oscillatorRegularHillFrame p hPc hgc
      ∀ {ν : Measure Space} [IsFiniteMeasure ν] {q : Space → Space → ℂ} {y ξ : Space}
        {χ : ℝ → ℝ} {θ H freq r₁ δ c drift : ℝ},
        weylShiftSymbol ν q y ξ = (freq : ℂ) →
        H * freq ∈ Set.Icc 0 (1 / 8) → H ≠ 0 →
        χ =ᶠ[𝓝 (H * freq)] (fun _ ↦ 1) →
        let k := H * freq
        let T := fun (s x : ℝ) ↦ (R (s, x))⁻¹
        let Q := χ k • T θ k
        let ell := oscillatorAlpha p * P θ
        let sq := weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * q z.2 x) y ξ
        let cb := ∫ z : Fin 3 → Space, radianPhase y (∑ i, z i) *
          weylCubeMidpointProduct q ξ (z 0) (z 1) (z 2) 0 ∂(Measure.pi fun _ ↦ ν)
        let A : Mat := !![((H * ell * g θ / E : ℝ) : ℂ) * sq,
          weylShiftSymbol ν q y ξ + ((H ^ 2 * ell ^ 2 / E : ℝ) : ℂ) * cb;
          ((-(g θ ^ 2 / E) : ℝ) : ℂ) * weylShiftSymbol ν q y ξ,
          ((-(H * ell * g θ / E) : ℝ) : ℂ) * sq]
        let C : Mat := Matrix.diagonal ![(↑(r₁ - c - δ / 2) : ℂ), ↑(-c + δ / 2)]
        let D : Mat := Matrix.diagonal ![
          (lowWeylGenerator drift freq (smallBlochPhaseDivided M k) 1 : ℂ) * Complex.I,
          (lowWeylGenerator drift freq (smallBlochPhaseDivided M k) (-1) : ℂ) * Complex.I]
        H⁻¹ • (χ k • deriv (fun s ↦ T s k) θ) + Q * A +
          χ k • (((r₁ - δ) * k) • deriv (T θ) k) + Q * C -
          ((drift : ℂ) * Complex.I) • Q + D * Q =
            lowSignedWeylCorrection R θ k r₁ δ c * Q := by
  obtain ⟨p₀, h⟩ := exists_low_signed_weyl_plateau_symbol_identity
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg hP₀ he ha hPc hgc E M R ν inst q y ξ χ θ H freq r₁ δ c drift
    hq hk hH hχ k T Q ell sq cb A C D
  have hA : A = freq • (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map
      Complex.ofReal := by
    calc
      A = (freq • smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map
          Complex.ofReal := low_physical_principal_rows_symbol hq P g (oscillatorAlpha p) E H θ
      _ = _ := Matrix.map_smul Complex.ofReal freq
        (fun a ↦ by simp only [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]) _
  rw [hA]
  exact h hp ho hP hg hP₀ he ha (drift := drift) hk hH rfl hχ

/-- A metric cutoff vanishing at every spatial point of an angular
covector also vanishes in the shift amplitude, including at its atom. -/
theorem lowSignedWeylFrameAmplitude_eq_zero_of_cutoff
    {p : ℕ} {P g χ : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {θ H : ℝ} {lam : Space → Space → ℝ} {ext : Space → ℝ} {ξ : Space}
    (hc : ∀ y, χ (H * lam y ξ) = 0) (he : χ (H * ext ξ) = 0)
    (i j : Fin 2) (z : Space) :
    lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j z ξ = 0 := by
  have hb : oscillatorLowWeylFrameSymbol p hP hg χ θ H (fun _ ↦ ext) 0 ξ = 0 := by
    rw [oscillatorLowWeylFrameSymbol, he, zero_smul]
  have ha (y : Space) : oscillatorLowWeylFrameSymbol p hP hg χ θ H lam y ξ = 0 := by
    rw [oscillatorLowWeylFrameSymbol, hc, zero_smul]
  have hz : (fun y ↦ oscillatorLowWeylFrameSymbol p hP hg χ θ H lam y ξ i j -
      oscillatorLowWeylFrameSymbol p hP hg χ θ H (fun _ ↦ ext) 0 ξ i j) =
        (0 : Space → ℂ) := by
    funext y
    simp only [hb, ha, Matrix.zero_apply, sub_zero, Pi.zero_apply]
  unfold lowSignedWeylFrameAmplitude highSignedShiftAmplitude signedAtomShiftAmplitude
    windowSpatialFourier
  dsimp only
  rw [hz]
  simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero, hb, Matrix.zero_apply,
    ite_self]

/-- A metric inverse-frame cutoff supported below a fixed metric frequency
inherits an angular support bound through the lower comparability estimate.
The exterior symbol obeys the same comparability estimate. -/
theorem lowSignedWeylFrameAmplitude_eq_zero_of_scaled_bracket
    {p : ℕ} {P g χ : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {θ H M K : ℝ} {lam : Space → Space → ℝ} {ext : Space → ℝ}
    (hH : 0 ≤ H) (hM : 0 < M) (hc : ∀ s, K < s → χ s = 0)
    (hmetric : ∀ y ξ, japaneseBracket ξ ≤ M * lam y ξ)
    (hext : ∀ ξ, japaneseBracket ξ ≤ M * ext ξ)
    {ξ : Space} (hξ : M * K < H * japaneseBracket ξ) (i j : Fin 2) (z : Space) :
    lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j z ξ = 0 := by
  have hscale {l : ℝ} (hl : japaneseBracket ξ ≤ M * l) : K < H * l := by
    apply lt_of_mul_lt_mul_left _ hM.le
    calc
      M * K < H * japaneseBracket ξ := hξ
      _ ≤ H * (M * l) := mul_le_mul_of_nonneg_left hl hH
      _ = M * (H * l) := by ring
  exact lowSignedWeylFrameAmplitude_eq_zero_of_cutoff hP hg
    (fun y ↦ hc _ (hscale (hmetric y ξ))) (hc _ (hscale (hext ξ))) i j z

/-- The common inverse-frame measure supplies seven absolute shift
moments for the cutoff transition estimates. -/
theorem integrable_highSignedShiftMeasure_bracket_pow_seven :
    Integrable (fun z ↦ japaneseBracket z ^ (7 : ℕ)) highSignedShiftMeasure := by
  have hp : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
  refine integrable_highSignedShiftMeasure_moment.mono'
    (lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [weylPairMoment, hp, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
  exact pow_le_pow_left₀ (japaneseBracket_pos z).le (by linarith [japaneseBracket_pos z]) _

/-- The moving-projection velocity forcing decays after any entry of the
actual signed frame. The support margin is in the reference bracket and
the estimate uses only the square norm of the unprojected velocity. -/
theorem tendsto_low_signed_weyl_velocity_cutoff_error
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [IsFiniteMeasure σ]
    {p : ℕ} {P g χ χframe : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {K kmax M A B δ : ℝ} {Lip : ℝ≥0} {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {d : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (i j : Fin 2) (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith Lip χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hM : 0 < M) (hA : 0 ≤ A) (hgap : M * kmax ≤ K / 2)
    (hframe : ∀ s, kmax < s → χframe s = 0)
    (hmetric : ∀ n a y ξ, japaneseBracket ξ ≤ M * lam n a y ξ)
    (hext : ∀ n a ξ, japaneseBracket ξ ≤ M * ext n a ξ)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hσ : Integrable (fun z ↦ japaneseBracket z ^ (4 : ℕ)) σ)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < carrierScale (h n) δ a ∧
      carrierScale (h n) δ a ≤ h n ∧ carrierScale (h n) δ a ≤ 1)
    (hd : ∀ n a z x, ‖d n a z x‖ ≤ japaneseBracket x)
    (hdm : ∀ n, Measurable (fun t : (ℝ × Space) × Space ↦ d n t.1.1 t.1.2 t.2))
    (hvm : ∀ n, Measurable (Function.uncurry (v n)))
    (hv₂ : ∀ n, MemLp (Function.uncurry (v n)) 2 (τ.prod volume))
    (hvB : ∀ n, lpNorm (Function.uncurry (v n)) 2 (τ.prod volume) ≤ B) :
    let Q := fun n a ↦ lowSignedWeylFrameAmplitude p hP hg χframe (θ n a)
      (carrierScale (h n) δ a) (lam n a) (ext n a) i j
    let F := fun n ↦ lowVelocityCutoffError σ χ (h n) δ (d n) (v n)
    (∀ n, Measurable (fun t : (ℝ × Space) × Space ↦ Q n t.1.1 t.1.2 t.2)) →
    (∀ n a z x, ‖Q n a z x‖ ≤ A) →
    let E := fun n ↦ timeWeylShiftIntegral highSignedShiftMeasure
      (fun t ↦ Q n t.1 t.2.1 t.2.2) (F n)
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro Q F hQm hQ E
  let A' := A + 1
  have hA' : 0 < A' := by dsimp only [A']; linarith
  let q := fun n a z x ↦ A'⁻¹ • Q n a z x
  have hqm (n : ℕ) : Measurable (fun t : (ℝ × Space) × Space ↦ q n t.1.1 t.1.2 t.2) :=
    (hQm n).const_smul (A'⁻¹ : ℝ)
  have hqb (n a z x) : ‖q n a z x‖ ≤ 1 := by
    change ‖A'⁻¹ • Q n a z x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA'.le), ← div_eq_inv_mul]
    exact (div_le_one hA').2 ((hQ n a z x).trans (by dsimp only [A']; linarith))
  have hqs (n a z x) (hx : K / 2 < carrierScale (h n) δ a * japaneseBracket x) :
      q n a z x = 0 := by
    have hn : 0 ≤ carrierScale (h n) δ a := mul_nonneg (hh₀ n) (Real.exp_pos _).le
    change A'⁻¹ • Q n a z x = 0
    rw [show Q n a z x = 0 from lowSignedWeylFrameAmplitude_eq_zero_of_scaled_bracket
      hP hg hn hM hframe (hmetric n a) (hext n a) (hgap.trans_lt hx) i j z, smul_zero]
  have hκ : Integrable (fun z ↦ japaneseBracket z ^ (5 : ℕ)) highSignedShiftMeasure :=
    integrable_japaneseBracket_pow_of_le integrable_highSignedShiftMeasure_bracket_pow_seven
      (by decide)
  obtain ⟨_, _, hm, ht⟩ := low_physical_velocity_transition_bounds
    (p := q) hK hχ hLip hone hzero hh hh₀ hκ hσ hH hqs hqb hd hqm hdm hvm hv₂ hvB
  let W := fun n ↦ timeWeylShiftIntegral highSignedShiftMeasure
    (fun t ↦ q n t.1 t.2.1 t.2.2) (F n)
  have hEW (n : ℕ) : E n = A' • W n := by
    funext ax
    simp only [E, W, Pi.smul_apply, timeWeylShiftIntegral, weylShiftIntegral, q]
    rw [← integral_smul]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      dsimp only
      rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hA'.ne', one_smul]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hEW]
    exact (hm n).const_smul A'
  · simp_rw [hEW, lpNorm_const_smul]
    simpa only [mul_zero] using ht.const_mul (‖A'‖₊ : ℝ)

/-- The inner and outer metric plateaus permit forward-frame reconstruction
in the principal symbol of a left-localized order-zero product. -/
theorem low_signed_nested_plateau_forward_symbol
    {Q C R : Mat} {k : ℝ} {χ χinner χouter : ℝ → ℝ}
    (hR : R.det ≠ 0)
    (hi : Q ≠ 0 → χinner k = 1)
    (ho : χinner k ≠ 0 → χouter k = 1)
    (hf : χouter k ≠ 0 → χ k = 1) :
    Q * C * ((χinner k * χouter k) • R) * (χ k • R⁻¹) = Q * C := by
  by_cases hQ : Q = 0
  · simp only [hQ, Matrix.zero_mul]
  have h₁ : χinner k = 1 := hi hQ
  have h₂ : χouter k = 1 := ho (h₁.symm ▸ one_ne_zero)
  have h₃ : χ k = 1 := hf (h₂.symm ▸ one_ne_zero)
  rw [h₁, h₂, h₃, mul_one, one_smul, one_smul, Matrix.mul_assoc (Q * C),
    Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR), Matrix.mul_one]


/-- The quadratic midpoint remainder after a physical inverse-frame entry
and an order-one factor has an interval-independent norm bound and
vanishing order-zero left localization. -/
theorem low_signed_physical_frame_pair_remainder_bounds
    {ν σ : Measure Space} [SFinite ν] [SFinite σ] {τ : Measure ℝ} [SFinite τ]
    {p : ℕ} {P g χ : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (i j : Fin 2)
    {θ H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {u : ℕ → ℝ × Space → ℂ} {f : ℕ → ℝ → Space → Space → ℂ}
    {s : ℕ → ℝ × Space × Space → ℂ} {A : Space → ℝ} {C : ℝ}
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hC : 0 ≤ C)
    (hs : ∀ n, Measurable (s n))
    (hA : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂σ, ∀ x, ‖s n (a, z, x)‖ ≤ A z)
    (hAi : Integrable A σ) (hA₀ : ∀ z, 0 ≤ A z) :
    let q := fun n a ↦ lowSignedWeylFrameAmplitude p hP hg χ (θ n a) (H n a)
      (lam n a) (ext n a) i j
    (∀ n, Measurable (Function.uncurry (fun a ↦
      Function.uncurry (weylPairRemainderAmplitude (q n a) (f n a))))) →
    (∀ n, ∀ᵐ a ∂τ, ∃ (hq : WeylAmplitudeBounds (q n a) 0)
        (hf : WeylAmplitudeBounds (f n a) 1),
        ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
          ((∫ z, weylPairMoment (-1) (-1) z ∂highSignedShiftMeasure) *
            ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C) →
    let E := fun n ↦ lowWeylPairRemainder highSignedShiftMeasure ν (q n) (f n) (u n)
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      (∃ B : ℝ, ∀ n, lpNorm (E n) 2 (τ.prod volume) ≤ B) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral σ (s n) (E n)) 2 (τ.prod volume))
        atTop (𝓝 0) := by
  intro q hm hb
  exact low_signed_weyl_pair_remainder_bounds (j := 0) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)
    integrable_highSignedShiftMeasure_moment hν hu hum hm hC hb hs hA hAi hA₀


/-- A Weyl factor supported strictly inside a Fourier plateau can act
on a bounded forcing family with decay under that plateau. Its action
on the complementary input pays one shift moment and one power of the
carrier scale. -/
theorem tendsto_low_signed_weyl_of_fourier_plateau
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [IsFiniteMeasure μ]
    {H : ℕ → ℝ → ℝ} {h : ℕ → ℝ} {a b B : ℝ}
    {q : ℕ → ℝ × Space × Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {m : ℕ → ℝ × Space → ℂ}
    (hab : a < b) (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0))
    (hH : ∀ n, ∀ᵐ t ∂τ, 0 < H n t ∧ H n t ≤ h n)
    (hq : ∀ n, Measurable (q n)) (hm : ∀ n, Measurable (m n))
    (hqb : ∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ 1)
    (hmb : ∀ n x, ‖m n x‖ ≤ 1) (hmb' : ∀ n x, ‖1 - m n x‖ ≤ 1)
    (hqs : ∀ n t z ξ, q n (t, z, ξ) ≠ 0 → H n t * japaneseBracket ξ ≤ a)
    (hms : ∀ n t ξ, H n t * japaneseBracket ξ < b → m n (t, ξ) = 1)
    (hi : Integrable (fun z : Space ↦ ‖z‖) μ)
    (hu : ∀ n, Measurable (u n)) (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (huB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hsmall : Tendsto (fun n ↦ lpNorm (m n * u n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    (∀ n, MemLp (timeWeylShiftIntegral μ (q n) (u n)) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral μ (q n) (u n)) 2 (τ.prod volume))
        atTop (𝓝 0) := by
  let v := fun n ↦ m n * u n
  let w := fun n ↦ (1 - m n) * u n
  let e := fun n (p : ℝ × Space × Space) ↦
    q n p * (1 - m n (p.1, p.2.2 - (1 / 2 : ℝ) • p.2.1))
  let L := fun n ↦ timeWeylShiftIntegral μ (q n)
  have hvm (n : ℕ) : Measurable (v n) := (hm n).mul (hu n)
  have hwm (n : ℕ) : Measurable (w n) := (measurable_const.sub (hm n)).mul (hu n)
  have hv₂ (n : ℕ) : MemLp (v n) 2 (τ.prod volume) :=
    (hu₂ n).mono (hvm n).aestronglyMeasurable (.of_forall fun x ↦ by
      simp only [v, Pi.mul_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmb n x))
  have hw₂ (n : ℕ) : MemLp (w n) 2 (τ.prod volume) :=
    (hu₂ n).mono (hwm n).aestronglyMeasurable (.of_forall fun x ↦ by
      simp only [w, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmb' n x))
  have he (n : ℕ) : Measurable (e n) := (hq n).mul
    (measurable_const.sub ((hm n).comp (by fun_prop)))
  let c := fun n ↦ h n / (2 * (b - a))
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (hh n) (by linarith)
  have hbound (n : ℕ) : ∀ᵐ t ∂τ, ∀ z ξ, ‖e n (t, z, ξ)‖ ≤ c n * ‖z‖ := by
    filter_upwards [hH n] with t ht z ξ
    by_cases hz : e n (t, z, ξ) = 0
    · rw [hz, norm_zero]
      exact mul_nonneg (hc n) (norm_nonneg _)
    have hqne : q n (t, z, ξ) ≠ 0 := fun heq ↦ hz (by simp only [e, heq, zero_mul])
    have hlarge : b ≤ H n t * japaneseBracket (ξ - (1 / 2 : ℝ) • z) := by
      by_contra! hlt
      exact hz (by simp only [e, hms n t _ hlt, sub_self, mul_zero])
    have hdist : ‖ξ - (1 / 2 : ℝ) • z - ξ‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      rw [show ξ - (1 / 2 : ℝ) • z - ξ = -((1 / 2 : ℝ) • z) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hgap := scaled_frequency_gap_le_shift lipschitzWith_japaneseBracket ht.1
      (hqs n t z ξ hqne) hlarge hdist
    have hhgap : b - a ≤ h n * ((1 / 2 : ℝ) * ‖z‖) :=
      ((div_le_iff₀ ht.1).mp hgap).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hz' : 1 ≤ c n * ‖z‖ := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * (b - a)), one_mul]
      linarith only [hhgap]
    refine le_trans ?_ hz'
    change ‖q n (t, z, ξ) * (1 - m n (t, ξ - (1 / 2 : ℝ) • z))‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hqb n t z ξ) (hmb' n _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hLe (n : ℕ) := memLp_low_signed_order_zero (μ := μ) (he n) (hu n) (hu₂ n)
    ((hbound n).mono fun _ ha ↦ .of_forall ha) (hi.const_mul (c n))
    (fun z ↦ mul_nonneg (hc n) (norm_nonneg z))
  have hLv (n : ℕ) := memLp_low_signed_order_zero (μ := μ) (hq n) (hvm n) (hv₂ n)
    (.of_forall fun t ↦ .of_forall (hqb n t)) (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hwe (n : ℕ) : L n (w n) = timeWeylShiftIntegral μ (e n) (u n) := by
    funext x
    unfold L timeWeylShiftIntegral weylShiftIntegral
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      have hx : x.2 - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x.2 - z := by module
      simp only [e, w, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, hx, mul_assoc]
  have hvt : Tendsto (fun n ↦ lpNorm (L n (v n)) 2 (τ.prod volume)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hLv n).2) ?_
    simpa only [mul_zero] using hsmall.const_mul (∫ _ : Space, (1 : ℝ) ∂μ)
  have hwt : Tendsto (fun n ↦ lpNorm (L n (w n)) 2 (τ.prod volume)) atTop (𝓝 0) := by
    have hI : 0 ≤ ∫ z : Space, ‖z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    refine squeeze_zero (g := fun n ↦ (c n * ∫ z : Space, ‖z‖ ∂μ) * B)
      (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ?_
    · rw [hwe]
      have hx := (hLe n).2
      rw [integral_const_mul] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left (huB n) (mul_nonneg (hc n) hI))
    · simpa only [c, zero_div, zero_mul] using
        ((hlim.div_const (2 * (b - a))).mul_const (∫ z : Space, ‖z‖ ∂μ)).mul_const B
  have hsum (n : ℕ) : v n + w n = u n := by
    funext x
    simp only [v, w, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    ring
  have heq (n : ℕ) : L n (u n) =ᵐ[τ.prod volume] L n (v n) + L n (w n) := by
    rw [← hsum n]
    exact ae_low_physical_left_add (hq n) (hqb n) (hvm n) (hwm n) (hv₂ n) (hw₂ n)
  have hwm' (n : ℕ) : MemLp (L n (w n)) 2 (τ.prod volume) := hwe n ▸ (hLe n).1
  obtain ⟨hmem, ht⟩ := memLp_add_and_tendsto_lpNorm_zero (fun n ↦ (hLv n).1) hwm' hvt hwt
  refine ⟨fun n ↦ (memLp_congr_ae (heq n)).mpr (hmem n), ?_⟩
  have hnorm (n : ℕ) : lpNorm (L n (u n)) 2 (τ.prod volume) =
      lpNorm (L n (v n) + L n (w n)) 2 (τ.prod volume) := by
    simp only [← toReal_eLpNorm, eLpNorm_congr_ae (heq n)]
  change Tendsto (fun n ↦ lpNorm (L n (v n) + L n (w n)) 2 (τ.prod volume))
    atTop (𝓝 0) at ht
  exact ht.congr' (.of_forall fun n ↦ (hnorm n).symm)

end NLW
