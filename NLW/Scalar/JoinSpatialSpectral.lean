module

public import NLW.Scalar.JoinRoughSpacetime
public import NLW.Scalar.JoinTestExpansion
public import NLW.Scalar.JoinTruncationSum
public import NLW.Scalar.TemporalPhysicalSum
public import NLW.Scalar.JoinCoefficientJets

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Spatial spectral pairings for the scalar join

The two spatial brackets act on the order-minus-one velocity and the
order-zero field. The Fourier profiles carry the powers of `2π` associated
with their ordered Cartesian derivatives.
-/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "Tests" => spacetimeTests Space
local notation "dx" => (volume : Measure Space)
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))

private theorem join_spectral_weight_measurable (s : ℤ) :
    Measurable (fun z : ST ↦ bw[s] z.2) :=
  (Complex.continuous_ofReal.comp (by
    simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (s : ℝ))).measurable.comp
    measurable_snd

private theorem join_spectral_weight_cancel (s : ℤ) (x : Space) :
    bw[-s] x * bw[s] x = 1 := by
  dsimp only
  rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos x).ne',
    neg_add_cancel, zpow_zero, Complex.ofReal_one]

private theorem join_spectral_integrable_test {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx))
    (f : Tests) :
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * v z) (ν.prod dx) := by
  refine ((memLp_joinSpacetimeFourierTest (-s) f).integrable_mul hv).congr (.of_forall fun z ↦ ?_)
  change (bw[-s] z.2 * joinSpacetimeFourierTest f z) * (bw[s] z.2 * v z) = _
  rw [mul_mul_mul_comm, join_spectral_weight_cancel, one_mul]

private theorem join_spectral_weighted_mul {ν : Measure ℝ} (s : ℤ) (n : ℕ)
    {p v : ST → ℂ} (hp : Measurable p)
    (hbound : ∀ z, ‖p z‖ ≤ japaneseBracket z.2 ^ n)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ bw[s - (n : ℤ)] z.2 * (p z * v z)) 2 (ν.prod dx) := by
  have h (z : ST) : bw[s - (n : ℤ)] z.2 * (p z * v z) =
      (bw[-(n : ℤ)] z.2 * p z) * (bw[s] z.2 * v z) := by
    dsimp only
    rw [sub_eq_neg_add, zpow_add₀ (japaneseBracket_pos z.2).ne', Complex.ofReal_mul]
    ring
  simp_rw [h]
  apply hv.norm.mono' (((join_spectral_weight_measurable (-(n : ℤ))).mul hp).aestronglyMeasurable.mul
    hv.aestronglyMeasurable)
  refine .of_forall fun z ↦ ?_
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos z.2) _).le, zpow_neg, zpow_natCast]
  have hpos := pow_pos (japaneseBracket_pos z.2) n
  calc
    _ ≤ ((japaneseBracket z.2 ^ n)⁻¹ * japaneseBracket z.2 ^ n) *
        (‖japaneseBracket z.2 ^ s‖ * ‖v z‖) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound z) (inv_nonneg.mpr hpos.le)) (by positivity)
    _ = _ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

private theorem join_spectral_weighted_convolution {ν : Measure ℝ} [SFinite ν] (s : ℤ)
    (a : ℝ → S) {v : ST → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable (fun z : ST ↦ a z.1 z.2) (ν.prod dx))
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment s (a t) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ a z.1 y * v (z.1, z.2 - y))) ∧
    MemLp (fun z ↦ bw[s] z.2 * complexConvolution (a z.1) (fun x ↦ v (z.1, x)) z.2)
      2 (ν.prod dx) := by
  have hvm : AEStronglyMeasurable v (ν.prod dx) := by
    refine ((join_spectral_weight_measurable (-s)).aestronglyMeasurable.mul
      hv.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
    change bw[-s] z.2 * (bw[s] z.2 * v z) = v z
    rw [← mul_assoc, join_spectral_weight_cancel, one_mul]
  have haint (t : ℝ) := integrable_backwardBesselMoment_schwartz s (a t)
  have hac (t : ℝ) : AEStronglyMeasurable (a t : Space → ℂ) dx :=
    (a t).continuous.aestronglyMeasurable
  have hslice : ∀ᵐ t ∂ν, MemLp (fun x ↦ bw[s] x * v (t, x)) 2 dx := by
    have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
    filter_upwards [hi.prod_right_ae, hv.aestronglyMeasurable.prodMk_left] with t ht hmeas
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 ht
  constructor
  · apply ae_integrable_temporal_convolution ha hvm
    filter_upwards [hslice] with t ht
    filter_upwards [(memLp_backwardBesselProductFourier s (hac t) (haint t) ht).1] with x hx
    refine (hx.const_mul (bw[-s] x)).congr (.of_forall fun y ↦ ?_)
    have hne := (zpow_pos (japaneseBracket_pos (x - y)) s).ne'
    change bw[-s] x * (a t y *
      ((japaneseBracket x ^ s / japaneseBracket (x - y) ^ s : ℝ) : ℂ) *
      (bw[s] (x - y) * v (t, x - y))) = _
    calc
      _ = (bw[-s] x *
          (((japaneseBracket x ^ s / japaneseBracket (x - y) ^ s : ℝ) : ℂ) *
            bw[s] (x - y))) * (a t y * v (t, x - y)) := by ring
      _ = _ := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hne, join_spectral_weight_cancel, one_mul]
  apply (spacetime_memLp_two_of_slice_bound (C := 2 ^ s.natAbs * M)
    (mul_nonneg (pow_nonneg zero_le_two _) hM) hv
    ((join_spectral_weight_measurable s).aestronglyMeasurable.mul
      (aestronglyMeasurable_temporal_convolution ha hvm)) ?_).1
  filter_upwards [hm] with t ht hvt
  have he (x : Space) :
      backwardBesselProductFourier s (a t) (fun y ↦ bw[s] y * v (t, y)) x =
        bw[s] x * complexConvolution (a t) (fun y ↦ v (t, y)) x :=
    backwardBesselProductFourier_weighted s (a t) (fun y ↦ v (t, y)) x
  obtain ⟨_, hi, hb⟩ := memLp_backwardBesselProductFourier s
    (a t).continuous.aestronglyMeasurable (integrable_backwardBesselMoment_schwartz s (a t)) hvt
  rw [funext he] at hi hb
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (pow_nonneg zero_le_two _)) lpNorm_nonneg)⟩

private theorem join_spectral_symbol_measurable (h δ : ℝ) :
    Measurable (fun z : ST ↦ (joinSymbol h δ z : ℂ)) := by
  have hH : Measurable (sourceScheduleScale h δ) := by unfold sourceScheduleScale; fun_prop
  unfold joinSymbol
  exact Complex.continuous_ofReal.measurable.comp
    (contDiff_joinCutoff.continuous.measurable.comp
      (((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).log.div
        (hH.comp measurable_fst).inv.log).sub_const 4))

private theorem join_spectral_monomial_measurable (d : JoinSpatialMonomial) :
    Measurable d.symbol := by
  cases d with
  | zero => exact measurable_const
  | first i => exact (measurable_join_spatial_derivative_symbols i i).1
  | second i j => exact (measurable_join_spatial_derivative_symbols i j).2

private theorem join_spectral_monomial_bound (d : JoinSpatialMonomial) (x : Space) :
    ‖d.symbol x‖ ≤ japaneseBracket x ^ d.order := by
  cases d with
  | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
  | first i => simpa only [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order, pow_one] using
      (norm_join_spatial_derivative_symbols_le x i i).1
  | second i j => exact (norm_join_spatial_derivative_symbols_le x i j).2

private theorem join_spectral_main_weighted {ν : Measure ℝ} [SFinite ν]
    (h δ : ℝ) (s : ℤ) (d : JoinSpatialMonomial) (c : ℝ → S) {v : ST → ℂ}
    {M : ℝ} (hM : 0 ≤ M)
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2) (ν.prod dx))
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment (s - (d.order : ℤ)) (d.cyclesCoefficient (c t)) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ d.cyclesCoefficient (c z.1) y *
      (d.symbol (z.2 - y) * ((joinSymbol h δ (z.1, z.2 - y) : ℂ) * v (z.1, z.2 - y))))) ∧
    MemLp (fun z ↦ bw[s - (d.order : ℤ)] z.2 *
      joinSpatialCommutator h δ z.1 (fun q ↦ d.cyclesCoefficient (c q.1) q.2)
        v d.symbol z.2) 2 (ν.prod dx) := by
  let m : ST → ℂ := fun z ↦ (joinSymbol h δ z : ℂ)
  let p : ST → ℂ := fun z ↦ d.symbol z.2
  let a (t : ℝ) : S := (2 * Real.pi : ℝ) ^ d.order • (𝓕 (c t) : S)
  let r : ℤ := s - (d.order : ℤ)
  have hma : Measurable m := join_spectral_symbol_measurable h δ
  have hmb (z : ST) : ‖m z‖ ≤ japaneseBracket z.2 ^ (0 : ℕ) := by
    obtain ⟨h₀, h₁⟩ := joinSymbol_mem_Icc (h := h) (δ := δ) z
    simpa only [m, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, pow_zero] using h₁
  have hpa : Measurable p := (join_spectral_monomial_measurable d).comp measurable_snd
  have hp (z : ST) : ‖p z‖ ≤ japaneseBracket z.2 ^ d.order :=
    join_spectral_monomial_bound d z.2
  have hvm : MemLp (fun z ↦ bw[s] z.2 * (m z * v z)) 2 (ν.prod dx) := by
    simpa only [Nat.cast_zero, sub_zero] using join_spectral_weighted_mul s 0 hma hmb hv
  have hout₁ := join_spectral_weighted_convolution r a hM hc hm
    (join_spectral_weighted_mul s d.order hpa hp hvm)
  have hout₂ := join_spectral_weighted_convolution r a hM hc hm
    (join_spectral_weighted_mul s d.order hpa hp hv)
  have hout₂' := join_spectral_weighted_mul r 0 hma hmb hout₂.2
  refine ⟨hout₁.1, ?_⟩
  refine MemLp.ae_eq (.of_forall fun z ↦ ?_) (hout₁.2.sub hout₂')
  change bw[r] z.2 * complexConvolution (a z.1)
      (fun x ↦ p (z.1, x) * (m (z.1, x) * v (z.1, x))) z.2 -
    bw[r - (0 : ℕ)] z.2 * (m z * complexConvolution (a z.1)
      (fun x ↦ p (z.1, x) * v (z.1, x)) z.2) = _
  simp only [Nat.cast_zero, sub_zero, m, p, a, r, joinSpatialCommutator,
    ← mul_sub]
  rfl

/-- A physical spatial bracket on a compact time window is the pairing with
the uncut spectral bracket plus the pairing with the exact truncation bracket.
Both spectral test integrands are absolutely integrable. -/
theorem joinSpatialBracketTest_eq_main_add_truncation
    {h δ : ℝ} (hh : 0 < h) (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {T : Set ℝ} (hT : IsCompact T) (hTU : T ⊆ joinAdmissibleTimes h δ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : ∀ t ∈ T, χ t = 1)
    (s : ℤ) (d : JoinSpatialMonomial) (c : ℝ → S) (c₀ : ℝ → ℂ)
    {b : ST → ℂ} (hb : ContDiff ℝ ∞ b) {v : ST → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbc : ∀ t ∈ T, ∀ x, b (t, x) = c₀ t + c t x)
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2)
      ((volume.restrict T).prod dx))
    (hm : ∀ t ∈ T, backwardBesselMoment (s - (d.order : ℤ)) (d.cyclesCoefficient (c t)) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 ((volume.restrict T).prod dx)) (f : Tests) :
    let ν := (volume.restrict T).prod dx
    let C : ST → ℂ := fun z ↦ d.cyclesCoefficient (c z.1) z.2
    let F : ST → ℂ := fun z ↦ joinSpatialCommutator h δ z.1 C v d.symbol z.2
    let G := joinTruncationBracket (fun z ↦ joinError ρ h δ z.1 z.2) C (fun z ↦ d.symbol z.2) v
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * F z) ν ∧
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * G z) ν ∧
    joinRoughSpacetimePairing s hv
      (joinSpatialBracketTest d (localizedJoinKernel ρ hρ hh hχ hχs) hb f) =
      (∫ z, joinSpacetimeFourierTest f z * F z ∂ν) +
      ∫ z, joinSpacetimeFourierTest f z * G z ∂ν := by
  intro ν C F G
  let K := localizedJoinKernel ρ hρ hh hχ hχs
  let J : ST → ℂ := fun z ↦ (joinSymbol h δ z : ℂ)
  let E : ST → ℂ := fun z ↦ joinError ρ h δ z.1 z.2
  let P : ST → ℂ := fun z ↦ joinRoughBracketDensity d (c z.1)
    (fun x ↦ J (z.1, x) + E (z.1, x)) (fun x ↦ v (z.1, x)) z.2
  have hmem : ∀ᵐ t ∂(volume.restrict T : Measure ℝ), t ∈ T :=
    ae_restrict_mem hT.isClosed.measurableSet
  have hsym (t : ℝ) (ht : t ∈ T) (x : Space) :
      (𝓕 (K.joinSchwartzSlice t) : S) x = J (t, x) + E (t, x) := by
    have ha := log_inv_sourceScheduleScale_pos_of_admissible (hTU ht)
    have hs : K.joinSchwartzSlice t = joinPhysicalKernel ρ (joinSymbolSchwartz h δ t hh ha) := by
      ext y
      rw [CompactTimeKernel.joinSchwartzSlice_apply]
      exact localizedJoinKernel_eq_joinPhysicalKernel ρ hρ hh hχ hχs (hTU ht) (hone t ht) y
    rw [hs]
    exact fourier_joinPhysicalKernel_joinSymbol_cycles hh ha ρ x
  obtain ⟨hmain, hFw⟩ := join_spectral_main_weighted h δ s d c hM hc (hmem.mono hm) hv
  have hfull := ae_integrable_joinRoughSpacetime_convolutions s d K c hc hv
  have hsplit : P =ᵐ[ν] fun z ↦ F z + G z := by
    filter_upwards [hmain, hfull, Measure.quasiMeasurePreserving_fst.ae hmem] with z hj hje hz
    let A (m : ST → ℂ) (y : Space) :=
      C (z.1, y) * (d.symbol (z.2 - y) * (m (z.1, z.2 - y) * v (z.1, z.2 - y)))
    have hj' : Integrable (A J) dx := hj
    have hje' : Integrable (A (J + E)) dx := hje.1.congr
      (.of_forall fun y ↦ by
        change C (z.1, y) * (d.symbol (z.2 - y) *
          ((𝓕 (K.joinSchwartzSlice z.1) : S) (z.2 - y) * v (z.1, z.2 - y))) =
          C (z.1, y) * (d.symbol (z.2 - y) *
          ((J (z.1, z.2 - y) + E (z.1, z.2 - y)) * v (z.1, z.2 - y)))
        rw [hsym z.1 hz])
    have hsum (y : Space) : A (J + E) y = A J y + A E y := by
      simp only [A, Pi.add_apply, add_mul, mul_add]
    have hei : Integrable (A E) dx := (hje'.sub hj').congr
      (.of_forall fun y ↦ by
        change A (J + E) y - A J y = A E y
        rw [hsum, add_sub_cancel_left])
    have hI : (∫ y, A (J + E) y) = (∫ y, A J y) + ∫ y, A E y := by
      simp_rw [hsum]
      exact integral_add hj' hei
    have hIE : (∫ y, A E y) =
        ∫ y, C (z.1, y) * (E (z.1, z.2 - y) *
          (d.symbol (z.2 - y) * v (z.1, z.2 - y))) :=
      integral_congr_ae (.of_forall fun y ↦ by
        unfold A
        rw [mul_left_comm (d.symbol _) (E _)])
    change (∫ y, A (J + E) y) - (J z + E z) *
        complexConvolution (fun y ↦ C (z.1, y)) (fun x ↦ d.symbol x * v (z.1, x)) z.2 =
      ((∫ y, A J y) - J z *
        complexConvolution (fun y ↦ C (z.1, y)) (fun x ↦ d.symbol x * v (z.1, x)) z.2) +
      ((∫ y, C (z.1, y) * (E (z.1, z.2 - y) * (d.symbol (z.2 - y) * v (z.1, z.2 - y)))) -
        E z * complexConvolution (fun y ↦ C (z.1, y)) (fun x ↦ d.symbol x * v (z.1, x)) z.2)
    rw [hI, hIE]
    ring
  obtain ⟨hP, he⟩ := weakJoinSpatialBracket_eq_joinSymbol_on_compact_times
    hh ρ hρ hT hTU hχ hχs hone s d c c₀ hb hM hbc hc hm hv f
  change Integrable (fun z ↦ joinSpacetimeFourierTest f z * P z) ν at hP
  have hF := join_spectral_integrable_test (s - (d.order : ℤ)) hFw f
  have hG : Integrable (fun z ↦ joinSpacetimeFourierTest f z * G z) ν :=
    (hP.sub hF).congr (hsplit.mono fun z hz ↦ by
      change joinSpacetimeFourierTest f z * P z - joinSpacetimeFourierTest f z * F z = _
      rw [hz, mul_add, add_sub_cancel_left])
  refine ⟨hF, hG, ?_⟩
  rw [← weakJoinSpatialBracket_apply, he, ← integral_add hF hG]
  exact integral_congr_ae (hsplit.mono fun z hz ↦ by
    change joinSpacetimeFourierTest f z * P z = _
    rw [hz, mul_add])

/-- Absorb the derivative factor into the varying part of a physical
coefficient table entry, in the normalization of the join sums. -/
@[expose] def TemporalCoefficientSlice.joinDensity (d : JoinSpatialMonomial)
    (a : TemporalCoefficientSlice) (ξ : Space) : ℂ :=
  joinCyclesCoefficient d.order (a.profile ξ)

private theorem TemporalCoefficientSlice.joinDensity_eq (d : JoinSpatialMonomial)
    (a : TemporalCoefficientSlice) :
    d.cyclesCoefficient (𝓕⁻ a.profile : S) = a.joinDensity d := by
  funext ξ
  simp only [JoinSpatialMonomial.cyclesCoefficient, fourier_fourierInv_eq,
    TemporalCoefficientSlice.joinDensity, joinCyclesCoefficient]

/-- The first join sum uses the multiplication slot and the three Cartesian
first derivatives. -/
@[expose] def joinT1Monomial : I₁ → JoinSpatialMonomial
  | none => .zero
  | some i => .first i

/-- The second join sum uses the multiplication slot, the first derivatives,
and the ordered pairs of Cartesian derivatives. -/
@[expose] def joinT2Monomial : I₂ → JoinSpatialMonomial
  | none => .zero
  | some (.inl i) => .first i
  | some (.inr (i, j)) => .second i j

/-- Translate the join ordering of the second-order table to the ordering
used by the physical temporal coefficient table. -/
@[expose] def joinT2TemporalIndex : I₂ → TemporalT2Index
  | none => .inr none
  | some (.inl i) => .inr (some i)
  | some (.inr ij) => .inl ij

/-- The first-order table uses precisely the symbols of the main join sum. -/
theorem joinT1Monomial_symbol (i : I₁) : (joinT1Monomial i).symbol = joinT1Symbol i := by
  cases i <;> rfl

/-- The ordered second-order table uses precisely the symbols of the
second spatial bracket in the main join sum. -/
theorem joinT2Monomial_symbol (i : I₂) : (joinT2Monomial i).symbol = joinT2Symbol i := by
  rcases i with _ | (i | ⟨i, j⟩) <;> rfl

/-- The order of each first-order join monomial agrees with its physical
derivative list. -/
theorem joinT1Monomial_order (i : I₁) :
    (joinT1Monomial i).order = (temporalT1Derivatives i).length := by
  cases i <;> rfl

/-- The order of each second-order join monomial agrees with its ordered
physical derivative list. -/
theorem joinT2Monomial_order (i : I₂) :
    (joinT2Monomial i).order = (temporalT2Derivatives (joinT2TemporalIndex i)).length := by
  rcases i with _ | (i | ⟨i, j⟩) <;> rfl

/-- A finite physical coefficient table pairs with the sum of its main
brackets and the sum of its truncation brackets. The input profile may
represent a negative-order weak distribution. -/
theorem joinSpatialTableTest_eq_main_add_truncation {ι : Type*} (L : Finset ι)
    {h δ : ℝ} (hh : 0 < h) (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {T : Set ℝ} (hT : IsCompact T) (hTU : T ⊆ joinAdmissibleTimes h δ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : ∀ t ∈ T, χ t = 1)
    (s : ℤ) (d : ι → JoinSpatialMonomial) (a : ι → ℝ → TemporalCoefficientSlice)
    {b : ι → ST → ℂ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hphys : ∀ i ∈ L, ∀ t ∈ T, ∀ x, b i (t, x) = (a i t).physical x)
    {v : ST → ℂ}
    (hc : ∀ i ∈ L, AEStronglyMeasurable (fun z : ST ↦ (a i z.1).joinDensity (d i) z.2)
      ((volume.restrict T).prod dx))
    (hm : ∀ i ∈ L, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T,
      backwardBesselMoment (s - ((d i).order : ℤ)) ((a i t).joinDensity (d i)) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 ((volume.restrict T).prod dx)) (f : Tests) :
    let ν := (volume.restrict T).prod dx
    let K := localizedJoinKernel ρ hρ hh hχ hχs
    let C : ι → ST → ℂ := fun i z ↦ (a i z.1).joinDensity (d i) z.2
    let F : ST → ℂ := fun z ↦ ∑ i ∈ L, joinSpatialCommutator h δ z.1 (C i) v (d i).symbol z.2
    let G : ST → ℂ := fun z ↦ ∑ i ∈ L, joinTruncationBracket
      (fun y ↦ joinError ρ h δ y.1 y.2) (C i) (fun y ↦ (d i).symbol y.2) v z
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * F z) ν ∧
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * G z) ν ∧
    joinRoughSpacetimePairing s hv (∑ i ∈ L, joinSpatialBracketTest (d i) K (hb i) f) =
      (∫ z, joinSpacetimeFourierTest f z * F z ∂ν) +
      ∫ z, joinSpacetimeFourierTest f z * G z ∂ν := by
  intro ν K C F G
  let Fᵢ (i : ι) (z : ST) :=
    joinSpacetimeFourierTest f z * joinSpatialCommutator h δ z.1 (C i) v (d i).symbol z.2
  let Gᵢ (i : ι) (z : ST) := joinSpacetimeFourierTest f z *
    joinTruncationBracket (fun y ↦ joinError ρ h δ y.1 y.2) (C i) (fun y ↦ (d i).symbol y.2) v z
  have hterms (i : ι) (hi : i ∈ L) :
      Integrable (Fᵢ i) ν ∧ Integrable (Gᵢ i) ν ∧
      joinRoughSpacetimePairing s hv (joinSpatialBracketTest (d i) K (hb i) f) =
        (∫ z, Fᵢ i z ∂ν) + ∫ z, Gᵢ i z ∂ν := by
    obtain ⟨M, hM, hmoment⟩ := hm i hi
    simpa only [TemporalCoefficientSlice.joinDensity_eq] using
      joinSpatialBracketTest_eq_main_add_truncation hh ρ hρ hT hTU hχ hχs hone s (d i)
        (fun t ↦ 𝓕⁻ (a i t).profile) (fun t ↦ (a i t).constant) (hb i) hM
        (hphys i hi) (by simpa only [TemporalCoefficientSlice.joinDensity_eq] using hc i hi)
        (by simpa only [TemporalCoefficientSlice.joinDensity_eq] using hmoment) hv f
  have hFi (i : ι) (hi : i ∈ L) := (hterms i hi).1
  have hGi (i : ι) (hi : i ∈ L) := (hterms i hi).2.1
  have hF : ∀ z, joinSpacetimeFourierTest f z * F z = ∑ i ∈ L, Fᵢ i z :=
    fun z ↦ Finset.mul_sum ..
  have hG : ∀ z, joinSpacetimeFourierTest f z * G z = ∑ i ∈ L, Gᵢ i z :=
    fun z ↦ Finset.mul_sum ..
  simp_rw [hF, hG]
  refine ⟨integrable_finsetSum L hFi, integrable_finsetSum L hGi, ?_⟩
  rw [integral_finsetSum L hFi, integral_finsetSum L hGi, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (hterms i hi).2.2

/-- The Cartesian operator built from a finite physical coefficient table. -/
@[expose] def joinSpatialTableOperator {ι : Type*} (L : Finset ι)
    (d : ι → JoinSpatialMonomial) {b : ι → ST → ℂ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    JoinDifferentialOperator :=
  joinSpatialOperator (L.toList.map fun i ↦ (d i, ⟨b i, hb i⟩))

/-- The physical bracket test of the Cartesian table is the finite sum of
the adjoint tests of its individual coefficient slots. -/
theorem joinSpatialTableOperator_bracketOnTests {ι : Type*} (L : Finset ι)
    (d : ι → JoinSpatialMonomial) {b : ι → ST → ℂ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (K : CompactTimeKernel Space) (f : Tests) :
    (joinSpatialTableOperator L d hb).bracketOnTests K f =
      ∑ i ∈ L, joinSpatialBracketTest (d i) K (hb i) f := by
  unfold joinSpatialTableOperator
  rw [joinSpatialOperator_bracketOnTests, List.map_map]
  simp only [Function.comp_apply, ← joinSpatialBracketTest_eq, Finset.sum_map_toList]

/-- The two spatial sums in the truncation commutator. The first acts on the
weak velocity and the second on the field. -/
@[expose] def joinTruncationSpatialTerms (ρ : S) (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (v w : ST → ℂ) (z : ST) : ℂ :=
    (∑ i, joinTruncationBracket (fun y ↦ joinError ρ h δ y.1 y.2)
      (c₁ i) (fun y ↦ joinT1Symbol i y.2) v z) +
    ∑ i, joinTruncationBracket (fun y ↦ joinError ρ h δ y.1 y.2)
      (c₂ i) (fun y ↦ joinT2Symbol i y.2) w z

section TemporalTables

variable (b : ℝ) (B Bt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (g : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (W : ℝ → TemporalCoefficientSlice)

local notation "A₁" => (fun i t ↦ temporalT1Coefficients b (fun j ↦ B j t) i)
local notation "A₂" => (fun i t ↦ temporalT2Coefficients b (fun j ↦ B j t) (fun j ↦ Bt j t)
  (fun j k ↦ g j k t) (W t) (joinT2TemporalIndex i))

/-- The two physical bracket tests of the temporal coefficient tables pair
with the spatial terms of the main and truncation commutators. The first
test is evaluated by the weak velocity and the second by the field. -/
theorem join_temporal_spatial_bracket_tests_eq_spectral
    {h δ : ℝ} (hh : 0 < h) (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {T : Set ℝ} (hT : IsCompact T) (hTU : T ⊆ joinAdmissibleTimes h δ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : ∀ t ∈ T, χ t = 1)
    {b₁ : I₁ → ST → ℂ} {b₂ : I₂ → ST → ℂ}
    (hs₁ : ∀ i, ContDiff ℝ ∞ (b₁ i)) (hs₂ : ∀ i, ContDiff ℝ ∞ (b₂ i))
    (hp₁ : ∀ i t, t ∈ T → ∀ x, b₁ i (t, x) = (A₁ i t).physical x)
    (hp₂ : ∀ i t, t ∈ T → ∀ x, b₂ i (t, x) = (A₂ i t).physical x)
    {v w : ST → ℂ}
    (hc₁ : ∀ i, AEStronglyMeasurable (fun z : ST ↦ (A₁ i z.1).joinDensity (joinT1Monomial i) z.2)
      ((volume.restrict T).prod dx))
    (hc₂ : ∀ i, AEStronglyMeasurable (fun z : ST ↦ (A₂ i z.1).joinDensity (joinT2Monomial i) z.2)
      ((volume.restrict T).prod dx))
    (hm₁ : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, backwardBesselMoment
      (-1 - ((joinT1Monomial i).order : ℤ)) ((A₁ i t).joinDensity (joinT1Monomial i)) ≤ M)
    (hm₂ : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, backwardBesselMoment
      (0 - ((joinT2Monomial i).order : ℤ)) ((A₂ i t).joinDensity (joinT2Monomial i)) ≤ M)
    (hv : MemLp (fun z ↦ bw[-1] z.2 * v z) 2 ((volume.restrict T).prod dx))
    (hw : MemLp (fun z ↦ bw[0] z.2 * w z) 2 ((volume.restrict T).prod dx)) (f : Tests) :
    let ν := (volume.restrict T).prod dx
    let K := localizedJoinKernel ρ hρ hh hχ hχs
    let c₁ : I₁ → ST → ℂ := fun i z ↦ (A₁ i z.1).joinDensity (joinT1Monomial i) z.2
    let c₂ : I₂ → ST → ℂ := fun i z ↦ (A₂ i z.1).joinDensity (joinT2Monomial i) z.2
    let F := joinT1T2Bracket h δ c₁ c₂ v w
    let G := joinTruncationSpatialTerms ρ h δ c₁ c₂ v w
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * F z) ν ∧
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * G z) ν ∧
    joinRoughSpacetimePairing (-1) hv ((joinSpatialTableOperator Finset.univ joinT1Monomial hs₁).bracketOnTests K f) +
    joinRoughSpacetimePairing 0 hw ((joinSpatialTableOperator Finset.univ joinT2Monomial hs₂).bracketOnTests K f) =
      (∫ z, joinSpacetimeFourierTest f z * F z ∂ν) +
      ∫ z, joinSpacetimeFourierTest f z * G z ∂ν := by
  intro ν K c₁ c₂ F G
  obtain ⟨hF₁, hG₁, h₁⟩ := joinSpatialTableTest_eq_main_add_truncation Finset.univ
    hh ρ hρ hT hTU hχ hχs hone (-1) joinT1Monomial A₁ hs₁ (fun i _ ↦ hp₁ i)
    (fun i _ ↦ hc₁ i) (fun i _ ↦ hm₁ i) hv f
  obtain ⟨hF₂, hG₂, h₂⟩ := joinSpatialTableTest_eq_main_add_truncation Finset.univ
    hh ρ hρ hT hTU hχ hχs hone 0 joinT2Monomial A₂ hs₂ (fun i _ ↦ hp₂ i)
    (fun i _ ↦ hc₂ i) (fun i _ ↦ hm₂ i) hw f
  simp only [joinT1Monomial_symbol] at hF₁ hG₁ h₁
  simp only [joinT2Monomial_symbol] at hF₂ hG₂ h₂
  rw [joinSpatialTableOperator_bracketOnTests, joinSpatialTableOperator_bracketOnTests]
  dsimp only [F, G, joinT1T2Bracket, joinTruncationSpatialTerms]
  simp_rw [mul_add]
  rw [integral_add hF₁ hF₂, integral_add hG₁ hG₂, h₁, h₂]
  exact ⟨hF₁.add hF₂, hG₁.add hG₂, add_add_add_comm _ _ _ _⟩

end TemporalTables

/-- A physical table entry with the exterior constant from the jet data
has the same cycles density as the Fourier transform of the compact
physical remainder. -/
theorem TemporalCoefficientSlice.joinDensity_eq_joinCycleDensity
    {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ}
    {U : ℝ → Space → ℝ} {b : ℝ → ℝ} (hj : JoinCoefficientJetBounds K T H r U b)
    (hK : IsCompact K) {t : ℝ} (ht : t ∈ T) (d : JoinSpatialMonomial) (a : TemporalCoefficientSlice)
    (hphys : ∀ x, a.physical x = (U t x : ℂ)) :
    a.joinDensity d = joinCycleDensity d.order
      (fun u x ↦ (U u x : ℂ)) (fun u ↦ (b u : ℂ)) t := by
  have he : (fun _ : Space ↦ (b t : ℂ) - a.constant) =ᶠ[cocompact Space] (𝓕⁻ a.profile : S) := by
    filter_upwards [hK.compl_mem_cocompact] with x hx
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    change (b t : ℂ) = a.physical x
    rw [hphys, hj.exterior t ht x hx]
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.congr' he)
    (SchwartzMap.tendsto_cocompact (𝓕⁻ a.profile : S))
  have hconst : a.constant = (b t : ℂ) := (sub_eq_zero.mp hzero).symm
  have hrem : (fun x ↦ (U t x : ℂ) - (b t : ℂ)) = (𝓕⁻ a.profile : S) := by
    funext x
    rw [← hphys, TemporalCoefficientSlice.physical, backwardBesselPhysicalCoefficient,
      ← hconst, add_sub_cancel_left]
  funext ξ
  rw [joinCycleDensity, hrem, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl

/-- The first spatial table selects a single physical coefficient in each
slot. -/
@[expose] def joinT1JetIndex : I₁ → JoinTemporalCoefficient
  | none => .t1Scalar
  | some i => .t1Drift i

/-- Group the physical second-order coefficients by their derivative slots.
The same grouping applies to the exterior constants. -/
@[expose] def joinT2JetSlot (q : JoinTemporalCoefficient → ℝ) : I₂ → ℝ
  | none => (q .t2TimeScalar + ∑ i, q (.t2ShiftPartial i)) +
      (q .t2ShiftSquare + q .t2Potential)
  | some (.inl j) => (q (.t2TimeDrift j) +
      ∑ i, (q (.t2DriftPartial i j) - q (.t2MetricPartial i j))) +
      (q (.t2DriftShift j) + q (.t2ShiftDrift j))
  | some (.inr (i, j)) => q (.t2DriftProduct i j) - q (.t2Metric i j)

private theorem spectral_physical_const (c : ℂ) (x : Space) :
    (TemporalCoefficientSlice.const c).physical x = c := by
  simp only [TemporalCoefficientSlice.const, TemporalCoefficientSlice.physical,
    backwardBesselPhysicalCoefficient, fourierInv_zero, zero_apply, add_zero]

private theorem spectral_physical_add (p q : TemporalCoefficientSlice) (x : Space) :
    (p.add q).physical x = p.physical x + q.physical x := by
  simp only [TemporalCoefficientSlice.add, TemporalCoefficientSlice.physical,
    backwardBesselPhysicalCoefficient, fourierInv_add, add_apply]
  abel

private theorem spectral_physical_scale (c : ℂ) (p : TemporalCoefficientSlice) (x : Space) :
    (p.scale c).physical x = c * p.physical x := by
  simp only [TemporalCoefficientSlice.scale, TemporalCoefficientSlice.physical,
    backwardBesselPhysicalCoefficient, fourierInv_smul, smul_apply, smul_eq_mul, mul_add]

private theorem spectral_physical_sum (p : Fin 3 → TemporalCoefficientSlice) (x : Space) :
    (TemporalCoefficientSlice.sum p).physical x = ∑ i, (p i).physical x := by
  simp only [TemporalCoefficientSlice.sum, TemporalCoefficientSlice.physical,
    backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ), map_sum,
    _root_.sum_apply, Finset.sum_add_distrib]

private theorem spectral_physical_partial (i : Fin 3) (p : TemporalCoefficientSlice)
    {f : Space → ℝ} (hf : p.physical = fun x ↦ (f x : ℂ)) (x : Space) :
    (p.spatialPartial i).physical x = Complex.ofReal (temporalSlicePartial i f x) :=
  congrFun (temporalSlicePartial_profile i p.constant p.profile hf) x

private theorem spectral_physical_mul (p q : TemporalCoefficientSlice)
    {f g : Space → ℝ} (hf : p.physical = fun x ↦ (f x : ℂ))
    (hg : q.physical = fun x ↦ (g x : ℂ)) (x : Space) :
    (p.mul q).physical x = ((f * g) x : ℂ) :=
  congrFun (temporalSliceMul_profile p.constant q.constant p.profile q.profile hf hg) x

section PhysicalJetSlots

variable (b a : ℝ) (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ) (W : ℝ → Space → ℝ)

local notation "β" => (fun (i : Fin 3) (x : Space) ↦ B (a, x) i)
local notation "βt" => (fun (i : Fin 3) (x : Space) ↦ (fderiv ℝ B (a, x) (1, 0)) i)
local notation "γ" => (fun (i j : Fin 3) (x : Space) ↦ d j i (a, x))
local notation "c" => ((1 / 2 : ℝ) • joinDriftDiv B a + (fun _ : Space ↦ b))

/-- Each first-order physical table entry gives the corresponding coefficient
used by the join jet estimates. -/
theorem temporalT1Coefficients_physical_eq_joinJet (p : Fin 3 → TemporalCoefficientSlice)
    (hp : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ)) (i : I₁) (x : Space) :
    (temporalT1Coefficients b p i).physical x =
      ((joinT1JetIndex i).coefficient b B d W a x : ℂ) := by
  cases i <;>
    simp only [temporalT1Coefficients, joinT1JetIndex, JoinTemporalCoefficient.coefficient,
      joinDriftDiv, spectral_physical_const, spectral_physical_add, spectral_physical_scale,
      spectral_physical_sum, spectral_physical_partial _ _ (hp _), hp,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]

private theorem spectral_shift_physical (p : Fin 3 → TemporalCoefficientSlice)
    (hp : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ)) :
    (temporalTransportShift b p).physical = fun x ↦ (c x : ℂ) := by
  funext x
  simp only [temporalTransportShift, joinDriftDiv, spectral_physical_add, spectral_physical_scale,
    spectral_physical_sum, spectral_physical_const, spectral_physical_partial _ _ (hp _),
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]

/-- Grouping the physical jet coefficients by ordered derivative yields
precisely the second-order table, with the metric in divergence order. -/
theorem temporalT2Coefficients_physical_eq_joinJet (p pt : Fin 3 → TemporalCoefficientSlice)
    (m : Fin 3 → Fin 3 → TemporalCoefficientSlice) (q : TemporalCoefficientSlice)
    (hp : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ))
    (hpt : ∀ i, (pt i).physical = fun x ↦ (βt i x : ℂ))
    (hm : ∀ i j, (m i j).physical = fun x ↦ (γ i j x : ℂ))
    (hq : q.physical = fun x ↦ (W a x : ℂ)) (i : I₂) (x : Space) :
    (temporalT2Coefficients b p pt m q (joinT2TemporalIndex i)).physical x =
      (joinT2JetSlot (fun j ↦ j.coefficient b B d W a x) i : ℂ) := by
  have hc₀ := spectral_shift_physical b a B p hp
  have hp' (i j : Fin 3) :
      ((p j).spatialPartial i).physical = fun x ↦ Complex.ofReal (temporalSlicePartial i (β j) x) :=
    funext (spectral_physical_partial i (p j) (hp j))
  have hshift (i : Fin 3) :
      ((temporalTransportShift b p).spatialPartial i).physical =
        fun x ↦ Complex.ofReal (temporalSlicePartial i c x) :=
    funext (spectral_physical_partial i (temporalTransportShift b p) hc₀)
  rcases i with _ | (i | ⟨i, j⟩) <;>
    simp only [joinT2TemporalIndex, temporalT2Coefficients, joinT2JetSlot,
      JoinTemporalCoefficient.coefficient, spectral_physical_add, spectral_physical_scale,
      spectral_physical_sum, spectral_physical_partial _ _ (hpt _),
      spectral_physical_partial _ _ (hm _ _), spectral_physical_mul _ _ (hp _) (hp _),
      spectral_physical_mul _ _ (hp _) (hp' _ _), spectral_physical_mul _ _ (hp _) (hshift _),
      spectral_physical_mul _ _ (hp _) hc₀, spectral_physical_mul _ _ hc₀ (hp _),
      spectral_physical_mul _ _ hc₀ hc₀, hpt, hm, hq,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Finset.sum_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum,
      neg_one_mul, sub_eq_add_neg]

end PhysicalJetSlots

/-- Grouping by ordered derivative preserves the jet bounds and groups
the exterior constants by exactly the same rule. -/
theorem joinT2JetSlot_bounds {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ}
    (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1)
    {U : JoinTemporalCoefficient → ℝ → Space → ℝ} {b : JoinTemporalCoefficient → ℝ → ℝ}
    (hj : ∀ j, JoinCoefficientJetBounds K T H r (U j) (b j)) (i : I₂) :
    JoinCoefficientJetBounds K T H r (fun t x ↦ joinT2JetSlot (fun j ↦ U j t x) i)
      (fun t ↦ joinT2JetSlot (fun j ↦ b j t) i) := by
  have hsub (j k : JoinTemporalCoefficient) :
      JoinCoefficientJetBounds K T H r (fun t x ↦ U j t x - U k t x)
        (fun t ↦ b j t - b k t) := by
    convert (hj j).add ((hj k).scale (-1) hH) using 1
    · funext t x
      simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, sub_eq_add_neg]
    · funext t
      simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, sub_eq_add_neg]
  rcases i with _ | (j | ⟨i, j⟩)
  · have hs : JoinCoefficientJetBounds K T H r
        (fun t x ↦ ∑ i, U (.t2ShiftPartial i) t x) (fun t ↦ ∑ i, b (.t2ShiftPartial i) t) := by
      convert JoinCoefficientJetBounds.sum Finset.univ (fun i _ ↦ hj (.t2ShiftPartial i)) using 1
      · funext t x
        rw [Finset.sum_apply, Finset.sum_apply]
      · funext t
        rw [Finset.sum_apply]
    convert ((hj .t2TimeScalar).add hs).add ((hj .t2ShiftSquare).add (hj .t2Potential)) using 1
    · funext t x
      simp only [joinT2JetSlot, Pi.add_apply]
    · funext t
      simp only [joinT2JetSlot, Pi.add_apply]
  · have hs : JoinCoefficientJetBounds K T H r
        (fun t x ↦ ∑ i, (U (.t2DriftPartial i j) t x - U (.t2MetricPartial i j) t x))
        (fun t ↦ ∑ i, (b (.t2DriftPartial i j) t - b (.t2MetricPartial i j) t)) := by
      convert JoinCoefficientJetBounds.sum Finset.univ
        (fun i _ ↦ hsub (.t2DriftPartial i j) (.t2MetricPartial i j)) using 1
      · funext t x
        rw [Finset.sum_apply, Finset.sum_apply]
      · funext t
        rw [Finset.sum_apply]
    convert ((hj (.t2TimeDrift j)).add hs).add
      ((hj (.t2DriftShift j)).add (hj (.t2ShiftDrift j))) using 1
    · funext t x
      simp only [joinT2JetSlot, Pi.add_apply]
    · funext t
      simp only [joinT2JetSlot, Pi.add_apply]
  · exact hsub (.t2DriftProduct i j) (.t2Metric i j)

/-- The low jet bounds control the Bessel moment required by the spatial
test pairing, for each of the velocity and field orders. -/
theorem TemporalCoefficientSlice.exists_joinDensity_moment_bound
    {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {U : ℝ → Space → ℝ} {b : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K T H 0 U b) (hK : IsCompact K)
    (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1) (d : JoinSpatialMonomial) (s : ℤ)
    (hs : (s - (d.order : ℤ)).natAbs ≤ 16)
    (a : ℝ → TemporalCoefficientSlice)
    (hphys : ∀ t ∈ T, ∀ x, (a t).physical x = (U t x : ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T,
      backwardBesselMoment (s - (d.order : ℤ)) ((a t).joinDensity d) ≤ M := by
  obtain ⟨hU, hb, B, _, hB, _, hjet, _⟩ := hj.cycle_jets hH
  obtain ⟨C, hC, hbound⟩ := exists_joinCycleDensity_uniform_moments hK d.order
  refine ⟨C * B, mul_nonneg hC hB, fun t ht ↦ ?_⟩
  rw [(a t).joinDensity_eq_joinCycleDensity hj hK ht d (hphys t ht)]
  exact (hbound hB ((hU t ht).of_le (by simp)) (hb t ht) (hjet t ht) _ hs).1.2

/-- Measurable physical and exterior coefficients give a jointly measurable
cycles density almost everywhere on the compact time window. -/
theorem TemporalCoefficientSlice.aestronglyMeasurable_joinDensity_of_jets
    {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ}
    {U : ℝ → Space → ℝ} {b : ℝ → ℝ} (hj : JoinCoefficientJetBounds K T H r U b)
    (hK : IsCompact K) (hT : MeasurableSet T)
    (hU : Measurable (Function.uncurry U)) (hb : Measurable b)
    (d : JoinSpatialMonomial) (a : ℝ → TemporalCoefficientSlice)
    (hphys : ∀ t ∈ T, ∀ x, (a t).physical x = (U t x : ℂ)) :
    AEStronglyMeasurable (fun z : ST ↦ (a z.1).joinDensity d z.2) ((volume.restrict T).prod dx) := by
  have hC := measurable_joinCycleDensity d.order
    (U := fun t x ↦ (U t x : ℂ)) (b := fun t ↦ (b t : ℂ))
    (Complex.continuous_ofReal.measurable.comp hU)
    (Complex.continuous_ofReal.measurable.comp hb)
  refine hC.aestronglyMeasurable.congr ?_
  have hmem : ∀ᵐ t ∂(volume.restrict T : Measure ℝ), t ∈ T := ae_restrict_mem hT
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with z hz
  exact (congrFun ((a z.1).joinDensity_eq_joinCycleDensity hj hK hz d (hphys z.1 hz)) z.2).symm

end NLW
