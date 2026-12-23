module

public import NLW.Acoustic.LogBandFullCommutator

import all NLW.Acoustic.LogBandFullCommutator
import all NLW.Scalar.LevelCutoffOperatorBounds
import all NLW.Scalar.LevelMidpointKernel
import NLW.Scalar.FieldIntegrability
import NLW.Scalar.NonproductSource
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Scalar.PhysicalCarrierClosure

/-! # Inverse-length estimates for physical logarithmic-band tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space

/-- For the commutators with a cutoff in Section 8.5: the low midpoint kernel has a uniform scaled
majorant with a finite absolute first moment. Four powers of decay alone would not suffice for that
moment in three dimensions. -/
theorem exists_levelMidpointLowKernel_first_moment_majorant {lo hi c D : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ W : Space → ℝ, (∀ z, 0 ≤ W z) ∧ Integrable (fun z ↦ ‖z‖ * W z) ∧
      ∀ (r : ℝ) {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → FT → ℝ},
        ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
        (∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
        ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) → ∀ x y,
          ‖levelMidpointLowKernel r H g lo hi ((a, x), y)‖ ≤
            (H a ^ 3)⁻¹ * W ((H a)⁻¹ • (x - y)) := by
  let R := max 1 (hi ^ 2 / c)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  have hupper : hi ^ 2 ≤ c * R ^ 2 := calc
    _ ≤ R * c := (div_le_iff₀ hc).1 (le_max_right _ _)
    _ = c * R := mul_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using le_mul_of_one_le_left hR hR₁) hc.le
  let S := Metric.closedBall (0 : Space) R
  obtain ⟨B, hB, hjet⟩ := exists_levelSliceJet_derivative_bound (D := D)
    hlo hhi hc hR hupper false 6
  let C := compactFourierDecayConstant 3 S * B
  have hC : 0 ≤ C := by unfold C compactFourierDecayConstant; positivity
  let W := fun z : Space ↦ C * japaneseBracket z ^ (-6 : ℤ)
  refine ⟨W, fun z ↦ mul_nonneg hC (zpow_nonneg (japaneseBracket_pos z).le _), ?_, ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul C).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact (continuous_norm.mul (continuous_const.mul
        (lipschitzWith_japaneseBracket.continuous.zpow₀ (-6 : ℤ) fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).aestronglyMeasurable
    · have hj := japaneseBracket_pos z
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hC (zpow_nonneg hj.le _)))]
      change ‖z‖ * (C * japaneseBracket z ^ (-6 : ℤ)) ≤ C * japaneseBracket z ^ (-4 : ℤ)
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ japaneseBracket z ^ (2 : ℤ) * japaneseBracket z ^ (-6 : ℤ) :=
          mul_le_mul_of_nonneg_right ((norm_le_japaneseBracket z).trans (by
            simpa only [zpow_ofNat, pow_two] using
              le_mul_of_one_le_left hj.le (one_le_japaneseBracket z))) (zpow_nonneg hj.le _)
        _ = _ := by rw [← zpow_add₀ hj.ne']; norm_num
  · intro r H g hH hHp hg hell a hg₀ x y
    let m := (1 / 2 : ℝ) • (x + y)
    let M : MetricEntries × MetricEntries := (fun i j ↦ g i j (a, m), 0)
    let b := levelSliceJet lo hi false M
    have hM : ‖M‖ ≤ D := norm_prod_le_iff.2 ⟨
      (pi_norm_le_iff_of_nonempty M.1).2 fun i ↦
        (pi_norm_le_iff_of_nonempty (M.1 i)).2 fun j ↦ hg₀ i j m,
      by simpa [M] using hD⟩
    have hEll (ξ : Space) : c * ‖ξ‖ ^ 2 ≤ entryQuad M.1 ξ := hell (a, m) ξ
    have hb : ContDiff ℝ 6 b := ((contDiff_levelSliceJet lo hi false).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp : (6 : ℕ∞ω) ≤ ∞)
    have hscaled : (fun ξ ↦ (physicalLevelMetricComplement H g lo hi ((a, m), ξ) : ℂ)) =
        fun ξ ↦ b (H a • ξ) := by
      funext ξ
      have he := scaled_metric_complement_jet (lo := lo) (hi := hi) hH (hHp a) hg m (H a • ξ) false
      dsimp only at he
      rw [smul_smul, inv_mul_cancel₀ (hHp a).ne', one_smul] at he
      exact he
    rw [← Complex.norm_real, levelMidpointLowKernel_eq_inverse_fourier hH hHp hg hc hell hlo hhi]
    change ‖(levelMidpointDiagonal r (x - y) : ℂ) *
      𝓕⁻ (fun ξ ↦ (physicalLevelMetricComplement H g lo hi ((a, m), ξ) : ℂ)) (x - y)‖ ≤ _
    rw [hscaled, midpoint_fourier_dilate (hHp a), norm_mul, Complex.norm_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hHp a).le _)), Real.fourierInv_eq_fourier_neg]
    have hd₀ : 0 ≤ levelMidpointDiagonal r (x - y) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hd₁ : levelMidpointDiagonal r (x - y) ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
    rw [Real.norm_of_nonneg hd₀]
    have hp : 0 ≤ (H a ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (hHp a).le _)
    refine (mul_le_of_le_one_left (mul_nonneg hp (norm_nonneg _)) hd₁).trans
      (mul_le_mul_of_nonneg_left ?_ hp)
    have he := norm_fourier_le_compact_derivative_bound (n := 3) (isCompact_closedBall (0 : Space) R)
      hb (tsupport_levelSliceJet hlo hhi hc hR hupper M hEll false) (hjet M hM hEll)
      (-((H a)⁻¹ • (x - y)))
    norm_num only [Nat.reduceMul, Int.reduceNeg, Int.reduceMul, Int.reduceNegSucc, japaneseBracket_neg] at he ⊢
    exact he

local notation "μ[" τ "]" => (Measure.prod τ (volume : Measure Space))

/-- For the commutators with a cutoff in Section 8.5: the potential commutator with the actual high
cutoff costs inverse band length in squared spacetime norm. Only the spatial Lipschitz constant
enters, not the size of the temporal potential. -/
theorem exists_levelMidpoint_potential_commutator_sq_le_inv_length
    {lo hi c D L : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [SFinite τ] {h N r : ℝ}
      {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → FT → ℝ} {w V : FT → ℝ},
      0 < h → 0 < N → N ≤ Real.log (1 / h) → (∀ᵐ a ∂τ, H a ≤ h) →
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ᵐ a ∂τ, ∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ᵐ a ∂τ, ∀ x y : Space, |V (a, x) - V (a, y)| ≤ L * ‖x - y‖) →
      ContDiff ℝ ∞ w → HasCompactSupport w → ContDiff ℝ ∞ V →
      MemLp (fun z ↦ (w z : ℂ)) 2 μ[τ] →
      let Q := levelMidpointHighCutoff r H g lo hi
      let f := fun z ↦ ((Q (V * w) z - V z * Q w z : ℝ) : ℂ)
      MemLp f 2 μ[τ] ∧ lpNorm f 2 μ[τ] ^ 2 ≤ C / N * lpNorm (fun z ↦ (w z : ℂ)) 2 μ[τ] ^ 2 := by
  obtain ⟨W, hW, hWi, hdom⟩ := exists_levelMidpointLowKernel_first_moment_majorant hlo hhi hc hD
  let A := L * ∫ z, ‖z‖ * W z
  have hA : 0 ≤ A := mul_nonneg hL (integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hW z))
  refine ⟨A ^ 2 / 2, by positivity, ?_⟩
  intro τ _ h N r H g w V hh hN hNlog hsmall hH hHp hg hell hgb hLip hw hwc hV hu Q f
  let k := levelMidpointLowKernel r H g lo hi
  have hk : ContDiff ℝ ∞ k := contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi
  have hf : Measurable f := by
    have hwv : ContDiff ℝ ∞ (V * w) := hV.mul hw
    have hq : ContDiff ℝ ∞ (Q w) := hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)
    have hqv : ContDiff ℝ ∞ (Q (V * w)) :=
      hwv.sub (contDiff_physicalLevelKernelTest hk hwv hwc.mul_left)
    exact Complex.continuous_ofReal.measurable.comp (hqv.continuous.sub (hV.continuous.mul hq.continuous)).measurable
  let u := fun z ↦ (w z : ℂ)
  have hum : Measurable u := Complex.continuous_ofReal.measurable.comp hw.continuous.measurable
  obtain ⟨hus, hut, huteq⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hum hu
  have hs : ∀ᵐ a ∂τ, MemLp (fun x ↦ f (a, x)) 2 volume ∧
      lpNorm (fun x ↦ f (a, x)) 2 volume ≤ A * h * lpNorm (fun x ↦ u (a, x)) 2 volume := by
    filter_upwards [hus, hsmall, hgb, hLip] with a hua hha hga hLa
    have hfe : (fun x ↦ f (a, x)) = fun x ↦ ((V (a, x) * physicalLevelKernelTest k w (a, x) -
          physicalLevelKernelTest k (V * w) (a, x) : ℝ) : ℂ) := by
      funext x
      apply congrArg Complex.ofReal
      change V (a, x) * w (a, x) - physicalLevelKernelTest k (V * w) (a, x) -
        V (a, x) * (w (a, x) - physicalLevelKernelTest k w (a, x)) = _
      ring
    rw [hfe]
    obtain ⟨hm, hn⟩ := lpNorm_physicalLevelKernelTest_potential_commutator_le
      hk.continuous hw.continuous hwc hV.continuous (hHp a) hL hLa hW hWi
      (hdom r hH hHp hg hell a hga) hua
    refine ⟨hm, hn.trans ?_⟩
    rw [show L * H a * (∫ z, ‖z‖ * W z) = A * H a by dsimp only [A]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hha hA) lpNorm_nonneg
  let v := fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume
  let U := fun a ↦ lpNorm (fun x ↦ u (a, x)) 2 volume
  have hvm : AEStronglyMeasurable v τ :=
    (measurable_lpNorm_slice (f := fun a x ↦ f (a, x)) hf 2).aestronglyMeasurable
  have hah : 0 ≤ A * h := mul_nonneg hA hh.le
  have hvb : ∀ᵐ a ∂τ, ‖v a‖ ≤ ‖(A * h) • U a‖ := hs.mono fun a ha ↦ by
    rw [Real.norm_of_nonneg (show 0 ≤ v a from lpNorm_nonneg), norm_smul, Real.norm_of_nonneg hah,
      Real.norm_of_nonneg (show 0 ≤ U a from lpNorm_nonneg)]
    exact ha.2
  have hUt : MemLp ((A * h) • U) 2 τ := hut.const_smul _
  obtain ⟨hft, hfn⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hf (hs.mono fun _ ha ↦ ha.1)
    (hUt.mono hvm hvb)
  have hvn : lpNorm v 2 τ ≤ lpNorm ((A * h) • U) 2 τ :=
    ENNReal.toNNReal_mono hUt.eLpNorm_ne_top (eLpNorm_mono_ae hvm hvb)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hah, huteq] at hvn
  have hpow := rpow_le_inv_logBand_length hh hN hNlog (show (0 : ℝ) < 2 by norm_num)
  rw [Real.rpow_two] at hpow
  refine ⟨hft, ?_⟩
  rw [hfn]
  calc
    _ ≤ (A * h * lpNorm u 2 μ[τ]) ^ 2 := pow_le_pow_left₀ lpNorm_nonneg hvn 2
    _ = (A ^ 2 * h ^ 2) * lpNorm u 2 μ[τ] ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (sq_nonneg A)).trans_eq (by ring)) (sq_nonneg _)

/-- In a pairing as in (8.21), with the ramp of the formal proof: changing the potential in the full
ramped operator commutator changes exactly the ramp times the spatial potential term. This identity
keeps the original midpoint cutoff throughout. -/
theorem physicalLevelOperator_ramped_potential_difference
    {r A R lo hi c b : ℝ} {H : ℝ → ℝ} {B : Fin 3 → FT → ℝ}
    {g : Fin 3 → Fin 3 → FT → ℝ} {w V W : FT → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : 0 < c) (hell : ∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (z : FT) :
    let P := physicalLevelOperator B g V b
    let P₀ := physicalLevelOperator B g W b
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R ∘ Prod.fst
    let F := (V - W) * w
    (P (θ * Q w) z - θ z * Q (P w) z) - (P₀ (θ * Q w) z - θ z * Q (P₀ w) z) =
      -(θ z) * (Q F z - (V z - W z) * Q w z) := by
  intro P P₀ Q θ F
  let k := levelMidpointLowKernel r H g lo hi
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi
  have hop (u : FT → ℝ) : P u - P₀ u = (V - W) * u := by
    funext p
    simp only [P, P₀, physicalLevelOperator, scalarShiftedOperator, Pi.sub_apply, Pi.mul_apply,
      Pi.add_apply, Pi.smul_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      smul_eq_mul]
    ring
  obtain ⟨hPw, hPws⟩ := physicalLevelOperator_test hB hg hV b hw
  obtain ⟨hP₀w, hP₀ws⟩ := physicalLevelOperator_test hB hg hW b hw
  have hPc := hwc.of_isClosed_subset (isClosed_tsupport _) hPws
  have hP₀c := hwc.of_isClosed_subset (isClosed_tsupport _) hP₀ws
  have hQ : Q (P w) z - Q (P₀ w) z = Q F z := by
    rw [show F = P w - P₀ w from (hop w).symm]
    change P w z - physicalLevelKernelTest k (P w) z -
      (P₀ w z - physicalLevelKernelTest k (P₀ w) z) =
      P w z - P₀ w z - physicalLevelKernelTest k (P w - P₀ w) z
    have he : physicalLevelKernelTest k (P w - P₀ w) z =
        physicalLevelKernelTest k (P w) z - physicalLevelKernelTest k (P₀ w) z := by
      simp only [physicalLevelKernelTest, Pi.sub_apply, mul_sub]
      exact integral_sub (integrable_physicalLevelKernelTest_integrand hk.continuous hPw.continuous hPc z)
        (integrable_physicalLevelKernelTest_integrand hk.continuous hP₀w.continuous hP₀c z)
    rw [he]
    ring
  have hz := congrFun (hop (θ * Q w)) z
  change P (θ * Q w) z - P₀ (θ * Q w) z = (V z - W z) * (θ z * Q w z) at hz
  calc
    _ = (P (θ * Q w) z - P₀ (θ * Q w) z) - θ z * (Q (P w) z - Q (P₀ w) z) := by ring
    _ = _ := by rw [hz, hQ]; ring

/-- In a pairing as in (8.21), with the ramp of the formal proof: the differentiated-test part of
the ramp uses the cutoff of the actual time derivative. Its spacetime membership follows from proper
support, without a separate hypothesis on the cutoff velocity. -/
theorem exists_levelMidpoint_ramp_velocity_sq_le_inv_length :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
      {r A R N radius lo hi c : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
      {g : Fin 3 → Fin 3 → FT → ℝ} {w : FT → ℝ},
      0 < r → 0 < R → 0 < N → N ≤ R ^ 2 → IsCompact T →
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      0 < c → (∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      0 ≤ lo → lo < hi → ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let v := levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
      let f := fun z : FT ↦ (2 * deriv (levelRamp A R) z.1) * v z
      MemLp v 2 μ[τ] ∧ MemLp f 2 μ[τ] ∧ lpNorm f 2 μ[τ] ^ 2 ≤ C / N * lpNorm v 2 μ[τ] ^ 2 := by
  obtain ⟨C, hC, hvel⟩ := exists_lpNorm_sq_ramp_midpoint_velocity_le_inv_length
  refine ⟨C, hC, ?_⟩
  intro τ _ r A R N radius lo hi c H T x₀ g w hr hR hN hNR hT hH hHp hg hc hell hlo hhi hw hwc hws v f
  obtain ⟨hwt, hwts⟩ := physicalLevelTimeDerivative_test hw
  have hwtc := hwc.of_isClosed_subset (isClosed_tsupport _) hwts
  obtain ⟨hv, hvs⟩ := levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hwt hwtc
    (hwts.trans hws)
  have hvc : HasCompactSupport v := (hT.prod (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) hvs
  have hvm : MemLp v 2 μ[τ] := hv.continuous.memLp_of_hasCompactSupport hvc
  exact ⟨hvm, hvel hR hN hNR hvm⟩

local notation "νs" => highSignedShiftMeasure
local notation "MFT" => μ[(volume : Measure ℝ)]

/-- Section 8.8, large relative frequencies: both actual signed fields are jointly measurable. The
integrated spatial square mass is bounded by the displacement bracket and the unprojected transport
velocity, uniformly in the carrier scale. -/
theorem exists_graph_join_physical_signed_square_mass_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
      (w : ScalarCoordinates 3 → ℂ) (h δ : ℝ),
      (∀ i j, Measurable (b i j)) → ContDiff ℝ ∞ B →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        A * japaneseBracket ξ) → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ plus, let u := graphJoinPhysicalMixedMode b B w h δ plus
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      Measurable u ∧ MemLp u 2 MFT ∧
        Integrable (fun t ↦ lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2) ∧
        (∫ t, lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2) ≤
          C * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) := by
  let W (z : Space) := A * (2 * japaneseBracket z)
  let E := ∫ z, W z ∂νs
  have hE : 0 ≤ E := integral_nonneg fun z ↦ mul_nonneg hA (by positivity [japaneseBracket_pos z])
  refine ⟨E ^ 2 + 1, by positivity, ?_⟩
  intro b B w h δ hb hB hbA hw hwc plus u v
  let H := carrierScale h δ
  let χ := fun r ↦ Real.smoothTransition (r - 1)
  let p (f : ScalarCoordinates 3 → ℂ) (z : FT) := carrierP χ (H z.1) z.2 • physicalCarrierAngularProfile f z
  let q (t : ℝ) := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
  let X (z : FT) := weylFourierOp νs (q z.1) (fun ξ ↦ p w (z.1, ξ)) z.2
  let Y := p v
  have hHm : Measurable H := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hχ : Measurable (fun z : FT ↦ carrierP χ (H z.1) z.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)).sub_const _)
  have hPm {f : ScalarCoordinates 3 → ℂ} (hf : Continuous f) : Measurable (physicalCarrierAngularProfile f) :=
    ((measurable_scalarSpatialFourier hf).comp adjointAngularCoordinates.symm.measurable).const_smul _
  have hpm {f : ScalarCoordinates 3 → ℂ} (hf : Continuous f) : Measurable (p f) := hχ.smul (hPm hf)
  have hcut {f : ScalarCoordinates 3 → ℂ} (hf : Continuous f) {m : FT → ℝ} (hm : Measurable m)
      (hLp : MemLp (fun z ↦ m z • physicalCarrierAngularProfile f z) 2 MFT) :
      MemLp (fun z ↦ m z • p f z) 2 MFT ∧ lpNorm (fun z ↦ m z • p f z) 2 MFT ≤
        lpNorm (fun z ↦ m z • physicalCarrierAngularProfile f z) 2 MFT := by
    simpa only [one_mul] using memLp_and_lpNorm_le_of_bound (C := 1)
      (show AEStronglyMeasurable (fun z ↦ m z • p f z) MFT from
        (hm.smul (hpm hf)).aestronglyMeasurable) hLp zero_le_one (fun z ↦ by
        change ‖m z • (χ _ • physicalCarrierAngularProfile f z)‖ ≤ _
        rw [smul_comm (m z), norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _))
  have hv : IsTest v := isTest_transport (fun i ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp (hB.comp levelPhysicalCoordinates.contDiff)) ⟨hw, hwc⟩
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hvA := physicalCarrierAngularProfile_weight v (fun _ _ ↦ 1)
  simp only [one_smul, hν] at hvA
  have hY := hcut hv.1.continuous (m := fun _ ↦ 1) measurable_const
    (by simpa only [one_smul] using hvA.1.mpr (hν ▸ memLp_scalarSpatialFourier_test hv.1 hv.2))
  simp only [one_smul] at hY
  have hYn : lpNorm Y 2 MFT ≤ scalarL2Norm v :=
    hY.2.trans (hvA.2.trans_le (hν ▸ carrier_plancherel_lpNorm hv.1 hv.2).le)
  have hwA := physicalCarrierAngularProfile_weight w (fun _ x ↦ japaneseBracket x)
  simp only [japaneseBracket_adjointAngularFrequency, hν] at hwA
  have hpl := scalarBracketFrequency_plancherel hw hwc
  have hwN : lpNorm (fun p : FT ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) 2 MFT =
      adjointBracketNorm w := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm hpl.1.aestronglyMeasurable]
    rfl
  have hwp := hcut hw.continuous (m := fun z ↦ japaneseBracket z.2)
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) (hwA.1.mpr (hν ▸ hpl.1))
  have hq := measurable_graph_join_metric_signed_amplitude_family (fun t i j x ↦ b i j (t, x)) hb false
  have hW : Integrable W νs := graph_join_integrable_const_shift_bracket A hA
  have hweight : spatialFourierWeight 1 (p w) = fun z : FT ↦ japaneseBracket z.2 • p w z := by
    funext z
    rw [spatialFourierWeight, Real.rpow_one]
  have hX := memLp_timeWeylShiftIntegral (τ := volume) (C := E) 1 1 hq (hpm hw.continuous)
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hbA t z ξ)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hW) hE
    (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, E, W, le_refl])
    (hweight.symm ▸ hwp.1)
  rw [sub_self, spatialFourierWeight_zero, hweight] at hX
  have hX₂ : MemLp X 2 MFT := hX.1
  have hXn : lpNorm X 2 MFT ≤ E * adjointBracketNorm w :=
    hX.2.trans (mul_le_mul_of_nonneg_left (hwp.2.trans (hwA.2.trans_le hwN.le)) hE)
  let ε : ℂ := if plus then -Complex.I else Complex.I
  have hε : ‖ε‖ = 1 := by cases plus <;> simp [ε]
  have he : u = (1 / 2 : ℂ) • (X + ε • Y) := by
    funext z
    cases plus <;> simp only [u, X, Y, p, ε, q, H, χ, graphJoinPhysicalMixedMode, ite_true,
      ite_false, Bool.false_eq_true, highSignPlus, highSignMinus, positiveFrequencyState,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hum : Measurable u := he ▸ ((measurable_positive_joint_weyl hq (hpm hw.continuous)).add
    ((hpm hv.1.continuous).const_smul ε)).const_smul (1 / 2 : ℂ)
  have hu : MemLp u 2 MFT := he ▸ (hX₂.add (hY.1.const_smul ε)).const_smul (1 / 2 : ℂ)
  have hnorm : lpNorm u 2 MFT ≤ (1 / 2) * (E * adjointBracketNorm w + scalarL2Norm v) := by
    rw [he, lpNorm_const_smul, coe_nnNorm, norm_div, norm_one,
      show ‖(2 : ℂ)‖ = 2 by exact Complex.norm_ofNat 2]
    apply mul_le_mul_of_nonneg_left ((lpNorm_add_le hX₂ (by norm_num)).trans ?_) (by norm_num)
    rw [lpNorm_const_smul, coe_nnNorm, hε, one_mul]
    exact add_le_add hXn hYn
  obtain ⟨hi, hmass⟩ := integrable_lpNorm_two_sq_and_integral_eq hu
  refine ⟨hum, hu, hi, ?_⟩
  rw [hmass, Lp.norm_toLp, toReal_eLpNorm]
  calc
    _ ≤ ((1 / 2) * (E * adjointBracketNorm w + scalarL2Norm v)) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg hnorm 2
    _ ≤ (E * adjointBracketNorm w) ^ 2 + scalarL2Norm v ^ 2 := by
      nlinarith only [sq_nonneg (E * adjointBracketNorm w - scalarL2Norm v),
        sq_nonneg (E * adjointBracketNorm w), sq_nonneg (scalarL2Norm v)]
    _ ≤ _ := by
      rw [mul_pow, mul_add]
      have h₁ : E ^ 2 ≤ E ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      have h₂ : 1 ≤ E ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg E)
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (scalarL2Norm v))))

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem ae_logBand_pairIntegral_congr {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (a : Space × Space → Space → ℂ) {u v : Space → ℂ} (he : u =ᵐ[volume] v) :
    weylPairIntegral μ ν a u =ᵐ[volume] weylPairIntegral μ ν a v := by
  let ρ := μ.prod ν
  let σ := ρ.map (fun z : Space × Space ↦ z.1 + z.2)
  have hm : Measurable (fun z : Space × Space ↦ z.1 + z.2) := measurable_fst.add measurable_snd
  have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod σ) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume σ).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hshift.ae he)] with x hx
  have hx' : ∀ᵐ z ∂ρ, u (x - (z.1 + z.2)) = v (x - (z.1 + z.2)) :=
    ae_of_ae_map hm.aemeasurable hx
  exact integral_congr_ae (hx'.mono fun z hz ↦ congrArg (a z (x - (1 / 2 : ℝ) • (z.1 + z.2)) * ·) hz)

/-- For (8.30): the discarded drift products have a measurable time pairing obtained directly from
the composed midpoint kernel. In particular one need not assert measurability of a choice of slice
operators. -/
theorem exists_logBand_integrated_divided_drift_tail_le
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [SFinite τ] {N : ℝ}
      {H : ℝ → ℝ} {U : ℝ → Set Space} {q d : ℝ → Space → Space → ℂ} {χ : ℝ → Space → ℝ}
      {u : FT → ℂ},
      0 < N → Measurable H → Measurable (fun z : FT ↦ χ z.1 z.2) →
      Measurable (fun z : ℝ × Space × Space ↦ q z.1 z.2.1 z.2.2) →
      Measurable (fun z : ℝ × Space × Space ↦ d z.1 z.2.1 z.2.2) →
      Measurable u → MemLp u 2 μ[τ] →
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ N ≤ Real.log (1 / H t) ∧
        (∀ z, χ t z ∈ Icc (0 : ℝ) 1) ∧
        (∀ l x, ‖q t l x‖ ≤ Q * H t ^ (-(1 / 100 : ℝ))) ∧
        (∀ l x, ‖d t l x‖ ≤ A * (1 + ‖H t • x‖)) ∧
        (∀ l x, q t l x ≠ 0 → H t • x ∈ U t) ∧
        (∀ z ∈ U t, ‖z‖ ≤ R * (1 + Real.log (1 / H t) / a)) ∧
        (∀ z ∈ U t, ∀ v, χ t v ≠ 1 → c ≤ ‖z - v‖)) →
      let e (t : ℝ) := weylPairIntegral μ ν
        (fun p y ↦ weylComposeAmplitude (q t)
          (fun l x ↦ ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x) p.1 p.2 y) (fun x ↦ u (t, x))
      let f (t : ℝ) := (2 * (H t)⁻¹) * (∫ x, ⟪u (t, x), e t x⟫_ℂ).re
      Measurable f ∧ Integrable f τ ∧ ‖∫ t, f t ∂τ‖ ≤ C / N * lpNorm u 2 μ[τ] ^ 2 := by
  obtain ⟨C, hC, htail⟩ := exists_logBand_divided_drift_tail_inv_length ha hc hR hQ hA hμ hν
  refine ⟨C, hC, ?_⟩
  intro τ _ N H U q d χ u hN hH hχ hq hd hum hu hdata e f
  let p (t : ℝ) (l x : Space) := ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x
  have hp : Measurable (fun z : ℝ × Space × Space ↦ p z.1 z.2.1 z.2.2) :=
    ((measurable_const.sub (hχ.comp (measurable_fst.prodMk
      ((hH.comp measurable_fst).smul measurable_snd.snd)))).complex_ofReal).mul hd
  have hem : Measurable (fun z : FT ↦ e z.1 z.2) := by
    let m (z : FT × (Space × Space)) := z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2)
    have hm : Measurable m := by dsimp only [m]; fun_prop
    have h₁ := hq.comp (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
      (hm.add (measurable_snd.snd.const_smul (1 / 2 : ℝ)))))
    have h₂ := hp.comp (measurable_fst.fst.prodMk (measurable_snd.snd.prodMk
      (hm.sub (measurable_snd.fst.const_smul (1 / 2 : ℝ)))))
    have h₃ := hum.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.sub (measurable_snd.fst.add measurable_snd.snd)))
    exact ((h₁.mul h₂).mul h₃).stronglyMeasurable.integral_prod_right'.measurable
  have him : Measurable (fun z : FT ↦ ⟪u z, e z.1 z.2⟫_ℂ) :=
    continuous_inner.measurable.comp (hum.prodMk hem)
  have hfm : Measurable f := (hH.inv.const_mul 2).mul
    (Complex.continuous_re.measurable.comp him.stronglyMeasurable.integral_prod_right'.measurable)
  obtain ⟨hslice, _, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hum hu
  have hbound : ∀ᵐ t ∂τ, ‖f t‖ ≤ C / N * lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2 := by
    filter_upwards [hslice, hdata] with t ht hdt
    obtain ⟨hpos, hle, hlog, hc₁, hq₁, hd₁, hs, hU, hsep⟩ := hdt
    obtain ⟨E, hE, hEn⟩ := htail (q := q t) (d := d t) (χ := χ t) hpos hle hN hlog
      (hq.comp (measurable_const.prodMk measurable_id))
      (hd.comp (measurable_const.prodMk measurable_id)) (hχ.comp measurable_prodMk_left)
      hc₁ hq₁ hd₁ hs hU hsep
    let v : L² := ht.toLp (fun x ↦ u (t, x))
    have hv : v =ᵐ[volume] fun x ↦ u (t, x) := ht.coeFn_toLp
    have hvE : E v =ᵐ[volume] e t := (hE v).trans (ae_logBand_pairIntegral_congr _ hv)
    have he : ⟪v, E v⟫_ℂ = ∫ x, ⟪u (t, x), e t x⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv, hvE] with x hx hy
      rw [hx, hy]
    have hre : (⟪v, ((H t)⁻¹ • (E.adjoint + E)) v⟫_ℂ).re = f t := by
      change (⟪v, (H t)⁻¹ • (E.adjoint v + E v)⟫_ℂ).re = _
      rw [inner_smul_right_eq_smul, inner_add_right]
      have hconj : ⟪v, E.adjoint v⟫_ℂ = starRingEnd ℂ ⟪E.adjoint v, v⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hconj, E.adjoint_inner_left, he]
      simp only [f, Complex.real_smul, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
      ring
    rw [← hre]
    have hn := (Complex.abs_re_le_norm ⟪v, ((H t)⁻¹ • (E.adjoint + E)) v⟫_ℂ).trans (hEn v)
    dsimp only [v] at hn
    rwa [Lp.norm_toLp, toReal_eLpNorm] at hn
  obtain ⟨hi, he⟩ := integrable_lpNorm_two_sq_and_integral_eq hu
  have hb := hi.const_mul (C / N)
  have hfi := hb.mono' hfm.aestronglyMeasurable hbound
  exact ⟨hfm, hfi, (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hfi.norm hb hbound).trans_eq (by rw [integral_const_mul, he, Lp.norm_toLp, toReal_eLpNorm]))⟩

/-- For (8.30): the actual signed carrier can be inserted into the spacetime pairing for the
discarded drift products. The bound uses the original test's bracket and transport norms and is
uniform in `h`. -/
theorem exists_graph_join_signed_divided_drift_tail_le
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A M : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
      (w : ScalarCoordinates 3 → ℂ) (h δ : ℝ) (plus : Bool),
      (∀ i j, Measurable (b i j)) → ContDiff ℝ ∞ B →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ) → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ {s : Set ℝ} {N : ℝ}, 0 < N →
      ∀ {U : ℝ → Set Space} {q d : ℝ → Space → Space → ℂ} {χ : ℝ → Space → ℝ},
      Measurable (fun z : FT ↦ χ z.1 z.2) →
      Measurable (fun z : ℝ × Space × Space ↦ q z.1 z.2.1 z.2.2) →
      Measurable (fun z : ℝ × Space × Space ↦ d z.1 z.2.1 z.2.2) →
      let τ := (volume : Measure ℝ).restrict s
      let H := carrierScale h δ
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ N ≤ Real.log (1 / H t) ∧
        (∀ z, χ t z ∈ Icc (0 : ℝ) 1) ∧
        (∀ l x, ‖q t l x‖ ≤ Q * H t ^ (-(1 / 100 : ℝ))) ∧
        (∀ l x, ‖d t l x‖ ≤ A * (1 + ‖H t • x‖)) ∧
        (∀ l x, q t l x ≠ 0 → H t • x ∈ U t) ∧
        (∀ z ∈ U t, ‖z‖ ≤ R * (1 + Real.log (1 / H t) / a)) ∧
        (∀ z ∈ U t, ∀ v, χ t v ≠ 1 → c ≤ ‖z - v‖)) →
      let u := graphJoinPhysicalMixedMode b B w h δ plus
      let e (t : ℝ) := weylPairIntegral μ ν
        (fun p y ↦ weylComposeAmplitude (q t)
          (fun l x ↦ ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x) p.1 p.2 y) (fun x ↦ u (t, x))
      let f (t : ℝ) := (2 * (H t)⁻¹) * (∫ x, ⟪u (t, x), e t x⟫_ℂ).re
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      Measurable f ∧ Integrable f τ ∧ ‖∫ t, f t ∂τ‖ ≤
        C / N * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) := by
  obtain ⟨C, hC, htail⟩ := exists_logBand_integrated_divided_drift_tail_le ha hc hR hQ hA hμ hν
  obtain ⟨D, hD, hmass⟩ := exists_graph_join_physical_signed_square_mass_bound hM
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro b B w h δ plus hb hB hbA hw hwc s N hN U q d χ hχ hq hd τ H hdata u e f v
  obtain ⟨hum, hu, _, huB⟩ := hmass b B w h δ hb hB hbA hw hwc plus
  have hHm : Measurable H := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hmeasure : μ[τ] ≤ MFT := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hus : MemLp u 2 μ[τ] := hu.mono_measure hmeasure
  obtain ⟨hfm, hfi, hfn⟩ := htail hN hHm hχ hq hd hum hus hdata
  have hlp : lpNorm u 2 μ[τ] ≤ lpNorm u 2 MFT :=
    ENNReal.toNNReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u hmeasure)
  have huEq := (integrable_lpNorm_two_sq_and_integral_eq hu).2
  rw [Lp.norm_toLp, toReal_eLpNorm] at huEq
  refine ⟨hfm, hfi, hfn.trans ?_⟩
  calc
    _ ≤ C / N * lpNorm u 2 MFT ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg hlp 2) (div_nonneg hC hN.le)
    _ ≤ C / N * (D * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2)) :=
      mul_le_mul_of_nonneg_left (huEq ▸ huB) (div_nonneg hC hN.le)
    _ = _ := by ring

end NLW
