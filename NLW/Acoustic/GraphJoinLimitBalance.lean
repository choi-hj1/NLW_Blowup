module

public import NLW.Acoustic.GraphJoinSignedRapidLimit
public import NLW.Scalar.LogBandRadialCancellation

/-! # Limiting signed graph-join currents

The diagonal equations are subtracted at finite scale. This makes the real
rapid potential pair against the sum of the modes, not either mode separately.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "ν" => highSignedShiftMeasure
local notation "ν.prod" => highSignedShiftMeasure.prod

/-- The difference current before inclusion of the rapid potential. The
lower rows, including the moving carrier-cutoff terms, are not discarded. -/
@[expose] def graphJoinDiagonalCurrent
    (q qt : ℝ → Space → Space → ℂ) (u v Fu Fv Du Dv Lu Lv : FT → ℂ) : ℝ :=
  (graphJoinMidpointPairing ν qt u u).re - (graphJoinMidpointPairing ν qt v v).re +
    2 * ((graphJoinMidpointPairing ν q Du u).im - (graphJoinMidpointPairing ν q Dv v).im) -
    2 * ((graphJoinMidpointPairing ν q Fu u).im + (graphJoinMidpointPairing ν q Fv v).im) +
    2 * ((graphJoinMidpointPairing ν q Lu u).re - (graphJoinMidpointPairing ν q Lv v).re)

/-- Finite-scale subtraction of the two diagonal rows, in the convention of Section 8.9. This is an
equality with a single rapid pairing on the displacement. -/
theorem graphJoinDiagonalCurrent_eq_rapid
    {q qt : ℝ → Space → Space → ℂ} {u v Fu Fv Du Dv P Lu Lv : FT → ℂ}
    (hPu : Integrable (highPhysicalMidpointKernel id q P u) (ν.prod MFT))
    (hPv : Integrable (highPhysicalMidpointKernel id q P v) (ν.prod MFT))
    (hplus : (graphJoinMidpointPairing ν qt u u).re + 2 * (graphJoinMidpointPairing ν q Du u).im -
      2 * (graphJoinMidpointPairing ν q Fu u).im -
      2 * (graphJoinMidpointPairing ν q P u).im + 2 * (graphJoinMidpointPairing ν q Lu u).re = 0)
    (hminus : (graphJoinMidpointPairing ν qt v v).re + 2 * (graphJoinMidpointPairing ν q Dv v).im +
      2 * (graphJoinMidpointPairing ν q Fv v).im +
      2 * (graphJoinMidpointPairing ν q P v).im + 2 * (graphJoinMidpointPairing ν q Lv v).re = 0) :
    graphJoinDiagonalCurrent q qt u v Fu Fv Du Dv Lu Lv =
      2 * (graphJoinMidpointPairing ν q P (u + v)).im := by
  have h := graph_join_signed_diagonal_difference q qt u v Fu Fv Du Dv P Lu Lv hPu hPv hplus hminus
  unfold graphJoinDiagonalCurrent
  linarith only [h]

/-- The fixed relative-band difference current vanishes. The integrability and signed equations are
at finite scale, whereas the uniform weighted bound is on the sum of the two modes. No smallness of
either signed rapid term is needed. Paper: Section 8.9. -/
theorem tendsto_graphJoinDiagonalCurrent_fixed_log_band
    {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    {χ : ℝ → ℝ} (hχm : Measurable χ) {a b : ℝ} (ha : 0 < a)
    (hχs : ∀ r ∉ Icc (Real.exp a) (Real.exp b), χ r = 0)
    {H N : ℕ → ℝ → ℝ} {R D : ℕ → ℝ}
    (hH : ∀ n t, 0 < H n t) (hHm : ∀ n, Measurable (H n))
    (hρm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ H n w.1 * japaneseBracket w.2.2 / N n w.1))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop) (hRN : ∀ n t, t ∈ s n → R n ≤ N n t)
    (hD : ∀ n, 0 ≤ D n) (hHD : ∀ n t, t ∈ s n → (H n t ^ 2)⁻¹ ≤ D n)
    {g p qt : ℕ → ℝ → Space → Space → ℂ}
    (hgm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ g n w.1 w.2.1 w.2.2))
    (hpm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ p n w.1 w.2.1 w.2.2))
    (hgr : ∀ n t z ξ, conj (g n t (-z) ξ) = g n t z ξ)
    (hpr : ∀ n t z ξ, conj (p n t (-z) ξ) = p n t z ξ)
    {K G L : ℝ} (hL : 0 ≤ L) (hχK : ∀ r, ‖χ r‖ ≤ K)
    (hgG : ∀ n t z ξ, ‖g n t z ξ‖ ≤ G) (hpL : ∀ n t z ξ, ‖p n t z ξ‖ ≤ L)
    (hq : ∀ n t, WeylAmplitudeBounds (graphJoinFixedLogBandAmplitude s χ H N g n t) 0)
    (hp : ∀ n t, WeylAmplitudeBounds (p n t) (-1))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hqB : ∀ n t, (hq n t).C₀ ≤ A ∧ (hq n t).C₁ ≤ A)
    (hpB : ∀ n t, (hp n t).C₀ ≤ B ∧ (hp n t).C₁ ≤ B)
    {u v Fu Fv Du Dv Lu Lv : ℕ → FT → ℂ}
    (hum : ∀ n, Measurable (u n + v n))
    (hu₂ : ∀ n, MemLp (fun w : FT ↦ max 1 (japaneseBracket w.2) • (u n + v n) w) 2 MFT)
    {U : ℝ} (hU : ∀ n, lpNorm (fun w : FT ↦ max 1 (japaneseBracket w.2) • (u n + v n) w) 2 MFT ≤ U) :
    let q := graphJoinFixedLogBandAmplitude s χ H N g
    let P (n : ℕ) (w : FT) := weylFourierOp ν ((H n w.1 ^ 2)⁻¹ • p n w.1)
      (fun ξ ↦ (u n + v n) (w.1, ξ)) w.2
    (∀ n, Integrable (highPhysicalMidpointKernel id (q n) (P n) (u n)) (ν.prod MFT)) →
    (∀ n, Integrable (highPhysicalMidpointKernel id (q n) (P n) (v n)) (ν.prod MFT)) →
    (∀ n, (graphJoinMidpointPairing ν (qt n) (u n) (u n)).re +
      2 * (graphJoinMidpointPairing ν (q n) (Du n) (u n)).im -
      2 * (graphJoinMidpointPairing ν (q n) (Fu n) (u n)).im -
      2 * (graphJoinMidpointPairing ν (q n) (P n) (u n)).im +
      2 * (graphJoinMidpointPairing ν (q n) (Lu n) (u n)).re = 0) →
    (∀ n, (graphJoinMidpointPairing ν (qt n) (v n) (v n)).re +
      2 * (graphJoinMidpointPairing ν (q n) (Dv n) (v n)).im +
      2 * (graphJoinMidpointPairing ν (q n) (Fv n) (v n)).im +
      2 * (graphJoinMidpointPairing ν (q n) (P n) (v n)).im +
      2 * (graphJoinMidpointPairing ν (q n) (Lv n) (v n)).re = 0) →
    Tendsto (fun n ↦ graphJoinDiagonalCurrent (q n) (qt n) (u n) (v n)
      (Fu n) (Fv n) (Du n) (Dv n) (Lu n) (Lv n)) atTop (𝓝 0) := by
  intro q P hPu hPv hplus hminus
  exact (tendsto_graph_join_signed_rapid_difference_fixed_log_band hs hχm ha hχs hH hHm hρm
    hR hRlim hRN hD hHD hgm hpm hgr hpr hL hχK hgG hpL hq hp hA hB hqB hpB hum hu₂ hU).congr
    (fun n ↦ (graphJoinDiagonalCurrent_eq_rapid (hPu n) (hPv n) (hplus n) (hminus n)).symm)

/-- The narrow transition pairing tends to zero even when the time slab varies. The operators `S`,
`Q`, `R`, `T` are respectively the squared narrow symbol, the narrow cutoff, the bounded quotient,
and the differentiated edge operator (Lemma 8.14 and (8.32)). The conclusion is for the edge itself,
not just for the narrow cutoff. -/
theorem tendsto_graph_join_logBand_edge_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b h : ℕ → ℝ} {c A Cg Cs Ct B M : ℝ} (hab : ∀ n, a n ≤ b n)
    (hh₀ : ∀ n, 0 ≤ h n) (hh₁ : ∀ n, h n ≤ 1) (hh : Tendsto h atTop (𝓝 0))
    (hc : 0 < c) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    {H : ℕ → ℝ → ℝ} {Z : ℕ → ℝ → E} {L S Q R T : ℕ → ℝ → E →L[ℂ] E}
    (hH : ∀ n t, t ∈ Ioc (a n) (b n) → 0 < H n t ∧ H n t ≤ h n)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, lpNorm (Z n) 2 (volume.restrict (Ioc (a n) (b n))) ≤ M)
    (hL : ∀ n, MemLp (fun t ↦ L n t (Z n t)) 2 (volume.restrict (Ioc (a n) (b n))))
    (hQm : ∀ n, AEStronglyMeasurable (fun t ↦ Q n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hTm : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hQ : ∀ n t, t ∈ Ioc (a n) (b n) → (Q n t).adjoint = Q n t)
    (hpair : ∀ n, (∫ t in a n..b n, (⟪Z n t, L n t (Z n t)⟫_ℂ).re) ≤ A * h n ^ (1 / 2 : ℝ))
    (hgard : ∀ n t, t ∈ Ioc (a n) (b n) → -(Cg * H n t ^ (1 - 1 / 100 : ℝ) * ‖Z n t‖ ^ 2) ≤
      (⟪Z n t, (L n t - c • S n t) (Z n t)⟫_ℂ).re)
    (hcomp : ∀ n t, t ∈ Ioc (a n) (b n) → ‖S n t - (Q n t).comp (Q n t)‖ ≤ Cs * H n t ^ (1 - 2 / 100 : ℝ))
    (hR : ∀ n t, t ∈ Ioc (a n) (b n) → ‖R n t‖ ≤ B)
    (hT : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T n t - (R n t).comp (Q n t)‖ ≤ Ct * H n t ^ (1 - 2 / 100 : ℝ)) :
    Tendsto (fun n ↦ ∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ) atTop (𝓝 0) := by
  let K := (A + (Cg + c * Cs) * M ^ 2) / c
  let C := 2 * B ^ 2 * K + 2 * Ct ^ 2 * M ^ 2
  have hr : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
  have he : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hh' : Tendsto (fun n ↦ h n ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    he ▸ hr.tendsto.comp hh
  have hC : Tendsto (fun n ↦ C * h n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh'.const_mul C
  have hh'' : Tendsto (fun n ↦ (C * h n ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    he ▸ hr.tendsto.comp hC
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ M * (C * h n ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · exact (norm_integral_logBand_edge_le (hab n) (hh₀ n) (hh₁ n) hc hCg hCs hCt
      (hH n) (hZ n) (hM n) (hL n) (hQm n) (hTm n) (hQ n) (hpair n) (hgard n)
      (hcomp n) (hR n) (hT n)).2
  · simpa only [mul_zero] using hh''.const_mul M

private theorem logBandWeight_nonneg_of_ordered
    {F₀ : ℝ → ℝ} {n w : ℕ → ℝ} {k : ℝ}
    (hF₀ : ∀ u, 0 ≤ F₀ u) (hF₁ : ∀ u, F₀ u ≤ 1)
    (hl : ∀ u ≤ -1, F₀ u = 0) (hr : ∀ u ≥ 1, F₀ u = 1)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (j : ℕ) : 0 ≤ logBandWeight F₀ n w j k := by
  unfold logBandWeight
  by_cases hj : n j + w j ≤ k
  · rw [hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [hj]))]
    exact sub_nonneg.mpr (hF₁ _)
  · rw [hl _ ((div_le_iff₀ (hw (j + 1))).2 (by linarith only [horder j, lt_of_not_ge hj])), sub_zero]
    exact hF₀ _

/-- The principal real rapid bracket for the rescaled band test, including shrinking radial windows.
The derivative of each window cancels before any estimate, so the bound contains no inverse width.
Paper: the test function (8.33) and the last term of (8.35). -/
theorem abs_graph_join_logBand_symbol_rapid_bracket_le
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a H : ℝ} (ha : 0 < a)
    (J : ℕ) {F₀ φ : ℝ → ℝ} (hF : Differentiable ℝ F₀)
    (hF₀ : ∀ u, 0 ≤ F₀ u) (hF₁ : ∀ u, F₀ u ≤ 1)
    (hl : ∀ u ≤ -1, F₀ u = 0) (hr : ∀ u ≥ 1, F₀ u = 1)
    (hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1) (hw : ∀ j, 0 < w j)
    (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    {k Q : Space × Space → ℝ} {p : Space × Space} {V L C : ℝ}
    (hk : DifferentiableAt ℝ k p) (hL : 0 < L) (hC : 0 ≤ C)
    (hbelow : ∀ j ∈ scaledNarrowWindowActive n hn ha J H, L ≤ n j - w j)
    (hQ : Differentiable ℝ Q)
    (hbr : ∀ j ∈ scaledNarrowWindowActive n hn ha J H,
      |logBandRadialBracket k (fun x ↦ Q (x.1, (n j)⁻¹ • x.2)) p| ≤ C) :
    |logBandRadialBracket (fun x ↦ V / k x)
      (fun x ↦ logBandSymbol hn ha J F₀ φ w H (k x) x.1 x.2 Q) p| ≤ C * |V| / L ^ 2 := by
  let s := scaledNarrowWindowActive n hn ha J H
  let W := logBandWeight F₀ n w
  let θ (j : ℕ) := φ (n j / (Real.log (1 / H) / a))
  let Q' (j : ℕ) (x : Space × Space) := Q (x.1, (n j)⁻¹ • x.2)
  have he : (fun x : Space × Space ↦ logBandSymbol hn ha J F₀ φ w H (k x) x.1 x.2 Q) =
      fun x ↦ ∑ j ∈ s, ((θ j * W j (k x)) * Q' j x) := by
    funext x
    simp only [logBandSymbol, s, W, θ, Q', mul_assoc]
  rw [he]
  by_cases hp : L ≤ k p
  · have hW (j : ℕ) : 0 ≤ W j (k p) := logBandWeight_nonneg_of_ordered hF₀ hF₁ hl hr hw horder j
    refine abs_logBandRadialBracket_sum_windows_le s («ω» := fun j u ↦ θ j * W j u)
      (q := Q') hk hL hp (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      (fun j _ ↦ mul_nonneg (hφ _).1 (hW j)) ?_ hC hbr
    · apply DifferentiableAt.const_mul
      exact (hF.differentiableAt.comp _ ((differentiableAt_id.sub_const (n j)).div_const (w j))).sub
        (hF.differentiableAt.comp _ ((differentiableAt_id.sub_const (n (j + 1))).div_const (w (j + 1))))
    · exact hQ.differentiableAt.comp _ (differentiableAt_fst.prodMk
        (differentiableAt_snd.const_smul ((n j)⁻¹)))
    · exact (Finset.sum_le_sum (fun j _ ↦ mul_le_of_le_one_left (hW j) (hφ _).2)).trans
        (sum_logBandWeight_le_one s hF₀ hF₁ hl hr hw horder)
  · have hzero : (fun x : Space × Space ↦ ∑ j ∈ s, ((θ j * W j (k x)) * Q' j x)) =ᶠ[𝓝 p]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hk.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hp))] with x hx
      have hx' : k x < L := hx
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := hbelow j hj
      have hleft : (k x - n j) / w j ≤ -1 := (div_le_iff₀ (hw j)).mpr (by linarith only [hx', hj'])
      have hright : (k x - n (j + 1)) / w (j + 1) ≤ -1 :=
        (div_le_iff₀ (hw (j + 1))).mpr (by linarith only [hx', hj', horder j, hw j])
      simp only [W, logBandWeight, hl _ hleft, hl _ hright, sub_self, mul_zero, zero_mul]
    simp only [logBandRadialBracket, hzero.fderiv_eq, fderiv_const_apply, zero_apply,
      mul_zero, sub_self, Finset.sum_const_zero, abs_zero]
    exact div_nonneg (mul_nonneg hC (abs_nonneg _)) (sq_nonneg _)

/-- The top-cutoff term in the derivative of `logBandSymbol` is of inverse logarithmic size
uniformly in the number and widths of the bands. This is the term with the time derivative of the
factor `χ₀` in (8.33). -/
theorem abs_graph_join_logBand_top_le
    (s : Finset ℕ) {F₀ φ : ℝ → ℝ} {n w Q : ℕ → ℝ} {a H δ b D M k : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hH₁ : H < 1) (hn : ∀ j ∈ s, 0 ≤ n j)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hM : 0 ≤ M) (hQ : ∀ j ∈ s, |Q j| ≤ M)
    (hφ₀ : ∀ u ≥ b, φ u = 0) (hφ' : ∀ u, |deriv φ u| ≤ D)
    (hF₀ : ∀ u, 0 ≤ F₀ u) (hF₁ : ∀ u, F₀ u ≤ 1)
    (hl : ∀ u ≤ -1, F₀ u = 0) (hr : ∀ u ≥ 1, F₀ u = 1)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    let N := Real.log (1 / H) / a
    |∑ j ∈ s, deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
      (logBandWeight F₀ n w j k * Q j)| ≤ D * (b * |δ / a|) / N * M := by
  intro N
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  let C := D * (b * |δ / a|) / N
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hD (mul_nonneg hb (abs_nonneg _))) hN.le
  have hwgt (j : ℕ) : 0 ≤ logBandWeight F₀ n w j k := logBandWeight_nonneg_of_ordered hF₀ hF₁ hl hr hw horder j
  calc
    _ ≤ ∑ j ∈ s, |deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
        (logBandWeight F₀ n w j k * Q j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (C * M) * logBandWeight F₀ n w j k := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_mul (logBandWeight F₀ n w j k), abs_of_nonneg (hwgt j),
        mul_comm (logBandWeight F₀ n w j k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (abs_logBand_center_deriv_le ha hH hH₁ (hn j hj) hb hD hφ₀ hφ')
        (hQ j hj) (abs_nonneg _) hC) (hwgt j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hC hM)
        (sum_logBandWeight_le_one s hF₀ hF₁ hl hr hw horder)

private theorem eq_zero_of_logBand_comparison
    {C V : ℕ → ℕ → ℝ} {v e d : ℕ → ℝ} {r s : ℕ → ℕ → ℝ} {L : ℝ}
    (hV : ∀ J, Tendsto (V J) atTop (𝓝 (v J))) (hv : Tendsto v atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0)) (hs : ∀ J, Tendsto (s J) atTop (𝓝 0))
    (hcompare : ∀ J, ∀ᶠ n in atTop, |V J n - C J n| ≤ d J + r J n)
    (hcurrent : ∀ J, ∀ᶠ n in atTop, |C J n| ≤ e J + s J n) :
    L = 0 := by
  have hb (J : ℕ) : |v J| ≤ e J + d J := by
    have hvl : Tendsto (fun n ↦ |V J n|) atTop (𝓝 |v J|) := (hV J).abs
    have hrl : Tendsto (fun n ↦ (e J + s J n) + (d J + r J n)) atTop (𝓝 (e J + d J)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add (hs J)).add (tendsto_const_nhds.add (hr J))
    refine le_of_tendsto_of_tendsto hvl hrl ?_
    filter_upwards [hcompare J, hcurrent J] with n hn hc
    calc
      |V J n| = |C J n + (V J n - C J n)| := by rw [add_sub_cancel]
      _ ≤ |C J n| + |V J n - C J n| := abs_add_le _ _
      _ ≤ _ := add_le_add hc hn
  have hed : Tendsto (fun J ↦ e J + d J) atTop (𝓝 0) := by
    simpa only [add_zero] using he.add hd
  have h := le_of_tendsto_of_tendsto hv.abs hed (Eventually.of_forall hb)
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

private theorem tendsto_integral_graph_join_probe
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {D : Set X} (hD : MeasurableSet D)
    {e : X → Y} (he : Measurable e) {F : Y → ℝ}
    (hF : AEStronglyMeasurable F ((μ.restrict D).map e))
    {q : ℕ → X → ℝ} (hq : ∀ J, AEStronglyMeasurable (q J) μ)
    {M : X → ℝ} (hM : Integrable M μ) (hbound : ∀ J, ∀ᵐ x ∂μ, ‖q J x‖ ≤ M x)
    (hread : ∀ᵐ x ∂μ, Tendsto (fun J ↦ q J x) atTop (𝓝 (D.indicator (F ∘ e) x))) :
    Tendsto (fun J ↦ ∫ x, q J x ∂μ) atTop (𝓝 (∫ x, F x ∂(μ.restrict D).map e)) := by
  rw [integral_map he.aemeasurable hF, ← integral_indicator hD]
  exact tendsto_integral_of_dominated_convergence M hq hM hbound hread

private theorem aestronglyMeasurable_graph_join_ray_test
    {d : ℕ} {μ : Measure (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    {A : (Fin d → ℝ) → ℝ →ᵃ[ℝ] ((Fin d → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin d → ℝ) × ℝ ↦ A z.1 z.2))
    (hu : AEMeasurable u μ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x) μ := by
  have huA := hA.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hu)
  have hd : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fderiv ℝ f p.1 p.2) :=
    ((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  exact ((hd.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk huA.fst)).add
    (huA.snd.mul hf.continuous.measurable.aemeasurable)).aestronglyMeasurable

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)

/-- Read out the two signs from the four polarization limits on the same
subsequence, without a further compactness choice. The radian pairing takes
cycle-frequency inputs and performs the unitary dilation internally. -/
theorem graph_join_radian_pairing_limits_of_polarization
    {outer c : ℝ} (houter : 0 < outer) (hc : 0 < c)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : ContDiff ℝ ∞ B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ}
    (hphase : ∀ n, Measurable (phase n)) (hphase' : ∀ n t, phase n t ∈ weylPhaseTorus)
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 ≤ H n t)
    {X Y : ℕ → FT → ℂ} (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : ∀ n, MemLp (X n) 2 MFT) (hY : ∀ n, MemLp (Y n) 2 MFT)
    (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer))
    [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hp : p = (1 / 4 : ℝ≥0) • μ 3) (hm : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1)) :
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (phase n) (H n) (N n)
        (weylLpPolarization (X n) (Y n) j)) atTop (𝓝 (∫ x : Carrier outer, q x ∂μ j))) →
    ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      (Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n)
        (fun x ↦ highSignPlus (X n x) (Y n x))) atTop (𝓝 (∫ x : Carrier outer, q x ∂p))) ∧
      (Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n)
        (fun x ↦ highSignMinus (X n x) (Y n x))) atTop (𝓝 (∫ x : Carrier outer, q x ∂m))) := by
  intro χ ρ N hpair q hq
  obtain ⟨hχ, _, hχK, _, _⟩ := graph_source_cutoff_spec houter (lt_add_one outer)
  obtain ⟨hρ, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := measurable_const.sub hρ.continuous.measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (hρb x).2)]
    exact sub_le_self 1 (hρb x).1
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hH n)).log)
  obtain ⟨hP, hM⟩ := tendsto_graph_join_signed_diagonal_evaluated hc hell hB hχ
    (fun x hx ↦ Metric.ball_subset_closedBall (hχK hx)) hq hρm hρb' hphase hphase' hH hH₀ hNm
    (fun n t ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n t)))) hXm hYm hX hY
    (isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1))
    μ p m hp hm (fun j ↦ hpair j hq)
  exact ⟨hP.congr (fun n ↦ graph_join_diagonal_evaluated_eq_unitary_radian_midpoint
    volume B χ ρ q (phase n) (H n) (N n) _),
    hM.congr (fun n ↦ graph_join_diagonal_evaluated_eq_unitary_radian_midpoint
    volume B χ ρ q (phase n) (H n) (N n) _)⟩

/-- Transfer of the combined finite-scale balance to the localized pushforwards for (8.13) at `k =
∞`. The radian readouts are on a single extracted sequence. A separate outer index approximates the
localized ray tests; its error need not vanish in the inner limit. The balance retains the edge, top
cutoff and other defects. This transfer does not construct the comparison probes or their estimates.
-/
theorem graph_join_summed_weak_stationarity_of_logBand_comparison
    {outer : ℝ} {p m : Measure (Carrier outer)}
    (D : ℕ → Set (Carrier outer)) (hD : ∀ i, MeasurableSet (D i))
    (d : ℕ → ℕ) (eP eM : ∀ i, (↑(Carrier outer) : Type) → (Fin (d i) → ℝ))
    (heP : ∀ i, Measurable (eP i)) (heM : ∀ i, Measurable (eM i))
    (A : ∀ i, (Fin (d i) → ℝ) → ℝ →ᵃ[ℝ] ((Fin (d i) → ℝ) × ℝ))
    (uP uM : ∀ i, (Fin (d i) → ℝ) → ℝ)
    (hA : ∀ i, Continuous (fun z : (Fin (d i) → ℝ) × ℝ ↦ A i z.1 z.2))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m))) :
    let νP i := (p.restrict (D i)).map (eP i)
    let νM i := (m.restrict (D i)).map (eM i)
    (∀ i, AEMeasurable (uP i) (νP i)) → (∀ i, AEMeasurable (uM i) (νM i)) →
    (∀ i (f : (Fin (d i) → ℝ) → ℝ), ContDiff ℝ ∞ f →
      let FP := fun x ↦ fderiv ℝ f x (A i x (uP i x)).1 + (A i x (uP i x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A i x (uM i x)).1 + (A i x (uM i x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : (↑(Carrier outer) : Type) → ℝ)
        (C edge top defect rapid : ℕ → ℕ → ℝ) (ε η : ℕ → ℝ) (r s : ℕ → ℕ → ℝ),
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP p ∧ Integrable MM m ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂p, Tendsto (fun J ↦ qP J x) atTop (𝓝 ((D i).indicator (FP ∘ eP i) x))) ∧
        (∀ᵐ x : Carrier outer ∂m, Tendsto (fun J ↦ qM J x) atTop (𝓝 ((D i).indicator (FM ∘ eM i) x))) ∧
        (∀ J, ∀ᶠ n in atTop, C J n + edge J n + top J n + defect J n = rapid J n) ∧
        (∀ J, Tendsto (edge J) atTop (𝓝 0)) ∧ (∀ J, Tendsto (top J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (defect J) atTop (𝓝 0)) ∧
        Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧ (∀ J, Tendsto (s J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop, |rapid J n| ≤ ε J + s J n) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing B χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing B χ ρ (qM J) (phase n) (H n) (N n) (zM n) - C J n| ≤
            η J + r J n)) →
    ∀ i (f : (Fin (d i) → ℝ) → ℝ), ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (A i x (uP i x)).1 + (A i x (uP i x)).2 * f x ∂νP i) +
      (∫ x, fderiv ℝ f x (A i x (uM i x)).1 + (A i x (uM i x)).2 * f x ∂νM i) = 0 := by
  intro νP νM huP huM hprobe i f hf
  obtain ⟨qP, qM, MP, MM, C, edge, top, defect, rapid, ε, η, r, s, hq, hMP, hMM, hbP, hbM,
    hdP, hdM, hbal, hedge, htop, hdef, hε, hη, hr, hs, hrapid, hcompare⟩ := hprobe i f hf
  have hP := tendsto_integral_graph_join_probe (hD i) (heP i)
    (aestronglyMeasurable_graph_join_ray_test (hA i) (huP i) hf)
    (fun J ↦ ((hq J).1.continuous.measurable.comp measurable_subtypeVal).aestronglyMeasurable)
    hMP hbP hdP
  have hM := tendsto_integral_graph_join_probe (hD i) (heM i)
    (aestronglyMeasurable_graph_join_ray_test (hA i) (huM i) hf)
    (fun J ↦ ((hq J).2.continuous.measurable.comp measurable_subtypeVal).aestronglyMeasurable)
    hMM hbM hdM
  let s' (J n : ℕ) := s J n + |edge J n| + |top J n| + |defect J n|
  have hs' (J : ℕ) : Tendsto (s' J) atTop (𝓝 0) := by
    simpa only [s', abs_zero, add_zero] using (((hs J).add (hedge J).abs).add (htop J).abs).add (hdef J).abs
  refine eq_zero_of_logBand_comparison (fun J ↦ (hpairP (hq J).1).add (hpairM (hq J).2))
    (hP.add hM) hε hη hr hs' hcompare (fun J ↦ ?_)
  filter_upwards [hbal J, hrapid J] with n hbn hrn
  have he : C J n = rapid J n - edge J n - top J n - defect J n := by linarith only [hbn]
  rw [he]
  have h₁ := abs_sub_le (rapid J n) 0 (edge J n)
  have h₂ := abs_sub_le (rapid J n - edge J n) 0 (top J n)
  have h₃ := abs_sub_le (rapid J n - edge J n - top J n) 0 (defect J n)
  simp only [sub_zero, zero_sub, abs_neg] at h₁ h₂ h₃
  dsimp only [s']
  linarith only [h₁, h₂, h₃, hrn]

end NLW
