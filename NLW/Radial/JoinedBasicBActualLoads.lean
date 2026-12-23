module

public import NLW.Radial.JoinedCombinedError
public import NLW.Radial.JoinedPairedDefect

import all NLW.Radial.JoinedCombinedError

/-!
# Native chart loads and fixed-width error pairings

For a degree-zero smooth joined mode, the averaged native chart load is
the phase derivative. For fixed-width perturbations, the two signed chart
pairings and the additional shell pairing have bounds in terms of the
chart readouts, their source conversions, and the weighted embeddings.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

/-- Section 5.4, (5.37) and Lemma 5.5. The degree-zero native mode has zero angular load. Its
continuous modal readback gives the chart fields and their phase derivatives, with zero first load
defect. -/
theorem JoinedSmoothJetMode.average_chart_load_degree_zero
    {ι : Type*} {R a b S ε τ : ℝ} {Ω : ℝ × ℝ}
    (mode : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hε : 0 < ε) (hdegree : mode.degree = 0)
    (B : ι → Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ)) →L[ℂ] PlaneL2) :
    let Y : C(UnitSphere, ℝ) :=
      ⟨fun y => mode.harmonic y, mode.solid.contDiff.continuous.comp continuous_subtypeVal⟩
    let q := shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
      joinedShellKernel integrable_joinedShellKernel τ (mode.joinedWaveRadialAmplitudeLp hab)
    let d : ℂ := Complex.I * ↑(ε * matchedBallFrequency mode.frequency Ω ε)
    let u : ι → C(OuterTorus, PlaneL2) := fun i =>
      ⟨fun θ => B i (joinedWaveModalFamily (J := S) mode.frequency Y q θ),
        (B i).continuous.comp (joinedWaveModalFamily (J := S) mode.frequency Y q).continuous⟩
    let v : ι → C(OuterTorus, PlaneL2) := fun i =>
      ⟨fun θ => B i (joinedWaveModalFamily (J := S) mode.frequency Y (d • q) θ),
        (B i).continuous.comp
          (joinedWaveModalFamily (J := S) mode.frequency Y (d • q)).continuous⟩
    let u₀ := joinedNativePhaseSliceLine a b S
      (joinedShellAverage a b S τ ((mode.jet ε Ω S hR hab).snd.fst 1))
    let l := joinedNativePhaseSliceLine a b S
      (joinedShellAverage a b S τ (mode.nativeWaveLoad hab ε S Ω))
    (∀ i θ, HasDerivAt (fun t => u i
      (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • Ω) t)) (v i θ) 0) ∧
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i, B i (u₀ θ) = u i θ ∧
      ‖B i (l θ) - v i θ‖ ≤ (0 * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖) := by
  intro Y q d u v u₀ l
  obtain ⟨hphase, hload⟩ :=
    mode.joinedNativePhaseSliceLine_average_waveLoad_split
      (S := S) (τ := τ) (Ω := Ω) hR hab hε
  have hradial := mode.joinedNativePhaseSliceLine_average_radial
    (J := S) (ε := ε) (τ := τ) (Ω := Ω) hR hab
  have hload₀ : l =ᵐ[outerTorusMeasure]
      joinedWaveModalFamily (J := S) mode.frequency Y (d • q) := by
    filter_upwards [hload] with θ hθ
    simp only [hdegree, Nat.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero,
      zero_smul, smul_zero, sub_zero] at hθ
    exact hθ
  constructor
  · intro i θ
    exact ((B i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hphase θ)
  · filter_upwards [hradial, hload₀] with θ hθ hℓ i
    refine ⟨congrArg (B i) hθ, ?_⟩
    have heq : B i (l θ) = v i θ := congrArg (B i) hℓ
    rw [heq, sub_self, norm_zero, zero_mul, zero_mul]

/-- Section 5.4, (5.37). A continuous representative of a zero-extended radial amplitude forces both
interior traces to vanish. This applies before requiring any derivatives of the full-line
representative. -/
theorem endpoint_eq_zero_of_ae_eq_shell_zero_extension
    {a b : ℝ} (hab : a < b) {Q G : ℝ → ℂ}
    (hQ : ContinuousOn Q (Icc a b)) (hG : Continuous G)
    (h : G =ᵐ[(volume : Measure ℝ)] (Ioc a b).indicator Q) :
    Q a = 0 ∧ Q b = 0 := by
  have hmid : G =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] Q := by
    filter_upwards [ae_restrict_of_ae h,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo : MeasurableSet (Ioo a b))]
      with x hx hmem
    rw [hx, indicator_of_mem (show x ∈ Ioc a b from ⟨hmem.1, hmem.2.le⟩)]
  have hclosed : EqOn G Q (Icc a b) :=
    (Measure.eqOn_open_of_ae_eq hmid isOpen_Ioo hG.continuousOn
      (hQ.mono Ioo_subset_Icc_self)).of_subset_closure hG.continuousOn hQ
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  have hleft : G =ᵐ[(volume : Measure ℝ).restrict (Iio a)] fun _ => (0 : ℂ) := by
    filter_upwards [ae_restrict_of_ae h,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Iio : MeasurableSet (Iio a))]
      with x hx hmem
    have hn : x ∉ Ioc a b := fun hx' => (not_lt_of_ge hmem.le) hx'.1
    rw [hx, indicator_of_notMem hn]
  have hright : G =ᵐ[(volume : Measure ℝ).restrict (Ioi b)] fun _ => (0 : ℂ) := by
    filter_upwards [ae_restrict_of_ae h,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi b))]
      with x hx hmem
    have hn : x ∉ Ioc a b := fun hx' => (not_le_of_gt hmem) hx'.2
    rw [hx, indicator_of_notMem hn]
  have ha : G a = 0 :=
    (Measure.eqOn_open_of_ae_eq hleft isOpen_Iio hG.continuousOn continuousOn_const).closure
      hG continuous_const (by rw [closure_Iio]; exact le_rfl)
  have hb : G b = 0 :=
    (Measure.eqOn_open_of_ae_eq hright isOpen_Ioi hG.continuousOn continuousOn_const).closure
      hG continuous_const (by rw [closure_Ioi]; exact le_rfl)
  exact ⟨(hclosed (left_mem_Icc.mpr hab.le)).symm.trans ha,
    (hclosed (right_mem_Icc.mpr hab.le)).symm.trans hb⟩

section FixedWidth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def joinedScaledReadout {X : Type*} [TopologicalSpace X]
    (σ : C(X, ℝ)) (F : C(X, E →L[ℝ] ℝ)) (e : E) : C(X, ℝ) :=
  ⟨fun z => σ z * F z e, σ.continuous.mul (F.continuous.clm_apply continuous_const)⟩

private theorem norm_joinedScaledReadout_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (σ : C(X, ℝ)) (F : C(X, E →L[ℝ] ℝ)) (e : E)
    {K D Z : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hσ : ∀ z, ‖σ z‖ ≤ K) (hF : ∀ z, ‖F z‖ ≤ D) (he : ‖e‖ ≤ Z) :
    ‖joinedScaledReadout σ F e‖ ≤ K * D * Z := by
  have hZ := (norm_nonneg e).trans he
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hK hD) hZ)).2
  intro z
  change ‖σ z * F z e‖ ≤ _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hσ z) (((F z).le_opNorm e).trans
    (mul_le_mul (hF z) he (norm_nonneg e) hD)) (norm_nonneg _) hK

private theorem inner_joinedReadout_toLp {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (f : C(X, ℝ)) (t : Lp ℝ 2 μ) :
    ⟪(ContinuousMap.toLp 2 μ ℝ) f, t⟫_ℝ = ∫ z, f z * t z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ f] with z hz
  rw [Real.inner_apply, hz, mul_comm]

private theorem abs_integral_joinedReadout_le {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (f : C(X, ℝ)) (t : Lp ℝ 2 μ)
    {A Z : ℝ} (hf : ‖f‖ ≤ A) (ht : ‖t‖ ≤ Z) :
    |∫ z, f z * t z ∂μ| ≤
      ‖(ContinuousMap.toLp 2 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ)‖ * A * Z := by
  rw [← inner_joinedReadout_toLp]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (((ContinuousMap.toLp 2 μ ℝ).le_opNorm f).trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg _))) ht (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg f) hf)))

/-- Section 5.4, (5.40) and Lemma 5.6. The fixed-width perturbation supplies both signed chart
bounds and the additional shell pairing bound from pointwise bounds on the chart functionals. The
conversion and embedding cost includes both native restrictions of each chart contribution. -/
theorem joinedNativeFixedWidthPerturbation_pairing_budgets
    {ε α width δ R a b S Berr C Z : ℝ} {m : ℕ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
    (ρb : C(BallForcingDomain R, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hw : 0 < width) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (B O : C(Annulus, E →L[ℝ] ℝ)) (e : E)
    (tb : Lp ℝ 2 (ballForcingMeasure R ρb)) (M T : JoinedPhysicalShellScalarL2 a b S)
    (hB : ∀ z, ‖B z‖ ≤ ε ^ Berr) (hO : ∀ z, ‖O z‖ ≤ ε ^ Berr)
    (he : ‖e‖ ≤ Z) (htb : ‖tb‖ ≤ Z) (hM : ‖M‖ ≤ Z) (hT : ‖T‖ ≤ Z) :
    let μb := ballForcingMeasure R ρb
    let μx := shellForcingMeasure a b S 1
    let nb := ‖(ContinuousMap.toLp 2 μb ℝ :
      C(BallForcingDomain R, ℝ) →L[ℝ] Lp ℝ 2 μb)‖
    let nx := ‖(ContinuousMap.toLp 2 μx ℝ :
      C(ShellForcingDomain a b, ℝ) →L[ℝ] Lp ℝ 2 μx)‖
    let σb := joinedBallInverseSourceScale (R := R) ε α width hε hα hw hd hd₀
    let σx := joinedShellSourceScale (a := a) (xc := b) ε α width δ Ω hH hα hw hδ hd
    let K := max 1 (max ‖σb‖ ‖σx‖)
    let iso := joinedShellForcingStripIsometry a b S
    let q := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb 1 hH hε hα hw hδ hd hd₀ B O e
    let test : JoinedL2Source R a b S ρb 1 := WithLp.toLp 1 (tb, iso.symm M)
    let err := joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε hα hw hδ hd hd₀ B O e test
    (nb + 2 * nx) * K ≤ C * (1 + ε⁻¹) ^ m →
    |err.2| ≤ ε ^ Berr * C * (1 + ε⁻¹) ^ m * Z ^ 2 ∧
    |err.1| ≤ ε ^ Berr * C * (1 + ε⁻¹) ^ m * Z ^ 2 ∧
    |⟪iso q.snd, T⟫_ℝ| ≤ ε ^ Berr * C * (1 + ε⁻¹) ^ m * Z ^ 2 := by
  intro μb μx nb nx σb σx K iso q test err hcost
  let cb : C(BallForcingDomain R, Annulus) := joinedNativeAnnularCoordinates
  let cx : C(ShellForcingDomain a b, Annulus) := joinedNativeAnnularCoordinates
  let forward : C(Annulus, Annulus) :=
    ⟨joinedAnnularChart ε α width Ω H, continuous_joinedAnnularChart ε α width Ω hH⟩
  let backward := joinedAnnularClampedInverse ε α width δ Ω hH hα hw hδ
  let bb := joinedScaledReadout (1 : C(BallForcingDomain R, ℝ)) (B.comp cb) e
  let bx := joinedScaledReadout σb (O.comp (forward.comp cb)) e
  let xb := joinedScaledReadout σx (B.comp (backward.comp cx)) e
  let xx := joinedScaledReadout (1 : C(ShellForcingDomain a b, ℝ)) (O.comp cx) e
  let D := ε ^ Berr
  let tx := iso.symm M
  let tt := iso.symm T
  have hD : 0 ≤ D := Real.rpow_nonneg hε.le _
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hσb : ∀ z, ‖σb z‖ ≤ K := fun z =>
    (ContinuousMap.norm_coe_le_norm σb z).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hσx : ∀ z, ‖σx z‖ ≤ K := fun z =>
    (ContinuousMap.norm_coe_le_norm σx z).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hbb : ‖bb‖ ≤ K * D * Z :=
    norm_joinedScaledReadout_le _ _ e hK₀ hD
      (fun _ => by simpa only [one_apply, norm_one] using hK) (fun z => hB (cb z)) he
  have hbx : ‖bx‖ ≤ K * D * Z :=
    norm_joinedScaledReadout_le _ _ e hK₀ hD hσb (fun z => hO (forward (cb z))) he
  have hxb : ‖xb‖ ≤ K * D * Z :=
    norm_joinedScaledReadout_le _ _ e hK₀ hD hσx (fun z => hB (backward (cx z))) he
  have hxx : ‖xx‖ ≤ K * D * Z :=
    norm_joinedScaledReadout_le _ _ e hK₀ hD
      (fun _ => by simpa only [one_apply, norm_one] using hK) (fun z => hO (cx z)) he
  have htx : ‖tx‖ ≤ Z := (iso.symm.norm_map M).trans_le hM
  have htt : ‖tt‖ ≤ Z := (iso.symm.norm_map T).trans_le hT
  have hbb' (z : BallForcingDomain R) : bb z = B (cb z) e := by
    change (1 : ℝ) * B (cb z) e = B (cb z) e
    exact one_mul _
  have hxx' (z : ShellForcingDomain a b) : xx z = O (cx z) e := by
    change (1 : ℝ) * O (cx z) e = O (cx z) e
    exact one_mul _
  have hbB := abs_integral_joinedReadout_le (μ := μb) bb tb hbb htb
  have hbO := abs_integral_joinedReadout_le (μ := μb) bx tb hbx htb
  have hxB := abs_integral_joinedReadout_le (μ := μx) xb tx hxb htx
  have hxO := abs_integral_joinedReadout_le (μ := μx) xx tx hxx htx
  have hnb : 0 ≤ nb := norm_nonneg
    (ContinuousMap.toLp 2 μb ℝ : C(BallForcingDomain R, ℝ) →L[ℝ] Lp ℝ 2 μb)
  have hnx : 0 ≤ nx := norm_nonneg
    (ContinuousMap.toLp 2 μx ℝ : C(ShellForcingDomain a b, ℝ) →L[ℝ] Lp ℝ 2 μx)
  have henergy : 0 ≤ D * Z ^ 2 := mul_nonneg hD (sq_nonneg Z)
  have hbudget : (nb + 2 * nx) * K * (D * Z ^ 2) ≤
      ε ^ Berr * C * (1 + ε⁻¹) ^ m * Z ^ 2 :=
    (mul_le_mul_of_nonneg_right hcost henergy).trans_eq (by dsimp only [D]; ring)
  have hlocal : nb * (K * D * Z) * Z + nx * (K * D * Z) * Z ≤
      ε ^ Berr * C * (1 + ε⁻¹) ^ m * Z ^ 2 := by
    calc
      _ = (nb + nx) * K * (D * Z ^ 2) := by ring
      _ ≤ (nb + 2 * nx) * K * (D * Z ^ 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hnx]) hK₀) henergy
      _ ≤ _ := hbudget
  refine ⟨?_, ?_, ?_⟩
  · change |(∫ z, O (cx z) e * tx z ∂μx) - (∫ z, bx z * tb z ∂μb)| ≤ _
    simp only [hxx'] at hxO
    exact (abs_sub _ _).trans ((add_le_add hxO hbO).trans
      ((add_comm _ _).le.trans hlocal))
  · change |(∫ z, xb z * tx z ∂μx) - (∫ z, B (cb z) e * tb z ∂μb)| ≤ _
    simp only [hbb'] at hbB
    exact (abs_sub _ _).trans ((add_le_add hxB hbB).trans
      ((add_comm _ _).le.trans hlocal))
  · let testT : JoinedL2Source R a b S ρb 1 := WithLp.toLp 1 (tb, tt)
    have hread := (inner_joinedNativeFixedWidthPerturbation_eq_integrals
      (Ω := Ω) ρb 1 hH hε hα hw hδ hd hd₀ B O e testT).2
    have hsource : ⟪q.snd, tt⟫_ℝ = ∫ z, (xb z + xx z) * tt z ∂μx := by
      simp only [hxx']
      exact hread
    have hsplit :
        (∫ z, (xb z + xx z) * tt z ∂μx) =
          (∫ z, xb z * tt z ∂μx) + (∫ z, xx z * tt z ∂μx) := by
      change (∫ z, (xb + xx) z * tt z ∂μx) = _
      rw [← inner_joinedReadout_toLp (xb + xx) tt, map_add, inner_add_left,
        inner_joinedReadout_toLp, inner_joinedReadout_toLp]
    have hpreserve : ⟪iso q.snd, T⟫_ℝ = ⟪q.snd, tt⟫_ℝ := by
      change ⟪iso q.snd, T⟫_ℝ = ⟪q.snd, iso.symm T⟫_ℝ
      rw [← iso.inner_map_map q.snd (iso.symm T), iso.apply_symm_apply]
    rw [hpreserve, hsource, hsplit]
    refine (abs_add_le _ _).trans ((add_le_add
      (abs_integral_joinedReadout_le (μ := μx) xb tt hxb htt)
      (abs_integral_joinedReadout_le (μ := μx) xx tt hxx htt)).trans ?_)
    exact (show nx * (K * D * Z) * Z + nx * (K * D * Z) * Z =
      (2 * nx) * K * (D * Z ^ 2) by ring).le.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnb) hK₀) henergy).trans hbudget)

end FixedWidth

end NLW
