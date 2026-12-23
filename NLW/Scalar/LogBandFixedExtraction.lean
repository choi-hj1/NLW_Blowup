module

public import NLW.Scalar.LogBandPairingLimit

import NLW.Scalar.FourierField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Fixed logarithmic bands in compactified Weyl extraction -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace FourierTransform BigOperators SchwartzMap

/-- Transfer a profile with a constant tail to the compactified real coordinate. -/
@[expose] noncomputable def compactifyProfile (f : ℝ → ℝ) (a u : ℝ) : ℝ :=
  if u < 1 then f (u / (1 - u)) else a

private theorem contDiff_compactifyProfile {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ b) (ht : ∀ t ≥ b, f t = a) :
    ContDiff ℝ ∞ (compactifyProfile f a) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u < 1
  · refine (hf.contDiffAt.comp u
      (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hu.ne'))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with v hv
    exact ite_eq_left hv
  · let d := 1 - 1 / (b + 2)
    have hden : 0 < b + 2 := by linarith
    have hd : d < 1 := sub_lt_self _ (one_div_pos.mpr hden)
    refine (contDiffAt_const (c := a)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (hd.trans_le (le_of_not_gt hu))] with v hv
    by_cases hv₁ : v < 1
    · rw [compactifyProfile, ite_eq_left hv₁]
      apply ht
      apply (le_div_iff₀ (sub_pos.mpr hv₁)).2
      have hsmall : 1 - v < 1 / (b + 2) := by dsimp [d] at hv; linarith
      have h := (lt_div_iff₀ hden).1 hsmall
      nlinarith only [h, hv₁]
    · exact ite_eq_right hv₁

/-- Smoothly floor a quadratic form below the ellipticity bound. -/
@[expose] noncomputable def positiveMetricFloor (c q : ℝ) : ℝ :=
  c / 2 + Real.smoothTransition ((q - c / 2) / (c / 2)) * (q - c / 2)

private theorem positiveMetricFloor_pos {c : ℝ} (hc : 0 < c) (q : ℝ) :
    0 < positiveMetricFloor c q := by
  unfold positiveMetricFloor
  by_cases hq : q ≤ c / 2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq) (by positivity)), zero_mul, add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hq)))

private theorem positiveMetricFloor_eq {c q : ℝ} (hc : 0 < c) (hq : c ≤ q) :
    positiveMetricFloor c q = q := by
  unfold positiveMetricFloor
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by linarith)),
    one_mul]
  ring

/-- A globally smooth extension of the fixed-band compactified comparison test.
The floor acts only below the ellipticity bound for unit directions. -/
@[expose] noncomputable def logBandSmoothCompactTest {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (c n w : ℝ)
    (Q : P × Space × Space → ℂ) (x : P × Space × Space × (ℝ × ℝ)) : ℂ :=
  let (p, y, d, u, l) := x
  let q := ⟪d, Blim (p, y) d⟫_ℝ
  ((compactifyProfile (fun k ↦ F ((k - n) / w)) 1 u * compactifyProfile φ 0 l : ℝ) : ℂ) *
    Q (p, y, (Real.sqrt (positiveMetricFloor c q))⁻¹ • d)

/-- Both scale faces are smooth because the relevant profiles are constant
for sufficiently large uncompactified arguments. -/
theorem contDiff_logBandSmoothCompactTest {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Blim : P × Space → Space →L[ℝ] Space} {F φ : ℝ → ℝ} {c n w b : ℝ}
    {Q : P × Space × Space → ℂ} (hc : 0 < c) (hw : 0 < w) (hb : 0 ≤ b)
    (hBlim : ContDiff ℝ ∞ Blim) (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (logBandSmoothCompactTest Blim F φ c n w Q) := by
  have hEdge : ContDiff ℝ ∞ (compactifyProfile (fun k ↦ F ((k - n) / w)) 1) :=
    contDiff_compactifyProfile (hF.comp ((contDiff_id.sub contDiff_const).div_const _))
      (le_max_left 0 (n + w)) (fun t ht ↦ hr _ ((le_div_iff₀ hw).2
        (by linarith [le_max_right 0 (n + w)])))
  have hCut := contDiff_compactifyProfile hφ hb hφr
  have hFloor : ContDiff ℝ ∞ (positiveMetricFloor c) := by
    unfold positiveMetricFloor
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))
  let q (x : P × Space × Space × (ℝ × ℝ)) := ⟪x.2.2.1, Blim (x.1, x.2.1) x.2.2.1⟫_ℝ
  have hq : ContDiff ℝ ∞ q := by
    dsimp [q]
    exact contDiff_snd.snd.fst.inner ℝ ((hBlim.comp
      (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd.fst)
  have hpos (x) : 0 < positiveMetricFloor c (q x) := positiveMetricFloor_pos hc _
  have hscale : ContDiff ℝ ∞ (fun x ↦ (Real.sqrt (positiveMetricFloor c (q x)))⁻¹) :=
    ((hFloor.comp hq).sqrt (fun x ↦ (hpos x).ne')).inv (fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne')
  exact (Complex.ofRealCLM.contDiff.comp ((hEdge.comp contDiff_snd.snd.snd.fst).mul
    (hCut.comp contDiff_snd.snd.snd.snd))).mul
    (hQ.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hscale.smul contDiff_snd.snd.fst))))

/-- On directions where the limiting metric quadratic form is at least its
ellipticity constant, the smooth test gives the exact comparison value. -/
theorem logBandSmoothCompactTest_eq {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) {c : ℝ} (n w : ℝ)
    (Q : P × Space × Space → ℂ) (p : P) (y d : Space) (u l : ℝ)
    (hc : 0 < c) (hq : c ≤ ⟪d, Blim (p, y) d⟫_ℝ) :
    logBandSmoothCompactTest Blim F φ c n w Q (p, y, d, u, l) =
      logBandFixedCompactTest Blim F φ n w Q (p, y, d, u, l) := by
  simp only [logBandSmoothCompactTest, logBandFixedCompactTest, compactifyProfile,
    positiveMetricFloor_eq hc hq]

/-- The low-frequency cutoff makes the exact comparison identity valid even
at the zero covector, where there is no unit direction. -/
theorem compactWeylTestWithDirection_logBandSmoothCompactTest {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ) (hρ : ρ 0 = 0)
    (F φ : ℝ → ℝ) {c : ℝ} (n w : ℝ) (Q : P × Space × Space → ℂ)
    (p : P) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ y : Space)
    (hc : 0 < c) (hEll : ∀ d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p, y) d⟫_ℝ) :
    let k := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    let d := ‖ξ‖⁻¹ • ξ
    compactWeylTestWithDirection B χ ρ (logBandSmoothCompactTest Blim F φ c n w Q) p H N ξ y =
      ρ ξ * (χ y * ((F ((k - n) / w) * φ (k / N) : ℝ) : ℂ) *
        Q (p, y, (Real.sqrt ⟪d, Blim (p, y) d⟫_ℝ)⁻¹ • d)) := by
  intro k d
  rw [← compactWeylTestWithDirection_logBandFixedCompactTest B Blim χ ρ F φ n w Q p hH hN ξ y]
  by_cases hξ : ξ = 0
  · simp only [hξ, compactWeylTestWithDirection, hρ, zero_mul]
  · have hd : ‖d‖ = 1 := by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hq := hEll d
    rw [hd, one_pow, mul_one] at hq
    change ρ ξ * (χ y * logBandSmoothCompactTest Blim F φ c n w Q
      (p, y, d, twoScaleCoordinates k N)) =
      ρ ξ * (χ y * logBandFixedCompactTest Blim F φ n w Q (p, y, d, twoScaleCoordinates k N))
    rw [logBandSmoothCompactTest_eq Blim F φ n w Q p y d _ _ hc hq]

/-- The evaluated symbol has spatial support inside that of the plateau. -/
theorem tsupport_compactWeylTestWithDirection_subset {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ) (p : P) (H N : ℝ) (ξ : Space) :
    tsupport (compactWeylTestWithDirection B χ ρ Q p H N ξ) ⊆ tsupport χ :=
  tsupport_mul_subset_right.trans tsupport_mul_subset_left

/-- For a fixed band the mixed jets of the evaluated comparison obey the
ordinary Weyl bounds with constants independent of both scales. -/
theorem exists_logBandSmoothCompactTest_mixed_jet
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B Blim : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {F φ : ℝ → ℝ} {Q : P × Space × Space → ℂ}
    {c c' ε R n w b : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c) (hc' : 0 < c')
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hb : 0 ≤ b) (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0) (hQ : ContDiff ℝ ∞ Q)
    (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ ξ y,
      ‖iteratedFDeriv ℝ i (fun η ↦ iteratedFDeriv ℝ j
        (compactWeylTestWithDirection B χ ρ (logBandSmoothCompactTest Blim F φ c' n w Q)
          p H N η) y) ξ‖ ≤ D * (japaneseBracket ξ)⁻¹ ^ i :=
  exists_uniform_mixed_jet_compactWeylTestWithDirection hA hK hc hEll hB hχ hχK
    (contDiff_logBandSmoothCompactTest hc' hw hb hBlim hF hφ hr hφr hQ) hρ hε hlo hhi i j

private theorem contDiff_evaluated_spatial_slice
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    {p : P} {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ : Space)
    (hEll : ∀ y, 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    ContDiff ℝ ∞ (compactWeylTestWithDirection B χ ρ Q p H N ξ) := by
  have hb : ContDiff ℝ ∞ (fun y ↦ B (p, y) ξ) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  let k (y : Space) := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul
    ((contDiff_const.add (contDiff_const.inner ℝ hb)).sqrt
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hEll y)).ne'))
  have hk₀ (y : Space) : 0 ≤ k y := mul_nonneg hH (Real.sqrt_nonneg _)
  have hkn : ContDiff ℝ ∞ (fun y ↦ k y / N) := hk.div_const _
  have hk₁ : ContDiff ℝ ∞ (fun y ↦ k y / (1 + k y)) :=
    hk.div (contDiff_const.add hk) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hk₀ y)).ne')
  have hk₂ : ContDiff ℝ ∞ (fun y ↦ (k y / N) / (1 + k y / N)) :=
    hkn.div (contDiff_const.add hkn) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (hk₀ y) hN.le)).ne')
  exact contDiff_const.mul (hχ.mul (hQ.comp (contDiff_const.prodMk
    (contDiff_id.prodMk (contDiff_const.prodMk (hk₁.prodMk hk₂))))))

private theorem measurable_evaluated_spatial_symbol
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} (hB : Continuous B)
    (hχ : Continuous χ) (hρ : Continuous ρ) (hQ : Continuous Q)
    (p : P) (H N : ℝ) :
    Measurable (fun q : Space × Space ↦ compactWeylTestWithDirection B χ ρ Q p H N q.1 q.2) := by
  let f := compactWeylTestWithDirection B χ ρ Q p H N
  change Measurable (fun q : Space × Space ↦ f q.1 q.2)
  unfold f compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
  have hBc : Continuous (fun q : Space × Space ↦ B (p, q.2) q.1) :=
    (hB.comp (continuous_const.prodMk continuous_snd)).clm_apply continuous_fst
  have hquad : Continuous (fun q : Space × Space ↦ ⟪q.1, B (p, q.2) q.1⟫_ℝ) :=
    continuous_fst.inner hBc
  have hkm := ((continuous_const (y := H)).mul (Real.continuous_sqrt.comp
    ((continuous_const (y := (1 : ℝ))).add hquad))).measurable
  have hdm : Measurable (fun q : Space × Space ↦ ‖q.1‖⁻¹ • q.1) :=
    measurable_fst.norm.inv.smul measurable_fst
  have hlm := hkm.div_const N
  exact (hρ.measurable.comp measurable_fst).mul
    ((hχ.measurable.comp measurable_snd).mul
      (hQ.measurable.comp (measurable_const.prodMk (measurable_snd.prodMk
        (hdm.prodMk ((hkm.div (measurable_const.add hkm)).prodMk
          (hlm.div (measurable_const.add hlm))))))))

section Pairings

variable {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
  {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
  {χ ρ : Space → ℝ} {c ε R : ℝ}
  (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
  (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
  (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
  (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
  (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)

include hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi

private theorem evaluatedWeylPairing_integrability
    {Q : P × Space × Space × (ℝ × ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {p : T → P} {H N : T → ℝ} (hp : Measurable p) (hpA : ∀ t, p t ∈ A)
    (hHm : Measurable H) (hH : ∀ t, 0 ≤ H t) (hNm : Measurable N) (hN : ∀ t, 0 < N t)
    (u : T → 𝓢(Space, ℂ)) (hu : Measurable (fun x : T × Space ↦ u x.1 x.2))
    (hu₂ : MemLp (fun x : T × Space ↦ u x.1 x.2) 2 (τ.prod volume)) :
    let a := evaluatedWeylJointAmplitude B χ ρ Q p H N
    (∀ t ξ, Integrable (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
      (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun x ↦ (Q x : ℂ)) (p t) (H t) (N t) ξ)) ∧
    (∀ t ξ, Integrable (fun z ↦ a (t, z, ξ - (1 / 2 : ℝ) • z) * u t (ξ - z))) ∧
    Integrable (fun x : T × Space ↦
      timeWeylShiftIntegral volume a (fun x ↦ u x.1 x.2) x * star (u x.1 x.2)) (τ.prod volume) := by
  intro a
  let χc (y : Space) : ℂ := χ y
  let ρc (ξ : Space) : ℂ := (ρ ξ : ℂ) ^ 2
  let Qc (x : P × Space × Space × (ℝ × ℝ)) : ℂ := Q x
  have hχc := Complex.ofRealCLM.contDiff.comp hχ
  have hQc := Complex.ofRealCLM.contDiff.comp hQ
  have hρc : ContDiff ℝ ∞ ρc := (Complex.ofRealCLM.contDiff.comp hρ).pow 2
  have hsχ : Function.support χc ⊆ Function.support χ := by
    intro y hy hzero
    exact hy (by simp [χc, hzero])
  have hχcK : tsupport χc ⊆ K := (closure_mono hsχ).trans hχK
  have hlo' (ξ : Space) (hξ : ‖ξ‖ < ε) : ρc ξ = 0 := by simp [ρc, hlo ξ hξ]
  have hhi' (ξ : Space) (hξ : R ≤ ‖ξ‖) : ρc ξ = 1 := by simp [ρc, hhi ξ hξ]
  have hρc₁ (ξ : Space) : ‖ρc ξ‖ ≤ 1 := by
    rw [show ρc ξ = (ρ ξ : ℂ) ^ 2 from rfl, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hρb ξ)
  let f (t : T) := compactWeylTestWithDirection B χc ρc Qc (p t) (H t) (N t)
  have hs (t : T) (ξ : Space) : ContDiff ℝ ∞ (f t ξ) :=
    contDiff_evaluated_spatial_slice hB hχc hQc (hH t) (hN t) ξ
      (fun y ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hpA t) y ξ))
  have hfK (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K :=
    (tsupport_compactWeylTestWithDirection_subset B χc ρc Qc _ _ _ _).trans hχcK
  have hj (j : Fin 9) := exists_uniform_mixed_jet_compactWeylTestWithDirection
    hA hK hc hEll hB hχc hχcK hQc hρc hε hlo' hhi' 0 (j : ℕ)
  choose D hD hjet using hj
  let C := compactFourierDecayConstant 4 K * ∑ j, D j
  have hC : 0 ≤ C := mul_nonneg (by unfold compactFourierDecayConstant; positivity)
    (Finset.sum_nonneg fun j _ ↦ hD j)
  have hbound (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ C * japaneseBracket z ^ (-8 : ℤ) := by
    apply norm_fourier_le_compact_derivative_bound (n := 4) hK
      ((hs t ξ).of_le (by simp)) (hfK t ξ) _ z
    intro j hj y
    let i : Fin 9 := ⟨j, Nat.lt_succ_of_le hj⟩
    have hb := hjet i (p t) (hpA t) (H t) (hH t) (N t) (hN t) ξ y
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ ↦ hD i) (Finset.mem_univ i))
  have hW : Integrable (fun z : Space ↦ C * japaneseBracket z ^ (-8 : ℤ)) := by
    refine (integrable_japaneseBracket_neg_four.const_mul C).mono' ?_ ?_
    · exact (continuous_const.mul (lipschitzWith_japaneseBracket.continuous.zpow₀ _
        (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).aestronglyMeasurable
    · exact .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hC (zpow_nonneg (japaneseBracket_pos z).le _))]
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num)) hC
  refine ⟨fun t ξ ↦ (hs t ξ).continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure (hfK t ξ)), fun t ξ ↦ ?_, ?_⟩
  · refine (hW.mul_const (SchwartzMap.seminorm ℝ 0 0 (u t))).mono' ?_ ?_
    · have hfb := measurable_evaluated_spatial_symbol hB.continuous hχc.continuous
        hρc.continuous hQc.continuous (p t) (H t) (N t)
      have harg : Measurable (fun z : Space ↦ (ξ - (1 / 2 : ℝ) • z, z)) :=
        (measurable_const.sub (measurable_id.const_smul (1 / 2 : ℝ))).prodMk measurable_id
      exact (((measurable_spatialFourierSlices hfb).comp harg).mul
        ((u t).continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact .of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul (hbound t z _) (SchwartzMap.norm_le_seminorm ℝ (u t) _)
          (norm_nonneg _) (mul_nonneg hC (zpow_nonneg (japaneseBracket_pos z).le _))
  · obtain ⟨_, _, hmem⟩ := memLp_timeWeylShiftIntegral_compactWeylTest (τ := τ)
      hA hK hc hEll hB hχc hχcK hQc
    have hd (ξ : Space) : ‖‖ξ‖⁻¹ • ξ‖ ≤ 1 := by
      by_cases hz : ξ = 0
      · simp [hz]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hm := (hmem hp hpA hHm hH hNm hN (measurable_id.norm.inv.smul measurable_id)
      hd hρc.continuous.measurable hρc₁ hu hu₂).1
    have hstar : MemLp (fun x : T × Space ↦ star (u x.1 x.2)) 2 (τ.prod volume) :=
      hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
        (.of_forall fun _ ↦ (Complex.norm_conj _).le)
    exact hm.integrable_mul hstar

omit hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi in
private theorem integral_add_real_smul {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f g : S → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (b : ℝ) :
    (∫ x, f x + b • g x ∂μ) = (∫ x, f x ∂μ) + b • ∫ x, g x ∂μ := by
  simpa only [Pi.smul_apply, integral_smul] using (integral_add hf (hg.smul b))

/-- The evaluated real Weyl pairing is linear on smooth compactified tests. -/
theorem evaluatedWeylPairing_add_smul_smooth
    {Q₁ Q₂ : P × Space × Space × (ℝ × ℝ) → ℝ}
    (hQ₁ : ContDiff ℝ ∞ Q₁) (hQ₂ : ContDiff ℝ ∞ Q₂)
    {p : T → P} {H N : T → ℝ} (hp : Measurable p) (hpA : ∀ t, p t ∈ A)
    (hHm : Measurable H) (hH : ∀ t, 0 ≤ H t) (hNm : Measurable N) (hN : ∀ t, 0 < N t)
    (u : T → 𝓢(Space, ℂ)) (hu : Measurable (fun x : T × Space ↦ u x.1 x.2))
    (hu₂ : MemLp (fun x : T × Space ↦ u x.1 x.2) 2 (τ.prod volume)) (b : ℝ) :
    let v : T × Space → ℂ := fun x ↦ u x.1 x.2
    evaluatedWeylPairing τ B χ ρ (Q₁ + b • Q₂) p H N v =
      evaluatedWeylPairing τ B χ ρ Q₁ p H N v + b * evaluatedWeylPairing τ B χ ρ Q₂ p H N v := by
  intro v
  obtain ⟨hf₁, hk₁, hI₁⟩ := evaluatedWeylPairing_integrability
    hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi hQ₁ hp hpA hHm hH hNm hN u hu hu₂
  obtain ⟨hf₂, hk₂, hI₂⟩ := evaluatedWeylPairing_integrability
    hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi hQ₂ hp hpA hHm hH hNm hN u hu hu₂
  let a₁ := evaluatedWeylJointAmplitude B χ ρ Q₁ p H N
  let a₂ := evaluatedWeylJointAmplitude B χ ρ Q₂ p H N
  let a := evaluatedWeylJointAmplitude B χ ρ (Q₁ + b • Q₂) p H N
  have ha (x) : a x = a₁ x + b • a₂ x := by
    let f (Q : P × Space × Space × (ℝ × ℝ) → ℝ) :=
      compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun y ↦ (Q y : ℂ)) (p x.1) (H x.1) (N x.1) x.2.2
    have hf : f (Q₁ + b • Q₂) = f Q₁ + b • f Q₂ := by
      funext y
      simp only [f, compactWeylTestWithDirection, compactWeylTest, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
      ring
    change 𝓕 (f (Q₁ + b • Q₂)) x.2.1 = 𝓕 (f Q₁) x.2.1 + b • 𝓕 (f Q₂) x.2.1
    rw [hf]
    simp only [Real.fourier_eq, Pi.add_apply, Pi.smul_apply, smul_add,
      smul_comm (Real.fourierChar _) b]
    exact integral_add_real_smul ((Real.fourierIntegral_convergent_iff x.2.1).2
      (show Integrable (f Q₁) from hf₁ _ _)) ((Real.fourierIntegral_convergent_iff x.2.1).2
      (show Integrable (f Q₂) from hf₂ _ _)) b
  have hV (x : T × Space) : timeWeylShiftIntegral volume a v x =
      timeWeylShiftIntegral volume a₁ v x + b • timeWeylShiftIntegral volume a₂ v x := by
    simp only [timeWeylShiftIntegral, weylShiftIntegral, ha, add_mul, smul_mul_assoc]
    exact integral_add_real_smul (hk₁ x.1 x.2) (hk₂ x.1 x.2) b
  change (∫ x, timeWeylShiftIntegral volume a v x * star (v x) ∂(τ.prod volume)).re =
    (∫ x, timeWeylShiftIntegral volume a₁ v x * star (v x) ∂(τ.prod volume)).re +
      b * (∫ x, timeWeylShiftIntegral volume a₂ v x * star (v x) ∂(τ.prod volume)).re
  simp only [hV, add_mul, smul_mul_assoc]
  rw [integral_add_real_smul hI₁ hI₂ b, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Dense extracted tests determine the pairing of every smooth compactified
test. The approximation uses its supremum error and the unit pairing. -/
theorem tendsto_evaluatedWeylPairing_of_dense
    {X V : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (e : C(X, P × Space × Space × (ℝ × ℝ))) (i : V → C(X, ℝ)) (hi : DenseRange i)
    (hcover : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x, e x = (p, y, d, s, l))
    (Qv : V → P × Space × Space × (ℝ × ℝ) → ℝ)
    (hQv : ∀ v, ContDiff ℝ ∞ (Qv v)) (he : ∀ v x, Qv v (e x) = i v x)
    (unit : V) (hunit : Qv unit = fun _ ↦ 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ A)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNm : ∀ m, Measurable (N m)) (hN : ∀ m t, 0 < N m t)
    (w : ℕ → T → 𝓢(Space, ℂ)) (hw : ∀ m, Measurable (fun x : T × Space ↦ w m x.1 x.2))
    (hχ₀ : ∀ y, 0 ≤ χ y) :
    let u (m : ℕ) (x : T × Space) := w m x.1 x.2
    free_of_bounded_frequencies (τ.prod volume) u →
    (∀ v, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ (Qv v) (p m) (H m) (N m) (u m))
      atTop (𝓝 (∫ x, i v x ∂μ))) →
    ∀ {Q : P × Space × Space × (ℝ × ℝ) → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ Q (p m) (H m) (N m) (u m))
        atTop (𝓝 (∫ x, Q (e x) ∂μ)) := by
  intro u hu hlim Q hQ
  let J (m : ℕ) (g : P × Space × Space × (ℝ × ℝ) → ℝ) :=
    evaluatedWeylPairing τ B χ ρ g (p m) (H m) (N m) (u m)
  have hlin (m : ℕ) {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : ℝ) :
      J m (f + b • g) = J m f + b * J m g :=
    evaluatedWeylPairing_add_smul_smooth hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi
      hf hg (hp m) (hpA m) (hHm m) (hH m) (hNm m) (hN m) (w m) (hw m) (hu.1 m) b
  have hpos {g} (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 ≤ g (e x)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ m in atTop, -δ ≤ J m g := by
    refine eventually_neg_le_evaluatedWeylPairing hA hK hc hEll hB hχ hχK hg hρ hρb hε hlo hhi
      (fun p hp y d hd s hs l hl ↦ ?_) hp hpA hHm hH hNm hN w hw hu δ hδ
    by_cases hy : y ∈ K
    · obtain ⟨x, hx⟩ := hcover p hp y hy d hd s hs l hl
      rw [← hx]
      exact mul_nonneg (hχ₀ y) (hg₀ x)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h)), zero_mul]
  let f : C(X, ℝ) := ⟨Q ∘ e, hQ.continuous.comp e.continuous⟩
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hiunit (x : X) : i unit x = 1 := by rw [← he, hunit]
  have hmass : Tendsto (fun m ↦ J m (Qv unit)) atTop (𝓝 (μ.real univ)) := by
    simpa only [hiunit, integral_const, smul_eq_mul, mul_one] using hlim unit
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  let δ := η / (4 * (μ.real univ + 1))
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hδη : δ * (μ.real univ + 1) = η / 4 := by
    dsimp [δ]
    field_simp
  obtain ⟨v, hv⟩ := hi.exists_dist_lt f hδ
  have happrox (x : X) : |Q (e x) - i v x| ≤ δ := by
    have hx := ContinuousMap.norm_coe_le_norm (f - i v) x
    rw [dist_eq_norm] at hv
    exact hx.trans hv.le
  let g₁ := Q + δ • Qv unit + (-1 : ℝ) • Qv v
  let g₂ := Qv v + δ • Qv unit + (-1 : ℝ) • Q
  have hg₁ : ContDiff ℝ ∞ g₁ := (hQ.add ((hQv unit).const_smul δ)).add ((hQv v).const_smul (-1 : ℝ))
  have hg₂ : ContDiff ℝ ∞ g₂ := ((hQv v).add ((hQv unit).const_smul δ)).add (hQ.const_smul (-1 : ℝ))
  have h₁ (x : X) : 0 ≤ g₁ (e x) := by
    dsimp [g₁]
    simp only [he, hiunit, mul_one, neg_one_mul]
    linarith only [(abs_le.mp (happrox x)).1]
  have h₂ (x : X) : 0 ≤ g₂ (e x) := by
    dsimp [g₂]
    simp only [he, hiunit, mul_one, neg_one_mul]
    linarith only [(abs_le.mp (happrox x)).2]
  have hvi : Integrable (i v) μ := (i v).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hfi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hierr : |(∫ x, i v x ∂μ) - ∫ x, Q (e x) ∂μ| ≤ δ * μ.real univ := by
    change |(∫ x, i v x ∂μ) - ∫ x, f x ∂μ| ≤ _
    rw [← integral_sub hvi hfi, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact happrox x)
  filter_upwards [hpos hg₁ h₁ (η / 4) (by positivity), hpos hg₂ h₂ (η / 4) (by positivity),
    hmass.eventually_lt_const (lt_add_one _), Metric.tendsto_nhds.1 (hlim v) (η / 4)
      (by positivity)] with m hm₁ hm₂ hunitm hvm
  change - (η / 4) ≤ J m g₁ at hm₁
  change - (η / 4) ≤ J m g₂ at hm₂
  have he₁ : J m g₁ = J m Q + δ * J m (Qv unit) - J m (Qv v) := by
    have h₁' : ContDiff ℝ ∞ (Q + δ • Qv unit) :=
      hQ.add ((hQv unit).const_smul δ)
    change J m ((Q + δ • Qv unit) + (-1 : ℝ) • Qv v) = _
    rw [hlin m h₁' (hQv v) (-1), hlin m hQ (hQv unit) δ, neg_one_mul, sub_eq_add_neg]
  have he₂ : J m g₂ = J m (Qv v) + δ * J m (Qv unit) - J m Q := by
    have h₂' : ContDiff ℝ ∞ (Qv v + δ • Qv unit) :=
      (hQv v).add ((hQv unit).const_smul δ)
    change J m ((Qv v + δ • Qv unit) + (-1 : ℝ) • Q) = _
    rw [hlin m h₂' hQ (-1), hlin m (hQv v) (hQv unit) δ, neg_one_mul, sub_eq_add_neg]
  rw [he₁] at hm₁
  rw [he₂] at hm₂
  change dist (J m Q) _ < _
  change dist (J m (Qv v)) _ < _ at hvm
  rw [Real.dist_eq] at hvm ⊢
  have hsmall := mul_le_mul_of_nonneg_left hunitm.le hδ.le
  have houter : δ * μ.real univ ≤ η / 4 := by nlinarith only [hδ.le, hδη]
  exact abs_lt.mpr ⟨by linarith only [hm₁, hsmall, hδη, houter,
    (abs_lt.mp hvm).1, (abs_le.mp hierr).1, hη],
    by linarith only [hm₂, hsmall, hδη, houter, (abs_lt.mp hvm).2, (abs_le.mp hierr).2, hη]⟩

omit hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi [MeasurableSpace P] [BorelSpace P] [SFinite τ] in
/-- The extracted scalar polarization measure is supported on unit directions.
The direction defect has identically zero evaluated symbol. -/
theorem ae_norm_direction_eq_one_of_evaluatedWeyl
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (e : C(X, P × Space × Space × (ℝ × ℝ)))
    (hed : ∀ x, ‖(e x).2.2.1‖ ≤ 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ} (hρzero : ρ 0 = 0)
    (hlim : ∀ f : P × Space × Space × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ f →
      Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ f (p m) (H m) (N m) (u m))
        atTop (𝓝 (∫ x, f (e x) ∂μ))) :
    ∀ᵐ x ∂μ, ‖(e x).2.2.1‖ = 1 := by
  let f (x : P × Space × Space × (ℝ × ℝ)) := 1 - ⟪x.2.2.1, x.2.2.1⟫_ℝ
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub (contDiff_snd.snd.fst.inner ℝ contDiff_snd.snd.fst)
  have hzero (m : ℕ) : evaluatedWeylPairing τ B χ ρ f (p m) (H m) (N m) (u m) = 0 := by
    have hsymbol (t : T) (ξ : Space) : compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
        (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun x ↦ (f x : ℂ)) (p m t) (H m t) (N m t) ξ = 0 := by
      funext y
      by_cases hξ : ξ = 0
      · simp [compactWeylTestWithDirection, hξ, hρzero]
      · have hd : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
        simp [compactWeylTestWithDirection, compactWeylTest, f, hd]
    simp [evaluatedWeylPairing, hsymbol, timeWeylShiftIntegral, weylShiftIntegral, Real.fourier_eq]
  have hi₀ : (∫ x, f (e x) ∂μ) = 0 :=
    tendsto_nhds_unique (hlim f hf) (tendsto_const_nhds.congr fun m ↦ (hzero m).symm)
  have hfi : Integrable (f ∘ e) μ :=
    (hf.continuous.comp e.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp₀ (x : X) : 0 ≤ f (e x) := by
    dsimp [f]
    rw [real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hed x))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp₀ hfi).1 hi₀] with x hx
  change 1 - ⟪(e x).2.2.1, (e x).2.2.1⟫_ℝ = 0 at hx
  rw [real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg (e x).2.2.1]

end Pairings

open scoped Matrix NNReal ENNReal

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Contract a compactified matrix symbol against the four actual scalar
polarizations, using the coefficient matrices of the extracted measure. -/
@[expose] noncomputable def polarizedCompactWeylPairing
    {P T : Type*} [MeasurableSpace T]
    (τ : Measure T) (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : P × Space × Space × (ℝ × ℝ) → Mat₂) (p : T → P) (H N : T → ℝ)
    (u : Fin 4 → T × Space → ℂ) : ℂ :=
  ∑ j, let q := fun x ↦ Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1))
       ⟨evaluatedWeylPairing τ B χ ρ (fun x ↦ (q x).re) p H N (u j),
        evaluatedWeylPairing τ B χ ρ (fun x ↦ (q x).im) p H N (u j)⟩

/-- The kernel contraction for a physical matrix row uses the transpose in
the trace test with the convention that the fourth input is `Z₀ + i Z₁`.
The two component values may come from different frequencies. -/
theorem sum_trace_transpose_weyl_polarizations (q : Mat₂) (z w : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (w i) * q i j * z j) =
      ∑ k : Fin 4, Matrix.trace (q.transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (![z 0 * star (w 0), z 1 * star (w 1),
          (z 0 + z 1) * star (w 0 + w 1),
          (z 0 + Complex.I * z 1) * star (w 0 + Complex.I * w 1)] : Fin 4 → ℂ) k := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      weylPolarizationMatrix, Pi.single_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Each matrix coefficient is tested through the real and imaginary parts
of its trace against the fixed polarization matrix. -/
theorem tendsto_polarizedCompactWeylPairing
    {P T X : Type*} [MeasurableSpace T] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {τ : Measure T}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} {u : Fin 4 → ℕ → T × Space → ℂ}
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {Q : P × Space × Space × (ℝ × ℝ) → Mat₂} (e : X → P × Space × Space × (ℝ × ℝ))
    (hq : ∀ j, Continuous (fun x ↦ Matrix.trace (Q (e x) * weylPolarizationMatrix (Pi.single j 1))))
    (hre : ∀ j, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ
      (fun x ↦ (Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1))).re)
      (p m) (H m) (N m) (u j m)) atTop
      (𝓝 (∫ x, (Matrix.trace (Q (e x) * weylPolarizationMatrix (Pi.single j 1))).re ∂μ j)))
    (him : ∀ j, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ
      (fun x ↦ (Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1))).im)
      (p m) (H m) (N m) (u j m)) atTop
      (𝓝 (∫ x, (Matrix.trace (Q (e x) * weylPolarizationMatrix (Pi.single j 1))).im ∂μ j))) :
    Tendsto (fun m ↦ polarizedCompactWeylPairing τ B χ ρ Q (p m) (H m) (N m) (fun j ↦ u j m))
      atTop (𝓝 (∑ j, ∫ x, Matrix.trace (Q (e x) * weylPolarizationMatrix (Pi.single j 1)) ∂μ j)) := by
  unfold polarizedCompactWeylPairing
  apply tendsto_finsetSum
  intro j _
  let q := fun x ↦ Matrix.trace (Q (e x) * weylPolarizationMatrix (Pi.single j 1))
  have hqi : Integrable q (μ j) := (hq j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (fun z : ℝ × ℝ ↦ (⟨z.1, z.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have ht := hc.continuousAt.tendsto.comp ((hre j).prodMk_nhds (him j))
  have heq : (⟨∫ x, (q x).re ∂μ j, ∫ x, (q x).im ∂μ j⟩ : ℂ) = ∫ x, q x ∂μ j := by
    apply Complex.ext
    · exact Complex.reCLM.integral_comp_comm hqi
    · exact Complex.imCLM.integral_comp_comm hqi
  exact heq ▸ ht

/-- At every point of the compact scale interval the fixed edge is the finite
frequency cutoff, with its plateau value on the infinite-frequency face. -/
theorem compactifyProfile_logBand_edge (F : ℝ → ℝ) (n w u : ℝ) (hu : u ≤ 1) :
    compactifyProfile (fun k ↦ F ((k - n) / w)) 1 u =
      if u = 1 then 1 else F ((u / (1 - u) - n) / w) := by
  rcases lt_or_eq_of_le hu with h | h
  · simp [compactifyProfile, h, h.ne]
  · subst u
    simp [compactifyProfile]

/-- The logarithmic cutoff retains its original value at the zero face. -/
theorem compactifyProfile_zero (φ : ℝ → ℝ) (a : ℝ) :
    compactifyProfile φ a 0 = φ 0 := by
  simp [compactifyProfile]

/-- On the zero logarithmic face the pushforward assigns the full
infinite-frequency mass to the limiting metric-normalized directions. -/
theorem logBandFixed_pushforward_zero_face
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin 4 → Measure X) (s : Set X) {g : X → Y} (hg : Measurable g)
    {l : X → ℝ} (hl : Measurable l) {φ : ℝ → ℝ} (hφ₀ : φ 0 = 1)
    {φc : X → ℝ≥0} (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (l x))
    {A : Set Y} (hA : MeasurableSet A) :
    let z := {x | l x = 0}
    weylMatrixMeasure
      (fun j ↦ Measure.map g ((((μ j).restrict s).withDensity fun x ↦ (φc x : ℝ≥0∞)).restrict z)) A =
      weylMatrixMeasure μ ((g ⁻¹' A ∩ z) ∩ s) := by
  intro z
  refine weylMatrixMeasure_logBand_pushforward_zero_face_apply μ s (z := z)
    (measurableSet_eq_fun hl measurable_const) hg (fun x hx ↦ ?_) hA
  have hzero : l x = 0 := hx
  apply NNReal.eq
  rw [hφe, hzero, compactifyProfile_zero, hφ₀, NNReal.coe_one]

/-- The outer limit of fixed-band matrix trace integrals. The normalized
direction map and logarithmic weight are allowed to see the zero face. -/
theorem tendsto_logBandFixed_trace_integrals
    {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {Blim : P × Space → Space →L[ℝ] Space} {F φ : ℝ → ℝ} {c : ℝ}
    (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (e : X → P × Space × Space × (ℝ × ℝ))
    (hu : ∀ x, (e x).2.2.2.1 ≤ 1) (hum : Measurable (fun x ↦ (e x).2.2.2.1))
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (e x).2.2.2.2)
    (g : X → P × Space × Space) (hgm : Measurable g)
    (hge : ∀ j, ∀ᵐ x ∂μ j, g x =
      ((e x).1, (e x).2.1, (Real.sqrt (positiveMetricFloor c
        ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ))⁻¹ • (e x).2.2.1))
    (hQ : ∀ j, Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))))
    (D : Fin 4 → ℝ)
    (hD : ∀ j y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j)
    (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j) (hw₁ : ∀ᶠ j in atTop, w j ≤ 1)
    (hF : Measurable F) (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0) :
    let s := {x | (e x).2.2.2.1 = 1}
    Tendsto (fun J ↦ ∑ j, ∫ x,
      logBandSmoothCompactTest Blim F φ c (n J) (w J)
        (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) (e x) ∂μ j)
      atTop (𝓝 (∑ j, ∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
        ∂Measure.map g (((μ j).restrict s).withDensity fun x ↦ (φc x : ℝ≥0∞)))) := by
  classical
  intro s
  have hs : MeasurableSet s := measurableSet_eq_fun hum measurable_const
  have hk := hum.div ((measurable_const (a := (1 : ℝ))).sub hum)
  refine (tendsto_logBand_matrix_trace μ (fun j ↦ weylPolarizationMatrix (Pi.single j 1))
    hs hk hgm hφm hφ₁ Q hQ D hD hn hw hw₁ hF hF₀ hF₁ hFl).congr (fun J ↦ ?_)
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [hge j] with x hx
  have h := compactifyProfile_logBand_edge F (n J) (w J) (e x).2.2.2.1 (hu x)
  simp only [logBandSmoothCompactTest, h, ← hφe x, ← hx, Complex.real_smul]
  rw [Complex.ofReal_mul, mul_assoc]
  rfl

/-- The matrix comparison test is obtained by applying the fixed-band
compactification to each matrix entry. -/
@[expose] noncomputable def logBandSmoothCompactMatrix {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (c n w : ℝ)
    (Q : P × Space × Space → Mat₂) (x : P × Space × Space × (ℝ × ℝ)) : Mat₂ :=
  Matrix.of fun i j ↦ logBandSmoothCompactTest Blim F φ c n w (fun y ↦ Q y i j) x

/-- Contracting the fixed-band symbol against a constant matrix commutes
with evaluation in the compactified variables. -/
theorem trace_logBandSmoothCompactMatrix_mul {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (c n w : ℝ)
    (Q : P × Space × Space → Mat₂) (C : Mat₂) (x : P × Space × Space × (ℝ × ℝ)) :
    Matrix.trace (logBandSmoothCompactMatrix Blim F φ c n w Q x * C) =
      logBandSmoothCompactTest Blim F φ c n w (fun y ↦ Matrix.trace (Q y * C)) x := by
  rcases x with ⟨p, y, d, u, l⟩
  let a : ℂ := ((compactifyProfile (fun k ↦ F ((k - n) / w)) 1 u *
    compactifyProfile φ 0 l : ℝ) : ℂ)
  let q := Q (p, y, (Real.sqrt (positiveMetricFloor c ⟪d, Blim (p, y) d⟫_ℝ))⁻¹ • d)
  change Matrix.trace ((a • q) * C) = a • Matrix.trace (q * C)
  rw [Matrix.smul_mul, Matrix.trace_smul]

/-- The four polarizations of an extracted subsequence determine the
fixed-band comparison pairing, for any smooth complex matrix test. -/
theorem tendsto_polarized_logBand_fixed
    {P T X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {A : Set P} {K : Set Space} {B Blim : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {c c' ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c) (hc' : 0 < c')
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (e : C(X, P × Space × Space × (ℝ × ℝ))) (i : V → C(X, ℝ)) (hi : DenseRange i)
    (hcover : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x, e x = (p, y, d, s, l))
    (Qv : V → P × Space × Space × (ℝ × ℝ) → ℝ)
    (hQv : ∀ v, ContDiff ℝ ∞ (Qv v)) (he : ∀ v x, Qv v (e x) = i v x)
    (unit : V) (hunit : Qv unit = fun _ ↦ 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ A)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNm : ∀ m, Measurable (N m)) (hN : ∀ m t, 0 < N m t)
    (u : Fin 4 → ℕ → T → 𝓢(Space, ℂ))
    (hu : ∀ j m, Measurable (fun x : T × Space ↦ u j m x.1 x.2))
    {F φ : ℝ → ℝ} {n w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0)
    (Q : P × Space × Space → Mat₂) (hQ : ∀ i j, ContDiff ℝ ∞ (fun y ↦ Q y i j)) :
    let v (j : Fin 4) (m : ℕ) (x : T × Space) := u j m x.1 x.2
    (∀ j, free_of_bounded_frequencies (τ.prod volume) (v j)) →
    (∀ j q, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ (Qv q) (p m) (H m) (N m) (v j m))
      atTop (𝓝 (∫ x, i q x ∂μ j))) →
    Tendsto (fun m ↦ polarizedCompactWeylPairing τ B χ ρ
      (logBandSmoothCompactMatrix Blim F φ c' n w Q) (p m) (H m) (N m) (fun j ↦ v j m))
      atTop (𝓝 (∑ j, ∫ x, logBandSmoothCompactTest Blim F φ c' n w
        (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) (e x) ∂μ j)) := by
  intro v hfree hlim
  let C (j : Fin 4) := weylPolarizationMatrix (Pi.single j 1)
  let M := logBandSmoothCompactMatrix Blim F φ c' n w Q
  have htrace (j : Fin 4) : ContDiff ℝ ∞ (fun x ↦ Matrix.trace (M x * C j)) := by
    simp only [M, C, trace_logBandSmoothCompactMatrix_mul]
    apply contDiff_logBandSmoothCompactTest hc' hw hb hBlim hF hφ hr hφr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact ContDiff.sum (fun i _ ↦ ContDiff.sum (fun k _ ↦ (hQ i k).mul contDiff_const))
  have htest (j : Fin 4) {f} (hf : ContDiff ℝ ∞ f) :
      Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ f (p m) (H m) (N m) (v j m))
        atTop (𝓝 (∫ x, f (e x) ∂μ j)) :=
    tendsto_evaluatedWeylPairing_of_dense hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi
      e i hi hcover Qv hQv he unit hunit hp hpA hHm hH hNm hN (u j) (hu j) hχ₀
      (hfree j) (hlim j) hf
  simpa only [M, trace_logBandSmoothCompactMatrix_mul] using
    (tendsto_polarizedCompactWeylPairing (Q := M) μ e
      (fun j ↦ (htrace j).continuous.comp e.continuous)
      (fun j ↦ htest j (Complex.reCLM.contDiff.comp (htrace j)))
      (fun j ↦ htest j (Complex.imCLM.contDiff.comp (htrace j))))

/-- On the support of an extracted polarization, the smooth normalization
pushes forward to the metric unit covector. -/
theorem ae_logBand_metric_direction_eq {P X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Blim : P × Space → Space →L[ℝ] Space}
    {e : X → P × Space × Space × (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (hd : ∀ᵐ x ∂μ, ‖(e x).2.2.1‖ = 1)
    (hEll : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪v, Blim ((e x).1, (e x).2.1) v⟫_ℝ) :
    ∀ᵐ x ∂μ, (Real.sqrt (positiveMetricFloor c
      ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ))⁻¹ • (e x).2.2.1 =
      (Real.sqrt ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ)⁻¹ • (e x).2.2.1 := by
  filter_upwards [hd] with x hx
  have hq := hEll x (e x).2.2.1
  rw [hx, one_pow, mul_one] at hq
  rw [positiveMetricFloor_eq hc hq]

/-- Pairing errors with a vanishing outer bound transfer the fixed comparison
limits to upper and lower limits of the original pairings. -/
theorem tendsto_logBand_components_of_polarized_fixed
    {P T X : Type*} [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace X]
    {τ : Measure T} {B Blim : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} {u : Fin 4 → ℕ → T × Space → ℂ}
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {F φ : ℝ → ℝ} {c : ℝ} (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (e : X → P × Space × Space × (ℝ × ℝ))
    (hu : ∀ x, (e x).2.2.2.1 ≤ 1) (hum : Measurable (fun x ↦ (e x).2.2.2.1))
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (e x).2.2.2.2)
    (g : X → P × Space × Space) (hgm : Measurable g)
    (hge : ∀ j, ∀ᵐ x ∂μ j, g x =
      ((e x).1, (e x).2.1, (Real.sqrt (positiveMetricFloor c
        ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ))⁻¹ • (e x).2.2.1))
    (hQ : ∀ j, Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))))
    (D : Fin 4 → ℝ)
    (hD : ∀ j y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j)
    (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j) (hw₁ : ∀ᶠ j in atTop, w j ≤ 1)
    (hF : Measurable F) (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0)
    {a : ℕ → ℕ → ℂ} {err : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (herr : Tendsto err atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0)) :
    let v (J m : ℕ) := polarizedCompactWeylPairing τ B χ ρ
      (logBandSmoothCompactMatrix Blim F φ c (n J) (w J) Q) (p m) (H m) (N m) (fun j ↦ u j m)
    let b (J : ℕ) := ∑ j, ∫ x,
      logBandSmoothCompactTest Blim F φ c (n J) (w J)
        (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) (e x) ∂μ j
    let L := ∑ j, ∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
      ∂Measure.map g (((μ j).restrict {x | (e x).2.2.2.1 = 1}).withDensity (fun x ↦ (φc x : ℝ≥0∞)))
    (∀ J, Tendsto (v J) atTop (𝓝 (b J))) →
    (∀ J, ∀ᶠ m in atTop, ‖a J m - v J m‖ ≤ err J + r J m) →
    (Tendsto (fun J ↦ limsup (fun m ↦ (a J m).re) atTop) atTop (𝓝 L.re) ∧
      Tendsto (fun J ↦ liminf (fun m ↦ (a J m).re) atTop) atTop (𝓝 L.re)) ∧
    (Tendsto (fun J ↦ limsup (fun m ↦ (a J m).im) atTop) atTop (𝓝 L.im) ∧
      Tendsto (fun J ↦ liminf (fun m ↦ (a J m).im) atTop) atTop (𝓝 L.im)) := by
  intro v b L hv ha
  exact tendsto_logBand_component_limits hv
    (tendsto_logBandFixed_trace_integrals μ n w Q e hu hum φc hφm hφ₁ hφe g hgm hge hQ D hD
      hn hw hw₁ hF hF₀ hF₁ hFl) herr hr ha

/-- Below the fixed left edge the comparison symbol vanishes. Thus the
frequency cutoff in the extracted pairing can be removed once the
semiclassical scale is small relative to that edge. -/
theorem compactWeylTestWithDirection_logBandSmoothCompactTest_plateau {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (F φ : ℝ → ℝ) {c n w R M : ℝ} (Q : P × Space × Space → ℂ)
    (p : P) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ y : Space)
    (hc : 0 < c) (hEll : ∀ d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p, y) d⟫_ℝ)
    (hM : 0 ≤ M) (hupper : ⟪ξ, B (p, y) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : H * Real.sqrt (1 + M * R ^ 2) ≤ n - w) :
    let k := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    let d := ‖ξ‖⁻¹ • ξ
    compactWeylTestWithDirection B χ ρ (logBandSmoothCompactTest Blim F φ c n w Q)
      p H N ξ y = χ y * ((F ((k - n) / w) * φ (k / N) : ℝ) : ℂ) *
        Q (p, y, (Real.sqrt ⟪d, Blim (p, y) d⟫_ℝ)⁻¹ • d) := by
  intro k d
  rw [compactWeylTestWithDirection_logBandSmoothCompactTest B Blim χ ρ hρ₀ F φ n w Q
    p hH hN ξ y hc hEll]
  change ρ ξ * (χ y * ((F ((k - n) / w) * φ (k / N) : ℝ) : ℂ) * _) = _
  by_cases hξ : R ≤ ‖ξ‖
  · rw [hρ₁ ξ hξ, one_mul]
  · have hq := hupper.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg ξ) (le_of_not_ge hξ) 2) hM)
    have hk : k ≤ n - w := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add_right hq 1)) hH).trans hscale
    rw [hFl _ ((div_le_iff₀ hw).2 (by linarith only [hk]))]
    simp

open scoped Matrix.Norms.L2Operator

/-- Replacing only the normalization metric costs the normalized direction
error times the Lipschitz constant of the original test. The edge and the
logarithmic coordinate continue to use the actual metric frequency. -/
theorem norm_logBand_fixed_metric_replacement_le {X : Type*}
    (Q : X × Space → Mat₂) (x : X) {D F φ c r s ε : ℝ} {v : Space}
    (hQ : ∀ z z', ‖Q (x, z) - Q (x, z')‖ ≤ D * ‖z - z'‖) (hD : 0 ≤ D)
    (hF : |F| ≤ 1) (hφ : |φ| ≤ 1)
    (hv : ‖v‖ ≤ 1) (hc : 0 < c) (hr : c ≤ r) (hs : c ≤ s) (hε : |r ^ 2 - s ^ 2| ≤ ε) :
    ‖(F * φ) • Q (x, r⁻¹ • v) - (F * φ) • Q (x, s⁻¹ • v)‖ ≤ D * (ε / (2 * c ^ 3)) := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_right hF (abs_nonneg _)).trans (by simpa only [one_mul] using hφ))).trans
    ((hQ _ _).trans (mul_le_mul_of_nonneg_left
      (norm_logBand_metric_normalization_sub_le hv hc hr hs hε) hD))

/-- The fixed logarithmic comparison and the dominated limit use the same
four extracted measures. Only the original dense scalar convergence and a
quantitative error for the band-sum pairings enter the limit transfer. -/
theorem tendsto_logBand_components_of_dense_extraction
    {P T X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {A : Set P} {K : Set Space} {B Blim : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {c c' ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c) (hc' : 0 < c')
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (e : C(X, P × Space × Space × (ℝ × ℝ))) (i : V → C(X, ℝ)) (hi : DenseRange i)
    (hcover : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x, e x = (p, y, d, s, l))
    (Qv : V → P × Space × Space × (ℝ × ℝ) → ℝ)
    (hQv : ∀ v, ContDiff ℝ ∞ (Qv v)) (he : ∀ v x, Qv v (e x) = i v x)
    (unit : V) (hunit : Qv unit = fun _ ↦ 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ A)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNm : ∀ m, Measurable (N m)) (hN : ∀ m t, 0 < N m t)
    (u : Fin 4 → ℕ → T → 𝓢(Space, ℂ))
    (hu : ∀ j m, Measurable (fun x : T × Space ↦ u j m x.1 x.2))
    {F φ : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hFl : ∀ t ≤ -1, F t = 0) (hFr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0)
    (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (n w : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j) (hw₁ : ∀ᶠ j in atTop, w j ≤ 1)
    (Q : P × Space × Space → Mat₂) (hQ : ∀ i j, ContDiff ℝ ∞ (fun y ↦ Q y i j))
    (D : Fin 4 → ℝ)
    (hD : ∀ j y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j)
    (hscale : ∀ x, (e x).2.2.2.1 ≤ 1) (hdir : ∀ x, ‖(e x).2.2.1‖ ≤ 1)
    (hEll' : ∀ x v, c' * ‖v‖ ^ 2 ≤ ⟪v, Blim ((e x).1, (e x).2.1) v⟫_ℝ)
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (e x).2.2.2.2)
    {a : ℕ → ℕ → ℂ} {err : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (herr : Tendsto err atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0)) :
    let v (j : Fin 4) (m : ℕ) (x : T × Space) := u j m x.1 x.2
    let g (x : X) : P × Space × Space :=
      ((e x).1, (e x).2.1,
        (Real.sqrt ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ)⁻¹ • (e x).2.2.1)
    let L := ∑ j, ∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
      ∂Measure.map g (((μ j).restrict {x | (e x).2.2.2.1 = 1}).withDensity (fun x ↦ (φc x : ℝ≥0∞)))
    (∀ j, free_of_bounded_frequencies (τ.prod volume) (v j)) →
    (∀ j q, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ (Qv q) (p m) (H m) (N m) (v j m))
      atTop (𝓝 (∫ x, i q x ∂μ j))) →
    (∀ J, ∀ᶠ m in atTop, ‖a J m - polarizedCompactWeylPairing τ B χ ρ
      (logBandSmoothCompactMatrix Blim F φ c' (n J) (w J) Q) (p m) (H m) (N m)
        (fun j ↦ v j m)‖ ≤ err J + r J m) →
    (Tendsto (fun J ↦ limsup (fun m ↦ (a J m).re) atTop) atTop (𝓝 L.re) ∧
      Tendsto (fun J ↦ liminf (fun m ↦ (a J m).re) atTop) atTop (𝓝 L.re)) ∧
    (Tendsto (fun J ↦ limsup (fun m ↦ (a J m).im) atTop) atTop (𝓝 L.im) ∧
      Tendsto (fun J ↦ liminf (fun m ↦ (a J m).im) atTop) atTop (𝓝 L.im)) := by
  intro v g L hfree hlim ha
  have hu' (j : Fin 4) : ∀ᵐ x ∂μ j, ‖(e x).2.2.1‖ = 1 :=
    ae_norm_direction_eq_one_of_evaluatedWeyl e hdir (hlo 0 (by simpa using hε))
      (fun _ hf ↦ tendsto_evaluatedWeylPairing_of_dense hA hK hc hEll hB hχ hχK hρ hρb hε hlo hhi
        e i hi hcover Qv hQv he unit hunit hp hpA hHm hH hNm hN (u j) (hu j) hχ₀
        (hfree j) (hlim j) hf)
  have hd := e.continuous.snd.snd.fst
  have hquad : Continuous (fun x ↦ ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ) :=
    hd.inner ((hBlim.continuous.comp (e.continuous.fst.prodMk e.continuous.snd.fst)).clm_apply hd)
  have hgm : Measurable g := e.continuous.fst.measurable.prodMk
    (e.continuous.snd.fst.measurable.prodMk ((Real.continuous_sqrt.measurable.comp hquad.measurable).inv.smul
      hd.measurable))
  have hg (j : Fin 4) := (ae_logBand_metric_direction_eq hc' (hu' j) hEll').mono
    (fun x h ↦ congrArg (fun d ↦ ((e x).1, (e x).2.1, d)) h.symm)
  have hQm (j : Fin 4) :
      Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) := by
    apply Continuous.measurable
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun k _ ↦
      (hQ i k).continuous.mul continuous_const))
  refine tendsto_logBand_components_of_polarized_fixed μ n w Q e hscale
    e.continuous.snd.snd.snd.fst.measurable φc hφm hφ₁ hφe g hgm hg hQm D hD
    hn hw hw₁ hF.continuous.measurable hF₀ hF₁ hFl herr hr (fun J ↦ ?_) ha
  exact tendsto_polarized_logBand_fixed μ hA hK hc hc' hEll hB hBlim hχ hχK hχ₀
    hρ hρb hε hlo hhi e i hi hcover Qv hQv he unit hunit hp hpA hHm hH hNm hN
    u hu (hw J) hb hF hφ hFr hφr Q hQ hfree hlim

end NLW
