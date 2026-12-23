module

public import NLW.Acoustic.LogFacePrincipalLimit
public import NLW.Acoustic.LogFacePlateauBandLaw

import NLW.Scalar.LogBandVirial

/-! # Splitting of the logarithmic band test amplitude

(8.34) and (8.14).

To apply `GraphJoinFailureSequence.exists_bandRapidRow_budget_of_split` in
`NLW.Acoustic.LogFacePrincipalLimit`, we split the actual band test symbol
`localizedBandTest` using a smooth partition of unity on the magnitude variable
`k = bandFrequency`:

* `bandTransitionBump`: a smooth bump equal to `1` on `[-1, 1]` and `0` outside
  `(-2, 2)`.
* `bandTransitionMask`: the sum of `bandTransitionBump ((k - n j) / w j)` over
  a finite index set `s`. When the intervals `[n j - 2 * w j, n j + 2 * w j]`
  are pairwise disjoint, the mask takes values in `[0, 1]`.
* `localizedBandTransitionTest` and `localizedBandPlateauTest`: the transition
  and plateau parts of `localizedBandTest`, with corresponding Fourier shift
  amplitudes `bandTransitionAmplitude` and `bandPlateauAmplitude`.

We prove:

* the exact algebraic splitting `bandAmplitude_eq_plateau_add_transition` (`hsplit`),
* smoothness, compact support, measurability, Hermitian symmetry, slab support,
  and the lower frequency threshold `(n J - w J) / A` of the plateau part,
* local constancy (`0` or `1`) of `logBandWeight` on the plateau support,
* absolute integrability of both midpoint kernels (`hint`) via
  `exists_graph_join_compact_symbol_test_quantization` and
  `integrable_high_separated_shift_kernel`,
* the uniform value bounds and a uniform operator bound for the transition
  symbol (`exists_bandTransition_current_operator_bound`, mirroring
  `exists_bandTest_current_operator_bound`).

Note on uniform `C₀, C₁` jets for `WeylAmplitudeBounds (qp J m t) 0`:
Because the transition bump has width `w j` in `k = H * λ(t, y, ξ)`, the
derivative of `1 - bandTransitionMask` in the collar `w j < |k - n j| < 2 * w j`
is of order `1 / w j`, which produces `y`-derivatives of order `1 / w j` and
`ξ`-derivatives of order `(n j / w j) * ⟨ξ⟩⁻¹`. These are not uniform in `J`
and `m` as `w j → 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff FourierTransform InnerProductSpace Matrix
  RealInnerProductSpace Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Jb" => japaneseBracket

/-- Smooth bump on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
@[expose] def bandTransitionBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 2) * (1 - Real.smoothTransition (u - 1))

theorem contDiff_bandTransitionBump : ContDiff ℝ ∞ bandTransitionBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem bandTransitionBump_mem_Icc (u : ℝ) : bandTransitionBump u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (sub_le_self _ (Real.smoothTransition.nonneg _))).trans
      (Real.smoothTransition.le_one _)⟩

theorem bandTransitionBump_eq_one {u : ℝ} (hu : |u| ≤ 1) : bandTransitionBump u = 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  rw [bandTransitionBump,
    Real.smoothTransition.one_of_one_le (by linarith only [hl]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [hr])]
  ring

theorem bandTransitionBump_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : bandTransitionBump u = 0 := by
  rcases le_abs.mp hu with h | h
  · rw [bandTransitionBump,
      Real.smoothTransition.one_of_one_le (x := u - 1) (by linarith only [h]),
      sub_self, mul_zero]
  · rw [bandTransitionBump,
      Real.smoothTransition.zero_of_nonpos (x := u + 2) (by linarith only [h]),
      zero_mul]

/-- Smooth transition mask on the magnitude variable `k`, supported in the union
of the collars `[n j - 2 * w j, n j + 2 * w j]` for `j ∈ s`. -/
@[expose] def bandTransitionMask (n w : ℕ → ℝ) (s : Finset ℕ) (k : ℝ) : ℝ :=
  ∑ j ∈ s, bandTransitionBump ((k - n j) / w j)

theorem contDiff_bandTransitionMask (n w : ℕ → ℝ) (s : Finset ℕ) :
    ContDiff ℝ ∞ (bandTransitionMask n w s) :=
  ContDiff.sum fun j _ ↦
    contDiff_bandTransitionBump.comp ((contDiff_id.sub contDiff_const).div_const (w j))

theorem bandTransitionMask_eq_zero_of_outside {n w : ℕ → ℝ} {s : Finset ℕ} {k : ℝ}
    (hw : ∀ j ∈ s, 0 < w j) (h : ∀ j ∈ s, 2 * w j ≤ |k - n j|) :
    bandTransitionMask n w s k = 0 := by
  unfold bandTransitionMask
  apply Finset.sum_eq_zero
  intro j hj
  apply bandTransitionBump_eq_zero
  rw [abs_div, abs_of_pos (hw j hj), le_div_iff₀ (hw j hj)]
  exact h j hj

/-- When the transition collars `[n j - 2 * w j, n j + 2 * w j]` are pairwise
disjoint, at most one bump is nonzero at any `k`, so the mask lies in `[0, 1]`. -/
theorem bandTransitionMask_mem_Icc {n w : ℕ → ℝ} {s : Finset ℕ}
    (hw : ∀ j ∈ s, 0 < w j)
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j)))
    (k : ℝ) : bandTransitionMask n w s k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ (bandTransitionBump_mem_Icc _).1, ?_⟩
  by_cases hex : ∃ j ∈ s, k ∈ Icc (n j - 2 * w j) (n j + 2 * w j)
  · obtain ⟨j₀, hj₀, hk₀⟩ := hex
    rw [bandTransitionMask, Finset.sum_eq_single j₀]
    · exact (bandTransitionBump_mem_Icc _).2
    · intro j hj hne
      have hnot : k ∉ Icc (n j - 2 * w j) (n j + 2 * w j) :=
        fun hk ↦ Set.disjoint_left.mp (hdisj hj₀ hj hne.symm) hk₀ hk
      have hfar : 2 * w j ≤ |k - n j| := by
        by_contra! hlt
        obtain ⟨hl, hr⟩ := abs_lt.mp hlt
        exact hnot ⟨by linarith only [hl], by linarith only [hr]⟩
      apply bandTransitionBump_eq_zero
      rw [abs_div, abs_of_pos (hw j hj), le_div_iff₀ (hw j hj)]
      exact hfar
    · intro h; exact (h hj₀).elim
  · push Not at hex
    have hz : bandTransitionMask n w s k = 0 := by
      apply bandTransitionMask_eq_zero_of_outside hw
      intro j hj
      by_contra! hlt
      obtain ⟨hl, hr⟩ := abs_lt.mp hlt
      exact hex j hj ⟨by linarith only [hl], by linarith only [hr]⟩
    rw [hz]
    exact zero_le_one

/-- Where the plateau mask `1 - bandTransitionMask` is nonzero (under disjoint
collars), every index `j ∈ s` satisfies `|k - n j| > w j`. -/
theorem width_lt_abs_sub_of_plateau_ne_zero {n w : ℕ → ℝ} {s : Finset ℕ}
    (hw : ∀ j ∈ s, 0 < w j)
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j)))
    {k : ℝ} (hp : 1 - bandTransitionMask n w s k ≠ 0) {j : ℕ} (hj : j ∈ s) :
    w j < |k - n j| := by
  by_contra! hle
  have h1 : bandTransitionBump ((k - n j) / w j) = 1 := by
    apply bandTransitionBump_eq_one
    rw [abs_div, abs_of_pos (hw j hj), div_le_one (hw j hj)]
    exact hle
  have hmem : k ∈ Icc (n j - 2 * w j) (n j + 2 * w j) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hle
    exact ⟨by linarith only [hl, hw j hj], by linarith only [hr, hw j hj]⟩
  have hsum : bandTransitionMask n w s k = 1 := by
    rw [bandTransitionMask, Finset.sum_eq_single j]
    · exact h1
    · intro i hi hne
      have hnot : k ∉ Icc (n i - 2 * w i) (n i + 2 * w i) :=
        fun hk ↦ Set.disjoint_left.mp (hdisj hj hi hne.symm) hmem hk
      have hfar : 2 * w i ≤ |k - n i| := by
        by_contra! hlt
        obtain ⟨hl, hr⟩ := abs_lt.mp hlt
        exact hnot ⟨by linarith only [hl], by linarith only [hr]⟩
      apply bandTransitionBump_eq_zero
      rw [abs_div, abs_of_pos (hw i hi), le_div_iff₀ (hw i hi)]
      exact hfar
    · intro h; exact (h hj).elim
  exact hp (by rw [hsum, sub_self])

/-- On the support of the plateau mask `1 - bandTransitionMask`, every radial
cutoff `graphJoinBandStep ((k - n j) / w j)` with `j, j + 1 ∈ s` is either `0`
or `1`, so `logBandWeight` takes values in `{0, 1}` (in fact `0` or `1` locally). -/
theorem logBandWeight_eq_zero_or_one_of_plateau {n w : ℕ → ℝ} {s : Finset ℕ}
    (hw : ∀ j ∈ s, 0 < w j)
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j)))
    {k : ℝ} (hp : 1 - bandTransitionMask n w s k ≠ 0)
    {j : ℕ} (hj : j ∈ s) (hj' : j + 1 ∈ s)
    (horder : n j + w j ≤ n (j + 1) - w (j + 1)) :
    logBandWeight graphJoinBandStep n w j k = 0 ∨
      logBandWeight graphJoinBandStep n w j k = 1 := by
  have hstep (i : ℕ) (hi : i ∈ s) :
      graphJoinBandStep ((k - n i) / w i) = 0 ∨ graphJoinBandStep ((k - n i) / w i) = 1 := by
    have hgt := width_lt_abs_sub_of_plateau_ne_zero hw hdisj hp hi
    rcases lt_abs.mp hgt with h | h
    · right
      exact graph_join_band_step_spec.2.2.2.1 _ ((le_div_iff₀ (hw i hi)).mpr (by linarith only [h]))
    · left
      exact graph_join_band_step_spec.2.2.1 _ ((div_le_iff₀ (hw i hi)).mpr (by linarith only [h]))
  unfold logBandWeight
  rcases hstep j hj with h₁ | h₁
  · left
    have h₁' : k < n j + w j := by
      by_contra! hge
      have h1 : graphJoinBandStep ((k - n j) / w j) = 1 :=
        graph_join_band_step_spec.2.2.2.1 _ ((le_div_iff₀ (hw j hj)).mpr (by linarith only [hge]))
      linarith only [h₁, h1]
    have h₂ : graphJoinBandStep ((k - n (j + 1)) / w (j + 1)) = 0 :=
      graph_join_band_step_spec.2.2.1 _
        ((div_le_iff₀ (hw (j + 1) hj')).mpr (by linarith only [h₁', horder]))
    rw [h₁, h₂, sub_self]
  · rcases hstep (j + 1) hj' with h₂ | h₂
    · right; rw [h₁, h₂, sub_zero]
    · left; rw [h₁, h₂, sub_self]

/-- Physical matrix symbol for the transition part of the actual band test. -/
@[expose] def graphJoinActualBandTransitionSymbol {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (q : WeylTestAmbient → ℝ) (τ : WeylPhaseAmbient × (ℝ × ℝ))
    (b : Space → Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (y z : Space) : Mat₂ :=
  bandTransitionMask n w s (narrowGapFrequency b H y (WithLp.ofLp z)) •
    graphJoinActualBandSymbol hn ha J graphJoinBandStep graphJoinBandTopCutoff w q τ b H y z

private theorem norm_matrix_action_le_of_entry_le_split {A : Mat₂} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ ≤ 2 * B := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h := Matrix.l2_opNorm_le_sqrt_card_mul_norm A
  have hcard : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 := by
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num, ← pow_two, Real.sqrt_sq zero_le_two]
  rw [hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hB).2 hA) zero_le_two)

private theorem norm_hillCurrentMatrix_entry_le_one_split (i j : Fin 2) :
    ‖hillCurrentMatrix i j‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hillCurrentMatrix, norm_div, norm_mul, Complex.norm_I]

private theorem spatialFourier_add {f g : Space → ℂ} (hf : Integrable f) (hg : Integrable g)
    (l : Space) : 𝓕 (fun y ↦ f y + g y) l = 𝓕 f l + 𝓕 g l := by
  simp_rw [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff l).2 hf)
    ((Real.fourierIntegral_convergent_iff l).2 hg)

private theorem measurable_band_synthesis_split {f : Slice}
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ highSignedShiftAmplitude 0 (f p.1) p.2.1 p.2.2) := by
  have hJ : Measurable (fun p : ℝ × Space × Space ↦ Jb p.2.1 ^ (12 : ℕ)) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).pow_const 12)
  apply hJ.smul
  refine Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton _))
    measurable_const ?_
  change Measurable (fun p : ℝ × Space × Space ↦
    windowSpatialFourier (f p.1) ((2 * Real.pi : ℝ)⁻¹ • p.2.1) p.2.2)
  simp_rw [windowSpatialFourier, Real.fourier_eq']
  have hk : Continuous (fun p : (ℝ × Space × Space) × Space ↦
      Complex.exp (↑(-2 * Real.pi * ⟪p.2, (2 * Real.pi : ℝ)⁻¹ • p.1.2.1⟫) * Complex.I)) := by
    fun_prop
  have hm := hk.measurable.smul (hf.comp
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

/-- Transition part of the localized band symbol, supported where the radial
cutoffs vary (in the collars `[n j - 2 * w j, n j + 2 * w j]` for `j ∈ s`). -/
@[expose] def localizedBandTransitionTest (s : Finset ℕ) (χ : ℝ → ℝ) : Slice :=
  fun t y ξ ↦ ((bandTransitionMask n w s (S.bandFrequency m t y ξ) *
    (χ t * S.bandTest hn hα J w Q m t y ξ) : ℝ) : ℂ)

/-- Plateau part of the localized band symbol, complementary to
`localizedBandTransitionTest`. -/
@[expose] def localizedBandPlateauTest (s : Finset ℕ) (χ : ℝ → ℝ) : Slice :=
  fun t y ξ ↦ (((1 - bandTransitionMask n w s (S.bandFrequency m t y ξ)) *
    (χ t * S.bandTest hn hα J w Q m t y ξ) : ℝ) : ℂ)

/-- Fourier shift amplitude of the transition part. -/
@[expose] def bandTransitionAmplitude (s : Finset ℕ) (χ : ℝ → ℝ) : Slice :=
  fun t ↦ highSignedShiftAmplitude 0 (S.localizedBandTransitionTest hn hα J w Q m s χ t)

/-- Fourier shift amplitude of the plateau part. -/
@[expose] def bandPlateauAmplitude (s : Finset ℕ) (χ : ℝ → ℝ) : Slice :=
  fun t ↦ highSignedShiftAmplitude 0 (S.localizedBandPlateauTest hn hα J w Q m s χ t)

/-- Pointwise symbol identity: the localized band test equals the sum of its
plateau and transition parts. -/
theorem localizedBandTest_eq_plateau_add_transition (s : Finset ℕ) (χ : ℝ → ℝ) :
    S.localizedBandTest hn hα J w Q m χ =
      S.localizedBandPlateauTest hn hα J w Q m s χ +
        S.localizedBandTransitionTest hn hα J w Q m s χ := by
  funext t y ξ
  simp only [localizedBandTest, localizedBandPlateauTest, localizedBandTransitionTest,
    Pi.add_apply, ← Complex.ofReal_add]
  congr 1
  ring

private theorem contDiff_bandFrequency_joint_split
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦ S.bandFrequency m p.1 p.2.1 p.2.2) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hval (p : ℝ × Space × Space) : S.bandFrequency m p.1 p.2.1 p.2.2 = S.bandScale m p.1 *
      S.bandRootHamiltonian m p.1 p.2 :=
    narrowGapFrequency_radian_eq_graphMetricRoot _ (mul_nonneg (S.k_pos _).le (Real.exp_pos _).le) _ _
  simp_rw [hval]
  apply (hH.comp contDiff_fst).mul
  let η := fun p : ℝ × Space × Space ↦ (2 * Real.pi : ℝ)⁻¹ • p.2.2
  have hη : ContDiff ℝ ∞ η := contDiff_const.fun_smul (contDiff_snd.comp contDiff_snd)
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ η p i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hη
  unfold bandRootHamiltonian graphMetricRoot graphMetricQuadratic
  apply ContDiff.sqrt
  · exact contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hb i j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul ((hx i).mul (hx j))))
  · intro p
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (he (p.1, p.2.1) (η p)))).ne'

/-- Smoothness of the transition part of the localized band symbol. -/
theorem contDiff_localizedBandTransitionTest (s : Finset ℕ) (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦
      S.localizedBandTransitionTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) := by
  have hm := (contDiff_bandTransitionMask n w s).comp (S.contDiff_bandFrequency_joint_split m hb he)
  have hf := S.contDiff_localizedBandTest hn hα J w Q m hQ hχ hH₁ hb he
  have heq : (fun p : ℝ × Space × Space ↦
        S.localizedBandTransitionTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) =
      fun p ↦ ((bandTransitionMask n w s (S.bandFrequency m p.1 p.2.1 p.2.2) : ℝ) : ℂ) *
        S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2 := by
    funext p
    simp only [localizedBandTransitionTest, localizedBandTest, Complex.ofReal_mul]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hm).mul hf

/-- Smoothness of the plateau part of the localized band symbol. -/
theorem contDiff_localizedBandPlateauTest (s : Finset ℕ) (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦
      S.localizedBandPlateauTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) := by
  have hm : ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦
      (1 : ℝ) - bandTransitionMask n w s (S.bandFrequency m p.1 p.2.1 p.2.2)) :=
    (contDiff_const (c := (1 : ℝ))).sub
      ((contDiff_bandTransitionMask n w s).comp (S.contDiff_bandFrequency_joint_split m hb he))
  have hf := S.contDiff_localizedBandTest hn hα J w Q m hQ hχ hH₁ hb he
  have heq : (fun p : ℝ × Space × Space ↦
        S.localizedBandPlateauTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) =
      fun p ↦ (((1 - bandTransitionMask n w s (S.bandFrequency m p.1 p.2.1 p.2.2) : ℝ) : ℂ)) *
        S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2 := by
    funext p
    simp only [localizedBandPlateauTest, localizedBandTest, Complex.ofReal_mul]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hm).mul hf

/-- Compact spacetime support of the transition symbol. -/
theorem hasCompactSupport_localizedBandTransitionTest (s : Finset ℕ) (hQc : HasCompactSupport Q)
    {χ : ℝ → ℝ} (hχc : HasCompactSupport χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    HasCompactSupport (fun p : ℝ × Space × Space ↦
      S.localizedBandTransitionTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) := by
  have hfc := S.hasCompactSupport_localizedBandTest hn hα J w Q m hQc hχc hH₁ hw hw₁ hgap hκ hell
  refine hfc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun p hp ↦ ?_) isClosed_closure)
  refine subset_tsupport _ (fun h ↦ hp ?_)
  have hr : χ p.1 * S.bandTest hn hα J w Q m p.1 p.2.1 p.2.2 = 0 :=
    Complex.ofReal_eq_zero.mp h
  simp only [localizedBandTransitionTest, hr, mul_zero, Complex.ofReal_zero]

/-- Compact spacetime support of the plateau symbol. -/
theorem hasCompactSupport_localizedBandPlateauTest (s : Finset ℕ) (hQc : HasCompactSupport Q)
    {χ : ℝ → ℝ} (hχc : HasCompactSupport χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    HasCompactSupport (fun p : ℝ × Space × Space ↦
      S.localizedBandPlateauTest hn hα J w Q m s χ p.1 p.2.1 p.2.2) := by
  have hfc := S.hasCompactSupport_localizedBandTest hn hα J w Q m hQc hχc hH₁ hw hw₁ hgap hκ hell
  refine hfc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun p hp ↦ ?_) isClosed_closure)
  refine subset_tsupport _ (fun h ↦ hp ?_)
  have hr : χ p.1 * S.bandTest hn hα J w Q m p.1 p.2.1 p.2.2 = 0 :=
    Complex.ofReal_eq_zero.mp h
  simp only [localizedBandPlateauTest, hr, mul_zero, Complex.ofReal_zero]

/-- Exact splitting of the Fourier shift amplitude `bandAmplitude` into its
plateau and transition parts (`hsplit` of `exists_bandRapidRow_budget_of_split`). -/
theorem bandAmplitude_eq_plateau_add_transition (s : Finset ℕ) (χ : ℝ → ℝ)
    (hp : ∀ t ξ, Integrable (fun y ↦ S.localizedBandPlateauTest hn hα J w Q m s χ t y ξ))
    (ht : ∀ t ξ, Integrable (fun y ↦ S.localizedBandTransitionTest hn hα J w Q m s χ t y ξ)) :
    S.bandAmplitude hn hα J w Q m χ =
      S.bandPlateauAmplitude hn hα J w Q m s χ +
        S.bandTransitionAmplitude hn hα J w Q m s χ := by
  ext t z ξ
  have he := S.localizedBandTest_eq_plateau_add_transition hn hα J w Q m s χ
  simp only [bandAmplitude, bandPlateauAmplitude, bandTransitionAmplitude,
    highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier, Pi.add_apply]
  split_ifs
  · simp
  · rw [← smul_add]
    congr 1
    have hfun : (fun y ↦ S.localizedBandTest hn hα J w Q m χ t y ξ) =
        fun y ↦ S.localizedBandPlateauTest hn hα J w Q m s χ t y ξ +
          S.localizedBandTransitionTest hn hα J w Q m s χ t y ξ :=
      funext fun y ↦ congrFun (congrFun (congrFun he t) y) ξ
    rw [hfun]
    exact spatialFourier_add (hp t ξ) (ht t ξ) _

/-- Spatial integrability of both split symbols from compact spatial support of
the carrier test and continuity. -/
theorem integrable_spatial_bandSplit (s : Finset ℕ) (χ : ℝ → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (t : ℝ) (ξ : Space) :
    Integrable (fun y ↦ S.localizedBandPlateauTest hn hα J w Q m s χ t y ξ) ∧
      Integrable (fun y ↦ S.localizedBandTransitionTest hn hα J w Q m s χ t y ξ) := by
  let K := (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q
  have hK : IsCompact K := hQc.image (continuous_fst.comp continuous_snd)
  have hfk : Continuous (fun y : Space ↦ S.bandFrequency m t y ξ) :=
    (S.contDiff_bandFrequency_joint_split m hb he).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hm : Continuous (fun y : Space ↦ bandTransitionMask n w s (S.bandFrequency m t y ξ)) :=
    (contDiff_bandTransitionMask n w s).continuous.comp hfk
  have htest : Continuous (fun y : Space ↦ S.bandTest hn hα J w Q m t y ξ) := by
    unfold bandTest logBandSymbol
    refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
    have hW : Continuous (fun y : Space ↦
        logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ)) :=
      (graph_join_band_step_spec.1.continuous.comp ((hfk.sub continuous_const).div_const _)).sub
        (graph_join_band_step_spec.1.continuous.comp ((hfk.sub continuous_const).div_const _))
    have hP : Continuous (fun y : Space ↦
        graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (S.bandScale m t • ξ))) :=
      hQ.continuous.comp (continuous_const.prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    exact hW.mul hP
  have hzero (y : Space) (hy : y ∉ K) : S.bandTest hn hα J w Q m t y ξ = 0 := by
    unfold bandTest logBandSymbol
    apply Finset.sum_eq_zero
    intro j _
    have hz : graphJoinCarrierProbe Q (S.bandPhase m t)
        (y, (n j)⁻¹ • (S.bandScale m t • ξ)) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Q) fun h ↦ hy ⟨_, h, rfl⟩
    rw [hz, mul_zero, mul_zero]
  have hint_of_zero {f : Space → ℂ} (hc : Continuous f) (hz : ∀ y ∉ K, f y = 0) :
      Integrable f :=
    hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun y hy ↦ by by_contra h; exact hy (hz y h)) hK.isClosed)
  refine ⟨hint_of_zero ?_ ?_, hint_of_zero ?_ ?_⟩
  · exact Complex.continuous_ofReal.comp ((continuous_const.sub hm).mul (continuous_const.mul htest))
  · intro y hy; simp [localizedBandPlateauTest, hzero y hy]
  · exact Complex.continuous_ofReal.comp (hm.mul (continuous_const.mul htest))
  · intro y hy; simp [localizedBandTransitionTest, hzero y hy]

/-- Joint measurability of both split amplitudes. -/
theorem measurable_bandSplit_amplitude (s : Finset ℕ) (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    Measurable (fun x : ℝ × Space × Space ↦
        S.bandPlateauAmplitude hn hα J w Q m s χ x.1 x.2.1 x.2.2) ∧
      Measurable (fun x : ℝ × Space × Space ↦
        S.bandTransitionAmplitude hn hα J w Q m s χ x.1 x.2.1 x.2.2) :=
  ⟨measurable_band_synthesis_split
      (S.contDiff_localizedBandPlateauTest hn hα J w Q m s hQ hχ hH₁ hb he).continuous.measurable,
    measurable_band_synthesis_split
      (S.contDiff_localizedBandTransitionTest hn hα J w Q m s hQ hχ hH₁ hb he).continuous.measurable⟩

/-- Hermitian symmetry of the plateau amplitude. -/
theorem conj_bandPlateauAmplitude (s : Finset ℕ) (χ : ℝ → ℝ) (t : ℝ) (z ξ : Space) :
    conj (S.bandPlateauAmplitude hn hα J w Q m s χ t (-z) ξ) =
      S.bandPlateauAmplitude hn hα J w Q m s χ t z ξ := by
  unfold bandPlateauAmplitude highSignedShiftAmplitude signedAtomShiftAmplitude
  simp only [japaneseBracket, norm_neg, neg_eq_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]
  split_ifs with hz
  · simp
  · congr 1
    simp only [windowSpatialFourier, smul_neg]
    rw [← low_fourier_conjugate_symbol]
    simp only [localizedBandPlateauTest, Complex.conj_ofReal]

/-- Hermitian symmetry of the transition amplitude. -/
theorem conj_bandTransitionAmplitude (s : Finset ℕ) (χ : ℝ → ℝ) (t : ℝ) (z ξ : Space) :
    conj (S.bandTransitionAmplitude hn hα J w Q m s χ t (-z) ξ) =
      S.bandTransitionAmplitude hn hα J w Q m s χ t z ξ := by
  unfold bandTransitionAmplitude highSignedShiftAmplitude signedAtomShiftAmplitude
  simp only [japaneseBracket, norm_neg, neg_eq_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]
  split_ifs with hz
  · simp
  · congr 1
    simp only [windowSpatialFourier, smul_neg]
    rw [← low_fourier_conjugate_symbol]
    simp only [localizedBandTransitionTest, Complex.conj_ofReal]

/-- The plateau amplitude vanishes outside the time support of the slab cutoff. -/
theorem bandPlateauAmplitude_eq_zero_off_slab (s : Finset ℕ) (χ : ℝ → ℝ)
    {t : ℝ} (ht : t ∉ tsupport χ) :
    S.bandPlateauAmplitude hn hα J w Q m s χ t = 0 := by
  funext z ξ
  simp [bandPlateauAmplitude, localizedBandPlateauTest, image_eq_zero_of_notMem_tsupport ht,
    highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier, Real.fourier_eq']

/-- The plateau amplitude preserves the lower frequency threshold `(n J - w J) / A`
of `exists_bandRapidRow_budget_of_split`. -/
theorem bandPlateauAmplitude_eq_zero_below_left (s : Finset ℕ) (χ : ℝ → ℝ)
    (hw : ∀ j, 0 < w j) (hleft : Monotone fun j ↦ n j - w j)
    {A : ℝ} (hA : 0 < A)
    (hfreq : ∀ t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * Jb ξ))
    (t : ℝ) (z ξ : Space) (h : S.bandScale m t * Jb ξ < (n J - w J) / A) :
    S.bandPlateauAmplitude hn hα J w Q m s χ t z ξ = 0 := by
  have hz (y : Space) : S.localizedBandPlateauTest hn hα J w Q m s χ t y ξ = 0 := by
    have hk : S.bandFrequency m t y ξ ≤ n J - w J :=
      (hfreq t y ξ).trans (by rw [mul_comm]; exact ((lt_div_iff₀ hA).mp h).le)
    have ht : S.bandTest hn hα J w Q m t y ξ = 0 :=
      logBandSymbol_eq_zero_of_le_left hn hα J hw graph_join_band_step_spec.2.2.1 hleft hk
    simp only [localizedBandPlateauTest, ht, mul_zero, Complex.ofReal_zero]
  simp [bandPlateauAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
    windowSpatialFourier, hz, Real.fourier_eq']

/-- Absolute integrability of a midpoint kernel for any smooth compactly
supported spacetime symbol, given measurable `L²` fields `u, v`. -/
theorem integrable_midpoint_of_compact_symbol {f : ℝ × Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ f (t, y, ξ))) u v)
      (highSignedShiftMeasure.prod MFT) := by
  let K := (fun p : ℝ × Space × Space ↦ p.2.1) '' tsupport f
  have hK : IsCompact K := hfc.image (continuous_fst.comp continuous_snd)
  have hKs (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y, ξ), h, rfl⟩
  obtain ⟨_, _, _, _, _, _, C, hC, hbound⟩ := exists_graph_join_compact_symbol_test_quantization
    hf hK hKs (s := univ) isClosed_univ (fun _ _ _ ht ↦ (ht (mem_univ _)).elim)
    (exists_bandTest_quantization_jet hf hfc)
  exact integrable_high_separated_shift_kernel measurable_id
    (measurable_band_synthesis_split (f := fun t y ξ ↦ f (t, y, ξ)) hf.continuous.measurable)
    (integrable_const C)
    (fun t z ξ ↦ (hbound t z ξ).1.trans
      (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ))))
    hum hvm hu hv

/-- Integrability of both split midpoint kernels (`hint` of
`exists_bandRapidRow_budget_of_split`). -/
theorem integrable_bandSplit_midpoint (s : Finset ℕ) (hQ : ContDiff ℝ ∞ Q)
    (hQc : HasCompactSupport Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    let l := S.σ m
    let P (t : ℝ) := graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric l i j (t, y))
      (carrierScale (S.k l) δ t) (S.rapidPotential l t)
    let u := graphJoinPhysicalMixedMode (S.metric l) (S.drift l) (S.v l) (S.k l) δ true +
      graphJoinPhysicalMixedMode (S.metric l) (S.drift l) (S.v l) (S.k l) δ false
    Measurable (graphJoinPhysicalApplyRow P u) → MemLp (graphJoinPhysicalApplyRow P u) 2 MFT →
    Measurable u → MemLp u 2 MFT →
    Integrable (highPhysicalMidpointKernel id
      (S.bandPlateauAmplitude hn hα J w Q m s χ) (graphJoinPhysicalApplyRow P u) u)
        (highSignedShiftMeasure.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id
        (S.bandTransitionAmplitude hn hα J w Q m s χ) (graphJoinPhysicalApplyRow P u) u)
          (highSignedShiftMeasure.prod MFT) := by
  intro l P u hPm hP₂ hum hu₂
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric l i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ))
  refine ⟨integrable_midpoint_of_compact_symbol
      (S.contDiff_localizedBandPlateauTest hn hα J w Q m s hQ hχ hH₁ hb he)
      (S.hasCompactSupport_localizedBandPlateauTest hn hα J w Q m s hQc hχc hH₁ hw hw₁ hgap hκ hell)
      hPm hum hP₂ hu₂,
    integrable_midpoint_of_compact_symbol
      (S.contDiff_localizedBandTransitionTest hn hα J w Q m s hQ hχ hH₁ hb he)
      (S.hasCompactSupport_localizedBandTransitionTest hn hα J w Q m s hQc hχc hH₁ hw hw₁ hgap hκ hell)
      hPm hum hP₂ hu₂⟩

/-- Uniform value bound for the transition part of the actual band symbol. -/
theorem abs_bandTransitionSymbol_le (s : Finset ℕ) {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j)))
    (t : ℝ) (y ξ : Space) :
    |bandTransitionMask n w s (S.bandFrequency m t y ξ) * S.bandTest hn hα J w Q m t y ξ| ≤ M := by
  have hmask := bandTransitionMask_mem_Icc (fun j _ ↦ hw j) hdisj (S.bandFrequency m t y ξ)
  rw [abs_mul, abs_of_nonneg hmask.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hmask.2).trans
    (S.abs_bandTest_le hn hα J w Q m hM hQ hw horder t y ξ)

/-- Uniform value bound for the plateau part of the actual band symbol. -/
theorem abs_bandPlateauSymbol_le (s : Finset ℕ) {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j)))
    (t : ℝ) (y ξ : Space) :
    |(1 - bandTransitionMask n w s (S.bandFrequency m t y ξ)) *
      S.bandTest hn hα J w Q m t y ξ| ≤ M := by
  have hmask := bandTransitionMask_mem_Icc (fun j _ ↦ hw j) hdisj (S.bandFrequency m t y ξ)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmask.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hmask.1)).trans
    (S.abs_bandTest_le hn hα J w Q m hM hQ hw horder t y ξ)

/-- Uniform matrix Weyl operator bound for the transition symbol, mirroring
`exists_bandTest_current_operator_bound` in `LogFacePlateauBandLaw.lean`. -/
theorem exists_bandTransition_current_operator_bound (s : Finset ℕ) {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hdisj : (s : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 2 * w i) (n i + 2 * w i)) (Icc (n j - 2 * w j) (n j + 2 * w j))) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (y₀ : Space),
      let H := S.bandScale m t
      let q := graphJoinActualBandTransitionSymbol hn hα J s w Q
        (S.bandPhase m t) (S.bandMetric m t) H
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      ∃ T, RepresentsNarrowWindowWeyl y₀ H q T ∧ ‖T‖ ≤ 2 * M + C * H ^ (1 - 1 / 100 : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK hL
  refine ⟨C, hC, ?_⟩
  intro t y₀ H q hj
  have hH : 0 < H := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hnorm (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ 2 * M := by
    let ξ : Space := H⁻¹ • z
    have hz : H • ξ = z := smul_inv_smul₀ hH.ne' z
    apply norm_matrix_action_le_of_entry_le_split hM
    intro i j
    change ‖((bandTransitionMask n w s
        (narrowGapFrequency (S.bandMetric m t) H y (WithLp.ofLp z)) : ℝ) : ℂ) *
      graphJoinActualBandSymbol hn hα J graphJoinBandStep graphJoinBandTopCutoff
        w Q (S.bandPhase m t) (S.bandMetric m t) H y z i j‖ ≤ M
    rw [← hz, ← S.bandTest_smul_current hn hα J w Q m t y ξ]
    simp only [Matrix.smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
        (norm_hillCurrentMatrix_entry_le_one_split i j)).trans
      (S.abs_bandTransitionSymbol_le hn hα J w Q m s hM hQ hw horder hdisj t y ξ)
  obtain ⟨T, hT, hB, _⟩ := hW hH hj.contDiff hj.norm_iteratedFDeriv_le hj.eq_exterior hnorm
  exact ⟨T, hT, hB⟩

/-- Bundled `hsplit` and the non-jet clauses of `hplat` for the
magnitude-variable partition of `bandAmplitude` at fixed `(J, m)`. -/
theorem bandAmplitude_split_data (s : Finset ℕ) (hQ : ContDiff ℝ ∞ Q)
    (hQc : HasCompactSupport Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hleft : Monotone fun j ↦ n j - w j)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j))
    {A : ℝ} (hA : 0 < A)
    (hfreq : ∀ t y ξ, S.bandFrequency m t y ξ ≤ A * (S.bandScale m t * Jb ξ)) :
    let qp := S.bandPlateauAmplitude hn hα J w Q m s χ
    let qt := S.bandTransitionAmplitude hn hα J w Q m s χ
    S.bandAmplitude hn hα J w Q m χ = qp + qt ∧
    IsCompact (tsupport χ) ∧
    (∀ t ∉ tsupport χ, qp t = 0) ∧
    (∀ t z ξ, S.bandScale m t * Jb ξ < (n J - w J) / A → qp t z ξ = 0) ∧
    Measurable (fun x : ℝ × Space × Space ↦ qp x.1 x.2.1 x.2.2) ∧
    (∀ t z ξ, conj (qp t (-z) ξ) = qp t z ξ) := by
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell p.1 p.2 (WithLp.ofLp ξ))
  have hsp (t : ℝ) (ξ : Space) :=
    S.integrable_spatial_bandSplit hn hα J w Q m s χ hQ hQc hb he t ξ
  exact ⟨S.bandAmplitude_eq_plateau_add_transition hn hα J w Q m s χ
      (fun t ξ ↦ (hsp t ξ).1) (fun t ξ ↦ (hsp t ξ).2),
    hχc,
    fun t ht ↦ S.bandPlateauAmplitude_eq_zero_off_slab hn hα J w Q m s χ ht,
    S.bandPlateauAmplitude_eq_zero_below_left hn hα J w Q m s χ hw hleft hA hfreq,
    (S.measurable_bandSplit_amplitude hn hα J w Q m s hQ hχ hH₁ hb he).1,
    S.conj_bandPlateauAmplitude hn hα J w Q m s χ⟩

end GraphJoinFailureSequence
end NLW
