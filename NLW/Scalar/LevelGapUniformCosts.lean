module

public import NLW.Scalar.LevelGapSourceErrorBounds
public import NLW.Scalar.LevelGapHillErrorBounds
public import NLW.Scalar.LevelDelay

import NLW.Scalar.BackwardCoefficientMoment
import all NLW.Scalar.LevelGapHillMoments
import all NLW.Scalar.LevelGapPhysicalLowerBound
import all NLW.Scalar.LevelGapIntegratedSquares
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Schedule-independent constants for level-gap rows

The temporal transition length in `smoothLevel` is distinct from the spatial
width of a Hill cutoff. Only the former is varied when delaying a fixed
family of cutoffs. We separate the uniform slice estimates from the choice
of the delay centers.

For the supplied endpoint the spatial widths and cutoff profiles are already
fixed before `h`; it is the *temporal* widths that follow `GapCost`. With common
normalized jet and moment bounds one can choose the row budgets even before
`h`. The resulting slice estimates do not require a lower bound on a ramp.
A spatial unit transition necessarily costs at least the reciprocal of its
width in the first derivative; arbitrary smooth profiles on the same window
need not have a common derivative bound. Fix the spatial cutoffs (or common
profile seminorm bounds) first. If there is a width loss in a term with a
strictly positive surplus scale power, fix that loss and the target tolerance
first, then `h`, then delay the centers; the half-center recursion below pays
it throughout the active tail. A bare inverse scale cannot be paid this way.

These are slice estimates. The operator identifications and common moment
hypotheses must still be instantiated for the realized graph data, and they
do not supply the final commutator-to-annular-square comparison of the
scheduled assembly.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Proof of Lemma 9.4: the differentiated-weight multiplier needs neither an inverse transition
length nor an inverse scale. Choose its constants before the centers, temporal transition lengths,
ramp radii and reference scale. -/
theorem exists_uniform_level_gap_weight_derivative_bound (γ δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ (A widths : ℕ → ℝ) (i : ℕ) (R a H : ℝ), 1 ≤ R → 0 ≤ H →
      let r := levelRamp (A i) R
      let F := smoothLevel γ (δ / 32) A widths i
      |(2 * r a * deriv r a - r a ^ 2 * (2 * deriv F a + δ / 2)) *
        (Real.exp (-2 * F a) * H ^ (1 / 2 : ℝ))| ≤
        D i * (Real.exp (-2 * F a) * H ^ (1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hb⟩ := level_ramp_deriv_bounds
  let L (i : ℕ) := |γ| + (i : ℝ) * (δ / 32)
  refine ⟨fun i ↦ 2 * M + 2 * L i + |δ| / 2, fun i ↦ by dsimp [L]; positivity, ?_⟩
  intro A widths i R a H hR hH r F
  have hr : |r a| ≤ 1 := by
    change |Real.smoothTransition ((a - (A i - R)) / R)| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hr' : |deriv r a| ≤ M :=
    (hb (A i) R a (zero_lt_one.trans_le hR)).1.trans (div_le_self hM.le hR)
  obtain ⟨hl, hu⟩ := deriv_smoothLevel_mem_Icc (γ := γ)
    (show 0 ≤ δ / 32 by positivity) A widths i a
  have hF : |deriv F a| ≤ L i := by
    change γ ≤ deriv F a at hl
    change deriv F a ≤ γ + (i : ℝ) * (δ / 32) at hu
    rw [abs_le]
    have hi : 0 ≤ (i : ℝ) * (δ / 32) := by positivity
    dsimp only [L]
    exact ⟨by linarith only [hl, hi, neg_abs_le γ],
      hu.trans (add_le_add_left (le_abs_self γ) _)⟩
  exact abs_level_gap_weight_derivative_le hH hr hr' hF

private def gapFourierMomentConstant (K : Set Space) (j : ℕ) : ℝ :=
  fourierL1Constant * (2 ^ (j + 2) * (1 + 3 ^ (j + 2))) * Real.sqrt (volume.real K)

private theorem gapFourierMomentConstant_nonneg (K : Set Space) (j : ℕ) :
    0 ≤ gapFourierMomentConstant K j := by
  unfold gapFourierMomentConstant
  have := fourierL1Constant_nonneg
  positivity

/-- Compare (9.3), for Lemma 9.4: explicit scale-uniform drift budgets from the common support and
spatial jet constants. This is the moment input to projected transport and lower-source costs, with
`H` quantified *after* the budgets. -/
theorem exists_uniform_level_gap_drift_moment_constants
    {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    {J : ℕ → ℝ} (hJ : ∀ j, 0 ≤ J j) :
    ∃ M : ℝ, ∃ D : ℕ → ℝ, 0 ≤ M ∧ (∀ m, 0 ≤ D m) ∧
      ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ b : Fin 3 → Sc,
      (∀ i, tsupport (b i : Space → ℂ) ⊆ K) →
      (∀ i x, ‖b i x‖ ≤ L) →
      (∀ i x, ‖iteratedFDeriv ℝ 3 (b i : Space → ℂ) x‖ ≤ L) →
      (∀ i n x, ‖iteratedFDeriv ℝ n (b i : Space → ℂ) x‖ ≤ J n * H ^ (-(n : ℝ) / 2)) →
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M ∧
      ∀ m : ℕ, (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
        D m * H ^ (-(((m + 3 : ℕ) : ℝ) / 2)) := by
  let c := 2 * (2 * Real.pi)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let q := gapFourierMomentConstant K
  refine ⟨c * (3 * (q 1 * L)), fun m ↦ c * (3 * (q (m + 1) * max L (J (m + 3)))),
    by have := gapFourierMomentConstant_nonneg K 1; positivity,
    fun m ↦ by have := gapFourierMomentConstant_nonneg K (m + 1); positivity, ?_⟩
  intro H hH hH₁ b hs hb hlo hhi
  have aux (j : ℕ) (B : ℝ) (hB : 0 ≤ B) (hz : ∀ i x, ‖b i x‖ ≤ B)
      (hd : ∀ i x, ‖iteratedFDeriv ℝ (j + 2) (b i : Space → ℂ) x‖ ≤ B) :
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ j) ≤ c * (3 * (q j * B)) := by
    have hm (i : Fin 3) := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
      j ((b i).smooth ⊤) hK (hs i) hB (hz i) (hd i)
    have he (i : Fin 3) : (⇑(𝓕 (b i) : Sc)) = 𝓕 (b i : Space → ℂ) := SchwartzMap.fourier_coe _
    have hI (i : Fin 3) : Integrable (fun z ↦ japaneseBracket z ^ j * ‖𝓕 (b i) z‖) := by
      simp_rw [he]; exact (hm i).1
    have hsum : 2 * (∫ z, projectedTransportDensity b z * japaneseBracket z ^ j) =
        c * ∑ i, ∫ z, japaneseBracket z ^ j * ‖𝓕 (b i) z‖ := by
      simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul, integral_const_mul, c]
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
      apply congrArg (fun x : ℝ ↦ 2 * (2 * (Real.pi * x)))
      exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [hsum]
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ ∑ _ : Fin 3, q j * B := Finset.sum_le_sum fun i _ ↦ by simp_rw [he]; exact (hm i).2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · simpa only [pow_one] using aux 1 L hL hb hlo
  · intro m
    let R := H ^ (-((m + 3 : ℕ) : ℝ) / 2)
    let U := max L (J (m + 3))
    have hU : 0 ≤ U := hL.trans (le_max_left _ _)
    have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH₁
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) two_pos.le)
    have hm := aux (m + 1) (U * R) (mul_nonneg hU (zero_le_one.trans hR))
      (fun i x ↦ (hb i x).trans ((le_max_left _ _).trans (le_mul_of_one_le_right hU hR)))
      (fun i x ↦ (hhi i (m + 3) x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hR)))
    rw [← neg_div]
    exact hm.trans_eq (by change c * (3 * (q (m + 1) * (U * R))) = _; ring)

/-- Any positive surplus power of the physical scale pays a fixed width
loss on an entire active tail. The widths, orders and coefficients are
chosen before the reference scale and the recursive delay centers. -/
theorem exists_level_gap_delays_for_width_losses
    (K D C hShift t b width M ε η : ℕ → ℝ) (m : ℕ → ℕ)
    (hC : ∀ i, 1 ≤ C i) (ht : ∀ i, 0 < t i)
    (hw : ∀ i, 0 < width i) (hM : ∀ i, 0 ≤ M i)
    (hε : ∀ i, 0 < ε i) (hη : ∀ i, 0 < η i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ {h : ℝ}, 0 < h → ∃ A : ℕ → ℝ,
      (∀ i, 4 < A i) ∧ Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, b i < A i / 2) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * C i))) <
        levelDelayLog h δ (A i / 2)) ∧
      (∀ i, C i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
      ∀ i a, A i - Real.sqrt (A i) ≤ a →
        M i * (width i)⁻¹ ^ (m i) * sourceScheduleScale h δ a ^ (ε i) ≤ η i := by
  intro h hh
  let P (i : ℕ) := max 1 (M i * (width i)⁻¹ ^ (m i))
  let B (i : ℕ) := (Real.log h + Real.log (P i / η i) / ε i) / δ
  obtain ⟨A, hA, _, _, hs, hgap, hhalf, hb, hlog, hcost⟩ :=
    exists_level_delays K D C hShift t (fun i ↦ max (b i) (B i)) hh hδ hC ht
  refine ⟨A, hA, hs, fun i ↦ (hgap i).le.trans (hhalf (i + 1)),
    fun i ↦ (le_max_left _ _).trans_lt (hb i), hlog, hcost, ?_⟩
  intro i a ha
  have hBa : B i ≤ a := ((le_max_right _ _).trans (hb i).le).trans ((hhalf i).trans ha)
  have hp : 0 < P i := zero_lt_one.trans_le (le_max_left _ _)
  have hx := (div_le_iff₀ hδ).mp hBa
  have hy : Real.log (P i / η i) ≤ (δ * a - Real.log h) * ε i := by
    apply (div_le_iff₀ (hε i)).mp
    linarith only [hx]
  have hpow : sourceScheduleScale h δ a ^ (ε i) ≤ η i / P i := by
    unfold sourceScheduleScale
    rw [← Real.exp_log hh, ← Real.exp_add, ← Real.exp_mul,
      ← Real.exp_log (div_pos (hη i) hp), Real.exp_le_exp, Real.log_div (hη i).ne' hp.ne']
    rw [Real.log_div hp.ne' (hη i).ne'] at hy
    linarith only [hy, show (Real.log h + -δ * a) * ε i =
      -((δ * a - Real.log h) * ε i) by ring]
  calc
    _ ≤ P i * sourceScheduleScale h δ a ^ (ε i) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
    _ ≤ P i * (η i / P i) := mul_le_mul_of_nonneg_left hpow hp.le
    _ = η i := by field_simp

/-- Proof of Lemma 9.4: the lower-source row on the physical Schwartz slices. The uniform drift and
potential/profile Fourier moments are chosen first. The statement uses the annular-tail norms, equal
to the scheduled density norms by `level_gap_density_norms_eq_annular_tail`. -/
theorem exists_uniform_level_gap_lower_source_slice_cost
    {K : ℕ → ℝ} {C δ β M₀ L₀ L₁ : ℝ} (hC : 10 ≤ C) (hK : ∀ i, 0 < K i)
    (hδ : 0 ≤ δ) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    {J D₀ D₁ : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n) (hD₀ : ∀ n, 0 ≤ D₀ n)
    (hD₁ : ∀ n, 0 ≤ D₁ n) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i N, 0 ≤ D i N) ∧
      ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      {p h a : ℝ}, 1 ≤ p → 100 * C < K 0 →
      (∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1)) →
      0 < h → h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {B : Fin 3 → (ℝ × Space) → ℝ} {v : ScalarCoordinates 3 → ℂ},
      (∀ j, ContDiff ℝ ∞ (B j)) → ContDiff ℝ ∞ v →
      ∀ (b : Fin 3 → Sc) (s st U m : Sc) (c : ℂ),
      (∀ j y, b j y = (B j (a, y) : ℂ)) →
      (∀ y, s y = v (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) →
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M₀ →
      ∀ (q : Fin 2 → Fin 2 → Space → Space → ℂ) (E : Fin 2 → Fin 2 → Space → ℝ)
        (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
      (∀ k j, Measurable (Function.uncurry (q k j))) → (∀ k j, Measurable (E k j)) →
      (∀ k j z y, ‖q k j z y‖ ≤ E k j z) → (∀ k j, Integrable (E k j) Σ) →
      (∀ k j u, ⇑(Q k j u) =ᵐ[volume] weylFourierOp Σ (q k j) u) →
      (∀ x y : GapL², inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y) →
      let H := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let N := levels.card
      let n := 4 * (N + 3) + 8
      let R := H ^ (-((n : ℝ) + 4) / 2)
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : Sc) z
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (2 * (N + 7) + 1)) ≤
        J (2 * (N + 7)) * H ^ (-(((2 * (N + 7) + 3 : ℕ) : ℝ) / 2)) →
      (∀ k j z y, q k j z y ≠ 0 → y ∈ annularBand H (K i) (C / 2)) →
      (∀ k j, (∫ z, E k j z ∂Σ) ≤ L₀) → (∫ z, ‖m₀ z‖ ∂Σ) ≤ L₁ →
      (∀ k j, Integrable (fun z ↦ ‖z‖ ^ n * E k j z) Σ) →
      (∀ k j, (∫ z, ‖z‖ ^ n * E k j z ∂Σ) ≤ D₀ N * R) →
      (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂Σ) ≤ D₁ N * R →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let X := annularTailX levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (s.toLp 2 volume))
        (Lp.fourierTransformₗᵢ Space ℂ (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (U.toLp 2 volume))
      let Z₁ := ((H⁻¹ : ℝ) : ℂ) • s
      let Z₂ := st + adjointSpatialDriftSlice b s
      let z : GapL² := WithLp.toLp 2 (Z₁.toLp 2 volume, Z₂.toLp 2 volume)
      let f := levelGapLowerSourceSchwartz δ β c m Z₁ Z₂ s U
      let u : GapL² := WithLp.toLp 2 (f.1.toLp 2 volume, f.2.toLp 2 volume)
      let r := levelRamp (A i) (Real.sqrt (A i)) a
      |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) *
        (inner ℝ u (levelGapWeylBlock Q z) + inner ℝ z (levelGapWeylBlock Q u))| ≤
        D i N * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  let L := 2 * ((|δ| + 2 * |β| + 1 + L₁) * L₀)
  let V (i N : ℕ) := (K i / (2 * C) / 2)⁻¹ ^ (2 * (N + 7)) * J (2 * (N + 7))
  let B (i N : ℕ) := 2 * (K i / (2 * (C / 2)))⁻¹ ^ (4 * (N + 3) + 8) *
    ((|δ| + 2 * |β| + 1) * D₀ N + 2 ^ (4 * (N + 3) + 8) * (D₀ N * L₁ + L₀ * D₁ N))
  let e₀ := 192 * L * (1 + M₀ ^ 2)
  let e₁ (i N : ℕ) := 96 * L * V i N ^ 2 + 8 * (B i N * (2 * (1 + M₀)) ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB (i N : ℕ) : 0 ≤ B i N := by
    have := hD₀ N
    have := hD₁ N
    have := hK i
    have : 0 < C := by linarith
    dsimp only [B]
    positivity
  refine ⟨fun i N ↦ 2 * (e₀ + e₁ i N), fun i N ↦ ?_, ?_⟩
  · have := hB i N
    dsimp only [e₀, e₁]
    positivity
  intro A widths ht hA hs p h a hp hk hg hh hh₁ ha hlog γ i bphys v hbphys hv b s st U m c
    hb hs₁ hst hM q E Q hqm hEm hqa hEi hQ hsym H levels N n R m₀ hJb hband hEL hmL hEn hED hmD
    Δ F X Y Z₁ Z₂ z f u r
  have hHp : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
  have hMpos : 0 ≤ M := mul_nonneg two_pos.le (integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (japaneseBracket_pos x).le)
  have h₀ : 192 * L * (1 + M ^ 2) ≤ e₀ :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hMpos hM 2)) (by positivity)
  have hm : 2 * (1 + M) ≤ 2 * (1 + M₀) := by linarith only [hM]
  have h₁ : 96 * L * V i N ^ 2 + 8 * (B i N * (2 * (1 + M)) ^ 2) ≤ e₁ i N :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm 2) (hB i N)) (by norm_num))
  have h₁0 : 0 ≤ 96 * L * V i N ^ 2 + 8 * (B i N * (2 * (1 + M)) ^ 2) := by
    have := hB i N
    positivity
  have hpair := level_gap_physical_weighted_lower_source_pairings ht hA hs hC hp hk hg
    hh hh₁ hδ ha hlog γ β i hbphys hv b s st U m c hb hs₁ hst q E hqm hEm hqa hEi
    Q hQ hsym (hJ (2 * (N + 7))) (hD₀ N) (hD₁ N) hJb hband hEL hmL hEn hED hmD
  let wt := Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)
  have hwt : 0 ≤ wt := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hHp.le _)
  have hr := levelRamp_sq_le_one (A i) (Real.sqrt (A i)) a
  have hw : |r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)| ≤ wt := by
    rw [mul_assoc]
    change |r ^ 2 * wt| ≤ wt
    rw [abs_of_nonneg (mul_nonneg hr.1 hwt)]
    exact mul_le_of_le_one_left hwt hr.2
  exact abs_mul_add_le_of_lower_source_costs hw hwt hHp hH₁ (by positivity)
    hpair.2 hpair.1 h₀ h₁ h₁0

private theorem uniform_gap_spatial_envelope
    {ι : Type*} {S : Set Space} (hS : IsCompact S) (x₀ : Space) (m : ℕ)
    {C₀ C₁ : ℕ → ℝ} (hC₀ : ∀ n, 0 ≤ C₀ n) (hC₁ : ∀ n, 0 ≤ C₁ n) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      ∀ F : ι → Space → Space → ℂ,
      (∀ i ξ, ContDiff ℝ ∞ (fun x ↦ F i x ξ)) →
      (∀ i ξ, tsupport (fun x ↦ F i x ξ - F i x₀ ξ) ⊆ S) →
      (∀ i j, j ≤ 10 → ∀ x ξ, ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ) x‖ ≤ C₀ j) →
      (∀ i j, j ≤ 2 * (m + 5) → ∀ x ξ,
        ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ) x‖ ≤ C₁ j / Real.sqrt H ^ j) →
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ i z ξ, ‖levelGapShiftAmplitude (F i) (F i x₀) z ξ‖ ≤ E z) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  let N := 2 * (m + 5)
  let L₀ := 2 * ∑ n ∈ Finset.range 11, C₀ n
  let L₁ := 2 * ∑ n ∈ Finset.range (N + 1), C₁ n
  have hsum (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) {l n : ℕ} (hn : n ≤ l) :
      d n + d 0 ≤ 2 * ∑ j ∈ Finset.range (l + 1), d j := by
    rw [two_mul]
    exact add_le_add (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_range.mpr (by omega)))
      (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_range.mpr (by omega)))
  have hL₀ : 0 ≤ L₀ := mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ hC₀ i)
  have hL₁ : 0 ≤ L₁ := mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ hC₁ i)
  let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let B₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 S * L₀ * I + L₀
  let B₁ := 2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * L₁ * I + L₁
  refine ⟨B₀, B₁, by unfold B₀ compactFourierDecayConstant; positivity,
    by unfold B₁ compactFourierDecayConstant; positivity, ?_⟩
  intro H hH hH₁ F hF hSdir hb₀ hb₁
  let e (i : ι) (ξ : Space) := F i x₀ ξ
  have hel (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ C₀ 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hb₀ i 0 (by decide) x₀ ξ
  have heh (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ C₁ 0 := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using hb₁ i 0 (Nat.zero_le _) x₀ ξ
  have hsqrt (j : ℕ) (hj : j ≤ N) : 1 / Real.sqrt H ^ j ≤ H⁻¹ ^ (m + 5) := by
    have hs := Real.sqrt_pos.mpr hH
    have hs₁ : Real.sqrt H ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH₁⟩
    rw [inv_pow, one_div]
    apply inv_anti₀ (pow_pos hH _)
    calc
      H ^ (m + 5) = Real.sqrt H ^ N := by simp only [N, pow_mul, Real.sq_sqrt hH.le]
      _ ≤ Real.sqrt H ^ j := pow_le_pow_of_le_one hs.le hs₁ hj
  have hi : 1 ≤ H⁻¹ ^ (m + 5) := by simpa only [pow_zero, div_one] using hsqrt 0 (Nat.zero_le _)
  have hd (i : ι) (ξ : Space) (j : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ - e i ξ) x‖ ≤
        ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ) x‖ + ‖e i ξ‖ := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using norm_sub_le (F i x ξ) (e i ξ)
    | succ j =>
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le j))]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have hsub₀ (i : ι) (j : ℕ) (hj : j ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ - e i ξ) x‖ ≤ L₀ :=
    (hd i ξ j x).trans ((add_le_add (hb₀ i j hj x ξ) (hel i ξ)).trans (hsum C₀ hC₀ hj))
  have hsub₁ (i : ι) (j : ℕ) (hj : j ≤ N) (x ξ : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F i y ξ - e i ξ) x‖ ≤ L₁ * H⁻¹ ^ (m + 5) := by
    calc
      _ ≤ C₁ j / Real.sqrt H ^ j + C₁ 0 :=
        (hd i ξ j x).trans (add_le_add (hb₁ i j hj x ξ) (heh i ξ))
      _ ≤ C₁ j * H⁻¹ ^ (m + 5) + C₁ 0 * H⁻¹ ^ (m + 5) := by
        apply add_le_add _ (le_mul_of_one_le_right (hC₁ 0) hi)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hsqrt j hj) (hC₁ j)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hsum C₁ hC₁ hj) (pow_nonneg (inv_nonneg.mpr hH.le) _)
  have he₀ (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ L₀ :=
    (hel i ξ).trans ((le_add_of_nonneg_right (hC₀ 0)).trans (hsum C₀ hC₀ (by decide)))
  have he₁ (i : ι) (ξ : Space) : ‖e i ξ‖ ≤ L₁ * H⁻¹ ^ (m + 5) :=
    (heh i ξ).trans ((le_mul_of_one_le_right (hC₁ 0) hi).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hC₁ 0)).trans
        (hsum C₁ hC₁ (Nat.zero_le N))) (pow_nonneg (inv_nonneg.mpr hH.le) _)))
  exact exists_level_gap_shift_envelope_low_high hS hH hL₀ hL₁ m
    (fun i ξ ↦ (hF i ξ).sub contDiff_const) hSdir hsub₀ hsub₁ he₀ he₁

/-- Proof of Lemma 9.4: a fixed smooth periodic Hill profile in the squared radial variable has
cutoff moments uniform over the metric slices, the phase, and `0 < H ≤ 1`. `T₀` and `T₁` are bounds
on the low and stretched metric jets. Taking `k = 0, 1` supplies respectively the amplitude and its
covector increment after the change of variables `ξ ↦ H • ξ`. -/
theorem exists_uniform_level_gap_hill_covector_moments
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Function.Periodic (fun θ ↦ P (v, θ)) Real.pi)
    {u c T₀ T₁ : ℝ} (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    (hc : 0 < c) (hT₀ : 1 ≤ T₀) (hT₁ : 1 ≤ T₁)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S) (k m : ℕ) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      ∀ (g : Space → LevelMetric) (θ : ℝ), ContDiff ℝ ∞ g →
      (∀ x ∉ S, g x = g x₀) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (g x) ξ) →
      (∀ j ≤ 10 + k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ T₀ ^ j * T₀) →
      (∀ j ≤ 2 * (m + 5) + k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ T₁ ^ j * T₁ / Real.sqrt H ^ j) →
      let f (vs : List Space) (x ξ : Space) : ℂ :=
        (levelCutoffCovectorJet vs
          (fun q ↦ P (levelMetricSq (g q.1) q.2, θ)) (x, H • ξ) : ℝ)
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
          ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ E z) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  let R := Real.sqrt (max u 0 / c)
  have hu : u ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (le_max_right _ _) hc.le), mul_div_cancel₀ _ hc.ne']
    exact le_max_left _ _
  choose C₀ hC₀ h₀ using fun (j : ℕ) ↦ exists_norm_iteratedFDeriv_hill_covector_le
    hP hper hzero hc (Real.sqrt_nonneg _) hu hT₀ j k
  choose C₁ hC₁ h₁ using fun (j : ℕ) ↦ exists_norm_iteratedFDeriv_hill_covector_le
    hP hper hzero hc (Real.sqrt_nonneg _) hu hT₁ j k
  let ι := {vs : List Space | vs.length = k ∧ ∀ v ∈ vs, ‖v‖ ≤ 1}
  obtain ⟨L, D, hL, hD, hb⟩ := uniform_gap_spatial_envelope (ι := ι) hS x₀ m hC₀ hC₁
  refine ⟨L, D, hL, hD, ?_⟩
  intro H hH hH₁ g θ hg hext hell hlo hhi f
  let F : ι → Space → Space → ℂ := fun vs ↦ f vs
  let e (vs : ι) (ξ : Space) := F vs x₀ ξ
  let N := 2 * (m + 5)
  let p (q : Space × Space) := P (levelMetricSq (g q.1) q.2, θ)
  have hp : ContDiff ℝ ∞ p := hP.comp ((contDiff_levelMetricSq.comp
    ((hg.comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const)
  have hF (vs : ι) (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ F vs x ξ) :=
    Complex.ofRealCLM.contDiff.comp ((smooth_levelCutoffCovectorJet hp vs).comp
      (contDiff_id.prodMk contDiff_const))
  have hSdir (vs : ι) (ξ : Space) : tsupport (fun x ↦ F vs x ξ - e vs ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra ho
    apply hx
    exact sub_eq_zero.mpr (congrArg Complex.ofReal
      (level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hx₀ hp
        (fun y _ hy ↦ by dsimp [p]; rw [hext y hy]) vs x (H • ξ) ho))
  have hb₀ (vs : ι) (j : ℕ) (hj : j ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F vs y ξ) x‖ ≤ C₀ j := by
    have hjet (n : ℕ) (hn : n ≤ j + k) (y : Space) :
        ‖iteratedFDeriv ℝ n g y‖ ≤ T₀ ^ n * T₀ / (1 : ℝ) ^ n := by
      simpa only [one_pow, div_one] using hlo n (hn.trans (Nat.add_le_add_right hj k)) y
    have hb := h₀ j g 1 θ one_pos hg hell hjet vs vs.property.1 vs.property.2 x (H • ξ)
    simpa only [one_pow, div_one] using hb
  have hb₁ (vs : ι) (j : ℕ) (hj : j ≤ N) (x ξ : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ F vs y ξ) x‖ ≤ C₁ j / Real.sqrt H ^ j :=
    h₁ j g (Real.sqrt H) θ (Real.sqrt_pos.mpr hH) hg hell
      (fun (n : ℕ) (hn : n ≤ j + k) ↦ hhi n (le_trans hn (Nat.add_le_add_right hj k))) vs vs.property.1 vs.property.2 x (H • ξ)
  obtain ⟨E, hm, hn, hE, hi₀, hb₀, hi₁, hb₁⟩ := hb hH hH₁ F hF hSdir hb₀ hb₁
  exact ⟨E, hm, hn, fun vs hv hv' z ξ ↦ hE ⟨vs, hv, hv'⟩ z ξ, hi₀, hb₀, hi₁, hb₁⟩

private theorem level_gap_uniform_separated_mass_aux
    {H F G ρ M : ℝ} {n : ℕ} {z₁ z₂ : L²} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hG : 0 ≤ G) (hMpos : 0 ≤ M) (hM : M ≤ G)
    (hex : ∀ (E₁ E₂ : L² →L[ℂ] L²) (L : ℝ), 0 ≤ L →
      ‖E₁‖ ≤ L * H ^ n → ‖E₂‖ ≤ L * H ^ n →
      (Real.exp (-F) * (H ^ 2)⁻¹ * ‖E₁ (T z₁) - E₂ (T z₂)‖) ^ 2 ≤
        8 * (L * (1 + M)) ^ 2 * ρ) :
    Real.exp (-F) ^ 2 * (H ^ n) ^ 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ 16 * (1 + G) ^ 2 * ρ := by
  have hρ : 0 ≤ ρ := by
    have hz := hex 0 0 1 zero_le_one (by rw [norm_zero]; positivity) (by rw [norm_zero]; positivity)
    have hz₀ : 0 ≤ 8 * (1 * (1 + M)) ^ 2 * ρ := (sq_nonneg _).trans hz
    exact nonneg_of_mul_nonneg_right hz₀ (by positivity)
  refine (level_gap_rows_separated_sq_le (z := WithLp.toLp 2 (z₁, z₂)) (F := F)
    (Dext := 8 * (1 + G) ^ 2) (ρ := ρ) (N := n) hH ?_).trans_eq (by ring)
  intro θ hθ E₁ E₂ L hL hE₁ hE₂
  refine (scheduled_gap_separated_insertion_row_sq_le hH hH₁ hθ _ (hex E₁ E₂ L hL hE₁ hE₂)).trans ?_
  have hle := pow_le_pow_left₀ (show 0 ≤ L * (1 + M) by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) hL) 2
  have hc : 8 * (L * (1 + M)) ^ 2 ≤ (8 * (1 + G) ^ 2) * L ^ 2 :=
    (mul_le_mul_of_nonneg_left hle (by norm_num : 0 ≤ (8 : ℝ))).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right hc hρ

private theorem level_gap_uniform_hill_far_mass_aux
    {B : Fin 3 → ℝ × Space → ℝ} {a H F₀ F C M₀ M : ℝ}
    {K Δ : ℕ → ℝ} {levels : Finset ℕ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F) (hM₀ : 0 ≤ M₀) (hMpos : 0 ≤ M) (hM : M ≤ M₀)
    (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (b : Fin 3 → Sc) (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (s st U : Sc)
    (hm : 2 * (∫ x, projectedTransportDensity b x * japaneseBracket x) = M)
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • T (s.toLp 2 volume) ξ)) 2 volume)
    (hwt : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • T (st.toLp 2 volume) ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • T (U.toLp 2 volume) ξ) 2 volume) :
    let z₁ := (((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume
    let z₂ := (st + adjointSpatialDriftSlice b s).toLp 2 volume
    let X := annularTailX levels K Δ F₀ C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY levels K Δ F₀ C H (T (U.toLp 2 volume))
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 1 + 3)) *
      (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ 8 * (1 + M₀) ^ 2 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro z₁ z₂ X Y
  let mass := annularTailMass (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) (T (U.toLp 2 volume))
  have hmass := level_gap_lower_source_mass_le hH hH₁ b hb s st U
  change _ ≤ (1 + (2 * ∫ x, projectedTransportDensity b x * japaneseBracket x)) * H⁻¹ * mass at hmass
  rw [hm] at hmass
  have hz : ‖z₁‖ = H⁻¹ * ‖s.toLp 2 volume‖ := by
    have he : z₁ = (((H⁻¹ : ℝ) : ℂ) • s.toLp 2 volume : L²) :=
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  have hmass₀ : 0 ≤ mass := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hmass' : ‖z₁‖ + ‖z₂‖ ≤ (1 + M₀) * H⁻¹ * mass := by
    rw [hz]
    exact (le_add_of_nonneg_right (norm_nonneg (U.toLp 2 volume))).trans
      (hmass.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hM) (inv_nonneg.mpr hH.le)) hmass₀))
  have hsquare : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ≤ (1 + M₀) ^ 2 * H⁻¹ ^ 2 * mass ^ 2 := by
    calc
      _ ≤ (‖z₁‖ + ‖z₂‖) ^ 2 := by nlinarith only [mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂)]
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hmass' 2).trans_eq (by ring)
  exact physical_gap_hill_far_mass_le hH hsmall hF (sq_nonneg _) hΔ hw hwt hU
    (WithLp.toLp 2 (z₁, z₂)) hsquare

/-- Proof of Lemma 9.4: uniform projected and separated budgets for the two Hill rows, using actual
Schwartz displacement and transport velocity. Only the common drift moments (not the reference scale
or time schedule) enter the budgets. -/
theorem exists_uniform_level_gap_hill_row_mass_cost
    {K : ℕ → ℝ} {C δ M₀ : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    (hδ : 0 ≤ δ) (hM₀ : 0 ≤ M₀) {J : ℕ → ℝ} (hJ : ∀ j, 0 ≤ J j) :
    ∃ (Loc : ℕ → ℕ → ℝ) (Far : ℝ), (∀ i n, 0 ≤ Loc i n) ∧ 0 ≤ Far ∧
      ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) {h a : ℝ},
      0 < h → h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {B : Fin 3 → (ℝ × Space) → ℝ} {v : ScalarCoordinates 3 → ℂ},
      (∀ j, ContDiff ℝ ∞ (B j)) → ContDiff ℝ ∞ v →
      ∀ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B j (a, y) : ℂ)) →
      (∀ y, s y = v (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) →
      let H := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let n := levels.card
      (2 * ∫ x, projectedTransportDensity b x * japaneseBracket x) ≤ M₀ →
      (2 * ∫ x, projectedTransportDensity b x * japaneseBracket x ^ (2 * n + 14)) ≤
        J (2 * n + 13) * H ^ (-(((2 * n + 16 : ℕ) : ℝ) / 2)) →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let G := enlargedThresholdProjection (C / 2) H (K i)
      let z₁ := (((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume
      let z₂ := (st + adjointSpatialDriftSlice b s).toLp 2 volume
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      let ρ := H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G z₁‖ + ‖G z₂‖) ^ 2 ≤ Loc i n * ρ ∧
      Real.exp (-F) ^ 2 * (H ^ (2 * n + 20)) ^ 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ Far * ρ ∧
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (n + 1 + 3)) *
        (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ 8 * (1 + M₀) ^ 2 * ρ := by
  have hCp := zero_lt_one.trans_le hC
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  let d (i : ℕ) := K i / (2 * C) / 2
  have hd (i : ℕ) : 0 < d i := div_pos (div_pos (hKp i) (mul_pos two_pos hCp)) two_pos
  let V (i n : ℕ) := (d i)⁻¹ ^ (2 * n + 13) * J (2 * n + 13)
  refine ⟨fun i n ↦ 48 * (1 + M₀ ^ 2) + 24 * V i n ^ 2, 16 * (1 + M₀) ^ 2,
    fun i n ↦ by positivity, by positivity, ?_⟩
  intro A widths ht hA hs h a hh hh₁ ha hlog γ i B v hB hv b s st U hb hvs hst H levels n hM hmoment
    Δ F G z₁ z₂ X Y ρ
  have hHp : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  let M := 2 * ∫ x, projectedTransportDensity b x * japaneseBracket x
  have hDpos (x : Space) : 0 ≤ projectedTransportDensity b x :=
    mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hMpos : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun x ↦ mul_nonneg (hDpos x) (japaneseBracket_pos x).le)
  constructor
  · let m := 2 * n + 13
    let N := (d i)⁻¹ ^ m * (2 * ∫ x, projectedTransportDensity b x * japaneseBracket x ^ (m + 1)) * H ^ (n + 8)
    have hN : 0 ≤ N := mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hd i).le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun x ↦
        mul_nonneg (hDpos x) (pow_nonneg (japaneseBracket_pos x).le _)))) (pow_nonneg hHp.le _)
    have he : -(((2 * n + 16 : ℕ) : ℝ) / 2) = -((n + 8 : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_neg hHp.le, Real.rpow_natCast] at hmoment
    have hNV : N ≤ V i n := by
      change _ ≤ J m * (H ^ (n + 8))⁻¹ at hmoment
      calc
        _ ≤ (d i)⁻¹ ^ m * (J m * (H ^ (n + 8))⁻¹) * H ^ (n + 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmoment
            (pow_nonneg (inv_nonneg.mpr (hd i).le) _)) (pow_nonneg hHp.le _)
        _ = V i n := by
          change (d i)⁻¹ ^ m * (J m * (H ^ (n + 8))⁻¹) * H ^ (n + 8) = (d i)⁻¹ ^ m * J m
          rw [mul_assoc, mul_assoc (J m), inv_mul_cancel₀ (pow_ne_zero _ hHp.ne'), mul_one]
    have hc := (scheduled_gap_projected_transport_squared_cost ht hA hs hC hK hsep
      hh hh₁ hδ ha hlog γ i (n + 8) b s st (U.toLp 2 volume) hB hv hb hvs hst).2
    have hm : levels.card + 5 + (n + 8) = m := by change n + 5 + (n + 8) = 2 * n + 13; omega
    change _ ≤ (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) +
      24 * ((d i)⁻¹ ^ (levels.card + 5 + (n + 8)) *
        (2 * ∫ x, projectedTransportDensity b x * japaneseBracket x ^ (levels.card + 5 + (n + 8) + 1)) *
          H ^ (n + 8)) ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) at hc
    rw [hm] at hc
    have hnorm : ‖G z₁‖ = H⁻¹ * ‖G (s.toLp 2 volume)‖ := by
      have hz : z₁ = (((H⁻¹ : ℝ) : ℂ) • s.toLp 2 volume : L²) :=
        map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _
      rw [hz]
      dsimp only [G]
      rw [level_gap_projection_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hHp.le)]
    rw [hnorm]
    dsimp only [G]
    simp only [enlarged_threshold_projection_half_eq_annular]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _)) 2) (by positivity)).trans (hc.trans ?_)
    have hp : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hHp hH₁ (by norm_num)
    change (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) ≤ _
    have hq := Real.rpow_nonneg hHp.le (1 / 4 : ℝ)
    calc
      _ ≤ (48 * (1 + M₀ ^ 2) * H ^ (1 / 4 : ℝ) + 24 * V i n ^ 2 * H ^ (1 / 4 : ℝ)) *
          (X ^ 2 + Y ^ 2) := mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (pow_le_pow_left₀ hMpos hM 2)) (by norm_num)) hq)
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hNV 2) (by norm_num)) hp
            (sq_nonneg _) (by positivity))) (by positivity)
      _ = _ := by dsimp only [ρ]; ring
  · have hsmall : H ≤ Real.exp (-1) := by
      rw [← Real.log_le_log_iff hHp (Real.exp_pos _), Real.log_exp]
      rw [Real.log_inv] at hlog
      linarith only [hlog]
    have hF : γ * a ≤ F := by
      simpa only [F, smoothLevel_zero] using monotone_smoothLevel (γ := γ) (A := A)
        (show 0 ≤ δ / 32 by positivity) ht a (Nat.zero_le i)
    have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
    obtain ⟨hw, hwt, hU⟩ := level_gap_source_weighted_inputs_memLp (levels := levels) (K := K)
      (C := C) (F₀ := γ * a) hHp hlog (fun j ↦ (hΔ j).1)
      (memLp_bracket_fourier_toLp s) (Lp.memLp (T (st.toLp 2 volume))) (Lp.memLp (T (U.toLp 2 volume)))
    refine ⟨?_, ?_⟩
    · exact level_gap_uniform_separated_mass_aux
        (H := H) (F := F) (G := M₀) (ρ := ρ) (n := 2 * n + 20) (z₁ := z₁) (z₂ := z₂)
        hHp hH₁ hM₀ hMpos hM (fun E₁ E₂ L hL hE₁ hE₂ ↦ by
          simpa only [z₁, z₂, Complex.ofReal_inv] using (level_gap_inserted_row_exterior_sq
            (n := n) (show levels.card = n from rfl) hHp hsmall hF hL
            (fun j _ ↦ (hΔ j).2.2) b hb s st U E₁ E₂ hE₁ hE₂ hw hwt hU).2)
    · exact level_gap_uniform_hill_far_mass_aux (levels := levels) (K := K) (Δ := Δ)
        (C := C) (F₀ := γ * a) hHp hH₁ hsmall hF hM₀ hMpos hM
        (fun j _ ↦ (hΔ j).2.2) b hb s st U rfl hw hwt hU

private theorem level_gap_high_moment_power {H : ℝ} (hH : 0 < H) (n : ℕ) :
    H ^ (2 * (2 * (2 * n + 20)) + 5) * H⁻¹ ^ (2 * (2 * n + 20) + 5) =
      (H ^ (2 * n + 20)) ^ 2 := by
  let m := 2 * (2 * n + 20)
  change H ^ (2 * m + 5) * H⁻¹ ^ (m + 5) = _
  rw [show 2 * m + 5 = m + (m + 5) by omega, pow_add, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hH.ne', one_pow, mul_one]
  exact pow_mul' _ _ _

/-- Proof of Lemma 9.4: the transport commutator costs a uniform stage budget when its normalized
shift moments and the two Hill row mass budgets are uniform. The result constructs the divided
commutator, rather than assuming a bound on it. -/
theorem exists_uniform_level_gap_transport_commutator_cost
    {K : ℕ → ℝ} {C c₀ Far : ℝ} (hK : ∀ i, 0 < K i) (hC : 1 ≤ C)
    (hc₀ : 0 ≤ c₀) (hFar : 0 ≤ Far) {c : ℕ → ℝ} {Loc : ℕ → ℕ → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hLoc : ∀ i n, 0 ≤ Loc i n) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i n : ℕ) {V : ℝ → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
      {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {a F r ρ : ℝ},
      0 < H a → H a ≤ 1 → r ^ 2 ≤ 1 →
      ∀ {B : Fin 3 → ℝ × Space → ℝ} (b : Fin 3 → Sc),
      (∀ j y, b j y = (B j (a, y) : ℂ)) → ∀ (y₀ : Space) (E : Space → ℝ) (z : GapL²),
      let m := 2 * (2 * n + 20)
      let q := fun k l ↦ levelGapPhysicalAmplitude V S χ 0 g H θ y₀ k l a
      let d := levelScaledGraphDriftAmplitude B a (H a)
      let G := enlargedThresholdProjection C (H a) (K i)
      let M := fun p : Space × Space ↦ E p.1 * levelGapDriftDensity B a p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
      Measurable E → (∀ x, 0 ≤ E x) →
      (∀ k l, Measurable (Function.uncurry (q k l))) →
      (∀ k l x y, ‖q k l x y‖ ≤ E x) →
      (∀ k l x y y', ‖q k l x y - q k l x y'‖ ≤ H a * E x * ‖y - y'‖) →
      (∀ k l x y, q k l x y ≠ 0 → y ∈ annularBand (H a) (K i) C) →
      Integrable M (Σ.prod volume) → (∫ p, M p ∂(Σ.prod volume)) ≤ c₀ →
      Integrable (fun p ↦ (‖p.1‖ + ‖p.2‖) ^ (2 * m + 5) * M p) (Σ.prod volume) →
      (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * m + 5) * M p ∂(Σ.prod volume)) ≤ c m * (H a)⁻¹ ^ (m + 5) →
      Real.exp (-F) ^ 2 * H a ^ (1 / 2 : ℝ) * (‖G z.fst‖ + ‖G z.snd‖) ^ 2 ≤ Loc i n * ρ →
      Real.exp (-F) ^ 2 * (H a ^ (2 * n + 20)) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
      ∃ L : Fin 2 → Fin 2 → L² →L[ℂ] L²,
        (∀ k l (v : Sc), L k l (T (v.toLp 2)) =ᵐ[volume] fun x ↦ ((H a : ℝ) : ℂ)⁻¹ *
          (weylFourierOp Σ (q k l) (weylFourierOp volume d (𝓕 v : Sc)) x -
            weylFourierOp volume d (weylFourierOp Σ (q k l) (𝓕 v : Sc)) x)) ∧
        |(r ^ 2 * Real.exp (-2 * F) * H a ^ (1 / 2 : ℝ)) * inner ℝ z (levelGapWeylBlock L z)| ≤ D i n * ρ := by
  let P (i : ℕ) := (2 + 2 * C * K i) ^ 4
  let κ (i n : ℕ) := (K i / (2 * C))⁻¹ ^ (2 * (2 * (2 * n + 20)) + 5)
  have hP (i : ℕ) : 0 ≤ P i := by have := hK i; dsimp only [P]; positivity
  have hκ (i n : ℕ) : 0 ≤ κ i n := by
    have := hK i
    have := zero_lt_one.trans_le hC
    dsimp only [κ]
    positivity
  refine ⟨fun i n ↦ 4 * (P i * c₀) * Loc i n + 8 * (κ i n * P i * c (2 * (2 * n + 20))) * (Far / 2),
    fun i n ↦ by have := hP i; have := hκ i n; have := hc (2 * (2 * n + 20)); have := hLoc i n; positivity, ?_⟩
  intro i n V S χ g H θ a F r ρ hH hH₁ hr B b hb y₀ E z m q d G M hEm hE hqm hqb hlip hband
    hMi hM₀ hMn hMm hloc hfar
  obtain ⟨L, hL, hbound⟩ := exists_level_gap_actual_drift_block_quadratic_bound
    (V := V) (S₀ := S) (χ := χ) (g := g) (H := H) (θ := θ) (C := C) (K := K i)
    hH hH₁ (hK i) hC b hb y₀ hEm hE (2 * m + 5) hqm hqb hlip hband hMi hMn
  refine ⟨L, hL, ?_⟩
  let I₀ := ∫ p, M p ∂(Σ.prod volume)
  let I₁ := ∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * m + 5) * M p ∂(Σ.prod volume)
  have hM (p : Space × Space) : 0 ≤ M p := by
    have := hE p.1
    unfold M levelGapDriftDensity
    positivity
  have hI₀ : 0 ≤ I₀ := integral_nonneg hM
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun p ↦ mul_nonneg (by positivity) (hM p)
  have hhi : κ i n * P i * I₁ * (H a) ^ (2 * m + 5) ≤
      (κ i n * P i * c m) * ((H a) ^ (2 * n + 20)) ^ 2 := by
    have hpow := level_gap_high_moment_power hH n
    change H a ^ (2 * m + 5) * (H a)⁻¹ ^ (m + 5) = _ at hpow
    calc
      _ ≤ κ i n * P i * (c m * (H a)⁻¹ ^ (m + 5)) * H a ^ (2 * m + 5) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMm
          (mul_nonneg (hκ i n) (hP i))) (pow_nonneg hH.le _)
      _ = _ := by rw [← hpow]; ring
  have hf : Real.exp (-F) ^ 2 * (H a ^ (2 * n + 20)) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤
      2 * (Far / 2) * ρ := hfar.trans_eq (by ring)
  have he := level_gap_projected_separated_cost_le (E := Real.exp (-F) ^ 2)
    (B₀ := P i * I₀) (B₁ := κ i n * P i * I₁ * H a ^ (2 * m + 5))
    (by positivity) (Real.rpow_nonneg hH.le _) (Real.rpow_le_one hH.le hH₁ (by norm_num))
    (norm_nonneg _) (norm_nonneg _) (mul_nonneg (hP i) hI₀) (mul_le_mul_of_nonneg_left hM₀ (hP i))
    (by have := hκ i n; have := hP i; positivity) (by have := hκ i n; have := hP i; have := hc m; positivity)
    hhi (hbound z |>.trans_eq (by dsimp only [P, κ, m, I₀, I₁, G]; ring)) hloc hf
  have hexp : Real.exp (-2 * F) = Real.exp (-F) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 * Real.exp (-F) ^ 2 * H a ^ (1 / 2 : ℝ))]
  exact (mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hr)
    (abs_nonneg _)).trans he

/-- Proof of Lemma 9.4: the differentiated-weight row with the budget chosen before the centers,
transition lengths and scale, from the common profile moments and the projected/separated Hill row
mass budgets. -/
theorem exists_uniform_level_gap_differentiated_weight_cost
    {K : ℕ → ℝ} (hK : ∀ i, 0 < K i) {C γ δ c₀ Far : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hc₀ : 0 ≤ c₀) (hFar : 0 ≤ Far) {c : ℕ → ℝ} {Loc : ℕ → ℕ → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hLoc : ∀ i n, 0 ≤ Loc i n) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (A widths : ℕ → ℝ) (i n : ℕ) (a H : ℝ), 1 ≤ A i → 0 < H → H ≤ 1 →
      ∀ (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) (q : Fin 2 → Fin 2 → Space → Space → ℂ)
      (E : Space → ℝ) (z : GapL²) (ρ : ℝ),
      let m := 2 * (2 * n + 20)
      let F := smoothLevel γ (δ / 32) A widths i
      let r := levelRamp (A i) (Real.sqrt (A i))
      let G := enlargedThresholdProjection C H (K i)
      (∀ k l v, Q k l v =ᵐ[volume] weylFourierOp Σ (q k l) v) →
      (∀ k l, Measurable (Function.uncurry (q k l))) →
      (∀ k l x y, q k l x y ≠ 0 → y ∈ annularBand H (K i) C) →
      Measurable E → (∀ k l x y, ‖q k l x y‖ ≤ E x) →
      Integrable E Σ → (∫ x, E x ∂Σ) ≤ c₀ →
      Integrable (fun x ↦ ‖x‖ ^ (2 * m + 5) * E x) Σ →
      (∫ x, ‖x‖ ^ (2 * m + 5) * E x ∂Σ) ≤ c m * H⁻¹ ^ (m + 5) →
      Real.exp (-F a) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G z.fst‖ + ‖G z.snd‖) ^ 2 ≤ Loc i n * ρ →
      Real.exp (-F a) ^ 2 * (H ^ (2 * n + 20)) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
      let W' := (2 * r a * deriv r a - r a ^ 2 * (2 * deriv F a + δ / 2)) *
        (Real.exp (-2 * F a) * H ^ (1 / 2 : ℝ))
      |W' * inner ℝ z (levelGapWeylBlock Q z)| ≤ D i n * ρ := by
  obtain ⟨Dw, hDw, hd⟩ := exists_uniform_level_gap_weight_derivative_bound γ δ hδ
  let κ (i n : ℕ) := (K i / (2 * C))⁻¹ ^ (2 * (2 * (2 * n + 20)) + 5)
  have hκ (i n : ℕ) : 0 ≤ κ i n := by
    have := hK i
    have := zero_lt_one.trans_le hC
    dsimp only [κ]
    positivity
  refine ⟨fun i n ↦ Dw i * (4 * (c₀ / 2) * Loc i n +
      8 * (κ i n * c (2 * (2 * n + 20)) / 2) * (Far / 2)),
    fun i n ↦ by have := hDw i; have := hLoc i n; have := hκ i n; have := hc (2 * (2 * n + 20)); positivity, ?_⟩
  intro A widths i n a H hA hH hH₁ Q q E z ρ m F r G hQ hqm hband hEm hEb hEi hE₀ hEn hE₁ hl hf W'
  obtain ⟨B₀, B₁, hB₀, hB₀', hB₁, hB₁', hblock⟩ := level_gap_annular_block_pairing_le
    hH (hK i) hC m Q q hQ hqm hband hEm hEb hEi hE₀ hEn hE₁ z
  have hhi : B₁ ≤ (κ i n * c m / 2) * (H ^ (2 * n + 20)) ^ 2 :=
    hB₁'.trans_eq (by rw [← pow_mul']; dsimp only [κ, m]; ring)
  have hf' : Real.exp (-F a) ^ 2 * (H ^ (2 * n + 20)) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤
      2 * (Far / 2) * ρ := hf.trans_eq (by ring)
  have he := level_gap_projected_separated_cost_le (E := Real.exp (-F a) ^ 2)
    (by positivity) (Real.rpow_nonneg hH.le _) (Real.rpow_le_one hH.le hH₁ (by norm_num))
    (norm_nonneg _) (norm_nonneg _) hB₀ hB₀' hB₁
    (by have := hκ i n; have := hc m; positivity) hhi hblock hl hf'
  have hR : 1 ≤ Real.sqrt (A i) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA
  have hW : |W'| ≤ Dw i * (Real.exp (-2 * F a) * H ^ (1 / 2 : ℝ)) :=
    hd A widths i (Real.sqrt (A i)) a H hR hH.le
  have hexp : Real.exp (-2 * F a) = Real.exp (-F a) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hW
  rw [abs_mul]
  calc
    _ ≤ Dw i * (Real.exp (-F a) ^ 2 * H ^ (1 / 2 : ℝ)) * |inner ℝ z (levelGapWeylBlock Q z)| :=
      mul_le_mul_of_nonneg_right hW (abs_nonneg _)
    _ = Dw i * (Real.exp (-F a) ^ 2 * H ^ (1 / 2 : ℝ) * |inner ℝ z (levelGapWeylBlock Q z)|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (hDw i)).trans_eq (by ring)

/-- Proof of Lemma 9.4: one uniform Hill cutoff envelope controls both the amplitude and its
physical covector increment. For the three physical Hill kernels use the entries of
`levelGapProfiles` composed with `2π * sqrt` as `P`. The high moment at `m = 2 * (n + 3) + 5` is the
ordered-row moment with loss ten. -/
theorem exists_uniform_level_gap_hill_amplitude_bounds
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Function.Periodic (fun θ ↦ P (v, θ)) Real.pi)
    {u c T₀ T₁ : ℝ} (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    (hc : 0 < c) (hT₀ : 1 ≤ T₀) (hT₁ : 1 ≤ T₁)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S) (m : ℕ) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      ∀ (g : Space → LevelMetric) (θ : ℝ), ContDiff ℝ ∞ g →
      (∀ x ∉ S, g x = g x₀) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (g x) ξ) →
      (∀ j ≤ 11, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ T₀ ^ j * T₀) →
      (∀ j ≤ 2 * (m + 5) + 1, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ T₁ ^ j * T₁ / Real.sqrt H ^ j) →
      let f (x ξ : Space) : ℂ := (P (levelMetricSq (g x) (H • ξ), θ) : ℝ)
      let q := levelGapShiftAmplitude f (f x₀)
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧ (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * E z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  obtain ⟨L₀, D₀, hL₀, hD₀, h₀⟩ := exists_uniform_level_gap_hill_covector_moments
    hP hper hzero hc hT₀ hT₁ hS hx₀ 0 m
  obtain ⟨L₁, D₁, hL₁, hD₁, h₁⟩ := exists_uniform_level_gap_hill_covector_moments
    hP hper hzero hc hT₀ hT₁ hS hx₀ 1 m
  refine ⟨L₀ + L₁, D₀ + D₁, add_nonneg hL₀ hL₁, add_nonneg hD₀ hD₁, ?_⟩
  intro H hH hH₁ g θ hg hext hell hlo hhi f q
  obtain ⟨E₀, hm₀, hn₀, hb₀, hi₀, hEL₀, hi₀', hED₀⟩ := h₀ hH hH₁ g θ hg hext hell
    (fun j hj ↦ hlo j (by omega)) (fun j hj ↦ hhi j (by omega))
  obtain ⟨E₁, hm₁, hn₁, hb₁, hi₁, hEL₁, hi₁', hED₁⟩ := h₁ hH hH₁ g θ hg hext hell hlo hhi
  let p (x : Space × Space) := P (levelMetricSq (g x.1) x.2, θ)
  have hp : ContDiff ℝ ∞ p := hP.comp ((contDiff_levelMetricSq.comp
    ((hg.comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const)
  have heq (x ξ : Space) (hx : x ∉ S) : p (x, ξ) = p (x₀, ξ) := by dsimp [p]; rw [hext x hx]
  let E := fun z ↦ E₀ z + E₁ z
  refine ⟨E, hm₀.add hm₁, fun z ↦ add_nonneg (hn₀ z) (hn₁ z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z ξ
    exact (hb₀ [] rfl (by simp) z ξ).trans (le_add_of_nonneg_right (hn₁ z))
  · intro z ξ η
    refine (norm_level_gap_scaled_real_shift_amplitude_sub_le hS hp x₀ heq hH E₁
      (fun v hv z ξ ↦ hb₁ [v] rfl (by simpa using hv) z ξ) z η ξ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hn₀ z)) hH.le) (norm_nonneg _)
  · simpa only [E, add_mul, Pi.add_def] using hi₀.add hi₁
  · simpa only [E, add_mul, integral_add hi₀ hi₁] using add_le_add hEL₀ hEL₁
  · simpa only [E, add_mul, Pi.add_def] using hi₀'.add hi₁'
  · simpa only [E, add_mul, integral_add hi₀' hi₁'] using add_le_add hED₀ hED₁

/-- A unit transition really does cost an inverse spatial width, regardless
of the times at which the transition is used. The estimate is on the
unscaled profile, not on the final weighted row. -/
theorem inv_width_le_of_cutoff_deriv_bound
    {χ : ℝ → ℝ} {l u M : ℝ} (hlu : l < u) (hχ : ContDiff ℝ 1 χ)
    (hl : χ l = 0) (hu : χ u = 1) (hM : ∀ x ∈ Ioo l u, |deriv χ x| ≤ M) :
    (u - l)⁻¹ ≤ M := by
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope χ hlu hχ.continuous.continuousOn
    (hχ.differentiable one_ne_zero).differentiableOn
  rw [hu, hl, sub_zero, one_div] at he
  simpa only [he, abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlu.le))] using hM x hx

/-- Delaying cannot absorb a bare reciprocal scale: for any proposed
constant and start time it already exceeds that constant at a later time. -/
theorem exists_lt_inv_level_gap_scale_on_tail {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (B a₀ : ℝ) : ∃ a ≥ a₀, B < (sourceScheduleScale h δ a)⁻¹ := by
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let a := max a₀ ((Real.log h + Real.log M + 1) / δ)
  refine ⟨a, le_max_left _ _, (le_max_right 1 B).trans_lt ?_⟩
  have ha := (div_le_iff₀ hδ).mp (le_max_right a₀ ((Real.log h + Real.log M + 1) / δ))
  change M < (h * Real.exp (-δ * a))⁻¹
  rw [← Real.exp_log hh, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_log hM, Real.exp_lt_exp]
  linarith only [ha]

/-- Proof of Lemma 9.4: the slow Hill row has a budget fixed before all slice data, including the
time schedule and scale. Bounds on the slow symbol's jets and on its exterior value are inputs, not
a bound on the weighted error. -/
theorem exists_uniform_level_gap_slow_hill_cost
    {K : ℕ → ℝ} {C : ℝ} (hK : ∀ i, 0 < K i) (hC : 1 ≤ C)
    {U : Set Space} (hU : IsCompact U) {L : ℕ → ℝ} {D Loc Far : ℕ → ℕ → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hD : ∀ i n, 0 ≤ D i n)
    (hLoc : ∀ i n, 0 ≤ Loc i n) (hFar : ∀ i n, 0 ≤ Far i n) :
    ∃ Cost : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Cost i n) ∧
      ∀ (i n : ℕ) {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
      {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {t l u F r X Y : ℝ},
      0 < H t → H t ≤ 1 → r ^ 2 ≤ 1 → (∀ k ∉ Icc l u, χ k = 0) →
      (∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
        ξ ∈ annularBand (H t) (K i) C) →
      ∀ (y₀ : Space) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) (z : GapL²),
      let p := 2 * (n + 3) + 5
      let f (ij : Fin 2 × Fin 2) := levelGapSlowEntry S χ g H θ t ij.1 ij.2
      let q k j := levelGapShiftAmplitude (f (k,j)) (f (k,j) y₀)
      let G := enlargedThresholdProjection C (H t) (K i)
      let ρ := H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
      let w := Real.exp (-F) ^ 2 * H t ^ (1 / 2 : ℝ)
      (∀ ij, ContDiff ℝ ∞ (Function.uncurry (f ij))) →
      (∀ ij ξ, tsupport (fun y ↦ f ij y ξ - f ij y₀ ξ) ⊆ U) →
      (∀ ij j, j ≤ 10 → ∀ y ξ, ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤ L i) →
      (∀ ij j, j ≤ 2 * (p + 5) → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤ D i n * (H t)⁻¹ ^ (p + 5)) →
      (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ L i) → (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ D i n * (H t)⁻¹ ^ (p + 5)) →
      (∀ k j v, Q k j v =ᵐ[volume] weylFourierOp Σ (q k j) v) →
      w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc i n * ρ →
      w * H t ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far i n * ρ →
      |(r ^ 2 * Real.exp (-2 * F) * H t ^ (1 / 2 : ℝ)) *
        inner ℝ z (levelGapWeylBlock Q z)| ≤ Cost i n * ρ := by
  let p (n : ℕ) := 2 * (n + 3) + 5
  let I := ∫ s : Space, japaneseBracket s ^ (-4 : ℤ)
  have hI : 0 ≤ I := integral_nonneg fun x ↦ zpow_nonneg (japaneseBracket_pos x).le _
  let L' (i : ℕ) := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 U * L i * I + L i
  let D' (i n : ℕ) := 2 ^ (2 * p n + 5) * compactFourierDecayConstant (p n + 5) U * D i n * I + D i n
  refine ⟨fun i n ↦ 2 * L' i * Loc i n + (2 * (K i / (2 * C))⁻¹ ^ (2 * p n) * D' i n) * Far i n,
    fun i n ↦ ?_, ?_⟩
  · have := hL i
    have := hD i n
    have := hLoc i n
    have := hFar i n
    have := hK i
    have := zero_lt_one.trans_le hC
    unfold L' D' compactFourierDecayConstant
    positivity
  intro i n S χ g H θ t l u F r X Y hH hH₁ hr hχ hband y₀ Q z pp f q G ρ w
    hsf hs hlo hhi hel heh hQ hloc hfar
  simpa only [zero_mul, zero_add] using physical_gap_slow_hill_error_le_of_jets
    (F := F) (X := X) (Y := Y) (ε := 0) (hK i) hC (hL i) (hD i n) le_rfl n
    hU hH hH₁ hr hχ hband y₀ Q 0 z hsf hs hlo hhi hel heh hQ hloc hfar

/-- Proof of Lemma 9.4: the ordered Hill defect has a stage budget fixed before any schedule or
slice scale. The generator and cutoff moments have the same normalized high loss, which is paid only
once in each product. -/
theorem exists_uniform_level_gap_ordered_hill_cost
    {K : ℕ → ℝ} {C : ℝ} (hK : ∀ i, 0 < K i) (hC : 1 ≤ C)
    {L D Loc Far : ℕ → ℕ → ℝ} (hL : ∀ i n, 0 ≤ L i n) (hD : ∀ i n, 0 ≤ D i n)
    (hLoc : ∀ i n, 0 ≤ Loc i n) (hFar : ∀ i n, 0 ≤ Far i n) (loss : ℕ) :
    ∃ Cost : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Cost i n) ∧
      ∀ (i n : ℕ) {V : ℝ → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
      {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {t l u F r X Y : ℝ},
      0 < H t → H t ≤ 1 → r ^ 2 ≤ 1 → (∀ k ∉ Icc l u, χ k = 0) →
      (∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
        ξ ∈ annularBand (H t) (K i) C) →
      ∀ (y₀ : Space) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
        (Q Chi R : Fin 2 → Fin 2 → L² →L[ℂ] L²) (f : Fin 2 → Sc) (z Az AstarQz : GapL²)
        (p : Fin 4 → GapL²),
      let a := annularHillMatrixKernel (H t) (V (θ t)) g₀ g₁
      let W j := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V S χ j g H θ t) y₀
      let m := 4 * (n + 3) + loss
      let G := enlargedThresholdProjection C (H t) (K i)
      let ρ := H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
      let w := Real.exp (-F) ^ 2 * H t ^ (1 / 2 : ℝ)
      (∀ k j v, Q k j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 0).amplitude x ξ k j) v) →
      (∀ k j v, Chi k j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 1).amplitude x ξ k j) v) →
      (∀ k j v, R k j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 2).amplitude x ξ k j) v) →
      (∀ j k l, Measurable (Function.uncurry fun x ξ ↦ (W j).amplitude x ξ k l)) →
      (∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ k j x ξ, ‖a.amplitude x ξ k j‖ ≤ E x * (1 + H t * ‖ξ‖) ^ 2) ∧
        (∀ k j x ξ η, ‖a.amplitude x ξ k j - a.amplitude x η k j‖ ≤
          H t * E x * (1 + H t * ‖ξ‖ + H t * ‖η‖) ^ 2 * ‖ξ - η‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L i n ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D i n * H t ^ (-((m : ℝ) + loss) / 2)) →
      (∀ v k j, ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ x ξ, ‖(W v).amplitude x ξ k j‖ ≤ E x) ∧
        (∀ x ξ η, ‖(W v).amplitude x ξ k j - (W v).amplitude x η k j‖ ≤ H t * E x * ‖ξ - η‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L i n ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D i n * H t ^ (-((m : ℝ) + loss) / 2)) →
      (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
      (∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action (fun k ↦ f k) j) →
      (∀ j, (T (physicalGapRow AstarQz j) : L²) =ᵐ[volume]
        a.adjoint.action ((W 0).action (fun k ↦ f k)) j) →
      (∀ q k, (T (physicalGapRow (p q) k) : L²) =ᵐ[volume]
        (gapOrderedFactors a (W 0) (W 1) (W 2) q).1.principalProductAction
          (gapOrderedFactors a (W 0) (W 1) (W 2) q).2 (fun j ↦ f j) k) →
      w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc i n * ρ →
      w * H t ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far i n * ρ →
      |(r ^ 2 * Real.exp (-2 * F) * H t ^ (1 / 2 : ℝ)) * (H t)⁻¹ *
        (inner ℝ z (AstarQz - p 0) + inner ℝ z (levelGapWeylBlock Q Az - p 1) -
          inner ℝ z ((levelGapWeylBlock Chi).adjoint (levelGapWeylBlock Chi z) - p 2) -
          inner ℝ z ((levelGapWeylBlock R).adjoint (levelGapWeylBlock R z) - p 3))| ≤ Cost i n * ρ := by
  let J (i : ℕ) := (2 + 2 * C * K i) ^ 4
  let m (n : ℕ) := 4 * (n + 3) + loss
  refine ⟨fun i n ↦ 32 * J i * (2 * L i n * L i n) * Loc i n +
    (32 * J i * (K i / (2 * C))⁻¹ ^ m n * 2 ^ m n * (2 * L i n * D i n)) * Far i n, fun i n ↦ ?_, ?_⟩
  · have := hL i n
    have := hD i n
    have := hLoc i n
    have := hFar i n
    have := hK i
    have := zero_lt_one.trans_le hC
    dsimp only [J]
    positivity
  intro i n V S χ g H θ t l u F r X Y hH hH₁ hr hχ hband y₀ g₀ g₁ Q Chi R f z Az AstarQz p
    a W mm G ρ w hQ hChi hR hW hgen hprof hz hAz hstar hp hloc hfar
  simpa only [zero_mul, zero_add] using physical_gap_ordered_hill_error_le_of_kernel_moments
    (F := F) (X := X) (Y := Y) (ε := 0) (hK i) hC (hL i n) (hD i n) le_rfl n loss
    hH hH₁ hr hχ hband y₀ g₀ g₁ Q Chi R f z Az AstarQz p
    hQ hChi hR hW hgen hprof hz hAz hstar hp hloc hfar

end NLW
