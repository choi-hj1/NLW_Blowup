module

public import NLW.Scalar.LogBandFixedExtraction

public import NLW.Scalar.WeylSmoothJetApproximation
import NLW.Scalar.NarrowWindowComposition

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of angular logarithmic band tests -/

public section

namespace NLW

noncomputable section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator Topology

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- The angular frequency used in the logarithmic band sum. -/
@[expose] def logBandAngularFrequency {X : Type*} (B : X → Space →L[ℝ] Space)
    (H : ℝ) (x : X) (z : Space) : ℝ :=
  Real.sqrt (H ^ 2 + ⟪z, B x z⟫_ℝ)

/-- The telescoped test with its edge, logarithmic coordinate, and unit
covector evaluated in the actual metric. -/
@[expose] def logBandAngularFixedSymbol {X : Type*} (B : X → Space →L[ℝ] Space)
    (F φ : ℝ → ℝ) (a n w H : ℝ) (Q : X × Space → Mat₂)
    (x : X) (z : Space) : Mat₂ :=
  let k := logBandAngularFrequency B H x z
  (F ((k - n) / w) * φ (k / (Real.log (1 / H) / a))) •
    Q (x, (Real.sqrt ⟪z, B x z⟫_ℝ)⁻¹ • z)

/-- The original angular band sum is uniformly close to the fixed test
before the metric in the unit covector is changed. The zero covector
lies below every contributing edge. -/
theorem norm_logBandAngularSymbol_sub_fixed_le {X : Type*} {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    {F φ : ℝ → ℝ} {H d b A P D c : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (h₀ : ∀ u, 0 ≤ F u) (h₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hstart : ∀ j ≥ J, 1 ≤ n j - w j) (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 2)
    (hgap : ∀ j ≥ J, n (j + 1) - n j + (w j + w (j + 1)) ≤ d * n j)
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφ : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ P * |u - v|) (hP : 0 ≤ P)
    (B : X → Space →L[ℝ] Space) (hc : 0 < c)
    (x : X) (z : Space) (hEll : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B x v⟫_ℝ)
    (Q : X × Space → Mat₂) (hQ : ∀ ζ, ‖Q (x, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ ζ ζ', ‖Q (x, ζ) - Q (x, ζ')‖ ≤ D * ‖ζ - ζ'‖) (hD : 0 ≤ D) :
    ‖logBandMatrixSymbol hn ha J F φ w H (logBandAngularFrequency B H x z) x z Q -
      logBandAngularFixedSymbol B F φ a (n J) (w J) H Q x z‖ ≤
      D * c⁻¹ * (d + 2 * H ^ 2 / (n J) ^ 2) + A * P * (2 * b * d) := by
  have hnJ : 0 < n J := by linarith only [hstart J le_rfl, hw J]
  by_cases hz : z = 0
  · subst z
    have hk : logBandAngularFrequency B H x 0 = H := by
      simp [logBandAngularFrequency, Real.sqrt_sq hH.le]
    obtain ⟨hs, he⟩ :=
      logBandMatrixSymbol_zero_covector hn ha F φ H x Q hH₁.le hw hstart hl
    simp only [logBandAngularFixedSymbol, hk, hs, he, zero_mul, zero_smul, sub_zero, norm_zero]
    positivity
  · let r := Real.sqrt ⟪z, B x z⟫_ℝ
    have hq : 0 ≤ ⟪z, B x z⟫_ℝ :=
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hEll z)
    have hr₂ : r ^ 2 = ⟪z, B x z⟫_ℝ := Real.sq_sqrt hq
    have hcr : c * ‖z‖ ≤ r := by
      have h := Real.sqrt_le_sqrt (hEll z)
      rwa [← mul_pow, Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg _))] at h
    have hr₀ : 0 < r := (mul_pos hc (norm_pos_iff.mpr hz)).trans_le hcr
    have hzr : ‖z‖ ≤ c⁻¹ * r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hcr
    have hk₂ : logBandAngularFrequency B H x z ^ 2 = H ^ 2 + r ^ 2 := by
      rw [logBandAngularFrequency, Real.sq_sqrt (add_nonneg (sq_nonneg _) hq), hr₂]
    exact norm_logBandMatrixSymbol_sub_le hn ha J hH hH₁ h₀ h₁ hl hr hw hw₁ ho hnJ
      hd hd₁ hgap hb hb' hφ hφ₁ hφLip hP (Real.sqrt_nonneg _) hr₀ hk₂ x z
      (inv_nonneg.mpr hc.le) hzr Q hQ hA hQLip hD

/-- With the same actual metric in both symbols, the pointwise band error
and the semiclassical quantization error multiply the integrated energy. -/
theorem exists_norm_integral_logBandAngular_sub_fixed_le
    {T X : Type*} [MeasurableSpace T] {τ : Measure T}
    {K : Set Space} (hK : IsCompact K) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A P D c : ℝ}
    (h₀ : ∀ u, 0 ≤ F u) (h₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφ : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ P * |u - v|) (hP : 0 ≤ P)
    (B : T → X → Space →L[ℝ] Space) (hc : 0 < c) (x : T → Space → X)
    (hEll : ∀ t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B t (x t y) v⟫_ℝ)
    (Q : X × Space → Mat₂) (hQ : ∀ t y ζ, ‖Q (x t y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ t y ζ ζ', ‖Q (x t y, ζ) - Q (x t y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ (J : ℕ) {d h E : ℝ}, 0 ≤ d → d ≤ 1 / 2 →
      (∀ j ≥ J, w j ≤ 1) → (∀ j ≥ J, 1 ≤ n j - w j) →
      (∀ j ≥ J, n (j + 1) - n j + (w j + w (j + 1)) ≤ d * n j) →
      0 ≤ h → h < 1 → ∀ (H : T → ℝ) (Z : T → PairL²) (y₀ : Space),
      (∀ t, 0 < H t) → (∀ t, H t ≤ h) →
      let q := fun t y z ↦ logBandMatrixSymbol hn ha J F φ w (H t)
        (logBandAngularFrequency (B t) (H t) (x t y) z) (x t y) z Q
      let p := fun t y z ↦ logBandAngularFixedSymbol (B t) F φ a (n J) (w J) (H t) Q (x t y) z
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q t v.1 v.2 i j)) →
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ p t v.1 v.2 i j)) →
      (∀ t, ∀ r ≤ 10, ∀ v i j,
        ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ q t s.1 s.2 i j) v‖ ≤
          L₁ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ r ≤ 10, ∀ v i j,
        ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ p t s.1 s.2 i j) v‖ ≤
          L₂ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ y ∉ K, ∀ z, q t y z = q t y₀ z) →
      (∀ t, ∀ y ∉ K, ∀ z, p t y z = p t y₀ z) →
      Integrable (fun t ↦ ‖Z t‖ ^ 2) τ → (∫ t, ‖Z t‖ ^ 2 ∂τ) ≤ E →
      Integrable (fun t ↦ narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t)) τ →
      Integrable (fun t ↦ narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t)) τ →
      ‖(∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂τ) -
        (∫ t, narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t) ∂τ)‖ ≤
        C * E * (d + h ^ (1 - 1 / 100 : ℝ) + h ^ 2 / (n J) ^ 2) := by
  obtain ⟨C₀, hC₀, hW⟩ := exists_norm_narrowWindowWeylPairing_sub_le hK hL₁ hL₂
  let C := max (D * c⁻¹ + A * P * (2 * b)) (max (2 * (D * c⁻¹)) C₀)
  have hC : 0 ≤ C := hC₀.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro J d h E hd hd₁ hw₁ hstart hgap hh₀ hh H Z y₀ hH hHh q p hq hp hqjet hpjet
    hqe hpe hZ hE hqi hpi
  have hC₁ : D * c⁻¹ + A * P * (2 * b) ≤ C := le_max_left _ _
  have hC₂ : 2 * (D * c⁻¹) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : C₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let M := C * (d + h ^ (1 - 1 / 100 : ℝ) + h ^ 2 / (n J) ^ 2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  suffices herr :
      ‖(∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂τ) -
        (∫ t, narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t) ∂τ)‖ ≤ M * E by
    exact herr.trans_eq (by dsimp only [M]; ring)
  apply norm_integral_narrowWindowWeylPairing_sub_le hM hZ hE hqi hpi
  refine .of_forall fun t ↦ ?_
  let e := D * c⁻¹ * (d + 2 * (H t) ^ 2 / (n J) ^ 2) + A * P * (2 * b * d)
  have hs (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q t y z - p t y z)‖ ≤ e := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact norm_logBandAngularSymbol_sub_fixed_le hn ha J (hH t) ((hHh t).trans_lt hh)
      h₀ h₁ hl hr hw hw₁ ho hstart hd hd₁ hgap hb hb' hφ hφ₁ hφLip hP
      (B t) hc (x t y) z (hEll t y) Q (hQ t y) hA (hQLip t y) hD
  refine (hW (hH t) (hq t) (hp t) (hqjet t) (hpjet t) (hqe t) (hpe t) hs (Z t)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hpow : H t ^ (1 - 1 / 100 : ℝ) ≤ h ^ (1 - 1 / 100 : ℝ) :=
    Real.rpow_le_rpow (hH t).le (hHh t) (by norm_num)
  have hsq : (H t) ^ 2 / (n J) ^ 2 ≤ h ^ 2 / (n J) ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hH t).le (hHh t) _) (sq_nonneg _)
  calc
    e + C₀ * H t ^ (1 - 1 / 100 : ℝ) =
      (D * c⁻¹ + A * P * (2 * b)) * d + C₀ * H t ^ (1 - 1 / 100 : ℝ) +
        (2 * (D * c⁻¹)) * ((H t) ^ 2 / (n J) ^ 2) := by dsimp only [e]; ring
    _ ≤ C * d + C * h ^ (1 - 1 / 100 : ℝ) + C * (h ^ 2 / (n J) ^ 2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ hd)
        (mul_le_mul hC₃ hpow (Real.rpow_nonneg (hH t).le _) hC))
        (mul_le_mul hC₂ hsq (by positivity) hC)
    _ = M := by dsimp only [M]; ring

open scoped FourierTransform ComplexConjugate Matrix

/-- The angular row formula retains the frozen exterior value as a zero-shift
term. The compact part has radian shift density with the
spatial Jacobian `(2 * π)⁻³` in dimension three. -/
theorem narrowWindow_fourier_row_eq_radian (q : Space → Space → Mat₂) (y₀ : Space)
    (H : ℝ) (u : PairL²) (i : Fin 2) (ξ : Space) :
    let a := fun y z ↦ q y z - q y₀ z
    let v := fun (j : Fin 2) (η : Space) ↦ (𝓕 (u j) : Lp ℂ 2 volume) η
    windowMatrixWeylFourierRow (fun i j l z ↦ windowMatrixSpatialFourier a z i j l)
      (q y₀) (2 * Real.pi * H) u i ξ =
      ∑ j, ((∫ l : Space, ((2 * Real.pi) ^ 3)⁻¹ •
          (angularFourier (fun y ↦ a y (H • ((2 * Real.pi) • ξ - (1 / 2 : ℝ) • l)) i j) l *
            v j ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ - l)))) +
        q y₀ ((2 * Real.pi * H) • ξ) i j * v j ξ) := by
  intro a v
  rw [narrowWindow_fourier_row_eq]
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [integral_radianWeyl_midpoint
    (fun z y ↦ a y (H • z) i j) (fun z ↦ v j ((2 * Real.pi)⁻¹ • z))]
  have hc : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul]
  simp_rw [mul_comm H (2 * Real.pi)]
  change _ = weylFourierOp volume
    (scaledWeylAmplitude (fun l z ↦ windowMatrixSpatialFourier a z i j l)
      (2 * Real.pi * H)) (v j) ξ
  rw [weylFourierOp_scaled_volume_eq, show (2 * Real.pi * H) / 2 = Real.pi * H by ring]

/-- The physical Fourier density contracts with the four scalar polarization
kernels using the transpose of the matrix density in each trace. -/
theorem logBand_fourier_kernel_polarizations (q : Space → Space → Mat₂)
    (H : ℝ) (u : PairL²) (ξ η : Space) :
    let v (x : Space) (j : Fin 2) := (𝓕 (u j) : Lp ℂ 2 volume) x
    let m : Mat₂ := fun i j ↦
      windowMatrixSpatialFourier q ((Real.pi * H) • (ξ + η)) i j (ξ - η)
    (∑ i, ∑ j, conj (v ξ i) * m i j * v η j) =
      ∑ k : Fin 4, Matrix.trace (m.transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (![v η 0 * conj (v ξ 0), v η 1 * conj (v ξ 1),
          (v η 0 + v η 1) * conj (v ξ 0 + v ξ 1),
          (v η 0 + Complex.I * v η 1) * conj (v ξ 0 + Complex.I * v ξ 1)] :
          Fin 4 → ℂ) k := by
  intro v m
  exact sum_trace_transpose_weyl_polarizations m (v η) (v ξ)

/-- The transpose in the polarization identity affects even Hermitian
matrix tests with a purely imaginary off-diagonal. -/
theorem logBand_polarization_transpose_obstruction :
    let q : Mat₂ := !![0, -Complex.I; Complex.I, 0]
    let d : Fin 4 → ℝ := ![1, 1, 2, 0]
    Matrix.trace (q * weylPolarizationMatrix d) = -2 ∧
      Matrix.trace (q.transpose * weylPolarizationMatrix d) = 2 := by
  intro q d
  constructor <;> apply Complex.ext <;>
    norm_num [q, d, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ,
      weylPolarizationMatrix, Complex.mul_re, Complex.mul_im]

/-- The squared direction cutoff disappears below the fixed edge by
frequency separation. The spatial cutoff and the limiting normalization
metric still occur in the resulting symbol. -/
theorem logBand_fixed_remove_squared_direction_cutoff {X : Type*}
    (B Blim : X × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {c n w R M : ℝ} (Q : X × Space × Space → ℂ)
    (p : X) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ y : Space)
    (hc : 0 < c) (hEll : ∀ d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p, y) d⟫_ℝ)
    (hM : 0 ≤ M) (hupper : ⟪ξ, B (p, y) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : H * Real.sqrt (1 + M * R ^ 2) ≤ n - w) :
    let k := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    let d := ‖ξ‖⁻¹ • ξ
    compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (logBandSmoothCompactTest Blim F φ c n w Q) p H N ξ y =
      (χ y : ℂ) * ((F ((k - n) / w) * φ (k / N) : ℝ) : ℂ) *
        Q (p, y, (Real.sqrt ⟪d, Blim (p, y) d⟫_ℝ)⁻¹ • d) := by
  exact compactWeylTestWithDirection_logBandSmoothCompactTest_plateau B Blim
    (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2) F φ Q p hH hN ξ y hc hEll hM hupper
    (by simp [hρ₀]) (fun ξ hξ ↦ by simp [hρ₁ ξ hξ]) hw hFl hscale

/-- Metric normalization is invariant under positive radial rescaling. -/
theorem logBand_metric_unit_direction {B : Space →L[ℝ] Space} {z : Space}
    (hz : z ≠ 0) :
    (Real.sqrt ⟪z, B z⟫_ℝ)⁻¹ • z =
      (Real.sqrt ⟪‖z‖⁻¹ • z, B (‖z‖⁻¹ • z)⟫_ℝ)⁻¹ • (‖z‖⁻¹ • z) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h₁ : ⟪‖z‖⁻¹ • z, B (‖z‖⁻¹ • z)⟫_ℝ =
      (‖z‖⁻¹) ^ 2 * ⟪z, B z⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h₁, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hzn.le), smul_smul,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hzn.ne', mul_one]

/-- A change of metric in the fixed unit covector costs its operator-norm
difference. The edge and profile weights still use the actual metric. -/
theorem norm_logBandAngularFixedSymbol_sub_normalization_le {X : Type*}
    (B B' : X → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (a n w H : ℝ)
    (Q : X × Space → Mat₂) (x : X) (z : Space)
    {D c : ℝ} (hD : 0 ≤ D) (hc : 0 < c)
    (hB : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B x v⟫_ℝ)
    (hB' : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B' x v⟫_ℝ)
    (hF : ∀ u, |F u| ≤ 1) (hφ : ∀ u, |φ u| ≤ 1)
    (hQ : ∀ v v', ‖Q (x, v) - Q (x, v')‖ ≤ D * ‖v - v'‖) :
    let k := logBandAngularFrequency B H x z
    ‖logBandAngularFixedSymbol B F φ a n w H Q x z -
      (F ((k - n) / w) * φ (k / (Real.log (1 / H) / a))) •
        Q (x, (Real.sqrt ⟪z, B' x z⟫_ℝ)⁻¹ • z)‖ ≤
      D * (‖B x - B' x‖ / (2 * c ^ 3)) := by
  intro k
  change ‖(F ((k - n) / w) * φ (k / (Real.log (1 / H) / a))) •
    Q (x, (Real.sqrt ⟪z, B x z⟫_ℝ)⁻¹ • z) - _‖ ≤ _
  by_cases hz : z = 0
  · subst z
    simp only [smul_zero, sub_self, norm_zero]
    positivity
  · let v := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      rw [show v = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hpos (M : Space →L[ℝ] Space)
        (hM : ∀ d, c ^ 2 * ‖d‖ ^ 2 ≤ ⟪d, M d⟫_ℝ) (d : Space) :
        0 ≤ ⟪d, M d⟫_ℝ := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hM d)
    have hroot (M : Space →L[ℝ] Space)
        (hM : ∀ d, c ^ 2 * ‖d‖ ^ 2 ≤ ⟪d, M d⟫_ℝ) :
        c ≤ Real.sqrt ⟪v, M v⟫_ℝ := by
      have he := hM v
      rw [hv, one_pow, mul_one] at he
      simpa only [Real.sqrt_sq hc.le] using Real.sqrt_le_sqrt he
    have hd : |(Real.sqrt ⟪v, B x v⟫_ℝ) ^ 2 - (Real.sqrt ⟪v, B' x v⟫_ℝ) ^ 2| ≤
        ‖B x - B' x‖ := by
      rw [Real.sq_sqrt (hpos (B x) hB v), Real.sq_sqrt (hpos (B' x) hB' v),
        ← inner_sub_right]
      change ‖⟪v, (B x - B' x) v⟫_ℝ‖ ≤ _
      calc
        _ ≤ ‖v‖ * ‖(B x - B' x) v‖ := norm_inner_le_norm _ _
        _ ≤ _ := by simpa only [hv, one_mul, mul_one] using (B x - B' x).le_opNorm v
    rw [logBand_metric_unit_direction (B := B x) hz,
      logBand_metric_unit_direction (B := B' x) hz]
    exact norm_logBand_fixed_metric_replacement_le Q x hQ hD (hF _) (hφ _)
      hv.le hc (hroot (B x) hB) (hroot (B' x) hB') hd

/-- An eighth-order ambient jet approximation gives an error of size
`C * δ * E` for the sum of the four complex Weyl probes. -/
theorem exists_bound_sub_polarizedCompactWeylPairing_smoothTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (Q Q' : WeylTestAmbient → Mat₂) {δ E : ℝ},
      0 ≤ δ →
      let f := fun (M : WeylTestAmbient → Mat₂) (j : Fin 4) x ↦
        Matrix.trace (M x * weylPolarizationMatrix (Pi.single j 1))
      (∀ j, ContDiff ℝ ∞ (fun x ↦ (f Q j x).re)) →
      (∀ j, ContDiff ℝ ∞ (fun x ↦ (f Q' j x).re)) →
      (∀ j, ContDiff ℝ ∞ (fun x ↦ (f Q j x).im)) →
      (∀ j, ContDiff ℝ ∞ (fun x ↦ (f Q' j x).im)) →
      (∀ j, ∀ k ≤ 8, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ k (fun y ↦ (f Q j y).re) x -
          iteratedFDeriv ℝ k (fun y ↦ (f Q' j y).re) x‖ ≤ δ) →
      (∀ j, ∀ k ≤ 8, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ k (fun y ↦ (f Q j y).im) x -
          iteratedFDeriv ℝ k (fun y ↦ (f Q' j y).im) x‖ ≤ δ) →
      ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : Fin 4 → T × Space → ℂ}, (∀ j, Measurable (u j)) →
      (∀ j, MemLp (u j) 2 (τ.prod volume)) →
      (∑ j, lpNorm (u j) 2 (τ.prod volume) ^ 2) ≤ E →
      ‖polarizedCompactWeylPairing τ B χ ρ Q p H N u -
        polarizedCompactWeylPairing τ B χ ρ Q' p H N u‖ ≤ C * δ * E := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_sub_evaluatedWeylPairing_smoothTest
    (τ := τ) hS hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨2 * C, by positivity, ?_⟩
  intro Q Q' δ E hδ f hR hR' hI hI' hdR hdI p H N hp hpA hHm hH hNm hN u hu hu₂ hE
  let eval := fun j q ↦ evaluatedWeylPairing τ B χ ρ q p H N (u j)
  let g := fun (M : WeylTestAmbient → Mat₂) j ↦
    Complex.mk (eval j (fun x ↦ (f M j x).re)) (eval j (fun x ↦ (f M j x).im))
  change ‖(∑ j, g Q j) - ∑ j, g Q' j‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcomponent (j : Fin 4) :
      ‖g Q j - g Q' j‖ ≤ (2 * C) * δ * lpNorm (u j) 2 (τ.prod volume) ^ 2 := by
    have hRj := hbound _ _ (hR j) (hR' j) δ hδ (hdR j) hp hpA hHm hH hNm hN (hu j) (hu₂ j)
    have hIj := hbound _ _ (hI j) (hI' j) δ hδ (hdI j) hp hpA hHm hH hNm hN (hu j) (hu₂ j)
    change ‖eval j (fun x ↦ (f Q j x).re) - eval j (fun x ↦ (f Q' j x).re)‖ ≤ _ at hRj
    change ‖eval j (fun x ↦ (f Q j x).im) - eval j (fun x ↦ (f Q' j x).im)‖ ≤ _ at hIj
    let z := g Q j - g Q' j
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    calc
      ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := by
        calc
          ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := congrArg norm hz
          _ ≤ _ := by simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real] using
            norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      _ ≤ _ := (add_le_add hRj hIj).trans_eq (by ring)
  calc
    _ ≤ ∑ j, (2 * C) * δ * lpNorm (u j) 2 (τ.prod volume) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hcomponent j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- The integrated cost of changing only the normalization metric consists
of the uniform metric error and the semiclassical quantization error. -/
theorem exists_norm_integral_logBandAngular_fixed_sub_normalization_le
    {T X : Type*} [MeasurableSpace T] {τ : Measure T}
    {K : Set Space} (hK : IsCompact K) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (B B' : T → X → Space →L[ℝ] Space) (x : T → Space → X)
    (F φ : ℝ → ℝ) (a n w : ℝ) (Q : X × Space → Mat₂) {D c : ℝ}
    (hD : 0 ≤ D) (hc : 0 < c)
    (hB : ∀ t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B t (x t y) v⟫_ℝ)
    (hB' : ∀ t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B' t (x t y) v⟫_ℝ)
    (hF : ∀ u, |F u| ≤ 1) (hφ : ∀ u, |φ u| ≤ 1)
    (hQ : ∀ t y v v', ‖Q (x t y, v) - Q (x t y, v')‖ ≤ D * ‖v - v'‖) :
    ∃ C ≥ (0 : ℝ), ∀ {h ε E : ℝ}, 0 ≤ ε → ∀
      (H : T → ℝ) (Z : T → PairL²) (y₀ : Space),
      0 ≤ h → (∀ t, 0 < H t) → (∀ t, H t ≤ h) →
      (∀ t y, ‖B t (x t y) - B' t (x t y)‖ ≤ ε) →
      let q := fun t y z ↦ logBandAngularFixedSymbol (B t) F φ a n w (H t) Q (x t y) z
      let p := fun t y z ↦
        let k := logBandAngularFrequency (B t) (H t) (x t y) z
        (F ((k - n) / w) * φ (k / (Real.log (1 / H t) / a))) •
          Q (x t y, (Real.sqrt ⟪z, B' t (x t y) z⟫_ℝ)⁻¹ • z)
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q t v.1 v.2 i j)) →
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ p t v.1 v.2 i j)) →
      (∀ t, ∀ r ≤ 10, ∀ v i j,
        ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ q t s.1 s.2 i j) v‖ ≤
          L₁ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ r ≤ 10, ∀ v i j,
        ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ p t s.1 s.2 i j) v‖ ≤
          L₂ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ y ∉ K, ∀ z, q t y z = q t y₀ z) →
      (∀ t, ∀ y ∉ K, ∀ z, p t y z = p t y₀ z) →
      Integrable (fun t ↦ ‖Z t‖ ^ 2) τ → (∫ t, ‖Z t‖ ^ 2 ∂τ) ≤ E →
      Integrable (fun t ↦ narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t)) τ →
      Integrable (fun t ↦ narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t)) τ →
      ‖(∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂τ) -
        (∫ t, narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t) ∂τ)‖ ≤
        (D * (ε / (2 * c ^ 3)) + C * h ^ (1 - 1 / 100 : ℝ)) * E := by
  obtain ⟨C, hC, hW⟩ := exists_norm_narrowWindowWeylPairing_sub_le hK hL₁ hL₂
  refine ⟨C, hC, ?_⟩
  intro h ε E hε H Z y₀ hh hH hHh hdiff q p hq hp hqjet hpjet hqe hpe hZ hE hqi hpi
  have hM : 0 ≤ D * (ε / (2 * c ^ 3)) + C * h ^ (1 - 1 / 100 : ℝ) :=
    add_nonneg (mul_nonneg hD (div_nonneg hε (by positivity)))
      (mul_nonneg hC (Real.rpow_nonneg hh _))
  apply norm_integral_narrowWindowWeylPairing_sub_le hM hZ hE hqi hpi
  refine .of_forall fun t ↦ ?_
  have hs (y z : Space) :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q t y z - p t y z)‖ ≤ D * (ε / (2 * c ^ 3)) := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (norm_logBandAngularFixedSymbol_sub_normalization_le (B t) (B' t)
      F φ a n w (H t) Q (x t y) z hD hc (hB t y) (hB' t y) hF hφ (hQ t y)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdiff t y) (by positivity)) hD)
  refine (hW (hH t) (hq t) (hp t) (hqjet t) (hpjet t) (hqe t) (hpe t) hs (Z t)).trans ?_
  have hpow : H t ^ (1 - 1 / 100 : ℝ) ≤ h ^ (1 - 1 / 100 : ℝ) :=
    Real.rpow_le_rpow (hH t).le (hHh t) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC)) (sq_nonneg _)

/-- Inserting a spatial plateau in the test vector of a bounded Weyl action
costs the product of the action norm and the norm of the spatial complement. -/
theorem tendsto_logBand_spatial_plateau_pairing_error
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {u v : ℕ → T → G} {χ : G →L[ℂ] G}
    (hu : ∀ m, MemLp (u m) 2 τ) (hv : ∀ m, MemLp (v m) 2 τ)
    {M : ℝ} (hvM : ∀ m, lpNorm (v m) 2 τ ≤ M)
    (hχ : Tendsto (fun m ↦ lpNorm (fun t ↦ u m t - χ (u m t)) 2 τ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ t, ⟪u m t - χ (u m t), v m t⟫_ℂ ∂τ) atTop (𝓝 0) := by
  have huχ (m : ℕ) : MemLp (fun t ↦ u m t - χ (u m t)) 2 τ :=
    (hu m).sub (χ.comp_memLp' (hu m))
  have hb (m : ℕ) :
      ‖∫ t, ⟪u m t - χ (u m t), v m t⟫_ℂ ∂τ‖ ≤
        lpNorm (fun t ↦ u m t - χ (u m t)) 2 τ * M := by
    let f := fun t ↦ u m t - χ (u m t)
    have he : inner ℂ ((huχ m).toLp f) ((hv m).toLp (v m)) =
        ∫ t, ⟪f t, v m t⟫_ℂ ∂τ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(huχ m).coeFn_toLp, (hv m).coeFn_toLp] with t ht hs
      rw [ht, hs]
    rw [← he]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [Lp.norm_toLp f (huχ m), Lp.norm_toLp (v m) (hv m), toReal_eLpNorm, toReal_eLpNorm]
    exact mul_le_mul_of_nonneg_left (hvM m) lpNorm_nonneg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb
    (by simpa only [zero_mul] using hχ.mul (tendsto_const_nhds (x := M)))

/-- In Mathlib Fourier coordinates the actual metric in the compactified
frequency uses the square of the radian conversion factor. -/
theorem logBandAngularFrequency_mathlib_fourier {X : Type*}
    (B : X → Space →L[ℝ] Space) (x : X) {H : ℝ} (hH : 0 ≤ H) (ξ : Space) :
    logBandAngularFrequency B H x ((2 * Real.pi * H) • ξ) =
      H * Real.sqrt (1 + ⟪ξ, (((2 * Real.pi) ^ 2) • B x) ξ⟫_ℝ) := by
  rw [logBandAngularFrequency, map_smul, real_inner_smul_left, real_inner_smul_right,
    show (((2 * Real.pi) ^ 2) • B x) ξ = ((2 * Real.pi) ^ 2) • B x ξ from rfl,
    real_inner_smul_right]
  rw [show H ^ 2 + (2 * Real.pi * H) * ((2 * Real.pi * H) * ⟪ξ, B x ξ⟫_ℝ) =
    H ^ 2 * (1 + (2 * Real.pi) ^ 2 * ⟪ξ, B x ξ⟫_ℝ) by ring,
    Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]

/-- Under absolute integrability, the four polarized Fourier kernels
recover the integrated compact contribution of the angular matrix action. -/
theorem integral_logBand_fourier_kernel_eq_polarizations
    (q : Space → Space → Mat₂) (H : ℝ) (u : PairL²)
    (μ : Measure (Space × Space)) :
    let v (ξ : Space) (j : Fin 2) := (𝓕 (u j) : Lp ℂ 2 volume) ξ
    let m (x : Space × Space) : Mat₂ := fun i j ↦
      windowMatrixSpatialFourier q ((Real.pi * H) • (x.1 + x.2)) i j (x.1 - x.2)
    let U (ξ : Space) : Fin 4 → ℂ :=
      ![v ξ 0, v ξ 1, v ξ 0 + v ξ 1, v ξ 0 + Complex.I * v ξ 1]
    (∀ k, Integrable (fun x ↦
      Matrix.trace ((m x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (U x.2 k * conj (U x.1 k))) μ) →
    (∫ x, ∑ i, ∑ j, conj (v x.1 i) * m x i j * v x.2 j ∂μ) =
      ∑ k : Fin 4, ∫ x, Matrix.trace ((m x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (U x.2 k * conj (U x.1 k)) ∂μ := by
  intro v m U hU
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hU k)]
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  have hf (k : Fin 4) :
      U x.2 k * conj (U x.1 k) =
        (![v x.2 0 * conj (v x.1 0), v x.2 1 * conj (v x.1 1),
          (v x.2 0 + v x.2 1) * conj (v x.1 0 + v x.1 1),
          (v x.2 0 + Complex.I * v x.2 1) * conj (v x.1 0 + Complex.I * v x.1 1)] :
          Fin 4 → ℂ) k := by
    fin_cases k <;> rfl
  simp_rw [hf]
  exact logBand_fourier_kernel_polarizations q H u x.1 x.2

/-- A spatially compact angular matrix Weyl pairing equals the sum of the
four scalar polarized Fourier pairings. The hypotheses give absolute
integrability of the input-output kernels for Fubini. -/
theorem narrowWindowWeylPairing_eq_integral_fourier_polarizations
    (q : Space → Space → Mat₂) (H : ℝ) (u : PairL²) (y₀ : Space)
    (hext : ∀ z, q y₀ z = 0) :
    let v (ξ : Space) (j : Fin 2) := (𝓕 (u j) : Lp ℂ 2 volume) ξ
    let m (x : Space × Space) : Mat₂ := fun i j ↦
      windowMatrixSpatialFourier q ((Real.pi * H) • (x.1 + x.2)) i j (x.1 - x.2)
    let U (ξ : Space) : Fin 4 → ℂ :=
      ![v ξ 0, v ξ 1, v ξ 0 + v ξ 1, v ξ 0 + Complex.I * v ξ 1]
    (∀ i j, Integrable (fun x ↦ conj (v x.1 i) * m x i j * v x.2 j)
      ((volume : Measure Space).prod volume)) →
    (∀ k, Integrable (fun x ↦
      Matrix.trace ((m x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (U x.2 k * conj (U x.1 k))) ((volume : Measure Space).prod volume)) →
    narrowWindowWeylPairing y₀ H q u u =
      ∑ k : Fin 4, ∫ ξ : Space, ∫ η : Space,
        Matrix.trace ((m (ξ, η)).transpose * weylPolarizationMatrix (Pi.single k 1)) *
          (U η k * conj (U ξ k)) := by
  intro v m U hm hU
  let kernel := fun (i j : Fin 2) (x : Space × Space) ↦ conj (v x.1 i) * m x i j * v x.2 j
  have hkernel (i j : Fin 2) : Integrable (kernel i j) ((volume : Measure Space).prod volume) :=
    hm i j
  have hrow (i : Fin 2) :
      (∫ ξ, conj (v ξ i) * windowMatrixWeylFourierRow
        (fun i j l z ↦ windowMatrixSpatialFourier q z i j l)
        (q y₀) (2 * Real.pi * H) u i ξ) =
          ∫ ξ, ∑ j, ∫ η, kernel i j (ξ, η) := by
    apply integral_congr_ae
    filter_upwards [eventually_all.mpr (fun j ↦ (hkernel i j).prod_right_ae)] with ξ hξ
    have he := narrowWindow_fourier_row_eq q y₀ H u i ξ
    dsimp only at he
    simp only [hext, sub_zero, Matrix.zero_apply, zero_mul, add_zero] at he
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [kernel, m, mul_assoc, integral_const_mul]
    rfl
  calc
    narrowWindowWeylPairing y₀ H q u u = ∑ i, ∫ ξ, ∑ j, ∫ η, kernel i j (ξ, η) := by
      unfold narrowWindowWeylPairing windowMatrixWeylPairing
      simp only [hext, sub_zero]
      exact Finset.sum_congr rfl (fun i _ ↦ by simpa only [hext] using hrow i)
    _ = ∫ x, ∑ i, ∑ j, kernel i j x ∂((volume : Measure Space).prod volume) := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hkernel i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hkernel i j),
        integral_finsetSum Finset.univ (fun j _ ↦ (hkernel i j).integral_prod_left)]
      exact Finset.sum_congr rfl (fun j _ ↦ (integral_prod (kernel i j) (hkernel i j)).symm)
    _ = _ := by
      rw [integral_logBand_fourier_kernel_eq_polarizations q H u _ hU]
      exact Finset.sum_congr rfl (fun k _ ↦ integral_prod _ (hU k))

/-- The spatial Fourier transform commutes with the transposed trace against
a fixed polarization matrix. -/
theorem logBand_fourier_trace_transpose (q : Space → Space → Mat₂)
    (C : Mat₂) (z l : Space) (hq : ∀ i j, Integrable (fun y ↦ q y z i j)) :
    Matrix.trace (Matrix.transpose (Matrix.of fun i j ↦ windowMatrixSpatialFourier q z i j l) * C) =
      𝓕 (fun y ↦ Matrix.trace ((q y z).transpose * C)) l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    windowMatrixSpatialFourier, windowSpatialFourier, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  have hi (i j : Fin 2) : Integrable (fun y ↦
      (𝐞 (-inner ℝ y l) : ℂ) * q y z j i) :=
    (Real.fourierIntegral_convergent_iff l).2 (hq j i)
  have hj (i j : Fin 2) : Integrable (fun y ↦
      (𝐞 (-inner ℝ y l) : ℂ) * q y z j i * C j i) :=
    (hi i j).mul_const _
  calc
    _ = ∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
        (𝐞 (-inner ℝ y l) : ℂ) * q y z j i * C j i := by
      simp_rw [← integral_mul_const]
      rw [integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hj i j))]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ (fun j _ ↦ hj i j)).symm
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      simp only [Finset.mul_sum, mul_assoc]

private theorem conj_fourier_real_apply (f : Space → ℝ) (l : Space) :
    conj (𝓕 (fun y ↦ (f y : ℂ)) l) = 𝓕 (fun y ↦ (f y : ℂ)) (-l) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]

/-- The scalar Weyl pairing of a real symbol is real. Swapping the input
and output frequencies changes the kernel to its complex conjugate. -/
theorem ofReal_re_integral_logBand_real_fourier_kernel (f : Space → Space → ℝ)
    (v : Space → ℂ) :
    let K := fun (x : Space × Space) ↦
      𝓕 (fun y ↦ (f y ((1 / 2 : ℝ) • (x.1 + x.2)) : ℂ)) (x.1 - x.2) *
        (v x.2 * conj (v x.1))
    ((∫ x, K x ∂((volume : Measure Space).prod volume)).re : ℂ) =
      ∫ x, K x ∂((volume : Measure Space).prod volume) := by
  intro K
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj]
  calc
    _ = ∫ x, K x.swap ∂((volume : Measure Space).prod volume) := by
      apply integral_congr_ae
      refine .of_forall fun ⟨ξ, η⟩ ↦ ?_
      simp only [K, Prod.swap, map_mul, conj_fourier_real_apply, neg_sub, starRingEnd_self_apply]
      rw [add_comm ξ η, mul_comm (conj (v η)) (v ξ)]
    _ = _ := integral_prod_swap K

/-- The complex scalar Weyl pairing is assembled from the real pairings of
the real and imaginary parts of its symbol. -/
theorem integral_logBand_fourier_kernel_eq_re_add_im
    (f : Space → Space → ℂ) (v : Space → ℂ) :
    let K (g : Space → Space → ℂ) := fun (x : Space × Space) ↦
      𝓕 (fun y ↦ g y ((1 / 2 : ℝ) • (x.1 + x.2))) (x.1 - x.2) * (v x.2 * conj (v x.1))
    let R := fun y z ↦ ((f y z).re : ℂ)
    let I := fun y z ↦ ((f y z).im : ℂ)
    let μ := (volume : Measure Space).prod volume
    (∀ z, Integrable (fun y ↦ R y z)) → (∀ z, Integrable (fun y ↦ I y z)) →
    Integrable (K R) μ → Integrable (K I) μ →
    (∫ x, K f x ∂μ) =
      ((∫ x, K R x ∂μ).re : ℂ) + ((∫ x, K I x ∂μ).re : ℂ) * Complex.I := by
  intro K R I μ hR hI hKR hKI
  have hfourier (z l : Space) :
      𝓕 (fun y ↦ f y z) l = 𝓕 (fun y ↦ R y z) l + Complex.I * 𝓕 (fun y ↦ I y z) l := by
    have hsplit (y : Space) : f y z = R y z + Complex.I * I y z := by
      rw [mul_comm]
      exact (Complex.re_add_im (f y z)).symm
    rw [show (fun y ↦ f y z) = (fun y ↦ R y z + Complex.I * I y z) from funext hsplit]
    simp only [Real.fourier_eq, smul_add]
    have hcomm (y : Space) : 𝐞 (-inner ℝ y l) • (Complex.I * I y z) =
        Complex.I * (𝐞 (-inner ℝ y l) • I y z) := by
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    simp_rw [hcomm]
    rw [integral_add ((Real.fourierIntegral_convergent_iff l).2 (hR z))
      (((Real.fourierIntegral_convergent_iff l).2 (hI z)).const_mul _), integral_const_mul]
  have hK (x : Space × Space) : K f x = K R x + Complex.I * K I x := by
    simp only [K, hfourier, add_mul, mul_assoc]
  simp_rw [hK]
  rw [integral_add hKR (hKI.const_mul _), integral_const_mul,
    ofReal_re_integral_logBand_real_fourier_kernel (fun y z ↦ (f y z).re) v,
    ofReal_re_integral_logBand_real_fourier_kernel (fun y z ↦ (f y z).im) v,
    mul_comm Complex.I]

/-- The scalar evaluated pairing in input-output midpoint coordinates.
This exposes the squared low-frequency multiplier of the dense extraction
in the Fourier kernel. -/
theorem evaluatedWeylPairing_eq_re_integral_midpoint
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℝ) (p : T → P) (H N : T → ℝ)
    (u : T × Space → ℂ) :
    let a := fun t ξ ↦ compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
      (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun x ↦ (Q x : ℂ)) (p t) (H t) (N t) ξ
    Integrable (fun x : T × Space ↦
      weylFourierOp volume (fun l ξ ↦ 𝓕 (a x.1 ξ) l) (fun ξ ↦ u (x.1, ξ)) x.2 *
        conj (u x)) (τ.prod volume) →
    evaluatedWeylPairing τ B χ ρ Q p H N u =
      (∫ t, (∫ ξ : Space, ∫ η : Space,
        𝓕 (a t ((1 / 2 : ℝ) • (ξ + η))) (ξ - η) * (u (t, η) * conj (u (t, ξ)))) ∂τ).re := by
  intro a hi
  change (∫ x : T × Space, weylFourierOp volume (fun l ξ ↦ 𝓕 (a x.1 ξ) l)
    (fun ξ ↦ u (x.1, ξ)) x.2 * conj (u x) ∂(τ.prod volume)).re = _
  rw [integral_prod _ hi]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  apply integral_congr_ae
  refine .of_forall fun ξ ↦ ?_
  change weylFourierOp volume (fun l z ↦ 𝓕 (a t z) l) (fun z ↦ u (t, z)) ξ * conj (u (t, ξ)) =
    ∫ η : Space, 𝓕 (a t ((1 / 2 : ℝ) • (ξ + η))) (ξ - η) * (u (t, η) * conj (u (t, ξ)))
  have he : scaledWeylAmplitude (fun l z ↦ 𝓕 (a t z) l) 1 =
      (fun l z ↦ 𝓕 (a t z) l) := by
    funext l z
    simp only [scaledWeylAmplitude, one_smul]
  rw [← he, weylFourierOp_scaled_volume_eq, ← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun _ ↦ mul_assoc _ _ _

private theorem logBand_metric_unit_smul {B : Space →L[ℝ] Space}
    {s : ℝ} (hs : 0 < s) (ξ : Space) :
    (Real.sqrt ⟪s • ξ, B (s • ξ)⟫_ℝ)⁻¹ • (s • ξ) =
      (Real.sqrt ⟪ξ, B ξ⟫_ℝ)⁻¹ • ξ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    show s * (s * ⟪ξ, B ξ⟫_ℝ) = s ^ 2 * ⟪ξ, B ξ⟫_ℝ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hs.ne', mul_one]

/-- After frequency separation, an evaluated fixed-band test is the
physical fixed angular symbol with the spatial plateau, the actual
metric frequency, and the limiting metric unit covector. -/
theorem logBandFixedCompact_eq_angular_symbol {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {a c n w R M : ℝ} (Q : P × Space × Space → ℂ)
    (p : P) {H : ℝ} (hH : 0 < H) (hN : 0 < Real.log (1 / H) / a) (ξ y : Space)
    (hc : 0 < c) (hEll : ∀ d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p, y) d⟫_ℝ)
    (hM : 0 ≤ M)
    (hupper : ⟪ξ, (((2 * Real.pi) ^ 2) • B (p, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : H * Real.sqrt (1 + M * R ^ 2) ≤ n - w) :
    let z := (2 * Real.pi * H) • ξ
    let k := logBandAngularFrequency B H (p, y) z
    compactWeylTestWithDirection (fun x ↦ ((2 * Real.pi) ^ 2) • B x)
      (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (logBandSmoothCompactTest Blim F φ c n w Q) p H (Real.log (1 / H) / a) ξ y =
      (χ y : ℂ) * ((F ((k - n) / w) * φ (k / (Real.log (1 / H) / a)) : ℝ) : ℂ) *
        Q (p, y, (Real.sqrt ⟪z, Blim (p, y) z⟫_ℝ)⁻¹ • z) := by
  intro z k
  rw [logBand_fixed_remove_squared_direction_cutoff (fun x ↦ ((2 * Real.pi) ^ 2) • B x)
    Blim χ ρ F φ Q p hH.le hN ξ y hc hEll hM hupper hρ₀ hρ₁ hw hFl hscale]
  have hk : k = H * Real.sqrt (1 + ⟪ξ, (((2 * Real.pi) ^ 2) • B (p, y)) ξ⟫_ℝ) :=
    logBandAngularFrequency_mathlib_fourier B (p, y) hH.le ξ
  have hs : 0 < 2 * Real.pi * H := mul_pos (mul_pos (by norm_num) Real.pi_pos) hH
  have hd :
      (Real.sqrt ⟪z, Blim (p, y) z⟫_ℝ)⁻¹ • z =
        (Real.sqrt ⟪‖ξ‖⁻¹ • ξ, Blim (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ)⁻¹ • (‖ξ‖⁻¹ • ξ) := by
    rw [show z = (2 * Real.pi * H) • ξ from rfl, logBand_metric_unit_smul hs]
    by_cases hξ : ξ = 0
    · simp only [hξ, smul_zero]
    · exact logBand_metric_unit_direction hξ
  simp only [hk, hd]

/-- Compactifying a fixed matrix test commutes with the transpose required
by the physical row polarization. The compactification also covers the
zero logarithmic face. -/
theorem logBandSmoothCompactMatrix_transpose {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (c n w : ℝ)
    (Q : P × Space × Space → Mat₂) (x : P × Space × Space × (ℝ × ℝ)) :
    (logBandSmoothCompactMatrix Blim F φ c n w Q x).transpose =
      logBandSmoothCompactMatrix Blim F φ c n w (fun y ↦ (Q y).transpose) x := by
  ext i j
  rfl

/-- The Weyl pairing of a purely spatial test is independent of the
midpoint scale. -/
theorem narrowWindowWeylPairing_spatial_eq (f : Space → Mat₂)
    (y₀ : Space) (H H' : ℝ) (u v : PairL²) :
    narrowWindowWeylPairing y₀ H (fun y _ ↦ f y) u v =
      narrowWindowWeylPairing y₀ H' (fun y _ ↦ f y) u v := by
  rfl

/-- The spatial plateau can be removed from a matrix symbol at the cost
of the spatial complement on the input and the Weyl product error. -/
theorem exists_norm_narrowWindowWeylPairing_sub_spatial_product_le
    {K : Set Space} (hK : IsCompact K) {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J) :
    ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ),
      ∀ {q : Space → Space → Mat₂} {f : Space → Mat₂} {y₀ : Space} {H M : ℝ},
      0 < H → H ≤ 1 →
      (∀ i j, ContDiff ℝ 10 (fun s : Space × Space ↦ q s.1 s.2 i j)) →
      (∀ i j, ContDiff ℝ 10 (fun s : Space × Space ↦ f s.1 i j)) →
      (∀ r ≤ 10, ∀ s i j, ‖iteratedFDeriv ℝ r
        (fun v : Space × Space ↦ q v.1 v.2 i j) s‖ ≤ L * H ^ (-(1 / 100 : ℝ))) →
      (∀ r ≤ 10, ∀ s i j, ‖iteratedFDeriv ℝ r
        (fun v : Space × Space ↦ f v.1 i j) s‖ ≤ J * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) → (∀ y ∉ K, f y = f y₀) →
      (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ M) →
      ∀ (P : PairL² →L[ℂ] PairL²),
      (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ 1 (fun y _ ↦ f y) u v) →
      ∀ u : PairL²,
        ‖narrowWindowWeylPairing y₀ H q u u -
          narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y) u u‖ ≤
          (M + C) * ‖u‖ * ‖u - P u‖ + D * H ^ (1 - 2 / 100 : ℝ) * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK hL
  obtain ⟨D, hD, hProd⟩ := exists_narrowWindow_matrix_weyl_product hK hL hJ
  refine ⟨C, hC, D, hD, ?_⟩
  intro q f y₀ H M hH hH₁ hq hf hqj hfj hqe hfe hM P hP u
  obtain ⟨A₀, hA₀, hAnorm, _⟩ := hW hH hq hqj hqe hM
  obtain ⟨A, B, G, hA, hB, hG, hAG⟩ := hProd hH hq hf hqj hfj hqe
    (fun y hy _ ↦ hfe y hy)
  have heA : A = A₀ := by
    ext v : 1
    exact ext_inner_left ℂ fun w ↦ (hA v w).trans (hA₀ v w).symm
  have heB : B = P := by
    ext v : 1
    exact ext_inner_left ℂ fun w ↦ (hB v w).trans
      ((narrowWindowWeylPairing_spatial_eq f y₀ H 1 v w).trans (hP v w).symm)
  subst A₀
  subst B
  have hA' : ‖A‖ ≤ M + C :=
    hAnorm.trans (add_le_add le_rfl (mul_le_of_le_one_right hC
      (Real.rpow_le_one (hH.le) hH₁ (by norm_num))))
  have he : A u - G u = A (u - P u) + (A.comp P - G) u := by
    change A u - G u = A (u - P u) + (A (P u) - G u)
    rw [map_sub]
    abel
  rw [← hA, ← hG, ← inner_sub_right, he, inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ‖u‖ * ‖A (u - P u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A‖ * ‖u - P u‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖u‖ * ((M + C) * ‖u - P u‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ ‖u‖ * ‖(A.comp P - G) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A.comp P - G‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((A.comp P - G).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖u‖ * ((D * H ^ (1 - 2 / 100 : ℝ)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hAG (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- On each time slice, the physical matrix Weyl pairing against the same
input in both slots is the sum of four scalar pairings of the real and
imaginary trace tests in Mathlib Fourier coordinates. -/
theorem narrowWindowWeylPairing_eq_scalar_trace_pairings
    (q : Space → Space → Mat₂) (H : ℝ) (u : PairL²) (y₀ : Space)
    (hext : ∀ z, q y₀ z = 0) (hq : ∀ z i j, Integrable (fun y ↦ q y z i j)) :
    let v (ξ : Space) (j : Fin 2) := (𝓕 (u j) : Lp ℂ 2 volume) ξ
    let m (x : Space × Space) : Mat₂ := fun i j ↦
      windowMatrixSpatialFourier q ((Real.pi * H) • (x.1 + x.2)) i j (x.1 - x.2)
    let U (ξ : Space) : Fin 4 → ℂ :=
      ![v ξ 0, v ξ 1, v ξ 0 + v ξ 1, v ξ 0 + Complex.I * v ξ 1]
    let f (k : Fin 4) y ξ :=
      Matrix.trace ((q y ((2 * Real.pi * H) • ξ)).transpose * weylPolarizationMatrix (Pi.single k 1))
    let R k y ξ := ((f k y ξ).re : ℂ)
    let I k y ξ := ((f k y ξ).im : ℂ)
    let K (g : Space → Space → ℂ) k (x : Space × Space) :=
      𝓕 (fun y ↦ g y ((1 / 2 : ℝ) • (x.1 + x.2))) (x.1 - x.2) * (U x.2 k * conj (U x.1 k))
    let μ := (volume : Measure Space).prod volume
    (∀ i j, Integrable (fun x ↦ conj (v x.1 i) * m x i j * v x.2 j) μ) →
    (∀ k, Integrable (fun x ↦
      Matrix.trace ((m x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (U x.2 k * conj (U x.1 k))) μ) →
    (∀ k z, Integrable (fun y ↦ R k y z)) → (∀ k z, Integrable (fun y ↦ I k y z)) →
    (∀ k, Integrable (K (R k) k) μ) → (∀ k, Integrable (K (I k) k) μ) →
    narrowWindowWeylPairing y₀ H q u u =
      ∑ k : Fin 4, Complex.mk (∫ x, K (R k) k x ∂μ).re (∫ x, K (I k) k x ∂μ).re := by
  intro v m U f R I K μ hm hU hR hI hKR hKI
  rw [narrowWindowWeylPairing_eq_integral_fourier_polarizations q H u y₀ hext hm hU]
  apply Finset.sum_congr rfl
  intro k _
  rw [← integral_prod _ (hU k)]
  have hf (x : Space × Space) :
      Matrix.trace ((m x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (U x.2 k * conj (U x.1 k)) = K (f k) k x := by
    rw [show m x = Matrix.of (fun i j ↦
      windowMatrixSpatialFourier q ((Real.pi * H) • (x.1 + x.2)) i j (x.1 - x.2)) from rfl]
    rw [logBand_fourier_trace_transpose q _ _ _ (hq _)]
    simp only [K, f, smul_smul, show (2 * Real.pi * H) * (1 / 2) = Real.pi * H by ring]
  simp_rw [hf]
  rw [integral_logBand_fourier_kernel_eq_re_add_im (f k) (fun ξ ↦ U ξ k)
    (hR k) (hI k) (hKR k) (hKI k)]
  let r := (∫ x, K (R k) k x ∂μ).re
  let i := (∫ x, K (I k) k x ∂μ).re
  change (r : ℂ) + (i : ℂ) * Complex.I = Complex.mk r i
  exact Complex.re_add_im (Complex.mk r i)

/-- Spatial tightness removes a fixed spatial plateau from the integrated
Weyl pairing as the scale tends uniformly to zero. -/
theorem tendsto_integral_narrowWindowWeylPairing_sub_spatial_product
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {K : Set Space} (hK : IsCompact K) {L J M E : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (q : ℕ → T → Space → Space → Mat₂) (f : Space → Mat₂) (y₀ : Space)
    {H : ℕ → T → ℝ} {h : ℕ → ℝ} (hh₀ : ∀ m, 0 ≤ h m) (hh₁ : ∀ m, h m ≤ 1)
    (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hh : Tendsto h atTop (𝓝 0))
    (hq : ∀ m t i j, ContDiff ℝ 10 (fun s : Space × Space ↦ q m t s.1 s.2 i j))
    (hf : ∀ i j, ContDiff ℝ 10 (fun s : Space × Space ↦ f s.1 i j))
    (hqj : ∀ m t, ∀ r ≤ 10, ∀ s i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ q m t v.1 v.2 i j) s‖ ≤ L * H m t ^ (-(1 / 100 : ℝ)))
    (hfj : ∀ m t, ∀ r ≤ 10, ∀ s i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ f v.1 i j) s‖ ≤ J * H m t ^ (-(1 / 100 : ℝ)))
    (hqe : ∀ m t, ∀ y ∉ K, ∀ z, q m t y z = q m t y₀ z) (hfe : ∀ y ∉ K, f y = f y₀)
    (hqM : ∀ m t y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q m t y z)‖ ≤ M)
    (P : PairL² →L[ℂ] PairL²)
    (hP : ∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ 1 (fun y _ ↦ f y) u v)
    {Z : ℕ → T → PairL²} (hZ : ∀ m, MemLp (Z m) 2 τ)
    (hZE : ∀ m, lpNorm (Z m) 2 τ ≤ E)
    (htight : Tendsto (fun m ↦ lpNorm (fun t ↦ Z m t - P (Z m t)) 2 τ) atTop (𝓝 0)) :
    let g (m : ℕ) (t : T) := narrowWindowWeylPairing y₀ (H m t) (q m t) (Z m t) (Z m t) -
      narrowWindowWeylPairing y₀ (H m t) (fun y z ↦ q m t y z * f y) (Z m t) (Z m t)
    (∀ m, Integrable (g m) τ) → Tendsto (fun m ↦ ∫ t, g m t ∂τ) atTop (𝓝 0) := by
  intro g hg
  obtain ⟨C, hC, D, hD, hb⟩ := exists_norm_narrowWindowWeylPairing_sub_spatial_product_le hK hL hJ
  let F (m : ℕ) (t : T) := Z m t - P (Z m t)
  have hF (m : ℕ) : MemLp (F m) 2 τ := (hZ m).sub (P.comp_memLp' (hZ m))
  have hnorm (v : T → PairL²) (hv : MemLp v 2 τ) :
      lpNorm v 2 τ = (∫ t, ‖v t‖ ^ (2 : ℝ) ∂τ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hv.aestronglyMeasurable,
      ENNReal.toReal_ofNat, one_div]
  have hsq (m : ℕ) : (∫ t, ‖Z m t‖ ^ 2 ∂τ) ≤ E ^ 2 := by
    have he := hnorm (Z m) (hZ m)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at he
    rw [← Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg ‖Z m t‖)), ← he]
    exact pow_le_pow_left₀ lpNorm_nonneg (hZE m) _
  have hpair (m : ℕ) : (∫ t, ‖Z m t‖ * ‖F m t‖ ∂τ) ≤ E * lpNorm (F m) 2 τ := by
    have hz₂ : MemLp (Z m) (ENNReal.ofReal 2) τ := by simpa using hZ m
    have hf₂ : MemLp (F m) (ENNReal.ofReal 2) τ := by simpa using hF m
    have hv := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hz₂ hf₂
    rw [← hnorm (Z m) (hZ m), ← hnorm (F m) (hF m)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (hZE m) lpNorm_nonneg)
  have herror (m : ℕ) :
      ‖∫ t, g m t ∂τ‖ ≤
        ((M + C) * E) * lpNorm (F m) 2 τ + (D * E ^ 2) * h m ^ (1 - 2 / 100 : ℝ) := by
    let A := D * h m ^ (1 - 2 / 100 : ℝ)
    have hi₁ : Integrable (fun t ↦ (M + C) * (‖Z m t‖ * ‖F m t‖)) τ :=
      ((hZ m).norm.integrable_mul (hF m).norm).const_mul _
    have hi₂ : Integrable (fun t ↦ A * ‖Z m t‖ ^ 2) τ :=
      ((hZ m).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, (M + C) * (‖Z m t‖ * ‖F m t‖) + A * ‖Z m t‖ ^ 2 ∂τ := by
        apply integral_mono_ae (hg m).norm (hi₁.add hi₂)
        refine .of_forall fun t ↦ ?_
        have hp : H m t ^ (1 - 2 / 100 : ℝ) ≤ h m ^ (1 - 2 / 100 : ℝ) :=
          Real.rpow_le_rpow (hH m t).le (hHh m t) (by norm_num)
        have hp' : D * H m t ^ (1 - 2 / 100 : ℝ) ≤ A := mul_le_mul_of_nonneg_left hp hD
        exact (hb (hH m t) ((hHh m t).trans (hh₁ m)) (hq m t) hf (hqj m t)
          (hfj m t) (hqe m t) hfe (hqM m t) P hP (Z m t)).trans
          (add_le_add (mul_assoc _ _ _).le (mul_le_mul_of_nonneg_right hp' (sq_nonneg _)))
      _ ≤ _ := by
        rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left (hpair m) (add_nonneg hM hC))
          (mul_le_mul_of_nonneg_left (hsq m) (mul_nonneg hD (Real.rpow_nonneg (hh₀ m) _)))).trans_eq
          (by ring)
  have hp : Tendsto (fun m ↦ h m ^ (1 - 2 / 100 : ℝ)) atTop (𝓝 0) :=
    hh.rpow_const_nhds_zero (by norm_num)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) herror
    (by
      simpa only [mul_zero, add_zero] using
        (((tendsto_const_nhds (x := (M + C) * E)).mul htight).add
          ((tendsto_const_nhds (x := D * E ^ 2)).mul hp)))

/-- For a spatial matrix test with an integrable Fourier perturbation, the
Weyl representative is multiplication by the physical matrix field. -/
theorem exists_narrowWindow_spatial_multiplier {K : Set Space} (hK : IsCompact K)
    (f : Space → Mat₂) (y₀ : Space)
    (hf : ∀ i j, Continuous (fun y ↦ f y i j)) (he : ∀ y ∉ K, f y = f y₀)
    (hα : ∀ i j, Integrable (𝓕 (fun y ↦ (f y - f y₀) i j))) :
    ∃ P : PairL² →L[ℂ] PairL²,
      (∀ H u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y _ ↦ f y) u v) ∧
      ∀ u : PairL², ∀ᵐ y ∂(volume : Measure Space),
        (fun i ↦ P u i y) = (f y).mulVec (fun j ↦ u j y) := by
  let α (i j : Fin 2) := 𝓕 (fun y ↦ (f y - f y₀) i j)
  let P := windowMatrixMultiplier α hα (f y₀)
  refine ⟨P, ?_, ?_⟩
  · intro H u v
    let row := windowMatrixWeylFourierRow (fun i j l _ ↦ α i j l)
      (fun _ ↦ f y₀) (2 * Real.pi * H) u
    have hr (i : Fin 2) : row i =ᵐ[volume] ⇑(𝓕 (P u i) : Lp ℂ 2 volume) := by
      have ht (j : Fin 2) :
          ⇑(𝓕 (windowMultiplier (α i j) (hα i j) (u j) + f y₀ i j • u j) : Lp ℂ 2 volume) =ᵐ[volume]
            fun ξ ↦ complexConvolution (α i j) (𝓕 (u j) : Lp ℂ 2 volume) ξ +
              f y₀ i j * (𝓕 (u j) : Lp ℂ 2 volume) ξ := by
        rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
        filter_upwards [Lp.coeFn_add (𝓕 (windowMultiplier (α i j) (hα i j) (u j)))
          (f y₀ i j • (𝓕 (u j) : Lp ℂ 2 volume)),
          Lp.coeFn_smul (f y₀ i j) (𝓕 (u j) : Lp ℂ 2 volume),
          coeFn_fourier_windowMultiplier (α i j) (hα i j) (u j)] with ξ ha hs h
        simp only [ha, hs, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change row i =ᵐ[volume] ⇑(𝓕 (windowMatrixMultiplier α hα (f y₀) u i) : Lp ℂ 2 volume)
      rw [windowMatrixMultiplier_apply, FourierTransform.fourier_sum]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun j ↦ (𝓕 (windowMultiplier (α i j) (hα i j) (u j) + f y₀ i j • u j) :
          Lp ℂ 2 volume)), ae_all_iff.2 ht] with ξ hs ht'
      rw [hs]
      simp only [row, windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply,
        weylFourierOp_scaled_dirac_zero]
      exact Finset.sum_congr rfl fun j _ ↦ (ht' j).symm
    have hm (i : Fin 2) : MemLp (row i) 2 volume :=
      (MemLp.ae_eq (hr i).symm (Lp.memLp (𝓕 (P u i) : Lp ℂ 2 volume)))
    have hEq (i : Fin 2) : (hm i).toLp (row i) = (𝓕 (P u i) : Lp ℂ 2 volume) :=
      Lp.ext ((hm i).coeFn_toLp.trans (hr i))
    change _ = windowMatrixWeylPairing (fun i j l _ ↦ α i j l) (fun _ ↦ f y₀)
      (2 * Real.pi * H) u v
    rw [windowMatrixWeylPairing_eq_inner _ _ _ _ _ hm]
    congr 1
    apply PiLp.ext
    intro i
    change P u i = 𝓕⁻ ((hm i).toLp (row i))
    rw [hEq, FourierTransform.fourierInv_fourier_eq]
  · intro u
    let A := fun l ↦ ∑ i : Fin 2, ∑ j : Fin 2, ‖α i j l‖
    have hA : Integrable A :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hα i j).norm
    have hsup (i j : Fin 2) : tsupport (fun y ↦ (f y - f y₀) i j) ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy (by simp only [he y hn, sub_self, Matrix.zero_apply])
    have hb (i j : Fin 2) (l : Space) : ‖α i j l‖ ≤ A l := by
      apply (Finset.single_le_sum (fun k _ ↦ norm_nonneg (α i k l)) (Finset.mem_univ j)).trans
      exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun n _ ↦ norm_nonneg (α k n l)))
        (Finset.mem_univ i)
    obtain ⟨_, _, hinv⟩ := window_matrix_fourier_of_compact_support
      (a := fun y _ ↦ f y - f y₀) hK
      (fun i j ↦ ((hf i j).sub continuous_const).comp continuous_fst)
      (fun _ i j ↦ hsup i j) hA (fun _ i j l ↦ hb i j l) (fun _ ↦ f y₀)
    have hsym (y : Space) : windowMatrixSymbol α (f y₀) y = f y :=
      (hinv 0 y).trans (sub_add_cancel _ _)
    filter_upwards [ae_windowMatrixMultiplier_eq_mulVec α hα (f y₀) u] with y hy
    simpa only [P, hsym] using hy

/-- The fixed angular comparison symbol after inserting the spatial plateau
and changing the normalization metric. -/
@[expose] def logBandAngularCompactSymbol {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ : Space → ℝ) (F φ : ℝ → ℝ)
    (a n w : ℝ) (Q : P × Space × Space → Mat₂) (p : P) (H : ℝ) (y z : Space) : Mat₂ :=
  let k := logBandAngularFrequency B H (p, y) z
  (χ y * (F ((k - n) / w) * φ (k / (Real.log (1 / H) / a)))) •
    Q (p, y, (Real.sqrt ⟪z, Blim (p, y) z⟫_ℝ)⁻¹ • z)

/-- The real and imaginary parts of a physical trace probe agree with the
evaluated tests of the transposed compactified matrix. -/
theorem logBandAngularCompactSymbol_trace_probes {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {a c n w R M : ℝ} (Q : P × Space × Space → Mat₂)
    (C : Mat₂) (p : P) {H : ℝ} (hH : 0 < H) (hN : 0 < Real.log (1 / H) / a) (ξ y : Space)
    (hc : 0 < c) (hEll : ∀ d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p, y) d⟫_ℝ)
    (hM : 0 ≤ M)
    (hupper : ⟪ξ, (((2 * Real.pi) ^ 2) • B (p, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : H * Real.sqrt (1 + M * R ^ 2) ≤ n - w) :
    let q := logBandAngularCompactSymbol B Blim χ F φ a n w Q p H
    let f := Matrix.trace ((q y ((2 * Real.pi * H) • ξ)).transpose * C)
    let g := fun s ↦ Matrix.trace
      (logBandSmoothCompactMatrix Blim F φ c n w (fun u ↦ (Q u).transpose) s * C)
    let eval (L : P × Space × Space × (ℝ × ℝ) → ℝ) :=
      compactWeylTestWithDirection (fun x ↦ ((2 * Real.pi) ^ 2) • B x)
        (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun x ↦ (L x : ℂ)) p H (Real.log (1 / H) / a) ξ y
    eval (fun x ↦ (g x).re) = (f.re : ℂ) ∧ eval (fun x ↦ (g x).im) = (f.im : ℂ) := by
  intro q f g eval
  let qtrace := fun u ↦ Matrix.trace ((Q u).transpose * C)
  have hg (s : P × Space × Space × (ℝ × ℝ)) :
      g s = logBandSmoothCompactTest Blim F φ c n w qtrace s :=
    trace_logBandSmoothCompactMatrix_mul Blim F φ c n w (fun u ↦ (Q u).transpose) C s
  have hre (s : P × Space × Space × (ℝ × ℝ)) : ((g s).re : ℂ) =
      logBandSmoothCompactTest Blim F φ c n w (fun u ↦ ((qtrace u).re : ℂ)) s := by
    rw [hg]
    rcases s with ⟨p, y, d, u, l⟩
    simp only [logBandSmoothCompactTest, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Complex.ofReal_mul]
  have him (s : P × Space × Space × (ℝ × ℝ)) : ((g s).im : ℂ) =
      logBandSmoothCompactTest Blim F φ c n w (fun u ↦ ((qtrace u).im : ℂ)) s := by
    rw [hg]
    rcases s with ⟨p, y, d, u, l⟩
    simp only [logBandSmoothCompactTest, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, ← Complex.ofReal_mul]
  have hf :
      f = let z := (2 * Real.pi * H) • ξ
          let k := logBandAngularFrequency B H (p, y) z
          (χ y : ℂ) * ((F ((k - n) / w) * φ (k / (Real.log (1 / H) / a)) : ℝ) : ℂ) *
            qtrace (p, y, (Real.sqrt ⟪z, Blim (p, y) z⟫_ℝ)⁻¹ • z) := by
    dsimp only [f, q, logBandAngularCompactSymbol, qtrace]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.ofReal_mul, mul_assoc]
  constructor
  · dsimp only [eval]
    rw [funext hre, logBandFixedCompact_eq_angular_symbol B Blim χ ρ F φ
      (fun u ↦ ((qtrace u).re : ℂ)) p hH hN ξ y hc hEll hM hupper hρ₀ hρ₁ hw hFl hscale, hf]
    simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · dsimp only [eval]
    rw [funext him, logBandFixedCompact_eq_angular_symbol B Blim χ ρ F φ
      (fun u ↦ ((qtrace u).im : ℂ)) p hH hN ξ y hc hEll hM hupper hρ₀ hρ₁ hw hFl hscale, hf]
    simp only [← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]

private theorem integral_mk_of_integrable {T : Type*} [MeasurableSpace T]
    {τ : Measure T} {f g : T → ℂ} (hf : Integrable f τ) (hg : Integrable g τ) :
    (∫ t, Complex.mk (f t).re (g t).re ∂τ) =
      Complex.mk (∫ t, f t ∂τ).re (∫ t, g t ∂τ).re := by
  have hs (t : T) : Complex.mk (f t).re (g t).re =
      ((f t).re : ℂ) + ((g t).re : ℂ) * Complex.I :=
    (Complex.re_add_im (Complex.mk (f t).re (g t).re)).symm
  simp_rw [hs]
  rw [integral_add hf.re.ofReal (hg.re.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]
  change ((∫ t, RCLike.re (f t) ∂τ : ℝ) : ℂ) +
    ((∫ t, RCLike.re (g t) ∂τ : ℝ) : ℂ) * Complex.I = _
  rw [integral_re hf, integral_re hg]
  exact Complex.re_add_im (Complex.mk _ _)

/-- The physical fixed angular comparison, integrated in time, equals the
four evaluated compactified pairings with the transposed test. All
integrability conditions concern the actual Fourier kernels. -/
theorem integral_logBandAngularCompact_eq_polarizedCompactWeylPairing
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {a c n w R M : ℝ} (Q : P × Space × Space → Mat₂)
    (p : T → P) (H : T → ℝ) (Z : T → PairL²) (y₀ : Space)
    (hχ : χ y₀ = 0) (hc : 0 < c) (hM : 0 ≤ M)
    (hH : ∀ t, 0 < H t) (hN : ∀ t, 0 < Real.log (1 / H t) / a)
    (hEll : ∀ t y d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p t, y) d⟫_ℝ)
    (hupper : ∀ t y ξ, ⟪ξ, (((2 * Real.pi) ^ 2) • B (p t, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : ∀ t, H t * Real.sqrt (1 + M * R ^ 2) ≤ n - w) :
    let B₀ := fun x ↦ ((2 * Real.pi) ^ 2) • B x
    let N := fun t ↦ Real.log (1 / H t) / a
    let q := fun t ↦ logBandAngularCompactSymbol B Blim χ F φ a n w Q (p t) (H t)
    let Q₀ := logBandSmoothCompactMatrix Blim F φ c n w (fun x ↦ (Q x).transpose)
    let v (t : T) (ξ : Space) (i : Fin 2) := (𝓕 (Z t i) : Lp ℂ 2 volume) ξ
    let u (k : Fin 4) (x : T × Space) :=
      (![v x.1 x.2 0, v x.1 x.2 1, v x.1 x.2 0 + v x.1 x.2 1,
        v x.1 x.2 0 + Complex.I * v x.1 x.2 1] : Fin 4 → ℂ) k
    let m (t : T) (x : Space × Space) : Mat₂ := fun i j ↦
      windowMatrixSpatialFourier (q t) ((Real.pi * H t) • (x.1 + x.2)) i j (x.1 - x.2)
    let f (t : T) (k : Fin 4) y ξ :=
      Matrix.trace ((q t y ((2 * Real.pi * H t) • ξ)).transpose *
        weylPolarizationMatrix (Pi.single k 1))
    let g (k : Fin 4) x := Matrix.trace (Q₀ x * weylPolarizationMatrix (Pi.single k 1))
    let K (G : T → Fin 4 → Space → Space → ℂ) k (t : T) (x : Space × Space) :=
      𝓕 (fun y ↦ G t k y ((1 / 2 : ℝ) • (x.1 + x.2))) (x.1 - x.2) *
        (u k (t, x.2) * conj (u k (t, x.1)))
    let Re := fun t k y ξ ↦ ((f t k y ξ).re : ℂ)
    let Im := fun t k y ξ ↦ ((f t k y ξ).im : ℂ)
    let μ := (volume : Measure Space).prod volume
    (∀ t z i j, Integrable (fun y ↦ q t y z i j)) →
    (∀ᵐ t ∂τ, ∀ i j, Integrable (fun x ↦ conj (v t x.1 i) * m t x i j * v t x.2 j) μ) →
    (∀ᵐ t ∂τ, ∀ k, Integrable (fun x ↦
      Matrix.trace ((m t x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
        (u k (t, x.2) * conj (u k (t, x.1)))) μ) →
    (∀ t k z, Integrable (fun y ↦ Re t k y z)) →
    (∀ t k z, Integrable (fun y ↦ Im t k y z)) →
    (∀ k, Integrable (fun x : T × (Space × Space) ↦ K Re k x.1 x.2) (τ.prod μ)) →
    (∀ k, Integrable (fun x : T × (Space × Space) ↦ K Im k x.1 x.2) (τ.prod μ)) →
    (∀ k, Integrable (fun x ↦ timeWeylShiftIntegral volume
      (evaluatedWeylJointAmplitude B₀ χ ρ (fun z ↦ (g k z).re) p H N) (u k) x *
        conj (u k x)) (τ.prod volume)) →
    (∀ k, Integrable (fun x ↦ timeWeylShiftIntegral volume
      (evaluatedWeylJointAmplitude B₀ χ ρ (fun z ↦ (g k z).im) p H N) (u k) x *
        conj (u k x)) (τ.prod volume)) →
    (∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂τ) =
      polarizedCompactWeylPairing τ B₀ χ ρ Q₀ p H N u := by
  intro B₀ N q Q₀ v u m f g K Re Im μ hq hm hU hR hI hKR hKI hAR hAI
  have hext (t : T) (z : Space) : q t y₀ z = 0 := by
    simp only [q, logBandAngularCompactSymbol, hχ, zero_mul, zero_smul]
  have hre (j : Fin 4) :
      evaluatedWeylPairing τ B₀ χ ρ (fun z ↦ (g j z).re) p H N (u j) =
        (∫ t, ∫ x, K Re j t x ∂μ ∂τ).re := by
    rw [evaluatedWeylPairing_eq_re_integral_midpoint _ _ _ _ _ _ _ _ (hAR j)]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [(hKR j).prod_right_ae] with t ht
    rw [integral_prod _ ht]
    apply integral_congr_ae
    refine .of_forall fun ξ ↦ ?_
    apply integral_congr_ae
    refine .of_forall fun η ↦ ?_
    have hs (y : Space) := (logBandAngularCompactSymbol_trace_probes B Blim χ ρ F φ Q
      (weylPolarizationMatrix (Pi.single j 1)) (p t) (hH t) (hN t) ((1 / 2 : ℝ) • (ξ + η)) y
      hc (hEll t y) hM (hupper t y _) hρ₀ hρ₁ hw hFl (hscale t)).1
    exact congrArg (fun F : Space → ℂ ↦ 𝓕 F (ξ - η) * (u j (t, η) * conj (u j (t, ξ))))
      (funext hs)
  have him (j : Fin 4) :
      evaluatedWeylPairing τ B₀ χ ρ (fun z ↦ (g j z).im) p H N (u j) =
        (∫ t, ∫ x, K Im j t x ∂μ ∂τ).re := by
    rw [evaluatedWeylPairing_eq_re_integral_midpoint _ _ _ _ _ _ _ _ (hAI j)]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [(hKI j).prod_right_ae] with t ht
    rw [integral_prod _ ht]
    apply integral_congr_ae
    refine .of_forall fun ξ ↦ ?_
    apply integral_congr_ae
    refine .of_forall fun η ↦ ?_
    have hs (y : Space) := (logBandAngularCompactSymbol_trace_probes B Blim χ ρ F φ Q
      (weylPolarizationMatrix (Pi.single j 1)) (p t) (hH t) (hN t) ((1 / 2 : ℝ) • (ξ + η)) y
      hc (hEll t y) hM (hupper t y _) hρ₀ hρ₁ hw hFl (hscale t)).2
    exact congrArg (fun F : Space → ℂ ↦ 𝓕 F (ξ - η) * (u j (t, η) * conj (u j (t, ξ))))
      (funext hs)
  let J (j : Fin 4) (t : T) :=
    Complex.mk (∫ x, K Re j t x ∂μ).re (∫ x, K Im j t x ∂μ).re
  have hJ (j : Fin 4) : Integrable (J j) τ := by
    have hs (t : T) : J j t = ((∫ x, K Re j t x ∂μ).re : ℂ) +
        ((∫ x, K Im j t x ∂μ).re : ℂ) * Complex.I := (Complex.re_add_im (J j t)).symm
    rw [funext hs]
    exact (hKR j).integral_prod_left.re.ofReal.add
      ((hKI j).integral_prod_left.re.ofReal.mul_const _)
  calc
    _ = ∫ t, ∑ j, J j t ∂τ := by
      apply integral_congr_ae
      filter_upwards [hm, hU, eventually_all.mpr (fun j ↦ (hKR j).prod_right_ae),
        eventually_all.mpr (fun j ↦ (hKI j).prod_right_ae)] with t hmt hUt hRt hIt
      exact narrowWindowWeylPairing_eq_scalar_trace_pairings (q t) (H t) (Z t) y₀
        (hext t) (hq t) hmt hUt (hR t) (hI t) hRt hIt
    _ = ∑ j, ∫ t, J j t ∂τ := integral_finsetSum _ fun j _ ↦ hJ j
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show (∫ t, J j t ∂τ) = _ from
        integral_mk_of_integrable (hKR j).integral_prod_left (hKI j).integral_prod_left]
      rw [← hre j, ← him j]

end

end NLW
