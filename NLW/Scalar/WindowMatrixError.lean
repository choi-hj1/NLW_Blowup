module

public import NLW.Scalar.WindowMatrixPositive
public import NLW.Scalar.WindowWeylNorm

import Mathlib.Tactic.Ring

/-! # Matrix Weyl pairing error for frequency windows

The density of the spatial Fourier transform and the spatially constant part
are integrated against Lebesgue measure and the unit atom at zero, respectively.
The comparison uses the shift moments of the entry envelopes and Plancherel.
-/

public section

namespace NLW

open MeasureTheory WithLp
open scoped ComplexConjugate FourierTransform InnerProductSpace

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)

/-- A Fourier output row of the matrix Weyl action, including the zero shift atom. -/
@[expose] noncomputable def windowMatrixWeylFourierRow
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u : PairL²) (i : Fin 2) : Space → ℂ :=
  ∑ j, (weylFourierOp V (scaledWeylAmplitude (q i j) H) (𝓕 (u j) : L²) +
    weylFourierOp (Measure.dirac 0) (scaledWeylAmplitude (fun _ z ↦ p z i j) H)
      (𝓕 (u j) : L²))

/-- A Fourier output row of the matrix window compression, including the zero shift atom. -/
@[expose] noncomputable def windowMatrixCompressionFourierRow
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u : PairL²) (i : Fin 2) : Space → ℂ :=
  ∑ j, (windowCompressionFourierOp V (q i j) H (𝓕 (u j) : L²) +
    windowCompressionFourierOp (Measure.dirac 0) (fun _ z ↦ p z i j) H (𝓕 (u j) : L²))

/-- The Weyl pairing on physical fields, with the action on the input `u` and
the conjugated test `v`. -/
@[expose] noncomputable def windowMatrixWeylPairing
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u v : PairL²) : ℂ :=
  ∑ i, ∫ ξ, conj ((𝓕 (v i) : L²) ξ) * windowMatrixWeylFourierRow q p H u i ξ

/-- The Fourier compression pairing on physical fields, with the action on the
input `u` and the conjugated test `v`. -/
@[expose] noncomputable def windowMatrixCompressionPairing
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u v : PairL²) : ℂ :=
  ∑ i, ∫ ξ, conj ((𝓕 (v i) : L²) ξ) * windowMatrixCompressionFourierRow q p H u i ξ

/-- The entrywise formula for the compression pairing, in the form used by
the localized matrix form identity. -/
theorem windowMatrixCompressionPairing_eq_sum
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u v : PairL²) :
    windowMatrixCompressionPairing q p H u v =
      ∑ i, ∫ ξ, conj ((𝓕 (v i) : L²) ξ) * ∑ j,
        (windowCompressionFourierOp V (q i j) H (𝓕 (u j) : L²) ξ +
          windowCompressionFourierOp (Measure.dirac 0) (fun _ z ↦ p z i j)
            H (𝓕 (u j) : L²) ξ) := by
  simp only [windowMatrixCompressionPairing, windowMatrixCompressionFourierRow,
    Finset.sum_apply, Pi.add_apply]

private theorem pairing_row_integrable {f : Space → ℂ} (hf : MemLp f 2 V) (w : L²) :
    Integrable (fun ξ ↦ conj (w ξ) * f ξ) V := by
  apply (L2.integrable_inner (𝕜 := ℂ) w (hf.toLp f)).congr
  filter_upwards [hf.coeFn_toLp] with ξ hξ
  rw [RCLike.inner_apply', hξ]

private theorem pairing_row_eq_inner {f : Space → ℂ} (hf : MemLp f 2 V) (w : L²) :
    (∫ ξ, conj (w ξ) * f ξ) = ⟪w, hf.toLp f⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ξ hξ
  rw [RCLike.inner_apply', hξ]

/-- Plancherel identifies the Fourier formula with the physical-space inner
product against the inverse Fourier transform of the matrix Weyl output. -/
theorem windowMatrixWeylPairing_eq_inner
    (q : Fin 2 → Fin 2 → Space → Space → ℂ) (p : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (H : ℝ) (u v : PairL²) (hu : ∀ i, MemLp (windowMatrixWeylFourierRow q p H u i) 2 V) :
    windowMatrixWeylPairing q p H u v =
      ⟪v, (toLp 2 (fun i ↦ 𝓕⁻ ((hu i).toLp (windowMatrixWeylFourierRow q p H u i))) : PairL²)⟫_ℂ := by
  simp only [windowMatrixWeylPairing, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  exact pairing_row_eq_inner (hu i) _

private theorem norm_pairing_row_le {f : Space → ℂ} (hf : MemLp f 2 V) (w : L²) :
    ‖∫ ξ, conj (w ξ) * f ξ‖ ≤ ‖w‖ * lpNorm f 2 V := by
  rw [pairing_row_eq_inner hf w, ← toReal_eLpNorm, ← Lp.norm_toLp f hf]
  exact norm_inner_le_norm _ _

/-- The matrix Weyl and compression rows belong to L², both pairing densities
are integrable, and their pairing difference gains one factor of `H`. The
coefficient includes the second shift moment, the integrated second derivative
envelope, and the second derivative envelope of the spatially constant part. -/
theorem norm_windowMatrixWeylPairing_sub_windowMatrixCompressionPairing_le
    {q : Fin 2 → Fin 2 → Space → Space → ℂ} {p : Space → Matrix (Fin 2) (Fin 2) ℂ}
    {A B : Fin 2 → Fin 2 → Space → ℝ} {A₀ B₀ : Fin 2 → Fin 2 → ℝ}
    {H : ℝ} (hH : 0 < H)
    (hq : ∀ i j, Measurable (Function.uncurry (q i j)))
    (hreg : ∀ i j, ∀ᵐ l ∂V,
      Differentiable ℝ (q i j l) ∧ Differentiable ℝ (fderiv ℝ (q i j l)))
    (hA : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖q i j l z‖ ≤ A i j l)
    (hB : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖fderiv ℝ (fderiv ℝ (q i j l)) z‖ ≤ B i j l)
    (hAi : ∀ i j, Integrable (A i j))
    (hA₂ : ∀ i j, Integrable (fun l ↦ ‖l‖ ^ 2 * A i j l))
    (hBi : ∀ i j, Integrable (B i j))
    (hp : ∀ i j, Differentiable ℝ (fun z ↦ p z i j))
    (hp₂ : ∀ i j, Differentiable ℝ (fderiv ℝ (fun z ↦ p z i j)))
    (hpA : ∀ i j z, ‖p z i j‖ ≤ A₀ i j)
    (hpB : ∀ i j z, ‖fderiv ℝ (fderiv ℝ (fun z ↦ p z i j)) z‖ ≤ B₀ i j)
    (u v : PairL²) :
    (∀ i, MemLp (windowMatrixWeylFourierRow q p H u i) 2 V ∧
      MemLp (windowMatrixCompressionFourierRow q p H u i) 2 V ∧
      Integrable (fun ξ ↦ conj ((𝓕 (v i) : L²) ξ) * windowMatrixWeylFourierRow q p H u i ξ) V ∧
      Integrable (fun ξ ↦
        conj ((𝓕 (v i) : L²) ξ) * windowMatrixCompressionFourierRow q p H u i ξ) V) ∧
    ‖windowMatrixWeylPairing q p H u v - windowMatrixCompressionPairing q p H u v‖ ≤
      H * (∑ i, ∑ j,
        (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A i j l) + (∫ l, B i j l) + B₀ i j)) *
        ‖u‖ * ‖v‖ := by
  let U (j : Fin 2) : L² := 𝓕 (u j)
  let W (i : Fin 2) := windowMatrixWeylFourierRow q p H u i
  let K (i : Fin 2) := windowMatrixCompressionFourierRow q p H u i
  let c (i j : Fin 2) : ℝ :=
    windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A i j l) + (∫ l, B i j l) + B₀ i j
  have hU (j : Fin 2) : MemLp (U j) 2 V := Lp.memLp _
  have hrows (i : Fin 2) :
      MemLp (W i) 2 V ∧ MemLp (K i) 2 V ∧
        lpNorm (W i - K i) 2 V ≤ ∑ j, H * c i j * ‖u j‖ := by
    obtain ⟨hW, hK, hdiff⟩ := lpNorm_weylFourierOp_sub_windowCompressionFourierOp_row_le
      i hH (hq i) (hreg i) (hA i) (hB i) (hAi i) (hA₂ i) (hBi i) hU
    obtain ⟨hW₀, hK₀, hdiff₀⟩ := lpNorm_weylFourierOp_sub_windowCompressionFourierOp_row_le
      (μ := Measure.dirac (0 : Space)) (q := fun i j _ z ↦ p z i j)
      (A := fun i j _ ↦ A₀ i j) (B := fun i j _ ↦ B₀ i j) i hH
      (fun j ↦ (hp i j).continuous.measurable.comp measurable_snd)
      (fun j ↦ .of_forall fun _ ↦ ⟨hp i j, hp₂ i j⟩)
      (fun j ↦ .of_forall fun _ ↦ hpA i j) (fun j ↦ .of_forall fun _ ↦ hpB i j)
      (fun _ ↦ integrable_dirac (by simp)) (fun _ ↦ integrable_dirac (by simp))
      (fun _ ↦ integrable_dirac (by simp)) hU
    simp only [integral_dirac, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, mul_zero, zero_add] at hdiff₀
    have hnorm (j : Fin 2) : lpNorm (U j : Space → ℂ) 2 V = ‖u j‖ :=
      Lp.norm_fourier_eq (u j)
    dsimp only [W, K]
    rw [windowMatrixWeylFourierRow, windowMatrixCompressionFourierRow,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine ⟨hW.add hW₀, hK.add hK₀, ?_⟩
    rw [add_sub_add_comm]
    refine (lpNorm_add_le (hW.sub hK) (by norm_num)).trans ((add_le_add hdiff hdiff₀).trans_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnorm]
    dsimp only [c]
    ring
  refine ⟨fun i ↦ ⟨(hrows i).1, (hrows i).2.1,
    pairing_row_integrable (hrows i).1 _, pairing_row_integrable (hrows i).2.1 _⟩, ?_⟩
  have hc (i j : Fin 2) : 0 ≤ c i j := by
    have hApos := (hA i j).mono fun l hl ↦ (norm_nonneg (q i j l 0)).trans (hl 0)
    have hBpos := (hB i j).mono fun l hl ↦
      (norm_nonneg (fderiv ℝ (fderiv ℝ (q i j l)) 0)).trans (hl 0)
    exact add_nonneg
      (add_nonneg (mul_nonneg (by unfold windowWeylErrorConstant; positivity)
        (integral_nonneg_of_ae (hApos.mono fun l hl ↦ mul_nonneg (sq_nonneg ‖l‖) hl)))
        (integral_nonneg_of_ae hBpos))
      ((norm_nonneg (fderiv ℝ (fderiv ℝ (fun z ↦ p z i j)) 0)).trans (hpB i j 0))
  rw [windowMatrixWeylPairing, windowMatrixCompressionPairing, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖(∫ ξ, conj ((𝓕 (v i) : L²) ξ) * W i ξ) -
        ∫ ξ, conj ((𝓕 (v i) : L²) ξ) * K i ξ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v i‖ * ∑ j, H * c i j * ‖u j‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← integral_sub (pairing_row_integrable (hrows i).1 _)
        (pairing_row_integrable (hrows i).2.1 _)]
      simp only [← mul_sub]
      exact ((norm_pairing_row_le ((hrows i).1.sub (hrows i).2.1) (𝓕 (v i))).trans
        (mul_le_mul_of_nonneg_left (hrows i).2.2 (norm_nonneg _))).trans_eq
        (by rw [Lp.norm_fourier_eq])
    _ ≤ ∑ i, ∑ j, ‖v‖ * (H * c i j * ‖u‖) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul (PiLp.norm_apply_le v i)
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) (mul_nonneg hH.le (hc i j)))
        (mul_nonneg (mul_nonneg hH.le (hc i j)) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

end NLW
