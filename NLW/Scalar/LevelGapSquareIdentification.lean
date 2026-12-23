module

public import NLW.Scalar.LevelPhysicalGapEnergy
public import NLW.Scalar.WeylMetricGradient
import all NLW.Scalar.WeylMetricGradient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Identification of the weighted physical Hill squares

The four ordered products carry opposite signs for the Hill generator and
for the two squares. The half-density drift enters separately as a commutator.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace Matrix SchwartzMap

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The principal Hill matrix of the localized test is the sum of the cutoff
square and the explicit Cholesky square used for the physical phase. -/
theorem annular_gap_cholesky_principal_eq
    (M A : ℝ × ℝ → Mat) (χ : ℝ × ℝ → ℝ)
    (hpos : ∀ x, χ x ≠ 0 → (annularEnergyMatrix M A (0, 1) x).PosDef)
    (x : ℝ × ℝ) :
    let Q := χ x ^ 2 • M x
    let C := χ x • (1 : Mat)
    let R := χ x • cholesky2 (annularEnergyMatrix M A (0, 1) x)
    χ x ^ 2 • fderiv ℝ M x (0, 1) + (A x)ᵀ * Q + Q * A x = Cᵀ * C + Rᵀ * R := by
  intro Q C R
  have hR : Rᵀ * R = χ x ^ 2 • annularEnergyMatrix M A (0, 1) x := by
    by_cases hx : χ x = 0
    · simp [R, hx]
    · exact transpose_smul_cholesky2_mul_self (hpos x hx) (χ x)
  have hC : Cᵀ * C = χ x ^ 2 • (1 : Mat) := by
    simp only [C, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      mul_one, smul_smul, pow_two]
  simp only [Q, hC, hR, annularEnergyMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  abel

/-- The physical metric radius is varied at fixed covector. Its derivative
carries the radial derivative of the cutoff as well as that of the Hill
metric. Only the angular derivative receives the reciprocal scale. -/
theorem hasDerivAt_annular_gap_physical_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ × ℝ → E} {χ : ℝ → ℝ} {k θ H : ℝ → ℝ} {a k' χ' : ℝ}
    (hM : DifferentiableAt ℝ M (k a, θ a))
    (hχ : HasDerivAt χ χ' (k a))
    (hk : HasDerivAt k k' a) (hθ : HasDerivAt θ (H a)⁻¹ a) :
    HasDerivAt (fun t ↦ χ (k t) ^ 2 • M (k t, θ t))
      ((H a)⁻¹ • (χ (k a) ^ 2 • fderiv ℝ M (k a, θ a) (0, 1)) +
        ((2 * χ (k a) * χ' * k') • M (k a, θ a) +
          χ (k a) ^ 2 • fderiv ℝ M (k a, θ a) (k', 0))) a := by
  let D := fderiv ℝ M (k a, θ a)
  have hdir : D (k', (H a)⁻¹) = (H a)⁻¹ • D (0, 1) + D (k', 0) := by
    rw [show (k', (H a)⁻¹) = (H a)⁻¹ • ((0 : ℝ), (1 : ℝ)) + (k', 0) by
      ext <;> simp, map_add, map_smul]
  have hD : HasFDerivAt M D (k a, θ a) := hM.hasFDerivAt
  have hp : HasDerivAt (fun t ↦ (k t, θ t)) (k', (H a)⁻¹) a := HasDerivAt.prodMk hk hθ
  have hm : HasDerivAt (fun t ↦ M (k t, θ t)) (D (k', (H a)⁻¹)) a :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := M) (l' := D) a hD hp
  rw [hdir] at hm
  have hc : HasDerivAt (fun t ↦ χ (k t) ^ 2) (2 * χ (k a) * χ' * k') a := by
    simpa only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
      using HasDerivAt.fun_pow (hχ.comp a hk) 2
  simpa only [D, smul_add, smul_smul, mul_comm (χ (k a) ^ 2) ((H a)⁻¹),
    add_assoc, add_left_comm, add_comm] using HasDerivAt.fun_smul hc hm

/-- The error in one ordered Weyl product uses the actual midpoint of
each factor and translates the input by the sum of the two shifts. -/
theorem weyl_fourier_op_comp_sub_principal_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Space → ℂ) (u : Space → ℂ) (x : Space)
    (hc : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν))
    (hp : Integrable (fun p : Space × Space ↦
      q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))) (μ.prod ν)) :
    weylFourierOp μ q (weylFourierOp ν f u) x -
      weylPairIntegral μ ν (fun p y ↦ q p.1 y * f p.2 y) u x =
    weylPairIntegral μ ν (fun p y ↦
      q p.1 (y + (1 / 2 : ℝ) • p.2) * f p.2 (y - (1 / 2 : ℝ) • p.1) -
        q p.1 y * f p.2 y) u x := by
  rw [weyl_fourier_op_comp_of_integrable q f u x hc]
  simp only [weylPairIntegral]
  rw [← integral_sub hc hp]
  simp only [weylComposeAmplitude, sub_mul]

/-- A Weyl square pairs the reflected adjoint composition against the
input. Its principal product and the exact midpoint defect contribute
separately to the square integral. This form does not truncate the input
frequencies. -/
theorem integral_weyl_square_eq_principal_add_midpoint_defect
    {μ : Measure Space} [SFinite μ] (q : Space → Space → ℂ) (u : Space → ℂ) :
    let ν := μ.map (fun z : Space ↦ -z)
    let qstar (z y : Space) := conj (q (-z) y)
    let v := weylFourierOp μ q u
    let P := weylPairIntegral ν μ (fun p y ↦ qstar p.1 y * q p.2 y) u
    let D := weylPairIntegral ν μ (fun p y ↦
      qstar p.1 (y + (1 / 2 : ℝ) • p.2) * q p.2 (y - (1 / 2 : ℝ) • p.1) -
        qstar p.1 y * q p.2 y) u
    Integrable (fun p : Space × Space ↦
      q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * u (p.2 - p.1) * conj (v p.2)) (μ.prod volume) →
    (∀ x, Integrable (fun p : Space × Space ↦
      weylComposeAmplitude qstar q p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (ν.prod μ)) →
    (∀ x, Integrable (fun p : Space × Space ↦
      qstar p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      q p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))) (ν.prod μ)) →
    Integrable (fun x ↦ P x * conj (u x)) volume →
    Integrable (fun x ↦ D x * conj (u x)) volume →
    (↑(∫ x, ‖v x‖ ^ 2) : ℂ) =
      (∫ x, P x * conj (u x)) + ∫ x, D x * conj (u x) := by
  intro ν qstar v P D hK hc hp hP hD
  have : SFinite ν := inferInstanceAs (SFinite (μ.map (fun z : Space ↦ -z)))
  have hprod (x : Space) : weylFourierOp ν qstar v x = P x + D x := by
    have h := weyl_fourier_op_comp_sub_principal_eq qstar q u x (hc x) (hp x)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hadj : (∫ x, v x * conj (v x)) = ∫ x, u x * conj (weylFourierOp ν qstar v x) := by
    exact integral_weyl_fourier_op_adjoint_of_integrable q u v hK
  have h := congrArg (starRingEnd ℂ) hadj
  simp only [← integral_conj, map_mul, Complex.conj_conj] at h
  calc
    _ = ∫ x, conj (v x) * v x := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        change (↑(‖v x‖ ^ 2) : ℂ) = conj (v x) * v x
        rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
    _ = ∫ x, (P x + D x) * conj (u x) := by
      change (∫ x, conj (v x) * v x) = ∫ x, conj (u x) * weylFourierOp ν qstar v x at h
      simpa only [mul_comm (conj (u _)), hprod] using h
    _ = _ := by simp only [add_mul, integral_add hP hD]

section PrincipalPairing

/-- Cancellation of physical symbols implies cancellation of their Weyl
pairings. Each term may have its own shift space and measure, such as a
one-shift fast derivative or the two shifts of a principal product. Any
sign is included in the corresponding amplitude. -/
theorem sum_weyl_pairings_eq_zero_of_sum_inverse_symbols
    {ι : Type*} [Fintype ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    (μ : ∀ i, Measure (Z i)) [∀ i, SFinite (μ i)]
    (s : ∀ i, Z i → Space) (hs : ∀ i, Measurable (s i))
    (q : ∀ i, Z i → Space → ℂ) (f g : 𝓢(Space, ℂ))
    (hq : ∀ i η, Integrable (fun z ↦ q i z η) (μ i))
    (hK : ∀ i, Integrable (fun p : Z i × Space ↦
      q i p.1 (p.2 - (1 / 2 : ℝ) • s i p.1) *
        (f (p.2 - s i p.1) * conj (g p.2))) ((μ i).prod volume))
    (hsym : ∀ η y, ∑ i, (∫ z, shiftPhase (s i z) y * q i z η ∂(μ i)) = 0) :
    (∑ i, ∫ ξ, (∫ z, q i z (ξ - (1 / 2 : ℝ) • s i z) *
      f (ξ - s i z) ∂(μ i)) * conj (g ξ)) = 0 := by
  classical
  let K (i : ι) (η : Space) := ∫ z, q i z η *
    (f (η - (1 / 2 : ℝ) • s i z) * conj (g (η + (1 / 2 : ℝ) • s i z))) ∂(μ i)
  have hKi (i : ι) : Integrable (K i) volume := by
    let T (p : Z i × Space) := (p.1, p.2 + (1 / 2 : ℝ) • s i p.1)
    have hT : MeasurePreserving T ((μ i).prod (volume : Measure Space)) ((μ i).prod volume) :=
      MeasurePreserving.skew_product (g := fun z ξ ↦ ξ + (1 / 2 : ℝ) • s i z)
        (MeasurePreserving.id (μ i))
        (measurable_snd.add (((hs i).comp measurable_fst).const_smul (1 / 2 : ℝ)))
        (.of_forall fun _ ↦ map_add_right_eq_self volume _)
    have hM : Integrable (fun p : Z i × Space ↦ q i p.1 p.2 *
        (f (p.2 - (1 / 2 : ℝ) • s i p.1) *
          conj (g (p.2 + (1 / 2 : ℝ) • s i p.1)))) ((μ i).prod volume) := by
      refine (hT.integrable_comp_of_integrable (hK i)).congr (.of_forall fun p ↦ ?_)
      dsimp only [T, Function.comp_apply]
      have hhalf : (1 / 2 : ℝ) • s i p.1 + (1 / 2 : ℝ) • s i p.1 = s i p.1 := by
        rw [← add_smul]
        norm_num
      have hsub : p.2 + (1 / 2 : ℝ) • s i p.1 - s i p.1 =
          p.2 - (1 / 2 : ℝ) • s i p.1 := by
        calc
          _ = p.2 + (1 / 2 : ℝ) • s i p.1 -
              ((1 / 2 : ℝ) • s i p.1 + (1 / 2 : ℝ) • s i p.1) :=
            congrArg (fun d ↦ p.2 + (1 / 2 : ℝ) • s i p.1 - d) hhalf.symm
          _ = _ := by abel
      rw [add_sub_cancel_right, hsub]
    exact hM.integral_prod_right
  simp_rw [fun i ↦ integral_weyl_pairing_eq_midpoint (q i) (s i) (hs i) f g (hK i)]
  change (∑ i, ∫ η, K i η) = _
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hKi i)]
  apply integral_eq_zero_of_ae
  exact .of_forall fun η ↦ by
    obtain ⟨k, hk⟩ := exists_schwartz_midpoint_test f g η
    simp only [K, ← hk]
    simp_rw [fun i ↦ integral_shift_test_eq_inverse_symbol (hq i η) (hs i) k]
    have hi (i : ι) : Integrable (fun y ↦
        (∫ z, shiftPhase (s i z) y * q i z η ∂(μ i)) * 𝓕 (k : Space → ℂ) y) volume := by
      have hcont : Continuous (fun y ↦ ∫ z, shiftPhase (s i z) y * q i z η ∂(μ i)) := by
        apply continuous_of_dominated
        · intro y
          exact ((continuous_shiftPhase.measurable.comp ((hs i).prodMk measurable_const)
            ).aestronglyMeasurable.mul (hq i η).aestronglyMeasurable)
        · intro y
          exact .of_forall fun z ↦ by rw [norm_mul, norm_shiftPhase, one_mul]
        · exact (hq i η).norm
        · exact .of_forall fun z ↦ (continuous_shiftPhase.comp (continuous_const.prodMk
            continuous_id)).mul continuous_const
      refine ((𝓕 k : 𝓢(Space, ℂ)).integrable.norm.const_mul
        (∫ z, ‖q i z η‖ ∂(μ i))).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact (hcont.mul (𝓕 k : 𝓢(Space, ℂ)).continuous).aestronglyMeasurable
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [norm_mul, norm_shiftPhase, one_mul] using
          (norm_integral_le_integral_norm (fun z ↦ shiftPhase (s i z) y * q i z η))
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
    simp only [← Finset.sum_mul, hsym, zero_mul, integral_zero, Pi.zero_apply]

/-- At a common midpoint the inverse symbol of an ordered product is the
ordinary product of the two inverse symbols, in the same order. -/
theorem integral_shiftPhase_principal_product
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q f : Space → ℂ) (y : Space) :
    (∫ p : Space × Space, shiftPhase (p.1 + p.2) y * (q p.1 * f p.2) ∂(μ.prod ν)) =
      (∫ z, shiftPhase z y * q z ∂μ) * (∫ z, shiftPhase z y * f z ∂ν) := by
  have hphase (z w : Space) : shiftPhase (z + w) y = shiftPhase z y * shiftPhase w y := by
    simp only [shiftPhase, inner_add_left]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hphase, mul_mul_mul_comm]
  exact integral_prod_mul (f := fun z ↦ shiftPhase z y * q z)
    (g := fun z ↦ shiftPhase z y * f z)

/-- Reconstructing an ordered two-shift principal product gives ordinary
matrix multiplication, with an independent shift measure for each factor. -/
theorem integral_shiftPhase_principal_matrix_product
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Matrix (Fin 2) (Fin 2) ℂ)
    (hq : ∀ i j, Integrable (fun z ↦ q z i j) μ)
    (hf : ∀ i j, Integrable (fun z ↦ f z i j) ν)
    (i l : Fin 2) (y : Space) :
    (∫ p : Space × Space, shiftPhase (p.1 + p.2) y * (q p.1 * f p.2) i l ∂(μ.prod ν)) =
      (Matrix.of (fun i j ↦ ∫ z, shiftPhase z y * q z i j ∂μ) *
        Matrix.of (fun i j ↦ ∫ z, shiftPhase z y * f z i j ∂ν)) i l := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ]
  · exact Finset.sum_congr rfl fun j _ ↦ integral_shiftPhase_principal_product
      (fun z ↦ q z i j) (fun z ↦ f z j l) y
  · intro j _
    have h := (hq i j).mul_prod (hf j l)
    refine h.norm.mono' (?_) (.of_forall fun p ↦ by rw [norm_mul, norm_shiftPhase, one_mul])
    exact (continuous_shiftPhase.measurable.comp
      ((measurable_fst.add measurable_snd).prodMk measurable_const)).aestronglyMeasurable.mul
      h.aestronglyMeasurable

/-- The fast derivative, both ordered generator products, and the negatives
of the cutoff and Cholesky principal squares cancel on a physical slice.
The inverse-transform hypotheses specify the five symbol realizations at the
physical midpoint, allowing independent measures for each factor. -/
theorem sum_annular_gap_principal_weyl_pairings_eq_zero
    (M A : ℝ × ℝ → Mat) (χ : ℝ × ℝ → ℝ) (phase : Space → Space → ℝ × ℝ)
    (hpos : ∀ x, χ x ≠ 0 → (annularEnergyMatrix M A (0, 1) x).PosDef)
    (i j : Fin 2) {Z : Fin 5 → Type*} [∀ n, MeasurableSpace (Z n)]
    (μ : ∀ n, Measure (Z n)) [∀ n, SFinite (μ n)]
    (s : ∀ n, Z n → Space) (hs : ∀ n, Measurable (s n))
    (q : ∀ n, Z n → Space → ℂ) (f g : 𝓢(Space, ℂ))
    (hq : ∀ n η, Integrable (fun z ↦ q n z η) (μ n))
    (hK : ∀ n, Integrable (fun p : Z n × Space ↦
      q n p.1 (p.2 - (1 / 2 : ℝ) • s n p.1) *
        (f (p.2 - s n p.1) * conj (g p.2))) ((μ n).prod volume))
    (hSymbol : ∀ y η,
      let x := phase y η
      let Q := χ x ^ 2 • M x
      let C := χ x • (1 : Mat)
      let R := χ x • cholesky2 (annularEnergyMatrix M A (0, 1) x)
      ∀ n, (∫ z, shiftPhase (s n z) y * q n z η ∂(μ n)) =
        (![χ x ^ 2 • fderiv ℝ M x (0, 1), (A x)ᵀ * Q, Q * A x, -(Cᵀ * C), -(Rᵀ * R)]
          n i j : ℝ)) :
    (∑ n, ∫ ξ, (∫ z, q n z (ξ - (1 / 2 : ℝ) • s n z) *
      f (ξ - s n z) ∂(μ n)) * conj (g ξ)) = 0 := by
  apply sum_weyl_pairings_eq_zero_of_sum_inverse_symbols μ s hs q f g hq hK
  intro η y
  rw [Finset.sum_congr rfl (fun n _ ↦ hSymbol y η n), ← Complex.ofReal_sum]
  apply Complex.ofReal_eq_zero.mpr
  have h := congrArg (fun N : Mat ↦ N i j)
    (annular_gap_cholesky_principal_eq M A χ hpos (phase y η))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.add_apply, Matrix.neg_apply] at h ⊢
  linear_combination h

end PrincipalPairing

/-- Reflecting shifts and conjugating amplitudes reconstructs the conjugate
physical symbol. For a matrix, using the transposed entries therefore
reconstructs the adjoint matrix. -/
theorem integral_shiftPhase_reflect_conj (μ : Measure Space)
    (q : Space → ℂ) (y : Space) :
    (∫ z, shiftPhase z y * conj (q (-z)) ∂(μ.map (fun z : Space ↦ -z))) =
      conj (∫ z, shiftPhase z y * q z ∂μ) := by
  change (∫ z, shiftPhase z y * conj (q (-z)) ∂(μ.map (MeasurableEquiv.neg Space))) = _
  rw [integral_map_equiv (MeasurableEquiv.neg Space), ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change shiftPhase (-z) y * conj (q (-(-z))) = conj (shiftPhase z y * q z)
    rw [neg_neg, map_mul, shiftPhase, shiftPhase, ← Complex.exp_conj]
    simp only [inner_neg_left, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- Spatial Plancherel for the same real two-row pairing used in the
uncompressed physical Hill derivative. The Fourier outputs may be any
almost-everywhere representatives of the operator actions. -/
theorem annular_gap_pairing_eq_fourier_integrals (z v : GapL²)
    {z₁ z₂ v₁ v₂ : Space → ℂ}
    (hz₁ : (𝓕 z.fst : L²) =ᵐ[volume] z₁) (hz₂ : (𝓕 z.snd : L²) =ᵐ[volume] z₂)
    (hv₁ : (𝓕 v.fst : L²) =ᵐ[volume] v₁) (hv₂ : (𝓕 v.snd : L²) =ᵐ[volume] v₂) :
    inner ℝ z v =
      ((∫ ξ, v₁ ξ * conj (z₁ ξ)) + (∫ ξ, v₂ ξ * conj (z₂ ξ))).re := by
  have hf (u w : L²) {U V : Space → ℂ}
      (hu : (𝓕 u : L²) =ᵐ[volume] U) (hw : (𝓕 w : L²) =ᵐ[volume] V) :
      inner ℂ u w = ∫ ξ, V ξ * conj (U ξ) := by
    rw [← Lp.inner_fourier_eq u w, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hw] with x hx hy
    rw [RCLike.inner_apply, hx, hy]
  have hre (u w : L²) : inner ℝ u w = (inner ℂ u w).re := by
    rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ), ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u w)]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_eq_re_inner ℂ (u x) (w x))
  rw [WithLp.prod_inner_apply]
  change inner ℝ z.fst v.fst + inner ℝ z.snd v.snd = _
  rw [hre, hre, hf _ _ hz₁ hv₁, hf _ _ hz₂ hv₂, Complex.add_re]

/-- The five principal terms cancel in the real Hilbert pairing itself.
The output profiles are the Fourier actions of the individual signed
symbols, including the two negative square products. -/
theorem sum_annular_gap_principal_pairings_eq_zero
    (M A : ℝ × ℝ → Mat) (χ : ℝ × ℝ → ℝ) (phase : Space → Space → ℝ × ℝ)
    (hpos : ∀ x, χ x ≠ 0 → (annularEnergyMatrix M A (0, 1) x).PosDef)
    {Z : Fin 5 → Type*} [∀ n, MeasurableSpace (Z n)]
    (μ : ∀ n, Measure (Z n)) [∀ n, SFinite (μ n)]
    (s : ∀ n, Z n → Space) (hs : ∀ n, Measurable (s n))
    (q : ∀ n, Z n → Space → Matrix (Fin 2) (Fin 2) ℂ) (f : Fin 2 → 𝓢(Space, ℂ))
    (z : GapL²) (P : Fin 5 → GapL²)
    (hz₁ : (𝓕 z.fst : L²) =ᵐ[volume] f 0) (hz₂ : (𝓕 z.snd : L²) =ᵐ[volume] f 1)
    (hP₁ : ∀ n, (𝓕 (P n).fst : L²) =ᵐ[volume] fun ξ ↦
      ∑ j, ∫ p, q n p (ξ - (1 / 2 : ℝ) • s n p) 0 j * f j (ξ - s n p) ∂(μ n))
    (hP₂ : ∀ n, (𝓕 (P n).snd : L²) =ᵐ[volume] fun ξ ↦
      ∑ j, ∫ p, q n p (ξ - (1 / 2 : ℝ) • s n p) 1 j * f j (ξ - s n p) ∂(μ n))
    (hq : ∀ n i j η, Integrable (fun p ↦ q n p η i j) (μ n))
    (hK : ∀ n i j, Integrable (fun p : Z n × Space ↦
      q n p.1 (p.2 - (1 / 2 : ℝ) • s n p.1) i j *
        (f j (p.2 - s n p.1) * conj (f i p.2))) ((μ n).prod volume))
    (hSymbol : ∀ y η,
      let x := phase y η
      let Q := χ x ^ 2 • M x
      let C := χ x • (1 : Mat)
      let R := χ x • cholesky2 (annularEnergyMatrix M A (0, 1) x)
      ∀ n i j, (∫ p, shiftPhase (s n p) y * q n p η i j ∂(μ n)) =
        (![χ x ^ 2 • fderiv ℝ M x (0, 1), (A x)ᵀ * Q, Q * A x, -(Cᵀ * C), -(Rᵀ * R)]
          n i j : ℝ)) :
    (∑ n, inner ℝ z (P n)) = 0 := by
  let K (n : Fin 5) (i j : Fin 2) (ξ : Space) :=
    (∫ p, q n p (ξ - (1 / 2 : ℝ) • s n p) i j * f j (ξ - s n p) ∂(μ n)) *
      conj (f i ξ)
  have hi (n : Fin 5) (i j : Fin 2) : Integrable (K n i j) volume := by
    simpa only [K, ← integral_mul_const, mul_assoc] using (hK n i j).integral_prod_right
  have hcancel (i j : Fin 2) : (∑ n, ∫ ξ, K n i j ξ) = 0 :=
    sum_annular_gap_principal_weyl_pairings_eq_zero M A χ phase hpos i j μ s hs
      (fun n p η ↦ q n p η i j) (f j) (f i) (fun n η ↦ hq n i j η) (fun n ↦ hK n i j)
      (fun y η n ↦ hSymbol y η n i j)
  have hentry (n : Fin 5) : inner ℝ z (P n) =
      ((∑ j, ∫ ξ, K n 0 j ξ) + (∑ j, ∫ ξ, K n 1 j ξ)).re := by
    rw [annular_gap_pairing_eq_fourier_integrals z (P n) hz₁ hz₂ (hP₁ n) (hP₂ n)]
    simp only [Finset.sum_mul, K, integral_finsetSum Finset.univ (fun j _ ↦ hi n 0 j),
      integral_finsetSum Finset.univ (fun j _ ↦ hi n 1 j)]
  have hrow (i : Fin 2) : (∑ n, (∑ j, ∫ ξ, K n i j ξ).re) = 0 := by
    change (∑ n, Complex.reCLM (∑ j, ∫ ξ, K n i j ξ)) = 0
    rw [← map_sum, Finset.sum_comm]
    simp only [hcancel, Finset.sum_const_zero, Complex.reCLM_apply, Complex.zero_re]
  simp_rw [hentry, Complex.add_re]
  rw [Finset.sum_add_distrib, hrow 0, hrow 1, add_zero]

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Op" => E →L[ℝ] E
local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- Algebraic expansion of the differentiated pairing. The principal
products enter through their symbol pairings; the differences with the
ordered operator products are retained individually. The drift inputs are
its action on the evolving vector and on the metric output. -/
theorem annular_gap_weighted_square_pairing_eq
    (H W W' : ℝ) (Q Q' Qfast Qslow C R : Op)
    (z Az AstarQz Bz BQz u pAQ pQA pCC pRR : E)
    (hQ' : Q' z = H⁻¹ • Qfast z + Qslow z)
    (hA : ⟪Az, Q z⟫ = ⟪z, AstarQz⟫)
    (hB : ⟪Bz, Q z⟫ = -⟪z, BQz⟫)
    (hprincipal : ⟪z, Qfast z + pAQ + pQA⟫ = ⟪z, pCC + pRR⟫) :
    let dz := H⁻¹ • Az + u - Bz
    W' * ⟪z, Q z⟫ + W * (⟪dz, Q z⟫ + ⟪z, Q' z + Q dz⟫) =
      (W * H⁻¹) * (‖C z‖ ^ 2 + ‖R z‖ ^ 2) +
      (W * H⁻¹) * (⟪z, AstarQz - pAQ⟫ + ⟪z, Q Az - pQA⟫ -
        ⟪z, C.adjoint (C z) - pCC⟫ - ⟪z, R.adjoint (R z) - pRR⟫) +
      W * (⟪z, BQz - Q Bz⟫ + ⟪z, Qslow z⟫ + ⟪u, Q z⟫ + ⟪z, Q u⟫) +
      W' * ⟪z, Q z⟫ := by
  intro dz
  simp only [dz, hQ', map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hA, hB,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hprincipal ⊢
  linear_combination (W * H⁻¹) * hprincipal

/-- The squared-ramp weight, divided by the positive physical scale, is
the squared weight on each of the two Weyl factors. -/
theorem annular_gap_squared_ramp_div_scale (r F H : ℝ) (hH : 0 < H) :
    (r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * H⁻¹ =
      (r * Real.exp (-F) * H ^ (-(1 / 4) : ℝ)) ^ 2 := by
  have he : Real.exp (-2 * F) = Real.exp (-F) * Real.exp (-F) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : H ^ (1 / 2 : ℝ) * H⁻¹ =
      H ^ (-(1 / 4) : ℝ) * H ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hH, ← Real.rpow_add hH]
    congr 1
    ring
  rw [he, mul_assoc, hpow]
  ring

/-- Integrating the exact derivative moves the four signed product errors,
the drift, the slow derivative, the lower-order pairings and the weight
derivative to the opposite side of the two Weyl squares. -/
theorem integral_annular_gap_weighted_squares_eq
    {a b δ : ℝ} {r F H r' F' : ℝ → ℝ}
    {z Az AstarQz Bz BQz u pAQ pQA pCC pRR : ℝ → E}
    {Q Q' Qfast Qslow C R : ℝ → Op}
    (ha : r a = 0 ∨ ⟪z a, Q a (z a)⟫ = 0)
    (hb : r b = 0 ∨ ⟪z b, Q b (z b)⟫ = 0)
    (hH : ∀ t ∈ uIcc a b, 0 < H t)
    (hHd : ∀ t ∈ uIcc a b, HasDerivAt H (-δ * H t) t)
    (hr : ∀ t ∈ uIcc a b, HasDerivAt r (r' t) t)
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (F' t) t)
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q (Q' t) t)
    (hQ' : ∀ t ∈ uIcc a b, Q' t (z t) = (H t)⁻¹ • Qfast t (z t) + Qslow t (z t))
    (hA : ∀ t ∈ uIcc a b, ⟪Az t, Q t (z t)⟫ = ⟪z t, AstarQz t⟫)
    (hB : ∀ t ∈ uIcc a b, ⟪Bz t, Q t (z t)⟫ = -⟪z t, BQz t⟫)
    (hp : ∀ t ∈ uIcc a b,
      ⟪z t, Qfast t (z t) + pAQ t + pQA t⟫ = ⟪z t, pCC t + pRR t⟫) :
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * r' t - r t ^ 2 * (2 * F' t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let squares (t : ℝ) := (r t * Real.exp (-F t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
      (‖C t (z t)‖ ^ 2 + ‖R t (z t)‖ ^ 2)
    let errors (t : ℝ) :=
      (W t * (H t)⁻¹) * (⟪z t, AstarQz t - pAQ t⟫ + ⟪z t, Q t (Az t) - pQA t⟫ -
        ⟪z t, (C t).adjoint (C t (z t)) - pCC t⟫ -
        ⟪z t, (R t).adjoint (R t (z t)) - pRR t⟫) +
      W t * (⟪z t, BQz t - Q t (Bz t)⟫ + ⟪z t, Qslow t (z t)⟫ +
        ⟪u t, Q t (z t)⟫ + ⟪z t, Q t (u t)⟫) + W' t * ⟪z t, Q t (z t)⟫
    IntervalIntegrable squares volume a b → IntervalIntegrable errors volume a b →
    (∫ t in a..b, squares t) = -(∫ t in a..b, errors t) := by
  intro W W' squares errors hs he
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s ↦ W s * ⟪z s, Q s (z s)⟫) (squares t + errors t) t := by
    have hw := hasDerivAt_annular_gap_weight (hr t ht) (hF t ht) (hHd t ht) (hH t ht)
    have hh := hw.mul ((hz t ht).inner ℝ ((hQ t ht).clm_apply (hz t ht)))
    have hsq := annular_gap_weighted_square_pairing_eq (H t) (W t) (W' t)
      (Q t) (Q' t) (Qfast t) (Qslow t) (C t) (R t) (z t) (Az t) (AstarQz t)
      (Bz t) (BQz t) (u t) (pAQ t) (pQA t) (pCC t) (pRR t)
      (hQ' t ht) (hA t ht) (hB t ht) (hp t ht)
    convert hh using 1
    dsimp only [squares, errors, W, W'] at hsq ⊢
    rw [← annular_gap_squared_ramp_div_scale _ _ _ (hH t ht)]
    linear_combination -hsq
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hs.add he)
  rw [intervalIntegral.integral_add hs he] at hi
  have ea : W a * ⟪z a, Q a (z a)⟫ = 0 := by rcases ha with ha | ha <;> simp [W, ha]
  have eb : W b * ⟪z b, Q b (z b)⟫ = 0 := by rcases hb with hb | hb <;> simp [W, hb]
  rw [ea, eb, sub_zero] at hi
  exact eq_neg_of_add_eq_zero_left hi

end Pairing

end NLW
