module

public import NLW.Scalar.LogBandPairingLimit
public import NLW.Scalar.NarrowWindowTime
public import NLW.Scalar.NarrowActualWeyl
public import NLW.Scalar.NarrowGapPhysicalEnergy

import NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Virial tests in the growing logarithmic band -/

public section

namespace NLW

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

/-- The real symmetric test with off-diagonal entry `q / (2*k)`. -/
@[expose] def logBandVirialMatrix (q k : ℝ) : Mat :=
  hillCovarianceOffDiag (q / (2 * k))

/-- The ordered Hill products give the diagonal difference and the first-coordinate
potential correction. -/
theorem logBandVirialMatrix_ordered_products {k : ℝ} (hk : k ≠ 0) (q V : ℝ) :
    (complexScaledHillGenerator k V)ᴴ * logBandVirialMatrix q k +
      logBandVirialMatrix q k * complexScaledHillGenerator k V =
    !![((-q * (1 + V / k ^ 2) : ℝ) : ℂ), 0; 0, (q : ℂ)] := by
  have hzero : hillCovarianceOffDiag 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  calc
    _ = covarianceOperator (complexScaledHillGenerator k V) (logBandVirialMatrix q k)
        (hillCovarianceOffDiag 0) := by rw [covarianceOperator, hzero, zero_add]
    _ = _ := ?_
  unfold logBandVirialMatrix
  rw [covarianceOperator_hillOffDiag]
  apply Matrix.ext
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, Complex.ofReal_inj]
  constructor
  · exact ⟨by field_simp, trivial⟩
  · exact ⟨trivial, by field_simp⟩

/-- The differentiated virial identity uses the value of the generator on
the evolving field, so it also applies to an order-one generator on its domain. -/
theorem hasDerivAt_logBand_virial_pairing_of_generator_action
    {y₀ : Space} {H : ℝ → ℝ} {q k : ℝ → Space → Space → ℝ}
    {W : ℝ → Op} {W' : Op} {Z : ℝ → PairL²} {G F : PairL²} {t H' : ℝ}
    (hrep : ∀ᶠ s in 𝓝 t, RepresentsNarrowWindowWeyl y₀ (H s)
      (fun y z ↦ logBandVirialMatrix (q s y z) (k s y z)) (W s))
    (hH : HasDerivAt H H' t) (h₀ : H t ≠ 0)
    (hW : HasDerivAt W W' t) (hZ : HasDerivAt Z ((H t)⁻¹ • G + F) t) :
    HasDerivAt (fun s ↦ H s • narrowWindowWeylPairing y₀ (H s)
      (fun y z ↦ logBandVirialMatrix (q s y z) (k s y z)) (Z s) (Z s))
      (⟪Z t, W t G⟫_ℂ + ⟪G, W t (Z t)⟫_ℂ +
        H' • ⟪Z t, W t (Z t)⟫_ℂ +
        H t • (⟪Z t, W' (Z t)⟫_ℂ + ⟪Z t, W t F⟫_ℂ + ⟪F, W t (Z t)⟫_ℂ)) t := by
  apply (hasDerivAt_narrowWindow_weighted_pairing hrep hH hW hZ hZ).congr_deriv
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower, inner_add_left, inner_add_right,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_add, smul_smul,
    mul_inv_cancel₀ h₀, one_smul]
  abel

/-- Differentiate the scale-weighted Weyl virial test along the evolution.
The uncompensated rates retain the scale and the two forcing pairings. -/
theorem hasDerivAt_logBand_virial_pairing
    {y₀ : Space} {H : ℝ → ℝ} {q k : ℝ → Space → Space → ℝ}
    {W : ℝ → Op} {W' A : Op} {Z : ℝ → PairL²} {F : PairL²} {t H' : ℝ}
    (hrep : ∀ᶠ s in 𝓝 t, RepresentsNarrowWindowWeyl y₀ (H s)
      (fun y z ↦ logBandVirialMatrix (q s y z) (k s y z)) (W s))
    (hH : HasDerivAt H H' t) (h₀ : H t ≠ 0)
    (hW : HasDerivAt W W' t)
    (hZ : HasDerivAt Z ((H t)⁻¹ • A (Z t) + F) t) :
    HasDerivAt (fun s ↦ H s • narrowWindowWeylPairing y₀ (H s)
      (fun y z ↦ logBandVirialMatrix (q s y z) (k s y z)) (Z s) (Z s))
      (⟪Z t, (A.adjoint.comp (W t) + (W t).comp A) (Z t)⟫_ℂ +
        H' • ⟪Z t, W t (Z t)⟫_ℂ +
        H t • (⟪Z t, W' (Z t)⟫_ℂ + ⟪Z t, W t F⟫_ℂ + ⟪F, W t (Z t)⟫_ℂ)) t := by
  have hcomp : (A.adjoint.comp (W t) + (W t).comp A) (Z t) =
      A.adjoint (W t (Z t)) + W t (A (Z t)) := rfl
  rw [hcomp, inner_add_right, ContinuousLinearMap.adjoint_inner_right, add_comm ⟪A (Z t), _⟫_ℂ]
  exact hasDerivAt_logBand_virial_pairing_of_generator_action hrep hH h₀ hW hZ

/-- A bound on the time-square mass gives a time-length-independent bound for the
integrated quadratic pairing of a uniformly bounded operator family. -/
theorem norm_integral_logBand_quadratic_le
    {a b E : ℝ} {Z : ℝ → PairL²} {R : ℝ → Op}
    (hab : a ≤ b) (hZ : IntervalIntegrable (fun t ↦ ‖Z t‖ ^ 2) volume a b)
    (hR : ∀ t ∈ Ioc a b, ‖R t‖ ≤ E) :
    ‖∫ t in a..b, ⟪Z t, R t (Z t)⟫_ℂ‖ ≤ E * (∫ t in a..b, ‖Z t‖ ^ 2) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun t ht ↦ ?_) (hZ.const_mul E)
  calc
    _ ≤ ‖Z t‖ * ‖R t (Z t)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Z t‖ * (E * ‖Z t‖) :=
      mul_le_mul_of_nonneg_left (((R t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- The band test is zero below the left edge of its first band. -/
theorem logBandSymbol_eq_zero_of_le_left
    {X : Type*} {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) {F φ : ℝ → ℝ} {H k : ℝ}
    {x : X} {z : Space} {Q : X × Space → ℝ}
    (hw : ∀ j, 0 < w j) (hF : ∀ u ≤ -1, F u = 0)
    (hleft : Monotone fun j ↦ n j - w j) (hk : k ≤ n J - w J) :
    logBandSymbol hn ha J F φ w H k x z Q = 0 := by
  unfold logBandSymbol
  apply Finset.sum_eq_zero
  intro j hj
  have hJj := (mem_scaledNarrowWindowActive.mp hj).1
  have hl (i : ℕ) (hi : J ≤ i) : F ((k - n i) / w i) = 0 := by
    apply hF
    rw [div_le_iff₀ (hw i), neg_one_mul]
    linarith only [hk.trans (hleft hi)]
  rw [logBandWeight, hl j hJj, hl (j + 1) (hJj.trans (Nat.le_succ _)), sub_self, zero_mul,
    mul_zero]

/-- The positive weights give a bound on the value of the actual rescaled sum. -/
theorem abs_logBandSymbol_le
    {X : Type*} {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) {F φ : ℝ → ℝ} {H k M : ℝ}
    {x : X} {z : Space} {Q : X × Space → ℝ}
    (hM : 0 ≤ M) (hQ : ∀ p, |Q p| ≤ M)
    (hφ : ∀ u, |φ u| ≤ 1)
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    |logBandSymbol hn ha J F φ w H k x z Q| ≤ M := by
  unfold logBandSymbol
  let s := scaledNarrowWindowActive n hn ha J H
  calc
    _ ≤ ∑ j ∈ s, |φ (n j / (Real.log (1 / H) / a)) *
      (logBandWeight F n w j k * Q (x, (n j)⁻¹ • z))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, logBandWeight F n w j k * M := by
      apply Finset.sum_le_sum
      intro j _
      have hj : 0 ≤ logBandWeight F n w j k := by
        unfold logBandWeight
        by_cases hkj : n j + w j ≤ k
        · rw [hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [hkj]))]
          exact sub_nonneg.mpr (hF₁ _)
        · rw [hl _ ((div_le_iff₀ (hw (j + 1))).2
            (by linarith only [horder j, lt_of_not_ge hkj])), sub_zero]
          exact hF₀ _
      rw [abs_mul, abs_mul, abs_of_nonneg hj]
      exact (mul_le_of_le_one_left (mul_nonneg hj (abs_nonneg _)) (hφ _)).trans
        (mul_le_mul_of_nonneg_left (hQ _) hj)
    _ ≤ M := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sum_logBandWeight_le_one (k := k) s hF₀ hF₁ hl hr hw horder) hM

/-- The first-coordinate potential correction has Weyl norm of order `N⁻²`
plus the positive-power Weyl error. Here the scalar test is supported in
`k ≥ N / 2`, and the derivative budget is that of the growing sum. -/
theorem exists_logBand_virial_potential_weyl {K : Set Space} (hK : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {q k : Space → Space → ℝ} {y₀ : Space} {H V M N : ℝ},
      0 < H → 0 < N → 0 ≤ M →
      (∀ y z, |q y z| ≤ M) →
      (∀ y z, q y z ≠ 0 → N / 2 ≤ k y z) →
      let p : Space → Space → Mat := fun y z ↦
        !![((q y z * V / k y z ^ 2 : ℝ) : ℂ), 0; 0, 0]
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) p →
      ∃ P : Op, RepresentsNarrowWindowWeyl y₀ H p P ∧
        ‖P‖ ≤ 8 * M * |V| / N ^ 2 + C * H ^ (1 - 1 / 100 : ℝ) := by
  obtain ⟨C, hC, hw⟩ := exists_narrowWindow_weyl_of_jets hK hL
  refine ⟨C, hC, ?_⟩
  intro q k y₀ H V M N hH hN hM hq hs p hp
  have hB : 0 ≤ 4 * M * |V| / N ^ 2 := by positivity
  have hscalar (y z : Space) : |q y z * V / k y z ^ 2| ≤ 4 * M * |V| / N ^ 2 := by
    by_cases h : q y z = 0
    · simpa only [h, zero_mul, zero_div, abs_zero] using hB
    have hk : 0 < k y z := (by positivity : 0 < N / 2).trans_le (hs y z h)
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (k y z))]
    apply (div_le_div_iff₀ (sq_pos_of_pos hk) (sq_pos_of_pos hN)).2
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ N / 2) hk.le).2 (hs y z h)
    have he := mul_le_mul_of_nonneg_right (hq y z) (abs_nonneg V)
    calc
      _ ≤ M * |V| * N ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = (4 * M * |V|) * (N / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have haction (y z : Space) :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (p y z)‖ ≤ 8 * M * |V| / N ^ 2 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm (p y z)).trans ?_
    have hn : ‖p y z‖ ≤ 4 * M * |V| / N ^ 2 := (Matrix.norm_le_iff hB).2 (by
      simp only [Fin.forall_fin_two, p, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_zero, Complex.norm_real, Real.norm_eq_abs]
      exact ⟨⟨hscalar y z, hB⟩, ⟨hB, hB⟩⟩)
    have hsqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 := by
      rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num, ← pow_two, Real.sqrt_sq zero_le_two]
    rw [hsqrt]
    exact (mul_le_mul_of_nonneg_left hn zero_le_two).trans_eq (by ring)
  obtain ⟨P, hP, hn, _⟩ := hw hH hp.contDiff hp.norm_iteratedFDeriv_le hp.eq_exterior haction
  exact ⟨P, hP, hn⟩

/-- Compact time support removes the boundary terms from the actual prelimit
virial identity. The expression includes the slow rate and both forcing terms. -/
theorem integral_logBand_virial_derivative_eq_zero
    {a b : ℝ} {y₀ : Space} {H Hd : ℝ → ℝ} {q k : ℝ → Space → Space → ℝ}
    {Z G F : ℝ → PairL²} {W D : ℝ → Op}
    (hrep : ∀ s, RepresentsNarrowWindowWeyl y₀ (H s)
      (fun y z ↦ logBandVirialMatrix (q s y z) (k s y z)) (W s))
    (h₀ : ∀ t ∈ uIcc a b, H t ≠ 0)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (Hd t) t)
    (hW : ∀ t ∈ uIcc a b, HasDerivAt W (D t) t)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z ((H t)⁻¹ • G t + F t) t)
    (ha : W a = 0) (hb : W b = 0) :
    let d := fun t ↦
      ⟪Z t, W t (G t)⟫_ℂ + ⟪G t, W t (Z t)⟫_ℂ +
        Hd t • ⟪Z t, W t (Z t)⟫_ℂ +
        H t • (⟪Z t, D t (Z t)⟫_ℂ + ⟪Z t, W t (F t)⟫_ℂ + ⟪F t, W t (Z t)⟫_ℂ)
    IntervalIntegrable d volume a b → (∫ t in a..b, d t) = 0 := by
  intro d hd
  have hder (t : ℝ) (ht : t ∈ uIcc a b) :=
    hasDerivAt_logBand_virial_pairing_of_generator_action (Filter.Eventually.of_forall hrep)
      (hH t ht) (h₀ t ht) (hW t ht) (hZ t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hd]
  rw [← hrep a, ← hrep b, ha, hb]
  change H b • ⟪Z b, (0 : PairL²)⟫_ℂ - H a • ⟪Z a, (0 : PairL²)⟫_ℂ = 0
  simp only [inner_zero_right, smul_zero, sub_zero]

/-- The second ordered product of a self-adjoint test with a generator
is obtained from the first by adjunction. The bound applies also to the
discarded generator whenever its ordered product has a bounded extension. -/
theorem norm_logBand_ordered_adjoint_sum_le {W G P : Op}
    (hW : W.adjoint = W) :
    ‖G.adjoint.comp W + W.comp G - (P.adjoint + P)‖ ≤ 2 * ‖W.comp G - P‖ := by
  let E := W.comp G - P
  have he : G.adjoint.comp W + W.comp G - (P.adjoint + P) = E.adjoint + E := by
    dsimp only [E]
    rw [map_sub, ContinuousLinearMap.adjoint_comp, hW]
    abel
  rw [he, two_mul]
  exact (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

/-- The two bounded ordered Hill products are controlled by a single Weyl
product estimate. The cutoff is one on the support of the virial test. -/
theorem exists_logBand_virial_ordered_weyl {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ),
      ∀ {q k χ : Space → Space → ℝ} {V H : ℝ} {y₀ : Space} {W A : Op},
        0 < H → (∀ y z, q y z ≠ 0 → χ y z = 1) →
        let s := fun y z ↦ logBandVirialMatrix (q y z) (k y z)
        let g := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V
        NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) s →
        NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ))) g →
        RepresentsNarrowWindowWeyl y₀ H s W →
        RepresentsNarrowWindowWeyl y₀ H g A →
        ∃ P : Op,
          RepresentsNarrowWindowWeyl y₀ H (fun y z ↦
            s y z * complexScaledHillGenerator (k y z) V) P ∧
          ‖A.adjoint.comp W + W.comp A - (P.adjoint + P)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := exists_narrowWindow_matrix_weyl_product hK hL hM
  refine ⟨2 * C, by positivity, ?_⟩
  intro q k χ V H y₀ W A hH hχ s g hs hg hW hA
  obtain ⟨W', A', P, hW', hA', hP, herr⟩ := hprod hH hs.contDiff hg.contDiff
    hs.norm_iteratedFDeriv_le hg.norm_iteratedFDeriv_le hs.eq_exterior hg.eq_exterior
  have hpoint (y z : Space) : s y z * g y z = s y z * complexScaledHillGenerator (k y z) V := by
    by_cases h : q y z = 0
    · have hsz : s y z = 0 := by
        simp only [s, logBandVirialMatrix, h, zero_div]
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hsz, zero_mul, zero_mul]
    · change s y z * (χ y z • complexScaledHillGenerator (k y z) V) = _
      rw [hχ y z h, one_smul]
  have hHerm (y z : Space) : (s y z).IsHermitian := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two, s, logBandVirialMatrix, hillCovarianceOffDiag,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_zero]
    trivial
  have hself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hs.contDiff hs.norm_iteratedFDeriv_le
      hs.eq_exterior hHerm hW)
  rw [← hW.unique hW', ← hA.unique hA'] at herr
  exact ⟨P, (fun u v ↦ by simpa only [hpoint] using hP u v),
    (norm_logBand_ordered_adjoint_sum_le (G := A) (P := P) hself).trans
      ((mul_le_mul_of_nonneg_left herr zero_le_two).trans_eq (by ring))⟩

/-- The jet estimate for weighted rescaled tests is uniform in the lower band
index. A single active window at the initial index controls every tail. -/
theorem exists_logBand_metric_tail_sum_jet_le
    {ι Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {b : ι → Y → Matrix (Fin d) (Fin d) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y ↦ b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin d → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (J₀ : ℕ) (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J₀, w j ≤ 1) (hhigh : ∀ j ≥ J₀, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ J₀, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A U₀ C₀ u₀ : ℝ} (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha J₀ H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    (U : ι → ℕ → Y × (Fin d → ℝ) → V)
    (hU : ∀ τ j, ContDiff ℝ 30 (U τ j))
    (hUB : ∀ τ j r, r ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ r (U τ j) x‖ ≤ U₀) :
    ∃ L ≥ (0 : ℝ), ∀ τ J, J₀ ≤ J → ∀ H, 0 < H → H < 1 →
      ∀ r ≤ 30, ∀ x : Y × (Fin d → ℝ),
        ‖iteratedFDeriv ℝ r (fun y ↦ ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
          φ (n j / (Real.log (1 / H) / a)) •
            (logBandWeight F n w j (narrowGapFrequency (b τ) H y.1 y.2) • U τ j y)) x‖ ≤
          L * H ^ (-(1 / 100 : ℝ)) := by
  let U' : (ι × ℕ) → ℕ → Y × (Fin d → ℝ) → V :=
    fun τ j ↦ if τ.2 ≤ j then U τ.1 j else fun _ ↦ 0
  have hd (τ : ι × ℕ) (j : ℕ) : ContDiff ℝ 30 (U' τ j) := by
    by_cases hj : τ.2 ≤ j
    · simpa only [U', ite_eq_left hj] using hU τ.1 j
    · simpa only [U', ite_eq_right hj] using
        (contDiff_const : ContDiff ℝ 30 (fun _ : Y × (Fin d → ℝ) ↦ (0 : V)))
  have hjets (τ : ι × ℕ) (j r : ℕ) (hr : r ≤ 30) (x : Y × (Fin d → ℝ)) :
      ‖iteratedFDeriv ℝ r (U' τ j) x‖ ≤ U₀ := by
    by_cases hj : τ.2 ≤ j
    · simpa only [U', ite_eq_left hj] using hUB τ.1 j r hr x
    · rw [show U' τ j = 0 by simp only [U', ite_eq_right hj, Pi.zero_def]]
      simpa using hU₀
  obtain ⟨L, hL, hjet⟩ := exists_logBand_metric_sum_jet_le
    (b := fun τ : ι × ℕ ↦ b τ.1) hB hκ (fun τ ↦ hb τ.1) (fun τ ↦ hbB τ.1)
    (fun τ ↦ hell τ.1) hn ha hc J₀ hw hw₁ hhigh hgap hA hU₀ hC₀ hF hFA hl hr
    hu₀ hu₀' hφ hφ₁ hcard U' hd hjets
  refine ⟨L, hL, ?_⟩
  intro τ J hJ H hH hH₁ r hr₃₀ x
  have he : (scaledNarrowWindowActive n hn ha J₀ H).filter (fun j ↦ J ≤ j) =
      scaledNarrowWindowActive n hn ha J H := by
    ext j
    simp only [Finset.mem_filter, mem_scaledNarrowWindowActive]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hJ.trans h.1, h.2⟩, h.1⟩⟩
  have hsum (y : Y × (Fin d → ℝ)) :
      (∑ j ∈ scaledNarrowWindowActive n hn ha J₀ H,
        φ (n j / (Real.log (1 / H) / a)) •
          (logBandWeight F n w j (narrowGapFrequency (b τ) H y.1 y.2) • U' (τ, J) j y)) =
      ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
        φ (n j / (Real.log (1 / H) / a)) •
          (logBandWeight F n w j (narrowGapFrequency (b τ) H y.1 y.2) • U τ j y) := by
    rw [← he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : J ≤ j
    · simp only [U', ite_eq_left hj]
    · simp only [U', ite_eq_right hj, smul_zero]
  simpa only [hsum] using hjet (τ, J) H hH hH₁ r hr₃₀ x

private theorem half_narrowWindow_rep {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H B : ℝ} {p : Space → Space → Mat} {P : Op}
    (hp : NarrowWindowSymbolJets K y₀ B p) (hP : RepresentsNarrowWindowWeyl y₀ H p P) :
    NarrowWindowSymbolJets K y₀ (‖(1 / 2 : ℂ)‖ * B) (fun y z ↦ (1 / 2 : ℂ) • p y z) ∧
      RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (1 / 2 : ℂ) • p y z) ((1 / 2 : ℂ) • P) := by
  refine ⟨⟨fun i j ↦ ?_, ?_,
    fun y hy z ↦ by rw [hp.eq_exterior y hy]⟩, ?_⟩
  · simpa only [Matrix.smul_apply] using (hp.contDiff i j).const_smul (1 / 2 : ℂ)
  · intro r hr t i j
    have hr' : (r : ℕ∞ω) ≤ 10 := by exact_mod_cast hr
    change ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦
      (1 / 2 : ℂ) • p s.1 s.2 i j) t‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hp.contDiff i j).of_le hr').contDiffAt, norm_smul]
    exact mul_le_mul_of_nonneg_left (hp.norm_iteratedFDeriv_le r hr t i j) (norm_nonneg _)
  · intro u v
    have he (x : Mat) : x - (1 / 2 : ℂ) • x = (1 / 2 : ℂ) • x := by
      calc
        _ = (1 : ℂ) • x - (1 / 2 : ℂ) • x := by rw [one_smul]
        _ = _ := by rw [← sub_smul, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num]
    have heq : (fun y z ↦ p y z - (1 / 2 : ℂ) • p y z) =
        (fun y z ↦ (1 / 2 : ℂ) • p y z) := funext fun y ↦ funext fun z ↦ he (p y z)
    rw [← heq]
    rw [narrowWindowWeylPairing_sub_smul hK hp.contDiff hp.contDiff hp.norm_iteratedFDeriv_le
      hp.norm_iteratedFDeriv_le hp.eq_exterior hp.eq_exterior]
    change ⟪v, (1 / 2 : ℂ) • P u⟫_ℂ = _
    rw [inner_smul_right, ← hP u v]
    ring

private theorem logBandVirialMatrix_mul_hill {k : ℝ} (hk : k ≠ 0) (q V : ℝ) :
    logBandVirialMatrix q k * complexScaledHillGenerator k V =
    (1 / 2 : ℂ) • !![((-q : ℝ) : ℂ), 0; 0, (q : ℂ)] -
      (1 / 2 : ℂ) • !![((q * V / k ^ 2 : ℝ) : ℂ), 0; 0, 0] := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  apply Matrix.ext
  simp only [Fin.forall_fin_two, logBandVirialMatrix, hillCovarianceOffDiag,
    complexScaledHillGenerator, scaledHillGenerator, RingHom.mapMatrix_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, zero_mul, mul_zero, zero_add,
    add_zero, smul_eq_mul, sub_zero]
  exact ⟨⟨by field_simp, trivial⟩, ⟨trivial, by field_simp⟩⟩

/-- For a bounded annular Hill generator, the diagonal difference and the
potential correction give the principal operator of the two ordered products. -/
theorem exists_logBand_virial_diagonal_weyl_error {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ),
      ∀ {q k χ : Space → Space → ℝ} {V H B₁ B₂ : ℝ} {y₀ : Space} {W A D P : Op},
        0 < H → (∀ y z, k y z ≠ 0) → (∀ y z, q y z ≠ 0 → χ y z = 1) →
        NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ)))
          (fun y z ↦ logBandVirialMatrix (q y z) (k y z)) →
        NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ)))
          (fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V) →
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ logBandVirialMatrix (q y z) (k y z)) W →
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V) A →
        let ds : Space → Space → Mat := fun y z ↦ !![((-q y z : ℝ) : ℂ), 0; 0, (q y z : ℂ)]
        let ps : Space → Space → Mat := fun y z ↦ !![((q y z * V / k y z ^ 2 : ℝ) : ℂ), 0; 0, 0]
        NarrowWindowSymbolJets K y₀ B₁ ds → NarrowWindowSymbolJets K y₀ B₂ ps →
        RepresentsNarrowWindowWeyl y₀ H ds D → RepresentsNarrowWindowWeyl y₀ H ps P →
        ‖A.adjoint.comp W + W.comp A - (D - P)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := exists_logBand_virial_ordered_weyl hK hL hM
  refine ⟨C, hC, ?_⟩
  intro q k χ V H B₁ B₂ y₀ W A D P hH hk hχ hs hg hW hA ds ps hd hp hD hP
  obtain ⟨R, hR, hr⟩ := hprod hH hχ hs hg hW hA
  obtain ⟨hd', hD'⟩ := half_narrowWindow_rep hK hd hD
  obtain ⟨hp', hP'⟩ := half_narrowWindow_rep hK hp hP
  have hR' : RepresentsNarrowWindowWeyl y₀ H
      (fun y z ↦ logBandVirialMatrix (q y z) (k y z) * complexScaledHillGenerator (k y z) V)
      ((1 / 2 : ℂ) • D - (1 / 2 : ℂ) • P) := by
    intro u v
    have hsymbol : (fun y z ↦ logBandVirialMatrix (q y z) (k y z) *
        complexScaledHillGenerator (k y z) V) =
        fun y z ↦ (1 / 2 : ℂ) • ds y z - (1 / 2 : ℂ) • ps y z :=
      funext fun y ↦ funext fun z ↦ logBandVirialMatrix_mul_hill (hk y z) (q y z) V
    rw [hsymbol]
    have hpair := narrowWindowWeylPairing_sub_smul hK
      (q := fun y z ↦ (1 / 2 : ℂ) • ds y z) (p := fun y z ↦ (1 / 2 : ℂ) • ps y z)
      hd'.contDiff hp'.contDiff hd'.norm_iteratedFDeriv_le hp'.norm_iteratedFDeriv_le
      hd'.eq_exterior hp'.eq_exterior 1 H u v
    rw [← hD' u v, ← hP' u v] at hpair
    change ⟪v, (((1 / 2 : ℂ) • D) : Op) u - (((1 / 2 : ℂ) • P) : Op) u⟫_ℂ = _
    rw [inner_sub_right]
    simpa only [one_smul, one_mul] using hpair.symm
  have hdiag (x y : ℝ) : (!![(x : ℂ), 0; 0, (y : ℂ)] : Mat).IsHermitian := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, map_zero]
    trivial
  have hDs : D.adjoint = D := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hd.contDiff hd.norm_iteratedFDeriv_le
      hd.eq_exterior (fun y z ↦ hdiag _ _) hD)
  have hPs : P.adjoint = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hp.contDiff hp.norm_iteratedFDeriv_le
      hp.eq_exterior (fun y z ↦ hdiag _ 0) hP)
  have he : R.adjoint + R = D - P := by
    rw [hR.unique hR', map_sub, map_smulₛₗ, map_smulₛₗ, hDs, hPs, ← add_sub_add_comm,
      ← add_smul, ← add_smul]
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by
      rw [map_div₀, map_one, map_ofNat]
      norm_num
    rw [hhalf, one_smul, one_smul]
  simpa only [he] using hr

/-- The separated tail in the test-generator product is the difference of
the actual Fourier products. Its adjoint supplies the opposite order with
the same norm, including the zero-shift parts of the measures. -/
theorem exists_logBand_virial_generator_tails
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q a : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q) (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U) (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν)
    (hμ₁ : Integrable (fun l : Space ↦ 1 + ‖l‖) μ)
    (hν₁ : Integrable (fun l : Space ↦ 1 + ‖l‖) ν) :
    let aχ := fun l x ↦ (χ (H • x) : ℂ) * a l x
    ∃ E : L² →L[ℂ] L²,
      (∀ (u : L²) (f : Space → ℂ), f =ᵐ[volume] u → Measurable f →
        (∃ B, ∀ x, ‖f x‖ ≤ B) →
        E u =ᵐ[volume] fun x ↦ weylFourierOp μ q (weylFourierOp ν a f) x -
          weylFourierOp μ q (weylFourierOp ν aχ f) x) ∧
      ‖E + E.adjoint‖ ≤ 2 * (Q * A * (1 + R) * (H / c) ^ 5 * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν)) := by
  intro aχ
  obtain ⟨E, hE, hnorm⟩ := exists_narrow_gap_order_one_right_tail hH hH₁ hc hR hQ hA
    hqm ham hχm hχ hq ha hs hU hsep hμ hν
  refine ⟨E, ?_, ?_⟩
  · intro u f hfu hfm ⟨B, hB⟩
    have hcompat := narrow_gap_order_one_right_tail_eq hH.le hH₁ hQ hA
      hqm ham hχm hχ hq ha hfm hB hμ₁ hν₁
    refine (hE u).trans ?_
    filter_upwards [weyl_pair_integral_congr_ae (μ := μ) (ν := ν)
      (a := fun p y ↦ weylComposeAmplitude q
        (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * a l x) p.1 p.2 y)
      (Lp.stronglyMeasurable u).measurable hfm hfu.symm] with x hx
    exact hx.trans (hcompat x).symm
  · refine (norm_add_le _ _).trans ?_
    change ‖E‖ + ‖ContinuousLinearMap.adjoint E‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, ← two_mul]
    exact mul_le_mul_of_nonneg_left hnorm zero_le_two

/-- Integrated potential correction with a constant independent of the
time interval and the lower band frequency. The only time factor is the
square mass of the field. -/
theorem exists_norm_integral_logBand_virial_potential_le {K : Set Space} (hK : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {a b h M V₀ N : ℝ} {y₀ : Space}
      {Z : ℝ → PairL²} {P : ℝ → Op} {H V : ℝ → ℝ} {q k : ℝ → Space → Space → ℝ},
      a ≤ b → 0 < N → 0 ≤ M →
      IntervalIntegrable (fun t ↦ ‖Z t‖ ^ 2) volume a b →
      (∀ t ∈ Ioc a b, 0 < H t ∧ H t ≤ h ∧ |V t| ≤ V₀) →
      (∀ t ∈ Ioc a b, ∀ y z, |q t y z| ≤ M) →
      (∀ t ∈ Ioc a b, ∀ y z, q t y z ≠ 0 → N / 2 ≤ k t y z) →
      (∀ t ∈ Ioc a b,
        let p : Space → Space → Mat := fun y z ↦
          !![((q t y z * V t / k t y z ^ 2 : ℝ) : ℂ), 0; 0, 0]
        NarrowWindowSymbolJets K y₀ (L * H t ^ (-(1 / 100 : ℝ))) p ∧
          RepresentsNarrowWindowWeyl y₀ (H t) p (P t)) →
      ‖∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ‖ ≤
        (8 * M * V₀ / N ^ 2 + C * h ^ (1 - 1 / 100 : ℝ)) *
          (∫ t in a..b, ‖Z t‖ ^ 2) := by
  obtain ⟨C, hC, hw⟩ := exists_logBand_virial_potential_weyl hK hL
  refine ⟨C, hC, ?_⟩
  intro a b h M V₀ N y₀ Z P H V q k hab hN hM hZ hscale hq hs hP
  apply norm_integral_logBand_quadratic_le hab hZ
  intro t ht
  obtain ⟨hp, hrep⟩ := hP t ht
  obtain ⟨Q, hQ, hn⟩ := hw (hscale t ht).1 hN hM (hq t ht) (hs t ht) hp
  rw [hrep.unique hQ]
  refine hn.trans (add_le_add ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (hscale t ht).2.2 (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hscale t ht).1.le (hscale t ht).2.1 (by norm_num)) hC

end

end NLW
