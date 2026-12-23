module

public import NLW.Scalar.NarrowOrderedBracket
public import NLW.Scalar.LogBandDomainPairing
public import NLW.Scalar.PhysicalLinearDriftBracket

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import NLW.Scalar.WeylMetricGradient
import all NLW.Scalar.NarrowWindowComposition
import all NLW.Scalar.NarrowWindowQuantization
import all NLW.Scalar.NarrowOrderedBracket
import Mathlib.Tactic.Ring

/-! # Physical drift on logarithmic frequency bands -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

/-- The Hamiltonian of spatial transport in the scaled covector. -/
@[expose] def logBandDriftHamiltonian (B : Fin 3 → Space → ℝ) (y z : Space) : ℂ :=
  (∑ j, B j y * z j : ℝ)

/-- The Hamilton field of the spatial drift on each matrix entry of the test. -/
@[expose] def logBandDriftHamilton (B : Fin 3 → Space → ℝ)
    (q : Space → Space → Mat) (y z : Space) : Mat :=
  fun i j ↦ narrowWindowScalarOrderedBracket (logBandDriftHamiltonian B)
    (fun x ζ ↦ q x ζ i j) y z

/-- The skew transport symbol retained on a covector plateau. -/
@[expose] def logBandRetainedDrift (B : Fin 3 → Space → ℝ) (χ : Space → ℝ)
    (y z : Space) : Mat :=
  (Complex.I * (χ z : ℂ) * logBandDriftHamiltonian B y z) • (1 : Mat)

private theorem narrowWindowScalarOrderedBracket_const_mul_left
    {g : Space → Space → ℂ} (hg : Differentiable ℝ (Function.uncurry g))
    (q : Space → Space → ℂ) (c : ℂ) (y z : Space) :
    narrowWindowScalarOrderedBracket (fun x ζ ↦ c * g x ζ) q y z =
      c * narrowWindowScalarOrderedBracket g q y z := by
  have he : fderiv ℝ (Function.uncurry (fun x ζ ↦ c * g x ζ)) (y, z) =
      c • fderiv ℝ (Function.uncurry g) (y, z) :=
    ((hg (y, z)).hasFDerivAt.const_mul c).fderiv
  simp only [narrowWindowScalarOrderedBracket, narrowWindowCovectorJet,
    narrowWindowSpatialJet, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  let a := fderiv ℝ (Function.uncurry g) (y, z) (0, e)
  let b := fderiv ℝ (Function.uncurry g) (y, z) (e, 0)
  let d := fderiv ℝ (Function.uncurry q) (y, z) (e, 0)
  let f := fderiv ℝ (Function.uncurry q) (y, z) (0, e)
  change (c * a) * d - (c * b) * f = c * (a * d - b * f)
  ring

private theorem narrowWindowScalarOrderedBracket_swap
    (g q : Space → Space → ℂ) (y z : Space) :
    narrowWindowScalarOrderedBracket q g y z =
      -narrowWindowScalarOrderedBracket g q y z := by
  simp only [narrowWindowScalarOrderedBracket, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem narrowWindowOrderedBracket_scalar_left
    (g : Space → Space → ℂ) (q : Space → Space → Mat) (y z : Space) (i j : Fin 2) :
    narrowWindowOrderedBracket (fun x ζ ↦ g x ζ • (1 : Mat)) q y z i j =
      narrowWindowScalarOrderedBracket g (fun x ζ ↦ q x ζ i j) y z := by
  unfold narrowWindowOrderedBracket
  rw [Finset.sum_eq_single i]
  · congr 1
    funext x ζ
    simp
  · intro k _ hki
    have he : (fun x ζ ↦ (g x ζ • (1 : Mat)) i k) = fun _ _ ↦ 0 := by
      funext x ζ
      simp [Ne.symm hki]
    rw [he]
    have hz : Function.uncurry (fun _ _ : Space ↦ (0 : ℂ)) = fun _ ↦ 0 := rfl
    simp [narrowWindowScalarOrderedBracket, narrowWindowSpatialJet,
      narrowWindowCovectorJet, hz]
  · simp

private theorem narrowWindowOrderedBracket_scalar_right
    (g : Space → Space → ℂ) (q : Space → Space → Mat) (y z : Space) (i j : Fin 2) :
    narrowWindowOrderedBracket q (fun x ζ ↦ g x ζ • (1 : Mat)) y z i j =
      -narrowWindowScalarOrderedBracket g (fun x ζ ↦ q x ζ i j) y z := by
  unfold narrowWindowOrderedBracket
  rw [Finset.sum_eq_single j]
  · have he : (fun x ζ ↦ (g x ζ • (1 : Mat)) j j) = g := by
      funext x ζ
      simp
    rw [he, narrowWindowScalarOrderedBracket_swap]
  · intro k _ hkj
    have he : (fun x ζ ↦ (g x ζ • (1 : Mat)) k j) = fun _ _ ↦ 0 := by
      funext x ζ
      simp [hkj]
    rw [he]
    have hz : Function.uncurry (fun _ _ : Space ↦ (0 : ℂ)) = fun _ ↦ 0 := rfl
    simp [narrowWindowScalarOrderedBracket, narrowWindowSpatialJet,
      narrowWindowCovectorJet, hz]
  · simp

/-- A separated cutoff leaves the two first-order symbols equal to opposite
multiples of the physical drift Hamilton field. -/
theorem logBand_retained_drift_brackets
    {B : Fin 3 → Space → ℝ} {χ : Space → ℝ} {q : Space → Space → Mat}
    {U : Set Space} {c : ℝ} (hc : 0 < c)
    (hd : Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian B)))
    (hs : ∀ y z, q y z ≠ 0 → z ∈ U)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) :
    narrowWindowOrderedBracket (logBandRetainedDrift B χ) q =
      (fun y z ↦ Complex.I • logBandDriftHamilton B q y z) ∧
    narrowWindowOrderedBracket q (logBandRetainedDrift B χ) =
      (fun y z ↦ (-Complex.I) • logBandDriftHamilton B q y z) := by
  let g (y z : Space) := Complex.I * (χ z : ℂ) * logBandDriftHamiltonian B y z
  have h (y z : Space) (i j : Fin 2) :
      narrowWindowScalarOrderedBracket g (fun x ζ ↦ q x ζ i j) y z =
        Complex.I * logBandDriftHamilton B q y z i j := by
    let f := fun x ζ ↦ q x ζ i j
    obtain hχ | hf := logBand_annular_plateau_or_zero hc
      (q := fun x ζ ↦ ‖f x ζ‖) (fun x ζ hn ↦ hs x ζ fun he ↦ by simp [f, he] at hn)
      hsep y z
    · have he : Function.uncurry g =ᶠ[𝓝 (y, z)]
          Function.uncurry (fun x ζ ↦ Complex.I * logBandDriftHamiltonian B x ζ) :=
        hχ.mono fun p hp ↦ by
          change χ p.2 = 1 at hp
          simp [g, Function.uncurry, hp]
      calc
        _ = narrowWindowScalarOrderedBracket
            (fun x ζ ↦ Complex.I * logBandDriftHamiltonian B x ζ) f y z := by
          simp only [narrowWindowScalarOrderedBracket, narrowWindowSpatialJet,
            narrowWindowCovectorJet, he.fderiv_eq (𝕜 := ℝ), f]
        _ = _ := narrowWindowScalarOrderedBracket_const_mul_left hd f Complex.I y z
    · have he : Function.uncurry f =ᶠ[𝓝 (y, z)] fun _ ↦ 0 :=
        hf.mono fun p hp ↦ norm_eq_zero.mp hp
      change narrowWindowScalarOrderedBracket g f y z =
        Complex.I * narrowWindowScalarOrderedBracket (logBandDriftHamiltonian B) f y z
      simp [narrowWindowScalarOrderedBracket, narrowWindowSpatialJet, narrowWindowCovectorJet,
        he.fderiv_eq (𝕜 := ℝ)]
  constructor
  · funext y z
    ext i j
    exact (narrowWindowOrderedBracket_scalar_left g q y z i j).trans (h y z i j)
  · funext y z
    ext i j
    rw [show logBandRetainedDrift B χ = (fun x ζ ↦ g x ζ • (1 : Mat)) from rfl,
      narrowWindowOrderedBracket_scalar_right, h, Matrix.smul_apply, smul_eq_mul, neg_mul]

private theorem logBand_weyl_pairing_smul (q : Space → Space → Mat)
    (c : ℂ) (y₀ : Space) (H : ℝ) (u v : PairL²) :
    narrowWindowWeylPairing y₀ H (fun y z ↦ c • q y z) u v =
      c * narrowWindowWeylPairing y₀ H q u v := by
  have hc (z : Space) (i j : Fin 2) (l : Space) :
      windowMatrixSpatialFourier (fun y w ↦ c • q y w - c • q y₀ w) z i j l =
        c * windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l := by
    simp only [windowMatrixSpatialFourier, windowSpatialFourier, Real.fourier_eq',
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sub]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  unfold narrowWindowWeylPairing windowMatrixWeylPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hrow₁ := narrowWindow_fourier_row_eq (fun y z ↦ c • q y z) y₀ H u i ξ
  have hrow₂ := narrowWindow_fourier_row_eq q y₀ H u i ξ
  dsimp only at hrow₁ hrow₂ ⊢
  rw [hrow₁, hrow₂]
  simp only [hc, Matrix.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    ← mul_add, ← Finset.mul_sum]
  ring

/-- The retained drift commutator divided by the scale has Hamilton
principal part and an operator remainder of order (H^{1-2/100}). The
constant uses only the spatial compact set and the two uniform jet budgets. -/
theorem exists_logBand_retained_divided_drift_bound {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {y₀ : Space} {H : ℝ} {B : Fin 3 → Space → ℝ}
      {χ : Space → ℝ} {q : Space → Space → Mat} {U : Set Space} {c : ℝ},
      y₀ ∉ K → 0 < H → 0 < c →
      Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian B)) →
      (∀ y z, q y z ≠ 0 → z ∈ U) →
      (∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ logBandRetainedDrift B χ t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤
          L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ t i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ logBandRetainedDrift B χ s.1 s.2 i j) t‖ ≤
          M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) →
      (∀ y ∉ K, ∀ z, logBandRetainedDrift B χ y z = logBandRetainedDrift B χ y₀ z) →
      ∃ A Q P : Op,
        (∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H (logBandRetainedDrift B χ) u v) ∧
        (∀ u v, ⟪v, Q u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) ∧
        (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (logBandDriftHamilton B q) u v) ∧
        ‖H⁻¹ • (A.comp Q - Q.comp A) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖A.comp Q - Q.comp A‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C₁, hC₁, hprod₁⟩ := exists_narrowWindow_matrix_weyl_ordered_bracket hK hM hL
  obtain ⟨C₂, hC₂, hprod₂⟩ := exists_narrowWindow_matrix_weyl_ordered_bracket hK hL hM
  obtain ⟨C₃, hC₃, hprod₃⟩ := exists_narrowWindow_matrix_weyl_product hK hM hL
  obtain ⟨C₄, hC₄, hprod₄⟩ := exists_narrowWindow_matrix_weyl_product hK hL hM
  refine ⟨(C₁ + C₂) + (C₃ + C₄), by positivity, ?_⟩
  intro y₀ H B χ q U c hy hH hc hb hs hsep hq hg hQ hG hqe hge
  obtain ⟨A, Q, D, F, hA, hQop, hD, hF, h₁⟩ :=
    hprod₁ hy hH hg hq hG hQ hge hqe
  obtain ⟨Q', A', D', F', hQ', hA', hD', hF', h₂⟩ :=
    hprod₂ hy hH hq hg hQ hG hqe hge
  have uniq {X Y : Op} (h : ∀ u v, ⟪v, X u⟫_ℂ = ⟪v, Y u⟫_ℂ) : X = Y := by
    ext u : 1
    exact ext_inner_left ℂ (h u)
  have hqeq : Q' = Q := uniq fun u v ↦ (hQ' u v).trans (hQop u v).symm
  have haeq : A' = A := uniq fun u v ↦ (hA' u v).trans (hA u v).symm
  have hdeq : D' = D := uniq fun u v ↦ by
    rw [hD', hD]
    congr 1
    funext y z
    simp [logBandRetainedDrift]
  obtain ⟨hleft, hright⟩ := logBand_retained_drift_brackets hc hb hs hsep
  let P : Op := (-Complex.I) • F
  have hP (u v : PairL²) :
      ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (logBandDriftHamilton B q) u v := by
    rw [show P u = (-Complex.I) • F u from rfl, inner_smul_right,
      hF, hleft, logBand_weyl_pairing_smul, ← mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, one_mul]
  have hfeq : F' = -F := uniq fun u v ↦ by
    rw [hF', hright, logBand_weyl_pairing_smul, show (-F) u = -(F u) from rfl,
      inner_neg_right, hF, hleft, logBand_weyl_pairing_smul, neg_mul]
  rw [hqeq, haeq, hdeq, hfeq] at h₂
  have hwhole : ‖A.comp Q - Q.comp A‖ ≤ (C₃ + C₄) * H ^ (1 - 2 / 100 : ℝ) := by
    have hq₁₀ (i j : Fin 2) := (hq i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
    have hg₁₀ (i j : Fin 2) := (hg i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
    have hqJ (n : ℕ) (hn : n ≤ 10) := hQ n (hn.trans (by decide))
    have hgJ (n : ℕ) (hn : n ≤ 10) := hG n (hn.trans (by decide))
    obtain ⟨A₁, Q₁, D₁, ha₁, hq₁, hd₁, he₁⟩ := hprod₃ hH hg₁₀ hq₁₀ hgJ hqJ hge hqe
    obtain ⟨Q₂, A₂, D₂, hq₂, ha₂, hd₂, he₂⟩ := hprod₄ hH hq₁₀ hg₁₀ hqJ hgJ hqe hge
    have hA₁ : A₁ = A := uniq fun u v ↦ (ha₁ u v).trans (hA u v).symm
    have hA₂ : A₂ = A := uniq fun u v ↦ (ha₂ u v).trans (hA u v).symm
    have hQ₁ : Q₁ = Q := uniq fun u v ↦ (hq₁ u v).trans (hQop u v).symm
    have hQ₂ : Q₂ = Q := uniq fun u v ↦ (hq₂ u v).trans (hQop u v).symm
    have hD₁ : D₁ = D := uniq fun u v ↦ (hd₁ u v).trans (hD u v).symm
    have hD₂ : D₂ = D' := uniq fun u v ↦ (hd₂ u v).trans (hD' u v).symm
    rw [hA₁, hQ₁, hD₁] at he₁
    rw [hA₂, hQ₂, hD₂, hdeq] at he₂
    rw [show A.comp Q - Q.comp A = (A.comp Q - D) - (Q.comp A - D) by abel, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add he₁ he₂)
  refine ⟨A, Q, P, hA, hQop, hP, ?_,
    hwhole.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg hC₁ hC₂)) (Real.rpow_nonneg hH.le _))⟩
  apply le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (add_nonneg hC₃ hC₄)) (Real.rpow_nonneg hH.le _))
  let α : ℂ := (H : ℂ) / (2 * Complex.I)
  let X := A.comp Q - D - α • F
  let Y := Q.comp A - D - α • (-F)
  have hxy : X - Y = A.comp Q - Q.comp A - (H : ℂ) • P := by
    have hs : α + α = (H : ℂ) * (-Complex.I) := calc
      _ = (H : ℂ) / Complex.I := by dsimp [α]; ring
      _ = _ := (div_eq_iff Complex.I_ne_zero).2 (by
        rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one])
    dsimp only [X, Y, P]
    rw [smul_neg, smul_smul, ← hs, show (α + α) • F = α • F + α • F from add_smul α α F]
    abel
  have hscale : H⁻¹ • (X - Y) = H⁻¹ • (A.comp Q - Q.comp A) - P := by
    rw [hxy, smul_sub]
    congr 1
    change H⁻¹ • (H • P) = P
    rw [smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
  rw [← hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  calc
    _ ≤ H⁻¹ * (C₁ * H ^ (2 - 2 / 100 : ℝ) + C₂ * H ^ (2 - 2 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le X Y).trans (add_le_add h₁ h₂))
        (inv_nonneg.mpr hH.le)
    _ = _ := by
      rw [show (2 - 2 / 100 : ℝ) = 1 + (1 - 2 / 100) by norm_num,
        Real.rpow_add hH, Real.rpow_one]
      field_simp [hH.ne']

/-- Any contributing term of the actual interband test lies below twice
the largest active center, plus the width of the right transition. -/
theorem logBandSymbol_frequency_le_of_ne_zero {X : Type*}
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) {F φ : ℝ → ℝ} {H k : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hF : ∀ u ≥ 1, F u = 1) (hw : ∀ j, 0 < w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    (x : X) (z : Space) (Q : X × Space → ℝ)
    (hq : logBandSymbol hn ha J F φ w H k x z Q ≠ 0) :
    k ≤ 2 * narrowWindowB * (Real.log (1 / H) / a) + 1 := by
  by_contra! hk
  apply hq
  unfold logBandSymbol
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hJ, hcenter⟩ := mem_scaledNarrowWindowActive.mp hj
  have hJ' : J ≤ j + 1 := hJ.trans (Nat.le_succ _)
  have hc : n (j + 1) ≤ 2 * n j := hgap j hJ
  have hN : 0 ≤ narrowWindowB * (Real.log (1 / H) / a) :=
    mul_nonneg (by norm_num [narrowWindowB])
      (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  have h₁ : 1 ≤ (k - n j) / w j := (le_div_iff₀ (hw j)).2 (by
    linarith only [hk, hcenter, hw₁ j hJ, hN])
  have h₂ : 1 ≤ (k - n (j + 1)) / w (j + 1) := (le_div_iff₀ (hw _)).2 (by
    linarith only [hk, hcenter, hw₁ (j + 1) hJ', hc])
  rw [logBandWeight, hF _ h₁, hF _ h₂, sub_self, zero_mul, mul_zero]

/-- The actual simultaneous form symbol is zero above the largest active
center plus three widths. -/
theorem narrowGapS_frequency_le_of_ne_zero
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) {χ ψ : ℝ → ℝ} {H k θ : ℝ}
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : narrowGapS hn ha J w χ ψ S H k θ ≠ 0) :
    k ≤ narrowWindowB * (Real.log (1 / H) / a) + 3 := by
  by_contra! hk
  apply hS
  unfold narrowGapS
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hJ, hcenter⟩ := mem_scaledNarrowWindowActive.mp hj
  have h₁ : 3 ≤ (k - n j) / w j := (le_div_iff₀ (hw j)).2 (by
    linarith only [hk, hcenter, hw₁ j hJ])
  rw [narrowGapFormWeight, hχ _ (h₁.trans (le_abs_self _)), zero_pow (by decide), mul_zero,
    zero_smul]

/-- A single plateau on the dilated covector covers every point in a band
of radius (R W) and separates its support from the discarded drift by
at least one when (Wge1). -/
theorem exists_logBand_wider_plateau {R : ℝ} (hR : 0 ≤ R) :
    ∃ f : ContDiffBump (0 : Space), ∀ {W : ℝ}, 1 ≤ W →
      let χ : Space → ℝ := fun z ↦ f (W⁻¹ • z)
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, ‖z‖ ≤ R * W → χ z = 1) ∧
      (∀ z, (R + 2) * W ≤ ‖z‖ → χ z = 0) ∧
      ∀ z, ‖z‖ ≤ R * W → ∀ v, χ v ≠ 1 → 1 ≤ ‖z - v‖ := by
  let f : ContDiffBump (0 : Space) :=
    ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨f, fun {W} hW ↦ ?_⟩
  intro χ
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hscale (z : Space) : ‖W⁻¹ • z‖ = ‖z‖ / W := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW₀.le), div_eq_mul_inv, mul_comm]
  have hone (z : Space) (hz : ‖z‖ ≤ (R + 1) * W) : χ z = 1 := by
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, hscale, div_le_iff₀ hW₀]
    exact hz
  refine ⟨fun z ↦ ⟨f.nonneg, f.le_one⟩, ?_, ?_, ?_⟩
  · exact fun z hz ↦ hone z (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hW₀.le))
  · intro z hz
    by_contra! hn
    have hs : W⁻¹ • z ∈ Function.support f := hn
    rw [f.support_eq, Metric.mem_ball, dist_zero_right, hscale, div_lt_iff₀ hW₀] at hs
    exact (not_lt_of_ge hz) hs
  · intro z hz v hv
    have hlarge : (R + 1) * W < ‖v‖ := lt_of_not_ge fun h ↦ hv (hone v h)
    have ht : ‖v‖ ≤ ‖v - z‖ + ‖z‖ := by
      calc
        ‖v‖ = ‖v - z + z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at ht
    nlinarith only [ht, hz, hlarge, hW]

/-- Multiplication by the scale converts the actual angular drift to a
symbol linear in the scaled covector. Its exact commutator still uses
opposite shifts around the same midpoint. -/
theorem logBand_scaled_graph_drift_commutator_midpoints
    (B : Fin 3 → ℝ × Space → ℝ) (q : Space → Space → ℂ)
    (H t : ℝ) (z w x : Space) :
    adjointWeylCommutatorAmplitude
        (fun l ξ ↦ adjointGraphDriftAmplitude B t l (H • ξ)) q (z, w) x =
      (H : ℂ) * (adjointGraphDriftAmplitude B t z x *
        (q w (x - (1 / 2 : ℝ) • z) - q w (x + (1 / 2 : ℝ) • z)) +
        ((1 / 2 : ℂ) * adjointGraphDriftAmplitude B t z w) *
        (q w (x - (1 / 2 : ℝ) • z) + q w (x + (1 / 2 : ℝ) • z))) := by
  have hs (l ξ : Space) : adjointGraphDriftAmplitude B t l (H • ξ) =
      (H : ℂ) * adjointGraphDriftAmplitude B t l ξ := by
    simp only [adjointGraphDriftAmplitude, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← adjoint_graph_drift_commutator_midpoints]
  simp only [adjointWeylCommutatorAmplitude, weylComposeAmplitude, hs]
  ring

/-- The angular shift first term for one drift component uses the actual
spatial coefficient. The pushforward of Mathlib Fourier measure accounts
for the conversion to angular frequency. -/
theorem logBand_graph_component_poisson_hamilton
    (B : Fin 3 → ℝ × Space → ℝ) (t : ℝ) (i : Fin 3)
    (b : 𝓢(Space, ℂ)) (hb : ∀ y, b y = (B i (t, y) : ℂ))
    {ν : Measure Space} [SFinite ν]
    (q : Space → Space → ℂ) (y ξ g₁ g₂ : Space)
    (hq : Integrable (fun z ↦ q z ξ) ν)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) ν)
    (hqm₀ : Measurable (Function.uncurry q)) (hqd : ∀ z, Differentiable ℝ (q z))
    (hDm : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) ξ p.2))
    {M : Space → ℝ} (hM : Integrable M ν)
    (hD : ∀ w x, ‖fderiv ℝ (q w) x‖ ≤ M w)
    (hgrad : HasFDerivAt (weylShiftSymbol ν q y)
      ((Complex.ofRealCLM.comp (innerSL ℝ g₁)) +
        Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ g₂))) ξ) :
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let β := fun w ↦ 𝓕 (fun x ↦ (B i (t, x) : ℂ)) (adjointAngularFrequency.symm w)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ i
    Integrable β σ → Integrable (fun z ↦ ‖z‖ * ‖β z‖) σ →
    weylPairShiftSymbol σ ν (weylPairPoissonAmplitude (linearDriftAmplitude β e) q) y ξ =
      (B i (t, y) : ℂ) * deriv (fun s : ℝ ↦ weylShiftSymbol ν q (y + s • e) ξ) 0 -
      (inner ℝ e ξ : ℂ) *
        (deriv (fun s : ℝ ↦ (B i (t, y + s • g₁) : ℂ)) 0 +
          Complex.I * deriv (fun s : ℝ ↦ (B i (t, y + s • g₂) : ℂ)) 0) := by
  intro σ β e hβ hβm
  let : SFinite σ := inferInstanceAs
    (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  have h := weyl_pair_poisson_linearDrift_hamilton β q e y ξ g₁ g₂
    hβ hβm hq hqm hqm₀ hqd hDm hM hD hgrad
  have hrec (x : Space) : weylShiftSymbol σ (fun z _ ↦ β z) x 0 = (B i (t, x) : ℂ) :=
    weyl_shift_symbol_graph_drift_coefficient B t i b hb x 0
  simp only [hrec] at h
  exact h

/-- The divided discarded-product bound absorbs the logarithm in the
radius and allows the same jet loss as the retained commutator. -/
theorem exists_logBand_divided_drift_tail_bound
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ {H : ℝ} {U : Set Space} {q d : Space → Space → ℂ} {χ : Space → ℝ},
      0 < H → H ≤ 1 →
      Measurable (Function.uncurry q) → Measurable (Function.uncurry d) →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ l x, ‖q l x‖ ≤ Q * H ^ (-(1 / 100 : ℝ))) →
      (∀ l x, ‖d l x‖ ≤ A * (1 + ‖H • x‖)) →
      (∀ l x, q l x ≠ 0 → H • x ∈ U) →
      (∀ z ∈ U, ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)) →
      (∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) →
      ∃ E : L² →L[ℂ] L²,
        (∀ u : L², E u =ᵐ[volume] weylPairIntegral μ ν
          (fun p y ↦ weylComposeAmplitude q
            (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * d l x) p.1 p.2 y) u) ∧
        ‖H⁻¹ • (E.adjoint + E)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ∀ (S : L² →L[ℂ] L²), (∀ v : L², S v =ᵐ[volume] weylFourierOp μ q v) →
          ∀ (u : lowWeylFourierDomain) (v : L²),
            v =ᵐ[volume] weylFourierOp ν (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * d l x)
              (u : L²) → S v = E u := by
  obtain ⟨D, hD, hlog⟩ := narrow_log_pow_le_rpow 1 ha (by norm_num : (0 : ℝ) < 1 / 100)
  let m := (∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂μ) *
    (∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂ν)
  have hm : 0 ≤ m := mul_nonneg (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ by positivity)
  let C := (2 * Q * A * (1 + R) * 3 ^ (6 : ℕ) / c ^ (5 : ℕ)) * D * m
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro H U q d χ hH hH₁ hqm hdm hχm hχ hq hd hs hU hsep
  let W := 1 + Real.log (1 / H) / a
  have hW : 1 ≤ W := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  have hWle : W ≤ D * H ^ (-(1 / 100 : ℝ)) := by
    simpa only [W, pow_one] using hlog hH hH₁
  obtain ⟨E, hE, he⟩ := exists_logBand_divided_order_one_tail hH hH₁ hc
    (mul_nonneg hR (zero_le_one.trans hW)) (mul_nonneg hQ (Real.rpow_nonneg hH.le _))
    hA hqm hdm hχm hχ hq hd hs hU hsep hμ hν
  refine ⟨E, hE, he.trans ?_, ?_⟩
  swap
  · intro S hS u v hv
    let d₁ (l x : Space) := ((1 - χ (H • x) : ℝ) : ℂ) * d l x
    have hm₁ : Measurable (Function.uncurry d₁) := by
      have hscale : Measurable (fun s : Space × Space ↦ H • s.2) := by fun_prop
      exact (Complex.continuous_ofReal.measurable.comp (measurable_const.sub
        (hχm.comp hscale))).mul hdm
    have hd₁ : ∀ᵐ l ∂ν, ∀ x, ‖d₁ l x‖ ≤ (2 * A) * japaneseBracket x := by
      refine .of_forall fun l x ↦ ?_
      have h₁ : 0 ≤ 1 - χ (H • x) := sub_nonneg.mpr (hχ _).2
      have h₂ : 1 - χ (H • x) ≤ 1 := sub_le_self _ (hχ _).1
      have h₃ : ‖H • x‖ ≤ japaneseBracket x := by
        rw [norm_smul, Real.norm_of_nonneg hH.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hH₁).trans (norm_le_japaneseBracket x)
      simp only [d₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₁]
      calc
        _ ≤ ‖d l x‖ := mul_le_of_le_one_left (norm_nonneg _) h₂
        _ ≤ A * (1 + ‖H • x‖) := hd l x
        _ ≤ _ := by
          rw [mul_comm 2 A, mul_assoc, two_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add (one_le_japaneseBracket _) h₃) hA
    have hi : Integrable (fun z : Space ↦ (2 * A) * (2 * japaneseBracket z)) ν := by
      have hb : Integrable (japaneseBracket : Space → ℝ) ν := hν.mono'
        lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (japaneseBracket_pos z).le]
          exact (pow_one (japaneseBracket z)).symm.le.trans
            (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide)))
      simpa only [mul_assoc] using hb.const_mul ((2 * A) * 2)
    have hv' : weylFourierOp μ q v =ᵐ[volume]
        weylFourierOp μ q (weylFourierOp ν d₁ (u : L²)) := by
      have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
          ((volume : Measure Space).prod μ) volume :=
        Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving
      filter_upwards [Measure.ae_ae_of_ae_prod (hshift.ae hv)] with x hx
      exact integral_congr_ae (hx.mono fun l hl ↦ congrArg
        (fun w ↦ q l (x - (1 / 2 : ℝ) • l) * w) hl)
    apply Lp.ext
    exact (hS v).trans (hv'.trans ((ae_weylFourierOp_comp_on_weighted hqm hm₁
      (.of_forall hq) hd₁ (integrable_const _) hi u.property).trans (hE u).symm))
  have hw' : 1 + R * W ≤ (1 + R) * (D * H ^ (-(1 / 100 : ℝ))) := calc
    _ ≤ (1 + R) * W := by linarith only [hW]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWle (by positivity)
  calc
    _ ≤ (2 * (Q * H ^ (-(1 / 100 : ℝ))) * A *
        ((1 + R) * (D * H ^ (-(1 / 100 : ℝ)))) * 3 ^ (6 : ℕ) / c ^ (5 : ℕ)) *
        H ^ (4 : ℕ) * (∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
      gcongr
    _ = C * H ^ (4 - 2 / 100 : ℝ) := by
      rw [show (4 - 2 / 100 : ℝ) = (-(1 / 100)) + (-(1 / 100)) + 4 by norm_num,
        Real.rpow_add hH, Real.rpow_add hH, show H ^ (4 : ℝ) = H ^ (4 : ℕ) from Real.rpow_natCast H 4]
      dsimp only [C, m]
      ring
    _ ≤ C * H ^ (1 - 2 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)) (by dsimp [C]; positivity)

/-- An operator remainder with a uniform slice estimate gives the
weighted simultaneous-test bound by integration against the square norm. -/
theorem norm_integral_logBand_weighted_drift_error_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : Measure ℝ} {u : ℝ → E} {R : ℝ → E →L[ℂ] E} {H : ℝ → ℝ} {h C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hR : ∀ᵐ t ∂τ, ‖R t‖ ≤ C * H t ^ (1 - 2 / 100 : ℝ))
    (hu : Integrable (fun t ↦ ‖u t‖ ^ 2) τ)
    (hm : AEStronglyMeasurable (fun t ↦ H t * (⟪u t, R t (u t)⟫_ℂ).re) τ) :
    ‖∫ t, H t * (⟪u t, R t (u t)⟫_ℂ).re ∂τ‖ ≤
      C * h ^ (2 - 2 / 100 : ℝ) * ∫ t, ‖u t‖ ^ 2 ∂τ := by
  let D := C * h ^ (2 - 2 / 100 : ℝ)
  have hdom : ∀ᵐ t ∂τ, ‖H t * (⟪u t, R t (u t)⟫_ℂ).re‖ ≤ D * ‖u t‖ ^ 2 := by
    filter_upwards [hH, hR] with t ht hr
    have hi : ‖(⟪u t, R t (u t)⟫_ℂ).re‖ ≤ ‖R t‖ * ‖u t‖ ^ 2 := by
      calc
        _ ≤ ‖⟪u t, R t (u t)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u t‖ * (‖R t‖ * ‖u t‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((R t).le_opNorm _) (norm_nonneg _))
        _ = _ := by ring
    rw [norm_mul, Real.norm_of_nonneg ht.1.le]
    calc
      _ ≤ H t * ((C * H t ^ (1 - 2 / 100 : ℝ)) * ‖u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hi.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) ht.1.le
      _ = (C * H t ^ (2 - 2 / 100 : ℝ)) * ‖u t‖ ^ 2 := by
        rw [show (2 - 2 / 100 : ℝ) = 1 + (1 - 2 / 100) by norm_num,
          Real.rpow_add ht.1, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)) hC) (sq_nonneg _)
  have hmajor := hu.const_mul D
  have hi := hmajor.mono' hm hdom
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm hmajor hdom).trans_eq (integral_const_mul _ _))

private theorem norm_iteratedFDeriv_comp_contraction
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (J : E →L[ℝ] F) (hJ : ‖J‖ ≤ 1) {N : ℕ∞ω}
    (hf : ContDiff ℝ N f) {r : ℕ} (hr : r ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ r (f ∘ J) x‖ ≤ ‖iteratedFDeriv ℝ r f (J x)‖ := by
  rw [J.iteratedFDeriv_comp_right hf x hr]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)

private def logBandCoordinates : Space × Space →L[ℝ] Space × (Fin 3 → ℝ) :=
  (ContinuousLinearMap.id ℝ Space).prodMap
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private theorem norm_logBandCoordinates_le_one : ‖logBandCoordinates‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  change ‖(p.1, WithLp.ofLp p.2)‖ ≤ ‖p‖
  exact norm_prod_le_iff.mpr ⟨norm_fst_le p, (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
    fun i ↦ (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)⟩

/-- The actual band test, evaluated in orthonormal covectors, has the
logarithmic jet budget in the joint physical variables. -/
theorem exists_logBand_physical_test_jet_le
    {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y ↦ b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (J : ℕ) (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A U₀ C₀ u₀ : ℝ} (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha J H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    (Q : ι → Space × Space → ℝ)
    (hQ : ∀ τ j, ContDiff ℝ 30
      (fun p : Space × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)))
    (hQB : ∀ τ j r, r ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ r
      (fun p : Space × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)) x‖ ≤ U₀) :
    ∃ L ≥ (0 : ℝ), ∀ τ H, 0 < H → H < 1 →
      let q := fun p : Space × Space ↦ logBandSymbol hn ha J F φ w H
        (narrowGapFrequency (b τ) H p.1 (WithLp.ofLp p.2)) p.1 p.2 (Q τ)
      ContDiff ℝ 30 q ∧ ∀ r ≤ 30, ∀ p, ‖iteratedFDeriv ℝ r q p‖ ≤ L * H ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨L, hL, hjet⟩ := exists_logBand_current_coefficient_jet_le hB hκ hb hbB hell
    hn ha hc J hw hw₁ hhigh hgap hA hU₀ hC₀ hF hFA hl hr hu₀ hu₀' hφ hφ₁ hcard Q hQ hQB
  refine ⟨L, hL, ?_⟩
  intro τ H hH hH₁ q
  let f := fun p : Space × (Fin 3 → ℝ) ↦ logBandSymbol hn ha J F φ w H
    (narrowGapFrequency (b τ) H p.1 p.2) p.1 (WithLp.toLp 2 p.2) (Q τ)
  have hk : ContDiff ℝ 30 (fun p : Space × (Fin 3 → ℝ) ↦
      narrowGapFrequency (b τ) H p.1 p.2) :=
    contDiff_narrowGapFrequency hH (hb τ) fun y z ↦ (by positivity : 0 ≤ κ * ‖z‖ ^ 2).trans
      (hell τ y z)
  have hf : ContDiff ℝ 30 f := by
    unfold f logBandSymbol
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul
      (((hF.comp ((hk.sub contDiff_const).div_const _)).sub
        (hF.comp ((hk.sub contDiff_const).div_const _))).mul (hQ τ j))
  change ContDiff ℝ 30 (f ∘ logBandCoordinates) ∧ _
  exact ⟨hf.comp_continuousLinearMap, fun r hr p ↦
    (norm_iteratedFDeriv_comp_contraction logBandCoordinates norm_logBandCoordinates_le_one
      hf (by exact_mod_cast hr) p).trans (hjet τ H hH hH₁ r hr _)⟩

/-- Uniform spatial derivative bounds on the physical drift yield the
retained jet bound on the logarithmically widening plateau. -/
theorem exists_logBand_retained_drift_jet_le
    {ι : Type*} {B : ι → Fin 3 → Space → ℝ} {A a : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hB : ∀ t i, ContDiff ℝ 12 (B t i))
    (hjet : ∀ t i r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (B t i) y‖ ≤ A)
    (f : ContDiffBump (0 : Space)) :
    ∃ M ≥ (0 : ℝ), ∀ t H, 0 < H → H ≤ 1 →
      let W := 1 + Real.log (1 / H) / a
      let G := logBandRetainedDrift (B t) (fun z ↦ f (W⁻¹ • z))
      (∀ i j, ContDiff ℝ 12 (fun p : Space × Space ↦ G p.1 p.2 i j)) ∧
      ∀ r ≤ 12, ∀ (p : Space × Space) i j,
        ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ G s.1 s.2 i j) p‖ ≤
          M * H ^ (-(1 / 100 : ℝ)) := by
  let g (i : Fin 3) (z : Space) := f z * z i
  have hg (i : Fin 3) : ContDiff ℝ 12 (g i) := by
    let P : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    exact f.contDiff.mul P.contDiff
  have hgcs (i : Fin 3) : HasCompactSupport (g i) := f.hasCompactSupport.mul_right
  have hbound (i : Fin 3) (r : Fin 13) :
      ∃ C, ∀ z, ‖iteratedFDeriv ℝ (r : ℕ) (g i) z‖ ≤ C := by
    have hcont := (hg i).continuous_iteratedFDeriv (m := (r : ℕ))
      (by exact_mod_cast (show (r : ℕ) ≤ 12 by omega))
    exact hcont.bounded_above_of_compact_support ((hgcs i).iteratedFDeriv _)
  choose C hC using hbound
  let D := ∑ i : Fin 3, ∑ r : Fin 13, C i r
  have hC₀ (i : Fin 3) (r : Fin 13) : 0 ≤ C i r := (norm_nonneg _).trans (hC i r 0)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ hC₀ i r
  have hDu (i : Fin 3) (r : ℕ) (hr : r ≤ 12) (z : Space) :
      ‖iteratedFDeriv ℝ r (g i) z‖ ≤ D := by
    let s : Fin 13 := ⟨r, Nat.lt_succ_of_le hr⟩
    exact (hC i s z).trans ((Finset.single_le_sum (fun j _ ↦ hC₀ i j) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hC₀ j k) (Finset.mem_univ i)))
  obtain ⟨D₀, hD₀, hlog⟩ := narrow_log_pow_le_rpow 1 ha (by norm_num : (0 : ℝ) < 1 / 100)
  let T : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let M := ‖T‖ * (3 * ((2 : ℝ) ^ 12 * A * D)) * D₀
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro t H hH hH₁ W G
  have hW : 1 ≤ W := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  have hWp : 0 < W := zero_lt_one.trans_le hW
  let J : Space × Space →L[ℝ] Space := W⁻¹ • ContinuousLinearMap.snd ℝ Space Space
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖W⁻¹ • p.2‖ ≤ 1 * ‖p‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWp.le), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hW)).trans (norm_snd_le p)
  let f₁ (i : Fin 3) (p : Space × Space) := B t i p.1
  let f₂ (i : Fin 3) := g i ∘ J
  let s (p : Space × Space) := ∑ i, f₁ i p * f₂ i p
  have h₁ (i : Fin 3) : ContDiff ℝ 12 (f₁ i) := (hB t i).comp contDiff_fst
  have h₂ (i : Fin 3) : ContDiff ℝ 12 (f₂ i) := (hg i).comp_continuousLinearMap
  have h₁' (i : Fin 3) (r : ℕ) (hr : r ≤ 12) (p : Space × Space) :
      ‖iteratedFDeriv ℝ r (f₁ i) p‖ ≤ A := by
    let P := ContinuousLinearMap.fst ℝ Space Space
    have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x ↦ by
      change ‖x.1‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_fst_le x
    exact (norm_iteratedFDeriv_comp_contraction P hP (hB t i) (by exact_mod_cast hr) p).trans
      (hjet t i r hr p.1)
  have h₂' (i : Fin 3) (r : ℕ) (hr : r ≤ 12) (p : Space × Space) :
      ‖iteratedFDeriv ℝ r (f₂ i) p‖ ≤ D :=
    (norm_iteratedFDeriv_comp_contraction J hJ (hg i) (by exact_mod_cast hr) p).trans
      (hDu i r hr _)
  have hmul (i : Fin 3) (r : ℕ) (hr : r ≤ 12) (p : Space × Space) :
      ‖iteratedFDeriv ℝ r (fun x ↦ f₁ i x * f₂ i x) p‖ ≤ (2 : ℝ) ^ 12 * A * D := by
    refine (norm_iteratedFDeriv_mul_le (h₁ i) (h₂ i) p (by exact_mod_cast hr)).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * A * D := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        gcongr
        · exact h₁' i j (hj'.trans hr) p
        · exact h₂' i (r - j) ((Nat.sub_le _ _).trans hr) p
      _ = (2 : ℝ) ^ r * A * D := by
        simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) hA) hD
  have hs : ContDiff ℝ 12 s := ContDiff.sum fun i _ ↦ (h₁ i).mul (h₂ i)
  have hs' (r : ℕ) (hr : r ≤ 12) (p : Space × Space) :
      ‖iteratedFDeriv ℝ r s p‖ ≤ 3 * ((2 : ℝ) ^ 12 * A * D) := by
    unfold s
    rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((h₁ i).mul (h₂ i)).contDiffAt.of_le (by exact_mod_cast hr))]
    exact (norm_sum_le _ _).trans (by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
        Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ hmul i r hr p))
  have he (i j : Fin 2) : (fun p : Space × Space ↦ G p.1 p.2 i j) =
      if i = j then fun p ↦ W • (T (s p)) else fun _ ↦ 0 := by
    funext p
    have he' : W * s p = f (W⁻¹ • p.2) * ∑ i, B t i p.1 * p.2 i := by
      simp only [s, f₁, f₂, Function.comp_apply, J, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change W * (B t i p.1 * (f (W⁻¹ • p.2) * (W⁻¹ * p.2 i))) = _
      field_simp [hWp.ne']
    by_cases hij : i = j
    · simp only [hij, ite_true, G, logBandRetainedDrift, logBandDriftHamiltonian, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_one]
      change _ = (W : ℂ) * (Complex.I * (s p : ℂ))
      rw [mul_left_comm (W : ℂ), ← Complex.ofReal_mul, he', Complex.ofReal_mul, mul_assoc]
    · simp [hij, G, logBandRetainedDrift]
  have hT : ContDiff ℝ 12 (T ∘ s) := T.contDiff.comp hs
  refine ⟨fun i j ↦ ?_, fun r hr p i j ↦ ?_⟩
  · rw [he]
    split_ifs
    · exact hT.const_smul W
    · exact contDiff_const
  · rw [he]
    split_ifs
    · change ‖iteratedFDeriv ℝ r (W • (T ∘ s)) p‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hT.contDiffAt.of_le (by exact_mod_cast hr)),
        norm_smul, Real.norm_of_nonneg hWp.le]
      have ht := (T.norm_iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast hr)).trans
        (mul_le_mul_of_nonneg_left (hs' r hr p) (norm_nonneg _))
      have hW' : W ≤ D₀ * H ^ (-(1 / 100 : ℝ)) := by simpa only [W, pow_one] using hlog hH hH₁
      exact (mul_le_mul (hW') ht (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
    · change ‖iteratedFDeriv ℝ r (0 : Space × Space → ℂ) p‖ ≤ _
      rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity

/-- Ellipticity converts a bound on the metric frequency into a radius
for the physical covector in the same coordinates as the Weyl operators. -/
theorem norm_le_logBand_radius_of_frequency_le
    {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {κ H L : ℝ} (hκ : 0 < κ)
    (hell : ∀ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * z i * z j)
    {y z : Space} (hL : narrowGapFrequency b H y (WithLp.ofLp z) ≤ L) :
    ‖z‖ ≤ Real.sqrt (3 / κ) * L := by
  have hn : ‖z‖ ^ 2 ≤ 3 * ‖WithLp.ofLp z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, ‖WithLp.ofLp z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (WithLp.ofLp z) i) _
      _ = _ := by simp
  have hn' := hell y (WithLp.ofLp z)
  have hk : 0 ≤ H ^ 2 + ∑ i, ∑ j, b y i j * (WithLp.ofLp z) i * (WithLp.ofLp z) j :=
    add_nonneg (sq_nonneg _) ((by positivity : 0 ≤ κ * ‖WithLp.ofLp z‖ ^ 2).trans hn')
  have hL₀ : 0 ≤ L := (Real.sqrt_nonneg _).trans hL
  have hroot : Real.sqrt (H ^ 2 + ∑ i, ∑ j,
      b y i j * (WithLp.ofLp z) i * (WithLp.ofLp z) j) ≤ L := hL
  have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  rw [Real.sq_sqrt hk] at hr
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hL₀)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hq : ‖WithLp.ofLp z‖ ^ 2 ≤ L ^ 2 / κ := (le_div_iff₀ hκ).2 (by
    rw [mul_comm]
    linarith only [hn', hr, sq_nonneg H])
  exact (hn.trans (mul_le_mul_of_nonneg_left hq (by norm_num))).trans_eq (by ring)

/-- Uniform families of shrinking-band tests use one wider plateau profile.
The retained divided commutator bound is uniform in the slice index. -/
theorem exists_logBand_physical_retained_drift_bound
    {ι : Type*} {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B : ι → Fin 3 → Space → ℝ} {q : ι → ℝ → Space → Space → Mat}
    {a A L R : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ t i, ContDiff ℝ 12 (B t i))
    (hBjet : ∀ t i r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (B t i) y‖ ≤ A)
    (hBext : ∀ t i y, y ∉ K → B t i y = B t i y₀)
    (hq : ∀ t H, 0 < H → H ≤ 1 → ∀ i j,
      ContDiff ℝ 12 (fun p : Space × Space ↦ q t H p.1 p.2 i j))
    (hqjet : ∀ t H, 0 < H → H ≤ 1 → ∀ r ≤ 12, ∀ (p : Space × Space) i j,
      ‖iteratedFDeriv ℝ r (fun s : Space × Space ↦ q t H s.1 s.2 i j) p‖ ≤
        L * H ^ (-(1 / 100 : ℝ)))
    (hqext : ∀ t H y, y ∉ K → ∀ z, q t H y z = q t H y₀ z)
    (hqrad : ∀ t H, 0 < H → H ≤ 1 → ∀ y z, q t H y z ≠ 0 →
      ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)) :
    ∃ (f : ContDiffBump (0 : Space)) (C : ℝ), 0 ≤ C ∧
      ∀ t H, 0 < H → H ≤ 1 →
        let χ : Space → ℝ := fun z ↦ f ((1 + Real.log (1 / H) / a)⁻¹ • z)
        (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
        (∀ z v, ‖z‖ ≤ R * (1 + Real.log (1 / H) / a) → χ v ≠ 1 → 1 ≤ ‖z - v‖) ∧
        ∃ D Q P : Op,
          (∀ u v, ⟪v, D u⟫_ℂ = narrowWindowWeylPairing y₀ H (logBandRetainedDrift (B t) χ) u v) ∧
          (∀ u v, ⟪v, Q u⟫_ℂ = narrowWindowWeylPairing y₀ H (q t H) u v) ∧
          (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (logBandDriftHamilton (B t) (q t H)) u v) ∧
          ‖H⁻¹ • (D.comp Q - Q.comp D) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
          ‖D.comp Q - Q.comp D‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨f, hf⟩ := exists_logBand_wider_plateau hR
  obtain ⟨M, hM, hjet⟩ := exists_logBand_retained_drift_jet_le hA ha hB hBjet f
  obtain ⟨C, hC, hcomm⟩ := exists_logBand_retained_divided_drift_bound hK hL hM
  refine ⟨f, C, hC, ?_⟩
  intro t H hH hH₁ χ
  have hW : 1 ≤ 1 + Real.log (1 / H) / a := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  obtain ⟨hχ, _, _, hsep⟩ := hf hW
  obtain ⟨hd, hdjet⟩ := hjet t H hH hH₁
  have hb (i : Fin 3) : Differentiable ℝ (fun z : Space ↦ z i) := by
    let P : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    exact P.differentiable
  have hHam : Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian (B t))) := by
    change Differentiable ℝ (Complex.ofRealCLM ∘ fun p : Space × Space ↦ ∑ i, B t i p.1 * p.2 i)
    exact Complex.ofRealCLM.differentiable.comp (Differentiable.fun_sum fun i _ ↦
      (((hB t i).differentiable (by norm_num)).comp differentiable_fst).mul
        ((hb i).comp differentiable_snd))
  have hext (y : Space) (hy : y ∉ K) (z : Space) :
      logBandRetainedDrift (B t) χ y z = logBandRetainedDrift (B t) χ y₀ z := by
    simp only [logBandRetainedDrift, logBandDriftHamiltonian, hBext t _ y hy]
  refine ⟨hχ, fun z v hz hv ↦ hsep z hz v hv, ?_⟩
  exact hcomm (U := {z | ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)}) hy₀ hH zero_lt_one hHam
    (hqrad t H hH hH₁) hsep (hq t H hH hH₁) hd (hqjet t H hH hH₁)
    hdjet (hqext t H) hext

/-- Both actual tests fit the same logarithmic covector radius. The bound
for the interband test includes the right edge of the next band, while
the form uses the support of its squared gap cutoff. -/
theorem logBand_test_and_form_covector_radius
    {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ χ ψ : ℝ → ℝ} (hF : ∀ u ≥ 1, F u = 1) (hχ : ∀ u, 3 ≤ |u| → χ u = 0)
    (Q : Space × Space → ℝ) (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (θ : ℝ) (y z : Space) :
    let k := narrowGapFrequency b H y (WithLp.ofLp z)
    let R := Real.sqrt (3 / κ) * (2 * narrowWindowB + 3)
    let W := 1 + Real.log (1 / H) / a
    (logBandSymbol hn ha J F φ w H k y z Q ≠ 0 → ‖z‖ ≤ R * W) ∧
    (narrowGapS hn ha J w χ ψ S H k θ ≠ 0 → ‖z‖ ≤ R * W) := by
  intro k R W
  let N := Real.log (1 / H) / a
  have hN : 0 ≤ N :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le
  have hnb : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  have hcommon (hk : k ≤ (2 * narrowWindowB + 3) * W) : ‖z‖ ≤ R * W :=
    (norm_le_logBand_radius_of_frequency_le hκ hell hk).trans_eq (by dsimp [R]; ring)
  constructor
  · intro hq
    apply hcommon
    have h := logBandSymbol_frequency_le_of_ne_zero hn ha J hH hH₁ hF hw hw₁ hgap y z Q hq
    change k ≤ 2 * narrowWindowB * N + 1 at h
    change k ≤ (2 * narrowWindowB + 3) * (1 + N)
    nlinarith only [h, hnb, hN]
  · intro hs
    apply hcommon
    have h := narrowGapS_frequency_le_of_ne_zero hn ha J hχ hw hw₁ S hs
    change k ≤ narrowWindowB * N + 3 at h
    change k ≤ (2 * narrowWindowB + 3) * (1 + N)
    nlinarith only [h, hnb, hN, mul_nonneg hnb hN]

/-- In the simultaneous gap pairing the prefactor cancels the inverse
scale on the drift. Its resulting commutator bound integrates against
the square mass, with no dependence on the length of time support. -/
theorem norm_integral_logBand_weighted_drift_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : Measure ℝ} {u : ℝ → E} {D : ℝ → E →L[ℂ] E} {H : ℝ → ℝ} {h C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hD : ∀ᵐ t ∂τ, ‖D t‖ ≤ C * H t ^ (1 - 2 / 100 : ℝ))
    (hu : Integrable (fun t ↦ ‖u t‖ ^ 2) τ)
    (hm : AEStronglyMeasurable (fun t ↦ (⟪u t, D t (u t)⟫_ℂ).re) τ) :
    ‖∫ t, (⟪u t, D t (u t)⟫_ℂ).re ∂τ‖ ≤
      C * h ^ (1 - 2 / 100 : ℝ) * ∫ t, ‖u t‖ ^ 2 ∂τ := by
  let b := C * h ^ (1 - 2 / 100 : ℝ)
  have hdom : ∀ᵐ t ∂τ, ‖(⟪u t, D t (u t)⟫_ℂ).re‖ ≤ b * ‖u t‖ ^ 2 := by
    filter_upwards [hH, hD] with t ht hd
    have hb : ‖D t‖ ≤ b := hd.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)) hC)
    calc
      _ ≤ ‖⟪u t, D t (u t)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u t‖ * (b * ‖u t‖) := (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (((D t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by ring
  have hi := (hu.const_mul b).mono' hm hdom
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (hu.const_mul b) hdom).trans_eq (integral_const_mul _ _))

/-- A full tested drift on the physical Fourier domain splits into the
retained commutator and the two adjoint-related discarded products. The
Fourier scale is allowed to be a fixed multiple of the physical scale,
so Mathlib frequency coordinates use (2pi H). -/
theorem exists_logBand_physical_domain_divided_drift
    {K : Set Space} (hK : IsCompact K)
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c scale R L M Q₀ A₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hscale : 0 < scale)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M) (hQ₀ : 0 ≤ Q₀) (hA₀ : 0 ≤ A₀)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ {y₀ : Space} {H : ℝ} {B : Fin 3 → Space → ℝ}
      {χ : Space → ℝ} {q : Space → Space → Mat} {U : Set Space}
      {W A : Op} {G : logBandFourierDomain → PairL²}
      {p₀ q₀ : Fin 2 → Fin 2 → Space → Space → ℂ}
      {v vχ : logBandFourierDomain → Fin 2 → Fin 2 → L²},
      y₀ ∉ K → 0 < H → H ≤ 1 → scale * H ≤ 1 →
      let σ := scale * H
      let g := logBandRetainedDrift B χ
      Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian B)) →
      (∀ y z, q y z ≠ 0 → z ∈ U) →
      (∀ z ∈ U, ∀ w, χ w ≠ 1 → c ≤ ‖z - w‖) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ (t : Space × Space) i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤
          L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ (t : Space × Space) i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ g s.1 s.2 i j) t‖ ≤
          M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) → (∀ y ∉ K, ∀ z, g y z = g y₀ z) →
      (∀ y z, (q y z).IsHermitian) →
      RepresentsNarrowWindowWeyl y₀ H q W → RepresentsNarrowWindowWeyl y₀ H g A →
      (∀ i j, Measurable (Function.uncurry (q₀ i j))) →
      (∀ i j, Measurable (Function.uncurry (p₀ i j))) →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ i j l x, ‖q₀ i j l x‖ ≤ Q₀ * H ^ (-(1 / 100 : ℝ))) →
      (∀ i j l x, ‖p₀ i j l x‖ ≤ A₀ * (1 + ‖σ • x‖)) →
      (∀ i j l x, q₀ i j l x ≠ 0 → σ • x ∈ U) →
      (∀ z ∈ U, ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)) →
      (∀ (u : PairL²) i, (𝓕 ((W u) i) : L²) =ᵐ[volume]
        fun x ↦ ∑ j, weylFourierOp μ (q₀ i j) (𝓕 (u j) : L²) x) →
      (∀ (u : logBandFourierDomain) i, (𝓕 ((G u) i) : L²) = v u i 0 + v u i 1) →
      (∀ (u : logBandFourierDomain) i, (𝓕 ((A u) i) : L²) = vχ u i 0 + vχ u i 1) →
      (∀ (u : logBandFourierDomain) i j, v u i j =ᵐ[volume]
        weylFourierOp ν (p₀ i j) (𝓕 ((u : PairL²) j) : L²)) →
      (∀ (u : logBandFourierDomain) i j, vχ u i j =ᵐ[volume] weylFourierOp ν
        (fun l x ↦ (χ (σ • x) : ℂ) * p₀ i j l x) (𝓕 ((u : PairL²) j) : L²)) →
      ∃ T P : Op,
        (∀ u : logBandFourierDomain, T u = W (H⁻¹ • G u)) ∧
        RepresentsNarrowWindowWeyl y₀ H (logBandDriftHamilton B q) P ∧
        ‖-(T.adjoint + T) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖H • (T.adjoint + T)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C₁, hC₁, hret⟩ := exists_logBand_retained_divided_drift_bound hK hL hM
  obtain ⟨D, hD, hlog⟩ := narrow_log_pow_le_rpow 1 ha (by norm_num : (0 : ℝ) < 1 / 100)
  let I₁ := ∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂μ
  let I₂ := ∫ l : Space, japaneseBracket l ^ (6 : ℕ) ∂ν
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  let C₂ := 16 * (Q₀ * A₀ * (1 + R) * D * (scale / c) ^ (5 : ℕ) *
    3 ^ (6 : ℕ) * I₁ * I₂)
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro y₀ H B χ q U W A G p₀ q₀ v vχ hy hH hH₁ hσ₁ σ g hb hs hsep
    hq hg hqjet hgjet hqe hge hHerm hW hA hq₀m hp₀m hχm hχ hq₀ hp₀ hq₀s hU hrow hG hArow hv hvχ
  obtain ⟨A', W', P, hA', hW', hP, hr, hfull⟩ :=
    hret hy hH hc hb hs hsep hq hg hqjet hgjet hqe hge
  rw [RepresentsNarrowWindowWeyl.unique hA' hA, RepresentsNarrowWindowWeyl.unique hW' hW] at hr hfull
  have hWself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH (fun i j ↦ (hq i j).of_le (by norm_num))
      (fun n hn t i j ↦ hqjet n (by omega) t i j) hqe hHerm hW)
  let W₀ := 1 + Real.log (1 / H) / a
  have hW₀ : 1 ≤ W₀ := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  have hWlog : W₀ ≤ D * H ^ (-(1 / 100 : ℝ)) := by
    simpa only [W₀, pow_one] using hlog hH hH₁
  have hσ : 0 < σ := mul_pos hscale hH
  let V (u : logBandFourierDomain) (i j : Fin 2) := v u i j - vχ u i j
  have hVT (u : logBandFourierDomain) (i : Fin 2) :
      (𝓕 (((G u - A u) : PairL²) i) : L²) = V u i 0 + V u i 1 := by
    change (𝓕 ((G u) i - (A u) i) : L²) = _
    rw [FourierTransform.fourier_sub, hG, hArow]
    dsimp only [V]
    abel
  have hv₁ (u : logBandFourierDomain) (i j : Fin 2) :
      V u i j =ᵐ[volume] weylFourierOp ν
        (fun l x ↦ ((1 - χ (σ • x) : ℝ) : ℂ) * p₀ i j l x) (𝓕 ((u : PairL²) j) : L²) := by
    have hbound : ∀ᵐ l ∂ν, ∀ x, ‖p₀ i j l x‖ ≤ (2 * A₀) * japaneseBracket x := by
      refine .of_forall fun l x ↦ (hp₀ i j l x).trans ?_
      have hx : ‖σ • x‖ ≤ japaneseBracket x := by
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans (norm_le_japaneseBracket x)
      rw [mul_comm 2 A₀, mul_assoc, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (one_le_japaneseBracket _) hx) hA₀
    have hi : Integrable (fun l : Space ↦ (2 * A₀) * (2 * japaneseBracket l)) ν := by
      have hj : Integrable (japaneseBracket : Space → ℝ) ν := hν.mono'
        lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (japaneseBracket_pos z).le]
          exact (pow_one (japaneseBracket z)).symm.le.trans
            (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide)))
      simpa only [mul_assoc] using hj.const_mul ((2 * A₀) * 2)
    have he := ae_logBand_order_one_sub_annular (H := σ) (hp₀m i j) hχm hχ hbound hi (u.property j)
    filter_upwards [Lp.coeFn_sub (v u i j) (vχ u i j), hv u i j, hvχ u i j, he]
      with x hx hfullx hannx htailx
    exact (show V u i j x = _ from hx).trans ((congrArg₂ (· - ·) hfullx hannx).trans htailx)
  obtain ⟨E, hE, hEn⟩ := exists_logBand_physical_domain_right_tail hσ hσ₁ hc
    (mul_nonneg hR (zero_le_one.trans hW₀)) (mul_nonneg hQ₀ (Real.rpow_nonneg hH.le _))
    hA₀ hq₀m hp₀m hχm hχ hq₀ hp₀ hq₀s hU hsep hμ hν hrow hVT hv₁
  let T : Op := H⁻¹ • (W.comp A + E)
  have hT (u : logBandFourierDomain) : T u = W (H⁻¹ • G u) := by
    have he := hE u
    rw [map_sub] at he
    change H⁻¹ • (W (A u) + E u) = W ((H⁻¹ : ℝ) • G u)
    rw [ContinuousLinearMap.map_smul_of_tower, ← he]
    congr 1
    abel
  have hrealadj (r : ℝ) (X : Op) : (r • X).adjoint = r • X.adjoint := by
    change (((r : ℝ) : ℂ) • X).adjoint = (((r : ℝ) : ℂ) • X.adjoint)
    rw [map_smulₛₗ]
    exact congrArg (fun c : ℂ ↦ c • X.adjoint) (Complex.conj_ofReal _)
  have hskew : A.adjoint = -A := by
    have hj : NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ))) g :=
      ⟨fun i j ↦ (hg i j).of_le (by norm_num), fun n hn t i j ↦ hgjet n (by omega) t i j, hge⟩
    have hgr : (fun y z ↦ (g y z)ᴴ) = fun y z ↦ (-1 : ℂ) • g y z := by
      funext y z
      simp only [g, logBandRetainedDrift, logBandDriftHamiltonian, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        smul_smul, neg_mul, one_mul]
    have hAdj := hA.adjoint hK hH (mul_nonneg hM (Real.rpow_nonneg hH.le _)) hj
    rw [hgr] at hAdj
    apply RepresentsNarrowWindowWeyl.unique hAdj
    intro u w
    rw [show (-A) u = -(A u) from rfl, inner_neg_right, hA, logBand_weyl_pairing_smul, neg_one_mul]
  have hTsum : -(T.adjoint + T) =
      H⁻¹ • (A.comp W - W.comp A) - H⁻¹ • (E.adjoint + E) := by
    simp only [T, hrealadj, map_add, ContinuousLinearMap.adjoint_comp, hWself, hskew,
      ContinuousLinearMap.neg_comp, smul_add, smul_sub, smul_neg]
    abel
  have htailnorm : ‖H⁻¹ • (E.adjoint + E)‖ ≤ C₂ * H ^ (1 - 2 / 100 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    have hpos : (0 : ℝ) ≤ H⁻¹ := inv_nonneg.mpr hH.le
    have hE' : ‖E.adjoint + E‖ ≤ 2 * ‖E‖ := by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E
    have hw' : 1 + R * W₀ ≤ (1 + R) * (D * H ^ (-(1 / 100 : ℝ))) := calc
      _ ≤ (1 + R) * W₀ := by linarith only [hW₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left hWlog (by positivity)
    calc
      _ ≤ H⁻¹ * (2 * ‖E‖) := mul_le_mul_of_nonneg_left hE' hpos
      _ ≤ H⁻¹ * (2 * (8 * ((Q₀ * H ^ (-(1 / 100 : ℝ))) * A₀ *
          ((1 + R) * (D * H ^ (-(1 / 100 : ℝ)))) * (σ / c) ^ (5 : ℕ) *
          3 ^ (6 : ℕ) * I₁ * I₂))) := by
        gcongr
        exact hEn.trans (by gcongr)
      _ = C₂ * H ^ (4 - 2 / 100 : ℝ) := by
        rw [show (4 - 2 / 100 : ℝ) = -(1 / 100) + -(1 / 100) + 4 by norm_num,
          Real.rpow_add hH, Real.rpow_add hH,
          show H ^ (4 : ℝ) = H ^ (4 : ℕ) from Real.rpow_natCast H 4]
        dsimp only [C₂, σ]
        field_simp [hH.ne', hc.ne']; ring
      _ ≤ C₂ * H ^ (1 - 2 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)) hC₂
  refine ⟨T, P, hT, hP, ?_, ?_⟩
  · rw [hTsum, sub_right_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hr htailnorm)
  · have he : -(H • (T.adjoint + T)) = A.comp W - W.comp A - H • (H⁻¹ • (E.adjoint + E)) := by
      rw [← smul_neg, hTsum, smul_sub, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    rw [← norm_neg, he, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add hfull ?_)
    rw [norm_smul, Real.norm_of_nonneg hH.le]
    exact (mul_le_mul_of_nonneg_left htailnorm hH.le).trans
      (mul_le_of_le_one_left (by positivity) hH₁)

/-- Twelve compactly supported spatial jets give a uniform twelfth-power
shift envelope. This supplies the sixth moment after moving the envelope
into the Fourier measure. -/
theorem exists_logBand_spatial_fourier_decay {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Space → ℂ} {L : ℝ},
      0 ≤ L → ContDiff ℝ 12 f → tsupport f ⊆ K →
      (∀ n ≤ 12, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ L) →
      ∀ ξ, ‖𝓕 f ξ‖ ≤ C * L * japaneseBracket ξ ^ (-12 : ℤ) := by
  let C := 64 * (1 + 4096 * 13) * volume.real K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f L hL hf hfs hjet ξ
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hfs
  have hi (n : ℕ) (hn : n ≤ 12) : Integrable (iteratedFDeriv ℝ n f) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hcs.iteratedFDeriv n)
  have hb (n : ℕ) (hn : n ≤ 12) : (∫ x, ‖iteratedFDeriv ℝ n f x‖) ≤ volume.real K * L := by
    have hz (y : Space) (hy : y ∉ K) : ‖iteratedFDeriv ℝ n f y‖ = 0 := by
      by_contra h
      exact hy (hfs (support_iteratedFDeriv_subset (𝕜 := ℝ) n
        (show y ∈ Function.support (iteratedFDeriv ℝ n f) from fun he ↦ h (by rw [he, norm_zero]))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [setIntegral_const, smul_eq_mul] using setIntegral_mono_on (hi n hn).norm.integrableOn
      (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
      (fun y _ ↦ hjet n hn y)
  have h0 : ‖𝓕 f ξ‖ ≤ volume.real K * L := (Real.norm_fourier_le_integral_norm f ξ).trans
    (by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide))
  have h12 : ‖ξ‖ ^ 12 * ‖𝓕 f ξ‖ ≤ 4096 * (13 * (volume.real K * L)) := by
    have hw (k n : ℕ) (hk : (k : ℕ∞) ≤ 0) (hn : (n : ℕ∞) ≤ 12) :
        Integrable (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
      subst k
      simpa only [pow_zero, one_mul] using (hi n (by exact_mod_cast hn)).norm
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := 0) (k := 0) (n := 12) hf hw (by simp) (by norm_num) ξ
    simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, Finset.range_one,
      Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply,
      norm_iteratedFDeriv_zero] at h
    norm_num at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change (∑ j ∈ Finset.range 13, ∫ x, ‖iteratedFDeriv ℝ j f x‖) ≤ _
    simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_card_nsmul (Finset.range 13) _ _
        (fun j hj ↦ hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hbr : japaneseBracket ξ ^ (12 : ℕ) ≤ 64 * (1 + ‖ξ‖ ^ (12 : ℕ)) := by
    rw [show japaneseBracket ξ ^ (12 : ℕ) = (japaneseBracket ξ ^ (2 : ℕ)) ^ (6 : ℕ) by
      rw [← pow_mul], japaneseBracket, Real.sq_sqrt (by positivity)]
    rcases le_or_gt ‖ξ‖ 1 with h | h
    · have hsq : ‖ξ‖ ^ 2 ≤ 1 := by
        simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg ξ) h 2)
      exact (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)
        (show 1 + ‖ξ‖ ^ 2 ≤ 2 by linarith) 6).trans (by
          nlinarith only [pow_nonneg (norm_nonneg ξ) 12])
    · have hsq : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ h.le
      calc
        _ ≤ (2 * ‖ξ‖ ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 64 * ‖ξ‖ ^ 12 := by ring
        _ ≤ _ := by linarith
  have hmul : japaneseBracket ξ ^ (12 : ℕ) * ‖𝓕 f ξ‖ ≤ C * L := calc
    _ ≤ (64 * (1 + ‖ξ‖ ^ (12 : ℕ))) * ‖𝓕 f ξ‖ :=
      mul_le_mul_of_nonneg_right hbr (norm_nonneg _)
    _ = 64 * (‖𝓕 f ξ‖ + ‖ξ‖ ^ (12 : ℕ) * ‖𝓕 f ξ‖) := by ring
    _ ≤ 64 * (volume.real K * L + 4096 * (13 * (volume.real K * L))) :=
      mul_le_mul_of_nonneg_left (add_le_add h0 h12) (by norm_num)
    _ = C * L := by dsimp only [C]; ring
  rw [show japaneseBracket ξ ^ (-12 : ℤ) = (japaneseBracket ξ ^ (12 : ℕ))⁻¹ by rfl,
    ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) _)).2 (by rwa [mul_comm])

/-- The Fourier shift weight used for separated tails includes enough decay
for a sixth moment in three space dimensions. -/
@[expose] def logBandShiftWeight (z : Space) : ℝ := japaneseBracket z ^ (-12 : ℤ)

/-- The shift measure retains both the Fourier density and the atom
representing the exterior spatial value of a symbol. -/
@[expose] def logBandShiftMeasure : Measure Space :=
  ((volume : Measure Space) + Measure.dirac 0).withDensity (fun z ↦ ENNReal.ofReal (logBandShiftWeight z))

/-- The shift weight is positive, so moving it into the measure preserves
the Weyl action. -/
theorem logBandShiftWeight_pos (z : Space) : 0 < logBandShiftWeight z :=
  zpow_pos (japaneseBracket_pos _) _

/-- The Fourier shift weight is measurable. -/
theorem measurable_logBandShiftWeight : Measurable logBandShiftWeight :=
  (lipschitzWith_japaneseBracket.continuous.zpow₀ _
    (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).measurable

private theorem logBandShiftWeight_integrable_moment :
    Integrable (fun z : Space ↦ logBandShiftWeight z * japaneseBracket z ^ (6 : ℕ))
      ((volume : Measure Space) + Measure.dirac 0) := by
  apply Integrable.add_measure _ (integrable_dirac eNorm_lt_top)
  have hm := measurable_logBandShiftWeight.mul
    ((lipschitzWith_japaneseBracket.continuous.measurable : Measurable (japaneseBracket : Space → ℝ)).pow_const 6)
  refine integrable_japaneseBracket_neg_four.mono' hm.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (logBandShiftWeight_pos z).le
    (pow_nonneg (japaneseBracket_pos z).le _))]
  change japaneseBracket z ^ (-12 : ℤ) * japaneseBracket z ^ ((6 : ℕ) : ℤ) ≤ _
  rw [← zpow_add₀ (japaneseBracket_pos z).ne']
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)

instance : IsFiniteMeasure logBandShiftMeasure := by
  apply isFiniteMeasure_withDensity_ofReal
  refine (logBandShiftWeight_integrable_moment.mono' measurable_logBandShiftWeight.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)).hasFiniteIntegral
  rw [Real.norm_of_nonneg (logBandShiftWeight_pos z).le]
  exact le_mul_of_one_le_right (logBandShiftWeight_pos z).le (one_le_pow₀ (one_le_japaneseBracket z))

/-- The finite Fourier shift measure has the sixth moment required for
the discarded order-one products. -/
theorem integrable_logBandShiftMeasure_sixth_moment :
    Integrable (fun z : Space ↦ japaneseBracket z ^ (6 : ℕ)) logBandShiftMeasure := by
  apply (integrable_withDensity_iff_integrable_smul' measurable_logBandShiftWeight.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (logBandShiftWeight_pos _).le, smul_eq_mul] using
    logBandShiftWeight_integrable_moment

/-- The reweighted amplitude and the original amplitude have the same
Fourier action, with the exterior atom included. -/
theorem logBand_weylFourierOp_shiftMeasure (q : Space → Space → ℂ) (v : Space → ℂ) :
    weylFourierOp logBandShiftMeasure (fun l x ↦ q l x / (logBandShiftWeight l : ℂ)) v =
      weylFourierOp ((volume : Measure Space) + Measure.dirac 0) q v :=
  weylFourierOp_withDensity_div measurable_logBandShiftWeight logBandShiftWeight_pos q v

/-- An actual midpoint amplitude with its shift envelope placed in
`logBandShiftMeasure`. -/
@[expose] def logBandPhysicalAmplitude (q : Space → Space → ℂ) (y₀ : Space)
    (H : ℝ) (l x : Space) : ℂ :=
  narrowWindowEntryAmplitude q y₀ H l x / (logBandShiftWeight l : ℂ)

/-- The full Fourier rows of a physical Weyl realization use the
reweighted midpoint amplitudes of its entries. -/
theorem logBand_physical_fourier_row {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → Mat} {y₀ : Space} {H L : ℝ} (hH : 0 < H)
    (hj : NarrowWindowSymbolJets K y₀ L q) {W : Op}
    (hW : RepresentsNarrowWindowWeyl y₀ H q W) (u : PairL²) (i : Fin 2) :
    (𝓕 ((W u) i) : L²) =ᵐ[volume] fun x ↦
      ∑ j, weylFourierOp logBandShiftMeasure
        (logBandPhysicalAmplitude (fun y z ↦ q y z i j) y₀ H) (𝓕 (u j) : L²) x := by
  have hr := narrowWindow_matrix_row_ae hK hH hj.contDiff hj.norm_iteratedFDeriv_le hj.eq_exterior hW u i
  filter_upwards [hr] with x hx
  refine hx.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact congrFun (logBand_weylFourierOp_shiftMeasure
    (narrowWindowEntryAmplitude (fun y z ↦ q y z i j) y₀ H) (𝓕 (u j) : L²)).symm x

/-- For an actual logarithmic-band amplitude the covector cutoff is
evaluated at the angular midpoint, including at the exterior atom. -/
theorem logBand_physical_amplitude_covector_cutoff
    (q : Space → Space → ℂ) (χ : Space → ℝ) (y₀ : Space) (H : ℝ) (l x : Space) :
    logBandPhysicalAmplitude (fun y z ↦ χ z • q y z) y₀ H l x =
      (χ ((2 * Real.pi * H) • x) : ℂ) * logBandPhysicalAmplitude q y₀ H l x := by
  rw [logBandPhysicalAmplitude, narrow_window_entry_amplitude_smul_covector_cutoff,
    Complex.real_smul, mul_div_assoc, logBandPhysicalAmplitude]

/-- Actual midpoint amplitudes inherit the covector support of their
physical symbols. -/
theorem logBand_physical_amplitude_support
    {q : Space → Space → ℂ} {U : Set Space}
    (hU : ∀ y z, q y z ≠ 0 → z ∈ U) (y₀ : Space) (H : ℝ) (l x : Space)
    (h : logBandPhysicalAmplitude q y₀ H l x ≠ 0) :
    (2 * Real.pi * H) • x ∈ U := by
  by_contra hz
  apply h
  have hzero (y : Space) : q y ((2 * Real.pi * H) • x) = 0 :=
    not_ne_iff.mp fun hq ↦ hz (hU y _ hq)
  by_cases hl : l = 0
  · simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_true, hzero, zero_div]
  · simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_false,
      windowSpatialFourier, hzero, sub_self]
    simp only [Real.fourier_eq', smul_zero, integral_zero, zero_div]

/-- Uniform joint jets, with a common spatial exterior, give a bounded
amplitude relative to the finite logarithmic-band shift measure. -/
theorem exists_logBand_physical_amplitude_bound {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {q : Space → Space → ℂ} {y₀ : Space} {H L : ℝ},
      0 ≤ L → ContDiff ℝ 12 (Function.uncurry q) →
      (∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) →
      Measurable (Function.uncurry (logBandPhysicalAmplitude q y₀ H)) ∧
      ∀ l x, ‖logBandPhysicalAmplitude q y₀ H l x‖ ≤ C * L := by
  obtain ⟨D, hD, hfourier⟩ := exists_logBand_spatial_fourier_decay hK
  refine ⟨max 1 (2 * D), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro q y₀ H L hL hq hJ he
  have hm : Measurable (fun p : Space × Space ↦ (logBandShiftWeight p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_logBandShiftWeight.comp measurable_fst)
  refine ⟨(measurable_narrowWindowEntryAmplitude hK H hq.continuous he).div hm, ?_⟩
  intro l x
  let z := (2 * Real.pi * H) • x
  have hval (y : Space) : ‖q y z‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_zero, Function.uncurry_apply_pair] using hJ 0 (by decide) (y, z)
  by_cases hl : l = 0
  · have hw : logBandShiftWeight l = 1 := by simp [hl, logBandShiftWeight, japaneseBracket]
    rw [logBandPhysicalAmplitude, hw]
    simp only [narrowWindowEntryAmplitude, hl, ite_true, Complex.ofReal_one, div_one]
    exact (hval y₀).trans (le_mul_of_one_le_left hL (le_max_left _ _))
  · let f (y : Space) := q y z - q y₀ z
    have hf : ContDiff ℝ 12 f := (hq.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
    have hfK : tsupport f ⊆ K := closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (sub_eq_zero.mpr (he y hn z))) hK.isClosed
    have hjet (n : ℕ) (hn : n ≤ 12) (y : Space) :
        ‖iteratedFDeriv ℝ n f y‖ ≤ 2 * L := by
      by_cases hz : n = 0
      · subst n
        rw [norm_iteratedFDeriv_zero]
        exact (norm_sub_le _ _).trans ((add_le_add (hval y) (hval y₀)).trans_eq (two_mul L).symm)
      · let J := ContinuousLinearMap.inl ℝ Space Space
        have hJ₁ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x ↦ by simp [J]
        let F (p : Space × Space) := q (p + (0, z)).1 (p + (0, z)).2
        have hF : ContDiff ℝ 12 F := hq.comp (contDiff_id.add contDiff_const)
        have hFcomp : (fun y ↦ q y z) = F ∘ J := by funext y; simp [F, J]
        have hc : ContDiff ℝ 12 (fun y ↦ q y z) := by
          rw [hFcomp]
          exact hF.comp_continuousLinearMap
        have hsub : iteratedFDeriv ℝ n f y = iteratedFDeriv ℝ n (fun y ↦ q y z) y := by
          change iteratedFDeriv ℝ n ((fun y ↦ q y z) - fun _ ↦ q y₀ z) y = _
          rw [iteratedFDeriv_sub_apply (hc.contDiffAt.of_le (by exact_mod_cast hn))
            contDiffAt_const, iteratedFDeriv_const_of_ne hz, Pi.zero_apply, sub_zero]
        rw [hsub, hFcomp]
        have hcon := norm_iteratedFDeriv_comp_contraction J hJ₁ hF (by exact_mod_cast hn) y
        have hFderiv : iteratedFDeriv ℝ n F (J y) =
            iteratedFDeriv ℝ n (Function.uncurry q) (y, z) := by
          change iteratedFDeriv ℝ n (fun p ↦ Function.uncurry q (p + (0, z))) (J y) = _
          rw [iteratedFDeriv_comp_add_right]
          simp [J]
        rw [hFderiv] at hcon
        exact (hcon.trans (hJ n hn _)).trans (by linarith)
    have hdec := hfourier (by positivity : 0 ≤ 2 * L) hf hfK hjet l
    simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_false,
      windowSpatialFourier, norm_div, Complex.norm_real, Real.norm_of_nonneg (logBandShiftWeight_pos l).le]
    apply (div_le_iff₀ (logBandShiftWeight_pos l)).2
    refine hdec.trans (mul_le_mul_of_nonneg_right ?_ (logBandShiftWeight_pos l).le)
    rw [show D * (2 * L) = (2 * D) * L by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL

/-- Reweighting the full drift amplitude acts separately on its three
Cartesian coefficients. The covector in every term is the physical
angular midpoint (2\pi H x). -/
theorem logBand_physical_drift_amplitude_eq_sum
    {K : Set Space} (hK : IsCompact K) {B : Fin 3 → Space → ℝ} {y₀ : Space}
    (hB : ∀ j, Continuous (B j)) (he : ∀ j y, y ∉ K → B j y = B j y₀)
    (H : ℝ) (l x : Space) :
    logBandPhysicalAmplitude (fun y z ↦ Complex.I * logBandDriftHamiltonian B y z) y₀ H l x =
      ∑ j, (Complex.I * (((2 * Real.pi * H) • x) j : ℂ)) *
        logBandPhysicalAmplitude (fun y _ ↦ (B j y : ℂ)) y₀ H l x := by
  let z := (2 * Real.pi * H) • x
  let a (j : Fin 3) : ℂ := Complex.I * (z j : ℂ)
  have hsum (y : Space) : Complex.I * logBandDriftHamiltonian B y z = ∑ j, a j * (B j y : ℂ) := by
    simp only [logBandDriftHamiltonian, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; ring
  let b (j : Fin 3) (y _ : Space) := (B j y : ℂ)
  have hbc (j : Fin 3) : Continuous (Function.uncurry (b j)) :=
    (Complex.continuous_ofReal.comp (hB j)).comp continuous_fst
  have heq : narrowWindowEntryAmplitude (fun y z ↦ Complex.I * logBandDriftHamiltonian B y z)
      y₀ H l x = narrowWindowEntryAmplitude (fun y w ↦ ∑ j, a j * b j y w) y₀ H l x := by
    by_cases hl : l = 0
    · simpa only [narrowWindowEntryAmplitude, hl, ite_true] using hsum y₀
    · simp only [narrowWindowEntryAmplitude, hl, ite_false]
      change windowSpatialFourier _ l z = windowSpatialFourier _ l z
      simp only [windowSpatialFourier, hsum, b]
  rw [logBandPhysicalAmplitude, heq,
    narrowWindowEntryAmplitude_finset_linear hK (s := Finset.univ)
      (fun j _ ↦ hbc j) (fun j _ y hy _ ↦ congrArg Complex.ofReal (he j y hy)) a H l x,
    Finset.sum_div]
  simp only [b, ← mul_div_assoc, logBandPhysicalAmplitude, a, z]

/-- The full order-one drift has a uniform amplitude estimate after
putting the shift weight in the Fourier measure. -/
theorem exists_logBand_physical_drift_amplitude_bound
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {B : Fin 3 → Space → ℝ} {y₀ : Space} {H : ℝ},
      (∀ j, ContDiff ℝ 12 (fun y : Space ↦ (B j y : ℂ))) →
      (∀ j n, n ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ n (fun y : Space ↦ (B j y : ℂ)) y‖ ≤ D) →
      (∀ j y, y ∉ K → B j y = B j y₀) →
      let p := logBandPhysicalAmplitude (fun y z ↦ Complex.I * logBandDriftHamiltonian B y z) y₀ H
      Measurable (Function.uncurry p) ∧ ∀ l x, ‖p l x‖ ≤ C * ‖(2 * Real.pi * H) • x‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_logBand_physical_amplitude_bound hK
  refine ⟨3 * (C * D), by positivity, ?_⟩
  intro B y₀ H hB hjet he p
  have hb (j : Fin 3) : Continuous (B j) := by
    have h := Complex.continuous_re.comp (hB j).continuous
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  let b (j : Fin 3) := logBandPhysicalAmplitude (fun y _ ↦ (B j y : ℂ)) y₀ H
  have h (j : Fin 3) : Measurable (Function.uncurry (b j)) ∧ ∀ l x, ‖b j l x‖ ≤ C * D := by
    let J := ContinuousLinearMap.fst ℝ Space Space
    have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x ↦ by
      change ‖x.1‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_fst_le x
    exact hbound hD ((hB j).comp contDiff_fst)
      (fun n hn t ↦ (norm_iteratedFDeriv_comp_contraction J hJ (hB j)
        (by exact_mod_cast hn) t).trans (hjet j n hn t.1))
      (fun y hy _ ↦ congrArg Complex.ofReal (he j y hy))
  have heq (l x : Space) : p l x =
      ∑ j, (Complex.I * (((2 * Real.pi * H) • x) j : ℂ)) * b j l x :=
    logBand_physical_drift_amplitude_eq_sum hK hb he H l x
  refine ⟨?_, ?_⟩
  · have hmeas (j : Fin 3) : Measurable (fun t : Space × Space ↦
        Complex.I * (((2 * Real.pi * H) • t.2) j : ℂ)) := by
      let J : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
      change Measurable (fun t : Space × Space ↦ Complex.I * (J ((2 * Real.pi * H) • t.2) : ℂ))
      have hscale : Measurable (fun t : Space × Space ↦ (2 * Real.pi * H) • t.2) := by fun_prop
      exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (J.continuous.measurable.comp hscale))
    have he' : Function.uncurry p =
        fun t : Space × Space ↦ ∑ j, (Complex.I * (((2 * Real.pi * H) • t.2) j : ℂ)) * b j t.1 t.2 :=
      funext fun t ↦ heq t.1 t.2
    rw [he']
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hmeas j).mul (h j).1
  · intro l x
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    have hbnd (j : Fin 3) :
        ‖Complex.I * (↑(((2 * Real.pi * H) • x) j) : ℂ) * b j l x‖ ≤
          ‖(2 * Real.pi * H) • x‖ * (C * D) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact mul_le_mul (PiLp.norm_apply_le _ _) ((h j).2 l x) (norm_nonneg _) (norm_nonneg _)
    exact (Finset.sum_le_sum fun j _ ↦ hbnd j).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring)

/-- The actual physical Weyl test and the full order-one drift on its
weighted Fourier domain have a divided commutator with the scaled
Hamilton principal term. The weighted bound controls the whole tested
commutator after the gap pairing cancels the inverse scale. -/
theorem exists_logBand_actual_midpoint_divided_drift
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {a c R L M D : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {H : ℝ} {B : Fin 3 → Space → ℝ} {χ : Space → ℝ}
      {q : Space → Space → Mat} {U : Set Space},
      0 < H → H ≤ 1 → 2 * Real.pi * H ≤ 1 →
      let g := logBandRetainedDrift B χ
      Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian B)) →
      (∀ j, ContDiff ℝ 12 (fun y : Space ↦ (B j y : ℂ))) →
      (∀ j n, n ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ n (fun y : Space ↦ (B j y : ℂ)) y‖ ≤ D) →
      (∀ j y, y ∉ K → B j y = B j y₀) →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ y z, q y z ≠ 0 → z ∈ U) →
      (∀ z ∈ U, ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)) →
      (∀ z ∈ U, ∀ w, χ w ≠ 1 → c ≤ ‖z - w‖) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ (t : Space × Space) i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤
          L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ (t : Space × Space) i j,
        ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ g s.1 s.2 i j) t‖ ≤
          M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) →
      (∀ y z, (q y z).IsHermitian) →
      ∃ (W T P : Op) (G : logBandFourierDomain → PairL²),
        RepresentsNarrowWindowWeyl y₀ H q W ∧
        (∀ (u : logBandFourierDomain) i, (𝓕 ((G u) i) : L²) =ᵐ[volume] fun x ↦
          weylFourierOp ((volume : Measure Space) + Measure.dirac 0)
            (narrowWindowEntryAmplitude (fun y z ↦ Complex.I * logBandDriftHamiltonian B y z) y₀ H)
            (𝓕 ((u : PairL²) i) : L²) x) ∧
        (∀ u : logBandFourierDomain, T u = W (H⁻¹ • G u)) ∧
        RepresentsNarrowWindowWeyl y₀ H (logBandDriftHamilton B q) P ∧
        ‖-(T.adjoint + T) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖H • (T.adjoint + T)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨Q₁, hQ₁, hqamp⟩ := exists_logBand_physical_amplitude_bound hK
  obtain ⟨A₀, hA₀, hamp⟩ := exists_logBand_physical_drift_amplitude_bound hK hD
  obtain ⟨C, hC, hmain⟩ := exists_logBand_physical_domain_divided_drift hK ha hc
    (show 0 < 2 * Real.pi from by positivity) hR hL hM (mul_nonneg hQ₁ hL) hA₀
    integrable_logBandShiftMeasure_sixth_moment integrable_logBandShiftMeasure_sixth_moment
  refine ⟨C, hC, ?_⟩
  intro H B χ q U hH hH₁ hσ₁ g hHam hB hBjet hBe hχm hχ hqs hU hsep hq hg hqjet hgjet hqe hHerm
  let σ := 2 * Real.pi * H
  let f (y z : Space) : ℂ := Complex.I * logBandDriftHamiltonian B y z
  have hge (y : Space) (hy : y ∉ K) (z : Space) : g y z = g y₀ z := by
    simp only [g, logBandRetainedDrift, logBandDriftHamiltonian, hBe _ y hy]
  let p := logBandPhysicalAmplitude f y₀ H
  let q₀ (i j : Fin 2) := logBandPhysicalAmplitude (fun y z ↦ q y z i j) y₀ H
  let p₀ (i j : Fin 2) (l x : Space) := if i = j then p l x else 0
  have hp (i j : Fin 2) : Measurable (Function.uncurry (p₀ i j)) ∧
      ∀ l x, ‖p₀ i j l x‖ ≤ A₀ * (1 + ‖σ • x‖) := by
    obtain ⟨hm, hb⟩ := hamp (H := H) hB hBjet hBe
    by_cases hij : i = j
    · simp only [p₀, hij, ite_true]
      exact ⟨hm, fun l x ↦ (hb l x).trans (mul_le_mul_of_nonneg_left (by linarith) hA₀)⟩
    · simp only [p₀, hij, ite_false]
      exact ⟨measurable_const, fun _ _ ↦ by simp only [norm_zero]; positivity⟩
  have hq₀ (i j : Fin 2) : Measurable (Function.uncurry (q₀ i j)) ∧
      ∀ l x, ‖q₀ i j l x‖ ≤ (Q₁ * L) * H ^ (-(1 / 100 : ℝ)) := by
    simpa only [mul_assoc] using hqamp (H := H) (q := fun y z ↦ q y z i j) (mul_nonneg hL (Real.rpow_nonneg hH.le _))
      (hq i j) (fun n hn t ↦ hqjet n hn t i j)
      (fun y hy z ↦ congrArg (fun M : Mat ↦ M i j) (hqe y hy z))
  have hq₀s (i j : Fin 2) (l x : Space) (hn : q₀ i j l x ≠ 0) : σ • x ∈ U :=
    logBand_physical_amplitude_support (fun y z hz ↦ hqs y z fun h ↦ by simp [h] at hz)
      y₀ H l x hn
  have hqj : NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q :=
    ⟨fun i j ↦ (hq i j).of_le (by norm_num), fun n hn t i j ↦ hqjet n (by omega) t i j, hqe⟩
  have hgj : NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ))) g :=
    ⟨fun i j ↦ (hg i j).of_le (by norm_num), fun n hn t i j ↦ hgjet n (by omega) t i j, hge⟩
  obtain ⟨W, hW⟩ := exists_narrowWindow_representative hK hH
    (mul_nonneg hL (Real.rpow_nonneg hH.le _)) hqj.contDiff hqj.norm_iteratedFDeriv_le hqe
  obtain ⟨A, hA⟩ := exists_narrowWindow_representative hK hH
    (mul_nonneg hM (Real.rpow_nonneg hH.le _)) hgj.contDiff hgj.norm_iteratedFDeriv_le hge
  have hpc (i j : Fin 2) : logBandPhysicalAmplitude (fun y z ↦ g y z i j) y₀ H =
      fun l x ↦ (χ (σ • x) : ℂ) * p₀ i j l x := by
    funext l x
    by_cases hij : i = j
    · have heq : (fun y z ↦ g y z i j) = fun y z ↦ χ z • f y z := by
        funext y z
        simp only [g, logBandRetainedDrift, Matrix.smul_apply, Matrix.one_apply,
          hij, ite_true, smul_eq_mul, mul_one, f, Complex.real_smul]
        ring
      rw [heq, logBand_physical_amplitude_covector_cutoff]
      simp only [p₀, hij, ite_true, p, σ]
    · have heq : (fun y z ↦ g y z i j) = fun _ _ ↦ 0 := by
        funext y z
        simp [g, logBandRetainedDrift, hij]
      rw [heq]
      by_cases hl : l = 0
      · simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_true,
          p₀, hij, ite_false, zero_div, mul_zero]
      · simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_false,
          windowSpatialFourier, p₀, hij, sub_self, Real.fourier_eq', smul_zero, integral_zero,
          zero_div, mul_zero]
  have hpm (i j : Fin 2) :
      ∀ᵐ l ∂logBandShiftMeasure, ∀ x, ‖p₀ i j l x‖ ≤ (2 * A₀) * japaneseBracket x := by
    refine .of_forall fun l x ↦ ((hp i j).2 l x).trans ?_
    have hx : ‖σ • x‖ ≤ japaneseBracket x := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [σ]; positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans (norm_le_japaneseBracket x)
    rw [mul_comm 2 A₀, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (one_le_japaneseBracket _) hx) hA₀
  have him : Integrable (fun l : Space ↦ (2 * A₀) * (2 * japaneseBracket l)) logBandShiftMeasure := by
    have hj : Integrable (japaneseBracket : Space → ℝ) logBandShiftMeasure :=
      integrable_logBandShiftMeasure_sixth_moment.mono'
        lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (japaneseBracket_pos z).le]
          exact (pow_one (japaneseBracket z)).symm.le.trans
            (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide)))
    simpa only [mul_assoc] using hj.const_mul ((2 * A₀) * 2)
  let v (u : logBandFourierDomain) (i j : Fin 2) : L² := lowWeylFourierGenerator (hp i j).1
    (hpm i j) him ⟨(𝓕 ((u : PairL²) j) : L²), u.property j⟩
  have hv (u : logBandFourierDomain) (i j : Fin 2) :
      v u i j =ᵐ[volume] weylFourierOp logBandShiftMeasure (p₀ i j) (𝓕 ((u : PairL²) j) : L²) :=
    lowWeylFourierGenerator_apply_ae _ _ _ _
  let G (u : logBandFourierDomain) : PairL² := WithLp.toLp 2 fun i ↦ 𝓕⁻ (v u i i)
  let vχ (u : logBandFourierDomain) (i j : Fin 2) : L² := if i = j then 𝓕 ((A u) i) else 0
  have hv₀ (u : logBandFourierDomain) (i j : Fin 2) (hn : i ≠ j) : v u i j = 0 := by
    apply Lp.ext
    filter_upwards [hv u i j, Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure Space))]
      with x h₁ h₂
    simpa [p₀, hn, weylFourierOp, h₂] using h₁
  have hG (u : logBandFourierDomain) (i : Fin 2) :
      (𝓕 ((G u) i) : L²) = v u i 0 + v u i 1 := by
    change 𝓕 (𝓕⁻ (v u i i)) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    fin_cases i
    · rw [hv₀ u 0 1 (by decide), add_zero]
      rfl
    · rw [hv₀ u 1 0 (by decide), zero_add]
      rfl
  have hArow (u : logBandFourierDomain) (i : Fin 2) :
      (𝓕 ((A u) i) : L²) = vχ u i 0 + vχ u i 1 := by
    fin_cases i <;> simp [vχ]
  have hvχ (u : logBandFourierDomain) (i j : Fin 2) :
      vχ u i j =ᵐ[volume] weylFourierOp logBandShiftMeasure
        (fun l x ↦ (χ (σ • x) : ℂ) * p₀ i j l x) (𝓕 ((u : PairL²) j) : L²) := by
    by_cases hij : i = j
    · subst j
      have he := logBand_physical_fourier_row hK hH hgj hA (u : PairL²) i
      filter_upwards [he] with x hx
      simp only [vχ, ite_true]
      rw [hx]
      simp_rw [hpc]
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [p₀, Ne.symm hj, weylFourierOp]
      · simp
    · change (if i = j then (𝓕 ((A u) i) : L²) else 0) =ᵐ[volume] _
      rw [ite_eq_right hij]
      exact (Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure Space))).trans
        (.of_forall fun x ↦ by simp [p₀, hij, weylFourierOp])
  obtain ⟨T, P, hT, hP, hn, hw⟩ := hmain hy₀ hH hH₁ hσ₁ hHam hqs hsep
    hq hg hqjet hgjet hqe hge hHerm hW hA (fun i j ↦ (hq₀ i j).1) (fun i j ↦ (hp i j).1)
    hχm hχ (fun i j ↦ (hq₀ i j).2) (fun i j ↦ (hp i j).2) hq₀s hU
    (logBand_physical_fourier_row hK hH hqj hW) hG hArow hv hvχ
  refine ⟨W, T, P, G, hW, ?_, hT, hP, hn, hw⟩
  intro u i
  rw [hG]
  have he : v u i 0 + v u i 1 = v u i i := by
    fin_cases i
    · rw [hv₀ u 0 1 (by decide), add_zero]
      rfl
    · rw [hv₀ u 1 0 (by decide), zero_add]
      rfl
  rw [he]
  have h' : v u i i =ᵐ[volume] weylFourierOp logBandShiftMeasure p (𝓕 ((u : PairL²) i) : L²) := by
    simpa only [p₀, ite_true] using hv u i i
  exact h'.trans (.of_forall fun x ↦ congrFun
    (logBand_weylFourierOp_shiftMeasure (narrowWindowEntryAmplitude f y₀ H) (𝓕 ((u : PairL²) i) : L²)) x)

open scoped Matrix.Norms.Elementwise

/-- The actual simultaneous gap form has the joint twelve-jet budget
needed for the ordered drift products and their separated tails. -/
theorem exists_logBand_physical_gap_form_jet_le
    {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ H i j, ContDiff ℝ 30 (fun y ↦ b H y i j))
    (hbB : ∀ H i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b H z i j) y‖ ≤ B)
    (hell : ∀ H y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b H y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {J : ℕ} (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 30 χ) (hχsupp : ∀ u, 3 ≤ |u| → χ u = 0)
    (hψ : ∀ u, |ψ u| ≤ 1) {A C₀ : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀)
    (m : ℕ) (hn₀ : ∀ j, 0 ≤ n j)
    (hχ₂ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i (fun v ↦ χ v ^ 2) u‖ ≤ A)
    (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ θ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ 30 (fun v ↦ S j v θ) u ∧
      ∀ i ≤ 30, ‖iteratedDeriv i (fun v ↦ S j v θ) u‖ ≤ C₀ * (1 + n j) ^ m) :
    ∃ L > (0 : ℝ), ∀ H θ, 0 < H → H ≤ 1 →
      let s := narrowWindowMetricSymbol (b H) H (fun k ↦ narrowGapS hn ha J w χ ψ S H k θ)
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) ∧
      ∀ r ≤ 12, ∀ (p : Space × Space) i j,
        ‖iteratedFDeriv ℝ r (fun t : Space × Space ↦ s t.1 t.2 i j) p‖ ≤
          L * H ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨D, hD, hmetric⟩ := narrowGapFrequency_active_jet_le hB hκ hb hbB hell hn ha hw₁ hhigh
  let k (H : ℝ) (p : Space × (Fin 3 → ℝ)) := narrowGapFrequency (b H) H p.1 p.2
  have hk (H : ℝ) (hH : 0 < H) (_ : H ≤ 1) : ContDiff ℝ 30 (k H) :=
    contDiff_narrowGapFrequency hH (hb H)
      (fun y z ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell H y z))
  have hfreq H (hH : 0 < H) (hH₁ : H ≤ 1) :
      ∀ j ∈ scaledNarrowWindowActive n hn ha J H, ∀ x : Space × (Fin 3 → ℝ),
      |k H x - n j| ≤ 3 * w j → ∀ i, 1 ≤ i → i ≤ 30 →
        ‖iteratedFDeriv ℝ i (k H) x‖ ≤ (D * (1 + Real.log (1 / H) / a) ^ 1) ^ i := by
    simpa only [pow_one] using hmetric H H hH hH₁
  obtain ⟨L, hL, hjet⟩ := narrowGapS_jet_le (k := k) hn ha hc hw hw₁ hdisj
    (hχ.pow 2) hχsupp hψ hA hC₀ hD m 1 hχ₂ hk hfreq S hS hn₀
  refine ⟨L, hL, ?_⟩
  intro H θ hH hH₁ s
  let f (p : Space × (Fin 3 → ℝ)) := narrowGapS hn ha J w χ ψ S H (k H p) θ
  have hf : ContDiff ℝ 30 f := contDiff_narrowGapS_slice hn ha J
    (fun j ↦ (mul_pos hc (Real.exp_pos _)).trans_le (hw j)) hχ hχsupp (hk H hH hH₁)
    (fun j u hu ↦ (hS θ j u hu).1)
  have hfc : ContDiff ℝ 30 (f ∘ logBandCoordinates) := hf.comp_continuousLinearMap
  refine ⟨fun i j ↦ ?_, fun r hr p i j ↦ ?_⟩
  · change ContDiff ℝ 12 (complexEntry i j ∘ (f ∘ logBandCoordinates))
    exact ((complexEntry i j).contDiff.comp hfc).of_le (by norm_num)
  · have hr' : (r : ℕ∞ω) ≤ 30 := by exact_mod_cast (show r ≤ 30 by omega)
    change ‖iteratedFDeriv ℝ r (complexEntry i j ∘ (f ∘ logBandCoordinates)) p‖ ≤ _
    exact ((complexEntry i j).norm_iteratedFDeriv_comp_left hfc.contDiffAt hr').trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_complexEntry_le_one i j)).trans
        ((norm_iteratedFDeriv_comp_contraction logBandCoordinates norm_logBandCoordinates_le_one
          hf hr' p).trans (hjet θ H hH hH₁ _ r (by omega))))

/-- One wider plateau works for both the actual interband test and the
simultaneous gap form. The inputs are their physical jet bounds and
exterior values. The conclusion uses the uncut drift Fourier action and
has constants uniform in the scale and fast angle. -/
theorem exists_logBand_actual_test_drift_bounds
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ H y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b H y i j * z i * z j)
    {B : ℝ → Fin 3 → Space → ℝ} {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hB : ∀ H j, ContDiff ℝ 12 (B H j))
    (hBjet : ∀ H j r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (B H j) y‖ ≤ D)
    (hBe : ∀ H j y, y ∉ K → B H j y = B H j y₀)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    (J : ℕ) (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ χ ψ : ℝ → ℝ} (hF : ∀ u ≥ 1, F u = 1) (hχ : ∀ u, 3 ≤ |u| → χ u = 0)
    (Q : ℝ → Space × Space → ℝ) (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    let qJ (H : ℝ) (y z : Space) := logBandSymbol hn ha J F φ w H
      (narrowGapFrequency (b H) H y (WithLp.ofLp z)) y z (Q H) • hillCurrentMatrix
    let s (H θ : ℝ) := narrowWindowMetricSymbol (b H) H (fun k ↦ narrowGapS hn ha J w χ ψ S H k θ)
    (∀ H θ, 0 < H → H ≤ 1 → ∀ q ∈ ({qJ H, s H θ} : Set (Space → Space → Mat)),
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) ∧
      (∀ y z, (q y z).IsHermitian) ∧
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j)) ∧
      (∀ r ≤ 12, ∀ (p : Space × Space) i j,
        ‖iteratedFDeriv ℝ r (fun t : Space × Space ↦ q t.1 t.2 i j) p‖ ≤
          L * H ^ (-(1 / 100 : ℝ)))) →
    ∃ C ≥ (0 : ℝ), ∀ H θ, 0 < H → H ≤ 1 → 2 * Real.pi * H ≤ 1 →
      ∀ q ∈ ({qJ H, s H θ} : Set (Space → Space → Mat)),
      ∃ (W T P : Op) (G : logBandFourierDomain → PairL²),
        RepresentsNarrowWindowWeyl y₀ H q W ∧
        (∀ (u : logBandFourierDomain) i, (𝓕 ((G u) i) : L²) =ᵐ[volume] fun x ↦
          weylFourierOp ((volume : Measure Space) + Measure.dirac 0)
            (narrowWindowEntryAmplitude
              (fun y z ↦ Complex.I * logBandDriftHamiltonian (B H) y z) y₀ H)
            (𝓕 ((u : PairL²) i) : L²) x) ∧
        (∀ u : logBandFourierDomain, T u = W (H⁻¹ • G u)) ∧
        RepresentsNarrowWindowWeyl y₀ H (logBandDriftHamilton (B H) q) P ∧
        ‖-(T.adjoint + T) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖H • (T.adjoint + T)‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  intro qJ s htests
  let R := Real.sqrt (3 / κ) * (2 * narrowWindowB + 3)
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (by norm_num [narrowWindowB])
  obtain ⟨f, hf⟩ := exists_logBand_wider_plateau hR
  obtain ⟨M, hM, hgj⟩ := exists_logBand_retained_drift_jet_le hD ha hB hBjet f
  obtain ⟨C, hC, hmain⟩ := exists_logBand_actual_midpoint_divided_drift hK hy₀ ha
    zero_lt_one hR hL hM hD
  refine ⟨C, hC, ?_⟩
  intro H θ hH hH₁ hσ q hq
  let W₀ := 1 + Real.log (1 / H) / a
  let η (z : Space) := f (W₀⁻¹ • z)
  let U : Set Space := {z | ‖z‖ ≤ R * W₀}
  have hW₀ : 1 ≤ W₀ := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le)
  obtain ⟨hη, _, _, hsep⟩ := hf hW₀
  have hηm : Measurable η := by
    have hscale : Measurable (fun z : Space ↦ W₀⁻¹ • z) := by fun_prop
    exact f.continuous.measurable.comp hscale
  obtain ⟨hqe, hHerm, hqc, hqjet⟩ := htests H θ hH hH₁ q hq
  obtain ⟨hgc, hgjet⟩ := hgj H H hH hH₁
  have hqs (y z : Space) (hz : q y z ≠ 0) : z ∈ U := by
    have hrad := logBand_test_and_form_covector_radius hκ (hell H) hn ha J hH hH₁
      hw hw₁ hgap (φ := φ) (ψ := ψ) hF hχ (Q H) S θ y z
    rcases Set.mem_insert_iff.mp hq with hq | hq
    · exact hrad.1 fun hzero ↦ hz (by
        rw [hq]
        change logBandSymbol hn ha J F φ w H (narrowGapFrequency (b H) H y (WithLp.ofLp z))
          y z (Q H) • hillCurrentMatrix = 0
        rw [hzero, zero_smul])
    · have hq : q = s H θ := Set.mem_singleton_iff.mp hq
      exact hrad.2 fun hzero ↦ hz (by
        rw [hq]
        change (narrowGapS hn ha J w χ ψ S H
          (narrowGapFrequency (b H) H y (WithLp.ofLp z)) θ).map Complex.ofReal = 0
        rw [hzero]
        ext i j
        simp)
  have hcoord (j : Fin 3) : Differentiable ℝ (fun z : Space ↦ z j) := by
    let P : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    exact P.differentiable
  have hHam : Differentiable ℝ (Function.uncurry (logBandDriftHamiltonian (B H))) := by
    change Differentiable ℝ (Complex.ofRealCLM ∘ fun p : Space × Space ↦ ∑ i, B H i p.1 * p.2 i)
    exact Complex.ofRealCLM.differentiable.comp (Differentiable.fun_sum fun i _ ↦
      (((hB H i).differentiable (by norm_num)).comp differentiable_fst).mul
        ((hcoord i).comp differentiable_snd))
  have hBc (i : Fin 3) : ContDiff ℝ 12 (fun y : Space ↦ (B H i y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB H i)
  have hBcj (i : Fin 3) (r : ℕ) (hr : r ≤ 12) (y : Space) :
      ‖iteratedFDeriv ℝ r (fun y : Space ↦ (B H i y : ℂ)) y‖ ≤ D := by
    change ‖iteratedFDeriv ℝ r (Complex.ofRealCLM ∘ B H i) y‖ ≤ D
    have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x ↦ by
        simpa only [Complex.ofRealCLM_apply, Complex.norm_real, one_mul] using (le_refl ‖x‖)
    exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hB H i).contDiffAt
      (by exact_mod_cast hr)).trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
        (hBjet H i r hr y))
  exact hmain (χ := η) hH hH₁ hσ hHam hBc hBcj (hBe H) hηm hη hqs
    (fun _ hz ↦ hz) hsep hqc hgc hqjet hgjet hqe hHerm

/-- On a compact drift slice the actual physical amplitude agrees with
the graph drift amplitude after converting the shift to angular units.
The covector also carries the physical scale (H). -/
theorem logBand_physical_drift_eq_graph_amplitude
    {K : Set Space} (hK : IsCompact K) {B : Fin 3 → ℝ × Space → ℝ} (t : ℝ)
    {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hB : ∀ j, Continuous (fun y : Space ↦ B j (t, y)))
    (he : ∀ j y, y ∉ K → B j (t, y) = 0)
    (H : ℝ) {l : Space} (hl : l ≠ 0) (x : Space) :
    narrowWindowEntryAmplitude
        (fun y z ↦ Complex.I * logBandDriftHamiltonian (fun i y ↦ B i (t, y)) y z) y₀ H l x =
      adjointGraphDriftAmplitude B t (adjointAngularFrequency l) ((2 * Real.pi * H) • x) := by
  have h := logBand_physical_drift_amplitude_eq_sum hK hB
    (fun j y hy ↦ (he j y hy).trans (he j y₀ hy₀).symm) H l x
  have hw : (logBandShiftWeight l : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (logBandShiftWeight_pos l).ne'
  apply (div_left_inj₀ hw).mp
  refine h.trans ?_
  simp only [logBandPhysicalAmplitude, narrowWindowEntryAmplitude, hl, ite_false,
    windowSpatialFourier, he _ _ hy₀, Complex.ofReal_zero, sub_zero,
    adjointGraphDriftAmplitude, adjointAngularFrequency.symm_apply_apply, Finset.sum_div,
    mul_div_assoc]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end NLW
