module

public import NLW.Scalar.NarrowPhysicalPair
public import NLW.Scalar.NarrowWindowComposition

import Mathlib.Tactic.Positivity

/-! # Actual Weyl operators for the spatial narrow-window energy estimate -/

public section

namespace NLW

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder ComplexConjugate ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

local notation "MatR" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Symbol" => Space → Space → MatC
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

/-- Entrywise jets for a Weyl symbol whose spatial perturbation is supported in a fixed set. -/
structure NarrowWindowSymbolJets (K : Set Space) (y₀ : Space) (J : ℝ) (q : Symbol) : Prop where
  contDiff : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j)
  norm_iteratedFDeriv_le : ∀ n ≤ 10, ∀ t i j,
    ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ J
  eq_exterior : ∀ y ∉ K, ∀ z, q y z = q y₀ z

/-- The operator represents the actual Fourier-defined narrow-window Weyl pairing. -/
@[expose] def RepresentsNarrowWindowWeyl (y₀ : Space) (H : ℝ) (q : Symbol) (W : Op) : Prop :=
  ∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v

namespace NarrowWindowSymbolJets

private theorem norm_action_le {K : Set Space} {y₀ : Space} {J : ℝ} {q : Symbol}
    (hq : NarrowWindowSymbolJets K y₀ J q) (hJ : 0 ≤ J) (y z : Space) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ 2 * J := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm (q y z)).trans ?_
  have hb : ‖q y z‖ ≤ J := (Matrix.norm_le_iff hJ).2 fun i j ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hq.norm_iteratedFDeriv_le 0 (by omega) (y, z) i j
  have hs : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 := by
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num, ← pow_two, Real.sqrt_sq zero_le_two]
  rw [hs]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

private theorem sub_smul {K : Set Space} {y₀ : Space} {J L : ℝ} {q p : Symbol}
    (hq : NarrowWindowSymbolJets K y₀ J q) (hp : NarrowWindowSymbolJets K y₀ L p) (c : ℂ) :
    NarrowWindowSymbolJets K y₀ (J + ‖c‖ * L) (fun y z ↦ q y z - c • p y z) := by
  refine ⟨fun i j ↦ (hq.contDiff i j).sub ((hp.contDiff i j).const_smul c), ?_,
    fun y hy z ↦ by rw [hq.eq_exterior y hy, hp.eq_exterior y hy]⟩
  intro n hn t i j
  have hn' : (n : ℕ∞ω) ≤ 10 := by exact_mod_cast hn
  have hq' := (hq.contDiff i j).contDiffAt (x := t) |>.of_le hn'
  have hp' := (hp.contDiff i j).contDiffAt (x := t) |>.of_le hn'
  change ‖iteratedFDeriv ℝ n ((fun s : Space × Space ↦ q s.1 s.2 i j) -
    (fun s : Space × Space ↦ c • p s.1 s.2 i j)) t‖ ≤ _
  rw [iteratedFDeriv_sub_apply hq' (hp'.const_smul c), iteratedFDeriv_const_smul_apply' hp']
  exact (norm_sub_le _ _).trans (by
    rw [norm_smul]
    exact add_le_add (hq.norm_iteratedFDeriv_le n hn t i j)
      (mul_le_mul_of_nonneg_left (hp.norm_iteratedFDeriv_le n hn t i j) (norm_nonneg c)))

private theorem add {K : Set Space} {y₀ : Space} {J L : ℝ} {q p : Symbol}
    (hq : NarrowWindowSymbolJets K y₀ J q) (hp : NarrowWindowSymbolJets K y₀ L p) :
    NarrowWindowSymbolJets K y₀ (J + L) (q + p) := by
  change NarrowWindowSymbolJets K y₀ (J + L) (fun y z ↦ q y z + p y z)
  simpa only [norm_neg, norm_one, one_mul, neg_smul, one_smul, sub_neg_eq_add, Pi.add_apply]
    using hq.sub_smul hp (-1)

private theorem conjTranspose {K : Set Space} {y₀ : Space} {J : ℝ} {q : Symbol}
    (hq : NarrowWindowSymbolJets K y₀ J q) :
    NarrowWindowSymbolJets K y₀ J (fun y z ↦ (q y z)ᴴ) := by
  refine ⟨?_, ?_, fun y hy z ↦ by rw [hq.eq_exterior y hy]⟩
  · intro i j
    exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp (hq.contDiff j i)
  · intro n hn t i j
    change ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ (fun s : Space × Space ↦ q s.1 s.2 j i)) t‖ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left _ t n]
    exact hq.norm_iteratedFDeriv_le n hn t j i

/-- The jet bound gives a bounded representative and the sharp lower bound for positive symbols. -/
theorem exists_weyl {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {q : Symbol} {y₀ : Space} {H : ℝ}, 0 < H →
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      ∃ W : Op, RepresentsNarrowWindowWeyl y₀ H q W ∧
        ‖W‖ ≤ 2 * (L * H ^ (-(1 / 100 : ℝ))) + C * H ^ (1 - 1 / 100 : ℝ) ∧
        ((∀ y z, (q y z).PosSemidef) → ∀ u,
          -(C * H ^ (1 - 1 / 100 : ℝ)) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re) := by
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK hL
  exact ⟨C, hC, fun hH hq ↦ hW hH hq.contDiff hq.norm_iteratedFDeriv_le hq.eq_exterior
    (hq.norm_action_le (mul_nonneg hL (Real.rpow_nonneg hH.le _)))⟩

private theorem exists_representative {K : Set Space} (hK : IsCompact K)
    {q : Symbol} {y₀ : Space} {H J : ℝ} (hH : 0 < H) (hJ : 0 ≤ J)
    (hq : NarrowWindowSymbolJets K y₀ J q) :
    ∃ W : Op, RepresentsNarrowWindowWeyl y₀ H q W := by
  obtain ⟨_, _, hW⟩ := exists_weyl hK (mul_nonneg hJ (Real.rpow_nonneg hH.le (1 / 100 : ℝ)))
  have he : J * H ^ (1 / 100 : ℝ) * H ^ (-(1 / 100 : ℝ)) = J := by
    rw [mul_assoc, ← Real.rpow_add hH, add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨W, hW, _, _⟩ := hW hH (he.symm ▸ hq)
  exact ⟨W, hW⟩

end NarrowWindowSymbolJets

namespace RepresentsNarrowWindowWeyl

/-- The actual Weyl pairing determines its bounded representative uniquely. -/
theorem unique {y₀ : Space} {H : ℝ} {q : Symbol} {A B : Op}
    (hA : RepresentsNarrowWindowWeyl y₀ H q A) (hB : RepresentsNarrowWindowWeyl y₀ H q B) :
    A = B := by
  ext u : 1
  exact ext_inner_left ℂ fun v ↦ (hA u v).trans (hB u v).symm

private theorem sub_smul {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H J L : ℝ} {q p : Symbol} {A B : Op}
    (hq : NarrowWindowSymbolJets K y₀ J q) (hp : NarrowWindowSymbolJets K y₀ L p)
    (hA : RepresentsNarrowWindowWeyl y₀ H q A) (hB : RepresentsNarrowWindowWeyl y₀ H p B) (c : ℂ) :
    RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ q y z - c • p y z) (A - c • B) := by
  intro u v
  rw [narrowWindowWeylPairing_sub_smul hK hq.contDiff hp.contDiff hq.norm_iteratedFDeriv_le
    hp.norm_iteratedFDeriv_le hq.eq_exterior hp.eq_exterior]
  change ⟪v, A u - c • B u⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, hA u v, hB u v]

private theorem add {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H J L : ℝ} {q p : Symbol} {A B : Op}
    (hq : NarrowWindowSymbolJets K y₀ J q) (hp : NarrowWindowSymbolJets K y₀ L p)
    (hA : RepresentsNarrowWindowWeyl y₀ H q A) (hB : RepresentsNarrowWindowWeyl y₀ H p B) :
    RepresentsNarrowWindowWeyl y₀ H (q + p) (A + B) := by
  change RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ q y z + p y z) (A + B)
  have he : A - (-1 : ℂ) • B = A + B := by
    ext u : 1
    change A u - (-1 : ℂ) • B u = A u + B u
    rw [neg_smul, one_smul, sub_neg_eq_add]
  rw [← he]
  simpa only [neg_smul, one_smul, sub_neg_eq_add] using hA.sub_smul hK hq hp hB (-1 : ℂ)

end RepresentsNarrowWindowWeyl

private theorem NarrowWindowSymbolJets.mul {K : Set Space} {y₀ : Space} {J L : ℝ}
    {q p : Symbol} (hq : NarrowWindowSymbolJets K y₀ J q)
    (hp : NarrowWindowSymbolJets K y₀ L p) (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    NarrowWindowSymbolJets K y₀ (2 * ((2 : ℝ)^10 * J * L)) (q * p) := by
  have hdiff (i j k : Fin 2) : ContDiff ℝ 10
      (fun t : Space × Space ↦ q t.1 t.2 i k * p t.1 t.2 k j) :=
    (hq.contDiff i k).mul (hp.contDiff k j)
  refine ⟨fun i j ↦ by
    simpa only [Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      (hdiff i j 0).add (hdiff i j 1), ?_, fun y hy z ↦ by
    simp only [Pi.mul_apply, hq.eq_exterior y hy, hp.eq_exterior y hy]⟩
  intro n hn t i j
  have hn' : (n : ℕ∞ω) ≤ 10 := by exact_mod_cast hn
  have hb (k : Fin 2) :
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ q x.1 x.2 i k * p x.1 x.2 k j) t‖ ≤
        (2 : ℝ)^10 * J * L := by
    refine (norm_iteratedFDeriv_mul_le (hq.contDiff i k) (hp.contDiff k j) t hn').trans ?_
    calc
      _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * J * L := by
        apply Finset.sum_le_sum
        intro l hl
        have hln : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        gcongr
        · exact hq.norm_iteratedFDeriv_le _ (hln.trans hn) _ _ _
        · exact hp.norm_iteratedFDeriv_le _ (by omega) _ _ _
      _ = (2 : ℝ)^n * J * L := by
        simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn) hJ) hL
  simp only [Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  change ‖iteratedFDeriv ℝ n ((fun x : Space × Space ↦ q x.1 x.2 i 0 * p x.1 x.2 0 j) +
    (fun x : Space × Space ↦ q x.1 x.2 i 1 * p x.1 x.2 1 j)) t‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hdiff i j 0).contDiffAt.of_le hn')
    ((hdiff i j 1).contDiffAt.of_le hn')]
  exact (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (hb 0) (hb 1))

private theorem NarrowWindowSymbolJets.zero (K : Set Space) (y₀ : Space) :
    NarrowWindowSymbolJets K y₀ 0 (0 : Symbol) :=
  ⟨fun _ _ ↦ contDiff_const, fun n _ t _ _ ↦ by
    change ‖iteratedFDeriv ℝ n (fun _ : Space × Space ↦ (0 : ℂ)) t‖ ≤ 0
    simp, fun _ _ _ ↦ rfl⟩

private theorem RepresentsNarrowWindowWeyl.zero {K : Set Space} (hK : IsCompact K)
    (y₀ : Space) {H : ℝ} (hH : 0 < H) :
    RepresentsNarrowWindowWeyl y₀ H (0 : Symbol) 0 := by
  have hq := NarrowWindowSymbolJets.zero K y₀
  obtain ⟨W, hW⟩ := hq.exists_representative hK hH le_rfl
  change RepresentsNarrowWindowWeyl y₀ H (fun _ _ ↦ 0) 0
  simpa only [one_smul, sub_self, Pi.zero_apply] using hW.sub_smul hK hq hq hW 1

/-- Taking the adjoint quantizes the pointwise conjugate transpose. -/
theorem RepresentsNarrowWindowWeyl.adjoint {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H J : ℝ} {a : Symbol} {A : Op} (hH : 0 < H) (hJ : 0 ≤ J)
    (ha : NarrowWindowSymbolJets K y₀ J a) (hA : RepresentsNarrowWindowWeyl y₀ H a A) :
    RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (a y z)ᴴ) A.adjoint := by
  obtain ⟨D, hD⟩ := ha.conjTranspose.exists_representative hK hH hJ
  have hjp := ha.add ha.conjTranspose
  have hrp := hA.add hK ha ha.conjTranspose hD
  have hplus : (A + D).adjoint = A + D := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
    exact isSelfAdjoint_narrowWindow_weyl hK hH hjp.contDiff hjp.norm_iteratedFDeriv_le hjp.eq_exterior
      (fun y z ↦ by
        change (a y z + (a y z)ᴴ)ᴴ = a y z + (a y z)ᴴ
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]) hrp
  have hjm := ha.sub_smul ha.conjTranspose 1
  have hrm := hA.sub_smul hK ha ha.conjTranspose hD 1
  have hjn := (NarrowWindowSymbolJets.zero K y₀).sub_smul hjm (-Complex.I)
  have hrn := (RepresentsNarrowWindowWeyl.zero hK y₀ hH).sub_smul hK
    (NarrowWindowSymbolJets.zero K y₀) hjm hrm (-Complex.I)
  have hminus : (Complex.I • (A - D)).adjoint = Complex.I • (A - D) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
    have hHerm (y z : Space) : ((0 : Symbol) y z - (-Complex.I) •
        (a y z - (1 : ℂ) • (a y z)ᴴ)).IsHermitian := by
      change ((0 - (-Complex.I) • (a y z - (1 : ℂ) • (a y z)ᴴ))ᴴ) =
        0 - (-Complex.I) • (a y z - (1 : ℂ) • (a y z)ᴴ)
      simp only [one_smul, neg_smul, zero_sub, neg_neg]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    have he : (0 : Op) - (-Complex.I) • (A - (1 : ℂ) • D) = Complex.I • (A - D) := by
      ext u : 1
      change 0 - (-Complex.I) • (A u - (1 : ℂ) • D u) = Complex.I • (A u - D u)
      rw [one_smul, neg_smul, sub_neg_eq_add, zero_add]
    rw [← he]
    exact isSelfAdjoint_narrowWindow_weyl hK hH hjn.contDiff hjn.norm_iteratedFDeriv_le hjn.eq_exterior hHerm hrn
  have hp : A.adjoint + D.adjoint = A + D := by simpa only [map_add] using hplus
  have hm : -(A.adjoint - D.adjoint) = A - D := by
    have he : Complex.I • (-(A.adjoint - D.adjoint)) = Complex.I • (A - D) := by
      simpa only [map_smulₛₗ, map_sub, Complex.star_def, Complex.conj_I, neg_smul, smul_neg] using hminus
    exact (smul_right_injective Op Complex.I_ne_zero) he
  have he : A.adjoint = D := by
    have h₂ : (2 : ℂ) • (A.adjoint - D) = 0 := by
      rw [two_smul]
      calc
        A.adjoint - D + (A.adjoint - D) = (A.adjoint + D.adjoint - (A + D)) + ((A - D) - -(A.adjoint - D.adjoint)) := by abel
        _ = 0 := by rw [hp, hm, sub_self, sub_self, add_zero]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_left (by norm_num))
  rwa [he]

private theorem RepresentsNarrowWindowWeyl.norm_product_sub_le {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q f : Symbol} {y₀ : Space} {H : ℝ} {A B : Op}, 0 < H →
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ))) f →
      RepresentsNarrowWindowWeyl y₀ H q A → RepresentsNarrowWindowWeyl y₀ H f B →
      ∃ P : Op, RepresentsNarrowWindowWeyl y₀ H (q * f) P ∧
        ‖A.comp B - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hP⟩ := exists_narrowWindow_matrix_weyl_product hK hL hM
  refine ⟨C, hC, ?_⟩
  intro q f y₀ H A B hH hq hf hA hB
  obtain ⟨A', B', P, hA', hB', hrep, hn⟩ := hP hH hq.contDiff hf.contDiff
    hq.norm_iteratedFDeriv_le hf.norm_iteratedFDeriv_le hq.eq_exterior hf.eq_exterior
  rw [hA.unique hA', hB.unique hB']
  exact ⟨P, hrep, hn⟩


/-- The spatial Weyl estimates for the narrow energy calculation. The two principal
products use the adjoint symbol on the left and the generator on the right.
The scalar skew drift has one common principal product in both orders. -/
theorem exists_narrowWindow_weyl_energy_slice {K : Set Space} (hK : IsCompact K)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) :
    ∃ C D E : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧
    ∀ {y₀ : Space} {H : ℝ} {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {m : ℝ → ℝ}
      {s t r g a d : Symbol} {A B S T R G Q Q₂ : Op},
      0 < H → H ≤ 1 → (∀ y ∉ K, b y = b y₀) →
      let J := L * H ^ (-(1 / 100 : ℝ))
      let q := narrowWindowMetricScalar b H m
      let q₂ := narrowWindowMetricScalar b H (fun k ↦ m k ^ 2)
      NarrowWindowSymbolJets K y₀ J s →
      NarrowWindowSymbolJets K y₀ J t →
      NarrowWindowSymbolJets K y₀ J r →
      NarrowWindowSymbolJets K y₀ J g →
      NarrowWindowSymbolJets K y₀ J a →
      NarrowWindowSymbolJets K y₀ J d →
      NarrowWindowSymbolJets K y₀ J q →
      NarrowWindowSymbolJets K y₀ J q₂ →
      (∀ y z, ∃ v : ℝ, d y z = (-Complex.I * (v : ℂ)) • (1 : MatC)) →
      (∀ y z, g y z = t y z + (a y z)ᴴ * s y z + s y z * a y z) →
      (∀ y z, (g y z - (c : ℂ) • q₂ y z).PosSemidef) →
      RepresentsNarrowWindowWeyl y₀ H a A →
      RepresentsNarrowWindowWeyl y₀ H d B →
      RepresentsNarrowWindowWeyl y₀ H s S →
      RepresentsNarrowWindowWeyl y₀ H t T →
      RepresentsNarrowWindowWeyl y₀ H r R →
      RepresentsNarrowWindowWeyl y₀ H g G →
      RepresentsNarrowWindowWeyl y₀ H q Q →
      RepresentsNarrowWindowWeyl y₀ H q₂ Q₂ →
      ‖S‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧ ‖R‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧
      ‖G‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧ ‖Q‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧
      B.adjoint = -B ∧ Q.adjoint = Q ∧
      (∀ u, -(E * H ^ (1 - 1 / 100 : ℝ) * ‖u‖ ^ 2) ≤ (⟪u, (G - c • Q₂) u⟫_ℂ).re) ∧
      ‖Q₂ - Q.comp Q‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
      ∃ P₁ P₂ P₀ : Op,
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (a y z)ᴴ * s y z) P₁ ∧
        RepresentsNarrowWindowWeyl y₀ H (s * a) P₂ ∧
        RepresentsNarrowWindowWeyl y₀ H (s * d) P₀ ∧
        G = T + P₁ + P₂ ∧
        ‖A.adjoint.comp S - P₁‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖S.comp A - P₂‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖S.comp B - P₀‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖B.comp S - P₀‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨Cp, hCp, hprod⟩ := RepresentsNarrowWindowWeyl.norm_product_sub_le hK hL hL
  obtain ⟨Cq, hCq, hsq⟩ := exists_narrowWindow_metric_weyl_square hK hL
  obtain ⟨Cn, hCn, hnorm⟩ := NarrowWindowSymbolJets.exists_weyl hK hL
  obtain ⟨E, hE, hlow⟩ := NarrowWindowSymbolJets.exists_weyl hK (mul_nonneg (by positivity : 0 ≤ 1 + c) hL)
  refine ⟨max Cp Cq, 2 * L + Cn, E, hCp.trans (le_max_left ..), by positivity, hE, ?_⟩
  intro y₀ H b m s t r g a d A B S T R G Q Q₂ hH hH₁ hb J q q₂
    hs ht hr hg ha hd hq h₂ hdscalar hg_eq hpos hA hB hS hT hR hG hQ hQ₂
  have he := Real.rpow_nonneg hH.le (-(1 / 100 : ℝ))
  have hJ : 0 ≤ J := mul_nonneg hL he
  have hsize {f : Symbol} {W : Op} (hf : NarrowWindowSymbolJets K y₀ J f)
      (hW : RepresentsNarrowWindowWeyl y₀ H f W) : ‖W‖ ≤ (2 * L + Cn) * H ^ (-(1 / 100 : ℝ)) := by
    obtain ⟨W', hW', hn, _⟩ := hnorm hH hf
    rw [hW.unique hW']
    have hscale := Real.rpow_le_rpow_of_exponent_ge hH hH₁
      (show -(1 / 100 : ℝ) ≤ 1 - 1 / 100 by norm_num)
    exact hn.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale hCn)).trans_eq (by ring))
  obtain ⟨Q', Q₂', hQ', hQ₂', hQadj, hsquare⟩ := hsq hH hb hq.contDiff hq.norm_iteratedFDeriv_le
  have hQQ := hQ.unique hQ'
  have hQQ₂ := hQ₂.unique hQ₂'
  have hAadj := hA.adjoint hK hH hJ ha
  have hBstar : (fun y z ↦ (d y z)ᴴ) = (fun y z ↦ 0 - (1 : ℂ) • d y z) := by
    funext y z
    obtain ⟨v, hv⟩ := hdscalar y z
    rw [hv, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp [Complex.conj_I]
  have hBneg := (RepresentsNarrowWindowWeyl.zero hK y₀ hH).sub_smul hK
    (NarrowWindowSymbolJets.zero K y₀) hd hB 1
  have hBneg' : RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ 0 - (1 : ℂ) • d y z) (-B) := by
    simpa only [one_smul, zero_sub, Pi.zero_apply] using hBneg
  have hBskew : B.adjoint = -B :=
    (hB.adjoint hK hH hJ hd).unique (hBstar.symm ▸ hBneg')
  have hdeficit := hg.sub_smul h₂ (c : ℂ)
  have hcost : J + ‖(c : ℂ)‖ * J = (1 + c) * L * H ^ (-(1 / 100 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc]
    dsimp only [J]
    ring
  obtain ⟨W, hW, _, hWlow⟩ := hlow hH (hcost ▸ hdeficit)
  have hD := (hG.sub_smul hK hg h₂ hQ₂ (c : ℂ)).unique hW
  have hDreal : G - c • Q₂ = W := hD
  have hg_lower u : -(E * H ^ (1 - 1 / 100 : ℝ) * ‖u‖ ^ 2) ≤
      (⟪u, (G - c • Q₂) u⟫_ℂ).re := by
    rw [hDreal]
    simpa only [neg_mul] using hWlow hpos u
  refine ⟨hsize hs hS, hsize hr hR, hsize hg hG, hsize hq hQ, hBskew, ?_, hg_lower, ?_, ?_⟩
  · rw [hQQ]
    exact ContinuousLinearMap.isSelfAdjoint_iff'.mp hQadj
  · rw [hQQ, hQQ₂]
    exact hsquare.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hH.le _))
  · obtain ⟨P₁, hP₁, he₁⟩ := hprod hH ha.conjTranspose hs hAadj hS
    obtain ⟨P₂, hP₂, he₂⟩ := hprod hH hs ha hS hA
    obtain ⟨P₀, hP₀, he₃⟩ := hprod hH hs hd hS hB
    obtain ⟨P₀', hP₀', he₄⟩ := hprod hH hd hs hB hS
    have hcomm : d * s = s * d := by
      funext y z
      obtain ⟨v, hv⟩ := hdscalar y z
      change d y z * s y z = s y z * d y z
      rw [hv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hprincipal : g = t + (fun y z ↦ (a y z)ᴴ * s y z) + s * a :=
      funext fun y ↦ funext fun z ↦ hg_eq y z
    have hT₁ := hT.add hK ht (ha.conjTranspose.mul hs hJ hJ) hP₁
    have hT₁₂ := hT₁.add hK (ht.add (ha.conjTranspose.mul hs hJ hJ)) (hs.mul ha hJ hJ) hP₂
    have hp : G = T + P₁ + P₂ := hG.unique (hprincipal.symm ▸ hT₁₂)
    have hP₀eq := hP₀'.unique (hcomm.symm ▸ hP₀)
    rw [hP₀eq] at he₄
    have hrate := mul_le_mul_of_nonneg_right (le_max_left Cp Cq) (Real.rpow_nonneg hH.le (1 - 2 / 100 : ℝ))
    exact ⟨P₁, P₂, P₀, hP₁, hP₂, hP₀, hp, he₁.trans hrate, he₂.trans hrate, he₃.trans hrate, he₄.trans hrate⟩


/-- The narrow Hill symbols at the moving physical frequency satisfy the
spatial Weyl estimates used in the integrated energy argument. The generator
symbol can have a covector cutoff that is one on the support of the test. -/
theorem exists_narrow_physical_weyl_energy_slice
    {K : Set Space} (hK : IsCompact K) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    {n : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) (J₀ : ℕ) {w : ℕ → ℝ}
    {χ ψ V : ℝ → ℝ} {Sj : ℕ → ℝ → ℝ → MatR}
    (hχ : ∀ x, 3 ≤ |x| → χ x = 0) (hw : ∀ j, 0 < w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j))) :
    ∃ C D E : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧
    ∀ {y₀ : Space} {H θ δ : ℝ} {b τ : Space → Matrix (Fin 3) (Fin 3) ℝ}
      {a : Symbol} {drift : Space → Space → ℝ} {A B S T R G Q Q₂ : Op},
      0 < H → H ≤ 1 → (∀ y ∉ K, b y = b y₀) →
      (∀ j k, k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
        DifferentiableAt ℝ (Sj j k) θ ∧ (∀ u, (Sj j k u).IsSymm) ∧
        ∀ x : Fin 2 → ℝ, c * w j * ‖WithLp.toLp 2 x‖ ^ 2 ≤
          x ⬝ᵥ (hillFormCovariantDerivative V (Sj j k) k θ *ᵥ x)) →
      let k y z := narrowGapFrequency b H y (WithLp.ofLp z)
      let J := L * H ^ (-(1 / 100 : ℝ))
      let s := narrowWindowMetricSymbol b H (fun u ↦ narrowGapS hn hα J₀ w χ ψ Sj H u θ)
      let t := narrowWindowMetricSymbol b H (fun u ↦ narrowGapS hn hα J₀ w χ ψ
        (fun j v angle ↦ deriv (Sj j v) angle) H u θ)
      let r : Symbol := fun y z ↦ (narrowGapSlowS hn hα J₀ w χ ψ Sj δ H (k y z)
        (k y z * narrowGapQuadraticLogRate b τ δ H y (WithLp.ofLp z)) θ).map Complex.ofReal
      let g := narrowWindowMetricSymbol b H (fun u ↦ narrowGapG hn hα J₀ w χ ψ V Sj H u θ)
      let m := narrowGapQ hn hα J₀ w χ ψ H
      let q := narrowWindowMetricScalar b H m
      let q₂ := narrowWindowMetricScalar b H (fun u ↦ m u ^ 2)
      let d : Symbol := fun y z ↦ (-Complex.I * (drift y z : ℂ)) • (1 : MatC)
      let a₀ := narrowWindowMetricSymbol b H (fun u ↦ scaledHillGenerator u (V θ))
      (∀ y z, s y z ≠ 0 → a y z = a₀ y z) →
      NarrowWindowSymbolJets K y₀ J s →
      NarrowWindowSymbolJets K y₀ J t →
      NarrowWindowSymbolJets K y₀ J r →
      NarrowWindowSymbolJets K y₀ J g →
      NarrowWindowSymbolJets K y₀ J a →
      NarrowWindowSymbolJets K y₀ J d →
      NarrowWindowSymbolJets K y₀ J q →
      NarrowWindowSymbolJets K y₀ J q₂ →
      RepresentsNarrowWindowWeyl y₀ H a A →
      RepresentsNarrowWindowWeyl y₀ H d B →
      RepresentsNarrowWindowWeyl y₀ H s S →
      RepresentsNarrowWindowWeyl y₀ H t T →
      RepresentsNarrowWindowWeyl y₀ H r R →
      RepresentsNarrowWindowWeyl y₀ H g G →
      RepresentsNarrowWindowWeyl y₀ H q Q →
      RepresentsNarrowWindowWeyl y₀ H q₂ Q₂ →
      ‖S‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧ ‖R‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧
      ‖G‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧ ‖Q‖ ≤ D * H ^ (-(1 / 100 : ℝ)) ∧
      B.adjoint = -B ∧ Q.adjoint = Q ∧
      (∀ u, -(E * H ^ (1 - 1 / 100 : ℝ) * ‖u‖ ^ 2) ≤ (⟪u, (G - c • Q₂) u⟫_ℂ).re) ∧
      ‖Q₂ - Q.comp Q‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
      ∃ P₁ P₂ P₀ : Op,
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (a₀ y z)ᴴ * s y z) P₁ ∧
        RepresentsNarrowWindowWeyl y₀ H (s * a₀) P₂ ∧
        RepresentsNarrowWindowWeyl y₀ H (s * d) P₀ ∧
        G = T + P₁ + P₂ ∧
        ‖A.adjoint.comp S - P₁‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖S.comp A - P₂‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖S.comp B - P₀‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) ∧
        ‖B.comp S - P₀‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, D, E, hC, hD, hE, hslice⟩ := exists_narrowWindow_weyl_energy_slice hK hL hc
  refine ⟨C, D, E, hC, hD, hE, ?_⟩
  intro y₀ H θ δ b τ a drift A B S T R G Q Q₂ hH hH₁ hb hgap k J s t r g m q q₂ d a₀
    hacut hs ht hr hg ha hd hq h₂ hA hB hS hT hR hG hQ hQ₂
  have hsymbol (y z : Space) :=
    narrowGap_physical_principal_symbols hn hα J₀ w (b := b) (H := H) (θ := θ)
      (V := V) (S := Sj) (ψ := ψ) hχ hw hdisj hgap y (WithLp.ofLp z)
  have hleft : (fun y z ↦ (a y z)ᴴ * s y z) = (fun y z ↦ (a₀ y z)ᴴ * s y z) := by
    funext y z
    by_cases hz : s y z = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [hacut y z hz]
  have hright : s * a = s * a₀ := by
    funext y z
    change s y z * a y z = s y z * a₀ y z
    by_cases hz : s y z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hacut y z hz]
  have hprincipal (y z : Space) : g y z = t y z + (a y z)ᴴ * s y z + s y z * a y z := by
    let aReal := scaledHillGenerator (k y z) (V θ)
    have ha₀ : ((a₀ y z)ᴴ) = aRealᵀ.map Complex.ofReal := by
      ext i j
      simp [a₀, aReal, k, narrowWindowMetricSymbol, Matrix.conjTranspose_apply]
    have hmapped := congrArg (fun M : MatR ↦ M.map Complex.ofRealHom) (hsymbol y z).1
    rw [Matrix.map_add _ (map_add Complex.ofRealHom), Matrix.map_add _ (map_add Complex.ofRealHom),
      Matrix.map_mul, Matrix.map_mul] at hmapped
    have hl := congrFun (congrFun hleft y) z
    have hr' := congrFun (congrFun hright y) z
    change s y z * a y z = s y z * a₀ y z at hr'
    rw [hl, hr', ha₀]
    exact hmapped
  have hpositive (y z : Space) : (g y z - (c : ℂ) • q₂ y z).PosSemidef := by
    convert narrowWindow_posSemidef_ofReal (hsymbol y z).2 using 1
    ext i j
    by_cases hij : i = j <;>
      simp [g, q₂, narrowWindowMetricSymbol, narrowWindowMetricScalar, m, hij]
  obtain ⟨hSn, hRn, hGn, hQn, hBskew, hQadj, hlow, hsq, P₁, P₂, P₀, hP₁, hP₂, hP₀, hGsum,
    he₁, he₂, he₃, he₄⟩ :=
    hslice hH hH₁ hb hs ht hr hg ha hd hq h₂ (fun y z ↦ ⟨drift y z, rfl⟩)
      hprincipal hpositive hA hB hS hT hR hG hQ hQ₂
  exact ⟨hSn, hRn, hGn, hQn, hBskew, hQadj, hlow, hsq, P₁, P₂, P₀,
    hleft ▸ hP₁, hright ▸ hP₂, hP₀, hGsum, he₁, he₂, he₃, he₄⟩

end

end NLW
