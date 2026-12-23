module

public import NLW.Angular.InwardPhysicalFlat
public import NLW.Angular.InwardPhasePullback
public import NLW.Angular.InwardVaryMetric

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed physical residual jets on inward packet cores -/

public section

open Set Polynomial
open scoped BigOperators ContDiff ComplexConjugate

namespace NLW

open SlowProfile

noncomputable section

private theorem eval_profilePolynomial_core {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* ℂ) (ε : ℝ) (L : ℕ) (q : ℕ → A) :
    layerPolynomialEval φ ε (profilePolynomial L q) =
      ∑ i ∈ Finset.range L, (ε : ℂ) ^ i * φ (q i) := by
  simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom,
    eval₂_monomial, mul_comm]

private theorem retained_eval_core {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* ℂ) (ε : ℝ) (m : ℕ) (v R : A[X]) :
    layerPolynomialEval φ ε (profilePolynomial (m + 2) (v * (X ^ 2 * R)).coeff) =
      (ε : ℂ) ^ 2 * ∑ l ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal l,
        ((ε : ℂ) ^ ij.1 * φ (v.coeff ij.1)) * ((ε : ℂ) ^ ij.2 * φ (R.coeff ij.2)) := by
  have hshift : profilePolynomial (m + 2) (X ^ 2 * (v * R)).coeff =
      X ^ 2 * profilePolynomial m (v * R).coeff := by
    ext i
    simp only [coeff_X_pow_mul', coeff_profilePolynomial]
    split_ifs <;> first | rfl | omega
  rw [show v * (X ^ 2 * R) = X ^ 2 * (v * R) by ring, hshift, map_mul, map_pow,
    show layerPolynomialEval φ ε X = (ε : ℂ) from eval₂_X _ _, eval_profilePolynomial_core]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [coeff_mul, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

private theorem core_mul_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s)
    {n : ℕ} {f g : E → ℂ} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    {B C T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hfj : ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l f s x‖ ≤ B * T ^ l)
    (hgj : ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l g s x‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ f z * g z) s x‖ ≤ 2 ^ n * B * C * T ^ n
      := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx le_rfl).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (B * T ^ n * C) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hln := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ((hfj l hln).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hln) hB))
          (hgj _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg hB (pow_nonneg (zero_le_one.trans hT) _))) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem eval_velocity_series {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* ℂ) (ε : ℝ) (V : A[X]) (L : ℕ)
    (hzero : V.coeff 0 = 0) (hL : ∀ i ≥ L, V.coeff i = 0) :
    layerPolynomialEval φ ε (1 + V) =
      1 + ∑ i ∈ Finset.Ico 1 L, ε ^ i • φ (V.coeff i) := by
  have hV : profilePolynomial L V.coeff = V := by
    ext i
    rw [coeff_profilePolynomial]
    split
    · rfl
    · exact (hL i (by omega)).symm
  rw [map_add, map_one]
  congr 1
  conv_lhs => rw [← hV, eval_profilePolynomial_core]
  calc
    _ = ∑ i ∈ Finset.Ico 1 L, (ε : ℂ) ^ i * φ (V.coeff i) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) ?_
      intro i hi hni
      have hi₀ : i = 0 := by
        by_contra h
        exact hni (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h, Finset.mem_range.mp hi⟩)
      subst i
      rw [hzero, map_zero, mul_zero]
    _ = _ := by simp only [Complex.real_smul, Complex.ofReal_pow]

private theorem core_velocity_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) (n L : ℕ) (v : ℕ → E → ℂ)
    (W : E → ℝ) {ε B T : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hW : ∀ z ∈ s, 1 ≤ W z)
    (hsmall : ∀ z ∈ s, ((L : ℝ) * B + 1) * (ε * W z ^ 3) ≤ 1 / 2)
    (hv : ∀ i, ContDiffOn ℝ n (v i) s)
    (hvj : ∀ z ∈ s, ∀ l ≤ n, ∀ i, ‖iteratedFDerivWithin ℝ l (v i) s z‖ ≤
       (B * T ^ l) * W z ^ (i + 2)) :
    let g : E → ℂ := fun z ↦ 1 + ∑ i ∈ Finset.Ico 1 L, ε ^ i • v i z
    ContDiffOn ℝ n g s ∧ ∀ z ∈ s, ‖g z‖ ≤ 2 ∧
        ∀ l, 1 ≤ l → l ≤ n → ‖iteratedFDerivWithin ℝ l g s z‖ ≤ T ^ l := by
  intro g
  let u : E → ℂ := fun z ↦ ∑ i ∈ Finset.Ico 1 L, ε ^ i • v i z
  have hu : ContDiffOn ℝ n u s := ContDiffOn.sum fun i _ ↦ (hv i).const_smul _
  have huj (z : E) (hz : z ∈ s) (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDerivWithin ℝ l u s z‖ ≤ (1 / 2) * T ^ l := by
    have hw := zero_le_one.trans (hW z hz)
    have hb : 0 ≤ (L : ℝ) * B := by positivity
    have hew : ε * W z ^ 3 ≤ 1 / 2 :=
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hb)).trans (hsmall z hz)
    have hew' : ε * W z ≤ 1 := calc
      _ ≤ ε * W z ^ 3 := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ (hW z hz) (show 1 ≤ 3 by omega)) hε.le
      _ ≤ 1 := hew.trans (by norm_num)
    have ht := norm_iteratedFDerivWithin_inward_series_tail_le hs hz v 1 L l 2
      hε.le hw hew' (B := B * T ^ l) (mul_nonneg hB (pow_nonneg (zero_le_one.trans hT) _))
      (fun i _ ↦ (hv i).of_le (by exact_mod_cast hl)) (fun i _ ↦ hvj z hz l hl i)
    refine ht.trans ?_
    rw [pow_one]
    calc
      _ = ((L : ℝ) * B * (ε * W z ^ 3)) * T ^ l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (by positivity)).trans (hsmall z hz)) (pow_nonneg (zero_le_one.trans hT) _)
  have habs (z : E) (hz : z ∈ s) : ‖u z‖ ≤ 1 / 2 := by
    simpa only [norm_iteratedFDerivWithin_zero, pow_zero, mul_one] using huj z hz 0 (Nat.zero_le n)
  refine ⟨contDiffOn_const.add hu, fun z hz ↦ ⟨?_, ?_⟩⟩
  · change ‖1 + u z‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [habs z hz]
  · intro l hl hln
    have hcl : (l : ℕ∞ω) ≤ n := by exact_mod_cast hln
    change ‖iteratedFDerivWithin ℝ l (fun z ↦ 1 + u z) s z‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply contDiffWithinAt_const ((hu z hz).of_le hcl) hs hz,
      iteratedFDerivWithin_const_of_ne (by omega : l ≠ 0)]
    simp only [Pi.zero_apply, zero_add]
    exact (huj z hz l hln).trans
      (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans hT) _) (by norm_num))

private theorem core_scaled_velocity_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s) {l i : ℕ}
    {v : E → ℂ} (hv : ContDiffOn ℝ l v s) {ε B T W : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hT : 1 ≤ T) (hW : 1 ≤ W)
    (hsmall : ε * W ^ 3 ≤ 1) (hi : 1 ≤ i)
    (hj : ‖iteratedFDerivWithin ℝ l v s x‖ ≤ (B * T ^ l) * W ^ (i + 2)) :
    ‖iteratedFDerivWithin ℝ l (fun z ↦ (ε : ℂ) ^ i * v z) s x‖ ≤ B * T ^ l := by
  have hEq : (fun z ↦ (ε : ℂ) ^ i * v z) = (ε ^ i : ℝ) • v := by
    ext z
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  rw [hEq, iteratedFDerivWithin_const_smul_apply (hv x hx) hs hx, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hε.le _)]
  have hw := zero_le_one.trans hW
  have hT₀ := zero_le_one.trans hT
  calc
    _ ≤ ε ^ i * ((B * T ^ l) * W ^ (i + 2)) :=
      mul_le_mul_of_nonneg_left hj (pow_nonneg hε.le _)
    _ ≤ ε ^ i * ((B * T ^ l) * W ^ (3 * i)) := by
      gcongr
      omega
    _ = (B * T ^ l) * (ε * W ^ 3) ^ i := by rw [mul_pow, pow_mul]; ring
    _ ≤ B * T ^ l := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)

private theorem core_zero_mode_reconstruct {a : ℝ} (z : profileDomain a) (d : ℕ)
    (θ : ℝ × ℝ) (x : ℝ) (f : SlowProfile a)
    (hf : ∀ q ≠ 0, f z q = 0) :
    layerProfileReconstruct z d θ x f = f z 0 := by
  rw [layerProfileReconstruct_apply]
  change (∑' q, f z q * latticeChar d θ x q) = f z 0
  rw [tsum_eq_single 0]
  · rw [lattice_char_zero, mul_one]
  · intro q hq
    rw [hf q hq, zero_mul]

private theorem core_snd_jet {a : ℝ} {s : Set InwardPhasePoint} (hs : UniqueDiffOn ℝ s)
    (hm : MapsTo Prod.snd s (profileDomain a)) {x : InwardPhasePoint} (hx : x ∈ s)
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ f z.2) s x‖ ≤
      ‖iteratedFDerivWithin ℝ n f (profileDomain a) x.2‖ := by
  let L := ContinuousLinearMap.snd ℝ ℝ ProfilePoint
  let t := (univ : Set ℝ) ×ˢ profileDomain a
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a)
  have hst : s ⊆ t := fun _ hz ↦ ⟨mem_univ _, hm hz⟩
  have ht' : t = L ⁻¹' profileDomain a := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ L) t := ht'.symm ▸ hf.comp_continuousLinearMap L
  change ‖iteratedFDerivWithin ℝ n (f ∘ L) s x‖ ≤ _
  rw [iteratedFDerivWithin_subset hst hs ht (hsm.of_le (by simp)) hx,
    ht', L.iteratedFDerivWithin_comp_right hf (uniqueDiffOn_profile_domain a)
      (ht' ▸ ht) (hm hx) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ ContinuousLinearMap.norm_snd_le ℝ ℝ ProfilePoint))

private theorem core_retained_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s)
    (m n : ℕ) (v R : ℕ → E → ℂ) {B D T : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : 1 ≤ T)
    (hv : ∀ i, ContDiffOn ℝ n (v i) s) (hR : ∀ i, ContDiffOn ℝ n (R i) s)
    (hvj : ∀ i < m, ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l (v i) s x‖ ≤ B * T ^ l)
    (hRj : ∀ i < m, ∀ l ≤ n, ‖iteratedFDerivWithin ℝ l (R i) s x‖ ≤ D) :
    ‖iteratedFDerivWithin ℝ n
      (fun z ↦ ∑ l ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal l, v ij.1 z * R ij.2 z) s x‖ ≤
      ((m : ℝ) ^ 2 * 2 ^ n * B * D) * T ^ n := by
  have hterm (ij : ℕ × ℕ) := (hv ij.1).mul (hR ij.2)
  rw [iteratedFDerivWithin_fun_sum_apply hs hx
    (fun l _ ↦ (ContDiffOn.sum fun ij _ ↦ hterm ij) x hx)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (m : ℝ) * (2 ^ n * B * D * T ^ n) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [iteratedFDerivWithin_fun_sum_apply hs hx (fun ij _ ↦ hterm ij x hx)]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ Finset.antidiagonal l, 2 ^ n * B * D * T ^ n := by
          refine Finset.sum_le_sum fun ij hij ↦ ?_
          have h := Finset.mem_antidiagonal.mp hij
          have hlt := Finset.mem_range.mp hl
          exact core_mul_jet hs hx (hv ij.1) (hR ij.2) hB hT
            (hvj ij.1 (by omega)) (hRj ij.2 (by omega))
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hl)) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem core_scaled_rpow {ε T T₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀) (hscale : T ≤ T₀ / ε)
    {q j n : ℕ} (hnj : n ≤ j) {accuracy : ℝ} (hq : accuracy + j ≤ q) :
    ε ^ q * T ^ n ≤ T₀ ^ n * ε ^ accuracy := by
  have hp := pow_le_pow_left₀ (zero_le_one.trans hT) hscale n
  refine (mul_le_mul_of_nonneg_left hp (pow_nonneg hε.le _)).trans ?_
  rw [div_pow, ← mul_div_assoc, mul_comm (ε ^ q), mul_div_assoc, ← Real.rpow_natCast ε q,
    ← Real.rpow_natCast ε n, ← Real.rpow_sub hε]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε₁
    (by have h : (n : ℝ) ≤ j := Nat.cast_le.mpr hnj; linarith only [h, hq])) (pow_nonneg hT₀ _)

/-- A completed stage sufficient for every mixed physical jet through order
`j` at the prescribed accuracy. It depends only on the order and accuracy. -/
@[expose] def inwardCoreResidualStage (j : ℕ) (accuracy : ℝ) : ℕ :=
  max 2 (∑ n : Fin (j + 1),
    (exists_inward_rational_tail_scale_le_rpow n.val 1 accuracy).choose)

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

private theorem inward_uniform_finite_bounds {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ → ℝ → Prop}
    (hp : ∀ i, ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), p i C η)
    (hm : ∀ i {C C' η η'}, C ≤ C' → η' ≤ η → p i C η → p i C' η') :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ i, p i C η := by
  classical
  choose C hC η hη hp using hp
  have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i,
    Finset.univ.inf' hne η, (Finset.lt_inf'_iff hne).2 (fun i _ ↦ hη i), ?_⟩
  intro i
  exact hm i (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i))
    (Finset.inf'_le _ (Finset.mem_univ i)) (hp i)

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- The evaluated flat residual of the untapered finite inward graph has uniformly
small mixed physical jets on the closed packet cores. The stage cutoff pays for
the inverse powers of the physical phase scale on the moving radial slab.
The estimate includes the initial radial endpoint. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_planar_core_residual_le
    (j : ℕ) (accuracy : ℝ) :
    ∀ r, inwardCoreResidualStage j accuracy ≤ r → r ≤ M → ∀ K, r + 1 < K →
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u,
        ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (t : ℝ) (κ : Ici (a u)) (y : UnitSphere),
          (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
          dist y ((P u).centers k) ≤ 3 * D u / J u →
          ∀ n ≤ j,
          let A := incidentLabels hN hΛ
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let G := inwardPlanarPotential K A.P A.d Λ (ε u) F H (radialPotentialCoeff (a u) c ℓ)
          let s : Set InwardPlanarPoint := univ ×ˢ
            (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
          let x : InwardPlanarPoint := (t, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
          ‖iteratedFDerivWithin ℝ n (inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G) s x‖ ≤
            C * ε u ^ accuracy := by
  classical
  intro r hr hrM K hK
  let R (n : Fin (j + 1)) := (exists_inward_rational_tail_scale_le_rpow n.val 1 accuracy).choose
  have hR (n : Fin (j + 1)) :=
    (exists_inward_rational_tail_scale_le_rpow n.val 1 accuracy).choose_spec
  change max 2 (∑ n, R n) ≤ r at hr
  let A := incidentLabels hN hΛ
  have ha₀ (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  let Hfull (u : ι) (s : ℕ) (k : Fin (P u).count) (i : ℕ) :=
    ((S u s).slow () i).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F (u : ι) (s : ℕ) (k : Fin (P u).count) := truncateProfile (s + 3) ((S u s).fast () k)
  let H (u : ι) (s : ℕ) (k : Fin (P u).count) := truncateProfile (s + 1) (Hfull u s k)
  let Gb (u : ι) := radialPotentialCoeff (a u) c ℓ
  let O (u : ι) := inwardProfileOperators (a u) A.P A.d Λ
  let bg (u : ι) := inwardProfileBackground (a u) (ha₀ u)
  let Q (u : ι) (k : Fin (P u).count) :=
    inwardFlatNumerator K (O u) (kappa (a u)) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u)
  let V (u : ι) (k : Fin (P u).count) :=
    C (kappa (a u)) * profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)
  let W (u : ι) (z : InwardPhasePoint) := D₁ u ^ 8 * (1 + z.2.1)
  let T (u : ι) := 1 + inwardPhaseSlope A.P Λ / ε u
  let T₀ := 1 + inwardPhaseSlope A.P Λ
  have hT₀ : 0 ≤ T₀ := by unfold T₀ inwardPhaseSlope; positivity
  let φ (u : ι) := inwardPhasePullback (a u) A.P A.d Λ (ε u)
  have hfast : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro n j b
    obtain ⟨C, hC, hf⟩ := hfast₀ n j b 0
    exact ⟨C, hC, fun u k m hm l hl w hw z ↦ by
      simpa only [profileSlowWeight, pow_zero, mul_one] using hf u k m hm l hl w hw z⟩
  obtain ⟨Lq, Lv, hLq, hLv, hjet⟩ :=
    History.exists_uniform_flat_physical_coefficient_jet_budgets_of_varying_starts
      P hist ha hD hJ hD₁ B hB hfast hslow₀ K
  obtain ⟨Bq, hBq, Bv, hBv, hjet⟩ := hjet j
  obtain ⟨ηv, hηv, hsmall⟩ := exists_inward_rational_tail_smallness Lv hBv
  obtain ⟨Cslow, hCslow, _, hslow⟩ := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀ (j + 2) 0 0 0
  let m := r + 1
  let r' := r - 2
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hr'm : r' + 3 = m := by dsimp only [r', m]; omega
  have hmR (n : Fin (j + 1)) : R n ≤ m :=
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (R i)) (Finset.mem_univ n)).trans
      ((le_max_right 2 _).trans (hr.trans (Nat.le_succ _)))
  let Lres (u : ι) (k : Fin (P u).count) (i : ℕ) :=
    profileResidualCoeff (O u) (kappa (a u)) (ell (a u) ℓ) i
      ((S u r).fast () k) (Hfull u r k) (Gb u)
  let Res (u : ι) (k : Fin (P u).count) := profilePolynomial m (Lres u k)
  have hstage (u : ι) (k : Fin (P u).count) :=
    (hist u).defect_stages (fun _ : Unit ↦ P u) (ha₀ u).le hc hrec
      (fun _ ↦ hforcing u) (fun _ ↦ hquarter u) (fun _ ↦ hD u) (fun _ ↦ hJ u)
      (fun _ ↦ H₀ u) (by
        obtain ⟨hR, hG⟩ := hinit u
        exact ⟨fun _ ↦ hR, hG⟩) r hrM () k
  have htrunc (u : ι) (k : Fin (P u).count) :
      profilePolynomial (m + 2) (Q u k).coeff =
        profilePolynomial (m + 2) ((1 + V u k) * (X ^ 2 * Res u k)).coeff := by
    have he := (hist u).truncate_inwardFlatNumerator_eq (fun _ : Unit ↦ P u) (ha₀ u)
      (r := r') (s := r) (K := K) (Nat.sub_le _ _) hrM (by omega) () k
    have hR' : profilePolynomial (r' + 3) (fun i ↦ profileResidualCoeff
        (O u) (kappa (a u)) (ell (a u) ℓ) i ((S u r').fast () k) (Hfull u r' k) (Gb u)) =
        Res u k := by
      unfold Res
      rw [← hr'm]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (monomial i) ((hist u).residual_eq_through_top (fun _ : Unit ↦ P u)
        (Nat.sub_le r 2) hrM (show i ≤ r' + 2 by have := Finset.mem_range.mp hi; omega) () k).symm
    change profilePolynomial (r' + 5) (Q u k).coeff =
      profilePolynomial (r' + 5) ((1 + V u k) * (X ^ 2 * _)).coeff at he
    rwa [hR', show r' + 5 = m + 2 by omega] at he
  obtain ⟨q, hq⟩ := exists_nat_ge (accuracy + j)
  obtain ⟨Bres, hBres, ηr, hηr, hres⟩ :=
    inward_uniform_finite_bounds (I := Fin (j + 1))
      (p := fun l C η ↦ ∀ u, ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (κ : Ici (a u)) (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ i ≤ r, ‖iteratedFDerivWithin ℝ l.val
          (jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k i) (profileDomain (a u))
          (κ, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤ C * ε u ^ q)
      (fun l ↦ by
        obtain ⟨C, hC, η, hη, h⟩ := History.exists_norm_joint_residual_jet_le_pow_of_varying_starts
          P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag
          hℓ hchartScale hheatScale hradius l.val q
          ⟨Cslow, hCslow, fun s hs u n hn k w hkw ↦ hslow s hs u n hn k w (by omega)⟩
        exact ⟨C, hC, η, hη, fun u he hal hrnd k κ y hy ↦
          (h u he hal hrnd r hrM k κ y hy).1⟩)
      (fun i _ _ _ _ hC hη h u he hal hrnd k κ y hy n hn ↦
        (h u ⟨he.1, he.2.trans_le hη⟩ hal hrnd k κ y hy n hn).trans
          (mul_le_mul_of_nonneg_right hC (pow_nonneg he.1.le _)))
  let slab (u : ι) : Set InwardPhasePoint :=
    univ ×ˢ (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
  let point (u : ι) (k : Fin (P u).count) (t : ℝ) (κ : Ici (a u)) (y : UnitSphere) :
      InwardPhasePoint := (t, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
  let flat (u : ι) (k : Fin (P u).count) (z : InwardPhasePoint) :=
    inwardScaledFlatResidual K (O u) (kappa (a u)) (bg u) (ell (a u) ℓ)
      (F u r k) (H u r k) (Gb u) (φ u z) (ε u) / (ε u : ℂ) ^ 2
  have hcomplex : ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ n : Fin (j + 1), ∀ u,
      ε u ∈ Ioo 0 η → 0 < α u →
      |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
      ∀ k t (κ : Ici (a u)) (y : UnitSphere), (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
      dist y ((P u).centers k) ≤ 3 * D u / J u →
      ContDiffOn ℝ n.val (flat u k) (slab u) ∧
      ‖iteratedFDerivWithin ℝ n.val (flat u k) (slab u) (point u k t κ y)‖ ≤
        C * ε u ^ accuracy := by
    apply inward_uniform_finite_bounds
    · intro n
      obtain ⟨Ct, hCt, htail⟩ :=
        exists_norm_iteratedFDerivWithin_inward_rational_tail_le (E := InwardPhasePoint) n.val
      obtain ⟨Cd, hCd, hdiv⟩ := exists_norm_iteratedFDerivWithin_inward_div_le
        (E := InwardPhasePoint) n.val
      let Cret : ℝ := (m : ℝ) ^ 2 * 2 ^ n.val * (1 + Bv)
      refine ⟨Ct * Lq * Bq * (3 ^ (m + 6) * T₀ ^ n.val) +
        Cd * (Cret * Bres) * T₀ ^ n.val, by dsimp [Cret]; positivity,
        min ηv ηr, lt_min hηv.1 hηr, ?_⟩
      intro u he hal hrnd k t κ y hκ hy
      have he₀ := he.1
      have he₁ : ε u ≤ 1 := (he.2.trans_le (min_le_left _ _)).le.trans hηv.2
      let s := slab u
      let x := point u k t κ y
      have hrad : (1 : ℝ) ≤ ε u ^ (-(1 / 32 : ℝ)) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos he₀ he₁ (by norm_num : -(1 / 32 : ℝ) ≤ 0)
      have hbc : a u < 2 * ε u ^ (-(1 / 32 : ℝ)) := by
        linarith only [(ha u).2, hrad]
      have hs : UniqueDiffOn ℝ s :=
        uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ)
      have hm : MapsTo Prod.snd s (profileDomain (a u)) :=
        fun _ hz ↦ ⟨hz.2.1.1, hz.2.2⟩
      have hx : x ∈ s := ⟨mem_univ _, ⟨κ.property, hκ⟩, mem_univ _⟩
      have hDpow : D₁ u ^ 8 ≤ ε u ^ (-(1 / 16) : ℝ) := by
        rw [hheatScale u, ← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
        norm_num
      have hκ₀ (z : InwardPhasePoint) (hz : z ∈ s) : 0 ≤ z.2.1 :=
        (ha₀ u).le.trans (hm hz).1
      have hW (z : InwardPhasePoint) (hz : z ∈ s) : 1 ≤ W u z :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hD₁ u)) (by linarith only [hκ₀ z hz])
      have hsmall' (z : InwardPhasePoint) (hz : z ∈ s) :
          ((Lv : ℝ) * Bv + 1) * (ε u * W u z ^ 3) ≤ 1 / 2 :=
        hsmall ⟨he₀, (he.2.trans_le (min_le_left _ _)).le⟩ (hD₁ u) (hκ₀ z hz)
          hDpow hz.2.1.2
      have hT : 1 ≤ T u := one_le_inward_phase_derivative_scale A.P Λ he₀
      have hTscale : T u ≤ T₀ / ε u := inward_phase_derivative_scale_le A.P Λ he₀ he₁
      obtain ⟨hqsm, hvsm, hcoeff⟩ := hjet u r hrM k he₀ hs hm
      let v (i : ℕ) (z : InwardPhasePoint) := φ u z ((V u k).coeff i)
      let g (z : InwardPhasePoint) := 1 + ∑ i ∈ Finset.Ico 1 Lv, ε u ^ i • v i z
      have hn : n.val ≤ j := Nat.le_of_lt_succ n.isLt
      have hvsm' (i : ℕ) : ContDiffOn ℝ n.val (v i) s := (hvsm i).of_le (by simp)
      have hvj (z : InwardPhasePoint) (hz : z ∈ s) (l : ℕ) (hl : l ≤ n.val) (i : ℕ) :
          ‖iteratedFDerivWithin ℝ l (v i) s z‖ ≤ (Bv * T u ^ l) * W u z ^ (i + 2) :=
        (hcoeff z hz l (hl.trans hn) i).2
      obtain ⟨hg, hgj⟩ := core_velocity_jet hs n.val Lv v (W u)
        he₀ hBv hT hW hsmall' hvsm' hvj
      have hvzero : (V u k).coeff 0 = 0 := by simp [V, profileVelocityPolynomial]
      have hge (z : InwardPhasePoint) : layerPolynomialEval (φ u z) (ε u) (1 + V u k) = g z :=
        eval_velocity_series (φ u z) (ε u) (V u k) Lv hvzero (hLv u r hrM k)
      have hge' (z : InwardPhasePoint) :
          1 + φ u z (kappa (a u)) * layerPolynomialEval (φ u z) (ε u)
            (profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)) = g z := by
        rw [← hge, map_add, map_one]
        simp only [V, map_mul, show layerPolynomialEval (φ u z) (ε u) (C (kappa (a u))) =
          φ u z (kappa (a u)) from eval₂_C _ _]
      -- Apply the flat remainder estimate at the current start to bound the velocity
      -- away from zero. Use its underlying rational-tail estimate below for a
      -- constant uniform in the coefficient rings of the varying starts.
      obtain ⟨_, _, hflatTail⟩ := exists_norm_iteratedFDerivWithin_inward_flat_remainder_le
        (A := SlowProfile (a u)) (E := InwardPhasePoint) n.val
      have hglow (z : InwardPhasePoint) (hz : z ∈ s) : (1 / 2 : ℝ) ≤ ‖g z‖ := by
        rw [← hge' z]
        exact (hflatTail hs (φ u) K (O u) (kappa (a u)) (bg u) (ell (a u) ℓ)
          (F u r k) (H u r k) (Gb u) m Lq Lv (W u)
          (kappa_mul_inward_profile_background (ha₀ u)) he₀ hBq hBv hT hW hsmall'
          (hLq u r hrM k) (hLv u r hrM k)
          (fun i _ ↦ (hqsm i).of_le (by simp)) (fun i _ ↦ hvsm' i)
          (fun z hz l hl i _ ↦ (hcoeff z hz l (hl.trans hn) i).1)
          (fun z hz l hl i _ ↦ hvj z hz l hl i) z hz).1
      have hgne (z : InwardPhasePoint) (hz : z ∈ s) : g z ≠ 0 := by
        intro hz₀
        have h := hglow z hz
        rw [hz₀, norm_zero] at h
        norm_num at h
      let v' (i : ℕ) (z : InwardPhasePoint) :=
        (ε u : ℂ) ^ i * φ u z ((1 + V u k).coeff i)
      let R' (i : ℕ) (z : InwardPhasePoint) :=
        (ε u : ℂ) ^ i * φ u z ((Res u k).coeff i)
      let f (z : InwardPhasePoint) :=
        ∑ l ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal l, v' ij.1 z * R' ij.2 z
      have hsm (p : SlowProfile (a u)) :
          ContDiffOn ℝ ∞ (fun z ↦ φ u z p) s :=
        (p.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct A.P A.d Λ he₀ hs hm).1
      have hv' (i : ℕ) : ContDiffOn ℝ ∞ (v' i) s := contDiffOn_const.mul (hsm _)
      have hR' (i : ℕ) : ContDiffOn ℝ ∞ (R' i) s := contDiffOn_const.mul (hsm _)
      have hf : ContDiffOn ℝ n.val f s :=
        ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun ij _ ↦
          ((hv' ij.1).mul (hR' ij.2)).of_le (by simp)
      have hv'j (i : ℕ) (_ : i < m) (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l (v' i) s x‖ ≤ (1 + Bv) * T u ^ l := by
        by_cases hi : i = 0
        · subst i
          have hv'₀ : v' 0 = fun _ ↦ 1 := by
            funext z
            change (ε u : ℂ) ^ 0 * φ u z ((1 + V u k).coeff 0) = 1
            rw [pow_zero, one_mul, coeff_add, AddMonoidAlgebra.coeff_one_zero, hvzero, add_zero, map_one]
          rw [hv'₀]
          by_cases hl₀ : l = 0
          · subst l
            simp only [norm_iteratedFDerivWithin_zero, norm_one, pow_zero, mul_one]
            exact le_add_of_nonneg_right hBv
          · rw [iteratedFDerivWithin_const_of_ne hl₀, Pi.zero_apply, norm_zero]
            exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hT) _)
        · have heq : v' i = fun z ↦ (ε u : ℂ) ^ i * v i z := by
            funext z
            simp only [v', v, coeff_add, coeff_one, ite_eq_right hi, zero_add]
          rw [heq]
          have hsmall₀ : ε u * W u x ^ 3 ≤ 1 :=
            ((le_mul_of_one_le_left (by
              exact mul_nonneg he₀.le (pow_nonneg (zero_le_one.trans (hW x hx)) _))
              (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hBv))).trans
              (hsmall' x hx)).trans (by norm_num)
          exact (core_scaled_velocity_jet hs hx ((hvsm i).of_le (by simp))
            he₀ hBv hT (hW x hx) hsmall₀ (Nat.pos_of_ne_zero hi) (hvj x hx l hl i)).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
              (pow_nonneg (zero_le_one.trans hT) _))
      have hR'j (i : ℕ) (hi : i < m) (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l (R' i) s x‖ ≤ Bres * ε u ^ q := by
        by_cases hi₂ : i ≤ 1
        · have heq : R' i = 0 := by
            funext z
            have hz₀ : Lres u k i = 0 :=
              (hstage u k).residual_low_zero i (by omega) hi₂
            change (ε u : ℂ) ^ i * φ u z ((profilePolynomial m (Lres u k)).coeff i) = 0
            rw [coeff_profilePolynomial, ite_eq_left hi, hz₀, map_zero, mul_zero]
          rw [heq, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
          positivity
        · let G := jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k (i - 2)
          have hG := contDiffOn_jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k (i - 2)
          have heq : EqOn (R' i) ((ε u ^ i : ℝ) • (fun z : InwardPhasePoint ↦ G z.2)) s := by
            intro z hz
            have hzero : ∀ q ≠ 0, Lres u k i ⟨z.2, hm hz⟩ q = 0 :=
              (hstage u k).residual_off_joint_zero i (by omega) _
            rw [show R' i z = (ε u : ℂ) ^ i * φ u z (Lres u k i) by
              simp only [R', Res, coeff_profilePolynomial, ite_eq_left hi],
              show φ u z (Lres u k i) = Lres u k i ⟨z.2, hm hz⟩ 0 by
                change inwardPhasePullback (a u) A.P A.d Λ (ε u) z (Lres u k i) = _
                rw [inwardPhasePullback_apply_of_mem _ _ _ z (hm hz)]
                exact core_zero_mode_reconstruct _ _ _ _ _ hzero]
            simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
            congr 1
            unfold G jointResidualRepresentative
            dsimp only
            rw [show i - 2 + 2 = i by omega]
            exact ((Lres u k i).representative_apply ⟨z.2, hm hz⟩ 0).symm
          have hGsm : ContDiffOn ℝ l (fun z : InwardPhasePoint ↦ G z.2) s :=
            (hG.comp contDiffOn_snd hm).of_le (by simp)
          rw [iteratedFDerivWithin_congr heq hx l,
            iteratedFDerivWithin_const_smul_apply (hGsm x hx) hs hx,
            norm_smul, Real.norm_of_nonneg (pow_nonneg he₀.le _)]
          have hjoint : ‖iteratedFDerivWithin ℝ l G (profileDomain (a u)) x.2‖ ≤
              Bres * ε u ^ q :=
            hres ⟨l, Nat.lt_succ_of_le (hl.trans hn)⟩ u
              ⟨he₀, he.2.trans_le (min_le_right _ _)⟩ hal hrnd k κ y hy (i - 2) (by omega)
          exact (mul_le_mul_of_nonneg_left ((core_snd_jet hs hm hx hG l).trans hjoint)
            (pow_nonneg he₀.le _)).trans
              (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he₀.le he₁))
      have hfj (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l f s x‖ ≤ (Cret * (Bres * ε u ^ q)) * T u ^ l := by
        have h := core_retained_jet hs hx m l v' R' (by positivity)
          (mul_nonneg hBres (pow_nonneg he₀.le _)) hT
          (fun i ↦ (hv' i).of_le (by simp)) (fun i ↦ (hR' i).of_le (by simp))
          (fun i hi k hk ↦ hv'j i hi k (hk.trans hl))
          (fun i hi k hk ↦ hR'j i hi k (hk.trans hl))
        refine h.trans ?_
        dsimp only [Cret]
        have hp : (2 : ℝ) ^ l ≤ 2 ^ n.val := pow_le_pow_right₀ (by norm_num) hl
        gcongr
      have hret := hdiv hs hx hf hg hgne (hglow x hx) (hgj x hx).1
        (show 0 ≤ Cret * (Bres * ε u ^ q) by dsimp [Cret]; positivity)
        hT hfj (hgj x hx).2
      let qi (i : ℕ) (z : InwardPhasePoint) := φ u z ((Q u k).coeff i)
      let tail (z : InwardPhasePoint) :=
        ((∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z) / g z) / (ε u : ℂ) ^ 2
      have htail' := (htail hs qi v m Lq Lv (W u) he₀ hBq hBv hT hW hsmall'
        (fun i _ ↦ (hqsm i).of_le (by simp)) (fun i _ ↦ hvsm' i)
        (fun z hz l hl i _ ↦ (hcoeff z hz l (hl.trans hn) i).1)
        (fun z hz l hl i _ ↦ hvj z hz l hl i) x hx).2
      have htailScale := hR n m (hmR n) he₀ he₁ (hD₁ u) (hκ₀ x hx) hDpow hκ
        (zero_le_one.trans hT) (show T u ≤ T₀ * ε u ^ (-(1 : ℝ)) by
          rw [Real.rpow_neg he₀.le, Real.rpow_one, ← div_eq_mul_inv]
          exact hTscale)
      have htailBound :
          ‖iteratedFDerivWithin ℝ n.val tail s x‖ ≤
            (Ct * Lq * Bq * (3 ^ (m + 6) * T₀ ^ n.val)) * ε u ^ accuracy := by
        refine htail'.trans ?_
        calc
          _ = (Ct * Lq * Bq) * (W u x ^ 6 * (ε u * W u x) ^ m * T u ^ n.val) := by ring
          _ ≤ (Ct * Lq * Bq) * (3 ^ (m + 6) * T₀ ^ n.val * ε u ^ accuracy) :=
            mul_le_mul_of_nonneg_left htailScale (by positivity)
          _ = _ := by ring
      have hretBound : ‖iteratedFDerivWithin ℝ n.val (fun z ↦ f z / g z) s x‖ ≤
          (Cd * (Cret * Bres) * T₀ ^ n.val) * ε u ^ accuracy := by
        refine hret.trans ?_
        calc
          _ = (Cd * (Cret * Bres)) * (ε u ^ q * T u ^ n.val) := by ring
          _ ≤ (Cd * (Cret * Bres)) * (T₀ ^ n.val * ε u ^ accuracy) :=
            mul_le_mul_of_nonneg_left (core_scaled_rpow he₀ he₁ hT hT₀ hTscale hn hq)
              (by dsimp [Cret]; positivity)
          _ = _ := by ring
      have htailSm : ContDiffOn ℝ n.val tail s := by
        have hsum : ContDiffOn ℝ n.val
            (fun z ↦ ∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z) s :=
          ContDiffOn.sum fun i _ ↦ ((hqsm i).of_le (by simp :
            (n.val : ℕ∞ω) ≤ ∞)).const_smul (ε u ^ i)
        simpa only [tail, div_eq_mul_inv, Pi.inv_apply] using (hsum.mul (hg.inv hgne)).mul
          (contDiffOn_const (c := ((ε u : ℂ) ^ 2)⁻¹))
      have hretSm : ContDiffOn ℝ n.val (fun z ↦ f z / g z) s := by
        simpa only [div_eq_mul_inv, Pi.inv_apply] using hf.mul (hg.inv hgne)
      have hsplit : EqOn (flat u k) (fun z ↦ tail z + f z / g z) s := by
        intro z hz
        have hE := inwardScaledFlatResidual_eq_div_numerator K (O u) (kappa (a u))
          (bg u) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u) (φ u z) (ε u)
          (kappa_mul_inward_profile_background (ha₀ u))
          (by rw [hge']; exact hgne z hz)
        have hE' : flat u k z = (layerPolynomialEval (φ u z) (ε u) (Q u k) / g z) /
            (ε u : ℂ) ^ 2 := by
          unfold flat
          rw [hE, hge']
        have hpoly : Q u k = profilePolynomial (m + 2) (Q u k).coeff +
            ∑ i ∈ Finset.Ico (m + 2) Lq, monomial i ((Q u k).coeff i) := by
          apply AddMonoidAlgebra.ext
          apply Finsupp.ext
          intro i
          rw [coeff_add, coeff_profilePolynomial, finsetSum_coeff]
          by_cases hi : i ∈ Finset.Ico (m + 2) Lq
          · rw [Finset.sum_eq_single_of_mem i hi (fun l _ hl ↦ coeff_monomial_of_ne _ (Ne.symm hl)),
              coeff_monomial_same, ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_add]
          · have hsum : (∑ l ∈ Finset.Ico (m + 2) Lq, (monomial l ((Q u k).coeff l)).coeff i) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ coeff_monomial_of_ne _ ?_
              intro he
              exact hi (he.symm ▸ hl)
            rw [hsum, add_zero]
            split
            · rfl
            · exact hLq u r hrM k i (by
                by_contra hn
                exact hi (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        rw [hE']
        conv_lhs => rw [hpoly, map_add, htrunc, retained_eval_core, map_sum]
        have heval : (∑ i ∈ Finset.Ico (m + 2) Lq,
            layerPolynomialEval (φ u z) (ε u) (monomial i ((Q u k).coeff i))) =
            ∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [layerPolynomialEval, coe_eval₂RingHom, eval₂_monomial, qi,
            Complex.real_smul, Complex.ofReal_pow, mul_comm]
        rw [heval]
        change (((ε u : ℂ) ^ 2 * f z + _) / g z) / (ε u : ℂ) ^ 2 =
          (_ / g z) / (ε u : ℂ) ^ 2 + f z / g z
        have hεc : (ε u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he₀.ne'
        field_simp [hεc, hgne z hz]
        ring
      refine ⟨(htailSm.add hretSm).congr hsplit, ?_⟩
      change ‖iteratedFDerivWithin ℝ n.val (flat u k) s x‖ ≤ _
      rw [iteratedFDerivWithin_congr hsplit hx n.val,
        fun_iteratedFDerivWithin_add_apply (htailSm x hx) (hretSm x hx) hs hx]
      exact (norm_add_le _ _).trans ((add_le_add htailBound hretBound).trans_eq (by ring))
    · intro n C C' η η' hC hη h u he hal hrnd k t κ y hκ hy
      obtain ⟨hsm, hj⟩ := h u ⟨he.1, he.2.trans_le hη⟩ hal hrnd k t κ y hκ hy
      exact ⟨hsm, hj.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg he.1.le _))⟩
  obtain ⟨C, hC, η, hη, hcomplex⟩ := hcomplex
  refine ⟨C, hC, min η 1, lt_min hη zero_lt_one, ?_⟩
  intro u he hal hrnd k t κ y hκ hy n hn
  obtain ⟨hsm, hj⟩ := hcomplex ⟨n, Nat.lt_succ_of_le hn⟩ u
    ⟨he.1, he.2.trans_le (min_le_left _ _)⟩ hal hrnd k t κ y hκ hy
  let s := slab u
  let x := point u k t κ y
  have hx : x ∈ s := ⟨mem_univ _, ⟨κ.property, hκ⟩, mem_univ _⟩
  have he₁ : ε u ≤ 1 := he.2.le.trans (min_le_right _ _)
  have hrad : (1 : ℝ) ≤ ε u ^ (-(1 / 32 : ℝ)) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos he.1 he₁ (by norm_num : -(1 / 32 : ℝ) ≤ 0)
  have hbc : a u < 2 * ε u ^ (-(1 / 32 : ℝ)) := by linarith only [(ha u).2, hrad]
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ)
  have hHzero (i : ℕ) (z : profileDomain (a u)) (w : WaveLattice) (hw : w ≠ 0) :
      H u r k i z w = 0 := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ z hw
    · exact SlowProfile.zero_apply z w
  have hHsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (H u r k i z) := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_conjSymmetric _ _ _ _ _ z
    · intro w
      simp only [SlowProfile.zero_apply, map_zero]
  have hFsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (F u r k i z) := by
    unfold F truncateProfile
    split
    · exact ((hstage u k).regular i).2 z
    · intro w
      simp only [SlowProfile.zero_apply, map_zero]
  have hGsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (Gb u i z) := by
    intro w
    by_cases hw : w = 0
    · subst w
      simp only [neg_zero, Gb, radialPotentialCoeff_apply, latticeDelta, ite_true, mul_one,
        Complex.conj_ofReal]
    · simp only [Gb, radialPotentialCoeff_apply, latticeDelta, ite_eq_right hw,
        ite_eq_right (neg_ne_zero.mpr hw), mul_zero, map_zero]
  have hreal (i : ℕ) (z : profileDomain (a u)) :
      LatticeConjSymmetric (profilePotential (F u r k) (H u r k) (Gb u) i z) := by
    intro w
    simp only [profilePotential, SlowProfile.add_apply, (hFsym i z) w,
      (hGsym i z) w, (hHsym i z) w, map_add]
  have hfastZero (i : ℕ) : (O u).fast (Gb u i + H u r k i) = 0 := by
    ext z w
    change fastDirectionalDerivation A.d 0 1 (Gb u i + H u r k i) z w = 0
    rw [fastDirectionalDerivation_apply]
    by_cases hw : w = 0
    · subst w
      simp [latticeCharDerivativeMultiplier, quadValue]
    · simp only [SlowProfile.add_apply, Gb, radialPotentialCoeff_apply, latticeDelta,
        ite_eq_right hw, hHzero i z w hw, mul_zero, add_zero]
  let G := inwardPlanarPotential K A.P A.d Λ (ε u) (F u r k) (H u r k) (Gb u)
  have heq : EqOn (inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G)
      (Complex.reCLM ∘ flat u k) s := by
    intro z hz
    have hz' : z ∈ inwardPlanarDomain (a u) := ⟨hz.1, hz.2.1.1, hz.2.2⟩
    have hφ : φ u z = inwardPlanarReconstruct A.P A.d Λ (ε u) z hz' := by
      ext f
      change inwardPhasePullback (a u) A.P A.d Λ (ε u) z f =
        inwardPlanarReconstruct A.P A.d Λ (ε u) z hz' f
      rw [inwardPhasePullback_apply_of_mem _ _ _ z ⟨hz.2.1.1, hz.2.2⟩]
      simp only [inwardPlanarReconstruct, inwardPlanarTrace, div_eq_mul_inv,
        mul_comm ((ε u)⁻¹)]
    change _ = (inwardScaledFlatResidual K (O u) (kappa (a u)) (bg u) (ell (a u) ℓ)
      (F u r k) (H u r k) (Gb u) (φ u z) (ε u) / (ε u : ℂ) ^ 2).re
    rw [hφ, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact (inwardScaledFlatResidual_re_div_eq_inwardPlanarModelResidual (ha₀ u) he.1.ne'
      K A.P A.d Λ ℓ (F u r k) (H u r k) (Gb u) hfastZero hreal z hz').symm
  change ‖iteratedFDerivWithin ℝ n (inwardPlanarModelResidual (a u) (ε u ^ 2 * ℓ) G) s x‖ ≤ _
  rw [iteratedFDerivWithin_congr heq hx n]
  have hnorm : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one (fun z ↦ by
      simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z)
  exact (Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hsm x hx) hs hx le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hj)

end InwardSequenceStage

end

end NLW
