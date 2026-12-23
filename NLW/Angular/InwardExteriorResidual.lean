module

public import NLW.Angular.InwardExteriorHeat
public import NLW.Angular.InwardSphereExterior
public import NLW.Angular.InwardScaledTransfer

import all NLW.Angular.InwardSpherePatch

import NLW.Acoustic.PolynomialJets
import NLW.Acoustic.ParameterRange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mixed physical residual comparison for the inward exterior -/

public section

open Set Filter Metric
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

open AcousticJetParameters

private abbrev ComparisonPoint := Base × Base × (Fin 14 → ℝ)

private def comparisonOpen : Set ComparisonPoint :=
  {z | z.1.1 0 ≠ 0 ∧ z.2.1.1 0 ≠ 0}

private def comparisonWeight (z : ComparisonPoint) : ℝ :=
  max (max 1 ‖z‖) (max |(z.1.1 0)⁻¹| |(z.2.1.1 0)⁻¹|)

private def modelVariation (z : ComparisonPoint) : ℝ :=
  let q := z.1
  let p := z.2.1
  let v := z.2.2
  v 2 + (q.2.2.1 - (q.1 0)⁻¹) * v 1 +
    v 0 * (q.1 0)⁻¹ * (p.1 0)⁻¹ * p.1 1 +
    (v 11 + v 13) * (1 / 2) + q.2.2.2 * v 0

private theorem isOpen_comparisonOpen : IsOpen comparisonOpen := by
  have hc : Continuous (fun z : ComparisonPoint ↦ z.1.1 0) := by fun_prop
  have hd : Continuous (fun z : ComparisonPoint ↦ z.2.1.1 0) := by fun_prop
  exact (isClosed_singleton.isOpen_compl.preimage hc).inter
    (isClosed_singleton.isOpen_compl.preimage hd)

private theorem polynomial_jets_modelVariation :
    polynomial_jets comparisonOpen comparisonOpen comparisonWeight modelVariation := by
  let U := comparisonOpen
  have hU := isOpen_comparisonOpen
  have hw (z : ComparisonPoint) (_ : z ∈ U) : 1 ≤ comparisonWeight z :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hsize (z : ComparisonPoint) (_ : z ∈ U) : ‖z‖ ≤ comparisonWeight z :=
    (le_max_right _ _).trans (le_max_left _ _)
  let coord (L : ComparisonPoint →L[ℝ] ℝ) := polynomial_jets.of_clm (U := U) L hw hsize
  let fst := ContinuousLinearMap.fst ℝ Base (Base × (Fin 14 → ℝ))
  let snd := ContinuousLinearMap.snd ℝ Base (Base × (Fin 14 → ℝ))
  let p := (ContinuousLinearMap.fst ℝ Base (Fin 14 → ℝ)).comp snd
  let v := (ContinuousLinearMap.snd ℝ Base (Fin 14 → ℝ)).comp snd
  let j := ContinuousLinearMap.fst ℝ (Fin 14 → ℝ) (ℝ × ℝ × ℝ)
  let qk := (ContinuousLinearMap.snd ℝ (Fin 14 → ℝ) (ℝ × ℝ × ℝ)).comp fst
  let kd := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp qk
  let ev (i : Fin 14) : (Fin 14 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hq (i : Fin 14) : polynomial_jets U U comparisonWeight (fun z => z.1.1 i) :=
    coord ((ev i).comp (j.comp fst))
  have hp (i : Fin 14) : polynomial_jets U U comparisonWeight (fun z => z.2.1.1 i) :=
    coord ((ev i).comp (j.comp p))
  have hv (i : Fin 14) : polynomial_jets U U comparisonWeight (fun z => z.2.2 i) :=
    coord ((ev i).comp v)
  have hk : polynomial_jets U U comparisonWeight (fun z => z.1.2.2.1) :=
    coord ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp kd)
  have hd : polynomial_jets U U comparisonWeight (fun z => z.1.2.2.2) :=
    coord ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp kd)
  have hqi := (hq 0).inv (fun _ hz => hz.1)
    (polynomial_bound.of_le hw 1 1 (fun z _ => by
      have h : |(z.1.1 0)⁻¹| ≤ comparisonWeight z :=
        (le_max_left _ _).trans (le_max_right _ _)
      simpa only [one_mul, pow_one] using h))
    hU Subset.rfl hw
  have hpi := (hp 0).inv (fun _ hz => hz.2)
    (polynomial_bound.of_le hw 1 1 (fun z _ => by
      have h : |(z.2.1.1 0)⁻¹| ≤ comparisonWeight z :=
        (le_max_right _ _).trans (le_max_right _ _)
      simpa only [one_mul, pow_one] using h))
    hU Subset.rfl hw
  have hradial := (hk.sub hqi hU Subset.rfl hw).mul (hv 1) hU Subset.rfl hw
  have hrecip := (((hv 0).mul hqi hU Subset.rfl hw).mul hpi hU Subset.rfl hw).mul
    (hp 1) hU Subset.rfl hw
  have hlap := ((hv 11).add (hv 13) hU Subset.rfl hw).mul
    (polynomial_jets.const (1 / 2)) hU Subset.rfl hw
  exact ((((hv 2).add hradial hU Subset.rfl hw).add hrecip hU Subset.rfl hw).add
    hlap hU Subset.rfl hw).add (hd.mul (hv 0) hU Subset.rfl hw) hU Subset.rfl hw

private theorem model_difference_eq_variation (q p : Base) (v : Fin 14 → ℝ) (w : ℝ)
    (hq : q.1 0 ≠ 0) (hp : p.1 0 ≠ 0) (hpar : q.2 = p.2)
    (hv : ∀ i, q.1 i - p.1 i = w * v i) :
    modelRhs (withAlpha 0 q) - modelRhs (withAlpha 0 p) = w * modelVariation (q, p, v) := by
  have hκ := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) hpar
  have hδ := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) hpar
  have hL := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.1) hpar
  have hdrift := inward_radial_drift_sub (κ := q.2.2.1) (Rκ := q.1 1) (Sκ := p.1 1) hq hp
  simp only [modelRhs, withAlpha, ScaledAcousticJet.modelRhs, ScaledAcousticJet.ofTuple,
    ScaledAcousticJet.lapG, modelVariation] at *
  rw [← hκ, ← hδ, ← hL]
  calc
    _ = (q.1 2 - p.1 2) + ((q.2.2.1 - 1 / q.1 0) * (q.1 1 - p.1 1) +
        (q.1 0 - p.1 0) / (q.1 0 * p.1 0) * p.1 1) +
        ((q.1 11 - p.1 11) + (q.1 13 - p.1 13)) / 2 +
        q.2.2.2 * (q.1 0 - p.1 0) := by rw [← hdrift]; ring
    _ = _ := by simp only [hv, div_eq_mul_inv, mul_inv_rev, one_mul]; ring

/-- Changing the physical model jet changes the mixed model residual by its
jet difference times a polynomial in the two jet and reciprocal budgets. -/
theorem exists_norm_iteratedFDerivWithin_inward_model_sub_le (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {q p : E → Base} {B w : ℝ},
        UniqueDiffOn ℝ s → x ∈ s → ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ p s →
        (∀ y ∈ s, (q y).2 = (p y).2) →
        (∀ y ∈ s, (q y).1 0 ≠ 0 ∧ (p y).1 0 ≠ 0) →
        1 ≤ B → 0 < w → |((q x).1 0)⁻¹| ≤ B → |((p x).1 0)⁻¹| ≤ B →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i p s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y ↦ (q y).1 - (p y).1) s x‖ ≤ w) →
        ‖iteratedFDerivWithin ℝ n (fun y ↦
          modelRhs (withAlpha 0 (q y)) - modelRhs (withAlpha 0 (p y))) s x‖ ≤
          C * B ^ b * w := by
  classical
  choose K m hK hk using polynomial_jets_modelVariation.bound
  let A := ∑ i ∈ Finset.range (n + 1), K i
  let b := (Finset.range (n + 1)).sup m
  have hKA {i : ℕ} (hi : i ≤ n) : K i ≤ A :=
    Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hK j))
      (Finset.mem_range_succ_iff.mpr hi)
  have hA := (hK 0).trans (hKA (Nat.zero_le n))
  refine ⟨(n.factorial : ℝ) * A, b + n,
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) hA, ?_⟩
  intro E _ _ s x q p B w hs hx hq hp hpar hne hB hw hqr hpr hqj hpj hj
  let v : E → (Fin 14 → ℝ) := w⁻¹ • (fun y ↦ (q y).1 - (p y).1)
  let g : E → ComparisonPoint := fun y ↦ (q y, p y, v y)
  have hv₀ : ContDiffOn ℝ ∞ (fun y ↦ (q y).1 - (p y).1) s := hq.fst.sub hp.fst
  have hv : ContDiffOn ℝ ∞ v s := by
    change ContDiffOn ℝ ∞ (fun y ↦ w⁻¹ • ((q y).1 - (p y).1)) s
    exact hv₀.const_smul w⁻¹
  have hg : ContDiffOn ℝ ∞ g s := hq.prodMk (hp.prodMk hv)
  have hmap : MapsTo g s comparisonOpen := fun y hy ↦ hne y hy
  have hvj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i v s x‖ ≤ 1 := by
    change ‖iteratedFDerivWithin ℝ i (w⁻¹ • _) s x‖ ≤ 1
    rw [iteratedFDerivWithin_const_smul_apply ((hv₀ x hx).of_le (by simp)) hs hx,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    exact (mul_le_mul_of_nonneg_left (hj i hi) (inv_nonneg.mpr hw.le)).trans_eq
      (inv_mul_cancel₀ hw.ne')
  have hgj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i g s x‖ ≤ B := by
    change ‖iteratedFDerivWithin ℝ i (fun y ↦ (q y, p y, v y)) s x‖ ≤ B
    rw [iteratedFDerivWithin_prodMk (hq x hx) ((hp.prodMk hv) x hx) hs hx (by simp),
      ContinuousMultilinearMap.opNorm_prod,
      iteratedFDerivWithin_prodMk (hp x hx) (hv x hx) hs hx (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le (hqj i hi) (max_le (hpj i hi) ((hvj i hi).trans hB))
  have hweight : comparisonWeight (g x) ≤ B := by
    apply max_le (max_le hB _) (max_le hqr hpr)
    simpa only [norm_iteratedFDerivWithin_zero] using hgj 0 (Nat.zero_le n)
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i modelVariation comparisonOpen (g x)‖ ≤ A * B ^ b := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_comparisonOpen (hmap hx)]
    have hw₀ : 0 ≤ comparisonWeight (g x) :=
      (zero_le_one.trans (le_max_left 1 _)).trans (le_max_left _ _)
    refine (hk i _ (hmap hx)).trans
      (mul_le_mul (hKA hi) ((pow_le_pow_left₀ hw₀ hweight _).trans ?_)
        (pow_nonneg hw₀ _) (zero_le_one.trans hA))
    exact pow_le_pow_right₀ hB (Finset.le_sup (f := m) (Finset.mem_range_succ_iff.mpr hi))
  have hcomp := norm_iteratedFDerivWithin_comp_le polynomial_jets_modelVariation.contDiffOn hg
    (n := n) (by simp : (n : ℕ∞ω) ≤ ∞) isOpen_comparisonOpen.uniqueDiffOn hs hmap hx houter
    (fun i hi hin => (hgj i hin).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ i by omega)))
  have heq : EqOn (fun y ↦ modelRhs (withAlpha 0 (q y)) - modelRhs (withAlpha 0 (p y)))
      (w • (modelVariation ∘ g)) s := by
    intro y hy
    apply model_difference_eq_variation _ _ _ _ (hne y hy).1 (hne y hy).2 (hpar y hy)
    intro i
    change _ = w * (w⁻¹ * ((q y).1 i - (p y).1 i))
    rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  rw [iteratedFDerivWithin_congr heq hx,
    iteratedFDerivWithin_const_smul_apply
      (((polynomial_jets_modelVariation.contDiffOn.comp hg hmap) x hx).of_le (by simp)) hs hx,
    norm_smul, Real.norm_of_nonneg hw.le]
  refine (mul_le_mul_of_nonneg_left hcomp hw.le).trans_eq ?_
  rw [pow_add]
  ring


private theorem inward_parameters_model_eq {E : Type} {J L δ : ℝ}
    {F : ℝ × ℝ × Space → ℝ} {t κ : E → ℝ} {y : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {z : E}
    (he : e z 0 = (y z : Space)) (hF : ContDiffAt ℝ 2 F (t z, κ z, (y z : Space))) :
    modelRhs (withAlpha 0 (inwardAcousticParameters J L δ F t κ y e z)) =
      acousticModelGraphRhs J L δ F (t z) (κ z) (y z) := by
  have h := scaledAcousticGraphJet_modelRhs_eq he hF (J := J) (L := L) (δ := δ)
  unfold modelRhs withAlpha inwardAcousticParameters
  dsimp only
  generalize scaledAcousticGraphJet J F (t z) (κ z) (y z) (e z) = j at *
  cases j
  exact h

private theorem contDiffOn_inward_withAlpha {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {q : E → Base} (hq : ContDiffOn ℝ ∞ q s) (α : ℝ) :
    ContDiffOn ℝ ∞ (withAlpha α ∘ q) s :=
  hq.fst.prodMk (hq.snd.fst.prodMk (hq.snd.snd.fst.prodMk
    (hq.snd.snd.snd.prodMk contDiffOn_const)))

private theorem exists_norm_iteratedFDerivWithin_scaled_sub_slow_parameters (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {α B w : ℝ} {q p : E → Base},
        UniqueDiffOn ℝ s → x ∈ s → ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ p s →
        (∀ z ∈ s, (q z).2 = (p z).2) →
        (∀ z ∈ s, withAlpha α (q z) ∈ nondegenerateDomain) →
        (∀ z ∈ s, (p z).1 0 ≠ 0) →
        1 ≤ B → 0 < w → |α| ≤ (16 * B ^ 4)⁻¹ →
        ‖withAlpha α (q x)‖ ≤ B → B⁻¹ ≤ |(q x).1 0| → |((p x).1 0)⁻¹| ≤ B →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i p s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (q z).1 - (p z).1) s x‖ ≤ w) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          scaledRhs (withAlpha α (q z)) - modelRhs (withAlpha 0 (p z))) s x‖ ≤
          C * B ^ b * (|α| + w) := by
  obtain ⟨C, b, hC, hc⟩ := exists_norm_iteratedFDerivWithin_acoustic_rhsDifference_le n
  obtain ⟨D, d, hD, hd⟩ := exists_norm_iteratedFDerivWithin_inward_model_sub_le n
  refine ⟨max C D, max b d, hC.trans (le_max_left _ _), ?_⟩
  intro E _ _ s x α B w q p hs hx hq hp hpar hqdom hpne hB hw hα hsize hRq hRp hqj hpj hj
  have hf := hc hs hx hq hqdom hB hsize hRq hα (fun i _ hi ↦ hqj i hi)
  have hqne (z : E) (hz : z ∈ s) : (q z).1 0 ≠ 0 := (hqdom z hz).1
  have hm := hd hs hx hq hp hpar (fun z hz ↦ ⟨hqne z hz, hpne z hz⟩) hB hw
    (reciprocal_denominator_bounds hB hsize hRq hα).2.1 hRp hqj hpj hj
  let f := rhsDifference α ∘ q
  let g := fun z ↦ modelRhs (withAlpha 0 (q z)) - modelRhs (withAlpha 0 (p z))
  have hdiff : ContDiffOn ℝ ∞ f s :=
    (contDiffOn_scaledRhs.sub contDiffOn_modelRhs).comp
      (contDiffOn_inward_withAlpha hq α) hqdom
  have hmodel : ContDiffOn ℝ ∞ g s :=
    (contDiffOn_modelRhs.comp (contDiffOn_inward_withAlpha hq 0)
      (fun z hz ↦ mem_nondegenerateDomain_zero (hqne z hz))).sub
      (contDiffOn_modelRhs.comp (contDiffOn_inward_withAlpha hp 0)
      (fun z hz ↦ mem_nondegenerateDomain_zero (hpne z hz)))
  have heq : (fun z ↦ scaledRhs (withAlpha α (q z)) - modelRhs (withAlpha 0 (p z))) = f + g := by
    funext z
    change _ = (_ - modelRhs (withAlpha 0 (q z))) +
      (modelRhs (withAlpha 0 (q z)) - _)
    exact (sub_add_sub_cancel _ _ _).symm
  rw [heq, iteratedFDerivWithin_add_apply ((hdiff x hx).of_le (by simp))
    ((hmodel x hx).of_le (by simp)) hs hx]
  refine (norm_add_le _ _).trans ((add_le_add hf hm).trans ?_)
  rw [mul_add]
  apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (by positivity)
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hB (le_max_left _ _))
      (by positivity) (zero_le_one.trans (hC.trans (le_max_left _ _)))
  · exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hB (le_max_right _ _))
      (by positivity) (zero_le_one.trans (hD.trans (le_max_right _ _)))

private theorem inward_parameters_scaled_eq {E : Type} {α L δ : ℝ}
    {F : ℝ × ℝ × Space → ℝ} {t κ : E → ℝ} {y : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {z : E}
    (he : e z 0 = (y z : Space)) (hF : ContDiffAt ℝ 2 F (t z, κ z, (y z : Space)))
    (hdom : withAlpha α (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ F t κ y e z) ∈ nondegenerateDomain) :
    scaledRhs (withAlpha α (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ F t κ y e z)) = scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) := by
  let q := inwardAcousticParameters (nullSphereRadius (α * L)) L δ F t κ y e z
  let H := acousticModelGraphRhs (nullSphereRadius (α * L)) L δ F (t z) (κ z) (y z)
  have hmodel : modelRhs (withAlpha α q) = H :=
    (show modelRhs (withAlpha α q) = modelRhs (withAlpha 0 q) from rfl).trans
      (inward_parameters_model_eq he hF)
  have h := inward_acoustic_rhsDifference_eq he hF hdom
  change scaledRhs (withAlpha α q) - modelRhs (withAlpha α q) = _ - H at h
  rw [hmodel] at h
  exact sub_left_injective h

private theorem inward_parameters_radial_eq {E : Type} (J L δ : ℝ)
    (F : ℝ × ℝ × Space → ℝ) (t κ : E → ℝ) (y : E → UnitSphere)
    (e : E → OrthonormalBasis (Fin 3) ℝ Space) (z : E) :
    (inwardAcousticParameters J L δ F t κ y e z).1 0 =
      phaseGraphRadial F (t z, κ z, (y z : Space)) := rfl

private theorem inward_parameters_tail_eq {E : Type} (J L δ : ℝ)
    (F H : ℝ × ℝ × Space → ℝ) (t κ : E → ℝ) (y : E → UnitSphere)
    (e : E → OrthonormalBasis (Fin 3) ℝ Space) (z : E) :
    (inwardAcousticParameters J L δ F t κ y e z).2 =
      (inwardAcousticParameters J L δ H t κ y e z).2 := rfl

/-- Compare the actual scaled physical residual with the exact slow model on
the same parametrization. The geometric scaling and the fast jet difference
both enter linearly, with a polynomial loss in the physical jet budget. -/
theorem exists_norm_iteratedFDerivWithin_inward_physical_sub_slow_le (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {α L δ B w : ℝ} {F H : ℝ × ℝ × Space → ℝ}
        {t κ : E → ℝ} {y : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let J := nullSphereRadius (α * L)
        let q := inwardAcousticParameters J L δ F t κ y e
        let p := inwardAcousticParameters J L δ H t κ y e
        UniqueDiffOn ℝ s → x ∈ s → (∀ z ∈ s, e z 0 = (y z : Space)) →
        (∀ z ∈ s, ContDiffAt ℝ 2 F (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, ContDiffAt ℝ 2 H (t z, κ z, (y z : Space))) →
        ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ p s →
        1 ≤ B → 0 < w → |α| ≤ (16 * B ^ 4)⁻¹ →
        (∀ z ∈ s, ‖withAlpha α (q z)‖ ≤ B) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial F (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial H (t z, κ z, (y z : Space))) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i p s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (q z).1 - (p z).1) s x‖ ≤ w) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) -
          acousticModelGraphRhs J L δ H (t z) (κ z) (y z)) s x‖ ≤
          C * B ^ b * (|α| + w) := by
  obtain ⟨C, b, hC, hb⟩ := exists_norm_iteratedFDerivWithin_scaled_sub_slow_parameters n
  refine ⟨C, b, hC, ?_⟩
  intro E _ _ s x α L δ B w F H t κ y e J q p hs hx he hF hH hq hp hB hw hα
    hsize hRf hRh hqj hpj hj
  have hB₀ := zero_lt_one.trans_le hB
  have hqrad (z : E) : (q z).1 0 = phaseGraphRadial F (t z, κ z, (y z : Space)) :=
    inward_parameters_radial_eq J L δ F t κ y e z
  have hprad (z : E) : (p z).1 0 = phaseGraphRadial H (t z, κ z, (y z : Space)) :=
    inward_parameters_radial_eq J L δ H t κ y e z
  have hpLower (z : E) (hz : z ∈ s) : B⁻¹ ≤ (p z).1 0 := by
    rw [hprad]
    exact hRh z hz
  have hp₀ (z : E) (hz : z ∈ s) : 0 < (p z).1 0 :=
    (inv_pos.mpr hB₀).trans_le (hpLower z hz)
  have hqabs (z : E) (hz : z ∈ s) : B⁻¹ ≤ |(q z).1 0| := by
    rw [hqrad]
    exact (hRf z hz).trans (le_abs_self _)
  have hdom (z : E) (hz : z ∈ s) : withAlpha α (q z) ∈ nondegenerateDomain :=
    (reciprocal_denominator_bounds hB (hsize z hz) (hqabs z hz) hα).1
  have hprec : |((p x).1 0)⁻¹| ≤ B := by
    rw [abs_of_pos (inv_pos.mpr (hp₀ x hx))]
    exact (inv_le_comm₀ (hp₀ x hx) hB₀).mpr (hpLower x hx)
  have h := hb hs hx hq hp (fun z _ ↦ inward_parameters_tail_eq J L δ F H t κ y e z) hdom (fun z hz ↦ (hp₀ z hz).ne')
    hB hw hα (hsize x hx) (hqabs x hx) hprec hqj hpj hj
  have heq : EqOn
      (fun z ↦ scaledRhs (withAlpha α (q z)) - modelRhs (withAlpha 0 (p z)))
      (fun z ↦ scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) -
        acousticModelGraphRhs J L δ H (t z) (κ z) (y z)) s := by
    intro z hz
    exact congrArg₂ (· - ·) (inward_parameters_scaled_eq (he z hz) (hF z hz) (hdom z hz))
      (inward_parameters_model_eq (he z hz) (hH z hz))
  rw [← iteratedFDerivWithin_congr heq hx n]
  exact h

/-- The radial taper and phase evaluation carry the existing rapid physical
difference jets into mixed jets of the two actual tapered potentials. Only the
difference is multiplied by cutoff derivatives. The two radial backgrounds
cancel identically. -/
theorem norm_iteratedFDerivWithin_inward_tapered_difference_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    {a J K B w : ℝ} {f h : InwardSpherePoint → ℝ} {Gb : ℝ → ℝ}
    {g : E → InwardSpherePoint} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hg : ContDiffOn ℝ ∞ g s) (hmap : MapsTo g s (inwardSphereDomain a))
    (hfh : ContDiffOn ℝ ∞ (fun z ↦
      f (inwardSphereUnitCoordinates J z) - h (inwardSphereUnitCoordinates J z))
      (inwardSphereDomain a))
    (hB : 1 ≤ B) (hw : 0 ≤ w)
    (hgj : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDerivWithin ℝ j g s x‖ ≤ B ^ j)
    (hχj : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j
      (fun z ↦ inwardRadialCutoff ((g z).1 / K)) s x‖ ≤ B)
    (hj : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (fun z ↦
      f (inwardSphereUnitCoordinates J z) - h (inwardSphereUnitCoordinates J z))
      (inwardSphereDomain a) (g x)‖ ≤ w) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦
      inwardTaperedGraph K Gb f (inwardSphereUnitCoordinates J (g z)) -
      inwardTaperedGraph K Gb h (inwardSphereUnitCoordinates J (g z))) s x‖ ≤
      2 ^ n * (n.factorial : ℝ) * B ^ (n + 1) * w := by
  let χ z := inwardRadialCutoff ((g z).1 / K)
  let F z := f (inwardSphereUnitCoordinates J z) - h (inwardSphereUnitCoordinates J z)
  have hχ : ContDiffOn ℝ ∞ χ s := contDiff_inwardRadialCutoff.comp_contDiffOn (hg.fst.div_const K)
  have hD (j : ℕ) (hjₙ : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (F ∘ g) s x‖ ≤ (n.factorial : ℝ) * w * B ^ n := by
    refine (norm_iteratedFDerivWithin_comp_le hfh hg (n := j) (by simp)
      (uniqueDiffOn_inwardSphereDomain a) hs hmap hx
      (fun i hi ↦ hj i (hi.trans hjₙ)) (fun i hi hik ↦ hgj i hi (hik.trans hjₙ))).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hjₙ)) hw)
      (pow_le_pow_right₀ hB hjₙ) (by positivity) (by positivity)
  have heq : (fun z ↦ inwardTaperedGraph K Gb f (inwardSphereUnitCoordinates J (g z)) -
      inwardTaperedGraph K Gb h (inwardSphereUnitCoordinates J (g z))) =
      fun z ↦ χ z * F (g z) := by
    funext z
    simp only [inwardTaperedGraph, inwardSphereUnitCoordinates, χ, F, mul_sub,
      add_sub_add_left_eq_sub]
  rw [heq]
  refine (norm_iteratedFDerivWithin_mul_le hχ (hfh.comp hg hmap) hs hx (n := n)
    (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (B * ((n.factorial : ℝ) * w * B ^ n)) := by
      apply Finset.sum_le_sum
      intro j hj'
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hχj j (Finset.mem_range_succ_iff.mp hj'))
        (hD (n - j) (Nat.sub_le _ _)) (norm_nonneg _) (zero_le_one.trans hB))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ]
      ring

/-- Small physical differential jets imply small differences in the acoustic
jet coordinates, including the curvature correction to the angular Hessian. -/
theorem norm_iteratedFDerivWithin_inwardAcousticParameters_sub_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ}
    {J L δ B w : ℝ} {F H : ℝ × ℝ × Space → ℝ} {t κ : E → ℝ} {y : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (ht : ContDiffOn ℝ ∞ t s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hy : ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s)
    (he : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s)
    (hB : 1 ≤ B) (hw : 0 < w) (hJ : |J⁻¹| ≤ B)
    (hd : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦
      inwardPhysicalDifferential J (F - H) (t z, κ z, (y z : Space))) s x‖ ≤ w)
    (hd₂ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦
      inwardPhysicalSecondDifferential J (F - H) (t z, κ z, (y z : Space))) s x‖ ≤ w)
    (hκB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ B)
    (hyB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (y z : Space)) s x‖ ≤ B)
    (heB : ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun z ↦ e z j) s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦
      (inwardAcousticParameters J L δ F t κ y e z).1 -
      (inwardAcousticParameters J L δ H t κ y e z).1) s x‖ ≤
      2 * (2 : ℝ) ^ (2 * n) * B ^ 3 * w := by
  let G := w⁻¹ • (F - H)
  have hFH := hF.sub hH
  have hf := hF.fderiv_right (m := ∞) (by simp)
  have hh := hH.fderiv_right (m := ∞) (by simp)
  have hG : ContDiff ℝ ∞ G := by
    change ContDiff ℝ ∞ (fun z ↦ w⁻¹ • (F z - H z))
    exact hFH.const_smul w⁻¹
  have hsub₁ : fderiv ℝ (F - H) = fderiv ℝ F - fderiv ℝ H :=
    funext fun z ↦ fderiv_sub (hF.differentiable (by simp) z) (hH.differentiable (by simp) z)
  have hsub₂ : fderiv ℝ (fderiv ℝ (F - H)) =
      fderiv ℝ (fderiv ℝ F) - fderiv ℝ (fderiv ℝ H) := by
    rw [hsub₁]
    exact funext fun z ↦ fderiv_sub (hf.differentiable (by simp) z) (hh.differentiable (by simp) z)
  have hscale₁ : fderiv ℝ G = w⁻¹ • fderiv ℝ (F - H) :=
    funext fun z ↦ fderiv_const_smul (hFH.differentiable (by simp) z) _
  have hscale₂ : fderiv ℝ (fderiv ℝ G) = w⁻¹ • fderiv ℝ (fderiv ℝ (F - H)) := by
    rw [hscale₁]
    exact funext fun z ↦ fderiv_const_smul
      ((hFH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) _
  have hpos := ht.prodMk (hκ.prodMk hy)
  have hlin₁ : (fun z ↦ inwardPhysicalDifferential J G (t z, κ z, (y z : Space))) =
      w⁻¹ • (fun z ↦ inwardPhysicalDifferential J (F - H) (t z, κ z, (y z : Space))) := by
    funext z
    simp only [inwardPhysicalDifferential, hscale₁, Pi.smul_apply, ContinuousLinearMap.smul_comp]
  have hlin₂ : (fun z ↦ inwardPhysicalSecondDifferential J G (t z, κ z, (y z : Space))) =
      w⁻¹ • (fun z ↦ inwardPhysicalSecondDifferential J (F - H) (t z, κ z, (y z : Space))) := by
    funext z
    simp only [inwardPhysicalSecondDifferential, hscale₂, Pi.smul_apply,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  have hscaled {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
      (hf : ContDiffOn ℝ ∞ f s) (i : ℕ) (hi : ‖iteratedFDerivWithin ℝ i f s x‖ ≤ w) :
      ‖iteratedFDerivWithin ℝ i (w⁻¹ • f) s x‖ ≤ B := by
    rw [iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by simp)) hs hx, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    exact ((mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hw.le)).trans_eq
      (inv_mul_cancel₀ hw.ne')).trans hB
  let A := ℝ × ℝ × Space
  let ξ := inwardAngularDirection J
  have hD : ContDiff ℝ ∞ (fderiv ℝ (F - H)) := hFH.fderiv_right (by simp)
  have hK : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (F - H))) := hD.fderiv_right (by simp)
  have hc₁ : ContDiffOn ℝ ∞ (fun z ↦
      inwardPhysicalDifferential J (F - H) (t z, κ z, (y z : Space))) s :=
    (hD.comp_contDiffOn hpos).clm_comp (contDiffOn_const (c := ξ))
  have hc₂ : ContDiffOn ℝ ∞ (fun z ↦
      inwardPhysicalSecondDifferential J (F - H) (t z, κ z, (y z : Space))) s :=
    (contDiffOn_const (c := (ContinuousLinearMap.compL ℝ A A ℝ).flip ξ)).clm_comp
      ((hK.comp_contDiffOn hpos).clm_comp (contDiffOn_const (c := ξ)))
  let q := inwardAcousticParameters J 0 0 G t κ y e
  have hq := contDiffOn_inwardAcousticParameters hG ht hκ hy he (J := J) (L := 0) (δ := 0)
  have hqj : ‖iteratedFDerivWithin ℝ n q s x‖ ≤ 2 * (2 : ℝ) ^ (2 * n) * B ^ 3 :=
    norm_iteratedFDerivWithin_inwardAcousticParameters_le hs hx hG ht hκ hy he hB hJ
      (by simpa only [abs_zero] using (zero_le_one.trans hB))
      (by simpa only [abs_zero] using (zero_le_one.trans hB))
      (fun i hi ↦ by rw [hlin₁]; exact hscaled hc₁ i (hd i hi))
      (fun i hi ↦ by rw [hlin₂]; exact hscaled hc₂ i (hd₂ i hi)) hκB hyB heB
  let π := ContinuousLinearMap.fst ℝ (Fin 14 → ℝ) (ℝ × ℝ × ℝ)
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]
    exact norm_fst_le z
  have hpart : ‖iteratedFDerivWithin ℝ n (fun z ↦ (q z).1) s x‖ ≤
      2 * (2 : ℝ) ^ (2 * n) * B ^ 3 :=
    (π.norm_iteratedFDerivWithin_comp_left (hq x hx) hs hx (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hqj)
  have hG₁ : ∀ z, w • fderiv ℝ G z = fderiv ℝ F z - fderiv ℝ H z := by
    intro z
    simp only [hscale₁, hsub₁, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hw.ne', one_smul, Pi.sub_apply]
  have hG₂ : ∀ z, w • fderiv ℝ (fderiv ℝ G) z =
      fderiv ℝ (fderiv ℝ F) z - fderiv ℝ (fderiv ℝ H) z := by
    intro z
    simp only [hscale₂, hsub₂, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hw.ne', one_smul, Pi.sub_apply]
  have heq : (fun z ↦ (inwardAcousticParameters J L δ F t κ y e z).1 -
      (inwardAcousticParameters J L δ H t κ y e z).1) = w • (fun z ↦ (q z).1) := by
    funext z i
    let v := (t z, κ z, (y z : Space))
    have h₁ (u : A) : fderiv ℝ F v u = w * fderiv ℝ G v u + fderiv ℝ H v u := by
      have h : w * fderiv ℝ G v u = fderiv ℝ F v u - fderiv ℝ H v u :=
        congrArg (fun D : A →L[ℝ] ℝ ↦ D u) (hG₁ v)
      rw [h, sub_add_cancel]
    have h₂ (u u' : A) : fderiv ℝ (fderiv ℝ F) v u u' =
        w * fderiv ℝ (fderiv ℝ G) v u u' + fderiv ℝ (fderiv ℝ H) v u u' := by
      have h : w * fderiv ℝ (fderiv ℝ G) v u u' =
          fderiv ℝ (fderiv ℝ F) v u u' - fderiv ℝ (fderiv ℝ H) v u u' :=
        congrArg (fun D : A →L[ℝ] A →L[ℝ] ℝ ↦ D u u') (hG₂ v)
      rw [h, sub_add_cancel]
    dsimp only [v] at h₁ h₂
    fin_cases i <;>
      simp [q, inwardAcousticParameters, scaledAcousticGraphJet, phaseGraphRadial,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h₁, h₂] <;> ring
  rw [heq, iteratedFDerivWithin_const_smul_apply ((hq.fst x hx).of_le (by simp)) hs hx,
    norm_smul, Real.norm_of_nonneg hw.le, mul_comm w]
  exact mul_le_mul_of_nonneg_right hpart hw.le

private theorem annulus_sphericalLaplaceAt_const_add (b : ℝ) {F : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) :
    sphericalLaplaceAt (fun y ↦ b + F y) x = sphericalLaplaceAt F x := by
  have he : (fun y ↦ b + F y) = (fun _ : Space ↦ b) + F := rfl
  have hL := (contDiffAt_const (c := b)).laplacian_add hF
  have hd : fderiv ℝ (fun y ↦ b + F y) = fderiv ℝ F :=
    funext fun y ↦ fderiv_const_add b
  rw [sphericalLaplaceAt, hd, sphericalLaplaceAt, he, hL, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add]

private theorem annulus_fderiv_comp_snd_apply (F : ℝ × Space → ℝ) (w v : ℝ × ℝ × Space) :
    fderiv ℝ (fun z : ℝ × ℝ × Space ↦ F z.2) w v = fderiv ℝ F w.2 v.2 := by
  let π := ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)
  change fderiv ℝ (F ∘ π) w v = _
  by_cases hF : DifferentiableAt ℝ F w.2
  · have hF' : DifferentiableAt ℝ F (π w) := hF
    rw [fderiv_comp w hF' π.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  · have hn : ¬ DifferentiableAt ℝ (F ∘ π) w := by
      intro hf
      have hι : DifferentiableAt ℝ (fun v : ℝ × Space ↦ (w.1, v)) w.2 :=
        (differentiableAt_const w.1).prodMk differentiableAt_id
      have hh := hf.comp w.2 hι
      exact hF hh
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hF]
    rfl

private theorem annulus_phaseGraphRadial_comp_snd (F : ℝ × Space → ℝ) :
    phaseGraphRadial (fun w : ℝ × ℝ × Space ↦ F w.2) =
      fun w ↦ 2 * fderiv ℝ F w.2 (1, 0) := by
  funext w
  rw [phaseGraphRadial, annulus_fderiv_comp_snd_apply]

/-- The physical distance hypothesis for rapid exterior jets holds on the
angular taper annulus. At a point outside all inner packet balls, only centers
whose outer balls contain the point enter the hypothesis. -/
theorem InwardPacketData.one_le_infDist_envelope_of_outside_inner
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 20 ≤ D) (hd : 0 < d) (hdD : d ≤ D) (y : UnitSphere)
    (hy : ∀ k, 3 * D / J ≤ dist y (P.centers k)) :
    ∀ k : Fin P.count, dist (J • (y : Space)) (J • (P.centers k : Space)) ≤ 4 * D →
      1 ≤ infDist (frameProjection (P.centers k) (J • (y : Space))) (tsupport (P.envelope k)) := by
  intro k hk
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  apply P.one_le_infDist_envelope_of_taper_annulus hD hd hdD k y (hy k)
  apply (le_div_iff₀ hJ).mpr
  change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) ≤ 4 * D at hk
  rw [dist_sphereDilation hJ, mul_comm J] at hk
  exact hk

/-- The rapidly small physical patch difference applies on the closed angular
taper annulus in the shrinking radial slab. Its constant is uniform in the
packet count and the choice of annulus. -/
theorem exists_norm_sphereCorrection_sub_slow_annulus_jets_le_rpow
    {ι : Type*} {ε J D : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d) (A : IncidentLabels N Λ)
    (S : ∀ u, ℕ → InwardSequenceStage (1 - ε u ^ (1 / 8 : ℝ))
      (fun _ : Unit ↦ (P u).count))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, 20 ≤ D u) (hd : 0 < d) (hdD : ∀ u, d ≤ D u)
    (hF : ∀ u r, r ≤ M → ∀ k j, j ≤ r + 2 →
      RapidProfile (1 - ε u ^ (1 / 8 : ℝ)) univ ((S u r).fast () k j).representative)
    (hfast : ∀ n j : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M →
      ∀ k m, m ≤ r + 2 → ∀ z : profileDomain (1 - ε u ^ (1 / 8 : ℝ)),
        |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        1 ≤ infDist z.val.2 (tsupport ((P u).envelope k)) →
        ((S u r).fast () k m).jetSeminorm n j z ≤ C * ε u ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ (κ : Ici (1 - ε u ^ (1 / 8 : ℝ)))
      (y : UnitSphere) (θ : ℝ × ℝ),
      |(κ : ℝ) - 1| ≤ ε u ^ (1 / 8 : ℝ) →
      (∀ k, 3 * D u / J u ≤ dist y ((P u).centers k)) →
      ‖iteratedFDerivWithin ℝ n (fun z ↦
        (S u r).sphereCorrection (P u) A r (ε u) (inwardSphereUnitCoordinates (J u) z) -
        (S u r).sphereSlow (P u) r (ε u) (inwardSphereUnitCoordinates (J u) z))
        (inwardSphereDomain (1 - ε u ^ (1 / 8 : ℝ)))
        (κ, J u • (y : Space), θ)‖ ≤ C * ε u ^ q := by
  obtain ⟨C, hC, hb⟩ := InwardSequenceStage.exists_norm_sphereCorrection_sub_slow_physical_jets_le_rpow
    P A S hε hε₁ (fun u ↦ (by norm_num : (1 : ℝ) ≤ 20).trans (hD u)) hF hfast n q
  refine ⟨C, hC, fun u r hr κ y θ hκ hy ↦ ?_⟩
  have hz : ((κ : ℝ), J u • (y : Space), θ) ∈ inwardSphereDomain (1 - ε u ^ (1 / 8 : ℝ)) := by
    unfold inwardSphereDomain
    exact ⟨κ.property, mem_univ _⟩
  exact hb u r hr ((κ : ℝ), J u • (y : Space), θ) hz hκ
    ((P u).one_le_infDist_envelope_of_outside_inner (hD u) hd (hdD u) y hy)

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
variable {p : ∀ _ : Unit, ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
variable {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}

private theorem annulus_slow_heat_transport
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {j : ℕ} (hj : j ≤ r) (κ : Ici a) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ ((S r).slow () j).value (κ, x)) y / 2 =
      2 * derivWithin (fun s ↦ ((S r).slow () j).value (s, y)) (Ici a) κ -
        2 * inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ (j + 2)
          ((S r).fast ()) ((S r).slow ()) κ y := by
  let source := inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ (j + 2)
    ((S r).fast ()) ((S r).slow ()) κ y
  have hheat : HasDerivWithinAt (fun s ↦ ((S r).slow () j).value (s, y))
      (source + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (fun x ↦ ((S r).slow () j).value (κ, x)) y) (Ici a) κ := by
    cases j with
    | zero => exact hfirst κ y
    | succ j =>
      have ht := (hist.step j (by omega)).heat () κ κ.property y
      have he := (hist.agree_completed (fun _ : Unit ↦ P)
        (show j + 1 ≤ r by omega) hr).2 () (j + 1) le_rfl
      have hs := hist.heat_source_eq (fun _ : Unit ↦ P) (show j ≤ r by omega) hr () κ y
      dsimp only [source]
      rw [he, hs]
      exact ht.2
  change _ = 2 * _ - 2 * source
  rw [hheat.derivWithin (uniqueDiffOn_Ici a κ κ.property)]
  have hJ : J ≠ 0 := (zero_lt_one.trans_le P.radius_ge_one).ne'
  field_simp [hJ]
  ring

/-- Exact slow term after the heat substitution, retaining the actual patched
forcing in the transition annulus and the full radial taper inside the drift. -/
@[expose] def inwardSlowPatchedModelRhs (A : IncidentLabels N Λ)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (c : ℕ → ℝ) (ℓ : ℝ)
    (r : ℕ) (ε K L δ : ℝ) (Gb : ℝ → ℝ) (κ : Ici a) (y : UnitSphere) : ℝ :=
  let G : ℝ × ℝ × Space → ℝ := fun z ↦
    Gb z.2.1 + inwardRadialCutoff (z.2.1 / K) * T.sphereSlow P r ε (z.2.1, z.2.2, 0)
  let R := phaseGraphRadial G
  let v := (0, (κ : ℝ), (y : Space))
  (κ - 1 / R v) * fderiv ℝ R v (0, 1, 0) + δ * R v + 2 * L +
    inwardRadialCutoff (κ / K) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ (T.slow () j).value (s, y)) (Ici a) κ -
          2 * inwardStepHeatSource P A c ℓ (j + 2) (T.fast ()) (T.slow ()) κ y))

/-- The slow graph satisfies the substituted model identity throughout the
angular taper annulus, including at the radial start. -/
theorem History.acousticModelGraphRhs_sphereSlow_eq_inwardSlowPatchedModelRhs
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (ε K L δ : ℝ) (Ω : ℝ × ℝ) (Gb : ℝ → ℝ) (t : ℝ) (κ : Ici a) (y : UnitSphere) :
    acousticModelGraphRhs J L δ
      (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) t κ y =
      inwardSlowPatchedModelRhs P (incidentLabels hN hΛ) (S r) c ℓ r ε K L δ Gb κ y := by
  let U (x : Space) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * ((S r).slow () j).value (κ, x)
  let χ := inwardRadialCutoff ((κ : ℝ) / K)
  have hH (j : ℕ) : ContDiff ℝ ∞ (fun x : Space ↦ ((S r).slow () j).value (κ, x)) :=
    ((S r).slow () j).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x ↦ ⟨κ.property, mem_univ x⟩)
  have hU : ContDiff ℝ ∞ U :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hH j)
  have hLap : sphericalLaplaceAtRadius J (fun x ↦ Gb κ + χ * U x) y / 2 =
      χ * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ ((S r).slow () j).value (s, y)) (Ici a) κ -
          2 * inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ (j + 2)
            ((S r).fast ()) ((S r).slow ()) κ y)) := by
    rw [sphericalLaplaceAtRadius,
      annulus_sphericalLaplaceAt_const_add _ ((contDiff_const.mul hU).contDiffAt.of_le (by simp)),
      sphericalLaplaceAt_const_mul _ (hU.contDiffAt.of_le (by simp))]
    dsimp only [U]
    rw [sphericalLaplaceAt_finset_sum (Finset.range (r + 1))
      (fun j _ ↦ ((contDiff_const.mul (hH j)).contDiffAt.of_le (by simp)))]
    simp_rw [sphericalLaplaceAt_const_mul _ ((hH _).contDiffAt.of_le (by simp)),
      ← sphereLaplacian_restrict (hH _) y]
    calc
      _ = χ * (((J ^ 2)⁻¹ / 2) * ∑ j ∈ Finset.range (r + 1),
          ε ^ (j + 2) * sphereLaplacian (fun x ↦ ((S r).slow () j).value (κ, x)) y) := by ring
      _ = _ := by
        rw [Finset.mul_sum]
        refine congrArg (χ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        rw [mul_left_comm]
        refine congrArg (ε ^ (j + 2) * ·) (Eq.trans ?_
          (annulus_slow_heat_transport P hist hr hfirst (Finset.mem_range_succ_iff.mp hj) κ y))
        ring
  let F (w : ℝ × Space) := Gb w.1 + inwardRadialCutoff (w.1 / K) *
    (S r).sphereSlow P r ε (w.1, w.2, 0)
  have hG : inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε) =
      fun z : ℝ × ℝ × Space ↦ F z.2 := rfl
  let V (w : ℝ × Space) := 2 * fderiv ℝ F w (1, 0)
  have hR : phaseGraphRadial (fun z : ℝ × ℝ × Space ↦ F z.2) = fun z ↦ V z.2 :=
    annulus_phaseGraphRadial_comp_snd F
  rw [hG, acousticModelGraphRhs, inwardSlowPatchedModelRhs]
  change _ =
    (κ - 1 / phaseGraphRadial (fun z ↦ F z.2) (0, κ, (y : Space))) *
      fderiv ℝ (phaseGraphRadial (fun z ↦ F z.2)) (0, κ, (y : Space)) (0, 1, 0) +
      δ * phaseGraphRadial (fun z ↦ F z.2) (0, κ, (y : Space)) + 2 * L + _
  rw [show (fun x ↦ F (κ, x)) = (fun x ↦ Gb κ + χ * U x) from rfl, hLap]
  dsimp only
  rw [hR, annulus_fderiv_comp_snd_apply V (t, κ, (y : Space)) (1, 0, 0),
    annulus_fderiv_comp_snd_apply V (t, κ, (y : Space)) (0, 1, 0),
    annulus_fderiv_comp_snd_apply V (0, κ, (y : Space)) (0, 1, 0)]
  rw [show ((1, 0, 0) : ℝ × ℝ × Space).2 = 0 from rfl, map_zero, zero_add]
  change _ + χ * _ + _ + _ = _ + _ + _ + χ * _
  ring

/-- Once all angular tapers vanish, the patched heat expression is exactly the
exterior heat expression. This includes the closed outer edge of the annulus. -/
theorem inwardSlowPatchedModelRhs_eq_exteriorSlowModelRhs
    (A : IncidentLabels N Λ) (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K L δ : ℝ) (Gb : ℝ → ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    inwardSlowPatchedModelRhs P A T c ℓ r ε K L δ Gb κ y =
      exteriorSlowModelRhs P T c ℓ r ε K L δ Gb κ y := by
  simp only [inwardSlowPatchedModelRhs, exteriorSlowModelRhs,
    inwardStepHeatSource_eq_slow_of_outer_le P A c ℓ _ (T.fast ()) (T.slow ()) κ y hy]

/-- Mixed physical residual estimate for the patched and radially tapered
history, with the exact heat-substituted slow term retained. The estimate
applies on the closed angular transition annulus and at the radial start.
The fast jet budget is measured on the physical first and second derivative
coordinates of the acoustic operator, so smallness is required only at the
evaluation point. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_exterior_residual_le
    {α L : ℝ} (hJ : J = nullSphereRadius (α * L))
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0)) (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {ε K δ B w : ℝ} {Ω : ℝ × ℝ} {Gb : ℝ → ℝ}
        {t : E → ℝ} {κ : E → Ici a} {y : E → UnitSphere}
        {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let F := inwardPhysicalTaperedGraph K ε Ω Gb
          ((S r).sphereCorrection P (incidentLabels hN hΛ) r ε)
        let H := inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)
        let q := inwardAcousticParameters J L δ F t (fun z ↦ κ z) y e
        let p₀ := inwardAcousticParameters J L δ H t (fun z ↦ κ z) y e
        UniqueDiffOn ℝ s → x ∈ s → (∀ z ∈ s, e z 0 = (y z : Space)) →
        (∀ z ∈ s, ContDiffAt ℝ 2 F (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, ContDiffAt ℝ 2 H (t z, κ z, (y z : Space))) →
        ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ p₀ s →
        1 ≤ B → 0 < w → |α| ≤ (16 * B ^ 4)⁻¹ →
        (∀ z ∈ s, ‖withAlpha α (q z)‖ ≤ B) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial F (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial H (t z, κ z, (y z : Space))) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i p₀ s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (q z).1 - (p₀ z).1) s x‖ ≤ w) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) -
          inwardSlowPatchedModelRhs P (incidentLabels hN hΛ) (S r) c ℓ r ε K L δ Gb
            (κ z) (y z)) s x‖ ≤ C * B ^ b * (|α| + w) := by
  obtain ⟨C, b, hC, hb⟩ := exists_norm_iteratedFDerivWithin_inward_physical_sub_slow_le n
  refine ⟨C, b, hC, ?_⟩
  intro E _ _ s x ε K δ B w Ω Gb t κ y e F H q p₀ hs hx he hF hH hq hp₀ hB hw hα
    hsize hRf hRh hqj hpj hj
  have h := hb (F := F) (H := H) (t := t) (κ := fun z ↦ (κ z : ℝ))
    (e := e) hs hx he hF hH
    (show ContDiffOn ℝ ∞ (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ F t (fun z ↦ κ z) y e) s by rw [← hJ]; exact hq)
    (show ContDiffOn ℝ ∞ (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ H t (fun z ↦ κ z) y e) s by rw [← hJ]; exact hp₀)
    hB hw hα (by rw [← hJ]; exact hsize) hRf hRh
    (by rw [← hJ]; exact hqj) (by rw [← hJ]; exact hpj) (by rw [← hJ]; exact hj)
  rw [← hJ] at h
  refine (le_of_eq (congrArg norm (iteratedFDerivWithin_congr (n := n)
    (s := s) ?_ hx))).trans h
  intro z _
  exact congrArg (scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) - ·)
    (hist.acousticModelGraphRhs_sphereSlow_eq_inwardSlowPatchedModelRhs P hr hfirst
      ε K L δ Ω Gb (t z) (κ z) (y z)).symm

/-- The residual estimate follows directly from the fast potential's physical
differential jets. All frame, curvature, and reciprocal losses are polynomial.
The slow heat expression in the conclusion retains the taper exactly. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_exterior_residual_of_differentials_le
    {α L : ℝ} (hJ : J = nullSphereRadius (α * L))
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0)) (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {ε K δ B w : ℝ} {Ω : ℝ × ℝ} {Gb : ℝ → ℝ}
        {t : E → ℝ} {κ : E → Ici a} {y : E → UnitSphere}
        {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let F := inwardPhysicalTaperedGraph K ε Ω Gb
          ((S r).sphereCorrection P (incidentLabels hN hΛ) r ε)
        let H := inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)
        let q := inwardAcousticParameters J L δ F t (fun z ↦ κ z) y e
        let p₀ := inwardAcousticParameters J L δ H t (fun z ↦ κ z) y e
        let v := fun z ↦ (t z, (κ z : ℝ), (y z : Space))
        UniqueDiffOn ℝ s → x ∈ s → (∀ z ∈ s, e z 0 = (y z : Space)) →
        ContDiff ℝ ∞ F → ContDiff ℝ ∞ H →
        ContDiffOn ℝ ∞ t s → ContDiffOn ℝ ∞ (fun z ↦ (κ z : ℝ)) s →
        ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s) →
        1 ≤ B → 0 < w → |J⁻¹| ≤ B → |α| ≤ (16 * B ^ 4)⁻¹ →
        (∀ z ∈ s, ‖withAlpha α (q z)‖ ≤ B) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial F (v z)) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial H (v z)) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i p₀ s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J (F - H) ∘ v) s x‖ ≤ w) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J (F - H) ∘ v) s x‖ ≤ w) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (κ z : ℝ)) s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (y z : Space)) s x‖ ≤ B) →
        (∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun z ↦ e z j) s x‖ ≤ B) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          scaledAcousticGraphRhs α L δ F (t z) (κ z) (y z) -
          inwardSlowPatchedModelRhs P (incidentLabels hN hΛ) (S r) c ℓ r ε K L δ Gb
            (κ z) (y z)) s x‖ ≤ C * B ^ b * (|α| + w) := by
  obtain ⟨C, b, hC, hb⟩ := hist.exists_norm_iteratedFDerivWithin_inward_exterior_residual_le P hJ hr hfirst n
  let A := 2 * (2 : ℝ) ^ (2 * n)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C * A, b + 3, one_le_mul_of_one_le_of_one_le hC hA, ?_⟩
  intro E _ _ s x ε K δ B w Ω Gb t κ y e F H q p₀ v hs hx he₀ hF hH ht hκ hy he
    hB hw hJb hα hsize hRf hRh hqj hpj hd hd₂ hκj hyj hej
  have hq : ContDiffOn ℝ ∞ q s := contDiffOn_inwardAcousticParameters hF ht hκ hy he
  have hp₀ : ContDiffOn ℝ ∞ p₀ s := contDiffOn_inwardAcousticParameters hH ht hκ hy he
  have hj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i
      (fun z ↦ (q z).1 - (p₀ z).1) s x‖ ≤ A * B ^ 3 * w := by
    refine (norm_iteratedFDerivWithin_inwardAcousticParameters_sub_le (n := i) (L := L)
      (δ := δ) hs hx hF hH ht hκ hy he hB hw hJb (fun j hj ↦ hd j (hj.trans hi))
      (fun j hj ↦ hd₂ j (hj.trans hi)) (fun j hj ↦ hκj j (hj.trans hi))
      (fun j hj ↦ hyj j (hj.trans hi)) (fun k j hj ↦ hej k j (hj.trans hi))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hi))
          (by norm_num)) (by positivity)) hw.le
  have h := hb (ε := ε) (K := K) (Ω := Ω) (Gb := Gb) hs hx he₀
    (fun _ _ ↦ (hF.of_le (by simp)).contDiffAt)
    (fun _ _ ↦ (hH.of_le (by simp)).contDiffAt) hq hp₀ hB
    (show 0 < A * B ^ 3 * w from mul_pos (by positivity) hw) hα
    hsize hRf hRh hqj hpj hj
  refine h.trans ?_
  have hAB : 1 ≤ A * B ^ 3 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB)
  calc
    _ ≤ C * B ^ b * (A * B ^ 3 * |α| + A * B ^ 3 * w) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left (abs_nonneg α) hAB) le_rfl) (by positivity)
    _ = _ := by rw [pow_add]; ring

end InwardSequenceStage

end

end NLW
