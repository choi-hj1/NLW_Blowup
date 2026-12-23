module

public import NLW.Angular.InwardExactCore

import NLW.Angular.InwardExteriorResidual
import NLW.Angular.InwardVelocityMargin
import NLW.Acoustic.ParameterRange
import NLW.Radial.ScaleLimit
import NLW.Radial.Principal
import NLW.Angular.InwardPhysicalExtension
import all NLW.Angular.InwardRoundCombined
import all NLW.Angular.InwardGraphJetBudget
import all NLW.Angular.InwardSpherePatch
import all NLW.Angular.FrameBounds
import all NLW.Angular.PolarCalculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Scaled acoustic residual on the closed inward core -/

public section

open Set Filter
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace NLW

open SlowProfile

noncomputable section

private abbrev GraphPoint := ℝ × ℝ × Space

private theorem eqOn_fderivWithin_ambient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s S : Set E} {G H : E → F} (hs : UniqueDiffOn ℝ s) (hsub : s ⊆ S)
    (hG : Differentiable ℝ G) (hH : DifferentiableOn ℝ H S) (he : EqOn G H s) :
    EqOn (fderiv ℝ G) (fderivWithin ℝ H S) s := by
  intro x hx
  rw [← fderivWithin_eq_fderiv (hs x hx) (hG x), fderivWithin_congr' he hx,
    fderivWithin_subset hsub (hs x hx) (hH x (hsub hx))]

/-- The round model of a smooth ambient representative equals the within model
of the same closed-slab potential, including at the starting radius. -/
theorem acousticModelGraphRhs_eq_inwardRoundModelResidualWithin_of_eqOn
    {a b J L t κ : ℝ} {G H : ℝ × ℝ × Space → ℝ} (hab : a < b)
    (hG : ContDiff ℝ ∞ G) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ (Ici a ×ˢ univ)))
    (he : EqOn G H (univ ×ˢ (Icc a b ×ˢ univ)))
    (hκ : κ ∈ Icc a b) (y : UnitSphere) :
    acousticModelGraphRhs J L 0 G t κ y = inwardRoundModelResidualWithin a J L H t κ y := by
  let s : Set GraphPoint := univ ×ˢ (Icc a b ×ˢ univ)
  let S : Set GraphPoint := univ ×ˢ (Ici a ×ˢ univ)
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
  have hS : UniqueDiffOn ℝ S :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hsub : s ⊆ S := fun _ hx ↦ ⟨hx.1, hx.2.1.1, hx.2.2⟩
  have h₁ := eqOn_fderivWithin_ambient hs hsub (hG.differentiable (by simp))
    (hH.differentiableOn (by simp)) he
  let R := fun z ↦ 2 * fderivWithin ℝ H S z (0, 1, 0)
  have hR : ContDiffOn ℝ ∞ R S := contDiffOn_const.mul
    ((hH.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hRG : ContDiff ℝ ∞ (phaseGraphRadial G) := contDiff_const.mul
    ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hEqR : EqOn (phaseGraphRadial G) R s :=
    fun z hz ↦ congrArg (fun D : GraphPoint →L[ℝ] ℝ ↦ 2 * D (0, 1, 0)) (h₁ hz)
  have h₂ := eqOn_fderivWithin_ambient hs hsub (hRG.differentiable (by simp))
    (hR.differentiableOn (by simp)) hEqR
  have hx : (t, κ, (y : Space)) ∈ s := ⟨mem_univ _, hκ, mem_univ _⟩
  have hangle : (fun x : Space ↦ G (t, κ, x)) = fun x ↦ H (t, κ, x) :=
    funext fun x ↦ he (show (t, κ, x) ∈ s from ⟨mem_univ _, hκ, mem_univ _⟩)
  unfold acousticModelGraphRhs inwardRoundModelResidualWithin
  dsimp only
  change fderiv ℝ (phaseGraphRadial G) (t, κ, (y : Space)) (1, 0, 0) +
    (κ - 1 / phaseGraphRadial G (t, κ, (y : Space))) *
      fderiv ℝ (phaseGraphRadial G) (t, κ, (y : Space)) (0, 1, 0) +
    sphericalLaplaceAtRadius J (fun x ↦ G (t, κ, x)) y / 2 +
      0 * phaseGraphRadial G (t, κ, (y : Space)) + 2 * L = _
  rw [h₂ hx, hEqR hx, hangle, zero_mul, add_zero]

/-- Reciprocal rounding gives the smallness condition for the acoustic
parameter box and absorbs the fixed polynomial loss in the finite-scale error. -/
theorem eventually_inward_scaled_core_alpha_absorption {ℓ : ℝ} (hℓ : 0 < ℓ)
    {D : ℝ} (hD : 1 ≤ D) (p N : ℕ) (accuracy : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |α| ≤ (16 * (D * ε⁻¹ ^ p) ^ 4)⁻¹ ∧
        (D * ε⁻¹ ^ p) ^ N * |α| ≤ D ^ N * ε ^ accuracy := by
  have hD₀ := zero_lt_one.trans_le hD
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ (16 * D ^ 4)⁻¹ :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ (p * 4) 1,
    eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ (p * N) accuracy,
    hs, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hsmall herr hε hpos
  intro α hα hr
  have hp : 0 < ε := hpos
  have h := hsmall α hα hr
  rw [Real.rpow_one] at h
  constructor
  · rw [mul_pow, ← pow_mul, ← mul_assoc, mul_inv_rev]
    exact (le_inv_mul_iff₀ (by positivity : 0 < ε⁻¹ ^ (p * 4))).2 (by rw [mul_comm]; exact h.trans hε)
  · rw [mul_pow, ← pow_mul, mul_assoc, mul_comm (ε⁻¹ ^ (p * N))]
    exact mul_le_mul_of_nonneg_left (herr α hα hr) (by positivity)

/-- On a closed chart set, angular and radial jets of the smooth round
model can be added to the exact-minus-model error in the within norm. -/
theorem norm_iteratedFDerivWithin_scaled_core_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {F H : ℝ × ℝ × Space → ℝ} {α L : ℝ}
    {t κ : E → ℝ} {y : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (ht : ContDiffOn ℝ ∞ t s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hy : ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s)
    (he : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s)
    (he₀ : ∀ z ∈ s, e z 0 = (y z : Space))
    (hRf : ∀ z ∈ s, phaseGraphRadial F (t z, κ z, (y z : Space)) ≠ 0)
    (hRh : ∀ z ∈ s, phaseGraphRadial H (t z, κ z, (y z : Space)) ≠ 0)
    (hdom : ∀ z ∈ s, AcousticJetParameters.withAlpha α
      (inwardAcousticParameters (nullSphereRadius (α * L)) L 0 F t κ y e z) ∈
        AcousticJetParameters.nondegenerateDomain)
    (n : ℕ) :
    let J := nullSphereRadius (α * L)
    let f := fun z ↦ scaledAcousticGraphRhs α L 0 F (t z) (κ z) (y z)
    let g := fun z ↦ acousticModelGraphRhs J L 0 H (t z) (κ z) (y z)
    ‖iteratedFDerivWithin ℝ n f s x‖ ≤
      ‖iteratedFDerivWithin ℝ n g s x‖ + ‖iteratedFDerivWithin ℝ n (f - g) s x‖ := by
  intro J f g
  let q := inwardAcousticParameters J L 0 F t κ y e
  let p := inwardAcousticParameters J L 0 H t κ y e
  have hq := contDiffOn_inwardAcousticParameters (J := J) (L := L) (δ := 0) hF ht hκ hy he
  have hp := contDiffOn_inwardAcousticParameters (J := J) (L := L) (δ := 0) hH ht hκ hy he
  have with_alpha {r : E → AcousticJetParameters.Base}
      (hr : ContDiffOn ℝ ∞ r s) (β : ℝ) :
      ContDiffOn ℝ ∞ (AcousticJetParameters.withAlpha β ∘ r) s :=
    hr.fst.prodMk (hr.snd.fst.prodMk (hr.snd.snd.fst.prodMk
      (hr.snd.snd.snd.prodMk contDiffOn_const)))
  have model_eq {G : ℝ × ℝ × Space → ℝ} (hG : ContDiff ℝ ∞ G) {z : E} (hz : z ∈ s) :
      AcousticJetParameters.modelRhs (AcousticJetParameters.withAlpha 0
        (inwardAcousticParameters J L 0 G t κ y e z)) =
          acousticModelGraphRhs J L 0 G (t z) (κ z) (y z) := by
    have h := scaledAcousticGraphJet_modelRhs_eq (he₀ z hz)
      ((hG.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt) (J := J) (L := L) (δ := 0) (a := t z) (κ := κ z)
    unfold AcousticJetParameters.modelRhs AcousticJetParameters.withAlpha inwardAcousticParameters
    dsimp only
    generalize scaledAcousticGraphJet J G (t z) (κ z) (y z) (e z) = j at *
    cases j
    exact h
  have hf_model : ContDiffOn ℝ ∞
      (fun z ↦ acousticModelGraphRhs J L 0 F (t z) (κ z) (y z)) s :=
    (AcousticJetParameters.contDiffOn_modelRhs.comp (with_alpha hq 0)
      (fun z hz ↦ AcousticJetParameters.mem_nondegenerateDomain_zero (hRf z hz))).congr
      (fun z hz ↦ (model_eq hF hz).symm)
  have hg : ContDiffOn ℝ ∞ g s :=
    (AcousticJetParameters.contDiffOn_modelRhs.comp (with_alpha hp 0)
      (fun z hz ↦ AcousticJetParameters.mem_nondegenerateDomain_zero (hRh z hz))).congr
      (fun z hz ↦ (model_eq hH hz).symm)
  have hdiff : ContDiffOn ℝ ∞
      (fun z ↦ f z - acousticModelGraphRhs J L 0 F (t z) (κ z) (y z)) s :=
    ((AcousticJetParameters.contDiffOn_scaledRhs.sub AcousticJetParameters.contDiffOn_modelRhs).comp
      (with_alpha hq α) hdom).congr (fun z hz ↦
        (inward_acoustic_rhsDifference_eq (he₀ z hz)
          ((hF.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt) (hdom z hz)).symm)
  have hf : ContDiffOn ℝ ∞ f s :=
    (hdiff.add hf_model).congr (fun z _ ↦ (sub_add_cancel (f z) _).symm)
  have heq : f = g + (f - g) := funext fun z ↦ (sub_add_cancel (f z) (g z)).symm.trans (add_comm _ _)
  conv_lhs => rw [heq]
  change ‖iteratedFDerivWithin ℝ n (g + fun z ↦ f z - g z) s x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((hg x hx).of_le (by simp))
    (((hf.sub hg) x hx).of_le (by simp)) hs hx]
  exact norm_add_le _ _

open AcousticJetParameters in
/-- A polynomial acoustic jet budget transfers the reference model's
accuracy to the exact scaled operator. The needed precision of the potential
comparison is fixed by the polynomial loss of the jet comparison. -/
theorem eventually_inward_scaled_core_le_of_parameter_jets
    {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 1 ≤ D) (p n : ℕ) (accuracy : ℝ) :
    ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {α : ℝ} {F H : ℝ × ℝ × Space → ℝ}
        {t κ : E → ℝ} {y : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let L := ε ^ 2 * ℓ
        let J := nullSphereRadius (α * L)
        let B := D * ε⁻¹ ^ p
        let q := inwardAcousticParameters J L 0 F t κ y e
        let q₀ := inwardAcousticParameters J L 0 H t κ y e
        UniqueDiffOn ℝ s → x ∈ s → 0 < α →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ContDiff ℝ ∞ F → ContDiff ℝ ∞ H →
        ContDiffOn ℝ ∞ t s → ContDiffOn ℝ ∞ κ s →
        ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s) →
        (∀ z ∈ s, e z 0 = (y z : Space)) →
        (∀ z ∈ s, ‖withAlpha α (q z)‖ ≤ B) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial F (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial H (t z, κ z, (y z : Space))) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i q₀ s x‖ ≤ B) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (q z).1 - (q₀ z).1) s x‖ ≤
          ε ^ (accuracy + (m : ℝ))) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ scaledAcousticGraphRhs α L 0 F
          (t z) (κ z) (y z)) s x‖ ≤
          ‖iteratedFDerivWithin ℝ n (fun z ↦ acousticModelGraphRhs J L 0 H
            (t z) (κ z) (y z)) s x‖ + C * ε ^ accuracy := by
  obtain ⟨C, N, hC, hcompare⟩ := exists_norm_iteratedFDerivWithin_inward_physical_sub_slow_le n
  refine ⟨p * N, 2 * C * D ^ N, by positivity, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_inward_scaled_core_alpha_absorption hℓ hD p N accuracy,
    hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε habs hε₁ hε
  intro E _ _ s x α F H t κ y e L J B q q₀ hs hx hα hround hF hH ht hκ hy he he₀
    hsize hRf hRh hq hq₀ hdiff
  have hp : 0 < ε := hε
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ ((one_le_inv₀ hp).2 hε₁))
  have hBi : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hB)
  obtain ⟨hbox, halpha⟩ := habs α hα hround
  have hdom (z : E) (hz : z ∈ s) : withAlpha α (q z) ∈ nondegenerateDomain :=
    (reciprocal_denominator_bounds hB (hsize z hz)
      ((hRf z hz).trans (le_abs_self _)) hbox).1
  have h :=
    hcompare hs hx he₀ (fun _ _ ↦ (hF.of_le (by simp)).contDiffAt)
      (fun _ _ ↦ (hH.of_le (by simp)).contDiffAt)
      (contDiffOn_inwardAcousticParameters hF ht hκ hy he)
      (contDiffOn_inwardAcousticParameters hH ht hκ hy he) hB
      (Real.rpow_pos_of_pos hp (accuracy + ((p * N : ℕ) : ℝ))) hbox hsize hRf hRh hq hq₀ hdiff
  have hw : B ^ N * ε ^ (accuracy + ((p * N : ℕ) : ℝ)) = D ^ N * ε ^ accuracy := by
    dsimp only [B]
    rw [mul_pow, ← pow_mul, inv_pow, ← Real.rpow_natCast (x := ε) (n := p * N), ← Real.rpow_neg hp.le,
      mul_assoc, ← Real.rpow_add hp]
    congr 2
    ring
  have herror : C * B ^ N * (|α| + ε ^ (accuracy + ((p * N : ℕ) : ℝ))) ≤
      2 * C * D ^ N * ε ^ accuracy := by
    rw [mul_assoc, mul_add, hw]
    calc
      _ ≤ C * (D ^ N * ε ^ accuracy + D ^ N * ε ^ accuracy) :=
        mul_le_mul_of_nonneg_left (add_le_add halpha le_rfl) (zero_le_one.trans hC)
      _ = _ := by ring
  exact (norm_iteratedFDerivWithin_scaled_core_le hs hx hF hH ht hκ hy he he₀
    (fun z hz ↦ (hBi.trans_le (hRf z hz)).ne')
    (fun z hz ↦ (hBi.trans_le (hRh z hz)).ne') hdom n).trans
    (add_le_add le_rfl (h.trans herror))

/-- One or two extra closed-slab potential jets control the differentiated
physical differential after applying the chart. The angular dilation cancels
before the composition estimate. -/
theorem norm_iteratedFDerivWithin_inward_core_differential_sub_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {a b J B w : ℝ}
    {F H F₀ H₀ : ℝ × ℝ × Space → ℝ}
    {t κ : E → ℝ} {y : E → UnitSphere}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hab : a < b) (hJ : J ≠ 0)
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (hF₀ : ContDiffOn ℝ ∞ F₀ (univ ×ˢ (Ici a ×ˢ univ)))
    (hH₀ : ContDiffOn ℝ ∞ H₀ (univ ×ˢ (Ici a ×ˢ univ)))
    (heF : EqOn F F₀ (univ ×ˢ (Icc a b ×ˢ univ)))
    (heH : EqOn H H₀ (univ ×ˢ (Icc a b ×ˢ univ)))
    (hκ : ∀ z ∈ s, κ z ∈ Icc a b)
    (n : ℕ)
    (hg : ContDiffOn ℝ ∞ (fun z ↦ (t z, κ z, J • (y z : Space))) s)
    (hgj : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (fun z ↦ (t z, κ z, J • (y z : Space))) s x‖ ≤ B ^ i)
    (hj : ∀ i ≤ n + 2,
      ‖iteratedFDerivWithin ℝ i F₀ (univ ×ˢ (Ici a ×ˢ univ)) (t x, κ x, J • (y x : Space)) -
        iteratedFDerivWithin ℝ i H₀ (univ ×ˢ (Ici a ×ˢ univ)) (t x, κ x, J • (y x : Space))‖ ≤ w) :
    let G := (F - H) ∘ inwardAngularDirection J⁻¹
    ‖iteratedFDerivWithin ℝ n (fun z ↦ inwardPhysicalDifferential J G
      (t z, κ z, (y z : Space))) s x‖ ≤ (n.factorial : ℝ) * w * B ^ n ∧
    ‖iteratedFDerivWithin ℝ n (fun z ↦ inwardPhysicalSecondDifferential J G
      (t z, κ z, (y z : Space))) s x‖ ≤ (n.factorial : ℝ) * w * B ^ n := by
  intro G
  let U : Set GraphPoint := univ ×ˢ (Icc a b ×ˢ univ)
  let V : Set GraphPoint := univ ×ˢ (Ici a ×ˢ univ)
  let g := fun z ↦ (t z, κ z, J • (y z : Space))
  let S := F - H
  let T := F₀ - H₀
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
  have hV : UniqueDiffOn ℝ V := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hUV : U ⊆ V := fun _ hz ↦ ⟨hz.1, hz.2.1.1, hz.2.2⟩
  have hmap : MapsTo g s U := fun z hz ↦ ⟨mem_univ _, hκ z hz, mem_univ _⟩
  have hxU := hmap hx
  have hxV := hUV hxU
  have hS : ContDiff ℝ ∞ S := hF.sub hH
  have hT : ContDiffOn ℝ ∞ T V := hF₀.sub hH₀
  have hEq : EqOn S T U := fun z hz ↦ congrArg₂ (· - ·) (heF hz) (heH hz)
  have hjet (i : ℕ) (hi : i ≤ n + 2) :
      ‖iteratedFDerivWithin ℝ i S U (g x)‖ ≤ w := by
    rw [iteratedFDerivWithin_congr hEq hxU,
      iteratedFDerivWithin_subset hUV hU hV (hT.of_le (by simp)) hxU,
      iteratedFDerivWithin_sub_apply ((hF₀ (g x) hxV).of_le (by simp))
        ((hH₀ (g x) hxV).of_le (by simp)) hV hxV]
    exact hj i hi
  have hd : ContDiff ℝ ∞ (fderiv ℝ S) := hS.fderiv_right (by simp)
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ S)) := hd.fderiv_right (by simp)
  have h₁ : EqOn (fderiv ℝ S) (fderivWithin ℝ S U) U :=
    fun z hz ↦ (fderivWithin_eq_fderiv (hU z hz) (hS.differentiable (by simp) z)).symm
  have h₂ : EqOn (fderiv ℝ (fderiv ℝ S)) (fderivWithin ℝ (fderivWithin ℝ S U) U) U := by
    intro z hz
    rw [← fderivWithin_eq_fderiv (hU z hz) (hd.differentiable (by simp) z),
      fderivWithin_congr' h₁ hz]
  have hphys (z : E) := inward_physical_differentials_of_dilation hJ
    (hS.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) (t z, κ z, (y z : Space))
  constructor
  · rw [iteratedFDerivWithin_congr (show EqOn _ (fderiv ℝ S ∘ g) s from
      fun z _ ↦ (hphys z).1) hx]
    exact norm_iteratedFDerivWithin_comp_le hd.contDiffOn hg (by simp) hU hs hmap hx
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_congr h₁ hxU, norm_iteratedFDerivWithin_fderivWithin hU hxU]
        exact hjet (i + 1) (by omega)) hgj
  · rw [iteratedFDerivWithin_congr (show EqOn _ (fderiv ℝ (fderiv ℝ S) ∘ g) s from
      fun z _ ↦ (hphys z).2) hx]
    exact norm_iteratedFDerivWithin_comp_le hdd.contDiffOn hg (by simp) hU hs hmap hx
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_congr h₂ hxU, norm_iteratedFDerivWithin_fderivWithin hU hxU,
          norm_iteratedFDerivWithin_fderivWithin hU hxU]
        exact hjet (i + 2) (by omega)) hgj

open AcousticJetParameters in
/-- Uniform differential budgets suffice for transfer. In particular the
reference velocity margin follows from the physical velocity margin and the
zeroth jet of the first differential error. -/
theorem eventually_inward_scaled_core_le_of_differentials
    {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 1 ≤ D) (p n : ℕ) (accuracy : ℝ) :
    ∃ loss : ℝ, ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {α : ℝ} {F H : ℝ × ℝ × Space → ℝ}
        {t κ : E → ℝ} {y : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let L := ε ^ 2 * ℓ
        let J := nullSphereRadius (α * L)
        let B := D * ε⁻¹ ^ p
        let g := fun z ↦ (t z, κ z, (y z : Space))
        UniqueDiffOn ℝ s → x ∈ s → 0 < α →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ContDiff ℝ ∞ F → ContDiff ℝ ∞ H →
        ContDiffOn ℝ ∞ t s → ContDiffOn ℝ ∞ κ s →
        ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s) →
        (∀ z ∈ s, e z 0 = (y z : Space)) →
        |J⁻¹| ≤ B → |L| ≤ B →
        (∀ z ∈ s, B⁻¹ ≤ phaseGraphRadial F (g z)) →
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s z‖ ≤ B) →
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun u ↦ (y u : Space)) s z‖ ≤ B) →
        (∀ z ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun u ↦ e u j) s z‖ ≤ B) →
        (∀ z ∈ s, ∀ i ≤ n,
          ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J F ∘ g) s z‖ ≤ B ∧
          ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J F ∘ g) s z‖ ≤ B) →
        (∀ z ∈ s, ∀ i ≤ n,
          ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J (F - H) ∘ g) s z‖ ≤ ε ^ loss ∧
          ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J (F - H) ∘ g) s z‖ ≤ ε ^ loss) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ scaledAcousticGraphRhs α L 0 F
          (t z) (κ z) (y z)) s x‖ ≤
          ‖iteratedFDerivWithin ℝ n (fun z ↦ acousticModelGraphRhs J L 0 H
            (t z) (κ z) (y z)) s x‖ + C * ε ^ accuracy := by
  let A : ℝ := 2 * (2 : ℝ) ^ (2 * n)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  let D' := A * (2 * D) ^ 3
  have hD' : 1 ≤ D' := one_le_mul_of_one_le_of_one_le hA
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hD))
  obtain ⟨m, C, hC, hc⟩ := eventually_inward_scaled_core_le_of_parameter_jets hℓ hD' (p * 3) n accuracy
  let loss : ℝ := max ((p : ℝ) + 1) (accuracy + m + (p * 3 : ℕ) + 1)
  refine ⟨loss, C, hC, ?_⟩
  have hD₀ := zero_lt_one.trans_le hD
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ min 1 ((4 * D)⁻¹) :=
    nhdsWithin_le_nhds (Iic_mem_nhds (lt_min zero_lt_one (by positivity)))
  have hsmaller : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ D'⁻¹ :=
    nhdsWithin_le_nhds (Iic_mem_nhds (inv_pos.mpr (zero_lt_one.trans_le hD')))
  filter_upwards [hc, hsmall, hsmaller, eventually_rounded_radial_scale_le_pow hℓ 0,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hc hε₁ hε₂ hα₁ hε
  intro E _ _ s x α F H t κ y e L J B g hs hx hα hr hF hH ht hκ hy he he₀
    hJ hL hRf hκj hyj hej hFj hdiff
  have hp : 0 < ε := hε
  have hp₁ := hε₁.trans (min_le_left _ _)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ ((one_le_inv₀ hp).2 hp₁))
  let M := A * (2 * B) ^ 3
  have h2B : 1 ≤ 2 * B := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  have hBM : 2 * B ≤ M := by
    exact (show 2 * B ≤ (2 * B) ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ h2B (show 1 ≤ (3 : ℕ) by omega)).trans
        (le_mul_of_one_le_left (by positivity) hA)
  have hB₂ : B ≤ 2 * B := le_mul_of_one_le_left (zero_le_one.trans hB) (by norm_num)
  have hM : 1 ≤ M := h2B.trans hBM
  have hMeq : M = D' * ε⁻¹ ^ (p * 3) := by
    dsimp only [M, B, D']
    rw [show 2 * (D * ε⁻¹ ^ p) = (2 * D) * ε⁻¹ ^ p by ring, mul_pow, pow_mul]
    ring
  have hsmallw : ε ^ loss ≤ (4 * B)⁻¹ := by
    refine (Real.rpow_le_rpow_of_exponent_ge hp hp₁ (le_max_left _ _)).trans ?_
    rw [Real.rpow_add hp, Real.rpow_natCast, Real.rpow_one]
    have he4 := hε₁.trans (min_le_right _ _)
    calc
      ε ^ p * ε ≤ ε ^ p * (4 * D)⁻¹ := mul_le_mul_of_nonneg_left he4 (by positivity)
      _ = (4 * B)⁻¹ := by dsimp only [B]; rw [← mul_assoc, inv_pow, mul_inv_rev (4 * D), inv_inv]
  have hw₁ : ε ^ loss ≤ 1 := hsmallw.trans
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hB))
  have hHj (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J H ∘ g) s z‖ ≤ 2 * B ∧
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J H ∘ g) s z‖ ≤ 2 * B := by
    have e₁ : inwardPhysicalDifferential J (F - H) ∘ g =
        (inwardPhysicalDifferential J F ∘ g) - (inwardPhysicalDifferential J H ∘ g) := by
      funext u
      simp only [Function.comp_apply, Pi.sub_apply, inwardPhysicalDifferential,
        fderiv_sub (hF.differentiable (by simp) (g u)) (hH.differentiable (by simp) (g u)),
        ContinuousLinearMap.sub_comp]
    have e₂ : inwardPhysicalSecondDifferential J (F - H) ∘ g =
        (inwardPhysicalSecondDifferential J F ∘ g) - (inwardPhysicalSecondDifferential J H ∘ g) := by
      have h₁ : fderiv ℝ (F - H) = fderiv ℝ F - fderiv ℝ H := funext fun u ↦
        fderiv_sub (hF.differentiable (by simp) u) (hH.differentiable (by simp) u)
      funext u
      simp only [Function.comp_apply, Pi.sub_apply, inwardPhysicalSecondDifferential, h₁,
        fderiv_sub ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (g u))
          ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (g u)),
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    have hg := ht.prodMk (hκ.prodMk hy)
    have hj {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {f h : E → T}
        (hf : ContDiffOn ℝ ∞ f s) (hh : ContDiffOn ℝ ∞ h s)
        (hfB : ‖iteratedFDerivWithin ℝ i f s z‖ ≤ B)
        (hhB : ‖iteratedFDerivWithin ℝ i (f - h) s z‖ ≤ ε ^ loss) :
        ‖iteratedFDerivWithin ℝ i h s z‖ ≤ 2 * B := by
      rw [iteratedFDerivWithin_sub_apply ((hf z hz).of_le (by simp))
        ((hh z hz).of_le (by simp)) hs hz] at hhB
      calc
        _ ≤ ‖iteratedFDerivWithin ℝ i f s z - iteratedFDerivWithin ℝ i h s z‖ +
            ‖iteratedFDerivWithin ℝ i f s z‖ := by
          simpa only [add_comm, norm_sub_rev] using
            norm_le_insert' (iteratedFDerivWithin ℝ i h s z) (iteratedFDerivWithin ℝ i f s z)
        _ ≤ ε ^ loss + B := add_le_add hhB hfB
        _ ≤ 2 * B := by linarith only [hw₁, hB]
    have smooth₁ {G : GraphPoint → ℝ} (hG : ContDiff ℝ ∞ G) :
        ContDiffOn ℝ ∞ (inwardPhysicalDifferential J G ∘ g) s :=
      ((hG.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hg).clm_comp contDiffOn_const
    have smooth₂ {G : GraphPoint → ℝ} (hG : ContDiff ℝ ∞ G) :
        ContDiffOn ℝ ∞ (inwardPhysicalSecondDifferential J G ∘ g) s :=
      contDiffOn_const.clm_comp
        ((((hG.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp_contDiffOn
          hg).clm_comp contDiffOn_const)
    exact ⟨hj (smooth₁ hF) (smooth₁ hH)
        (hFj z hz i hi).1 (e₁ ▸ (hdiff z hz i hi).1),
      hj (smooth₂ hF) (smooth₂ hH)
        (hFj z hz i hi).2 (e₂ ▸ (hdiff z hz i hi).2)⟩
  have hb (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) (G : ℝ × ℝ × Space → ℝ)
      (hG : ContDiff ℝ ∞ G)
      (hj : ∀ l ≤ i, ‖iteratedFDerivWithin ℝ l (inwardPhysicalDifferential J G ∘ g) s z‖ ≤ 2 * B)
      (hk : ∀ l ≤ i, ‖iteratedFDerivWithin ℝ l (inwardPhysicalSecondDifferential J G ∘ g) s z‖ ≤ 2 * B) :
      ‖iteratedFDerivWithin ℝ i (inwardAcousticParameters J L 0 G t κ y e) s z‖ ≤ M := by
    refine (norm_iteratedFDerivWithin_inwardAcousticParameters_le hs hz hG ht hκ hy he
      h2B (hJ.trans hB₂) (hL.trans hB₂) (by simpa only [abs_zero] using zero_le_one.trans h2B)
      hj hk (fun l hl ↦ (hκj z hz l (hl.trans hi)).trans hB₂)
      (fun l hl ↦ (hyj z hz l (hl.trans hi)).trans hB₂)
      (fun j l hl ↦ (hej z hz j l (hl.trans hi)).trans hB₂)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hi)) (by norm_num)) (by positivity)
  have hq (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) :=
    hb z hz i hi F hF (fun l hl ↦ ((hFj z hz l (hl.trans hi)).1).trans hB₂)
      (fun l hl ↦ ((hFj z hz l (hl.trans hi)).2).trans hB₂)
  have hq₀ (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) :=
    hb z hz i hi H hH (fun l hl ↦ (hHj z hz l (hl.trans hi)).1)
      (fun l hl ↦ (hHj z hz l (hl.trans hi)).2)
  have hαM : |α| ≤ M := by
    rw [abs_of_pos hα]
    exact (hα₁ α hα hr).trans (by simpa only [pow_zero] using hM)
  have hsize (z : E) (hz : z ∈ s) : ‖withAlpha α
      (inwardAcousticParameters J L 0 F t κ y e z)‖ ≤ M := by
    have h0 := hq z hz 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero] at h0
    have h₁ : ‖(inwardAcousticParameters J L 0 F t κ y e z).1‖ ≤ M :=
      (le_max_left _ _).trans h0
    have h₃ := hκj z hz 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h₃
    exact (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).2
      ⟨fun j ↦ (Real.norm_eq_abs _) ▸ (norm_le_pi_norm _ j).trans h₁,
        hL.trans (hB₂.trans hBM), h₃.trans (hB₂.trans hBM),
        by
          change |(0 : ℝ)| ≤ M
          rw [abs_zero]
          exact zero_le_one.trans hM, hαM⟩
  have hmargin (z : E) (hz : z ∈ s) : M⁻¹ ≤ phaseGraphRadial H (g z) := by
    let v : GraphPoint := (0, 1, 0)
    have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
    have hdir : inwardAngularDirection J v = v := by
      change ((0, 1, J⁻¹ • (0 : Space)) : GraphPoint) = (0, 1, 0)
      rw [smul_zero]
    have hvel : phaseGraphRadial F (g z) - phaseGraphRadial H (g z) =
        2 * inwardPhysicalDifferential J (F - H) (g z) v := by
      rw [inwardPhysicalDifferential, ContinuousLinearMap.comp_apply, hdir,
        fderiv_sub (hF.differentiable (by simp) (g z)) (hH.differentiable (by simp) (g z))]
      change 2 * fderiv ℝ F (g z) v - 2 * fderiv ℝ H (g z) v =
        2 * (fderiv ℝ F (g z) v - fderiv ℝ H (g z) v)
      ring
    have hj := (hdiff z hz 0 (Nat.zero_le n)).1
    rw [norm_iteratedFDerivWithin_zero] at hj
    have hnorm := (inwardPhysicalDifferential J (F - H) (g z)).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at hnorm
    have hBne : B ≠ 0 := (zero_lt_one.trans_le hB).ne'
    have hhalf : 2 * (4 * B)⁻¹ = (2 * B)⁻¹ := by
      field_simp
      norm_num
    have hh : phaseGraphRadial F (g z) - phaseGraphRadial H (g z) ≤ (2 * B)⁻¹ := by
      rw [hvel, ← hhalf]
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hnorm.trans (hj.trans hsmallw))) (by norm_num)
    have hrec : B⁻¹ = 2 * (2 * B)⁻¹ := by field_simp
    have hRh : (2 * B)⁻¹ ≤ phaseGraphRadial H (g z) := by
      have hf := hRf z hz
      rw [hrec] at hf
      linarith only [hf, hh]
    exact ((inv_le_inv₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le h2B)).2 hBM).trans hRh
  have hpar (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ (inwardAcousticParameters J L 0 F t κ y e z).1 -
        (inwardAcousticParameters J L 0 H t κ y e z).1) s x‖ ≤ ε ^ (accuracy + (m : ℝ)) := by
    refine (norm_iteratedFDerivWithin_inwardAcousticParameters_sub_le hs hx hF hH ht hκ hy he
      h2B (Real.rpow_pos_of_pos hp loss) (hJ.trans hB₂)
      (fun l hl ↦ (hdiff x hx l (hl.trans hi)).1)
      (fun l hl ↦ (hdiff x hx l (hl.trans hi)).2)
      (fun l hl ↦ (hκj x hx l (hl.trans hi)).trans hB₂)
      (fun l hl ↦ (hyj x hx l (hl.trans hi)).trans hB₂)
      (fun j l hl ↦ (hej x hx j l (hl.trans hi)).trans hB₂)).trans ?_
    have hfac : 2 * (2 : ℝ) ^ (2 * i) * (2 * B) ^ 3 ≤ M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hi)) (by norm_num)) (by positivity)
    refine (mul_le_mul_of_nonneg_right hfac (by positivity)).trans ?_
    rw [hMeq]
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hp₁ (le_max_right _ _)) (by positivity)).trans ?_
    rw [inv_pow, ← Real.rpow_natCast (x := ε) (n := p * 3), ← Real.rpow_neg hp.le,
      mul_assoc, ← Real.rpow_add hp,
      show -(↑(p * 3) : ℝ) + (accuracy + ↑m + ↑(p * 3) + 1) = accuracy + ↑m + 1 by ring,
      Real.rpow_add hp, Real.rpow_one, mul_left_comm]
    apply mul_le_of_le_one_right (by positivity)
    exact (mul_le_mul_of_nonneg_left hε₂ (zero_le_one.trans hD')).trans_eq
      (mul_inv_cancel₀ (zero_lt_one.trans_le hD').ne')
  rw [hMeq] at hsize hmargin hq hq₀
  exact hc hs hx hα hr hF hH ht hκ hy he he₀ hsize
    (fun z hz ↦ by
      rw [← hMeq]
      exact ((inv_le_inv₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hB)).2
        (hB₂.trans hBM)).trans (hRf z hz))
    hmargin (hq x hx) (hq₀ x hx) hpar

private theorem exists_graph_half_slab_extension {a : ℝ} {T : GraphPoint → ℝ}
    (hT : ContDiffOn ℝ ∞ T (univ ×ˢ (Ici a ×ˢ univ))) :
    ∃ H : GraphPoint → ℝ, ContDiff ℝ ∞ H ∧ EqOn H T (univ ×ˢ (Ici a ×ˢ univ)) := by
  let σ (z : ℝ × ℝ × Space) : ℝ × ℝ × Space := (z.2.1, z.1, z.2.2)
  have hσ : ContDiff ℝ ∞ σ := contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  have h := hT.comp hσ.contDiffOn
    (show MapsTo σ (Ici a ×ˢ (univ : Set (ℝ × Space))) (univ ×ˢ (Ici a ×ˢ univ)) from
      fun _ hz ↦ ⟨mem_univ _, hz.1, mem_univ _⟩)
  obtain ⟨g, hg, he, _, _⟩ := exists_contDiff_halfSpace_extension a h
  refine ⟨g ∘ σ, hg.comp hσ, ?_⟩
  intro z hz
  exact he (show σ z ∈ Ici a ×ˢ (univ : Set (ℝ × Space)) from ⟨hz.2.1, mem_univ _⟩)

/-- Compare the exact scaled, radially replaced and tapered graph with the
round model of the untapered Taylor potential. Polynomial physical jet
budgets and the decaying correction are sufficient to choose a single
Taylor degree and threshold. The starting radius may vary with epsilon. -/
theorem eventually_inward_scaled_core_le_taylor_model
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 4 ≤ D)
    (n minimumDegree p q : ℕ) (hp : 1 ≤ p) (accuracy : ℝ) (Ω : ℝ × ℝ) :
    ∃ j ≥ minimumDegree, ∃ h : ℕ, ∃ C ≥ (0 : ℝ), ∀ W ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {a α : ℝ} {F : ℝ × ℝ × Space → ℝ}
        {U : InwardSpherePoint → ℝ} {v : ℝ → ℝ}
        {t κ : E → ℝ} {y : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let L := ε ^ 2 * ℓ
        let J := nullSphereRadius (α * L)
        let K := radialCut ε
        let B := D * ε⁻¹ ^ p
        let g := fun z ↦ (t z, κ z, J • (y z : Space))
        let V : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
        let F₀ := inwardPhysicalTaperedGraph K ε Ω (inwardRadialPotential α L v) U
        let T₀ := fun z : ℝ × ℝ × Space ↦
          inwardRadialTaylorPotential c ℓ ε j z.2.1 + U (inwardPhysicalPhaseMap Ω ε z)
        let G := F ∘ inwardAngularDirection J⁻¹
        UniqueDiffOn ℝ s → x ∈ s → a ∈ Icc (1 / 2 : ℝ) 1 →
        0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ContDiff ℝ ∞ v →
        (∀ t : ℝ, 0 < t →
          DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
          ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
            2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
        (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
        ContDiffOn ℝ ∞ U (inwardSphereDomain a) →
        ContDiff ℝ ∞ F → EqOn F F₀ (univ ×ˢ (Icc a (2 * K) ×ˢ univ)) →
        ContDiffOn ℝ ∞ t s → ContDiffOn ℝ ∞ κ s →
        ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s →
        (∀ k, ContDiffOn ℝ ∞ (fun z ↦ e z k) s) →
        (∀ z ∈ s, e z 0 = (y z : Space)) →
        (∀ z ∈ s, κ z ∈ Icc a (2 * K)) →
        J ≠ 0 → |J⁻¹| ≤ B → |L| ≤ B →
        (∀ z ∈ s, 1 / (2 * κ z) ≤ phaseGraphRadial G (t z, κ z, (y z : Space))) →
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s z‖ ≤ B) →
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun u ↦ (y u : Space)) s z‖ ≤ B) →
        (∀ z ∈ s, ∀ k i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun u ↦ e u k) s z‖ ≤ B) →
        (∀ z ∈ s, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i g s z‖ ≤ B ^ i) →
        (∀ z ∈ s, ∀ i ≤ n + 2, ‖iteratedFDerivWithin ℝ i F₀ V (g z)‖ ≤ B) →
        (∀ z ∈ s, K / 4 ≤ κ z → ∀ i ≤ n + 3,
          ‖iteratedFDerivWithin ℝ i U (inwardSphereDomain a)
            (inwardPhysicalPhaseMap Ω ε (g z))‖ ≤
            W * ε⁻¹ ^ q / (1 + κ z / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ scaledAcousticGraphRhs α L 0 G
          (t z) (κ z) (y z)) s x‖ ≤
          ‖iteratedFDerivWithin ℝ n (fun z ↦ inwardRoundModelResidualWithin a J L
            (T₀ ∘ inwardAngularDirection J⁻¹) (t z) (κ z) (y z)) s x‖ + C * ε ^ accuracy := by
  have hD₁ : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 4).trans hD
  have hf₁ : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  let D' := (n.factorial : ℝ) * D ^ (n + 1)
  have hD' : 1 ≤ D' := one_le_mul_of_one_le_of_one_le hf₁ (one_le_pow₀ hD₁)
  obtain ⟨loss, C, hC, htransfer⟩ :=
    eventually_inward_scaled_core_le_of_differentials hℓ hD' (p * (n + 1)) n accuracy
  let prec := loss + ((q + p * n : ℕ) : ℝ) + 1
  obtain ⟨j, hj, h, C₀, hC₀, herror⟩ :=
    eventually_inwardPhysicalTaperedGraph_sub_taylor_le hc hrec hℓ
      (n + 2) minimumDegree 0 prec Ω
  refine ⟨j, hj, h, C, hC, ?_⟩
  intro W hW
  let C' := (n.factorial : ℝ) * D ^ n * (C₀ * (1 + W))
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ min 1 ((1 + C')⁻¹) :=
    nhdsWithin_le_nhds (Iic_mem_nhds (lt_min zero_lt_one (by positivity)))
  filter_upwards [htransfer, herror, heps,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε htransfer herror hes hε
  intro E _ _ s x a α F U v t κ y e L J K B g V F₀ T₀ G hs hx ha hα hαhalf hround hv hvEq hvCmp
    hU hF heF ht hκ hy he he₀ hκrange hJ hJi hL hRf hκj hyj hej hgj hFj hdec
  have hp₀ : 0 < ε := hε
  have hp₁ := hes.trans (min_le_left _ _)
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hp₀).2 hp₁
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD₁ (one_le_pow₀ hInv)
  have hK₁ : 1 ≤ K := by
    rw [← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁ (by norm_num)
  have hK₂ : K ≤ ε⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁ (by norm_num)
  have hab : a < 2 * K := by linarith only [ha.2, hK₁]
  let M := D' * ε⁻¹ ^ (p * (n + 1))
  have hMeq : M = (n.factorial : ℝ) * B ^ (n + 1) := by
    dsimp only [M, D', B]
    rw [mul_pow, pow_mul]
    ring
  have hBM : B ≤ M := by
    rw [hMeq]
    exact ((show B ≤ B ^ (n + 1) by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ n + 1 by omega))).trans
        (le_mul_of_one_le_left (by positivity) hf₁)
  have hL₀ : 0 < L := mul_pos (pow_pos hp₀ _) hℓ
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.1
  have hphase : MapsTo (inwardPhysicalPhaseMap Ω ε) V (inwardSphereDomain a) := by
    intro z hz
    rw [inwardPhysicalPhaseMap_apply]
    exact ⟨hz.2.1, mem_univ _⟩
  have hGb : ContDiffOn ℝ ∞ (inwardRadialPotential α L v) (Ici a) :=
    (contDiffOn_inwardRadialPotential hα hL₀ hv).mono (fun _ hz ↦ ha₀.trans_le hz)
  have hF₀ : ContDiffOn ℝ ∞ F₀ V := by
    have hpot := contDiffOn_inwardTaperedGraph (K := K) hGb hU
    refine (hpot.comp (inwardPhysicalPhaseMap Ω ε).contDiff.contDiffOn hphase).congr ?_
    intro z _
    change inwardTaperedGraph K (inwardRadialPotential α L v) U
      (z.2.1, z.2.2, (z.1 / ε) • Ω) =
        inwardTaperedGraph K (inwardRadialPotential α L v) U (inwardPhysicalPhaseMap Ω ε z)
    rw [inwardPhysicalPhaseMap_apply]
  have hrad : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ ε j) (Ici a) :=
    fun _ hz ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε j (ha₀.trans_le hz)).contDiffWithinAt
  have hT₀ : ContDiffOn ℝ ∞ T₀ V :=
    (hrad.comp contDiff_snd.fst.contDiffOn
      (show MapsTo (fun z : GraphPoint ↦ z.2.1) V (Ici a) from fun _ hz ↦ hz.2.1)).add
      (hU.comp (inwardPhysicalPhaseMap Ω ε).contDiff.contDiffOn hphase)
  obtain ⟨H, hH, heH⟩ := exists_graph_half_slab_extension hT₀
  let T := inwardAngularDirection J⁻¹
  have hT (z : GraphPoint) : T z = (z.1, z.2.1, J • z.2.2) := by
    change (z.1, z.2.1, (J⁻¹)⁻¹ • z.2.2) = _
    rw [inv_inv]
  have hg : ContDiffOn ℝ ∞ g s :=
    ht.prodMk (hκ.prodMk (hy.const_smul J))
  have hbound (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J G ∘
        fun u ↦ (t u, κ u, (y u : Space))) s z‖ ≤ M ∧
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J G ∘
        fun u ↦ (t u, κ u, (y u : Space))) s z‖ ≤ M := by
    have hb := norm_iteratedFDerivWithin_inward_core_differential_sub_le hs hz hab hJ
      hF (contDiff_const (c := (0 : ℝ))) hF₀
      (contDiff_const (c := (0 : ℝ))).contDiffOn heF
      (fun _ _ ↦ rfl) hκrange i hg (fun k hk hki ↦ hgj z hz k hk (hki.trans hi))
      (w := B) (fun k hk ↦ by
        rw [iteratedFDerivWithin_fun_zero, sub_zero]
        exact hFj z hz k (by omega))
    have he_zero : (F - (fun _ : GraphPoint ↦ (0 : ℝ))) = F := sub_zero F
    simp only [he_zero] at hb
    have hfac : (i.factorial : ℝ) * B * B ^ i ≤ M := by
      rw [hMeq, mul_assoc, ← pow_succ']
      exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hi))
        (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity)
    exact ⟨(hb.1.trans hfac), (hb.2.trans hfac)⟩
  have heH' : EqOn H T₀ (univ ×ˢ (Icc a (2 * K) ×ˢ univ)) := by
    intro z hz
    exact heH (show z ∈ V from ⟨hz.1, hz.2.1.1, hz.2.2⟩)
  have hdiff (z : E) (hz : z ∈ s) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalDifferential J (G - H ∘ T) ∘
        fun u ↦ (t u, κ u, (y u : Space))) s z‖ ≤ ε ^ loss ∧
      ‖iteratedFDerivWithin ℝ i (inwardPhysicalSecondDifferential J (G - H ∘ T) ∘
        fun u ↦ (t u, κ u, (y u : Space))) s z‖ ≤ ε ^ loss := by
    have hb := norm_iteratedFDerivWithin_inward_core_differential_sub_le hs hz hab hJ
      hF hH hF₀ hT₀ heF heH'
      hκrange i hg (fun k hk hki ↦ hgj z hz k hk (hki.trans hi))
      (w := C₀ * (1 + W * ε⁻¹ ^ q) * ε ^ prec)
      (fun k hk ↦ herror α hα hαhalf hround v hv hvEq hvCmp ha.1 (by positivity) hU
        (g z) (hκrange z hz) (by simpa only [neg_zero, Real.rpow_zero, mul_one] using hdec z hz) k (by omega))
    have hef : (F - H) ∘ inwardAngularDirection J⁻¹ = G - H ∘ T := rfl
    rw [hef] at hb
    have hbudget : (i.factorial : ℝ) * (C₀ * (1 + W * ε⁻¹ ^ q) * ε ^ prec) * B ^ i ≤ ε ^ loss := by
      have hweight : 1 + W * ε⁻¹ ^ q ≤ (1 + W) * ε⁻¹ ^ q := by
        rw [add_mul, one_mul]
        exact add_le_add (one_le_pow₀ hInv) le_rfl
      have hfac : (i.factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hi)
      have heC : C' * ε ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp₀.le).trans ?_
        exact (mul_le_mul_of_nonneg_left (hes.trans (min_le_right _ _)) (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      calc
        _ ≤ (n.factorial : ℝ) * (C₀ * ((1 + W) * ε⁻¹ ^ q) * ε ^ prec) * B ^ n :=
          mul_le_mul (mul_le_mul hfac (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hweight hC₀) (by positivity))
            (by positivity) (by positivity)) (pow_le_pow_right₀ hB hi) (by positivity) (by positivity)
        _ = C' * (ε⁻¹ ^ (q + p * n) * ε ^ prec) := by
          dsimp only [C', B]
          rw [mul_pow, ← pow_mul, pow_add]
          ring
        _ = C' * ε * ε ^ loss := by
          rw [inv_pow, ← Real.rpow_natCast (x := ε) (n := q + p * n), ← Real.rpow_neg hp₀.le,
            ← Real.rpow_add hp₀, show -(↑(q + p * n) : ℝ) + prec = 1 + loss by dsimp [prec]; ring,
            Real.rpow_add hp₀, Real.rpow_one]
          ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) heC
    exact ⟨hb.1.trans hbudget, hb.2.trans hbudget⟩
  have hR (z : E) (hz : z ∈ s) : M⁻¹ ≤ phaseGraphRadial G (t z, κ z, (y z : Space)) := by
    have hκ₀ := ha₀.trans_le (hκrange z hz).1
    have hfour : 4 * ε⁻¹ ≤ B :=
      mul_le_mul hD (by simpa only [pow_one] using pow_le_pow_right₀ hInv hp) (inv_nonneg.mpr hp₀.le) (hD.trans' (by norm_num))
    apply inv_le_phaseGraphRadial_of_inward_slab (c := 1 / 2) hκ₀ (hκrange z hz).2
      (zero_lt_one.trans_le (hB.trans hBM)) _ (by simpa only [div_div] using hRf z hz)
    linarith only [hK₂, hfour.trans hBM]
  have hb := htransfer hs hx hα hround (hF.comp T.contDiff) (hH.comp T.contDiff) ht hκ hy he he₀
    (hJi.trans hBM) (hL.trans hBM) hR
    (fun z hz i hi ↦ (hκj z hz i hi).trans hBM)
    (fun z hz i hi ↦ (hyj z hz i hi).trans hBM)
    (fun z hz k i hi ↦ (hej z hz k i hi).trans hBM) hbound hdiff
  have hEq : EqOn (fun z ↦ acousticModelGraphRhs J L 0 (H ∘ T) (t z) (κ z) (y z))
      (fun z ↦ inwardRoundModelResidualWithin a J L (T₀ ∘ T) (t z) (κ z) (y z)) s := by
    intro z hz
    apply acousticModelGraphRhs_eq_inwardRoundModelResidualWithin_of_eqOn hab
      (hH.comp T.contDiff) (hT₀.comp T.contDiff.contDiffOn _) _ (hκrange z hz)
    · intro w hw
      rw [hT]
      exact ⟨mem_univ _, hw.2.1, mem_univ _⟩
    · intro w hw
      apply heH
      rw [hT]
      exact ⟨mem_univ _, hw.2.1.1, mem_univ _⟩
  rwa [iteratedFDerivWithin_congr hEq hx] at hb

/-- The physical-position Taylor reference and the round patched history
give the same round model on the sphere. The identity includes the initial
radius and holds even when their normal extensions differ. -/
theorem InwardSequenceStage.inwardRoundModelResidualWithin_physical_taylor
    {N Λ : ℕ} {a aStar J D d D₁ ℓ ε : ℝ} {c : ℕ → ℝ} (hc : c 0 = 1)
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {A : IncidentLabels N Λ} {r j : ℕ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)}
    (hb : InwardSequenceStage.Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S)
    (ha : 0 < a) (k : Fin P.count) (t : ℝ) (κ : Ici a) (y : UnitSphere) :
    let Ω := (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))
    let T := fun z : ℝ × ℝ × Space ↦ inwardRadialTaylorPotential c ℓ ε j z.2.1 +
      S.physicalCorrection P A r ε (inwardPhysicalPhaseMap Ω ε z)
    inwardRoundModelResidualWithin a J (ε ^ 2 * ℓ) (T ∘ inwardAngularDirection J⁻¹) t κ y =
      inwardRoundModelResidualWithin a J (ε ^ 2 * ℓ)
        (S.inwardRoundPatchedPotential P A c ℓ ε r (2 * j)) t κ y := by
  intro Ω T
  let F := T ∘ inwardAngularDirection J⁻¹
  let H := S.inwardRoundPatchedPotential P A c ℓ ε r (2 * j)
  let V : Set GraphPoint := univ ×ˢ (Ici a ×ˢ univ)
  have hdir (z : GraphPoint) : inwardAngularDirection J⁻¹ z = (z.1, z.2.1, J • z.2.2) := by
    change (z.1, z.2.1, (J⁻¹)⁻¹ • z.2.2) = _
    rw [inv_inv]
  have hm : MapsTo (inwardPhysicalPhaseMap Ω ε) V (inwardSphereDomain a) := by
    intro z hz
    rw [inwardPhysicalPhaseMap_apply]
    exact ⟨hz.2.1, mem_univ _⟩
  have hU := S.contDiffOn_physicalCorrection P A r ε
    (fun i _ hi ↦ hb.rapid_sphere_fast P S ha.le i hi)
  have hrad : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ ε j) (Ici a) :=
    fun _ hz ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε j (ha.trans_le hz)).contDiffWithinAt
  have hT : ContDiffOn ℝ ∞ T V :=
    (hrad.comp contDiff_snd.fst.contDiffOn
      (show MapsTo (fun z : GraphPoint ↦ z.2.1) V (Ici a) from fun _ hz ↦ hz.2.1)).add
      (hU.comp (inwardPhysicalPhaseMap Ω ε).contDiff.contDiffOn hm)
  have hF : ContDiffOn ℝ ∞ F V :=
    hT.comp (inwardAngularDirection J⁻¹).contDiff.contDiffOn (by
      intro z hz
      rw [hdir]
      exact ⟨mem_univ _, hz.2.1, mem_univ _⟩)
  have hH : ContDiffOn ℝ ∞ H V :=
    (round_patched_potential_smooth P S hb ha c ℓ ε (2 * j) k).1
  have he (τ : ℝ) (u : Ici a) (x : UnitSphere) : F (τ, u, (x : Space)) = H (τ, u, (x : Space)) := by
    dsimp only [F, Function.comp_apply]
    rw [hdir, show H (τ, u, (x : Space)) = _ from
      S.inwardRoundPatchedPotential_eq_radialTaylor P A hc ℓ ε r j _ u.property]
    dsimp only [T]
    simp only [inwardPhysicalPhaseMap_apply, S.physicalCorrection_smul, Ω]
  have hangle : sphericalLaplaceAtRadius J (fun x ↦ F (t, κ, x)) y =
      sphericalLaplaceAtRadius J (fun x ↦ H (t, κ, x)) y := by
    unfold sphericalLaplaceAtRadius
    exact congrArg ((J ^ 2)⁻¹ * ·) (sphericalLaplaceAt_congr
      ((angular_slice_smooth hF t κ).contDiffAt.of_le (by simp))
      ((angular_slice_smooth hH t κ).contDiffAt.of_le (by simp))
      (Filter.Eventually.of_forall (he t κ)))
  exact round_model_residual_congr_slice hF hH κ y (fun t κ ↦ he t κ y) hangle

private abbrev FramePoint := Space × Space × Space

private def frameReflectionEntry (z : FramePoint) : Space :=
  (2 * (⟪z.1 + z.2.2, z.2.1⟫_ℝ / ⟪z.1 + z.2.2, z.1 + z.2.2⟫_ℝ)) •
    (z.1 + z.2.2) - z.2.1

private def frameReflectionOpen : Set FramePoint :=
  {z | 0 < ⟪z.1 + z.2.2, z.1 + z.2.2⟫_ℝ}

private theorem isOpen_frameReflectionOpen : IsOpen frameReflectionOpen := by
  exact isOpen_lt continuous_const ((continuous_fst.add continuous_snd.snd).inner
    (continuous_fst.add continuous_snd.snd))

private theorem contDiffOn_frameReflectionEntry : ContDiffOn ℝ ∞ frameReflectionEntry frameReflectionOpen := by
  have h : ContDiff ℝ ∞ (fun z : FramePoint ↦ z.1 + z.2.2) := contDiff_fst.add contDiff_snd.snd
  exact ((contDiffOn_const.mul ((h.inner ℝ contDiff_snd.fst).contDiffOn.div
    (h.inner ℝ h).contDiffOn (fun z hz ↦ (show 0 < ⟪z.1 + z.2.2, z.1 + z.2.2⟫_ℝ from hz).ne'))).smul h.contDiffOn).sub
    contDiff_snd.fst.contDiffOn

private theorem exists_moving_frame_jets (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {s : Set E} {y : E → UnitSphere} (p : UnitSphere) {B : ℝ},
      UniqueDiffOn ℝ s → 1 ≤ B →
      ContDiffOn ℝ ∞ (fun z ↦ (y z : Space)) s →
      (∀ z ∈ s, dist (y z) p ≤ 1 / 4) →
      (∀ z ∈ s, ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDerivWithin ℝ i (fun w ↦ (y w : Space)) s z‖ ≤ B ^ i) →
      ∃ e : E → OrthonormalBasis (Fin 3) ℝ Space,
        (∀ z ∈ s, e z 0 = (y z : Space)) ∧
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s) ∧
        ∀ z ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun w ↦ e w j) s z‖ ≤ C * B ^ n := by
  classical
  let V := frameReflectionOpen
  let K : Set FramePoint := Metric.closedBall 0 1 ∩
    {z | 1 ≤ ⟪z.1 + z.2.2, z.1 + z.2.2⟫_ℝ}
  have hV : IsOpen V := isOpen_frameReflectionOpen
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ((continuous_fst.add continuous_snd.snd).inner
      (continuous_fst.add continuous_snd.snd)))
  have hsub : K ⊆ V := fun z hz ↦
    (show 0 < ⟪z.1 + z.2.2, z.1 + z.2.2⟫_ℝ from zero_lt_one.trans_le hz.2)
  have hbdd (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ i frameReflectionEntry V z‖ ≤ A := by
    obtain ⟨A, hA⟩ := hK.bddAbove_image
      ((contDiffOn_frameReflectionEntry.continuousOn_iteratedFDerivWithin
        (by simp : (i : ℕ∞ω) ≤ ∞) hV.uniqueDiffOn).norm.mono hsub)
    exact ⟨max 0 A, le_max_left _ _, fun z hz ↦ (hA ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  choose A hA hj using hbdd
  let T := 1 + ∑ i ∈ Finset.range (n + 1), A i
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hA i)
  refine ⟨(n.factorial : ℝ) * T, one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) hT, ?_⟩
  intro E _ _ s y p B hs hB hy hdist hyj
  obtain ⟨b, hbp⟩ := exists_orthonormalBasis_radial p
  let Q (z : E) := (ℝ ∙ ((p : Space) + (y z : Space))).reflection
  let e (z : E) := b.map (Q z)
  have he₀ (z : E) : e z 0 = (y z : Space) := by
    rw [OrthonormalBasis.map_apply, hbp]
    change (ℝ ∙ ((p : Space) + (y z : Space))).reflection (p : Space) = _
    have h := Submodule.reflection_sub (v := (p : Space)) (w := -(y z : Space)) (by
      rw [norm_neg, mem_sphere_zero_iff_norm.mp p.property, mem_sphere_zero_iff_norm.mp (y z).property])
    rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at h
    exact h
  let g (j : Fin 3) (z : E) : FramePoint := (p, b j, y z)
  have hg (j : Fin 3) : ContDiffOn ℝ ∞ (g j) s :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hy)
  have hgK (j : Fin 3) : MapsTo (g j) s K := by
    intro z hz
    have hp := mem_sphere_zero_iff_norm.mp p.property
    have hw := mem_sphere_zero_iff_norm.mp (y z).property
    have hb := b.orthonormal.norm_eq_one j
    have hd : ‖(y z : Space) - p‖ ≤ 1 / 4 := hdist z hz
    have hnorm := norm_sub_le ((p : Space) + (y z : Space)) ((y z : Space) - p)
    rw [show (p : Space) + (y z : Space) - ((y z : Space) - p) = (2 : ℝ) • (p : Space) by
      module, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp, mul_one] at hnorm
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, show ‖g j z‖ = max ‖(p : Space)‖
        (max ‖b j‖ ‖(y z : Space)‖) from rfl, hp, hb, hw, max_self, max_self]
    · change 1 ≤ ⟪(p : Space) + (y z : Space), (p : Space) + (y z : Space)⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      exact (show (1 : ℝ) ^ 2 = 1 by norm_num) ▸ pow_le_pow_left₀ zero_le_one
        (by linarith only [hd, hnorm]) 2
  have he (j : Fin 3) : (fun z ↦ e z j) = frameReflectionEntry ∘ g j := by
    funext z
    rw [OrthonormalBasis.map_apply, Function.comp_apply, frameReflectionEntry]
    change (ℝ ∙ ((p : Space) + (y z : Space))).reflection (b j) = _
    rw [Submodule.reflection_singleton_apply, real_inner_self_eq_norm_sq]
    simp only [g, RCLike.ofReal_real_eq_id, id_eq, ← smul_smul, two_smul]
  refine ⟨e, fun z _ ↦ he₀ z, fun j ↦ ?_, ?_⟩
  · rw [he]
    exact contDiffOn_frameReflectionEntry.comp (hg j) (fun z hz ↦ hsub (hgK j hz))
  · intro z hz j i hi
    rw [he]
    have hgjet (l : ℕ) (hl : 1 ≤ l) (hli : l ≤ i) :
        ‖iteratedFDerivWithin ℝ l (g j) s z‖ ≤ B ^ l := by
      change ‖iteratedFDerivWithin ℝ l (fun w ↦ ((p : Space), b j, (y w : Space))) s z‖ ≤ _
      rw [iteratedFDerivWithin_prodMk (contDiffOn_const z hz)
        ((contDiffOn_const.prodMk hy) z hz) hs hz (by simp), ContinuousMultilinearMap.opNorm_prod,
        iteratedFDerivWithin_prodMk (contDiffOn_const z hz) (hy z hz) hs hz (by simp),
        ContinuousMultilinearMap.opNorm_prod]
      simp only [iteratedFDerivWithin_const_of_ne (by omega : l ≠ 0), Pi.zero_apply,
        norm_zero, max_eq_right (norm_nonneg _)]
      exact hyj z hz l hl (hli.trans hi)
    refine (norm_iteratedFDerivWithin_comp_le contDiffOn_frameReflectionEntry (hg j) (by simp)
      hV.uniqueDiffOn hs (fun u hu ↦ hsub (hgK j hu)) hz (C := T)
      (fun l hl ↦ (hj l _ (hgK j hz)).trans ?_) hgjet).trans ?_
    · exact (Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_range_succ_iff.mpr (hl.trans hi))).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi))
        (zero_le_one.trans hT)) (pow_le_pow_right₀ hB hi) (by positivity) (by positivity)

private theorem norm_iteratedFDerivWithin_clm_pos_le_one {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {z : E} (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (L : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDerivWithin ℝ i L s z‖ ≤ 1 := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hz, iteratedFDerivWithin_congr
    (show EqOn (fderivWithin ℝ L s) (fun _ ↦ L) s from fun x hx ↦
      L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hs x hx)) hz]
  by_cases h : i = 0
  · subst i
    simpa only [norm_iteratedFDerivWithin_zero] using hL
  · rw [iteratedFDerivWithin_const_of_ne h, Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- On the closed chord core the canonical chart has a radial orthonormal
frame whose jets are uniformly bounded. The physical lift also has bounded
positive-order jets as the reference sphere radius grows. -/
theorem exists_inward_core_chart_jet_bounds (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {ε J D a : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
      (_hJ : 1 ≤ J) (_hDJ : 12 * D ≤ J) (_ha : 0 ≤ a) (p : UnitSphere)
      {s : Set InwardPlanarPoint} (_hs : UniqueDiffOn ℝ s),
      let Y := fun z : InwardPlanarPoint ↦ frameChartDirection p J z.2.2
      let g := fun z : InwardPlanarPoint ↦ (z.1, z.2.1, J • (Y z : Space))
      (∀ z ∈ s, z.2.1 ∈ Icc a (2 * radialCut ε) ∧ z.2.2 ∈ frameChartDisk J ∧
        dist (frameChart p J z.2.2) (J • (p : Space)) ≤ 3 * D) →
      ∃ e : InwardPlanarPoint → OrthonormalBasis (Fin 3) ℝ Space,
        ContDiffOn ℝ ∞ (fun z ↦ (Y z : Space)) s ∧
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) s) ∧
        (∀ z ∈ s, e z 0 = (Y z : Space)) ∧
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z : InwardPlanarPoint ↦ z.2.1) s z‖ ≤ C * ε⁻¹) ∧
        (∀ z ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (Y z : Space)) s z‖ ≤ C * ε⁻¹) ∧
        (∀ z ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun z ↦ e z j) s z‖ ≤ C * ε⁻¹) ∧
        (∀ z ∈ s, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i g s z‖ ≤ C * ε⁻¹) := by
  classical
  choose C hC hchart using fun i : ℕ ↦ exists_norm_iteratedFDeriv_frameChart_le_of_one_le (i + 1) (by omega)
  let B := 1 + ∑ i ∈ Finset.range n, C i
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hC i)
  obtain ⟨A, hA, hframe⟩ := exists_moving_frame_jets n
  let M := max 2 (max B (A * B ^ n))
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro ε J D a hε hε₁ hJ hDJ ha p s hs Y g hcore
  have hJ₀ := zero_lt_one.trans_le hJ
  let L : InwardPlanarPoint →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  let T : InwardPlanarPoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let R : InwardPlanarPoint →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _) |>.trans
        (ContinuousLinearMap.norm_snd_le _ _ _))
  have hR : ‖R‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _) |>.trans
        (ContinuousLinearMap.norm_snd_le _ _ _))
  have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  let V := L ⁻¹' frameChartDisk J
  have hV : IsOpen V := (isOpen_frameChartDisk hJ₀.le).preimage L.continuous
  have hmap : MapsTo L s (frameChartDisk J) := fun z hz ↦ (hcore z hz).2.1
  have hsub : s ⊆ V := hmap
  let f := frameChart p J ∘ L
  have hf : ContDiffOn ℝ ∞ f V := (contDiffOn_frameChart p J).comp L.contDiff.contDiffOn (fun _ hz ↦ hz)
  have heq : EqOn (fun z ↦ J • (Y z : Space)) f s :=
    fun z hz ↦ smul_frameChartDirection hJ₀ p (hcore z hz).2.1
  have hyEq : EqOn (fun z ↦ (Y z : Space)) (J⁻¹ • f) s := by
    intro z hz
    change (Y z : Space) = J⁻¹ • f z
    rw [← heq hz, smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
  have hy : ContDiffOn ℝ ∞ (fun z ↦ (Y z : Space)) s :=
    ((hf.mono hsub).const_smul J⁻¹).congr hyEq
  have hd (z : InwardPlanarPoint) (hz : z ∈ s) : dist (Y z) p ≤ 3 * D / J := by
    apply (le_div_iff₀ hJ₀).mpr
    have hd := dist_sphereDilation hJ₀ (Y z) p
    change dist (J • (Y z : Space)) (J • (p : Space)) = J * dist (Y z) p at hd
    rw [mul_comm, ← hd, smul_frameChartDirection hJ₀ p (hcore z hz).2.1]
    exact (hcore z hz).2.2
  have hhalf (z : InwardPlanarPoint) (hz : z ∈ s) :
      ‖(!₂[z.2.2.1, z.2.2.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 := by
    have hcenter : frameProjectionCLM p (J • (p : Space)) = 0 := by
      rw [map_smul, frameProjectionCLM_apply, frameProjection, sphereFrame_apply_center]
      exact smul_zero J
    have hp : frameProjectionCLM p (frameChart p J z.2.2 - J • (p : Space)) = z.2.2 := by
      rw [map_sub, hcenter, sub_zero, frameProjectionCLM_apply, frameProjection_frameChart]
    have hproj : ‖z.2.2‖ ≤ 3 * D := by
      rw [← hp]
      exact ((frameProjectionCLM p).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_frameProjectionCLM_le_one p)).trans
          (by simpa only [dist_eq_norm] using (hcore z hz).2.2))
    have h₁ := (norm_fst_le z.2.2).trans hproj
    have h₂ := (norm_snd_le z.2.2).trans hproj
    have hD₀ : 0 ≤ 3 * D := (norm_nonneg _).trans hproj
    rw [Real.norm_eq_abs] at h₁ h₂
    have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₁' h₂'
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [frameChart_pair_norm_sq]
    have h6 : (3 * D) ≤ J / 4 := by linarith only [hDJ]
    have hp := pow_le_pow_left₀ hD₀ h6 2
    nlinarith only [h₁', h₂', hp, sq_nonneg J]
  have hfj (z : InwardPlanarPoint) (hz : z ∈ s) (i : ℕ) (hip : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s z‖ ≤ B := by
    rw [iteratedFDerivWithin_subset hsub hs hV.uniqueDiffOn (hf.of_le (by simp)) hz,
      L.iteratedFDerivWithin_comp_right (contDiffOn_frameChart (n := ∞) p J) (isOpen_frameChartDisk hJ₀.le).uniqueDiffOn
        hV.uniqueDiffOn (hmap hz) (by simp),
      iteratedFDerivWithin_of_isOpen _ (isOpen_frameChartDisk hJ₀.le) (hmap hz)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact (hchart l p hJ _ (hhalf z hz)).trans
      ((Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_range.mpr (show l < n by omega))).trans
        (le_add_of_nonneg_left zero_le_one))
  have hyj (z : InwardPlanarPoint) (hz : z ∈ s) (i : ℕ) (hip : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun w ↦ (Y w : Space)) s z‖ ≤ B := by
    rw [iteratedFDerivWithin_congr hyEq hz,
      iteratedFDerivWithin_const_smul_apply (((hf.mono hsub) z hz).of_le (by simp)) hs hz,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ₀.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hJ)).trans (hfj z hz i hip hi)
  obtain ⟨e, he₀, he, hej⟩ := hframe p hs hB hy
    (fun z hz ↦ (hd z hz).trans ((div_le_iff₀ hJ₀).2 (by linarith only [hDJ])))
    (fun z hz i hip hi ↦ (hyj z hz i hip hi).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hB hip))
  have hInv := (one_le_inv₀ hε).2 hε₁
  have hMε : M ≤ M * ε⁻¹ := le_mul_of_one_le_right (zero_le_one.trans hM) hInv
  have hBM : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hK : radialCut ε ≤ ε⁻¹ := by
    rw [radialCut, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  refine ⟨e, hy, he, he₀, ?_, ?_, ?_, ?_⟩
  · intro z hz i hi
    by_cases h : i = 0
    · subst i
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_nonneg (ha.trans (hcore z hz).1.1)]
      exact ((hcore z hz).1.2.trans (mul_le_mul_of_nonneg_left hK (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (norm_iteratedFDerivWithin_clm_pos_le_one hs hz R hR (by omega)).trans (hM.trans hMε)
  · intro z hz i hi
    by_cases h : i = 0
    · subst i
      rw [norm_iteratedFDerivWithin_zero, mem_sphere_zero_iff_norm.mp (Y z).property]
      exact hM.trans hMε
    · exact ((hyj z hz i (by omega) hi).trans hBM).trans hMε
  · intro z hz j i hi
    exact (hej z hz j i hi).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMε))
  · intro z hz i hip hi
    have heqg : EqOn g (fun w ↦ (T w, R w, f w)) s := fun w hw ↦ congrArg (fun v ↦ (w.1, w.2.1, v)) (heq hw)
    rw [iteratedFDerivWithin_congr heqg hz,
      iteratedFDerivWithin_prodMk (T.contDiff.contDiffOn z hz)
        ((R.contDiff.contDiffOn.prodMk (hf.mono hsub)) z hz) hs hz (by simp),
      ContinuousMultilinearMap.opNorm_prod, iteratedFDerivWithin_prodMk (R.contDiff.contDiffOn z hz)
        ((hf.mono hsub) z hz) hs hz (by simp), ContinuousMultilinearMap.opNorm_prod]
    exact (max_le ((norm_iteratedFDerivWithin_clm_pos_le_one hs hz T hT hip).trans hB)
      (max_le ((norm_iteratedFDerivWithin_clm_pos_le_one hs hz R hR hip).trans hB)
        (hfj z hz i hip hi))).trans (hBM.trans hMε)

/-- The stage sufficient for the round core jets is monotone in their order. -/
theorem inwardCoreResidualStage_mono (accuracy : ℝ) : Monotone (fun n ↦ inwardCoreResidualStage n accuracy) := by
  intro i n hi
  let f (j : ℕ) := (exists_inward_rational_tail_scale_le_rpow j 1 accuracy).choose
  change max 2 (∑ j : Fin (i + 1), f j.val) ≤ max 2 (∑ j : Fin (n + 1), f j.val)
  apply max_le_max le_rfl
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hi))
    (fun _ _ _ ↦ Nat.zero_le _)

namespace InwardSequenceStage

open Metric

private theorem exists_physicalSlow_jet_bound_at (n : ℕ) :
    ∃ T ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ} {N Λ : ℕ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {B : ℝ} (_hB : 0 ≤ B) (r : ℕ) (ε : ℝ) (_hε : |ε| ≤ 1),
      ∀ k ≤ n, ∀ t ≥ a, ∀ (x : UnitSphere) (θ : ℝ × ℝ),
      (∀ j ≤ r, ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
        ∀ y : UnitSphere, |scaledSphereWord J w
          (fun x ↦ iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t) y| ≤ B) →
        ‖iteratedFDerivWithin ℝ k (S.physicalSlow P r ε) (inwardSphereDomain a)
          (t, J • (x : Space), θ)‖ ≤ (r + 1 : ℝ) * T * B := by
  classical
  choose C hC hbound using exists_norm_iteratedFDeriv_iteratedDerivWithin_sphereJointNormalExtension_le
  let T := (2 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1), C i
  have hT : 0 ≤ T := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hC k)
  refine ⟨T, hT, ?_⟩
  intro a aStar J D d N Λ P S B hB r ε hε k hk t ht x θ hb
  let z : InwardSpherePoint := (t, J • (x : Space), θ)
  have hz : z ∈ inwardSphereDomain a := ⟨ht, mem_univ _⟩
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  let L : (Space × (ℝ × ℝ)) →L[ℝ] Space := J⁻¹ • ContinuousLinearMap.fst ℝ Space _
  have hL : ‖L‖ ≤ J⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  let u (j : ℕ) (s : ℝ) (y : UnitSphere) := (S.slow () j).value (s, y)
  let F (j : ℕ) (p : InwardSpherePoint) := sphereJointNormalExtension (u j) (p.1, L p.2)
  have hF (j : ℕ) : ContDiffOn ℝ ∞ (F j) (inwardSphereDomain a) :=
    (contDiffOn_sphereJointNormalExtension (S.slow () j).smooth (fun _ _ _ ↦ rfl)).comp
      (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)).contDiffOn (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  change ‖iteratedFDerivWithin ℝ k (fun p ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * F j p)
    (inwardSphereDomain a) z‖ ≤ _
  refine (ordered_sum_jet_le (uniqueDiffOn_inwardSphereDomain a) hz _ F _
    (fun j _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hε)
    (fun j _ ↦ hF j) k (T * B) (fun j hj ↦ ?_)).trans_eq ?_
  · have hsum : 0 ≤ ∑ l ∈ Finset.range (n + 1), C l := Finset.sum_nonneg fun l _ ↦ hC l
    have hv : L z.2 = (x : Space) := by
      change J⁻¹ • (J • (x : Space)) = _
      rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
    refine (norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ ht (mem_univ z.2)
      k (hF j) (B := (∑ i ∈ Finset.range (n + 1), C i) * B)
      (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC i) hB)
      (fun m l hml ↦ ?_)).trans ?_
    · let g : Space → ℝ := fun y ↦ iteratedDerivWithin m
        (fun s ↦ sphereJointNormalExtension (u j) (s, y)) (Ici a) t
      have hg : ContDiff ℝ ∞ g := contDiff_normalExtension_time_slice ht (S.slow () j) m
      change ‖iteratedFDeriv ℝ l (g ∘ L) z.2‖ ≤ _
      rw [L.iteratedFDeriv_comp_right hg z.2 (by simp), hv]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnorm : ‖iteratedFDeriv ℝ l g (x : Space)‖ ≤ C l * B * J ^ l :=
        hbound l P.radius_ge_one (u := u j) (S.slow () j).smooth (fun _ _ _ ↦ rfl) m ht x hB
          (fun w hw ↦ by
            rw [← scaledSphereWord_iteratedDerivWithin_comm (u := u j) (S.slow () j).smooth
              (fun _ _ _ ↦ rfl) m w ht x]
            exact hb j (Finset.mem_range_succ_iff.mp hj) m w (by omega) x)
      calc
        _ ≤ (C l * B * J ^ l) * J⁻¹ ^ l :=
          mul_le_mul hnorm (pow_le_pow_left₀ (norm_nonneg _) hL _)
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg (mul_nonneg (hC l) hB) (pow_nonneg hJ.le _))
        _ = C l * B := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ.ne', one_pow, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range_succ_iff.mpr (by omega))) hB
    · unfold T
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hsum hB)
  · simp only [Finset.card_range, Nat.cast_add, Nat.cast_one, T, mul_assoc]

private theorem exists_physicalFast_jet_bound_at (n M : ℕ) (A : IncidentLabels N Λ) :
    ∃ T ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {B ε : ℝ}, 0 ≤ B → 0 < ε → ε ≤ 1 → 1 ≤ D →
      ∀ r ≤ M,
      (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
      ∀ k ≤ n, ∀ z ∈ inwardSphereDomain a,
      (∀ k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ n, ∀ x : profileDomain a, x.val.1 = z.1 →
        (S.fast () k j).jetSeminorm l w x ≤ B) →
        ‖iteratedFDerivWithin ℝ k (fun w ↦
          S.sphereCorrection P A r ε (inwardGraphUnitCoordinates J w) -
          S.sphereSlow P r ε (inwardGraphUnitCoordinates J w)) (inwardSphereDomain a) z‖ ≤
            T * B * ε⁻¹ ^ n := by
  obtain ⟨K, hK, hcut⟩ := exists_physicalCutoff_jet_bound n
  let μ : ℝ := (Λ : ℝ) / A.P
  let H : ℝ := (1 + |μ|) ^ n * (2 : ℝ) ^ n * (3 : ℝ) ^ n
  have hH : 0 ≤ H := by positivity
  let T : ℝ := (2 : ℝ) ^ n * K * ((M + 3 : ℝ) * H)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro a aStar J D d P S B ε hB hε hε₁ hD r hr hF k hk z hz hb
  let s := inwardSphereDomain a
  let f := inwardGraphUnitCoordinates J
  have hf : ContinuousAt f z := (contDiff_inwardGraphUnitCoordinates J).continuous.continuousAt
  have hu := uniqueDiffOn_inwardSphereDomain a
  by_cases hactive : ∃ i : Fin P.count, dist (f z).2.1 (P.centers i : Space) ≤ 4 * D / J
  · obtain ⟨i, hi⟩ := hactive
    have he := (S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε i (f z) hi).comp_tendsto hf
    have hdiff : (fun w ↦ S.sphereCorrection P A r ε (f w) - S.sphereSlow P r ε (f w))
        =ᶠ[𝓝 z] S.sphereTaperedFast P A r ε i ∘ f := by
      filter_upwards [he] with w hw
      simp only [Function.comp_apply] at hw ⊢
      rw [hw, add_sub_cancel_left]
    rw [(hdiff.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hdiff.eq_of_nhds k,
      sphereTaperedFast_inwardGraphUnitCoordinates_eq P S A r ε i (zero_lt_one.trans_le hD)]
    let g j := inwardSphereFastCoefficient (S.fast () i j) A.d (P.centers i) 1 (μ / ε) ε
    let G := fun w ↦ ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * g j w
    have hg (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :=
      contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
        (S.fast () i j) (hF i j (Finset.mem_range_succ_iff.mp hj))
        A.d (P.centers i) 1 (μ / ε) ε
    have hG : ContDiffOn ℝ ∞ G s := ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hg j hj).1
    have hGs (m : ℕ) (hm : m ≤ n) :
        ‖iteratedFDerivWithin ℝ m G s z‖ ≤ ((M + 3 : ℝ) * H) * B * ε⁻¹ ^ n := by
      refine (ordered_sum_jet_le hu hz _ g _
        (fun j _ ↦ by rw [abs_pow, abs_of_pos hε]; exact pow_le_one₀ hε.le hε₁)
        (fun j hj ↦ (hg j hj).1) m (H * B * ε⁻¹ ^ n) (fun j hj ↦ ?_)).trans ?_
      · exact physicalFast_coefficient_bound (S.fast () i j)
          (hF i j (Finset.mem_range_succ_iff.mp hj)) A.d (P.centers i) μ hε hε₁
          hB hm z hz (fun l hl w hw ↦ hb i j (Finset.mem_range_succ_iff.mp hj)
            l hl w hw ⟨_, hz.1, mem_univ _⟩ rfl)
      · rw [Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
        calc
          _ ≤ (M + 3 : ℝ) * (H * B * ε⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _) (by positivity)
          _ = _ := by ring
    change ‖iteratedFDerivWithin ℝ k (fun w ↦
      physicalCutoff (zero_lt_one.trans_le hD) (J • ((P.centers i) : Space)) w * G w) s z‖ ≤ _
    refine (cutoff_mul_jet_le hu hz (contDiff_physicalCutoff _ _).contDiffOn hG hK
      (fun j hj ↦ hcut hD _ j (hj.trans hk) z hz) (fun j hj ↦ hGs j (hj.trans hk))).trans ?_
    calc
      _ ≤ (2 : ℝ) ^ n * K * (((M + 3 : ℝ) * H) * B * ε⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hk) hK) (by positivity)
      _ = _ := by dsimp [T]; ring
  · have he := (S.sphereCorrection_eventuallyEq_sphereSlow P A r ε (f z)
      (fun i ↦ lt_of_not_ge fun hi ↦ hactive ⟨i, hi⟩)).comp_tendsto hf
    have hdiff : (fun w ↦ S.sphereCorrection P A r ε (f w) - S.sphereSlow P r ε (f w))
        =ᶠ[𝓝 z] (0 : InwardSpherePoint → ℝ) := by
      filter_upwards [he] with w hw
      exact sub_eq_zero.mpr hw
    rw [(hdiff.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hdiff.eq_of_nhds k,
      iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
    positivity

/-- The physical correction retains the heat weight in its mixed jets.
The polynomial loss is fixed before the decay exponent is selected. -/
theorem History.exists_inward_physical_correction_weighted_jet_bound
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)
    {ε : ι → ℝ} (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (n b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ t ≥ a u, ∀ (y : UnitSphere) (θ : ℝ × ℝ),
      ∀ k ≤ n,
      ‖iteratedFDerivWithin ℝ k ((S u r).physicalCorrection (P u) (incidentLabels hN hΛ) r (ε u))
        (inwardSphereDomain (a u)) (t, J u • (y : Space), θ)‖ ≤
          C * (ε u)⁻¹ ^ (8 * (M + 2) + 2 + n) / (1 + t / D₁ u ^ 2) ^ b := by
  let A := incidentLabels hN hΛ
  obtain ⟨T, hT, hslow⟩ := exists_physicalSlow_jet_bound_at n
  obtain ⟨Q, hQ, hfast⟩ := exists_physicalFast_jet_bound_at n M A
  obtain ⟨C, hC, hF, hS⟩ := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀ n n b 0
  refine ⟨((M + 1 : ℝ) * T + Q) * C, by positivity, ?_⟩
  intro u r hr t ht y θ k hk
  let X := (ε u)⁻¹
  let m := 8 * (M + 2) + 2
  let V := (1 + t / D₁ u ^ 2) ^ b
  let B₀ := C * X ^ m / V
  let z : InwardSpherePoint := (t, J u • (y : Space), θ)
  let s := inwardSphereDomain (a u)
  have hz : z ∈ s := ⟨ht, mem_univ _⟩
  have ha₀ : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  have ht₀ := ha₀.trans ht
  have hD₀ : 0 < D₁ u := zero_lt_one.trans_le (hD₁ u)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hB₀ : 0 ≤ B₀ := div_nonneg (mul_nonneg hC (pow_nonneg (inv_nonneg.mpr (hε u).le) _)) hV.le
  have hX : 1 ≤ X := (one_le_inv₀ (hε u)).2 (hε₁ u)
  have hDX : D₁ u ≤ X := by
    rw [hscale, show X = _ from (Real.rpow_neg_one (ε u)).symm]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hpow {l : ℕ} (hl : l ≤ m) : D₁ u ^ l ≤ X ^ m :=
    (pow_le_pow_left₀ hD₀.le hDX l).trans (pow_le_pow_right₀ hX hl)
  have hfastB i j (hj : j ≤ r + 2) l (hl : l ≤ n) w (hw : w ≤ n)
      (x : profileDomain (a u)) (hx : x.val.1 = t) : ((S u r).fast () i j).jetSeminorm l w x ≤ B₀ := by
    have hf := hF r hr u i j hj l hl w hw x
    simp only [profileSlowWeight, pow_zero, mul_one, hx, abs_of_nonneg ht₀] at hf
    have htdiv : t / D₁ u ^ 2 ≤ t :=
      div_le_self ht₀ (one_le_pow₀ (hD₁ u))
    apply (le_div_iff₀ hV).2
    calc
      _ ≤ ((S u r).fast () i j).jetSeminorm l w x * (1 + t) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right htdiv 1) b)
          (by
            unfold SlowProfile.jetSeminorm profileJetSeminorm
            exact tsum_nonneg fun l ↦ mul_nonneg
              (pow_nonneg (zero_le_one.trans (one_le_lattice_weight l)) _) (norm_nonneg _))
      _ ≤ C * D₁ u ^ (8 * j) := by simpa only [mul_comm] using hf
      _ ≤ C * X ^ m := mul_le_mul_of_nonneg_left (hpow (by dsimp [m]; omega)) hC
  have hslowB j (hj : j ≤ r) l (w : List (Fin 3 × Fin 3)) (hw : l + w.length ≤ n)
      (x : UnitSphere) : |scaledSphereWord (J u) w
        (fun x ↦ iteratedDerivWithin l (fun s ↦ ((S u r).slow () j).value (s, x))
          (Ici (a u)) t) x| ≤ B₀ :=
    (hS r hr u j hj l w hw t ht x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow (by dsimp [m]; omega)) hC) hV.le)
  have hrapid i j (hj : j ≤ r + 2) :=
    ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha₀ i hj
  have hslow' := hslow (P u) (S u r) hB₀ r (ε u)
    (by simpa only [abs_of_pos (hε u)] using hε₁ u) k hk t ht y θ hslowB
  have hfast' := hfast (P u) (S u r) hB₀ (hε u) (hε₁ u) (hD u) r hr hrapid k hk z hz hfastB
  let G := fun w ↦ (S u r).sphereCorrection (P u) A r (ε u) (inwardGraphUnitCoordinates (J u) w) -
    (S u r).sphereSlow (P u) r (ε u) (inwardGraphUnitCoordinates (J u) w)
  have hs : ContDiffOn ℝ ∞ ((S u r).physicalSlow (P u) r (ε u)) s :=
    (S u r).contDiffOn_physicalSlow (P u) r (ε u)
  have hg : ContDiffOn ℝ ∞ G s := by
    have he : G = (S u r).physicalCorrection (P u) A r (ε u) -
        (S u r).physicalSlow (P u) r (ε u) :=
      funext fun w ↦ (add_sub_cancel_left _ _).symm
    rw [he]
    exact ((S u r).contDiffOn_physicalCorrection (P u) A r (ε u) hrapid).sub hs
  change ‖iteratedFDerivWithin ℝ k (fun w ↦ (S u r).physicalSlow (P u) r (ε u) w + G w) s z‖ ≤ _
  rw [fun_iteratedFDerivWithin_add_apply ((hs z hz).of_le (by simp))
    ((hg z hz).of_le (by simp)) (uniqueDiffOn_inwardSphereDomain _) hz]
  refine (norm_add_le _ _).trans ((add_le_add hslow' hfast').trans ?_)
  calc
    _ ≤ (M + 1 : ℝ) * T * B₀ * X ^ n + Q * B₀ * X ^ n :=
      add_le_add (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _) hT) hB₀)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX))) le_rfl
    _ = _ := by dsimp only [B₀, V, X, m]; rw [pow_add]; ring

/-- Any smooth ambient representative of the time-evaluated physical
potential has the canonical radial velocity on the closed slab. -/
theorem phaseGraphRadial_physical_representative_of_eqOn
    {N Λ : ℕ} {a b aStar J D d ε K : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    (Ω : ℝ × ℝ) {F : ℝ × ℝ × Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (he : EqOn F (S.physicalPotential P A r ε K Gb ∘ inwardPhysicalPhaseMap Ω ε)
      (univ ×ˢ (Icc a b ×ˢ univ)))
    (hab : a < b) (t : ℝ) {κ : ℝ} (hκ : κ ∈ Icc a b) (y : UnitSphere) :
    phaseGraphRadial (F ∘ inwardAngularDirection J⁻¹) (t, κ, (y : Space)) =
      S.physicalVelocity P A r ε K Gb (κ, J • (y : Space), (t / ε) • Ω) := by
  obtain ⟨V, hV, heV, _, _, _, hv⟩ :=
    S.exists_contDiff_physicalPotential_phase_extension P A r ε K hGb hfast
  let s : Set GraphPoint := univ ×ˢ (Icc a b ×ˢ univ)
  let G := F ∘ inwardAngularDirection J⁻¹
  have hG : ContDiff ℝ ∞ G := hF.comp (inwardAngularDirection J⁻¹).contDiff
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
  have hW : ContDiff ℝ ∞ (inwardPhaseGraph Ω ε V) := by
    have heq : inwardPhaseGraph Ω ε V = V ∘ inwardPhaseMap Ω ε := by
      funext z
      rw [Function.comp_apply, inwardPhaseMap_apply]
      rfl
    rw [heq]
    exact hV.comp (inwardPhaseMap Ω ε).contDiff
  have hmatch : EqOn G (inwardPhaseGraph Ω ε V) s := by
    intro z hz
    have hdir : inwardAngularDirection J⁻¹ z = (z.1, z.2.1, J • z.2.2) := by
      change (z.1, z.2.1, (J⁻¹)⁻¹ • z.2.2) = _
      rw [inv_inv]
    dsimp only [G, Function.comp_apply]
    rw [hdir, he (show (z.1, z.2.1, J • z.2.2) ∈ s from ⟨mem_univ _, hz.2.1, mem_univ _⟩),
      Function.comp_apply, inwardPhysicalPhaseMap_apply]
    exact (heV (show ((z.1 / ε) • Ω, z.2.1, z.2.2) ∈
      (univ : Set (ℝ × ℝ)) ×ˢ (Ici a ×ˢ univ) from ⟨mem_univ _, hz.2.1.1, mem_univ _⟩)).symm
  have hx : (t, κ, (y : Space)) ∈ s := ⟨mem_univ _, hκ, mem_univ _⟩
  have hD := eqOn_fderivWithin_ambient hs (Subset.refl _)
    (hG.differentiable (by simp)) (hW.differentiable (by simp)).differentiableOn hmatch hx
  rw [fderivWithin_eq_fderiv (hs _ hx) (hW.differentiable (by simp) _)] at hD
  exact (congrArg (fun D : GraphPoint →L[ℝ] ℝ ↦ 2 * D (0, 1, 0)) hD).trans (hv Ω t κ hκ.1 y)

section History

variable {ι : Type*} {a J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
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


variable (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
variable (hα : ∀ u, 0 < α u) (hαhalf : ∀ u, α u < 1 / 2)
variable (hrnd : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
variable (v : ι → ℝ → ℝ) (hv : ∀ u, ContDiff ℝ ∞ (v u))
variable (hvEq : ∀ u t, 0 < t →
  DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
  ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
    2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
variable (hvCmp : ∀ u t, 0 < t →
  (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius hε hε₁ hα hαhalf hrnd hv hvEq hvCmp in
/-- The exact scaled core residual of a completed history has arbitrary
accuracy in a chart with polynomial geometric jet bounds. The ambient
representative agrees with the physical potential on the closed radial slab. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le_of_chart_jets
    (n : ℕ) (accuracy : ℝ) (r : ℕ) (hr : inwardCoreResidualStage n accuracy ≤ r) (hrM : r ≤ M)
    {Cg : ℝ} (hCg : 1 ≤ Cg) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (w : Set InwardPlanarPoint) (x : InwardPlanarPoint)
        (e : InwardPlanarPoint → OrthonormalBasis (Fin 3) ℝ Space)
        (F : ℝ × ℝ × Space → ℝ),
        let A := incidentLabels hN hΛ
        let Ω := (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))
        let L := ε u ^ 2 * ℓ
        let K := radialCut (ε u)
        let Gb := inwardRadialPotential (α u) L (v u)
        let Y := fun z : InwardPlanarPoint ↦ frameChartDirection ((P u).centers k) (J u) z.2.2
        let g := fun z : InwardPlanarPoint ↦ (z.1, z.2.1, J u • (Y z : Space))
        let G := F ∘ inwardAngularDirection (J u)⁻¹
        UniqueDiffOn ℝ w → x ∈ w →
        (∀ z ∈ w, z.2.1 ∈ Icc (a u) (2 * K) ∧
          z.2.2 ∈ frameChartDisk (J u) ∧
          dist (frameChart ((P u).centers k) (J u) z.2.2) (J u • ((P u).centers k : Space)) ≤ 3 * D u) →
        ContDiff ℝ ∞ F →
        EqOn F (((S u r).physicalPotential (P u) A r (ε u) K Gb) ∘ inwardPhysicalPhaseMap Ω (ε u))
          (univ ×ˢ (Icc (a u) (2 * K) ×ˢ univ)) →
        ContDiffOn ℝ ∞ (fun z ↦ (Y z : Space)) w →
        (∀ j, ContDiffOn ℝ ∞ (fun z ↦ e z j) w) →
        (∀ z ∈ w, e z 0 = (Y z : Space)) →
        (∀ z ∈ w, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z : InwardPlanarPoint ↦ z.2.1) w z‖ ≤ Cg * (ε u)⁻¹) →
        (∀ z ∈ w, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ (Y z : Space)) w z‖ ≤ Cg * (ε u)⁻¹) →
        (∀ z ∈ w, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun z ↦ e z j) w z‖ ≤ Cg * (ε u)⁻¹) →
        (∀ z ∈ w, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i g w z‖ ≤ Cg * (ε u)⁻¹) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ scaledAcousticGraphRhs (α u) L 0 G
          z.1 z.2.1 (Y z)) w x‖ ≤ C * ε u ^ accuracy := by
  let A := incidentLabels hN hΛ
  let Ω : ℝ × ℝ := (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))
  have ha₀ (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hGb (u : ι) : ContDiffOn ℝ ∞ (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u)).mono
      (fun _ hz ↦ (ha₀ u).trans_le hz)
  have hrapid (u : ι) i j (hj : j ≤ r + 2) :=
    ((hist u).bounds r hrM).rapid_sphere_fast (P u) (S u r) (ha₀ u).le i hj
  have hjet := History.exists_uniform_weighted_jets_of_varying_starts P hist ha hD hJ hD₁
    B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀
  have hheatScale' (u : ι) : D₁ u = ε u ^ (-1 / 128 : ℝ) := by
    simpa only [neg_div] using hheatScale u
  obtain ⟨Cb, hCb, hfast, hslow⟩ := hjet (n + 3) (n + 3) 0 0
  have hh : ∀ r ≤ M, ∀ u j, j ≤ r → ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n + 3 →
      ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
        (fun x ↦ iteratedDerivWithin m (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
          Cb * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) := by
    intro r hr u j hj m w hw t ht y
    simpa only [hheatScale', pow_zero, div_one] using hslow r hr u j hj m w hw t ht y
  have hist' (u : ι) : History (fun _ : Unit ↦ P u) (fun _ ↦ ε u ^ (-1 / 128 : ℝ))
      hN hΛ (fun _ ↦ p u) c ℓ M (S u) := by rw [← hheatScale']; exact hist u
  have hf : ∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n + 3, ∀ w ≤ n + 3,
      ∀ z : profileDomain (a u), profileSlowWeight (tsupport ((P u).envelope k)) 0 0 z *
        ((S u r).fast () k j).jetSeminorm l w z ≤ Cb * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j) := by
    intro r hr u k j hj l hl w hw z
    simpa only [hheatScale'] using hfast r hr u k j hj l hl w hw z
  obtain ⟨Cp, hCp, ηp, hηp, hpot⟩ := History.exists_physical_potential_velocity_jet_bound
    hN hΛ hc hrec hℓ (n + 2) M (ε := ε) (a := a) (J := J) (D := D) (α := α)
    P S p hist' hε hε₁ (fun u ↦ (ha u).1) hD hα hαhalf hrnd
    v hv hvEq hvCmp hCb hCb hf hh
  obtain ⟨Cv, hCv, hvel⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le M
  obtain ⟨Cs, hCs, hf₁, hs₁⟩ := hjet 1 1 1 0
  let Cv' := Cv * (Cs + Cs)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Cv' * ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    have h := ((continuous_const (y := Cv')).mul
      (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 4 by norm_num))).continuousAt (x := (0 : ℝ))
    change Tendsto (fun ε : ℝ ↦ Cv' * ε ^ (3 / 4 : ℝ)) (𝓝 0)
      (𝓝 (Cv' * (0 : ℝ) ^ (3 / 4 : ℝ))) at h
    rw [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), mul_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨ηv, hηv, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)))
  have margin (u : ι) (hu : ε u < ηv) (t : ℝ) (ht : t ∈ Icc (a u) (2 * radialCut (ε u)))
      (y : UnitSphere) (θ : ℝ × ℝ) :
      1 / (2 * t) ≤ (S u r).physicalVelocity (P u) A r (ε u) (radialCut (ε u))
        (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)) (t, J u • (y : Space), θ) := by
    let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
    let Rb := radialRatio (α u) (ε u ^ 2 * ℓ) (v u) (radialXi (α u) (ε u ^ 2 * ℓ) t)
    let R := (S u r).physicalVelocity (P u) A r (ε u) (radialCut (ε u)) Gb
      (t, J u • (y : Space), θ)
    have ht₀ := (ha₀ u).trans_le ht.1
    have hL : 0 < ε u ^ 2 * ℓ := mul_pos (pow_pos (hε u) _) hℓ
    have hRb : 2 * derivWithin Gb (Ici (a u)) t = Rb := by
      rw [(hasDerivAt_inwardRadialPotential (hα u) hL (hv u) ht₀).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici (a u) t ht.1)]
      change 2 * (Rb / 2) = Rb
      ring
    have hv' := hvel (P u) (S u r) A Gb hrM (hε u) (hε₁ u) (ha₀ u).le hCs hCs (hGb u)
      (hrapid u)
      (fun k j hj l hl w hw z ↦ by simpa only [hheatScale'] using hf₁ r hrM u k j hj l hl w hw z)
      (fun j hj m hm s hs y ↦ by
        simpa only [scaledSphereWord, pow_one, hheatScale'] using
          hs₁ r hrM u j hj m [] (by simpa only [List.length_nil, add_zero] using hm) s hs y)
      t ht y θ
    rw [hRb] at hv'
    have hK : 0 < radialCut (ε u) := Real.rpow_pos_of_pos (hε u) _
    have hprincipal := (htail ⟨hε u, hu⟩).2 (α u) (hα u) (hαhalf u) (hrnd u)
      (abs_log_rounded_radial_scale_sub_inv_le (hα u) (hαhalf u) hL (hrnd u)) (v u)
      (hvEq u) (hvCmp u) t ⟨(ha u).1.trans ht.1, ht.2.trans (by linarith only [hK])⟩
    have hRbLo : 1 < t * Rb := hprincipal.2.1
    have herr : -(1 / 2 : ℝ) ≤ t * (R - Rb) :=
      (abs_le.mp (hv'.trans (htail ⟨hε u, hu⟩).1)).1
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    change 1 ≤ R * (2 * t)
    rw [show R * (2 * t) = 2 * (t * R) by ring]
    rw [mul_sub] at herr
    linarith only [hRbLo, herr]
  let q := 8 * (M + 2) + 2 + (n + 3)
  let power := (n + 3 + 8 * (M + 2)) + (n + 2)
  let D₀ := 4 + Cg + Cp * (1 + ‖Ω‖) ^ (n + 2) + |ℓ|
  have hD₀ : 4 ≤ D₀ := by dsimp only [D₀]; linarith only [hCg, abs_nonneg ℓ,
    (show 0 ≤ Cp * (1 + ‖Ω‖) ^ (n + 2) from by positivity)]
  let hweighted b := History.exists_inward_physical_correction_weighted_jet_bound
    P hist ha hD hJ hD₁ B hB hfast₀ hslow₀ hε hε₁ hheatScale (n + 3) b
  obtain ⟨j, hj, h, Ct, hCt, htransfer⟩ :=
    eventually_inward_scaled_core_le_taylor_model hc hrec hℓ hD₀
      n (r + 3) power q (by dsimp only [power]; omega) accuracy Ω
  obtain ⟨W, hW, hhW⟩ := hweighted h
  obtain ⟨ηt, hηt, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (htransfer W hW)
  obtain ⟨Cr, hCr, ηr, hηr, hround⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_round_core_residual_le P hist ha hc hrec
      hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius n accuracy r hr hrM (2 * j) (by omega)
  refine ⟨Cr + Ct, add_nonneg hCr hCt, min ηp (min ηv (min ηt ηr)),
    lt_min hηp (lt_min hηv (lt_min hηt hηr)), ?_⟩
  intro u hu k w x e F A' Ω' L K Gb Y g G hw hx hcore hF heF hY he he₀ hκj hYj hej hgj
  have hup := hu.trans_le (min_le_left _ _)
  have huv := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hut := hu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hur := hu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he₀u := hε u
  have hJu := zero_lt_one.trans_le (P u).radius_ge_one
  have hK₁ : 1 ≤ K :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  have hab : a u < 2 * K := by linarith only [(ha u).2, hK₁]
  have hInv : 1 ≤ (ε u)⁻¹ := (one_le_inv₀ (hε u)).2 (hε₁ u)
  let B₀ := D₀ * (ε u)⁻¹ ^ power
  have hCgB : Cg * (ε u)⁻¹ ≤ B₀ := by
    have hDp : Cg ≤ D₀ := by dsimp [D₀]; linarith only [abs_nonneg ℓ,
      (show 0 ≤ Cp * (1 + ‖Ω‖) ^ (n + 2) from by positivity)]
    have hpower : 1 ≤ power := by dsimp only [power]; omega
    have hpow : (ε u)⁻¹ ≤ (ε u)⁻¹ ^ power := by
      simpa only [pow_one] using pow_le_pow_right₀ hInv hpower
    exact mul_le_mul hDp hpow (inv_nonneg.mpr (hε u).le)
      ((by norm_num : (0 : ℝ) ≤ 4).trans hD₀)
  have hB₀ : 1 ≤ B₀ := (one_le_mul_of_one_le_of_one_le hCg hInv).trans hCgB
  have hU := (S u r).contDiffOn_physicalCorrection (P u) A r (ε u) (hrapid u)
  have hphase (z : ℝ × ℝ × Space) :
      (((S u r).physicalPotential (P u) A r (ε u) K Gb) ∘ inwardPhysicalPhaseMap Ω (ε u)) z =
        inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).physicalCorrection (P u) A r (ε u)) z := by
    rw [Function.comp_apply, inwardPhysicalPhaseMap_apply]
    rfl
  have hpos (z : InwardPlanarPoint) (hz : z ∈ w) :
      1 / (2 * z.2.1) ≤ phaseGraphRadial G (z.1, z.2.1, (Y z : Space)) := by
    rw [(S u r).phaseGraphRadial_physical_representative_of_eqOn (P u) A r
      (hGb u) (hrapid u) Ω hF heF hab z.1 (hcore z hz).1 (Y z)]
    exact margin u huv z.2.1 (hcore z hz).1 (Y z) ((z.1 / ε u) • Ω)
  have hV := (S u r).contDiffOn_physicalPotential (P u) A r (ε u) K (hGb u) (hrapid u)
  have hphasejet (z : InwardPlanarPoint) (hz : z ∈ w) (i : ℕ) (hi : i ≤ n + 2) :
      ‖iteratedFDerivWithin ℝ i
        (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).physicalCorrection (P u) A r (ε u)))
        (univ ×ˢ (Ici (a u) ×ˢ univ)) (g z)‖ ≤ B₀ := by
    rw [← (funext hphase)]
    have h := norm_iteratedFDerivWithin_inwardPhysicalPhaseMap_le (hε u) (hε₁ u)
      Ω hV (show a u ≤ (g z).2.1 from (hcore z hz).1.1) i
    have hpot' := (hpot u hup r hrM i hi z.2.1 (hcore z hz).1 (Y z)
      ((z.1 / ε u) • Ω)).1
    rw [inwardPhysicalPhaseMap_apply] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hpot' (by positivity)).trans ?_)
    have hpow : ((1 + ‖Ω‖) * (ε u)⁻¹) ^ i ≤ (1 + ‖Ω‖) ^ (n + 2) * (ε u)⁻¹ ^ (n + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg Ω)) hi)
        (pow_le_pow_right₀ hInv hi)
        (by positivity) (by positivity)
    calc
      _ ≤ Cp * (ε u)⁻¹ ^ (n + 2 + 1 + 8 * (M + 2)) *
          ((1 + ‖Ω‖) ^ (n + 2) * (ε u)⁻¹ ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Cp * (1 + ‖Ω‖) ^ (n + 2)) * (ε u)⁻¹ ^ power := by
        dsimp only [power]
        rw [pow_add (ε u)⁻¹ (n + 3 + 8 * (M + 2)) (n + 2)]
        ring
      _ ≤ B₀ := mul_le_mul_of_nonneg_right (by dsimp only [D₀]; linarith only [hCg, abs_nonneg ℓ])
        (by positivity)
  have hdec (z : InwardPlanarPoint) (hz : z ∈ w) (_ : K / 4 ≤ z.2.1)
      (i : ℕ) (hi : i ≤ n + 3) :
      ‖iteratedFDerivWithin ℝ i ((S u r).physicalCorrection (P u) A r (ε u))
        (inwardSphereDomain (a u)) (inwardPhysicalPhaseMap Ω (ε u) (g z))‖ ≤
          W * (ε u)⁻¹ ^ q / (1 + z.2.1 / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ h := by
    rw [inwardPhysicalPhaseMap_apply, ← hheatScale']
    exact hhW u r hrM z.2.1 (hcore z hz).1.1 (Y z) ((z.1 / ε u) • Ω) i hi
  have hJi : |(J u)⁻¹| ≤ B₀ := by
    rw [abs_of_pos (inv_pos.mpr hJu)]
    exact (inv_le_one_of_one_le₀ (P u).radius_ge_one).trans hB₀
  have hLB : |L| ≤ B₀ := by
    change |ε u ^ 2 * ℓ| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg ℓ) (pow_le_one₀ (hε u).le (hε₁ u))).trans ?_
    exact (show |ℓ| ≤ D₀ by dsimp only [D₀]; linarith only [hCg, (show
      0 ≤ Cp * (1 + ‖Ω‖) ^ (n + 2) from by positivity)]).trans
      (le_mul_of_one_le_right (by linarith only [hD₀]) (one_le_pow₀ hInv))
  have hscaled := ht ⟨hε u, hut⟩ (α := α u) (F := F) (U := (S u r).physicalCorrection (P u) A r (ε u))
    (v := v u) (t := Prod.fst) (κ := fun z : InwardPlanarPoint ↦ z.2.1) (y := Y) (e := e)
    hw hx (ha u) (hα u) (hαhalf u) (hrnd u) (hv u) (hvEq u) (hvCmp u) hU hF
    (fun z hz ↦ (heF hz).trans (hphase z)) contDiff_fst.contDiffOn contDiff_snd.fst.contDiffOn
    hY he he₀ (fun z hz ↦ (hcore z hz).1) (by simpa only [← hradius u] using hJu.ne')
    (by simpa only [← hradius u] using hJi) hLB
    (by simpa only [← hradius u] using hpos)
    (fun z hz i hi ↦ (hκj z hz i hi).trans hCgB)
    (fun z hz i hi ↦ (hYj z hz i hi).trans hCgB)
    (fun z hz j i hi ↦ (hej z hz j i hi).trans hCgB)
    (fun z hz i hip hi ↦ by
      rw [← hradius u]
      exact (hgj z hz i hip hi).trans (hCgB.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hB₀ hip)))
    (by simpa only [← hradius u] using hphasejet)
    (by simpa only [← hradius u, neg_div] using hdec)
  rw [← hradius u] at hscaled
  have hYe (z : InwardPlanarPoint) (hz : z ∈ w) :
      dist (Y z) ((P u).centers k) ≤ 3 * D u / J u := by
    apply (le_div_iff₀ hJu).mpr
    have hd := dist_sphereDilation hJu (Y z) ((P u).centers k)
    change dist (J u • (Y z : Space)) (J u • ((P u).centers k : Space)) =
      J u * dist (Y z) ((P u).centers k) at hd
    rw [mul_comm, ← hd, smul_frameChartDirection hJu _ (hcore z hz).2.1]
    exact (hcore z hz).2.2
  have hxp : (x.1, x.2.1, frameProjection ((P u).centers k) (J u • (Y x : Space))) = x := by
    rw [smul_frameChartDirection hJu _ (hcore x hx).2.1, frameProjection_frameChart]
  have hrb := (hround u ⟨hε u, hur⟩ (hα u) (hrnd u) k x.1 ⟨x.2.1, (hcore x hx).1.1⟩ (Y x)
    (by simpa only [K, radialCut, neg_div] using (hcore x hx).1.2) (hYe x hx) n le_rfl).2 (v := w)
  rw [hxp] at hrb
  have hround' := hrb (fun z hz ↦ ⟨mem_univ _, ⟨(hcore z hz).1.1,
    by simpa only [K, radialCut, neg_div] using (hcore z hz).1.2⟩, mem_univ _⟩)
    hw hx (fun z hz ↦ (hcore z hz).2)
  let T (z : GraphPoint) := inwardRadialTaylorPotential c ℓ (ε u) j z.2.1 +
    (S u r).physicalCorrection (P u) A r (ε u) (inwardPhysicalPhaseMap Ω (ε u) z)
  have heq : EqOn
      (fun z ↦ inwardRoundModelResidualWithin (a u) (J u) L
        (T ∘ inwardAngularDirection (J u)⁻¹) z.1 z.2.1 (Y z))
      (fun z ↦ inwardRoundModelResidualWithin (a u) (J u) L
        ((S u r).inwardRoundPatchedPotential (P u) A c ℓ (ε u) r (2 * j)) z.1 z.2.1 (Y z)) w :=
    fun z hz ↦ (S u r).inwardRoundModelResidualWithin_physical_taylor hc (P u)
      ((hist u).bounds r hrM) (ha₀ u) k z.1 ⟨z.2.1, (hcore z hz).1.1⟩ (Y z)
      (j := j) (ε := ε u) (ℓ := ℓ)
  rw [iteratedFDerivWithin_congr heq hx] at hscaled
  refine hscaled.trans ((add_le_add hround' le_rfl).trans_eq ?_)
  ring

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius hε hε₁ hα hαhalf hrnd hv hvEq hvCmp in
/-- The exact scaled core residual of a completed history has arbitrary
accuracy on the closed chord core, including the varying starting radius.
The estimate applies to any smooth ambient representative of the physical potential. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le_at_order
    (n : ℕ) (accuracy : ℝ) (r : ℕ) (hr : inwardCoreResidualStage n accuracy ≤ r) (hrM : r ≤ M) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (w : Set InwardPlanarPoint) (x : InwardPlanarPoint)
        (F : ℝ × ℝ × Space → ℝ),
        let A := incidentLabels hN hΛ
        let Ω := (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))
        let L := ε u ^ 2 * ℓ
        let K := radialCut (ε u)
        let Gb := inwardRadialPotential (α u) L (v u)
        let Y := fun z : InwardPlanarPoint ↦ frameChartDirection ((P u).centers k) (J u) z.2.2
        let G := F ∘ inwardAngularDirection (J u)⁻¹
        UniqueDiffOn ℝ w → x ∈ w →
        (∀ z ∈ w, z.2.1 ∈ Icc (a u) (2 * K) ∧
          z.2.2 ∈ frameChartDisk (J u) ∧
          dist (frameChart ((P u).centers k) (J u) z.2.2) (J u • ((P u).centers k : Space)) ≤ 3 * D u) →
        ContDiff ℝ ∞ F →
        EqOn F (((S u r).physicalPotential (P u) A r (ε u) K Gb) ∘ inwardPhysicalPhaseMap Ω (ε u))
          (univ ×ˢ (Icc (a u) (2 * K) ×ˢ univ)) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ scaledAcousticGraphRhs (α u) L 0 G
          z.1 z.2.1 (Y z)) w x‖ ≤ C * ε u ^ accuracy := by
  obtain ⟨Cg, hCg, hgeometry⟩ := exists_inward_core_chart_jet_bounds n
  obtain ⟨C, hC, η, hη, hscaled⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le_of_chart_jets
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius hε hε₁ hα hαhalf hrnd v hv hvEq hvCmp n accuracy r hr hrM hCg
  refine ⟨C, hC, η, hη, ?_⟩
  intro u hu k w x F A Ω L K Gb Y G hw hx hcore hF heF
  obtain ⟨e, hy, he, he₀, hκj, hyj, hej, hgj⟩ :=
    hgeometry (hε u) (hε₁ u) (P u).radius_ge_one (hJ u)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) ((P u).centers k) hw hcore
  exact hscaled u hu k w x e F hw hx hcore hF heF hy he he₀ hκj hyj hej hgj

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius hε hε₁ hα hαhalf hrnd hv hvEq hvCmp in
/-- The exact scaled core residual of a completed history has arbitrary
accuracy through the prescribed order on the closed chord core, including
the varying starting radius.
The estimate applies to any smooth ambient representative of the physical potential. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le
    (n : ℕ) (accuracy : ℝ) (r : ℕ) (hr : inwardCoreResidualStage n accuracy ≤ r) (hrM : r ≤ M) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (w : Set InwardPlanarPoint) (x : InwardPlanarPoint)
        (F : ℝ × ℝ × Space → ℝ),
        let A := incidentLabels hN hΛ
        let Ω := (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ))
        let L := ε u ^ 2 * ℓ
        let K := radialCut (ε u)
        let Gb := inwardRadialPotential (α u) L (v u)
        let Y := fun z : InwardPlanarPoint ↦ frameChartDirection ((P u).centers k) (J u) z.2.2
        let G := F ∘ inwardAngularDirection (J u)⁻¹
        UniqueDiffOn ℝ w → x ∈ w →
        (∀ z ∈ w, z.2.1 ∈ Icc (a u) (2 * K) ∧
          z.2.2 ∈ frameChartDisk (J u) ∧
          dist (frameChart ((P u).centers k) (J u) z.2.2) (J u • ((P u).centers k : Space)) ≤ 3 * D u) →
        ContDiff ℝ ∞ F →
        EqOn F (((S u r).physicalPotential (P u) A r (ε u) K Gb) ∘ inwardPhysicalPhaseMap Ω (ε u))
          (univ ×ˢ (Icc (a u) (2 * K) ×ˢ univ)) →
        ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ scaledAcousticGraphRhs (α u) L 0 G
          z.1 z.2.1 (Y z)) w x‖ ≤ C * ε u ^ accuracy := by
  classical
  have hOrder (i : Fin (n + 1)) :=
    History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le_at_order
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius hε hε₁ hα hαhalf hrnd v hv hvEq hvCmp
      i.val accuracy r ((inwardCoreResidualStage_mono accuracy (Nat.le_of_lt_succ i.isLt)).trans hr) hrM
  choose C hC η hη hbound using hOrder
  let η₀ := Finset.univ.inf' Finset.univ_nonempty η
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).2 (fun i _ ↦ hη i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), η₀, hη₀, ?_⟩
  intro u hu k w x F A Ω L K Gb Y G hw hx hcore hF heF i hi
  let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj : ε u < η j := hu.trans_le (Finset.inf'_le η (Finset.mem_univ j))
  exact (hbound j u hj k w x F hw hx hcore hF heF).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ ↦ hC l) (Finset.mem_univ j)) (Real.rpow_nonneg (hε u).le _))

end History

end InwardSequenceStage

end

end NLW
