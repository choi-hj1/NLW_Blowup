module

public import NLW.Angular.LayerCompactExpansion
public import NLW.Angular.LayerEvaluate
public import NLW.Angular.LayerLogEndpoint
public import NLW.Angular.LayerResidualTaylor
public import NLW.Angular.LayerMovingInverse
public import NLW.Angular.InwardScaledTransfer
public import NLW.Angular.LayerFrozenCoefficients
public import NLW.Angular.SphericalLayerEquation

import NLW.Angular.InwardScaledCoreResidual

import NLW.Angular.LayerCompactInverse
import Mathlib.Algebra.Polynomial.Div
import NLW.Angular.LayerUniformInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cut residuals for the interior departure-layer seed -/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

open SlowProfile

noncomputable section

/-- The normalized potential coefficients, extended by exact integration
through the full degree of the speed times the truncated velocity. -/
@[expose] def seedIntegratedCoeff {a : ℝ} (L : LayerFormalData (SlowProfile a))
    (u h : ℕ → SlowProfile a) (N j : ℕ) : SlowProfile a :=
  if j ≤ N then h j else layerRadialPrimitive (L.potentialRhsCoeff u j)

/-- Integrating the terminal coefficients preserves the residual cancellation. -/
theorem seed_integrated_residual_coeff_eq_zero {a : ℝ}
    (L : LayerFormalData (SlowProfile a)) (u h : ℕ → SlowProfile a) {N j : ℕ}
    (hj : j ≤ N) (hc : L.residualCoeff u h j = 0) :
    L.residualCoeff u (seedIntegratedCoeff L u h N) j = 0 := by
  have he (i : ℕ) (hi : i ≤ N) : seedIntegratedCoeff L u h N i = h i := ite_eq_left hi
  rw [LayerFormalData.residualCoeff, he j hj,
    L.shifted_remainder_congr (u := u) (v := u) (g := h) (fun _ _ ↦ rfl)
      (fun i hi ↦ he i (hi.le.trans hj))]
  exact hc

/-- The derivative of the integrated potential has the full polynomial product
with the graph speed, including the terminal terms. -/
theorem seed_integrated_radial_polynomial {a : ℝ}
    (L : LayerFormalData (SlowProfile a)) (u h : ℕ → SlowProfile a) (N : ℕ)
    (hL : L.radial = kappaDerivation a)
    (hu : ∀ j > N + 1, u j = 0)
    (hh : ∀ j ≤ N, L.radial (h j) = L.potentialRhsCoeff u j) :
    layerPolynomial (fun j ↦ L.radial (seedIntegratedCoeff L u h N j)) (N + 2) =
      Polynomial.C (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) *
        (1 + Polynomial.X * Polynomial.C L.speedCorrection) * layerPolynomial u (N + 1) := by
  have hr (j : ℕ) : L.radial (seedIntegratedCoeff L u h N j) = L.potentialRhsCoeff u j := by
    by_cases hj : j ≤ N
    · rw [seedIntegratedCoeff, ite_eq_left hj, hh j hj]
    · rw [seedIntegratedCoeff, ite_eq_right hj, hL, kappaDerivation_layerRadialPrimitive]
  have hU (j : ℕ) : (layerPolynomial u (N + 1)).coeff j = u j := by
    rw [coeff_layerPolynomial]
    split
    · rfl
    · exact (hu j (lt_of_not_ge ‹¬ j ≤ N + 1›)).symm
  have hs (j : ℕ) :
      (Polynomial.X * layerPolynomial u (N + 1)).coeff j = layerShift u j := by
    cases j with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ j => rw [Polynomial.coeff_X_mul, hU]; rfl
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change (layerPolynomial (fun k ↦ L.radial (seedIntegratedCoeff L u h N k)) (N + 2)).coeff j =
    (Polynomial.C (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) *
      (1 + Polynomial.X * Polynomial.C L.speedCorrection) * layerPolynomial u (N + 1)).coeff j
  rw [coeff_layerPolynomial, mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul,
    Polynomial.coeff_add, mul_assoc, mul_comm (Polynomial.C L.speedCorrection),
    ← mul_assoc, Polynomial.coeff_mul_C, hs, hU]
  by_cases hj : j ≤ N + 2
  · rw [ite_eq_left hj, hr, LayerFormalData.potentialRhsCoeff, mul_comm L.speedCorrection]
  · have hjU := hu j (by omega)
    have hjS : layerShift u j = 0 := by
      cases j with
      | zero => rfl
      | succ j => exact hu j (by omega)
    rw [ite_eq_right hj, hjU, hjS, zero_mul, add_zero, mul_zero]

/-- One normalized recursion supplies both radial intervals and the integrated
potential through the terminal degree. Its leading potential keeps the
normalization of the leading layer profile. -/
theorem exists_seed_integrated_expansion
    {ι : Type} (a : ι → ℝ) (Γ : ι → ℝ × ℝ → ℝ)
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi) (ha : ∀ i, a i ≤ 0)
    (hΓjets : ∀ n : ℕ, 1 ≤ n → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
    (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))
    (hcTime : LayerUniformBound a (fun _ _ ↦ 1) cTime)
    (hc₁ : LayerUniformBound a (fun _ _ ↦ 1) c₁)
    (hc₂ : LayerUniformBound a (fun _ _ ↦ 1) c₂)
    (hzFull : LayerUniformBound a (fun _ _ ↦ 1) zFull)
    (hspeed : LayerUniformBound a (fun _ _ ↦ 1) speedCorrection)
    (hR : ∀ k, LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ radialTaylor i k))
    (hZ : ∀ k, LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ zerothTaylor i k))
    (N : ℕ) {R : ℝ} (hR₀ : 0 ≤ R)
    (hcTimeCompact : LayerCompactBound a R cTime)
    (hc₁Compact : LayerCompactBound a R c₁)
    (hc₂Compact : LayerCompactBound a R c₂)
    (hzFullCompact : LayerCompactBound a R zFull)
    (hspeedCompact : LayerCompactBound a R speedCorrection)
    (hRCompact : ∀ k < N, LayerCompactBound a R (fun i ↦ radialTaylor i k))
    (hZCompact : ∀ k < N, LayerCompactBound a R (fun i ↦ zerothTaylor i k)) :
    let L := fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
      (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)
    let W := fun i (x : ProfilePoint) ↦ Real.exp (x.1 / Γ i x.2)
    ∃ u h : ℕ → ∀ i, SlowProfile (a i),
      (∀ i,
        u 0 i = layerProfileU₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) ∧
        h 0 i = layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) ∧
        (L i).fast (u 0 i) = 0 ∧
        (∀ j ≤ N, (L i).residualCoeff (fun k ↦ u k i) (fun k ↦ h k i) j = 0) ∧
        (∀ j, 0 < j → j ≤ N + 2 →
          h j i = layerRadialPrimitive ((L i).potentialRhsCoeff (fun k ↦ u k i) j)) ∧
        layerPolynomial (fun j ↦ (L i).radial (h j i)) (N + 2) =
          Polynomial.C (algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ)) *
            (1 + Polynomial.X * Polynomial.C (speedCorrection i)) *
              layerPolynomial (fun j ↦ u j i) (N + 1)) ∧
      (∀ j, LayerUniformBound a W (u j) ∧ LayerCompactBound a R (u j)) ∧
      (∀ j ≤ N + 2, LayerUniformBound a W (h j) ∧ LayerCompactBound a R (h j)) := by
  intro L W
  obtain ⟨u, g, hspec, hleft, hright⟩ :=
    exists_finite_layer_profile_expansion_normalized_uniform_on_intervals a Γ hΓ hlo hbox
      ha hΓjets hP Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      hcTime hc₁ hc₂ hzFull hspeed hR hZ N hR₀ hcTimeCompact hc₁Compact hc₂Compact
      hzFullCompact hspeedCompact hRCompact hZCompact
  let h (j : ℕ) (i : ι) := seedIntegratedCoeff (L i) (fun k ↦ u k i) (fun k ↦ g k i) N j
  have hutail (i : ι) (j : ℕ) (hj : N + 1 < j) : u j i = 0 :=
    (hspec i).2.2.2.2.2.2.2.2.1 j hj
  have hu (j : ℕ) : LayerUniformBound a W (u j) ∧ LayerCompactBound a R (u j) := by
    by_cases hj : j ≤ N + 1
    · exact ⟨(hleft j hj).1, (hright j hj).1⟩
    · rw [funext fun i ↦ hutail i j (lt_of_not_ge hj)]
      exact ⟨LayerUniformBound.zero, LayerCompactBound.zero⟩
  refine ⟨u, h, ?_, hu, ?_⟩
  · intro i
    have H := hspec i
    have hr (j : ℕ) (hj : j ≤ N) :=
      (H.2.2.2.2.2.2.1 j hj).2
    refine ⟨H.1, (ite_eq_left (Nat.zero_le N)).trans H.2.1, H.2.2.1, ?_, ?_,
      seed_integrated_radial_polynomial (L i) _ _ N rfl (hutail i) hr⟩
    · intro j hj
      exact seed_integrated_residual_coeff_eq_zero (L i) _ _ hj (H.2.2.2.2.2.2.1 j hj).1
    · intro j hj _
      change seedIntegratedCoeff (L i) _ _ N j = _
      rw [seedIntegratedCoeff]
      split
      · exact (H.2.2.2.2.2.2.2.1 j hj ‹j ≤ N›).2.1
      · rfl
  · intro j _
    by_cases hj : j ≤ N
    · have he : h j = g j := funext fun _ ↦ ite_eq_left hj
      rw [he]
      exact ⟨(hleft j (hj.trans (Nat.le_succ _))).2, (hright j (hj.trans (Nat.le_succ _))).2⟩
    · have he : h j = fun i ↦ layerRadialPrimitive ((L i).potentialRhsCoeff (fun k ↦ u k i) j) :=
        funext fun _ ↦ ite_eq_right hj
      rw [he]
      have hl := LayerUniformBound.layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂
        zFull speedCorrection radialTaylor zerothTaylor (u := u) j hspeed (fun k _ ↦ (hu k).1)
      have hc := LayerCompactBound.layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂
        zFull speedCorrection radialTaylor zerothTaylor (u := u) j hspeedCompact
        (fun k _ ↦ (hu k).2)
      exact ⟨hl.layerRadialPrimitive hlo hbox, hc.layerRadialPrimitive hl ha hR₀ hhi
        (fun i y ↦ ⟨hlo.trans_le (hbox i y).1, (hbox i y).2⟩)⟩

/-- The source is one through the overlap and vanishes from the start of the
right potential taper outward. -/
@[expose] def seedSourceCutoff (r₁ r : ℝ) : ℝ :=
  Real.smoothTransition ((r₁ + 1 - r) / (3 / 4))

/-- The source multiplier is smooth at both ends of its transition. -/
theorem contDiff_seedSourceCutoff (r₁ : ℝ) : ContDiff ℝ ∞ (seedSourceCutoff r₁) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The source is fully retained through the outgoing edge of the overlap. -/
theorem seed_source_cutoff_eq_one {r₁ r : ℝ} (hr : r ≤ r₁ + 1 / 4) :
    seedSourceCutoff r₁ r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hr])

/-- The source is zero wherever the right potential taper can change the residual. -/
theorem seed_source_cutoff_eq_zero {r₁ r : ℝ} (hr : r₁ + 1 ≤ r) :
    seedSourceCutoff r₁ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hr])

/-- The source cutoff has uniform radial derivative bounds of every fixed
order, independently of the seam position. -/
theorem exists_bound_seed_source_cutoff (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (r₁ r : ℝ) (j : ℕ), j ≤ n →
      |iteratedDeriv j (seedSourceCutoff r₁) r| ≤ C := by
  have hb (j : ℕ) : ∃ A : ℝ, ∀ r ∈ Icc (1 / 4 : ℝ) 1,
      ‖iteratedDeriv j (seedSourceCutoff 0) r‖ ≤ A :=
    isCompact_Icc.exists_bound_of_continuousOn
      (((contDiff_seedSourceCutoff 0).continuous_iteratedDeriv j (by simp)).continuousOn)
  choose A hA using hb
  let C := ∑ j ∈ Finset.range (n + 1), max 1 (A j)
  have hC (j : ℕ) (hj : j ≤ n) : max 1 (A j) ≤ C :=
    Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (le_max_left 1 (A j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans (hC 0 (Nat.zero_le n))
  refine ⟨C, hC₁, fun r₁ r j hj ↦ ?_⟩
  have he : seedSourceCutoff r₁ = fun t ↦ seedSourceCutoff 0 (t - r₁) := by
    funext t
    have h : r₁ + 1 - t = 0 + 1 - (t - r₁) := by ring
    simp only [seedSourceCutoff, h]
  rw [he, iteratedDeriv_comp_sub_const]
  change |iteratedDeriv j (seedSourceCutoff 0) (r - r₁)| ≤ C
  rcases lt_or_ge (r - r₁) (1 / 4) with hr | hr
  · have hleft : EqOn (seedSourceCutoff 0) (fun _ ↦ 1) (Iio (1 / 4 : ℝ)) :=
      fun t ht ↦ seed_source_cutoff_eq_one (by simpa only [zero_add] using le_of_lt ht)
    rw [hleft.iteratedDeriv_of_isOpen isOpen_Iio j hr, iteratedDeriv_const]
    split_ifs <;> simp only [abs_one, abs_zero, hC₁, zero_le_one.trans hC₁]
  · rcases le_or_gt (r - r₁) 1 with hr' | hr'
    · exact ((hA j _ ⟨hr, hr'⟩).trans (le_max_right _ _)).trans (hC j hj)
    · have hright : EqOn (seedSourceCutoff 0) (fun _ ↦ 0) (Ioi (1 : ℝ)) :=
        fun t ht ↦ seed_source_cutoff_eq_zero (by simpa only [zero_add] using le_of_lt ht)
      rw [hright.iteratedDeriv_of_isOpen isOpen_Ioi j hr', iteratedDeriv_fun_const_zero, abs_zero]
      exact zero_le_one.trans hC₁

/-- The actual second taper multiplies the potential after the left taper. -/
@[expose] def seedTaperedPotential (r₀ r₁ : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  layerTaper r₁ r * ((1 - layerLeftCutoff r₀ r) * h r)

/-- The velocity of the doubly tapered potential is the derivative in the
actual height coordinate, with the normalized inverse slope. -/
theorem seed_tapered_velocity_of_radial_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × E → ℝ} {p : ℝ × E} {ε r₀ r₁ : ℝ} (hε : ε ≠ 0)
    (hB : DifferentiableAt ℝ B p) (hd : fderiv ℝ B p (1, 0) ≠ 0)
    {H : ℝ × E → ℝ × E}
    (hH : DifferentiableAt ℝ H ((B p - 1) / ε, p.2))
    (hHp : H ((B p - 1) / ε, p.2) = p)
    (hinv : (fun q ↦ ((B (H q) - 1) / ε, (H q).2)) =ᶠ[𝓝 ((B p - 1) / ε, p.2)] id)
    {G h : ℝ → ℝ} (hG : DifferentiableAt ℝ G (B p))
    (hh : DifferentiableAt ℝ h p.1) :
    2 * deriv (fun k ↦ G k + ε ^ 4 * seedTaperedPotential r₀ r₁ h (H ((k - 1) / ε, p.2)).1)
        (B p) =
      2 * deriv G (B p) -
        ε ^ 2 * (2 * deriv (seedTaperedPotential r₀ r₁ h) p.1 /
          (-fderiv ℝ B p (1, 0) / ε ^ 2)) := by
  apply layerMoving_velocity_of_radial_inverse hε hB hd hH hHp hinv hG
  have hleft := (contDiff_layerLeftCutoff r₀).differentiable (by simp) p.1
  have hright := (contDiff_layerTaper r₁).differentiable (by simp) p.1
  exact hright.mul (((differentiableAt_const (1 : ℝ)).sub hleft).mul hh)

/-- Fix the logarithmic seam using only the coefficient loss and smallness
exponents. The loss and accuracy of the left taper may subsequently be chosen
independently. -/
theorem exists_seed_log_endpoints {hi loss smallness : ℝ} (hhi : 0 < hi) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ loss + smallness < M₁ / hi ∧
      ∀ leftLoss accuracy : ℝ, ∃ M' : ℝ,
        M₁ + 1 < M' ∧ 0 < M' ∧ leftLoss + accuracy < M' / hi := by
  obtain ⟨M₁, hM₁, hmargin⟩ :=
    LayerUniformBound.exists_log_endpoint_speed (loss := loss) (l := smallness) hhi
  refine ⟨M₁, hM₁, hmargin, fun leftLoss accuracy ↦ ?_⟩
  obtain ⟨M, hM, hacc⟩ :=
    LayerUniformBound.exists_log_endpoint_speed (loss := leftLoss) (l := accuracy) hhi
  refine ⟨max M (M₁ + 1) + 1, ?_, ?_, ?_⟩
  · linarith only [le_max_right M (M₁ + 1)]
  · linarith only [le_max_left M (M₁ + 1), hM]
  · exact hacc.trans_le (div_le_div_of_nonneg_right
      ((le_max_left M (M₁ + 1)).trans (le_add_of_nonneg_right zero_le_one)) hhi.le)

/-- The left logarithmic taper controls both removed fields in the same
Fourier-weighted slow norms. The right seam is already fixed. -/
theorem exists_seed_left_taper_bounds {ι : Type} {a ε : ι → ℝ}
    {f b : ∀ i, SlowProfile (a i)} {Γ : ι → ℝ × ℝ → ℝ}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    (hb : LayerUniformBound a (fun _ _ ↦ 1) b)
    {hi M₁ : ℝ} (hhi : 0 < hi) (hM₁ : 0 < M₁)
    (hΓ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 < Γ i x.val.2 ∧ Γ i x.val.2 ≤ hi)
    (n k q : ℕ) (loss accuracy : ℝ) :
    ∃ M' : ℝ, M₁ + 1 < M' ∧ ∃ C ≥ (0 : ℝ),
      ∀ i, 0 < ε i → ε i ≤ min 1 (Real.exp (-1 / M')) →
      ∀ (x : profileDomain (a i)), ∀ j ≤ n, ∀ l ≤ k,
        let removed := layerLeftCutoffProfile (a i) (-M' * Real.log (ε i)⁻¹) * f i
        (1 + |x.val.1|) ^ q * (ε i ^ (-loss) * removed.jetSeminorm j l x) ≤ C * ε i ^ accuracy ∧
        (1 + |x.val.1|) ^ q *
          (ε i ^ (-loss) * (b i * kappaDerivation (a i) removed).jetSeminorm j l x) ≤
            C * ε i ^ accuracy := by
  obtain ⟨M, hM, hmargin⟩ :=
    LayerUniformBound.exists_log_endpoint_speed (loss := loss) (l := accuracy) hhi
  let M' := max M (M₁ + 1) + 1
  have hm : M₁ + 1 < M' := by dsimp [M']; linarith only [le_max_right M (M₁ + 1)]
  have hm₀ : 0 < M' := by linarith only [hM₁, hm]
  have hMM : M ≤ M' :=
    (le_max_left M (M₁ + 1)).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨M', hm, hf.log_endpoint_taper hb hhi hm₀
    (hmargin.trans_le (div_le_div_of_nonneg_right hMM hhi.le)) hΓ n k q⟩

/-- Multiply the negative normalized residual by the interior source cutoff. -/
@[expose] def seedCutSource {E : Type*} (r₁ : ℝ) (r residual : E → ℝ) (x : E) : ℝ :=
  -(seedSourceCutoff r₁ (r x) * residual x)

/-- The source computed from two residuals agrees if they agree up to the
right taper. In particular the value of either residual at the taper boundary
is immaterial. -/
theorem seed_cut_source_congr {E : Type*} (r₁ : ℝ) {r f g : E → ℝ}
    (h : ∀ x, r x < r₁ + 1 → f x = g x) :
    seedCutSource r₁ r f = seedCutSource r₁ r g := by
  funext x
  by_cases hx : r x < r₁ + 1
  · simp only [seedCutSource, h x hx]
  · simp only [seedCutSource, seed_source_cutoff_eq_zero (le_of_not_gt hx), zero_mul]

private theorem seed_norm_jet_mul_le
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing K] [NormedAlgebra ℝ K]
    {s : Set E} {x : E} {f g : E → K} {n : ℕ} {U V : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hU : 0 ≤ U)
    (hf' : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ U)
    (hg' : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k g s x‖ ≤ V) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y * g y) s x‖ ≤ 2 ^ n * (U * V) := by
  have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by simp)).trans ?_
  rw [← hchoose, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hf' i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (hg' _ (Nat.sub_le _ _)) (norm_nonneg _) hU)
    (Nat.cast_nonneg _)

/-- Differentiating the cut source costs only the product of the cutoff and
residual jet budgets. This includes mixed jets in all physical chart variables. -/
theorem norm_iteratedFDerivWithin_seed_cut_source_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    {r residual : E → ℝ} {r₁ U V : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hr : ContDiffOn ℝ ∞ r s) (hf : ContDiffOn ℝ ∞ residual s) (hU : 0 ≤ U)
    (hcut : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (seedSourceCutoff r₁ ∘ r) s x‖ ≤ U)
    (hres : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j residual s x‖ ≤ V) :
    ‖iteratedFDerivWithin ℝ n (seedCutSource r₁ r residual) s x‖ ≤ 2 ^ n * (U * V) := by
  have hc := (contDiff_seedSourceCutoff r₁).comp_contDiffOn hr
  have he : seedCutSource r₁ r residual = -(fun y ↦ (seedSourceCutoff r₁ ∘ r) y * residual y) := rfl
  rw [he, iteratedFDerivWithin_neg_apply hs hx, norm_neg]
  exact seed_norm_jet_mul_le hs hx hc hf hU hcut hres

/-- At the rounded inverse power, the difference between the scaled residual
and the model residual of the same round graph has arbitrary prescribed
mixed-jet accuracy under a fixed polynomial bound on the graph data. -/
theorem eventually_seed_scaled_graph_sub_model_le
    {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 1 ≤ D) (p n : ℕ) (accuracy : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
        {t κ : E → ℝ} {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let L := ε ^ 2 * ℓ
        let J := nullSphereRadius (α * L)
        let q := inwardAcousticParameters J L 0 G t κ ang e
        let B := D * ε⁻¹ ^ p
        UniqueDiffOn ℝ s → x ∈ s → 0 < α →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        (∀ y ∈ s, e y 0 = (ang y : Space)) →
        (∀ y ∈ s, ContDiffAt ℝ 2 G (t y, κ y, (ang y : Space))) →
        ContDiffOn ℝ ∞ q s →
        (∀ y ∈ s, ‖AcousticJetParameters.withAlpha α (q y)‖ ≤ B) →
        (∀ y ∈ s, B⁻¹ ≤ phaseGraphRadial G (t y, κ y, (ang y : Space))) →
        (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDerivWithin ℝ j q s x‖ ≤ B) →
        ‖iteratedFDerivWithin ℝ n (fun y ↦
          scaledAcousticGraphRhs α L 0 G (t y) (κ y) (ang y) -
            acousticModelGraphRhs J L 0 G (t y) (κ y) (ang y)) s x‖ ≤
          C * ε ^ accuracy := by
  obtain ⟨C, N, hC, hscaled⟩ :=
    exists_norm_iteratedFDerivWithin_scaled_acoustic_graph_sub_model_le n
  refine ⟨C * D ^ N, by positivity, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_inward_scaled_core_alpha_absorption hℓ hD p N accuracy,
    hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε habs hε₁ hε
  intro E _ _ s x α G t κ ang e L J q B hs hx hα hround he hG hq hsize hR hj
  have hp : 0 < ε := hε
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ ((one_le_inv₀ hp).2 hε₁))
  obtain ⟨hαsmall, hαloss⟩ := habs α hα hround
  calc
    _ ≤ C * B ^ N * |α| := hscaled hs hx he hG hq hB hαsmall hsize hR hj
    _ = C * (B ^ N * |α|) := mul_assoc _ _ _
    _ ≤ C * (D ^ N * ε ^ accuracy) := mul_le_mul_of_nonneg_left hαloss (zero_le_one.trans hC)
    _ = _ := (mul_assoc _ _ _).symm

/-- The scaled functional residual has an exact factorization by its first
possible uncancelled power, plus the two genuine velocity Taylor errors. -/
theorem exists_seed_functional_residual_factor
    {A : Type*} [CommRing A] [Algebra ℚ A]
    (L : LayerFormalData A) (u h : ℕ → A) (N : ℕ)
    (hfast : L.fast (u 0) = 0) (hcoeff : ∀ j ≤ N, L.residualCoeff u h j = 0) :
    ∃ Q : Polynomial A,
      L.scaledResidualPolynomial u h N = Polynomial.X ^ (N + 2) * Q ∧
      ∀ (φ : A →+* ℂ) (ε : ℝ) (radial zeroth : ℂ),
      let ev := layerPolynomialEval φ ε
      let v := layerPolynomial (fun j ↦ if j = 0 then 0 else u j) (N + 1)
      L.scaledFunctionalResidual u h N φ ε radial zeroth =
        (ε : ℂ) ^ (N + 2) * ev Q +
          (ε : ℂ) ^ 2 *
            ((radial - ev (layerTaylorPolynomial L.radialTaylor v N)) *
              ev (layerPolynomial (fun j ↦ L.radial (u j)) (N + 1)) +
             (zeroth - ev (layerTaylorPolynomial L.zerothTaylor v N)) *
              ev (layerPolynomial u (N + 1))) := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff (n := N + 2) |>.mpr
    (fun j hj ↦ L.coeff_scaledResidualPolynomial_eq_zero u h N hfast hcoeff j (by omega))
  refine ⟨Q, hQ, fun φ ε radial zeroth ↦ ?_⟩
  intro ev v
  have he : ev (L.scaledResidualPolynomial u h N) = (ε : ℂ) ^ (N + 2) * ev Q := by
    rw [hQ, map_mul, map_pow]
    simp only [ev, layerPolynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [← he]
  dsimp only [LayerFormalData.scaledFunctionalResidual, LayerFormalData.scaledResidualPolynomial, v, ev]
  simp only [map_add, map_mul, map_sub, layerPolynomialEval, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  ring

/-- Pointwise Taylor control of the evaluated integrated layer. The velocity
segment uses the actual two frozen coefficient functions. -/
theorem norm_seed_integrated_functional_residual_le {a : ℝ}
    (L : LayerFormalData (SlowProfile a)) (u h : ℕ → SlowProfile a) (N : ℕ)
    (hfast : L.fast (u 0) = 0) (hcoeff : ∀ j ≤ N, L.residualCoeff u h j = 0)
    (z : profileDomain a) (d : ℕ) (θ : ℝ × ℝ) (ξ : ℝ) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (radial zeroth : ℂ → ℂ) (Cᵣ C₀ : ℝ) :
    let g := seedIntegratedCoeff L u h N
    let φ := layerProfileReconstruct z d θ ξ
    let ev := layerPolynomialEval φ ε
    let v := ev (layerPolynomial (fun j ↦ if j = 0 then 0 else u j) (N + 1))
    let rPath := fun t : ℝ ↦ radial (φ (u 0) + (t : ℂ) * v)
    let zPath := fun t : ℝ ↦ zeroth (φ (u 0) + (t : ℂ) * v)
    ContDiffOn ℝ (N + 1) rPath (Icc 0 1) →
    ContDiffOn ℝ (N + 1) zPath (Icc 0 1) →
    (∀ j ≤ N, taylorCoeffWithin rPath j (Icc 0 1) 0 = φ (L.radialTaylor j) * v ^ j) →
    (∀ j ≤ N, taylorCoeffWithin zPath j (Icc 0 1) 0 = φ (L.zerothTaylor j) * v ^ j) →
    (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (N + 1) rPath (Icc 0 1) t‖ ≤
      Cᵣ * ε ^ (N + 1)) →
    (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (N + 1) zPath (Icc 0 1) t‖ ≤
      C₀ * ε ^ (N + 1)) →
    let p := L.scaledResidualPolynomial u g N
    ‖L.scaledFunctionalResidual u g N φ ε (rPath 1) (zPath 1)‖ ≤
      (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * ε ^ (N + 2) +
        ε ^ 2 * (Cᵣ * ε ^ (N + 1) / (N.factorial : ℝ) *
          ‖ev (layerPolynomial (fun j ↦ L.radial (u j)) (N + 1))‖ +
          C₀ * ε ^ (N + 1) / (N.factorial : ℝ) *
          ‖ev (layerPolynomial u (N + 1))‖) := by
  exact L.norm_scaledFunctionalResidual_le u (seedIntegratedCoeff L u h N) N
    (layerProfileReconstruct z d θ ξ) hε hfast
    (fun j hj ↦ seed_integrated_residual_coeff_eq_zero L u h hj (hcoeff j hj))
    radial zeroth Cᵣ C₀

private theorem seed_norm_jet_mul_const_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {f : E → ℂ} {n : ℕ} (c : ℂ)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ c * f y) s x‖ =
      ‖c‖ * ‖iteratedFDerivWithin ℝ n f s x‖ := by
  change ‖iteratedFDerivWithin ℝ n (c • f) s x‖ = _
  rw [iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by simp)) hs hx, norm_smul]

/-- The exact factorization gives a mixed-jet estimate with independently
differentiated Taylor errors. All chart variables are differentiated jointly,
holding the truncation parameter and the evaluated layer data fixed as a family
of functions on the chart. -/
theorem exists_norm_iteratedFDerivWithin_seed_functional_residual_le
    {A : Type*} [CommRing A] [Algebra ℚ A]
    (L : LayerFormalData A) (u h : ℕ → A) (N : ℕ)
    (hfast : L.fast (u 0) = 0) (hcoeff : ∀ j ≤ N, L.residualCoeff u h j = 0) :
    ∃ Q : Polynomial A,
      L.scaledResidualPolynomial u h N = Polynomial.X ^ (N + 2) * Q ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {n : ℕ} {ε K U V : ℝ}
        (φ : E → A →+* ℂ) (radial zeroth : E → ℂ),
        let ev := fun y ↦ layerPolynomialEval (φ y) ε
        let v := layerPolynomial (fun j ↦ if j = 0 then 0 else u j) (N + 1)
        let q := fun y ↦ ev y Q
        let R := fun y ↦ ev y (layerPolynomial (fun j ↦ L.radial (u j)) (N + 1))
        let W := fun y ↦ ev y (layerPolynomial u (N + 1))
        let r := fun y ↦ radial y - ev y (layerTaylorPolynomial L.radialTaylor v N)
        let z := fun y ↦ zeroth y - ev y (layerTaylorPolynomial L.zerothTaylor v N)
        UniqueDiffOn ℝ s → x ∈ s → 0 ≤ ε →
        ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ R s → ContDiffOn ℝ ∞ W s →
        ContDiffOn ℝ ∞ r s → ContDiffOn ℝ ∞ z s →
        (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j q s x‖ ≤ K) →
        (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j R s x‖ ≤ U ∧
          ‖iteratedFDerivWithin ℝ j W s x‖ ≤ U) →
        (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j r s x‖ ≤ V * ε ^ (N + 1) ∧
          ‖iteratedFDerivWithin ℝ j z s x‖ ≤ V * ε ^ (N + 1)) →
        ‖iteratedFDerivWithin ℝ n
          (fun y ↦ L.scaledFunctionalResidual u h N (φ y) ε (radial y) (zeroth y)) s x‖ ≤
          ε ^ (N + 2) * K + ε ^ 2 * (2 * 2 ^ n * (V * ε ^ (N + 1) * U)) := by
  obtain ⟨Q, hQ, heval⟩ := exists_seed_functional_residual_factor L u h N hfast hcoeff
  refine ⟨Q, hQ, ?_⟩
  intro E _ _ s x n ε K U V φ radial zeroth ev v q R W r z hs hx hε
    hq hR hW hr hz hqj hRWj hrzj
  have he (y : E) :
      L.scaledFunctionalResidual u h N (φ y) ε (radial y) (zeroth y) =
        (ε : ℂ) ^ (N + 2) * q y + (ε : ℂ) ^ 2 * (r y * R y + z y * W y) :=
    heval (φ y) ε (radial y) (zeroth y)
  let f : E → ℂ := fun y ↦ r y * R y + z y * W y
  have hf₁ := hr.mul hR
  have hf₂ := hz.mul hW
  have hf : ContDiffOn ℝ ∞ f s := hf₁.add hf₂
  have hV := (norm_nonneg _).trans (hrzj 0 (Nat.zero_le n)).1
  have h₁ := seed_norm_jet_mul_le hs hx hr hR hV
    (fun j hj ↦ (hrzj j hj).1) (fun j hj ↦ (hRWj j hj).1)
  have h₂ := seed_norm_jet_mul_le hs hx hz hW hV
    (fun j hj ↦ (hrzj j hj).2) (fun j hj ↦ (hRWj j hj).2)
  have hfj : ‖iteratedFDerivWithin ℝ n f s x‖ ≤ 2 * 2 ^ n * (V * ε ^ (N + 1) * U) := by
    change ‖iteratedFDerivWithin ℝ n ((fun y ↦ r y * R y) + (fun y ↦ z y * W y)) s x‖ ≤ _
    rw [iteratedFDerivWithin_add_apply ((hf₁ x hx).of_le (by simp)) ((hf₂ x hx).of_le (by simp)) hs hx]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [funext he]
  change ‖iteratedFDerivWithin ℝ n
    ((fun y ↦ (ε : ℂ) ^ (N + 2) * q y) + (fun y ↦ (ε : ℂ) ^ 2 * f y)) s x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply
    (((contDiffOn_const.mul hq) x hx).of_le (by simp))
    (((contDiffOn_const.mul hf) x hx).of_le (by simp)) hs hx]
  refine (norm_add_le _ _).trans ?_
  rw [seed_norm_jet_mul_const_le _ hs hx hq, seed_norm_jet_mul_const_le _ hs hx hf,
    norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  exact add_le_add (mul_le_mul_of_nonneg_left (hqj n le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left hfj (by positivity))

/-- The physical source uses the exact scaled equation at zero damping,
evaluated on the interior potential after both tapers. -/
@[expose] def seedScaledSource {E : Type*} (r₁ α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (r t κ : E → ℝ) (ang : E → UnitSphere) : E → ℝ :=
  seedCutSource r₁ r (fun x ↦ scaledAcousticGraphRhs α L 0 G (t x) (κ x) (ang x))

/-- The exact scaled source is zero on and beyond the beginning of the
right taper. -/
theorem seed_scaled_source_eq_zero {E : Type*} {r₁ α L : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {r t κ : E → ℝ} {ang : E → UnitSphere} {x : E}
    (hx : r₁ + 1 ≤ r x) :
    seedScaledSource r₁ α L G r t κ ang x = 0 := by
  simp only [seedScaledSource, seedCutSource, seed_source_cutoff_eq_zero hx, zero_mul, neg_zero]

/-- Joint derivatives of the cut scaled source are bounded by the sum of
the model and finite-power error budgets times the cutoff budget. -/
theorem norm_iteratedFDerivWithin_seed_scaled_source_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    {r₁ α L U V D : ℝ} {G : ℝ × ℝ × Space → ℝ} {r t κ : E → ℝ}
    {ang : E → UnitSphere} {n : ℕ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hr : ContDiffOn ℝ ∞ r s) (hU : 0 ≤ U) :
    let model := fun y ↦ acousticModelGraphRhs (nullSphereRadius (α * L)) L 0 G
      (t y) (κ y) (ang y)
    let correction := fun y ↦ scaledAcousticGraphRhs α L 0 G (t y) (κ y) (ang y) - model y
    ContDiffOn ℝ ∞ model s → ContDiffOn ℝ ∞ correction s →
    (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (seedSourceCutoff r₁ ∘ r) s x‖ ≤ U) →
    (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j model s x‖ ≤ V) →
    (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j correction s x‖ ≤ D) →
    ‖iteratedFDerivWithin ℝ n (seedScaledSource r₁ α L G r t κ ang) s x‖ ≤
      2 ^ n * (U * (V + D)) := by
  intro model correction hm hd hcut hmj hdj
  have he : (fun y ↦ scaledAcousticGraphRhs α L 0 G (t y) (κ y) (ang y)) = model + correction := by
    funext y
    change _ = model y + (_ - model y)
    ring
  unfold seedScaledSource
  rw [he]
  apply norm_iteratedFDerivWithin_seed_cut_source_le hs hx hr (hm.add hd) hU hcut
  intro j hj
  change ‖iteratedFDerivWithin ℝ j (model + correction) s x‖ ≤ V + D
  rw [iteratedFDerivWithin_add_apply ((hm x hx).of_le (by simp)) ((hd x hx).of_le (by simp)) hs hx]
  exact (norm_add_le _ _).trans (add_le_add (hmj j hj) (hdj j hj))

/-- Pick a truncation order after the accuracy and the fixed coordinate loss.
The scaled functional residual has one spare power for the large transport
and any higher power can be obtained by increasing the truncation order. -/
theorem exists_seed_truncation_order (loss accuracy : ℝ) :
    ∃ N : ℕ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ε ^ (-loss) * ε ^ (N + 1) ≤ ε ^ accuracy := by
  obtain ⟨N, hN⟩ := exists_nat_ge (accuracy + loss)
  refine ⟨N, fun {ε} hε hε₁ ↦ ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hε, Nat.cast_add, Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hN])

private theorem seed_taylor_eval_eq_sum {A : Type*} [CommRing A] (φ : A →+* ℂ)
    (ε : ℝ) (T : ℕ → A) (v : Polynomial A) (N : ℕ) :
    layerPolynomialEval φ ε (layerTaylorPolynomial T v N) =
      ∑ j ∈ Finset.range (N + 1), φ (T j) * (layerPolynomialEval φ ε v) ^ j := by
  simp only [layerTaylorPolynomial, map_sum, map_mul, map_pow, layerPolynomialEval,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

/-- The radial remainder of the evaluated round coefficients is the genuine
velocity-segment remainder, with both denominators taken on the same graph. -/
theorem seed_evaluated_radial_taylor_error {A : Type*} [CommRing A]
    (φ : A →+* ℂ) (ε V tilt Γ u₀ u : ℝ) (n : ℕ)
    (T : ℕ → A) (v : Polynomial A)
    (hv : layerPolynomialEval φ ε v = ((u - u₀ : ℝ) : ℂ))
    (hT : ∀ j ≤ n + 1, φ (T j) = (layerRadialTaylor ε V tilt Γ u₀ j : ℂ)) :
    (layerNormalizedRadial ε V tilt Γ u : ℂ) -
        layerPolynomialEval φ ε (layerTaylorPolynomial T v (n + 1)) =
      ((layerNormalizedRadial ε V tilt Γ u -
        (layerNormalizedRadial ε V tilt Γ u₀ + layerRadialTaylorOne ε V u₀ * (u - u₀) +
          ∑ k ∈ Finset.range n,
            layerRadialTaylorHigher ε V u₀ k * (u - u₀) ^ (k + 2)) : ℝ) : ℂ) := by
  have hp : layerPolynomialEval φ ε (layerTaylorPolynomial T v (n + 1)) =
      ((∑ j ∈ Finset.range (n + 1 + 1),
        layerRadialTaylor ε V tilt Γ u₀ j * (u - u₀) ^ j : ℝ) : ℂ) := by
    rw [seed_taylor_eval_eq_sum, hv, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hT j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Complex.ofReal_mul, Complex.ofReal_pow]
  have hreal :
      (∑ j ∈ Finset.range (n + 1 + 1), layerRadialTaylor ε V tilt Γ u₀ j * (u - u₀) ^ j) =
        layerNormalizedRadial ε V tilt Γ u₀ + layerRadialTaylorOne ε V u₀ * (u - u₀) +
          ∑ k ∈ Finset.range n, layerRadialTaylorHigher ε V u₀ k * (u - u₀) ^ (k + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [layerRadialTaylor, pow_zero, mul_one]
    ring
  rw [hp, hreal, Complex.ofReal_sub]

/-- The zeroth-order remainder has precisely the segment form that carries
the inward radial derivative as an additional multiplier. -/
theorem seed_evaluated_zeroth_taylor_error {A : Type*} [CommRing A]
    (φ : A →+* ℂ) (ε V curvature radial speed Z u₀ u : ℝ) (n : ℕ)
    (T : ℕ → A) (v : Polynomial A)
    (hv : layerPolynomialEval φ ε v = ((u - u₀ : ℝ) : ℂ))
    (hT : ∀ j ≤ n, φ (T j) = (layerZerothTaylor ε V curvature radial speed Z u₀ j : ℂ)) :
    (layerNormalizedZeroth ε V curvature radial speed Z u : ℂ) -
        layerPolynomialEval φ ε (layerTaylorPolynomial T v n) =
      ((layerNormalizedZeroth ε V curvature radial speed Z u -
        (layerNormalizedZeroth ε V curvature radial speed Z u₀ +
          ∑ k ∈ Finset.range n,
            layerZerothTaylorSucc ε V radial speed u₀ k * (u - u₀) ^ (k + 1)) : ℝ) : ℂ) := by
  have hp : layerPolynomialEval φ ε (layerTaylorPolynomial T v n) =
      ((∑ j ∈ Finset.range (n + 1),
        layerZerothTaylor ε V curvature radial speed Z u₀ j * (u - u₀) ^ j : ℝ) : ℂ) := by
    rw [seed_taylor_eval_eq_sum, hv, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hT j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hp, Finset.sum_range_succ', Complex.ofReal_sub]
  simp only [layerZerothTaylor, pow_zero, mul_one, add_comm]

/-- With a fixed right seam, the perturbation is already small on its entire
interior support at the required coefficient accuracy. The estimate allows a
fixed radial polynomial loss and a fixed cost for changing coordinates. -/
theorem seed_interior_support_jet_bound {ι : Type} {a ε : ι → ℝ}
    {f : ∀ i, SlowProfile (a i)} {Γ : ι → ℝ × ℝ → ℝ}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    {hi M₁ loss smallness : ℝ} (hhi : 0 < hi) (hM₁ : 0 < M₁)
    (hmargin : loss + smallness < M₁ / hi)
    (hΓ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 < Γ i x.val.2 ∧ Γ i x.val.2 ≤ hi)
    (n k q : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, 0 < ε i → ε i ≤ min 1 (Real.exp (-3 / M₁)) →
      ∀ (x : profileDomain (a i)), x.val.1 ≤ -M₁ * Real.log (ε i)⁻¹ + 3 →
      ∀ j ≤ n, ∀ l ≤ k,
        (1 + |x.val.1|) ^ q * (ε i ^ (-loss) * (f i).jetSeminorm j l x) ≤
          C * ε i ^ smallness :=
  hf.log_endpoint hhi hM₁ hmargin hΓ n k q

/-- Polynomial dependence on the logarithmic coordinate costs one power
uniformly on a fixed logarithmic slab. The constant may depend on the
polynomial degree, so the truncation order can be increased at fixed seam. -/
theorem seed_logarithmic_weight_le (k : ℕ) {M ε r R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hr : r ∈ Icc (-M * Real.log ε⁻¹) R) :
    (1 + |r|) ^ k ≤ ((1 + M + R) ^ k * k.factorial * Real.exp 1) * ε⁻¹ := by
  have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 hε₁)
  have hrabs : |r| ≤ M * Real.log ε⁻¹ + R := by
    apply abs_le.mpr
    constructor <;> linarith only [hr.1, hr.2, hR, mul_nonneg hM hlog]
  have hlin : 1 + |r| ≤ (1 + M + R) * (1 + Real.log ε⁻¹) := by
    nlinarith only [hrabs, hM, hR, hlog, mul_nonneg hR hlog]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp := (div_le_iff₀ hfac).1
    (Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one hlog) k)
  rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)] at hexp
  calc
    _ ≤ ((1 + M + R) * (1 + Real.log ε⁻¹)) ^ k :=
      pow_le_pow_left₀ (by positivity) hlin _
    _ ≤ (1 + M + R) ^ k * ((Real.exp 1 * ε⁻¹) * k.factorial) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

private theorem seed_norm_complex_jet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {f : E → ℝ} {n : ℕ}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (f y : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  have h₀ : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one
      (fun y ↦ by rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := n)
    (hf.contDiffAt (hs.mem_nhds hx)) (by simp)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))

/-- Differentiate the evaluated Taylor errors of the actual radial and
reaction coefficient formulas. The hypotheses identify only the frozen
Taylor coefficients and the normalized velocity increment. The estimates
use the entire mixed jet, including derivatives of the displaced denominators. -/
theorem exists_seed_evaluated_taylor_error_jets
    {A : Type*} [CommRing A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m n : ℕ) :
    ∃ Cᵣ ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ),
      ∀ {s : Set E} {x : E} {ε B : ℝ} (φ : E → A →+* ℂ)
        (Tᵣ T₀ : ℕ → A) (v : Polynomial A)
        {V u₀ w tilt Γ curvature radial speed Z : E → ℝ},
        let u := fun y ↦ u₀ y + ε * w y
        let D := fun y ↦ V y - ε ^ 2 * u₀ y
        let D' := fun y ↦ V y - ε ^ 2 * u y
        let r := fun y ↦ (layerNormalizedRadial ε (V y) (tilt y) (Γ y) (u y) : ℂ) -
          layerPolynomialEval (φ y) ε (layerTaylorPolynomial Tᵣ v (n + 1))
        let z := fun y ↦
          (layerNormalizedZeroth ε (V y) (curvature y) (radial y) (speed y) (Z y) (u y) : ℂ) -
            layerPolynomialEval (φ y) ε (layerTaylorPolynomial T₀ v (n + 1))
        IsOpen s → x ∈ s → 0 < ε → 1 ≤ B →
        ContDiffOn ℝ ∞ w s → ContDiffOn ℝ ∞ V s → ContDiffOn ℝ ∞ u₀ s →
        ContDiffOn ℝ ∞ radial s → ContDiffOn ℝ ∞ speed s →
        MapsTo V s (Ioi 0) → MapsTo D s (Ioi 0) → MapsTo D' s (Ioi 0) →
        V x ∈ Icc (1 / 2) 2 → D x ∈ Icc (1 / 2) 2 → D' x ∈ Icc (1 / 2) 2 →
        (∀ y ∈ s, layerPolynomialEval (φ y) ε v = ((u y - u₀ y : ℝ) : ℂ)) →
        (∀ y ∈ s, ∀ j ≤ n + 1, φ y (Tᵣ j) =
          (layerRadialTaylor ε (V y) (tilt y) (Γ y) (u₀ y) j : ℂ)) →
        (∀ y ∈ s, ∀ j ≤ n + 1, φ y (T₀ j) =
          (layerZerothTaylor ε (V y) (curvature y) (radial y) (speed y) (Z y) (u₀ y) j : ℂ)) →
        LayerMovingJetLE m x w B → LayerMovingJetLE m x V B →
        LayerMovingJetLE m x D B → LayerMovingJetLE m x D' B →
        LayerMovingJetLE m x speed B → LayerMovingJetLE m x radial B →
        ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j r x‖ ≤
              Cᵣ * B ^ (n + 2 + m * (n + 2) + m) * ε ^ (3 * n + 3) ∧
            ‖iteratedFDeriv ℝ j z x‖ ≤
              C₀ * B ^ (2 + m + (n + 1 + 1 + m * (n + 1 + 1) + m)) *
                ε ^ (3 * (n + 1) + 2) := by
  obtain ⟨Cᵣ, hCᵣ, hrad⟩ := exists_layer_normalized_radial_segment_jet_le (E := E) m n
  obtain ⟨C₀, hC₀, hzero⟩ := exists_layer_normalized_zeroth_segment_jet_le (E := E) m (n + 1)
  refine ⟨Cᵣ, hCᵣ, C₀, hC₀, ?_⟩
  intro s x ε B φ Tᵣ T₀ v V u₀ w tilt Γ curvature radial speed Z u D D' r z
    hs hx hε hB hw hV hu₀ hradial hspeed hVp hpD hpD' hVx hDx hD'x hv hTr hTz
    hwj hVj hDj hD'j hspeedj hradialj j hj
  let rr := fun y ↦ layerNormalizedRadial ε (V y) (tilt y) (Γ y) (u y) -
    (layerNormalizedRadial ε (V y) (tilt y) (Γ y) (u₀ y) +
      layerRadialTaylorOne ε (V y) (u₀ y) * (u y - u₀ y) +
      ∑ k ∈ Finset.range n, layerRadialTaylorHigher ε (V y) (u₀ y) k * (u y - u₀ y) ^ (k + 2))
  let rz := fun y ↦ layerNormalizedZeroth ε (V y) (curvature y) (radial y) (speed y) (Z y) (u y) -
    (layerNormalizedZeroth ε (V y) (curvature y) (radial y) (speed y) (Z y) (u₀ y) +
      ∑ k ∈ Finset.range (n + 1),
        layerZerothTaylorSucc ε (V y) (radial y) (speed y) (u₀ y) k * (u y - u₀ y) ^ (k + 1))
  have her : EqOn r (fun y ↦ (rr y : ℂ)) s := fun y hy ↦
    seed_evaluated_radial_taylor_error (φ y) ε (V y) (tilt y) (Γ y) (u₀ y) (u y) n
      Tᵣ v (hv y hy) (hTr y hy)
  have hez : EqOn z (fun y ↦ (rz y : ℂ)) s := fun y hy ↦
    seed_evaluated_zeroth_taylor_error (φ y) ε (V y) (curvature y) (radial y) (speed y) (Z y)
      (u₀ y) (u y) (n + 1) T₀ v (hv y hy) (hTz y hy)
  have hu : ContDiffOn ℝ ∞ u s := hu₀.add (contDiffOn_const.mul hw)
  have hD : ContDiffOn ℝ ∞ D s := hV.sub (contDiffOn_const.mul hu₀)
  have hD' : ContDiffOn ℝ ∞ D' s := hV.sub (contDiffOn_const.mul hu)
  have hrrEq : EqOn rr
      (fun y ↦ ε ^ (2 * n + 1) * (u y - u₀ y) ^ (n + 2) / (D y ^ (n + 2) * D' y)) s := by
    intro y hy
    dsimp [rr]
    rw [layer_normalized_radial_taylor ε hε.ne' (hVp hy).ne' (hpD hy).ne' (hpD' hy).ne' n,
      add_sub_cancel_left]
  have hrzEq : EqOn rz (fun y ↦ (speed y * radial y / V y) *
      (ε ^ (2 * (n + 1) + 1) * (u y - u₀ y) ^ (n + 1 + 1) /
        (D y ^ (n + 1 + 1) * D' y))) s := by
    intro y hy
    dsimp [rz]
    rw [layer_normalized_zeroth_taylor ε hε.ne' (hVp hy).ne' (hpD hy).ne' (hpD' hy).ne' (n + 1),
      add_sub_cancel_left]
  have hrem (k : ℕ) (c : ℝ) : ContDiffOn ℝ ∞
      (fun y ↦ c * (u y - u₀ y) ^ k / (D y ^ k * D' y)) s :=
    (contDiffOn_const.mul ((hu.sub hu₀).pow k)).div ((hD.pow k).mul hD')
      (fun _ hy ↦ mul_ne_zero (pow_ne_zero _ (hpD hy).ne') (hpD' hy).ne')
  have hrr := (hrem (n + 2) (ε ^ (2 * n + 1))).congr hrrEq
  have hrz := (((hspeed.mul hradial).div hV (fun _ hy ↦ (hVp hy).ne')).mul
    (hrem (n + 1 + 1) (ε ^ (2 * (n + 1) + 1)))).congr hrzEq
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rw [← iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_congr her hx,
      iteratedFDerivWithin_of_isOpen _ hs hx]
    refine (seed_norm_complex_jet_le hs hx hrr).trans ?_
    simpa only [mul_one] using
      hrad hs hx hw hV hu₀ (fun _ hy ↦ (hVp hy).ne') hε ht hpD
        (by simpa only [mul_one] using hpD') hDx (by simpa only [mul_one] using hD'x)
        hB hwj hDj (by simpa only [mul_one] using hD'j) j hj
  · rw [← iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_congr hez hx,
      iteratedFDerivWithin_of_isOpen _ hs hx]
    refine (seed_norm_complex_jet_le hs hx hrz).trans ?_
    simpa only [mul_one] using
      hzero hs hx hw hV hu₀ hradial hspeed hVp hVx hε ht hpD
        (by simpa only [mul_one] using hpD') hDx (by simpa only [mul_one] using hD'x)
        hB hwj hVj hDj (by simpa only [mul_one] using hD'j) hspeedj hradialj j hj

/-- The interior graph potential is the inward graph plus the tapered layer
potential evaluated by the inverse height map. -/
@[expose] def seedInteriorGraph {E : Type*} (ε r₀ r₁ : ℝ)
    (G h : ℝ × E → ℝ) (H : ℝ × E → ℝ × E) (p : ℝ × E) : ℝ :=
  let q := H ((p.1 - 1) / ε, p.2)
  G p + ε ^ 4 * seedTaperedPotential r₀ r₁ (fun r ↦ h (r, p.2)) q.1

/-- At an inverse point the interior graph velocity is obtained by
differentiating the tapered perturbation in the moving radial coordinate. -/
theorem seed_interior_graph_velocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × E → ℝ} {p : ℝ × E} {ε r₀ r₁ : ℝ} (hε : ε ≠ 0)
    (hB : DifferentiableAt ℝ B p) (hd : fderiv ℝ B p (1, 0) ≠ 0)
    {H : ℝ × E → ℝ × E}
    (hH : DifferentiableAt ℝ H ((B p - 1) / ε, p.2))
    (hHp : H ((B p - 1) / ε, p.2) = p)
    (hinv : (fun q ↦ ((B (H q) - 1) / ε, (H q).2)) =ᶠ[𝓝 ((B p - 1) / ε, p.2)] id)
    {G h : ℝ × E → ℝ}
    (hG : DifferentiableAt ℝ (fun k ↦ G (k, p.2)) (B p))
    (hh : DifferentiableAt ℝ (fun r ↦ h (r, p.2)) p.1) :
    2 * deriv (fun k ↦ seedInteriorGraph ε r₀ r₁ G h H (k, p.2)) (B p) =
      2 * deriv (fun k ↦ G (k, p.2)) (B p) -
        ε ^ 2 * (2 * deriv (seedTaperedPotential r₀ r₁ (fun r ↦ h (r, p.2))) p.1 /
          (-fderiv ℝ B p (1, 0) / ε ^ 2)) :=
  seed_tapered_velocity_of_radial_inverse hε hB hd hH hHp hinv hG hh

/-- Up to the start of the right taper the graph can be computed using the
left taper alone, throughout a neighborhood in all physical variables. -/
theorem seed_interior_graph_eventuallyEq_left {E : Type*} [TopologicalSpace E]
    {G h : ℝ × E → ℝ} {H : ℝ × E → ℝ × E} {p : ℝ × E} {ε r₀ r₁ : ℝ}
    (hH : ContinuousAt H ((p.1 - 1) / ε, p.2))
    (hp : (H ((p.1 - 1) / ε, p.2)).1 < r₁ + 1) :
    seedInteriorGraph ε r₀ r₁ G h H =ᶠ[𝓝 p] fun q ↦
      let x := H ((q.1 - 1) / ε, q.2)
      G q + ε ^ 4 * ((1 - layerLeftCutoff r₀ x.1) * h (x.1, q.2)) := by
  have hcoord : ContinuousAt (fun q : ℝ × E ↦ ((q.1 - 1) / ε, q.2)) p :=
    ((continuous_fst.sub continuous_const).div_const _).prodMk continuous_snd |>.continuousAt
  have hcomp : ContinuousAt (fun q : ℝ × E ↦ H ((q.1 - 1) / ε, q.2)) p :=
    ContinuousAt.comp (f := fun q : ℝ × E ↦ ((q.1 - 1) / ε, q.2)) (x := p) hH hcoord
  have hnear := hcomp.fst.eventually (gt_mem_nhds hp)
  filter_upwards [hnear] with q hq
  have hEq := layerTaper_eq_one hq.le
  simp only [seedInteriorGraph, seedTaperedPotential, hEq, one_mul]

/-- Inside the left taper's inner plateau the perturbation is identically
zero, locally in every physical direction. -/
theorem seed_interior_graph_eventuallyEq_inward {E : Type*} [TopologicalSpace E]
    {G h : ℝ × E → ℝ} {H : ℝ × E → ℝ × E} {p : ℝ × E} {ε r₀ r₁ : ℝ}
    (hH : ContinuousAt H ((p.1 - 1) / ε, p.2))
    (hp : (H ((p.1 - 1) / ε, p.2)).1 < r₀) :
    seedInteriorGraph ε r₀ r₁ G h H =ᶠ[𝓝 p] G := by
  have hcoord : ContinuousAt (fun q : ℝ × E ↦ ((q.1 - 1) / ε, q.2)) p :=
    ((continuous_fst.sub continuous_const).div_const _).prodMk continuous_snd |>.continuousAt
  have hcomp : ContinuousAt (fun q : ℝ × E ↦ H ((q.1 - 1) / ε, q.2)) p :=
    ContinuousAt.comp (f := fun q : ℝ × E ↦ ((q.1 - 1) / ε, q.2)) (x := p) hH hcoord
  have hnear := hcomp.fst.eventually (gt_mem_nhds hp)
  filter_upwards [hnear] with q hq
  have hEq := layerLeftCutoff_eq_one hq.le
  simp only [seedInteriorGraph, seedTaperedPotential, hEq, sub_self, zero_mul, mul_zero, add_zero]

/-- The normalized round layer residual determines the source for the model
equation at the displaced height. The incoming residual contributes with
the same sign and normalization as in the round graph equation. -/
theorem seed_round_model_source_eq_layer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G Gin R Rin : ℝ × E → ℝ} {B : ℝ → E → ℝ}
    (hG : ContDiff ℝ 2 G) (hGin : ContDiff ℝ 2 Gin)
    (hR : ContDiff ℝ 1 R) (hRin : ContDiff ℝ 1 Rin)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGinRin : ∀ p, Rin p = 2 * fderiv ℝ Gin p (1, 0))
    {ε r dB : ℝ} (J L Γ Z : ℝ) (x D₀ Y₁ Y₂ Yᵣ : E)
    (hB : ContDiff ℝ 2 (B r))
    (hBr : HasDerivAt (fun t ↦ B t x) (-(ε ^ 2) * dB) r)
    (hε : ε ≠ 0) (hdB : dB ≠ 0) (hU : R (B r x, x) ≠ 0)
    (hV : Rin (B r x, x) ≠ 0) :
    let P := fun y ↦ (B r y, y)
    let V := Rin (P x)
    let u := fun y ↦ (Rin (P y) - R (P y)) / ε ^ 2
    let h := fun y ↦ (G (P y) - Gin (P y)) / ε ^ 4
    let ur := deriv (fun t ↦ (Rin (B t x, x) - R (B t x, x)) / ε ^ 2) r
    let tilt := -inwardRoundTilt J ε V (B r) x D₀ Y₁ Y₂ Yᵣ / ε ^ 2
    let curvature := -inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2)
    let transport := fderiv ℝ u x D₀ / ε -
      inwardRoundPairing J (B r) u x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)
    let residual := fun (F S : ℝ × E → ℝ) ↦
      flatGraphResidual ε (B r x) (S (P x)) (fderiv ℝ S (P x) (1, 0)) L
        (fderiv ℝ S (P x) (0, D₀))
        (inwardRoundLaplacian J ε F (P x) (0, Y₁) (0, Y₂) (0, Yᵣ))
    (-residual G R) =
      ε ^ 2 / dB *
        ((Γ + u x + ε * layerNormalizedRadial ε V tilt Γ (u x)) * ur +
          dB * transport - dB / 2 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ +
          (-1 + 2 * Z + ε * layerNormalizedZeroth ε V curvature
            (fderiv ℝ Rin (P x) (1, 0)) dB Z (u x)) * u x) - residual Gin Rin := by
  intro P V u h ur tilt curvature transport residual
  have huv : V - ε ^ 2 * u x = R (P x) := by
    dsimp only [u]
    change V - ε ^ 2 * ((V - R (P x)) / ε ^ 2) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]
    ring
  have hA : Γ + u x + ε * layerNormalizedRadial ε V tilt Γ (u x) =
      tilt + u x / (V * R (P x)) := by
    unfold layerNormalizedRadial layerVelocityReciprocal
    rw [huv, ← mul_div_assoc, mul_div_cancel_left₀ _ hε]
    ring
  have hc : -1 + 2 * Z + ε * layerNormalizedZeroth ε V curvature
      (fderiv ℝ Rin (P x) (1, 0)) dB Z (u x) =
        dB * (curvature + fderiv ℝ Rin (P x) (1, 0) / (V * R (P x))) := by
    unfold layerNormalizedZeroth layerVelocityReciprocal
    rw [huv, ← mul_div_assoc, mul_div_cancel_left₀ _ hε]
    ring
  have he :
      (tilt + u x / (V * R (P x))) * ur +
        dB * transport - dB / 2 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ +
        dB * (curvature + fderiv ℝ Rin (P x) (1, 0) / (V * R (P x))) * u x =
      dB / ε ^ 2 * residual Gin Rin - dB / ε ^ 2 * residual G R :=
    inward_round_graph_layer_equation hG hGin hR hRin hGR hGinRin J L x D₀ Y₁ Y₂ Yᵣ
      hB hBr hε hdB hU hV
  rw [hA, hc, he]
  field_simp [hε, hdB]
  ring

/-- The finite Taylor tail has a mixed-jet bound directly in terms of the
reconstructed coefficient jets. In particular at fixed truncation order
polynomial logarithmic growth of those coefficients remains polynomial
logarithmic growth after evaluation. -/
theorem norm_iteratedFDerivWithin_seed_polynomial_eval_le
    {A : Type*} [CommRing A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (φ : E → A →+* ℂ)
    (Q : Polynomial A) (n : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hf : ∀ j ∈ Q.support, ContDiffOn ℝ ∞ (fun y ↦ φ y (Q.coeff j)) s) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ layerPolynomialEval (φ y) ε Q) s x‖ ≤
      ∑ j ∈ Q.support, ‖iteratedFDerivWithin ℝ n (fun y ↦ φ y (Q.coeff j)) s x‖ := by
  classical
  let f (j : ℕ) (y : E) := (ε : ℂ) ^ j * φ y (Q.coeff j)
  have he (y : E) : layerPolynomialEval (φ y) ε Q = ∑ j ∈ Q.support, f j y := by
    conv_lhs => rw [Q.as_sum_support]
    simp only [map_sum, layerPolynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [funext he]
  rw [iteratedFDerivWithin_fun_sum_apply hs hx (fun j hj ↦
    ((contDiffOn_const.mul (hf j hj)) x hx).of_le (by simp))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  change ‖iteratedFDerivWithin ℝ n (fun y ↦ (ε : ℂ) ^ j * φ y (Q.coeff j)) s x‖ ≤ _
  rw [seed_norm_jet_mul_const_le _ hs hx (hf j hj), norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε.1 hε.2)

end

end NLW
