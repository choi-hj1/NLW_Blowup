module

public import NLW.Angular.InwardRoundCombined
public import NLW.Angular.InwardGraphJetBudget

import all NLW.Angular.InwardSpherePatch
import NLW.Radial.ScaleLimit
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Exact radial potential and taper errors on the inward half-slab -/

public section

open Set Filter
open scoped ContDiff Topology Pointwise

namespace NLW

noncomputable section

/-- A sum through twice the radial Taylor degree contains exactly the even radial
coefficients from the normalized potential. -/
theorem inwardRadialTaylorPotential_eq_even_history_truncation {a : ℝ}
    {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ ε : ℝ) (j : ℕ) (z : profileDomain a) :
    inwardRadialTaylorPotential c ℓ ε j z.val.1 = Real.log z.val.1 / 2 +
      ∑ i ∈ Finset.range (2 * j), ε ^ (i + 2) * radialProfilePotentialCoeff c ℓ i z.val.1 := by
  rw [inwardRadialTaylorPotential_eq_history_sum, hc, one_mul]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * j), ih]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega]
    have hodd : radialProfilePotentialCoeff c ℓ (2 * j + 1) z.val.1 = 0 :=
      ite_eq_right (show (2 * j + 1) % 2 ≠ 0 by omega)
    simp only [SlowProfile.radialPotentialCoeff_apply, latticeDelta, ite_true, mul_one,
      Complex.ofReal_re, hodd, mul_zero, add_zero]

/-- The untapered spherical history is the phase evaluation of the correction
with the normalized radial Taylor background of matching degree. -/
theorem InwardSequenceStage.inwardRoundPatchedPotential_eq_radialTaylor
    {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ ε : ℝ) (r j : ℕ)
    (q : ℝ × ℝ × Space) (hq : a ≤ q.2.1) :
    S.inwardRoundPatchedPotential P A c ℓ ε r (2 * j) q =
      inwardRadialTaylorPotential c ℓ ε j q.2.1 +
      S.sphereCorrection P A r ε
        (inwardPhysicalPhaseMap (1 / (A.P : ℝ), Real.sqrt 2 / (A.P : ℝ)) ε q) := by
  rw [inwardPhysicalPhaseMap_apply, inwardRoundPatchedPotential,
    inwardRadialTaylorPotential_eq_even_history_truncation hc ℓ ε j
      (⟨(q.2.1, 0), hq, mem_univ _⟩ : profileDomain a)]
  simp only [div_eq_mul_inv, smul_smul, mul_comm q.1]

/-- The reciprocal budget on the cut slab follows from a lower velocity
bound of the form `c / κ`. -/
theorem abs_inv_le_inward_core_of_radial_comparable {c ε κ R : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 0 < κ)
    (hcut : κ ≤ 2 * radialCut ε) (hR : c / κ ≤ R) :
    |R⁻¹| ≤ (2 / c) * ε⁻¹ := by
  have hp : 0 < c / κ := div_pos hc hκ
  have hRpos := hp.trans_le hR
  rw [abs_of_pos (inv_pos.mpr hRpos)]
  calc
    R⁻¹ ≤ (c / κ)⁻¹ := (inv_le_inv₀ hRpos hp).2 hR
    _ = κ / c := inv_div c κ
    _ ≤ (2 * radialCut ε) / c := div_le_div_of_nonneg_right hcut hc.le
    _ ≤ (2 / c) * ε⁻¹ := by
      have hK : radialCut ε ≤ ε⁻¹ := by
        rw [radialCut, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
      rw [show (2 * radialCut ε) / c = (2 / c) * radialCut ε by ring]
      exact mul_le_mul_of_nonneg_left hK (by positivity)

/-- Reciprocal and composition losses of any fixed polynomial order are
absorbed by reciprocal rounding of the radial scaling parameter. -/
theorem eventually_rounded_radial_scale_mul_inv_pow_le_rpow
    {ℓ : ℝ} (hℓ : 0 < ℓ) (loss : ℕ) (accuracy : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |α| * ε⁻¹ ^ loss ≤ ε ^ accuracy := by
  obtain ⟨k, hk⟩ := exists_nat_ge accuracy
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_rounded_radial_scale_le_pow hℓ (k + loss), hsmall,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε he hε₁ hε
  intro α hα hround
  have hp : 0 < ε := hε
  rw [abs_of_pos hα]
  calc
    _ ≤ ε ^ (k + loss) * ε⁻¹ ^ loss :=
      mul_le_mul_of_nonneg_right (he α hα hround) (pow_nonneg (inv_nonneg.mpr hp.le) _)
    _ = ε ^ k := by rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hp hε₁ hk

/-- The within jet of the exact tapered graph differs from its untapered Taylor
reference by the radial replacement error and the taper error after phase evaluation. -/
theorem norm_iteratedFDerivWithin_inwardPhysicalTaperedGraph_sub_taylor_le
    (N : ℕ) (loss accuracy : ℝ) :
    ∃ h : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {a ε W : ℝ} {U : InwardSpherePoint → ℝ} {Gb Gt : ℝ → ℝ},
      0 < ε → ε ≤ 1 → 0 ≤ W →
      ContDiffOn ℝ ∞ Gb (Ioi 0) → ContDiffOn ℝ ∞ Gt (Ioi 0) → 0 < a →
      ContDiffOn ℝ ∞ U (inwardSphereDomain a) →
      ∀ (Ω : ℝ × ℝ) (q : ℝ × ℝ × Space), a ≤ q.2.1 →
      (radialCut ε / 4 ≤ q.2.1 → ∀ i ≤ N + 1,
        ‖iteratedFDerivWithin ℝ i U (inwardSphereDomain a) (inwardPhysicalPhaseMap Ω ε q)‖ ≤
          W * ε ^ (-loss) / (1 + q.2.1 / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
      ∀ n ≤ N,
        let s : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
        let F := inwardPhysicalTaperedGraph (radialCut ε) ε Ω Gb U
        let T := fun p : ℝ × ℝ × Space ↦ Gt p.2.1 + U (inwardPhysicalPhaseMap Ω ε p)
        ‖iteratedFDerivWithin ℝ n F s q - iteratedFDerivWithin ℝ n T s q‖ ≤
          |iteratedDeriv n (fun κ ↦ Gb κ - Gt κ) q.2.1| +
            C * W * ε ^ accuracy * (((1 + ‖Ω‖) * ε⁻¹) ^ n) := by
  obtain ⟨h, C, hC, hb⟩ :=
    exists_bound_inwardTaperedGraph_mixed_errors (E := Space × (ℝ × ℝ)) N loss accuracy
  refine ⟨h, C, hC, ?_⟩
  intro a ε W U Gb Gt hε hε₁ hW hGb hGt ha hU Ω q hq hdec n hn s F T
  let m := inwardPhysicalPhaseMap Ω ε
  let H := inwardTaperedGraph (radialCut ε) Gb U
  let H₀ : InwardSpherePoint → ℝ := fun p ↦ Gb p.1 + U p
  have hm (p : ℝ × ℝ × Space) : m p = (p.2.1, p.2.2, (p.1 / ε) • Ω) :=
    inwardPhysicalPhaseMap_apply Ω ε p
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hqs : q ∈ s := ⟨mem_univ _, hq, mem_univ _⟩
  have hGb' : ContDiffOn ℝ ∞ Gb (Ici a) := hGb.mono (fun _ ht ↦ ha.trans_le ht)
  have hH : ContDiffOn ℝ ∞ H (inwardSphereDomain a) := contDiffOn_inwardTaperedGraph hGb' hU
  have hH₀ : ContDiffOn ℝ ∞ H₀ (inwardSphereDomain a) :=
    (hGb'.comp contDiff_fst.contDiffOn
      (show MapsTo Prod.fst (inwardSphereDomain a) (Ici a) from fun _ hp ↦ hp.1)).add hU
  have hm' : MapsTo m s (inwardSphereDomain a) := by
    intro p hp
    rw [hm]
    exact ⟨hp.2.1, mem_univ _⟩
  have hphase := norm_iteratedFDerivWithin_inwardPhysicalPhaseMap_le hε hε₁ Ω
    (hH.sub hH₀) hq n
  have htaper := (hb hε hε₁ hW hGb' hU (m q) (by rw [hm]; exact hq)
    (by rw [show (m q).1 = q.2.1 by rw [hm]]; exact hdec) n hn).1
  have hphase' : ‖iteratedFDerivWithin ℝ n F s q -
      iteratedFDerivWithin ℝ n (H₀ ∘ m) s q‖ ≤
        C * W * ε ^ accuracy * (((1 + ‖Ω‖) * ε⁻¹) ^ n) := by
    have hF : F = H ∘ m := funext fun p ↦ by
      change _ = H (m p)
      rw [hm]
      rfl
    rw [hF, ← iteratedFDerivWithin_sub_apply
      (((hH.comp m.contDiff.contDiffOn hm') q hqs).of_le (by simp))
      (((hH₀.comp m.contDiff.contDiffOn hm') q hqs).of_le (by simp)) hs hqs]
    exact hphase.trans (mul_le_mul_of_nonneg_right htaper (by positivity))
  have hrad := norm_iteratedFDerivWithin_sub_radial_graph_le n hs hqs (ha.trans_le hq)
    (hGb.of_le (by simp)) (hGt.of_le (by simp))
    (((hU.comp m.contDiff.contDiffOn hm') q hqs).of_le (by simp))
  calc
    _ = ‖(iteratedFDerivWithin ℝ n (H₀ ∘ m) s q - iteratedFDerivWithin ℝ n T s q) +
        (iteratedFDerivWithin ℝ n F s q - iteratedFDerivWithin ℝ n (H₀ ∘ m) s q)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hrad hphase')

/-- The normalized exact radial replacement and radial taper give arbitrary
accuracy in physical potential jets. The taper estimate reserves one power
of epsilon per phase derivative. The result uses the actual starting radius. -/
theorem eventually_inwardPhysicalTaperedGraph_sub_taylor_le
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N minimumDegree : ℕ) (loss accuracy : ℝ) (Ω : ℝ × ℝ) :
    ∃ j ≥ minimumDegree, ∃ h : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
      (∀ t : ℝ, 0 < t →
        DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
        ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
      (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
      ∀ {a W : ℝ} {U : InwardSpherePoint → ℝ}, 1 / 2 ≤ a → 0 ≤ W →
      ContDiffOn ℝ ∞ U (inwardSphereDomain a) →
      ∀ q : ℝ × ℝ × Space, q.2.1 ∈ Icc a (2 * radialCut ε) →
      (radialCut ε / 4 ≤ q.2.1 → ∀ i ≤ N + 1,
        ‖iteratedFDerivWithin ℝ i U (inwardSphereDomain a) (inwardPhysicalPhaseMap Ω ε q)‖ ≤
          W * ε ^ (-loss) / (1 + q.2.1 / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
      ∀ n ≤ N,
        let s : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
        let F := inwardPhysicalTaperedGraph (radialCut ε) ε Ω (inwardRadialPotential α L v) U
        let T := fun p : ℝ × ℝ × Space ↦
          inwardRadialTaylorPotential c ℓ ε j p.2.1 + U (inwardPhysicalPhaseMap Ω ε p)
        ‖iteratedFDerivWithin ℝ n F s q - iteratedFDerivWithin ℝ n T s q‖ ≤
          C * (1 + W) * ε ^ accuracy := by
  obtain ⟨k, hk⟩ := exists_nat_ge accuracy
  let j := max k minimumDegree
  have hj : accuracy ≤ (j : ℝ) := hk.trans (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨B, hB, hr⟩ := eventually_inwardRadialReplacement_le hc hrec hℓ
    (b := 1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioc 0 1) N j hj
  obtain ⟨h, D, hD, hd⟩ :=
    norm_iteratedFDerivWithin_inwardPhysicalTaperedGraph_sub_taylor_le N loss (accuracy + N)
  let M := (1 + ‖Ω‖) ^ N
  refine ⟨j, le_max_right _ _, h, B + D * M, by positivity, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hr, hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with ε hr hε₁ hε
  intro L α hα hαhalf hround v hv hvEq hvCmp a W U ha hW hU q hq hdec n hn s F T
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  have hrad := (hr α hα hαhalf hround hlog v hv hvEq hvCmp q.2.1
    ⟨ha.trans hq.1, hq.2⟩ n hn).1
  have ht : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ ε j) (Ioi 0) :=
    fun _ ht ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε j ht).contDiffWithinAt
  have hbound := hd hε hε₁ hW (contDiffOn_inwardRadialPotential hα hL hv) ht
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ha) hU Ω q hq.1 hdec n hn
  have hpow : ε ^ (accuracy + (N : ℝ)) * (((1 + ‖Ω‖) * ε⁻¹) ^ n) ≤
      M * ε ^ accuracy := by
    rw [mul_pow, inv_pow, ← Real.rpow_natCast (x := ε) (n := n), ← Real.rpow_neg hε.le]
    rw [mul_left_comm, ← Real.rpow_add hε]
    refine mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hn)
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ ?_) (Real.rpow_nonneg hε.le _) (by positivity)
    have hcast : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
    linarith only [hcast]
  refine hbound.trans ?_
  calc
    _ ≤ B * ε ^ accuracy + D * W * (M * ε ^ accuracy) := by
      rw [mul_assoc (D * W)]
      exact add_le_add hrad (mul_le_mul_of_nonneg_left hpow (mul_nonneg hD hW))
    _ = (B + D * W * M) * ε ^ accuracy := by ring
    _ ≤ (B + D * M) * (1 + W) * ε ^ accuracy := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
      calc
        _ ≤ (B + D * M) + (B + D * M) * W := by
          rw [add_mul]
          calc
            _ = B + D * M * W := by ring
            _ ≤ (B + D * M) + (B * W + D * M * W) :=
              add_le_add (le_add_of_nonneg_right (by positivity))
                (le_add_of_nonneg_left (by positivity))
        _ = _ := by ring

/-- One and two extra potential jets give precisely the within first and
second differential errors, including at the varying starting slice. -/
theorem norm_iteratedFDerivWithin_inward_differential_sub
    {a : ℝ} {F T : ℝ × ℝ × Space → ℝ} {q : ℝ × ℝ × Space} (hq : a ≤ q.2.1)
    (n : ℕ) :
    let s : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
    ContDiffOn ℝ ∞ F s → ContDiffOn ℝ ∞ T s →
      ‖iteratedFDerivWithin ℝ n (fderivWithin ℝ F s - fderivWithin ℝ T s) s q‖ =
        ‖iteratedFDerivWithin ℝ (n + 1) F s q -
          iteratedFDerivWithin ℝ (n + 1) T s q‖ ∧
      ‖iteratedFDerivWithin ℝ n
        (fderivWithin ℝ (fderivWithin ℝ F s) s - fderivWithin ℝ (fderivWithin ℝ T s) s) s q‖ =
        ‖iteratedFDerivWithin ℝ (n + 2) F s q -
          iteratedFDerivWithin ℝ (n + 2) T s q‖ := by
  intro s hF hT
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hx : q ∈ s := ⟨mem_univ _, hq, mem_univ _⟩
  have hfirst {f g : ℝ × ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f s)
      (hg : ContDiffOn ℝ ∞ g s) :
      EqOn (fderivWithin ℝ (f - g) s) (fderivWithin ℝ f s - fderivWithin ℝ g s) s :=
    fun p hp ↦ fderivWithin_sub (hs p hp) (hf.differentiableOn (by simp) p hp)
      (hg.differentiableOn (by simp) p hp)
  have he := hfirst hF hT
  have hsecond : EqOn (fderivWithin ℝ (fderivWithin ℝ (F - T) s) s)
      (fderivWithin ℝ (fderivWithin ℝ F s) s - fderivWithin ℝ (fderivWithin ℝ T s) s) s := by
    intro p hp
    rw [fderivWithin_congr he (he hp)]
    exact fderivWithin_sub (hs p hp)
      ((hF.fderivWithin hs (m := ∞) (by simp)).differentiableOn (by simp) p hp)
      ((hT.fderivWithin hs (m := ∞) (by simp)).differentiableOn (by simp) p hp)
  constructor
  · rw [← iteratedFDerivWithin_congr he hx, norm_iteratedFDerivWithin_fderivWithin hs hx,
      iteratedFDerivWithin_sub_apply ((hF q hx).of_le (by simp)) ((hT q hx).of_le (by simp)) hs hx]
  · rw [← iteratedFDerivWithin_congr hsecond hx, norm_iteratedFDerivWithin_fderivWithin hs hx,
      norm_iteratedFDerivWithin_fderivWithin hs hx,
      iteratedFDerivWithin_sub_apply ((hF q hx).of_le (by simp)) ((hT q hx).of_le (by simp)) hs hx]

/-- The chart of a slow background depends on its values on the closed slab. -/
theorem InwardSmoothBackground.chart_eq_of_eqOn {a J B C : ℝ}
    {F G : InwardSmoothBackground a} (h : EqOn F.value G.value (Ici a ×ˢ univ))
    (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) :
    F.chart p hB hBC hCJ = G.chart p hB hBC hCJ := by
  apply SlowProfile.ext
  intro z k
  rw [InwardSmoothBackground.chart, InwardSmoothBackground.chart,
    inwardBackgroundProfile_apply, inwardBackgroundProfile_apply,
    h (show (z.val.1, J⁻¹ • frameChart p J z.val.2) ∈ Ici a ×ˢ univ
      from ⟨z.property.1, mem_univ _⟩)]

/-- A completed history permits changing the newest slow representative below
the start. The equation, chart coefficients and all history budgets persist. -/
theorem InwardSequenceStage.History.update_last_slow_of_eqOn
    {ι : Type*} [Fintype ι] {a aStar : ℝ} {J D d D₁ : ι → ℝ}
    {N Λ M : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    {P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u)}
    {p : ∀ u k, InitialProfile a (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    {T : InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN hΛ p c ℓ M S)
    (hf : T.fast = (S M).fast)
    (hs : ∀ u m, m ≠ M → T.slow u m = (S M).slow u m)
    (he : ∀ u, EqOn (T.slow u M).value ((S M).slow u M).value (Ici a ×ˢ univ)) :
    History P D₁ hN hΛ p c ℓ M (Function.update S M T) := by
  have hval (u : ι) (m : ℕ) :
      EqOn (T.slow u m).value ((S M).slow u m).value (Ici a ×ˢ univ) := by
    by_cases hm : m = M
    · subst m
      exact he u
    · rw [hs u m hm]
      exact fun _ _ ↦ rfl
  have hchart (u : ι) (k : Fin (P u).count) (m : ℕ) :
      (T.slow u m).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside =
        ((S M).slow u m).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside :=
    InwardSmoothBackground.chart_eq_of_eqOn (hval u m) _ _ _ _
  constructor
  · intro r hr
    by_cases hrM : r = M
    · subst r
      rw [Function.update_self]
      have hb := hist.bounds M le_rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf]
        exact hb.leading
      · rw [hf]
        exact hb.nonresonant
      · rw [hf]
        exact hb.fast_jets
      · intro n b
        obtain ⟨C, hC, hb⟩ := hb.slow_jets n b
        refine ⟨C, hC, fun u m hm l w hl t ht y ↦ ?_⟩
        have hslice (x : Space) := iteratedDerivWithin_congr
          (fun (s : ℝ) (hs' : s ∈ Ici a) ↦ hval u m (show (s, x) ∈ Ici a ×ˢ univ
            from ⟨hs', mem_univ _⟩)) ht (n := l)
        simp_rw [hslice]
        exact hb u m hm l w hl t ht y
    · rw [Function.update_of_ne hrM]
      exact hist.bounds r hr
  · intro r hr
    rw [Function.update_of_ne hr.ne]
    have hstep := hist.step r hr
    by_cases hrM : r + 1 = M
    · rw [hrM, Function.update_self]
      rw [hrM] at hstep
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hf]
        exact hstep.fast_eq
      · intro u m hm
        rw [hs u m (by omega)]
        exact hstep.slow_eq u m hm
      · intro u t ht y
        have h := hstep.heat u t ht y
        have hslice : (fun x : UnitSphere ↦ (T.slow u (r + 3 - 2)).value (t, x)) =
            fun x : UnitSphere ↦ ((S M).slow u (r + 3 - 2)).value (t, x) :=
          funext fun x ↦ hval u (r + 3 - 2) ⟨ht, mem_univ (x : Space)⟩
        refine ⟨(congrFun hslice y).trans h.1, ?_⟩
        rw [hslice]
        exact h.2.congr_of_mem (fun s hs' ↦ hval u (r + 3 - 2) ⟨hs', mem_univ _⟩) ht
      · simp only [hchart]
        exact hstep.chart_jets
      · simpa only [hchart, hf] using hstep.fast_update
    · rw [Function.update_of_ne hrM]
      exact hstep

/-- A unit jump of the completed spherical correction below the start can
be realized by changing only the newest slow coefficient of the history. -/
theorem InwardSequenceStage.History.exists_sphereCorrection_jump_below_start
    {a aStar J D d D₁ ε : ℝ} {N Λ M : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {c : ℕ → ℝ} {ℓ : ℝ} {P : InwardPacketData N Λ aStar J D d}
    {p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
    {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}
    (hist : History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN hΛ (fun _ ↦ p) c ℓ M S)
    (hε : ε ≠ 0) :
    ∃ T : InwardSequenceStage a (fun _ : Unit ↦ P.count),
      History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN hΛ (fun _ ↦ p) c ℓ M (Function.update S M T) ∧
      ∀ z : InwardSpherePoint,
        T.sphereCorrection P (incidentLabels hN hΛ) M ε z =
          (S M).sphereCorrection P (incidentLabels hN hΛ) M ε z +
            if a ≤ z.1 then 0 else 1 := by
  let b : ℝ × Space → ℝ := fun z ↦ if a ≤ z.1 then 0 else (ε ^ (M + 2))⁻¹
  let H : InwardSmoothBackground a :=
    ⟨fun z ↦ ((S M).slow () M).value z + b z,
      ((S M).slow () M).smooth.congr (fun z hz ↦ by
        have hz' : a ≤ z.1 := hz.1
        simp only [b, ite_eq_left hz', add_zero])⟩
  let T : InwardSequenceStage a (fun _ : Unit ↦ P.count) :=
    { S M with slow := fun u m ↦ if m = M then H else (S M).slow u m }
  have hslow (u : Unit) (m : ℕ) (hm : m ≠ M) : T.slow u m = (S M).slow u m :=
    ite_eq_right hm
  have he (u : Unit) :
      EqOn (T.slow u M).value ((S M).slow u M).value (Ici a ×ˢ univ) := by
    cases u
    intro z hz
    have hz' : a ≤ z.1 := hz.1
    simp only [T, H, b, ite_true, ite_eq_left hz', add_zero]
  refine ⟨T, hist.update_last_slow_of_eqOn rfl hslow he, ?_⟩
  intro z
  have hfast (k : Fin P.count) :
      T.sphereTaperedFast P (incidentLabels hN hΛ) M ε k z =
        (S M).sphereTaperedFast P (incidentLabels hN hΛ) M ε k z := by
    unfold sphereTaperedFast sphereChartFast
    rfl
  have hb : ε ^ (M + 2) * b (z.1, z.2.1) = if a ≤ z.1 then 0 else 1 := by
    by_cases hz : a ≤ z.1
    · simp only [b, ite_eq_left hz, mul_zero]
    · simp only [b, ite_eq_right hz, mul_inv_cancel₀ (pow_ne_zero _ hε)]
  have hsum :
      (∑ i ∈ Finset.range M, ε ^ (i + 2) * (T.slow () i).value (z.1, z.2.1)) =
        ∑ i ∈ Finset.range M, ε ^ (i + 2) * ((S M).slow () i).value (z.1, z.2.1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hslow () i (Nat.ne_of_lt (Finset.mem_range.mp hi))]
  have htop : (T.slow () M).value (z.1, z.2.1) =
      ((S M).slow () M).value (z.1, z.2.1) + b (z.1, z.2.1) := by
    simp only [T, H, ite_true]
  simp only [sphereCorrection, hfast, sphereSlow, Finset.sum_range_succ, hsum, htop, mul_add, ← hb]
  ring
/-- The ambient radial velocity at the starting slice is sensitive to values
below the slab. Adding a jump there preserves every within potential jet but
forces the ambient radial velocity to vanish at the start. -/
theorem inwardPhysicalTaperedGraph_endpoint_jump {a K ε t : ℝ} {x : Space}
    {Ω : ℝ × ℝ} {Gb : ℝ → ℝ} {U : InwardSpherePoint → ℝ}
    (hK : 0 < K) (ha : a ≤ K / 4)
    (hcont : ContinuousAt (inwardPhysicalTaperedGraph K ε Ω Gb U) (t, a, x)) :
    let V : InwardSpherePoint → ℝ := fun z ↦ if a ≤ z.1 then U z else U z + 1
    let F := inwardPhysicalTaperedGraph K ε Ω Gb U
    let G := inwardPhysicalTaperedGraph K ε Ω Gb V
    EqOn G F (univ ×ˢ (Ici a ×ˢ univ)) ∧
      phaseGraphRadial G (t, a, x) = 0 := by
  intro V F G
  have he : EqOn G F (univ ×ˢ (Ici a ×ˢ univ)) := by
    intro z hz
    have hr : a ≤ z.2.1 := hz.2.1
    simp only [G, F, inwardPhysicalTaperedGraph, inwardTaperedGraph, V, ite_eq_left hr]
  refine ⟨he, ?_⟩
  have hG : ¬ ContinuousAt G (t, a, x) := by
    intro hc
    let q : ℝ → ℝ × ℝ × Space := fun u ↦ (t, u, x)
    have hq : Continuous q := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hleft : ∀ᶠ u in 𝓝[<] a, G (q u) = F (q u) + 1 := by
      filter_upwards [self_mem_nhdsWithin (a := a) (s := Iio a)] with u hu
      have hu' : u < a := hu
      have hχ : inwardRadialCutoff (u / K) = 1 :=
        inwardRadialCutoff_eq_one ((div_le_iff₀ hK).2 (by linarith only [hu', ha]))
      simp only [G, F, q, inwardPhysicalTaperedGraph, inwardTaperedGraph, V,
        ite_eq_right (not_le.mpr hu'), hχ, one_mul, add_assoc]
    change ContinuousAt G (q a) at hc
    change ContinuousAt F (q a) at hcont
    have h₁ : Tendsto (fun u ↦ G (q u)) (𝓝[<] a) (𝓝 (G (t, a, x))) :=
      (hc.comp (f := q) (x := a) hq.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun u ↦ F (q u) + 1) (𝓝[<] a) (𝓝 (F (t, a, x) + 1)) :=
      ((hcont.comp (f := q) (x := a) hq.continuousAt).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have h := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ hleft
    rw [he (show (t, a, x) ∈ univ ×ˢ (Ici a ×ˢ univ)
      from ⟨mem_univ _, le_rfl, mem_univ _⟩)] at h
    linarith only [h]
  rw [phaseGraphRadial, fderiv_zero_of_not_differentiableAt (fun hd ↦ hG hd.continuousAt)]
  simp

/-- A completed history can be changed below the start to give zero ambient
radial velocity at the selected point while preserving the graph on the
whole closed slab. -/
theorem InwardSequenceStage.History.exists_taperedGraph_eqOn_zero_endpoint_radial
    {a aStar J D d D₁ ε K t : ℝ} {x : Space} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    {P : InwardPacketData N Λ aStar J D d}
    {p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
    {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}
    (hist : History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN hΛ (fun _ ↦ p) c ℓ M S)
    (hε : ε ≠ 0) (hK : 0 < K) (ha : a ≤ K / 4) (Gb : ℝ → ℝ) (Ω : ℝ × ℝ) :
    ∃ T : InwardSequenceStage a (fun _ : Unit ↦ P.count),
      History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN hΛ (fun _ ↦ p) c ℓ M (Function.update S M T) ∧
      let F := inwardPhysicalTaperedGraph K ε Ω Gb
        ((S M).sphereCorrection P (incidentLabels hN hΛ) M ε)
      let G := inwardPhysicalTaperedGraph K ε Ω Gb (T.sphereCorrection P (incidentLabels hN hΛ) M ε)
      EqOn G F (univ ×ˢ (Ici a ×ˢ univ)) ∧ phaseGraphRadial G (t, a, x) = 0 := by
  let U := (S M).sphereCorrection P (incidentLabels hN hΛ) M ε
  let F := inwardPhysicalTaperedGraph K ε Ω Gb U
  by_cases hF : ContinuousAt F (t, a, x)
  · obtain ⟨T, hT, he⟩ := hist.exists_sphereCorrection_jump_below_start hε
    refine ⟨T, hT, ?_⟩
    have hs : T.sphereCorrection P (incidentLabels hN hΛ) M ε =
        fun z ↦ if a ≤ z.1 then U z else U z + 1 := by
      funext z
      rw [he]
      by_cases hz : a ≤ z.1
      · simp only [U, ite_eq_left hz, add_zero]
      · simp only [U, ite_eq_right hz]
    rw [hs]
    exact inwardPhysicalTaperedGraph_endpoint_jump hK ha hF
  · refine ⟨S M, by rw [Function.update_eq_self]; exact hist, fun _ _ ↦ rfl, ?_⟩
    change phaseGraphRadial F (t, a, x) = 0
    rw [phaseGraphRadial, fderiv_zero_of_not_differentiableAt (fun hd ↦ hF hd.continuousAt)]
    simp

/-- A correction supported below the starting slice can change the value of
the ordinary scaled operator there, even on a graph with a purely radial
restriction to the half-slab. The formula applies to a smooth radial
background with nonzero initial slope. -/
theorem scaledAcousticGraphRhs_inwardPhysicalTaperedGraph_radial_jump
    {a K ε α L t : ℝ} {Ω : ℝ × ℝ} {Gb : ℝ → ℝ} (y : UnitSphere)
    (hK : 0 < K) (ha : a ≤ K / 4) (hGb : ContDiffAt ℝ 2 Gb a) (hder : deriv Gb a ≠ 0) :
    let G := inwardPhysicalTaperedGraph K ε Ω Gb
      (fun z ↦ if a ≤ z.1 then 0 else 1)
    scaledAcousticGraphRhs α L 0 G t a y = 2 * L / (1 - α * L * a) := by
  intro G
  let F : ℝ × ℝ × Space → ℝ := fun z ↦ Gb z.2.1
  let R := phaseGraphRadial G
  let p : ℝ × ℝ × Space := (t, a, (y : Space))
  have hF : inwardPhysicalTaperedGraph K ε Ω Gb (fun _ ↦ 0) = F := by
    funext z
    simp only [inwardPhysicalTaperedGraph, inwardTaperedGraph, mul_zero, add_zero, F]
  have hR (s : ℝ) (x : Space) : R (s, a, x) = 0 := by
    have hf : ContinuousAt (inwardPhysicalTaperedGraph K ε Ω Gb (fun _ ↦ 0)) (s, a, x) := by
      rw [hF]
      exact hGb.continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
    simpa only [R, G, zero_add] using (inwardPhysicalTaperedGraph_endpoint_jump hK ha hf).2
  have hge {z : ℝ × ℝ × Space} (hz : a ≤ z.2.1) : G z = F z := by
    simp only [G, F, inwardPhysicalTaperedGraph, inwardTaperedGraph, ite_eq_left hz,
      mul_zero, add_zero]
  have hRder : fderiv ℝ R p = 0 := by
    apply fderiv_zero_of_not_differentiableAt
    intro h
    let q : ℝ → ℝ × ℝ × Space := fun k ↦ (t, k, (y : Space))
    have hq : Continuous q := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hr₁ : Tendsto (fun k ↦ R (q k)) (𝓝[>] a) (𝓝 (R p)) :=
      (h.continuousAt.comp (f := q) (x := a) hq.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hD : ContinuousAt (deriv Gb) a := (hGb.derivWithin (m := 1) (by norm_num)).continuousAt
    have hr₂ : Tendsto (fun k ↦ 2 * deriv Gb k) (𝓝[>] a) (𝓝 (2 * deriv Gb a)) :=
      (continuousAt_const.mul hD).tendsto.mono_left nhdsWithin_le_nhds
    have hr : (fun k ↦ R (q k)) =ᶠ[𝓝[>] a] fun k ↦ 2 * deriv Gb k := by
      filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a),
        (hGb.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).filter_mono
          (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)] with k hk hdk
      have hk' : a < k := hk
      have hnear : G =ᶠ[𝓝 (q k)] F := by
        filter_upwards [(continuous_fst.comp continuous_snd).continuousAt
          (x := q k) (Ioi_mem_nhds hk')] with z hz
        exact hge (le_of_lt hz)
      change phaseGraphRadial G (q k) = _
      rw [phaseGraphRadial, hnear.fderiv_eq]
      have hline : F = fun z ↦ Gb z.2.1 + (0 : ℝ) := funext fun z ↦ (add_zero _).symm
      rw [← phaseGraphRadial, hline]
      simpa only [phaseGraphRadial, fderiv_fun_const, zero_apply, mul_zero, add_zero]
        using phaseGraphRadial_add_kappa (p := q k) (U := fun _ ↦ (0 : ℝ))
          (differentiableAt_const _) (hdk.differentiableAt (by norm_num)).hasDerivAt
    have he := tendsto_nhds_unique_of_eventuallyEq hr₁ hr₂ hr
    rw [show R p = 0 from hR t y] at he
    exact hder (by linarith only [he])
  have hslice (s : ℝ) : (fun x : Space ↦ G (s, a, x)) = fun _ ↦ Gb a :=
    funext fun _ ↦ hge le_rfl
  have hgrad (s : ℝ) :
      phaseGraphAngularGradient (nullSphereRadius (α * L)) G s a y = 0 := by
    simp only [phaseGraphAngularGradient, hslice, sphericalGradientAtRadius,
      sphericalGradientAt, gradient_fun_const, inner_zero_right, zero_smul, sub_zero, smul_zero]
  let H := phaseGraphMetricLift α L G
  let w := phaseGraphSlope α G
  have hH (s : ℝ) : H (s, a, (y : Space)) = 0 := by
    change phaseGraphMetricLift α L G (s, a, (y : Space)) = 0
    rw [phaseGraphMetricLift_coe, phaseGraphMetricNumerator]
    change 2 * R (s, a, (y : Space)) - α * a * R (s, a, (y : Space)) ^ 2 -
      α * nullAngularCoefficient (α * L) a *
        ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G s a y‖ ^ 2 = 0
    rw [hR, hgrad, norm_zero]
    ring
  have htime : fderiv ℝ (fun z ↦ H z / w z) p (1, 0, 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ (fun z ↦ H z / w z) p
    · have hline : HasDerivAt (fun s : ℝ ↦ (s, a, (y : Space))) (1, 0, 0) t :=
        (hasDerivAt_id' t).prodMk
          ((hasDerivAt_const t a).prodMk (hasDerivAt_const t (y : Space)))
      have hv := hd.hasFDerivAt.comp_hasDerivAt t hline
      have heq : (fun z ↦ H z / w z) ∘ (fun s : ℝ ↦ (s, a, (y : Space))) = fun _ ↦ 0 :=
        funext fun s ↦ by rw [Function.comp_apply, hH s, zero_div]
      rw [heq] at hv
      exact hv.unique (hasDerivAt_const t (0 : ℝ))
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  have hLap : sphericalLaplaceAtRadius (nullSphereRadius (α * L))
      (fun x ↦ G (t, a, x)) y = 0 := by
    simp only [hslice, sphericalLaplaceAtRadius, sphericalLaplaceAt,
      InnerProductSpace.laplacian_const, Pi.zero_apply, fderiv_fun_const,
      zero_apply, mul_zero, sub_zero]
  unfold scaledAcousticGraphRhs
  change a * fderiv ℝ R p (0, 1, 0) + _ * sphericalLaplaceAtRadius _ _ y +
    2 * L / (1 - α * L * a) + _ * R p - _ * (_ / H p) +
    (_ / _) * inner ℝ (phaseGraphAngularGradient _ G t a y) _ +
    _ * (fderiv ℝ (fun z ↦ H z / w z) p (1, 0, 0) + 0 * _) = _
  simp only [hRder, zero_apply, hLap, show R p = 0 from hR t y,
    show H p = 0 from hH t, hgrad, inner_zero_left, htime,
    mul_zero, zero_mul, add_zero, zero_add, div_zero, sub_zero]

end

end NLW
