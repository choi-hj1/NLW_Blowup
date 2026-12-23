module

public import NLW.Acoustic.OuterOverlapSides
public import NLW.Acoustic.OuterFinalRefs
import NLW.Acoustic.OuterSlowPotentialWords
import all NLW.Acoustic.OuterSlowPieces
import all NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow reference as a piece of the comparison

Lemma 4.7, and Section 6.3. At the points of simple graphs `κ = 1 - s + ε² c₀ + O(ε⁴)` a function
which is equal to a slow solution satisfies the bounds of the energy estimate for two approximate
solutions of the leading equation, with residual zero, and its words are at most a fixed power of
`ε⁻¹`, under the hypotheses of `exists_outerOverlap_slow`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The first derivatives of a height which is simple up to `ε ^ N` with one derivative. -/
private theorem height_letter {ε c₀ J t : ℝ} {N : ℕ} {height : Phys → ℝ} {θ : Angles} {y : UnitSphere}
    (hh : ContDiff ℝ ∞ height) (hf : OuterChartRefFlatHeight ε c₀ J 1 N height t θ y) (l : MixedLetter) :
    |dampingAmbientWord J height [l] (t, (θ, (y : Space))) + (dampingVelocity J l (t, (θ, (y : Space)))).1| ≤ ε ^ N := by
  have h₁ := hf [l] le_rfl
  have h₂ : HasFDerivAt (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀))
      (fderiv ℝ height (t, (θ, (y : Space))) - -(ContinuousLinearMap.fst ℝ ℝ (Angles × Space))) (t, (θ, (y : Space))) := by
    refine ((hh.differentiable (by simp) _).hasFDerivAt).sub ?_
    have h₃ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, (θ, (y : Space))) : Phys))).const_sub 1).add_const (ε ^ 2 * c₀)
    exact h₃
  change |fderiv ℝ (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) (t, (θ, (y : Space))) _| ≤ _ at h₁
  rw [h₂.fderiv] at h₁
  change |fderiv ℝ height (t, (θ, (y : Space))) _ - -(dampingVelocity J l (t, (θ, (y : Space)))).1| ≤ _ at h₁
  rwa [sub_neg_eq_add] at h₁

/-- The first two height derivatives of a function equal to a slow solution near a point. -/
private theorem slow_rates {ε c₀ ℓ Q a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}
    (h : OuterSlowSolution ε c₀ ℓ Q a b k D Ri Gi V P) {Gs : Phys → ℝ} (hG : ContDiff ℝ 2 Gs) {κ v : ℝ} {θ : Angles}
    {y : UnitSphere} (hy : y ∈ D) (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ κ' in 𝓝 κ, Gs (κ', (θ, (y : Space))) = P (roundSlowPacketTime ε c₀ κ', (y : Space)))
    (hv : HasDerivWithinAt (fun s ↦ V (s, (y : Space))) v (Icc a b) (roundSlowPacketTime ε c₀ κ)) (J : ℝ) :
    2 * dampingAmbientWord J Gs [none] (κ, (θ, (y : Space))) = V (roundSlowPacketTime ε c₀ κ, (y : Space)) ∧
      2 * dampingAmbientWord J Gs [none, none] (κ, (θ, (y : Space))) = -v := by
  have htime (κ : ℝ) : HasDerivAt (fun κ' ↦ roundSlowPacketTime ε c₀ κ') (-1) κ :=
    (hasDerivAt_id' κ).const_sub (1 + ε ^ 2 * c₀)
  have hline (κ : ℝ) : HasDerivAt (fun κ' : ℝ ↦ ((κ', (θ, (y : Space))) : Phys)) (1, 0) κ :=
    (hasDerivAt_id' κ).prodMk (hasDerivAt_const κ (θ, (y : Space)))
  have hfirst {κ : ℝ} (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
      (he : ∀ᶠ κ' in 𝓝 κ, Gs (κ', (θ, (y : Space))) = P (roundSlowPacketTime ε c₀ κ', (y : Space))) :
      dampingAmbientWord J Gs [none] (κ, (θ, (y : Space))) = 1 / 2 * V (roundSlowPacketTime ε c₀ κ, (y : Space)) := by
    have h₁ := ((hG.differentiable (by norm_num) (κ, (θ, (y : Space)))).hasFDerivAt).comp_hasDerivAt κ (hline κ)
    have h₂ := (h.potential_rate _ (Ioo_subset_Icc_self hκ) y hy).hasDerivAt (Icc_mem_nhds hκ.1 hκ.2)
    have h₃ := HasDerivAt.comp (h₂ := fun s ↦ P (s, (y : Space))) κ h₂ (htime κ)
    have h₄ := h₁.unique (h₃.congr_of_eventuallyEq he)
    change fderiv ℝ Gs (κ, (θ, (y : Space))) (1, 0) = _
    rw [h₄]
    ring
  have hc : ContinuousAt (fun κ' ↦ roundSlowPacketTime ε c₀ κ') κ := (htime κ).continuousAt
  refine ⟨by rw [hfirst hκ he]; ring, ?_⟩
  have hev : ∀ᶠ κ' in 𝓝 κ, dampingAmbientWord J Gs [none] (κ', (θ, (y : Space))) =
      1 / 2 * V (roundSlowPacketTime ε c₀ κ', (y : Space)) := by
    filter_upwards [hc.eventually (Ioo_mem_nhds hκ.1 hκ.2), he.eventually_nhds] with κ' h₁ h₂
    exact hfirst h₁ h₂
  have hsm : ContDiff ℝ 1 (dampingAmbientWord J Gs [none]) :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h₁ := ((hsm.differentiable one_ne_zero (κ, (θ, (y : Space)))).hasFDerivAt).comp_hasDerivAt κ (hline κ)
  have h₃ := (HasDerivAt.comp (h₂ := fun s ↦ V (s, (y : Space))) κ (hv.hasDerivAt (Icc_mem_nhds hκ.1 hκ.2))
    (htime κ)).const_mul (1 / 2)
  have h₄ := h₁.unique (h₃.congr_of_eventuallyEq hev)
  change 2 * fderiv ℝ (dampingAmbientWord J Gs [none]) (κ, (θ, (y : Space))) (1, 0) = -v
  rw [h₄]
  ring

/-- The bounds of the graphs which are simple up to `ε⁴`, with a function of velocity `V` at the slow time `σ`. -/
private theorem slow_graph {ε c₀ J t σ V : ℝ} {Ω : Angles} {height Gs : Phys → ℝ} {θ : Angles} {y : UnitSphere}
    (hε : 0 < ε) (hεΩ : ε * (4 + 8 * (|Ω.1| + |Ω.2|)) ≤ 1) (ht : ε ^ 2 ≤ t) (ht' : t ≤ 3 / 2) (hh : ContDiff ℝ ∞ height)
    (hf : OuterChartRefFlatHeight ε c₀ J 1 4 height t θ y) (hσ : σ = roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))))
    (hrate : outerExactModelRate (ε * J) height Gs (t, (θ, (y : Space))) = V)
    (hA : σ / 2 ≤ outgoingSlowA ε c₀ σ V) (hA' : outgoingSlowA ε c₀ σ V ≤ 2 * σ) :
    OuterOverlapGraph (ε * J) (ε⁻¹ • Ω) height Gs (t, (θ, (y : Space))) := by
  have hΩ : 0 ≤ |Ω.1| + |Ω.2| := by positivity
  have hε4 : ε ≤ 1 / 4 := by nlinarith only [hεΩ, mul_nonneg hε.le hΩ]
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have h4 : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
  have h2' : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε4, hε]
  have hletter (l : MixedLetter) := height_letter hh hf l
  -- The time of the graph.
  have hσt : |σ - t| ≤ ε ^ 4 := by
    have h₁ := hf [] (Nat.zero_le _)
    have h₂ : dampingAmbientWord J (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) [] (t, (θ, (y : Space))) = -(σ - t) := by
      change height (t, (θ, (y : Space))) - (1 - t + ε ^ 2 * c₀) = _
      rw [hσ, roundSlowPacketTime]
      ring
    rwa [h₂, abs_neg] at h₁
  have hσt' := abs_le.mp hσt
  have hnone := abs_le.mp (hletter none)
  have hang (i : Fin 2) : |dampingAmbientWord (ε * J) height [some (.inl i)] (t, (θ, (y : Space)))| ≤ ε ^ 4 := by
    have h₁ := hletter (some (.inl i))
    change |_ + (0 : ℝ)| ≤ _ at h₁
    rwa [add_zero] at h₁
  have hrot (i : Fin 3) : |dampingAmbientWord (ε * J) height [some (.inr i)] (t, (θ, (y : Space)))| ≤ ε ^ 3 := by
    have h₁ := hletter (some (.inr i))
    change |_ + (0 : ℝ)| ≤ _ at h₁
    rw [add_zero] at h₁
    have hv : dampingVelocity (ε * J) (some (.inr i)) (t, (θ, (y : Space))) =
        ε⁻¹ • dampingVelocity J (some (.inr i)) (t, (θ, (y : Space))) := by
      change ((0, (0, (ε * J)⁻¹ • acousticOuterRotationVector (y : Space) i)) : Phys) =
        ε⁻¹ • ((0, (0, J⁻¹ • acousticOuterRotationVector (y : Space) i)) : Phys)
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      change (ε * J)⁻¹ • acousticOuterRotationVector (y : Space) i = ε⁻¹ • J⁻¹ • acousticOuterRotationVector (y : Space) i
      rw [smul_smul, mul_inv]
    have h₂ : dampingAmbientWord (ε * J) height [some (.inr i)] (t, (θ, (y : Space))) =
        ε⁻¹ * dampingAmbientWord J height [some (.inr i)] (t, (θ, (y : Space))) :=
      (congrArg (fderiv ℝ height (t, (θ, (y : Space)))) hv).trans (map_smul _ _ _)
    rw [h₂, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    calc _ ≤ ε⁻¹ * ε ^ 4 := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hε).le
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · change dampingAmbientWord J height [none] (t, (θ, (y : Space))) ∈ _
    change -ε ^ 4 ≤ dampingAmbientWord J height [none] (t, (θ, (y : Space))) + 1 ∧
      dampingAmbientWord J height [none] (t, (θ, (y : Space))) + 1 ≤ ε ^ 4 at hnone
    have h₁ : ε ^ 4 ≤ 1 / 2 := by nlinarith only [h4, h2', hε2]
    exact ⟨by linarith only [hnone.1, h₁], by linarith only [hnone.2, h₁]⟩
  · set a₁ := dampingAmbientWord (ε * J) height [some (.inl 0)] (t, (θ, (y : Space)))
    set a₂ := dampingAmbientWord (ε * J) height [some (.inl 1)] (t, (θ, (y : Space)))
    have h₁ : outerExactModelMass (ε * J) (ε⁻¹ • Ω) height Gs (t, (θ, (y : Space))) = outgoingSlowA ε c₀ σ V +
        ε⁻¹ * (Ω.1 * a₁ + Ω.2 * a₂) := by
      change 1 / outerExactModelRate (ε * J) height Gs (t, (θ, (y : Space))) - height (t, (θ, (y : Space))) +
        (ε⁻¹ * Ω.1 * a₁ + ε⁻¹ * Ω.2 * a₂) = _
      rw [hrate, hσ, outgoingSlowA, roundSlowPacketTime]
      ring
    have h₂ : |ε⁻¹ * (Ω.1 * a₁ + Ω.2 * a₂)| ≤ ε ^ 2 / 8 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      have h₃ : |Ω.1 * a₁ + Ω.2 * a₂| ≤ (|Ω.1| + |Ω.2|) * ε ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hang 0) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hang 1) (abs_nonneg _))
      calc _ ≤ ε⁻¹ * ((|Ω.1| + |Ω.2|) * ε ^ 4) := mul_le_mul_of_nonneg_left h₃ (inv_pos.mpr hε).le
        _ = (ε * (|Ω.1| + |Ω.2|)) * ε ^ 2 := by field_simp
        _ ≤ 1 / 8 * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hεΩ, hε]) hε2.le
        _ = _ := by ring
    have h₂' := abs_le.mp h₂
    have h₅ : ε ^ 4 ≤ ε ^ 2 / 16 := by nlinarith only [h4, h2', hε2]
    rw [h₁]
    change _ ∈ Icc (t / 4) 4
    exact ⟨by linarith only [h₂'.1, hA, hσt'.1, h₅, ht, hε2], by linarith only [h₂'.2, hA', hσt'.2, h₅, ht', h2']⟩
  · have h₁ (i : Fin 3) : dampingAmbientWord (ε * J) height [some (.inr i)] (t, (θ, (y : Space))) ^ 2 ≤ ε ^ 2 / 16 := by
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hrot i) 2
      rw [sq_abs] at h₂
      refine h₂.trans ?_
      have h₃ : (ε ^ 3) ^ 2 = ε ^ 2 * (ε ^ 2 * ε ^ 2) := by ring
      have h₄ : ε ^ 2 * ε ^ 2 ≤ 1 / 16 := by nlinarith only [h2', hε2]
      rw [h₃]
      linarith only [mul_le_mul_of_nonneg_left h₄ hε2.le]
    refine (Finset.sum_le_sum fun i _ ↦ h₁ i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ ≤ t / 4
    push_cast
    linarith only [ht, hε2]

/-- Lemma 4.7, and Section 6.3, for a slow reference. The angular velocity `Ω`, the order `M`, the
exponent `q ≥ 3 M + 7`, the constants `C₀` and `c₀` and the radii `1 ≤ Rs < R₀` are fixed. Then for
small `ε` and `J > 0` let `Gs` be a slow reference `OuterFinalSlow` over the set `K`, and let the
smooth height be simple up to `ε ^ 4`, with one derivative, at the point `(t, θ, y)` with `y ∈ K`
and `ε² R₀ ≤ t ≤ 3 / 2`. Then at this point `Gs` satisfies `OuterOverlapSide` with `Λ = C₀` and
residual zero, the graphs satisfy `OuterOverlapGraph` with it, and its words through order `M + 2`
are at most `ε ^ (-q)`. -/
theorem exists_outerOverlap_slow (Ω : Angles) (M q : ℕ) (hq : 3 * M + 7 ≤ q) {C₀ Rs R₀ : ℝ} (hC₀ : 0 ≤ C₀) (hRs : 1 ≤ Rs)
    (hR : Rs < R₀) (c₀ : ℝ) : ∃ ε₀ > (0 : ℝ), ∀ {ε Γ ℓ J : ℝ} {K : Set UnitSphere} {height Gs : Phys → ℝ}, 0 < ε → ε < ε₀ →
      0 < J → OuterFinalSlow ε c₀ ℓ (ε * J) Rs C₀ Γ M K Gs → ContDiff ℝ ∞ height →
      ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K, OuterChartRefFlatHeight ε c₀ J 1 4 height t θ y →
        OuterOverlapSide (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) C₀ 0 height Gs (t, (θ, (y : Space))) ∧
        OuterOverlapGraph (ε * J) (ε⁻¹ • Ω) height Gs (t, (θ, (y : Space))) ∧
        ∀ v : List MixedLetter, v.length ≤ M + 2 →
          ‖dampingAmbientWord J Gs v (outerExactLift height (t, (θ, (y : Space))))‖ ≤ (ε ^ q)⁻¹ := by
  have hev := eventually_velocity hC₀ hRs
  obtain ⟨e₁, he₁, hvel⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have he₁ : (0 : ℝ) < e₁ := he₁
  have hS : 0 < 4 + 8 * (|Ω.1| + |Ω.2|) := by positivity
  refine ⟨min (min e₁ (R₀ - Rs)) (min (4 + 8 * (|Ω.1| + |Ω.2|))⁻¹ (C₀ + 4)⁻¹), lt_min (lt_min he₁ (sub_pos.mpr hR))
    (lt_min (inv_pos.mpr hS) (by positivity)), ?_⟩
  intro ε Γ ℓ J K height Gs hε hε' hJ hsl hh t ht θ y hy hf
  have hε₁' := hε'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ := hε'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε₃ := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄ := hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hεΩ : ε * (4 + 8 * (|Ω.1| + |Ω.2|)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε₃.le hS.le
    rwa [inv_mul_cancel₀ hS.ne'] at this
  have hεC : ε * (C₀ + 4) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε₄.le (by positivity : 0 ≤ C₀ + 4)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hε4 : ε ≤ 1 / 4 := by nlinarith only [hεC, mul_nonneg hε.le hC₀]
  have hεle : ε ≤ 1 := hε4.trans (by norm_num)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have h2' : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε4, hε]
  obtain ⟨⟨k, D, Ri, Gi, V, P, h, hb, hk, hD, hKD, hGi, hGe⟩, hGs, hGp, hGa⟩ := hsl
  have hyD := hKD hy
  set κ := height (t, (θ, (y : Space))) with hκdef
  set σ := roundSlowPacketTime ε c₀ κ with hσdef
  have hσt : |σ - t| ≤ ε ^ 4 := by
    have h₁ := hf [] (Nat.zero_le _)
    have h₂ : dampingAmbientWord J (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) [] (t, (θ, (y : Space))) = -(σ - t) := by
      change height (t, (θ, (y : Space))) - (1 - t + ε ^ 2 * c₀) = _
      rw [hσdef, roundSlowPacketTime]
      ring
    rwa [h₂, abs_neg] at h₁
  have hσt' := abs_le.mp hσt
  have hσ : σ ∈ Ioo (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) := by
    have h₁ : ε ^ 4 < ε ^ 2 * (R₀ - Rs) := by
      have h₂ : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hεle two_ne_zero
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ < _ := mul_lt_mul_of_pos_left (h₂.trans_lt hε₂) hε2
    have h₂ : ε ^ 4 < ε ^ 2 := by
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ < ε ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith only [h2']) hε2
        _ = _ := mul_one _
    exact ⟨by linarith only [h₁, hσt'.1, ht.1], by linarith only [h₂, hσt'.2, ht.2]⟩
  have hσI := Ioo_subset_Icc_self hσ
  -- The germ of the function.
  have hgerm := hGe κ hσ y hy
  have hline : ∀ᶠ κ' in 𝓝 κ, Gs (κ', (θ, (y : Space))) = P (roundSlowPacketTime ε c₀ κ', (y : Space)) := by
    have hc : ContinuousAt (fun κ' : ℝ ↦ (κ', (y : Space))) κ := by fun_prop
    filter_upwards [hc.eventually hgerm] with κ' hκ'
    exact (hGa κ' θ 0 (y : Space)).trans hκ'
  have hphys (θ : Angles) : ∀ᶠ z : Phys in 𝓝 (κ, (θ, (y : Space))), ‖z.2.2‖ = 1 →
      Gs z = P (roundSlowPacketTime ε c₀ z.1, z.2.2) := by
    have hc : ContinuousAt (fun z : Phys ↦ (z.1, z.2.2)) (κ, (θ, (y : Space))) := by fun_prop
    filter_upwards [hc.eventually hgerm] with z hz _
    exact (hGa z.1 z.2.1 0 z.2.2).trans hz
  obtain ⟨v, hv, -⟩ := h.equation σ hσI y hyD
  have hG2 : ContDiff ℝ 2 Gs := hGs.of_le (by exact_mod_cast (by omega : 2 ≤ M + 4))
  obtain ⟨hr₁, hr₂⟩ := slow_rates h hG2 hyD hσ hline hv (ε * J)
  have hone : ∀ s ∈ Icc (ε ^ 2 * Rs) (3 / 2 + ε ^ 2), |V (s, (y : Space)) - 1| ≤ 1 / 8 := fun s hs ↦
    hvel ⟨hε, hε₁'⟩ hb s hs y hyD
  have hV := abs_le.mp (hone σ hσI)
  have hrate : outerExactModelRate (ε * J) height Gs (t, (θ, (y : Space))) = V (σ, (y : Space)) := hr₁
  refine ⟨⟨?_, ?_, ?_⟩, slow_graph hε hεΩ ?_ ht.2 hh hf hσdef hrate (h.mass_lower σ hσI y hyD) (h.mass_upper σ hσI y hyD),
    fun w hw ↦ ?_⟩
  · rw [hrate]
    exact ⟨by linarith only [hV.1], by linarith only [hV.2]⟩
  · have h₁ : |v| ≤ C₀ * ε ^ 2 / σ ^ 1 := by
      have h₂ := hb.mixed_le 1 [] (by simp) (by simp) σ hσI y hyD
      rw [iteratedDerivWithin_one] at h₂
      have h₃ : derivWithin (fun s ↦ scaledSphereWord (ε * J) [] (fun z ↦ V (s, (z : Space))) y)
          (Icc (ε ^ 2 * Rs) (3 / 2 + ε ^ 2)) σ = v :=
        hv.derivWithin (uniqueDiffOn_Icc (hσ.1.trans hσ.2) σ hσI)
      rwa [h₃] at h₂
    have h₂ : ε ^ 2 ≤ σ := (le_mul_of_one_le_right hε2.le hRs).trans hσ.1.le
    change |2 * dampingAmbientWord (ε * J) Gs [none, none] (κ, (θ, (y : Space)))| ≤ C₀
    rw [hr₂, abs_neg]
    refine h₁.trans ?_
    rw [pow_one, div_le_iff₀ (hε2.trans_le h₂)]
    exact mul_le_mul_of_nonneg_left h₂ hC₀
  · have h₁ := slow_poly_eq_zero h (by omega) hD Ω hG2 hyD hσ (hphys θ)
    have h₂ : 2 * dampingAmbientWord (ε * J) Gs [none] (κ, (θ, (y : Space))) ≠ 0 := by
      rw [hr₁]
      linarith only [hV.1]
    rw [outerExactModelPoly_eq h₂] at h₁
    change |outerExactModel (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) Gs (κ, (θ, (y : Space)))| ≤ 0
    rw [(mul_eq_zero.mp h₁).resolve_left h₂, abs_zero]
  · exact (le_mul_of_one_le_right hε2.le (hRs.trans hR.le)).trans ht.1
  · have hB : |P (σ, (y : Space))| ≤ (ε ^ (3 * (M + 2)))⁻¹ + 2 := by
      refine (h.abs_potential_le hyD (fun s hs ↦ (hone s hs).trans (by norm_num)) hσI).trans (add_le_add (hGi y hy) ?_)
      have h₁ : 0 ≤ ε ^ 2 * Rs := (mul_pos hε2 (zero_lt_one.trans_le hRs)).le
      linarith only [hσ.2, h₁, h2']
    have h₁ := h.potential_word_le hb hD hε hεle hJ hC₀ (le_mul_of_one_le_right hε2.le hRs)
      (hGs.of_le (by exact_mod_cast (by omega : M + 2 + 1 ≤ M + 4))) hGa hyD hσ (hphys 0)
      ((hone σ hσI).trans (by norm_num)) hB θ w hw
    change ‖dampingAmbientWord J Gs w (κ, (θ, (y : Space)))‖ ≤ _
    rw [Real.norm_eq_abs]
    refine h₁.trans ?_
    set x := (ε ^ (3 * (M + 2)))⁻¹ with hx
    have hx₁ : 1 ≤ x := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hεle)
    have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
    calc x + 2 + (C₀ + 1) * x ≤ (C₀ + 4) * x := by linarith only [hx₁]
      _ ≤ ε⁻¹ * x := by
          refine mul_le_mul_of_nonneg_right ?_ hx₀
          rw [← one_div, le_div_iff₀ hε, mul_comm]
          exact hεC
      _ = (ε ^ (3 * (M + 2) + 1))⁻¹ := by rw [hx, ← mul_inv, pow_succ, mul_comm]
      _ ≤ (ε ^ q)⁻¹ := inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hεle (by omega))

end NLW
