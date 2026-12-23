module

public import NLW.Acoustic.OuterOverlapSides
public import NLW.Acoustic.OuterSlowSolution
public import NLW.Acoustic.OuterChartRefFlatHeight
public import NLW.Angular.RoundSlowPacketComparison
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactModelWords
import all NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.OuterChartRefHeight
import NLW.Acoustic.OuterExactModelClose
import all NLW.Acoustic.OuterSlowCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution as a piece of the comparison

Section 6.3 (the comparison on overlaps) and Lemma 4.7. A function on the lifted section which on
the sphere is the slow potential near a point of a graph satisfies there the bounds of the energy
estimate for two approximate solutions of the leading equation, with residual zero. If the graph is
simple up to a power of `ε`, then it satisfies the bounds of the graphs, with the time coefficient
of the slow solution. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

variable {ε c₀ ℓ J a b Γ C₀ R₀ : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}

/-- The function `G` is the slow potential on the sphere near the point `(κ, θ, y)`. -/
@[expose] def OuterSlowStartNear (ε c₀ : ℝ) (P : ℝ × Space → ℝ) (G : Phys → ℝ) (κ : ℝ) (θ : Angles) (y : UnitSphere) : Prop :=
  ∀ᶠ q : Phys in 𝓝 (κ, (θ, (y : Space))), ‖q.2.2‖ = 1 → G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)

/-- Let `G` be of class `C²` and equal to the slow potential on the sphere near the point `(κ, θ,
y)`, where `y` is in the open set `D` of the solution and the slow time of `κ` is in `(a, b)`, `a >
0`, `Γ ≥ 0`. Then twice the height derivative of `G` at this point is the slow velocity, twice the
second height derivative is at most `9 Γ ε² / (4 a)`, by the bound of Lemma 4.7 for the time
derivative of the slow velocity, and the residual of the leading equation is zero. -/
theorem OuterSlowSolution.outerSlowStart_point (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hk : 1 ≤ k) (hD : IsOpen D) (ha : 0 < a) (hΓ : 0 ≤ Γ) (Ω : Angles)
    {G : Phys → ℝ} (hG : ContDiff ℝ 2 G) {κ : ℝ} {θ : Angles} {y : UnitSphere} (hy : y ∈ D)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b) (he : OuterSlowStartNear ε c₀ P G κ θ y) (Q : ℝ) :
    2 * dampingAmbientWord Q G [none] (κ, (θ, (y : Space))) = V (roundSlowPacketTime ε c₀ κ, (y : Space)) ∧
      |2 * dampingAmbientWord Q G [none, none] (κ, (θ, (y : Space)))| ≤ 9 * Γ / 4 * ε ^ 2 / a ∧
      outerExactModel (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G (κ, (θ, (y : Space))) = 0 := by
  have hG₁ : Differentiable ℝ G := hG.differentiable (by simp)
  have hv : 2 * dampingAmbientWord Q G [none] (κ, (θ, (y : Space))) = V (roundSlowPacketTime ε c₀ κ, (y : Space)) := by
    have h₁ := radial_eq h hy hG₁ hκ he
    change 2 * fderiv ℝ G (κ, (θ, (y : Space))) (1, 0) = _
    rw [h₁]
    ring
  refine ⟨hv, ?_, ?_⟩
  · have hc : Continuous (roundSlowPacketTime ε c₀) := by
      unfold roundSlowPacketTime
      fun_prop
    -- The velocity along the height.
    have hev : (fun r ↦ 2 * dampingAmbientWord Q G [none] (r, (θ, (y : Space)))) =ᶠ[𝓝 κ]
        fun r ↦ V (roundSlowPacketTime ε c₀ r, (y : Space)) := by
      have hcc : ContinuousAt (fun x : ℝ ↦ ((x, (θ, (y : Space))) : Phys)) κ := by fun_prop
      filter_upwards [hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hκ), hcc.eventually he.eventually_nhds] with r hr hr'
      have h₁ := radial_eq h hy hG₁ hr hr'
      change 2 * fderiv ℝ G (r, (θ, (y : Space))) (1, 0) = _
      rw [h₁]
      ring
    obtain ⟨q, hq, -⟩ := h.equation _ (Ioo_subset_Icc_self hκ) y hy
    have hqb := hb.rate _ (Ioo_subset_Icc_self hκ) y hy q hq
    have hq' := hq.hasDerivAt (Icc_mem_nhds hκ.1 hκ.2)
    have h₁ : HasDerivAt (fun r ↦ V (roundSlowPacketTime ε c₀ r, (y : Space))) (q * -1) κ :=
      HasDerivAt.comp κ (h₂ := fun s ↦ V (s, (y : Space))) (h := roundSlowPacketTime ε c₀) hq'
        ((hasDerivAt_id κ).const_sub (1 + ε ^ 2 * c₀))
    have hw : Differentiable ℝ (dampingAmbientWord Q G [none]) :=
      (contDiff_dampingAmbientWord (n := 1) Q hG [none] (by simp)).differentiable (by simp)
    have h₂ : HasDerivAt (fun r ↦ 2 * dampingAmbientWord Q G [none] (r, (θ, (y : Space))))
        (2 * dampingAmbientWord Q G [none, none] (κ, (θ, (y : Space)))) κ := by
      have h₃ := (hw (κ, (θ, (y : Space)))).hasFDerivAt.comp_hasDerivAt κ
        ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ ((θ, (y : Space)) : Angles × Space)))
      exact h₃.const_mul 2
    rw [h₂.unique (h₁.congr_of_eventuallyEq hev)]
    have hs : a ≤ roundSlowPacketTime ε c₀ κ := hκ.1.le
    have hs₀ : 0 < roundSlowPacketTime ε c₀ κ := ha.trans_le hs
    have h₄ : 9 * Γ / 4 * ε ^ 2 / roundSlowPacketTime ε c₀ κ ≤ 9 * Γ / 4 * ε ^ 2 / a :=
      div_le_div_of_nonneg_left (by positivity) ha hs
    have h₅ : 0 ≤ Γ / 4 * ε ^ 2 / roundSlowPacketTime ε c₀ κ := by positivity
    rw [mul_neg_one, abs_neg]
    have h₆ : 0 ≤ 9 * Γ / 4 * ε ^ 2 / a := by positivity
    exact abs_le.mpr ⟨by linarith only [hqb.1, h₅, h₆], hqb.2.trans h₄⟩
  · have h₁ := slow_poly_eq_zero h hk hD Ω hG hy hκ he
    have hv' : 2 * dampingAmbientWord (ε * J) G [none] (κ, (θ, (y : Space))) = V (roundSlowPacketTime ε c₀ κ, (y : Space)) := hv
    have hV := h.velocity_lower _ (Ioo_subset_Icc_self hκ) y hy
    have h₂ : 2 * dampingAmbientWord (ε * J) G [none] (κ, (θ, (y : Space))) ≠ 0 := by
      rw [hv']
      linarith only [hV]
    rw [outerExactModelPoly_eq h₂] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left h₂

/-- The bounds `OuterOverlapSide` with the constant `9 Γ / 4` and residual zero for a function of class `C²` which is the
slow potential near the point of the graph, where the slow velocity is within `1 / 8` of one, for `ε² ≤ a` and `Γ ≥ 0`. -/
theorem OuterSlowSolution.outerSlowStart_side (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hk : 1 ≤ k) (hD : IsOpen D) (ha : 0 < a) (ha' : ε ^ 2 ≤ a) (hΓ : 0 ≤ Γ)
    (Ω : Angles) {height G : Phys → ℝ} (hG : ContDiff ℝ 2 G) {t : ℝ} {θ : Angles} {y : UnitSphere} (hy : y ∈ D)
    (hκ : roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈ Ioo a b)
    (hV : |V (roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))), (y : Space)) - 1| ≤ 1 / 8)
    (he : OuterSlowStartNear ε c₀ P G (height (t, (θ, (y : Space)))) θ y) :
    OuterOverlapSide (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) (9 * Γ / 4) 0 height G (t, (θ, (y : Space))) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.outerSlowStart_point hb hk hD ha hΓ Ω hG hy hκ he (ε * J)
  have hV' := abs_le.mp hV
  refine ⟨?_, ?_, ?_⟩
  · change 2 * dampingAmbientWord (ε * J) G [none] (height (t, (θ, (y : Space))), (θ, (y : Space))) ∈ _
    rw [h₁]
    exact ⟨by linarith only [hV'.1], by linarith only [hV'.2]⟩
  · refine h₂.trans ?_
    rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left ha' (by positivity)
  · change |outerExactModel (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G (height (t, (θ, (y : Space))), (θ, (y : Space)))| ≤ 0
    rw [h₃, abs_zero]

/-- The bounds `OuterOverlapGraph` at a point of a graph which is simple there up to `ε ^ N`, `N ≥ 5`, with at least one
derivative, with the time coefficient of a function of class `C²` which is the slow potential near the point. Assumed are
`0 < ε ≤ 1 / 16`, `(|Ω₁| + |Ω₂|) ε ≤ 1 / 16` and `ε² ≤ t ≤ 3 / 2`. -/
theorem OuterSlowSolution.outerSlowStart_graph (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hk : 1 ≤ k) (hD : IsOpen D) (ha : 0 < a) (hΓ : 0 ≤ Γ)
    (Ω : Angles) {height G : Phys → ℝ} (hG : ContDiff ℝ 2 G) (hh : ContDiff ℝ ∞ height) {t : ℝ} {θ : Angles} {y : UnitSphere} (hy : y ∈ D)
    (hκ : roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈ Ioo a b)
    (he : OuterSlowStartNear ε c₀ P G (height (t, (θ, (y : Space)))) θ y) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16)
    (hΩ : (|Ω.1| + |Ω.2|) * ε ≤ 1 / 16) (ht : t ∈ Icc (ε ^ 2) (3 / 2)) {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N)
    (hflat : OuterChartRefFlatHeight ε c₀ J m N height t θ y) :
    OuterOverlapGraph (ε * J) (ε⁻¹ • Ω) height G (t, (θ, (y : Space))) := by
  have hε' : ε ≤ 1 := hε₁.trans (by norm_num)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hp4 : ε ^ N ≤ ε ^ 2 * ε ^ 2 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hε.le hε' (by omega)
  have hsq : ε ^ 2 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hε.le hε₁ 2
    norm_num at this ⊢
    exact this
  have hN₁ : ε ^ N ≤ 1 / 256 := hp4.trans ((mul_le_of_le_one_right hε2.le (hsq.trans (by norm_num))).trans hsq)
  have hflat' (v : List MixedLetter) (hv : v.length ≤ 1) :
      |dampingAmbientWord J (fun z : Phys ↦ height z - ((1 + ε ^ 2 * c₀) - z.1)) v (t, (θ, (y : Space)))| ≤ ε ^ N := by
    have h₁ := hflat v (hv.trans hm)
    have h₂ : (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) = fun z ↦ height z - ((1 + ε ^ 2 * c₀) - z.1) :=
      funext fun z ↦ by ring
    rwa [h₂] at h₁
  have hword (l : MixedLetter) : |dampingAmbientWord J height [l] (t, (θ, (y : Space))) - (if [l] = [none] then (-1 : ℝ) else 0)| ≤
      ε ^ N := by
    rw [word_height (J := J) (a := 1 + ε ^ 2 * c₀) hh (List.cons_ne_nil l []), add_sub_cancel_right]
    exact hflat' [l] le_rfl
  set s := roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) with hs
  have hst : |s - t| ≤ ε ^ N := by
    have h₁ := hflat' [] (Nat.zero_le _)
    change |height (t, (θ, (y : Space))) - ((1 + ε ^ 2 * c₀) - t)| ≤ ε ^ N at h₁
    rw [abs_sub_comm]
    refine le_of_eq_of_le (congrArg abs ?_) h₁
    simp only [hs, roundSlowPacketTime]
    ring
  have hst' := abs_le.mp hst
  have hNt : ε ^ N ≤ t / 256 := by
    have h₁ : ε ^ 2 * ε ^ 2 ≤ ε ^ 2 * (1 / 256) := mul_le_mul_of_nonneg_left hsq hε2.le
    linarith only [h₁, hp4, ht.1]
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := abs_le.mp (hword none)
    rw [ite_eq_left rfl] at h₁
    change dampingAmbientWord J height [none] (t, (θ, (y : Space))) ∈ Icc (-2 : ℝ) (-(1 / 2 : ℝ))
    exact ⟨by linarith only [h₁.1, hN₁], by linarith only [h₁.2, hN₁]⟩
  · obtain ⟨hv, -, -⟩ := h.outerSlowStart_point hb hk hD ha hΓ Ω hG hy hκ he (ε * J)
    have hA₁ := h.mass_lower s (Ioo_subset_Icc_self hκ) y hy
    have hA₂ := h.mass_upper s (Ioo_subset_Icc_self hκ) y hy
    have hA : 1 / V (s, (y : Space)) - height (t, (θ, (y : Space))) = outgoingSlowA ε c₀ s (V (s, (y : Space))) := by
      simp only [outgoingSlowA, hs, roundSlowPacketTime]
      ring
    have hang (i : Fin 2) : |dampingAmbientWord J height [some (.inl i)] (t, (θ, (y : Space)))| ≤ ε ^ N := by
      have h₁ := hword (some (.inl i))
      rwa [ite_eq_right (by simp), sub_zero] at h₁
    have hν : |(ε⁻¹ • Ω).1 * dampingAmbientWord J height [some (.inl 0)] (t, (θ, (y : Space))) +
        (ε⁻¹ • Ω).2 * dampingAmbientWord J height [some (.inl 1)] (t, (θ, (y : Space)))| ≤ t / 16 := by
      have h₁ : ε⁻¹ * ε ^ N ≤ ε * ε ^ 2 := by
        rw [inv_mul_le_iff₀ hε]
        have h₂ : ε * (ε * ε ^ 2) = ε ^ 4 := by ring
        rw [h₂]
        exact pow_le_pow_of_le_one hε.le hε' (by omega)
      have h₄ : 0 ≤ |Ω.1| + |Ω.2| := by positivity
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      change |ε⁻¹ * Ω.1| * _ + |ε⁻¹ * Ω.2| * _ ≤ _
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      have hi : 0 ≤ ε⁻¹ := (inv_pos.mpr hε).le
      calc _ ≤ ε⁻¹ * |Ω.1| * ε ^ N + ε⁻¹ * |Ω.2| * ε ^ N :=
            add_le_add (mul_le_mul_of_nonneg_left (hang 0) (by positivity)) (mul_le_mul_of_nonneg_left (hang 1) (by positivity))
        _ = (|Ω.1| + |Ω.2|) * (ε⁻¹ * ε ^ N) := by ring
        _ ≤ (|Ω.1| + |Ω.2|) * (ε * ε ^ 2) := mul_le_mul_of_nonneg_left h₁ h₄
        _ = (|Ω.1| + |Ω.2|) * ε * ε ^ 2 := by ring
        _ ≤ 1 / 16 * ε ^ 2 := mul_le_mul_of_nonneg_right hΩ hε2.le
        _ ≤ t / 16 := by linarith only [ht.1]
    have hν' := abs_le.mp hν
    change 1 / (2 * dampingAmbientWord (ε * J) G [none] (height (t, (θ, (y : Space))), (θ, (y : Space)))) - height (t, (θ, (y : Space))) +
      ((ε⁻¹ • Ω).1 * dampingAmbientWord J height [some (.inl 0)] (t, (θ, (y : Space))) +
        (ε⁻¹ • Ω).2 * dampingAmbientWord J height [some (.inl 1)] (t, (θ, (y : Space)))) ∈ Icc (t / 4) 4
    rw [hv, hA]
    exact ⟨by linarith only [hA₁, hν'.1, hst'.1, hNt, ht.1, hε2], by linarith only [hA₂, hν'.2, hst'.2, hNt, ht.2]⟩
  · have hrot (i : Fin 3) : dampingAmbientWord (ε * J) height [some (.inr i)] (t, (θ, (y : Space))) ^ 2 ≤ t / 256 := by
      have h₁ := hword (some (.inr i))
      rw [ite_eq_right (by simp), sub_zero] at h₁
      rw [slow_letter_eq height i, mul_pow, ← sq_abs (dampingAmbientWord J height _ _)]
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans hp4) 2
      have h₃ : (ε⁻¹) ^ 2 * (ε ^ 2 * ε ^ 2) ^ 2 = ε ^ 2 * (ε ^ 2 * ε ^ 2) := by field_simp
      calc _ ≤ (ε⁻¹) ^ 2 * (ε ^ 2 * ε ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = ε ^ 2 * (ε ^ 2 * ε ^ 2) := h₃
        _ ≤ ε ^ 2 * (1 / 256) := by
          refine mul_le_mul_of_nonneg_left ?_ hε2.le
          exact (mul_le_of_le_one_right hε2.le (hsq.trans (by norm_num))).trans hsq
        _ ≤ _ := by linarith only [ht.1]
    change ∑ i : Fin 3, dampingAmbientWord (ε * J) height [some (.inr i)] (t, (θ, (y : Space))) ^ 2 ≤ t / 4
    rw [Fin.sum_univ_three]
    linarith only [hrot 0, hrot 1, hrot 2, ht.1, hε2]

end NLW
