module

public import NLW.Acoustic.OuterDampingGlue
public import NLW.Acoustic.OuterDampingLift
import NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.OuterDampingData
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Tactic.Linarith

/-! # Joint regularity of the glued evolution

The limit `δ → 0` in Corollary 6.4. The glued section is, as a function of the time, the angles and
the direction, as regular as its words. Its derivatives of low order are bounded by the bound of the
low words, with a constant which depends on the radius `J` and the order only.

The results summarized here hold under the hypotheses of `exists_glued_lift_bound`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter

local instance instCompactSpaceUnitSphereOuterDampingState : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The mixed derivatives of an evolution as paths of sections. -/
def dampingMixedSection (G : List L → ℝ → C(X, Vec)) (p : List MixedLetter) (t : ℝ) : C(X, Vec) :=
  iteratedDeriv (mixedTime p) (G (mixedSpace p)) t

theorem dampingMixedSection_apply (G : List L → ℝ → C(X, Vec)) (p : List MixedLetter) (t : ℝ)
    (x : X) : dampingMixedSection G p t x = finiteAcousticMixedJet 1 G p t x := by
  rw [finiteAcousticMixedJet, one_pow, one_smul]
  rfl

theorem dampingMixedSection_nil (G : List L → ℝ → C(X, Vec)) : dampingMixedSection G [] = G [] := by
  funext t
  ext x : 1
  rw [dampingMixedSection_apply, mixedJet_nil]

/-- The mixed words of an evolution are paths of sections with derivatives in
the uniform norm. -/
theorem FiniteAcousticLocalEvolution.dampingSections {mode : FiniteGraphNormalization} {ε : ℝ}
    {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ}
    {k : ℕ} {g : C(X, Vec)} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) (hc : 0 < c)
    (F : P → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) :
    DampingSections J a b k (dampingMixedSection G) := by
  have hw := h.contDiffOn_words hc F hF hB
  have hs : ∀ t ∈ Ioo a b, ∀ w : List L, w.length < k → ∀ j r x,
      HasDerivAt (fun s ↦ G w t (finiteAcousticTangentialFlow J j s x))
        (G (j :: w) t (finiteAcousticTangentialFlow J j r x)) r := fun t ht w hw j r x ↦
    (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
      (h.2.2.2.1 t (Ioo_subset_Icc_self ht) w hw j r)
  refine ⟨fun p hp ↦ ?_, fun p hp t ht ↦ ?_, fun p hp t ht j ↦ ?_⟩
  · have ho := mixed_order p
    have hcd := hw (mixedTime p) (mixedSpace p) (by omega)
    have h' : ContinuousOn (iteratedDerivWithin (mixedTime p) (G (mixedSpace p)) (Ioo a b))
        (Ioo a b) := hcd.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    exact h'.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
  · have ho := mixed_order p
    exact hasDerivAt_iteratedDeriv_Ioo (n := mixedTime p) ht (by
      simpa only [Nat.cast_succ] using hw (mixedTime p + 1) (mixedSpace p) (by omega))
  · have ho := mixed_order p
    have h' := hasDerivAt_translate_of_orbit (J := J) (j := j) (u := dampingMixedSection G p t)
      (v := dampingMixedSection G (some j :: p) t) (fun x ↦ by
        have h₁ : HasDerivAt (fun s ↦ dampingMixedSection G p t (finiteAcousticTangentialFlow J j s x))
            (dampingMixedSection G (some j :: p) t (finiteAcousticTangentialFlow J j 0 x)) 0 :=
          hasDerivAt_mixedJet_flow hw hs (mixedTime p) (mixedSpace p) (by omega) ht j 0 x
        rw [finiteAcousticTangentialFlow_zero] at h₁
        exact h₁) 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h'

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
  {f : P → ℝ} {base : ℝ → P → ℝ} {cap η₀ : ℝ} {m r : ℕ} {C : DampingCaps u f base cap η₀ m r}

/-- Near a point of the slab the lift of the glued section is the lift of the
evolution on one cap. -/
private theorem DampingCaps.Glued.eventuallyEq_lift {δ : ℝ} {G : List L → ℝ → C(X, Vec)}
    {V : ℝ → C(X, Vec)} (h : C.Glued δ G V) {q : P} (ht : q.1 ∈ Ioo a D) (hq : q.2.2 ≠ 0) :
    ∃ i, dampingLift (G []) =ᶠ[𝓝 q] dampingLift (dampingMixedSection (C.words i δ) []) := by
  obtain ⟨i, hi⟩ := C.cover (finiteAcousticDirection q.2.2)
  refine ⟨i, ?_⟩
  rw [dampingMixedSection_nil]
  have hc : ContinuousAt (fun z : P ↦ (ambientProjection z.2).2) q :=
    continuous_snd.continuousAt.comp ((continuousAt_ambientProjection hq).comp continuousAt_snd)
  have h₁ : ∀ᶠ z : P in 𝓝 q, (ambientProjection z.2).2 ∈ ball (C.pole i) (1 / 16) :=
    hc.eventually (isOpen_ball.mem_nhds hi)
  have h₂ : ∀ᶠ z : P in 𝓝 q, z.1 ∈ Ioo a D :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [h₁, h₂] with z hz hzt
  exact h.words_eq [] (Nat.zero_le _) i z.1 (Ioo_subset_Icc_self hzt) _ hz

private theorem DampingCaps.sections (C : DampingCaps u f base cap η₀ m r) (hf : ContDiff ℝ ∞ f)
    {δ : ℝ} (hδ : δ ∈ Icc 0 cap) (i : Fin C.count) :
    DampingSections J a D r (dampingMixedSection (C.words i δ)) :=
  (C.evolution i δ hδ).dampingSections (half_pos u.mass_pos) _
    (contDiff_dampingBackground_infty u.eps_pos.ne' u.height_smooth
      (fun x ↦ (u.height_rate x).ne) (C.clamp_smooth i) (C.clamp_mem i) hf) (C.background_eq i)

/-- The glued section has `r` joint derivatives in the time, the angles and the
direction. -/
theorem DampingCaps.Glued.contDiffAt_lift {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hf : ContDiff ℝ ∞ f) (hδ : δ ∈ Icc 0 cap) {q : P} (ht : q.1 ∈ Ioo a D)
    (hq : q.2.2 ≠ 0) : ContDiffAt ℝ r (dampingLift (G [])) q := by
  have hJ : J ≠ 0 := by linarith only [u.radius_large]
  obtain ⟨i, hi⟩ := h.eventuallyEq_lift ht hq
  refine ContDiffAt.congr_of_eventuallyEq ?_ hi
  exact ((C.sections hf hδ i).contDiffOn_lift hJ r [] (by simp)).contDiffAt
    ((isOpen_Ioo.prod isOpen_ambientDomain).mem_nhds ⟨ht, hq⟩)

/-- The joint derivatives of the glued section through an order `n ≤ min r (m - 5)` are bounded by
a constant times `η₀`, at times `a < t < D` and directions of length strictly between `1 / 2` and
`2`, for `0 ≤ δ ≤ cap`. The constant depends on `J` and `n`. -/
theorem exists_glued_lift_bound (J : ℝ) (hJ : J ≠ 0) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {k : ℕ} {ε α ℓ a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
      {f : P → ℝ} {base : ℝ → P → ℝ} {cap η₀ : ℝ} {m r : ℕ} {C : DampingCaps u f base cap η₀ m r}
      {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}, C.Glued δ G V → ContDiff ℝ ∞ f →
      δ ∈ Icc 0 cap → 0 ≤ η₀ → n ≤ r → n ≤ m - 5 → ∀ i ≤ n, ∀ q : P, q.1 ∈ Ioo a D →
        1 / 2 < ‖q.2.2‖ → ‖q.2.2‖ < 2 →
          ‖iteratedFDeriv ℝ i (dampingLift (G [])) q‖ ≤ K * η₀ := by
  obtain ⟨K, hK, hb⟩ := exists_dampingLift_bound J hJ n
  refine ⟨K, hK, fun {k ε α ℓ a D Ω u f base cap η₀ m r C δ G V} h hf hδ hη hr hm i hi q ht h₁ h₂ ↦
    ?_⟩
  have hq : q.2.2 ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) h₁)
  obtain ⟨j, hj⟩ := h.eventuallyEq_lift ht hq
  rw [(hj.iteratedFDeriv ℝ i).eq_of_nhds]
  refine hb (C.sections hf hδ j) [] (by simpa using hr) hη (fun w hw t ht x ↦ ?_) i hi q ht h₁ h₂
  rw [dampingMixedSection_apply]
  exact C.jet_bound j δ hδ t ht w (by
    simp only [List.length_nil, zero_add] at hw
    omega) x

end NLW
