module

public import NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.OutwardFoliationWords
import all NLW.Acoustic.OutwardFoliationWords
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed words of ambient fields of finite regularity

Section 6.2, the derivatives in the time and in the tangential directions, for fields given on the
lifted slab. A field of class `C^k`, periodic in the two angles, has continuous mixed words through
order `k`. They are linear in the field, and at the points of a compact set they are bounded by a
constant times the derivatives of the field through order `k`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet

local instance instCompactSpaceUnitSphereOuterDampingAmbient : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The velocity of the time translation or of a tangential flow at a point of
the lifted slab. -/
def dampingVelocity (J : ℝ) (j : MixedLetter) (q : ℝ × E) : ℝ × E :=
  match j with
  | none => (1, 0)
  | some l => (0, flowVelocity J q.2 l)

theorem contDiff_dampingVelocity (J : ℝ) (j : MixedLetter) {n : ℕ∞ω} :
    ContDiff ℝ n (dampingVelocity J j) := by
  cases j with
  | none => exact contDiff_const
  | some l => exact contDiff_const.prodMk ((contDiff_flowVelocity J l).comp contDiff_snd)

/-- The mixed derivative of an ambient field along a word. -/
def dampingAmbientWord (J : ℝ) (F : ℝ × E → W) : List MixedLetter → ℝ × E → W
  | [] => F
  | j :: w => fun q ↦ fderiv ℝ (dampingAmbientWord J F w) q (dampingVelocity J j q)

@[simp] theorem dampingAmbientWord_nil (J : ℝ) (F : ℝ × E → W) : dampingAmbientWord J F [] = F := by
  rfl

theorem contDiff_dampingAmbientWord (J : ℝ) {F : ℝ × E → W} {k : ℕ} (hF : ContDiff ℝ k F)
    (w : List MixedLetter) {n : ℕ} (hw : w.length + n ≤ k) :
    ContDiff ℝ n (dampingAmbientWord J F w) := by
  induction w generalizing n with
  | nil => exact hF.of_le (by exact_mod_cast (by simpa using hw))
  | cons j w ih =>
    have h := ih (n := n + 1) (by simp only [List.length_cons] at hw; omega)
    exact (h.fderiv_right (by exact_mod_cast le_rfl)).clm_apply (contDiff_dampingVelocity J j)

/-- Mixed words are additive in the field. -/
theorem dampingAmbientWord_sub (J : ℝ) {F G : ℝ × E → W} {k : ℕ} (hF : ContDiff ℝ k F)
    (hG : ContDiff ℝ k G) (w : List MixedLetter) (hw : w.length ≤ k) :
    dampingAmbientWord J (fun q ↦ F q - G q) w =
      fun q ↦ dampingAmbientWord J F w q - dampingAmbientWord J G w q := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hw' : w.length + 1 ≤ k := by simpa only [List.length_cons] using hw
    funext q
    change fderiv ℝ (dampingAmbientWord J (fun q ↦ F q - G q) w) q _ = _
    rw [ih (by omega), fderiv_fun_sub
      ((contDiff_dampingAmbientWord J hF w hw').differentiable (by simp) q)
      ((contDiff_dampingAmbientWord J hG w hw').differentiable (by simp) q)]
    rfl

/-- At the points of a compact set the derivatives of the mixed words are
bounded by the derivatives of the field, with a constant which does not depend
on the field. -/
theorem exists_norm_iteratedFDeriv_dampingAmbientWord_le (J : ℝ) {S : Set (ℝ × E)}
    (hS : IsCompact S) (w : List MixedLetter) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {F : ℝ × E → W} {k : ℕ}, ContDiff ℝ k F → w.length + n ≤ k →
      ∀ q ∈ S, ∀ {B : ℝ}, 0 ≤ B → (∀ i ≤ w.length + n, ‖iteratedFDeriv ℝ i F q‖ ≤ B) →
        ‖iteratedFDeriv ℝ n (dampingAmbientWord J F w) q‖ ≤ C * B := by
  induction w generalizing n with
  | nil =>
    refine ⟨1, zero_le_one, fun {F k} _ _ q _ {B} _ hB ↦ ?_⟩
    rw [one_mul]
    exact hB n (by simp)
  | cons j w ih =>
    choose C hC hbound using ih
    have hV (i : ℕ) : ∃ V, ∀ q ∈ S, ‖iteratedFDeriv ℝ i (dampingVelocity J j) q‖ ≤ V :=
      hS.exists_bound_of_continuousOn
        ((contDiff_dampingVelocity J j (n := i)).continuous_iteratedFDeriv
          le_rfl).continuousOn
    choose V hV using hV
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C (i + 1) * |V (n - i)|,
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _))
        (abs_nonneg _), ?_⟩
    intro F k hF hk q hq B hB₀ hB
    simp only [List.length_cons] at hk hB
    have hw := contDiff_dampingAmbientWord J hF w (n := n + 1) (by omega)
    have h := norm_iteratedFDeriv_clm_apply (𝕜 := ℝ) (n := n) (N := (n : ℕ∞ω))
      (hw.fderiv_right (by exact_mod_cast le_rfl)) (contDiff_dampingVelocity J j) q le_rfl
    refine h.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h₁ : ‖iteratedFDeriv ℝ i (fderiv ℝ (dampingAmbientWord J F w)) q‖ ≤ C (i + 1) * B := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hbound (i + 1) hF (by omega) q hq hB₀ fun l hl ↦ hB l (by omega)
    have h₂ : ‖iteratedFDeriv ℝ (n - i) (dampingVelocity J j) q‖ ≤ |V (n - i)| :=
      (hV _ q hq).trans (le_abs_self _)
    calc
      _ ≤ (n.choose i : ℝ) * (C (i + 1) * B) * |V (n - i)| :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) h₂ (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC _) hB₀))
      _ = _ := by ring

/-- One constant bounds all mixed words through order `k` at the points of a
compact set. -/
theorem exists_norm_dampingAmbientWord_le (J : ℝ) {S : Set (ℝ × E)} (hS : IsCompact S) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {F : ℝ × E → W}, ContDiff ℝ k F → ∀ q ∈ S, ∀ {B : ℝ}, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i F q‖ ≤ B) →
      ∀ w : List MixedLetter, w.length ≤ k → ‖dampingAmbientWord J F w q‖ ≤ C * B := by
  choose C hC h using fun w ↦ exists_norm_iteratedFDeriv_dampingAmbientWord_le (W := W) J hS w 0
  refine ⟨∑ w ∈ graphWordsThrough MixedLetter k, C w, Finset.sum_nonneg fun w _ ↦ hC w, ?_⟩
  intro F hF q hq B hB₀ hB w hw
  have h₁ := h w hF (by simpa using hw) q hq hB₀ fun i hi ↦ hB i (by omega)
  rw [norm_iteratedFDeriv_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun w _ ↦ hC w)
    (mem_graphWordsThrough.mpr hw)) hB₀)

/-- Period-one translations of the two angles of the lifted slab. -/
def DampingPeriodic {A : Type*} (F : ℝ × E → A) : Prop :=
  ∀ (t : ℝ) (θ : ℝ × ℝ) (y : Space),
    F (t, ((θ.1 + 1, θ.2), y)) = F (t, (θ, y)) ∧ F (t, ((θ.1, θ.2 + 1), y)) = F (t, (θ, y))

theorem DampingPeriodic.word {J : ℝ} {F : ℝ × E → W} (hF : DampingPeriodic F)
    (w : List MixedLetter) : DampingPeriodic (dampingAmbientWord J F w) := by
  induction w with
  | nil => exact hF
  | cons j w ih =>
    have key (e : ℝ × ℝ) (h : ∀ q : ℝ × E, dampingAmbientWord J F w (q + (0, (e, 0))) =
        dampingAmbientWord J F w q) (q : ℝ × E) :
        dampingAmbientWord J F (j :: w) (q + (0, (e, 0))) = dampingAmbientWord J F (j :: w) q := by
      change fderiv ℝ (dampingAmbientWord J F w) (q + (0, (e, 0))) (dampingVelocity J j _) =
        fderiv ℝ (dampingAmbientWord J F w) q (dampingVelocity J j q)
      have hv : dampingVelocity J j (q + (0, (e, 0))) = dampingVelocity J j q := by
        cases j with
        | none => rfl
        | some l => cases l <;> simp [dampingVelocity, flowVelocity]
      rw [hv, ← fderiv_comp_add_right]
      exact congrArg (fun G : ℝ × E → W ↦ fderiv ℝ G q (dampingVelocity J j q)) (funext h)
    intro t θ y
    have e₁ (q : ℝ × E) : q + (0, ((1, 0), 0)) = (q.1, ((q.2.1.1 + 1, q.2.1.2), q.2.2)) := by
      ext <;> simp
    have e₂ (q : ℝ × E) : q + (0, ((0, 1), 0)) = (q.1, ((q.2.1.1, q.2.1.2 + 1), q.2.2)) := by
      ext <;> simp
    have h₁ := key (1, 0) (fun q ↦ by rw [e₁]; exact (ih q.1 q.2.1 q.2.2).1) (t, (θ, y))
    have h₂ := key (0, 1) (fun q ↦ by rw [e₂]; exact (ih q.1 q.2.1 q.2.2).2) (t, (θ, y))
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact ⟨h₁, h₂⟩

/-- A periodic function on the lifted slab descends to the slab over the torus
and the sphere. -/
def dampingDescend {A : Type*} (F : ℝ × E → A) (t : ℝ) (x : X) : A :=
  F (t, traceCoverAmbient (isOpenQuotientMap_traceCoverMap.surjective x).choose)

theorem DampingPeriodic.descend_eq {A : Type*} {F : ℝ × E → A} (hF : DampingPeriodic F) (t : ℝ)
    (θ : ℝ × ℝ) (y : UnitSphere) :
    dampingDescend F t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)) := by
  have h₁ (s r : ℝ) (y : Space) : Function.Periodic (fun u ↦ F (t, ((u, r), y))) 1 :=
    fun u ↦ (hF t (u, r) y).1
  have h₂ (s : ℝ) (y : Space) : Function.Periodic (fun u ↦ F (t, ((s, u), y))) 1 :=
    fun u ↦ (hF t (s, u) y).2
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hspec := (isOpenQuotientMap_traceCoverMap.surjective x).choose_spec
  change F (t, traceCoverAmbient (isOpenQuotientMap_traceCoverMap.surjective x).choose) = _
  generalize (isOpenQuotientMap_traceCoverMap.surjective x).choose = p at hspec
  rcases p with ⟨⟨s, r⟩, y'⟩
  have hy : y' = y := congrArg Prod.snd hspec
  subst y'
  have hs : (s : UnitAddCircle) = θ.1 := congrArg (fun x : X ↦ x.1.1) hspec
  have hr : (r : UnitAddCircle) = θ.2 := congrArg (fun x : X ↦ x.1.2) hspec
  have hl : F (t, ((s, r), (y : Space))) = F (t, ((θ.1, r), (y : Space))) := by
    simpa only [Function.Periodic.lift_coe] using congrArg (h₁ s r y).lift hs
  have hr' : F (t, ((θ.1, r), (y : Space))) = F (t, ((θ.1, θ.2), (y : Space))) := by
    simpa only [Function.Periodic.lift_coe] using congrArg (h₂ θ.1 y).lift hr
  exact hl.trans hr'

theorem DampingPeriodic.continuous_descend {A : Type*} [TopologicalSpace A] {F : ℝ × E → A}
    (hF : DampingPeriodic F) (hc : Continuous F) :
    Continuous fun q : ℝ × X ↦ dampingDescend F q.1 q.2 := by
  refine isOpenQuotientMap_outwardFoliationCover.continuous_comp_iff.mp ?_
  have h : (fun q : ℝ × X ↦ dampingDescend F q.1 q.2) ∘ Prod.map (id : ℝ → ℝ) traceCoverMap =
      fun q : ℝ × TraceCover ↦ F (q.1, traceCoverAmbient q.2) :=
    funext fun q ↦ hF.descend_eq q.1 q.2.1 q.2.2
  rw [h]
  exact hc.comp (continuous_fst.prodMk (continuous_traceCoverAmbient.comp continuous_snd))

/-- Section 6.2: the mixed words of a periodic field of class `C^k`, read on the slab over the torus
and the sphere, are the successive derivatives in the time and along the tangential flows, through
order `k`. -/
theorem hasMixedJets_dampingDescend (J a D : ℝ) {F : ℝ × E → W} {k : ℕ} (hF : ContDiff ℝ k F)
    (hp : DampingPeriodic F) :
    HasMixedJets 1 J a D k (fun w t x ↦ dampingDescend (dampingAmbientWord J F w) t x) := by
  intro w hw j t _ x
  have hd : Differentiable ℝ (dampingAmbientWord J F w) :=
    (contDiff_dampingAmbientWord J hF w (n := 1) hw).differentiable (by simp)
  have hpw := hp.word (J := J) w
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  have hval (w : List MixedLetter) (t : ℝ) (p : TraceCover) :
      dampingDescend (dampingAmbientWord J F w) t (traceCoverMap p) =
        dampingAmbientWord J F w (t, traceCoverAmbient p) :=
    (hp.word (J := J) w).descend_eq t p.1 p.2
  change HasDerivAt _ (dampingDescend (dampingAmbientWord J F (j :: w)) t (traceCoverMap p)) 0
  rw [hval (j :: w) t p]
  change HasDerivAt _ (fderiv ℝ (dampingAmbientWord J F w) (t, traceCoverAmbient p)
    (dampingVelocity J j (t, traceCoverAmbient p))) 0
  cases j with
  | none =>
    have h : HasDerivAt (fun r : ℝ ↦ (t + 1 * r, traceCoverAmbient p)) ((1 : ℝ), (0 : E)) 0 := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).const_add t).prodMk
          (hasDerivAt_const (0 : ℝ) (traceCoverAmbient p))
    have h' := (hd (t + 1 * 0, traceCoverAmbient p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simp only [mul_zero, add_zero] at h'
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    exact hval w (t + 1 * r) p
  | some l =>
    have h := outwardFoliation_word_orbit (J := J) (j := l) hd
      (g := fun q ↦ dampingDescend (dampingAmbientWord J F w) q.1 q.2) (fun t p ↦ hval w t p) t 0 p
    rw [traceAmbientFlow_zero] at h
    exact h

theorem continuous_dampingDescend_word (J : ℝ) {F : ℝ × E → W} {k : ℕ} (hF : ContDiff ℝ k F)
    (hp : DampingPeriodic F) (w : List MixedLetter) (hw : w.length ≤ k) :
    Continuous fun q : ℝ × X ↦ dampingDescend (dampingAmbientWord J F w) q.1 q.2 :=
  (hp.word w).continuous_descend
    (contDiff_dampingAmbientWord J hF w (n := 0) (by simpa using hw)).continuous

/-- Differences of the words of two fields at the points of the slab, bounded
by the difference of the derivatives at the lifted points of a fundamental
domain. -/
theorem exists_norm_dampingDescend_sub_le (J a D : ℝ) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {F G : ℝ × E → W}, ContDiff ℝ k F → ContDiff ℝ k G → DampingPeriodic F →
      DampingPeriodic G → ∀ {B : ℝ}, 0 ≤ B →
      (∀ t ∈ Icc a D, ∀ θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y : UnitSphere, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun q ↦ F q - G q) (t, (θ, (y : Space)))‖ ≤ B) →
      ∀ t ∈ Icc a D, ∀ x : X, ∀ w : List MixedLetter, w.length ≤ k →
        ‖dampingDescend (dampingAmbientWord J F w) t x -
          dampingDescend (dampingAmbientWord J G w) t x‖ ≤ C * B := by
  let S : Set (ℝ × E) := Icc a D ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC, h⟩ := exists_norm_dampingAmbientWord_le (W := W) J hS k
  refine ⟨C, hC, ?_⟩
  intro F G hF hG hpF hpG B hB₀ hB t ht x w hw
  -- A representative in the fundamental domain.
  have hrep (z : UnitAddCircle) : ∃ s ∈ Icc (0 : ℝ) 1, (s : UnitAddCircle) = z := by
    obtain ⟨s, hs, he⟩ := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := 0) ▸ mem_univ z
    exact ⟨s, ⟨hs.1, by simpa using hs.2.le⟩, he⟩
  obtain ⟨⟨z₁, z₂⟩, y⟩ := x
  obtain ⟨s₁, hs₁, rfl⟩ := hrep z₁
  obtain ⟨s₂, hs₂, rfl⟩ := hrep z₂
  have h₁ := (hpF.word (J := J) w).descend_eq t (s₁, s₂) y
  have h₂ := (hpG.word (J := J) w).descend_eq t (s₁, s₂) y
  rw [h₁, h₂]
  have hsub := congrFun (dampingAmbientWord_sub J hF hG w hw) (t, ((s₁, s₂), (y : Space)))
  rw [← hsub]
  refine h (hF.sub hG) _ ⟨ht, ⟨hs₁, hs₂⟩, ?_⟩ hB₀ (fun i hi ↦ hB t ht (s₁, s₂) ⟨hs₁, hs₂⟩ y i hi) w hw
  rw [mem_closedBall_zero_iff]
  exact (mem_sphere_zero_iff_norm.mp y.property).le

end NLW
