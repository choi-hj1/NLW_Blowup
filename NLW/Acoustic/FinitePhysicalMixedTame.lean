module

public import NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteNonlinearUniqueness
import NLW.Acoustic.ShiftedRotationBracket
import all NLW.Acoustic.FiniteTrialCoefficientJets

/-! # Mixed words in the finite physical system

Closed-slab representatives and ordered commutation identities for the finite
acoustic equations. With one spare continuous order, the commuted source has
a pointwise tame estimate and supplies the signed work in the moving-cutoff
energy inequality.
-/

public section

namespace NLW

open Filter Function Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

local instance finitePhysicalMixedTameCompactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem hasDerivWithinAt_Icc_of_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → E} (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt u (v t) (Icc a b) t := by
  let ext (s : ℝ) := v (projIcc a b hab s)
  have he : Continuous ext := hv.comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc (h := hab)))
    (fun s => (projIcc a b hab s).property)
  have heq (s : ℝ) (hs : s ∈ Icc a b) : ext s = v s := by
    simp only [ext, projIcc_of_mem hab hs]
  have hprim (s : ℝ) (hs : s ∈ Icc a b) : u a + (∫ r in a..s, ext r) = u s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hu.mono (Icc_subset_Icc_right hs.2)) (fun r hr => by
        rw [heq r ⟨hr.1.le, hr.2.le.trans hs.2⟩]
        exact hd r ⟨hr.1, hr.2.trans_le hs.2⟩) (he.intervalIntegrable _ _), add_sub_cancel]
  rw [← heq t ht]
  exact (((intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable a t)
    he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt).const_add (u a)).hasDerivWithinAt).congr
      (fun s hs => (hprim s hs).symm) (hprim t ht).symm

noncomputable local instance finitePhysicalMixedTamePointGroup : NormedAddCommGroup FiniteAcousticPoint := inferInstanceAs
  (NormedAddCommGroup (FiniteAcousticBackground × Vec))
noncomputable local instance finitePhysicalMixedTamePointSpace : NormedSpace ℝ FiniteAcousticPoint := inferInstanceAs
  (NormedSpace ℝ (FiniteAcousticBackground × Vec))
local instance finitePhysicalMixedTamePointDimension : FiniteDimensional ℝ FiniteAcousticPoint := inferInstanceAs
  (FiniteDimensional ℝ (FiniteAcousticBackground × Vec))

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
  (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
  (hF : ContDiff ℝ ∞ F)
  (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
    B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))

include hL hc F hF hB

/-- Proposition 4.6, Step 3 of the proof: mixed words have closed-slab time regularity up to the
available continuous spatial order. At the endpoints the time derivatives are within the slab. -/
theorem FiniteAcousticLocalEvolution.contDiffOn_words_Icc (hab : a < b)
    (n : ℕ) (w : List L) (hw : w.length + n ≤ k) : ContDiffOn ℝ n (G w) (Icc a b) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
    obtain ⟨f, hf, hV⟩ := hL.exists_smooth_word_velocity hc hk hBW
      (fun v => (hBWt v).continuous.continuousOn)
    let P (v : List L) (t : ℝ) := (BW v t).prodMk (G v t)
    have hP (v : List L) (j : ℕ) (hv : ContDiffOn ℝ j (G v) (Icc a b)) :
        ContDiffOn ℝ j (P v) (Icc a b) := (pairSections (E := FiniteAcousticBackground)
          (F := Vec)).contDiff.comp_contDiffOn
      (((hBWt v).of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffOn.prodMk hv)
    have hp₀ (v : List L) (hv : v.length ≤ k) := hP v 0 (contDiffOn_zero.mpr (hL.2.2.1 v hv))
    have hGs (t : ℝ) (ht : t ∈ Ioo a b) (v : List L) (hv : v.length < k) (j : L) (r : ℝ) (x : X) :
        HasDerivAt (fun s => G v t (flow J j s x)) (G (j :: v) t (flow J j r x)) r :=
      (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
        (hL.2.2.2.1 t (Ioo_subset_Icc_self ht) v hv j r)
    have htime (v : List L) (hv : v.length + 1 ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (G v) (sectionProlong hf P v t) t :=
      hasDerivAt_words_of_sectionProlong hf
        (fun u hu => (hp₀ u hu).continuousOn.mono Ioo_subset_Icc_self)
        (fun s hs u hu j r x => (hBWs s u j r x).prodMk (hGs s hs u hu j r x)) hGs
        (hV.mono Ioo_subset_Icc_self)
        (fun s hs => (hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)) v hv ht
    induction n generalizing w with
    | zero => exact contDiffOn_zero.mpr (hL.2.2.1 w (by omega))
    | succ n ih =>
      have hC := contDiffOn_sectionProlong hf w fun v hv => hP v n (ih v (by omega))
      have hD (t : ℝ) (ht : t ∈ Icc a b) :
          HasDerivWithinAt (G w) (sectionProlong hf P w t) (Icc a b) t :=
        hasDerivWithinAt_Icc_of_interior hab.le (hL.2.2.1 w (by omega)) hC.continuousOn
          (htime w (by omega)) ht
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      exact ⟨fun t ht => (hD t ht).differentiableWithinAt, by simp,
        hC.congr fun t ht => (hD t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩
  · have hn : n = 0 := by omega
    subst n
    exact contDiffOn_zero.mpr (hL.2.2.1 w (by omega))

/-- A scaled mixed word with one spare continuous spatial order supplies both differentiations and
both time-continuity hypotheses for the weighted energy lemma
`finiteAcousticDisk_commuted_weighted_energy`. The time derivative here is *unscaled*. -/
theorem FiniteAcousticLocalEvolution.scaled_mixed_word_regular (hab : a < b)
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) :
    let U (p : List L) (m : ℕ) (s : ℝ) := ε ^ (2 * n) • iteratedDerivWithin m (G p) (Icc a b) s
    ContinuousOn (U w n) (Icc a b) ∧ ContinuousOn (U w (n + 1)) (Icc a b) ∧
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => U w n s x) (U w (n + 1) t x) t) ∧
    ∀ t ∈ Ioo a b, ∀ j r x, HasDerivAt (fun s => U w n t (flow J j s x))
      (U (j :: w) n t (flow J j r x)) r := by
  intro U
  have hC := hL.contDiffOn_words_Icc hc F hF hB hab (n + 1) w (by omega)
  have he (p : List L) (m : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) :
      U p m s = ε ^ (2 * n) • iteratedDeriv m (G p) s := by
    have hn : Icc a b =ᶠ[𝓝 s] (univ : Set ℝ) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact iff_true_intro hr
    simp only [U, iteratedDerivWithin, iteratedDeriv,
      iteratedFDerivWithin_congr_set hn, iteratedFDerivWithin_univ]
  have hcont (m : ℕ) (hm : m ≤ n + 1) : ContinuousOn (U w m) (Icc a b) :=
    (hC.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Icc hab)).const_smul
      (ε ^ (2 * n))
  refine ⟨hcont n (Nat.le_succ n), hcont (n + 1) le_rfl, ?_, ?_⟩
  · intro t ht x
    have hd := hasDerivAt_iteratedDeriv_Ioo ht (by
      simpa only [Nat.cast_succ] using hL.contDiffOn_words hc F hF hB (n + 1) w (by omega))
    rw [he w (n + 1) t ht]
    exact ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt t
      (hd.fun_const_smul (ε ^ (2 * n)))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact congrArg (fun z : C(X, Vec) => z x) (he w n s hs))
  · intro t ht j r x
    rw [he (j :: w) n t ht, show U w n t = _ from he w n t ht]
    exact hL.hasDerivAt_scaled_time_word_flow hc F hF hB n w hw ht j r x

end Evolution

/-- A missing spatial generator denotes the time letter. -/
abbrev AcousticMixedLetter := Option L

local notation "MixedLetter" => AcousticMixedLetter

private def mixedTime : List MixedLetter → ℕ
  | [] => 0
  | none :: w => mixedTime w + 1
  | some _ :: w => mixedTime w

private def mixedSpace (w : List MixedLetter) : List L := w.filterMap id

private theorem mixed_order (w : List MixedLetter) : (mixedSpace w).length + mixedTime w = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j <;> simp only [mixedSpace, List.filterMap_cons, id_eq, mixedTime,
      List.length_cons] at ih ⊢ <;> omega

/-- Evaluate an ordered word by moving its scaled time letters to the front. -/
noncomputable def finiteAcousticMixedJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (P : List L → ℝ → C(X, E)) (w : List MixedLetter) (t : ℝ) (x : X) : E :=
  σ ^ mixedTime w • iteratedDeriv (mixedTime w) (P (mixedSpace w)) t x

local notation "mixedJet" => finiteAcousticMixedJet

private theorem mixedJet_nil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (P : List L → ℝ → C(X, E)) (t : ℝ) (x : X) :
    mixedJet σ P [] t x = P [] t x := by
  simp [finiteAcousticMixedJet, mixedSpace, mixedTime]

private noncomputable def mixedCurve (σ J : ℝ) (j : MixedLetter) (t : ℝ) (x : X) (r : ℝ) : ℝ × X :=
  match j with
  | none => (t + σ * r, x)
  | some l => (t, flow J l r x)

private theorem mixedCurve_zero (σ J : ℝ) (j : MixedLetter) (t : ℝ) (x : X) :
    mixedCurve σ J j t x 0 = (t, x) := by
  cases j <;> simp [mixedCurve, finiteAcousticTangentialFlow_zero]

private theorem mixedCurve_eventually {σ J a b t : ℝ} (ht : t ∈ Ioo a b)
    (j : MixedLetter) (x : X) : ∀ᶠ r in 𝓝 0, (mixedCurve σ J j t x r).1 ∈ Ioo a b := by
  cases j with
  | none =>
    have h : Continuous (fun r : ℝ => t + σ * r) := continuous_const.add (continuous_const.mul continuous_id)
    exact h.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using ht))
  | some l => exact Eventually.of_forall fun _ => ht

private theorem hasDerivAt_mixedJet_flow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b J : ℝ} {k : ℕ}
    {P : List L → ℝ → C(X, E)}
    (hP : ∀ n w, w.length + n ≤ k → ContDiffOn ℝ n (P w) (Ioo a b))
    (hPs : ∀ t ∈ Ioo a b, ∀ w, w.length < k → ∀ j r x,
      HasDerivAt (fun s => P w t (flow J j s x)) (P (j :: w) t (flow J j r x)) r)
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b)
    (j : L) (r : ℝ) (x : X) :
    HasDerivAt (fun s => iteratedDeriv n (P w) t (flow J j s x))
      (iteratedDeriv n (P (j :: w)) t (flow J j r x)) r := by
  induction n generalizing t x r with
  | zero => simpa only [iteratedDeriv_zero] using hPs t ht w (by omega) j r x
  | succ n ih =>
    apply flow_hasDerivAt_of_timeDeriv (continuous_finiteAcousticTangentialFlow J j)
      (u := iteratedDeriv n (P w)) (w := iteratedDeriv n (P (j :: w)))
    · exact hasDerivAt_iteratedDeriv_Ioo ht (by simpa only [Nat.cast_succ] using hP (n + 1) w (by omega))
    · exact hasDerivAt_iteratedDeriv_Ioo ht (by
        simpa only [Nat.cast_succ] using hP (n + 1) (j :: w) (by simp only [List.length_cons]; omega))
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact fun y p => ih (by omega) hs p y

private theorem hasDerivAt_mixedJet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b J σ : ℝ} {k : ℕ}
    {P : List L → ℝ → C(X, E)}
    (hP : ∀ n w, w.length + n ≤ k → ContDiffOn ℝ n (P w) (Ioo a b))
    (hPs : ∀ t ∈ Ioo a b, ∀ w, w.length < k → ∀ j r x,
      HasDerivAt (fun s => P w t (flow J j s x)) (P (j :: w) t (flow J j r x)) r)
    (w : List MixedLetter) (hw : w.length < k) (j : MixedLetter) {t : ℝ} (ht : t ∈ Ioo a b)
    (x : X) : HasDerivAt (fun r => mixedJet σ P w (mixedCurve σ J j t x r).1
      (mixedCurve σ J j t x r).2) (mixedJet σ P (j :: w) t x) 0 := by
  have ho := mixed_order w
  cases j with
  | none =>
    have hd := hasDerivAt_iteratedDeriv_Ioo (n := mixedTime w) ht (by
      simpa only [Nat.cast_succ] using hP (mixedTime w + 1) (mixedSpace w) (by omega))
    have hv := (ContinuousMap.evalCLM ℝ x : C(X, E) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t hd
    have hr : HasDerivAt (fun r : ℝ => t + σ * r) σ 0 := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add t)
    rw [← show t + σ * 0 = t by simp] at hv
    have hh := (hv.fun_const_smul (σ ^ mixedTime w)).scomp 0 hr
    change HasDerivAt (fun r : ℝ => σ ^ mixedTime w •
      iteratedDeriv (mixedTime w) (P (mixedSpace w)) (t + σ * r) x)
      (σ ^ (mixedTime w + 1) • iteratedDeriv (mixedTime w + 1) (P (mixedSpace w)) t x) 0
    simpa only [zero_mul, mul_zero, add_zero, pow_succ, smul_smul, mul_comm σ,
      Function.comp_def, ContinuousMap.evalCLM_apply] using hh
  | some j =>
    have hd := hasDerivAt_mixedJet_flow hP hPs (mixedTime w) (mixedSpace w) (by omega) ht j 0 x
    simpa only [mixedCurve, finiteAcousticMixedJet, mixedTime, mixedSpace, List.filterMap_cons, id_eq,
      finiteAcousticTangentialFlow_zero, ContinuousMap.coe_id] using hd.fun_const_smul (σ ^ mixedTime w)

private theorem hasDerivAt_mixed_mulVec {A : ℝ → Mat} {u : ℝ → Vec} {A' : Mat} {u' : Vec}
    {r : ℝ} (hA : HasDerivAt A A' r) (hu : HasDerivAt u u' r) :
    HasDerivAt (fun s => Matrix.of (A s) *ᵥ u s)
      (Matrix.of A' *ᵥ u r + Matrix.of (A r) *ᵥ u') r := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul
    (hasDerivAt_pi.mp hu j))

private theorem hasDerivAt_mixed_list_sum {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : List ι} {f : ι → ℝ → E} {v : ι → E} {s : ℝ}
    (h : ∀ i ∈ l, HasDerivAt (f i) (v i) s) :
    HasDerivAt (fun r => (l.map fun i => f i r).sum) (l.map v).sum s := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    exact (h i List.mem_cons_self).fun_add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Pointwise sections indexed by mixed words. -/
abbrev AcousticJet (E : Type) := List MixedLetter → ℝ → X → E

local notation "Jet" => AcousticJet

/-- Each letter acts on the left by differentiation along its flow. -/
def HasMixedJets (σ J a b : ℝ) (k : ℕ) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Jet E) : Prop :=
  ∀ w, w.length < k → ∀ j t, t ∈ Ioo a b → ∀ x,
    HasDerivAt (fun r => P w (mixedCurve σ J j t x r).1 (mixedCurve σ J j t x r).2)
      (P (j :: w) t x) 0

private noncomputable def productJet (A : Jet Mat) (u : Jet Vec) : Jet Vec :=
  fun w t x => ((graphWordSplits w).map fun p => Matrix.of (A p.1 t x) *ᵥ u p.2 t x).sum

private theorem productJet_nil (A : Jet Mat) (u : Jet Vec) (t : ℝ) (x : X) :
    productJet A u [] t x = Matrix.of (A [] t x) *ᵥ u [] t x := by
  simp [productJet, graphWordSplits]

private theorem HasMixedJets.product {σ J a b : ℝ} {k : ℕ} {A : Jet Mat} {u : Jet Vec}
    (hA : HasMixedJets σ J a b k A) (hu : HasMixedJets σ J a b k u) :
    HasMixedJets σ J a b k (productJet A u) := by
  intro w hw j t ht x
  have h := hasDerivAt_mixed_list_sum (l := graphWordSplits w) (fun p hp => by
    have hlen := graphWordSplits_length hp
    exact hasDerivAt_mixed_mulVec (hA p.1 (by omega) j t ht x) (hu p.2 (by omega) j t ht x))
  simpa only [productJet, graphWordSplits, List.map_append, List.map_map, Function.comp_def,
    List.sum_append, List.sum_map_add, mixedCurve_zero] using h

private theorem HasMixedJets.appendLetter {σ J a b : ℝ} {k : ℕ} {u : Jet Vec}
    (hu : HasMixedJets σ J a b (k + 1) u) (i : MixedLetter) :
    HasMixedJets σ J a b k (fun w => u (w ++ [i])) := by
  intro w hw j t ht x
  exact hu (w ++ [i]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    j t ht x

private theorem HasMixedJets.eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ J a b : ℝ} {k : ℕ} {u : Jet E}
    (hu : HasMixedJets σ J a b k u) (h₀ : ∀ t ∈ Ioo a b, ∀ x, u [] t x = 0)
    (w : List MixedLetter) (hw : w.length ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
    u w t x = 0 := by
  induction w generalizing t x with
  | nil => exact h₀ t ht x
  | cons j w ih =>
    have hw' : w.length < k := by simp only [List.length_cons] at hw; omega
    apply (hu w hw' j t ht x).unique
    apply (hasDerivAt_const (x := (0 : ℝ)) (0 : E)).congr_of_eventuallyEq
    filter_upwards [mixedCurve_eventually (σ := σ) (J := J) ht j x] with r hr
    exact ih hw'.le _ hr _

private noncomputable def productTail (A : Jet Mat) (u : Jet Vec) : Jet Vec :=
  fun w t x => ((graphWordCoefficientSplits w).map fun p => Matrix.of (A p.1 t x) *ᵥ u p.2 t x).sum

private theorem productJet_eq_head_add_tail (A : Jet Mat) (u : Jet Vec) (w : List MixedLetter)
    (t : ℝ) (x : X) : productJet A u w t x = Matrix.of (A [] t x) *ᵥ u w t x + productTail A u w t x := by
  have hsplit (p : List MixedLetter) : graphWordSplits p = graphWordCoefficientSplits p ++ [([], p)] := by
    induction p with
    | nil => rfl
    | cons j p ih =>
      simp only [graphWordSplits, graphWordCoefficientSplits]
      rw [show (graphWordSplits p).map (fun q => (q.1, j :: q.2)) =
        (graphWordCoefficientSplits p).map (fun q => (q.1, j :: q.2)) ++ [([], j :: p)] by
        simp only [ih, List.map_append, List.map_cons, List.map_nil], List.append_assoc]
  simp only [productJet, productTail, hsplit w, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_comm _ _

/-- The commuted source: coefficient product-rule tails and the correction
from moving the spatial flux generator through the word. -/
noncomputable def finiteAcousticMixedSource (A R : Jet Mat) (S : L → Jet Mat) (f u : Jet Vec)
    (w : List MixedLetter) (t : ℝ) (x : X) : Vec :=
  f w t x + productTail R u w t x - productTail A (fun p => u (p ++ [none])) w t x -
    (∑ j, productTail (S j) (fun p => u (p ++ [some j])) w t x) +
    ∑ j, Matrix.of (S j [] t x) *ᵥ (u (some j :: w) t x - u (w ++ [some j]) t x)

local notation "mixedSource" => finiteAcousticMixedSource

private theorem mixed_equation_of_jets {σ J a b : ℝ} {k : ℕ}
    {A R : Jet Mat} {S : L → Jet Mat} {f u : Jet Vec}
    (hA : HasMixedJets σ J a b k A) (hR : HasMixedJets σ J a b k R)
    (hS : ∀ j, HasMixedJets σ J a b k (S j)) (hf : HasMixedJets σ J a b k f)
    (hu : HasMixedJets σ J a b (k + 1) u)
    (he : ∀ t ∈ Ioo a b, ∀ x,
      Matrix.of (A [] t x) *ᵥ u [none] t x + (∑ j, Matrix.of (S j [] t x) *ᵥ u [some j] t x) =
        Matrix.of (R [] t x) *ᵥ u [] t x + f [] t x)
    (w : List MixedLetter) (hw : w.length ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
    Matrix.of (A [] t x) *ᵥ u (w ++ [none]) t x +
      (∑ j, Matrix.of (S j [] t x) *ᵥ u (some j :: w) t x) =
      Matrix.of (R [] t x) *ᵥ u w t x + mixedSource A R S f u w t x := by
  let m := productJet A (fun p => u (p ++ [none]))
  let s (j : L) := productJet (S j) (fun p => u (p ++ [some j]))
  let q := productJet R u
  let d : Jet Vec := fun p y z => m p y z + (∑ j, s j p y z) - (q p y z + f p y z)
  have hd : HasMixedJets σ J a b k d := by
    intro p hp i y hy z
    exact (((hA.product (hu.appendLetter none)) p hp i y hy z).fun_add
      (HasDerivAt.fun_sum fun j _ => ((hS j).product (hu.appendLetter (some j))) p hp i y hy z)).fun_sub
      (((hR.product (fun p hp => hu p (by omega))) p hp i y hy z).fun_add (hf p hp i y hy z))
  have hzero (y : ℝ) (hy : y ∈ Ioo a b) (z : X) : d [] y z = 0 := by
    simpa only [d, m, s, q, productJet_nil, List.nil_append, sub_eq_zero] using he y hy z
  have hz := hd.eq_zero hzero w hw t ht x
  simp only [d, m, s, q, productJet_eq_head_add_tail, Finset.sum_add_distrib] at hz
  simp only [finiteAcousticMixedSource, Matrix.mulVec_sub, Finset.sum_sub_distrib]
  apply eq_of_sub_eq_zero
  calc
    _ = Matrix.of (A [] t x) *ᵥ u (w ++ [none]) t x +
        productTail A (fun p => u (p ++ [none])) w t x +
        ((∑ j, Matrix.of (S j [] t x) *ᵥ u (w ++ [some j]) t x) +
          ∑ j, productTail (S j) (fun p => u (p ++ [some j])) w t x) -
        (Matrix.of (R [] t x) *ᵥ u w t x + productTail R u w t x + f w t x) := by abel
    _ = 0 := hz

private theorem mixedSpace_append (p q : List MixedLetter) :
    mixedSpace (p ++ q) = mixedSpace p ++ mixedSpace q := List.filterMap_append

private theorem mixedTime_append (p q : List MixedLetter) :
    mixedTime (p ++ q) = mixedTime p + mixedTime q := by
  induction p with
  | nil => simp [mixedTime]
  | cons j p ih =>
    cases j with
    | none => simp only [List.cons_append, mixedTime, ih]; omega
    | some _ => simp only [List.cons_append, mixedTime, ih]

private theorem mixed_normal_form (n : ℕ) (w : List L) :
    mixedTime (List.replicate n none ++ w.map some) = n ∧
      mixedSpace (List.replicate n none ++ w.map some) = w := by
  induction n with
  | zero =>
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons j w ih => exact ⟨ih.1, congrArg (j :: ·) ih.2⟩
  | succ n ih => exact ⟨congrArg (· + 1) ih.1, ih.2⟩

section Equation

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
  (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
  (hF : ContDiff ℝ ∞ F)
  (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
    B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))

include hL hc F hF hB

private theorem FiniteAcousticLocalEvolution.exists_mixed_coefficient_jets :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    ∃ (A R : Jet Mat) (S : L → Jet Mat) (f : Jet Vec),
      HasMixedJets 1 J a b k A ∧ HasMixedJets 1 J a b k R ∧
      (∀ j, HasMixedJets 1 J a b k (S j)) ∧ HasMixedJets 1 J a b k f ∧
      ∀ t ∈ Icc a b, ∀ x, (A [] t x, (fun j => S j [] t x), R [] t x, f [] t x) =
        ((C t).1 x, (fun j => finiteAcousticGeneratorFlux Ω (C t).2.1 j x), (C t).2.2.1 x, (C t).2.2.2 x) := by
  intro C
  obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
  let P (v : List L) (t : ℝ) := (BW v t).prodMk (G v t)
  have hP (n : ℕ) (v : List L) (hv : v.length + n ≤ k) : ContDiffOn ℝ n (P v) (Ioo a b) :=
    (pairSections (E := FiniteAcousticBackground) (F := Vec)).contDiff.comp_contDiffOn
      (((hBWt v).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn.prodMk
      (hL.contDiffOn_words hc F hF hB n v hv))
  have hPs (t : ℝ) (ht : t ∈ Ioo a b) (v : List L) (hv : v.length < k) (j : L) (r : ℝ) (x : X) :
      HasDerivAt (fun s => P v t (flow J j s x)) (P (j :: v) t (flow J j r x)) r :=
    (hBWs t v j r x).prodMk ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
      (hL.2.2.2.1 t (Ioo_subset_Icc_self ht) v hv j r))
  let I := Icc a b
  let p (q : I × X) := P [] q.1 q.2
  have hp : Continuous p :=
    ((continuousOn_iff_continuous_domRestrict.mp (pairSections.continuous.comp_continuousOn
      ((hBWt []).continuous.continuousOn.prodMk (hL.2.2.1 [] (Nat.zero_le k))))).comp continuous_fst).eval
        continuous_snd
  have hpdom (t : I) (x : X) : p (t, x) ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
    change (BW [] t x, G [] t x) ∈ _
    rw [hBW]
    exact ((hL.2.2.2.2 t t.property).2 x).1
  obtain ⟨N, _, hN, C₀, hC₀, he⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) (isCompact_range hp)
    (show range p ⊆ _ from fun _ ⟨⟨t, x⟩, e⟩ => e ▸ hpdom t x)
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  let Q := expandAcousticPointCoefficients Ω ∘ C₀
  have hExpand : ContDiff ℝ ∞ (expandAcousticPointCoefficients Ω) := by
    refine contDiff_fst.prodMk ((contDiff_pi.mpr ?_).prodMk contDiff_snd.snd)
    intro j
    rcases j with j | j
    · fin_cases j
      · change ContDiff ℝ ∞ (fun C : Coefficients => finiteAcousticGeneratorFlux Ω C.2.1 (.inl 0))
        simpa only [finiteAcousticGeneratorFlux_inl_zero] using
          ((contDiff_pi.mp contDiff_snd.fst) 0 :
            ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 0)).const_smul Ω.1
      · change ContDiff ℝ ∞ (fun C : Coefficients => finiteAcousticGeneratorFlux Ω C.2.1 (.inl 1))
        simpa only [finiteAcousticGeneratorFlux_inl_one] using
          ((contDiff_pi.mp contDiff_snd.fst) 0 :
            ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 0)).const_smul Ω.2
    · simpa only [finiteAcousticGeneratorFlux_inr] using
        ((contDiff_pi.mp contDiff_snd.fst) j.succ : ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 j.succ))
  have hQ : ContDiff ℝ ∞ Q := hExpand.comp hC₀
  have mk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {φ : FiniteAcousticPoint → E} (hφ : ContDiff ℝ ∞ φ) :
      HasMixedJets 1 J a b k (mixedJet 1 (sectionProlong (d := 0)
        (f := fun q => φ (q (wordIndex [] (Nat.zero_le 0)))) (hφ.comp (contDiff_apply ℝ _ _)) P)) := by
    let φ₀ : WordJet FiniteAcousticPoint 0 → E := fun q => φ (q (wordIndex [] (Nat.zero_le 0)))
    have hφ₀ : ContDiff ℝ ∞ φ₀ := hφ.comp (contDiff_apply ℝ _ _)
    exact fun w hw j t ht x => hasDerivAt_mixedJet
      (fun n v hv => contDiffOn_sectionProlong hφ₀ v fun u hu => hP n u (by omega))
      (fun s hs v hv i r y => hasDerivAt_sectionProlong_flow hφ₀ v i r y
        fun u hu => hPs s hs u (by omega) i r y) w hw j ht x
  refine ⟨_, _, _, _, mk hQ.fst, mk hQ.snd.snd.fst, fun j => mk ((contDiff_pi.mp hQ.snd.fst) j),
    mk hQ.snd.snd.snd, ?_⟩
  intro t ht x
  simp only [mixedJet_nil]
  change Q (P [] t x) = _
  have hpt : P [] t x = p (⟨t, ht⟩, x) := rfl
  change expandAcousticPointCoefficients Ω (C₀ (P [] t x)) = _
  have hmem : P [] t x ∈ range p := by
    rw [hpt]
    exact mem_range_self ((⟨t, ht⟩ : I), x)
  rw [he (hN hmem)]
  have hdom (y : X) : ((B t).prodMk (G [] t)) y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    ((hL.2.2.2.2 t ht).2 y).1
  rw [show P [] t x = ((B t).prodMk (G [] t)) x by simp only [P, hBW],
    ← finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _ hdom x]
  exact expandAcousticPointCoefficients_readback Ω (C t) x

/-- Section 4.4, (4.29): the exact symmetric principal equation for a scaled time derivative of an
ordered spatial word, with one spare continuous order. Its source is furnished by the product-rule
tails and the spatial reordering correction. This identity does not estimate that correction. -/
theorem FiniteAcousticLocalEvolution.exists_mixed_commuted_source
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : L) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    let U (p : List L) (m : ℕ) (t : ℝ) := ε ^ (2 * n) • iteratedDeriv m (G p) t
    ∃ (A R : Jet Mat) (T : L → Jet Mat) (F₁ : Jet Vec) (f : ℝ → C(X, Vec)),
      HasMixedJets 1 J a b k A ∧ HasMixedJets 1 J a b k R ∧
      (∀ j, HasMixedJets 1 J a b k (T j)) ∧ HasMixedJets 1 J a b k F₁ ∧
      (∀ t ∈ Icc a b, ∀ x, (A [] t x, (fun j => T j [] t x), R [] t x, F₁ [] t x) =
        ((C t).1 x, (fun j => S j t x), (C t).2.2.1 x, (C t).2.2.2 x)) ∧
      ∀ t ∈ Ioo a b, ∀ x,
        f t x = ε ^ (2 * n) • mixedSource A R T F₁ (mixedJet 1 G)
          (List.replicate n none ++ w.map some) t x ∧
        Matrix.of ((C t).1 x) *ᵥ U w (n + 1) t x + (∑ j, Matrix.of (S j t x) *ᵥ U (j :: w) n t x) =
          Matrix.of ((C t).2.2.1 x) *ᵥ U w n t x + f t x := by
  intro C S U
  obtain ⟨A, R, T, f, hA, hR, hT, hf, hread⟩ := hL.exists_mixed_coefficient_jets hc F hF hB
  let u := mixedJet 1 G
  have hu : HasMixedJets 1 J a b k u := fun p hp j t ht x => hasDerivAt_mixedJet
    (hL.contDiffOn_words hc F hF hB)
    (fun s hs v hv i r y => (ContinuousMap.evalCLM ℝ y : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
      (hL.2.2.2.1 s (Ioo_subset_Icc_self hs) v hv i r)) p hp j ht x
  have hbase (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      Matrix.of (A [] t x) *ᵥ u [none] t x + (∑ j, Matrix.of (T j [] t x) *ᵥ u [some j] t x) =
        Matrix.of (R [] t x) *ᵥ u [] t x + f [] t x := by
    have e := hread t (Ioo_subset_Icc_self ht) x
    have hv := ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    have h := ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 x).2.2
    rw [sum_physicalFlux_eq_generator] at h
    have ea : A [] t x = (C t).1 x := congrArg Prod.fst e
    have er : R [] t x = (C t).2.2.1 x := congrArg (fun z => z.2.2.1) e
    have ef : f [] t x = (C t).2.2.2 x := congrArg (fun z => z.2.2.2) e
    have et (j : L) : T j [] t x = S j t x := congrFun (congrArg (fun z => z.2.1) e) j
    rw [ea, er, ef]
    simp_rw [et]
    simpa only [u, finiteAcousticMixedJet, mixedTime, mixedSpace, List.filterMap_cons, List.filterMap_nil,
      id_eq, one_pow, one_smul, zero_add, iteratedDeriv_one, iteratedDeriv_zero, hv] using h
  let p := List.replicate n (none : MixedLetter) ++ w.map some
  have hp : p.length + 1 ≤ k := by simp only [p, List.length_append, List.length_replicate, List.length_map]; omega
  have hp' := mixed_normal_form n w
  change mixedTime p = n ∧ mixedSpace p = w at hp'
  let source (t : ℝ) : X → Vec := fun x =>
    Matrix.of ((C t).1 x) *ᵥ U w (n + 1) t x + (∑ j, Matrix.of (S j t x) *ᵥ U (j :: w) n t x) -
      Matrix.of ((C t).2.2.1 x) *ᵥ U w n t x
  have hsource (t : ℝ) : Continuous (source t) := by
    dsimp only [source]
    fun_prop
  refine ⟨A, R, T, f, fun t => ⟨source t, hsource t⟩, hA, hR, hT, hf, hread, ?_⟩
  intro t ht x
  have eq := mixed_equation_of_jets
    (fun q hq => hA q (by omega)) (fun q hq => hR q (by omega))
    (fun j q hq => hT j q (by omega)) (fun q hq => hf q (by omega))
    (k := k - 1) (fun q hq => hu q (by omega)) hbase p (by omega) t ht x
  have e := hread t (Ioo_subset_Icc_self ht) x
  have ea : A [] t x = (C t).1 x := congrArg Prod.fst e
  have er : R [] t x = (C t).2.2.1 x := congrArg (fun z => z.2.2.1) e
  have et (j : L) : T j [] t x = S j t x := congrFun (congrArg (fun z => z.2.1) e) j
  rw [ea, er] at eq
  simp_rw [et] at eq
  have ht₁ : mixedTime (p ++ [none]) = n + 1 := by rw [mixedTime_append, hp'.1]; rfl
  have hs₁ : mixedSpace (p ++ [none]) = w := by rw [mixedSpace_append, hp'.2]; exact List.append_nil _
  have hs₂ (j : L) : mixedSpace (some j :: p) = j :: w := congrArg (j :: ·) hp'.2
  have ht₂ (j : L) : mixedTime (some j :: p) = n := hp'.1
  have e' := congrArg (fun z : Vec => ε ^ (2 * n) • z) eq
  have estate : Matrix.of ((C t).1 x) *ᵥ U w (n + 1) t x +
      (∑ j, Matrix.of (S j t x) *ᵥ U (j :: w) n t x) =
      Matrix.of ((C t).2.2.1 x) *ᵥ U w n t x + ε ^ (2 * n) • mixedSource A R T f u p t x := by
    simpa only [u, U, finiteAcousticMixedJet, hp'.1, hp'.2, ht₁, hs₁, ht₂, hs₂, one_pow, one_smul,
      smul_add, Finset.smul_sum, Matrix.mulVec_smul, smul_apply] using e'
  have es : source t x = ε ^ (2 * n) • mixedSource A R T f u p t x := by
    dsimp only [source]
    rw [estate, add_sub_cancel_left]
  change source t x = _ ∧ _ = _ + source t x
  exact ⟨es, es.symm ▸ estate⟩

/-- Proposition 4.6, Step 3 of the proof: all the analytic inputs of the moving-cutoff lemma for a
continuous mixed word with one spare order come from the finite evolution. The geometry and the
normal-speed condition are unchanged by commutation. The source work is retained with its sign. -/
theorem FiniteAcousticLocalEvolution.mixed_word_weighted_energy (hab : a < b)
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k)
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : L → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r => height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} {β : L → X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hβ : ∀ j, Continuous (β j))
    (hρd : ∀ j s x, HasDerivAt (fun r => ρ (flow J j r x))
      (ρ (flow J j s x) * β j (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : L) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    let u (t : ℝ) := ε ^ (2 * n) • iteratedDerivWithin n (G w) (Icc a b) t
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z : Vec,
      ∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z ≤
        deriv H t * finiteAcousticDiskDensity ((C t).1 x) z) →
    ∃ (At : ℝ → C(X, Mat)) (Sx : L → ℝ → C(X, Mat)) (f : ℝ → C(X, Vec)),
      (∀ t ∈ Ioo a b, ∀ x,
        Matrix.of ((C t).1 x) *ᵥ (ε ^ (2 * n) • iteratedDeriv (n + 1) (G w) t x) +
          (∑ j, Matrix.of (S j t x) *ᵥ (ε ^ (2 * n) • iteratedDeriv n (G (j :: w)) t x)) =
        Matrix.of ((C t).2.2.1 x) *ᵥ (ε ^ (2 * n) • iteratedDeriv n (G w) t x) + f t x) ∧
      ∀ N t, t ∈ Ioo a b →
        let χ := finiteAcousticDiskCutoff N H height
        let E := fun s => ∫ x, χ s x * (ρ x * finiteAcousticDiskDensity ((C s).1 x) (u s x))
          ∂outerTransverseMeasure
        HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, χ t x * (ρ x *
          (finiteAcousticDiskDensity (At t x) (u t x) +
            (∑ j, (finiteAcousticDiskDensity (Sx j t x) (u t x) +
              β j x * finiteAcousticDiskDensity (S j t x) (u t x))) +
            2 * finiteAcousticDiskDensity ((C t).2.2.1 x) (u t x) + 2 * (u t x ⬝ᵥ f t x)))
          ∂outerTransverseMeasure := by
  intro C S u hspeed
  obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
  have hBc : ContDiff ℝ 1 B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le (by simp)
  obtain ⟨At, Sx, _, _, hAc, hAtc, hAd, hSx, _⟩ := hL.exists_disk_coefficient_bounds
    (by omega) hBc (Bx := fun j => BW [j]) (fun j => (hBWt [j]).continuous.continuousOn)
    (fun t _ j s x => by simpa only [← hBW] using hBWs t [] j s x)
  obtain ⟨_, _, _, _, f, _, _, _, _, _, he⟩ := hL.exists_mixed_commuted_source hc F hF hB n w hw
  let U (p : List L) (m : ℕ) (s : ℝ) := ε ^ (2 * n) • iteratedDerivWithin m (G p) (Icc a b) s
  obtain ⟨hu, hv, hud, hux⟩ := hL.scaled_mixed_word_regular hc F hF hB hab n w hw
  have heb (p : List L) (m : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) :
      U p m s = ε ^ (2 * n) • iteratedDeriv m (G p) s := by
    have hn : Icc a b =ᶠ[𝓝 s] (univ : Set ℝ) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact iff_true_intro hr
    simp only [U, iteratedDerivWithin, iteratedDeriv,
      iteratedFDerivWithin_congr_set hn, iteratedFDerivWithin_univ]
  have hsym (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      (Matrix.of ((C t).1 x)).IsSymm ∧ ∀ j, (Matrix.of (S j t x)).IsSymm := by
    have hp := finite_point_coefficients_symmetric mode ε α ℓ δ γ (B t x, G [] t x)
    have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ ((B t).prodMk (G [] t))
      (fun y => ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
    refine ⟨?_, disk_generator_symmetric (C := C t) (Ω := Ω) (x := x) fun j => ?_⟩
    · exact (show (C t).1 x = _ from congrArg Prod.fst eq) ▸ hp.1
    · exact (show (C t).2.1 j x = _ from congrArg (fun z : Coefficients => z.2.1 j) eq) ▸ hp.2 j
  refine ⟨At, Sx, f, fun t ht x => (he t ht x).2, fun N t ht => finiteAcousticDisk_commuted_weighted_energy hH hh hhx hflow
    hρ hρn hβ hρd (A := fun s => (C s).1) (S := S) (R := fun s => (C s).2.2.1)
    (u := u) (v := U w (n + 1)) (ux := fun j => U (j :: w) n) (f := f)
    hAc hAtc hu hv hAd hud hSx hux hsym ?_ hspeed N ht⟩
  intro s hs x
  change Matrix.of ((C s).1 x) *ᵥ U w (n + 1) s x + (∑ j, Matrix.of (S j s x) *ᵥ U (j :: w) n s x) =
    Matrix.of ((C s).2.2.1 x) *ᵥ U w n s x + f s x
  simp_rw [heb _ _ s hs]
  exact (he s hs x).2

end Equation

local notation "H₂" => L2Array (Fin 6) outerTransverseMeasure
local notation "βrot" => fun J => shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J)

/-- Ordered expansion of the commutator of one spatial generator and a spatial word. -/
noncomputable def spatialReorder {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (J : ℝ) (z : List L → E) (j : L) : List L → E
  | [] => 0
  | i :: w => spatialReorder J (fun p => z (i :: p)) j w + ∑ l, βrot J j i l • z (l :: w)

private theorem spatialReorder_congr {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (J : ℝ) (j : L) (w : List L) {u v : List L → E} (h : ∀ p, p.length = w.length → u p = v p) :
    spatialReorder J u j w = spatialReorder J v j w := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih =>
    simp only [spatialReorder]
    congr 1
    · exact ih (fun p hp => h (i :: p) (by simp [hp]))
    · exact Finset.sum_congr rfl fun l _ => congrArg (_ • ·) (h (l :: w) rfl)

private theorem map_spatialReorder {E E' : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] (J : ℝ) (z : List L → E) (j : L) (w : List L)
    (T : E →ₗ[ℝ] E') : T (spatialReorder J z j w) = spatialReorder J (T ∘ z) j w := by
  induction w generalizing z with
  | nil => exact map_zero T
  | cons i w ih => simp only [spatialReorder, map_add, map_sum, map_smul, ih, Function.comp_def]

private theorem spatial_reorder_trial (N : ℕ) (J : ℝ) (u : shiftedAcousticTrial N) (j : L) (w : List L) :
    let W (p : List L) := graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p u
    W (j :: w) = W (w ++ [j]) + spatialReorder J W j w := by
  intro W
  let D := shiftedAcousticTrialTangentialDeriv N J
  have hW (i : L) (p : List L) : W (i :: p) = D i (W p) := rfl
  induction w with
  | nil => simp only [List.nil_append, spatialReorder, add_zero]
  | cons i w ih =>
    rw [hW j, hW i, shiftedAcousticTrialTangentialDeriv_bracket, ← hW j, ih, map_add]
    simp only [spatialReorder, List.cons_append, hW, ← add_assoc]
    have hmap : D i (spatialReorder J W j w) = spatialReorder J (fun p => D i (W p)) j w :=
      map_spatialReorder J W j w (D i).toLinearMap
    change D i (W (w ++ [j])) + D i (spatialReorder J W j w) + _ = _
    rw [hmap]

/-- Proposition 4.6, Step 3 of the proof: the difference between a prefixed and an appended flux
generator is a linear combination of words of the original order. The identity is transferred from
spectral projections, so no joint smoothness assumption on the solution is needed. -/
theorem FiniteAcousticLocalEvolution.spatial_word_reorder
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {t : ℝ} (ht : t ∈ Icc a b) (j : L) (w : List L) (hw : w.length + 1 ≤ k) :
    G (j :: w) t = G (w ++ [j]) t + spatialReorder J (fun p => G p t) j w := by
  let z (p : List L) := shiftedAcousticArrayToL2 (G p t)
  have hproj (N : ℕ) (p : List L) (hp : p.length ≤ k) :
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p
        ((shiftedAcousticTrial N).orthogonalProjectionOnto (z [])) : H₂) =
      (shiftedAcousticTrial N).starProjection (z p) :=
    graphTangentialWord_shiftedAcoustic_initialTrace N (hL.hasShiftedAcousticTangentialWord ht p hp)
  have hN (N : ℕ) : (shiftedAcousticTrial N).starProjection (z (j :: w)) =
      (shiftedAcousticTrial N).starProjection (z (w ++ [j])) +
      (shiftedAcousticTrial N).starProjection (spatialReorder J z j w) := by
    have h := congrArg ((shiftedAcousticTrial N).subtypeL : shiftedAcousticTrial N →L[ℝ] H₂)
      (spatial_reorder_trial N J ((shiftedAcousticTrial N).orthogonalProjectionOnto (z [])) j w)
    let T := (shiftedAcousticTrial N).subtypeL
    let q := (shiftedAcousticTrial N).orthogonalProjectionOnto (z [])
    let W (p : List L) := graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p q
    change T (W (j :: w)) = T (W (w ++ [j]) + spatialReorder J W j w) at h
    have hmap : T (spatialReorder J W j w) = spatialReorder J (T ∘ W) j w :=
      map_spatialReorder J W j w T.toLinearMap
    rw [map_add, hmap] at h
    change _ = _ + spatialReorder J (fun p => (graphTangentialWord
      (shiftedAcousticTrialTangentialDeriv N J) p ((shiftedAcousticTrial N).orthogonalProjectionOnto (z [])) : H₂)) j w at h
    have hs (p : List L) (hp : p.length ≤ k) : T (W p) =
        (shiftedAcousticTrial N).starProjection (z p) := hproj N p hp
    rw [hs (j :: w) hw, hs (w ++ [j]) (by simpa using hw)] at h
    rw [h]
    have hm : (shiftedAcousticTrial N).starProjection (spatialReorder J z j w) =
        spatialReorder J (fun p => (shiftedAcousticTrial N).starProjection (z p)) j w :=
      map_spatialReorder J z j w (shiftedAcousticTrial N).starProjection.toLinearMap
    rw [hm]
    congr 1
    exact spatialReorder_congr J j w fun p hp => hproj N p (by omega)
  apply shiftedAcousticArrayToL2_injective
  have hm : shiftedAcousticArrayToL2 (spatialReorder J (fun p => G p t) j w) =
      spatialReorder J z j w := map_spatialReorder J _ j w shiftedAcousticArrayToL2.toLinearMap
  rw [map_add, hm]
  show z (j :: w) = z (w ++ [j]) + spatialReorder J z j w
  exact tendsto_nhds_unique (tendsto_shiftedAcousticTrial_starProjection _)
    (((tendsto_shiftedAcousticTrial_starProjection _).add
      (tendsto_shiftedAcousticTrial_starProjection _)).congr fun N => (hN N).symm)

private theorem hasDerivAt_spatialReorder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℝ) (j : L) (w : List L) {u : List L → ℝ → E} {v : List L → E} {t : ℝ}
    (hu : ∀ p, p.length = w.length → HasDerivAt (u p) (v p) t) :
    HasDerivAt (fun s => spatialReorder J (fun p => u p s) j w) (spatialReorder J v j w) t := by
  induction w generalizing u v with
  | nil => exact hasDerivAt_const _ _
  | cons i w ih =>
    exact (ih (fun p hp => hu (i :: p) (by simp [hp]))).fun_add
      (HasDerivAt.fun_sum fun l _ => (hu (l :: w) rfl).fun_const_smul _)

private theorem spatialReorder_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (J σ : ℝ) (j : L) (w : List L) (u : List L → E) :
    σ • spatialReorder J u j w = spatialReorder J (fun p => σ • u p) j w :=
  map_spatialReorder J u j w (σ • LinearMap.id)

private theorem norm_spatialReorder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℝ} {j : L} {w : List L} {z : List L → E} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ p, p.length = w.length → ‖z p‖ ≤ M) :
    ‖spatialReorder J z j w‖ ≤ (w.length : ℝ) * (∑ i : L, ∑ l : L, |βrot J j i l|) * M := by
  induction w generalizing z with
  | nil => simp [spatialReorder]
  | cons i w ih =>
    let B := ∑ i : L, ∑ l : L, |βrot J j i l|
    have hB : (∑ l : L, |βrot J j i l|) ≤ B :=
      Finset.single_le_sum (f := fun i : L => ∑ l : L, |βrot J j i l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hsum : ‖∑ l, βrot J j i l • z (l :: w)‖ ≤ B * M := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ l, |βrot J j i l| * M := Finset.sum_le_sum fun l _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hz (l :: w) rfl) (abs_nonneg _)
        _ ≤ B * M := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hB hM
    rw [spatialReorder]
    apply (norm_add_le _ _).trans
    have hi := add_le_add (ih fun p hp => hz (i :: p) (by simp [hp])) hsum
    simpa only [List.length_cons, Nat.cast_succ, add_mul, one_mul] using hi

section Reorder

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
  (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
  (hF : ContDiff ℝ ∞ F)
  (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
    B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))

include hL hc F hF hB

private theorem FiniteAcousticLocalEvolution.iteratedDeriv_spatial_word_reorder
    (n : ℕ) (j : L) (w : List L) (hw : w.length + n + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) :
    iteratedDeriv n (G (j :: w)) t = iteratedDeriv n (G (w ++ [j])) t +
      spatialReorder J (fun p => iteratedDeriv n (G p) t) j w := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using hL.spatial_word_reorder (Ioo_subset_Icc_self ht) j w (by omega)
  | succ n ih =>
    have hd (p : List L) (hp : p.length ≤ w.length + 1) :=
      hasDerivAt_iteratedDeriv_Ioo (n := n) ht (by
        simpa only [Nat.cast_succ] using hL.contDiffOn_words hc F hF hB (n + 1) p (by omega))
    exact (hd (j :: w) le_rfl).unique (((hd (w ++ [j]) (by simp)).fun_add
      (hasDerivAt_spatialReorder J j w (fun p hp => hd p (by omega)))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih (by omega) hs))

/-- Proposition 4.6, Step 3 of the proof: the spatial reordering part of a scaled mixed commutator
is bounded using only words of the same total order. The bound is pointwise, and its constant uses
only the generator brackets. -/
theorem FiniteAcousticLocalEvolution.norm_scaled_mixed_word_reorder_le
    (n : ℕ) (j : L) (w : List L) (hw : w.length + n + 1 ≤ k)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ p : List L, p.length = w.length → ‖ε ^ (2 * n) • iteratedDeriv n (G p) t x‖ ≤ M) :
    ‖ε ^ (2 * n) • iteratedDeriv n (G (j :: w)) t x -
      ε ^ (2 * n) • iteratedDeriv n (G (w ++ [j])) t x‖ ≤
      (w.length : ℝ) * (∑ i : L, ∑ l : L, |βrot J j i l|) * M := by
  have he := congrArg (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec)
    (hL.iteratedDeriv_spatial_word_reorder hc F hF hB n j w hw ht)
  rw [map_add] at he
  have hm (z : List L → C(X, Vec)) : (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec)
      (spatialReorder J z j w) = spatialReorder J (fun p => z p x) j w :=
    map_spatialReorder J z j w (ContinuousMap.evalCLM ℝ x).toLinearMap
  rw [hm] at he
  simp only [ContinuousMap.evalCLM_apply] at he
  rw [he, smul_add, add_sub_cancel_left, spatialReorder_smul]
  exact norm_spatialReorder_le hM hz

end Reorder

section Composition

private structure MixedChainTerm where
  arity : ℕ
  word : Fin arity → List MixedLetter

private def MixedChainTerm.order (t : MixedChainTerm) : ℕ := ∑ i, (t.word i).length

private def MixedChainTerm.extend (j : MixedLetter) (t : MixedChainTerm) : MixedChainTerm :=
  ⟨t.arity + 1, Fin.cons [j] t.word⟩

private def MixedChainTerm.update (j : MixedLetter) (t : MixedChainTerm) (i : Fin t.arity) : MixedChainTerm :=
  ⟨t.arity, Function.update t.word i (j :: t.word i)⟩

private noncomputable def mixedChainTerms : List MixedLetter → List MixedChainTerm
  | [] => [⟨0, Fin.elim0⟩]
  | j :: w => (mixedChainTerms w).flatMap fun t => t.extend j :: (Finset.univ.toList.map (t.update j))

private theorem mixedChainTerm_order (w : List MixedLetter) {t : MixedChainTerm} (ht : t ∈ mixedChainTerms w) :
    t.order = w.length ∧ ∀ i, 0 < (t.word i).length := by
  classical
  induction w generalizing t with
  | nil =>
    simp only [mixedChainTerms, List.mem_singleton] at ht
    subst t
    exact ⟨by simp [MixedChainTerm.order], fun i => i.elim0⟩
  | cons j w ih =>
    simp only [mixedChainTerms, List.mem_flatMap, List.mem_cons, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at ht
    obtain ⟨r, hr, rfl | ⟨i, rfl⟩⟩ := ht
    · obtain ⟨he, hp⟩ := ih hr
      refine ⟨?_, ?_⟩
      · change (∑ i : Fin (r.arity + 1), (Fin.cons (α := fun _ => List MixedLetter) [j] r.word i).length) = w.length + 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.length_singleton]
        change 1 + r.order = w.length + 1
        omega
      · exact Fin.cases (by simp [MixedChainTerm.extend]) (fun i => by simpa only [MixedChainTerm.extend, Fin.cons_succ] using hp i)
    · obtain ⟨he, hp⟩ := ih hr
      have hsum := Finset.sum_erase_add Finset.univ (fun k => (r.word k).length) (Finset.mem_univ i)
      refine ⟨?_, ?_⟩
      · unfold MixedChainTerm.order at he ⊢
        change (∑ k : Fin r.arity, (Function.update r.word i (j :: r.word i) k).length) = (j :: w).length
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        rw [Function.update_self, List.length_cons, List.length_cons, ← he, ← hsum]
        have hrest : ∑ k ∈ Finset.univ.erase i, (Function.update r.word i (j :: r.word i) k).length =
            ∑ k ∈ Finset.univ.erase i, (r.word k).length :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, Nat.add_assoc]
      · change ∀ k : Fin r.arity, 0 < (Function.update r.word i (j :: r.word i) k).length
        intro k
        by_cases hk : k = i
        · subst k; simp
        · rw [Function.update_of_ne hk]; exact hp k

variable {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

private noncomputable def MixedChainTerm.eval (f : E → F') (u : Jet E)
    (p : MixedChainTerm) (t : ℝ) (x : X) : F' :=
  iteratedFDeriv ℝ p.arity f (u [] t x) (fun i => u (p.word i) t x)

private theorem hasDerivAt_mixedChainTerm {σ J a b : ℝ} {k : ℕ} {f : E → F'} {u : Jet E}
    (hu : HasMixedJets σ J a b k u) (hk : 0 < k) (p : MixedChainTerm) (j : MixedLetter)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) (hf : ContDiffAt ℝ ∞ f (u [] t x))
    (hp : ∀ i, (p.word i).length < k) :
    HasDerivAt (fun s => p.eval f u (mixedCurve σ J j t x s).1 (mixedCurve σ J j t x s).2)
      ((p.extend j).eval f u t x + ∑ i, (p.update j i).eval f u t x) 0 := by
  classical
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ p.arity f) (u [] t x) :=
    (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hu [] hk j t ht x)
    (by rw [mixedCurve_zero])
  have hh := (hc.hasFDerivAt.continuousMultilinearMap_apply
    (fun i => (hu (p.word i) (hp i) j t ht x).hasFDerivAt)).hasDerivAt
  simp only [MixedChainTerm.eval, MixedChainTerm.extend, MixedChainTerm.update, Function.comp_def,
    mixedCurve_zero] at hh ⊢
  apply hh.congr_deriv
  simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext q
  by_cases h : q = i <;> simp [h]

/-- Mixed jets of a smooth substitution, expanded into multilinear terms
whose argument word lengths add up to the output order. -/
noncomputable def finiteAcousticCompositionJet (f : E → F') (u : Jet E) : Jet F' :=
  fun w t x => ((mixedChainTerms w).map fun p => p.eval f u t x).sum

private theorem finiteAcousticCompositionJet_nil (f : E → F') (u : Jet E) (t : ℝ) (x : X) :
    finiteAcousticCompositionJet f u [] t x = f (u [] t x) := by
  simp [finiteAcousticCompositionJet, mixedChainTerms, MixedChainTerm.eval, iteratedFDeriv_zero_apply]

/-- Proposition 4.6, Steps 4 and 5 of the proof: the multilinear expansion differentiates along both
the time and the spatial letters with no loss of a word order. -/
theorem HasMixedJets.comp {σ J a b : ℝ} {k : ℕ} {f : E → F'} {u : Jet E}
    (hu : HasMixedJets σ J a b k u) (hf : ∀ t ∈ Ioo a b, ∀ x, ContDiffAt ℝ ∞ f (u [] t x)) :
    HasMixedJets σ J a b k (finiteAcousticCompositionJet f u) := by
  classical
  intro w hw j t ht x
  have h := hasDerivAt_mixed_list_sum (l := mixedChainTerms w) (fun p hp =>
    hasDerivAt_mixedChainTerm hu (Nat.zero_lt_of_lt hw) p j ht x (hf t ht x) fun i => by
      apply lt_of_le_of_lt _ hw
      rw [← (mixedChainTerm_order w hp).1]
      exact Finset.single_le_sum (fun q _ => Nat.zero_le (p.word q).length) (Finset.mem_univ i))
  apply h.congr_deriv
  simp only [finiteAcousticCompositionJet, mixedChainTerms, List.map_flatMap, sum_flatMap_eq,
    List.map_cons, List.sum_cons]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  simpa only [List.map_map, Function.comp_def, Finset.sum, Finset.toList] using
    (Multiset.sum_map_toList (Finset.univ : Finset (Fin p.arity)).val
      (fun i => (p.update j i).eval f u t x)).symm

private theorem norm_mixedChainTerm_le {f : E → F'} {u : Jet E} {D B₀ M : ℝ}
    (hD : 0 ≤ D) (hB : 1 ≤ B₀) (hM : 1 ≤ M) {low m : ℕ} (hcount : m < 2 * (low + 1))
    {p : MixedChainTerm} (hp : p.order ≤ m) (hpos : ∀ i, 0 < (p.word i).length)
    {t : ℝ} {x : X} (hd : ‖iteratedFDeriv ℝ p.arity f (u [] t x)‖ ≤ D)
    (hlo : ∀ i, (p.word i).length ≤ low → ‖u (p.word i) t x‖ ≤ B₀)
    (hhi : ∀ i, ‖u (p.word i) t x‖ ≤ M) : ‖p.eval f u t x‖ ≤ D * B₀ ^ m * M := by
  classical
  have har : p.arity ≤ m := (show p.arity ≤ p.order by
    simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin p.arity => (1 : ℕ)) fun i _ => hpos i)).trans hp
  have hb₀ := zero_le_one.trans hB
  have hm₀ := zero_le_one.trans hM
  let v (i : Fin p.arity) := ‖u (p.word i) t x‖
  have hv (i) : 0 ≤ v i := norm_nonneg _
  have hi : ‖p.eval f u t x‖ ≤ ‖iteratedFDeriv ℝ p.arity f (u [] t x)‖ * ∏ i, v i :=
    (iteratedFDeriv ℝ p.arity f (u [] t x)).le_opNorm _
  by_cases hall : ∀ i, (p.word i).length ≤ low
  · have hprod : ∏ i, v i ≤ B₀ ^ m := by
      calc
        _ ≤ ∏ _i : Fin p.arity, B₀ := Finset.prod_le_prod₀ (fun i _ => hv i) fun i _ => hlo i (hall i)
        _ ≤ _ := by simpa using pow_le_pow_right₀ hB har
    exact hi.trans ((mul_le_mul hd hprod (Finset.prod_nonneg fun i _ => hv i) hD).trans
      (le_mul_of_one_le_right (by positivity) hM))
  · obtain ⟨i, hi'⟩ := not_forall.mp hall
    have hother (q : Fin p.arity) (hq : q ∈ Finset.univ.erase i) : (p.word q).length ≤ low := by
      have hs := Finset.sum_erase_add Finset.univ (fun k => (p.word k).length) (Finset.mem_univ i)
      have hq' := Finset.single_le_sum (fun k _ => Nat.zero_le (p.word k).length) hq
      change _ + _ = p.order at hs
      omega
    have hprod : ∏ q ∈ Finset.univ.erase i, v q ≤ B₀ ^ m := by
      calc
        _ ≤ ∏ _q ∈ Finset.univ.erase i, B₀ :=
          Finset.prod_le_prod₀ (fun q _ => hv q) fun q hq => hlo q (hother q hq)
        _ ≤ _ := by
          rw [Finset.prod_const]
          exact pow_le_pow_right₀ hB ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans
            (by simpa using har))
    refine hi.trans ?_
    rw [← Finset.prod_erase_mul Finset.univ v (Finset.mem_univ i), ← mul_assoc]
    exact mul_le_mul (mul_le_mul hd hprod (Finset.prod_nonneg fun q _ => hv q) hD) (hhi i) (hv i) (by positivity)

/-- Proposition 4.6, Steps 4 and 5 of the proof: on a compact range the pointwise mixed coefficient
jet is linear in the highest word bound. The constant uses only the compact range, the substitution,
the order and the low-word bound. -/
theorem exists_norm_finiteAcousticCompositionJet_le {f : E → F'} {K : Set E} (hK : IsCompact K)
    {O : Set E} (hO : IsOpen O) (hKO : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O)
    (m low : ℕ) (hm : m < 2 * (low + 1)) {B₀ : ℝ} (hB : 1 ≤ B₀) :
    ∃ D ≥ (0 : ℝ), ∀ (u : Jet E) (t : ℝ) (x : X) (w : List MixedLetter),
      w.length ≤ m → u [] t x ∈ K → ∀ M : ℝ, 1 ≤ M →
      (∀ p, p.length ≤ low → ‖u p t x‖ ≤ B₀) → (∀ p, p.length ≤ m → ‖u p t x‖ ≤ M) →
      ‖finiteAcousticCompositionJet f u w t x‖ ≤ D * M := by
  classical
  have hcont (i : Fin (m + 1)) : ContinuousOn (iteratedFDeriv ℝ i.val f) O := by
    apply (hf.continuousOn_iteratedFDerivWithin (by simp : (i.val : ℕ∞ω) ≤ ∞)
      hO.uniqueDiffOn).congr
    intro z hz
    rw [iteratedFDerivWithin_congr_set (show O =ᶠ[𝓝 z] univ from
      Filter.mem_of_superset (hO.mem_nhds hz) fun _ hp => iff_true_intro hp), iteratedFDerivWithin_univ]
  have hb (i : Fin (m + 1)) := hK.exists_bound_of_continuousOn ((hcont i).mono hKO)
  choose C hC using hb
  let A := ∑ i : Fin (m + 1), max (C i) 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => le_max_right _ _
  let W := graphWordsThrough MixedLetter m
  let N := ∑ w ∈ W, ((mixedChainTerms w).length : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun w _ => Nat.cast_nonneg _
  refine ⟨N * (A * B₀ ^ m), by positivity, ?_⟩
  intro u t x w hw hu M hM hlo hhi
  have hlen : ((mixedChainTerms w).length : ℝ) ≤ N := Finset.single_le_sum
    (f := fun q => ((mixedChainTerms q).length : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_graphWordsThrough.mpr hw)
  refine (norm_listSum_le (mixedChainTerms w) (fun p => p.eval f u t x) (A := A * B₀ ^ m * M) ?_).trans ?_
  · intro p hp
    obtain ⟨he, hpos⟩ := mixedChainTerm_order w hp
    have hlen (i : Fin p.arity) : (p.word i).length ≤ m := by
      apply le_trans _ (he ▸ hw)
      exact Finset.single_le_sum (fun q _ => Nat.zero_le (p.word q).length) (Finset.mem_univ i)
    have har : p.arity ≤ m := by
      apply le_trans _ (he ▸ hw)
      simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin p.arity => (1 : ℕ)) fun i _ => hpos i)
    let i : Fin (m + 1) := ⟨p.arity, by omega⟩
    have hc : ‖iteratedFDeriv ℝ p.arity f (u [] t x)‖ ≤ A := (hC i _ hu).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (fun i _ => le_max_right (C i) 0) (Finset.mem_univ i)))
    exact norm_mixedChainTerm_le hA hB hM hm (he ▸ hw) hpos hc (fun i hi => hlo _ hi) (fun i => hhi _ (hlen i))
  · rw [mul_assoc N]
    exact mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ (A * B₀ ^ m) * M)

end Composition

private theorem coefficientSplit_order {w : List MixedLetter} {p : List MixedLetter × List MixedLetter}
    (hp : p ∈ graphWordCoefficientSplits w) : p.1.length + p.2.length = w.length := by
  apply graphWordSplits_length
  induction w generalizing p with
  | nil => simp [graphWordCoefficientSplits] at hp
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, graphWordSplits, List.mem_append, List.mem_map] at hp ⊢
    exact hp.imp_right fun ⟨q, hq, he⟩ => ⟨q, ih hq, he⟩

private theorem norm_productTail_le {A : Jet Mat} {u : Jet Vec} {w e : List MixedLetter}
    {t : ℝ} {x : X} {B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {low : ℕ} (hcount : w.length + 1 < 2 * (low + 1)) (he : e.length ≤ 1)
    (hAl : ∀ p, p.length ≤ low → ‖A p t x‖ ≤ D * B)
    (hAh : ∀ p, p.length ≤ w.length → ‖A p t x‖ ≤ D * M)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ B)
    (huh : ∀ p, p.length ≤ w.length → ‖u p t x‖ ≤ M) :
    ‖productTail A (fun p => u (p ++ e)) w t x‖ ≤
      ((graphWordCoefficientSplits w).length : ℝ) * (6 * D * B * M) := by
  apply norm_listSum_le
  intro p hp
  have hh := graphWordCoefficientSplits_lengths hp
  have hs := coefficientSplit_order hp
  have hlen : (p.2 ++ e).length ≤ w.length := by rw [List.length_append]; omega
  refine (norm_mixed_mulVec_le _ _).trans ?_
  by_cases hl : p.1.length ≤ low
  · calc
      _ ≤ 6 * (D * B) * M := mul_le_mul
        (mul_le_mul_of_nonneg_left (hAl _ hl) (by norm_num)) (huh _ hlen) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hl' : (p.2 ++ e).length ≤ low := by rw [List.length_append]; omega
    calc
      _ ≤ 6 * (D * M) * B := mul_le_mul
        (mul_le_mul_of_nonneg_left (hAh _ hh.1) (by norm_num)) (hul _ hl') (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Proposition 4.6, Step 3 of the proof: Leibniz tails in the mixed source are linear in the
highest word bound. Coefficients must have the two composition estimates (at the low and the full
order). The last input measures the spatial reordering, which has no derivative loss. -/
theorem norm_finiteAcousticMixedSource_le {A R : Jet Mat} {S : L → Jet Mat} {f u : Jet Vec}
    {w : List MixedLetter} {t : ℝ} {x : X} {B D M K : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {low : ℕ} (hcount : w.length + 1 < 2 * (low + 1))
    (hl : ∀ p, p.length ≤ low → ‖A p t x‖ ≤ D * B ∧ ‖R p t x‖ ≤ D * B ∧
      ∀ j, ‖S j p t x‖ ≤ D * B)
    (hh : ∀ p, p.length ≤ w.length → ‖A p t x‖ ≤ D * M ∧ ‖R p t x‖ ≤ D * M ∧
      ∀ j, ‖S j p t x‖ ≤ D * M)
    (hf : ‖f w t x‖ ≤ D * M)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ B)
    (huh : ∀ p, p.length ≤ w.length → ‖u p t x‖ ≤ M)
    (hr : ∀ j, ‖u (some j :: w) t x - u (w ++ [some j]) t x‖ ≤ K * M) :
    ‖finiteAcousticMixedSource A R S f u w t x‖ ≤
      (D + (2 + Fintype.card L) * ((graphWordCoefficientSplits w).length : ℝ) * (6 * D * B) +
        Fintype.card L * (6 * (D * B) * K)) * M := by
  let T := ((graphWordCoefficientSplits w).length : ℝ) * (6 * D * B * M)
  have hR : ‖productTail R u w t x‖ ≤ T := by
    simpa only [List.append_nil] using norm_productTail_le (e := []) hB hD hM hcount (by simp)
      (fun p hp => (hl p hp).2.1) (fun p hp => (hh p hp).2.1) hul huh
  have hA : ‖productTail A (fun p => u (p ++ [none])) w t x‖ ≤ T :=
    norm_productTail_le hB hD hM hcount (by simp) (fun p hp => (hl p hp).1)
      (fun p hp => (hh p hp).1) hul huh
  have hS : ‖∑ j, productTail (S j) (fun p => u (p ++ [some j])) w t x‖ ≤ Fintype.card L * T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : L, T := Finset.sum_le_sum fun j _ => norm_productTail_le hB hD hM hcount
        (by simp) (fun p hp => (hl p hp).2.2 j) (fun p hp => (hh p hp).2.2 j) hul huh
      _ = _ := by simp
  have hcomm : ‖∑ j, Matrix.of (S j [] t x) *ᵥ
      (u (some j :: w) t x - u (w ++ [some j]) t x)‖ ≤ Fintype.card L * (6 * (D * B) * (K * M)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : L, 6 * (D * B) * (K * M) := Finset.sum_le_sum fun j _ =>
        (norm_mixed_mulVec_le _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((hl [] (Nat.zero_le low)).2.2 j) (by norm_num))
          (hr j) (norm_nonneg _) (by positivity))
      _ = _ := by simp
  unfold finiteAcousticMixedSource
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hf hR)) hA)) hS)) hcomm) |>.trans ?_
  dsimp only [T]
  exact le_of_eq (by ring)

private theorem HasMixedJets.eq_of_nil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ J a b : ℝ} {k : ℕ} {u v : Jet E}
    (hu : HasMixedJets σ J a b k u) (hv : HasMixedJets σ J a b k v)
    (he : ∀ t ∈ Ioo a b, ∀ x, u [] t x = v [] t x)
    (w : List MixedLetter) (hw : w.length ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
    u w t x = v w t x := by
  have hs : HasMixedJets σ J a b k (fun p s y => u p s y - v p s y) :=
    fun p hp j s hs y => (hu p hp j s hs y).fun_sub (hv p hp j s hs y)
  exact sub_eq_zero.mp (hs.eq_zero (fun s hs y => sub_eq_zero.mpr (he s hs y)) w hw t ht x)

/-- Proposition 4.6, Steps 4 and 5 of the proof: the composition estimate applies to any coefficient
jets obtained by differentiating the same smooth point function. -/
theorem exists_norm_mixedJet_of_comp_le {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'} {K O : Set E}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O)
    (m low : ℕ) (hm : m < 2 * (low + 1)) {B : ℝ} (hB : 1 ≤ B) :
    ∃ D ≥ (0 : ℝ), ∀ {σ J a b : ℝ} {k : ℕ} {u : Jet E} {q : Jet F'},
      HasMixedJets σ J a b k u → HasMixedJets σ J a b k q →
      (∀ s ∈ Ioo a b, ∀ y, u [] s y ∈ K) →
      (∀ s ∈ Ioo a b, ∀ y, q [] s y = f (u [] s y)) →
      ∀ {s : ℝ}, s ∈ Ioo a b → ∀ y w, w.length ≤ m → w.length ≤ k → ∀ M : ℝ, 1 ≤ M →
      (∀ p, p.length ≤ low → ‖u p s y‖ ≤ B) → (∀ p, p.length ≤ m → ‖u p s y‖ ≤ M) →
      ‖q w s y‖ ≤ D * M := by
  obtain ⟨D, hD, hbound⟩ := exists_norm_finiteAcousticCompositionJet_le hK hO hKO hf m low hm hB
  refine ⟨D, hD, ?_⟩
  intro σ J a b k u q hu hq hmem hbase s hs y w hw hk M hM hlo hhi
  have hcomp := hu.comp fun t ht x => (hf _ (hKO (hmem t ht x))).contDiffAt
    (hO.mem_nhds (hKO (hmem t ht x)))
  rw [hq.eq_of_nil hcomp (fun t ht x => (hbase t ht x).trans
    (finiteAcousticCompositionJet_nil f u t x).symm) w hk s hs y]
  exact hbound u s y w hw (hmem s hs y) M hM hlo hhi

private theorem contDiff_expandAcousticPointCoefficients (Ω : ℝ × ℝ) :
    ContDiff ℝ ∞ (expandAcousticPointCoefficients Ω) := by
  refine contDiff_fst.prodMk ((contDiff_pi.mpr ?_).prodMk contDiff_snd.snd)
  intro j
  rcases j with j | j
  · fin_cases j
    · change ContDiff ℝ ∞ (fun C : Coefficients => finiteAcousticGeneratorFlux Ω C.2.1 (.inl 0))
      simpa only [finiteAcousticGeneratorFlux_inl_zero] using
        ((contDiff_pi.mp contDiff_snd.fst) 0 : ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 0)).const_smul Ω.1
    · change ContDiff ℝ ∞ (fun C : Coefficients => finiteAcousticGeneratorFlux Ω C.2.1 (.inl 1))
      simpa only [finiteAcousticGeneratorFlux_inl_one] using
        ((contDiff_pi.mp contDiff_snd.fst) 0 : ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 0)).const_smul Ω.2
  · simpa only [finiteAcousticGeneratorFlux_inr] using
      ((contDiff_pi.mp contDiff_snd.fst) j.succ : ContDiff ℝ ∞ (fun C : Coefficients => C.2.1 j.succ))

private theorem norm_mixedJet_reorder_le
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (p : List MixedLetter) (hp : p.length + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X)
    {M : ℝ} (hM : 0 ≤ M) (hz : ∀ q, q.length ≤ p.length → ‖mixedJet 1 G q t x‖ ≤ M) (j : L) :
    ‖mixedJet 1 G (some j :: p) t x - mixedJet 1 G (p ++ [some j]) t x‖ ≤
      ((mixedSpace p).length : ℝ) * (∑ i : L, ∑ l : L, |βrot J j i l|) * M := by
  have ho := mixed_order p
  have he := hL.iteratedDeriv_spatial_word_reorder hc F hF hB (mixedTime p) j (mixedSpace p) (by omega) ht
  let T : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  have ee := congrArg T he
  have hm (z : List L → C(X, Vec)) : T (spatialReorder J z j (mixedSpace p)) =
      spatialReorder J (fun q => T (z q)) j (mixedSpace p) :=
    map_spatialReorder J z j (mixedSpace p) T.toLinearMap
  rw [map_add, hm] at ee
  change iteratedDeriv (mixedTime p) (G (j :: mixedSpace p)) t x =
    iteratedDeriv (mixedTime p) (G (mixedSpace p ++ [j])) t x +
      spatialReorder J (fun q => iteratedDeriv (mixedTime p) (G q) t x) j (mixedSpace p) at ee
  have htime : mixedTime (p ++ [some j]) = mixedTime p := by
    rw [mixedTime_append, show mixedTime [some j] = 0 from rfl, add_zero]
  have hspace : mixedSpace (p ++ [some j]) = mixedSpace p ++ [j] := mixedSpace_append _ _
  simp only [finiteAcousticMixedJet, htime, hspace,
    show mixedTime (some j :: p) = mixedTime p from rfl,
    show mixedSpace (some j :: p) = j :: mixedSpace p from rfl,
    one_pow, one_smul, ee, add_sub_cancel_left]
  apply norm_spatialReorder_le hM
  intro q hq
  have hn := mixed_normal_form (mixedTime p) q
  have h := hz (List.replicate (mixedTime p) none ++ q.map some) (by
    simp only [List.length_append, List.length_replicate, List.length_map]; omega)
  simpa only [finiteAcousticMixedJet, hn.1, hn.2, one_pow, one_smul] using h

section Tame

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
  (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
  (hF : ContDiff ℝ ∞ F)
  (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
    B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))

include hL hc F hF hB

/-- Proposition 4.6, Step 3 of the proof: the source in the continuous mixed equation is tame on a
compact admissible range. Here `M` can be taken to be one plus the sum of the point-data word norms.
The input jets include the given background; their zeroth word is the point data. -/
theorem FiniteAcousticLocalEvolution.exists_tame_mixed_commuted_source
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) {low : ℕ}
    (hlow : low ≤ w.length + n) (hcount : w.length + n + 1 < 2 * (low + 1))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKO : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (P : Jet FiniteAcousticPoint) (hP : HasMixedJets 1 J a b k P)
    (hP₀ : ∀ t ∈ Ioo a b, ∀ x, P [] t x = (B t x, G [] t x))
    (hmem : ∀ t ∈ Ioo a b, ∀ x, P [] t x ∈ K) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : L) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    let U (p : List L) (m : ℕ) (t : ℝ) := ε ^ (2 * n) • iteratedDeriv m (G p) t
    ∃ D ≥ (0 : ℝ), ∃ f : ℝ → C(X, Vec), ∀ t ∈ Ioo a b, ∀ x,
      (Matrix.of ((C t).1 x) *ᵥ U w (n + 1) t x + (∑ j, Matrix.of (S j t x) *ᵥ U (j :: w) n t x) =
        Matrix.of ((C t).2.2.1 x) *ᵥ U w n t x + f t x) ∧
      ∀ M : ℝ, 1 ≤ M → (∀ p, p.length ≤ low → ‖P p t x‖ ≤ B₀) →
        (∀ p, p.length ≤ w.length + n → ‖P p t x‖ ≤ M) → ‖f t x‖ ≤ D * M := by
  intro C S U
  let p : List MixedLetter := List.replicate n none ++ w.map some
  let m := w.length + n
  have hp : p.length = m := by simp [p, m, Nat.add_comm]
  let Φ := expandAcousticPointCoefficients Ω ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ
  have hΦ : ContDiffOn ℝ ∞ Φ (finiteAcousticPointDomain mode ε α ℓ γ) :=
    (contDiff_expandAcousticPointCoefficients Ω).comp_contDiffOn
      (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  have ho := isOpen_finiteAcousticPointDomain mode hε α ℓ γ
  obtain ⟨D₁, hD₁, hd₁⟩ := exists_norm_mixedJet_of_comp_le hK ho hKO hΦ m low (by omega) hB₀
  obtain ⟨D₂, hD₂, hd₂⟩ := exists_norm_mixedJet_of_comp_le hK ho hKO hΦ low low (by omega) hB₀
  let D := D₁ + D₂
  let K₁ := ((mixedSpace p).length : ℝ) * (∑ j : L, ∑ i : L, ∑ l : L, |βrot J j i l|)
  have hK₁ : 0 ≤ K₁ := by positivity
  let D₀ := D + (2 + Fintype.card L) * ((graphWordCoefficientSplits p).length : ℝ) * (6 * D * B₀) +
    Fintype.card L * (6 * (D * B₀) * K₁)
  have hD : 0 ≤ D := add_nonneg hD₁ hD₂
  have hBpos : 0 ≤ B₀ := by linarith
  have hD₀ : 0 ≤ D₀ := by positivity
  obtain ⟨A, R, T, f₁, f, hA, hR, hT, hf, hread, he⟩ :=
    hL.exists_mixed_commuted_source hc F hF hB n w hw
  let Q : Jet _ := fun r t x => (A r t x, (fun j => T j r t x), R r t x, f₁ r t x)
  have hQ : HasMixedJets 1 J a b k Q := fun r hr j t ht x =>
    (hA r hr j t ht x).prodMk ((hasDerivAt_pi.mpr fun l => hT l r hr j t ht x).prodMk
      ((hR r hr j t ht x).prodMk (hf r hr j t ht x)))
  have hQ₀ (t : ℝ) (ht : t ∈ Ioo a b) (x : X) : Q [] t x = Φ (P [] t x) := by
    have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ ((B t).prodMk (G [] t))
      (fun y => ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
    rw [hP₀ t ht x]
    exact (hread t (Ioo_subset_Icc_self ht) x).trans
      ((expandAcousticPointCoefficients_readback Ω (C t) x).symm.trans
        (congrArg (expandAcousticPointCoefficients Ω) eq))
  let u := mixedJet 1 G
  have hu : HasMixedJets 1 J a b k u := fun r hr j t ht x => hasDerivAt_mixedJet
    (hL.contDiffOn_words hc F hF hB)
    (fun s hs v hv i l y => (ContinuousMap.evalCLM ℝ y : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt l
      (hL.2.2.2.1 s (Ioo_subset_Icc_self hs) v hv i l)) r hr j ht x
  have hPsnd : HasMixedJets 1 J a b k (fun r t x => (P r t x).2) := fun r hr j t ht x =>
    (ContinuousLinearMap.snd ℝ FiniteAcousticBackground Vec).hasFDerivAt.comp_hasDerivAt 0 (hP r hr j t ht x)
  have huP := hu.eq_of_nil hPsnd fun t ht x => (mixedJet_nil 1 G t x).trans (congrArg Prod.snd (hP₀ t ht x)).symm
  refine ⟨‖ε ^ (2 * n)‖ * D₀, by positivity, f, fun t ht x => ⟨(he t ht x).2, ?_⟩⟩
  intro M hM hlo hhi
  have hMpos : 0 ≤ M := by linarith
  have hb₁ (r : List MixedLetter) (hr : r.length ≤ m) : ‖Q r t x‖ ≤ D * M :=
    (hd₁ hP hQ hmem hQ₀ ht x r hr (by omega) M hM hlo hhi).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₂) hMpos)
  have hb₂ (r : List MixedLetter) (hr : r.length ≤ low) : ‖Q r t x‖ ≤ D * B₀ :=
    (hd₂ hP hQ hmem hQ₀ ht x r hr (by omega) B₀ hB₀ hlo hlo).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₁) hBpos)
  have hproj (r : List MixedLetter) : ‖A r t x‖ ≤ ‖Q r t x‖ ∧ ‖R r t x‖ ≤ ‖Q r t x‖ ∧
      (∀ j, ‖T j r t x‖ ≤ ‖Q r t x‖) ∧ ‖f₁ r t x‖ ≤ ‖Q r t x‖ := by
    let q := Q r t x
    exact ⟨norm_fst_le q, (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans (norm_snd_le q)),
      fun j => (norm_le_pi_norm q.2.1 j).trans ((norm_fst_le q.2).trans (norm_snd_le q)),
      (norm_snd_le q.2.2).trans ((norm_snd_le q.2).trans (norm_snd_le q))⟩
  have hul (r : List MixedLetter) (hr : r.length ≤ low) : ‖u r t x‖ ≤ B₀ := by
    rw [huP r (by omega) t ht x]
    exact (norm_snd_le (P r t x)).trans (hlo r hr)
  have huh (r : List MixedLetter) (hr : r.length ≤ p.length) : ‖u r t x‖ ≤ M := by
    rw [huP r (by omega) t ht x]
    exact (norm_snd_le (P r t x)).trans (hhi r (by omega))
  have hr (j : L) : ‖u (some j :: p) t x - u (p ++ [some j]) t x‖ ≤ K₁ * M := by
    refine (norm_mixedJet_reorder_le hL hc F hF hB p (by omega) ht x hMpos huh j).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : L => ∑ i : L, ∑ l : L, |βrot J j i l|)
        (fun _ _ => by positivity) (Finset.mem_univ j)) (by positivity)) hMpos
  have hb := norm_finiteAcousticMixedSource_le hBpos hD hMpos (by omega : p.length + 1 < 2 * (low + 1))
    (fun r h => ⟨(hproj r).1.trans (hb₂ r h), (hproj r).2.1.trans (hb₂ r h),
      fun j => ((hproj r).2.2.1 j).trans (hb₂ r h)⟩)
    (fun r h => ⟨(hproj r).1.trans (hb₁ r (by omega)), (hproj r).2.1.trans (hb₁ r (by omega)),
      fun j => ((hproj r).2.2.1 j).trans (hb₁ r (by omega))⟩)
    ((hproj p).2.2.2.trans (hb₁ p hp.le)) hul huh hr
  rw [(he t ht x).1, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- Section 4.4: the point-data jets used in the tame source estimate are supplied by the smooth
ambient background and the local evolution. Their values at order zero lie in a compact admissible
range on the slab. -/
theorem FiniteAcousticLocalEvolution.exists_mixed_point_jets :
    ∃ (P : Jet FiniteAcousticPoint) (K : Set FiniteAcousticPoint),
      IsCompact K ∧ K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧ HasMixedJets 1 J a b k P ∧
      ∀ t ∈ Ioo a b, ∀ x, P [] t x = (B t x, G [] t x) ∧ P [] t x ∈ K := by
  obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
  let P (v : List L) (t : ℝ) := (BW v t).prodMk (G v t)
  have hP (n : ℕ) (v : List L) (hv : v.length + n ≤ k) : ContDiffOn ℝ n (P v) (Ioo a b) :=
    (pairSections (E := FiniteAcousticBackground) (F := Vec)).contDiff.comp_contDiffOn
      (((hBWt v).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn.prodMk
      (hL.contDiffOn_words hc F hF hB n v hv))
  have hPs (t : ℝ) (ht : t ∈ Ioo a b) (v : List L) (hv : v.length < k) (j : L) (r : ℝ) (x : X) :
      HasDerivAt (fun s => P v t (flow J j s x)) (P (j :: v) t (flow J j r x)) r :=
    (hBWs t v j r x).prodMk ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
      (hL.2.2.2.1 t (Ioo_subset_Icc_self ht) v hv j r))
  let I := Icc a b
  let p (q : I × X) := P [] q.1 q.2
  have hp : Continuous p :=
    ((continuousOn_iff_continuous_domRestrict.mp (pairSections.continuous.comp_continuousOn
      ((hBWt []).continuous.continuousOn.prodMk (hL.2.2.1 [] (Nat.zero_le k))))).comp continuous_fst).eval
        continuous_snd
  have hpdom (t : I) (x : X) : p (t, x) ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
    change (BW [] t x, G [] t x) ∈ _
    rw [hBW]
    exact ((hL.2.2.2.2 t t.property).2 x).1
  refine ⟨mixedJet 1 P, range p, isCompact_range hp, ?_,
    fun w hw j t ht x => hasDerivAt_mixedJet hP hPs w hw j ht x, ?_⟩
  · rintro _ ⟨⟨t, x⟩, rfl⟩
    exact hpdom t x
  · intro t ht x
    rw [mixedJet_nil]
    constructor
    · change (BW [] t x, G [] t x) = _
      rw [hBW]
    · exact mem_range_self ((⟨t, Ioo_subset_Icc_self ht⟩ : I), x)

/-- Proposition 4.6, Step 3 of the proof: the same source in the classical weighted energy
inequality satisfies the pointwise tame estimate. The sum includes the prescribed background's mixed
words. -/
theorem FiniteAcousticLocalEvolution.tame_mixed_word_weighted_energy (hab : a < b)
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) {low : ℕ}
    (hlow : low ≤ w.length + n) (hcount : w.length + n + 1 < 2 * (low + 1))
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : L → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r => height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} {β : L → X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hβ : ∀ j, Continuous (β j))
    (hρd : ∀ j s x, HasDerivAt (fun r => ρ (flow J j r x))
      (ρ (flow J j s x) * β j (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : L) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    let u (t : ℝ) := ε ^ (2 * n) • iteratedDerivWithin n (G w) (Icc a b) t
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z : Vec,
      ∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z ≤
        deriv H t * finiteAcousticDiskDensity ((C t).1 x) z) →
    ∃ (P : Jet FiniteAcousticPoint) (K : Set FiniteAcousticPoint),
      IsCompact K ∧ K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧ HasMixedJets 1 J a b k P ∧
      (∀ t ∈ Ioo a b, ∀ x, P [] t x = (B t x, G [] t x) ∧ P [] t x ∈ K) ∧
      ∀ B₀ : ℝ, 1 ≤ B₀ → ∃ D ≥ (0 : ℝ),
      ∃ (At : ℝ → C(X, Mat)) (Sx : L → ℝ → C(X, Mat)) (f : ℝ → C(X, Vec)),
        (∀ t ∈ Ioo a b, ∀ x, (∀ p, p.length ≤ low → ‖P p t x‖ ≤ B₀) →
          ‖f t x‖ ≤ D * (1 + ∑ p ∈ graphWordsThrough MixedLetter (w.length + n), ‖P p t x‖)) ∧
        ∀ N t, t ∈ Ioo a b →
          let χ := finiteAcousticDiskCutoff N H height
          let E := fun s => ∫ x, χ s x * (ρ x * finiteAcousticDiskDensity ((C s).1 x) (u s x))
            ∂outerTransverseMeasure
          HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, χ t x * (ρ x *
            (finiteAcousticDiskDensity (At t x) (u t x) +
              (∑ j, (finiteAcousticDiskDensity (Sx j t x) (u t x) +
                β j x * finiteAcousticDiskDensity (S j t x) (u t x))) +
              2 * finiteAcousticDiskDensity ((C t).2.2.1 x) (u t x) + 2 * (u t x ⬝ᵥ f t x)))
            ∂outerTransverseMeasure := by
  intro C S u hs
  obtain ⟨P, K, hK, hKO, hP, hp⟩ := hL.exists_mixed_point_jets hc F hF hB
  obtain ⟨At, Sx, f, he, hen⟩ := hL.mixed_word_weighted_energy hc F hF hB hab n w hw
    hH hh hhx hflow hρ hρn hβ hρd hs
  refine ⟨P, K, hK, hKO, hP, hp, fun B₀ hB₀ => ?_⟩
  obtain ⟨D, hD, f', he'⟩ := hL.exists_tame_mixed_commuted_source hc F hF hB n w hw hlow hcount
    hK hKO hB₀ P hP (fun t ht x => (hp t ht x).1) (fun t ht x => (hp t ht x).2)
  refine ⟨D, hD, At, Sx, f, ?_, hen⟩
  intro t ht x hlo
  have hf : f t x = f' t x := add_left_cancel ((he t ht x).symm.trans (he' t ht x).1)
  rw [hf]
  refine (he' t ht x).2 _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hlo ?_
  intro p hp'
  exact (Finset.single_le_sum (f := fun q => ‖P q t x‖) (fun _ _ => norm_nonneg _)
    (mem_graphWordsThrough.mpr hp')).trans (le_add_of_nonneg_left zero_le_one)

end Tame

end NLW
