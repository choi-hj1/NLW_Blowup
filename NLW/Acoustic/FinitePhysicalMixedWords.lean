module

public import NLW.Acoustic.FinitePhysicalCommutedWeighted
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin

/-! # Mixed derivatives of finite physical evolutions

The flow derivative can be handled by closed linear integral identities in
continuous sections. This permits differentiation in time without assuming
joint smoothness of the solution. -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

local instance finitePhysicalMixedWordsInst1 : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

section Flow

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def flowDefect {φ : ℝ → Y → Y} (hφ : Continuous (uncurry φ)) (x : Y) (r : ℝ) :
    C(Y, E) × C(Y, E) →L[ℝ] E where
  toFun p := p.1 (φ r x) - p.1 (φ 0 x) - ∫ s in 0..r, p.2 (φ s x)
  map_add' p q := by
    have hi (v : C(Y, E)) : IntervalIntegrable (fun s => v (φ s x)) volume 0 r :=
      (v.continuous.comp (hφ.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    simp only [Prod.fst_add, Prod.snd_add, add_apply,
      intervalIntegral.integral_add (hi p.2) (hi q.2)]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_apply,
      intervalIntegral.integral_smul, RingHom.id_apply, smul_sub]
  cont := by
    have hf : Continuous (fun p : (C(Y, E) × C(Y, E)) × ℝ => p.1.2 (φ p.2 x)) :=
      continuous_fst.snd.eval (hφ.comp (continuous_snd.prodMk continuous_const))
    exact ((continuous_fst.eval continuous_const).sub (continuous_fst.eval continuous_const)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 r)

private theorem flowDefect_eq_zero {φ : ℝ → Y → Y} (hφ : Continuous (uncurry φ))
    {u w : C(Y, E)} (h : ∀ x r, HasDerivAt (fun s => u (φ s x)) (w (φ r x)) r)
    (x : Y) (r : ℝ) : flowDefect hφ x r (u, w) = 0 := by
  change _ - _ - (∫ s in 0..r, w (φ s x)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h x s)
    ((w.continuous.comp (hφ.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _),
    sub_self]

/-- Appendix B.2: commuting time through a spatial flow derivative costs one spatial derivative of
the right-hand side. The proof uses the integral identities for the flow graph. In particular, it
requires no time differentiability of the spatial derivative as input. -/
theorem hasDerivAt_flow_word_of_hasDerivAt {φ : ℝ → Y → Y}
    (hφ : Continuous (uncurry φ)) (hzero : ∀ x, φ 0 x = x)
    {a b : ℝ} {u w v z : ℝ → C(Y, E)}
    (hv : ContinuousOn v (Ioo a b)) (hz : ContinuousOn z (Ioo a b))
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t)
    (hw : ∀ t ∈ Ioo a b, ∀ x r, HasDerivAt (fun s => u t (φ s x)) (w t (φ r x)) r)
    (hd : ∀ t ∈ Ioo a b, ∀ x r, HasDerivAt (fun s => v t (φ s x)) (z t (φ r x)) r)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt w (z t) t := by
  obtain ⟨l, hal, hlt⟩ := exists_between ht.1
  obtain ⟨r, htr, hrb⟩ := exists_between ht.2
  have hlr : l ≤ r := (hlt.trans htr).le
  have hsub : Icc l r ⊆ Ioo a b := fun s hs => ⟨hal.trans_le hs.1, hs.2.trans_lt hrb⟩
  let ext (s : ℝ) := (v (projIcc l r hlr s), z (projIcc l r hlr s))
  have hext : Continuous ext := (hv.prodMk hz).comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc (h := hlr)))
    (fun s => hsub (projIcc l r hlr s).property)
  have he (s : ℝ) (hs : s ∈ Icc l r) : ext s = (v s, z s) := by
    simp only [ext, projIcc_of_mem hlr hs]
  let P (s : ℝ) := (u t, w t) + ∫ q in t..s, ext q
  have hP : HasDerivAt P (v t, z t) t := by
    rw [← he t ⟨hlt.le, htr.le⟩]
    exact (intervalIntegral.integral_hasDerivAt_right (hext.intervalIntegrable t t)
      hext.stronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt).const_add _
  have hp (s : ℝ) (hs : s ∈ Icc l r) : (P s).1 = u s := by
    let fst : C(Y, E) × C(Y, E) →L[ℝ] C(Y, E) := ContinuousLinearMap.fst ℝ _ _
    change u t + fst (∫ q in t..s, ext q) = u s
    rw [← fst.intervalIntegral_comp_comm (hext.intervalIntegrable _ _)]
    have hts : uIcc t s ⊆ Icc l r := by
      intro q hq
      change min t s ≤ q ∧ q ≤ max t s at hq
      exact ⟨(le_min hlt.le hs.1).trans hq.1, hq.2.trans (max_le htr.le hs.2)⟩
    change u t + (∫ q in t..s, (ext q).1) = u s
    rw [intervalIntegral.integral_congr (f := fun q => (ext q).1) (g := v)
      (fun q hq => congrArg Prod.fst (he q (hts hq))),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q hq => hu q (hsub (hts hq)))
        ((hv.mono (hts.trans hsub)).intervalIntegrable), add_sub_cancel]
  have hea : ∀ᶠ s in 𝓝 t, (P s).2 = w s := by
    filter_upwards [Icc_mem_nhds hlt htr] with s hs
    apply ContinuousMap.ext
    intro x
    have hInt (q : ℝ) : ∫ p in 0..q, (P s).2 (φ p x) = ∫ p in 0..q, w s (φ p x) := by
      let F := flowDefect (E := E) hφ x q
      have hP0 : F (P s) = 0 := by
        rw [map_add, flowDefect_eq_zero hφ (hw t ht), zero_add,
          ← F.intervalIntegral_comp_comm (hext.intervalIntegrable _ _)]
        have hF (p : ℝ) : F (ext p) = 0 :=
          flowDefect_eq_zero hφ (hd _ (hsub (projIcc l r hlr p).property)) _ _
        simp only [hF, intervalIntegral.integral_zero]
      have hw0 := flowDefect_eq_zero hφ (hw s (hsub hs)) x q
      change (P s).1 (φ q x) - (P s).1 (φ 0 x) - _ = _ at hP0
      change u s (φ q x) - u s (φ 0 x) - _ = _ at hw0
      rw [hp s hs] at hP0
      exact (sub_eq_zero.mp hP0).symm.trans (sub_eq_zero.mp hw0)
    have horbit (f : C(Y, E)) : Continuous (fun p => f (φ p x)) :=
      f.continuous.comp (hφ.comp (continuous_id.prodMk continuous_const))
    have hd' (f : C(Y, E)) : HasDerivAt (fun q => ∫ p in 0..q, f (φ p x)) (f x) 0 := by
      simpa only [hzero] using intervalIntegral.integral_hasDerivAt_right
        ((horbit f).intervalIntegrable 0 0)
        (horbit f).stronglyMeasurable.stronglyMeasurableAtFilter (horbit f).continuousAt
    exact (hd' (P s).2).unique ((hd' (w s)).congr_of_eventuallyEq (Eventually.of_forall hInt))
  exact ((ContinuousLinearMap.snd ℝ C(Y, E) C(Y, E)).hasFDerivAt.comp_hasDerivAt t hP)
    |>.congr_of_eventuallyEq (Filter.EventuallyEq.symm hea)

end Flow

private abbrev WordIndex (n : ℕ) := ↥(graphWordsThrough L n)
private abbrev WordJet (E : Type) (n : ℕ) := WordIndex n → E

private def wordIndex {n : ℕ} (w : List L) (hw : w.length ≤ n) : WordIndex n :=
  ⟨w, mem_graphWordsThrough.mpr hw⟩

private def jetRestrict {E : Type} {n : ℕ} (q : WordJet E (n + 1)) : WordJet E n :=
  fun w => q (wordIndex w (Nat.le_succ_of_le (mem_graphWordsThrough.mp w.property)))

private def jetShift {E : Type} {n : ℕ} (j : L) (q : WordJet E (n + 1)) : WordJet E n :=
  fun w => q (wordIndex (j :: w) (Nat.succ_le_succ (mem_graphWordsThrough.mp w.property)))

private noncomputable def prolongWord {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} (f : WordJet E d → F) :
    (w : List L) → WordJet E (d + w.length) → F
  | [], q => f q
  | j :: w, q => fderiv ℝ (prolongWord f w) (jetRestrict q) (jetShift j q)

private theorem contDiff_prolongWord {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : WordJet E d → F}
    (hf : ContDiff ℝ ∞ f) (w : List L) : ContDiff ℝ ∞ (prolongWord f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    have h₁ : ContDiff ℝ ∞ (@jetRestrict E (d + w.length)) :=
      contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
    have h₂ : ContDiff ℝ ∞ (@jetShift E (d + w.length) j) :=
      contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
    exact ((ih.fderiv_right (by simp)).comp h₁).clm_apply h₂

private def collectJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    (WordIndex n → C(X, E)) →L[ℝ] C(X, WordJet E n) where
  toFun q := ⟨fun x w => q w x, continuous_pi fun w => (q w).continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_pi fun w => ((continuous_apply w).comp continuous_fst).eval continuous_snd)

private def sectionJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : List L → ℝ → C(X, E)) (n : ℕ) (t : ℝ) : C(X, WordJet E n) :=
  collectJet n fun w => P w t

private noncomputable def sectionProlong {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : WordJet E d → F}
    (hf : ContDiff ℝ ∞ f) (P : List L → ℝ → C(X, E)) (w : List L) (t : ℝ) : C(X, F) :=
  (⟨prolongWord f w, (contDiff_prolongWord hf w).continuous⟩ : C(WordJet E (d + w.length), F)).comp
    (sectionJet P _ t)

private theorem contDiffOn_sectionProlong {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : WordJet E d → F}
    (hf : ContDiff ℝ ∞ f) {P : List L → ℝ → C(X, E)} {s : Set ℝ} {n : ℕ}
    (w : List L) (hP : ∀ v, v.length ≤ d + w.length → ContDiffOn ℝ n (P v) s) :
    ContDiffOn ℝ n (sectionProlong hf P w) s := by
  have hj : ContDiffOn ℝ n (sectionJet P (d + w.length)) s :=
    (collectJet (E := E) (d + w.length)).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun (v : WordIndex (d + w.length)) => hP v
        (mem_graphWordsThrough.mp v.property))
  exact ((contDiff_continuousMap_postcomp (K := X) (contDiff_prolongWord hf w)).of_le
    (by simp : (n : ℕ∞ω) ≤ ∞)).comp_contDiffOn hj

private theorem hasDerivAt_sectionProlong_flow {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : WordJet E d → F}
    (hf : ContDiff ℝ ∞ f) {J : ℝ} {P : List L → ℝ → C(X, E)} {t : ℝ}
    (w : List L) (j : L) (r : ℝ) (x : X)
    (hP : ∀ v, v.length ≤ d + w.length → HasDerivAt (fun s => P v t (flow J j s x))
      (P (j :: v) t (flow J j r x)) r) :
    HasDerivAt (fun s => sectionProlong hf P w t (flow J j s x))
      (sectionProlong hf P (j :: w) t (flow J j r x)) r := by
  have hj : HasDerivAt (fun s => sectionJet P (d + w.length) t (flow J j s x))
      (jetShift j (sectionJet P (d + w.length + 1) t (flow J j r x))) r :=
    hasDerivAt_pi.mpr fun v => hP v (mem_graphWordsThrough.mp v.property)
  exact (((contDiff_prolongWord hf w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hj)

private theorem finiteFlow_add (J : ℝ) (j : L) (s r : ℝ) (x : X) :
    flow J j (s + r) x = flow J j r (flow J j s x) := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  change traceFlow J j (s + r) (traceCoverMap p) = _
  rw [← traceCoverMap_flow]
  change traceCoverMap (traceCoverFlow J j (s + r) p) =
    traceFlow J j r (traceFlow J j s (traceCoverMap p))
  rw [← traceCoverMap_flow, ← traceCoverMap_flow]
  apply congrArg traceCoverMap
  have he := traceAmbientFlow_add J j s r (traceCoverAmbient p)
  simp only [← traceCoverAmbient_flow] at he
  exact Prod.ext (congrArg (fun q : TraceAmbient => q.1) he)
    (Subtype.ext (congrArg (fun q : TraceAmbient => q.2) he))

private theorem exists_backgroundWords (J : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z))) :
    ∃ BW : List L → ℝ → C(X, FiniteAcousticBackground), BW [] = B ∧
      (∀ w, ContDiff ℝ ∞ (BW w)) ∧
      ∀ t w j r x, HasDerivAt (fun s => BW w t (flow J j s x))
        (BW (j :: w) t (flow J j r x)) r := by
  obtain ⟨_, hc, hd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let BW (w : List L) (t : ℝ) : C(X, FiniteAcousticBackground) :=
    ⟨finiteTrialWord J w (B t), (hc w).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨BW, funext fun t => ContinuousMap.ext fun x => rfl, ?_, ?_⟩
  · intro w
    obtain ⟨Fw, hFw, hr⟩ := ambient_background_word J B F hF
      (fun p => hB p.1 p.2.1 p.2.2) w
    exact contDiff_background_of_cover (BW w) Fw hFw hr
  · intro t w j r x
    have h := (hd t w j (flow J j r x) 0).hasDerivAt
    have he (s : ℝ) : flow J j s x = flow J j (s - r) (flow J j r x) := by
      rw [← finiteFlow_add, show r + (s - r) = s by ring]
    change HasDerivAt (fun s => BW w t (flow J j s (flow J j r x)))
      (BW (j :: w) t (flow J j r x)) 0 at h
    have h' := h
    rw [← sub_self r] at h'
    exact (h'.comp_sub_const r r).congr_of_eventuallyEq
      (Eventually.of_forall fun s => congrArg (BW w t) (he s))

private def pairSections {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(X, E) × C(X, F) →L[ℝ] C(X, E × F) where
  toFun p := p.1.prodMk p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd))

private theorem hasDerivAt_words_of_sectionProlong {a b J : ℝ} {k : ℕ}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : List L → ℝ → C(X, E)} {f : WordJet E 1 → Vec} (hf : ContDiff ℝ ∞ f)
    (hP : ∀ w, w.length ≤ k → ContinuousOn (P w) (Ioo a b))
    (hPs : ∀ t ∈ Ioo a b, ∀ w, w.length < k → ∀ j r x,
      HasDerivAt (fun s => P w t (flow J j s x)) (P (j :: w) t (flow J j r x)) r)
    (hGs : ∀ t ∈ Ioo a b, ∀ w, w.length < k → ∀ j r x,
      HasDerivAt (fun s => G w t (flow J j s x)) (G (j :: w) t (flow J j r x)) r)
    (hV : EqOn V (sectionProlong hf P []) (Ioo a b))
    (hGt : ∀ t ∈ Ioo a b, HasDerivAt (G []) (V t) t)
    (w : List L) (hw : w.length + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (G w) (sectionProlong hf P w t) t := by
  have hc (v : List L) (hv : v.length + 1 ≤ k) : ContinuousOn (sectionProlong hf P v) (Ioo a b) :=
    (contDiffOn_sectionProlong (n := 0) hf v fun u hu => contDiffOn_zero.mpr
      (hP u (hu.trans (by omega)))).continuousOn
  induction w generalizing t with
  | nil => rw [← hV ht]; exact hGt t ht
  | cons j w ih =>
    have hw' : w.length + 1 ≤ k := by simp only [List.length_cons] at hw; omega
    refine hasDerivAt_flow_word_of_hasDerivAt (continuous_finiteAcousticTangentialFlow J j)
      (fun x => by rw [finiteAcousticTangentialFlow_zero]; rfl)
      (hc w hw') (hc (j :: w) hw) (fun t ht => ih hw' ht)
      (fun t ht x r => hGs t ht w (by omega) j r x) (fun t ht x r => ?_) ht
    apply hasDerivAt_sectionProlong_flow
    intro v hv
    exact hPs t ht v (by simp only [List.length_cons] at hw; omega) j r x

private theorem contDiff_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun q => (Matrix.of (A q)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => (contDiff_pi.mp ((contDiff_pi.mp hA) (σ i))) i)

private theorem contDiff_mulVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat} {v : E → Vec} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun q => Matrix.of (A q) *ᵥ v q) := by
  apply contDiff_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact ContDiff.sum fun j _ => ((contDiff_pi.mp ((contDiff_pi.mp hA) i)) j).mul
    ((contDiff_pi.mp hv) j)

private theorem det_ne_zero_of_finite_mass {A : Mat} {c : ℝ} (hc : 0 < c)
    (h : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of A *ᵥ z)) :
    (Matrix.of A).det ≠ 0 := by
  intro hz
  obtain ⟨z, hzn, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hs : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      contrapose! hzn
      exact funext hzn
    exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (z i))
      (Finset.mem_univ i))
  have hh := h z
  rw [hAz, dotProduct_zero] at hh
  exact (not_lt_of_ge hh) (mul_pos hc hs)

private theorem exists_smooth_resolved_mass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E → Mat} {R : E → Vec}
    (hA : ContDiff ℝ ∞ A) (hR : ContDiff ℝ ∞ R) {K : Set E} (hK : IsCompact K)
    (hAK : ∀ q ∈ K, (Matrix.of (A q)).det ≠ 0) :
    ∃ f : E → Vec, ContDiff ℝ ∞ f ∧ ∀ q ∈ K, ∀ z : Vec,
      Matrix.of (A q) *ᵥ z = R q → f q = z := by
  let U := {q | (Matrix.of (A q)).det ≠ 0}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage (contDiff_det hA).continuous
  let f (q : E) := (Matrix.of (A q)).det⁻¹ • Matrix.cramer (Matrix.of (A q)) (R q)
  have hcr : ContDiff ℝ ∞ (fun q => Matrix.cramer (Matrix.of (A q)) (R q)) := by
    apply contDiff_pi.mpr
    intro i
    simp only [Matrix.cramer_apply]
    refine contDiff_det (A := fun q i' j => (Matrix.of (A q)).updateCol i (R q) i' j) ?_
    apply contDiff_pi.mpr
    intro i'
    apply contDiff_pi.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Matrix.updateCol_self] using (contDiff_pi.mp hR) i'
    · simpa only [Matrix.updateCol_ne h, Matrix.of_apply] using
        (contDiff_pi.mp ((contDiff_pi.mp hA) i')) j
  have hf : ContDiffOn ℝ ∞ f U := ((contDiff_det hA).contDiffOn.inv (fun _ h => h)).smul hcr.contDiffOn
  obtain ⟨N, _, hKN, F, hF, he⟩ := exists_smooth_eqOn_open_near_compact hU hK hAK hf
  refine ⟨F, hF, fun q hq z hz => ?_⟩
  rw [he (hKN hq)]
  dsimp only [f]
  rw [← hz, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hAK q hq), one_smul]

noncomputable local instance finitePhysicalMixedWordsInst2 : NormedAddCommGroup FiniteAcousticPoint := inferInstanceAs
  (NormedAddCommGroup (FiniteAcousticBackground × Vec))

noncomputable local instance finitePhysicalMixedWordsInst3 : NormedSpace ℝ FiniteAcousticPoint := inferInstanceAs
  (NormedSpace ℝ (FiniteAcousticBackground × Vec))

noncomputable local instance finitePhysicalMixedWordsInst4 : TopologicalSpace FiniteAcousticPoint := inferInstanceAs
  (TopologicalSpace (FiniteAcousticBackground × Vec))

local instance finitePhysicalMixedWordsInst5 : FiniteDimensional ℝ FiniteAcousticPoint := inferInstanceAs
  (FiniteDimensional ℝ (FiniteAcousticBackground × Vec))

private theorem FiniteAcousticLocalEvolution.exists_smooth_word_velocity
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (hk : 1 ≤ k) {BW : List L → ℝ → C(X, FiniteAcousticBackground)}
    (hBW : BW [] = B) (hBWc : ∀ w, ContinuousOn (BW w) (Icc a b)) :
    let P (w : List L) (t : ℝ) := (BW w t).prodMk (G w t)
    ∃ f : WordJet FiniteAcousticPoint 1 → Vec, ∃ hf : ContDiff ℝ ∞ f,
      EqOn V (sectionProlong hf P []) (Icc a b) := by
  intro P
  let I := Icc a b
  have hP (w : List L) (hw : w.length ≤ k) : ContinuousOn (P w) I :=
    pairSections.continuous.comp_continuousOn ((hBWc w).prodMk (hL.2.2.1 w hw))
  let p (q : I × X) := P [] q.1 q.2
  have hpc : Continuous p :=
    ((continuousOn_iff_continuous_domRestrict.mp (hP [] (Nat.zero_le k))).comp continuous_fst).eval
      continuous_snd
  have hdom (t : I) (x : X) : p (t, x) ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
    change (BW [] t x, G [] t x) ∈ _
    rw [hBW]
    exact ((hL.2.2.2.2 t t.property).2 x).1
  obtain ⟨N, _, hKN, C, hC, he⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) (isCompact_range hpc)
    (show range p ⊆ _ from fun _ ⟨⟨t, x⟩, e⟩ => e ▸ hdom t x)
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  let nil : WordIndex 1 := wordIndex [] (by decide)
  let one (j : L) : WordIndex 1 := wordIndex [j] (Nat.le_refl 1)
  let Q := WordJet FiniteAcousticPoint 1
  let A (q : Q) := (C (q nil)).1
  let D (q : Q) (j : L) := (q (one j)).2
  let Cq (q : Q) := C (q nil)
  let R (q : Q) := Matrix.of (Cq q).2.2.1 *ᵥ (q nil).2 + (Cq q).2.2.2 -
    ∑ j, Matrix.of ((Cq q).2.1 j) *ᵥ finiteAcousticClockDirections Ω (D q) j
  have hCq : ContDiff ℝ ∞ Cq := hC.comp (contDiff_apply ℝ _ nil)
  have hD (j : L) : ContDiff ℝ ∞ (fun q => D q j) := (contDiff_apply ℝ _ (one j)).snd
  have hclock (j : Fin 4) : ContDiff ℝ ∞ (fun q => finiteAcousticClockDirections Ω (D q) j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [finiteAcousticClockDirections_zero]
      exact (contDiff_const (c := Ω.1)).smul (hD (.inl 0)) |>.add
        ((contDiff_const (c := Ω.2)).smul (hD (.inl 1)))
    · simpa only [finiteAcousticClockDirections_succ] using hD (.inr i)
  have hR : ContDiff ℝ ∞ R :=
    ((contDiff_mulVec hCq.snd.snd.fst (contDiff_apply ℝ _ nil).snd).add hCq.snd.snd.snd).sub
      (ContDiff.sum fun j _ => contDiff_mulVec ((contDiff_pi.mp hCq.snd.fst) j) (hclock j))
  let q (y : I × X) : Q := sectionJet P 1 y.1 y.2
  have hqc : Continuous q := continuous_pi fun (i : WordIndex 1) =>
    ((continuousOn_iff_continuous_domRestrict.mp (hP i ((mem_graphWordsThrough.mp i.property).trans hk))).comp
      continuous_fst).eval continuous_snd
  have hCeq (t : I) (x : X) : Cq (q (t, x)) =
      let C' := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
      (C'.1 x, fun j => C'.2.1 j x, C'.2.2.1 x, C'.2.2.2 x) := by
    change C (p (t, x)) = _
    rw [he (hKN (mem_range_self (t, x)))]
    have hp : ∀ x : X, ((B t).prodMk (G [] t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      fun x => ((hL.2.2.2.2 t t.property).2 x).1
    rw [finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _ hp x]
    change finiteAcousticPointCoefficients mode ε α ℓ δ γ (BW [] t x, G [] t x) = _
    rw [hBW]
    rfl
  have hmass (t : I) (x : X) : (Matrix.of (A (q (t, x)))).det ≠ 0 := by
    apply det_ne_zero_of_finite_mass hc
    change ∀ z, _ ≤ z ⬝ᵥ (Matrix.of (Cq (q (t, x))).1 *ᵥ z)
    rw [hCeq t x]
    exact ((hL.2.2.2.2 t t.property).2 x).2.1
  obtain ⟨f, hf, hfsolve⟩ := exists_smooth_resolved_mass hCq.fst hR (isCompact_range hqc)
    (fun _ ⟨⟨t, x⟩, e⟩ => e ▸ hmass t x)
  refine ⟨f, hf, fun t ht => ContinuousMap.ext fun x => ?_⟩
  change V t x = f (q (⟨t, ht⟩, x))
  symm
  apply hfsolve _ (mem_range_self (f := q) (⟨t, ht⟩, x))
  dsimp only [R]
  rw [hCeq ⟨t, ht⟩ x]
  exact eq_sub_iff_add_eq.mpr (((hL.2.2.2.2 t ht).2 x).2.2)

/-- Appendix B.2: on an actual finite physical evolution, a spatial word of length `l` has `n`
continuous time derivatives whenever `l + n ≤ k`. Each time step solves the positive mass equation
and uses one more spatial order; no time jets of the solution are assumed. The conclusion is in the
continuous-section norm. -/
theorem FiniteAcousticLocalEvolution.contDiffOn_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (n : ℕ) (w : List L) (hw : w.length + n ≤ k) : ContDiffOn ℝ n (G w) (Ioo a b) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
    obtain ⟨f, hf, hV⟩ := hL.exists_smooth_word_velocity hc hk hBW
      (fun v => (hBWt v).continuous.continuousOn)
    let P (v : List L) (t : ℝ) := (BW v t).prodMk (G v t)
    have hP (v : List L) (j : ℕ) (hv : ContDiffOn ℝ j (G v) (Ioo a b)) :
        ContDiffOn ℝ j (P v) (Ioo a b) := (pairSections (E := FiniteAcousticBackground)
          (F := Vec)).contDiff.comp_contDiffOn
      (((hBWt v).of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffOn.prodMk hv)
    have hGs (t : ℝ) (ht : t ∈ Ioo a b) (v : List L) (hv : v.length < k) (j : L) (r : ℝ) (x : X) :
        HasDerivAt (fun s => G v t (flow J j s x)) (G (j :: v) t (flow J j r x)) r :=
      ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt).comp_hasDerivAt r
        (hL.2.2.2.1 t (Ioo_subset_Icc_self ht) v hv j r)
    have htime (v : List L) (hv : v.length + 1 ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (G v) (sectionProlong hf P v t) t :=
      hasDerivAt_words_of_sectionProlong hf
        (fun u hu => (hP u 0 (contDiffOn_zero.mpr ((hL.2.2.1 u hu).mono Ioo_subset_Icc_self))).continuousOn)
        (fun s hs u hu j r x => (hBWs s u j r x).prodMk (hGs s hs u hu j r x)) hGs
        (hV.mono Ioo_subset_Icc_self)
        (fun s hs => (hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)) v hv ht
    induction n generalizing w with
    | zero => exact contDiffOn_zero.mpr ((hL.2.2.1 w (by omega)).mono Ioo_subset_Icc_self)
    | succ n ih =>
      have hw' : w.length + 1 ≤ k := by omega
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht => (htime w hw' t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (contDiffOn_sectionProlong hf w fun v hv => hP v n (ih v (by omega))).congr
        (fun t ht => (htime w hw' t ht).deriv)
  · have hn : n = 0 := by omega
    subst n
    exact contDiffOn_zero.mpr ((hL.2.2.1 w (by omega)).mono Ioo_subset_Icc_self)

section FlowTime

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem flow_hasDerivAt_of_timeDeriv {φ : ℝ → Y → Y}
    (hφ : Continuous (uncurry φ)) {u w : ℝ → C(Y, E)} {v z : C(Y, E)} {t : ℝ}
    (hu : HasDerivAt u v t) (hw : HasDerivAt w z t)
    (h : ∀ᶠ s in 𝓝 t, ∀ x r, HasDerivAt (fun q => u s (φ q x)) (w s (φ r x)) r)
    (x : Y) (r : ℝ) : HasDerivAt (fun q => v (φ q x)) (z (φ r x)) r := by
  have he (r : ℝ) : flowDefect hφ x r (v, z) = 0 := by
    let D := flowDefect (E := E) hφ x r
    have hd := D.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hw)
    exact hd.unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
      (h.mono fun s hs => flowDefect_eq_zero hφ hs x r))
  have hz : Continuous (fun q => z (φ q x)) :=
    z.continuous.comp (hφ.comp (continuous_id.prodMk continuous_const))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable 0 r)
    hz.stronglyMeasurable.stronglyMeasurableAtFilter hz.continuousAt).const_add (v (φ 0 x))
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    have hs := he s
    change v (φ s x) - v (φ 0 x) - (∫ p in 0..s, z (φ p x)) = 0 at hs
    exact eq_add_of_sub_eq' (sub_eq_zero.mp hs))

end FlowTime

private theorem hasDerivAt_iteratedDeriv_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} {n : ℕ} (ht : t ∈ Ioo a b)
    (hu : ContDiffOn ℝ ((n : ℕ∞ω) + 1) u (Ioo a b)) :
    HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u t) t := by
  rw [iteratedDeriv_succ]
  have h := hu.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast Nat.lt_succ_self n) isOpen_Ioo.uniqueDiffOn
  exact (((h t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht,
      fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm⟩)).hasDerivAt

/-- Proposition 4.6, Step 3 of the proof: the spatial derivative of a scaled time word is the same
scaled derivative of the prefixed space word. The total spare order for this operation is one,
including for nontrivial spatial flows. -/
theorem FiniteAcousticLocalEvolution.hasDerivAt_scaled_time_word_flow
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (n : ℕ) (w : List L) (hw : w.length + n + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b)
    (j : L) (r : ℝ) (x : X) :
    HasDerivAt (fun s => ε ^ (2 * n) • iteratedDeriv n (G w) t (flow J j s x))
      (ε ^ (2 * n) • iteratedDeriv n (G (j :: w)) t (flow J j r x)) r := by
  suffices h : HasDerivAt (fun s => iteratedDeriv n (G w) t (flow J j s x))
      (iteratedDeriv n (G (j :: w)) t (flow J j r x)) r from
    h.fun_const_smul (ε ^ (2 * n))
  induction n generalizing t x r with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt).comp_hasDerivAt r
      (hL.2.2.2.1 t (Ioo_subset_Icc_self ht) w (by omega) j r)
  | succ n ih =>
    apply flow_hasDerivAt_of_timeDeriv (continuous_finiteAcousticTangentialFlow J j)
      (u := iteratedDeriv n (G w)) (w := iteratedDeriv n (G (j :: w)))
    · exact hasDerivAt_iteratedDeriv_Ioo ht (by
        simpa only [Nat.cast_succ] using hL.contDiffOn_words hc F hF hB (n + 1) w (by omega))
    · exact hasDerivAt_iteratedDeriv_Ioo ht (by
        simpa only [Nat.cast_succ] using hL.contDiffOn_words hc F hF hB (n + 1) (j :: w)
          (by simp only [List.length_cons]; omega))
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact fun y p => ih (by omega) hs p y

private theorem FiniteAcousticLocalEvolution.contDiffAt_wordCoefficients
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k n : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hB : ContDiff ℝ ∞ B) (hG : ContDiffOn ℝ n (G []) (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    ContDiffAt ℝ n (fun s =>
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))
      (C.1 x, (fun j => C.2.1 j x), C.2.2.1 x, C.2.2.2 x)) t := by
  let P (s : ℝ) : FiniteAcousticPoint := (B s x, G [] s x)
  have hP : ContDiffAt ℝ n P t :=
    (((ContinuousMap.evalCLM ℝ x : C(X, FiniteAcousticBackground) →L[ℝ] _).contDiff.contDiffAt).comp
      t ((hB.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt)).prodMk
    (((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] _).contDiff.contDiffAt).comp
      t (hG.contDiffAt (isOpen_Ioo.mem_nhds ht)))
  have hdomain (s : ℝ) (hs : s ∈ Icc a b) (x : X) := ((hL.2.2.2.2 s hs).2 x).1
  apply (((contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).of_le
    (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
    ((isOpen_finiteAcousticPointDomain mode hε α ℓ γ).mem_nhds (hdomain t (Ioo_subset_Icc_self ht) x)))
      |>.comp t hP |>.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _ (hdomain s hs) x

/-- Section 4.4, (4.29): the first scaled-time equation needs no extra assumed solution jets once
two spatial orders are available. The differentiated mass is part of the reaction, as in
`scaled_time_commuted_equation`. -/
theorem FiniteAcousticLocalEvolution.scaled_time_commuted_equation_of_two_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (hk : 2 ≤ k) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    let C (s : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))
    let A (s : ℝ) := (C s).1 x
    let R (s : ℝ) := (C s).2.2.1 x
    let f (s : ℝ) := (C s).2.2.2 x
    let S (j : L) (s : ℝ) := finiteAcousticGeneratorFlux Ω (C s).2.1 j x
    Matrix.of (A t) *ᵥ (ε ^ 2 • deriv (fun s => V s x) t) +
      (∑ j, Matrix.of (S j t) *ᵥ (ε ^ 2 • deriv (fun s => G [j] s x) t)) =
    (Matrix.of (R t) - Matrix.of (deriv A t)) *ᵥ (ε ^ 2 • V t x) +
      ε ^ 2 • (Matrix.of (deriv R t) *ᵥ G [] t x + deriv f t -
        ∑ j, Matrix.of (deriv (S j) t) *ᵥ G [j] t x) := by
  intro C A R f S
  have hBc := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1
  have hC := hL.contDiffAt_wordCoefficients (n := 1) hBc
    (hL.contDiffOn_words hc F hF hB 1 [] (by simpa using (show 1 ≤ k by omega))) ht x
  have hS (j : L) : DifferentiableAt ℝ (S j) t := by
    have hP (i : Fin 4) : DifferentiableAt ℝ (fun s => (C s).2.1 i x) t :=
      ((contDiffAt_pi.mp hC.snd.fst) i).differentiableAt one_ne_zero
    have hEq (s : ℝ) : S j s = finiteAcousticGeneratorFlux Ω (fun i => (C s).2.1 i x) j :=
      map_finiteAcousticGeneratorFlux (ContinuousMap.evalCLM ℝ x).toLinearMap Ω (C s).2.1 j
    rw [funext hEq]
    rcases j with j | j
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [finiteAcousticGeneratorFlux_inl_zero] using ((hP 0).hasDerivAt.fun_const_smul Ω.1).differentiableAt
      · rw [show i.succ = (1 : Fin 2) by fin_cases i; rfl]
        simpa only [finiteAcousticGeneratorFlux_inl_one] using ((hP 0).hasDerivAt.fun_const_smul Ω.2).differentiableAt
    · simpa only [finiteAcousticGeneratorFlux_inr] using hP j.succ
  have hG (j : L) : DifferentiableAt ℝ (fun s => G [j] s x) t :=
    (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).differentiableAt.comp t
      ((hL.contDiffOn_words hc F hF hB 1 [j] hk).contDiffAt
        (isOpen_Ioo.mem_nhds ht)).differentiableAt_one
  have hV : DifferentiableAt ℝ (fun s => V s x) t := by
    have h := hasDerivAt_iteratedDeriv_Ioo (n := 1) ht
      (hL.contDiffOn_words hc F hF hB 2 [] hk)
    have hd : DifferentiableAt ℝ (fun s => deriv (G []) s) t := by
      simpa only [iteratedDeriv_one] using h.differentiableAt
    apply ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).differentiableAt.comp t hd).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have he := (hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    change V s x = deriv (G []) s x
    rw [he.deriv]
  exact hL.scaled_time_commuted_equation ht x _ _ _ _ _ _
    (hC.fst.differentiableAt one_ne_zero).hasDerivAt
    (hC.snd.snd.fst.differentiableAt one_ne_zero).hasDerivAt (fun j => (hS j).hasDerivAt)
    (hC.snd.snd.snd.differentiableAt one_ne_zero).hasDerivAt hV.hasDerivAt
    (fun j => (hG j).hasDerivAt)

private theorem norm_mixed_mulVec_le (A : Mat) (z : Vec) :
    ‖Matrix.of A *ᵥ z‖ ≤ 6 * ‖A‖ * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ j : Fin 6, ‖A i j * z j‖) ≤ ∑ _j : Fin 6, ‖A‖ * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        (norm_le_pi_norm z j) (norm_nonneg _) (norm_nonneg _)
    _ = 6 * ‖A‖ * ‖z‖ := by simp [mul_assoc]

private theorem norm_first_commutator_le {R : Mat} {f u : Vec} {S : L → Mat} {d : L → Vec}
    {D : ℝ} (hD : 0 ≤ D) (hR : ‖R‖ ≤ D) (hf : ‖f‖ ≤ D) (hS : ∀ j, ‖S j‖ ≤ D) :
    ‖Matrix.of R *ᵥ u + f - ∑ j, Matrix.of (S j) *ᵥ d j‖ ≤
      6 * D * (1 + ‖u‖ + ∑ j, ‖d j‖) := by
  have h₁ := (norm_mixed_mulVec_le R u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (by norm_num)) (norm_nonneg u))
  have h₂ : ‖∑ j, Matrix.of (S j) *ᵥ d j‖ ≤ 6 * D * ∑ j, ‖d j‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_mixed_mulVec_le (S j) (d j)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS j) (by norm_num)) (norm_nonneg _)))
  have hb := (norm_sub_le (Matrix.of R *ᵥ u + f) (∑ j, Matrix.of (S j) *ᵥ d j)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hf)) h₂)
  rw [mul_add, mul_add, mul_one]
  linarith only [hb, hD]

/-- Section 4.4, (4.29): a compact admissible coefficient range bounds the first scaled time
commutator. The only derivative bound entering the constant is a bound on the first scaled
derivative of the point data. The mass derivative (used in the reaction) has the same compact-range
bound. -/
theorem exists_bound_finiteAcoustic_first_scaled_time_commutator
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {p : ℝ → FiniteAcousticPoint} {v : FiniteAcousticPoint} {t : ℝ},
      p t ∈ K → HasDerivAt p v t → ‖ε ^ 2 • v‖ ≤ M →
      let F (s : ℝ) := finiteAcousticPointCoefficients mode ε α ℓ δ γ (p s)
      let A (s : ℝ) := (F s).1
      let R (s : ℝ) := (F s).2.2.1
      let f (s : ℝ) := (F s).2.2.2
      let S (j : L) (s : ℝ) := finiteAcousticGeneratorFlux Ω (F s).2.1 j
      ‖ε ^ 2 • deriv A t‖ ≤ C ∧ ∀ u : Vec, ∀ d : L → Vec,
      ‖ε ^ 2 • (Matrix.of (deriv R t) *ᵥ u + deriv f t -
        ∑ j, Matrix.of (deriv (S j) t) *ᵥ d j)‖ ≤ C * (1 + ‖u‖ + ∑ j, ‖d j‖) := by
  let F := expandAcousticPointCoefficients Ω ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ
  let U := finiteAcousticPointDomain mode ε α ℓ γ
  have hU : IsOpen U := isOpen_finiteAcousticPointDomain mode hε α ℓ γ
  have hF : ContDiffOn ℝ 1 F U := (contDiff_expandAcousticPointCoefficients Ω).comp_contDiffOn
    ((contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).of_le (by simp))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  let D₀ := max D 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hDM : 0 ≤ D₀ * M := mul_nonneg hD₀ hM
  refine ⟨6 * (D₀ * M), by positivity, ?_⟩
  intro p v t hp hd hv C A R f S
  let T := fderiv ℝ F (p t)
  have hdF : HasDerivAt (F ∘ p) (T v) t :=
    ((hF.contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  have hT : ‖ε ^ 2 • T v‖ ≤ D₀ * M := by
    rw [← map_smul]
    exact (T.le_opNorm _).trans (mul_le_mul ((hD _ hp).trans (le_max_left _ _)) hv
      (norm_nonneg _) hD₀)
  have hA : deriv A t = (T v).1 :=
    ((ContinuousLinearMap.fst ℝ Mat ((L → Mat) × Mat × Vec)).hasFDerivAt.comp_hasDerivAt t hdF).deriv
  have htail := (ContinuousLinearMap.snd ℝ Mat ((L → Mat) × Mat × Vec)).hasFDerivAt.comp_hasDerivAt t hdF
  have htail' := (ContinuousLinearMap.snd ℝ (L → Mat) (Mat × Vec)).hasFDerivAt.comp_hasDerivAt t htail
  have hR : deriv R t = (T v).2.2.1 :=
    ((ContinuousLinearMap.fst ℝ Mat Vec).hasFDerivAt.comp_hasDerivAt t htail').deriv
  have hf : deriv f t = (T v).2.2.2 :=
    ((ContinuousLinearMap.snd ℝ Mat Vec).hasFDerivAt.comp_hasDerivAt t htail').deriv
  have hS (j : L) : deriv (S j) t = (T v).2.1 j := (hasDerivAt_pi.mp hdF.snd.fst j).deriv
  constructor
  · rw [hA]
    exact ((norm_fst_le (ε ^ 2 • T v)).trans hT).trans (by linarith only [hDM])
  · intro u d
    have hR' : ‖ε ^ 2 • deriv R t‖ ≤ D₀ * M := by
      rw [hR]
      exact (norm_fst_le ((ε ^ 2 • T v).2.2)).trans
        ((norm_snd_le ((ε ^ 2 • T v).2)).trans ((norm_snd_le (ε ^ 2 • T v)).trans hT))
    have hf' : ‖ε ^ 2 • deriv f t‖ ≤ D₀ * M := by
      rw [hf]
      exact (norm_snd_le ((ε ^ 2 • T v).2.2)).trans
        ((norm_snd_le ((ε ^ 2 • T v).2)).trans ((norm_snd_le (ε ^ 2 • T v)).trans hT))
    have hS' (j : L) : ‖ε ^ 2 • deriv (S j) t‖ ≤ D₀ * M := by
      rw [hS]
      exact (norm_le_pi_norm ((ε ^ 2 • T v).2.1) j).trans
        ((norm_fst_le ((ε ^ 2 • T v).2)).trans ((norm_snd_le (ε ^ 2 • T v)).trans hT))
    simp only [smul_sub, smul_add, Finset.smul_sum, ← Matrix.smul_mulVec]
    exact norm_first_commutator_le hDM hR' hf' hS'

/-- Section 4.4, (4.29): the compact-range commutator bound read back on the actual finite
evolution. Only the first scaled background and state velocities enter the low-order bound.
-/
theorem FiniteAcousticLocalEvolution.exists_bound_scaled_time_source
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hB : ContDiff ℝ 1 B) {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hrange : ∀ t ∈ Ioo a b, ∀ x, (B t x, G [] t x) ∈ K)
    {M : ℝ} (hM : 0 ≤ M)
    (hvelocity : ∀ t ∈ Ioo a b, ∀ x, ‖ε ^ 2 • ((deriv B t) x, V t x)‖ ≤ M) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ Ioo a b, ∀ x : X,
      let C (s : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))
      let R (s : ℝ) := (C s).2.2.1 x
      let f (s : ℝ) := (C s).2.2.2 x
      let S (j : L) (s : ℝ) := finiteAcousticGeneratorFlux Ω (C s).2.1 j x
      ‖ε ^ 2 • (Matrix.of (deriv R t) *ᵥ G [] t x + deriv f t -
        ∑ j, Matrix.of (deriv (S j) t) *ᵥ G [j] t x)‖ ≤
        D * (1 + ‖G [] t x‖ + ∑ j, ‖G [j] t x‖) := by
  obtain ⟨D, hD, hb⟩ := exists_bound_finiteAcoustic_first_scaled_time_commutator
    mode hε α ℓ δ γ Ω hK hKU hM
  refine ⟨D, hD, ?_⟩
  intro t ht x C R f S
  let p (s : ℝ) : FiniteAcousticPoint := (B s x, G [] s x)
  have hvB := ((ContinuousMap.evalCLM ℝ x : C(X, FiniteAcousticBackground) →L[ℝ] _).hasFDerivAt).comp_hasDerivAt
    t ((hB.differentiable one_ne_zero t).hasDerivAt)
  have hvG := ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] _).hasFDerivAt.comp_hasDerivAt t
    ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hv : HasDerivAt p ((deriv B t) x, V t x) t := hvB.prodMk hvG
  have he : ∀ᶠ s in 𝓝 t, finiteAcousticPointCoefficients mode ε α ℓ δ γ (p s) =
      ((C s).1 x, fun i => (C s).2.1 i x, R s, f s) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    change finiteAcousticPointCoefficients mode ε α ℓ δ γ (((B s).prodMk (G [] s)) x) = _
    exact (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ ((B s).prodMk (G [] s))
      (fun y => ((hL.2.2.2.2 s hs).2 y).1) x).symm
  have hR : deriv R t = deriv (fun s => (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p s)).2.2.1) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [he] with s hs
    exact (congrArg (fun q : Mat × (Fin 4 → Mat) × Mat × Vec => q.2.2.1) hs).symm
  have hf : deriv f t = deriv (fun s => (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p s)).2.2.2) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [he] with s hs
    exact (congrArg (fun q : Mat × (Fin 4 → Mat) × Mat × Vec => q.2.2.2) hs).symm
  have hS (j : L) : deriv (S j) t = deriv (fun s => finiteAcousticGeneratorFlux Ω
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p s)).2.1 j) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [he] with s hs
    rw [hs]
    exact map_finiteAcousticGeneratorFlux (ContinuousMap.evalCLM ℝ x).toLinearMap Ω (C s).2.1 j
  simp only [hR, hf, hS]
  exact (hb (hrange t ht x) hv (hvelocity t ht x)).2 (G [] t x) (fun j => G [j] t x)

private theorem iteratedDeriv_mul_head_tail {a u : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (ha : ContDiffAt ℝ n a t) (hu : ContDiffAt ℝ n u t) :
    iteratedDeriv n (fun s => a s * u s) t = a t * iteratedDeriv n u t +
      ∑ r ∈ Finset.range n, ((n.choose (r + 1) : ℝ) * iteratedDeriv (r + 1) a t *
        iteratedDeriv (n - (r + 1)) u t) := by
  rw [iteratedDeriv_fun_mul ha hu, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, Nat.sub_zero, one_mul]
  exact add_comm _ _

private theorem iteratedDeriv_sum_mul_head_tail {ι : Type*} [Fintype ι]
    {a u : ι → ℝ → ℝ} {n : ℕ} {t : ℝ}
    (ha : ∀ j, ContDiffAt ℝ n (a j) t) (hu : ∀ j, ContDiffAt ℝ n (u j) t) :
    iteratedDeriv n (fun s => ∑ j, a j s * u j s) t =
      (∑ j, a j t * iteratedDeriv n (u j) t) +
      ∑ j, ∑ r ∈ Finset.range n, ((n.choose (r + 1) : ℝ) * iteratedDeriv (r + 1) (a j) t *
        iteratedDeriv (n - (r + 1)) (u j) t) := by
  rw [iteratedDeriv_fun_sum (fun j _ => (ha j).mul (hu j))]
  simp only [iteratedDeriv_mul_head_tail (ha _) (hu _), Finset.sum_add_distrib]

/-- Section 4.4, (4.29): the exact commuted equation at every pure time order, in the four physical
flux slots. The tails place at least one time letter on the corresponding coefficient. Consequently
each state-factor order in a tail is at most `n` (counting `V` and each flux direction as one). The
formula leaves the velocity mass contribution in the tail. -/
theorem FiniteAcousticLocalEvolution.pure_time_commuted_equation
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (n : ℕ) (hk : n + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) (i : Fin 6) :
    let C (s : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))
    let A (j : Fin 6) (s : ℝ) := (C s).1 x i j
    let R (j : Fin 6) (s : ℝ) := (C s).2.2.1 x i j
    let f (s : ℝ) := (C s).2.2.2 x i
    let S (p : Fin 4 × Fin 6) (s : ℝ) := (C s).2.1 p.1 x i p.2
    let v (j : Fin 6) (s : ℝ) := V s x j
    let u (j : Fin 6) (s : ℝ) := G [] s x j
    let d (p : Fin 4 × Fin 6) (s : ℝ) := finiteAcousticClockDirections Ω (fun l => G [l] s x) p.1 p.2
    let tail (a u : ℝ → ℝ) := ∑ r ∈ Finset.range n,
      ((n.choose (r + 1) : ℝ) * iteratedDeriv (r + 1) a t * iteratedDeriv (n - (r + 1)) u t)
    ε ^ (2 * n) * ((∑ j, A j t * iteratedDeriv (n + 1) (u j) t) + (∑ p, S p t * iteratedDeriv n (d p) t)) =
      ε ^ (2 * n) * ((∑ j, R j t * iteratedDeriv n (u j) t) + iteratedDeriv n f t +
        (∑ j, tail (R j) (u j)) - (∑ j, tail (A j) (v j)) - ∑ p, tail (S p) (d p)) := by
  intro C A R f S v u d tail
  have hBc := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1
  have hG := hL.contDiffOn_words hc F hF hB (n + 1) [] (by simpa only [List.length_nil, zero_add] using hk)
  have hC := hL.contDiffAt_wordCoefficients hBc (hG.of_le (by exact_mod_cast Nat.le_succ n)) ht x
  have hA (j) : ContDiffAt ℝ n (A j) t := (contDiffAt_pi.mp ((contDiffAt_pi.mp hC.fst) i)) j
  have hR (j) : ContDiffAt ℝ n (R j) t := (contDiffAt_pi.mp ((contDiffAt_pi.mp hC.snd.snd.fst) i)) j
  have hS (p) : ContDiffAt ℝ n (S p) t :=
    (contDiffAt_pi.mp ((contDiffAt_pi.mp ((contDiffAt_pi.mp hC.snd.fst) p.1)) i)) p.2
  have hf : ContDiffAt ℝ n f t := (contDiffAt_pi.mp hC.snd.snd.snd) i
  let ev (j : Fin 6) : C(X, Vec) →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp (ContinuousMap.evalCLM ℝ x)
  have hu₀ (j : Fin 6) : ContDiffOn ℝ (n + 1 : ℕ) (u j) (Ioo a b) :=
    (ev j).contDiff.comp_contDiffOn hG
  have hu (j) : ContDiffAt ℝ n (u j) t := ((hu₀ j).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
    (by exact_mod_cast Nat.le_succ n)
  have hv (j) : ContDiffAt ℝ n (v j) t := by
    have h := (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      (by simpa only [Nat.cast_succ] using hu₀ j)).2.2).contDiffAt (isOpen_Ioo.mem_nhds ht)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((ev j).hasFDerivAt.comp_hasDerivAt s
      ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2))).deriv.symm
  have hs₀ (l : L) (j : Fin 6) : ContDiffAt ℝ n (fun s => G [l] s x j) t :=
    (ev j).contDiff.contDiffAt.comp t ((hL.contDiffOn_words hc F hF hB n [l] (by
      simp only [List.length_cons, List.length_nil]; omega)).contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hd (p : Fin 4 × Fin 6) : ContDiffAt ℝ n (d p) t := by
    rcases p with ⟨l, j⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa only [d, finiteAcousticClockDirections_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using (contDiffAt_const (c := Ω.1)).mul (hs₀ (.inl 0) j) |>.add
          ((contDiffAt_const (c := Ω.2)).mul (hs₀ (.inl 1) j))
    · simpa only [d, finiteAcousticClockDirections_succ] using hs₀ (.inr l) j
  have he : (fun s => (∑ j, A j s * v j s) + ∑ p, S p s * d p s) =ᶠ[𝓝 t]
      (fun s => (∑ j, R j s * u j s) + f s) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have eq := congrFun ((hL.2.2.2.2 s hs).2 x).2.2 i
    simpa only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.add_apply, Finset.sum_apply,
      Fintype.sum_prod_type] using eq
  have eq := he.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_add (.sum fun j _ => (hA j).mul (hv j))
      (.sum fun p _ => (hS p).mul (hd p)),
    iteratedDeriv_fun_add (.sum fun j _ => (hR j).mul (hu j)) hf,
    iteratedDeriv_sum_mul_head_tail hA hv, iteratedDeriv_sum_mul_head_tail hS hd,
    iteratedDeriv_sum_mul_head_tail hR hu] at eq
  have huv (j : Fin 6) : iteratedDeriv (n + 1) (u j) t = iteratedDeriv n (v j) t := by
    rw [iteratedDeriv_succ']
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((ev j).hasFDerivAt.comp_hasDerivAt s
      ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2))).deriv
  simp only [huv, tail]
  congr 1
  linear_combination eq

end NLW
