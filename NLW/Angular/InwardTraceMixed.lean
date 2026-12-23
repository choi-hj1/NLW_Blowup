module

public import NLW.Angular.InwardTraceBounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of the inward trace

Spatial and torus directions act on the real chart and on the real lift of the torus.
The independent slow and fast radial variables are retained until physical evaluation.
-/

public section

open scoped ContDiff BigOperators

namespace NLW

section Words

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative in a fixed direction. -/
@[expose] noncomputable def inwardTraceDirectional (v : E) (f : E → ℝ) (p : E) : ℝ :=
  fderiv ℝ f p v

/-- A word of directional derivatives, with the head acting on the derivative of the tail. -/
@[expose] noncomputable def inwardTraceWord : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v :: w, f => inwardTraceDirectional v (inwardTraceWord w f)

/-- A fixed directional derivative of a smooth function is smooth. -/
theorem contDiff_inwardTraceDirectional {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (inwardTraceDirectional v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- A finite directional word preserves smoothness. -/
theorem contDiff_inwardTraceWord {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : List E) :
    ContDiff ℝ ∞ (inwardTraceWord w f) := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact contDiff_inwardTraceDirectional ih v

private theorem inwardTraceDirectional_comm (v w : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceDirectional v (inwardTraceDirectional w f) =
      inwardTraceDirectional w (inwardTraceDirectional v f) := by
  funext p
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have hs := (hf.contDiffAt (x := p)).isSymmSndFDerivAt
    (show minSmoothness ℝ 2 ≤ ∞ by simp)
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ f) p v =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) p w
  rw [(ContinuousLinearMap.apply ℝ ℝ w).fderiv_comp_left hd,
    (ContinuousLinearMap.apply ℝ ℝ v).fderiv_comp_left hd]
  exact hs.eq v w

/-- A fixed directional derivative can be moved across an entire mixed word. -/
theorem inwardTraceWord_directional (w : List E) (v : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceWord w (inwardTraceDirectional v f) =
      inwardTraceDirectional v (inwardTraceWord w f) := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp only [inwardTraceWord, ih]
    exact inwardTraceDirectional_comm u v (contDiff_inwardTraceWord hf w)

/-- The chain rule for a mixed word under a map with constant derivative. -/
theorem inwardTraceWord_comp (w : List E) {g : E → F} {L : E →L[ℝ] F}
    (hg : ∀ p, HasFDerivAt g L p) {f : F → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceWord w (f ∘ g) = inwardTraceWord (w.map L) f ∘ g := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [inwardTraceWord, List.map_cons, ih]
    funext p
    simp only [inwardTraceDirectional, Function.comp_apply]
    rw [fderiv_comp p ((contDiff_inwardTraceWord hf _).differentiable (by simp) (g p))
      (hg p).differentiableAt, (hg p).fderiv]
    rfl

private theorem inwardTraceWord_add (w : List E) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    inwardTraceWord w (fun p => f p + g p) =
      fun p => inwardTraceWord w f p + inwardTraceWord w g p := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [inwardTraceWord, ih]
    funext p
    have h := (((contDiff_inwardTraceWord hf w).differentiable (by simp) p).hasFDerivAt.add
      ((contDiff_inwardTraceWord hg w).differentiable (by simp) p).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) h

private theorem inwardTraceWord_const_mul (w : List E) (c : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    inwardTraceWord w (fun p => c * f p) = fun p => c * inwardTraceWord w f p := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [inwardTraceWord, ih]
    funext p
    unfold inwardTraceDirectional
    rw [fderiv_const_mul ((contDiff_inwardTraceWord hf w).differentiable (by simp) p)]
    rfl

private theorem inwardTraceWord_const (w : List E) (c : ℝ) :
    inwardTraceWord w (fun _ => c) = fun _ => if w = [] then c else 0 := by
  classical
  induction w with
  | nil => simp [inwardTraceWord]
  | cons v w ih =>
    rw [inwardTraceWord, ih]
    funext p
    simp only [inwardTraceDirectional, fderiv_const_apply, List.cons_ne_nil, ite_false]
    rfl

private theorem inwardTraceWord_sum (w : List E) (s : Finset ℕ) {f : ℕ → E → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ ∞ (f j)) :
    inwardTraceWord w (fun p => ∑ j ∈ s, f j p) =
      fun p => ∑ j ∈ s, inwardTraceWord w (f j) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.sum_empty, inwardTraceWord_const]
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, ContDiff ℝ ∞ (f i) := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj, inwardTraceWord_add w (hf j (Finset.mem_insert_self ..))
      (ContDiff.sum hs), ih hs]

end Words

/-- The two slow spatial coordinates and the two lifted torus coordinates. -/
abbrev InwardTraceParameters := (ℝ × ℝ) × (ℝ × ℝ)

/-- Parameter differentiation with the first component held fixed. -/
@[expose] noncomputable def inwardTraceParameterWord {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List InwardTraceParameters) (f : E × InwardTraceParameters → ℝ) :
    E × InwardTraceParameters → ℝ :=
  inwardTraceWord (w.map fun v => (0, v)) f

/-- Restricting a mixed parameter derivative to a slice equals differentiating the slice. -/
theorem inwardTraceParameterWord_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List InwardTraceParameters) {f : E × InwardTraceParameters → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : E) :
    (fun a => inwardTraceParameterWord w f (p, a)) =
      inwardTraceWord w (fun a => f (p, a)) := by
  let L := ContinuousLinearMap.inr ℝ E InwardTraceParameters
  have h (a : InwardTraceParameters) : HasFDerivAt (fun b => (p, b)) L a := by
    simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (L.hasFDerivAt (x := a)).const_add (p, 0)
  exact (inwardTraceWord_comp w h hf).symm

private theorem inwardTraceDirectional_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    {f : E × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) (a : InwardTraceParameters) :
    (fun p => inwardTraceDirectional (v, 0) f (p, a)) =
      inwardTraceDirectional v (fun p => f (p, a)) := by
  let L := ContinuousLinearMap.inl ℝ E InwardTraceParameters
  have h (p : E) : HasFDerivAt (fun q => (q, a)) L p := by
    simpa only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (L.hasFDerivAt (x := p)).add_const (0, a)
  exact (inwardTraceWord_comp [v] h hf).symm

/-- Substitution of the physical fast variable, leaving the four parameters unchanged. -/
@[expose] noncomputable def inwardTraceMixedEval (ε : ℝ)
    (f : (ℝ × ℝ) × InwardTraceParameters → ℝ) (p : ℝ × InwardTraceParameters) : ℝ :=
  f ((p.1, ε⁻¹ * (p.1 - 1)), p.2)

private theorem contDiff_inwardTraceMixedEval (ε : ℝ)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (inwardTraceMixedEval ε f) :=
  hf.comp ((contDiff_fst.prodMk (contDiff_const.mul
    (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd)

/-- Parameter derivatives commute with substitution of the physical fast variable. -/
theorem inwardTraceParameterWord_eval (ε : ℝ) (w : List InwardTraceParameters)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceParameterWord w (inwardTraceMixedEval ε f) =
      inwardTraceMixedEval ε (inwardTraceParameterWord w f) := by
  let X := InwardTraceParameters
  let T := ContinuousLinearMap.fst ℝ ℝ X
  let L := (T.prod (ε⁻¹ • T)).prod (ContinuousLinearMap.snd ℝ ℝ X)
  have h (p : ℝ × X) :
      HasFDerivAt (fun q : ℝ × X => ((q.1, ε⁻¹ * (q.1 - 1)), q.2)) L p := by
    have hmap : (fun q : ℝ × X => ((q.1, ε⁻¹ * (q.1 - 1)), q.2)) =
        fun q => L q + ((0, -ε⁻¹), 0) := by
      funext q
      simp [L, T, mul_sub]
      ring
    rw [hmap]
    exact (L.hasFDerivAt (x := p)).add_const _
  have hw : (w.map fun v => ((0 : ℝ), v)).map L = w.map fun v => (((0, 0) : ℝ × ℝ), v) := by
    simp [List.map_map, Function.comp_def, L, T]
  unfold inwardTraceParameterWord inwardTraceMixedEval
  rw [show (fun p : ℝ × X => f ((p.1, ε⁻¹ * (p.1 - 1)), p.2)) =
    f ∘ (fun p => ((p.1, ε⁻¹ * (p.1 - 1)), p.2)) from rfl, inwardTraceWord_comp _ h hf, hw]
  rfl

/-- Total radial differentiation on a physical field, holding the parameters fixed. -/
@[expose] noncomputable def inwardTraceRadialJet (r : ℕ) (f : ℝ × InwardTraceParameters → ℝ)
    (p : ℝ × InwardTraceParameters) : ℝ :=
  iteratedDeriv r (fun κ => f (κ, p.2)) p.1

private theorem inwardTraceRadialJet_eq_word (r : ℕ) {f : ℝ × InwardTraceParameters → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    inwardTraceRadialJet r f = inwardTraceWord (List.replicate r (1, 0)) f := by
  induction r with
  | zero =>
    funext p
    exact congrFun (iteratedDeriv_zero (f := fun κ => f (κ, p.2))) p.1
  | succ r ih =>
    funext p
    rw [inwardTraceRadialJet, iteratedDeriv_succ, List.replicate_succ, inwardTraceWord]
    have h (t : ℝ) := congrFun ih (t, p.2)
    rw [show iteratedDeriv r (fun κ => f (κ, p.2)) =
        fun t => inwardTraceWord (List.replicate r (1, 0)) f (t, p.2) from funext h]
    exact (congrFun (inwardTraceDirectional_slice 1 (contDiff_inwardTraceWord hf _) p.2) p.1).symm

private theorem inwardTraceWord_comm (w u : List E) {f : E → ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hf : ContDiff ℝ ∞ f) :
    inwardTraceWord w (inwardTraceWord u f) = inwardTraceWord u (inwardTraceWord w f) := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    simp only [inwardTraceWord, inwardTraceWord_directional w v (contDiff_inwardTraceWord hf u), ih]

/-- Parameter derivatives commute with every total radial derivative of a smooth physical field. -/
theorem inwardTraceParameterWord_radialJet (r : ℕ) (w : List InwardTraceParameters)
    {f : ℝ × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceParameterWord w (inwardTraceRadialJet r f) =
      inwardTraceRadialJet r (inwardTraceParameterWord w f) := by
  unfold inwardTraceParameterWord
  rw [inwardTraceRadialJet_eq_word r hf,
    inwardTraceRadialJet_eq_word r (contDiff_inwardTraceWord hf _)]
  exact inwardTraceWord_comm _ _ hf

/-- The fast velocity coefficient in independent radial variables with parameters. -/
@[expose] noncomputable def inwardTraceMixedFast
    (f : (ℝ × ℝ) × InwardTraceParameters → ℝ) (p : (ℝ × ℝ) × InwardTraceParameters) : ℝ :=
  2 * inwardTraceDirectional ((0, 1), 0) f p

/-- The slow velocity coefficient in independent radial variables with parameters. -/
@[expose] noncomputable def inwardTraceMixedSlow
    (f : (ℝ × ℝ) × InwardTraceParameters → ℝ) (p : (ℝ × ℝ) × InwardTraceParameters) : ℝ :=
  2 * inwardTraceDirectional ((1, 0), 0) f p

private theorem inwardTraceParameterWord_velocityCoeff (w : List InwardTraceParameters)
    (v : ℝ × ℝ) {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : InwardTraceParameters) :
    (fun p => inwardTraceParameterWord w (fun q => 2 * inwardTraceDirectional (v, 0) f q) (p, a)) =
      fun p => 2 * inwardTraceDirectional v (fun q => inwardTraceParameterWord w f (q, a)) p := by
  unfold inwardTraceParameterWord
  rw [inwardTraceWord_const_mul _ _ (contDiff_inwardTraceDirectional hf _),
    inwardTraceWord_directional _ _ hf]
  exact congrArg (fun g : ℝ × ℝ → ℝ => fun p => 2 * g p)
    (inwardTraceDirectional_slice v (contDiff_inwardTraceWord hf _) a)

/-- The actual mixed fast coefficient jet is the fast derivative of the mixed potential jet. -/
theorem inwardTraceParameterWord_fast (w : List InwardTraceParameters)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) (a : InwardTraceParameters) :
    (fun p => inwardTraceParameterWord w (inwardTraceMixedFast f) (p, a)) =
      inwardTraceFast (fun p => inwardTraceParameterWord w f (p, a)) :=
  inwardTraceParameterWord_velocityCoeff w (0, 1) hf a

/-- The actual mixed slow coefficient jet is the slow derivative of the mixed potential jet. -/
theorem inwardTraceParameterWord_slow (w : List InwardTraceParameters)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) (a : InwardTraceParameters) :
    (fun p => inwardTraceParameterWord w (inwardTraceMixedSlow f) (p, a)) =
      inwardTraceSlow (fun p => inwardTraceParameterWord w f (p, a)) :=
  inwardTraceParameterWord_velocityCoeff w (1, 0) hf a

/-- The actual evaluated truncated potential, as a joint function of radius and parameters. -/
@[expose] noncomputable def inwardTraceMixedPotential (M : ℕ) (ε : ℝ) (Gb : ℝ → ℝ)
    (P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ) (p : ℝ × InwardTraceParameters) : ℝ :=
  Gb p.1 + ∑ j ∈ Finset.range (M + 2), ε ^ (j + 2) * inwardTraceMixedEval ε (P j) p

/-- The velocity is twice the actual radial derivative of the evaluated potential. -/
@[expose] noncomputable def inwardTraceMixedVelocity (M : ℕ) (ε : ℝ) (Gb : ℝ → ℝ)
    (P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ) (p : ℝ × InwardTraceParameters) : ℝ :=
  2 * inwardTraceRadialJet 1 (inwardTraceMixedPotential M ε Gb P) p

private theorem contDiff_inwardTraceMixedPotential {M : ℕ} {ε : ℝ} {Gb : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ Gb) {P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ}
    (hP : ∀ j, ContDiff ℝ ∞ (P j)) :
    ContDiff ℝ ∞ (inwardTraceMixedPotential M ε Gb P) :=
  (hb.comp contDiff_fst).add
    (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_inwardTraceMixedEval ε (hP j)))

private noncomputable def inwardTraceWordBackground (w : List InwardTraceParameters) (Gb : ℝ → ℝ) :
    ℝ → ℝ := fun κ => if w.isEmpty then Gb κ else 0

private theorem inwardTraceParameterWord_background (w : List InwardTraceParameters) (Gb : ℝ → ℝ)
    (p : ℝ × InwardTraceParameters) (hb : ContDiff ℝ ∞ Gb) :
    inwardTraceParameterWord w (fun q : ℝ × InwardTraceParameters => Gb q.1) p =
      inwardTraceWordBackground w Gb p.1 := by
  have hb' : ContDiff ℝ ∞ (fun q : ℝ × InwardTraceParameters => Gb q.1) :=
    hb.comp contDiff_fst
  rw [show inwardTraceParameterWord w (fun q : ℝ × InwardTraceParameters => Gb q.1) p =
    inwardTraceWord w (fun _ => Gb p.1) p.2 from
      congrFun (inwardTraceParameterWord_slice w hb' p.1) p.2, inwardTraceWord_const]
  cases w <;> simp [inwardTraceWordBackground]

private theorem inwardTraceParameterWord_potential {M : ℕ} {ε : ℝ} {Gb : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ Gb) {P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ}
    (hP : ∀ j, ContDiff ℝ ∞ (P j)) (w : List InwardTraceParameters) (a : InwardTraceParameters) :
    (fun κ => inwardTraceParameterWord w (inwardTraceMixedPotential M ε Gb P) (κ, a)) =
      inwardTracePotential M ε (inwardTraceWordBackground w Gb)
        (fun j p => inwardTraceParameterWord w (P j) (p, a)) := by
  let W := w.map fun v => ((0 : ℝ), v)
  let f := fun j (p : ℝ × InwardTraceParameters) =>
    ε ^ (j + 2) * inwardTraceMixedEval ε (P j) p
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) :=
    contDiff_const.mul (contDiff_inwardTraceMixedEval ε (hP j))
  unfold inwardTraceMixedPotential
  change (fun κ => inwardTraceWord W (fun q => Gb q.1 + ∑ j ∈ Finset.range (M + 2), f j q)
    (κ, a)) = _
  have hb' : ContDiff ℝ ∞ (fun q : ℝ × InwardTraceParameters => Gb q.1) :=
    hb.comp contDiff_fst
  rw [inwardTraceWord_add W hb' (ContDiff.sum fun j _ => hf j),
    inwardTraceWord_sum W _ (fun j _ => hf j)]
  funext κ
  change inwardTraceParameterWord w (fun q : ℝ × InwardTraceParameters => Gb q.1) (κ, a) +
    (∑ j ∈ Finset.range (M + 2), inwardTraceWord W (f j) (κ, a)) = _
  rw [inwardTraceParameterWord_background w Gb (κ, a) hb]
  unfold inwardTracePotential
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [inwardTraceWord_const_mul W _ (contDiff_inwardTraceMixedEval ε (hP j))]
  change ε ^ (j + 2) * inwardTraceParameterWord w (inwardTraceMixedEval ε (P j)) (κ, a) = _
  rw [inwardTraceParameterWord_eval ε w (hP j)]
  rfl

/-- The mixed derivative of the actual velocity is the actual velocity of the
parameter-differentiated potential, with the radial background present only in order zero. -/
theorem inwardTraceParameterWord_velocity {M : ℕ} {ε : ℝ} {Gb : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ Gb) {P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ}
    (hP : ∀ j, ContDiff ℝ ∞ (P j)) (w : List InwardTraceParameters) (a : InwardTraceParameters) :
    (fun κ => inwardTraceParameterWord w (inwardTraceMixedVelocity M ε Gb P) (κ, a)) =
      inwardTraceVelocity M ε (fun κ => if w.isEmpty then Gb κ else 0)
        (fun j p => inwardTraceParameterWord w (P j) (p, a)) := by
  have hG := contDiff_inwardTraceMixedPotential (M := M) (ε := ε) hb hP
  have hD : ContDiff ℝ ∞ (inwardTraceRadialJet 1 (inwardTraceMixedPotential M ε Gb P)) :=
    inwardTraceRadialJet_eq_word 1 hG ▸ contDiff_inwardTraceWord hG _
  unfold inwardTraceMixedVelocity
  have hmul := inwardTraceWord_const_mul
    (w.map fun v => ((0 : ℝ), v)) 2 hD
  change (fun κ => inwardTraceWord (w.map fun v => ((0 : ℝ), v))
    (fun p => 2 * inwardTraceRadialJet 1 (inwardTraceMixedPotential M ε Gb P) p) (κ, a)) = _
  rw [hmul]
  change (fun κ => 2 * inwardTraceParameterWord w
    (inwardTraceRadialJet 1 (inwardTraceMixedPotential M ε Gb P)) (κ, a)) = _
  rw [inwardTraceParameterWord_radialJet 1 w hG]
  simp only [inwardTraceRadialJet, iteratedDeriv_one, inwardTraceParameterWord_potential hb hP w a]
  rfl


/-- The fast derivative of the leading velocity coefficient determines the phase trace. -/
@[expose] noncomputable def inwardTraceMixedPhase
    (f : (ℝ × ℝ) × InwardTraceParameters → ℝ) :
    (ℝ × ℝ) × InwardTraceParameters → ℝ :=
  inwardTraceDirectional ((0, 1), 0) (inwardTraceMixedFast f)

/-- The phase of the mixed leading coefficient equals the mixed phase derivative. -/
theorem inwardTraceParameterWord_phase (w : List InwardTraceParameters)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) (a : InwardTraceParameters) :
    (fun p => inwardTraceParameterWord w (inwardTraceMixedPhase f) (p, a)) =
      inwardTraceDirectional (0, 1) (inwardTraceFast (fun p => inwardTraceParameterWord w f (p, a))) := by
  have hfast : ContDiff ℝ ∞ (inwardTraceMixedFast f) :=
    contDiff_const.mul (contDiff_inwardTraceDirectional hf _)
  unfold inwardTraceMixedPhase
  have h := inwardTraceDirectional_slice ((0, 1) : ℝ × ℝ)
    (contDiff_inwardTraceWord hfast (w.map fun v => ((0 : ℝ × ℝ), v))) a
  unfold inwardTraceParameterWord
  rw [inwardTraceWord_directional _ _ hfast, h]
  exact congrArg (inwardTraceDirectional (0, 1)) (inwardTraceParameterWord_fast w hf a)

private theorem contDiff_inwardTraceParameterWord_radialSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List InwardTraceParameters) {f : E × InwardTraceParameters → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : InwardTraceParameters) :
    ContDiff ℝ ∞ (fun p => inwardTraceParameterWord w f (p, a)) :=
  (contDiff_inwardTraceWord hf _).comp (contDiff_id.prodMk contDiff_const)

/-- A positive fixed radius contains the closed shrinking trace window when
epsilon is at most the eighth power of half that radius. -/
theorem inward_trace_window_subset {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hsmall : ε ≤ (ρ / 2) ^ (8 : ℕ)) :
    {κ : ℝ | |κ - 1| ≤ ε ^ (1 / 8 : ℝ)} ⊆ {κ : ℝ | |κ - 1| < ρ} := by
  have hr : ε ^ (1 / 8 : ℝ) ≤ ρ / 2 := by
    calc
      _ ≤ ((ρ / 2) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hε.le hsmall (by norm_num)
      _ = ρ / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  intro κ hκ
  exact (hκ.trans hr).trans_lt (half_lt_self hρ)

/-- Mixed spatial and torus trace estimates on the matching slice, and a uniform
second total radial derivative bound on the closed shrinking window. The budgets
are for the actual coefficient jets before substitution, on the closed radial
neighborhood of radius ρ. A word of length at most n may use arbitrary unit-bounded
directions in the joint spatial and lifted torus parameter space. -/
theorem inward_trace_mixed_velocity_bounds
    {M n : ℕ} {ε ρ C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hρ : ε ^ (1 / 8 : ℝ) ≤ ρ) (hC : 0 ≤ C)
    {U : Set InwardTraceParameters}
    {Gb : ℝ → ℝ} (hGb : ContDiff ℝ ∞ Gb)
    {P : ℕ → (ℝ × ℝ) × InwardTraceParameters → ℝ} (hP : ∀ j, ContDiff ℝ ∞ (P j))
    {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hb₀ : |2 * deriv Gb 1 - 1| ≤ C * ε ^ 2)
    (hb₁ : |deriv (fun κ => 2 * deriv Gb κ) 1 + 1| ≤ C * ε ^ 2)
    (hb₂ : ∀ κ, |κ - 1| ≤ ρ → |iteratedDeriv 2 (fun t => 2 * deriv Gb t) κ| ≤ C)
    (hcoeff : ∀ (w : List InwardTraceParameters), w.length ≤ n →
      (∀ v ∈ w, ‖v‖ ≤ 1) → ∀ a ∈ U, ∀ κ : ℝ, |κ - 1| ≤ ρ →
      ∀ r ≤ 2,
      let mixedJet := fun f => ‖iteratedFDeriv ℝ r
        (fun p => inwardTraceParameterWord w f (p, a)) (κ, ε⁻¹ * (κ - 1))‖
      mixedJet (inwardTraceMixedFast (P 0)) ≤ C ∧
      mixedJet (inwardTraceMixedFast (P 1) + inwardTraceMixedSlow (P 0)) ≤ C ∧
      (∀ j < M, mixedJet (inwardTraceMixedFast (P (j + 2))) ≤
        A j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 2))) ∧
      (∀ j < M + 1, mixedJet (inwardTraceMixedSlow (P (j + 1))) ≤
        B j * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 1) + 2))) :
    let V := inwardTraceMixedVelocity M ε Gb P
    let K := (3 * C + (∑ j ∈ Finset.range M, A j) + ∑ j ∈ Finset.range (M + 1), B j) + C
    ∀ (w : List InwardTraceParameters), w.length ≤ n → (∀ v ∈ w, ‖v‖ ≤ 1) →
      ∀ a ∈ U,
      |inwardTraceParameterWord w V (1, a) - ((if w.isEmpty then 1 else 0) +
        ε * inwardTraceParameterWord w (inwardTraceMixedFast (P 0)) ((1, 0), a))| ≤ K * ε ^ 2 ∧
      |inwardTraceParameterWord w (inwardTraceRadialJet 1 V) (1, a) -
        ((if w.isEmpty then -1 else 0) +
          inwardTraceParameterWord w (inwardTraceMixedPhase (P 0)) ((1, 0), a))| ≤ K * ε ∧
      ∀ κ, |κ - 1| ≤ ε ^ (1 / 8 : ℝ) →
        |inwardTraceParameterWord w (inwardTraceRadialJet 2 V) (κ, a)| ≤ K * ε⁻¹ := by
  intro V K w hw hv a ha
  let S : Set ℝ := {κ | |κ - 1| ≤ ε ^ (1 / 8 : ℝ)}
  have hS : (1 : ℝ) ∈ S := by
    change |(1 : ℝ) - 1| ≤ ε ^ (1 / 8 : ℝ)
    simpa only [sub_self, abs_zero] using (Real.rpow_nonneg hε.le (1 / 8 : ℝ))
  have hsub : ∀ ⦃κ : ℝ⦄, κ ∈ S → |κ - 1| ≤ ρ :=
    fun {_} hκ => hκ.trans hρ
  let b := inwardTraceWordBackground w Gb
  let F := fun j (p : ℝ × ℝ) => inwardTraceParameterWord w (P j) (p, a)
  have hF (j : ℕ) : ContDiff ℝ 3 (F j) :=
    (contDiff_inwardTraceParameterWord_radialSlice w (hP j) a).of_le (by norm_num)
  have hvel : (fun κ => inwardTraceParameterWord w V (κ, a)) =
      inwardTraceVelocity M ε b F :=
    inwardTraceParameterWord_velocity hGb hP w a
  have hV : ContDiff ℝ ∞ V := by
    unfold V inwardTraceMixedVelocity
    apply contDiff_const.mul
    have hG := contDiff_inwardTraceMixedPotential (M := M) (ε := ε) hGb hP
    rw [inwardTraceRadialJet_eq_word 1 hG]
    exact contDiff_inwardTraceWord hG _
  have hjets (r : ℕ) (κ : ℝ) : inwardTraceParameterWord w (inwardTraceRadialJet r V) (κ, a) =
      iteratedDeriv r (inwardTraceVelocity M ε b F) κ := by
    rw [inwardTraceParameterWord_radialJet r w hV]
    exact congrFun (congrArg (iteratedDeriv r) hvel) κ
  have hfast (j : ℕ) := inwardTraceParameterWord_fast w (hP j) a
  have hslow (j : ℕ) := inwardTraceParameterWord_slow w (hP j) a
  have hphase := congrFun (inwardTraceParameterWord_phase w (hP 0) a) (1, 0)
  have hsum :
      (fun p => inwardTraceParameterWord w
        (inwardTraceMixedFast (P 1) + inwardTraceMixedSlow (P 0)) (p, a)) =
        inwardTraceFast (F 1) + inwardTraceSlow (F 0) := by
    have ha : ContDiff ℝ ∞ (inwardTraceMixedFast (P 1)) :=
      contDiff_const.mul (contDiff_inwardTraceDirectional (hP 1) _)
    have hb : ContDiff ℝ ∞ (inwardTraceMixedSlow (P 0)) :=
      contDiff_const.mul (contDiff_inwardTraceDirectional (hP 0) _)
    unfold inwardTraceParameterWord
    rw [show inwardTraceMixedFast (P 1) + inwardTraceMixedSlow (P 0) =
      (fun p => inwardTraceMixedFast (P 1) p + inwardTraceMixedSlow (P 0) p) from rfl,
      inwardTraceWord_add _ ha hb]
    exact congrArg₂ (· + ·) (hfast 1) (hslow 0)
  have hbud (κ : ℝ) (hκ : κ ∈ S) (r : ℕ) (hr : r ≤ 2) :=
    hcoeff w hw hv a ha κ (hsub hκ) r hr
  obtain ⟨hs₀, hs₁, hs₂⟩ := inward_trace_velocity_bounds hε hε₁ hC hS
    (hGb.of_le (show (3 : ℕ∞ω) ≤ ∞ by norm_num)) hF hA hB hb₀ hb₁
    (fun κ hκ => hb₂ κ (hsub hκ))
    (fun κ hκ r hr => by simpa only [hfast 0] using (hbud κ hκ r hr).1)
    (fun κ hκ r hr => by simpa only [hsum] using (hbud κ hκ r hr).2.1)
    (fun κ hκ r hr j hj => by simpa only [hfast (j + 2)] using (hbud κ hκ r hr).2.2.1 j hj)
    (fun κ hκ r hr j hj => by simpa only [hslow (j + 1)] using (hbud κ hκ r hr).2.2.2 j hj)
  let Vb := inwardTraceVelocity M ε Gb F
  let W := inwardTraceVelocity M ε b F
  let R : ℝ → ℝ := fun κ => if w.isEmpty then 0 else 2 * deriv Gb κ
  let c₀ : ℝ := if w.isEmpty then 0 else 1
  let c₁ : ℝ := if w.isEmpty then 0 else -1
  let L := 3 * C + (∑ j ∈ Finset.range M, A j) + ∑ j ∈ Finset.range (M + 1), B j
  change |Vb 1 - (1 + ε * inwardTraceFast (F 0) (1, 0))| ≤ L * ε ^ 2 at hs₀
  change |deriv Vb 1 - (-1 + fderiv ℝ (inwardTraceFast (F 0)) (1, 0) (0, 1))| ≤ L * ε at hs₁
  change ∀ κ ∈ S, |iteratedDeriv 2 Vb κ| ≤ L * ε⁻¹ at hs₂
  have hR : ContDiff ℝ 2 R := by
    cases w with
    | nil => exact contDiff_const
    | cons v w => exact contDiff_const.mul (ContDiff.deriv' (hGb.of_le (by norm_num)))
  have hW : ContDiff ℝ 2 W := by
    change ContDiff ℝ 2 (inwardTraceVelocity M ε b F)
    rw [← hvel]
    exact (contDiff_inwardTraceParameterWord_radialSlice w hV a).of_le (by norm_num)
  have hsplit : Vb = fun κ => W κ + R κ := by
    have hGd : Differentiable ℝ Gb := hGb.differentiable (by simp)
    have hbd : Differentiable ℝ b := by
      cases w with
      | nil => exact hGd
      | cons v w => exact differentiable_const _
    have hFd (j : ℕ) : Differentiable ℝ (F j) := (hF j).differentiable (by norm_num)
    funext κ
    unfold Vb W
    rw [inwardTraceVelocity_eq hε.ne' hGd hFd, inwardTraceVelocity_eq hε.ne' hbd hFd]
    cases w with
    | nil =>
      change _ = 2 * deriv Gb κ + _ + _ + 0
      rw [add_zero]
    | cons v w =>
      change _ = 2 * deriv (fun _ : ℝ => (0 : ℝ)) κ + _ + _ + 2 * deriv Gb κ
      rw [deriv_const, mul_zero, zero_add]
      ring
  have hsplit₁ : deriv Vb 1 = deriv W 1 + deriv R 1 := by
    rw [hsplit]
    exact deriv_add (hW.differentiable (by norm_num) 1) (hR.differentiable (by norm_num) 1)
  have hsplit₂ (κ : ℝ) : iteratedDeriv 2 Vb κ =
      iteratedDeriv 2 W κ + iteratedDeriv 2 R κ := by
    rw [hsplit, iteratedDeriv_fun_add hW.contDiffAt hR.contDiffAt]
  have hR₀ : |R 1 - c₀| ≤ C * ε ^ 2 := by
    cases w with
    | nil => simpa [R, c₀] using mul_nonneg hC (sq_nonneg ε)
    | cons v w => exact hb₀
  have hR₁ : |deriv R 1 - c₁| ≤ C * ε := by
    have hsq : ε ^ 2 ≤ ε := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hε₁ hε.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq hC)
    cases w with
    | nil => simpa [R, c₁, deriv_const] using mul_nonneg hC (sq_nonneg ε)
    | cons v w => simpa only [R, c₁, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        sub_neg_eq_add] using hb₁
  have hR₂ (κ : ℝ) (hκ : κ ∈ S) : |iteratedDeriv 2 R κ| ≤ C * ε⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_right hC ((one_le_inv₀ hε).2 hε₁))
    cases w with
    | nil => simpa [R, iteratedDeriv_const] using hC
    | cons v w => exact hb₂ κ (hsub hκ)
  have hc₀ : (if w.isEmpty then (1 : ℝ) else 0) = 1 - c₀ := by
    cases w <;> simp [c₀]
  have hc₁ : (if w.isEmpty then (-1 : ℝ) else 0) = -1 - c₁ := by
    cases w <;> simp [c₁]
  have hjets1 := hjets 1 1
  rw [iteratedDeriv_one] at hjets1
  rw [congrFun hvel 1, hjets1, congrFun (hfast 0) (1, 0), hphase, hc₀, hc₁]
  change |W 1 - ((1 - c₀) + ε * inwardTraceFast (F 0) (1, 0))| ≤ K * ε ^ 2 ∧
    |deriv W 1 - ((-1 - c₁) + fderiv ℝ (inwardTraceFast (F 0)) (1, 0) (0, 1))| ≤ K * ε ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [show W 1 - ((1 - c₀) + ε * inwardTraceFast (F 0) (1, 0)) =
      (Vb 1 - (1 + ε * inwardTraceFast (F 0) (1, 0))) - (R 1 - c₀) by rw [hsplit]; ring]
    exact ((abs_sub _ _).trans (add_le_add hs₀ hR₀)).trans_eq (by change _ = (L + C) * _; ring)
  · rw [show deriv W 1 - ((-1 - c₁) + fderiv ℝ (inwardTraceFast (F 0)) (1, 0) (0, 1)) =
      (deriv Vb 1 - (-1 + fderiv ℝ (inwardTraceFast (F 0)) (1, 0) (0, 1))) -
        (deriv R 1 - c₁) by rw [hsplit₁]; ring]
    exact ((abs_sub _ _).trans (add_le_add hs₁ hR₁)).trans_eq (by change _ = (L + C) * _; ring)
  · intro κ hκ
    rw [hjets 2 κ]
    change |iteratedDeriv 2 W κ| ≤ _
    rw [show iteratedDeriv 2 W κ = iteratedDeriv 2 Vb κ - iteratedDeriv 2 R κ by
      rw [hsplit₂]; ring]
    exact ((abs_sub _ _).trans (add_le_add (hs₂ κ hκ) (hR₂ κ hκ))).trans_eq
      (by change _ = (L + C) * _; ring)

/-- On the matching slice of the prescribed incident profile, the mixed leading coefficient is the
mixed derivative of q and the mixed phase is the mixed derivative of the function `q_z = -𝒦²Q/4` of
(3.33). -/
theorem inward_trace_mixed_incident_value_and_phase {N Λ : ℕ} (hN : 1 ≤ N)
    {a δ : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (ha : a ≤ 1)
    {f : (ℝ × ℝ) × InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f)
    {H₀ : InwardTraceParameters → ℝ}
    (hre : ∀ b : InwardTraceParameters, ∀ x : ℝ, f ((1, x), b) = H₀ b +
      (latticeReconstruct labels.d (p.F0 ⟨(1, b.1), ha, Set.mem_univ _⟩) b.2 x).re)
    (hw : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    (w : List InwardTraceParameters) :
    let Q := fun b : InwardTraceParameters => angularPotential N (incidentAmplitude N Λ lam b.1)
    (fun b => inwardTraceParameterWord w (inwardTraceMixedFast f) ((1, 0), b)) =
      inwardTraceWord w (fun b => fderiv ℝ (Q b) b.2 (angularTime N)) ∧
    (fun b => inwardTraceParameterWord w (inwardTraceMixedPhase f) ((1, 0), b)) =
      inwardTraceWord w (fun b => -(angularSecond (Q b) (angularX N Λ) b.2 +
        angularSecond (Q b) (angularY N Λ) b.2) / 4) := by
  intro Q
  have hfast : ContDiff ℝ ∞ (inwardTraceMixedFast f) :=
    contDiff_const.mul (contDiff_inwardTraceDirectional hf _)
  have hphase : ContDiff ℝ ∞ (inwardTraceMixedPhase f) :=
    contDiff_inwardTraceDirectional hfast _
  have hmatch (b : InwardTraceParameters) :
      inwardTraceMixedFast f ((1, 0), b) = fderiv ℝ (Q b) b.2 (angularTime N) ∧
      inwardTraceMixedPhase f ((1, 0), b) =
        -(angularSecond (Q b) (angularX N Λ) b.2 + angularSecond (Q b) (angularY N Λ) b.2) / 4 := by
    have hs : ContDiff ℝ 2 (fun z : ℝ × ℝ => f (z, b)) :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
    have hfs : (fun z => inwardTraceMixedFast f (z, b)) =
        inwardTraceFast (fun z => f (z, b)) :=
      inwardTraceParameterWord_fast [] hf b
    have hps : (fun z => inwardTraceMixedPhase f (z, b)) =
        inwardTraceDirectional (0, 1) (inwardTraceFast (fun z => f (z, b))) := by
      unfold inwardTraceMixedPhase
      rw [inwardTraceDirectional_slice (0, 1) hfast b, hfs]
    obtain ⟨h₀, h₁⟩ := inward_trace_incident_value_and_phase hN p ha b.1 b.2 hs (hre b) hw
    exact ⟨(congrFun hfs (1, 0)).trans h₀, (congrFun hps (1, 0)).trans h₁⟩
  exact ⟨(inwardTraceParameterWord_slice w hfast (1, 0)).trans
    (congrArg (inwardTraceWord w) (funext fun b => (hmatch b).1)),
    (inwardTraceParameterWord_slice w hphase (1, 0)).trans
    (congrArg (inwardTraceWord w) (funext fun b => (hmatch b).2))⟩

end NLW
