module

public import NLW.Acoustic.OutwardFoliationWords
public import NLW.Acoustic.ShiftedCloseGraphClassical
public import NLW.Acoustic.FinitePhysicalMixedWords

import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.OutwardFoliationWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Outward evolution with joint regularity

Lemma 6.5 and Theorem 3(i), continuation across the light cone, and Section 6.2, (6.6). A linear
symmetric system on the torus and the sphere, with the radius as evolution variable, positive mass,
coefficients of class `C^k` in all variables and a source vanishing up to an initial radius, has a
solution which vanishes up to that radius and is of class `C^(k-5)` jointly in the radius, the
angles and the direction.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Data" => Mat × Mat × (L → Mat) × Vec
local notation "flow" => finiteAcousticTangentialFlow

local instance outwardFoliationEvolutionCompactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The velocities of the five tangential flows at a point of the ambient
space: two translations of the angles and three rotations scaled by `J⁻¹`. -/
@[expose] def outwardFoliationVelocity (J : ℝ) (p : E) : L → E
  | .inl i => (if i = 0 then (1, 0) else (0, 1), 0)
  | .inr i => (0, J⁻¹ • (p.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      p.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem outwardFoliationVelocity_eq (J : ℝ) (p : E) (j : L) :
    outwardFoliationVelocity J p j = flowVelocity J p j := by
  cases j <;> rfl

/-- A path of sections differentiable in the uniform norm and a spatial
derivative of one section give the joint derivative of the evaluation. -/
theorem hasFDerivAt_section_eval {K V Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℝ → C(K, Y)} {G' : C(K, Y)} {t : ℝ} (hG : HasDerivAt G G' t) {π : V → K} {p : V}
    (hπ : ContinuousAt π p) {D : V →L[ℝ] Y} (hD : HasFDerivAt (fun p' ↦ G t (π p')) D p) :
    HasFDerivAt (fun q : ℝ × V ↦ G q.1 (π q.2))
      ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (G' (π p)) +
        D.comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, p) := by
  have h₁ : (fun q : ℝ × V ↦ (G q.1 - G t - (q.1 - t) • G') (π q.2)) =o[𝓝 (t, p)]
      fun q ↦ q - (t, p) := by
    have hO := (hasDerivAt_iff_isLittleO.mp hG).comp_tendsto
      (continuous_fst.tendsto (t, p) : Tendsto (Prod.fst : ℝ × V → ℝ) _ _)
    have h' : (fun q : ℝ × V ↦ G q.1 - G t - (q.1 - t) • G') =o[𝓝 (t, p)]
        fun q ↦ q - (t, p) := by
      refine hO.trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun q ↦ ?_))
      rw [one_mul]
      exact norm_fst_le (q - (t, p))
    rw [isLittleO_iff] at h' ⊢
    intro c hc
    filter_upwards [h' hc] with q hq
    exact (ContinuousMap.norm_coe_le_norm _ _).trans hq
  have h₂ : (fun q : ℝ × V ↦ (q.1 - t) • (G' (π q.2) - G' (π p))) =o[𝓝 (t, p)]
      fun q ↦ q - (t, p) := by
    have hc : Tendsto (fun q : ℝ × V ↦ G' (π q.2) - G' (π p)) (𝓝 (t, p)) (𝓝 0) := by
      have h : ContinuousAt (fun q : ℝ × V ↦ G' (π q.2)) (t, p) :=
        G'.continuous.continuousAt.comp
          (ContinuousAt.comp (f := fun q : ℝ × V ↦ q.2) (x := (t, p)) hπ continuousAt_snd)
      simpa only [sub_self] using h.tendsto.sub (tendsto_const_nhds (x := G' (π p)))
    rw [isLittleO_iff]
    intro c hcpos
    filter_upwards [(Metric.tendsto_nhds.mp hc) c hcpos] with q hq
    rw [dist_zero_right] at hq
    rw [norm_smul, mul_comm c]
    exact mul_le_mul (norm_fst_le (q - (t, p))) hq.le (norm_nonneg _) (norm_nonneg _)
  have h₃ : (fun q : ℝ × V ↦ G t (π q.2) - G t (π p) - D (q.2 - p)) =o[𝓝 (t, p)]
      fun q ↦ q - (t, p) := by
    have hO := (hasFDerivAt_iff_isLittleO.mp hD).comp_tendsto
      (continuous_snd.tendsto (t, p) : Tendsto (Prod.snd : ℝ × V → V) _ _)
    refine hO.trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun q ↦ ?_))
    rw [one_mul]
    exact norm_snd_le (q - (t, p))
  apply hasFDerivAt_iff_isLittleO.mpr
  refine ((h₁.add h₂).add h₃).congr_left fun q ↦ ?_
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.fst_sub, Prod.snd_sub, smul_sub]
  abel

private theorem continuousOn_section_lift {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : Set ℝ} {G : ℝ → C(X, Y)} (hG : ContinuousOn G I) :
    ContinuousOn (fun q : ℝ × E ↦ G q.1 (ambientProjection q.2)) (I ×ˢ {p : E | p.2 ≠ 0}) := by
  have h₁ : ContinuousOn (fun q : ℝ × E ↦ G q.1) (I ×ˢ {p : E | p.2 ≠ 0}) :=
    hG.comp continuousOn_fst fun q hq ↦ hq.1
  have h₂ : ContinuousOn (fun q : ℝ × E ↦ ambientProjection q.2) (I ×ˢ {p : E | p.2 ≠ 0}) :=
    fun q hq ↦ ((continuousAt_ambientProjection hq.2).comp_of_eq
      continuousAt_snd rfl).continuousWithinAt
  exact ContinuousEval.continuous_eval.comp_continuousOn (h₁.prodMk h₂)

section Regularity

variable {a b J : ℝ} {k : ℕ} {C : List L → ℝ → C(X, Data)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

private def outwardFoliationState (C : List L → ℝ → C(X, Data)) (G : List L → ℝ → C(X, Vec))
    (w : List L) (t : ℝ) : C(X, Data × Vec) := (C w t).prodMk (G w t)

/-- Resolve the mass: the radial derivative is a smooth function of the
coefficients, the solution and its tangential derivatives. -/
private theorem exists_outwardFoliation_velocity (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c)
    (hC : ∀ w, w.length ≤ k → ContinuousOn (C w) (Icc a b))
    (hG : ∀ w, w.length ≤ k → ContinuousOn (G w) (Icc a b))
    (hcoer : ∀ t ∈ Icc a b, ∀ x (z : Vec),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C [] t x).1 *ᵥ z))
    (heq : ∀ t ∈ Icc a b, ∀ x, Matrix.of (C [] t x).1 *ᵥ V t x +
      (∑ j, Matrix.of ((C [] t x).2.2.1 j) *ᵥ G [j] t x) =
        Matrix.of (C [] t x).2.1 *ᵥ G [] t x + (C [] t x).2.2.2) :
    ∃ f : WordJet (Data × Vec) 1 → Vec, ∃ hf : ContDiff ℝ ∞ f,
      EqOn V (sectionProlong hf (outwardFoliationState C G) []) (Icc a b) := by
  let I := Icc a b
  let P := outwardFoliationState C G
  have hP (w : List L) (hw : w.length ≤ k) : ContinuousOn (P w) I :=
    pairSections.continuous.comp_continuousOn ((hC w hw).prodMk (hG w hw))
  let nil : WordIndex 1 := wordIndex [] (by decide)
  let one (j : L) : WordIndex 1 := wordIndex [j] (Nat.le_refl 1)
  let Q := WordJet (Data × Vec) 1
  let A (q : Q) : Mat := (q nil).1.1
  let R (q : Q) : Vec := Matrix.of (q nil).1.2.1 *ᵥ (q nil).2 + (q nil).1.2.2.2 -
    ∑ j, Matrix.of ((q nil).1.2.2.1 j) *ᵥ (q (one j)).2
  have hnil : ContDiff ℝ ∞ (fun q : Q ↦ q nil) := contDiff_apply ℝ _ nil
  have hR : ContDiff ℝ ∞ R :=
    ((contDiff_mulVec hnil.fst.snd.fst hnil.snd).add hnil.fst.snd.snd.snd).sub
      (ContDiff.sum fun j _ ↦ contDiff_mulVec ((contDiff_pi.mp hnil.fst.snd.snd.fst) j)
        (contDiff_apply ℝ _ (one j)).snd)
  let q (y : I × X) : Q := sectionJet P 1 y.1 y.2
  have hqc : Continuous q := continuous_pi fun (i : WordIndex 1) ↦
    ((continuousOn_iff_continuous_domRestrict.mp
      (hP i ((mem_graphWordsThrough.mp i.property).trans hk))).comp
        continuous_fst).eval continuous_snd
  obtain ⟨f, hf, hfsolve⟩ := exists_smooth_resolved_mass (A := A) hnil.fst.fst hR
    (isCompact_range hqc) (fun _ ⟨⟨t, x⟩, e⟩ ↦ e ▸
      det_ne_zero_of_finite_mass hc (hcoer t t.property x))
  refine ⟨f, hf, fun t ht ↦ ContinuousMap.ext fun x ↦ ?_⟩
  change V t x = f (q (⟨t, ht⟩, x))
  symm
  apply hfsolve _ (mem_range_self (f := q) (⟨t, ht⟩, x))
  exact eq_sub_iff_add_eq.mpr (heq t ht x)

/-- Section 6.5, Theorem 3(i): tangential words of the solution of the resolved system are jointly
regular in the radius, the angles and the ambient direction. -/
private theorem contDiffOn_outwardFoliation_words (hJ : J ≠ 0) (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c)
    (hC : ∀ w, w.length ≤ k → ContinuousOn (C w) (Icc a b))
    (hCs : ∀ t, ∀ w, w.length < k → ∀ j r x,
      HasDerivAt (fun s ↦ C w t (flow J j s x)) (C (j :: w) t (flow J j r x)) r)
    (hCj : ∀ w n, w.length + n ≤ k → ContDiffOn ℝ n
      (fun q : ℝ × E ↦ C w q.1 (ambientProjection q.2)) {q | q.2.2 ≠ 0})
    (hG : ∀ w, w.length ≤ k → ContinuousOn (G w) (Icc a b))
    (hGs : ∀ t ∈ Icc a b, ∀ w, w.length < k → ∀ j s,
      HasDerivAt (fun r ↦ (G w t).comp (flow J j r)) ((G (j :: w) t).comp (flow J j s)) s)
    (hGt : ∀ t ∈ Ioo a b, HasDerivAt (G []) (V t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ x (z : Vec),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C [] t x).1 *ᵥ z))
    (heq : ∀ t ∈ Icc a b, ∀ x, Matrix.of (C [] t x).1 *ᵥ V t x +
      (∑ j, Matrix.of ((C [] t x).2.2.1 j) *ᵥ G [j] t x) =
        Matrix.of (C [] t x).2.1 *ᵥ G [] t x + (C [] t x).2.2.2)
    (n : ℕ) (w : List L) (hw : w.length + n ≤ k) :
    ContDiffOn ℝ n (fun q : ℝ × E ↦ G w q.1 (ambientProjection q.2))
      (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := by
  obtain ⟨f, hf, hV⟩ := exists_outwardFoliation_velocity hk hc hC hG hcoer heq
  let P := outwardFoliationState C G
  have hP (v : List L) (hv : v.length ≤ k) : ContinuousOn (P v) (Ioo a b) :=
    (pairSections.continuous.comp_continuousOn ((hC v hv).prodMk (hG v hv))).mono
      Ioo_subset_Icc_self
  have hGp (t : ℝ) (ht : t ∈ Ioo a b) (v : List L) (hv : v.length < k) (j : L) (r : ℝ) (x : X) :
      HasDerivAt (fun s ↦ G v t (flow J j s x)) (G (j :: v) t (flow J j r x)) r :=
    ((ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt).comp_hasDerivAt r
      (hGs t (Ioo_subset_Icc_self ht) v hv j r)
  have htime (v : List L) (hv : v.length + 1 ≤ k) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (G v) (sectionProlong hf P v t) t :=
    hasDerivAt_words_of_sectionProlong hf hP
      (fun s hs u hu j r x ↦ (hCs s u hu j r x).prodMk (hGp s hs u hu j r x)) hGp
      (hV.mono Ioo_subset_Icc_self) hGt v hv ht
  have hopen : IsOpen (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := isOpen_Ioo.prod isOpen_ambientDomain
  induction n generalizing w with
  | zero =>
    exact contDiffOn_zero.mpr (continuousOn_section_lift ((hG w (by omega)).mono
      Ioo_subset_Icc_self))
  | succ n ih =>
    have hw' : w.length + 1 ≤ k := by omega
    have hD (q : ℝ × E) (hq : q ∈ Ioo a b ×ˢ {p : E | p.2 ≠ 0}) :
        HasFDerivAt (fun q : ℝ × E ↦ G w q.1 (ambientProjection q.2))
          ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
              (sectionProlong hf P w q.1 (ambientProjection q.2)) +
            (∑ j : L, (finiteAcousticFlowCoeff J q.2 j).smulRight
              (G (j :: w) q.1 (ambientProjection q.2))).comp
                (ContinuousLinearMap.snd ℝ ℝ E)) q := by
      have hs := hasFDerivAt_finiteAcousticAmbientLift hJ hq.2 (g := G w q.1)
        (d := fun j ↦ G (j :: w) q.1) (fun j ↦ by
          simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
            hGs q.1 (Ioo_subset_Icc_self hq.1) w (by omega) j 0)
      exact hasFDerivAt_section_eval (htime w hw' q.1 hq.1)
        (continuousAt_ambientProjection hq.2) hs
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun q hq ↦ (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hvel : ContDiffOn ℝ n
        (fun q : ℝ × E ↦ sectionProlong hf P w q.1 (ambientProjection q.2))
          (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := by
      have hjet : ContDiffOn ℝ n (fun q : ℝ × E ↦
          sectionJet P (1 + w.length) q.1 (ambientProjection q.2))
            (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := contDiffOn_pi.mpr fun v ↦ by
        have hv := mem_graphWordsThrough.mp v.property
        have hsub : (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) ⊆ {q : ℝ × E | q.2.2 ≠ 0} := fun q hq ↦ hq.2
        exact ((hCj v n (by omega)).mono hsub).prodMk (ih v (by omega))
      exact ((contDiff_prolongWord hf w).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp_contDiffOn hjet
    have hcoef (j : L) : ContDiffOn ℝ n (fun q : ℝ × E ↦ finiteAcousticFlowCoeff J q.2 j)
        (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := by
      have hmap : MapsTo (Prod.snd : ℝ × E → E) (Ioo a b ×ˢ {p : E | p.2 ≠ 0})
          {p : E | p.2 ≠ 0} := fun q hq ↦ hq.2
      exact (contDiffOn_flowCoeff J j n).comp contDiff_snd.contDiffOn hmap
    have hsum : ContDiffOn ℝ n (fun q : ℝ × E ↦ ∑ j : L,
        (finiteAcousticFlowCoeff J q.2 j).smulRight (G (j :: w) q.1 (ambientProjection q.2)))
          (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) :=
      ContDiffOn.sum fun j _ ↦ (hcoef j).smulRight
        (ih (j :: w) (by simp only [List.length_cons]; omega))
    have hfst : ContDiffOn ℝ n (fun _ : ℝ × E ↦ ContinuousLinearMap.fst ℝ ℝ E)
        (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := contDiffOn_const
    have hsnd : ContDiffOn ℝ n (fun _ : ℝ × E ↦ ContinuousLinearMap.snd ℝ ℝ E)
        (Ioo a b ×ˢ {p : E | p.2 ≠ 0}) := contDiffOn_const
    exact ((hfst.smulRight hvel).add (hsum.clm_comp hsnd)).congr fun q hq ↦ (hD q hq).fderiv

end Regularity

/-- Section 6.5, Theorem 3(i), and Section 6.2, (6.6): the outward evolution of a symmetric system
with positive mass from zero data on the section `t = t₀`. The coefficients are fields of class
`C^k` of the radius `t`, the angles and the direction. The solution `U` vanishes for `t ≤ t₀` at
every point of the ambient space, is periodic in both angles for every `t`, and for each `m` with `m
+ 5 ≤ k` is of class `C^m` on the open set `t < t₁`, ambient direction nonzero. It solves the system
at the points `(t, θ, y)` with `a < t < t₁`, angles `θ` and `y` on the unit sphere. Invariance along
positive rays is not stated. -/
theorem exists_outwardFoliation_evolution {J c a t₀ t₁ : ℝ} {k : ℕ} (hJ : 4 ≤ J) (hc : 0 < c)
    (hk : 6 ≤ k) (ha : a < t₀) (ht : t₀ < t₁) {F : ℝ × E → Data} (hF : ContDiff ℝ k F)
    (h₁ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((r, s), (y : Space)))) 1)
    (h₂ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((s, r), (y : Space)))) 1)
    (hsymm : ∀ t ∈ Icc a t₁, ∀ θ (y : UnitSphere), (Matrix.of (F (t, (θ, (y : Space)))).1).IsSymm ∧
      ∀ j, (Matrix.of ((F (t, (θ, (y : Space)))).2.2.1 j)).IsSymm)
    (hcoer : ∀ t ∈ Icc a t₁, ∀ θ (y : UnitSphere) (z : Vec),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (F (t, (θ, (y : Space)))).1 *ᵥ z))
    (hsource : ∀ t ∈ Icc a t₀, ∀ θ (y : UnitSphere), (F (t, (θ, (y : Space)))).2.2.2 = 0) :
    ∃ U : ℝ × E → Vec,
      (∀ m : ℕ, m + 5 ≤ k → ContDiffOn ℝ m U (Iio t₁ ×ˢ {p : E | p.2 ≠ 0})) ∧
      (∀ t ≤ t₀, ∀ p, U (t, p) = 0) ∧
      (∀ t r s y, U (t, ((r + 1, s), y)) = U (t, ((r, s), y)) ∧
        U (t, ((r, s + 1), y)) = U (t, ((r, s), y))) ∧
      ∀ t ∈ Ioo a t₁, ∀ θ (y : UnitSphere),
        let q : ℝ × E := (t, (θ, (y : Space)))
        Matrix.of (F q).1 *ᵥ fderiv ℝ U q (1, 0) +
          (∑ j, Matrix.of ((F q).2.2.1 j) *ᵥ
            fderiv ℝ U q (0, outwardFoliationVelocity J q.2 j)) =
          Matrix.of (F q).2.1 *ᵥ U q + (F q).2.2.2 := by
  have hJ0 : J ≠ 0 := by linarith
  obtain ⟨C, hC0, hCc, hCs, hCd, hCj, hCt⟩ := exists_outwardFoliation_words J hF h₁ h₂
  obtain ⟨C', hC'c, hC'⟩ := hCt (by omega)
  let prM : Data →L[ℝ] Mat := ContinuousLinearMap.fst ℝ _ _
  let prQ : Data →L[ℝ] Mat := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let prS (j : L) : Data →L[ℝ] Mat := (ContinuousLinearMap.proj (φ := fun _ : L ↦ Mat) j).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let prf : Data →L[ℝ] Vec := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hcont {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (π : Data →L[ℝ] Y)
      (w : List L) (hw : w.length ≤ k) (I : Set ℝ) :
      ContinuousOn (fun t ↦ π.compLeftContinuous ℝ X (C w t)) I :=
    ((π.compLeftContinuous ℝ X).continuous.comp (hCc w hw)).continuousOn
  have hder {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (π : Data →L[ℝ] Y)
      (t : ℝ) (w : List L) (hw : w.length < k) (i : L) :
      HasDerivAt (fun r ↦ (π.compLeftContinuous ℝ X (C w t)).comp (flow J i r))
        (π.compLeftContinuous ℝ X (C (i :: w) t)) 0 :=
    (π.compLeftContinuous ℝ X).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hCd t w hw i)
  have hpt (t : ℝ) (x : X) : ∃ θ : ℝ × ℝ, ∃ y : UnitSphere,
      x = (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) ∧
        C [] t x = F (t, (θ, (y : Space))) := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact ⟨p.1, p.2, rfl, hC0 t p.1 p.2⟩
  have hsub : Icc t₀ t₁ ⊆ Icc a t₁ := Icc_subset_Icc ha.le le_rfl
  have hcoer' (t : ℝ) (htI : t ∈ Icc a t₁) (x : X) (z : Vec) :
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C [] t x).1 *ᵥ z) := by
    obtain ⟨θ, y, -, h⟩ := hpt t x
    rw [h]
    exact hcoer t htI θ y z
  obtain ⟨G, V, hG0, hGc, hGs, hVc, hGV⟩ := exists_shiftedCloseGraph_classical_forward
    (fun w t ↦ prM.compLeftContinuous ℝ X (C w t)) (fun w t ↦ prQ.compLeftContinuous ℝ X (C w t))
    (fun j w t ↦ (prS j).compLeftContinuous ℝ X (C w t))
    (fun t ↦ prM.compLeftContinuous ℝ X (C' t)) (fun w t ↦ prf.compLeftContinuous ℝ X (C w t))
    (m := k) hk ht.le hc hJ (fun w hw ↦ hcont prM w hw _) (fun w hw ↦ hcont prQ w hw _)
    (fun j w hw ↦ hcont (prS j) w hw _) (fun w hw ↦ hcont prf w hw _)
    ((prM.compLeftContinuous ℝ X).continuous.comp hC'c).continuousOn
    (fun t _ ↦ (prM.compLeftContinuous ℝ X).hasFDerivAt.comp_hasDerivAt t (hC' t))
    (fun t _ w hw i ↦ hder prM t w hw i) (fun t _ w hw i ↦ hder prQ t w hw i)
    (fun t _ j w hw i ↦ hder (prS j) t w hw i) (fun t _ w hw i ↦ hder prf t w hw i)
    (fun t htI x ↦ by
      obtain ⟨θ, y, -, h⟩ := hpt t x
      change (Matrix.of (C [] t x).1).IsSymm
      rw [h]
      exact (hsymm t (hsub htI) θ y).1)
    (fun t htI j x ↦ by
      obtain ⟨θ, y, -, h⟩ := hpt t x
      change (Matrix.of ((C [] t x).2.2.1 j)).IsSymm
      rw [h]
      exact (hsymm t (hsub htI) θ y).2 j)
    (fun t htI x z ↦ hcoer' t (hsub htI) x z)
  have hl : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
  -- the initial words and the initial velocity vanish
  have hGw0 (w : List L) (hw : w.length + 5 ≤ k) : G w t₀ = 0 := by
    induction w with
    | nil => exact hG0
    | cons i w ih =>
      have h := hGs i w hw t₀ hl 0
      rw [ih (by simp only [List.length_cons] at hw; omega)] at h
      simp only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id,
        ContinuousMap.zero_comp] at h
      exact h.unique (hasDerivAt_const 0 _)
  have hf0 (t : ℝ) (htt : t ∈ Icc a t₀) (x : X) : (C [] t x).2.2.2 = 0 := by
    obtain ⟨θ, y, -, h⟩ := hpt t x
    rw [h]
    exact hsource t htt θ y
  have hzero {x : X} {t : ℝ} (htI : t ∈ Icc a t₁) {z : Vec}
      (hz : Matrix.of (C [] t x).1 *ᵥ z = 0) : z = 0 := by
    have h := hcoer' t htI x z
    rw [hz, dotProduct_zero] at h
    have hs : ∑ i, z i ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hc) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs i (Finset.mem_univ i))
  have hV0 : V t₀ = 0 := by
    apply ContinuousMap.ext
    intro x
    have h := (hGV t₀ hl).2 x
    simp only [hG0, fun j ↦ hGw0 [j] (by simpa using hk), zero_apply,
      Matrix.mulVec_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    exact hzero (hsub hl) (h.trans (hf0 t₀ ⟨ha.le, le_rfl⟩ x))
  -- extension by zero below the initial section
  let e (t : ℝ) : ℝ := max t t₀
  have he (t : ℝ) (htI : t ∈ Icc a t₁) : e t ∈ Icc t₀ t₁ := ⟨le_max_right _ _, max_le htI.2 ht.le⟩
  have hec : Continuous e := continuous_id.max continuous_const
  let G' (w : List L) (t : ℝ) := G w (e t)
  let V' (t : ℝ) := V (e t)
  have hG'c (w : List L) (hw : w.length + 5 ≤ k) : ContinuousOn (G' w) (Icc a t₁) :=
    (hGc w hw).comp hec.continuousOn he
  have hbelow (t : ℝ) (htt : t ≤ t₀) : e t = t₀ := max_eq_right htt
  have habove (t : ℝ) (htt : t₀ ≤ t) : e t = t := max_eq_left htt
  have hG't (t : ℝ) (htI : t ∈ Ioo a t₁) : HasDerivAt (G' []) (V' t) t := by
    have hr (s : ℝ) (hs : s ∈ Ico t₀ t₁) : HasDerivWithinAt (G' []) (V' s) (Ici s) s := by
      have hmem : Icc t₀ t₁ ∈ 𝓝[Ici s] s := mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, hs.2,
        fun r hr ↦ ⟨hs.1.trans hr.2, (show r < t₁ from hr.1).le⟩⟩
      have h : HasDerivWithinAt (G []) (V s) (Ici s) s :=
        (hGV s ⟨hs.1, hs.2.le⟩).1.mono_of_mem_nhdsWithin hmem
      change HasDerivWithinAt _ (V (e s)) _ _
      rw [habove s hs.1]
      exact h.congr (fun r hr ↦ congrArg (G []) (habove r (hs.1.trans hr)))
        (congrArg (G []) (habove s hs.1))
    rcases lt_trichotomy t t₀ with h | rfl | h
    · change HasDerivAt _ (V (e t)) t
      rw [hbelow t h.le, hV0]
      refine (hasDerivAt_const t (0 : C(X, Vec))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with r hr
      change G [] (e r) = 0
      rw [hbelow r (le_of_lt hr), hG0]
    · have hleft : HasDerivWithinAt (G' []) (V' t) (Iic t) t := by
        change HasDerivWithinAt _ (V (e t)) _ _
        rw [hbelow t le_rfl, hV0]
        refine (hasDerivWithinAt_const t (Iic t) (0 : C(X, Vec))).congr (fun r hr ↦ ?_) ?_
        · change G [] (e r) = 0
          rw [hbelow r hr, hG0]
        · change G [] (e t) = 0
          rw [hbelow t le_rfl, hG0]
      have hu := hleft.union (hr t ⟨le_rfl, htI.2⟩)
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt univ_mem
    · have hin := (hGV t ⟨h.le, htI.2.le⟩).1.hasDerivAt (Icc_mem_nhds h htI.2)
      change HasDerivAt _ (V (e t)) t
      rw [habove t h.le]
      refine hin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact congrArg (G []) (habove r (le_of_lt hr))
  have hG's (t : ℝ) (htI : t ∈ Icc a t₁) (w : List L) (hw : w.length < k - 5) (j : L) (s : ℝ) :
      HasDerivAt (fun r ↦ (G' w t).comp (flow J j r)) ((G' (j :: w) t).comp (flow J j s)) s :=
    hGs j w (by simp only [List.length_cons]; omega) (e t) (he t htI) s
  have heq (t : ℝ) (htI : t ∈ Icc a t₁) (x : X) : Matrix.of (C [] t x).1 *ᵥ V' t x +
      (∑ j, Matrix.of ((C [] t x).2.2.1 j) *ᵥ G' [j] t x) =
        Matrix.of (C [] t x).2.1 *ᵥ G' [] t x + (C [] t x).2.2.2 := by
    rcases le_total t t₀ with h | h
    · have hG0' (w : List L) (hw : w.length + 5 ≤ k) : G' w t = 0 := by
        change G w (e t) = 0
        rw [hbelow t h, hGw0 w hw]
      have hV0' : V' t = 0 := by
        change V (e t) = 0
        rw [hbelow t h, hV0]
      simp only [hV0', hG0' [] (by simp; omega), fun j ↦ hG0' [j] (by simpa using hk),
        zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero, hf0 t ⟨htI.1, h⟩ x]
    · have h' := (hGV t ⟨h, htI.2⟩).2 x
      simp only [G', V', habove t h]
      exact h'
  have hreg (n : ℕ) (hn : n + 5 ≤ k) := contDiffOn_outwardFoliation_words (k := k - 5) hJ0
    (by omega) hc (fun w hw ↦ (hCc w (by omega)).continuousOn)
    (fun t w hw j r x ↦ hCs t w (by omega) j r x) (fun w n hw ↦ hCj w n (by omega))
    (fun w hw ↦ hG'c w (by omega)) hG's hG't hcoer' heq n [] (by simp; omega)
  let U (q : ℝ × E) : Vec := if q.1 ≤ t₀ then 0 else G [] q.1 (ambientProjection q.2)
  have hU (q : ℝ × E) : U q = G' [] q.1 (ambientProjection q.2) := by
    change (if q.1 ≤ t₀ then 0 else _) = G [] (e q.1) _
    split_ifs with h
    · rw [hbelow _ h, hG0]
      rfl
    · rw [habove _ (not_le.mp h).le]
  have hUf : U = fun q : ℝ × E ↦ G' [] q.1 (ambientProjection q.2) := funext hU
  refine ⟨U, fun m hm q hq ↦ ?_, fun t htt p ↦ ite_eq_left htt, fun t r s y ↦ ?_, ?_⟩
  · by_cases h : q.1 < t₀
    · refine ContDiffAt.contDiffWithinAt ?_
      refine (contDiffAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds h] with r hr
      exact ite_eq_left (le_of_lt hr)
    · have hmem : q ∈ Ioo a t₁ ×ˢ {p : E | p.2 ≠ 0} :=
        ⟨⟨ha.trans_le (not_lt.mp h), hq.1⟩, hq.2⟩
      rw [hUf]
      exact ((hreg m hm).contDiffAt ((isOpen_Ioo.prod isOpen_ambientDomain).mem_nhds
        hmem)).contDiffWithinAt
  · have hr : ((r + 1 : ℝ) : UnitAddCircle) = r := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have hs : ((s + 1 : ℝ) : UnitAddCircle) = s := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [hU, ambientProjection, traceCoverMap, hr, hs, and_self]
  · intro t htI θ y
    dsimp only
    have hy : (y : Space) ≠ 0 := by
      intro h
      have := mem_sphere_zero_iff_norm.mp y.property
      simp [h] at this
    have hproj : ambientProjection (θ, (y : Space)) =
        (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
      rw [ambientProjection, finiteAcousticDirection_eq]
      rfl
    have hs := hasFDerivAt_finiteAcousticAmbientLift hJ0 (p := (θ, (y : Space))) hy (g := G' [] t)
      (d := fun j ↦ G' [j] t) (fun j ↦ by
        simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
          hG's t (Ioo_subset_Icc_self htI) [] (by simp; omega) j 0)
    have hD := hasFDerivAt_section_eval (hG't t htI)
      (continuousAt_ambientProjection (p := (θ, (y : Space))) hy) hs
    have hdt : fderiv ℝ U (t, (θ, (y : Space))) (1, 0) =
        V' t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
      rw [hUf, hD.fderiv, ← hproj]
      simp
    have hdj (j : L) : fderiv ℝ U (t, (θ, (y : Space)))
        (0, outwardFoliationVelocity J (θ, (y : Space)) j) =
          G' [j] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
      rw [hUf, outwardFoliationVelocity_eq]
      have hd₁ := hD.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_ambientFlow J (θ, (y : Space)) j))
        (by rw [traceAmbientFlow_zero])
      have hd₂ : HasDerivAt
          (fun s ↦ G' [] t (flow J j s (ambientProjection (θ, (y : Space)))))
          ((G' [j] t).comp (flow J j 0) (ambientProjection (θ, (y : Space)))) 0 :=
        ((ContinuousMap.evalCLM ℝ (ambientProjection (θ, (y : Space))) :
          C(X, Vec) →L[ℝ] Vec).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
            (hG's t (Ioo_subset_Icc_self htI) [] (by simp; omega) j 0)
      rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at hd₂
      rw [hD.fderiv, ← hproj]
      refine hd₁.unique ?_
      have hfun : ((fun q : ℝ × E ↦ G' [] q.1 (ambientProjection q.2)) ∘
          fun s ↦ (t, traceAmbientFlow J j s (θ, (y : Space)))) =
          fun s ↦ G' [] t (flow J j s (ambientProjection (θ, (y : Space)))) := by
        funext s
        exact congrArg (G' [] t) (ambientProjection_flow J j s hy)
      rw [hfun]
      exact hd₂
    rw [hdt]
    simp only [hdj, hU, hproj]
    rw [← hC0 t θ y]
    exact heq t (Ioo_subset_Icc_self htI) _

end NLW
