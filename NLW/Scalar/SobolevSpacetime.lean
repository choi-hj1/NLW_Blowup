module

public import NLW.Scalar.SpatialJetWeights
public import NLW.Scalar.SpatialJetFamily
public import NLW.Scalar.SpacetimeRegularity

/-! # Spacetime regularity from local spatial Sobolev bounds

The spatial Sobolev bounds in Section 9.4 supply the weak spatial equations for the real inverse
Fourier slices. The two base weak time equations then give a smooth solution of the semilinear
equation on the open slab.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

local notation "Spacetime" => ℝ × Space

/-- The spatial coordinate partial of a spacetime field, taken at fixed time. -/
@[expose] noncomputable def spatialSlicePartial (i : Fin 3) (q : Spacetime → ℝ)
    (z : Spacetime) : ℝ :=
  fderiv ℝ (fun x ↦ q (z.1, x)) z.2 (WithLp.toLp 2 (Pi.single i 1))

/-- The spatial derivative of a spacetime field in the directions of a word,
with the head of the word acting outermost. -/
@[expose] noncomputable def spatialSliceWord (q : Spacetime → ℝ) :
    List (Fin 3) → Spacetime → ℝ
  | [] => q
  | i :: w => spatialSlicePartial i (spatialSliceWord q w)

/-- The empty spatial derivative word is the field itself. -/
@[simp] theorem spatialSliceWord_nil (q : Spacetime → ℝ) : spatialSliceWord q [] = q := rfl

/-- Prepending a direction applies the corresponding spatial partial. -/
@[simp] theorem spatialSliceWord_cons (q : Spacetime → ℝ) (i : Fin 3) (w : List (Fin 3)) :
    spatialSliceWord q (i :: w) = spatialSlicePartial i (spatialSliceWord q w) := rfl

/-- A spatial slice partial equals the full derivative in the corresponding
spatial direction at a differentiability point. -/
theorem spatialSlicePartial_eq_spacetimeBasisPartial {q : Spacetime → ℝ} {z : Spacetime}
    (hq : DifferentiableAt ℝ q z) (i : Fin 3) :
    spatialSlicePartial i q z = spacetimeBasisPartial i.succ q z := by
  rcases z with ⟨t, x⟩
  have hslice := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hcomp := hq.hasFDerivAt.comp x hslice
  rw [spatialSlicePartial, spacetimeBasisPartial, spacetimeBasisDirection_succ]
  change fderiv ℝ (q ∘ Prod.mk t) x _ = _
  rw [hcomp.fderiv]
  simp

private theorem spatialSlicePartial_congr {D : Set Spacetime} (hD : IsOpen D)
    {q r : Spacetime → ℝ} (h : EqOn q r D) (i : Fin 3) :
    EqOn (spatialSlicePartial i q) (spatialSlicePartial i r) D := by
  rintro ⟨t, x⟩ hz
  have hc : Continuous (fun y : Space ↦ (t, y)) := continuous_const.prodMk continuous_id
  have he : (fun y ↦ q (t, y)) =ᶠ[𝓝 x] (fun y ↦ r (t, y)) :=
    Filter.Eventually.mono ((hc.tendsto x) (hD.mem_nhds hz)) fun _ hy ↦ h hy
  unfold spatialSlicePartial
  rw [he.fderiv_eq (𝕜 := ℝ)]

/-- All spatial slice derivatives depend only on the field on the open domain. -/
theorem spatialSliceWord_congr {D : Set Spacetime} (hD : IsOpen D)
    {q r : Spacetime → ℝ} (h : EqOn q r D) (w : List (Fin 3)) :
    EqOn (spatialSliceWord q w) (spatialSliceWord r w) D := by
  induction w with
  | nil => exact h
  | cons i w ih => exact spatialSlicePartial_congr hD ih i

private theorem spatialSliceWord_eq_family {D : Set Spacetime} (hD : IsOpen D)
    {U : List (Fin 3) → Spacetime → ℝ}
    (hU : ∀ w, DifferentiableOn ℝ (U w) D)
    (hs : ∀ (i : Fin 3) w, EqOn (spacetimeBasisPartial i.succ (U w)) (U (i :: w)) D)
    (w : List (Fin 3)) :
    EqOn (spatialSliceWord (U []) w) (U w) D := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons i w ih =>
    intro z hz
    rw [spatialSliceWord_cons, spatialSlicePartial_congr hD ih i hz,
      spatialSlicePartial_eq_spacetimeBasisPartial ((hU w).differentiableAt (hD.mem_nhds hz))]
    exact hs i w hz

/-- Pointwise agreement of both spatial jet families on the domain preserves
the value of a semilinear source there. -/
theorem BoxSemilinearPolynomial.evalSpacetime_congr {D : Set Spacetime}
    (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    {U V U' V' : List (Fin 3) → Spacetime → ℝ}
    (hU : ∀ w, EqOn (U w) (U' w) D) (hV : ∀ w, EqOn (V w) (V' w) D) :
    EqOn (p.evalSpacetime U V) (p.evalSpacetime U' V') D := by
  intro z hz
  unfold BoxSemilinearPolynomial.evalSpacetime BoxSemilinearPolynomial.eval
  generalize p.toJetPolynomial = P
  induction P with
  | coeff a ha => rfl
  | u w => simpa only [BoxJetPolynomial.eval, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      using hU w hz
  | v w => simpa only [BoxJetPolynomial.eval, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      using hV w hz
  | add p q hp hq => exact congrArg₂ (· + ·) hp hq
  | mul p q hp hq => exact congrArg₂ (· * ·) hp hq

private theorem locallyIntegrableOn_eval_of_continuousOn
    {Ω : Set (Fin 4 → ℝ)} (p : BoxSemilinearPolynomial Ω) (hΩ : IsOpen Ω)
    {U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ}
    (hU : ∀ w, ContinuousOn (U w) Ω)
    (hV : ∀ w, LocallyIntegrableOn (V w) Ω volume) :
    LocallyIntegrableOn (p.eval U V) Ω volume := by
  induction p with
  | base p =>
    rw [BoxSemilinearPolynomial.eval_base]
    exact (p.continuousOn_eval hU).locallyIntegrableOn hΩ.measurableSet
  | v w => exact hV w
  | add p q hp hq => exact hp.add hq
  | scale a ha p hp => exact hp.continuousOn_mul ha.continuous.continuousOn hΩ.isLocallyClosed

private theorem locallyIntegrableOn_evalSpacetime_of_weak_time
    {D : Set Spacetime} (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    (hD : IsOpen D) {U V : List (Fin 3) → Spacetime → ℝ}
    (hsU : ∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ (U w) (U (i :: w)))
    (hsV : ∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ (V w) (V (i :: w)))
    (htU : HasWeakSpacetimePartialOn D 0 (U []) (V [])) :
    LocallyIntegrableOn (p.evalSpacetime U V) D volume := by
  have hΩ := hD.preimage boxCoordinates.symm.continuous
  obtain ⟨Uc, hc, he, _, _⟩ := exists_continuousOn_spatial_family_of_weak_time hΩ
    (fun i w ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hsU i w))
    (fun i w ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hsV i w))
    (hasWeakPartialOn_boxCoordinates_symm_iff.mpr htU)
  have hInt := locallyIntegrableOn_eval_of_continuousOn p hΩ hc
    (fun w ↦ locallyIntegrableOn_boxCoordinates_symm_iff.mpr (hsV 0 w).1)
  have h := hInt.congr (p.eval_ae_eq he (fun _ ↦ Filter.EventuallyEq.rfl)).symm
  apply locallyIntegrableOn_boxCoordinates_symm_iff.mp
  simpa only [BoxSemilinearPolynomial.evalSpacetime, comp_def,
    ContinuousLinearEquiv.apply_symm_apply] using h

section

variable {a R : ℝ}

local notation "I" => Ioi a
local notation "D" => Set.prod (Ioi a) (Metric.ball (0 : Space) R)

/-- All local-in-time spatial Sobolev orders of two Fourier profiles and the
two base weak time identities yield smooth representatives on the open slab.
At every point, the velocity is the first time derivative and the second time
derivative equals the source evaluated on actual spatial derivatives. -/
theorem BoxSemilinearPolynomial.exists_smooth_inverse_fourier_solution
    (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    {u v : ℝ → Space → ℂ}
    (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hU : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • u z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (hV : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • v z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (htU : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, realSpatialJet v [] z * φ z)
    (htV : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet v [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, p.evalSpacetime (realSpatialJet u) (realSpatialJet v) z * φ z) :
    ∃ q r : Spacetime → ℝ,
      (fun z : Spacetime ↦ (𝓕⁻ (u z.1) z.2).re) =ᵐ[volume.restrict D] q ∧
      (fun z : Spacetime ↦ (𝓕⁻ (v z.1) z.2).re) =ᵐ[volume.restrict D] r ∧
      ContDiffOn ℝ ∞ q D ∧ ContDiffOn ℝ ∞ r D ∧
      ∀ t x, (t, x) ∈ D →
        HasDerivAt (fun b ↦ q (b, x)) (r (t, x)) t ∧
        HasDerivAt (deriv (fun b ↦ q (b, x)))
          (p.evalSpacetime (spatialSliceWord q) (spatialSliceWord r) (t, x)) t := by
  have hD : IsOpen D := isOpen_Ioi.prod Metric.isOpen_ball
  have hstrip : D ⊆ I ×ˢ univ := prod_mono_right (subset_univ _)
  have hsU := (realSpatialJet_weak_partials_and_locallyIntegrableOn isOpen_Ioi hstrip hu
    (fun n K hKI hK ↦ integrable_fourier_moment_on_compact hu hK n (hU (n + 3) K hKI hK)))
  have hsV := (realSpatialJet_weak_partials_and_locallyIntegrableOn isOpen_Ioi hstrip hv
    (fun n K hKI hK ↦ integrable_fourier_moment_on_compact hv hK n (hV (n + 3) K hKI hK)))
  have hTimeU : HasWeakSpacetimePartialOn D 0 (realSpatialJet u []) (realSpatialJet v []) :=
    ⟨hsU.2 [], hsV.2 [], htU⟩
  have hSourceInt := locallyIntegrableOn_evalSpacetime_of_weak_time p hD hsU.1 hsV.1 hTimeU
  obtain ⟨U, V, heU, heV, hs, h⟩ :=
    p.exists_smooth_spacetime_representatives hD hsU.1 hsV.1 hTimeU
      ⟨hsV.2 [], hSourceInt, htV⟩
  have hdU (w : List (Fin 3)) := (h w).1.differentiableOn (by simp)
  have hdV (w : List (Fin 3)) := (h w).2.1.differentiableOn (by simp)
  have hSource := p.evalSpacetime_congr
    (fun w ↦ (spatialSliceWord_eq_family hD hdU (fun i s ↦ (hs i s).1) w).symm)
    (fun w ↦ (spatialSliceWord_eq_family hD hdV (fun i s ↦ (hs i s).2) w).symm)
  have htV' : EqOn (spacetimeBasisPartial 0 (V []))
      (p.evalSpacetime (spatialSliceWord (U [])) (spatialSliceWord (V []))) D :=
    (h []).2.2.2.1.trans hSource
  refine ⟨U [], V [], ?_, ?_, (h []).1, (h []).2.1, fun t x hz ↦
    hasDerivAt_spacetime_time_slice_and_deriv hD (hdU []) (hdV []) (h []).2.2.1 htV' hz⟩
  · exact (heU []).mono fun z hz ↦ (realSpatialJet_nil u z).symm.trans hz
  · exact (heV []).mono fun z hz ↦ (realSpatialJet_nil v z).symm.trans hz

/-- A prescribed continuous inverse Fourier representative of the first
field is itself smooth on the slab. Its second time derivative satisfies the
classical equation, with a smooth representative of the velocity. -/
theorem BoxSemilinearPolynomial.smooth_prescribed_inverse_fourier_solution
    (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    {u v : ℝ → Space → ℂ} {q : Spacetime → ℝ}
    (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hU : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • u z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (hV : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • v z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (htU : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, realSpatialJet v [] z * φ z)
    (htV : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet v [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, p.evalSpacetime (realSpatialJet u) (realSpatialJet v) z * φ z)
    (hq : ContinuousOn q D)
    (heq : (fun z : Spacetime ↦ (𝓕⁻ (u z.1) z.2).re) =ᵐ[volume.restrict D] q) :
    ContDiffOn ℝ ∞ q D ∧ ∃ r : Spacetime → ℝ,
      (fun z : Spacetime ↦ (𝓕⁻ (v z.1) z.2).re) =ᵐ[volume.restrict D] r ∧
      ContDiffOn ℝ ∞ r D ∧
      ∀ t x, (t, x) ∈ D →
        HasDerivAt (fun b ↦ q (b, x)) (r (t, x)) t ∧
        HasDerivAt (deriv (fun b ↦ q (b, x)))
          (p.evalSpacetime (spatialSliceWord q) (spatialSliceWord r) (t, x)) t := by
  have hD : IsOpen D := isOpen_Ioi.prod Metric.isOpen_ball
  obtain ⟨f, r, hef, her, hf, hr, hp⟩ := p.exists_smooth_inverse_fourier_solution hu hv hU hV htU htV
  have hqf := eqOn_continuous_spacetime_representatives hD hq hf.continuousOn heq hef
  refine ⟨hf.congr hqf, r, her, hr, fun t x hz ↦ ?_⟩
  have hc : Continuous (fun b : ℝ ↦ (b, x)) := continuous_id.prodMk continuous_const
  have he {b : ℝ} (hb : (b, x) ∈ D) : (fun c ↦ q (c, x)) =ᶠ[𝓝 b] (fun c ↦ f (c, x)) :=
    Filter.Eventually.mono ((hc.tendsto b) (hD.mem_nhds hb)) fun _ hw ↦ hqf hw
  have hed : deriv (fun b ↦ q (b, x)) =ᶠ[𝓝 t] deriv (fun b ↦ f (b, x)) :=
    Filter.Eventually.mono ((hc.tendsto t) (hD.mem_nhds hz)) fun _ hb ↦ (he hb).deriv_eq
  have hsrc := p.evalSpacetime_congr (V := spatialSliceWord r) (spatialSliceWord_congr hD hqf)
    (fun _ _ _ ↦ rfl) hz
  exact ⟨(hp t x hz).1.congr_of_eventuallyEq (he hz),
    ((hp t x hz).2.congr_of_eventuallyEq hed).congr_deriv hsrc.symm⟩

end

end NLW
