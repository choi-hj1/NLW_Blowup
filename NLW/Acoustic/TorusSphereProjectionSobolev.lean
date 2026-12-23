module

public import NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Radial.BallForcingDensity
import NLW.Radial.SolidHarmonicDensity
import NLW.Radial.JoinedAnnularJets
import NLW.Radial.ComplexModeReconstruction
import NLW.Angular.SphericalGreen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Holder

/-! # Tangential differentiation of the torus–sphere projection

The cutoff commutes with the isometric phase and rotation actions and hence
with their infinitesimal generators on the domains of strong differentiation.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

local notation "Transverse" => OuterTorus × UnitSphere
local notation "ScalarSection" => Lp ℝ 2 outerTransverseMeasure
local notation "AcousticSection" => L2Array (Fin 6) outerTransverseMeasure

/-- Phase translations and orthogonal transformations preserve the normalized
product measure. -/
theorem measurePreserving_torusSphereTransform (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (torusSphereTransform θ Q) outerTransverseMeasure
      outerTransverseMeasure := by
  have hθ : MeasurePreserving (fun x : OuterTorus => x + θ)
      outerTorusMeasure outerTorusMeasure :=
    (measurePreserving_add_right (volume : Measure UnitAddCircle) θ.1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle) θ.2)
  exact hθ.prod (measurePreserving_sphereMap Q)

/-- The pullback on the scalar section Hilbert space. -/
@[expose] noncomputable def torusSpherePullback (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
    ScalarSection →ₗᵢ[ℝ] ScalarSection :=
  Lp.compMeasurePreservingₗᵢ ℝ (torusSphereTransform θ Q)
    (measurePreserving_torusSphereTransform θ Q)

/-- Pullback agrees with composition on continuous representatives. -/
theorem torusSpherePullback_toLp (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (g : C(Transverse, ℝ)) :
    torusSpherePullback θ Q (ContinuousMap.toLp 2 outerTransverseMeasure ℝ g) =
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ (g.comp (torusSphereTransform θ Q)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp 2 outerTransverseMeasure ℝ g)
      (measurePreserving_torusSphereTransform θ Q),
    (measurePreserving_torusSphereTransform θ Q).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) outerTransverseMeasure g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) outerTransverseMeasure (g.comp (torusSphereTransform θ Q))]
    with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- The retained scalar (L^2) subspace is mapped onto itself by each pullback. -/
theorem map_torusSphereTrialL2_pullback (N : ℕ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    (torusSphereTrialL2 N).map (torusSpherePullback θ Q).toLinearMap =
      torusSphereTrialL2 N := by
  unfold torusSphereTrialL2
  apply le_antisymm
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨g.comp (torusSphereTransform θ Q), comp_torusSphereTransform_mem_trial hg θ Q, ?_⟩
    exact (torusSpherePullback_toLp θ Q g).symm
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨ContinuousMap.toLp 2 outerTransverseMeasure ℝ (g.comp (torusSphereTransform (-θ) Q.symm)),
      ⟨_, comp_torusSphereTransform_mem_trial hg (-θ) Q.symm, rfl⟩, ?_⟩
    change torusSpherePullback θ Q
      (ContinuousMap.toLp 2 outerTransverseMeasure ℝ (g.comp (torusSphereTransform (-θ) Q.symm))) = _
    rw [torusSpherePullback_toLp]
    have he : (g.comp (torusSphereTransform (-θ) Q.symm)).comp (torusSphereTransform θ Q) = g := by
      ext x
      change g ((x.1 + θ) + -θ, sphereMap Q.symm (sphereMap Q x.2)) = g x
      rw [add_neg_cancel_right, show sphereMap Q.symm (sphereMap Q x.2) = x.2 from
        Subtype.ext (Q.symm_apply_apply (x.2 : Space))]
    rw [he]
    rfl

/-- Orthogonal projection commutes with every transverse pullback. -/
theorem torusSpherePullback_projection (N : ℕ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (u : ScalarSection) :
    torusSpherePullback θ Q (torusSphereProjection N u) =
      torusSphereProjection N (torusSpherePullback θ Q u) := by
  let f := torusSpherePullback θ Q
  let V := torusSphereTrialL2 N
  have h : V.map f.toLinearMap = V := map_torusSphereTrialL2_pullback N θ Q
  have : FiniteDimensional ℝ (V.map f.toLinearMap) := by infer_instance
  change f (V.starProjection u) = V.starProjection (f u)
  calc
    _ = (V.map f.toLinearMap).starProjection (f u) := f.map_starProjection V u
    _ = _ := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · rw [h]
        exact Submodule.coe_mem _
      · intro w hw
        exact V.starProjection_inner_eq_zero _ _ (h ▸ hw)

/-- Differentiating transverse equivariance gives commutation with the strong
derivative of any translation or rotation orbit. -/
theorem hasDerivAt_torusSpherePullback_projection (N : ℕ)
    (θ : ℝ → OuterTorus) (Q : ℝ → Space ≃ₗᵢ[ℝ] Space)
    {u v : ScalarSection} {t : ℝ}
    (hd : HasDerivAt (fun s => torusSpherePullback (θ s) (Q s) u) v t) :
    HasDerivAt (fun s => torusSpherePullback (θ s) (Q s) (torusSphereProjection N u))
      (torusSphereProjection N v) t := by
  simpa only [Function.comp_def, torusSpherePullback_projection] using
    (torusSphereProjection N).hasFDerivAt.comp_hasDerivAt t hd

/-- Orthogonal truncation is a contraction on scalar sections. -/
theorem norm_torusSphereProjection_le (N : ℕ) (u : ScalarSection) :
    ‖torusSphereProjection N u‖ ≤ ‖u‖ :=
  (torusSphereTrialL2 N).norm_starProjection_apply_le u

/-- Orbit derivatives of two scalar sections obey the skew identity because
simultaneous pullback preserves their inner product. -/
theorem inner_torusSpherePullback_deriv_eq_neg
    (θ : ℝ → OuterTorus) (Q : ℝ → Space ≃ₗᵢ[ℝ] Space)
    {u v du dv : ScalarSection} {t : ℝ}
    (h₀ : θ t = 0) (hQ : Q t = LinearIsometryEquiv.refl ℝ Space)
    (hu : HasDerivAt (fun s => torusSpherePullback (θ s) (Q s) u) du t)
    (hv : HasDerivAt (fun s => torusSpherePullback (θ s) (Q s) v) dv t) :
    inner ℝ du v = -inner ℝ u dv := by
  have hId (w : ScalarSection) :
      torusSpherePullback (θ t) (Q t) w = w := by
    rw [h₀, hQ]
    have he : (torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space) :
        Transverse → Transverse) = id := by
      funext x
      exact Prod.ext (add_zero x.1) (Subtype.ext rfl)
    change Lp.compMeasurePreserving _ _ w = w
    generalize measurePreserving_torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space) = h
    revert h
    rw [he]
    intro h
    exact Lp.compMeasurePreserving_id_apply w
  have hinner : (fun s => inner ℝ (torusSpherePullback (θ s) (Q s) u)
      (torusSpherePullback (θ s) (Q s) v)) = fun _ => inner ℝ u v :=
    funext fun s => (torusSpherePullback (θ s) (Q s)).inner_map_map u v
  have hd := HasDerivAt.inner ℝ hu hv
  rw [hinner, hId, hId] at hd
  exact eq_neg_of_add_eq_zero_right (hd.unique (hasDerivAt_const t (inner ℝ u v)))

/-- Phase derivatives along arbitrary real directions, including the two
coordinate angle derivatives. -/
theorem hasDerivAt_torusSphereAngle_projection (N : ℕ) (Ω : ℝ × ℝ)
    {u v : ScalarSection}
    (hd : HasDerivAt (fun s =>
      torusSpherePullback (outerPhaseShift Ω s) (LinearIsometryEquiv.refl ℝ Space) u) v 0) :
    HasDerivAt (fun s =>
      torusSpherePullback (outerPhaseShift Ω s) (LinearIsometryEquiv.refl ℝ Space)
        (torusSphereProjection N u)) (torusSphereProjection N v) 0 :=
  hasDerivAt_torusSpherePullback_projection N (outerPhaseShift Ω) _ hd

/-- Every scaled coordinate-plane rotation commutes with the cutoff, where
the parameter (J^{-1}s) gives the generator scaled by (J^{-1}). -/
theorem hasDerivAt_torusSphereRotation_projection (N : ℕ) (J : ℝ)
    (i j : Fin 3) (hij : i ≠ j) {u v : ScalarSection}
    (hd : HasDerivAt (fun s => torusSpherePullback 0 (rotPlane i j hij (J⁻¹ * s)) u) v 0) :
    HasDerivAt (fun s => torusSpherePullback 0 (rotPlane i j hij (J⁻¹ * s))
      (torusSphereProjection N u)) (torusSphereProjection N v) 0 :=
  hasDerivAt_torusSpherePullback_projection N (fun _ => 0) _ hd

/-- A six-component section belongs to the trial space exactly when each
component belongs to the scalar trial space. -/
theorem mem_shiftedAcousticTrial_iff (N : ℕ) (u : AcousticSection) :
    u ∈ shiftedAcousticTrial N ↔ ∀ i, u i ∈ torusSphereTrialL2 N := by
  unfold shiftedAcousticTrial
  constructor
  · rintro ⟨v, rfl⟩ i
    exact (v i).property
  · intro hu
    refine ⟨fun i => ⟨u i, hu i⟩, ?_⟩
    exact PiLp.ext fun i => rfl

/-- The six-component orthogonal projection acts by the scalar projection in
each component. -/
theorem shiftedAcousticTrial_starProjection_apply (N : ℕ) (u : AcousticSection) (i : Fin 6) :
    ((shiftedAcousticTrial N).starProjection u) i = torusSphereProjection N (u i) := by
  let v : AcousticSection := WithLp.toLp 2 (fun j => torusSphereProjection N (u j))
  have hproj : (shiftedAcousticTrial N).starProjection u = v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (mem_shiftedAcousticTrial_iff N v).mpr fun j => Submodule.coe_mem _
    · intro z hz
      rw [PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro j _
      exact (torusSphereTrialL2 N).starProjection_inner_eq_zero (u j) (z j)
        ((mem_shiftedAcousticTrial_iff N z).mp hz j)
  rw [hproj]

/-- Orthogonal truncation is a contraction in the six-component energy norm. -/
theorem norm_shiftedAcousticTrial_starProjection_le (N : ℕ) (u : AcousticSection) :
    ‖(shiftedAcousticTrial N).starProjection u‖ ≤ ‖u‖ :=
  (shiftedAcousticTrial N).norm_starProjection_apply_le u

/-- Transverse pullback of a six-component section, applied componentwise. -/
@[expose] noncomputable def shiftedAcousticPullback (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (u : AcousticSection) : AcousticSection :=
  WithLp.toLp 2 fun i => torusSpherePullback θ Q (u i)

/-- The six-component cutoff intertwines the six-component pullback action. -/
theorem shiftedAcousticPullback_starProjection (N : ℕ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (u : AcousticSection) :
    shiftedAcousticPullback θ Q ((shiftedAcousticTrial N).starProjection u) =
      (shiftedAcousticTrial N).starProjection (shiftedAcousticPullback θ Q u) := by
  apply PiLp.ext
  intro i
  change torusSpherePullback θ Q (((shiftedAcousticTrial N).starProjection u) i) =
    ((shiftedAcousticTrial N).starProjection (shiftedAcousticPullback θ Q u)) i
  rw [shiftedAcousticTrial_starProjection_apply, shiftedAcousticTrial_starProjection_apply]
  exact torusSpherePullback_projection N θ Q (u i)

/-- Strong tangential differentiation commutes with truncation of all six
components. -/
theorem hasDerivAt_shiftedAcousticPullback_starProjection (N : ℕ)
    (θ : ℝ → OuterTorus) (Q : ℝ → Space ≃ₗᵢ[ℝ] Space)
    {u v : AcousticSection} {t : ℝ}
    (hd : HasDerivAt (fun s => shiftedAcousticPullback (θ s) (Q s) u) v t) :
    HasDerivAt
      (fun s => shiftedAcousticPullback (θ s) (Q s) ((shiftedAcousticTrial N).starProjection u))
      ((shiftedAcousticTrial N).starProjection v) t := by
  simpa only [Function.comp_def, shiftedAcousticPullback_starProjection] using
    (shiftedAcousticTrial N).starProjection.hasFDerivAt.comp_hasDerivAt t hd

/-- The skew identity for the generators of transverse pullbacks in the
six-component energy inner product. -/
theorem inner_shiftedAcousticPullback_deriv_eq_neg
    (θ : ℝ → OuterTorus) (Q : ℝ → Space ≃ₗᵢ[ℝ] Space)
    {u v du dv : AcousticSection} {t : ℝ}
    (h₀ : θ t = 0) (hQ : Q t = LinearIsometryEquiv.refl ℝ Space)
    (hu : HasDerivAt (fun s => shiftedAcousticPullback (θ s) (Q s) u) du t)
    (hv : HasDerivAt (fun s => shiftedAcousticPullback (θ s) (Q s) v) dv t) :
    inner ℝ du v = -inner ℝ u dv := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p : AcousticSection →L[ℝ] ScalarSection := PiLp.proj 2 (fun _ : Fin 6 => ScalarSection) i
  exact inner_torusSpherePullback_deriv_eq_neg θ Q h₀ hQ
    (p.hasFDerivAt.comp_hasDerivAt t hu) (p.hasFDerivAt.comp_hasDerivAt t hv)

/-- Enlarging the common cutoff retains all previously retained modes. -/
theorem monotone_torusSphereTrialL2 : Monotone torusSphereTrialL2 := by
  intro N M hNM
  unfold torusSphereTrialL2
  apply Submodule.map_mono
  apply Submodule.span_mono
  rintro _ ⟨k, b, l, P, hP, hx, hy, hl, rfl⟩
  have hcast : (N : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hNM
  have hleft : -(M : ℤ) ≤ -(N : ℤ) := neg_le_neg hcast
  exact ⟨k, b, l, P, hP, ⟨hleft.trans hx.1, hx.2.trans hcast⟩,
    ⟨hleft.trans hy.1, hy.2.trans hcast⟩, hl.trans hNM, rfl⟩

private noncomputable def torusSphereModeLift (k : ℤ × ℤ) (b : Bool) :
    Lp ℝ 2 sphereProb →L[ℝ] ScalarSection :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL outerTransverseMeasure ⊤ 2 2
    (ContinuousMap.toLp ⊤ outerTransverseMeasure ℝ
      ((realTorusFactor k b).comp ContinuousMap.fst))).comp
    ((Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      ((measurePreserving_snd (μ := outerTorusMeasure) (ν := sphereProb)) :
        MeasurePreserving Prod.snd outerTransverseMeasure sphereProb)).toContinuousLinearMap)

private theorem torusSphereModeLift_toLp (k : ℤ × ℤ) (b : Bool) (q : C(UnitSphere, ℝ)) :
    torusSphereModeLift k b (ContinuousMap.toLp 2 sphereProb ℝ q) =
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q) := by
  let h : MeasurePreserving Prod.snd outerTransverseMeasure sphereProb :=
    measurePreserving_snd (μ := outerTorusMeasure) (ν := sphereProb)
  let w := ContinuousMap.toLp ⊤ outerTransverseMeasure ℝ
    ((realTorusFactor k b).comp ContinuousMap.fst)
  let f := ContinuousMap.toLp 2 sphereProb ℝ q
  change (ContinuousLinearMap.mul ℝ ℝ).holderL outerTransverseMeasure ⊤ 2 2 w
    (Lp.compMeasurePreserving Prod.snd h f) = _
  rw [ContinuousLinearMap.holderL_apply_apply]
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) w
      (Lp.compMeasurePreserving Prod.snd h f),
    Lp.coeFn_compMeasurePreserving f h,
    h.quasiMeasurePreserving.ae_eq_comp (q.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb),
    ((realTorusFactor k b).comp ContinuousMap.fst).coeFn_toLp
      (p := ⊤) (𝕜 := ℝ) outerTransverseMeasure,
    (torusSphereMode k b q).coeFn_toLp (p := 2) (𝕜 := ℝ) outerTransverseMeasure]
    with x hmul hf hq hw hx
  change w x = (realTorusFactor k b) x.1 at hw
  change f x.2 = q x.2 at hq
  rw [hmul, hx, ContinuousLinearMap.mul_apply', hw, hf]
  change (realTorusFactor k b) x.1 * f x.2 = _
  rw [hq]
  rfl

/-- Rectangular frequency cutoffs and full harmonic degree cutoffs exhaust
the real transverse Hilbert space. -/
theorem dense_iUnion_torusSphereTrialL2 :
    Dense (⋃ N : ℕ, (torusSphereTrialL2 N : Set ScalarSection)) := by
  rw [← Submodule.coe_iSup_of_directed torusSphereTrialL2 monotone_torusSphereTrialL2.directed_le]
  let V := (⨆ N, torusSphereTrialL2 N).topologicalClosure
  have hV : IsClosed (V : Set ScalarSection) := isClosed_closure
  have hmode (k : ℤ × ℤ) (b : Bool) (q : C(UnitSphere, ℝ)) :
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q) ∈ V := by
    let L := torusSphereModeLift k b
    have hgen : Submodule.span ℝ {f : Lp ℝ 2 sphereProb | ∃ (l : ℕ) (P : Space → ℝ)
        (hP : IsSolidHarmonic l P), solidHarmonicRestrictionL2 hP = f} ≤
        V.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, P, hP, rfl⟩
      let N := max (max k.1.natAbs k.2.natAbs) l
      have hb₁ : (k.1.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr
        ((le_max_left _ _).trans (le_max_left _ _))
      have hb₂ : (k.2.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr
        ((le_max_right _ _).trans (le_max_left _ _))
      have hh (j : ℤ) (hj : (j.natAbs : ℤ) ≤ N) : j ∈ Icc (-(N : ℤ)) N := by
        rw [Int.natCast_natAbs] at hj
        exact abs_le.mp hj
      change L (ContinuousMap.toLp 2 sphereProb ℝ (solidHarmonicRestriction hP)) ∈ V
      change torusSphereModeLift k b _ ∈ V
      rw [torusSphereModeLift_toLp]
      apply Submodule.le_topologicalClosure _
      apply le_iSup torusSphereTrialL2 N
      change _ ∈ (torusSphereTrial N).map _
      exact ⟨_, Submodule.subset_span ⟨k, b, l, P, hP, hh _ hb₁, hh _ hb₂,
        le_max_right _ _, rfl⟩, rfl⟩
    have hcl : (⊤ : Submodule ℝ (Lp ℝ 2 sphereProb)) ≤ V.comap L.toLinearMap := by
      rw [← span_solidHarmonicRestrictionL2_closure_eq_top]
      exact closure_minimal hgen (hV.preimage L.continuous)
    rw [← torusSphereModeLift_toLp]
    exact hcl (Submodule.mem_top (x := ContinuousMap.toLp 2 sphereProb ℝ q))
  let e : C(Transverse, BallForcingDomain 0) :=
    ⟨fun x => ((⟨0, le_rfl, le_rfl⟩, x.1), x.2),
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩
  let F := (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).comp
    ((Complex.reCLM.compLeftContinuous ℝ Transverse).comp
      (e.compCLM ℝ ℂ))
  have hgen (f : C(BallForcingDomain 0, ℂ))
      (hf : f ∈ Submodule.span ℂ (separatedBallTests 0)) :
      ∀ c : ℂ, F (c • f) ∈ V := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, k, q, rfl⟩ := hf
      intro c
      let q' := (c * g 0) • q
      let qr := Complex.reCLM.compLeftContinuous ℝ UnitSphere q'
      let qi := Complex.imCLM.compLeftContinuous ℝ UnitSphere q'
      have he : Complex.reCLM.compLeftContinuous ℝ Transverse
          (e.compCLM ℝ ℂ (c • separatedBallTest hg.continuous.continuousOn k q)) =
          torusSphereMode k false qr - torusSphereMode k true qi := by
        ext x
        change (c * (g 0 * ballTimeCharacter k x.1 * q x.2)).re =
          (ballTimeCharacter k x.1).re * ((c * g 0) * q x.2).re -
            (ballTimeCharacter k x.1).im * ((c * g 0) * q x.2).im
        rw [show c * (g 0 * ballTimeCharacter k x.1 * q x.2) =
          ballTimeCharacter k x.1 * ((c * g 0) * q x.2) by ring, Complex.mul_re]
      change ContinuousMap.toLp 2 outerTransverseMeasure ℝ
        (Complex.reCLM.compLeftContinuous ℝ Transverse
          (e.compCLM ℝ ℂ (c • separatedBallTest hg.continuous.continuousOn k q))) ∈ V
      rw [he, map_sub]
      exact V.sub_mem (hmode k false qr) (hmode k true qi)
    | zero => intro c; rw [smul_zero, map_zero]; exact V.zero_mem
    | add f g hf hg ihf ihg =>
      intro c
      rw [show c • (f + g) = c • f + c • g from smul_add c f g, map_add]
      exact V.add_mem (ihf c) (ihg c)
    | smul d f hf ih =>
      intro c
      rw [smul_smul]
      exact ih (c * d)
  have hall (f : C(BallForcingDomain 0, ℂ)) : F f ∈ V := by
    have hf : f ∈ closure (Submodule.span ℂ (separatedBallTests 0) :
        Set C(BallForcingDomain 0, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_separatedBallTests_closure_eq_top]
      exact Submodule.mem_top
    exact closure_minimal (fun g hg => by
      change F g ∈ V
      simpa only [one_smul] using hgen g hg 1)
      (hV.preimage F.continuous) hf
  have hcont (f : C(Transverse, ℝ)) :
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ f ∈ V := by
    let r : C(BallForcingDomain 0, Transverse) :=
      ⟨fun x => (x.1.2, x.2), (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
    let g := Complex.ofRealCLM.compLeftContinuous ℝ (BallForcingDomain 0) (f.comp r)
    have he : Complex.reCLM.compLeftContinuous ℝ Transverse (e.compCLM ℝ ℂ g) = f := by
      ext x
      exact Complex.ofReal_re (f x)
    have he' : F g = ContinuousMap.toLp 2 outerTransverseMeasure ℝ f :=
      congrArg (ContinuousMap.toLp 2 outerTransverseMeasure ℝ) he
    exact he' ▸ hall g
  intro u
  change u ∈ V
  exact closure_minimal (Set.range_subset_iff.mpr hcont) hV
    (ContinuousMap.toLp_denseRange ℝ outerTransverseMeasure ℝ (p := 2) (by norm_num) u)

/-- The cutoffs converge strongly on scalar sections. -/
theorem tendsto_torusSphereProjection (u : ScalarSection) :
    Tendsto (fun N => torusSphereProjection N u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (dense_iUnion_torusSphereTrialL2 u) ε hε
  obtain ⟨M, hM⟩ := mem_iUnion.mp hv
  filter_upwards [eventually_ge_atTop M] with N hN
  change dist ((torusSphereTrialL2 N).starProjection u) u < ε
  rw [dist_comm, Submodule.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (monotone_torusSphereTrialL2 hN hM)).trans_lt hdist

/-- A tangential letter chooses a coordinate angle or one of the three cyclic
coordinate-plane rotations. -/
abbrev ShiftedAcousticTangentialLetter := Fin 2 ⊕ Fin 3

/-- Each cyclic coordinate plane uses distinct axes. -/
theorem ne_fin_three_succ (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- The phase part of the flow of a tangential letter. -/
@[expose] noncomputable def shiftedAcousticTangentialPhase :
    ShiftedAcousticTangentialLetter → ℝ → OuterTorus
  | .inl i => outerPhaseShift (if i = 0 then (1, 0) else (0, 1))
  | .inr _ => fun _ => 0

/-- The spherical part of the flow of a tangential letter, with rotation
generators scaled by the inverse radius. -/
@[expose] noncomputable def shiftedAcousticTangentialRotation (J : ℝ) :
    ShiftedAcousticTangentialLetter → ℝ → (Space ≃ₗᵢ[ℝ] Space)
  | .inl _ => fun _ => LinearIsometryEquiv.refl ℝ Space
  | .inr i => fun s => rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * s)

/-- The strong derivative associated with one tangential letter on an
acoustic section. -/
@[expose] def HasShiftedAcousticTangentialDeriv (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) (u v : AcousticSection) : Prop :=
  HasDerivAt (fun s => shiftedAcousticPullback (shiftedAcousticTangentialPhase i s)
    (shiftedAcousticTangentialRotation J i s) u) v 0

/-- A word derivative on its iterated strong domain. The head of the list
is the outermost derivative. -/
@[expose] def HasShiftedAcousticTangentialWord (J : ℝ) :
    List ShiftedAcousticTangentialLetter → AcousticSection → AcousticSection → Prop
  | [], u, v => u = v
  | i :: w, u, v => ∃ z, HasShiftedAcousticTangentialWord J w u z ∧
      HasShiftedAcousticTangentialDeriv J i z v

/-- A strong tangential word derivative is unique on its domain. -/
theorem HasShiftedAcousticTangentialWord.unique {J : ℝ}
    {w : List ShiftedAcousticTangentialLetter} {u d₁ d₂ : AcousticSection}
    (h₁ : HasShiftedAcousticTangentialWord J w u d₁)
    (h₂ : HasShiftedAcousticTangentialWord J w u d₂) : d₁ = d₂ := by
  induction w generalizing d₁ d₂ with
  | nil => exact h₁.symm.trans h₂
  | cons i w ih =>
    obtain ⟨v₁, hw₁, hv₁⟩ := h₁
    obtain ⟨v₂, hw₂, hv₂⟩ := h₂
    have he := ih hw₁ hw₂
    subst v₂
    exact hv₁.unique hv₂

/-- Commutation with the cutoff at every finite tangential word order. -/
theorem HasShiftedAcousticTangentialWord.starProjection {J : ℝ}
    {w : List ShiftedAcousticTangentialLetter} {u v : AcousticSection}
    (h : HasShiftedAcousticTangentialWord J w u v) (N : ℕ) :
    HasShiftedAcousticTangentialWord J w ((shiftedAcousticTrial N).starProjection u)
      ((shiftedAcousticTrial N).starProjection v) := by
  induction w generalizing v with
  | nil => exact congrArg (shiftedAcousticTrial N).starProjection h
  | cons i w ih =>
    obtain ⟨z, hz, hd⟩ := h
    exact ⟨_, ih hz, hasDerivAt_shiftedAcousticPullback_starProjection N _ _ hd⟩

/-- Skewness for both angle derivatives and all three scaled rotations. -/
theorem HasShiftedAcousticTangentialDeriv.inner_eq_neg {J : ℝ}
    {i : ShiftedAcousticTangentialLetter} {u v du dv : AcousticSection}
    (hu : HasShiftedAcousticTangentialDeriv J i u du)
    (hv : HasShiftedAcousticTangentialDeriv J i v dv) :
    inner ℝ du v = -inner ℝ u dv := by
  apply inner_shiftedAcousticPullback_deriv_eq_neg _ _ _ _ hu hv
  · cases i with
    | inl i => simp [shiftedAcousticTangentialPhase, outerPhaseShift]
    | inr i => rfl
  · cases i with
    | inl i => rfl
    | inr i =>
      apply LinearIsometryEquiv.ext
      intro x
      change rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * 0) x = x
      rw [mul_zero, rot_plane_zero_apply]

/-- The projected initial trace has the same word derivatives as projecting
after differentiation. The total squared energy of any finite collection of
these derivatives is bounded by that of the original trace. -/
theorem shiftedAcoustic_initialTrace_words (N : ℕ) (J : ℝ) (u₀ : AcousticSection)
    (W : Finset (List ShiftedAcousticTangentialLetter))
    (v : List ShiftedAcousticTangentialLetter → AcousticSection)
    (hv : ∀ w ∈ W, HasShiftedAcousticTangentialWord J w u₀ (v w)) :
    (∀ w ∈ W, HasShiftedAcousticTangentialWord J w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto u₀ : AcousticSection)
      ((shiftedAcousticTrial N).starProjection (v w))) ∧
    (∑ w ∈ W, ‖(shiftedAcousticTrial N).starProjection (v w)‖ ^ 2) ≤
      ∑ w ∈ W, ‖v w‖ ^ 2 := by
  refine ⟨fun w hw => (hv w hw).starProjection N, ?_⟩
  exact Finset.sum_le_sum fun w _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_shiftedAcousticTrial_starProjection_le N (v w)) 2

/-- Convergence of the Galerkin trace holds simultaneously in the six
components of each section. -/
theorem tendsto_shiftedAcousticTrial_starProjection (u : AcousticSection) :
    Tendsto (fun N => (shiftedAcousticTrial N).starProjection u) atTop (𝓝 u) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ScalarSection)
  have h : Tendsto (fun N i => torusSphereProjection N (u i)) atTop (𝓝 (fun i => u i)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_torusSphereProjection (u i)
  have he (N : ℕ) : e.symm (fun i => torusSphereProjection N (u i)) =
      (shiftedAcousticTrial N).starProjection u := by
    exact PiLp.ext fun i => (shiftedAcousticTrial_starProjection_apply N u i).symm
  simpa only [Function.comp_def, he, show e.symm (fun i => u i) = u from rfl] using
    (e.symm.continuous.tendsto (fun i => u i)).comp h

/-- Translating a real mode differentiates to the complementary real mode,
with the sign and angular frequency determined by its complex character. -/
theorem hasDerivAt_torusSphereMode_angle (k : ℤ × ℤ) (b : Bool)
    (Ω : ℝ × ℝ) (q : C(UnitSphere, ℝ)) :
    HasDerivAt
      (fun s => torusSpherePullback (outerPhaseShift Ω s)
        (LinearIsometryEquiv.refl ℝ Space)
        (ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q)))
      (((if b then (1 : ℝ) else -1) * (2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2))) •
        ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k (!b) q)) 0 := by
  let ω : ℝ := 2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)
  let a (s : ℝ) := ballTimeCharacter k (outerPhaseShift Ω s)
  let zr := ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k false q)
  let zi := ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k true q)
  have ha₀ : a 0 = 1 := by
    dsimp only [a]
    rw [ballTimeCharacter_outerPhaseShift]
    simp
  have ha : HasDerivAt a (Complex.I * (ω : ℂ)) 0 := by
    simpa only [zero_add, a, ω, ha₀, mul_one] using
      hasDerivAt_ballTimeCharacter_translate k Ω 0 0
  have hr : HasDerivAt (fun s => (a s).re) 0 0 := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ha
  have hi : HasDerivAt (fun s => (a s).im) ω 0 := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ha
  cases b
  · have he (s : ℝ) : (torusSphereMode k false q).comp
        (torusSphereTransform (outerPhaseShift Ω s) (LinearIsometryEquiv.refl ℝ Space)) =
        (a s).re • torusSphereMode k false q - (a s).im • torusSphereMode k true q := by
      ext x
      change (ballTimeCharacter k (x.1 + outerPhaseShift Ω s)).re * q x.2 =
        (a s).re * ((ballTimeCharacter k x.1).re * q x.2) -
          (a s).im * ((ballTimeCharacter k x.1).im * q x.2)
      rw [ballTimeCharacter_translate, Complex.mul_re]
      change ((ballTimeCharacter k x.1).re * (a s).re -
        (ballTimeCharacter k x.1).im * (a s).im) * q x.2 = _
      ring
    simp only [torusSpherePullback_toLp, he, map_sub, map_smul, Bool.not_false,
      Bool.false_eq_true, ite_false, neg_one_mul]
    simpa only [zr, zi, ω, zero_smul, zero_sub, neg_smul] using
      (hr.smul_const zr).fun_sub (hi.smul_const zi)
  · have he (s : ℝ) : (torusSphereMode k true q).comp
        (torusSphereTransform (outerPhaseShift Ω s) (LinearIsometryEquiv.refl ℝ Space)) =
        (a s).im • torusSphereMode k false q + (a s).re • torusSphereMode k true q := by
      ext x
      change (ballTimeCharacter k (x.1 + outerPhaseShift Ω s)).im * q x.2 =
        (a s).im * ((ballTimeCharacter k x.1).re * q x.2) +
          (a s).re * ((ballTimeCharacter k x.1).im * q x.2)
      rw [ballTimeCharacter_translate, Complex.mul_im]
      change ((ballTimeCharacter k x.1).re * (a s).im +
        (ballTimeCharacter k x.1).im * (a s).re) * q x.2 = _
      ring
    simp only [torusSpherePullback_toLp, he, map_add, map_smul, Bool.not_true, ite_true, one_mul]
    simpa only [zr, zi, ω, zero_smul, add_zero] using
      (hi.smul_const zr).fun_add (hr.smul_const zi)

/-- The sphere Dirichlet form on a solid harmonic is its spherical eigenvalue
times its squared (L^2) norm, with rotations counted as ordered pairs. -/
theorem IsSolidHarmonic.rotation_dirichlet {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) :
    (1 / 2 : ℝ) * (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
      (angularDerivative ij.1 ij.2 P y) ^ 2 ∂sphereProb) =
      (l : ℝ) * (l + 1) * ∫ y : UnitSphere, (P y) ^ 2 ∂sphereProb := by
  have h := integral_mul_sphereLaplacian_eq_neg_dirichlet hP.contDiff hP.contDiff
  simp_rw [hP.sphereLaplacian_eq] at h
  have he : (fun y : UnitSphere => P y * (-(l : ℝ) * (l + 1) * P y)) =
      fun y : UnitSphere => (-(l : ℝ) * (l + 1)) * (P y) ^ 2 := by
    funext y
    ring
  rw [he, integral_const_mul] at h
  simpa only [pow_two, neg_mul, neg_inj] using h.symm

private theorem hasDerivAt_continuousMap_of_joint_deriv {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {F F' : ℝ → C(K, ℝ)}
    (hc : Continuous (fun p : ℝ × K => F' p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) (t : ℝ) :
    HasDerivAt F (F' t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : Continuous (fun p : ℝ × K => F' p.1 p.2 - F' t p.2) :=
    hc.sub ((F' t).continuous.comp continuous_snd)
  have hall : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set K), ‖F' s x - F' t x‖ < ε / 2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (hp.norm.continuousAt (x := (t, x))).eventually_lt continuousAt_const
      (by simpa only [sub_self, norm_zero] using half_pos hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hall
  have ht : ∀ᶠ s in 𝓝[≠] t, s ∈ Metric.ball t δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
  have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  filter_upwards [ht, hne] with s hs hst
  rw [dist_eq_norm]
  suffices hn : ‖slope F t s - F' t‖ ≤ ε / 2 from hn.trans_lt (half_lt_self hε)
  refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_
  let g (r : ℝ) := F r x - r * F' t x
  have hdiff (r : ℝ) : HasDerivAt g (F' r x - F' t x) r := by
    simpa only [g, one_mul, id_eq] using (hd r x).fun_sub
      ((hasDerivAt_id r).mul_const (F' t x))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r (_ : r ∈ Metric.ball t δ) => (hdiff r).hasDerivWithinAt)
    (fun r hr => (hb hr x (mem_univ x)).le) (convex_ball t δ)
    (Metric.mem_ball_self hδ) hs
  have he : (slope F t s - F' t) x = (s - t)⁻¹ * (g s - g t) := by
    simp only [slope_def_module, sub_apply, smul_apply,
      smul_eq_mul, g]
    field_simp [sub_ne_zero.mpr hst]
    ring
  rw [he, norm_mul, norm_inv]
  calc
    _ ≤ ‖s - t‖⁻¹ * (ε / 2 * ‖s - t‖) := mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
    _ = ε / 2 := by
      rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst)), mul_one]

/-- A separated torus mode with smooth ambient spherical coefficient has the
strong scaled rotation derivative given by the ambient rotation field. -/
theorem hasDerivAt_torusSphereMode_rotation (k : ℤ × ℤ) (b : Bool) (J : ℝ)
    (i j : Fin 3) (hij : i ≠ j) {P : Space → ℝ} (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) :
    HasDerivAt
      (fun s => torusSpherePullback 0 (rotPlane i j hij (J⁻¹ * s))
        (ContinuousMap.toLp 2 outerTransverseMeasure ℝ
          (torusSphereMode k b ⟨fun y => P y, hP.continuous.comp continuous_subtypeVal⟩)))
      (J⁻¹ • ContinuousMap.toLp 2 outerTransverseMeasure ℝ
        (torusSphereMode k b ⟨fun y => angularDerivative i j P y,
          (contDiff_angular_derivative hP i j).continuous.comp continuous_subtypeVal⟩)) 0 := by
  let Q (s : ℝ) := rotPlane i j hij (J⁻¹ * s)
  let q : C(UnitSphere, ℝ) := ⟨fun y => P y, hP.continuous.comp continuous_subtypeVal⟩
  let q' : C(UnitSphere, ℝ) := ⟨fun y => angularDerivative i j P y,
    (contDiff_angular_derivative hP i j).continuous.comp continuous_subtypeVal⟩
  let F (s : ℝ) := (torusSphereMode k b q).comp (torusSphereTransform 0 (Q s))
  let F' (s : ℝ) := J⁻¹ • (torusSphereMode k b q').comp (torusSphereTransform 0 (Q s))
  have hcont : Continuous (fun p : ℝ × Transverse => F' p.1 p.2) := by
    have hr : Continuous (fun p : ℝ × Transverse => Q p.1 p.2.2) :=
      (continuous_rot_plane i j hij).comp
        ((continuous_fst.const_mul _).prodMk ((continuous_subtypeVal.comp continuous_snd).comp
          continuous_snd))
    have hk : Continuous (fun p : ℝ × Transverse => realTorusFactor k b p.2.1) :=
      (realTorusFactor k b).continuous.comp (continuous_fst.comp continuous_snd)
    have he (p : ℝ × Transverse) : F' p.1 p.2 =
        J⁻¹ * (realTorusFactor k b p.2.1 * angularDerivative i j P (Q p.1 p.2.2)) := by
      change J⁻¹ * (realTorusFactor k b (p.2.1 + 0) *
        angularDerivative i j P (Q p.1 p.2.2)) = _
      rw [add_zero]
    simp only [he]
    exact (hk.mul ((contDiff_angular_derivative hP i j).continuous.comp hr)).const_mul J⁻¹
  have hp (s : ℝ) (x : Transverse) : HasDerivAt (fun r => F r x) (F' s x) s := by
    have hr := (hasDerivAt_restrict_rotPlane hP i j hij x.2 (J⁻¹ * s)).comp s
      ((hasDerivAt_id s).const_mul J⁻¹)
    have he (r : ℝ) : F r x = realTorusFactor k b x.1 * P (Q r x.2) := by
      change realTorusFactor k b (x.1 + 0) * P (Q r x.2) = _
      rw [add_zero]
    simp only [he]
    have hh : HasDerivAt (fun r => realTorusFactor k b x.1 * P (Q r x.2))
        (realTorusFactor k b x.1 * (angularDerivative i j P (Q s x.2) * (J⁻¹ * 1))) s := by
      simpa only [Function.comp_def, Q, sphereMap, Subtype.coe_mk] using hr.const_mul (realTorusFactor k b x.1)
    apply hh.congr_deriv
    change _ = J⁻¹ * (realTorusFactor k b (x.1 + 0) * angularDerivative i j P (Q s x.2))
    rw [add_zero]
    ring
  have hzero : torusSphereTransform 0 (Q 0) = ContinuousMap.id Transverse := by
    apply ContinuousMap.ext
    intro x
    change (x.1 + 0, sphereMap (Q 0) x.2) = x
    refine Prod.ext (add_zero x.1) (Subtype.ext ?_)
    change Q 0 (x.2 : Space) = x.2
    simpa only [Q, mul_zero] using rot_plane_zero_apply i j hij (x.2 : Space)
  have h := (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_continuousMap_of_joint_deriv hcont hp 0)
  simpa only [torusSpherePullback_toLp, Function.comp_def, F, F', hzero,
    ContinuousMap.comp_id, map_smul] using h

/-- Each retained scalar section is in the domain of every strong tangential
generator. Its derivative belongs to the same scalar trial space. -/
theorem exists_torusSphereTrialL2_tangentialDeriv {N : ℕ} {u : ScalarSection}
    (hu : u ∈ torusSphereTrialL2 N) (J : ℝ) (i : ShiftedAcousticTangentialLetter) :
    ∃ v ∈ torusSphereTrialL2 N,
      HasDerivAt (fun s => torusSpherePullback (shiftedAcousticTangentialPhase i s)
        (shiftedAcousticTangentialRotation J i s) u) v 0 := by
  let D (s : ℝ) := torusSpherePullback (shiftedAcousticTangentialPhase i s)
    (shiftedAcousticTangentialRotation J i s)
  have hex : ∃ v, HasDerivAt (fun s => D s u) v 0 := by
    rcases hu with ⟨g, hg, rfl⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, b, l, P, hP, _, _, _, rfl⟩ := hg
      cases i with
      | inl a =>
        exact ⟨_, hasDerivAt_torusSphereMode_angle k b
          (if a = 0 then (1, 0) else (0, 1)) (solidHarmonicRestriction hP)⟩
      | inr a =>
        exact ⟨_, hasDerivAt_torusSphereMode_rotation k b J a (a + 1)
          (ne_fin_three_succ a) hP.contDiff⟩
    | zero =>
      exact ⟨0, by simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : ScalarSection)⟩
    | add f g _ _ hf hg =>
      obtain ⟨df, hdf⟩ := hf
      obtain ⟨dg, hdg⟩ := hg
      exact ⟨df + dg, by simpa only [map_add] using hdf.fun_add hdg⟩
    | smul c f _ hf =>
      obtain ⟨df, hdf⟩ := hf
      exact ⟨c • df, by simpa only [map_smul] using hdf.fun_const_smul c⟩
  obtain ⟨v, hv⟩ := hex
  have hfixed : torusSphereProjection N u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have hp := hasDerivAt_torusSpherePullback_projection N
    (shiftedAcousticTangentialPhase i) (shiftedAcousticTangentialRotation J i) hv
  rw [hfixed] at hp
  exact ⟨torusSphereProjection N v, Submodule.coe_mem _, hp⟩

/-- The six-component trial space is a domain for all five generators, and
each generator preserves the space. -/
theorem exists_shiftedAcousticTrial_tangentialDeriv {N : ℕ} {u : AcousticSection}
    (hu : u ∈ shiftedAcousticTrial N) (J : ℝ) (i : ShiftedAcousticTangentialLetter) :
    ∃ v ∈ shiftedAcousticTrial N, HasShiftedAcousticTangentialDeriv J i u v := by
  choose v hv hd using fun j : Fin 6 =>
    exists_torusSphereTrialL2_tangentialDeriv ((mem_shiftedAcousticTrial_iff N u).mp hu j) J i
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ScalarSection)
  refine ⟨e.symm v, (mem_shiftedAcousticTrial_iff N _).mpr hv, ?_⟩
  have hpi : HasDerivAt (fun s j =>
      torusSpherePullback (shiftedAcousticTangentialPhase i s)
        (shiftedAcousticTangentialRotation J i s) (u j)) v 0 := hasDerivAt_pi.mpr hd
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi

/-- Every finite word derivative of a trial section exists and remains in
the trial space. -/
theorem exists_shiftedAcousticTrial_tangentialWord {N : ℕ} {u : AcousticSection}
    (hu : u ∈ shiftedAcousticTrial N) (J : ℝ) (w : List ShiftedAcousticTangentialLetter) :
    ∃ v ∈ shiftedAcousticTrial N, HasShiftedAcousticTangentialWord J w u v := by
  induction w with
  | nil => exact ⟨u, hu, rfl⟩
  | cons i w ih =>
    obtain ⟨z, hz, hw⟩ := ih
    obtain ⟨v, hv, hd⟩ := exists_shiftedAcousticTrial_tangentialDeriv hz J i
    exact ⟨v, hv, z, hw, hd⟩

/-- At any given finite order, the projected trace converges with all word
derivatives in the six-component norm. -/
theorem shiftedAcoustic_initialTrace_words_eventually (J : ℝ) (u₀ : AcousticSection)
    (W : Finset (List ShiftedAcousticTangentialLetter))
    (v : List ShiftedAcousticTangentialLetter → AcousticSection)
    (hv : ∀ w ∈ W, HasShiftedAcousticTangentialWord J w u₀ (v w))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ w ∈ W, ∃ d,
      HasShiftedAcousticTangentialWord J w
        ((shiftedAcousticTrial N).orthogonalProjectionOnto u₀ : AcousticSection) d ∧
      ‖d - v w‖ < ε := by
  rw [Filter.eventually_all_finset]
  intro w hw
  have hh := Metric.tendsto_nhds.mp (tendsto_shiftedAcousticTrial_starProjection (v w)) ε hε
  filter_upwards [hh] with N hN
  exact ⟨_, (hv w hw).starProjection N, by rwa [dist_eq_norm] at hN⟩

/-- A first angle derivative contributes the squared Fourier frequency
times the squared scalar-section norm to the Dirichlet form. -/
theorem norm_sq_torusSphereMode_angle (k : ℤ × ℤ) (b : Bool)
    (Ω : ℝ × ℝ) (q : C(UnitSphere, ℝ)) {v : ScalarSection}
    (hd : HasDerivAt (fun s => torusSpherePullback (outerPhaseShift Ω s)
        (LinearIsometryEquiv.refl ℝ Space)
        (ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q))) v 0) :
    ‖v‖ ^ 2 = (2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)) ^ 2 *
      ‖ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q)‖ ^ 2 := by
  let ω := 2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)
  let u := ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q)
  let c : ℝ := (if b then 1 else -1) * ω
  let c' : ℝ := (if !b then 1 else -1) * ω
  have hv : v = c • ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k (!b) q) :=
    hd.unique (hasDerivAt_torusSphereMode_angle k b Ω q)
  have hdd : HasDerivAt (fun s => torusSpherePullback (outerPhaseShift Ω s)
        (LinearIsometryEquiv.refl ℝ Space) v) ((c * c') • u) 0 := by
    rw [hv]
    simpa only [map_smul, smul_smul, Bool.not_not, c', ω, u] using
      (hasDerivAt_torusSphereMode_angle k (!b) Ω q).fun_const_smul c
  have hskew := inner_torusSpherePullback_deriv_eq_neg (outerPhaseShift Ω)
    (fun _ => LinearIsometryEquiv.refl ℝ Space) (by simp [outerPhaseShift]) rfl hd hdd
  change inner ℝ v v = -inner ℝ u ((c * c') • u) at hskew
  have hc : c * c' = -(ω ^ 2) := by
    cases b <;> simp [c, c', pow_two]
  rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    neg_mul, neg_neg] at hskew
  exact hskew

/-- Each of the five strong tangential generators is a continuous linear
endomorphism of the six-component trial space. -/
noncomputable def shiftedAcousticTrialTangentialDeriv (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) : shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N := by
  let V := shiftedAcousticTrial N
  let f (u : V) : V :=
    ⟨(exists_shiftedAcousticTrial_tangentialDeriv u.property J i).choose,
      (exists_shiftedAcousticTrial_tangentialDeriv u.property J i).choose_spec.1⟩
  have hf (u : V) : HasShiftedAcousticTangentialDeriv J i (u : AcousticSection) (f u) :=
    (exists_shiftedAcousticTrial_tangentialDeriv u.property J i).choose_spec.2
  let D : V →ₗ[ℝ] V :=
    { toFun := f
      map_add' := fun u v => by
        apply Subtype.ext
        apply (hf (u + v)).unique
        let B (s : ℝ) := shiftedAcousticPullback (shiftedAcousticTangentialPhase i s)
          (shiftedAcousticTangentialRotation J i s)
        have he : (fun s => B s ((u + v : V) : AcousticSection)) =
            fun s => B s (u : AcousticSection) + B s (v : AcousticSection) := by
          funext s
          apply PiLp.ext
          intro j
          change torusSpherePullback _ _ ((u : AcousticSection) j + (v : AcousticSection) j) =
            torusSpherePullback _ _ ((u : AcousticSection) j) +
              torusSpherePullback _ _ ((v : AcousticSection) j)
          exact map_add _ _ _
        change HasDerivAt (fun s => B s ((u + v : V) : AcousticSection)) _ 0
        rw [he]
        exact (hf u).fun_add (hf v)
      map_smul' := fun c u => by
        apply Subtype.ext
        apply (hf (c • u)).unique
        let B (s : ℝ) := shiftedAcousticPullback (shiftedAcousticTangentialPhase i s)
          (shiftedAcousticTangentialRotation J i s)
        have he : (fun s => B s ((c • u : V) : AcousticSection)) =
            fun s => c • B s (u : AcousticSection) := by
          funext s
          apply PiLp.ext
          intro j
          change torusSpherePullback _ _ (c • (u : AcousticSection) j) =
            c • torusSpherePullback _ _ ((u : AcousticSection) j)
          exact map_smul _ _ _
        change HasDerivAt (fun s => B s ((c • u : V) : AcousticSection)) _ 0
        rw [he]
        exact (hf u).fun_const_smul c }
  exact D.toContinuousLinearMap

/-- The trial-space operator evaluates the strong tangential derivative. -/
theorem hasShiftedAcousticTangentialDeriv_trial (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) (u : shiftedAcousticTrial N) :
    HasShiftedAcousticTangentialDeriv J i (u : AcousticSection)
      (shiftedAcousticTrialTangentialDeriv N J i u : AcousticSection) := by
  unfold shiftedAcousticTrialTangentialDeriv
  exact (exists_shiftedAcousticTrial_tangentialDeriv u.property J i).choose_spec.2

/-- The finite-dimensional generator is skew for the trial-space inner
product inherited from the six-component Hilbert space. -/
theorem inner_shiftedAcousticTrialTangentialDeriv_eq_neg (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) (u v : shiftedAcousticTrial N) :
    inner ℝ (shiftedAcousticTrialTangentialDeriv N J i u) v =
      -inner ℝ u (shiftedAcousticTrialTangentialDeriv N J i v) :=
  (hasShiftedAcousticTangentialDeriv_trial N J i u).inner_eq_neg
    (hasShiftedAcousticTangentialDeriv_trial N J i v)

/-- On the trial space the strong word derivative is exactly the word of
continuous linear endomorphisms used in the Galerkin commutation. -/
theorem hasShiftedAcousticTangentialWord_trial (N : ℕ) (J : ℝ)
    (w : List ShiftedAcousticTangentialLetter) (u : shiftedAcousticTrial N) :
    HasShiftedAcousticTangentialWord J w (u : AcousticSection)
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w u : AcousticSection) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    exact ⟨_, ih, hasShiftedAcousticTangentialDeriv_trial N J i _⟩

private theorem norm_sq_torusSphereMode_toLp (k : ℤ × ℤ) (b : Bool) (q : C(UnitSphere, ℝ)) :
    ‖ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b q)‖ ^ 2 =
      (∫ θ, (realTorusFactor k b θ) ^ 2 ∂outerTorusMeasure) *
        ∫ y, (q y) ^ 2 ∂sphereProb := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp only [RCLike.conj_to_real, ← pow_two]
  have he (x : Transverse) : (torusSphereMode k b q x) ^ 2 =
      (realTorusFactor k b x.1) ^ 2 * (q x.2) ^ 2 := mul_pow _ _ _
  simp only [he, outerTransverseMeasure]
  exact integral_prod_mul (fun θ => (realTorusFactor k b θ) ^ 2) (fun y => (q y) ^ 2)

private theorem sum_sq_angularDerivative_cyclic (P : Space → ℝ) (x : Space) :
    (1 / 2 : ℝ) * (∑ ij : Fin 3 × Fin 3, (angularDerivative ij.1 ij.2 P x) ^ 2) =
      ∑ i : Fin 3, (angularDerivative i (i + 1) P x) ^ 2 := by
  have hd (i : Fin 3) : angularDerivative i i P x = 0 := by
    simp only [angularDerivative, sub_self, map_zero]
  have hs (i j : Fin 3) : angularDerivative j i P x = -(angularDerivative i j P x) := by
    simp only [angularDerivative, ← map_neg, neg_sub]
  have h₀ : (0 : Fin 3) + 1 = 1 := rfl
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, h₀, h₁, h₂, hd, hs 0 1, hs 1 2, hs 2 0]
  ring

/-- The three scaled rotations on a solid-harmonic torus mode contribute
the spherical eigenvalue divided by the square of the radius to its energy. -/
theorem IsSolidHarmonic.torusSphere_rotation_energy {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (k : ℤ × ℤ) (b : Bool) (J : ℝ)
    (v : Fin 3 → ScalarSection)
    (hv : ∀ i : Fin 3, HasDerivAt
      (fun s => torusSpherePullback 0 (rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * s))
        (ContinuousMap.toLp 2 outerTransverseMeasure ℝ
          (torusSphereMode k b (solidHarmonicRestriction hP)))) (v i) 0) :
    ∑ i, ‖v i‖ ^ 2 = (J⁻¹ ^ 2 * ((l : ℝ) * (l + 1))) *
      ‖ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b
        (solidHarmonicRestriction hP))‖ ^ 2 := by
  let q (i : Fin 3) : C(UnitSphere, ℝ) :=
    ⟨fun y => angularDerivative i (i + 1) P y,
      (contDiff_angular_derivative hP.contDiff i (i + 1)).continuous.comp continuous_subtypeVal⟩
  let a := ∫ θ, (realTorusFactor k b θ) ^ 2 ∂outerTorusMeasure
  have hv' (i : Fin 3) : v i =
      J⁻¹ • ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b (q i)) :=
    (hv i).unique (hasDerivAt_torusSphereMode_rotation k b J i (i + 1)
      (ne_fin_three_succ i) hP.contDiff)
  have hi (i : Fin 3) : Integrable
      (fun y : UnitSphere => (angularDerivative i (i + 1) P y) ^ 2) sphereProb :=
    ((q i).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∑ i : Fin 3, ∫ y : UnitSphere, (angularDerivative i (i + 1) P y) ^ 2 ∂sphereProb) =
      (l : ℝ) * (l + 1) * ∫ y : UnitSphere, (P y) ^ 2 ∂sphereProb := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [← sum_sq_angularDerivative_cyclic P]
    rw [integral_const_mul]
    exact hP.rotation_dirichlet
  calc
    ∑ i, ‖v i‖ ^ 2 = ∑ i : Fin 3, J⁻¹ ^ 2 * (a *
        ∫ y : UnitSphere, (angularDerivative i (i + 1) P y) ^ 2 ∂sphereProb) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_torusSphereMode_toLp]
      rfl
    _ = (J⁻¹ ^ 2 * ((l : ℝ) * (l + 1))) *
        ‖ContinuousMap.toLp 2 outerTransverseMeasure ℝ (torusSphereMode k b
          (solidHarmonicRestriction hP))‖ ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, he, norm_sq_torusSphereMode_toLp]
      change _ = (J⁻¹ ^ 2 * ((l : ℝ) * (l + 1))) * (a * ∫ y : UnitSphere, (P y) ^ 2 ∂sphereProb)
      ring

private noncomputable def torusSphereTrialGenerator (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) : torusSphereTrialL2 N →ₗ[ℝ] torusSphereTrialL2 N := by
  let V := torusSphereTrialL2 N
  let f (u : V) : V :=
    ⟨(exists_torusSphereTrialL2_tangentialDeriv u.property J i).choose,
      (exists_torusSphereTrialL2_tangentialDeriv u.property J i).choose_spec.1⟩
  have hf (u : V) := (exists_torusSphereTrialL2_tangentialDeriv u.property J i).choose_spec.2
  exact
    { toFun := f
      map_add' := fun u v => by
        apply Subtype.ext
        apply (hf (u + v)).unique
        simpa only [Submodule.coe_add, map_add] using (hf u).fun_add (hf v)
      map_smul' := fun c u => by
        apply Subtype.ext
        apply (hf (c • u)).unique
        simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
          (hf u).fun_const_smul c }

private theorem hasDerivAt_torusSphereTrialGenerator (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) (u : torusSphereTrialL2 N) :
    HasDerivAt (fun s => torusSpherePullback (shiftedAcousticTangentialPhase i s)
      (shiftedAcousticTangentialRotation J i s) (u : ScalarSection))
      (torusSphereTrialGenerator N J i u : ScalarSection) 0 := by
  unfold torusSphereTrialGenerator
  exact (exists_torusSphereTrialL2_tangentialDeriv u.property J i).choose_spec.2

private theorem torusSphereTrialGenerator_skew (N : ℕ) (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) (u v : torusSphereTrialL2 N) :
    inner ℝ (torusSphereTrialGenerator N J i u) v =
      -inner ℝ u (torusSphereTrialGenerator N J i v) := by
  apply inner_torusSpherePullback_deriv_eq_neg _ _ _ _
    (hasDerivAt_torusSphereTrialGenerator N J i u) (hasDerivAt_torusSphereTrialGenerator N J i v)
  · cases i with
    | inl i => simp [shiftedAcousticTangentialPhase, outerPhaseShift]
    | inr i => rfl
  · cases i with
    | inl i => rfl
    | inr i =>
      apply LinearIsometryEquiv.ext
      intro x
      change rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * 0) x = x
      rw [mul_zero, rot_plane_zero_apply]

private noncomputable def torusSphereTrialDirichlet (N : ℕ) (J : ℝ) :
    torusSphereTrialL2 N →ₗ[ℝ] torusSphereTrialL2 N :=
  -∑ i : ShiftedAcousticTangentialLetter,
    (if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2) •
      (torusSphereTrialGenerator N J i).comp (torusSphereTrialGenerator N J i)

private theorem inner_torusSphereTrialDirichlet (N : ℕ) (J : ℝ)
    (u v : torusSphereTrialL2 N) :
    inner ℝ u (torusSphereTrialDirichlet N J v) =
      ∑ i : ShiftedAcousticTangentialLetter,
        (if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2) *
          inner ℝ (torusSphereTrialGenerator N J i u) (torusSphereTrialGenerator N J i v) := by
  unfold torusSphereTrialDirichlet
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    inner_neg_right, inner_sum, real_inner_smul_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_neg, ← torusSphereTrialGenerator_skew N J i]

private theorem torusSphereTrialDirichlet_symmetric (N : ℕ) (J : ℝ) :
    (torusSphereTrialDirichlet N J).IsSymmetric := by
  intro u v
  rw [real_inner_comm v (torusSphereTrialDirichlet N J u), inner_torusSphereTrialDirichlet,
    inner_torusSphereTrialDirichlet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (torusSphereTrialGenerator N J i u) (torusSphereTrialGenerator N J i v)]

private noncomputable def modeL2 (k : ℤ × ℤ) (b : Bool) : C(UnitSphere, ℝ) →ₗ[ℝ] ScalarSection :=
  (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).toLinearMap.comp (torusSphereMode k b)

private theorem torusSphereTrialGenerator_angle_sq (N : ℕ) (J : ℝ) (a : Fin 2)
    (k : ℤ × ℤ) (b : Bool) (q : C(UnitSphere, ℝ)) (u : torusSphereTrialL2 N)
    (hu : (u : ScalarSection) = modeL2 k b q) :
    (torusSphereTrialGenerator N J (.inl a) (torusSphereTrialGenerator N J (.inl a) u) :
      ScalarSection) = -((2 * Real.pi * (if a = 0 then (k.1 : ℝ) else k.2)) ^ 2) •
        modeL2 k b q := by
  let Ω : ℝ × ℝ := if a = 0 then (1, 0) else (0, 1)
  let ω := 2 * Real.pi * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2)
  let c : ℝ := (if b then 1 else -1) * ω
  let c' : ℝ := (if !b then 1 else -1) * ω
  let d := torusSphereTrialGenerator N J (.inl a)
  have h₁ := hasDerivAt_torusSphereTrialGenerator N J (.inl a) u
  rw [hu] at h₁
  have hd : (d u : ScalarSection) = c • modeL2 k (!b) q :=
    h₁.unique (hasDerivAt_torusSphereMode_angle k b Ω q)
  have h₂ := hasDerivAt_torusSphereTrialGenerator N J (.inl a) (d u)
  change HasDerivAt (fun s => torusSpherePullback (outerPhaseShift Ω s)
    (LinearIsometryEquiv.refl ℝ Space) (d u : ScalarSection)) _ 0 at h₂
  rw [hd] at h₂
  have h₃ : HasDerivAt (fun s => torusSpherePullback (outerPhaseShift Ω s)
      (LinearIsometryEquiv.refl ℝ Space) (c • modeL2 k (!b) q)) ((c * c') • modeL2 k b q) 0 := by
    simpa only [modeL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_smul, smul_smul,
      Bool.not_not, c', ω] using (hasDerivAt_torusSphereMode_angle k (!b) Ω q).fun_const_smul c
  have hc : c * c' = -(ω ^ 2) := by cases b <;> simp [c, c', pow_two]
  rw [hc] at h₃
  have he : ω = 2 * Real.pi * (if a = 0 then (k.1 : ℝ) else k.2) := by
    by_cases h : a = 0 <;> simp [ω, Ω, h]
  rw [he] at h₃
  exact h₂.unique h₃

private theorem torusSphereTrialGenerator_rotation_sq (N : ℕ) (J : ℝ) (a : Fin 3)
    (k : ℤ × ℤ) (b : Bool) {P : Space → ℝ} (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (u : torusSphereTrialL2 N)
    (hu : (u : ScalarSection) = modeL2 k b
      ⟨fun y => P y, hP.continuous.comp continuous_subtypeVal⟩) :
    (torusSphereTrialGenerator N J (.inr a) (torusSphereTrialGenerator N J (.inr a) u) :
      ScalarSection) =
      J⁻¹ ^ 2 • modeL2 k b
        ⟨fun y => angularDerivative a (a + 1) (angularDerivative a (a + 1) P) y,
          (contDiff_angular_derivative (contDiff_angular_derivative hP a (a + 1))
            a (a + 1)).continuous.comp continuous_subtypeVal⟩ := by
  let D := angularDerivative a (a + 1)
  let hd := contDiff_angular_derivative hP a (a + 1)
  let q' : C(UnitSphere, ℝ) := ⟨fun y => D P y, hd.continuous.comp continuous_subtypeVal⟩
  let d := torusSphereTrialGenerator N J (.inr a)
  have h₁ := hasDerivAt_torusSphereTrialGenerator N J (.inr a) u
  rw [hu] at h₁
  have hdu : (d u : ScalarSection) = J⁻¹ • modeL2 k b q' :=
    h₁.unique (hasDerivAt_torusSphereMode_rotation k b J a (a + 1) (ne_fin_three_succ a) hP)
  have h₂ := hasDerivAt_torusSphereTrialGenerator N J (.inr a) (d u)
  change HasDerivAt (fun s => torusSpherePullback 0
    (rotPlane a (a + 1) (ne_fin_three_succ a) (J⁻¹ * s)) (d u : ScalarSection)) _ 0 at h₂
  rw [hdu] at h₂
  apply h₂.unique
  simpa only [D, q', modeL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_smul,
      smul_smul, pow_two] using
    (hasDerivAt_torusSphereMode_rotation k b J a (a + 1) (ne_fin_three_succ a) hd).fun_const_smul J⁻¹

private theorem IsSolidHarmonic.sum_cyclic_angularDerivative_sq {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (y : UnitSphere) :
    (∑ i : Fin 3, angularDerivative i (i + 1) (angularDerivative i (i + 1) P) y) =
      -(l : ℝ) * (l + 1) * P y := by
  let a (i j : Fin 3) := angularDerivative i j (angularDerivative i j P) (y : Space)
  have hd (i : Fin 3) : a i i = 0 := by
    simp only [a, angularDerivative, sub_self, map_zero]
  have hs (i j : Fin 3) (f : Space → ℝ) : angularDerivative j i f =
      -angularDerivative i j f := by
    funext x
    simp only [angularDerivative, Pi.neg_apply, ← map_neg, neg_sub]
  have hsym (i j : Fin 3) : a j i = a i j := by
    change angularDerivative j i (angularDerivative j i P) (y : Space) = _
    rw [hs i j P, hs i j (-angularDerivative i j P)]
    simp only [a, angularDerivative, Pi.neg_apply, fderiv_neg]
    exact neg_neg _
  have he := two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hP.contDiff
    (mem_sphere_zero_iff_norm.mp y.property)
  change 2 * sphericalLaplaceAt P (y : Space) = ∑ i : Fin 3, ∑ j : Fin 3, a i j at he
  rw [← sphereLaplacian_restrict hP.contDiff, hP.sphereLaplacian_eq] at he
  change (∑ i : Fin 3, a i (i + 1)) = _
  have h₀ : (0 : Fin 3) + 1 = 1 := rfl
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  simp only [Fin.sum_univ_three, hd, hsym 0 1, hsym 1 2, hsym 2 0] at he
  simp only [Fin.sum_univ_three, h₀, h₁, h₂]
  linarith only [he]

private noncomputable def modeEigenvalue (k : ℤ × ℤ) (l : ℕ) : ℝ :=
  (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 + (l : ℝ) * (l + 1)

private theorem torusSphereTrialDirichlet_mode (N : ℕ) {J : ℝ} (hJ : J ≠ 0)
    (k : ℤ × ℤ) (b : Bool) {l : ℕ} {P : Space → ℝ} (hP : IsSolidHarmonic l P)
    (u : torusSphereTrialL2 N) (hu : (u : ScalarSection) = modeL2 k b (solidHarmonicRestriction hP)) :
    torusSphereTrialDirichlet N J u = modeEigenvalue k l • u := by
  let q := solidHarmonicRestriction hP
  let q'' (i : Fin 3) : C(UnitSphere, ℝ) :=
    ⟨fun y => angularDerivative i (i + 1) (angularDerivative i (i + 1) P) y,
      (contDiff_angular_derivative (contDiff_angular_derivative hP.contDiff i (i + 1))
        i (i + 1)).continuous.comp continuous_subtypeVal⟩
  let d := torusSphereTrialGenerator N J
  let wt (i : ShiftedAcousticTangentialLetter) : ℝ :=
    if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2
  have ha (i : Fin 2) : wt (.inl i) • (d (.inl i) (d (.inl i) u) : ScalarSection) =
      -((if i = 0 then (k.1 : ℝ) else k.2) ^ 2) • (u : ScalarSection) := by
    rw [torusSphereTrialGenerator_angle_sq N J i k b q u hu, ← hu, smul_smul]
    change ((2 * Real.pi)⁻¹ ^ 2 * -((2 * Real.pi *
      (if i = 0 then (k.1 : ℝ) else k.2)) ^ 2)) • (u : ScalarSection) = _
    congr 1
    field_simp [Real.pi_ne_zero]
  have hr (i : Fin 3) : wt (.inr i) • (d (.inr i) (d (.inr i) u) : ScalarSection) =
      modeL2 k b (q'' i) := by
    rw [torusSphereTrialGenerator_rotation_sq N J i k b hP.contDiff u hu, smul_smul]
    change (J ^ 2 * J⁻¹ ^ 2) • modeL2 k b (q'' i) = _
    rw [← mul_pow, mul_inv_cancel₀ hJ, one_pow, one_smul]
  have hq : (∑ i, q'' i) = (-(l : ℝ) * (l + 1)) • q := by
    ext y
    simpa only [sum_apply, smul_apply, smul_eq_mul, q'', q, ContinuousMap.coe_mk,
      solidHarmonicRestriction] using
      hP.sum_cyclic_angularDerivative_sq y
  apply Subtype.ext
  change -(∑ i, wt i • d i (d i u) : torusSphereTrialL2 N).val =
    modeEigenvalue k l • (u : ScalarSection)
  change (torusSphereTrialL2 N).subtype (-(∑ i, wt i • d i (d i u))) = _
  rw [map_neg, Fintype.sum_sum_type, map_add, map_sum, map_sum]
  simp only [map_smul, Submodule.subtype_apply, ha, hr]
  rw [← map_sum, hq, map_smul, ← hu]
  simp [Fin.sum_univ_two, ← add_smul, ← neg_smul]
  congr 1
  unfold modeEigenvalue
  ring

private theorem mode_retained_of_eigenvalue_lt (N : ℕ) (k : ℤ × ℤ) (l : ℕ)
    (h : modeEigenvalue k l < (N + 1 : ℝ) ^ 2) :
    k.1 ∈ Icc (-(N : ℤ)) N ∧ k.2 ∈ Icc (-(N : ℤ)) N ∧ l ≤ N := by
  have hn : 0 ≤ (N + 1 : ℝ) := by positivity
  have hl : (l : ℝ) ^ 2 ≤ (l : ℝ) * (l + 1) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) l]
  have aux (j : ℤ) (hj : (j : ℝ) ^ 2 < (N + 1 : ℝ) ^ 2) :
      j ∈ Icc (-(N : ℤ)) N := by
    have hja : |(j : ℝ)| < (N + 1 : ℝ) :=
      (sq_lt_sq₀ (abs_nonneg _) hn).mp (by rwa [sq_abs])
    have hnat : j.natAbs < N + 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hja
      exact_mod_cast hja
    exact abs_le.mp (by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.le_of_lt_succ hnat))
  unfold modeEigenvalue at h
  refine ⟨aux k.1 ?_, aux k.2 ?_, ?_⟩
  · nlinarith only [h, sq_nonneg (k.2 : ℝ), hl, sq_nonneg (l : ℝ)]
  · nlinarith only [h, sq_nonneg (k.1 : ℝ), hl, sq_nonneg (l : ℝ)]
  · have hh : (l : ℝ) < (N + 1 : ℝ) :=
      (sq_lt_sq₀ (Nat.cast_nonneg _) hn).mp
        (by nlinarith only [h, sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ), hl])
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)

private theorem torusSphereTrialDirichlet_low_eigenvector {N M : ℕ}
    {J : ℝ} (hJ : J ≠ 0) {μ : ℝ} (hμ : μ < (N + 1 : ℝ) ^ 2)
    (u : torusSphereTrialL2 M) (hu : torusSphereTrialDirichlet M J u = μ • u) :
    (u : ScalarSection) ∈ torusSphereTrialL2 N := by
  let A := torusSphereTrialDirichlet M J
  let E := Module.End.eigenspace A μ
  let V := torusSphereTrialL2 M
  let W := torusSphereTrialL2 N
  let Q := (V.subtypeL.comp E.starProjection).toLinearMap
  have hsub : V ≤ (W.comap Q).map V.subtype := by
    unfold V torusSphereTrialL2
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, b, l, P, hP, hk₁, hk₂, hl, rfl⟩
    let f := modeL2 k b (solidHarmonicRestriction hP)
    have hf : f ∈ V :=
      ⟨_, Submodule.subset_span ⟨k, b, l, P, hP, hk₁, hk₂, hl, rfl⟩, rfl⟩
    let z : V := ⟨f, hf⟩
    have hz : A z = modeEigenvalue k l • z := torusSphereTrialDirichlet_mode
      M hJ k b hP z rfl
    change f ∈ (W.comap Q).map V.subtype
    refine ⟨z, ?_, rfl⟩
    change (E.starProjection z : V).val ∈ W
    by_cases he : modeEigenvalue k l = μ
    · have hEz : z ∈ E := Module.End.mem_eigenspace_iff.mpr (he ▸ hz)
      rw [Submodule.starProjection_eq_self_iff.mpr hEz]
      obtain ⟨hn₁, hn₂, hn⟩ := mode_retained_of_eigenvalue_lt N k l (he.symm ▸ hμ)
      exact ⟨_, Submodule.subset_span ⟨k, b, l, P, hP, hn₁, hn₂, hn, rfl⟩, rfl⟩
    · have hzero : E.starProjection z = 0 := by
        apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (E.zero_mem)
        intro x hx
        rw [sub_zero]
        exact (torusSphereTrialDirichlet_symmetric M J).orthogonalFamily_eigenspaces he
          ⟨z, Module.End.mem_eigenspace_iff.mpr hz⟩ ⟨x, hx⟩
      rw [hzero]
      exact W.zero_mem
  obtain ⟨z, hz, he⟩ := hsub u.property
  have hz' : z = u := Subtype.ext he
  subst z
  change (E.starProjection u : V).val ∈ W at hz
  rw [Submodule.starProjection_eq_self_iff.mpr (Module.End.mem_eigenspace_iff.mpr hu)] at hz
  exact hz

private theorem norm_sub_torusSphereProjection_sq_mul_le_finite {N M : ℕ}
    {J : ℝ} (hJ : J ≠ 0) (u : torusSphereTrialL2 M) :
    (N + 1 : ℝ) ^ 2 * ‖(u : ScalarSection) - torusSphereProjection N u‖ ^ 2 ≤
      inner ℝ u (torusSphereTrialDirichlet M J u) := by
  classical
  let V := torusSphereTrialL2 M
  let n := Module.finrank ℝ V
  let hs := torusSphereTrialDirichlet_symmetric M J
  let b := hs.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
  let μ := hs.eigenvalues (rfl : Module.finrank ℝ V = n)
  let L := (N + 1 : ℝ) ^ 2
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => if μ i < L then b.repr u i else 0
  let v := b.repr.symm z
  have hv' (i : Fin n) : torusSphereTrialDirichlet M J (b i) = μ i • b i :=
    hs.apply_eigenvectorBasis _ i
  have hv : (v : ScalarSection) ∈ torusSphereTrialL2 N := by
    rw [show v = ∑ i, z i • b i from (b.sum_repr_symm z).symm]
    rw [show ((∑ i, z i • b i : V) : ScalarSection) =
        ∑ i, z i • (b i : ScalarSection) from map_sum V.subtype _ _]
    apply Submodule.sum_mem
    intro i _
    change (if μ i < L then b.repr u i else 0) • (b i : ScalarSection) ∈ torusSphereTrialL2 N
    split_ifs with h
    · exact Submodule.smul_mem _ _ (torusSphereTrialDirichlet_low_eigenvector hJ h (b i) (hv' i))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  have hmin : ‖(u : ScalarSection) - torusSphereProjection N u‖ ≤ ‖u - v‖ := by
    change ‖(u : ScalarSection) - (torusSphereTrialL2 N).starProjection u‖ ≤
      ‖(u : ScalarSection) - (v : ScalarSection)‖
    rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hv
  have henergy : inner ℝ u (torusSphereTrialDirichlet M J u) =
      ∑ i : Fin n, μ i * (b.repr u i) ^ 2 := by
    rw [← b.repr.inner_map_map u (torusSphereTrialDirichlet M J u), PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show b.repr (torusSphereTrialDirichlet M J u) i = μ i * b.repr u i from
      hs.eigenvectorBasis_apply_self_apply _ u i, Real.inner_apply]
    ring
  have hnorm : ‖u - v‖ ^ 2 =
      ∑ i : Fin n, (b.repr u i - (if μ i < L then b.repr u i else 0)) ^ 2 := by
    rw [← b.repr.norm_map (u - v), PiLp.norm_sq_eq_of_L2, map_sub]
    simp only [v, LinearIsometryEquiv.apply_symm_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hμ (i : Fin n) : 0 ≤ μ i := by
    have hnon : 0 ≤ inner ℝ (b i) (torusSphereTrialDirichlet M J (b i)) := by
      rw [inner_torusSphereTrialDirichlet]
      exact Finset.sum_nonneg fun j _ => mul_nonneg
        (by split_ifs <;> exact sq_nonneg _)
        (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    have hinner := real_inner_smul_right (b i) (b i) (μ i)
    have hnorm' := real_inner_self_eq_norm_sq (b i)
    rwa [hv' i, hinner, hnorm', b.norm_eq_one, one_pow, mul_one] at hnon
  calc
    _ ≤ L * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hmin 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [hnorm, henergy, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · rw [sub_self, zero_pow (by decide), mul_zero]
        exact mul_nonneg (hμ i) (sq_nonneg _)
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)

/-- Applying a Galerkin word to the projected initial trace equals projecting
the strong word derivative of the original trace. -/
theorem graphTangentialWord_shiftedAcoustic_initialTrace {J : ℝ} (N : ℕ)
    {w : List ShiftedAcousticTangentialLetter} {u d : AcousticSection}
    (hd : HasShiftedAcousticTangentialWord J w u d) :
    (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto u) : AcousticSection) =
        (shiftedAcousticTrial N).starProjection d :=
  (hasShiftedAcousticTangentialWord_trial N J w
    ((shiftedAcousticTrial N).orthogonalProjectionOnto u)).unique (hd.starProjection N)

/-- The squared spectral tail is bounded by the normalized first-order
Dirichlet energy. The two angle terms carry ( (2\pi)^{-2} ) and the three
scaled rotation terms carry (J^2). -/
theorem norm_sub_torusSphereProjection_sq_mul_le {J : ℝ} (hJ : J ≠ 0)
    (N : ℕ) (u : ScalarSection) (v : ShiftedAcousticTangentialLetter → ScalarSection)
    (hv : ∀ i, HasDerivAt (fun s =>
      torusSpherePullback (shiftedAcousticTangentialPhase i s)
        (shiftedAcousticTangentialRotation J i s) u) (v i) 0) :
    (N + 1 : ℝ) ^ 2 * ‖u - torusSphereProjection N u‖ ^ 2 ≤
      ∑ i : ShiftedAcousticTangentialLetter,
        (if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2) * ‖v i‖ ^ 2 := by
  let f := ContinuousLinearMap.id ℝ ScalarSection - torusSphereProjection N
  have ht : Tendsto (fun M => (N + 1 : ℝ) ^ 2 *
      ‖torusSphereProjection M u - torusSphereProjection N (torusSphereProjection M u)‖ ^ 2)
      atTop (𝓝 ((N + 1 : ℝ) ^ 2 * ‖u - torusSphereProjection N u‖ ^ 2)) :=
    tendsto_const_nhds.mul (((f.continuous.tendsto u).comp (tendsto_torusSphereProjection u)).norm.pow 2)
  apply le_of_tendsto ht
  filter_upwards with M
  let z : torusSphereTrialL2 M := (torusSphereTrialL2 M).orthogonalProjectionOnto u
  have h := norm_sub_torusSphereProjection_sq_mul_le_finite (N := N) hJ z
  rw [inner_torusSphereTrialDirichlet] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have he : (torusSphereTrialGenerator M J i z : ScalarSection) =
      torusSphereProjection M (v i) :=
    (hasDerivAt_torusSphereTrialGenerator M J i z).unique
      (hasDerivAt_torusSpherePullback_projection M _ _ (hv i))
  rw [real_inner_self_eq_norm_sq]
  change (if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2) *
    ‖(torusSphereTrialGenerator M J i z : ScalarSection)‖ ^ 2 ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_torusSphereProjection_le M (v i)) 2)
    (by split_ifs <;> exact sq_nonneg _)

/-- The quantitative scalar cutoff estimate holds in the six-component
energy norm for any section in the common first-order domain. -/
theorem norm_sub_shiftedAcousticTrial_starProjection_sq_mul_le {J : ℝ} (hJ : J ≠ 0)
    (N : ℕ) (u : AcousticSection) (v : ShiftedAcousticTangentialLetter → AcousticSection)
    (hv : ∀ i, HasShiftedAcousticTangentialDeriv J i u (v i)) :
    (N + 1 : ℝ) ^ 2 * ‖u - (shiftedAcousticTrial N).starProjection u‖ ^ 2 ≤
      ∑ i : ShiftedAcousticTangentialLetter,
        (if i.isLeft then (2 * Real.pi)⁻¹ ^ 2 else J ^ 2) * ‖v i‖ ^ 2 := by
  have hc (j : Fin 6) := norm_sub_torusSphereProjection_sq_mul_le hJ N (u j)
    (fun i => v i j) (fun i => (PiLp.proj 2 (fun _ : Fin 6 => ScalarSection) j :
      AcousticSection →L[ℝ] ScalarSection).hasFDerivAt.comp_hasDerivAt 0 (hv i))
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, shiftedAcousticTrial_starProjection_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hc j

/-- The discarded six-component section is bounded by the first-order word
norm divided by one plus the cutoff. -/
theorem norm_sub_shiftedAcousticTrial_starProjection_le {J : ℝ} (hJ : J ≠ 0)
    (N : ℕ) (u : AcousticSection) (v : ShiftedAcousticTangentialLetter → AcousticSection)
    (hv : ∀ i, HasShiftedAcousticTangentialDeriv J i u (v i)) :
    ‖u - (shiftedAcousticTrial N).starProjection u‖ ≤
      max (2 * Real.pi)⁻¹ |J| / (N + 1 : ℝ) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  let C := max (2 * Real.pi)⁻¹ |J|
  have hC : 0 ≤ C := (abs_nonneg J).trans (le_max_right _ _)
  have hN : 0 < (N + 1 : ℝ) := by positivity
  have hsum : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (N + 1 : ℝ) ^ 2 * ‖u - (shiftedAcousticTrial N).starProjection u‖ ^ 2 ≤
      C ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    refine (norm_sub_shiftedAcousticTrial_starProjection_sq_mul_le hJ N u v hv).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs
    · exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
    · rw [← sq_abs J]
      exact pow_le_pow_left₀ (abs_nonneg J) (le_max_right _ _) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_comm ‖_‖]
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hsum]
  exact he

/-- The projected initial trace has the quantitative discarded-part estimate
at each finite tangential word. The right-hand side uses the five words
formed by adding one generator to that word. -/
theorem shiftedAcoustic_initialTrace_word_tail {J : ℝ} (hJ : J ≠ 0)
    (N : ℕ) {u d : AcousticSection} {w : List ShiftedAcousticTangentialLetter}
    (hd : HasShiftedAcousticTangentialWord J w u d)
    (v : ShiftedAcousticTangentialLetter → AcousticSection)
    (hv : ∀ i, HasShiftedAcousticTangentialDeriv J i d (v i)) :
    HasShiftedAcousticTangentialWord J w
        ((shiftedAcousticTrial N).orthogonalProjectionOnto u : AcousticSection)
        ((shiftedAcousticTrial N).starProjection d) ∧
      ‖d - (shiftedAcousticTrial N).starProjection d‖ ≤
        max (2 * Real.pi)⁻¹ |J| / (N + 1 : ℝ) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
  ⟨hd.starProjection N, norm_sub_shiftedAcousticTrial_starProjection_le hJ N d v hv⟩

/-- The discarded part of the projected initial trace satisfies the
(1/(N+1)) estimate in the energy of every finite collection of words. -/
theorem shiftedAcoustic_initialTrace_words_tail {J : ℝ} (hJ : J ≠ 0)
    (N : ℕ) {u : AcousticSection} (W : Finset (List ShiftedAcousticTangentialLetter))
    (d : List ShiftedAcousticTangentialLetter → AcousticSection)
    (v : List ShiftedAcousticTangentialLetter → ShiftedAcousticTangentialLetter → AcousticSection)
    (hd : ∀ w ∈ W, HasShiftedAcousticTangentialWord J w u (d w))
    (hv : ∀ w ∈ W, ∀ i, HasShiftedAcousticTangentialDeriv J i (d w) (v w i)) :
    (∀ w ∈ W, HasShiftedAcousticTangentialWord J w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto u : AcousticSection)
      ((shiftedAcousticTrial N).starProjection (d w))) ∧
    (∑ w ∈ W, ‖d w - (shiftedAcousticTrial N).starProjection (d w)‖ ^ 2) ≤
      (max (2 * Real.pi)⁻¹ |J| / (N + 1 : ℝ)) ^ 2 *
        ∑ w ∈ W, ∑ i, ‖v w i‖ ^ 2 := by
  refine ⟨fun w hw => (hd w hw).starProjection N, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  have hb := (shiftedAcoustic_initialTrace_word_tail hJ N (hd w hw) (v w) (hv w hw)).2
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hs

end NLW
