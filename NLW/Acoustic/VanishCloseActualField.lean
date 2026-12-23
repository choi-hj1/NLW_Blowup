module

public import NLW.Acoustic.VanishCloseUniformFaces
public import NLW.Acoustic.LogFaceRayCoordinates
import Mathlib.Topology.TietzeExtension

/-! # The actual ray field on the logarithmic faces

Steps 1 and 2 of the proof of Proposition 8.1, and Corollary 7.2.

For each fixed control, the joined-graph ray field `logFaceRayField k m Ω δ c`
is continuous at a ray state if the differentials of both the magnitude `k`
and the momentum `m` are continuous at the corresponding unit direction,
and `k` itself is continuous and nonzero there. These conditions can fail on
the ambient space `Fin 11 → ℝ`, for example at vanishing direction coordinates.
The transport structures ask for a globally continuous field. Its values on
the compact support determine the weak law and the ray class, so we use a
Tietze extension of the field from that support.

* `exists_continuous_affine_control_extension`: a field affine in the control
  and continuous on a closed set agrees there with a globally continuous one.
* `continuousAt_logFaceRayField`: continuity at fixed control when both
  differentials are continuous and the magnitude is continuous and nonzero
  at the corresponding unit direction.
* `exists_graphJoinPlateauFiniteTransport_of_actual_field`: a finite-magnitude
  transport for the actual joined-graph field from its weak law on the
  support, the class (i) path geometry and the fixed-sign condition.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

section Extension

variable {n : ℕ}

/-- A field affine in the control whose values at the controls `0` and `1` are
continuous on a closed set agrees on that set with a globally continuous field
affine in the control (Tietze extension). -/
theorem exists_continuous_affine_control_extension {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (h₀ : ContinuousOn (fun x ↦ A x 0) K) (h₁ : ContinuousOn (fun x ↦ A x 1) K)
    (hact : ∀ x ∈ K, (A x 0).2 = 0) :
    ∃ A' : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ),
      Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A' z.1 z.2) ∧ (∀ x ∈ K, A' x = A x) ∧
        ∀ x w, (A' x w).2 = (A' x 1).2 * w := by
  obtain ⟨f₀, hf₀⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨K.domRestrict (fun x ↦ (A x 0).1), (continuous_fst.comp_continuousOn h₀).domRestrict⟩
  let g₀ : C(Fin n → ℝ, (Fin n → ℝ) × ℝ) := ⟨fun x ↦ (f₀ x, 0), by fun_prop⟩
  obtain ⟨g₁, hg₁⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨K.domRestrict (fun x ↦ A x 1), h₁.domRestrict⟩
  refine ⟨fun x ↦ AffineMap.lineMap (g₀ x) (g₁ x), ?_, ?_, ?_⟩
  · have hfun : (fun z : (Fin n → ℝ) × ℝ ↦ AffineMap.lineMap (g₀ z.1) (g₁ z.1) z.2) =
        fun z ↦ (1 - z.2) • g₀ z.1 + z.2 • g₁ z.1 := by
      funext z
      rw [AffineMap.lineMap_apply_module]
    rw [hfun]
    fun_prop
  · intro x hx
    have e₀ : g₀ x = A x 0 :=
      Prod.ext (DFunLike.congr_fun hf₀ ⟨x, hx⟩) (hact x hx).symm
    have e₁ : g₁ x = A x 1 := DFunLike.congr_fun hg₁ ⟨x, hx⟩
    show AffineMap.lineMap (g₀ x) (g₁ x) = A x
    rw [e₀, e₁]
    refine AffineMap.ext fun t ↦ ?_
    have h := (A x).apply_lineMap (0 : ℝ) 1 t
    simp only [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero] at h
    exact h.symm
  · intro x w
    simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      g₀, ContinuousMap.coe_mk, mul_zero, zero_add, sub_self, one_mul]
    ring

end Extension

section Continuity

/-- The covector gradient is continuous where the differential is. -/
theorem continuousAt_torusRayFiberGrad {f : TorusRayPhase Space → ℝ}
    {u : TorusRayPhase Space} (hf : ContinuousAt (fderiv ℝ f) u) :
    ContinuousAt (torusRayFiberGrad f) u :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.continuousAt.comp
    (hf.clm_comp continuousAt_const)

/-- The position gradient is continuous where the differential is. -/
theorem continuousAt_torusRayBaseGrad {f : TorusRayPhase Space → ℝ}
    {u : TorusRayPhase Space} (hf : ContinuousAt (fderiv ℝ f) u) :
    ContinuousAt (torusRayBaseGrad f) u :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.continuousAt.comp
    (hf.clm_comp continuousAt_const)

/-- The angular velocity of the time phases is continuous. -/
theorem continuous_torusAngularVelocity (Ω : ℝ × ℝ) : Continuous (torusAngularVelocity Ω) := by
  unfold torusAngularVelocity
  fun_prop

/-- The controlled torus ray field is continuous where both differentials are. -/
theorem continuousAt_torusRayVelocity {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ v : ℝ)
    {u : TorusRayPhase Space} (hk : ContinuousAt (fderiv ℝ k) u)
    (hm : ContinuousAt (fderiv ℝ m) u) :
    ContinuousAt (fun q ↦ torusRayVelocity k m Ω δ q v) u := by
  have hfun : (fun q ↦ torusRayVelocity k m Ω δ q v) = fun q ↦
      (-v • torusAngularVelocity Ω q.1, torusRayFiberGrad k q - v • torusRayFiberGrad m q,
        -torusRayBaseGrad k q + v • torusRayBaseGrad m q + (δ * v) • q.2.2) := by
    funext q
    exact torusRayVelocity_apply k m Ω δ v q
  rw [hfun]
  have ha := (continuous_torusAngularVelocity Ω).continuousAt (x := u.1)
  have hfk : ContinuousAt (fun q ↦ torusRayFiberGrad k q) u := continuousAt_torusRayFiberGrad hk
  have hfm : ContinuousAt (fun q ↦ v • torusRayFiberGrad m q) u :=
    (continuous_const_smul v).continuousAt.comp (continuousAt_torusRayFiberGrad hm)
  have hbk : ContinuousAt (fun q ↦ -torusRayBaseGrad k q) u :=
    (continuousAt_torusRayBaseGrad hk).neg
  have hbm : ContinuousAt (fun q ↦ v • torusRayBaseGrad m q) u :=
    (continuous_const_smul v).continuousAt.comp (continuousAt_torusRayBaseGrad hm)
  have hz : ContinuousAt (fun q : TorusRayPhase Space ↦ (δ * v) • q.2.2) u :=
    ((continuous_const_smul (δ * v)).comp (continuous_snd.comp continuous_snd)).continuousAt
  have hav : ContinuousAt (fun q : TorusRayPhase Space ↦ -v • torusAngularVelocity Ω q.1) u :=
    (continuous_const_smul (-v)).continuousAt.comp (ha.comp continuousAt_fst)
  exact hav.prodMk ((hfk.sub hfm).prodMk ((hbk.add hbm).add hz))

/-- The logarithmic rate is continuous where both differentials are continuous
and the magnitude is continuous and nonzero. -/
theorem continuousAt_torusRayError {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ)
    {u : TorusRayPhase Space} (hk : ContinuousAt (fderiv ℝ k) u)
    (hm : ContinuousAt (fderiv ℝ m) u) (hkc : ContinuousAt k u) (hk₀ : k u ≠ 0) :
    ContinuousAt (torusRayError k m Ω) u := by
  have hbr : ContinuousAt (torusRayBracket k m) u :=
    ((continuousAt_torusRayBaseGrad hm).inner (continuousAt_torusRayFiberGrad hk)).sub
      ((continuousAt_torusRayFiberGrad hm).inner (continuousAt_torusRayBaseGrad hk))
  have htd : ContinuousAt (torusRayTimeDeriv k Ω) u := by
    have hv : ContinuousAt (fun q : TorusRayPhase Space ↦
        ((torusAngularVelocity Ω q.1, 0, 0) : TorusRayPhase Space)) u :=
      (((continuous_torusAngularVelocity Ω).comp continuous_fst).prodMk
        continuous_const).continuousAt
    exact hk.clm_apply hv
  exact (hbr.sub htd).div hkc hk₀

/-- For a fixed control, the ray field of `LogFaceRayCoordinates` is continuous
at a ray state if the magnitude and momentum both have continuous differentials
at the corresponding unit direction and the magnitude is continuous and
nonzero there. -/
theorem continuousAt_logFaceRayField {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ)
    (δ c v : ℝ) {r₀ : Ray}
    (hk : ContinuousAt (fderiv ℝ k) (resolvedRayUnit (logFaceRayToResolved r₀)))
    (hm : ContinuousAt (fderiv ℝ m) (resolvedRayUnit (logFaceRayToResolved r₀)))
    (hkc : ContinuousAt k (resolvedRayUnit (logFaceRayToResolved r₀)))
    (hk₀ : k (resolvedRayUnit (logFaceRayToResolved r₀)) ≠ 0) :
    ContinuousAt (fun r ↦ logFaceRayField k m Ω δ c r v) r₀ := by
  let U : Ray → TorusRayPhase Space := fun r ↦ resolvedRayUnit (logFaceRayToResolved r)
  have hU : Continuous U := resolvedRayUnit.continuous.comp logFaceRayToResolved.continuous
  have hT : ContinuousAt (fun r ↦ torusRayVelocity k m Ω δ (U r) v) r₀ :=
    (continuousAt_torusRayVelocity Ω δ v hk hm).comp (f := U) hU.continuousAt
  have he : ContinuousAt (fun r ↦ torusRayError k m Ω (U r)) r₀ :=
    (continuousAt_torusRayError Ω hk hm hkc hk₀).comp (f := U) hU.continuousAt
  have hfun : (fun r ↦ logFaceRayField k m Ω δ c r v) = fun r ↦
      (logFaceResolvedToRay ((torusRayVelocity k m Ω δ (U r) v).1,
        (torusRayVelocity k m Ω δ (U r) v).2.1,
        ((δ + torusRayError k m Ω (U r)) * v) * r 10,
        (torusRayVelocity k m Ω δ (U r) v).2.2 -
          ⟪(logFaceRayToResolved r).2.2.2, (torusRayVelocity k m Ω δ (U r) v).2.2⟫_ℝ •
            (logFaceRayToResolved r).2.2.2), (2 * c + torusRayError k m Ω (U r)) * v) := by
    funext r
    rw [logFaceRayField_apply]
    rfl
  rw [hfun]
  have hq : Continuous fun r : Ray ↦ (logFaceRayToResolved r).2.2.2 :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      logFaceRayToResolved.continuous)))
  have h10 : Continuous fun r : Ray ↦ r 10 := continuous_apply 10
  have hw1 : ContinuousAt (fun r ↦ (torusRayVelocity k m Ω δ (U r) v).1) r₀ :=
    continuous_fst.continuousAt.comp hT
  have hw2 : ContinuousAt (fun r ↦ (torusRayVelocity k m Ω δ (U r) v).2.1) r₀ :=
    (continuous_fst.comp continuous_snd).continuousAt.comp hT
  have hw3 : ContinuousAt (fun r ↦ (torusRayVelocity k m Ω δ (U r) v).2.2) r₀ :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hT
  have hmag : ContinuousAt (fun r ↦ ((δ + torusRayError k m Ω (U r)) * v) * r 10) r₀ :=
    ((continuousAt_const.add he).mul continuousAt_const).mul h10.continuousAt
  have hdir : ContinuousAt (fun r ↦ (torusRayVelocity k m Ω δ (U r) v).2.2 -
      ⟪(logFaceRayToResolved r).2.2.2, (torusRayVelocity k m Ω δ (U r) v).2.2⟫_ℝ •
        (logFaceRayToResolved r).2.2.2) r₀ :=
    hw3.sub (continuous_smul.continuousAt.comp
      ((hq.continuousAt.inner hw3).prodMk hq.continuousAt))
  exact (logFaceResolvedToRay.continuous.continuousAt.comp
    (hw1.prodMk (hw2.prodMk (hmag.prodMk hdir)))).prodMk
    ((continuousAt_const.add he).mul continuousAt_const)

end Continuity

section ActualField

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The actual ray field at control `0` has zero action rate. -/
theorem logFaceRayField_action_zero (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (r : Ray) : (logFaceRayField k m Ω δ c r 0).2 = 0 := by
  rw [logFaceRayField_action, mul_zero]

/-- The actual joined-graph ray field is continuous where the limiting metric is
positive on the direction, for `C²` limiting symbols. -/
theorem continuousAt_logFaceRayField_graphJoin (p₀ : P) (Ω : ℝ × ℝ) (δ c v : ℝ)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) {r : Ray}
    (hs : 0 < ⟪b (p₀, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ) :
    ContinuousAt (fun x ↦ logFaceRayField (graphJoinLimitMagnitude b p₀)
      (graphJoinLimitMomentum B p₀) Ω δ c x v) r := by
  have hb₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ b (p₀, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ B (p₀, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hk : ContDiffAt ℝ 2 (graphJoinLimitMagnitude b p₀)
      (resolvedRayUnit (logFaceRayToResolved r)) :=
    contDiffAt_graph_hamiltonianK hb₀.contDiffAt hs
  have hm : ContDiff ℝ 2 (graphJoinLimitMomentum B p₀) := contDiff_graph_hamiltonianM hB₀
  have hk' : ContinuousAt (fderiv ℝ (graphJoinLimitMagnitude b p₀))
      (resolvedRayUnit (logFaceRayToResolved r)) :=
    (hk.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hm' : ContinuousAt (fderiv ℝ (graphJoinLimitMomentum B p₀))
      (resolvedRayUnit (logFaceRayToResolved r)) :=
    ((hm.fderiv_right (m := 1) (by norm_num)).continuous).continuousAt
  exact continuousAt_logFaceRayField Ω δ c v hk' hm' hk.continuousAt
    (graph_hamiltonianK_pos hs).ne'

/-- Steps 1 and 2 of the proof of Proposition 8.1, with class (i) growth from Corollary 7.2: a
finite-magnitude transport for the actual joined-graph ray field. The weak law uses the actual field
on the compact support. The class (i) input is the pathwise geometry of the torus ray field for the
rescaled magnitude `k / κ`. -/
theorem exists_graphJoinPlateauFiniteTransport_of_actual_field (p₀ : P) (Ω : ℝ × ℝ)
    {δ c : ℝ} (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) {μ : Measure Ray}
    {K : Set Ray} (hK : IsCompact K) {κ Cp M : ℝ} (hκ : 0 < κ)
    (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {u : Ray → ℝ} (hu : AEMeasurable u μ) (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ 1) :
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let A := logFaceRayField k mom Ω δ c
    (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0) →
    ∀ {S : Set (TorusRayPhase Space)}, MapsTo (logFaceRayToTorus k) K S →
    torusBandPathGeometry S (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M →
    (∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (logFaceRayToTorus k ∘ x)) w M) →
    Nonempty (GraphJoinPlateauFiniteTransport μ δ c) := by
  intro k mom A hweak S hS geo hsign
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ A x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin p₀ Ω δ c v hb hB (hpos x hx)).continuousWithinAt
  obtain ⟨A', hA', hAK, hact'⟩ := exists_continuous_affine_control_extension hK.isClosed
    (hcont 0) (hcont 1) (fun x _ ↦ logFaceRayField_action_zero k mom Ω δ c x)
  have hlo (x : Ray) (hx : x ∈ K) : κ ≤ x 10 := by
    simpa only [one_mul] using (le_div_iff₀ hκ).mp (hmag x hx).1
  have hl (x : Ray) (hx : x ∈ K) : 0 < x 10 := hκ.trans_le (hlo x hx)
  let e : Ray → ℝ := fun x ↦ (A' x 1).2 - 2 * c
  have he (x : Ray) (hx : x ∈ K) :
      e x = resolvedRayError k mom Ω (logFaceRayToResolved x) := by
    change (A' x 1).2 - 2 * c = _
    rw [hAK x hx, logFaceRayField_action, mul_one, add_sub_cancel_left]
  have hpath (x : ℝ → Ray) (w : ℝ → ℝ) (hx : MapsTo x univ K)
      (hd : ∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A' (x t) (w t)).1 t) :
      ∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t :=
    hd.mono fun t ht ↦ by rw [← hAK _ (hx (mem_univ t))]; exact ht
  refine exists_graphJoinPlateauFiniteTransport_of_path_geometry hK hκ hlo hA'
    (e := e) ?_ ?_ le_rfl hu hsupp ?_ (k := fun q ↦ k q / κ) (Cp := Cp)
    (fun x hx ↦ (contDiffAt_logFaceRayToTorus_graphJoin p₀ hb (hpos x hx)).of_le
      (by norm_num)) hS ?_ ?_ geo
    (fun L x w hlip hx hw hd ↦ hsign L x w hlip hx hw (hpath x w hx hd))
  · intro x hx w
    rw [hAK x hx, logFaceRayField_magnitude, he x hx]
  · intro x w
    change (A' x w).2 = (2 * c + ((A' x 1).2 - 2 * c)) * w
    rw [hact' x w]
    ring
  · intro f hf
    rw [← hweak f hf]
    refine integral_congr_ae (hsupp.mono fun x hx ↦ ?_)
    simp only [hAK x hx.1]
  · intro x hx
    have hm : k (logFaceRayToTorus k x) = x 10 :=
      logFaceRayToTorus_magnitude (graph_hamiltonianK_pos_homogeneous _)
        (graph_hamiltonianK_pos (hpos x hx)) (hl x hx)
    change k (logFaceRayToTorus k x) / κ ∈ Icc 1 Cp
    rw [hm]
    exact hmag x hx
  · intro x hx w _
    unfold finiteMagnitudeVelocityDefect
    rw [hAK x hx, fderiv_logFaceRayToTorus_graphJoin p₀ Ω δ c w (hb.of_le (by norm_num))
      (hB.of_le (by norm_num)) (hpos x hx) (hl x hx), sub_self]

/-- Steps 1 and 2 of the proof of Proposition 8.1: the weak law of the actual joined-graph ray field
on one rescaled slice of the logarithmic face, supported on a compact set where the limiting metric
is positive, together with the class (i) path geometry of Corollary 7.2. The band convention is `κ =
1`. The same slice structure applies with any positive `κ`. -/
structure GraphJoinPlateauActualSliceLaw (μ : Measure Ray) (δ c : ℝ) where
  b : ℝ × (TorusPhase × Space) → Space →L[ℝ] Space
  B : ℝ × (TorusPhase × Space) → Space
  p₀ : ℝ
  Ω : ℝ × ℝ
  smooth_metric : ContDiff ℝ 2 b
  smooth_drift : ContDiff ℝ 2 B
  K : Set Ray
  compact : IsCompact K
  κ : ℝ
  Cp : ℝ
  M : ℝ
  scale_pos : 0 < κ
  magnitude : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp
  metric_pos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
    (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ
  u : Ray → ℝ
  measurable_control : AEMeasurable u μ
  support_control : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ 1
  stationary : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    ∫ x, fderiv ℝ f x (logFaceRayField (graphJoinLimitMagnitude b p₀)
        (graphJoinLimitMomentum B p₀) Ω δ c x (u x)).1 +
      (logFaceRayField (graphJoinLimitMagnitude b p₀)
        (graphJoinLimitMomentum B p₀) Ω δ c x (u x)).2 * f x ∂μ = 0
  S : Set (TorusRayPhase Space)
  maps_torus : MapsTo (logFaceRayToTorus (graphJoinLimitMagnitude b p₀)) K S
  geometry : torusBandPathGeometry S (fun q ↦ graphJoinLimitMagnitude b p₀ q / κ)
    (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ) M
  fixed_sign : ∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
    LipschitzWith L x → MapsTo x univ K → Measurable w →
    (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (logFaceRayField (graphJoinLimitMagnitude b p₀)
      (graphJoinLimitMomentum B p₀) Ω δ c (x t) (w t)).1 t) →
    rayFixedSignAbove ((fun q ↦ graphJoinLimitMagnitude b p₀ q / κ) ∘
      (logFaceRayToTorus (graphJoinLimitMagnitude b p₀) ∘ x)) w M

/-- The weak law of the actual field on a slice gives a finite-magnitude transport. -/
theorem GraphJoinPlateauActualSliceLaw.nonempty_finiteTransport {μ : Measure Ray} {δ c : ℝ}
    (L : GraphJoinPlateauActualSliceLaw μ δ c) :
    Nonempty (GraphJoinPlateauFiniteTransport μ δ c) :=
  exists_graphJoinPlateauFiniteTransport_of_actual_field L.p₀ L.Ω L.smooth_metric
    L.smooth_drift L.compact L.scale_pos L.magnitude L.metric_pos L.measurable_control
    L.support_control L.stationary L.maps_torus L.geometry L.fixed_sign

end ActualField

local notation "Carrier" o => weylPolynomialTestSet (o + 1) (Metric.closedBall (0 : Space) 1)

section ActualFaces

/-- Steps 1 and 2 of the proof of Proposition 8.1: weak laws of the actual joined-graph ray field on
the band section and on the finite slices of the logarithmic face, with complementary tube coverage.
-/
structure GraphJoinPlateauActualFaceData (outer δ c : ℝ) (p m : Measure (Carrier outer)) where
  φ : ℝ → ℝ≥0
  ψ : ℕ → ℝ → ℝ≥0
  measurable_band : Measurable φ
  measurable_finite : ∀ j, Measurable (ψ j)
  band_le_one : ∀ t, φ t ≤ 1
  finite_le_one : ∀ j t, ψ j t ≤ 1
  band : GraphJoinPlateauActualSliceLaw (vanishCloseBandMeasure outer (p + m) φ) δ c
  finite : ∀ j, GraphJoinPlateauActualSliceLaw (vanishCloseFiniteMeasure outer (p + m) (ψ j)) δ c
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- Actual face data give the uniform face transport. -/
theorem GraphJoinPlateauActualFaceData.nonempty_uniform {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} (I : GraphJoinPlateauActualFaceData outer δ c p m) :
    Nonempty (GraphJoinPlateauUniformFaceTransport outer δ c p m) := by
  obtain ⟨b⟩ := I.band.nonempty_finiteTransport
  let f j := Classical.choice (I.finite j).nonempty_finiteTransport
  exact ⟨{ φ := I.φ
           ψ := I.ψ
           measurable_band := I.measurable_band
           measurable_finite := I.measurable_finite
           band_le_one := I.band_le_one
           finite_le_one := I.finite_le_one
           band := b
           finite := f
           tubes := I.tubes }⟩

end ActualFaces

section Endpoint

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Proof of Proposition 8.1, for the sequences of Section 8.11: the limit-measure hypothesis of the
enlarged plateau endpoint, conditional on weak laws for supplied symbols, path geometry, fixed sign,
and tube coverage. The slice data `b`, `B`, `p₀` and `Ω` are supplied independently of any
identification with extraction limits. The band convention `κ = 1` is a special case of the positive
slice scales allowed by this theorem. -/
theorem graph_join_plateau_limit_measures_vanish_of_actual_face_data
    {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 < r)
    {R ε : ℝ} (hε : 0 < ε) {base : Slow → ℝ} {η : ℝ} (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (I : GraphJoinPlateauFaceLawVanishingInputs
      (fun o d c p m ↦ Nonempty (GraphJoinPlateauActualFaceData o d c p m))
      p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauLimitMeasuresVanish p rate eG eW L₁ L₂ δ hr R ε base η Bcomp :=
  graph_join_plateau_limit_measures_vanish_of_face_law hp ho hδ hr hε hη hκ hBcomp hell
    (fun _ _ _ _ _ ⟨D⟩ ↦ D.nonempty_uniform) I

end Endpoint

end NLW
