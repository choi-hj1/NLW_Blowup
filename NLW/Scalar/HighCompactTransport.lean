module

public import NLW.Scalar.ResolvedRay
public import NLW.Scalar.CompactMagnitude
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import NLW.Scalar.SignExclusion
import NLW.Scalar.ClosedControls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Complete transport at compactified high magnitudes -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace NLW

private theorem exists_positive_magnitude_cutoff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} (hK : IsCompact K) (r : X →L[ℝ] ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr : ∀ x ∈ K, r₀ ≤ r x) (f : X → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 0 < r x} ∧ tsupport g ⊆ tsupport f ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : X)
  let ψ : ContDiffBump (0 : X) := ⟨R, R + 1, hR, lt_add_of_pos_right _ zero_lt_one⟩
  let d : X → ℝ := fun x ↦ (r x - r₀ / 3) / (r₀ / 3)
  let χ : X → ℝ := Real.smoothTransition ∘ d
  have hd : ContDiff ℝ ∞ d := (r.contDiff.sub contDiff_const).div_const _
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hd
  have hχsupp : tsupport χ ⊆ {x | r₀ / 3 ≤ r x} := by
    apply closure_minimal _ (isClosed_le continuous_const r.continuous)
    intro x hx
    change r₀ / 3 ≤ r x
    by_contra! h
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by positivity)))
  refine ⟨(ψ : X → ℝ) * (χ * f), ψ.contDiff.mul (hχ.mul hf),
    ψ.hasCompactSupport.mul_right, ?_, tsupport_mul_subset_right.trans tsupport_mul_subset_right, ?_⟩
  · intro x hx
    exact (div_pos hr₀ (by norm_num)).trans_le
      (hχsupp (tsupport_mul_subset_left (tsupport_mul_subset_right hx)))
  · intro x hx
    have hd' : 1 < d x := (lt_div_iff₀ (by positivity)).mpr (by linarith [hr x hx])
    have hdN : ∀ᶠ y in 𝓝 x, 1 < d y :=
      hd.continuous.continuousAt.eventually (lt_mem_nhds hd')
    filter_upwards [ψ.eventuallyEq_one_of_mem_ball (hKR hx), hdN] with y hy hy'
    change ψ y * (Real.smoothTransition (d y) * f y) = f y
    change ψ y = 1 at hy
    rw [hy, Real.smoothTransition.one_of_one_le hy'.le, one_mul, one_mul]

section Trajectory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Complete transport for the two signed sheets. The summed pairing can be
tested away from the zero face and the individual pairings above the join. -/
theorem exists_high_compact_trajectory_of_signed_weak
    {K : Set X} {μ : Bool → Measure X} [∀ s, IsFiniteMeasure (μ s)]
    {r : X →L[ℝ] ℝ} {r₀ : ℝ} {A : X → ℝ →ᵃ[ℝ] (X × ℝ)}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hr₀ : 0 < r₀) (hr : ∀ x ∈ K, r₀ ≤ r x)
    (hA : Continuous fun p : X × ℝ ↦ A p.1 p.2)
    (hglobal : ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 0 < r x} →
      (∫ x, fderiv ℝ f x (A x 1).1 + (A x 1).2 * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (A x (-1)).1 + (A x (-1)).2 * f x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (f : X → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | (10 : ℝ) / 11 < r x} →
      (∫ x, fderiv ℝ f x (A x (if s then 1 else -1)).1 +
        (A x (if s then 1 else -1)).2 * f x ∂μ s) = 0)
    {Ω : ℝ} {phase : X →L[ℝ] ℝ × ℝ} (hΩ : Ω ≠ 0)
    (hcircle : ∀ x ∈ K, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x ∈ K, ∀ v ∈ Icc (-1 : ℝ) 1,
      phase (A x v).1 = (-Ω * v * (phase x).2, Ω * v * (phase x).1))
    (hne : μ true + μ false ≠ 0) :
    ∃ (L : ℝ≥0) (x : ℝ → X) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) ∧ MapsTo x univ K ∧ Measurable v ∧ I 0 = 0 ∧
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) ∧
      (∀ᵐ t ∂volume, v t ∈ Icc (-1 : ℝ) 1 ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) ∧
      (∀ a b, IntervalIntegrable (fun t ↦ (A (x t) (v t)).2) volume a b ∧
        I b - I a = ∫ t in a..b, (A (x t) (v t)).2) ∧
      (∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, (10 : ℝ) / 11 < r (x t)) →
        (∀ᵐ t ∂volume.restrict J, v t = 1) ∨ (∀ᵐ t ∂volume.restrict J, v t = -1)) ∧
      limsup (fun t ↦ (∫ s in 0..t, (A (x s) (v s)).2) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (A (x s) (v s)).2) / t) atTop ≤ 0 := by
  let d : X → ℝ := fun x ↦ r x - 10 / 11
  let u (s : Bool) (_ : X) : ℝ := if s then 1 else -1
  have hd : ContDiff ℝ ∞ d := r.contDiff.sub contDiff_const
  let K' := signLiftStateSet d K
  have hK' : IsCompact K' := isCompact_signLiftStateSet hd.continuous hK
  have hbase : ∀ y ∈ K', y.1 ∈ K := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  have hcopies : ∀ y ∈ K', y.2 = signLiftHeight (d y.1) ∨ y.2 = -signLiftHeight (d y.1) := by
    rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩)
    · exact Or.inl (by simp [signLiftGraph, signLift])
    · exact Or.inr (by simp [signLiftGraph, signLift])
  let ρ : X × ℝ → ℝ := fun y ↦ r y.1
  have hρ : Continuous ρ := r.continuous.comp continuous_fst
  let S := classOneControlGraph K' ρ Prod.snd (10 / 11) 1
  have hS : IsCompact S := isCompact_classOneControlGraph hK' hρ continuous_snd
  have hfill : controlIntervalGraph S = S := by
    have hc : IsClosed S := isClosed_classOneControlGraph hK' hρ continuous_snd
    have hh := controlIntervalGraph_closure_classOneControlGraph (C := 1)
      (M := (10 : ℝ) / 11) hK' hρ continuous_snd
    change controlIntervalGraph (closure S) = S at hh
    rwa [hc.closure_eq] at hh
  have hbound (s : Bool) (x : X) : u s x ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [u]
  have hallowed (s : Bool) : ∀ᵐ x ∂μ s, u s x ∈ controlInterval S (signLiftGraph d s x) := by
    filter_upwards [hμ s] with x hx
    change (signLiftGraph d s x, u s x) ∈ controlIntervalGraph S
    apply subset_controlIntervalGraph
    refine ⟨⟨?_, hbound s x⟩, ?_, ?_⟩
    · cases s
      · exact Or.inr (mem_image_of_mem _ hx)
      · exact Or.inl (mem_image_of_mem _ hx)
    · intro h
      cases s
      · have hg := signLiftHeight_pos (sub_pos.mpr h.1 : 0 < d x)
        have hz : 0 < -signLiftHeight (d x) := by simpa [signLiftGraph, signLift] using h.2
        linarith
      · rfl
    · intro h
      cases s
      · rfl
      · have hg := signLiftHeight_pos (sub_pos.mpr h.1 : 0 < d x)
        have hz : signLiftHeight (d x) < 0 := by simpa [signLiftGraph, signLift] using h.2
        linarith
  have hcut f hf := exists_positive_magnitude_cutoff hK r hr₀ hr f hf
  have hjet (s : Bool) {f g : X → ℝ} (heq : ∀ x ∈ K, g =ᶠ[𝓝 x] f) :
      (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) =
        ∫ x, fderiv ℝ g x (A x (u s x)).1 + (A x (u s x)).2 * g x ∂μ s := by
    apply integral_congr_ae
    filter_upwards [hμ s] with x hx
    rw [(heq x hx).fderiv_eq, (heq x hx).eq_of_nhds]
  have hglobal' (f : X → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ x, fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0 := by
    obtain ⟨g, hg, hgc, hgp, _, heq⟩ := hcut f hf
    rw [hjet true heq, hjet false heq]
    exact hglobal g hg hgc hgp
  have hsep' (s : Bool) (f : X → ℝ) (hf : ContDiff ℝ ∞ f)
      (hs : tsupport f ⊆ {x | 0 < d x}) :
      (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0 := by
    obtain ⟨g, hg, hgc, _, hgf, heq⟩ := hcut f hf
    rw [hjet s heq]
    exact hsep s g hg hgc (fun _ hx ↦ sub_pos.mp (hs (hgf hx)))
  have hgraph {y : X × ℝ} {v : ℝ} (hv : v ∈ controlInterval S y) : (y, v) ∈ S := by
    change (y, v) ∈ controlIntervalGraph S at hv
    rwa [hfill] at hv
  obtain ⟨L, Y, I, v, hLip, hY, hv, hI, _, _, hderiv, hint, htop, hbot⟩ :=
    exists_controlled_trajectory_of_sign_stationarity hK hμ
      (fun _ ↦ measurable_const.aemeasurable) (fun s ↦ Eventually.of_forall (hbound s))
      hd hA hglobal' hsep' hS hallowed hΩ phase.continuous phase.continuous
      (fun y w hw ↦ hcircle y.1 (hbase y (hgraph hw).1.1))
      (fun y w hw ↦ hcomponent y.1 (hbase y (hgraph hw).1.1) w (hgraph hw).1.2) hne
  have hYL : LipschitzWith L Y := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_fst.comp hLip
  have hxL : LipschitzWith L (fun t ↦ (Y t).1) := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_fst.comp hYL
  have hIL : LipschitzWith L I := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp hLip
  have hpath : LipschitzWith L (fun t ↦ ((Y t).1, I t)) := by
    simpa only [max_self] using hxL.prodMk hIL
  have hsign (J : Set ℝ) (hJ : IsPreconnected J) (hJr : ∀ t ∈ J, (10 : ℝ) / 11 < r (Y t).1) :
      (∀ᵐ t ∂volume.restrict J, v t = 1) ∨ (∀ᵐ t ∂volume.restrict J, v t = -1) := by
    apply ae_eq_one_or_ae_eq_neg_one_of_ae_mem_classOneControlGraph
      (g := fun z ↦ signLiftHeight (z - 10 / 11)) hρ continuous_snd hYL.continuous hJ hJr
    · exact fun _ hz ↦ signLiftHeight_pos (sub_pos.mpr hz)
    · exact fun t _ ↦ hcopies _ (hY (mem_univ t))
    · exact hderiv.mono fun _ ht ↦ hgraph ht.1
  refine ⟨L, fun t ↦ (Y t).1, I, v, hpath, fun t ht ↦ hbase _ (hY ht), hv, hI,
    fun _ _ ↦ hpath.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, ?_, hsign, ?_, ?_⟩
  · filter_upwards [hderiv] with t ht
    refine ⟨(hgraph ht.1).1.2, ?_, ?_⟩
    · have hp := (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp_hasDerivAt t ht.2.1
      rw [liftControlField_apply] at hp
      exact hp
    · simpa only [liftControlField_apply] using ht.2.2
  · simpa only [liftControlField_apply] using hint
  · simpa only [liftControlField_apply] using htop
  · simpa only [liftControlField_apply] using hbot

end Trajectory


section Ray

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The compact magnitude slot of a resolved ray state. -/
@[expose] def highCompactRadius : ResolvedRayPhase E →L[ℝ] ℝ :=
  (fst ℝ ℝ E).comp ((snd ℝ E (ℝ × E)).comp (snd ℝ TorusPhase (E × ℝ × E)))

/-- Change the finite reference radius to the compactified metric magnitude. -/
@[expose] noncomputable def highCompactOfResolved (k : TorusRayPhase E → ℝ)
    (q : ResolvedRayPhase E) : ResolvedRayPhase E :=
  (q.1, q.2.1, resolvedRayMagnitude k q / (1 + resolvedRayMagnitude k q), q.2.2.2)

variable [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}

/-- The compact field retains the phase, base and direction velocities of the
resolved field. Its magnitude slot extends to the face at infinity. -/
@[expose] noncomputable def highCompactRayVelocity (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ) (q : ResolvedRayPhase E) (v : ℝ) : ResolvedRayPhase E :=
  let W := resolvedRayVelocity k m Ω δ q v
  let r := highCompactRadius q
  (W.1, W.2.1, r * (1 - r) * (δ + resolvedRayError k m Ω q) * v, W.2.2.2)

/-- The face at infinity has zero compact magnitude velocity for every control. -/
theorem high_compact_radius_velocity_eq_zero_at_one {q : ResolvedRayPhase E} {v : ℝ}
    (hq : highCompactRadius q = 1) :
    highCompactRadius (highCompactRayVelocity k m Ω δ q v) = 0 := by
  change highCompactRadius q * (1 - highCompactRadius q) *
    (δ + resolvedRayError k m Ω q) * v = 0
  rw [hq, sub_self, mul_zero, zero_mul, zero_mul]

/-- A finite resolved ray pushes forward to the compact field by the chain rule
and the multiplicative law for its metric magnitude. -/
theorem hasDerivAt_highCompactOfResolved {p : ℝ → ResolvedRayPhase E} {t v : ℝ}
    (hpath : HasDerivAt p (resolvedRayVelocity k m Ω δ (p t) v) t)
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit (p t)))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit (p t)))
    (hpos : 0 < k (resolvedRayUnit (p t))) (hl : 0 < resolvedRayMagnitude k (p t)) :
    HasDerivAt (fun s ↦ highCompactOfResolved k (p s))
      (highCompactRayVelocity k m Ω δ (highCompactOfResolved k (p t)) v) t := by
  let q := p t
  let e := resolvedRayError k m Ω q
  let l := resolvedRayMagnitude k q
  let W := resolvedRayVelocity k m Ω δ q v
  have hmag : DifferentiableAt ℝ (resolvedRayMagnitude k) q :=
    (highCompactRadius (E := E)).differentiableAt.mul
      (hkd.comp q (resolvedRayUnit (E := E)).differentiableAt)
  have hd := hmag.hasFDerivAt.comp_hasDerivAt t hpath
  have hd' : HasDerivAt (fun s ↦ resolvedRayMagnitude k (p s)) (l * v * (δ + e)) t := by
    rw [show l * v * (δ + e) = ((δ + e) * v) * l by ring,
      ← fderiv_resolved_rayMagnitude_velocity Ω δ v q hk hkd hmd hpos]
    exact hd
  have hcomp := hasDerivAt_compact_magnitude (v := fun _ ↦ v) (e := fun _ ↦ e) hd' hl
  have hfactor : l / (1 + l) ^ 2 * v * (δ + e) =
      l / (1 + l) * (1 - l / (1 + l)) * (δ + e) * v := by
    have hden : 1 + l ≠ 0 := (add_pos zero_lt_one hl).ne'
    field_simp
    ring
  change HasDerivAt _ (l / (1 + l) ^ 2 * v * (δ + e)) t at hcomp
  rw [hfactor] at hcomp
  let P := snd ℝ TorusPhase (E × ℝ × E)
  let B := (fst ℝ E (ℝ × E)).comp P
  let U := (snd ℝ ℝ E).comp ((snd ℝ E (ℝ × E)).comp P)
  have hphase := (fst ℝ TorusPhase (E × ℝ × E)).hasFDerivAt.comp_hasDerivAt t hpath
  have hbase := B.hasFDerivAt.comp_hasDerivAt t hpath
  have hdir := U.hasFDerivAt.comp_hasDerivAt t hpath
  have hp := hphase.prodMk (hbase.prodMk (hcomp.prodMk hdir))
  change HasDerivAt (fun s ↦ highCompactOfResolved k (p s))
    (W.1, W.2.1, l / (1 + l) * (1 - l / (1 + l)) * (δ + e) * v, W.2.2.2) t at hp
  exact hp

/-- At positive finite magnitude the differential of compactification sends
the resolved field to the compact field, as used in weak test pairings. -/
theorem fderiv_highCompactOfResolved_velocity (q : ResolvedRayPhase E) (v : ℝ)
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q))
    (hp : 0 < k (resolvedRayUnit q)) (hl : 0 < resolvedRayMagnitude k q) :
    fderiv ℝ (highCompactOfResolved k) q (resolvedRayVelocity k m Ω δ q v) =
      highCompactRayVelocity k m Ω δ (highCompactOfResolved k q) v := by
  let w := resolvedRayVelocity k m Ω δ q v
  let p (t : ℝ) := q + t • w
  have hp₀ : p 0 = q := by simp [p]
  have hpath : HasDerivAt p w 0 := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hpath' : HasDerivAt p (resolvedRayVelocity k m Ω δ (p 0) v) 0 := by
    rwa [hp₀]
  have hd := hasDerivAt_highCompactOfResolved hpath' hk
    (hp₀.symm ▸ hkd) (hp₀.symm ▸ hmd) (hp₀.symm ▸ hp) (hp₀.symm ▸ hl)
  have hmag : DifferentiableAt ℝ (resolvedRayMagnitude k) q :=
    (highCompactRadius (E := E)).differentiableAt.mul
      (hkd.comp q (resolvedRayUnit (E := E)).differentiableAt)
  have hden : 1 + resolvedRayMagnitude k q ≠ 0 := (add_pos zero_lt_one hl).ne'
  have hquot : DifferentiableAt ℝ
      (fun x ↦ resolvedRayMagnitude k x / (1 + resolvedRayMagnitude k x)) q := by
    rw [show (fun x ↦ resolvedRayMagnitude k x / (1 + resolvedRayMagnitude k x)) =
        resolvedRayMagnitude k * (fun x ↦ 1 + resolvedRayMagnitude k x)⁻¹ by
      funext x
      simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]]
    exact hmag.mul ((hmag.const_add 1).inv hden)
  have hid : DifferentiableAt ℝ (fun x : ResolvedRayPhase E ↦ x) q := differentiableAt_id
  have hdiff : DifferentiableAt ℝ (highCompactOfResolved k) q :=
    hid.fst.prodMk (hid.snd.fst.prodMk (hquot.prodMk hid.snd.snd.snd))
  have hf := hdiff.hasFDerivAt
  rw [← hp₀] at hf
  simpa only [hp₀, w] using (hf.comp_hasDerivAt 0 hpath).unique hd

private theorem high_compact_velocity_continuousOn {K : Set (ResolvedRayPhase E)}
    (hk : ∀ q ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q)) (v : ℝ) :
    ContinuousOn (fun q ↦ highCompactRayVelocity k m Ω δ q v) K := by
  have hW : ContinuousOn (fun q ↦ resolvedRayVelocity k m Ω δ q v) K := by
    intro q hq
    have h := contDiffAt_resolved_rayVelocity (n := 1) (p := (q, v)) Ω (δ := δ)
      (hk q hq) (hm q hq)
    have hi : ContDiffAt ℝ 1 (fun q : ResolvedRayPhase E ↦ (q, v)) q :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (h.comp q hi).continuousAt.continuousWithinAt
  have he : ContinuousOn (resolvedRayError k m Ω) K := fun q hq ↦
    (contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq)
      (hp q hq)).continuousAt.continuousWithinAt
  have hr := (highCompactRadius (E := E)).continuous.continuousOn (s := K)
  exact hW.fst.prodMk (hW.snd.fst.prodMk
    (((hr.mul (continuousOn_const.sub hr)).mul (continuousOn_const.add he)).mul
      continuousOn_const |>.prodMk hW.snd.snd.snd))

private theorem exists_high_continuous_extension {X F : Type*}
    [TopologicalSpace X] [NormalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set X} {f : X → F} (hK : IsClosed K)
    (hf : ContinuousOn f K) : ∃ g : X → F, Continuous g ∧ EqOn g f K := by
  let L := (Module.finBasis ℝ F).equivFunL
  let fK : C(K, Fin (Module.finrank ℝ F) → ℝ) :=
    ⟨fun q ↦ L (f q), L.continuous.comp hf.domRestrict⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK
  refine ⟨fun q ↦ L.symm (g q), L.symm.continuous.comp g.continuous, ?_⟩
  intro q hq
  have h := congrArg (fun G : C(K, Fin (Module.finrank ℝ F) → ℝ) ↦ G ⟨q, hq⟩) hg
  change g q = L (f q) at h
  change L.symm (g q) = f q
  rw [h, L.symm_apply_apply]


private theorem high_compact_velocity_eq_affine (q : ResolvedRayPhase E) (v : ℝ) :
    highCompactRayVelocity k m Ω δ q v =
      AffineMap.lineMap (highCompactRayVelocity k m Ω δ q 0)
        (highCompactRayVelocity k m Ω δ q 1) v := by
  have hW := (resolvedRayVelocity k m Ω δ q).apply_lineMap (0 : ℝ) 1 v
  simp only [AffineMap.lineMap_apply_ring, mul_zero, zero_add, mul_one] at hW
  rw [AffineMap.lineMap_apply_module] at hW ⊢
  unfold highCompactRayVelocity
  rw [hW]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
  rw [mul_comm v]

variable [MeasurableSpace E] [BorelSpace E]

local notation "R" => highCompactRadius
local notation "W" => highCompactRayVelocity k m Ω δ
local notation "err" => resolvedRayError k m Ω

/-- The summed and separated high identities select a complete resolved ray in
compact magnitude coordinates. The same control drives the ray and the action,
and has one fixed sign on each connected set above the join. -/
theorem exists_high_compact_ray_of_weak_identities
    {K : Set (ResolvedRayPhase E)} {μ : Bool → Measure (ResolvedRayPhase E)}
    [∀ s, IsFiniteMeasure (μ s)] {l₀ : ℝ}
    (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hl₀ : 0 < l₀) (hr : ∀ x ∈ K, R x ∈ Icc (l₀ / (1 + l₀)) 1)
    (hphase : K ⊆ resolvedRayPhaseSet)
    (hk : ∀ x ∈ K, ContDiffAt ℝ 2 k (resolvedRayUnit x))
    (hm : ∀ x ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit x))
    (hp : ∀ x ∈ K, 0 < k (resolvedRayUnit x)) (hΩ : Ω.1 ≠ 0)
    (hglobal : ∀ f : ResolvedRayPhase E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 0 < R x} →
      let T x := fderiv ℝ f x (W x 0 - W x 1) - (2 * c + err x) * f x
      (∫ x, fderiv ℝ f x (W x 0) ∂(μ true + μ false)) =
        (∫ x, T x ∂μ true) - (∫ x, T x ∂μ false))
    (hsep : ∀ (s : Bool) (f : ResolvedRayPhase E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | (10 : ℝ) / 11 < R x} →
      let σ : ℝ := if s then 1 else -1
      (∫ x, fderiv ℝ f x (W x σ) + (2 * c + err x) * σ * f x ∂μ s) = 0)
    (hne : μ true + μ false ≠ 0) :
    ∃ (L : ℝ≥0) (x : ℝ → ResolvedRayPhase E) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) ∧ MapsTo x univ K ∧ Measurable v ∧ I 0 = 0 ∧
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) ∧
      (∀ᵐ t ∂volume, v t ∈ Icc (-1 : ℝ) 1 ∧ HasDerivAt x (W (x t) (v t)) t ∧
        HasDerivAt (fun s ↦ R (x s))
          (R (x t) * (1 - R (x t)) * (δ + err (x t)) * v t) t ∧
        HasDerivAt I ((2 * c + err (x t)) * v t) t) ∧
      (∀ a b, IntervalIntegrable (fun t ↦ (2 * c + err (x t)) * v t) volume a b ∧
        I b - I a = ∫ t in a..b, (2 * c + err (x t)) * v t) ∧
      (∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, (10 : ℝ) / 11 < R (x t)) →
        (∀ᵐ t ∂volume.restrict J, v t = 1) ∨ (∀ᵐ t ∂volume.restrict J, v t = -1)) ∧
      limsup (fun t ↦ (∫ s in 0..t, (2 * c + err (x s)) * v s) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + err (x s)) * v s) / t) atTop ≤ 0 := by
  have hW (v : ℝ) : ContinuousOn (fun x ↦ W x v) K :=
    high_compact_velocity_continuousOn hk hm hp v
  have he : ContinuousOn err K := fun x hx ↦
    (contDiffAt_resolved_rayError (n := 1) Ω (hk x hx) (hm x hx)
      (hp x hx)).continuousAt.continuousWithinAt
  obtain ⟨H, hH, hHeq⟩ := exists_high_continuous_extension hK.isClosed (hW 0)
  obtain ⟨B, hB, hBeq⟩ := exists_high_continuous_extension hK.isClosed (hW 1)
  obtain ⟨e, hec, heq⟩ := exists_high_continuous_extension hK.isClosed he
  let A (x : ResolvedRayPhase E) : ℝ →ᵃ[ℝ] (ResolvedRayPhase E × ℝ) :=
    AffineMap.lineMap (H x, 0) (B x, 2 * c + e x)
  have hA : Continuous (fun p : ResolvedRayPhase E × ℝ ↦ A p.1 p.2) := by
    simp only [A, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_snd).smul
      ((hH.comp continuous_fst).prodMk continuous_const)).add
      (continuous_snd.smul ((hB.comp continuous_fst).prodMk
        (continuous_const.add (hec.comp continuous_fst))))
  have hAeq (x) (hx : x ∈ K) (v : ℝ) : A x v = (W x v, (2 * c + err x) * v) := by
    rw [high_compact_velocity_eq_affine (k := k) (m := m) (Ω := Ω) (δ := δ) x v]
    simp only [A, AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk,
      mul_zero, zero_add, smul_eq_mul, hHeq hx, hBeq hx, heq hx, mul_comm v]
  let phase : ResolvedRayPhase E →L[ℝ] ℝ × ℝ :=
    (fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (fst ℝ TorusPhase (E × ℝ × E))
  have hcircle (x) (hx : x ∈ K) : (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1 :=
    (hphase hx).1.1
  have hcomponent (x) (hx : x ∈ K) (v : ℝ) (_ : v ∈ Icc (-1 : ℝ) 1) :
      phase (A x v).1 = (-Ω.1 * v * (phase x).2, Ω.1 * v * (phase x).1) := by
    rw [hAeq x hx]
    exact resolved_ray_timeCircle_velocity k m Ω δ v x
  have hsep' (s : Bool) (f : ResolvedRayPhase E → ℝ) (hf : ContDiff ℝ ∞ f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ {x | (10 : ℝ) / 11 < R x}) :
      (∫ x, fderiv ℝ f x (A x (if s then 1 else -1)).1 +
        (A x (if s then 1 else -1)).2 * f x ∂μ s) = 0 := by
    refine (integral_congr_ae ((hμ s).mono fun x hx ↦ ?_)).trans (hsep s f hf hc hs)
    rw [hAeq x hx]
  have hglobal' (f : ResolvedRayPhase E → ℝ) (hf : ContDiff ℝ ∞ f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ {x | 0 < R x}) :
      (∫ x, fderiv ℝ f x (A x 1).1 + (A x 1).2 * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (A x (-1)).1 + (A x (-1)).2 * f x ∂μ false) = 0 := by
    let D x := fderiv ℝ f x (H x)
    let F x := fderiv ℝ f x (H x - B x) - (2 * c + e x) * f x
    have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hD : Continuous D := hDf.clm_apply hH
    have hF : Continuous F :=
      (hDf.clm_apply (hH.sub hB)).sub ((continuous_const.add hec).mul hf.continuous)
    have hInt {g : ResolvedRayPhase E → ℝ} (hg : Continuous g) (s : Bool) :
        Integrable g (μ s) := by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
      exact Integrable.of_bound hg.measurable.aestronglyMeasurable M
        ((hμ s).mono fun x hx ↦ hM x hx)
    have hsum := hglobal f hf hc hs
    dsimp only at hsum
    have hleft :
        (∫ x, fderiv ℝ f x (W x 0) ∂(μ true + μ false)) =
          (∫ x, D x ∂μ true) + (∫ x, D x ∂μ false) := by
      rw [← integral_add_measure (hInt hD true) (hInt hD false)]
      apply integral_congr_ae
      filter_upwards [ae_add_measure_iff.mpr ⟨hμ true, hμ false⟩] with x hx
      exact congrArg (fderiv ℝ f x) (hHeq hx).symm
    have hright (s : Bool) :
        (∫ x, fderiv ℝ f x (W x 0 - W x 1) - (2 * c + err x) * f x ∂μ s) =
          ∫ x, F x ∂μ s := by
      apply integral_congr_ae
      filter_upwards [hμ s] with x hx
      simp only [F, hHeq hx, hBeq hx, heq hx]
    rw [hleft, hright true, hright false] at hsum
    have hpair (x : ResolvedRayPhase E) (v : ℝ) :
        fderiv ℝ f x (A x v).1 + (A x v).2 * f x = D x - v * F x := by
      simp [A, D, F, AffineMap.lineMap_apply_module, map_smul, smul_eq_mul]
      ring
    simp only [hpair, one_mul, neg_one_mul, sub_neg_eq_add]
    rw [integral_sub (hInt hD true) (hInt hF true),
      integral_add (hInt hD false) (hInt hF false)]
    linarith only [hsum]
  obtain ⟨L, x, I, v, hLip, hx, hv, hI, hac, hderiv, hint, hsign, htop, hbot⟩ :=
    exists_high_compact_trajectory_of_signed_weak hK hμ
      (div_pos hl₀ (add_pos zero_lt_one hl₀)) (fun x hx ↦ (hr x hx).1)
      hA hglobal' hsep' hΩ hcircle hcomponent hne
  have hrates (t : ℝ) : (A (x t) (v t)).2 = (2 * c + err (x t)) * v t := by
    rw [hAeq _ (hx (mem_univ t))]
  refine ⟨L, x, I, v, hLip, hx, hv, hI, hac, ?_, ?_, hsign, ?_, ?_⟩
  · filter_upwards [hderiv] with t ht
    rw [hAeq _ (hx (mem_univ t))] at ht
    exact ⟨ht.1, ht.2.1, (highCompactRadius (E := E)).hasFDerivAt.comp_hasDerivAt t ht.2.1, ht.2.2⟩
  · simpa only [hrates] using hint
  · simpa only [hrates] using htop
  · simpa only [hrates] using hbot

end Ray

end NLW
