module

public import NLW.Radial.JoinedWeightedFirstOrderEnergy

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric principal pairings on the separated physical core -/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "CTorus[" p "]" => (AddCircle p × AddCircle p)
local notation "CField[" p "]" => (CTorus[p] → Space → ℝ)
local notation "Point" => (ℝ × ℝ) × Space

/-- Real angular lift of a physical field, based at a torus angle. -/
@[expose] def joinedCoreLift {p : ℝ} (F : CField[p]) (θ : CTorus[p]) (z : Point) : ℝ :=
  F (θ + ((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p))) z.2

/-- The allowed principal directions are the physical time direction and
hyperboloid boosts. A finite list may use any spatial spanning family. -/
inductive JoinedCoreDirection
  | time
  | boost (u : Space)

/-- Cartesian tangent of a principal direction on the real angular lift. -/
@[expose] noncomputable def JoinedCoreDirection.tangent
    (v : ℝ × ℝ) (X : JoinedCoreDirection) (x : Space) : Point :=
  match X with
  | .time => (v, 0)
  | .boost u => (0, joinedHyperboloidTime x • u)

/-- Directional derivative on the physical torus and hyperboloid. -/
@[expose] noncomputable def joinedCoreDeriv {p : ℝ}
    (v : ℝ × ℝ) (X : JoinedCoreDirection) (F : CField[p]) : CField[p] :=
  fun θ x ↦ fderiv ℝ (joinedCoreLift F θ) (0, x) (X.tangent v x)

private theorem core_lift_shift {p : ℝ} (F : CField[p]) (θ : CTorus[p])
    (a : ℝ × ℝ) :
    joinedCoreLift F (θ + ((↑a.1 : AddCircle p), (↑a.2 : AddCircle p))) =
      fun z ↦ joinedCoreLift F θ ((a, 0) + z) := by
  funext z
  simp only [joinedCoreLift, Prod.fst_add, Prod.snd_add, zero_add, AddCircle.coe_add]
  rw [add_assoc]
  rfl

private theorem core_lift_deriv {p : ℝ}
    (v : ℝ × ℝ) (X : JoinedCoreDirection) (F : CField[p]) (θ : CTorus[p]) :
    joinedCoreLift (joinedCoreDeriv v X F) θ =
      fun z ↦ fderiv ℝ (joinedCoreLift F θ) z (X.tangent v z.2) := by
  funext z
  unfold joinedCoreLift
  change fderiv ℝ
    (joinedCoreLift F (θ + ((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p))))
    (0, z.2) (X.tangent v z.2) = _
  rw [core_lift_shift, fderiv_comp_add_left]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem contDiff_core_time {n : ℕ∞ω} : ContDiff ℝ n joinedHyperboloidTime := by
  unfold joinedHyperboloidTime
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity

private theorem contDiff_core_tangent {n : ℕ∞ω} (v : ℝ × ℝ) (X : JoinedCoreDirection) :
    ContDiff ℝ n (X.tangent v) := by
  cases X with
  | time => exact contDiff_const
  | boost u => exact contDiff_const.prodMk (contDiff_core_time.smul contDiff_const)

/-- A physical principal derivative preserves the expected lifted regularity. -/
theorem contDiff_joinedCoreLift_deriv {p : ℝ} {n : ℕ∞ω} {F : CField[p]}
    (v : ℝ × ℝ) (X : JoinedCoreDirection) (θ : CTorus[p])
    (hF : ContDiff ℝ (n + 1) (joinedCoreLift F θ)) :
    ContDiff ℝ n (joinedCoreLift (joinedCoreDeriv v X F) θ) := by
  rw [core_lift_deriv]
  exact (hF.fderiv_right (by rfl)).clm_apply
    ((contDiff_core_tangent v X).comp contDiff_snd)

private theorem core_lift_at_zero {p : ℝ} (F : CField[p]) (θ : CTorus[p]) (x : Space) :
    joinedCoreLift F θ (0, x) = F θ x := by
  simp only [joinedCoreLift, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_zero, ← Prod.zero_eq_mk, add_zero]

/-- The physical time slot is the actual derivative along its torus translation. -/
theorem hasDerivAt_joinedCoreDeriv_time {p : ℝ}
    (v : ℝ × ℝ) {F : CField[p]} (θ : CTorus[p]) (x : Space) (t : ℝ)
    (hF : ContDiff ℝ 1 (joinedCoreLift F θ)) :
    HasDerivAt (fun s ↦ F (θ + acousticAngleStep p v s) x)
      (joinedCoreDeriv v .time F (θ + acousticAngleStep p v t) x) t := by
  have hp := HasDerivAt.prodMk (HasDerivAt.prodMk ((hasDerivAt_id t).mul_const v.1)
    ((hasDerivAt_id t).mul_const v.2)) (hasDerivAt_const t x)
  have hd := ((hF.differentiable (by norm_num) ((t * v.1, t * v.2), x)).hasFDerivAt
    |>.comp_hasDerivAt t hp)
  have he := congrFun (core_lift_deriv v .time F θ) (((t * v.1, t * v.2), x) : Point)
  rw [joinedCoreLift] at he
  change joinedCoreDeriv v .time F (θ + acousticAngleStep p v t) x =
    fderiv ℝ (joinedCoreLift F θ) ((t * v.1, t * v.2), x) (v, 0) at he
  rw [he]
  simpa only [id_eq, one_mul] using (show HasDerivAt _ _ t from hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rfl))

/-- On a fixed angular slice a boost is the Cartesian derivative with
the hyperboloid time component as its scalar factor. -/
theorem joinedCoreDeriv_boost_eq {p : ℝ} (v : ℝ × ℝ) (u : Space)
    {F : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : DifferentiableAt ℝ (joinedCoreLift F θ) (0, x)) :
    joinedCoreDeriv v (.boost u) F θ x =
      fderiv ℝ (F θ) x (joinedHyperboloidTime x • u) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ × ℝ) x).prodMk (hasFDerivAt_id x)
  have hd := hF.hasFDerivAt.comp x hi
  have he : joinedCoreLift F θ ∘ Prod.mk 0 = F θ :=
    funext (core_lift_at_zero F θ)
  have h := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (joinedHyperboloidTime x • u)) hd.fderiv
  simp only [he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at h
  simpa only [joinedCoreDeriv, JoinedCoreDirection.tangent, map_zero, zero_apply] using h.symm

/-- The time translation commutes with each boost on the smooth physical
core. This exchanges a mixed angular and spatial derivative only. -/
theorem joinedCoreDeriv_comm_time {p : ℝ} (v : ℝ × ℝ) (X : JoinedCoreDirection)
    {F : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : ContDiff ℝ 2 (joinedCoreLift F θ)) :
    joinedCoreDeriv v X (joinedCoreDeriv v .time F) θ x =
      joinedCoreDeriv v .time (joinedCoreDeriv v X F) θ x := by
  cases X with
  | time => rfl
  | boost u =>
    let L := joinedCoreLift F θ
    let z : Point := (0, x)
    let a : Point := (v, 0)
    let b : Point := (0, joinedHyperboloidTime x • u)
    have hL : DifferentiableAt ℝ (fderiv ℝ L) z :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
    have ht := ((contDiff_core_time (n := 1)).differentiable (by norm_num) x).hasFDerivAt
    have hb := (ht.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).smul_const u
    have hba := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ × ℝ) z).prodMk hb
    have hl := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a z)
    have hr := hL.hasFDerivAt.clm_apply hba
    have hsym := (hF.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2) b a
    change fderiv ℝ (joinedCoreLift (joinedCoreDeriv v .time F) θ) z b =
      fderiv ℝ (joinedCoreLift (joinedCoreDeriv v (.boost u) F) θ) z a
    rw [core_lift_deriv, core_lift_deriv]
    change fderiv ℝ (fun q ↦ fderiv ℝ L q a) z b =
      fderiv ℝ (fun q ↦ fderiv ℝ L q (0, (joinedHyperboloidTime ∘ Prod.snd) q • u)) z a
    rw [hl.fderiv, hr.fderiv]
    simpa [a, b, z, L, ← Prod.zero_eq_mk] using hsym


private theorem core_quotient {p : ℝ} :
    IsOpenQuotientMap
      (fun z : Point ↦ (((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p)), z.2)) :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id

/-- Joint continuity on the physical core descends from the ordinary real lift. -/
theorem continuous_uncurry_of_joinedCoreLift {p : ℝ} {F : CField[p]}
    (hF : Continuous (joinedCoreLift F 0)) : Continuous (uncurry F) := by
  apply core_quotient.continuous_comp_iff.mp
  unfold joinedCoreLift at hF
  simpa only [Function.comp_def, uncurry, zero_add] using hF

private theorem core_deriv_mul {p : ℝ} (v : ℝ × ℝ) (X : JoinedCoreDirection)
    {F G : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : DifferentiableAt ℝ (joinedCoreLift F θ) (0, x))
    (hG : DifferentiableAt ℝ (joinedCoreLift G θ) (0, x)) :
    joinedCoreDeriv v X (F * G) θ x =
      joinedCoreDeriv v X F θ x * G θ x + F θ x * joinedCoreDeriv v X G θ x := by
  have hd := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  have he := congrArg (fun L : Point →L[ℝ] ℝ ↦ L (X.tangent v x)) hd
  change fderiv ℝ (joinedCoreLift (F * G) θ) (0, x) (X.tangent v x) = _ at he
  simpa [joinedCoreDeriv, core_lift_at_zero, mul_comm, add_comm] using he

private theorem core_deriv_add {p : ℝ} (v : ℝ × ℝ) (X : JoinedCoreDirection)
    {F G : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : DifferentiableAt ℝ (joinedCoreLift F θ) (0, x))
    (hG : DifferentiableAt ℝ (joinedCoreLift G θ) (0, x)) :
    joinedCoreDeriv v X (F + G) θ x = joinedCoreDeriv v X F θ x + joinedCoreDeriv v X G θ x := by
  exact congrArg (fun L : Point →L[ℝ] ℝ ↦ L (X.tangent v x))
    (hF.hasFDerivAt.add hG.hasFDerivAt).fderiv

private theorem core_deriv_sub {p : ℝ} (v : ℝ × ℝ) (X : JoinedCoreDirection)
    {F G : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : DifferentiableAt ℝ (joinedCoreLift F θ) (0, x))
    (hG : DifferentiableAt ℝ (joinedCoreLift G θ) (0, x)) :
    joinedCoreDeriv v X (F - G) θ x = joinedCoreDeriv v X F θ x - joinedCoreDeriv v X G θ x := by
  exact congrArg (fun L : Point →L[ℝ] ℝ ↦ L (X.tangent v x))
    (hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv

private theorem core_deriv_zero_off_ball {p : ℝ} (v : ℝ × ℝ) (X : JoinedCoreDirection)
    {R : ℝ} {F : CField[p]}
    (hF : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0)
    (θ : CTorus[p]) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) :
    joinedCoreDeriv v X F θ x = 0 := by
  have hn := (isCompact_hyperbolicChartClosedBall 0 R).isClosed.isOpen_compl.mem_nhds hx
  have hpre : ∀ᶠ z : Point in 𝓝 (0, x), z.2 ∉ hyperbolicChartClosedBall 0 R :=
    (continuous_snd.continuousAt (x := ((0, x) : Point))).preimage_mem_nhds hn
  have he : joinedCoreLift F θ =ᶠ[𝓝 ((0, x) : Point)] fun _ ↦ 0 :=
    hpre.mono fun z hz ↦ hF _ _ hz
  simp [joinedCoreDeriv, he.fderiv_eq]

private theorem core_volume_le : hyperbolicChartVolume ≤ (volume : Measure Space) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by
    unfold joinedHyperboloidTime
    exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖x‖])))

private local instance : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
  ⟨fun s hs ↦ (core_volume_le s).trans_lt hs.measure_lt_top⟩

private local instance : SigmaFinite hyperbolicChartVolume :=
  SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)

private theorem core_compactSupport {p : ℝ} [Fact (0 < p)] {R : ℝ} {F : CField[p]}
    (hF : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
    HasCompactSupport (uncurry F) :=
  HasCompactSupport.intro (isCompact_univ.prod (isCompact_hyperbolicChartClosedBall 0 R))
    fun _q hq ↦ hF _ _ (fun hx ↦ hq ⟨mem_univ _, hx⟩)

private theorem core_integrable {p : ℝ} [Fact (0 < p)] (μ : Measure (CTorus[p]))
    [IsFiniteMeasure μ] {R : ℝ} {F : CField[p]}
    (hF : Continuous (uncurry F))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
    Integrable (uncurry F) (μ.prod hyperbolicChartVolume) :=
  hF.integrable_of_hasCompactSupport (core_compactSupport hs)

private theorem core_contDiff_slice {p : ℝ} {F : CField[p]} {n : ℕ∞ω} {θ : CTorus[p]}
    (hF : ContDiff ℝ n (joinedCoreLift F θ)) : ContDiff ℝ n (F θ) := by
  simpa only [Function.comp_def, core_lift_at_zero, id_eq] using
    hF.comp ((contDiff_const : ContDiff ℝ n (fun _ : Space ↦ (0 : ℝ × ℝ))).prodMk contDiff_id)

/-- Integration by parts on the actual torus and hyperboloid, for either
physical principal generator. The native volume includes the hyperboloid Jacobian. -/
theorem integral_joinedCoreDeriv_mul_eq_neg {p : ℝ} [Fact (0 < p)]
    (μ : Measure (CTorus[p])) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (v : ℝ × ℝ) (X : JoinedCoreDirection) {R : ℝ} {F G : CField[p]}
    (hF : ∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ))
    (hG : ∀ θ, ContDiff ℝ 1 (joinedCoreLift G θ))
    (hFs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
    (∫ q, joinedCoreDeriv v X F q.1 q.2 * G q.1 q.2 ∂(μ.prod hyperbolicChartVolume)) =
      -∫ q, F q.1 q.2 * joinedCoreDeriv v X G q.1 q.2 ∂(μ.prod hyperbolicChartVolume) := by
  have hFc := continuous_uncurry_of_joinedCoreLift (hF 0).continuous
  have hGc := continuous_uncurry_of_joinedCoreLift (hG 0).continuous
  have hDF := continuous_uncurry_of_joinedCoreLift
    (contDiff_joinedCoreLift_deriv (n := 0) v X 0 (hF 0)).continuous
  have hDG := continuous_uncurry_of_joinedCoreLift
    (contDiff_joinedCoreLift_deriv (n := 0) v X 0 (hG 0)).continuous
  have h₁ : Integrable (fun q ↦ joinedCoreDeriv v X F q.1 q.2 * G q.1 q.2)
      (μ.prod hyperbolicChartVolume) := core_integrable μ
    (F := fun θ x ↦ joinedCoreDeriv v X F θ x * G θ x) (hDF.mul hGc) (fun θ x hx ↦ by
    show joinedCoreDeriv v X F θ x * G θ x = 0
    rw [core_deriv_zero_off_ball v X hFs θ x hx, zero_mul])
  have h₂ : Integrable (fun q ↦ F q.1 q.2 * joinedCoreDeriv v X G q.1 q.2)
      (μ.prod hyperbolicChartVolume) := core_integrable μ
    (F := fun θ x ↦ F θ x * joinedCoreDeriv v X G θ x) (hFc.mul hDG) (fun θ x hx ↦ by
    show F θ x * joinedCoreDeriv v X G θ x = 0
    rw [hFs θ x hx, zero_mul])
  cases X with
  | time =>
    rw [integral_prod_symm _ h₁, integral_prod_symm _ h₂, ← integral_neg]
    apply integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h := integral_joinedAngle_deriv_mul_eq_neg μ v
      (hGc.comp (continuous_id.prodMk continuous_const))
      (hFc.comp (continuous_id.prodMk continuous_const))
      (hDG.comp (continuous_id.prodMk continuous_const))
      (hDF.comp (continuous_id.prodMk continuous_const))
      (fun θ t ↦ hasDerivAt_joinedCoreDeriv_time v θ x t (hG θ))
      (fun θ t ↦ hasDerivAt_joinedCoreDeriv_time v θ x t (hF θ))
    simpa only [Function.comp_def, uncurry, id_eq, mul_comm] using h
  | boost u =>
    rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_neg]
    apply integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hfc := core_contDiff_slice (hF θ)
    have hgc := core_contDiff_slice (hG θ)
    have hs : HasCompactSupport (F θ) :=
      HasCompactSupport.intro (isCompact_hyperbolicChartClosedBall 0 R) (hFs θ)
    have hT (x : Space) : 0 < joinedHyperboloidTime x := by
      unfold joinedHyperboloidTime
      positivity
    have hm : Measurable (fun x : Space ↦ ENNReal.ofReal (joinedHyperboloidTime x)⁻¹) :=
      (contDiff_core_time (n := 0)).continuous.measurable.inv.ennreal_ofReal
    simp only [joinedCoreDeriv_boost_eq v u θ _ ((hF θ).differentiable (by norm_num) _),
      joinedCoreDeriv_boost_eq v u θ _ ((hG θ).differentiable (by norm_num) _)]
    rw [hyperbolicChartVolume, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top.lt_top),
      integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top.lt_top)]
    have hl (x : Space) : (joinedHyperboloidTime x)⁻¹ *
        (joinedHyperboloidTime x * fderiv ℝ (F θ) x u * G θ x) =
          fderiv ℝ (F θ) x u * G θ x := by
      rw [mul_assoc (joinedHyperboloidTime x),
        ← mul_assoc (joinedHyperboloidTime x)⁻¹ (joinedHyperboloidTime x),
        inv_mul_cancel₀ (hT x).ne', one_mul]
    have hr (x : Space) : (joinedHyperboloidTime x)⁻¹ *
        (F θ x * (joinedHyperboloidTime x * fderiv ℝ (G θ) x u)) =
          F θ x * fderiv ℝ (G θ) x u := by
      rw [mul_left_comm (F θ x), ← mul_assoc (joinedHyperboloidTime x)⁻¹ (joinedHyperboloidTime x),
        inv_mul_cancel₀ (hT x).ne', one_mul]
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (hT _).le), map_smul, smul_eq_mul, hl, hr]
    have hfd := (hfc.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := u))
    have hgd := (hgc.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := u))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
      ((hgd.mul hfc.continuous).integrable_of_hasCompactSupport hs.mul_left)
      ((hgc.continuous.mul hfd).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ u).mul_left)
      ((hgc.continuous.mul hfc.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ ↦ hgc.differentiable (by norm_num) x)
      (fun x _ ↦ hfc.differentiable (by norm_num) x)
    simpa only [mul_comm] using h

private theorem core_integral_deriv_zero {p : ℝ} [Fact (0 < p)]
    (μ : Measure (CTorus[p])) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (v : ℝ × ℝ) (X : JoinedCoreDirection) {R : ℝ} {F : CField[p]}
    (hF : ∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
    ∫ q, joinedCoreDeriv v X F q.1 q.2 ∂(μ.prod hyperbolicChartVolume) = 0 := by
  have hz (θ : CTorus[p]) (x : Space) : joinedCoreDeriv v X (fun _ _ ↦ 1) θ x = 0 := by
    change fderiv ℝ (fun _ : Point ↦ (1 : ℝ)) (0, x) (X.tangent v x) = 0
    simp
  simpa only [hz, mul_one, mul_zero, integral_zero, neg_zero] using
    integral_joinedCoreDeriv_mul_eq_neg μ v X hF
      (G := fun _ _ ↦ 1) (fun _ ↦ contDiff_const) hs


/-- The surviving first-order expression in the symmetric principal pairing,
before dividing the two ordered tensor contributions by two. -/
@[expose] noncomputable def joinedCoreSymmetricRemainder {p : ℝ}
    (v : ℝ × ℝ) (X Y : JoinedCoreDirection) (e a U r : CField[p]) : CField[p] :=
  fun θ x ↦
    let D := joinedCoreDeriv (p := p) v .time U θ x
    let P := joinedCoreDeriv v X U θ x
    let Q := joinedCoreDeriv v Y U θ x
    let W := a θ x * (D - U θ x) + r θ x
    (a θ x * joinedCoreDeriv v .time e θ x + 2 * a θ x * e θ x) * P * Q -
      Q * (joinedCoreDeriv v X e θ x * W +
        e θ x * (joinedCoreDeriv v X a θ x * (D - U θ x) + joinedCoreDeriv v X r θ x)) -
      P * (joinedCoreDeriv v Y e θ x * W +
        e θ x * (joinedCoreDeriv v Y a θ x * (D - U θ x) + joinedCoreDeriv v Y r θ x))

/-- Symmetrizing an ordered pair of tensor entries removes the mixed time
derivatives after integration on the separated physical chart. The
multiplier may vary in space and is invariant under the physical time flow. -/
theorem integral_joinedCore_symmetric_entry_eq {p : ℝ} [Fact (0 < p)]
    (μ : Measure (CTorus[p])) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (v : ℝ × ℝ) (X Y : JoinedCoreDirection) {R : ℝ} {e a U r : CField[p]}
    (he : ∀ θ, ContDiff ℝ 1 (joinedCoreLift e θ))
    (ha : ∀ θ, ContDiff ℝ 1 (joinedCoreLift a θ))
    (hU : ∀ θ, ContDiff ℝ 2 (joinedCoreLift U θ))
    (hr : ∀ θ, ContDiff ℝ 1 (joinedCoreLift r θ))
    (haD : ∀ θ x, joinedCoreDeriv v .time a θ x = 0)
    (hes : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → e θ x = 0) :
    let ν := μ.prod hyperbolicChartVolume
    let XU := joinedCoreDeriv v X U
    let YU := joinedCoreDeriv v Y U
    let W := a * (joinedCoreDeriv v .time U - U) + r
    (∫ q, e q.1 q.2 * (joinedCoreDeriv v X YU q.1 q.2 +
      joinedCoreDeriv v Y XU q.1 q.2) * W q.1 q.2 ∂ν) =
      ∫ q, joinedCoreSymmetricRemainder v X Y e a U r q.1 q.2 ∂ν := by
  intro ν XU YU W
  let D := joinedCoreDeriv (p := p) v .time
  let CX := e * YU * W
  let CY := e * XU * W
  let CT := a * e * XU * YU
  let B := joinedCoreSymmetricRemainder v X Y e a U r
  have h1 (θ) := (hU θ).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hX (θ) : ContDiff ℝ 1 (joinedCoreLift XU θ) :=
    contDiff_joinedCoreLift_deriv v X θ (hU θ)
  have hY (θ) : ContDiff ℝ 1 (joinedCoreLift YU θ) :=
    contDiff_joinedCoreLift_deriv v Y θ (hU θ)
  have hD (θ) : ContDiff ℝ 1 (joinedCoreLift (D U) θ) :=
    contDiff_joinedCoreLift_deriv v .time θ (hU θ)
  have hW (θ) : ContDiff ℝ 1 (joinedCoreLift W θ) :=
    ((ha θ).mul ((hD θ).sub (h1 θ))).add (hr θ)
  have hCX (θ) : ContDiff ℝ 1 (joinedCoreLift CX θ) := ((he θ).mul (hY θ)).mul (hW θ)
  have hCY (θ) : ContDiff ℝ 1 (joinedCoreLift CY θ) := ((he θ).mul (hX θ)).mul (hW θ)
  have hCT (θ) : ContDiff ℝ 1 (joinedCoreLift CT θ) :=
    (((ha θ).mul (he θ)).mul (hX θ)).mul (hY θ)
  have hsX (θ x) (hx : x ∉ hyperbolicChartClosedBall 0 R) : CX θ x = 0 := by
    simp only [CX, Pi.mul_apply, hes θ x hx, zero_mul]
  have hsY (θ x) (hx : x ∉ hyperbolicChartClosedBall 0 R) : CY θ x = 0 := by
    simp only [CY, Pi.mul_apply, hes θ x hx, zero_mul]
  have hsT (θ x) (hx : x ∉ hyperbolicChartClosedBall 0 R) : CT θ x = 0 := by
    simp only [CT, Pi.mul_apply, hes θ x hx, mul_zero, zero_mul]
  have hi (Z : JoinedCoreDirection) {F : CField[p]}
      (hF : ∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ))
      (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
      Integrable (uncurry (joinedCoreDeriv v Z F)) ν :=
    core_integrable μ (continuous_uncurry_of_joinedCoreLift
      (contDiff_joinedCoreLift_deriv (n := 0) v Z 0 (hF 0)).continuous)
      (core_deriv_zero_off_ball v Z hs)
  have hix := hi X hCX hsX
  have hiy := hi Y hCY hsY
  have hit := hi .time hCT hsT
  have hd {F : CField[p]} (θ x) (hF : ContDiff ℝ 1 (joinedCoreLift F θ)) :
      DifferentiableAt ℝ (joinedCoreLift F θ) (0, x) :=
    hF.differentiable (by norm_num) _
  have hpoint (θ : CTorus[p]) (x : Space) :
      e θ x * (joinedCoreDeriv v X YU θ x + joinedCoreDeriv v Y XU θ x) * W θ x =
        (joinedCoreDeriv v X CX θ x + joinedCoreDeriv v Y CY θ x -
          D CT θ x) + B θ x := by
    have hdiff (Z : JoinedCoreDirection) :
        joinedCoreDeriv v Z (D U - U) θ x =
          joinedCoreDeriv v .time (joinedCoreDeriv v Z U) θ x -
            joinedCoreDeriv v Z U θ x := by
      rw [core_deriv_sub v Z θ x (hd θ x (hD θ)) (hd θ x (h1 θ)),
        joinedCoreDeriv_comm_time v Z θ x (hU θ)]
    have hw (Z : JoinedCoreDirection) :
        joinedCoreDeriv v Z W θ x =
          joinedCoreDeriv v Z a θ x * (D U θ x - U θ x) +
          a θ x * (joinedCoreDeriv v .time (joinedCoreDeriv v Z U) θ x -
            joinedCoreDeriv v Z U θ x) + joinedCoreDeriv v Z r θ x := by
      change joinedCoreDeriv v Z (a * (D U - U) + r) θ x = _
      rw [core_deriv_add v Z θ x (hd (F := a * (D U - U)) θ x ((ha θ).mul ((hD θ).sub (h1 θ))))
        (hd θ x (hr θ)), core_deriv_mul v Z θ x (hd θ x (ha θ))
        (hd (F := D U - U) θ x ((hD θ).sub (h1 θ))), hdiff]
      rfl
    change _ = (joinedCoreDeriv v X (e * YU * W) θ x +
      joinedCoreDeriv v Y (e * XU * W) θ x -
      joinedCoreDeriv v .time (a * e * XU * YU) θ x) + B θ x
    rw [core_deriv_mul v X θ x (hd (F := e * YU) θ x ((he θ).mul (hY θ))) (hd θ x (hW θ)),
      core_deriv_mul v Y θ x (hd (F := e * XU) θ x ((he θ).mul (hX θ))) (hd θ x (hW θ)),
      core_deriv_mul v X θ x (hd θ x (he θ)) (hd θ x (hY θ)),
      core_deriv_mul v Y θ x (hd θ x (he θ)) (hd θ x (hX θ)),
      core_deriv_mul v .time θ x (hd (F := a * e * XU) θ x (((ha θ).mul (he θ)).mul (hX θ))) (hd θ x (hY θ)),
      core_deriv_mul v .time θ x (hd (F := a * e) θ x ((ha θ).mul (he θ))) (hd θ x (hX θ)),
      core_deriv_mul v .time θ x (hd θ x (ha θ)) (hd θ x (he θ)),
      haD, hw X, hw Y]
    dsimp only [B, joinedCoreSymmetricRemainder, W, D, XU, YU, Pi.mul_apply, Pi.add_apply,
      Pi.sub_apply]
    ring
  have hc {F : CField[p]} (hf : ContDiff ℝ 1 (joinedCoreLift F 0)) :=
    continuous_uncurry_of_joinedCoreLift hf.continuous
  have hcd (Z : JoinedCoreDirection) {F : CField[p]} (hf : ContDiff ℝ 1 (joinedCoreLift F 0)) :=
    continuous_uncurry_of_joinedCoreLift
      (contDiff_joinedCoreLift_deriv (n := 0) v Z 0 hf).continuous
  have hL : Integrable (fun q : CTorus[p] × Space ↦ e q.1 q.2 *
      (joinedCoreDeriv v X YU q.1 q.2 + joinedCoreDeriv v Y XU q.1 q.2) * W q.1 q.2) ν :=
    core_integrable μ
      (F := fun θ x ↦ e θ x * (joinedCoreDeriv v X YU θ x + joinedCoreDeriv v Y XU θ x) * W θ x)
      (((hc (he 0)).mul ((hcd X (hY 0)).add (hcd Y (hX 0)))).mul (hc (hW 0)))
      (fun θ x hx ↦ by rw [hes θ x hx, zero_mul, zero_mul])
  let C : CTorus[p] × Space → ℝ := uncurry (joinedCoreDeriv v X CX) +
    uncurry (joinedCoreDeriv v Y CY) - uncurry (D CT)
  have hCi : Integrable C ν := (hix.add hiy).sub hit
  have hBeq : uncurry B = (fun q : CTorus[p] × Space ↦ e q.1 q.2 *
      (joinedCoreDeriv v X YU q.1 q.2 + joinedCoreDeriv v Y XU q.1 q.2) * W q.1 q.2) - C := by
    funext q
    exact (eq_sub_of_add_eq' (hpoint q.1 q.2).symm)
  have hBi : Integrable (uncurry B) ν := hBeq ▸ hL.sub hCi
  calc
    _ = ∫ q, C q + uncurry B q ∂ν := integral_congr_ae (Eventually.of_forall fun q ↦ hpoint q.1 q.2)
    _ = _ := by
      rw [integral_add hCi hBi]
      have hCzero : (∫ q, C q ∂ν) = 0 := by
        change (∫ q, ((uncurry (joinedCoreDeriv v X CX) +
          uncurry (joinedCoreDeriv v Y CY)) q - uncurry (D CT) q) ∂ν) = 0
        rw [integral_sub (hix.add hiy) hit]
        change (∫ q, uncurry (joinedCoreDeriv v X CX) q + uncurry (joinedCoreDeriv v Y CY) q ∂ν) -
          (∫ q, uncurry (D CT) q ∂ν) = 0
        rw [integral_add hix hiy]
        dsimp only [uncurry, ν, D]
        rw [core_integral_deriv_zero μ v X hCX hsX, core_integral_deriv_zero μ v Y hCY hsY,
          core_integral_deriv_zero μ v .time hCT hsT]
        norm_num
      rw [hCzero, zero_add]
      rfl


/-- The nondivergence-form physical principal tensor in the boost and
longitudinal frame. All ordered entries, including mixed entries, are retained. -/
@[expose] noncomputable def joinedCorePrincipal {p : ℝ} {ι : Type*} [Fintype ι]
    (v : ℝ × ℝ) (Y : ι → JoinedCoreDirection) (e : ι → ι → CField[p])
    (U : CField[p]) : CField[p] :=
  fun θ x ↦ ∑ i, ∑ j, e i j θ x *
    joinedCoreDeriv v (Y i) (joinedCoreDeriv v (Y j) U) θ x

/-- The actual principal source is supported where the tensor is supported,
before applying the exterior average. -/
theorem joinedCorePrincipal_eq_zero_off_ball {p : ℝ} {ι : Type*} [Fintype ι]
    (v : ℝ × ℝ) (Y : ι → JoinedCoreDirection) {e : ι → ι → CField[p]}
    (U : CField[p]) {R : ℝ}
    (hes : ∀ i j θ x, x ∉ hyperbolicChartClosedBall 0 R → e i j θ x = 0)
    (θ : CTorus[p]) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) :
    joinedCorePrincipal v Y e U θ x = 0 := by
  simp [joinedCorePrincipal, hes _ _ _ _ hx]

/-- The principal source has joint continuity on the physical chart for a
continuous tensor and twice differentiable lifted field. -/
theorem continuous_joinedCorePrincipal {p : ℝ} {ι : Type*} [Fintype ι]
    (v : ℝ × ℝ) (Y : ι → JoinedCoreDirection) {e : ι → ι → CField[p]}
    {U : CField[p]} (he : ∀ i j, Continuous (uncurry (e i j)))
    (hU : ContDiff ℝ 2 (joinedCoreLift U 0)) :
    Continuous (uncurry (joinedCorePrincipal v Y e U)) := by
  unfold joinedCorePrincipal uncurry
  apply continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))
  exact (he i j).mul (continuous_uncurry_of_joinedCoreLift
    (contDiff_joinedCoreLift_deriv (n := 0) v (Y i) 0
      (contDiff_joinedCoreLift_deriv (n := 1) v (Y j) 0 hU)).continuous)

/-- All second derivatives of the averaged field cancel from the integrated
symmetric principal pairing. The remaining expression is a sum of
first-order products over the complete tensor. -/
theorem integral_joinedCore_symmetric_principal_eq {p : ℝ} [Fact (0 < p)]
    {ι : Type*} [Fintype ι] (μ : Measure (CTorus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (v : ℝ × ℝ) (Y : ι → JoinedCoreDirection) {R : ℝ}
    {e : ι → ι → CField[p]} {a U r : CField[p]}
    (he : ∀ i j θ, ContDiff ℝ 1 (joinedCoreLift (e i j) θ))
    (hsym : ∀ i j, e i j = e j i)
    (ha : ∀ θ, ContDiff ℝ 1 (joinedCoreLift a θ))
    (hU : ∀ θ, ContDiff ℝ 2 (joinedCoreLift U θ))
    (hr : ∀ θ, ContDiff ℝ 1 (joinedCoreLift r θ))
    (haD : ∀ θ x, joinedCoreDeriv v .time a θ x = 0)
    (hes : ∀ i j θ x, x ∉ hyperbolicChartClosedBall 0 R → e i j θ x = 0) :
    let ν := μ.prod hyperbolicChartVolume
    let W := a * (joinedCoreDeriv v .time U - U) + r
    (∫ q, joinedCorePrincipal v Y e U q.1 q.2 * W q.1 q.2 ∂ν) =
      (∑ i, ∑ j, ∫ q, joinedCoreSymmetricRemainder v (Y i) (Y j) (e i j) a U r q.1 q.2 ∂ν) / 2 := by
  intro ν W
  let V := CTorus[p] × Space
  let H (i j : ι) (q : V) := e i j q.1 q.2 *
    joinedCoreDeriv v (Y i) (joinedCoreDeriv v (Y j) U) q.1 q.2 * W q.1 q.2
  have hW : Continuous (uncurry W) := continuous_uncurry_of_joinedCoreLift
    (((ha 0).mul
      ((contDiff_joinedCoreLift_deriv (n := 1) v .time 0 (hU 0)).sub
        ((hU 0).of_le (by norm_num)))).add (hr 0)).continuous
  have hH (i j : ι) : Integrable (H i j) ν :=
    core_integrable μ
      (F := fun θ x ↦ e i j θ x * joinedCoreDeriv v (Y i) (joinedCoreDeriv v (Y j) U) θ x * W θ x)
      (((continuous_uncurry_of_joinedCoreLift (he i j 0).continuous).mul
        (continuous_uncurry_of_joinedCoreLift (contDiff_joinedCoreLift_deriv (n := 0) v (Y i) 0
          (contDiff_joinedCoreLift_deriv (n := 1) v (Y j) 0 (hU 0))).continuous)).mul hW)
      (fun θ x hx ↦ by rw [hes i j θ x hx, zero_mul, zero_mul])
  have hPair (i j : ι) :
      (∫ q, joinedCoreSymmetricRemainder v (Y i) (Y j) (e i j) a U r q.1 q.2 ∂ν) =
        (∫ q, H i j q ∂ν) + ∫ q, H j i q ∂ν := by
    rw [← integral_joinedCore_symmetric_entry_eq μ v (Y i) (Y j)
      (he i j) ha hU hr haD (hes i j), ← integral_add (hH i j) (hH j i)]
    apply integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only [H]
    rw [← hsym i j]
    ring
  have hsum : (∫ q, joinedCorePrincipal v Y e U q.1 q.2 * W q.1 q.2 ∂ν) =
      ∑ i, ∑ j, ∫ q, H i j q ∂ν := by
    have hfun : (fun q : V ↦ joinedCorePrincipal v Y e U q.1 q.2 * W q.1 q.2) =
        fun q ↦ ∑ i, ∑ j, H i j q := by
      funext q
      simp only [joinedCorePrincipal, Finset.sum_mul, H]
    rw [hfun]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hH i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ ↦ hH i j)
  rw [hsum]
  simp_rw [hPair, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ ∫ q, H j i q ∂ν)]
  ring

/-- A strict clock gap for the unaveraged physical partition persists for
all sufficiently small widths, with the enlarged support inside the native ball. -/
theorem exists_joinedCore_clock_gap_width {R₀ R rc ε : ℝ} (hR : R₀ < R)
    {clock : ℝ → ℝ} (hc : ContinuousAt clock R₀)
    (hgap : clock R₀ - rc < -2 * Real.log ε⁻¹ ^ 2) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀,
      R₀ + τ ≤ R ∧ clock (R₀ + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2 := by
  have hadd : ContinuousAt (fun t : ℝ ↦ R₀ + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hcomp : ContinuousAt clock ((fun t : ℝ ↦ R₀ + t) 0) := by simpa only [add_zero]
  have h₁ : ContinuousAt (fun t : ℝ ↦ clock (R₀ + t) - rc) 0 :=
    (hcomp.comp hadd).sub continuousAt_const
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, clock (R₀ + t) - rc < -2 * Real.log ε⁻¹ ^ 2 :=
    h₁.eventually (Iio_mem_nhds (by simpa only [add_zero] using hgap))
  obtain ⟨d, hd, hp⟩ := Metric.eventually_nhds_iff.mp h₂
  refine ⟨min d (R - R₀), lt_min hd (sub_pos.mpr hR), fun τ ht ↦ ⟨?_, ?_⟩⟩
  · exact (lt_sub_iff_add_lt'.mp (ht.2.trans_le (min_le_right _ _))).le
  · have hdist : dist τ 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    exact (hp hdist).le

/-- The exterior average spreads the tensor source by at most one width and
the radial interface multiplier vanishes wherever that averaged source
can contribute. This uses the clock gap, including the width of the exterior average. -/
theorem joinedCorePrincipal_exterior_localization {p : ℝ} [Fact (0 < p)]
    {ι : Type*} [Fintype ι] (v w : ℝ × ℝ) (Y : ι → JoinedCoreDirection)
    {e : ι → ι → CField[p]} {U : CField[p]} (he : ∀ i j, Continuous (uncurry (e i j)))
    (hU : ContDiff ℝ 2 (joinedCoreLift U 0))
    {R τ ε P rc : ℝ} (hτ : 0 < τ) {ρ : Space → ℝ} (hρ : Continuous ρ)
    {φ : ℝ → ℝ} (hcut : ∀ s ≥ 1, φ s = 0) (k : AcousticAverageProfile) (η : ℝ)
    (hes : ∀ i j θ x, x ∉ hyperbolicChartClosedBall 0 R → e i j θ x = 0)
    (hlog : 0 < Real.log ε⁻¹ ^ 2) {clock : ℝ → ℝ} (hclock : Monotone clock)
    (hgap : clock (R + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ρc : Space → ℝ) (jet : CField[p]) (θ : CTorus[p]) (x : Space) :
    let S := joinedCorePrincipal v Y e U
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η
    (x ∉ hyperbolicChartClosedBall 0 (R + τ) → A S θ x = 0) ∧
      (ballRadialMultiplier ε P (ρc x) rc (clock (hyperbolicChartDist x 0)) * jet θ x) *
        A S θ x = 0 := by
  intro S A
  have hc := continuous_joinedCorePrincipal v Y he hU
  have hs := joinedCorePrincipal_eq_zero_off_ball v Y U hes
  exact ⟨joinedHyperbolicDensityConjugate_eq_zero_outside hρ hcut hτ k v w η hc hs θ,
    joined_ball_sandwich_radial_test_eq_zero hρ hcut hτ k v w η hlog hclock hgap ρc
      hc (fun θ x hx ↦ by by_contra hn; exact hx (hs θ x hn)) θ x⟩


private theorem abs_core_remainder_scalar_le {δ M a e et ex ey ax ay u d b x y rx ry : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (he : |e| ≤ δ) (ht : |et| ≤ δ) (hex : |ex| ≤ δ) (hey : |ey| ≤ δ)
    (ha : |a| ≤ M) (hax : |ax| ≤ M) (hay : |ay| ≤ M) :
    |(a * et + 2 * a * e) * x * y -
      y * (ex * (a * (d - u) + b) + e * (ax * (d - u) + rx)) -
      x * (ey * (a * (d - u) + b) + e * (ay * (d - u) + ry))| ≤
        δ * (11 * M + 4) * (u^2 + d^2 + x^2 + y^2 + b^2 + rx^2 + ry^2) := by
  let S := u^2 + d^2 + x^2 + y^2 + b^2 + rx^2 + ry^2
  let N := Real.sqrt S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hn : N ^ 2 = S := Real.sq_sqrt hS
  have hn' (z : ℝ) (hz : z^2 ≤ S) : |z| ≤ N :=
    (sq_le_sq₀ (abs_nonneg _) hN).mp (by rw [sq_abs, hn]; exact hz)
  have hu : |u| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg d, sq_nonneg x, sq_nonneg y, sq_nonneg b, sq_nonneg rx, sq_nonneg ry])
  have hd : |d| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg x, sq_nonneg y, sq_nonneg b, sq_nonneg rx, sq_nonneg ry])
  have hx : |x| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg d, sq_nonneg y, sq_nonneg b, sq_nonneg rx, sq_nonneg ry])
  have hy : |y| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg d, sq_nonneg x, sq_nonneg b, sq_nonneg rx, sq_nonneg ry])
  have hb : |b| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg d, sq_nonneg x, sq_nonneg y, sq_nonneg rx, sq_nonneg ry])
  have hrx : |rx| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg d, sq_nonneg x, sq_nonneg y, sq_nonneg b, sq_nonneg ry])
  have hry : |ry| ≤ N := hn' _ (by dsimp [S]; nlinarith only [sq_nonneg u, sq_nonneg d, sq_nonneg x, sq_nonneg y, sq_nonneg b, sq_nonneg rx])
  have hdu : |d - u| ≤ 2 * N := by
    rw [sub_eq_add_neg, two_mul]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hd hu)
  have hf (c z : ℝ) (hc : |c| ≤ M) (hz : |z| ≤ N) :
      |c * (d - u) + z| ≤ (2 * M + 1) * N := by
    calc
      _ ≤ |c * (d - u)| + |z| := abs_add_le _ _
      _ ≤ M * (2 * N) + N := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hc hdu (abs_nonneg _) hM) hz
      _ = _ := by ring
  have hc : |a * et + 2 * a * e| ≤ 3 * M * δ := by
    calc
      _ ≤ |a * et| + |2 * a * e| := abs_add_le _ _
      _ ≤ M * δ + (2 * M) * δ := by
        simp only [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        gcongr
      _ = _ := by ring
  have hg (s c z t : ℝ) (hs : |s| ≤ δ) (hc' : |c| ≤ M) (hz : |z| ≤ N)
      (ht' : |t| ≤ N) :
      |t * (s * (a * (d - u) + b) + e * (c * (d - u) + z))| ≤
        (2 * δ * (2 * M + 1)) * N ^ 2 := by
    have hsum : |s * (a * (d - u) + b) + e * (c * (d - u) + z)| ≤
        δ * ((2 * M + 1) * N) + δ * ((2 * M + 1) * N) := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hs (hf a b ha hb) (abs_nonneg _) hδ)
        (mul_le_mul he (hf c z hc' hz) (abs_nonneg _) hδ)
    rw [abs_mul]
    exact (mul_le_mul ht' hsum (abs_nonneg _) hN).trans_eq (by ring)
  have hlead : |(a * et + 2 * a * e) * x * y| ≤ (3 * M * δ) * N ^ 2 := by
    simp only [abs_mul, pow_two, ← mul_assoc]
    gcongr
  have habs (s t : ℝ) : |s - t| ≤ |s| + |t| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le s (-t)
  calc
    _ ≤ (|(a * et + 2 * a * e) * x * y| +
        |y * (ex * (a * (d - u) + b) + e * (ax * (d - u) + rx))|) +
        |x * (ey * (a * (d - u) + b) + e * (ay * (d - u) + ry))| :=
      (habs _ _).trans (add_le_add (habs _ _) le_rfl)
    _ ≤ ((3 * M * δ) * N^2 + (2 * δ * (2 * M + 1)) * N^2) +
        (2 * δ * (2 * M + 1)) * N^2 :=
      add_le_add (add_le_add hlead (hg ex ax rx y hex hax hrx hy)) (hg ey ay ry x hey hay hry hx)
    _ = _ := by rw [hn]; ring

private theorem integral_sq_le_of_eLpNorm {V : Type*} [MeasurableSpace V]
    {ν : Measure V} {F : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hn : eLpNorm F 2 ν ≤ ENNReal.ofReal C) :
    Integrable (fun q ↦ F q ^ 2) ν ∧ (∫ q, F q ^ 2 ∂ν) ≤ C ^ 2 := by
  have hmem : MemLp F 2 ν :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hn.trans_lt ENNReal.ofReal_lt_top)
  have hi : Integrable (fun q ↦ F q ^ 2) ν := by
    simpa only [pow_two, Pi.mul_def] using hmem.integrable_mul hmem
  refine ⟨hi, ?_⟩
  have hinner : (∫ q, F q ^ 2 ∂ν) = ⟪hmem.toLp F, hmem.toLp F⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with q hq
    simp [hq, pow_two]
  rw [hinner, real_inner_self_eq_norm_sq, Lp.norm_toLp]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg hC).mpr
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hC))

private theorem abs_integral_joinedCore_remainder_le {p : ℝ} {V : Measure (CTorus[p] × Space)}
    (v : ℝ × ℝ) (X Y : JoinedCoreDirection) (e a U r : CField[p])
    {δ M C : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (he : ∀ θ x, |e θ x| ≤ δ)
    (heD : ∀ Z ∈ [JoinedCoreDirection.time, X, Y], ∀ θ x,
      |joinedCoreDeriv v Z e θ x| ≤ δ)
    (ha : ∀ θ x, |a θ x| ≤ M)
    (haD : ∀ Z ∈ [X, Y], ∀ θ x, |joinedCoreDeriv v Z a θ x| ≤ M)
    (hn : ∀ F ∈ [U, joinedCoreDeriv v .time U, joinedCoreDeriv v X U, joinedCoreDeriv v Y U,
      r, joinedCoreDeriv v X r, joinedCoreDeriv v Y r],
      eLpNorm (uncurry F) 2 V ≤ ENNReal.ofReal C) :
    |∫ q, joinedCoreSymmetricRemainder v X Y e a U r q.1 q.2 ∂V| ≤
      δ * (11 * M + 4) * (7 * C ^ 2) := by
  let S (q : CTorus[p] × Space) := (U q.1 q.2)^2 + (joinedCoreDeriv v .time U q.1 q.2)^2 +
    (joinedCoreDeriv v X U q.1 q.2)^2 + (joinedCoreDeriv v Y U q.1 q.2)^2 + (r q.1 q.2)^2 +
    (joinedCoreDeriv v X r q.1 q.2)^2 + (joinedCoreDeriv v Y r q.1 q.2)^2
  let B := joinedCoreSymmetricRemainder v X Y e a U r
  have hslot F h := integral_sq_le_of_eLpNorm (ν := V) hC (hn F h)
  obtain ⟨h1i, h1⟩ := hslot U (by simp)
  obtain ⟨h2i, h2⟩ := hslot (joinedCoreDeriv v .time U) (by simp)
  obtain ⟨h3i, h3⟩ := hslot (joinedCoreDeriv v X U) (by simp)
  obtain ⟨h4i, h4⟩ := hslot (joinedCoreDeriv v Y U) (by simp)
  obtain ⟨h5i, h5⟩ := hslot r (by simp)
  obtain ⟨h6i, h6⟩ := hslot (joinedCoreDeriv v X r) (by simp)
  obtain ⟨h7i, h7⟩ := hslot (joinedCoreDeriv v Y r) (by simp)
  simp only [uncurry] at h1i h2i h3i h4i h5i h6i h7i h1 h2 h3 h4 h5 h6 h7
  have hSi : Integrable S V := (((((h1i.add h2i).add h3i).add h4i).add h5i).add h6i).add h7i
  have hS : (∫ q, S q ∂V) ≤ 7 * C^2 := by
    dsimp only [S]
    have h17 := integral_add (((((h1i.add h2i).add h3i).add h4i).add h5i).add h6i) h7i
    have h16 := integral_add ((((h1i.add h2i).add h3i).add h4i).add h5i) h6i
    have h15 := integral_add (((h1i.add h2i).add h3i).add h4i) h5i
    have h14 := integral_add ((h1i.add h2i).add h3i) h4i
    have h13 := integral_add (h1i.add h2i) h3i
    have h12 := integral_add h1i h2i
    simp only [Pi.add_apply] at h17 h16 h15 h14 h13
    rw [h17, h16, h15, h14, h13, h12]
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  have hpoint (q : CTorus[p] × Space) : |B q.1 q.2| ≤ δ * (11 * M + 4) * S q :=
    abs_core_remainder_scalar_le hδ hM (he _ _) (heD .time (by simp) _ _)
      (heD X (by simp) _ _) (heD Y (by simp) _ _) (ha _ _) (haD X (by simp) _ _) (haD Y (by simp) _ _)
  calc
    _ ≤ ∫ q, |B q.1 q.2| ∂V := abs_integral_le_integral_abs
    _ ≤ ∫ q, δ * (11 * M + 4) * S q ∂V :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hSi.const_mul _) (Eventually.of_forall hpoint)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hS (by positivity)


/-- The principal pairing is bounded by first-order slots of the two fields
and their correction. The constant is explicit and contains no inverse
averaging width. -/
theorem abs_integral_joinedCore_symmetric_principal_le {p : ℝ} [Fact (0 < p)]
    {ι : Type*} [Fintype ι] (μ : Measure (CTorus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (v : ℝ × ℝ) (Y : ι → JoinedCoreDirection) {R : ℝ}
    {e : ι → ι → CField[p]} {a U r : CField[p]}
    (he : ∀ i j θ, ContDiff ℝ 1 (joinedCoreLift (e i j) θ))
    (hsym : ∀ i j, e i j = e j i)
    (ha : ∀ θ, ContDiff ℝ 1 (joinedCoreLift a θ))
    (hU : ∀ θ, ContDiff ℝ 2 (joinedCoreLift U θ))
    (hr : ∀ θ, ContDiff ℝ 1 (joinedCoreLift r θ))
    (haD : ∀ θ x, joinedCoreDeriv v .time a θ x = 0)
    (hes : ∀ i j θ x, x ∉ hyperbolicChartClosedBall 0 R → e i j θ x = 0)
    {δ M C : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (he₀ : ∀ i j θ x, |e i j θ x| ≤ δ)
    (heD : ∀ i j θ x, |joinedCoreDeriv v .time (e i j) θ x| ≤ δ)
    (heY : ∀ i j l θ x, |joinedCoreDeriv v (Y l) (e i j) θ x| ≤ δ)
    (ha₀ : ∀ θ x, |a θ x| ≤ M)
    (haY : ∀ i θ x, |joinedCoreDeriv v (Y i) a θ x| ≤ M)
    (hU₀ : eLpNorm (uncurry U) 2 (μ.prod hyperbolicChartVolume) ≤ ENNReal.ofReal C)
    (hUD : eLpNorm (uncurry (joinedCoreDeriv v .time U)) 2
      (μ.prod hyperbolicChartVolume) ≤ ENNReal.ofReal C)
    (hUY : ∀ i, eLpNorm (uncurry (joinedCoreDeriv v (Y i) U)) 2
      (μ.prod hyperbolicChartVolume) ≤ ENNReal.ofReal C)
    (hr₀ : eLpNorm (uncurry r) 2 (μ.prod hyperbolicChartVolume) ≤ ENNReal.ofReal C)
    (hrY : ∀ i, eLpNorm (uncurry (joinedCoreDeriv v (Y i) r)) 2
      (μ.prod hyperbolicChartVolume) ≤ ENNReal.ofReal C) :
    let ν := μ.prod hyperbolicChartVolume
    let W := a * (joinedCoreDeriv v .time U - U) + r
    |∫ q, joinedCorePrincipal v Y e U q.1 q.2 * W q.1 q.2 ∂ν| ≤
      (Fintype.card ι : ℝ)^2 * (δ * (11 * M + 4) * 7 / 2) * C^2 := by
  intro ν W
  rw [integral_joinedCore_symmetric_principal_eq μ v Y he hsym ha hU hr haD hes,
    abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have h (i j : ι) : |∫ q, joinedCoreSymmetricRemainder v (Y i) (Y j) (e i j) a U r q.1 q.2 ∂ν| ≤
      δ * (11 * M + 4) * (7 * C ^ 2) := by
    apply abs_integral_joinedCore_remainder_le v (Y i) (Y j) (e i j) a U r hδ hM hC (he₀ i j)
    · intro Z hZ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl | rfl
      · exact heD i j
      · exact heY i j i
      · exact heY i j j
    · exact ha₀
    · intro Z hZ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl
      · exact haY i
      · exact haY j
    · intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hU₀
      · exact hUD
      · exact hUY i
      · exact hUY j
      · exact hr₀
      · exact hrY i
      · exact hrY j
  refine (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h i j)))
    (zero_le_two : (0 : ℝ) ≤ 2)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Commute the actual density-conjugated average with the physical time
generator on the twice differentiable lifted core. -/
theorem joinedCoreDeriv_time_conjugate {p : ℝ} [Fact (0 < p)]
    {ρ : Space → ℝ} (hρ : Continuous ρ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcut : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f df : CField[p]} (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hjet : ∀ θ x, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) x) (df θ x) 0)
    (hU : ∀ θ, ContDiff ℝ 1
      (joinedCoreLift (joinedHyperbolicDensityConjugate ρ φ τ k v w η f) θ)) :
    joinedCoreDeriv v .time (joinedHyperbolicDensityConjugate ρ φ τ k v w η f) =
      joinedHyperbolicDensityConjugate ρ φ τ k v w η df := by
  funext θ x
  have h := hasDerivAt_joinedCoreDeriv_time v θ x 0 (hU θ)
  have he : acousticAngleStep p v 0 = (0 : CTorus[p]) := by
    simp only [acousticAngleStep, zero_mul, AddCircle.coe_zero, Prod.zero_eq_mk]
  rw [he, add_zero] at h
  exact h.unique (hasDerivAt_joinedHyperbolicDensityConjugate_angle hρ hφ hcut hτ
    k v w v η hf hdf hjet θ x)

/-- The actual adjoint-test correction for the physical density in the
pairing. It includes both reciprocal conjugation and the multiplier
commutator when the radial prefactor varies. -/
@[expose] noncomputable def joinedCoreAdjointTestDefect {p : ℝ}
    (ρ : Space → ℝ) (φ : ℝ → ℝ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ) (a f df : CField[p]) : CField[p] :=
  joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η (a * (df - f)) -
    a * (joinedHyperbolicDensityConjugate ρ φ τ k v w η df -
      joinedHyperbolicDensityConjugate ρ φ τ k v w η f)


private theorem core_eLpNorm_mul_le {V : Type*} [MeasurableSpace V] (μ : Measure V)
    {a f : V → ℝ} (ha : Measurable a) (hf : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hab : ∀ x, |a x| ≤ M) :
    eLpNorm (a * f) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  have h := eLpNorm_mono (μ := μ) (p := 2) ((ha.mul hf).aestronglyMeasurable)
    (g := M • f) (fun x ↦ by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hab x) (abs_nonneg _))
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM] at h

private theorem core_eLpNorm_le_add_of_sub {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (F G : V → ℝ) : eLpNorm F 2 μ ≤ eLpNorm G 2 μ + eLpNorm (F - G) 2 μ := by
  have h : G + (F - G) = F := by abel
  simpa only [h] using eLpNorm_add_le (f := G) (g := F - G) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- The symmetric principal part of the actual conjugated sandwich takes
half the interior margin from native physical energy and first-order
bounds on the boost slots and the adjoint-test correction. The radial
interface multiplier is included and vanishes by the exterior support gap. -/
theorem abs_integral_joinedCore_principal_sandwich_le_half {p : ℝ} [Fact (0 < p)]
    {ι : Type*} [Fintype ι] (μ : Measure (CTorus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    (Y : ι → JoinedCoreDirection) {e : ι → ι → CField[p]} {a f df : CField[p]}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hjet : ∀ θ x, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) x) (df θ x) 0)
    {R₀ R : ℝ} (hR : R₀ + τ ≤ R)
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hdfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    (hes : ∀ i j θ x, x ∉ hyperbolicChartClosedBall 0 R₀ → e i j θ x = 0)
    (he : ∀ i j θ, ContDiff ℝ 1 (joinedCoreLift (e i j) θ))
    (hsym : ∀ i j, e i j = e j i)
    (ha : ∀ θ, ContDiff ℝ 1 (joinedCoreLift a θ))
    (haD : ∀ θ x, joinedCoreDeriv v .time a θ x = 0)
    {δ M J K margin interior : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hK : 2 * Real.sqrt J ≤ K) (hKr : 8 * M * Real.sqrt J ≤ K)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * hyperbolicBallRho ε N ψ ystar x)
    (he₀ : ∀ i j θ x, |e i j θ x| ≤ δ)
    (heD : ∀ i j θ x, |joinedCoreDeriv v .time (e i j) θ x| ≤ δ)
    (heY : ∀ i j l θ x, |joinedCoreDeriv v (Y l) (e i j) θ x| ≤ δ)
    (ha₀ : ∀ θ x, |a θ x| ≤ M)
    (haY : ∀ i θ x, |joinedCoreDeriv v (Y i) a θ x| ≤ M)
    {P rc : ℝ} (hlog : 0 < Real.log ε⁻¹ ^ 2)
    {clock : ℝ → ℝ} (hclock : Monotone clock)
    (hgap : clock (R₀ + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ρc : Space → ℝ) (jet : CField[p]) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let V := μ.prod hyperbolicChartVolume
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η
    let U := A f
    let r := joinedCoreAdjointTestDefect ρ φ τ k v w η a f df
    let E := joinedBallChartEnergy μ R ρ f df
    (∀ θ, ContDiff ℝ 2 (joinedCoreLift U θ)) →
    (∀ θ, ContDiff ℝ 1 (joinedCoreLift r θ)) →
    (∀ i u, Y i = .boost u →
      eLpNorm (uncurry (joinedCoreDeriv v (Y i) U)) 2 V ≤ ENNReal.ofReal K * E) →
    (∀ i, eLpNorm (uncurry (joinedCoreDeriv v (Y i) r)) 2 V ≤ ENNReal.ofReal K * E) →
    E ≠ ⊤ → margin * E.toReal ^ 2 ≤ interior →
    (Fintype.card ι : ℝ)^2 * (δ * (11 * M + 4) * 7 / 2) * K^2 ≤ margin / 2 →
    let S := joinedCorePrincipal v Y e U
    |∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R,
      A S q.1 q.2 * (a q.1 q.2 * (df q.1 q.2 - f q.1 q.2) +
        ballRadialMultiplier ε P (ρc q.2) rc (clock (hyperbolicChartDist q.2 0)) * jet q.1 q.2)
      ∂V| ≤ interior / 2 := by
  intro ρ V A U r E hU hr hb hrY hE hinterior hsmall S
  let C := K * E.toReal
  let g := a * (df - f)
  let W := a * (joinedCoreDeriv v .time U - U) + r
  have hK₀ : 0 ≤ K := (mul_nonneg zero_le_two (Real.sqrt_nonneg _)).trans hK
  have hC : 0 ≤ C := mul_nonneg hK₀ ENNReal.toReal_nonneg
  have hCeq : ENNReal.ofReal C = ENNReal.ofReal K * E := by
    rw [ENNReal.ofReal_mul hK₀, ENNReal.ofReal_toReal hE]
  have hUD := joinedCoreDeriv_time_conjugate hρ.continuous hφ hcut hτ k v w η
    hf hdf hjet (fun θ ↦ (hU θ).of_le (by norm_num))
  have hW : W = joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η g := by
    change a * (joinedCoreDeriv v .time U - U) + r = _
    rw [show joinedCoreDeriv v .time U = A df from hUD]
    unfold r joinedCoreAdjointTestDefect
    abel
  have hec (i j : ι) := continuous_uncurry_of_joinedCoreLift (he i j 0).continuous
  have hSc : Continuous (uncurry S) := continuous_joinedCorePrincipal v Y hec (hU 0)
  have hSs (θ x) (hx : x ∉ hyperbolicChartClosedBall 0 R) : S θ x = 0 :=
    joinedCorePrincipal_eq_zero_off_ball v Y U hes θ x (fun hm ↦ hx
      (show hyperbolicChartDist x 0 ≤ R from
        (show hyperbolicChartDist x 0 ≤ R₀ from hm).trans (le_add_of_nonneg_right hτ.le |>.trans hR)))
  have hg : Continuous (uncurry g) :=
    (continuous_uncurry_of_joinedCoreLift (ha 0).continuous).mul (hdf.sub hf)
  have hgs (θ x) (hx : x ∉ hyperbolicChartClosedBall 0 R) : g θ x = 0 := by
    simp [g, hfs θ x hx, hdfs θ x hx]
  have hpair :
      (∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R, A S q.1 q.2 *
        (g q.1 q.2 +
          ballRadialMultiplier ε P (ρc q.2) rc (clock (hyperbolicChartDist q.2 0)) * jet q.1 q.2)
        ∂V) = ∫ q, S q.1 q.2 * W q.1 q.2 ∂V := by
    calc
      _ = ∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R, A S q.1 q.2 * g q.1 q.2 ∂V := by
        apply integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        have hz := (joinedCorePrincipal_exterior_localization (P := P) v w Y hec (hU 0) hτ
          hρ.continuous hcut k η hes hlog hclock hgap ρc jet q.1 q.2).2
        rw [mul_add, mul_comm (A S q.1 q.2) (_ * jet q.1 q.2), hz, add_zero]
      _ = ∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R, W q.1 q.2 * S q.1 q.2 ∂V := by
        rw [hW]
        exact integral_joinedBallChart_conjugate_adjoint μ hρ.continuous
          (hyperbolicBallRho_pos ε N hψ ystar) hφ τ k v w η hSc hg hSs hgs
      _ = _ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · simp only [mul_comm]
        · intro q hq
          rw [hSs q.1 q.2 (fun hx ↦ hq ⟨mem_univ _, hx⟩), mul_zero]
  have htd (θ x) := hasDerivAt_joinedCoreDeriv_time v θ x 0 ((hU θ).of_le (by norm_num))
  have hstep : acousticAngleStep p v 0 = (0 : CTorus[p]) := by
    simp only [acousticAngleStep, zero_mul, AddCircle.coe_zero, Prod.zero_eq_mk]
  have hd (q : CTorus[p] × Space) :
      deriv (fun t ↦ U (q.1 + acousticAngleStep p v t) q.2) 0 =
        joinedCoreDeriv v .time U q.1 q.2 := by
    simpa only [hstep, add_zero] using (htd q.1 q.2).deriv
  obtain ⟨hu, hdu⟩ := eLpNorm_joinedBallChart_averaged_field_time_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hf hdf hjet hfs hdfs hJ hlo
  have hEbound : 2 * (ENNReal.ofReal (Real.sqrt J) * E) ≤ ENNReal.ofReal C := by
    rw [hCeq, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl
  have hU₀ : eLpNorm (uncurry U) 2 V ≤ ENNReal.ofReal C := hu.trans hEbound
  have hUtime : eLpNorm (uncurry (joinedCoreDeriv v .time U)) 2 V ≤ ENNReal.ofReal C := by
    have htime : eLpNorm (fun q ↦ deriv (fun t ↦ U (q.1 + acousticAngleStep p v t) q.2) 0)
        2 V ≤ 2 * (ENNReal.ofReal (Real.sqrt J) * E) := hdu
    simp_rw [hd] at htime
    exact htime.trans hEbound
  have hF₀ : eLpNorm (uncurry U) 2 V ≤ 2 * (ENNReal.ofReal (Real.sqrt J) * E) := hu
  have hFt : eLpNorm (uncurry (A df)) 2 V ≤ 2 * (ENNReal.ofReal (Real.sqrt J) * E) := by
    have htime : eLpNorm (fun q ↦ deriv (fun t ↦ U (q.1 + acousticAngleStep p v t) q.2) 0)
        2 V ≤ 2 * (ENNReal.ofReal (Real.sqrt J) * E) := hdu
    simp_rw [hd, show joinedCoreDeriv v .time U = A df from hUD] at htime
    exact htime
  have hminv : eLpNorm (uncurry (joinedHyperbolicDensityConjugate
      (fun x ↦ (ρ x)⁻¹) φ τ k v w η g)) 2 V ≤ 2 * eLpNorm (uncurry g) 2 V := by
    let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ
      (joinedHyperbolicKernelMass φ τ) k v w η
    have hq := eLpNorm_joinedHyperbolicTorusAverage_le μ k v w η hφ hcut hφ₀ hφpos hτ hg
    have ha' := eLpNorm_joinedHyperbolicDensityConjugate_inv_sub_le μ k v w η ε N hψ ystar
      hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hg (isCompact_hyperbolicChartClosedBall 0 R) hgs
    have hcoef : ENNReal.ofReal (B * (τ * Real.cosh 2)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hscale
    refine (core_eLpNorm_le_add_of_sub V _ (uncurry (Q g))).trans ?_
    exact (add_le_add hq (ha'.trans (mul_le_of_le_one_left' hcoef))).trans_eq (two_mul _).symm
  have hgm : eLpNorm (uncurry g) 2 V ≤
      ENNReal.ofReal M * (2 * (ENNReal.ofReal (Real.sqrt J) * E)) := by
    obtain ⟨_, _, htest⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
      hf.measurable hdf.measurable hfs hdfs hJ hlo
    exact (core_eLpNorm_mul_le V (continuous_uncurry_of_joinedCoreLift (ha 0).continuous).measurable
      (hdf.sub hf).measurable hM (fun q ↦ ha₀ q.1 q.2)).trans (mul_le_mul' le_rfl htest)
  have haU : eLpNorm (uncurry (a * (A df - U))) 2 V ≤
      ENNReal.ofReal M * (4 * (ENNReal.ofReal (Real.sqrt J) * E)) := by
    have hpos := hyperbolicBallRho_pos ε N hψ ystar
    have hc := (continuous_joinedHyperbolicDensityConjugate_of_support hρ.continuous hpos
      hφ τ k v w η hdf hdfs).sub (continuous_uncurry_of_joinedCoreLift (hU 0).continuous)
    refine (core_eLpNorm_mul_le V (continuous_uncurry_of_joinedCoreLift (ha 0).continuous).measurable
      hc.measurable hM (fun q ↦ ha₀ q.1 q.2)).trans (mul_le_mul' le_rfl ?_)
    exact (eLpNorm_sub_le (f := uncurry (A df)) (g := uncurry U) (by norm_num)).trans
      ((add_le_add hFt hF₀).trans_eq (by rw [← two_mul, ← mul_assoc]; norm_num))
  have hr₀ : eLpNorm (uncurry r) 2 V ≤ ENNReal.ofReal K * E := by
    calc
      _ ≤ eLpNorm (uncurry (joinedHyperbolicDensityConjugate
          (fun x ↦ (ρ x)⁻¹) φ τ k v w η g)) 2 V +
          eLpNorm (uncurry (a * (A df - U))) 2 V := eLpNorm_sub_le (by norm_num)
      _ ≤ 2 * (ENNReal.ofReal M * (2 * (ENNReal.ofReal (Real.sqrt J) * E))) +
          ENNReal.ofReal M * (4 * (ENNReal.ofReal (Real.sqrt J) * E)) :=
        add_le_add (hminv.trans (mul_le_mul' le_rfl hgm)) haU
      _ = ENNReal.ofReal (8 * M * Real.sqrt J) * E := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hM),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat,
          show (8 : ℝ≥0∞) = 4 + 4 by norm_num, add_mul, add_mul, add_mul]
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
        congr 1 <;> ac_rfl
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hKr) le_rfl
  have hUy (i : ι) : eLpNorm (uncurry (joinedCoreDeriv v (Y i) U)) 2 V ≤ ENNReal.ofReal C := by
    cases h : Y i with
    | time => exact hUtime
    | boost u => simpa only [h] using (hb i u h).trans_eq hCeq.symm
  change |∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R, A S q.1 q.2 * (g q.1 q.2 +
    ballRadialMultiplier ε P (ρc q.2) rc (clock (hyperbolicChartDist q.2 0)) * jet q.1 q.2)
    ∂V| ≤ _
  rw [hpair]
  have hbound := abs_integral_joinedCore_symmetric_principal_le μ v Y he hsym ha hU hr haD hes
    hδ hM hC he₀ heD heY ha₀ haY hU₀ hUtime hUy (hr₀.trans_eq hCeq.symm)
    (fun i ↦ (hrY i).trans_eq hCeq.symm)
  refine joined_weighted_pairing_half_margin (sq_nonneg E.toReal) ?_ hinterior hsmall
  refine hbound.trans_eq ?_
  dsimp only [C]
  ring


private theorem contDiff_core_boost :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ joinedHyperboloidBoost q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : Space × Space ↦
      ⟪q.1, q.2⟫_ℝ / (1 + joinedHyperboloidTime q.2) - joinedHyperboloidTime q.1) :=
    (((contDiff_fst.inner ℝ contDiff_snd).div
      (contDiff_const.add (contDiff_core_time.comp contDiff_snd))
      (fun q ↦ by
        change 1 + joinedHyperboloidTime q.2 ≠ 0
        unfold joinedHyperboloidTime
        positivity))).sub
      (contDiff_core_time.comp contDiff_fst)
  exact contDiff_fst.add (hc.smul contDiff_snd)

/-- Rewrite a global boost-orbit derivative as the principal spatial slot. -/
theorem deriv_joinedCore_boost_orbit {p : ℝ} (v : ℝ × ℝ) (u : Space)
    {F : CField[p]} (θ : CTorus[p]) (x : Space)
    (hF : ContDiff ℝ 1 (joinedCoreLift F θ)) :
    deriv (fun t : ℝ ↦ F θ (joinedHyperboloidBoost x (t • (-u)))) 0 =
      joinedCoreDeriv v (.boost u) F θ x := by
  have he : joinedHyperboloidBoost x ((0 : ℝ) • (-u)) = x := by simp [joinedHyperboloidBoost]
  rw [joinedCoreDeriv_boost_eq v u θ x ((hF.differentiable (by norm_num)) _)]
  exact (((core_contDiff_slice hF).differentiable (by norm_num) x).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (hasDerivAt_joinedHyperboloidBoost_orbit_zero x u) he.symm).deriv

/-- The native energy estimate for the weighted boost slot applies to the
principal spatial generator on the full chart. The support enlarges by one
width, so the pointwise inverse-density bounds are only used on that ball. -/
theorem eLpNorm_joinedCore_weighted_boost_le {p : ℝ} [Fact (0 < p)]
    (μ : Measure (CTorus[p])) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ)
    (u : Space) {R : ℝ} {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {f df : CField[p]} (hf : ∀ θ, ContDiff ℝ 1 (joinedCoreLift f θ))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hU : ∀ θ, ContDiff ℝ 1
      (joinedCoreLift (joinedHyperbolicDensityConjugate ρ φ τ k v w η f) θ))
    {J K L M N : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    (hhi : ∀ x ∈ hyperbolicChartClosedBall 0 R, Real.sqrt (ρ x) ≤ K)
    (hgrad : ∀ x ∈ hyperbolicChartClosedBall 0 R,
      |fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x (joinedHyperboloidTime x • u)| ≤ L)
    (hinv : ∀ x ∈ hyperbolicChartClosedBall 0 (R + τ), (Real.sqrt (ρ x))⁻¹ ≤ M)
    (hinvgrad : ∀ x ∈ hyperbolicChartClosedBall 0 (R + τ),
      |fderiv ℝ (fun y ↦ (Real.sqrt (ρ y))⁻¹) x (joinedHyperboloidTime x • u)| ≤ N) :
    eLpNorm (uncurry (joinedCoreDeriv v (.boost u)
      (joinedHyperbolicDensityConjugate ρ φ τ k v w η f))) 2 (μ.prod hyperbolicChartVolume) ≤
      (ENNReal.ofReal N * ENNReal.ofReal (K * Real.sqrt J) +
        ENNReal.ofReal M * ENNReal.ofReal ((L + K * (Real.cosh R * ‖u‖)) * Real.sqrt J)) *
          joinedBallChartEnergy μ R ρ f df := by
  let U := joinedHyperbolicDensityConjugate ρ φ τ k v w η f
  let F (θ : CTorus[p]) (y : Space) := Real.sqrt (ρ y) * f θ y
  let o (x : Space) (t : ℝ) := joinedHyperboloidBoost x (t • (-u))
  let T := CTorus[p] × Space
  let V := μ.prod hyperbolicChartVolume
  let S : Set T := univ ×ˢ hyperbolicChartClosedBall 0 (R + τ)
  let G (θ : CTorus[p]) (y : Space) := fderiv ℝ (joinedCoreLift F θ) (0, y)
  let g (t : ℝ) (θ : CTorus[p]) (x : Space) := G θ (o x t) (0, deriv (o x) t)
  have hF (θ : CTorus[p]) : ContDiff ℝ 1 (joinedCoreLift F θ) :=
    (((hρ.sqrt fun x ↦ (hpos x).ne').comp contDiff_snd).mul (hf θ))
  have hG : Continuous (uncurry G) := by
    apply core_quotient.continuous_comp_iff.mp
    have he (z : Point) :
        G ((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p)) z.2 =
          fderiv ℝ (joinedCoreLift F 0) z := by
      dsimp only [G]
      rw [show ((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p)) =
        (0 : CTorus[p]) + ((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p)) from (zero_add _).symm]
      rw [core_lift_shift, fderiv_comp_add_left]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    have heq : uncurry G ∘ (fun z : Point ↦
        (((↑z.1.1 : AddCircle p), (↑z.1.2 : AddCircle p)), z.2)) =
        fderiv ℝ (joinedCoreLift F 0) := funext he
    rw [heq]
    exact (hF 0).continuous_fderiv (by norm_num)
  have ho : ContDiff ℝ 1 (fun q : ℝ × Space ↦ o q.2 q.1) :=
    (contDiff_core_boost.of_le (by norm_num)).comp
      (contDiff_snd.prodMk (contDiff_fst.smul contDiff_const))
  have hDo : Continuous (fun q : ℝ × Space ↦ deriv (o q.2) q.1) := by
    have heq (q : ℝ × Space) :
        deriv (o q.2) q.1 = fderiv ℝ (fun z : ℝ × Space ↦ o z.2 z.1) q (1, 0) := by
      exact (((ho.differentiable (by norm_num) q).hasFDerivAt).comp_hasDerivAt_of_eq
        (x := q.1) (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
        (Prod.eta q)).deriv
    simp_rw [heq]
    exact (ho.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgo : Continuous (fun q : ℝ × T ↦ g q.1 q.2.1 q.2.2) :=
    (hG.comp ((continuous_fst.comp continuous_snd).prodMk
      (ho.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).clm_apply
      (continuous_const.prodMk (hDo.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))
  have hjet (t : ℝ) (θ : CTorus[p]) (x : Space) :
      HasDerivAt (fun s ↦ Real.sqrt (ρ (o x s)) * f θ (o x s)) (g t θ x) t := by
    have hOx : DifferentiableAt ℝ (o x) t :=
      ((ho.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t)
    have hg' := (((hF θ).differentiable (by norm_num) (0, o x t)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (x := t)
        (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ × ℝ)) hOx.hasDerivAt) rfl)
    simpa only [Function.comp_def, core_lift_at_zero] using hg'
  have hf' := continuous_uncurry_of_joinedCoreLift (hf 0).continuous
  have h := eLpNorm_joinedBallChart_weighted_average_boost_le μ k v w η hφ hcut hφ₀ hφpos hτ
    u hρ hpos (df := df) hf'
    (fun θ x ↦ (core_contDiff_slice (hf θ)).differentiable (by norm_num) x)
    hgo hjet hs hJ hK hL hM hN hlo hhi hgrad hinv hinvgrad
  have hcomp (q : T) := deriv_joinedCore_boost_orbit v u q.1 q.2 (hU q.1)
  simp_rw [hcomp] at h
  have hz := joinedHyperbolicDensityConjugate_eq_zero_outside hρ.continuous hcut hτ
    k v w η hf' hs
  have hind : S.indicator (uncurry (joinedCoreDeriv v (.boost u) U)) =
      uncurry (joinedCoreDeriv v (.boost u) U) := by
    funext q
    by_cases hq : q ∈ S
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      exact (core_deriv_zero_off_ball v (.boost u) (fun θ x hx ↦ hz θ hx) q.1 q.2
        (fun hx ↦ hq ⟨mem_univ _, hx⟩)).symm
  rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict
    ((MeasurableSet.univ.prod (measurableSet_hyperbolicChartClosedBall 0 (R + τ))).nullMeasurableSet)]
  exact h


/-- A positive spatial test density converts the reciprocal conjugation
of its product into a second forward conjugation, with effective
density equal to the square of the test density divided by the field density. -/
theorem joinedHyperbolicDensityConjugate_inv_mul_eq {p : ℝ}
    {ρ b : Space → ℝ} (hρ : ∀ x, 0 < ρ x) (hb : ∀ x, 0 < b x)
    (φ : ℝ → ℝ) (τ : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (g : CField[p]) (θ : CTorus[p]) (x : Space) :
    joinedHyperbolicDensityConjugate (fun y ↦ (ρ y)⁻¹) φ τ k v w η
        (fun a y ↦ b y * g a y) θ x =
      b x * joinedHyperbolicDensityConjugate (fun y ↦ b y ^ 2 / ρ y) φ τ k v w η g θ x := by
  have hs (y : Space) : Real.sqrt (b y ^ 2 / ρ y) = b y * (Real.sqrt (ρ y))⁻¹ := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hb y).le, div_eq_mul_inv]
  unfold joinedHyperbolicDensityConjugate
  simp only [Real.sqrt_inv, inv_inv, hs]
  have hi : (fun a y ↦ (Real.sqrt (ρ y))⁻¹ * (b y * g a y)) =
      fun a y ↦ (b y * (Real.sqrt (ρ y))⁻¹) * g a y := by
    funext a y
    ring
  rw [hi]
  rw [← mul_assoc]
  have ht : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr (hρ x)).ne'
  congr 1
  field_simp [(hb x).ne', ht]

private theorem core_average_sub {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ}
    (hρ : Continuous ρ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {R : ℝ} {f g : CField[p]} (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hgs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → g θ x = 0) :
    joinedHyperbolicDensityConjugate ρ φ τ k v w η (f - g) =
      joinedHyperbolicDensityConjugate ρ φ τ k v w η f -
        joinedHyperbolicDensityConjugate ρ φ τ k v w η g := by
  funext θ x
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x
  let T (F : CField[p]) (y : Space) := ∫ a, Real.sqrt (ρ y) * F (θ + a) y ∂ν
  have hweighted (F : CField[p]) (hF : Continuous (uncurry F)) :
      Continuous (uncurry (fun a y ↦ Real.sqrt (ρ y) * F a y)) :=
    (hρ.sqrt.comp continuous_snd).mul hF
  have hI (F : CField[p]) (hF : Continuous (uncurry F))
      (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) :
      Integrable (fun y ↦ K y * T F y) hyperbolicChartVolume := by
    have hc : Continuous (T F) :=
      continuous_compact_integral ((hweighted F hF).comp
        ((continuous_const.add continuous_snd).prodMk continuous_fst))
    have hK : Continuous K := by
      unfold K joinedHyperbolicKernel
      exact (hφ.continuous.comp ((contDiff_joinedHyperbolicSqDistance.continuous.comp
        (continuous_const.prodMk continuous_id)).div_const _)).div_const _
    exact (hK.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_hyperbolicChartClosedBall 0 R)
      (fun y hy ↦ by simp only [Pi.mul_apply, T, hs _ _ hy, mul_zero, integral_zero]))
  have hsub (y : Space) : T (f - g) y = T f y - T g y := by
    have hi (F : CField[p]) (hc : Continuous (uncurry F)) :
        Integrable (fun a ↦ Real.sqrt (ρ y) * F (θ + a) y) ν :=
      ((hweighted F hc).comp ((continuous_const.add continuous_id).prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [T, Pi.sub_apply]
    simpa only [mul_sub] using (integral_sub (hi f hf) (hi g hg))
  unfold joinedHyperbolicDensityConjugate
  rw [Pi.sub_apply, Pi.sub_apply,
    joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ (hweighted (f - g) (hf.sub hg)),
    joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ (hweighted f hf),
    joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ (hweighted g hg)]
  change (Real.sqrt (ρ x))⁻¹ * (∫ y, K y * T (f - g) y ∂hyperbolicChartVolume) =
    (Real.sqrt (ρ x))⁻¹ * (∫ y, K y * T f y ∂hyperbolicChartVolume) -
      (Real.sqrt (ρ x))⁻¹ * (∫ y, K y * T g y ∂hyperbolicChartVolume)
  simp_rw [hsub, mul_sub, integral_sub (hI f hf hfs) (hI g hg hgs)]
  ring

/-- Exact density reduction for the full adjoint-test correction with a
positive spatial multiplier. This includes the multiplier commutator in
the change from the actual energy density to the effective density. -/
theorem joinedCoreAdjointTestDefect_eq_density_change {p : ℝ} [Fact (0 < p)]
    {ρ b : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (hb : ∀ x, 0 < b x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ)
    {R : ℝ} {f df : CField[p]} (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hdfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    (θ : CTorus[p]) (x : Space) :
    joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ y ↦ b y) f df θ x =
      b x * (joinedHyperbolicDensityConjugate (fun y ↦ b y^2 / ρ y) φ τ k v w η (df - f) θ x -
        joinedHyperbolicDensityConjugate ρ φ τ k v w η (df - f) θ x) := by
  unfold joinedCoreAdjointTestDefect
  rw [Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
    ← core_average_sub hρ hφ τ k v w η hdf hf hdfs hfs]
  change joinedHyperbolicDensityConjugate (fun y ↦ (ρ y)⁻¹) φ τ k v w η
      (fun a y ↦ b y * (df - f) a y) θ x - _ = _
  rw [joinedHyperbolicDensityConjugate_inv_mul_eq hpos hb, mul_sub]

end NLW
