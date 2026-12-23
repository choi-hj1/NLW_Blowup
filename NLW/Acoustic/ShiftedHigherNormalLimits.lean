module

public import NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Cauchy.Sphere
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Ring

/-! # Normal differentiation of the shifted acoustic limit

Finite-section tests identify the closed transverse generators. The normal
integral identity gives the normal derivative on the entire interval.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology

local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

local notation "orbit" => fun J i s =>
  shiftedAcousticPullback (shiftedAcousticTangentialPhase i s)
    (shiftedAcousticTangentialRotation J i s)

private theorem rot_plane_add_apply (i j : Fin 3) (hij : i ≠ j) (r s : ℝ) (x : Space) :
    rotPlane i j hij (r + s) x = rotPlane i j hij r (rotPlane i j hij s x) := by
  apply PiLp.ext
  intro k
  simp only [rot_plane_apply, ite_eq_right hij, ite_eq_right hij.symm, Real.sin_add, Real.cos_add]
  split_ifs <;> ring

private theorem shifted_orbit_add (J : ℝ) (i : Letter) (r s : ℝ) (x : SectionL2) :
    orbit J i (r + s) x = orbit J i r (orbit J i s x) := by
  let θ := shiftedAcousticTangentialPhase i
  let Q := shiftedAcousticTangentialRotation J i
  have hθ : θ (r + s) = θ r + θ s := by
    cases i with
    | inl i =>
      simp only [θ, shiftedAcousticTangentialPhase, outerPhaseShift, mul_add, AddCircle.coe_add,
        Prod.mk_add_mk]
    | inr i => simp [θ, shiftedAcousticTangentialPhase]
  have hQ (y : Space) : Q (r + s) y = Q s (Q r y) := by
    cases i with
    | inl i => rfl
    | inr i =>
      change rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * (r + s)) y = _
      rw [add_comm r s, mul_add]
      exact rot_plane_add_apply _ _ _ _ _ _
  let F (z : ℝ) := torusSphereTransform (θ z) (Q z)
  let hF (z : ℝ) := measurePreserving_torusSphereTransform (θ z) (Q z)
  have he (y : OuterTorus × UnitSphere) : F (r + s) y = F s (F r y) := by
    apply Prod.ext
    · change y.1 + θ (r + s) = (y.1 + θ r) + θ s
      rw [hθ, add_assoc]
    · exact Subtype.ext (hQ y.2)
  apply PiLp.ext
  intro j
  let v := x j
  let v' := torusSpherePullback (θ s) (Q s) v
  change torusSpherePullback (θ (r + s)) (Q (r + s)) v =
    torusSpherePullback (θ r) (Q r) v'
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (hF (r + s)),
    Lp.coeFn_compMeasurePreserving v' (hF r), (hF r).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving v (hF s))] with y h₁ h₂ h₃
  change (Lp.compMeasurePreserving (F (r + s)) (hF (r + s)) v) y =
    (Lp.compMeasurePreserving (F r) (hF r) v') y
  rw [h₁, h₂]
  change v (F (r + s) y) = v' (F r y)
  exact (congrArg (v : _ → ℝ) (he y)).trans h₃.symm

private noncomputable def shiftedOrbitLinearIsometry (J : ℝ) (i : Letter) (s : ℝ) :
    SectionL2 →ₗᵢ[ℝ] SectionL2 where
  toFun := orbit J i s
  map_add' x y := PiLp.ext fun j => (torusSpherePullback _ _).map_add (x j) (y j)
  map_smul' c x := PiLp.ext fun j => (torusSpherePullback _ _).map_smul c (x j)
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      change ‖torusSpherePullback _ _ (x j)‖ ^ 2 = _
      rw [LinearIsometry.norm_map]

private theorem shifted_orbit_hasDerivAt {J : ℝ} {i : Letter} {x y : SectionL2}
    (h : HasShiftedAcousticTangentialDeriv J i x y) (s : ℝ) :
    HasDerivAt (fun r => orbit J i r x) (orbit J i s y) s := by
  have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have hy : HasDerivAt (fun r => orbit J i (r - s) x) y s := by
    have hy₀ : HasDerivAt (fun r => orbit J i r x) y (s - s) := by rwa [sub_self]
    simpa only [Function.comp_def, one_smul] using hy₀.scomp_of_eq s hsub rfl
  have hd := (shiftedOrbitLinearIsometry J i s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hy
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro r
  change orbit J i r x = orbit J i s (orbit J i (r - s) x)
  rw [← shifted_orbit_add, add_sub_cancel]

/-- The skew identity against finite trial sections identifies the strong
transverse derivative of the section. -/
theorem hasShiftedAcousticTangentialDeriv_of_trial_pairing
    {J : ℝ} {i : Letter} {x y : SectionL2}
    (h : ∀ M (φ : shiftedAcousticTrial M), inner ℝ y (φ : SectionL2) =
        -inner ℝ x (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2)) :
    HasShiftedAcousticTangentialDeriv J i x y := by
  let P (M : ℕ) := (shiftedAcousticTrial M).starProjection
  have he (M : ℕ) : (shiftedAcousticTrialTangentialDeriv M J i
      ((shiftedAcousticTrial M).orthogonalProjectionOnto x) : SectionL2) = P M y := by
    apply (Submodule.eq_starProjection_of_mem_of_inner_eq_zero _ _).symm
    · exact Submodule.coe_mem _
    · intro v hv
      let φ : shiftedAcousticTrial M := ⟨v, hv⟩
      rw [inner_sub_left, sub_eq_zero]
      have hx := (shiftedAcousticTrial M).starProjection_inner_eq_zero x
        (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2) (Submodule.coe_mem _)
      rw [inner_sub_left, sub_eq_zero] at hx
      exact (h M φ).trans ((congrArg Neg.neg hx).trans
        (inner_shiftedAcousticTrialTangentialDeriv_eq_neg M J i
          ((shiftedAcousticTrial M).orthogonalProjectionOnto x) φ).symm)
  have hd (M : ℕ) (s : ℝ) :
      HasDerivAt (fun r => orbit J i r (P M x)) (orbit J i s (P M y)) s := by
    rw [← he M]
    exact shifted_orbit_hasDerivAt (hasShiftedAcousticTangentialDeriv_trial M J i _) s
  have hu (u : SectionL2) :
      TendstoUniformlyOn (fun M r => orbit J i r (P M u)) (fun r => orbit J i r u)
        atTop (univ : Set ℝ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_shiftedAcousticTrial_starProjection u) ε hε]
      with M hM r _
    change dist (shiftedOrbitLinearIsometry J i r u)
      (shiftedOrbitLinearIsometry J i r (P M u)) < ε
    rw [(shiftedOrbitLinearIsometry J i r).isometry.dist_eq, dist_comm]
    exact hM
  have hd₀ := hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (hu y).tendstoLocallyUniformlyOn (Eventually.of_forall fun M s _ => hd M s)
    (fun s hs => (hu x).tendsto_at hs) (mem_univ 0)
  change HasDerivAt (fun s => orbit J i s x) y 0
  have hzero : orbit J i 0 y = y := shifted_pullback_zero J i y
  rwa [hzero] at hd₀

/-- A normal integral identity on a closed interval supplies a strong
within derivative at both endpoints as well as in the interior. -/
theorem hasDerivWithinAt_of_shifted_normal_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {U V : ℝ → E}
    (hV : ContinuousOn V (Icc a b))
    (hUV : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt U (V t) (Icc a b) t := by
  have hab := ht.1.trans ht.2
  let W (z : ℝ) := V (Set.projIcc a b hab z)
  have hc : Continuous W := hV.comp_continuous (continuous_subtypeVal.comp
    (continuous_projIcc (a := a) (b := b) (h := hab))) fun z => (Set.projIcc a b hab z).property
  have hW : EqOn W V (Icc a b) := fun z hz => by simp only [W, Set.projIcc_of_mem hab hz]
  have hi : IntervalIntegrable W volume a t := hc.intervalIntegrable a t
  have hm : StronglyMeasurableAtFilter W (𝓝 t) volume :=
    hc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ t)
  have hd := ((intervalIntegral.integral_hasDerivAt_right hi hm hc.continuousAt).const_add
    (U a)).hasDerivWithinAt (s := Icc a b)
  rw [hW ht] at hd
  have he : EqOn U (fun z => U a + ∫ x in a..z, W x) (Icc a b) := by
    intro z hz
    rw [hUV a ⟨le_rfl, hab⟩ z hz]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hz.1] at hx
    exact (hW ⟨hx.1, hx.2.trans hz.2⟩).symm
  exact hd.congr he (he ht)


/-- A tangential derivative commutes with the normal integral identity. The
two transverse domain conditions concern the actual section and its
normal derivative, and the identity holds even at the interval endpoints. -/
theorem shifted_tangential_normal_integral
    {a b J : ℝ} {i : Letter} {U V X Y : ℝ → SectionL2}
    (hV : ContinuousOn V (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hU : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, U t = U r + ∫ z in r..t, V z)
    (hX : ∀ t ∈ Icc a b, HasShiftedAcousticTangentialDeriv J i (U t) (X t))
    (hD : ∀ t ∈ Icc a b, HasShiftedAcousticTangentialDeriv J i (V t) (Y t))
    {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
    X t = X r + ∫ z in r..t, Y z := by
  have hsub : uIcc r t ⊆ Icc a b := fun _ hz =>
    ⟨(le_min hr.1 ht.1).trans hz.1, hz.2.trans (max_le hr.2 ht.2)⟩
  have hi : IntervalIntegrable V volume r t := (hV.mono hsub).intervalIntegrable
  have hj : IntervalIntegrable Y volume r t := (hY.mono hsub).intervalIntegrable
  let P (N : ℕ) := (shiftedAcousticTrial N).starProjection
  let L (N : ℕ) : SectionL2 →L[ℝ] SectionL2 :=
    (shiftedAcousticTrial N).subtypeL.comp
      ((shiftedAcousticTrialTangentialDeriv N J i).comp
        (shiftedAcousticTrial N).orthogonalProjectionOnto)
  have hL (N : ℕ) (z : ℝ) (hz : z ∈ Icc a b) :
      L N (U z) = P N (X z) ∧ L N (V z) = P N (Y z) :=
    ⟨shifted_trial_deriv_projection (hX z hz) N,
      shifted_trial_deriv_projection (hD z hz) N⟩
  have hp (N : ℕ) : P N (X t) = P N (X r) + P N (∫ z in r..t, Y z) := by
    rw [← (hL N t ht).1, ← (hL N r hr).1, hU r hr t ht, map_add,
      ← (L N).intervalIntegral_comp_comm hi, ← (P N).intervalIntegral_comp_comm hj]
    congr 1
    exact intervalIntegral.integral_congr fun z hz => (hL N z (hsub hz)).2
  exact tendsto_nhds_unique (tendsto_shiftedAcousticTrial_starProjection (X t))
    (((tendsto_shiftedAcousticTrial_starProjection (X r)).add
      (tendsto_shiftedAcousticTrial_starProjection (∫ z in r..t, Y z))).congr fun N => (hp N).symm)

/-- Commutation of one normal derivative with a transverse generator in its
strong domain on a closed interval. -/
theorem hasDerivWithinAt_shifted_tangential_of_normal
    {a b J : ℝ} {i : Letter} {U V X Y : ℝ → SectionL2}
    (hV : ContinuousOn V (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t)
    (hX : ∀ t ∈ Icc a b, HasShiftedAcousticTangentialDeriv J i (U t) (X t))
    (hD : ∀ t ∈ Icc a b, HasShiftedAcousticTangentialDeriv J i (V t) (Y t))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt X (Y t) (Icc a b) t := by
  have hUV (r : ℝ) (hr : r ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b) :
      U s = U r + ∫ z in r..s, V z := by
    have hsub : uIcc r s ⊆ Icc a b := fun _ hz =>
      ⟨(le_min hr.1 hs.1).trans hz.1, hz.2.trans (max_le hr.2 hs.2)⟩
    have hc : ContinuousOn U (Icc a b) := fun z hz => (hU z hz).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc.mono hsub)
      (fun z hz => (hU z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt
        (Icc_mem_nhds ((le_min hr.1 hs.1).trans_lt hz.1)
          (hz.2.trans_le (max_le hr.2 hs.2))) |>.hasDerivWithinAt)
      ((hV.mono hsub).intervalIntegrable)
    rw [h]
    abel
  exact hasDerivWithinAt_of_shifted_normal_integral hY
    (fun r hr s hs => shifted_tangential_normal_integral hV hY hUV hX hD hr hs) ht


private inductive ShiftedNormalExpression where
  | field (w : List Letter)
  | source (n : ℕ) (w : List Letter)
  | add (left right : ShiftedNormalExpression)
  | apply (j : Option (Fin 4)) (n : ℕ) (w : List Letter) (arg : ShiftedNormalExpression)

namespace ShiftedNormalExpression

private def order : ShiftedNormalExpression → ℕ
  | .field w => w.length
  | .source n w => n + w.length
  | .add f g => max f.order g.order
  | .apply _ n w f => max (n + w.length) f.order

private noncomputable def eval
    (A : Option (Fin 4) → ℕ → List Letter → ℝ → SectionL2 →L[ℝ] SectionL2)
    (f : ℕ → List Letter → ℝ → SectionL2) (U : List Letter → ℝ → SectionL2) :
    ShiftedNormalExpression → ℝ → SectionL2
  | .field w => U w
  | .source n w => f n w
  | .add x y => fun t => x.eval A f U t + y.eval A f U t
  | .apply j n w x => fun t => A j n w t (x.eval A f U t)

private def tangential (i : Letter) : ShiftedNormalExpression → ShiftedNormalExpression
  | .field w => .field (i :: w)
  | .source n w => .source n (i :: w)
  | .add f g => .add (f.tangential i) (g.tangential i)
  | .apply j n w f =>
    .add (.apply j n (i :: w) f) (.apply j n w (f.tangential i))

private def tangentialWord (w : List Letter) (e : ShiftedNormalExpression) :
    ShiftedNormalExpression :=
  w.foldr tangential e

private def rhs : ShiftedNormalExpression :=
  .add (.source 0 []) (.add (.apply none 0 [] (.field []))
    (.add (.apply (some 0) 0 [] (.field [shiftedAcousticFluxDirection 0]))
      (.add (.apply (some 1) 0 [] (.field [shiftedAcousticFluxDirection 1]))
        (.add (.apply (some 2) 0 [] (.field [shiftedAcousticFluxDirection 2]))
          (.apply (some 3) 0 [] (.field [shiftedAcousticFluxDirection 3]))))))

private def normal : ShiftedNormalExpression → ShiftedNormalExpression
  | .field w => rhs.tangentialWord w
  | .source n w => .source (n + 1) w
  | .add f g => .add f.normal g.normal
  | .apply j n w f =>
    .add (.apply j (n + 1) w f) (.apply j n w f.normal)

private theorem rhs_order : rhs.order = 1 := rfl

private theorem order_tangential_le (i : Letter) (e : ShiftedNormalExpression) :
    (e.tangential i).order ≤ e.order + 1 := by
  induction e with
  | field w => rfl
  | source n w => simp [tangential, order, Nat.add_assoc]
  | add f g hf hg =>
    exact max_le ((hf.trans (Nat.add_le_add_right (le_max_left _ _) _)))
      ((hg.trans (Nat.add_le_add_right (le_max_right _ _) _)))
  | apply j n w f hf =>
    simp only [tangential, order, List.length_cons]
    omega

private theorem order_tangentialWord_le (w : List Letter) (e : ShiftedNormalExpression) :
    (e.tangentialWord w).order ≤ e.order + w.length := by
  induction w with
  | nil => simp [tangentialWord]
  | cons i w ih =>
    exact (order_tangential_le i (e.tangentialWord w)).trans
      (Nat.add_le_add_right ih 1)

private theorem order_normal_le (e : ShiftedNormalExpression) :
    e.normal.order ≤ e.order + 1 := by
  induction e with
  | field w =>
    simpa only [normal, order, rhs_order, Nat.add_comm 1] using order_tangentialWord_le w rhs
  | source n w => simp [normal, order, Nat.add_right_comm]
  | add f g hf hg =>
    exact max_le (hf.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (hg.trans (Nat.add_le_add_right (le_max_right _ _) _))
  | apply j n w f hf =>
    simp only [normal, order]
    omega

variable {k : ℕ} {a b J B R : ℝ}
variable {A : Option (Fin 4) → ℕ → List Letter → ℝ → SectionL2 →L[ℝ] SectionL2}
variable {f : ℕ → List Letter → ℝ → SectionL2} {U : List Letter → ℝ → SectionL2}

private theorem continuousOn_eval (e : ShiftedNormalExpression) (he : e.order ≤ k)
    (hA : ∀ j n w, n + w.length ≤ k → ContinuousOn (A j n w) (Icc a b))
    (hf : ∀ n w, n + w.length ≤ k → ContinuousOn (f n w) (Icc a b))
    (hU : ∀ w, w.length ≤ k → ContinuousOn (U w) (Icc a b)) :
    ContinuousOn (e.eval A f U) (Icc a b) := by
  induction e with
  | field w => exact hU w he
  | source n w => exact hf n w he
  | add x y hx hy =>
    exact (hx ((le_max_left _ _).trans he)).add (hy ((le_max_right _ _).trans he))
  | apply j n w x hx =>
    exact (hA j n w ((le_max_left _ _).trans he)).clm_apply (hx ((le_max_right _ _).trans he))

private theorem hasShiftedAcousticTangentialDeriv_eval (e : ShiftedNormalExpression)
    (he : e.order < k) {t : ℝ} (i : Letter)
    (hA : ∀ j n w, n + w.length < k →
      HasShiftedCoefficientDeriv J i (A j n w t) (A j n (i :: w) t))
    (hf : ∀ n w, n + w.length < k →
      HasShiftedAcousticTangentialDeriv J i (f n w t) (f n (i :: w) t))
    (hU : ∀ w, w.length < k → HasShiftedAcousticTangentialDeriv J i (U w t) (U (i :: w) t)) :
    HasShiftedAcousticTangentialDeriv J i (e.eval A f U t) ((e.tangential i).eval A f U t) := by
  induction e with
  | field w => exact hU w he
  | source n w => exact hf n w he
  | add x y hx hy =>
    exact shifted_deriv_add (hx ((le_max_left _ _).trans_lt he))
      (hy ((le_max_right _ _).trans_lt he))
  | apply j n w x hx =>
    exact shifted_coeff_mul_deriv (hA j n w ((le_max_left _ _).trans_lt he))
      (hx ((le_max_right _ _).trans_lt he))

private theorem hasDerivWithinAt_eval (e : ShiftedNormalExpression) (he : e.order < k) {t : ℝ}
    (hA : ∀ j n w, n + w.length < k →
      HasDerivWithinAt (A j n w) (A j (n + 1) w t) (Icc a b) t)
    (hf : ∀ n w, n + w.length < k →
      HasDerivWithinAt (f n w) (f (n + 1) w t) (Icc a b) t)
    (hU : ∀ w, w.length < k → HasDerivWithinAt (U w)
      ((rhs.tangentialWord w).eval A f U t) (Icc a b) t) :
    HasDerivWithinAt (e.eval A f U) (e.normal.eval A f U t) (Icc a b) t := by
  induction e with
  | field w => exact hU w he
  | source n w => exact hf n w he
  | add x y hx hy =>
    exact (hx ((le_max_left _ _).trans_lt he)).add (hy ((le_max_right _ _).trans_lt he))
  | apply j n w x hx =>
    exact (hA j n w ((le_max_left _ _).trans_lt he)).clm_apply (hx ((le_max_right _ _).trans_lt he))

private def weight (B : ℝ) : ShiftedNormalExpression → ℝ
  | .field _ => 1
  | .source _ _ => 1
  | .add x y => x.weight B + y.weight B
  | .apply _ _ _ x => B * x.weight B

private theorem weight_nonneg (hB : 0 ≤ B) (e : ShiftedNormalExpression) : 0 ≤ e.weight B := by
  induction e with
  | field _ => exact zero_le_one
  | source _ _ => exact zero_le_one
  | add _ _ hx hy => exact add_nonneg hx hy
  | apply _ _ _ _ hx => exact mul_nonneg hB hx

private theorem norm_eval_le (hB : 0 ≤ B) (e : ShiftedNormalExpression) (he : e.order ≤ k) {t : ℝ}
    (hA : ∀ j n w, n + w.length ≤ k → ‖A j n w t‖ ≤ B)
    (hf : ∀ n w, n + w.length ≤ k → ‖f n w t‖ ≤ R)
    (hU : ∀ w, w.length ≤ k → ‖U w t‖ ≤ R) :
    ‖e.eval A f U t‖ ≤ e.weight B * R := by
  induction e with
  | field w => simpa only [eval, weight, one_mul] using hU w he
  | source n w => simpa only [eval, weight, one_mul] using hf n w he
  | add x y hx hy =>
    change ‖x.eval A f U t + y.eval A f U t‖ ≤ (x.weight B + y.weight B) * R
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx ((le_max_left _ _).trans he))
      (hy ((le_max_right _ _).trans he)))
  | apply j n w x hx =>
    change ‖A j n w t (x.eval A f U t)‖ ≤ (B * x.weight B) * R
    rw [mul_assoc]
    exact ((A j n w t).le_opNorm _).trans
      (mul_le_mul (hA j n w ((le_max_left _ _).trans he)) (hx ((le_max_right _ _).trans he))
        (norm_nonneg _) hB)

end ShiftedNormalExpression


open ShiftedNormalExpression in
private theorem eval_shifted_normal_rhs
    (A : Option (Fin 4) → ℕ → List Letter → ℝ → SectionL2 →L[ℝ] SectionL2)
    (f : ℕ → List Letter → ℝ → SectionL2) (U : List Letter → ℝ → SectionL2) (t : ℝ) :
    rhs.eval A f U t = A none 0 [] t (U [] t) +
      (∑ j : Fin 4, A (some j) 0 [] t (U [shiftedAcousticFluxDirection j] t)) + f 0 [] t := by
  rw [Fin.sum_univ_four]
  simp only [rhs, ShiftedNormalExpression.eval]
  abel

open ShiftedNormalExpression in
private def shiftedNormalJetExpression : ℕ → ShiftedNormalExpression
  | 0 => .field []
  | 1 => rhs
  | n + 2 => (shiftedNormalJetExpression (n + 1)).normal

open ShiftedNormalExpression in
private theorem shifted_normal_jet_order_le (n : ℕ) : (shiftedNormalJetExpression n).order ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      exact (order_normal_le (shiftedNormalJetExpression (n + 1))).trans (Nat.add_le_add_right ih 1)

private theorem exists_finset_shifted_words (k : ℕ) :
    ∃ s : Finset (List Letter), ∀ w : List Letter, w.length ≤ k → w ∈ s := by
  classical
  induction k with
  | zero =>
    exact ⟨{[]}, fun w hw => Finset.mem_singleton.mpr
      (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw))⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert [] (Finset.univ.biUnion fun i : Letter => s.image (List.cons i)), fun w hw => by
      cases w with
      | nil => exact Finset.mem_insert_self ..
      | cons i w =>
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hs w (Nat.le_of_succ_le_succ hw), rfl⟩⟩)⟩

open ShiftedNormalExpression in
/-- Recover bounded mixed jets of the actual acoustic section from the
mass-normalized first-order equation. The empty coefficient label denotes
the lower-order term. The other four labels denote the negative normalized
fluxes. The bound depends only on the order and the multiplier bound. -/
theorem exists_shifted_acoustic_mixed_normal_jets
    (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a b J R : ℝ}
        (A : Option (Fin 4) → ℕ → List Letter → ℝ → SectionL2 →L[ℝ] SectionL2)
        (f : ℕ → List Letter → ℝ → SectionL2) (U : List Letter → ℝ → SectionL2),
        (∀ j n w, n + w.length ≤ k → ContinuousOn (A j n w) (Icc a b)) →
        (∀ n w, n + w.length ≤ k → ContinuousOn (f n w) (Icc a b)) →
        (∀ w, w.length ≤ k → ContinuousOn (U w) (Icc a b)) →
        (∀ j n w, n + w.length < k → ∀ t ∈ Icc a b,
          HasDerivWithinAt (A j n w) (A j (n + 1) w t) (Icc a b) t ∧
          ∀ i, HasShiftedCoefficientDeriv J i (A j n w t) (A j n (i :: w) t)) →
        (∀ n w, n + w.length < k → ∀ t ∈ Icc a b,
          HasDerivWithinAt (f n w) (f (n + 1) w t) (Icc a b) t ∧
          ∀ i, HasShiftedAcousticTangentialDeriv J i (f n w t) (f n (i :: w) t)) →
        (∀ w, w.length < k → ∀ t ∈ Icc a b, ∀ i,
          HasShiftedAcousticTangentialDeriv J i (U w t) (U (i :: w) t)) →
        (∀ j n w, n + w.length ≤ k → ∀ t ∈ Icc a b, ‖A j n w t‖ ≤ B) →
        (∀ n w, n + w.length ≤ k → ∀ t ∈ Icc a b, ‖f n w t‖ ≤ R) →
        (∀ w, w.length ≤ k → ∀ t ∈ Icc a b, ‖U w t‖ ≤ R) →
        (∀ t ∈ Icc a b, HasDerivWithinAt (U [])
          (A none 0 [] t (U [] t) +
            (∑ j : Fin 4, A (some j) 0 [] t (U [shiftedAcousticFluxDirection j] t)) + f 0 [] t)
          (Icc a b) t) →
        ∃ F : ℕ → List Letter → ℝ → SectionL2, (∀ w, F 0 w = U w) ∧
          (∀ n w, n + w.length ≤ k → ContinuousOn (F n w) (Icc a b)) ∧
          (∀ n w, n + w.length ≤ k → ∀ t ∈ Icc a b, ‖F n w t‖ ≤ C * R) ∧
          (∀ n w, n + w.length < k → ∀ t ∈ Icc a b,
            HasDerivWithinAt (F n w) (F (n + 1) w t) (Icc a b) t ∧
            ∀ i, HasShiftedAcousticTangentialDeriv J i (F n w t) (F n (i :: w) t)) := by
  classical
  let e (n : ℕ) (w : List Letter) := (shiftedNormalJetExpression n).tangentialWord w
  have he (n : ℕ) (w : List Letter) : (e n w).order ≤ n + w.length :=
    (order_tangentialWord_le w _).trans (Nat.add_le_add_right (shifted_normal_jet_order_le n) _)
  obtain ⟨s, hs⟩ := exists_finset_shifted_words k
  let labels := (Finset.range (k + 1)).product s
  let C := ∑ p ∈ labels, (e p.1 p.2).weight B
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ => weight_nonneg hB (e p.1 p.2)
  refine ⟨C, hC, by
    intro a b J R A f U hcA hcf hcU hdA hdf hdU hbA hbf hbU hbase
    let F (n : ℕ) (w : List Letter) := (e n w).eval A f U
    have hzero (w : List Letter) : e 0 w = .field w := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        change (e 0 w).tangential i = _
        rw [ih]
        rfl
    have hFc (n : ℕ) (w : List Letter) (hw : n + w.length ≤ k) :
        ContinuousOn (F n w) (Icc a b) :=
      continuousOn_eval _ ((he n w).trans hw) hcA hcf hcU
    have hFt (n : ℕ) (w : List Letter) (hw : n + w.length < k) (t : ℝ) (ht : t ∈ Icc a b)
        (i : Letter) : HasShiftedAcousticTangentialDeriv J i (F n w t) (F n (i :: w) t) :=
      hasShiftedAcousticTangentialDeriv_eval _ ((he n w).trans_lt hw) i
        (fun j m p hp => (hdA j m p hp t ht).2 i)
        (fun m p hp => (hdf m p hp t ht).2 i) (fun p hp => hdU p hp t ht i)
    have hcommute (n : ℕ)
        (hroot : ∀ t ∈ Icc a b, HasDerivWithinAt (F n []) (F (n + 1) [] t) (Icc a b) t)
        (w : List Letter) (hw : n + w.length < k) (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (F n w) (F (n + 1) w t) (Icc a b) t := by
      induction w generalizing t with
      | nil => exact hroot t ht
      | cons i w ih =>
        simp only [List.length_cons] at hw
        exact hasDerivWithinAt_shifted_tangential_of_normal
          (hFc (n + 1) w (by omega)) (hFc (n + 1) (i :: w) (by simp only [List.length_cons]; omega))
          (fun x hx => ih (by omega) x hx) (fun x hx => hFt n w (by omega) x hx i)
          (fun x hx => hFt (n + 1) w (by omega) x hx i) ht
    have hfirst (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (F 0 []) (F 1 [] t) (Icc a b) t := by
      change HasDerivWithinAt (U []) (rhs.eval A f U t) (Icc a b) t
      rw [eval_shifted_normal_rhs]
      exact hbase t ht
    have hUn (w : List Letter) (hw : w.length < k) (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (U w) ((rhs.tangentialWord w).eval A f U t) (Icc a b) t := by
      have hh := hcommute 0 hfirst w (by simpa only [zero_add] using hw) t ht
      change HasDerivWithinAt ((e 0 w).eval A f U)
        ((rhs.tangentialWord w).eval A f U t) (Icc a b) t at hh
      simpa only [hzero, ShiftedNormalExpression.eval] using hh
    have hFn (n : ℕ) (w : List Letter) (hw : n + w.length < k) (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (F n w) (F (n + 1) w t) (Icc a b) t := by
      apply hcommute n
      · intro x hx
        cases n with
        | zero => exact hfirst x hx
        | succ m =>
          exact hasDerivWithinAt_eval _ ((shifted_normal_jet_order_le (m + 1)).trans_lt (by omega))
            (fun j l p hp => (hdA j l p hp x hx).1)
            (fun l p hp => (hdf l p hp x hx).1)
            (fun p hp => hUn p hp x hx)
      · exact hw
      · exact ht
    have hFb (n : ℕ) (w : List Letter) (hw : n + w.length ≤ k) (t : ℝ) (ht : t ∈ Icc a b) :
        ‖F n w t‖ ≤ C * R := by
      have hm : (n, w) ∈ labels :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hs w (by omega)⟩
      have hR : 0 ≤ R := (norm_nonneg _).trans (hbU [] (Nat.zero_le _) t ht)
      exact (norm_eval_le hB _ ((he n w).trans hw) (fun j l p hp => hbA j l p hp t ht)
        (fun l p hp => hbf l p hp t ht) (fun p hp => hbU p hp t ht)).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun p _ => weight_nonneg hB (e p.1 p.2)) hm) hR)
    exact ⟨F, fun w => by simp only [F, hzero, ShiftedNormalExpression.eval],
      hFc, hFb, fun n w hw t ht => ⟨hFn n w hw t ht, hFt n w hw t ht⟩⟩⟩


/-- Normalize the actual limit equation by a left inverse of the mass
multiplier. The resulting normal derivative is valid throughout the closed
interval, including its endpoints. -/
theorem hasDerivWithinAt_shifted_normal_of_unprojected_eq
    {a b : ℝ} {U V G : ℝ → SectionL2} {W : Fin 4 → ℝ → SectionL2}
    {M Q N : ℝ → SectionL2 →L[ℝ] SectionL2}
    {S : Fin 4 → ℝ → SectionL2 →L[ℝ] SectionL2} {t : ℝ}
    (hV : ContinuousOn V (Icc a b))
    (hUV : ∀ r ∈ Icc a b, ∀ z ∈ Icc a b, U z = U r + ∫ x in r..z, V x)
    (ht : t ∈ Icc a b) (hN : Function.LeftInverse (N t) (M t))
    (hEq : M t (V t) + (∑ j, S j t (W j t)) = Q t (U t) + G t) :
    HasDerivWithinAt U
      ((N t).comp (Q t) (U t) +
        (∑ j, (-(N t).comp (S j t)) (W j t)) + N t (G t)) (Icc a b) t := by
  have he := congrArg (N t) hEq
  simp only [map_add, map_sum] at he
  rw [hN (V t)] at he
  have hv : V t = (N t).comp (Q t) (U t) +
      (∑ j, (-(N t).comp (S j t)) (W j t)) + N t (G t) := by
    change V t = N t (Q t (U t)) +
      (∑ j, -N t (S j t (W j t))) + N t (G t)
    rw [Finset.sum_neg_distrib]
    calc
      V t = V t + (∑ j, N t (S j t (W j t))) - (∑ j, N t (S j t (W j t))) := by abel
      _ = _ := by rw [he]; abel
  exact hv ▸ hasDerivWithinAt_of_shifted_normal_integral hV hUV ht

/-- The closed-interval strong normal derivative gives the distributional
pairing and includes the endpoint terms for a time-dependent transverse test. -/
theorem shifted_normal_integral_inner
    {a b : ℝ} {U V ψ ψ' : ℝ → SectionL2} (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hV : ContinuousOn V (Icc a b)) (hψ' : ContinuousOn ψ' (Icc a b)) :
    (∫ t in a..b, inner ℝ (V t) (ψ t) + inner ℝ (U t) (ψ' t)) =
      inner ℝ (U b) (ψ b) - inner ℝ (U a) (ψ a) := by
  have hcU : ContinuousOn U (Icc a b) := fun t ht => (hU t ht).continuousWithinAt
  have hcψ : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hcU.inner hcψ)
  · intro t ht
    simpa only [add_comm] using
      (((hU t (Ioo_subset_Icc_self ht)).inner ℝ (hψ t (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt (s := Ioi t)
  · exact ((hV.inner hcψ).add (hcU.inner hψ')).intervalIntegrable_of_Icc hab

/-- Upgrade the tangential limits supplied by the Galerkin assembly to
strong-domain word jets, retaining their uniform bounds and section trace.
The derivative information comes from the limit pairings. -/
theorem exists_shifted_galerkin_strong_word_limits
    {a b J R : ℝ} {k : ℕ} (hJ : J ≠ 0) (hR : 0 ≤ R)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial n) (U : ℝ → SectionL2)
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a b))
    (hc : ∀ n, ContinuousOn (u n) (Icc a b))
    (hb : ∀ n t, t ∈ Icc a b → ∀ w : List Letter, w.length ≤ k →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t)‖ ≤ R) :
    ∃ F : (w : List Letter) → w.length < k → ℝ → SectionL2,
      (∀ hw, EqOn (F [] hw) U (Icc a b)) ∧
      (∀ w hw, ContinuousOn (F w hw) (Icc a b)) ∧
      (∀ w hw t, t ∈ Icc a b → ‖F w hw t‖ ≤ R) ∧
      ∀ (i : Letter) w (hw : (i :: w).length < k) t, t ∈ Icc a b →
        HasShiftedAcousticTangentialDeriv J i
          (F w (by simp only [List.length_cons] at hw; omega) t) (F (i :: w) hw t) := by
  obtain ⟨F, hF, hzero, hbound, hpair⟩ := exists_shifted_galerkin_word_limits hJ hR u U hu hb
  refine ⟨F, hzero, by
    intro w hw
    apply (hF w hw).continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    let L := (shiftedAcousticTrial n).subtypeL.comp
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w)
    exact L.continuous.comp_continuousOn (hc n), hbound, by
    intro i w hw t ht
    exact hasShiftedAcousticTangentialDeriv_of_trial_pairing (hpair i w hw t ht)⟩

/-- The recovered normal jets agree everywhere on a nondegenerate closed
interval with the iterated within derivatives. -/
theorem eqOn_iteratedDerivWithin_of_shifted_normal_jets
    {a b : ℝ} {k : ℕ} {F : ℕ → ℝ → SectionL2} (hab : a < b)
    (hF : ∀ m < k, ∀ t ∈ Icc a b, HasDerivWithinAt (F m) (F (m + 1) t) (Icc a b) t)
    (n : ℕ) (hn : n ≤ k) :
    EqOn (iteratedDerivWithin n (F 0) (Icc a b)) (F n) (Icc a b) := by
  induction n with
  | zero =>
    rw [iteratedDerivWithin_zero]
    exact fun _ _ => rfl
  | succ n ih =>
    have he := ih (Nat.le_of_succ_le hn)
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he ht)]
    exact (hF n (by omega) t ht).derivWithin (uniqueDiffOn_Icc hab t ht)


/-- The coercive uncompressed mass has a bounded inverse on the whole
section space. Its operator norm is controlled by the reciprocal of the
coercivity constant. -/
theorem exists_bounded_inverse_of_shifted_mass_coercive
    (M : SectionL2 →L[ℝ] SectionL2) {c : ℝ} (hc : 0 < c)
    (hM : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (M x)) :
    ∃ N : SectionL2 →L[ℝ] SectionL2,
      Function.LeftInverse N M ∧ Function.RightInverse N M ∧ ‖N‖ ≤ c⁻¹ := by
  have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hb (x : SectionL2) : ‖x‖ ≤ c⁻¹ * ‖M x‖ := by
    calc
      ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖M x‖ := mul_le_mul_of_nonneg_left (mul_norm_le_of_mass_coercive M hM x) hinv
  have hAnti : AntilipschitzWith ⟨c⁻¹, hinv⟩ M := M.antilipschitz_of_bound hb
  have hclosed : IsClosed (M.range : Set SectionL2) := hAnti.isClosed_range M.uniformContinuous
  have : CompleteSpace M.range := hclosed.completeSpace_coe
  have htop : M.range = ⊤ := by
    rw [← M.range.orthogonal_orthogonal, Submodule.eq_top_iff']
    intro v w hw
    have hmem : M w ∈ M.range := ⟨w, rfl⟩
    have hzero := (Submodule.mem_orthogonal' _ _).mp hw (M w) hmem
    have hw₀ : w = 0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos hc (pow_pos (norm_pos_iff.mpr hn) 2))) (hzero ▸ hM w)
    simp only [hw₀, inner_zero_left]
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hAnti.injective) htop
  have he (x : SectionL2) : e x = M x := by simp only [e, ContinuousLinearEquiv.coeFn_ofBijective]
  have hleft : Function.LeftInverse e.symm.toContinuousLinearMap M := fun x => by
    change e.symm (M x) = x
    rw [← he, e.symm_apply_apply]
  have hright : Function.RightInverse e.symm.toContinuousLinearMap M := fun y => by
    change M (e.symm y) = y
    rw [← he, e.apply_symm_apply]
  exact ⟨e.symm.toContinuousLinearMap, hleft, hright,
    e.symm.toContinuousLinearMap.opNorm_le_bound hinv fun y => by
      have h := hb (e.symm y)
      rwa [show M (e.symm y) = y from hright y] at h⟩

end NLW
