module

public import NLW.Acoustic.OuterDampingSecondJet
public import NLW.Acoustic.OuterExactHandover
import NLW.Acoustic.FinitePhysicalArrayResidual
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.GraphTrialOuterSections
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalCommutation
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The array of a graph and its derivatives, for both rows

Section 6.2 and the derivation of (6.6), for the transition and the outgoing normalization at the
same time. The array `outerExactArray` of a graph `U` relative to a comparison `f`, both with two
derivatives, satisfies the potential row `h_t = b₁ u` and the kinematic rows of `Y h`. The proofs
are those of `OuterDampingPullback` and `OuterDampingSecondJet`, which treat the outgoing
normalization. No equation is used here.

The results summarized here hold under the hypotheses of `hasFDerivAt_outerExactState`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

theorem outerExact_potentialScale_ne_zero (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) :
    mode.potentialVariationScale ε ≠ 0 := by
  cases mode
  · exact pow_ne_zero _ hε
  · exact neg_ne_zero.mpr hε

/-- The array of a graph relative to a comparison as a function on the moving section. -/
@[expose] def outerExactState (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height U f : P → ℝ) (s : P) : Vec := outerExactArray mode ε J Ω height U f s.1 s.2

private abbrev secGen (J : ℝ) (Ω : Angles) (k : Fin 5) (s : P) : P :=
  acousticPhysicalSectionGenerators J Ω s.2.2 k

private theorem contDiff_secGen (J : ℝ) (Ω : Angles) (k : Fin 5) :
    ContDiff ℝ ∞ (secGen J Ω k) := contDiff_acousticPhysicalSectionGenerators J Ω k

/-- The section generators depend only on the direction. -/
private theorem fderiv_secGen_eq_zero (J : ℝ) (Ω : Angles) (k : Fin 5) (x : P) {a : P}
    (ha : a.2.2 = 0) : fderiv ℝ (secGen J Ω k) x a = 0 := by
  let g : Space → P := fun y ↦ (0, (0, 0), y)
  let π : P →L[ℝ] Space := (ContinuousLinearMap.snd ℝ Angles Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))
  have hg : Differentiable ℝ g :=
    (differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)
  have hs : Differentiable ℝ (secGen J Ω k) := (contDiff_secGen J Ω k).differentiable (by simp)
  have h₁ : HasFDerivAt (secGen J Ω k)
      ((fderiv ℝ (fun y ↦ secGen J Ω k (g y)) (π x)).comp π) x :=
    HasFDerivAt.comp x (g := fun y ↦ secGen J Ω k (g y))
      ((hs.comp hg) (π x)).hasFDerivAt π.hasFDerivAt
  have hπ : π a = 0 := ha
  rw [h₁.fderiv, ContinuousLinearMap.comp_apply, hπ, map_zero]

variable {mode : FiniteGraphNormalization} {ε J : ℝ} {Ω : Angles} {height U f : P → ℝ} {x : P}

section Regular

variable (hh : ContDiff ℝ ∞ height) (hU : ContDiffAt ℝ 2 U (height x, x.2))
  (hf : ContDiffAt ℝ 2 f (height x, x.2))

include hh hU hf

theorem contDiffAt_outerExactPotential : ContDiffAt ℝ 2 (outerExactPotential mode ε height U f) x := by
  have hΨ : ContDiffAt ℝ 2 (fun s : P ↦ (height s, s.2)) x :=
    ((hh.prodMk contDiff_snd).of_le (by simp)).contDiffAt
  exact contDiffAt_const.mul (ContDiffAt.comp x (f := fun s : P ↦ (height s, s.2))
    (g := U - f) (hU.sub hf) hΨ)

theorem contDiffAt_outerExactVelocity : ContDiffAt ℝ 1 (outerExactVelocity mode ε height U f) x := by
  have hΨ : ContDiffAt ℝ 1 (fun s : P ↦ (height s, s.2)) x :=
    ((hh.prodMk contDiff_snd).of_le (by simp)).contDiffAt
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (U - f)) (height x, x.2) :=
    (hU.sub hf).fderiv_right (by norm_num)
  exact contDiffAt_const.mul (contDiffAt_const.mul
    ((ContDiffAt.comp x (f := fun s : P ↦ (height s, s.2)) (g := fderiv ℝ (U - f)) hd
      hΨ).clm_apply contDiffAt_const))

/-- The derivatives of the potential along the section generators. -/
private theorem differentiableAt_outerExactGradient (k : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ fderiv ℝ (outerExactPotential mode ε height U f) s (secGen J Ω k s)) x :=
  (((contDiffAt_outerExactPotential hh hU hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).clm_apply (((contDiff_secGen J Ω k).differentiable (by simp)) x)

/-- The potential row `h_t = b₁ u` near the point. -/
theorem eventually_outerExactPotential_time (hε : ε ≠ 0) :
    (fun s ↦ fderiv ℝ (outerExactPotential mode ε height U f) s (1, (0, 0), 0)) =ᶠ[𝓝 x]
      fun s ↦ mode.b ε
        (acousticPhysicalHeightSpeed mode ε height s) * outerExactVelocity mode ε height U f s := by
  have hΨ : ContinuousAt (fun s : P ↦ (height s, s.2)) x :=
    (hh.continuous.prodMk continuous_snd).continuousAt
  filter_upwards [hΨ.eventually (hU.eventually (by simp)),
    hΨ.eventually (hf.eventually (by simp))] with s h₁ h₂
  exact acousticPhysical_trace_potential_row mode hε height U f s
    (hh.differentiable (by simp) s) (h₁.differentiableAt (by simp))
    (h₂.differentiableAt (by simp))

omit hh hU hf in
/-- A constant direction without angular part commutes with the section
generators on functions with two derivatives. -/
private theorem outerExactMixed_comm {g : P → ℝ} (hg : ContDiffAt ℝ 2 g x) {a : P} (ha : a.2.2 = 0)
    (k : Fin 5) : fderiv ℝ (fun s ↦ fderiv ℝ g s (secGen J Ω k s)) x a =
      fderiv ℝ (fun s ↦ fderiv ℝ g s a) x (secGen J Ω k x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hz := fderiv_secGen_eq_zero J Ω k x ha
  have h₁ := (hd.hasFDerivAt.clm_apply
    ((contDiff_secGen J Ω k).differentiable (by simp) x).hasFDerivAt).fderiv
  have h₂ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv
  rw [h₁, h₂]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hz,
    map_zero, zero_apply, zero_add]
  exact hg.isSymmSndFDerivAt (by simp) a (secGen J Ω k x)

end Regular

/-- The first and second derivatives of the normalized potential and velocity
at a point of the section, in the order of the finite system. -/
structure OuterExactJet where
  /-- the potential and its time derivative -/
  h : ℝ
  ht : ℝ
  /-- the velocity, its time derivative and its derivatives along `Y` -/
  u : ℝ
  ut : ℝ
  Yu : Fin 4 → ℝ
  /-- the gradient `Y h`, its time derivative and `Y_i Y_j h` -/
  q : Fin 4 → ℝ
  pt : Fin 4 → ℝ
  hess : Matrix (Fin 4) (Fin 4) ℝ

/-- The jet of a graph and a comparison potential. -/
def outerExactJet (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles) (height U f : P → ℝ) (x : P) : OuterExactJet where
  h := outerExactPotential mode ε height U f x
  ht := fderiv ℝ (outerExactPotential mode ε height U f) x (1, (0, 0), 0)
  u := outerExactVelocity mode ε height U f x
  ut := fderiv ℝ (outerExactVelocity mode ε height U f) x (1, (0, 0), 0)
  Yu i := fderiv ℝ (outerExactVelocity mode ε height U f) x (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)
  q i := fderiv ℝ (outerExactPotential mode ε height U f) x
    (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)
  pt i := fderiv ℝ (fun s : P ↦ fderiv ℝ (outerExactPotential mode ε height U f) s
    (acousticPhysicalSectionGenerators J Ω s.2.2 i.succ)) x (1, (0, 0), 0)
  hess := Matrix.of fun i j ↦ fderiv ℝ (fun s : P ↦ fderiv ℝ (outerExactPotential mode ε height U f) s
    (acousticPhysicalSectionGenerators J Ω s.2.2 j.succ)) x
      (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)

/-- The state of a jet, its time derivative and its derivatives along `Y` in
the slots of the finite system. -/
def OuterExactJet.state (mode : FiniteGraphNormalization) (ε : ℝ) (j : OuterExactJet) : Vec :=
  Fin.cases j.h (Fin.cases (j.u + mode.eta ε * j.q 0)
    (finiteGraphJ ε *ᵥ j.q))

def OuterExactJet.time (mode : FiniteGraphNormalization) (ε : ℝ) (j : OuterExactJet) : Vec :=
  Fin.cases j.ht (Fin.cases (j.ut + mode.eta ε * j.pt 0)
    (finiteGraphJ ε *ᵥ j.pt))

def OuterExactJet.space (mode : FiniteGraphNormalization) (ε : ℝ) (j : OuterExactJet) (k : Fin 4) : Vec :=
  Fin.cases (j.q k) (Fin.cases (j.Yu k + mode.eta ε * j.hess k 0)
    (finiteGraphJ ε *ᵥ j.hess k))

theorem outerExactState_eq_state (x : P) :
    outerExactState mode ε J Ω height U f x = (outerExactJet mode ε J Ω height U f x).state mode ε := by
  funext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
  exact (finite_graph_j_mulVec ε _ k).symm

section Derivatives

variable (hh : ContDiff ℝ ∞ height) (hU : ContDiffAt ℝ 2 U (height x, x.2))
  (hf : ContDiffAt ℝ 2 f (height x, x.2))

include hh hU hf

/-- The array is differentiable, and its derivatives are the slots of the jet. -/
theorem hasFDerivAt_outerExactState :
    DifferentiableAt ℝ (outerExactState mode ε J Ω height U f) x ∧
      fderiv ℝ (outerExactState mode ε J Ω height U f) x (1, (0, 0), 0) =
        (outerExactJet mode ε J Ω height U f x).time mode ε ∧
      ∀ k : Fin 4, fderiv ℝ (outerExactState mode ε J Ω height U f) x
        (acousticPhysicalSectionGenerators J Ω x.2.2 k.succ) =
          (outerExactJet mode ε J Ω height U f x).space mode ε k := by
  let h := outerExactPotential mode ε height U f
  let u := outerExactVelocity mode ε height U f
  let q (i : Fin 4) (s : P) := fderiv ℝ h s (secGen J Ω i.succ s)
  have hhd : DifferentiableAt ℝ h x :=
    (contDiffAt_outerExactPotential hh hU hf).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u x :=
    (contDiffAt_outerExactVelocity hh hU hf).differentiableAt (by simp)
  have hqd (i : Fin 4) : DifferentiableAt ℝ (q i) x :=
    differentiableAt_outerExactGradient hh hU hf i.succ
  let D : Fin 6 → P →L[ℝ] ℝ := Fin.cases (fderiv ℝ h x)
    (Fin.cases (fderiv ℝ u x + mode.eta ε • fderiv ℝ (q 0) x)
      (fun i ↦ finiteGraphWeight ε i • fderiv ℝ (q i) x))
  have hA : HasFDerivAt (outerExactState mode ε J Ω height U f) (ContinuousLinearMap.pi D) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · exact hhd.hasFDerivAt
    · exact hud.hasFDerivAt.add ((hqd 0).hasFDerivAt.const_mul _)
    · exact (hqd k).hasFDerivAt.const_mul _
  refine ⟨hA.differentiableAt, ?_, fun k ↦ ?_⟩
  · rw [hA.fderiv]
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
    change _ = (finiteGraphJ ε *ᵥ (outerExactJet mode ε J Ω height U f x).pt) k
    rw [finite_graph_j_mulVec]
    rfl
  · rw [hA.fderiv]
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ ?_) j) i
    change _ = (finiteGraphJ ε *ᵥ (outerExactJet mode ε J Ω height U f x).hess k) l
    rw [finite_graph_j_mulVec]
    rfl

/-- The kinematic relations of the jet: the potential row, the time derivative
of the gradient, the symmetry with respect to the clock and the vanishing of
the redundant rotation. -/
theorem outerExactJet_kinematic (hε : ε ≠ 0) :
    let j := outerExactJet mode ε J Ω height U f x
    let b := fun s ↦ mode.b ε
      (acousticPhysicalHeightSpeed mode ε height s)
    j.ht = b x * j.u ∧
      (∀ i, j.pt i = b x * j.Yu i + acousticPhysicalSectionGradient J Ω b x i * j.u) ∧
      fderiv ℝ (fun s ↦ fderiv ℝ (outerExactPotential mode ε height U f) s (1, (0, 0), 0)) x
        (1, (0, 0), 0) = fderiv ℝ b x (1, (0, 0), 0) * j.u + b x * j.ut ∧
      (∀ i, j.hess i 0 = j.hess 0 i) ∧
      ∀ l : Fin 3, ∑ i : Fin 3, shiftedRotationKernel x.2.2 i * j.hess i.succ l.succ = 0 := by
  intro j b
  have hrow := eventually_outerExactPotential_time (mode := mode) hh hU hf hε
  have hh₂ := contDiffAt_outerExactPotential (mode := mode) (ε := ε) hh hU hf
  have hud : DifferentiableAt ℝ (outerExactVelocity mode ε height U f) x :=
    (contDiffAt_outerExactVelocity hh hU hf).differentiableAt (by simp)
  have hb : ContDiff ℝ ∞ b := by
    have hd := contDiff_acousticPhysicalHeightSpeed mode ε hh
    unfold b
    cases mode <;> simp only [FiniteGraphNormalization.b] <;> fun_prop
  have hprod (v : P) : fderiv ℝ (fun s ↦ fderiv ℝ (outerExactPotential mode ε height U f) s
      (1, (0, 0), 0)) x v = fderiv ℝ b x v * j.u + b x * fderiv ℝ (outerExactVelocity mode ε height U f) x v := by
    rw [hrow.fderiv_eq, fderiv_fun_mul (hb.differentiable (by simp) x) hud]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change b x * _ + j.u * _ = _
    ring
  refine ⟨hrow.self_of_nhds, fun i ↦ ?_, hprod _, fun i ↦ ?_, fun l ↦ ?_⟩
  · have hc := outerExactMixed_comm (J := J) (Ω := Ω) hh₂ (a := (1, (0, 0), 0)) rfl i.succ
    refine hc.trans ((hprod _).trans ?_)
    rw [add_comm]
    rfl
  · exact (outerExactMixed_comm (J := J) (Ω := Ω) hh₂ (a := (0, Ω, 0)) rfl i.succ).symm
  · exact sum_acousticPhysicalSectionGradient_rotation J Ω
      (fun s : P ↦ fderiv ℝ (outerExactPotential mode ε height U f) s
        (acousticPhysicalSectionGenerators J Ω s.2.2 l.succ.succ)) x

end Derivatives

/-- Along the section velocity of a tangent direction the second derivative of
a pullback to the moving section is the covariant second derivative of the
field at fixed height. The angular part of the velocity is tangent only on the
unit sphere, and its derivative gives the normal term of the covariant
derivative. -/
theorem outerExact_sectionVelocity_pullback (mode : FiniteGraphNormalization) {ε J : ℝ} (hε : ε ≠ 0) (Ω : Angles) {height Q : P → ℝ}
    (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {x : P}
    (hx : ‖x.2.2‖ = 1) (hQ : ContDiffAt ℝ 2 Q (height x, x.2))
    {d e : AcousticPhysicalDirection} (hd : ⟪x.2.2, d.2⟫_ℝ = 0) (he : ⟪x.2.2, e.2⟫_ℝ = 0) :
    let V := acousticMovingFrameVelocity (acousticPhysicalHeightFrameZ J Ω)
      (acousticPhysicalHeightFrameW mode ε J Ω height)
    fderiv ℝ (fun w ↦ fderiv ℝ (fun s : P ↦ Q (height s, s.2)) w (V e w)) x (V d x) =
      acousticPhysicalProfileHessian ε J Ω Q (height x, x.2) d e := by
  intro V
  let Ψ : P → P := fun s ↦ (height s, s.2)
  let D := acousticPhysicalProfileDirections ε J Ω
  have hΨ : ContDiff ℝ ∞ Ψ := hh.prodMk contDiff_snd
  have hV (a : AcousticPhysicalDirection) (w : P) : V a w =
      acousticPhysicalSectionVelocity mode ε J Ω (acousticPhysicalHeightSpeed mode ε
        height w) (acousticPhysicalSectionGradient J Ω height w) w.2.2 a :=
    (acousticPhysicalSectionVelocity_eq_movingFrameVelocity mode ε J Ω height a w).symm
  -- The image of the section velocity at every nearby point.
  let Λ (a : AcousticPhysicalDirection) (w : P) : P :=
    (a.1.1, (ε⁻¹ * a.1.2) • Ω, (ε⁻¹ * J⁻¹) • (‖w.2.2‖ ^ 2 • a.2 - ⟪w.2.2, a.2⟫_ℝ • w.2.2))
  have hΛ (a : AcousticPhysicalDirection) (w : P) : fderiv ℝ Ψ w (V a w) = Λ a w := by
    rw [(((hh.differentiable (by simp) w).hasFDerivAt).prodMk hasFDerivAt_snd).fderiv, hV]
    apply Prod.ext
    · exact acousticPhysicalSectionVelocity_height mode hε J Ω height (hnz w) a
    · change (acousticPhysicalSectionVelocity mode ε J Ω _ _ _ a).2 = _
      rw [acousticPhysicalSectionVelocity_snd]
  have hΛx {a : AcousticPhysicalDirection} (ha : ⟪x.2.2, a.2⟫_ℝ = 0) : Λ a x = D a := by
    simp only [Λ, D, acousticPhysicalProfileDirections, hx, ha, one_pow, one_smul, zero_smul,
      sub_zero, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_smul, mul_inv]
    rw [mul_comm ε⁻¹ a.1.2]
    rfl
  have hev : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ 2 Q (Ψ w) :=
    hΨ.continuous.continuousAt.eventually (hQ.eventually (by simp))
  have hfirst : (fun w ↦ fderiv ℝ (fun s : P ↦ Q (height s, s.2)) w (V e w)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ Q (Ψ w) (Λ e w) := by
    filter_upwards [hev] with w hw
    have h := ((hw.differentiableAt (by simp)).hasFDerivAt.comp w
      (hΨ.differentiable (by simp) w).hasFDerivAt).fderiv
    change fderiv ℝ (Q ∘ Ψ) w (V e w) = _
    rw [h, ContinuousLinearMap.comp_apply, hΛ]
  rw [hfirst.fderiv_eq]
  have hdQ : DifferentiableAt ℝ (fderiv ℝ Q) (Ψ x) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  -- The derivative of the angular factor.
  have hy : HasFDerivAt (fun w : P ↦ w.2.2)
      ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))
      x := hasFDerivAt_snd.snd
  have h₁ := hy.norm_sq
  have h₂ := hy.inner ℝ (hasFDerivAt_const e.2 x)
  have h₃ := ((h₁.smul_const e.2).sub (h₂.smul hy)).const_smul (ε⁻¹ * J⁻¹)
  have h₄ : HasFDerivAt (Λ e) _ x :=
    (hasFDerivAt_const (e.1.1) x).prodMk ((hasFDerivAt_const ((ε⁻¹ * e.1.2) • Ω) x).prodMk h₃)
  have hΛd : HasFDerivAt (Λ e) (fderiv ℝ (Λ e) x) x := h₄.differentiableAt.hasFDerivAt
  have hVy : (V d x).2.2 = (ε⁻¹ * J⁻¹) • d.2 := by
    rw [hV, acousticPhysicalSectionVelocity_snd, hx, hd]
    simp
  have hΛval : fderiv ℝ (Λ e) x (V d x) =
      (0, (0, 0), -((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ) • x.2.2) := by
    rw [h₄.fderiv]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_snd', he, fderivInnerCLM_apply, zero_apply, inner_zero_right,
      zero_add, hVy, inner_smul_left, inner_smul_right, hd, conj_trivial, zero_smul]
    module
  have hprod := ((hdQ.hasFDerivAt.comp x (hΨ.differentiable (by simp) x).hasFDerivAt).clm_apply
    hΛd).fderiv
  change fderiv ℝ (fun w ↦ (fderiv ℝ Q ∘ Ψ) w (Λ e w)) x (V d x) = _
  rw [hprod]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, hΛval, hΛ, hΛx hd, hΛx he]
  simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  have hn : ((0 : ℝ), ((0, 0) : Angles), -((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ) • x.2.2) =
      (-((ε⁻¹ * J⁻¹) ^ 2 * ⟪d.2, e.2⟫_ℝ)) • ((0, (0, 0), x.2.2) : P) := by
    ext <;> simp
  rw [hn, map_smul, smul_eq_mul, add_comm, mul_inv]
  change _ = fderiv ℝ (fderiv ℝ Q) (Ψ x) (D d) (D e) -
    (ε⁻¹ * J⁻¹) ^ 2 * fderiv ℝ Q (Ψ x) (0, (0, 0), x.2.2) * ⟪d.2, e.2⟫_ℝ
  ring

end NLW
