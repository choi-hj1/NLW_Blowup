module

public import NLW.Acoustic.OuterDampingSecondJet
import NLW.Acoustic.FinitePhysicalArrayResidual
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

/-! # The array of a graph and its derivatives

Section 6.2 and the derivation of (6.6). For a graph `U` and a comparison potential `f`, both with
two derivatives, the array of the finite system is formed from the normalized difference `h` and the
normalized velocity difference `u` on the moving section. Its derivatives are the slots of the jet
of `h` and `u`, and for `ε ≠ 0` they satisfy the potential row `h_t = b₁ u` and the kinematic rows
for `Y h`. No equation is used here.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

/-- The normalized potential difference on the moving section. -/
@[expose] def dampingPotential (ε : ℝ) (height U f : P → ℝ) (s : P) : ℝ :=
  (FiniteGraphNormalization.outgoing.potentialVariationScale ε)⁻¹ * (U - f) (height s, s.2)

/-- The normalized velocity difference on the moving section. -/
@[expose] def dampingRadial (ε : ℝ) (height U f : P → ℝ) (s : P) : ℝ :=
  (FiniteGraphNormalization.outgoing.velocityVariationScale ε)⁻¹ *
    (2 * fderiv ℝ (U - f) (height s, s.2) (1, (0, 0), 0))

/-- The array of the finite system formed from a graph and a comparison
potential. -/
@[expose] def dampingArray (ε J : ℝ) (Ω : Angles) (height U f : P → ℝ) (s : P) : Vec :=
  acousticPhysicalInitialArray .outgoing ε J Ω s.1 (dampingPotential ε height U f)
    (dampingRadial ε height U f) s.2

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

variable {ε J : ℝ} {Ω : Angles} {height U f : P → ℝ} {x : P}

section Regular

variable (hh : ContDiff ℝ ∞ height) (hU : ContDiffAt ℝ 2 U (height x, x.2))
  (hf : ContDiffAt ℝ 2 f (height x, x.2))

include hh hU hf

theorem contDiffAt_dampingPotential : ContDiffAt ℝ 2 (dampingPotential ε height U f) x := by
  have hΨ : ContDiffAt ℝ 2 (fun s : P ↦ (height s, s.2)) x :=
    ((hh.prodMk contDiff_snd).of_le (by simp)).contDiffAt
  exact contDiffAt_const.mul (ContDiffAt.comp x (f := fun s : P ↦ (height s, s.2))
    (g := U - f) (hU.sub hf) hΨ)

theorem contDiffAt_dampingRadial : ContDiffAt ℝ 1 (dampingRadial ε height U f) x := by
  have hΨ : ContDiffAt ℝ 1 (fun s : P ↦ (height s, s.2)) x :=
    ((hh.prodMk contDiff_snd).of_le (by simp)).contDiffAt
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (U - f)) (height x, x.2) :=
    (hU.sub hf).fderiv_right (by norm_num)
  exact contDiffAt_const.mul (contDiffAt_const.mul
    ((ContDiffAt.comp x (f := fun s : P ↦ (height s, s.2)) (g := fderiv ℝ (U - f)) hd
      hΨ).clm_apply contDiffAt_const))

/-- The derivatives of the potential along the section generators. -/
private theorem differentiableAt_dampingGradient (k : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ fderiv ℝ (dampingPotential ε height U f) s (secGen J Ω k s)) x :=
  (((contDiffAt_dampingPotential hh hU hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).clm_apply (((contDiff_secGen J Ω k).differentiable (by simp)) x)

/-- The potential row `h_t = b₁ u` near the point. -/
theorem eventually_dampingPotential_time (hε : ε ≠ 0) :
    (fun s ↦ fderiv ℝ (dampingPotential ε height U f) s (1, (0, 0), 0)) =ᶠ[𝓝 x]
      fun s ↦ FiniteGraphNormalization.outgoing.b ε
        (acousticPhysicalHeightSpeed .outgoing ε height s) * dampingRadial ε height U f s := by
  have hΨ : ContinuousAt (fun s : P ↦ (height s, s.2)) x :=
    (hh.continuous.prodMk continuous_snd).continuousAt
  filter_upwards [hΨ.eventually (hU.eventually (by simp)),
    hΨ.eventually (hf.eventually (by simp))] with s h₁ h₂
  exact acousticPhysical_trace_potential_row .outgoing hε height U f s
    (hh.differentiable (by simp) s) (h₁.differentiableAt (by simp))
    (h₂.differentiableAt (by simp))

omit hh hU hf in
/-- A constant direction without angular part commutes with the section
generators on functions with two derivatives. -/
private theorem dampingMixed_comm {g : P → ℝ} (hg : ContDiffAt ℝ 2 g x) {a : P} (ha : a.2.2 = 0)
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
structure DampingJet where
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
def dampingJet (ε J : ℝ) (Ω : Angles) (height U f : P → ℝ) (x : P) : DampingJet where
  h := dampingPotential ε height U f x
  ht := fderiv ℝ (dampingPotential ε height U f) x (1, (0, 0), 0)
  u := dampingRadial ε height U f x
  ut := fderiv ℝ (dampingRadial ε height U f) x (1, (0, 0), 0)
  Yu i := fderiv ℝ (dampingRadial ε height U f) x (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)
  q i := fderiv ℝ (dampingPotential ε height U f) x
    (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)
  pt i := fderiv ℝ (fun s : P ↦ fderiv ℝ (dampingPotential ε height U f) s
    (acousticPhysicalSectionGenerators J Ω s.2.2 i.succ)) x (1, (0, 0), 0)
  hess := Matrix.of fun i j ↦ fderiv ℝ (fun s : P ↦ fderiv ℝ (dampingPotential ε height U f) s
    (acousticPhysicalSectionGenerators J Ω s.2.2 j.succ)) x
      (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)

/-- The state of a jet, its time derivative and its derivatives along `Y` in
the slots of the finite system. -/
def DampingJet.state (ε : ℝ) (j : DampingJet) : Vec :=
  Fin.cases j.h (Fin.cases (j.u + FiniteGraphNormalization.outgoing.eta ε * j.q 0)
    (finiteGraphJ ε *ᵥ j.q))

def DampingJet.time (ε : ℝ) (j : DampingJet) : Vec :=
  Fin.cases j.ht (Fin.cases (j.ut + FiniteGraphNormalization.outgoing.eta ε * j.pt 0)
    (finiteGraphJ ε *ᵥ j.pt))

def DampingJet.space (ε : ℝ) (j : DampingJet) (k : Fin 4) : Vec :=
  Fin.cases (j.q k) (Fin.cases (j.Yu k + FiniteGraphNormalization.outgoing.eta ε * j.hess k 0)
    (finiteGraphJ ε *ᵥ j.hess k))

theorem dampingArray_eq_state (x : P) :
    dampingArray ε J Ω height U f x = (dampingJet ε J Ω height U f x).state ε := by
  funext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
  exact (finite_graph_j_mulVec ε _ k).symm

section Derivatives

variable (hh : ContDiff ℝ ∞ height) (hU : ContDiffAt ℝ 2 U (height x, x.2))
  (hf : ContDiffAt ℝ 2 f (height x, x.2))

include hh hU hf

/-- The array is differentiable, and its derivatives are the slots of the jet. -/
theorem hasFDerivAt_dampingArray :
    DifferentiableAt ℝ (dampingArray ε J Ω height U f) x ∧
      fderiv ℝ (dampingArray ε J Ω height U f) x (1, (0, 0), 0) =
        (dampingJet ε J Ω height U f x).time ε ∧
      ∀ k : Fin 4, fderiv ℝ (dampingArray ε J Ω height U f) x
        (acousticPhysicalSectionGenerators J Ω x.2.2 k.succ) =
          (dampingJet ε J Ω height U f x).space ε k := by
  let h := dampingPotential ε height U f
  let u := dampingRadial ε height U f
  let q (i : Fin 4) (s : P) := fderiv ℝ h s (secGen J Ω i.succ s)
  have hhd : DifferentiableAt ℝ h x :=
    (contDiffAt_dampingPotential hh hU hf).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u x :=
    (contDiffAt_dampingRadial hh hU hf).differentiableAt (by simp)
  have hqd (i : Fin 4) : DifferentiableAt ℝ (q i) x :=
    differentiableAt_dampingGradient hh hU hf i.succ
  let D : Fin 6 → P →L[ℝ] ℝ := Fin.cases (fderiv ℝ h x)
    (Fin.cases (fderiv ℝ u x + FiniteGraphNormalization.outgoing.eta ε • fderiv ℝ (q 0) x)
      (fun i ↦ finiteGraphWeight ε i • fderiv ℝ (q i) x))
  have hA : HasFDerivAt (dampingArray ε J Ω height U f) (ContinuousLinearMap.pi D) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · exact hhd.hasFDerivAt
    · exact hud.hasFDerivAt.add ((hqd 0).hasFDerivAt.const_mul _)
    · exact (hqd k).hasFDerivAt.const_mul _
  refine ⟨hA.differentiableAt, ?_, fun k ↦ ?_⟩
  · rw [hA.fderiv]
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
    change _ = (finiteGraphJ ε *ᵥ (dampingJet ε J Ω height U f x).pt) k
    rw [finite_graph_j_mulVec]
    rfl
  · rw [hA.fderiv]
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ ?_) j) i
    change _ = (finiteGraphJ ε *ᵥ (dampingJet ε J Ω height U f x).hess k) l
    rw [finite_graph_j_mulVec]
    rfl

/-- The kinematic relations of the jet: the potential row, the time derivative
of the gradient, the symmetry with respect to the clock and the vanishing of
the redundant rotation. -/
theorem dampingJet_kinematic (hε : ε ≠ 0) :
    let j := dampingJet ε J Ω height U f x
    let b := fun s ↦ FiniteGraphNormalization.outgoing.b ε
      (acousticPhysicalHeightSpeed .outgoing ε height s)
    j.ht = b x * j.u ∧
      (∀ i, j.pt i = b x * j.Yu i + acousticPhysicalSectionGradient J Ω b x i * j.u) ∧
      fderiv ℝ (fun s ↦ fderiv ℝ (dampingPotential ε height U f) s (1, (0, 0), 0)) x
        (1, (0, 0), 0) = fderiv ℝ b x (1, (0, 0), 0) * j.u + b x * j.ut ∧
      (∀ i, j.hess i 0 = j.hess 0 i) ∧
      ∀ l : Fin 3, ∑ i : Fin 3, shiftedRotationKernel x.2.2 i * j.hess i.succ l.succ = 0 := by
  intro j b
  have hrow := eventually_dampingPotential_time hh hU hf hε
  have hh₂ := contDiffAt_dampingPotential (ε := ε) hh hU hf
  have hud : DifferentiableAt ℝ (dampingRadial ε height U f) x :=
    (contDiffAt_dampingRadial hh hU hf).differentiableAt (by simp)
  have hb : ContDiff ℝ ∞ b := by
    have hd := contDiff_acousticPhysicalHeightSpeed .outgoing ε hh
    simp only [b, FiniteGraphNormalization.b]
    fun_prop
  have hprod (v : P) : fderiv ℝ (fun s ↦ fderiv ℝ (dampingPotential ε height U f) s
      (1, (0, 0), 0)) x v = fderiv ℝ b x v * j.u + b x * fderiv ℝ (dampingRadial ε height U f) x v := by
    rw [hrow.fderiv_eq, fderiv_fun_mul (hb.differentiable (by simp) x) hud]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change b x * _ + j.u * _ = _
    ring
  refine ⟨hrow.self_of_nhds, fun i ↦ ?_, hprod _, fun i ↦ ?_, fun l ↦ ?_⟩
  · have hc := dampingMixed_comm (J := J) (Ω := Ω) hh₂ (a := (1, (0, 0), 0)) rfl i.succ
    refine hc.trans ((hprod _).trans ?_)
    rw [add_comm]
    rfl
  · exact (dampingMixed_comm (J := J) (Ω := Ω) hh₂ (a := (0, Ω, 0)) rfl i.succ).symm
  · exact sum_acousticPhysicalSectionGradient_rotation J Ω
      (fun s : P ↦ fderiv ℝ (dampingPotential ε height U f) s
        (acousticPhysicalSectionGenerators J Ω s.2.2 l.succ.succ)) x

end Derivatives

end NLW
