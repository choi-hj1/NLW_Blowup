module

public import NLW.Acoustic.FinitePhysicalHeight
public import NLW.Acoustic.FinitePhysicalProjection
public import NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames

public section

namespace NLW

open Filter
open scoped ContDiff Topology

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => AcousticPhysicalDirection

@[expose] noncomputable def acousticPhysicalHeightFrameZ
    (J : ℝ) (Ω : ℝ × ℝ) (k : Fin 5) (x : P) : P :=
  acousticPhysicalSectionGenerators J Ω x.2.2 k

@[expose] noncomputable def acousticPhysicalHeightFrameW
    (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (height : P → ℝ) (k : Fin 5) (x : P) : E →L[ℝ] ℝ :=
  acousticPhysicalSignedColumns mode ε (acousticPhysicalHeightSpeed mode ε height x)
    (acousticPhysicalSectionGradient J Ω height x) x.2.2 k

theorem acousticPhysicalSectionVelocity_eq_movingFrameVelocity
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (height : P → ℝ) (d : E) (x : P) :
    acousticPhysicalSectionVelocity mode ε J Ω
        (acousticPhysicalHeightSpeed mode ε height x)
        (acousticPhysicalSectionGradient J Ω height x) x.2.2 d =
      acousticMovingFrameVelocity (acousticPhysicalHeightFrameZ J Ω)
        (acousticPhysicalHeightFrameW mode ε J Ω height) d x := by
  simp only [acousticPhysicalSectionVelocity, acousticMovingFrameVelocity,
    acousticPhysicalHeightFrameZ, acousticPhysicalHeightFrameW,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]

theorem differentiable_acousticPhysicalHeightFrameZ
    (J : ℝ) (Ω : ℝ × ℝ) (k : Fin 5) :
    Differentiable ℝ (acousticPhysicalHeightFrameZ J Ω k) := by
  exact (contDiff_acousticPhysicalSectionGenerators J Ω k).differentiable (by simp)

theorem differentiable_acousticPhysicalHeightFrameW
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ)
    (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (k : Fin 5) :
    Differentiable ℝ (acousticPhysicalHeightFrameW mode ε J Ω height k) := by
  have hcols : ContDiffOn ℝ ∞ (acousticPhysicalHeightFrameW mode ε J Ω height k)
      Set.univ := by
    exact contDiffOn_acousticPhysicalSignedColumns mode ε
      (contDiff_acousticPhysicalHeightSpeed mode ε hh).contDiffOn
      (contDiff_acousticPhysicalSectionGradient J Ω hh).contDiffOn
      (fun x _ => by
        rw [heightRate_acousticPhysicalHeightSpeed mode hε height x]
        exact hnz x) k
  exact (contDiffOn_univ.mp hcols).differentiable (by simp)

private theorem differentiableAt_physicalMovingFrameVelocity
    (Z : Fin 5 → P → P) (W : Fin 5 → P → E →L[ℝ] ℝ) (x : P)
    (hZ : ∀ k, DifferentiableAt ℝ (Z k) x)
    (hW : ∀ k, DifferentiableAt ℝ (W k) x) (q : E) :
    DifferentiableAt ℝ (acousticMovingFrameVelocity Z W q) x := by
  have hterm (k : Fin 5) :
      DifferentiableAt ℝ (fun y => W k y q • Z k y) x := by
    have hcoeff : DifferentiableAt ℝ (fun y => W k y q) x :=
      (ContinuousLinearMap.apply ℝ ℝ q).differentiableAt.comp x (hW k)
    exact hcoeff.smul (hZ k)
  have hsum (s : Finset (Fin 5)) :
      DifferentiableAt ℝ (fun y => ∑ k ∈ s, W k y q • Z k y) x := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (differentiableAt_const (0 : P) : DifferentiableAt ℝ (fun _ : P => (0 : P)) x)
    | @insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using (hterm k).fun_add ih
  exact hsum Finset.univ

theorem acousticPhysicalSectionVelocity_fderiv_symm
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ)
    (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (x : P) (d e : E) (hy : ‖x.2.2‖ = 1)
    (hd : inner ℝ x.2.2 d.2 = 0) (he : inner ℝ x.2.2 e.2 = 0) :
    let V (q : E) (y : P) :=
      acousticPhysicalSectionVelocity mode ε J Ω
        (acousticPhysicalHeightSpeed mode ε height y)
        (acousticPhysicalSectionGradient J Ω height y) y.2.2 q
    fderiv ℝ (V e) x (V d x) = fderiv ℝ (V d) x (V e x) := by
  let V (q : E) (y : P) :=
    acousticPhysicalSectionVelocity mode ε J Ω
      (acousticPhysicalHeightSpeed mode ε height y)
      (acousticPhysicalSectionGradient J Ω height y) y.2.2 q
  change fderiv ℝ (V e) x (V d x) = fderiv ℝ (V d) x (V e x)
  have hrate (y : P) :
      mode.heightRate ε (acousticPhysicalHeightSpeed mode ε height y) ≠ 0 := by
    rw [heightRate_acousticPhysicalHeightSpeed mode hε height y]
    exact hnz y
  have hV (q : E) : DifferentiableAt ℝ (V q) x := by
    have hframe : V q = acousticMovingFrameVelocity (acousticPhysicalHeightFrameZ J Ω)
        (acousticPhysicalHeightFrameW mode ε J Ω height) q :=
      funext (acousticPhysicalSectionVelocity_eq_movingFrameVelocity mode ε J Ω height q)
    rw [hframe]
    exact differentiableAt_physicalMovingFrameVelocity _ _ x
      (fun k => differentiable_acousticPhysicalHeightFrameZ J Ω k x)
      (fun k => differentiable_acousticPhysicalHeightFrameW mode hε J Ω height hh hnz k x) q
  have hheight (q : E) (y : P) : fderiv ℝ height y (V q y) = q.1.1 :=
    acousticPhysicalHeight_fderiv_sectionVelocity mode hε J Ω height y (hrate y) q
  have hloc (q : E) : (fun y => fderiv ℝ height y (V q y)) =ᶠ[𝓝 x]
      (fun _ => fderiv ℝ height x (V q x)) :=
    Filter.Eventually.of_forall (fun y => (hheight q y).trans (hheight q x).symm)
  apply acousticPhysicalSectionPoint_eq_of_snd_eq_of_height_fderiv_eq
    mode ε height x (hrate x)
  · have hproj :
        fderiv ℝ (fun y => (V e y).2) x (V d x) =
          fderiv ℝ (fun y => (V d y).2) x (V e x) :=
      acousticPhysicalSectionVelocity_fderiv_snd_symm mode ε J Ω
        (acousticPhysicalHeightSpeed mode ε height)
        (acousticPhysicalSectionGradient J Ω height) x d e hy hd he
    rw [((hV e).hasFDerivAt.snd).fderiv, ((hV d).hasFDerivAt.snd).fderiv] at hproj
    exact hproj
  · have hh₂ : ContDiff ℝ 2 height := hh.of_le (by simp)
    exact acousticPhysicalHeight_fderiv_mixed_eq hh₂.contDiffAt
      (hV d) (hV e) (hloc d) (hloc e)

end NLW
