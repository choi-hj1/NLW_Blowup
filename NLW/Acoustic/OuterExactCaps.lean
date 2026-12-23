module

public import NLW.Acoustic.FinitePhysicalTensorSolution
public import NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames

/-! # The background of the comparison in one cap

Section 6.2. The finite system needs a tangent frame, which exists only on a cap. The background of
a cap is read at a smooth retraction of the sphere to a slightly larger cap, so that it is a smooth
background on the whole sphere. This holds in both normalizations, in particular on the tilted
graphs of the transition.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Ambient" => (ℝ × ℝ) × Space

/-- The background of the cap about `p`, for the section height `height` and
the comparison potential `reference`, read at the retraction `ρ`. -/
@[expose] noncomputable def outerExactCapBackground (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (height reference : Phys → ℝ) (p : UnitSphere) (ρ : Space → UnitSphere)
    (q : ℝ × Ambient) : FiniteAcousticBackground :=
  acousticCapBackground p (ρ q.2.2)
    (acousticPhysicalTensorBackground mode ε J Ω height reference (q.1, q.2.1, (ρ q.2.2 : Space)))

variable {mode : FiniteGraphNormalization} {ε J : ℝ} {Ω : ℝ × ℝ} {height reference : Phys → ℝ}
  {p : UnitSphere} {ρ : Space → UnitSphere}

theorem contDiff_outerExactCapBackground (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (href : ContDiff ℝ ∞ reference) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) :
    ContDiff ℝ ∞ (outerExactCapBackground mode ε J Ω height reference p ρ) := by
  let d := acousticPhysicalHeightSpeed mode ε height
  let b := fun x ↦ mode.b ε (d x)
  let shear := acousticPhysicalSectionGradient J Ω height
  have hd : ContDiff ℝ ∞ d := contDiff_acousticPhysicalHeightSpeed mode ε hh
  have hs : ContDiff ℝ ∞ shear := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hb : ContDiff ℝ ∞ b := by
    unfold b
    cases mode <;> simp only [FiniteGraphNormalization.b] <;> fun_prop
  have hg := contDiff_acousticPhysicalSectionGradient J Ω hb
  have ht := (hb.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := ((1, (0, 0), 0) : Phys)))
  have hq : ContDiff ℝ ∞ (fun x : Phys ↦ (height x, x.2)) := hh.prodMk contDiff_snd
  have hD := (contDiff_acousticPhysicalProfileDifferential ε J Ω href).comp hq
  have hH := (contDiff_acousticPhysicalProfileHessian ε J Ω href).comp hq
  have hΓ (j : Fin 5) : ContDiff ℝ ∞
      (fun x ↦ acousticPhysicalConnection mode ε J Ω d shear x j) := by
    apply contDiffOn_univ.mp
    apply contDiffOn_acousticPhysicalConnection mode ε J Ω isOpen_univ hd.contDiffOn hs.contDiffOn
    intro x _
    exact (heightRate_acousticPhysicalHeightSpeed mode hε height x).trans_ne (hrate x)
  exact (contDiffOn_acousticCapBackground p r
    (acousticPhysicalTensorBackground mode ε J Ω height reference) hd hh hs hg ht contDiff_const
    hD hH hΓ).comp_contDiff
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd)))
      fun q ↦ hcap q.2.2

end NLW
