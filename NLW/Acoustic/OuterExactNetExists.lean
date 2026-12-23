module

public import NLW.Acoustic.OuterExactSphere
import all NLW.Acoustic.FiniteNonlinearPatch

/-! # The fixed net of caps

Section 6.3: the finite net of caps with smooth retractions, which enters the continuation theorems,
exists. It is fixed geometry of the unit sphere.
-/

public section

open Metric Set
open scoped ContDiff

namespace NLW

/-- There is a finite `1 / 16`-net of the unit sphere with smooth retractions to the caps of
radius `1 / 2` which are the identity on the caps of radius `1 / 4`. -/
theorem exists_outerExactNet : ∃ (n : ℕ) (pole : Fin n → UnitSphere)
    (ρ : Fin n → Space → UnitSphere), OuterExactNet pole ρ := by
  have hcomp : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_univ (X := UnitSphere)).finite_cover_balls
    (e := 1 / 16) (by norm_num)
  obtain ⟨n, pole, rfl⟩ := hs.fin_embedding
  choose ρ hρ hcap hid using fun i ↦ exists_smooth_acousticSphericalCap_clamp (pole i)
    (r := 1 / 4) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n, pole, ρ, ⟨fun y ↦ ?_, hρ, hcap, hid⟩⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, hy⟩

end NLW
