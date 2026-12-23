module

public import NLW.Acoustic.TiltedLineFactor
public import NLW.Acoustic.TiltedLineSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Straightening the tilted levels on the time line

The continuation in the proof of Theorem 3(ii). The time line runs along the orbit `(t, y) ↦ (t •
rate, y)` of the slow variables. The change of variables which brings the levels of a time function
to spheres is the identity in the two angles, and its spatial component is periodic in them. So on
the orbit its derivatives of each positive order, and those of its inverse, are bounded on every
fixed cylinder over a ball, uniformly on the whole time line, although the restriction to the orbit
is not periodic.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- The restriction to an orbit of a map of the slow variables, keeping the
time and using only the spatial component of the map. -/
@[expose] def tiltedLineOrbitMap (rate : Angles) (F : Slow → Slow) (z : ST) : ST :=
  (z.1, (F (z.1 • rate, z.2)).2)

/-- The derivatives of the restriction to an orbit of a smooth function of the
slow variables, periodic in the angles, are bounded over every cylinder. -/
theorem exists_bound_iteratedFDeriv_tiltedLine_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Slow → E} (hf : ContDiff ℝ ∞ f) (h₁ : Periodic f ((1, 0), 0))
    (h₂ : Periodic f ((0, 1), 0)) (rate : Angles) (R : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ z : ST, ‖z.2‖ ≤ R →
      ‖iteratedFDeriv ℝ j (fun z : ST ↦ f (z.1 • rate, z.2)) z‖ ≤ M := by
  have hj : ((j : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_periodic_slow (hf.continuous_iteratedFDeriv hj)
    one_pos one_pos (periodic_iteratedFDeriv_of_periodic h₁ j)
      (periodic_iteratedFDeriv_of_periodic h₂ j) R
  let L := timeLineSlowOrbitCLM rate
  refine ⟨M * ‖L‖ ^ j, by positivity, fun z hz ↦ ?_⟩
  have hcomp : (fun z : ST ↦ f (z.1 • rate, z.2)) = f ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hf z hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hM (L z) hz) (by positivity)

private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ (j + 1) L z‖ ≤ ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [h]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem contDiff_tiltedLineOrbitMap {rate : Angles} {F : Slow → Slow}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (tiltedLineOrbitMap rate F) :=
  contDiff_fst.prodMk (hF.comp (timeLineSlowOrbitCLM rate).contDiff).snd

/-- The derivatives of positive order of the restricted map are bounded. -/
private theorem exists_bound_tiltedLineOrbitMap {F : Slow → Slow} (hF : ContDiff ℝ ∞ F)
    (h₁ : Periodic (fun z ↦ (F z).2) ((1, 0), 0)) (h₂ : Periodic (fun z ↦ (F z).2) ((0, 1), 0))
    (rate : Angles) (R : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∃ M, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j (tiltedLineOrbitMap rate F) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDeriv_tiltedLine_orbit hF.snd h₁ h₂ rate R j
  let L₁ : ST →L[ℝ] ST :=
    (ContinuousLinearMap.inl ℝ ℝ Space).comp (ContinuousLinearMap.fst ℝ ℝ Space)
  let L₂ : Space →L[ℝ] ST := ContinuousLinearMap.inr ℝ ℝ Space
  let G : ST → Space := fun z ↦ (F (z.1 • rate, z.2)).2
  have hG : ContDiff ℝ ∞ G := (hF.comp (timeLineSlowOrbitCLM rate).contDiff).snd
  have hle : ((j : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine ⟨‖L₁‖ + ‖L₂‖ * M, fun z hz ↦ ?_⟩
  have he : tiltedLineOrbitMap rate F = L₁ + L₂ ∘ G := by
    funext x
    simp [tiltedLineOrbitMap, L₁, L₂, G]
  rw [he, iteratedFDeriv_add_apply ((L₁.contDiff.of_le hle).contDiffAt)
    (((L₂.contDiff.comp hG).of_le hle).contDiffAt)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact norm_iteratedFDeriv_clm_le L₁ i z
  · exact (L₂.norm_iteratedFDeriv_comp_left ((hG.of_le hle).contDiffAt) le_rfl).trans
      (mul_le_mul_of_nonneg_left (hM z (mem_ball_zero_iff.mp hz.2).le) (norm_nonneg _))

/-- The continuation in the proof of Theorem 3(ii): the levels of a time function with the geometry
`TiltedRadii`, restricted to an orbit, are brought to spheres by a change of variables of the
cylinder over every ball of radius at least one, whose derivatives of positive order, and those of
its inverse, are bounded on that cylinder, uniformly on the whole time line. -/
theorem TiltedRadii.exists_straightening {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' : ℝ}
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (rate : Angles) {R : ℝ} (hR : 1 ≤ R) :
    ∃ Φ Ψ : ST → ST, TiltedLineStraightening R Φ Ψ ∧
      TiltedLineLevels R a Φ fun z ↦ τ (z.1 • rate, z.2) := by
  obtain ⟨l, hl, hl₁, hl₂, hbelow, habove⟩ := H.exists_tiltedLineFactor
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hl.exists_inverse
  let P := tiltedLineRadialMap l
  have hP : ContDiff ℝ ∞ P := hl.contDiff_map
  have hΨ₁ (w : Slow) : (Ψ w).1 = w.1 := by
    change (tiltedLineRadialMap l (Ψ w)).1 = w.1
    rw [hright]
  have hPper {d : Angles} (hd : Periodic l (d, 0)) (z : Slow) : P (z + (d, 0)) = P z + (d, 0) := by
    refine Prod.ext rfl ?_
    change l (z + (d, 0)) • (z.2 + 0) = l z • z.2 + 0
    rw [hd z, add_zero, add_zero]
  have hP₂ {d : Angles} (hd : Periodic l (d, 0)) : Periodic (fun z ↦ (P z).2) (d, 0) := fun z ↦ by
    simp only [hPper hd z, Prod.snd_add, add_zero]
  have hΨ₂ {d : Angles} (hd : Periodic l (d, 0)) : Periodic (fun z ↦ (Ψ z).2) (d, 0) := fun z ↦ by
    have h : Ψ (z + (d, 0)) = Ψ z + (d, 0) := by
      have h' := hPper hd (Ψ z)
      rw [show P (Ψ z) = z from hright z] at h'
      rw [← h']
      exact hleft _
    simp only [h, Prod.snd_add, add_zero]
  have hPo (z : ST) : ((z.1 • rate, (tiltedLineOrbitMap rate P z).2) : Slow) =
      P (z.1 • rate, z.2) := rfl
  have hΨo (z : ST) : ((z.1 • rate, (tiltedLineOrbitMap rate Ψ z).2) : Slow) =
      Ψ (z.1 • rate, z.2) := Prod.ext (hΨ₁ (z.1 • rate, z.2)).symm rfl
  have hballP (z : ST) : ‖(tiltedLineOrbitMap rate P z).2‖ < R ↔ ‖z.2‖ < R :=
    hl.norm_map_lt_iff hR (z.1 • rate, z.2)
  have hr (z : ST) : tiltedLineOrbitMap rate P (tiltedLineOrbitMap rate Ψ z) = z := by
    refine Prod.ext rfl ?_
    change (P (z.1 • rate, (tiltedLineOrbitMap rate Ψ z).2)).2 = z.2
    rw [hΨo]
    exact congrArg Prod.snd (hright _)
  refine ⟨tiltedLineOrbitMap rate P, tiltedLineOrbitMap rate Ψ,
    ⟨contDiff_tiltedLineOrbitMap hP, contDiff_tiltedLineOrbitMap hΨ, fun z ↦ ?_, hr,
      fun z hz ↦ ⟨mem_univ _, ?_⟩, fun z hz ↦ ⟨mem_univ _, ?_⟩,
      exists_bound_tiltedLineOrbitMap hP (hP₂ hl₁) (hP₂ hl₂) rate R,
      exists_bound_tiltedLineOrbitMap hΨ (hΨ₂ hl₁) (hΨ₂ hl₂) rate R⟩,
    ⟨fun z _ ↦ ?_, fun z _ hz ↦ ?_⟩⟩
  · refine Prod.ext rfl ?_
    change (Ψ (z.1 • rate, (tiltedLineOrbitMap rate P z).2)).2 = z.2
    rw [hPo]
    exact congrArg Prod.snd (hleft _)
  · exact mem_ball_zero_iff.mpr ((hballP z).mpr (mem_ball_zero_iff.mp hz.2))
  · refine mem_ball_zero_iff.mpr ((hballP _).mp ?_)
    rw [hr]
    exact mem_ball_zero_iff.mp hz.2
  · rw [hbelow (z.1 • rate, z.2)]
    exact (Real.lt_sqrt (norm_nonneg _)).symm
  · exact (timeLineSlowOrbitCLM rate).continuous.continuousAt.eventually
      (habove (z.1 • rate, z.2) hz)

end NLW
