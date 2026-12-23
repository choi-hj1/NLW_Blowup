module

public import NLW.Acoustic.OuterExactOverlap
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # One exact phase from the interior to the end of the outgoing interval

Section 6.3, continuation of the exact phase. The solution through the transition starts from the
traces of the exact interior phase, and the outgoing solution starts from the state of the
transition. By uniqueness the three phases agree on common graphs, so there is one phase. It has
finitely many derivatives, solves the scaled equation on the graphs `ε² a₁ < s < 3 / 2`, where `a₁`
is the start of the solution through the transition, and is read by both solutions. The agreement
with the interior phase is treated in `NLW.Acoustic.OuterExactSeed`.

The results summarized here hold under the hypotheses of `exists_outerExact_phase_of_solutions`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

/-- An exact undamped phase on the graphs with parameter in `I`: periodic, with `n`
derivatives at the points of these graphs over the unit sphere, and a solution of the
scaled equation there. -/
structure OuterExactPhaseOn (ε α L : ℝ) (Ω : Angles) (height : Phys → ℝ) (n : ℕ) (I : Set ℝ)
    (U : Phys → ℝ) : Prop where
  periodic : AcousticPhysicalPeriodic U
  smooth : ∀ t ∈ I, ∀ (θ : Angles) (y : UnitSphere),
    ContDiffAt ℝ n U (height (t, θ, (y : Space)), θ, (y : Space))
  equation : ∀ t ∈ I, ∀ (θ : Angles) (y : UnitSphere),
    scaledAcousticGraphRhs α L 0 (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
      (height (t, θ, (y : Space))) y = 0

variable {ε α L J : ℝ} {Ω : Angles} {height ref₁ ref₂ : Phys → ℝ} {a₁ R₀ R₁ c₁ c₂ : ℝ}
  {k₁ k₂ n : ℕ} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}

/-- The transition reads a phase through the graphs of the outgoing parameter. -/
private theorem transition_profile_iff {U : Phys → ℝ} {a b : ℝ} (hε : 0 < ε)
    (h : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a b G₁ U)
    {U' : Phys → ℝ} (hU : ∀ t ∈ Icc (ε ^ 2 * a) (ε ^ 2 * b), ∀ (θ : Angles) (y : UnitSphere),
      U' (height (t, θ, (y : Space)), θ, (y : Space)) =
        U (height (t, θ, (y : Space)), θ, (y : Space))) :
    OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a b G₁ U' := by
  intro r hr θ y
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  rw [← h r hr θ y]
  exact hU (ε ^ 2 * r) ⟨mul_le_mul_of_nonneg_left hr.1 hε₂.le,
    mul_le_mul_of_nonneg_left hr.2 hε₂.le⟩ θ y

/-- Section 6.3, continuation on the whole interval. From the solution through the transition on
`[a₁, R₁]` and the outgoing solution on `[ε² R₀, 3 / 2]`, `a₁ < R₀ < R₁`, which starts from the
state of the first and stays inside the tube of its comparison, one obtains one phase `U`. It is
exact on all graphs `ε² a₁ < s < 3 / 2`, with `n` derivatives, and it is read by the first solution
on `[a₁, R₂]`, for some `R₂ > R₀`, and by the second one on its whole interval. -/
theorem exists_outerExact_phase_of_solutions
    (h₁ : OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c₁ k₁ G₁ V₁) (hreg₁ : OuterExactRegular a₁ R₁ n G₁)
    (h₂ : OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ k₂ G₂ V₂)
    (hreg₂ : OuterExactRegular (ε ^ 2 * R₀) (3 / 2) n G₂) (hn : 2 ≤ n) (hε : 0 < ε) (hJ : J ≠ 0)
    (hR : nullSphereRadius (α * L) = ε * J) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (href₁ : ContDiff ℝ ∞ ref₁)
    (hrefp₁ : AcousticPhysicalPeriodic ref₁) (href₂ : ContDiff ℝ ∞ ref₂)
    (hrefp₂ : AcousticPhysicalPeriodic ref₂) (hR₀ : R₀ ∈ Ioo a₁ R₁) (hRD : ε ^ 2 * R₀ < 3 / 2)
    {c r : ℝ} (hc : 0 < c)
    (htube : OuterExactPhaseTube .outgoing ε α L J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c r)
    (hsmall : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ‖G₂ [] t‖ < r)
    (hcross : ∀ (θ : Angles) (y : UnitSphere),
      G₂ [] (ε ^ 2 * R₀) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactRowMap ε (G₁ [] R₀ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) +
          outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) :
    ∃ U : Phys → ℝ, OuterExactPhaseOn ε α L Ω height n (Ioo (ε ^ 2 * a₁) (3 / 2)) U ∧
      (∃ R₂ ∈ Ioo R₀ R₁, ε ^ 2 * R₂ < 3 / 2 ∧
        OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a₁ R₂ G₁ U) ∧
      OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hh' := contDiff_outerExactTransitionHeight ε hh
  have hrate' := outerExact_transitionHeight_rate hε hh hrate
  let U₁ := outerExactPhase .transition ε (outerExactTransitionHeight ε height) ref₁ G₁
  let U₂ := outerExactPhase .outgoing ε height ref₂ G₂
  -- Four parameters in the overlap.
  let e := min (ε ^ 2 * R₁) (3 / 2) - ε ^ 2 * R₀
  have he : 0 < e := sub_pos.mpr (lt_min (mul_lt_mul_of_pos_left hR₀.2 hε₂) hRD)
  have he₁ : ε ^ 2 * R₀ + e ≤ ε ^ 2 * R₁ := by
    simp only [e]
    linarith only [min_le_left (ε ^ 2 * R₁) (3 / 2)]
  have he₂ : ε ^ 2 * R₀ + e ≤ 3 / 2 := by
    simp only [e]
    linarith only [min_le_right (ε ^ 2 * R₁) (3 / 2)]
  let s := ε ^ 2 * R₀ + e / 4
  let s' := ε ^ 2 * R₀ + e / 2
  let b := ε ^ 2 * R₀ + 3 * e / 4
  have hss : s < s' := by simp only [s, s']; linarith only [he]
  have hsR : ε ^ 2 * R₀ < s := by simp only [s]; linarith only [he]
  have hsb : s' < b := by simp only [s', b]; linarith only [he]
  have hb₁ : b < ε ^ 2 * R₁ := by simp only [b]; linarith only [he, he₁]
  have hb₂ : b < 3 / 2 := by simp only [b]; linarith only [he, he₂]
  have haR : ε ^ 2 * a₁ < ε ^ 2 * R₀ := mul_lt_mul_of_pos_left hR₀.1 hε₂
  -- The phases agree on the overlap, over the unit sphere.
  have hstate := h₂.eq_transition_phase h₁ hreg₁ hn hε hJ hR hk₁ hk₂ hc₁ hc hh hhp hrate href₁ hrefp₁
    href₂ hrefp₂ hR₀ (hsR.le.trans (hss.le.trans hsb.le)) hb₁ hb₂.le htube hsmall hcross
  have hprof₁ : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) b G₂ U₁ :=
    outerExactProfile_of_state_eq hε.ne' hstate
  have hprof₂ := outerExactProfile_phase (mode := .outgoing) (ε := ε) (reference := ref₂) (G := G₂)
    hh hrate (ε ^ 2 * R₀) (3 / 2)
  have hagree {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) (θ : Angles) (y : UnitSphere) :
      U₁ (height (t, θ, (y : Space)), θ, (y : Space)) =
        U₂ (height (t, θ, (y : Space)), θ, (y : Space)) :=
    (hprof₁ t ht θ y).trans (hprof₂ t ⟨ht.1, ht.2.trans hb₂.le⟩ θ y).symm
  let U := outerExactGlue height s s' U₁ U₂
  have hglue (t : ℝ) (θ : Angles) (y : UnitSphere) := outerExactGlue_height (U := U₁) (U' := U₂) hh
    hrate hss (t, θ, (y : Space)) fun ht ↦
      hagree ⟨hsR.le.trans ht.1, ht.2.trans hsb.le⟩ θ y
  have hU₂ (t : ℝ) (ht : ε ^ 2 * R₀ ≤ t) (θ : Angles) (y : UnitSphere) :
      U (height (t, θ, (y : Space)), θ, (y : Space)) =
        U₂ (height (t, θ, (y : Space)), θ, (y : Space)) := by
    rcases le_or_gt s t with h | h
    · exact (hglue t θ y).2 h
    · exact ((hglue t θ y).1 (h.le.trans hss.le)).trans
        (hagree ⟨ht, h.le.trans (hss.le.trans hsb.le)⟩ θ y)
  have hU₁ (t : ℝ) (ht : t ≤ b) (θ : Angles) (y : UnitSphere) :
      U (height (t, θ, (y : Space)), θ, (y : Space)) =
        U₁ (height (t, θ, (y : Space)), θ, (y : Space)) := by
    rcases le_or_gt t s' with h | h
    · exact (hglue t θ y).1 h
    · exact ((hglue t θ y).2 (hss.le.trans h.le)).trans
        (hagree ⟨hsR.le.trans (hss.le.trans h.le), ht⟩ θ y).symm
  have hne (y : UnitSphere) : (y : Space) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero)
  have hsm (t : ℝ) (ht : t ∈ Ioo (ε ^ 2 * a₁) (3 / 2)) (θ : Angles) (y : UnitSphere) :
      ContDiffAt ℝ n U (height (t, θ, (y : Space)), θ, (y : Space)) :=
    contDiffAt_outerExactGlue hh hrate hss (t, θ, (y : Space))
      (fun h ↦ (h₁.transition_phase hreg₁ hn hε hJ hR hk₁ hc₁ hh href₁ hrate
        ⟨ht.1, lt_of_le_of_lt h (hsb.trans hb₁)⟩ θ y).1)
      (fun h ↦ contDiffAt_outerExactPhase (mode := .outgoing) hreg₂ hh href₂ hrate
        (x := (t, θ, (y : Space))) ⟨hsR.trans_le h, ht.2⟩ (hne y))
  have hbR : ε ^ 2 * (b / ε ^ 2) = b := by field_simp
  have hR₂ : b / ε ^ 2 ∈ Ioo R₀ R₁ :=
    ⟨(lt_div_iff₀' hε₂).mpr (hsR.trans (hss.trans hsb)), (div_lt_iff₀' hε₂).mpr hb₁⟩
  have hread₁ : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a₁
      (b / ε ^ 2) G₁ U :=
    transition_profile_iff hε (outerExactProfile_phase hh' hrate' a₁ (b / ε ^ 2))
      fun t ht θ y ↦ hU₁ t (by rw [← hbR]; exact ht.2) θ y
  have hread₂ : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U :=
    fun t ht θ y ↦ (hU₂ t ht.1 θ y).trans (hprof₂ t ht θ y)
  refine ⟨U, ⟨periodic_outerExactGlue hh hrate hhp (periodic_outerExactPhase hh' hrate'
    (periodic_outerExactTransitionHeight hhp) hrefp₁) (periodic_outerExactPhase hh hrate hhp hrefp₂),
    hsm, fun t ht θ y ↦ ?_⟩, ⟨_, hR₂, by rw [hbR]; exact hb₂, hread₁⟩, hread₂⟩
  rcases lt_or_ge t b with h | h
  · have hrt : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
    have hhr (r : ℝ) (θ : Angles) (y : UnitSphere) :
        outerExactTransitionHeight ε height (r, θ, (y : Space)) =
          height (ε ^ 2 * r, θ, (y : Space)) := rfl
    have hx := (h₁.mono le_rfl hR₂.2.le).scaledAcousticGraphRhs_eq_zero hε.ne' hJ hR hk₁ hc₁ hh'
      href₁ (fun x ↦ (hrate' x).ne) hread₁ (fun r hr θ y ↦ by
        rw [hhr]
        refine (hsm _ ⟨mul_lt_mul_of_pos_left hr.1 hε₂, ?_⟩ θ y).of_le (by exact_mod_cast hn)
        exact ((lt_div_iff₀' hε₂).mp hr.2).trans hb₂)
      (t := t / ε ^ 2) ⟨(lt_div_iff₀' hε₂).mpr ht.1, div_lt_div_of_pos_right h hε₂⟩ θ y
    rw [hhr, hrt] at hx
    exact hx
  · exact h₂.scaledAcousticGraphRhs_eq_zero hε.ne' hJ hR hk₂ hc₂ hh href₂ (fun x ↦ (hrate x).ne)
      hread₂ (fun t ht θ y ↦ (hsm t ⟨haR.trans ht.1, ht.2⟩ θ y).of_le (by exact_mod_cast hn))
      ⟨(hsR.trans (hss.trans hsb)).trans_le h, ht.2⟩ θ y

end NLW
