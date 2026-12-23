module

public import NLW.Acoustic.OuterSlowModel
public import NLW.Acoustic.FinitePhysicalTensorSolution
public import NLW.Acoustic.OuterSlowFrame
import NLW.Acoustic.OuterSlowUnique
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Scalar.TrialBallReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow potential as a global profile of finite order

Lemma 4.7 (Section 4.5) as a part of a comparison function on the whole sphere. For a closed set `K`
in the region of the solution there is a function of finite order on the whole lifted section,
periodic in (and independent of) the two angles, which is equal to the slow potential on a
neighborhood of `K` and at all heights of the closed interval. The extension past the ends of the
interval is the finite reflection. Its values elsewhere have no meaning.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint

/-- A function of finite order on a closed time slab extends to all times. -/
theorem exists_outerSlow_time_extension {a b : ℝ} (hab : a < b) {n : ℕ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ n F (outerSlowSlab a b)) :
    ∃ F' : ℝ × Space → ℝ, ContDiff ℝ n F' ∧ EqOn F' F (outerSlowSlab a b) := by
  let R := (b - a) / 2
  let c := (a + b) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hab)
  let r := R / (2 * (n + 1))
  have hr : 0 < r := by positivity
  have hrR : ((n : ℝ) + 1) * r ≤ R / 2 := by
    refine le_of_eq ?_
    dsimp only [r]
    field_simp
  let f : Space × ℝ → ℝ := fun p => F (p.2 + c, p.1)
  have hmem {p : Space × ℝ} : p ∈ trialBallDomain Space R ↔ (p.2 + c, p.1) ∈ outerSlowSlab a b := by
    simp only [trialBallDomain, outerSlowSlab, mem_prod, mem_univ, true_and, and_true,
      Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, mem_Icc, R, c]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hf : ContDiffOn ℝ n f (trialBallDomain Space R) :=
    hF.comp ((contDiff_snd.add contDiff_const).prodMk contDiff_fst).contDiffOn
      fun p hp => hmem.mp hp
  refine ⟨fun p => trialBallReflection n R r f (p.2, p.1 - c),
    (contDiff_trialBallReflection hR hr hrR hf).comp
      (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)), fun p hp => ?_⟩
  have hp' : (p.2, p.1 - c) ∈ trialBallDomain Space R := hmem.mpr (by
    simpa only [sub_add_cancel] using hp)
  change trialBallReflection n R r f (p.2, p.1 - c) = F p
  rw [eqOn_trialBallReflection n R r f hp']
  simp only [f, sub_add_cancel, Prod.mk.eta]

variable {ε c₀ ℓ J a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ}

/-- Lemma 4.7: the slow potential near a closed set `K` of points of its region is the restriction
of one periodic function with `k + 1` derivatives on the whole lifted section. The argument of the
function is `(κ, θ, x)`, and it does not depend on `θ`. -/
theorem OuterSlowSolution.exists_profile (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hab : a < b) (hD : IsOpen D) {K : Set UnitSphere} (hK : IsClosed K) (hKD : K ⊆ D) :
    ∃ G : Phys → ℝ, ContDiff ℝ (k + 1 : ℕ) G ∧ AcousticPhysicalPeriodic G ∧
      (∀ (κ : ℝ) (θ θ' : ℝ × ℝ) (x : Space), G (κ, θ, x) = G (κ, θ', x)) ∧
      ∃ O : Set Space, IsOpen O ∧ (∀ y ∈ K, (y : Space) ∈ O) ∧
        ∀ κ, roundSlowPacketTime ε c₀ κ ∈ Icc a b → ∀ (θ : ℝ × ℝ), ∀ x ∈ O,
          G (κ, θ, x) = P (roundSlowPacketTime ε c₀ κ, x) := by
  let Z : Set Space := (Subtype.val : UnitSphere → Space) '' K
  have hZ : IsClosed Z := Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap K hK
  have hU := isOpen_outerSlowCone hD
  have hZU : Z ⊆ outerSlowCone D := by
    rintro _ ⟨y, hy, rfl⟩
    exact coe_mem_outerSlowCone (hKD hy)
  obtain ⟨O, hO, hZO, hOU⟩ := normal_exists_closure_subset hZ hU hZU
  obtain ⟨η, hη, hηU, hη₁⟩ := exists_outerSlow_cutoff isClosed_closure hU hOU
  obtain ⟨F, hF, hFe⟩ := exists_outerSlow_time_extension hab
    (contDiffOn_outerSlow_cutoff hU hη hηU h.potential_smooth)
  have hτ : ContDiff ℝ (k + 1 : ℕ) (roundSlowPacketTime ε c₀) := contDiff_const.sub contDiff_id
  refine ⟨fun x => F (roundSlowPacketTime ε c₀ x.1, x.2.2),
    hF.comp ((hτ.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)), ?_,
    fun _ _ _ _ => rfl, O, hO, fun y hy => hZO ⟨y, hy, rfl⟩, fun κ hκ θ x hx => ?_⟩
  · intro i x
    have h₁ : (x + acousticPhysicalAnglePeriod i).1 = x.1 := by simp [acousticPhysicalAnglePeriod]
    have h₂ : (x + acousticPhysicalAnglePeriod i).2.2 = x.2.2 := by
      simp [acousticPhysicalAnglePeriod]
    simp only [h₁, h₂]
  · change F (roundSlowPacketTime ε c₀ κ, x) = _
    rw [hFe ⟨hκ, mem_univ _⟩]
    change η x * P _ = P _
    rw [hη₁ x (subset_closure hx), one_mul]

end NLW
