module

public import NLW.Radial.JoinedLinearBaseJet
public import NLW.Radial.JoinedLinearBaseModesDense
import NLW.Radial.JoinedLinearBaseSource
import NLW.Radial.JoinedLinearDefsLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The sources attained by smooth joined fields are dense

Section 5.6. For `P₁ = 0` and `E = 0` the jets of order `j` of the sources `(L_b f, L_x F)` of
smooth joined fields `(f, F)` are dense in the space of joined sources of order `j`, for every `j`.
The assumption is that the operator is injective on smooth joined fields (`BaseInjective`).
`JoinedLinearBaseExists` obtains it, for small `ε`, from the estimate of order zero. A smooth source
`(g, G)` is the sum of the source given by `g` alone and of a source which vanishes near the ball;
both are limits of finite sums of modes with all derivatives, and every mode is attained.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams) (j : ℕ) (i₀ : Option UnitSphere)

/-- Near the interface the unperturbed operator respects the change of representation: it maps
smooth joined fields to smooth joined sources. -/
theorem baseOperator_mem_sourceSpace {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) :
    q.baseOperator z ∈ q.sourceSpace :=
  q.smoothOperator_mem_sourceSpace (zero_mem _) (fun _ _ => rfl)
    ⟨fun _ _ => zero_mem _, fun _ => zero_mem _, zero_mem _⟩
      ⟨fun _ _ => zero_mem _, fun _ => zero_mem _, zero_mem _⟩ (by
        rw [abs_zero, mul_zero]
        linarith [q.K_pos]) 0 ⟨z, hz⟩

/-- The jets of the sources of the smooth joined fields. -/
@[expose] noncomputable def baseRange : Submodule ℝ (q.SourceSlots j i₀) :=
  LinearMap.range (q.sourceJet j i₀ ∘ₗ q.baseOperator ∘ₗ q.fieldSpace.subtype)

theorem mem_baseRange {u : q.SourceSlots j i₀} : u ∈ q.baseRange j i₀ ↔
    ∃ z ∈ q.fieldSpace, q.sourceJet j i₀ (q.baseOperator z) = u := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

/-- The source given by a source on the ball. -/
private noncomputable def fromBall : Ball →ₗ[ℝ] q.SourceSlots j i₀ :=
  q.sourceJet j i₀ ∘ₗ LinearMap.id.prod q.sourceTransition

/-- A cutoff which is one for `κ ≤ 0.9 K` and zero for `κ ≥ 0.97 K`. -/
private noncomputable def outerCut (x : ℝ) : ℝ :=
  Real.smoothTransition ((97 / 100 - (1 + q.ε * x) / q.K) * (100 / 7))

private theorem contDiff_outerCut : ContDiff ℝ ∞ q.outerCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub ((contDiff_const.add
    (contDiff_const.mul contDiff_id)).div_const _)).mul contDiff_const)

private theorem outerCut_eq_one {x : ℝ} (hx : 1 + q.ε * x ≤ 9 / 10 * q.K) : q.outerCut x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : (1 + q.ε * x) / q.K ≤ 9 / 10 := (div_le_iff₀ q.K_pos).2 hx
  linarith

private theorem outerCut_eq_zero {x : ℝ} (hx : 97 / 100 * q.K ≤ 1 + q.ε * x) : q.outerCut x = 0 :=
    by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 97 / 100 ≤ (1 + q.ε * x) / q.K := (le_div_iff₀ q.K_pos).2 hx
  linarith

/-- The source given by a source on the outer interval, cut off near the interface. -/
private noncomputable def fromOuter : Smooth →ₗ[ℝ] q.SourceSlots j i₀ :=
  q.sourceJet j i₀ ∘ₗ (0 : Smooth →ₗ[ℝ] Ball).prod
    (LinearMap.mulLeft ℝ (joinedSmoothRadialFunction q.outerCut q.contDiff_outerCut))

private theorem bounded_fromBall : JoinedLinearBaseBounded (q.fromBall j i₀) :=
  q.joinedLinearBaseBounded_sourceJet JoinedLinearBaseContinuous.id
    (JoinedLinearBaseContinuous.of_comp (c := fun z : Outer => q.sourceFactor z.1)
      (ψ := fun z : Outer => (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2))
      (q.contDiff_sourceFactor.comp contDiff_fst)
      (((contDiff_fst.comp contDiff_snd).add ((q.contDiff_phase.comp contDiff_fst).smul
        contDiff_const)).prodMk ((q.contDiff_radius.comp contDiff_fst).smul
          (contDiff_snd.comp contDiff_snd))) fun _ _ => rfl) j i₀

private theorem bounded_fromOuter : JoinedLinearBaseBounded (q.fromOuter j i₀) :=
  q.joinedLinearBaseBounded_sourceJet JoinedLinearBaseContinuous.zero
    (JoinedLinearBaseContinuous.mulLeft _) j i₀

variable {q}

/-- The source of a mode on the ball is attained. -/
private theorem fromBall_mode (hinj : q.BaseInjective) {f : Ball}
    (hf : f ∈ joinedLinearBaseModeSet ⊥ joinedLinearBaseBallTorus joinedLinearBaseBallSpace) :
    q.fromBall j i₀ f ∈ q.baseRange j i₀ := by
  obtain ⟨a, ha, m, c, k, l, H, hH, hf⟩ := hf
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha
  let β : ℝ → ℂ := fun s => ((r * Real.sinh s ^ (2 * k) : ℝ) : ℂ) * c
  have hβ : ContDiff ℝ ∞ β := (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_sinh.pow _))).mul contDiff_const
  have heven : Function.Even β := fun s => by
    change ((r * Real.sinh (-s) ^ (2 * k) : ℝ) : ℂ) * c = _
    rw [Real.sinh_neg, pow_mul, neg_sq, ← pow_mul]
  have hfβ (T : ℝ) : IsJoinedLinearBaseBallMode m H T β (f : Cell → ℝ) := fun Θ y hy s hs => by
    rw [hf]
    change r * (c * joinedLinearBasePhase m Θ).re * (‖Real.sinh s • y‖ ^ (2 * k) *
      H (Real.sinh s • y)) = (_ * c * _).re * _
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hs.1.le), mul_assoc _ c,
      Complex.re_ofReal_mul]
    ring
  obtain ⟨z, hz, hb, ho⟩ := exists_field_of_mode (m := m) hinj hH hβ heven
    (contDiff_modeTransition q.contDiff_sourceFactor hβ) fun _ _ => rfl
  refine (q.mem_baseRange j i₀).2 ⟨z, hz, ?_⟩
  have h₁ := (hfβ q.modeRadius).transition hH q.contDiff_sourceFactor q.shellInterval
  exact q.sourceJet_congr q.xiCut_lt_modeRadius (fun y hy => hb.eq_of_lt (hfβ _)
    (joinedSmoothAlgebra_contDiff _).continuous (joinedSmoothAlgebra_contDiff _).continuous
      q.modeRadius_pos hy) q.isOpen_shellInterval q.Icc_subset_shellInterval
        (fun Θ y hy x hx => (ho Θ y hy x hx).trans (h₁ Θ y hy x hx).symm) j i₀

/-- The source of a mode on the outer interval is attained. -/
private theorem fromOuter_mode (hinj : q.BaseInjective) {f : Smooth}
    (hf : f ∈ joinedLinearBaseModeSet joinedLinearBaseRadial joinedLinearBaseOuterTorus
      joinedLinearBaseOuterSpace) : q.fromOuter j i₀ f ∈ q.baseRange j i₀ := by
  obtain ⟨a, ha, m, c, k, l, H, hH, hf⟩ := hf
  let g : ℝ → ℂ := fun x => ((q.outerCut x * (a : Outer → ℝ) (x, 0) : ℝ) : ℂ) * c
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp (q.contDiff_outerCut.mul
    ((joinedSmoothAlgebra_contDiff a).comp (contDiff_id.prodMk contDiff_const)))).mul contDiff_const
  obtain ⟨β, hβ, heven, hzero, hβg⟩ := exists_insideSource (q := q) (m := m) (l := l) hg
    fun x hx => by
      change ((q.outerCut x * _ : ℝ) : ℂ) * c = 0
      rw [q.outerCut_eq_zero hx, zero_mul, Complex.ofReal_zero, zero_mul]
  obtain ⟨z, hz, hb, ho⟩ := exists_field_of_mode (m := m) hinj hH hβ heven hg hβg
  refine (q.mem_baseRange j i₀).2 ⟨z, hz, ?_⟩
  have hpos : 0 < q.sourceRadius := q.xiCut_pos.trans q.xiCut_lt_sourceRadius
  have hb₀ : IsJoinedLinearBaseBallMode m H q.sourceRadius (fun _ => 0)
      ((q.baseOperator z).1 : Cell → ℝ) := fun Θ y hy s hs => by
    rw [hb Θ y hy s ⟨hs.1, hs.2.trans q.sourceRadius_lt_modeRadius⟩, hzero s hs]
  have h₀ : IsJoinedLinearBaseBallMode m H q.sourceRadius (fun _ => 0)
      ((0 : Ball) : Cell → ℝ) := fun Θ y hy s hs => by
    rw [zero_mul, Complex.zero_re, zero_mul]
    rfl
  refine q.sourceJet_congr q.xiCut_lt_sourceRadius (fun y hy => hb₀.eq_of_lt h₀
    (joinedSmoothAlgebra_contDiff _).continuous (joinedSmoothAlgebra_contDiff _).continuous
      hpos hy) q.isOpen_shellInterval q.Icc_subset_shellInterval (fun Θ y hy x hx => ?_) j i₀
  rw [ho Θ y hy x hx]
  change _ = q.outerCut x * (f : Outer → ℝ) (x, Θ, y)
  rw [hf]
  change (((q.outerCut x * (a : Outer → ℝ) (x, 0) : ℝ) : ℂ) * c * _).re * H y = q.outerCut x *
    ((a : Outer → ℝ) (x, Θ, y) * (c * joinedLinearBasePhase m Θ).re * (‖y‖ ^ (2 * k) * H y))
  rw [hy, one_pow, one_mul, mul_assoc _ c, Complex.re_ofReal_mul, ha x (Θ, y) 0]
  ring

/-- Section 5.6: if the unperturbed operator is injective on smooth joined fields, the jet of every
smooth joined source is a limit of jets of sources of smooth joined fields. -/
theorem sourceJet_mem_closure_baseRange (hinj : q.BaseInjective) {h : Ball × Smooth}
    (hh : h ∈ q.sourceSpace) : q.sourceJet j i₀ h ∈ (q.baseRange j i₀).topologicalClosure := by
  obtain ⟨hb, ho, hseam⟩ := hh
  let G : Smooth := h.2 - q.sourceTransition h.1
  have hGp : G ∈ smallPeriodic :=
    sub_mem ho (q.joinedTransition_mem_smallPeriodic q.contDiff_sourceFactor hb)
  have h₁ : q.fromBall j i₀ h.1 ∈ (q.baseRange j i₀).topologicalClosure := by
    refine (q.bounded_fromBall j i₀).map_mem (S := Subalgebra.toSubmodule joinedLinearBaseBallModes)
      (fun s hs => ?_) (mem_closure_joinedLinearBaseBallModes hb)
    have hle : Submodule.span ℝ (joinedLinearBaseModeSet ⊥ joinedLinearBaseBallTorus
        joinedLinearBaseBallSpace) ≤ (q.baseRange j i₀).comap (q.fromBall j i₀) :=
      Submodule.span_le.2 fun f hf => fromBall_mode j i₀ hinj hf
    exact hle hs
  have h₂ : q.fromOuter j i₀ G ∈ (q.baseRange j i₀).topologicalClosure := by
    refine (q.bounded_fromOuter j i₀).map_mem (S := Subalgebra.toSubmodule
        joinedLinearBaseOuterModes)
      (fun s hs => ?_) (mem_closure_joinedLinearBaseOuterModes hGp)
    have hle : Submodule.span ℝ (joinedLinearBaseModeSet joinedLinearBaseRadial
        joinedLinearBaseOuterTorus joinedLinearBaseOuterSpace) ≤
          (q.baseRange j i₀).comap (q.fromOuter j i₀) :=
      Submodule.span_le.2 fun f hf => fromOuter_mode j i₀ hinj hf
    exact hle hs
  have h₃ : q.sourceJet j i₀ h = q.fromBall j i₀ h.1 + q.fromOuter j i₀ G := by
    change _ = q.sourceJet j i₀ (h.1, q.sourceTransition h.1) + q.sourceJet j i₀ (0,
      joinedSmoothRadialFunction q.outerCut q.contDiff_outerCut * G)
    rw [← map_add]
    let I : Set ℝ := {x | 1 + q.ε * x < 3 / 2 * q.K}
    have hI : IsOpen I :=
      isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
    have hsub : Icc q.left q.right ⊆ I := fun x hx => by
      have h₁ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
      have h₂ := mul_le_mul_of_nonneg_left hx.2 q.eps_pos.le
      change 1 + q.ε * x < 3 / 2 * q.K
      linarith [q.K_pos]
    refine q.sourceJet_congr q.xiCut_lt_modeRadius (fun y _ => (add_zero _).symm) hI hsub
      (fun Θ y hy x hx => ?_) j i₀
    change (h.2 : Outer → ℝ) (x, Θ, y) = (q.sourceTransition h.1 : Outer → ℝ) (x, Θ, y) +
      q.outerCut x * ((h.2 : Outer → ℝ) (x, Θ, y) - (q.sourceTransition h.1 : Outer → ℝ) (x, Θ, y))
    by_cases hx₁ : 1 + q.ε * x ≤ 9 / 10 * q.K
    · rw [q.outerCut_eq_one hx₁]
      ring
    · rw [hseam (x, Θ, y) (q.mem_overlap.2 ⟨not_le.1 hx₁, hx⟩) hy]
      ring
  rw [h₃]
  exact add_mem h₁ h₂

/-- The source `(L_b f, L_x F)` of a smooth joined field, as an element of the space of joined
sources of order `j`. -/
@[expose] noncomputable def baseSource (q : JoinedParams) (j : ℕ) (i₀ : Option UnitSphere) :
    q.fieldSpace →ₗ[ℝ] q.Source j i₀ :=
  joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j i₀) ∘ₗ
    (q.baseOperator ∘ₗ q.fieldSpace.subtype).codRestrict q.sourceSpace
      fun z => q.baseOperator_mem_sourceSpace z.2

theorem coe_baseSource (z : q.fieldSpace) :
    (q.baseSource j i₀ z : q.SourceSlots j i₀) = q.sourceJet j i₀ (q.baseOperator z) := rfl

/-- Section 5.6: the sources of the smooth joined fields for the unperturbed operator are dense in
the joined sources of every order `j`. The assumption is the injectivity of this operator on smooth
joined fields. -/
theorem denseRange_baseSource (hinj : q.BaseInjective) : DenseRange (q.baseSource j i₀) := by
  intro w
  rw [closure_subtype]
  have hrange : ((↑) : q.Source j i₀ → q.SourceSlots j i₀) '' range (q.baseSource j i₀) =
      (q.baseRange j i₀ : Set (q.SourceSlots j i₀)) := by
    rw [← range_comp]
    rfl
  rw [hrange]
  have hle : (LinearMap.range (q.smoothSourceJet j i₀)).topologicalClosure ≤
      (q.baseRange j i₀).topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨h, rfl⟩
    exact sourceJet_mem_closure_baseRange j i₀ hinj h.2
  exact hle w.2

/-- The set of the sources of the smooth joined fields is dense in the joined sources of
order `j`. -/
theorem dense_baseSource (hinj : q.BaseInjective) : Dense {h : q.Source j i₀ | ∃ z ∈ q.fieldSpace,
    (h : q.SourceSlots j i₀) = q.sourceJet j i₀ (q.smoothOperator 0 joinedLinearBaseSmall 0 0 z)}
        := by
  refine (denseRange_baseSource j i₀ hinj).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨z, z.2, rfl⟩

end JoinedParams

end NLW
