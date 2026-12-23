module

public import NLW.Acoustic.OuterChartRefRead
public import NLW.Acoustic.OuterChartRefScalar
public import NLW.Acoustic.OuterChartRefMass
public import NLW.Acoustic.OuterChartDataExact
import all NLW.Acoustic.OuterChartRefRead
import all NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalars over a chart in a cap

Section 6.3, (6.9), on the angular charts. `OuterChartRefChartBounds` records weighted bounds of the
coefficients of the difference system on the chart, at one point. The scalar functions of the
background of a chart potential in a cap are expressed by these coefficients and the metric error,
if the height is that of the profile near the direction. Their estimates are in
`exists_outerChartRef_local_tame`. -/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- Weighted bounds of the coefficients of the difference system (4.19) at a point `ζ` of the chart,
through the order `M`, with the weights `ε ^ (1 / 2)` for the spatial derivatives and `ε ^ (9 / 4)`
for `∂ₛ`. -/
structure OuterChartRefChartBounds (ε C : ℝ) (M : ℕ) (O : OuterProfile) (F : OuterFrame)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (ζ : OuterChartPoint) : Prop where
  fast : ∀ v j, |outerCoeff (F.Y ε v) j| ≤ C
  time : OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) (ε ^ (9 / 4 : ℝ)) M C (O.system F ε w p).A ζ
  speed : OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) (ε ^ (1 / 2 : ℝ)) M C (O.d₁ ε) ζ
  slope : ∀ v, OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) (ε ^ (1 / 2 : ℝ)) M C
    (outerDir (F.Y ε v) O.Q) ζ
  slope₂ : ∀ u v, OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) 1 M C
    (outerDir (F.Y ε u) (outerDir (F.Y ε v) O.Q)) ζ
  speed_time : OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) (ε ^ (1 / 2 : ℝ)) M C
    (outerDir F.D (O.d₁ ε)) ζ
  speed_slope : ∀ v, OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) (ε ^ (1 / 2 : ℝ)) M C
    (outerDir (F.Y ε v) (O.d₁ ε)) ζ
  react : OuterChartRefGain (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) 1 M C (fun ζ ↦
    outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ * (O.speed F ε ζ + w ζ)⁻¹ ^ 2) ζ

/-- The height of the section is the height of the profile on the sphere near a direction. -/
@[expose] def OuterChartRefGraph (ε J : ℝ) (e : Fin 2 → Space) (F : OuterFrame) (O : OuterProfile)
    (h : Phys → ℝ) (t : ℝ) (y : UnitSphere) : Prop :=
  ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), ∀ θ : Angles, h (p.1, (θ, (p.2 : Space))) =
    O.height ε (outerChartRefMap ε (ε * J) e F (p.1, (θ, (p.2 : Space))))

variable {ε J : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
  {g w : OuterChartPoint → ℝ} {h : Phys → ℝ}

/-- A periodic chart function is periodic on the section. -/
theorem outerChartRef_map_periodic {f : OuterChartPoint → ℝ} (hf : OuterChartPeriodic f) (ε Q : ℝ)
    (e : Fin 2 → Space) (F : OuterFrame) :
    AcousticPhysicalPeriodic (fun z : Phys ↦ f (outerChartRefMap ε Q e F z)) := by
  intro i z
  have hturn := outerChartPeriodic_iff_turn.mp hf
  have h₁ : outerChartRefMap ε Q e F (z + acousticPhysicalAnglePeriod i) =
      outerChartRefMap ε Q e F z + outerChartTurn i := by
    rw [map_add]
    congr 1
    rw [outerChartRefMap_apply]
    fin_cases i
    · simp [acousticPhysicalAnglePeriod, outerChartTurn]
    · simp [acousticPhysicalAnglePeriod, outerChartTurn]
      change (2 * Real.pi) • ((0 : ℝ), (1 : ℝ)) = _
      simp
  change f _ = f _
  rw [h₁, hturn]

private theorem damping_periodic {f : Phys → ℝ} (hf : AcousticPhysicalPeriodic f) : DampingPeriodic f := by
  intro t θ y
  constructor
  · have h : ((t, ((θ.1 + 1, θ.2), y)) : Phys) = (t, (θ, y)) + acousticPhysicalAnglePeriod 0 := by
      refine Prod.ext (add_zero t).symm (Prod.ext (Prod.ext rfl ?_) (add_zero y).symm)
      exact (add_zero θ.2).symm
    rw [h]
    exact hf 0 (t, (θ, y))
  · have h : ((t, ((θ.1, θ.2 + 1), y)) : Phys) = (t, (θ, y)) + acousticPhysicalAnglePeriod 1 := by
      refine Prod.ext (add_zero t).symm (Prod.ext (Prod.ext ?_ rfl) (add_zero y).symm)
      exact (add_zero θ.1).symm
    rw [h]
    exact hf 1 (t, (θ, y))

theorem outerChartRef_height_periodic (hOp : OuterChartPeriodic O.Q) : OuterChartPeriodic (O.height ε) :=
  outerChartPeriodic_iff_turn.mpr fun ζ k ↦ by
    have h₁ : (ζ + outerChartTurn k).1 = ζ.1 := add_zero _
    change 1 - (ζ + outerChartTurn k).1 + ε ^ 2 * O.Q (ζ + outerChartTurn k) = 1 - ζ.1 + ε ^ 2 * O.Q ζ
    rw [outerChartPeriodic_iff_turn.mp hOp, h₁]

/-- Near the direction the words of the height through a fixed order are those of the profile. -/
theorem OuterChartRefGraph.words {t : ℝ} {y : UnitSphere} (H : OuterChartRefGraph ε J e F O h t y)
    (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h) (hO : O.Smooth) (hOp : OuterChartPeriodic O.Q)
    (n : ℕ) : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), ∀ v : List MixedLetter, v.length ≤ n → ∀ θ : Angles,
      dampingAmbientWord J h v (p.1, (θ, (p.2 : Space))) = dampingAmbientWord J (fun z ↦
        O.height ε (outerChartRefMap ε (ε * J) e F z)) v (p.1, (θ, (p.2 : Space))) := by
  let H' : Phys → ℝ := fun z ↦ O.height ε (outerChartRefMap ε (ε * J) e F z)
  have hH : ContDiff ℝ ∞ H' := (outerChartRef_contDiff_height hO).comp (outerChartRefMap _ _ e F).contDiff
  have hH'p : AcousticPhysicalPeriodic H' := outerChartRef_map_periodic (outerChartRef_height_periodic hOp) _ _ _ _
  let u : Phys → ℝ := fun z ↦ h z - H' z
  have hn {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ n f := hf.of_le (by exact_mod_cast le_top)
  have hup : DampingPeriodic u := damping_periodic fun i z ↦ by
    change h _ - H' _ = h _ - H' _
    rw [hhp i z, hH'p i z]
  have hzero : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), ∀ θ : Angles, u (p.1, (θ, (p.2 : Space))) = 0 :=
    H.mono fun p hp θ ↦ sub_eq_zero.mpr (hp θ)
  have hfin : {v : List MixedLetter | v.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  refine ((Filter.eventually_all_finite hfin).mpr fun v hv ↦
    outerExactWord_eq_zero_of_sphere (J := J) (hn (hh.sub hH)) hup hzero v hv).mono fun p hp v hv θ ↦ ?_
  have h₁ := congrFun (dampingAmbientWord_sub J (hn hh) (hn hH) v hv) (p.1, (θ, (p.2 : Space)))
  have h₂ := hp v hv θ
  exact sub_eq_zero.mp (h₁.symm.trans h₂)

/-- Section 6.3, for the proof of (6.9): the geometry and the scalars of the background of a chart
potential `g` in a cap, near a point of the slab. -/
theorem outerChartRef_local (S : OuterChartRefSetting ε J Ω e F) {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (hO : O.Smooth) (hOp : OuterChartPeriodic O.Q)
    (hg : ContDiff ℝ ∞ g) (hU : ∀ ζ, O.speed F ε ζ ≠ 0)
    (hUw : ∀ ζ, O.speed F ε ζ + w ζ ≠ 0) (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h)
    (hrate : ∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) (p : Fin 2 → OuterChartPoint → ℝ) {t : ℝ} {θ : Angles}
    {y : UnitSphere} (hgraph : OuterChartRefGraph ε J e F O h t (ρ (y : Space)))
    (hR : ∀ᶠ ζ in 𝓝 (outerChartRefMap ε (ε * J) e F (t, (θ, (ρ (y : Space) : Space)))),
      OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ) :
    let Ψ := outerChartRefMap ε (ε * J) e F
    let X := outerSlowRetract ρ
    let B := outerExactCapBackground .outgoing ε J Ω h (fun z ↦ g (Ψ z)) pole ρ
    ∀ᶠ z in 𝓝 ((t, (θ, (y : Space))) : ℝ × E), OuterChartRefGeometry (B z) ∧
      (B z).1.1.1.1 = O.d ε (Ψ (X z)) ∧ (B z).2.1.1.1 = O.speed F ε (Ψ (X z)) + w (Ψ (X z)) ∧
      (∀ j, outerChartRefSlopeOf (B z) j =
        ε ^ 2 * ∑ v, outerChartRefCoef e j v (X z).2.2 * outerDir (F.Y ε v) O.Q (Ψ (X z))) ∧
      outerChartRefTimeOf ε (B z) = (O.system F ε w p).A (Ψ (X z)) +
        ε ^ 2 / 4 * (∑ v, ⟪e v, (X z).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X z))) ^ 2 ∧
      outerChartRefReactionOf ε (B z) =
        -(outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) (Ψ (X z)) *
          (O.speed F ε (Ψ (X z)) + w (Ψ (X z)))⁻¹ ^ 2) -
          O.d ε (Ψ (X z)) / 4 * (∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) (Ψ (X z)) -
            (∑ v, ⟪e v, (X z).2.2⟫_ℝ * ∑ u, ⟪e u, (X z).2.2⟫_ℝ *
              outerDir (F.Y ε u) (outerDir (F.Y ε v) O.Q) (Ψ (X z)) +
                2 * J⁻¹ * ∑ v, ⟪e v, (X z).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X z)))) ∧
      (B z).1.2.1.1 0 = 1 / 2 * outerDir F.D (O.d₁ ε) (Ψ (X z)) ∧
      (∀ j : Fin 3, (B z).1.2.1.1 j.succ =
        1 / 2 * ∑ v, outerChartRefCoef e j v (X z).2.2 * outerDir (F.Y ε v) (O.d₁ ε) (Ψ (X z))) ∧
      ∀ L, outerChartRefResidualOf L (B z) =
        outerExactModel (ε * J) L (ε⁻¹ • Ω) (fun z ↦ g (Ψ z)) (h (X z), (X z).2) := by
  intro Ψ X B
  have hε : ε ≠ 0 := S.eps_pos.ne'
  have hX : ContDiff ℝ ∞ X := contDiff_outerSlowRetract hρ
  have hρc : Continuous ρ := Continuous.subtype_mk (f := fun y ↦ (ρ y : Space)) hρ.continuous fun y ↦ (ρ y).2
  have hc₁ : ContinuousAt (fun z : ℝ × E ↦ ((z.1, ρ z.2.2) : ℝ × UnitSphere)) (t, (θ, (y : Space))) :=
    (continuous_fst.prodMk (hρc.comp continuous_snd.snd)).continuousAt
  have hc₂ : ContinuousAt (fun z : ℝ × E ↦ Ψ (X z)) (t, (θ, (y : Space))) :=
    (Ψ.continuous.comp hX.continuous).continuousAt
  filter_upwards [hc₁.eventually (hgraph.words hh hhp hO hOp 2), hc₂.eventually hR.eventually_nhds]
    with z h₁ h₂
  have hy : ‖(X z).2.2‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ z.2.2).2
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := outerChartRef_scalars S hO hg hU hy
    (fun v hv ↦ h₁ v hv z.2.1) h₂ (hUw _) p
  have hv : outerChartRefVelocity J h (fun z ↦ g (Ψ z)) (z.1, z.2.1, (ρ z.2.2 : Space)) ≠ 0 := by
    refine (congrArg (· ≠ (0 : ℝ)) s₃).mpr (hUw _)
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := outerChartRef_capBackground (Ω := Ω) hε hh
    (hg.comp Ψ.contDiff) hrate pole (ρ z.2.2) (hcap z.2.2) z.1 z.2.1 hv
  refine ⟨c₁, c₂.trans ?_, c₃.trans s₃, fun j ↦ (c₄ j).trans (s₂ j), c₅.trans s₄, c₆.trans s₅, c₇.trans ?_,
    fun j ↦ (c₈ j).trans ?_, c₉⟩
  · refine (congrArg Neg.neg s₁).trans (neg_neg _)
  · refine (congrArg (fun a ↦ -a / (2 * ε)) s₆).trans ?_
    field_simp
    rfl
  · refine (congrArg (fun a ↦ -a / (2 * ε)) (s₇ j)).trans ?_
    field_simp
    rfl

end NLW
