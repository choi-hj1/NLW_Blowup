module

public import NLW.Acoustic.OuterSlowStartActual
public import NLW.Acoustic.OuterSlowRegion
public import NLW.Acoustic.OuterFinalDisks
import NLW.Angular.ChordAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution which starts from the actual transition layer

Section 4.5, Lemma 4.7. The traces of the comparison potential of the transition on the graph `s =
ε² Rs` satisfy (4.34) between the packets, `SeedTaperHistory.exists_outerSlowStart_data`. So Lemma
4.7 gives a solution on `ε² Rs ≤ s ≤ 3 / 2 + ε²` which starts from these traces, at all directions
with slow distance less than `18` from the set `outerFinalWide`, for `d ≥ 488`. The constant of the
bounds is chosen before the history.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Word" => List (Fin 3 × Fin 3)

namespace InwardPacketData

variable {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)

/-- The directions at slow distance at most `45` from the set `outerFinalWide` have distance at least `(d / 10 + 3) / J` from the packets,
for `d ≥ 488`. -/
theorem outerSlowStart_dist (hd : 488 ≤ d) {p y : UnitSphere} (hp : p ∈ P.outerFinalWide) (hy : J * dist y p ≤ 45) (c : Fin P.count)
    (q : UnitSphere) (hq : q ∈ P.packets c) : (d / 10 + 3) / J ≤ dist y q := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  obtain ⟨p', hp', hpp'⟩ := hp
  have h₁ := hp' c q hq
  have h₂ := mul_le_mul_of_nonneg_left (dist_triangle_left p' q p) hJ.le
  have h₃ := mul_le_mul_of_nonneg_left (dist_triangle_left p q y) hJ.le
  rw [div_le_iff₀ hJ, mul_comm (dist y q)]
  linarith only [h₁, h₂, h₃, hpp', hy, hd]

end InwardPacketData

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar : ℝ}

/-- Lemma 4.7 for the actual histories. The bounds `C` of the first slow coefficient, the lower
bound `0 < lo ≤ Γ` of the coefficient of the traces, the constant `c₀` of the graphs, a radius `Rs ≥
1` which satisfies `hmass`, and the order `m ≥ 8` give the constant `C₀`. Then for every history
with these bounds and `d ≥ 488`, traces `T` with its potentials, velocity and charge, constant `c₀`
and coefficient at least `lo`, and every transition approximation with right end `hi > Rs + 5 / 2`
there is a bound for `ε`. Below it there is a solution of the slow leading equation on `ε² Rs ≤ s ≤
3 / 2 + ε²`, over the directions with slow distance less than `18` from the set `outerFinalWide`,
which starts from the traces of the comparison potential of the transition on the graph `s = ε² Rs`.
It satisfies the bounds of the lemma with `C₀`. The trace of the potential is at most `1` there. The
height is, over the sphere and for `0 < s < ε² (hi - 5 / 2)`, the graph height with some correction
`e`. -/
theorem exists_outerSlowStart_solution {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) {lo : ℝ} (hlo : 0 < lo)
    (hΓ : lo ≤ outerSlowStartGamma N Λ aStar) (hℓ : 0 < seedTaperEll N Λ aStar) (c₀ : ℝ) {Rs : ℝ} (hRs : 1 ≤ Rs)
    (hmass : 4 * (4 * (|c₀| + outerSlowStartGamma N Λ aStar * (1 + Real.log Rs)) + 15 * outerSlowStartGamma N Λ aStar + 1) *
      (1 + Real.log Rs) ≤ Rs - 1) {m : ℕ} (hm : 8 ≤ m) : ∃ C₀ ≥ (0 : ℝ),
    ∀ {d : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d r₀), 488 ≤ d → H.OuterSlowStartHeat C →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → H.OuterExactQuietTraces T 0 → T.shift = c₀ →
      (∀ k, ∀ q ∈ H.family.atlas.dom k, lo ≤ T.gap k q) → ∀ {M' hi ε₀ : ℝ} {hM' : 0 < M'} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
      (hs : T.Small M' hi ε₀ hM' hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
      (hw : (H.family.atlas.layer M' hi ε₀ hM' hhi hε₀).Good w) {η : ℝ} (hη : 0 < η), Rs + 5 / 2 < hi →
      ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
        ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
        AcousticPhysicalPeriodic height →
        (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
          outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
            (i.1.eps ^ 2 * r, θ, (y : Space))) →
        let Ri := outerSlowStartVelocity (i.1.eps ^ 2 * Rs) height (H.seedInnerReference hs hw i)
        let Gi := outerSlowStartPotential (i.1.eps ^ 2 * Rs) height (H.seedInnerReference hs hw i)
        let D := outerSlowNear i.1.radius 18 (H.packet i.1).outerFinalWide
        ∃ V P : ℝ × Space → ℝ,
          OuterSlowSolution i.1.eps c₀ (seedTaperEll N Λ aStar) i.1.radius (i.1.eps ^ 2 * Rs) (3 / 2 + i.1.eps ^ 2) (m - 4) D
            Ri Gi V P ∧
          OuterSlowBounds i.1.eps (outerSlowStartGamma N Λ aStar) c₀ C₀ Rs i.1.radius (i.1.eps ^ 2 * Rs) (3 / 2 + i.1.eps ^ 2)
            (m - 5) D V P ∧ ∀ y ∈ D, |Gi (y : Space)| ≤ 1 := by
  obtain ⟨M, hM, hdata⟩ := exists_outerSlowStart_data (N := N) (Λ := Λ) (hN := hN) (hΛ := hΛ) hC hlo hΓ hℓ c₀ Rs m
  obtain ⟨C₀, hC₀, J₀, hev⟩ := eventually_exists_outerSlow_region hm (seedTaperEll N Λ aStar) hRs (hlo.trans_le hΓ) hM hM
    (by norm_num : (0 : ℝ) < 18) hmass
  have hrad : ∀ᶠ ε : ℝ in 𝓝[>] 0, J₀ ≤ ε ^ (-1 / 128 : ℝ) :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 128 : ℝ) < 0)).eventually_ge_atTop J₀
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.and hrad)
  have ht₀ : (0 : ℝ) < t := ht
  refine ⟨C₀, hC₀, ?_⟩
  intro d r₀ H hd hheat T hT hTr hc₀ hgap M' hi ε₀ hM' hhi hε₀ hs w hw η hη hr
  obtain ⟨ε₁, hε₁, hdata⟩ := hdata H (by linarith only [hd]) hheat hT hTr hc₀ hgap hs hw hη
    ⟨by linarith only [hRs], by linarith only [hr]⟩
  refine ⟨min ε₁ (t / 2), by positivity, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq Ri Gi D
  have hi₂ := hi'.trans (min_le_right _ _)
  obtain ⟨⟨-, hreg⟩, hJ₀⟩ := hsub (show i.1.eps ∈ Ioo 0 t from ⟨i.1.eps_pos, by linarith only [hi₂, ht₀]⟩)
  have hJ : J₀ ≤ i.1.radius := (show J₀ ≤ i.1.lossScale from hJ₀).trans (H.scales i.1).loss_le
  have href := H.contDiff_seedInnerReference hs hw hℓ i
  have hrad₀ : 0 < i.1.radius := zero_lt_one.trans_le (H.packet i.1).radius_ge_one
  have htr {p y : UnitSphere} (hp : p ∈ (H.packet i.1).outerFinalWide) (hy : i.1.radius * dist y p ≤ 45) :=
    hdata i (hi'.trans (min_le_left _ _)) hlink hh hhp heq y ((H.packet i.1).outerSlowStart_dist hd hp hy)
  have harc {p y : UnitSphere} (h : i.1.radius * sphericalArc y p < 45) : i.1.radius * dist y p ≤ 45 :=
    (mul_le_mul_of_nonneg_left (dist_le_sphericalArc y p) hrad₀.le).trans h.le
  have hcap : outerSlowCap 18 = 41 := by unfold outerSlowCap; norm_num
  obtain ⟨V, P, h₁, h₂⟩ := hreg i.1.radius hJ (H.packet i.1).outerFinalWide isOpen_univ (fun _ _ _ _ ↦ mem_univ _) Ri Gi
    (contDiff_outerSlowStartVelocity _ hh href).contDiffOn (contDiff_outerSlowStartPotential _ hh href)
    (fun p hp y v hy hv ↦ by
      rw [hcap] at hy
      have h := htr hp (harc (by linarith only [hy]))
      exact ⟨h.velocity v hv, h.source v hv⟩)
    (fun p hp y v hy hv₀ hv ↦ by
      rw [hcap] at hy
      exact (htr hp (harc (by linarith only [hy]))).word v hv₀ (by omega))
  refine ⟨V, P, h₁, h₂, fun y ⟨p, hp, hy⟩ ↦ (htr hp ?_).value⟩
  have h : i.1.radius * dist y p < 18 := hy
  linarith only [h]

end SeedTaperHistory

end NLW
