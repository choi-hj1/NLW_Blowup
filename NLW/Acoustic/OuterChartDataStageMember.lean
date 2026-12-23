module

public import NLW.Acoustic.OuterChartDataStageScenes
public import NLW.Acoustic.OuterChartDataLayerUniform
import Mathlib.Tactic.Linarith

/-! # The exact solutions for one member of a sequence of histories

Section 4.2, (4.10) and Section 4.4, Proposition 4.6. For one member of a sequence of histories and
a chart of small scale: if the chart has the property `OuterChartSolves` with constants which are
bounds for the comparison functions, then the exact outgoing solution from the transition layer of
the member exists on the disks of this chart. The bound for `ε` and the constant `T₁` of the
property depend on the member.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

variable {N Λ : ℕ} {ℓ : ℝ} {q J m : ℕ} {B : ℕ → ℝ} {c : ℝ}

namespace OuterChartStageScenes

variable {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c} {D : ∀ n, OuterChartLayer (A n).T J n}
  (U : OuterChartStageScenes A D)

/-- For the member `n` there are numbers `T₁` and `ε₃` with the following property. On a chart with
`ε ≤ ε₃` let `Dm ≥ 1` bound the derivatives of the comparison functions, let the profile have the
constant `K` through the order `m`, let its velocity be the one of the outgoing potential on the
graphs, and let the chart have the property `OuterChartSolves` with the constants `T₁`, `Γmax`, `Dm`
and `|Γmax| + C₂ + 1`. Then for all disks of radius `ρ ≥ 5 + 4 C` inside the disk of radius `r / 2`
there is an exact outgoing solution from the layer `D n`, whose outgoing potential is the one of the
data of the scene and whose initial potential `g₀` is at most `ε³` with two derivatives. The number
`C₂` bounds the function `β` of (4.16) over all charts, and the coefficients `Γ` lie between `c` and
`Γmax`. -/
theorem exists_member (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hq : m + 3 < q) (hqJ : q ≤ J + 2)
    {χ₂ : (Σ n, (A n).P) → ℝ × ℝ → ℝ} (hχ₂ : OuterChartCutoffs (fun p : Σ n, (A n).P ↦
      outerChartDisk (1 / 2 * (A p.1).r p.2)) (fun p ↦ (A p.1).inner p.2) χ₂)
    (h₀₁ : ∀ p y, χ₂ p y ∈ Icc (0 : ℝ) 1) {Γmax C₂ : ℝ}
    (hΓ : OuterChartDensity (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2) (fun p ↦ (A p.1).density p.2) c Γmax)
    (hγ : c ≤ Γmax) (hC₂ : 0 ≤ C₂)
    (hCb : ∀ p, ∀ z ∈ outerChartSlab ((A p.1).disk p.2), |U.matchConstant p z| ≤ C₂) (n : ℕ) :
    ∃ T₁, 0 ≤ T₁ ∧ ∃ ε₃ > (0 : ℝ), ∀ i (hi : (A n).scale i ≤ (U.scene n).e n), (A n).scale i ≤ ε₃ →
      ∀ {Dm K : ℝ}, 1 ≤ Dm → (∀ k, 1 ≤ k → k ≤ m + 1 + 1 → ∀ z, ‖iteratedFDeriv ℝ k
        (outerChartExtendedDensity c χ₂ (fun p ↦ (A p.1).density p.2) ⟨n, i⟩) z‖ ≤ Dm) →
      (∀ k ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ k (outerChartCut (χ₂ ⟨n, i⟩) (U.matchConstant ⟨n, i⟩)) z‖ ≤ Dm) →
      ∀ {χ' : ℝ → ℝ} {C Q : ℝ}, let I := (U.scene n).input ⟨(n, i), hi⟩
        let O := outerChartActual N Λ ((A n).scale i) I ((U.scene n).shift ⟨(n, i), hi⟩) χ'
        OuterChartProfileLE m K ((A n).scale i) ((A n).scale i ^ 2) O (outerChartActualFrame N Λ) →
        (∀ z ∈ outerChartGraphRegion ((A n).scale i ^ 2),
          OuterProfile.radialVelocity (outerChartPhysical N Λ ((A n).scale i) I)
            (O.graphPoint ((A n).scale i) z) = O.speed (outerChartActualFrame N Λ) ((A n).scale i) z) →
        OuterChartSolves N Λ m ((A n).scale i) ((A n).scale i ^ 2) I ((U.scene n).shift ⟨(n, i), hi⟩) χ'
          C Q Γmax Dm (|Γmax| + C₂ + 1) (outerChartStart n) T₁ →
        ∀ {ρ : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ ρ →
          (∀ y, bootRadius o y < ρ → y ∈ outerChartInner (1 / 2) (A n).r i) →
          ∃ O G w₀ g₀ W w p, OuterChartLayerSolution N Λ (A n).lam ℓ m (D n) ((A n).j i)
            (3 / 4 * (A n).r i) K C Q (ρ - 2) o O (outerChartPhysical N Λ ((A n).scale i) I) G w₀ g₀ W w p ∧
              ∀ (Y : InwardTraceParameters) (u : List BootLetter), u.length ≤ 2 →
                |outerChartWord outerChartDirection u g₀ Y| ≤ (A n).scale i ^ 3 := by
  obtain ⟨T₁, hT₁, ε₃, hε₃, hsol⟩ := (A n).link.exists_exact_of_solves hN hΛ (A n).shear (A n).one_le
    (A n).disk_eq (A n).flat (A n).growth hq hqJ (A n).residual (U.facts n)
      (χ₂ := fun i ↦ χ₂ ⟨n, i⟩) (hχ₂.reindex (Sigma.mk n)) (fun i ↦ h₀₁ ⟨n, i⟩) (Γmax := Γmax) hγ
        ⟨hΓ.pos, fun k ↦ (hΓ.bounded k).reindex (Sigma.mk n), fun i ↦ hΓ.mem ⟨n, i⟩⟩ hC₂
          (fun i ↦ hCb ⟨n, i⟩) n
  refine ⟨T₁, hT₁, ε₃, hε₃, ?_⟩
  intro i hi hi₃ Dm K hDm hD₁ hD₂ χ' C Q I O hprof hout hsolves ρ o hρ hy
  obtain ⟨w₀, g₀, G, W, w, p, hE, hdata, hsmall, hctrl, hword⟩ := hsol i hi hi₃ hDm hD₁ hD₂ hsolves hρ hy
  refine ⟨O, G, w₀, g₀, W, w, p, ⟨hprof, hout, fun q hq₁ hq₂ ↦ (U.scene n).rise_eq ⟨(n, i), hi⟩ hq₁ hq₂,
    hE, fun Y hY ↦ (hdata Y hY).1.trans ?_, fun Y hY ↦ (hdata Y hY).2.trans ?_, hsmall, hctrl⟩, hword⟩
  · obtain ⟨-, hgr, -, hpot⟩ := U.layer n
    unfold outerChartLayerPotential
    rw [hgr, hpot]
    rfl
  · obtain ⟨-, hgr, hlay, -⟩ := U.layer n
    unfold outerChartLayerVelocity
    rw [hgr, hlay]
    rfl

end OuterChartStageScenes

end NLW
