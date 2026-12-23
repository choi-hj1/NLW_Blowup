module

public import NLW.Acoustic.OuterChartRefMatched
public import NLW.Acoustic.OuterChartDataLayerInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison functions about all packets, with the outgoing potentials

Section 4.3, (4.15), Proposition 4.6 and Section 6.3. This is the theorem
`exists_outerChartRef_matched` for exact outgoing solutions in the sense of
`OuterChartLayerMatchedInput`: the outgoing potentials of all charts are those of one family of
outgoing data, which is chosen before the chart, and the initial potential of the difference is at
most `ε³` in the words of length at most two. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The theorem `exists_outerChartRef_matched` with the outgoing data. The hypothesis is `OuterChartLayerMatchedInput` for the
envelopes of the packets and the mean `H.outerChartMean` of the inward potential, instead of `OuterChartLayerMatched`. The conclusion
contains a family `I` of outgoing data, chosen after the history and the layer, together with `ε₁`, and before the pair `u` and the
packet; it belongs to the charts about the packets for the scales `ε ≤ ε₁` in the sense of `OuterChartLayerInput`. The outgoing
potential of the solution on the chart about the packet `l` is `outerChartPhysical N Λ ε (I ⟨u, l⟩)`, and the initial potential `g₀` of the
difference is at most `ε³` in all words of coordinate derivatives of length at most two. The other hypotheses and conclusions are those
of `exists_outerChartRef_matched`. -/
theorem exists_outerChartRef_matched_input {N Λ : ℕ} (hNl : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {M m : ℕ} (hM : M + 7 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q p₀ : ℕ,
      ∀ P ≥ p₀, ∀ A : ℕ, ∃ Nj : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n) {ℓ : ℝ}, OuterChartLayerMatchedInput N Λ (outerChartPacketEnvelope H.family)
        H.outerChartMean H.outerChartIndex H.outerChartRadiusOf ℓ m B D → ∃ ε₁ > (0 : ℝ), ∃ I : H.OuterChartPackets → OuterChartInput,
      OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
        H.outerChartRadiusOf ℓ ε₁ I ∧ ∀ u : H.Index, u.eps ≤ ε₁ →
      ∀ {α J s₀ η : ℝ} {Hs : Angles × Space → ℝ} (hη : 0 < η) {e height : Phys → ℝ},
      u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J → |α| ≤ u.eps ^ Nj → |u.eps ^ 2 * ℓ| ≤ 1 →
      s₀ ≤ u.eps ^ 2 * outerChartStart n / 2 → SeedTaperHistory.OuterExactQuietLink T u Hs →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ l : Fin (H.packet u).count, ∃ (C Q : ℝ) (O : OuterProfile) (G : OuterChartPoint → ℝ)
        (w₀ g₀ : InwardTraceParameters → ℝ) (W : Set OuterChartPoint) (w : OuterChartPoint → ℝ)
        (p : Fin 2 → OuterChartPoint → ℝ) (g : OuterChartPoint → ℝ),
        (0 ≤ C ∧ C ≤ B ∧ 0 ≤ Q ∧ Q ≤ B) ∧
        OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale) B C Q
          (5 / 2 * u.packetScale - 2) 0 O (outerChartPhysical N Λ u.eps (I ⟨u, l⟩)) G w₀ g₀ W w p ∧
        (∀ (Y : InwardTraceParameters) (v : List BootLetter), v.length ≤ 2 →
          |outerChartWord outerChartDirection v g₀ Y| ≤ u.eps ^ 3) ∧ ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
          bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
            OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) ∧
        let Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
          (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)
        ContDiff ℝ ∞ Gc ∧ AcousticPhysicalPeriodic Gc ∧
        ∀ {κ : Type} [Fintype κ] {R : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R →
          u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale →
        ∀ i, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          (ρ i y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R cen (some k)) →
            OuterExactPointBounds .outgoing M Cc (1 / 12 * t) (u.eps ^ P)⁻¹ (u.eps ^ (1 / 2 : ℝ))
              (u.eps ^ (9 / 4 : ℝ)) u.eps (u.eps ^ P) (u.eps ^ A) s₀ Cr u.eps α (u.eps ^ 2 * ℓ) J (outerGlobalClock N)
                (outerExactCapWord .outgoing u.eps J (outerGlobalClock N) height Gc (pole i) (ρ i)
                  (t, (θ, (y : Space)))) := by
  obtain ⟨Rm, hRm, hmain⟩ := exists_outerChartRef_of_solution hNl hΛ hnet hM hB
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, hmain⟩ := hmain n hn
  refine ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, fun P hP A ↦ ?_⟩
  obtain ⟨Nj, hmain⟩ := hmain P hP A
  refine ⟨Nj, fun {hN aStar d r H T} hin hout hshift {J₀} D {ℓ} hmatch ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmain⟩ := hmain hin hout hshift D (ℓ := ℓ)
  obtain ⟨C, hC, hCB, ε₂, hε₂, I, hI, hmatch⟩ := hmatch
  refine ⟨min ε₁ (min ε₂ ((8 * B + 7) ^ 256)⁻¹), by positivity, I,
    hI.anti ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro u hu α J s₀ η Hs hη e height hJ hJN hα hL hs₀ hHs hh hhp hrate hheight l
  obtain ⟨hρ, hdisk⟩ := outerChartRef_matched_disk u l hB hCB (hu.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Q, hQ, hQB, O, G, w₀, g₀, W, w, p, hsol, hg₀⟩ := hmatch ⟨u, l⟩
    (hu.trans ((min_le_right _ _).trans (min_le_left _ _))) (ρ := 5 / 2 * u.packetScale) (o := 0) hρ hdisk
  have hb : 3 / 4 * H.outerChartRadiusOf ⟨u, l⟩ = 15 / 4 * u.packetScale := by
    change 3 / 4 * (5 * u.packetScale) = _
    ring
  rw [hb] at hsol
  obtain ⟨g, h₁⟩ := hmain u (hu.trans (min_le_left _ _)) hη hJ hJN hα hL hs₀ hHs hh hhp hrate hheight l hC hCB hQB hsol
  exact ⟨C, Q, O, G, w₀, g₀, W, w, p, g, ⟨by linarith only [hC], hCB, hQ, hQB⟩, hsol, hg₀, h₁⟩

end NLW
