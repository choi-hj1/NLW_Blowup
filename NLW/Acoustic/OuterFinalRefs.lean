module

public import NLW.Acoustic.OuterFinalDisks
public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterChartRefInput
public import NLW.Acoustic.OuterExactPlacement
public import NLW.Acoustic.OuterExactQuietCubic
public import NLW.Acoustic.SeedInnerReference
public import NLW.Acoustic.SeedFixedPointLow

/-! # The references of the exact undamped phase for the actual histories

Section 6.4, Theorem 2. This module contains only definitions: the comparison functions of the final
composition for one history, its traces `T`, one transition layer `D` and one index `u`, and the
statement that a function `U` is close to them.

* Through the transition the comparison function is `H.seedInnerReference D.small D.good ⟨u, _⟩`, the inward potential plus the potential of
  the layer `D`, for the graphs up to `s = ε² R₀`, `R₀ = outerChartStart n = n + 2`.
* After it the comparison function is joined from pieces: a function `Gs`, equal to a solution of
  Lemma 4.7 near the directions far from the packets, and for every chart `l` a function `Gl l`,
  equal to an exact outgoing solution which starts from the layer.
* The disks have the scale `d / 6` about the single packet centers, for `d ≥ 600`. The disk of the packet `k = (l, q)` uses `Gl l`. The slow set of
  these disks contains the set `𝒪` of `outerSlowCenters` (`InwardPacketData.outerFinal_centers_subset`), and a direction outside of `𝒪` lies in a disk
  (`InwardPacketData.exists_outerFinal_disk`).

The order of the choices in the composition is: the angular parameters, `d`, the histories of all lengths, `c₀`; the bounds `B` and `c` of the
traces; the net of caps and the order `m` of the comparison; the constant `K` of the outgoing solutions; `R₀`; the start `Rs < R₀` of the slow solution;
the right end `hi = R₀ + 2 X + 3`, `X = 2 |B 0| + 1`, of the logarithmic interval; the constants of
the transition and of the references; `M₁ < M₁'` and `R₁ > R₀`; the constant `C₂` of the outgoing
comparison and the exponent `p` of the polynomial bounds, which may depend on the larger number `M₁'`
(called `M₁` in `exists_outerFinal_layer`) and on `R₁`; the accuracies; the length of the history, its traces and the layer; and the bound for `ε`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The function `Gs` is a slow reference over the set `K` of directions: there is a solution `V`,
`P` of Lemma 4.7 on `ε² Rs ≤ s ≤ 3 / 2 + ε²` over an open set which contains `K`, on the sphere of
radius `Q`, with the bounds of the lemma through order `M + 2` with the constants `Γ` and `C₀`, and
with at least `M + 3` derivatives of the velocity; the trace of the potential has polynomial size;
and `Gs` is a periodic function of class `C ^ (M + 4)` which does not depend on the angles and is
equal to `P` at the slow time near `K`. -/
structure OuterFinalSlow (ε c₀ ℓ Q Rs C₀ Γ : ℝ) (M : ℕ) (K : Set UnitSphere) (Gs : Phys → ℝ) : Prop where
  solution : ∃ (k : ℕ) (D : Set UnitSphere) (Ri Gi : Space → ℝ) (V P : ℝ × Space → ℝ),
    OuterSlowSolution ε c₀ ℓ Q (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) k D Ri Gi V P ∧
    OuterSlowBounds ε Γ c₀ C₀ Rs Q (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) (M + 2) D V P ∧ M + 3 ≤ k ∧ IsOpen D ∧ K ⊆ D ∧
    (∀ y ∈ K, |Gi (y : Space)| ≤ (ε ^ (3 * (M + 2)))⁻¹) ∧
    ∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) → ∀ y ∈ K,
      ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)), Gs (x.1, (0, x.2)) = P (roundSlowPacketTime ε c₀ x.1, x.2)
  smooth : ContDiff ℝ (M + 4 : ℕ) Gs
  periodic : AcousticPhysicalPeriodic Gs
  angles : ∀ (κ : ℝ) (θ θ' : Angles) (x : Space), Gs (κ, (θ, x)) = Gs (κ, (θ', x))

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas} {J₀ n : ℕ} (D : OuterChartLayer T J₀ n)

/-- The function `Gl` is the chart reference of the chart `l` of the index `u`: it is a smooth periodic function `g` on the chart, read on the lifted section, and
`g` is near the graphs with radius coordinate at most `1 + 2 u.packetScale` the exact outgoing
solution `G` which starts from the layer. The outgoing potential of the solution is the physical one
of the data `I ⟨u, l⟩`, for a family `I`
of outgoing data on the charts of the packets, and the initial potential `g₀` of the difference is at most `ε³` with two derivatives. The conditions are those in the conclusion of `exists_outerChartRef_matched_input`:
the constant `K` and the order `m` of the solution, the constant `C₁`, the order `M` and the exponent `q` of the chart bounds, and the radius `J` of the section. -/
@[expose] def OuterFinalChart (I : H.OuterChartPackets → OuterChartInput) (ℓ K C₁ J : ℝ) (m M q : ℕ) (u : H.Index) (l : Fin (H.packet u).count) (Gl : Phys → ℝ) : Prop :=
  ∃ (C Q : ℝ) (O : OuterProfile) (G : OuterChartPoint → ℝ) (w₀ g₀ : InwardTraceParameters → ℝ) (W : Set OuterChartPoint)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (g : OuterChartPoint → ℝ),
    (0 ≤ C ∧ C ≤ K ∧ 0 ≤ Q ∧ Q ≤ K) ∧
    OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale) K C Q
      (5 / 2 * u.packetScale - 2) 0 O (outerChartPhysical N Λ u.eps (I ⟨u, l⟩)) G w₀ g₀ W w p ∧
    (∀ (Y : InwardTraceParameters) (v : List BootLetter), v.length ≤ 2 → |outerChartWord outerChartDirection v g₀ Y| ≤ u.eps ^ 3) ∧
    ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
    (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
      bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
        OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) ∧
    Gl = fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)

/-- The references of the outgoing interval for the index `u`: the generator radius `J`, the smooth height of the graphs, which on
`0 < s < 3 / 2` is the graph height of the history with an extension `η` of the outgoing profile and the correction `Hs` of the traces and which is simple far from the packets, the slow
reference over the directions at slow distance at most `17` from the set `outerFinalFar`, and the chart references with the family `I` of outgoing data. -/
structure OuterFinalRefs (I : H.OuterChartPackets → OuterChartInput) (ℓ K C₁ Rs C₀ Γ : ℝ) (m M q : ℕ) (u : H.Index) (J : ℝ) (height Gs : Phys → ℝ)
    (Gl : Fin (H.packet u).count → Phys → ℝ) : Prop where
  radius : u.eps * J = u.radius
  height_smooth : ContDiff ℝ ∞ height
  height_periodic : AcousticPhysicalPeriodic height
  height_rate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0
  height_eq : ∃ (η : ℝ) (hη : 0 < η) (Hs : Angles × Space → ℝ) (e : Phys → ℝ), ContDiff ℝ ∞ Hs ∧
    AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) ∧ OuterExactQuietLink T u Hs ∧ ContDiff ℝ ∞ e ∧
    ∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
      outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))
  height_simple : ∀ t : ℝ, 0 < t → t ≤ 3 / 2 → ∀ (θ : Angles), ∀ y ∈ (H.packet u).outerFinalWide,
    |height (t, (θ, (y : Space))) - (1 - t + u.eps ^ 2 * T.shift)| ≤ u.eps ^ 7
  slow : OuterFinalSlow u.eps T.shift ℓ u.radius Rs C₀ Γ M (H.packet u).outerFinalWide Gs
  chart : ∀ l, H.OuterFinalChart D I ℓ K C₁ J m M q u l (Gl l)

/-- **The closeness of the exact undamped phase to its references.** The function `U` of the height, the angles of period one and the direction has the
following properties for the graphs of `height` from `s₀` to `3 / 2`. Every point with `-1 / 4 ≤ κ` below the graph `s₀` lies on a graph
with parameter in `[s₀, 3 / 2)`. At the points of the graphs with `κ ≥ -1 / 4` the mixed words of length one and two of the difference of `U` and the
reference are at most `ε ^ 5`, in the form `OuterPhaseExpandClose` with the rotations divided by the radius `ε J` of the packets: up to
`s = ε² R₀` included for the transition reference; and for `ε² R₀ < s < 3 / 2` for the slow reference `Gs` over the slow set of the disks of scale `d / 6` about the
packets, and for the chart reference `Gl k.1` over the support of the cutoff of the disk `k`. -/
structure OuterFinalClose (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀) (s₀ : ℝ) (height Gs : Phys → ℝ)
    (Gl : Fin (H.packet u).count → Phys → ℝ) (U : Phys → ℝ) : Prop where
  cover : ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ), -(1 / 4 : ℝ) ≤ κ → κ ≤ height (s₀, (θ, (y : Space))) →
    ∃ t ∈ Ico s₀ (3 / 2), height (t, (θ, (y : Space))) = κ
  transition : ∀ t ∈ Icc s₀ (u.eps ^ 2 * outerChartStart n), ∀ (θ : Angles) (y : UnitSphere),
    -(1 / 4 : ℝ) ≤ height (t, (θ, (y : Space))) →
      OuterPhaseExpandClose u.radius u.eps U (H.seedInnerReference D.small D.good ⟨u, hu⟩)
        (height (t, (θ, (y : Space))), (θ, (y : Space)))
  slow : ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles),
    ∀ y ∈ outerExactSlowSet u.radius (d / 6) (H.packet u).outerFinalCenter, -(1 / 4 : ℝ) ≤ height (t, (θ, (y : Space))) →
      OuterPhaseExpandClose u.radius u.eps U Gs (height (t, (θ, (y : Space))), (θ, (y : Space)))
  chart : ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere) (k : (H.packet u).OuterFinalIndex),
    (y : Space) ∈ tsupport (outerExactPartition u.radius (d / 6) (H.packet u).outerFinalCenter (some k)) →
      -(1 / 4 : ℝ) ≤ height (t, (θ, (y : Space))) →
        OuterPhaseExpandClose u.radius u.eps U (Gl k.1) (height (t, (θ, (y : Space))), (θ, (y : Space)))

end SeedTaperHistory

end NLW
