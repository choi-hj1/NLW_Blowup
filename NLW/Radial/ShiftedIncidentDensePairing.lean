module

public import NLW.Radial.ShiftedIncidentPhysicalEstimate

/-! # Dense-core radial-shoot extensions and compact scale bounds

Proposition 5.7, (5.40), and Section 6.5: construct bounded radial-shoot operators on all of
`JoinedL2Source` by continuously extending operators defined on a dense linear submodule `Ssrc n`,
prove that membership in `joinedDirichletEnergy` and the weak equation identity `lhs = rhs`
propagate from the dense core by closure, prove finite-superposition norm bounds for the unaveraged
shell multiplier core, establish uniform pointwise bounds on the continuous physical transfer scales
`joinedShellSourceScale` and `joinedBallInverseSourceScale` by compactness of their forcing domains,
and restate
`ShiftedIncidentPhysicalEstimate.eventually_exists_orderIndexed_periodicEnergySolvers_of_incidentPhysicalEstimates`
with the dense-core extension of `shoot`, `_hmem`, `_hGshoot`, and the source scale bounds in
`_hshootMode` discharged.

The matched radial-shoot operators on the dense submodules, the uniform
pointwise bounds on `Kb`, `Kx`, and `q.snd`, the `1 / 8` baseline signed
multiplier margin, and the wave/damping commutator bound remain explicit
inputs.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

section CompactSourceScales

variable {R a b α L δ ε : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}

/-- Uniform pointwise bound on any continuous real-valued function on a
compact topological space. -/
private theorem exists_nonneg_abs_le_of_compact {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : X, |f z| ≤ M := by
  by_cases hX : Nonempty X
  · obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := X))
      f.continuous.abs.continuousOn
    refine ⟨|f z₀|, abs_nonneg _, fun z => hz₀ (Set.mem_univ z)⟩
  · refine ⟨0, le_rfl, fun z => (hX ⟨z⟩).elim⟩

/-- The least nonnegative uniform bound (the sup norm) of a continuous
function on a compact space exists. -/
private theorem exists_isLeast_abs_le_of_compact {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, ℝ)) :
    ∃ M : ℝ, IsLeast {M : ℝ | 0 ≤ M ∧ ∀ z : X, |f z| ≤ M} M := by
  by_cases hX : Nonempty X
  · obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := X))
      f.continuous.abs.continuousOn
    exact ⟨|f z₀|, ⟨abs_nonneg _, fun z => hz₀ (Set.mem_univ z)⟩,
      fun M' hM' => hM'.2 z₀⟩
  · exact ⟨0, ⟨le_rfl, fun z => (hX ⟨z⟩).elim⟩, fun M' hM' => hM'.1⟩

/-- Proposition 5.7, (5.40): the shell source transfer scale `joinedShellSourceScale` admits a
uniform nonnegative pointwise bound on the compact domain `ShellForcingDomain a b`. -/
theorem exists_nonneg_bound_joinedShellSourceScale
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) :
    ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ z : ShellForcingDomain a b,
      |joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z| ≤ Ms :=
  exists_nonneg_abs_le_of_compact (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd)

/-- Proposition 5.7, (5.40): the ball inverse source transfer scale `joinedBallInverseSourceScale`
admits a uniform nonnegative pointwise bound on the compact domain `BallForcingDomain R`. -/
theorem exists_nonneg_bound_joinedBallInverseSourceScale
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ z : BallForcingDomain R,
      |joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z| ≤ Mi :=
  exists_nonneg_abs_le_of_compact (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀)

end CompactSourceScales

section FiniteSuperposition

variable {a b S : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): width-uniform `L²` bound on a finite superposition of shell multiplier
cores `U i + (MV i + (ε * lam) • F i)` in terms of the sum of the individual mode energy square
roots. -/
theorem norm_sum_shiftedNativeMultiplierCore_le {ι : Type*} (s : Finset ι)
    {U Vx F MV : ι → Hx} {Ib A₀ : ι → ℝ} {ε lam K : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hK : 0 < K)
    (hIb : ∀ i ∈ s, 0 ≤ Ib i)
    (hF : ∀ i ∈ s, ‖F i‖ ≤ 4 * K / ε * ‖U i‖)
    (hMV : ∀ i ∈ s, ‖MV i‖ ≤ 5 * lam * ‖Vx i‖) :
    ‖∑ i ∈ s, (U i + (MV i + (ε * lam) • F i))‖ ≤
      (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K)) *
        ((Real.sqrt ε)⁻¹ *
          ∑ i ∈ s, Real.sqrt (Ib i + ε *
            (‖U i‖ ^ 2 + (lam / K) * ‖Vx i‖ ^ 2 + lam * A₀ i ^ 2))) := by
  calc
    ‖∑ i ∈ s, (U i + (MV i + (ε * lam) • F i))‖
      ≤ ∑ i ∈ s, ‖U i + (MV i + (ε * lam) • F i)‖ := norm_sum_le s _
    _ ≤ ∑ i ∈ s, (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K)) *
          ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib i + ε *
            (‖U i‖ ^ 2 + (lam / K) * ‖Vx i‖ ^ 2 + lam * A₀ i ^ 2))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact norm_shiftedNativeMultiplierCore_le hε hlam hK (hIb i hi) (hF i hi) (hMV i hi)
    _ = (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K)) *
          ((Real.sqrt ε)⁻¹ *
            ∑ i ∈ s, Real.sqrt (Ib i + ε *
              (‖U i‖ ^ 2 + (lam / K) * ‖Vx i‖ ^ 2 + lam * A₀ i ^ 2))) := by
        simp only [← Finset.mul_sum]

end FiniteSuperposition

section DenseCoreExtension

variable {R a b S : ℝ} {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1

/-- Extend a bounded linear shoot operator defined on a dense submodule of
`JoinedL2Source` continuously to the whole source space. -/
noncomputable def incidentDenseShootExtension
    (Ssrc : Order → Submodule ℝ Src)
    (shoot₀ : ∀ n, Ssrc n →L[ℝ] E)
    (n : Order) : Src →L[ℝ] E :=
  (shoot₀ n).extend (Ssrc n).subtypeL

/-- On the dense source submodule, `incidentDenseShootExtension` agrees with
the given core operator. -/
theorem incidentDenseShootExtension_apply
    (Ssrc : Order → Submodule ℝ Src)
    (hDsrc : ∀ n, Dense (Ssrc n : Set Src))
    (shoot₀ : ∀ n, Ssrc n →L[ℝ] E)
    (n : Order) (g : Ssrc n) :
    incidentDenseShootExtension Ssrc shoot₀ n (g : Src) = shoot₀ n g :=
  ContinuousLinearMap.extend_eq (shoot₀ n)
    (hDsrc n).denseRange_subtypeVal isometry_subtypeVal.isUniformInducing g

/-- Proposition 5.7, (5.40): propagate Dirichlet energy membership from a dense source submodule to
all of `JoinedL2Source` using closure of `joinedDirichletEnergy`. -/
theorem incidentDenseShootExtension_hmem
    {J : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (Ssrc : Order → Submodule ℝ Src)
    (hDsrc : ∀ n, Dense (Ssrc n : Set Src))
    (hclosed : ∀ n, IsClosed
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) : Set E))
    (shoot₀ : ∀ n, Ssrc n →L[ℝ] E)
    (hmem₀ : ∀ n (g : Ssrc n),
      shoot₀ n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)) :
    ∀ n g, incidentDenseShootExtension Ssrc shoot₀ n g ∈
      joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) := by
  intro n g
  have hpre : IsClosed ((incidentDenseShootExtension Ssrc shoot₀ n) ⁻¹'
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) : Set E)) :=
    (hclosed n).preimage (incidentDenseShootExtension Ssrc shoot₀ n).continuous
  refine (hDsrc n).induction (fun x hx => ?_) hpre g
  change incidentDenseShootExtension Ssrc shoot₀ n (⟨x, hx⟩ : Ssrc n) ∈ _
  rw [incidentDenseShootExtension_apply Ssrc hDsrc]
  exact hmem₀ n ⟨x, hx⟩

/-- Proposition 5.7, (5.40): propagate the weak equation identity `lhs = rhs` from a dense source
submodule to all of `JoinedL2Source` by continuity. -/
theorem incidentDenseShootExtension_hGshoot
    {Q : Type*}
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (Ssrc : Order → Submodule ℝ Src)
    (hDsrc : ∀ n, Dense (Ssrc n : Set Src))
    (shoot₀ : ∀ n, Ssrc n →L[ℝ] E)
    (hGshoot₀ : ∀ n (g : Ssrc n) q, lhs n q (shoot₀ n g) = rhs n q g) :
    ∀ n g q, lhs n q (incidentDenseShootExtension Ssrc shoot₀ n g) = rhs n q g := by
  intro n g q
  refine (hDsrc n).induction (fun x hx => ?_)
    (isClosed_eq ((lhs n q).continuous.comp
      (incidentDenseShootExtension Ssrc shoot₀ n).continuous)
      (rhs n q).continuous) g
  change lhs n q (incidentDenseShootExtension Ssrc shoot₀ n (⟨x, hx⟩ : Ssrc n)) = _
  rw [incidentDenseShootExtension_apply Ssrc hDsrc]
  exact hGshoot₀ n ⟨x, hx⟩ q

end DenseCoreExtension

section Consumer

variable {R a b S R₀ α L δ ε₀ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "Kernels" => Order → ℝ → C(Annulus, E →L[ℝ] ℝ)

/-- Theorem 3 (Section 6.5), and Proposition 5.7, (5.40): instantiate
`ShiftedIncidentPhysicalEstimate.eventually_exists_orderIndexed_periodicEnergySolvers_of_incidentPhysicalEstimates`
by constructing `shoot` via `incidentDenseShootExtension` from bounded radial-shoot operators on
dense source submodules `Ssrc n`, discharging `_hmem` and `_hGshoot` by closure and continuity, and
discharging the uniform transfer scale bounds `Ms`, `Mi` inside `_hshootMode` by compactness of
`ShellForcingDomain a b` and `BallForcingDomain R`.

The dense-core shoot operators, closure of `joinedDirichletEnergy`, uniform
pointwise bounds on `Kb`, `Kx`, and `q.snd`, the `1 / 8` baseline signed
multiplier margin, and the wave/damping commutator estimate remain explicit
inputs. -/
theorem eventually_exists_orderIndexed_periodicEnergySolvers_of_denseCoreShoots
    {J Q : Type*} (hR : 0 < R) (hab : a < b)
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (hclosed : ∀ n, IsClosed
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) : Set E))
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (Ssrc : Order → Submodule ℝ Src) (hDsrc : ∀ n, Dense (Ssrc n : Set Src))
    (lam K ρ Cb : Order → ℝ) (hlam : ∀ n, 0 < lam n) (hK : ∀ n, 0 < K n)
    (hρ : ∀ n, 0 < ρ n) (hCb : ∀ n, 0 ≤ Cb n) (S₀ : Order → Hx →L[ℝ] Hx)
    (Snorm : ℝ) (hSnorm : ∀ n, ‖S₀ n‖ ≤ Snorm) (hSnorm0 : 0 ≤ Snorm)
    (P : Order → ℝ → Core → E →L[ℝ] ℝ) (P₀ : Order → Core → E →L[ℝ] ℝ)
    (hP : ∀ n v, Tendsto (fun τ => P n τ v) (𝓝[>] 0) (𝓝 (P₀ n v)))
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (embed : Order → V →L[ℝ] E)
    (A : Order → PeriodicEnergyCoefficients I R₀)
    (hform : ∀ n (u v : Core),
      (L₀ n v + (P₀ n v + (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        periodicEnergyForm dirs R₀ (A n) (periodicDirichletCoreInclusion dirs R₀ u)
          (periodicDirichletCoreInclusion dirs R₀ v))
    {B₀ p Cx CbChart Cq : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCbChart : 0 ≤ CbChart) (hCq : 0 ≤ Cq)
    (hp : p < B₀ - (max mx (max mb mt) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (hε : ε ∈ Ioo 0 ε₀)
    (_hlen : ∀ n, b - a ≤ 4 * K n / ε)
    (_hρsq : ∀ n, ε * (Cb n + (1 + (b - a) ^ 2) / ε + (ε * (lam n / K n))⁻¹ + (ε * lam n)⁻¹) ≤
      ρ n ^ 2)
    (shoot₀ : ∀ n, Ssrc n →L[ℝ] E)
    (_hmem₀ : ∀ n (g : Ssrc n),
      shoot₀ n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (_hGshoot₀ : ∀ n (g : Ssrc n) q, lhs n q (shoot₀ n g) = rhs n q g)
    (_hLcomb : ∀ n v u, Tendsto (fun j => (combine n v j).sum fun q c => c * lhs n q u)
      atTop (𝓝 (L₀ n v u)))
    (_hF : ∀ n v f, Tendsto (fun j => (combine n v j).sum fun q c => c * rhs n q f)
      atTop (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v f)))
    (_hsplit : ∀ n τ, 0 < τ → ∀ v,
      (shiftedNativeSourceTest dirs hb hx hμ v).comp
          (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ) =
        P n τ v + (innerSL ℝ (w n v)).comp
          ((shiftedOrderShellSandwich M n τ).comp (joinedFluxSlot R a b S)))
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (_hread : ∀ n u, embed n (T n u) = u.val)
    (_hcoreMode : ∀ Ms Mi : ℝ,
      IsLeast {M : ℝ | 0 ≤ M ∧ ∀ z : ShellForcingDomain a b,
        |joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z| ≤ M} Ms →
      IsLeast {M : ℝ | 0 ≤ M ∧ ∀ z : BallForcingDomain R,
        |joinedBallInverseSourceScale ε α L hε.1 hα hL hd hd₀ z| ≤ M} Mi →
      ∀ n τ, 0 < τ → ∀ (g : Ssrc n),
      let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
        ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (shoot₀ n g)
      let Is := joinedShellForcingStripIsometry a b S
      ∃ (pm : JoinedSmoothJetMode R a b) (MV : Hx)
        (Ib Z Mb Mo Bw Cw rw : ℝ)
        (j m Nw : ℕ) (Wop : Hx →L[ℝ] Hx) (Lw : Hx)
        (tb : Lp ℝ 2 (ballForcingMeasure R ρb)),
        let u := pm.jet ε Ω S hR hab
        let U := u.snd.fst 1
        let Vx := u.snd.fst 2
        let F := u.snd.fst 0
        let A₀ := ‖u.snd.snd‖
        let Mv := U + (MV + (ε * lam n) • F)
        let Tv := joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n) U
        let W := Mv + ε • Tv
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        let err := ⟪Lw + (-(ε * Bw)) • U, ε • Tv⟫_ℝ +
          ε * ((j : ℝ) + 1 / 2) *
            ⟪joinedPairingMultiplier (joinedShellAverage a b S τ) Wop U, U⟫_ℝ
        let km := 1 + 5 * Real.sqrt (lam n * K n) + 4 * (lam n * K n)
        let αx := Real.sqrt ((shellForcingMeasure a b S 1).real Set.univ)
        let αb := Real.sqrt ((ballForcingMeasure R ρb).real Set.univ)
        u = shoot₀ n g ∧
        U = joinedFluxSlot R a b S (shoot₀ n g) ∧
        0 ≤ Ib ∧ ‖u.fst‖ ^ 2 ≤ Cb n * Ib ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        Real.sqrt E₀ ≤ Z ∧ Z ^ 2 ≤ ε ^ (-p) * E₀ ∧
        0 ≤ Mb ∧ 0 ≤ Mo ∧
        (∀ w : Annulus, |Kb n τ w u| ≤ Mb) ∧
        (∀ w : Annulus, |Kx n τ w u| ≤ Mo) ∧
        (Mo * αx * km + Mi * Mo * αb * Cb n) * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
            ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 ∧
        (Ms * Mb * αx * km + Mb * αb * Cb n) * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
            ε ^ B₀ * CbChart * (1 + ε⁻¹) ^ mb * Z ^ 2 ∧
        ‖q.snd‖ ≤ ε ^ B₀ * Cq * (1 + ε⁻¹) ^ mt * Real.sqrt ε * Z ∧
        0 ≤ Cw ∧ 0 ≤ rw ∧ j ≤ m ∧
        Cw * (m + 1) / Real.sqrt Nw + rw + |Bw| * ‖S₀ n‖ * ε ≤ 1 / 16 ∧
        (let avg := joinedShellAverage a b S τ
         |⟪avg Lw, S₀ n (avg U)⟫_ℝ + ((j : ℝ) + 1 / 2) * ⟪Wop (avg U), avg U⟫_ℝ| ≤
           (Cw * |(j : ℝ) + 1 / 2| / Real.sqrt Nw + rw) * ‖avg U‖ ^ 2) ∧
        (1 / 8) * E₀ ≤ (⟪(g : Src).fst, tb⟫_ℝ - ⟪Is (g : Src).snd, W⟫_ℝ) + err),
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (A n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  filter_upwards [eventually_exists_orderIndexed_periodicEnergySolvers_of_incidentPhysicalEstimates
    dirs hR hab hH hα hL hδ hd hd₀ Kb Kx test lhs rhs hb hx hμ L₀ combine
    (fun n => (Ssrc n : Set Src)) hDsrc
    lam K ρ Cb hlam hK hρ hCb S₀ Snorm hSnorm hSnorm0 P P₀ hP M w embed A hform
    hCx hCbChart hCq hp] with ε hsolve
  intro hε hlen hρsq shoot₀ hmem₀ hGshoot₀ hLcomb hF hsplit T hread hcoreMode
  let shoot := incidentDenseShootExtension Ssrc shoot₀
  have hmem := incidentDenseShootExtension_hmem hab test Ssrc hDsrc hclosed shoot₀ hmem₀
  have hGshoot := incidentDenseShootExtension_hGshoot lhs rhs Ssrc hDsrc shoot₀ hGshoot₀
  obtain ⟨Ms, hMsL⟩ := exists_isLeast_abs_le_of_compact
    (X := ShellForcingDomain a b) (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd)
  obtain ⟨Mi, hMiL⟩ := exists_isLeast_abs_le_of_compact
    (X := BallForcingDomain R) (joinedBallInverseSourceScale ε α L hε.1 hα hL hd hd₀)
  obtain ⟨hMs, hscale⟩ := hMsL.1
  obtain ⟨hMi, hinvScale⟩ := hMiL.1
  refine hsolve hε hlen hρsq shoot hmem hGshoot hLcomb hF hsplit T hread ?_
  intro n τ hτ g hg
  have hseq : shoot n g = shoot₀ n ⟨g, hg⟩ :=
    incidentDenseShootExtension_apply Ssrc hDsrc shoot₀ n ⟨g, hg⟩
  obtain ⟨pm, MV, Ib, Z, Mb, Mo, Bw, Cw, rw, j, m, Nw, Wop, Lw, tb,
    hu_eq, hU_eq, hIb, hBall, hMV, htb, hZ, hZE,
    hMb, hMo, hKb, hKx, hCxBd, hCbBd, hqnorm,
    hCw, hrw, hjm, hsmall, hWave, hbase⟩ := hcoreMode Ms Mi hMsL hMiL n τ hτ ⟨g, hg⟩
  rw [hseq]
  exact ⟨pm, MV, Ib, Z, Mb, Mo, Ms, Mi, Bw, Cw, rw, j, m, Nw, Wop, Lw, tb,
    hu_eq, hU_eq, hIb, hBall, hMV, htb, hZ, hZE,
    hMb, hMo, hMs, hMi, hKb, hKx, hscale, hinvScale,
    hCxBd, hCbBd, hqnorm,
    hCw, hrw, hjm, hsmall, hWave, hbase⟩

end Consumer

end NLW
