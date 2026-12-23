module

public import NLW.Acoustic.ShiftedOrderSolverActual

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Periodic form identification for shifted acoustic solves

Proposition 5.3 and Section 6.5, Theorem 3(i). Constructs the objects supplying `hμ`, `hLcomb`,
`hF`, `hsplit`, `hP`, `hread`, and `hform` for
`exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing` from:

* a measurable partition of the periodic energy measure into the pushed-forward
  ball and shell forcing measures (native chart Jacobians included);
* the explicit split of the native regularized source test into the
  non-sandwich remainder and the two-sided shell average sandwich, together with
  the limit along positive averaging widths via `tendsto_shiftedOrderShellFluxTest`;
* the exact integral representation of `periodicEnergyForm` on
  `periodicDirichletCoreInclusion` for a periodic coefficient array with no
  open dead annulus;
* a continuous chart readback retraction satisfying `embed n (T n u) = u.val`.

The signed energy estimate `hpair`, the dense modal core approximation of the
source and operator functionals, and the existence of the radial solver `G`/`hG`
remain explicit hypotheses.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space

section MeasurePartition

variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
variable {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}

/-- Section 6.5, Theorem 3(i). If the pushed-forward ball and shell forcing measures equal the
restrictions of `periodicEnergyMeasure R₀` to a measurable region and its complement (carrying the
native chart Jacobians and with no open dead annulus), their sum equals `periodicEnergyMeasure R₀`.
-/
theorem shiftedPeriodicForm_measure_add_eq
    {s : Set Domain} (hs : MeasurableSet s)
    (hball : (ballForcingMeasure R ρb).map cb = (periodicEnergyMeasure R₀).restrict s)
    (hshell : (shellForcingMeasure a b S 1).map cx = (periodicEnergyMeasure R₀).restrict sᶜ) :
    (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀ := by
  rw [hball, hshell, Measure.restrict_add_restrict_compl hs]

end MeasurePartition

section CombinedTests

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
variable {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}

local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Core" => periodicDirichletCore R₀

/-- Proposition 5.3. Pointwise convergence of the combined modal operator tests follows from
operator-norm convergence of the finite linear combinations in the dual of the joined energy space.
-/
theorem shiftedPeriodicForm_tendsto_combine_lhs {Q : Type*}
    (lhs : Order → Q → E →L[ℝ] ℝ)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (hnorm : ∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • lhs n q)
      atTop (𝓝 (L₀ n v))) :
    ∀ n v u, Tendsto (fun j => (combine n v j).sum fun q c => c * lhs n q u)
      atTop (𝓝 (L₀ n v u)) := by
  intro n v u
  have hev : Continuous (fun T : E →L[ℝ] ℝ => T u) := ContinuousLinearMap.apply ℝ ℝ u |>.continuous
  refine ((hev.tendsto (L₀ n v)).comp (hnorm n v)).congr fun j => ?_
  classical
  simp only [Function.comp_apply, Finsupp.sum, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- Section 6.5, Theorem 3(i). Pointwise convergence of the combined modal source tests follows from
operator-norm convergence to `shiftedNativeSourceTest`. -/
theorem shiftedPeriodicForm_tendsto_combine_rhs {Q : Type*}
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (rhs : Order → Q → Src →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (hnorm : ∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • rhs n q)
      atTop (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v))) :
    ∀ n v f, Tendsto (fun j => (combine n v j).sum fun q c => c * rhs n q f)
      atTop (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v f)) := by
  intro n v f
  have hev : Continuous (fun T : Src →L[ℝ] ℝ => T f) := ContinuousLinearMap.apply ℝ ℝ f |>.continuous
  refine ((hev.tendsto (shiftedNativeSourceTest dirs hb hx hμ v)).comp (hnorm n v)).congr fun j => ?_
  classical
  simp only [Function.comp_apply, Finsupp.sum, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

end CombinedTests

section RegularizedSplit

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
variable {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Core" => periodicDirichletCore R₀
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- The non-sandwich part of the native regularized source test: the full
pulled-back test composed with `shiftedOrderNativeRegularizer`, minus the
two-sided radial shell average sandwich term. -/
noncomputable def shiftedPeriodicFormRemainder
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (n : Order) (τ : ℝ) (v : Core) : E →L[ℝ] ℝ :=
  (shiftedNativeSourceTest dirs hb hx hμ v).comp
      (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ) -
    (innerSL ℝ (w n v)).comp ((shiftedOrderShellSandwich M n τ).comp (joinedFluxSlot R a b S))

/-- Exact decomposition of the regularized native source test into the
remainder functional and the shell sandwich term. -/
theorem shiftedPeriodicForm_split
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx) :
    ∀ n τ, 0 < τ → ∀ v,
      (shiftedNativeSourceTest dirs hb hx hμ v).comp
          (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ) =
        shiftedPeriodicFormRemainder (Ω := Ω) dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ M w n τ v +
          (innerSL ℝ (w n v)).comp
            ((shiftedOrderShellSandwich M n τ).comp (joinedFluxSlot R a b S)) := by
  intro n τ _ v
  exact (sub_add_cancel _ _).symm

/-- Operator-norm convergence of the non-sandwich remainder along positive
averaging widths follows from convergence of the full regularized native test
together with `tendsto_shiftedOrderShellFluxTest`. -/
theorem shiftedPeriodicForm_tendsto_remainder
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (Pfull₀ : Order → Core → E →L[ℝ] ℝ)
    (hfull : ∀ n v, Tendsto (fun τ : ℝ =>
      (shiftedNativeSourceTest dirs hb hx hμ v).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
      (𝓝[>] 0) (𝓝 (Pfull₀ n v))) :
    ∀ n v, Tendsto
      (fun τ : ℝ =>
        shiftedPeriodicFormRemainder (Ω := Ω) dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ M w n τ v)
      (𝓝[>] 0)
      (𝓝 (Pfull₀ n v - (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S))) := by
  intro n v
  exact (hfull n v).sub (tendsto_shiftedOrderShellFluxTest (R := R) M n (w n v))

/-- Splitting the full native source test composed with the regularizer into its
ball-chart and shell-chart pairings. -/
theorem shiftedPeriodicForm_sourceTest_comp_eq
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (n : Order) (τ : ℝ) (v : Core) :
    let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
    (shiftedNativeSourceTest dirs hb hx hμ v).comp B =
      ((shiftedNativeSourceTest dirs hb hx hμ v).comp
        ((WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
          (((WithLp.fstL 1 ℝ _ _).comp B).prod 0))) +
      ((shiftedNativeSourceTest dirs hb hx hμ v).comp
        ((WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
          ((0 : E →L[ℝ] _).prod ((WithLp.sndL 1 ℝ _ _).comp B)))) := by
  intro B
  ext u
  change shiftedNativeSourceTest dirs hb hx hμ v (B u) =
    shiftedNativeSourceTest dirs hb hx hμ v (WithLp.toLp 1 ((B u).fst, 0)) +
    shiftedNativeSourceTest dirs hb hx hμ v (WithLp.toLp 1 (0, (B u).snd))
  rw [← map_add]
  congr 1
  exact (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).injective
    (Prod.ext (add_zero _).symm (zero_add _).symm)

end RegularizedSplit

section FormIdentification

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)

/-- Proposition 5.3. On the smooth periodic core, `periodicEnergyForm` evaluates directly to the sum
of integrals of the coefficient entries against the pointwise first jets `periodicEnergyJet`, for
arbitrary `L∞` coefficient arrays (no continuity or zero-cutoff dead annulus is assumed). -/
theorem shiftedPeriodicForm_form_apply_core
    (A : PeriodicEnergyCoefficients I R₀) (u v : Core) :
    periodicEnergyForm dirs R₀ A
        (periodicDirichletCoreInclusion dirs R₀ u)
        (periodicDirichletCoreInclusion dirs R₀ v) =
      ∑ i, ∑ j, ∫ z, A i j z *
        periodicEnergyJet dirs u.val z i *
        periodicEnergyJet dirs v.val z j ∂periodicEnergyMeasure R₀ := by
  rw [periodicEnergyForm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply integral_congr_ae
  filter_upwards [(memLp_periodicEnergyJet dirs u i).coeFn_toLp,
    (memLp_periodicEnergyJet dirs v j).coeFn_toLp] with z hu hv
  change A i j z * ((memLp_periodicEnergyJet dirs u i).toLp _) z *
    ((memLp_periodicEnergyJet dirs v j).toLp _) z = _
  rw [hu, hv]

/-- Build the `L∞` coefficient array on `periodicEnergyMeasure R₀` from a
pointwise measurable-bounded array (with no open dead annulus required). -/
noncomputable def shiftedPeriodicFormCoefficients
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀)) :
    Order → PeriodicEnergyCoefficients I R₀ :=
  fun n i j => (hA n i j).toLp (Afun n i j)

/-- On the smooth periodic core, the form built from
`shiftedPeriodicFormCoefficients` agrees with the pointwise integral expression
of `Afun`. -/
theorem shiftedPeriodicForm_form_eq_integral
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀))
    (n : Order) (u v : Core) :
    periodicEnergyForm dirs R₀ (shiftedPeriodicFormCoefficients Afun hA n)
        (periodicDirichletCoreInclusion dirs R₀ u)
        (periodicDirichletCoreInclusion dirs R₀ v) =
      ∑ i, ∑ j, ∫ z, Afun n i j z *
        periodicEnergyJet dirs u.val z i *
        periodicEnergyJet dirs v.val z j ∂periodicEnergyMeasure R₀ := by
  rw [shiftedPeriodicForm_form_apply_core]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply integral_congr_ae
  filter_upwards [(hA n i j).coeFn_toLp] with z hz
  change ((hA n i j).toLp (Afun n i j)) z * _ * _ = _
  rw [hz]

/-- Identification of the combined weak limit operator with the periodic energy
form on smooth core pairs. -/
theorem shiftedPeriodicForm_form_id
    (L₀ : Order → Core → E →L[ℝ] ℝ) (Pfull₀ : Order → Core → E →L[ℝ] ℝ)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (embed : Order → V →L[ℝ] E)
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀))
    (hid : ∀ n (u v : Core),
      (L₀ n v + Pfull₀ n v) (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        ∑ i, ∑ j, ∫ z, Afun n i j z *
          periodicEnergyJet dirs u.val z i *
          periodicEnergyJet dirs v.val z j ∂periodicEnergyMeasure R₀) :
    let P₀ := fun n v => Pfull₀ n v -
      (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)
    ∀ n (u v : Core),
      (L₀ n v + (P₀ n v + (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        periodicEnergyForm dirs R₀ (shiftedPeriodicFormCoefficients Afun hA n)
          (periodicDirichletCoreInclusion dirs R₀ u)
          (periodicDirichletCoreInclusion dirs R₀ v) := by
  intro P₀ n u v
  rw [shiftedPeriodicForm_form_eq_integral dirs Afun hA n u v]
  simpa only [P₀, sub_add_cancel] using hid n u v

/-- A left-inverse readback map on the joined Dirichlet energy discharges
`hread`. -/
theorem shiftedPeriodicForm_readback {J : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E)
    (hcomp : ∀ n, (embed n).comp (T n) =
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).subtypeL) :
    ∀ n u, embed n (T n u) = u.val := by
  intro n u
  exact DFunLike.congr_fun (hcomp n) u

end FormIdentification

section Consumer

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- Section 6.5, Theorem 3(i). Consumer restatement of
`ShiftedOrderSolverActual.exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing` with
`hμ`, `hLcomb`, `hF`, `hP`, `hsplit`, `hread`, and `hform` discharged using:

* the disjoint ball/shell Jacobian measure partition `hball`, `hshell`;
* operator-norm convergence of the combined modal tests `hLnorm`, `hFnorm`;
* the explicit non-sandwich remainder `shiftedPeriodicFormRemainder` and the
  limit `hfull` of the full regularized native test;
* the chart readback identity `hcomp`;
* the `L∞` coefficient realization `shiftedPeriodicFormCoefficients` (no open
  dead annulus) identified with the weak operator limit via `hid`. -/
theorem exists_orderIndexed_periodicEnergySolvers_of_formIdentification
    {J Q : Type*} (hab : a < b)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (G : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hG : ∀ n g q, lhs n q (G n g : E) = rhs n q g)
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    {s : Set Domain} (hs : MeasurableSet s)
    (hball : (ballForcingMeasure R ρb).map cb = (periodicEnergyMeasure R₀).restrict s)
    (hshell : (shellForcingMeasure a b S 1).map cx = (periodicEnergyMeasure R₀).restrict sᶜ)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (hLnorm : ∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • lhs n q)
      atTop (𝓝 (L₀ n v)))
    (hFnorm : ∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • rhs n q)
      atTop (𝓝 (shiftedNativeSourceTest dirs hb hx
        (shiftedPeriodicForm_measure_add_eq hs hball hshell) v)))
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (lam K ρ Cb : Order → ℝ) (hlam : ∀ n, 0 ≤ lam n) (hK : ∀ n, 0 < K n)
    (hρ : ∀ n, 0 < ρ n) (hCb : ∀ n, 0 ≤ Cb n) (S₀ : Order → Hx →L[ℝ] Hx)
    (hpair : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
      let u : E := G n g
      let f := g + B u
      let U := joinedFluxSlot R a b S u
      let h := joinedShellForcingStripIsometry a b S f.snd
      ∃ (Vx F MV : Hx) (Ib A₀ : ℝ) (tb : Lp ℝ 2 (ballForcingMeasure R ρb)),
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        let W := U + (MV + (ε * lam n) • F) +
          ε • joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n) U
        0 ≤ Ib ∧ ‖F‖ ≤ 4 * K n / ε * ‖U‖ ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ε * (‖u‖ / ρ n) ^ 2 ≤ E₀ ∧ ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        (1 / 32) * E₀ ≤ ⟪f.fst, tb⟫_ℝ - ⟪h, W⟫_ℝ)
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (Pfull₀ : Order → Core → E →L[ℝ] ℝ)
    (hfull : ∀ n v, Tendsto (fun τ : ℝ =>
      (shiftedNativeSourceTest dirs hb hx
        (shiftedPeriodicForm_measure_add_eq hs hball hshell) v).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
      (𝓝[>] 0) (𝓝 (Pfull₀ n v)))
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E)
    (hcomp : ∀ n, (embed n).comp (T n) =
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).subtypeL)
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀))
    (hid : ∀ n (u v : Core),
      (L₀ n v + Pfull₀ n v) (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        ∑ i, ∑ j, ∫ z, Afun n i j z *
          periodicEnergyJet dirs u.val z i *
          periodicEnergyJet dirs v.val z j ∂periodicEnergyMeasure R₀) :
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (shiftedPeriodicFormCoefficients Afun hA n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  let hμ := shiftedPeriodicForm_measure_add_eq hs hball hshell
  let P := shiftedPeriodicFormRemainder (Ω := Ω) dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ M w
  let P₀ := fun n v => Pfull₀ n v -
    (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)
  exact exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing
    dirs hab hH hε hα hL hδ hd hd₀ Kb Kx test lhs rhs G hG hb hx hμ L₀ combine
    (shiftedPeriodicForm_tendsto_combine_lhs lhs L₀ combine hLnorm)
    (shiftedPeriodicForm_tendsto_combine_rhs dirs hb hx hμ rhs combine hFnorm)
    Dsrc hDsrc lam K ρ Cb hlam hK hρ hCb S₀ hpair
    P P₀
    (shiftedPeriodicForm_tendsto_remainder (Ω := Ω) dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ M w Pfull₀ hfull)
    M w
    (shiftedPeriodicForm_split (Ω := Ω) dirs hH hε hα hL hδ hd hd₀ Kb Kx hb hx hμ M w)
    T embed
    (shiftedPeriodicForm_readback dirs hab test T embed hcomp)
    (shiftedPeriodicFormCoefficients Afun hA)
    (shiftedPeriodicForm_form_id dirs L₀ Pfull₀ M w embed Afun hA hid)

end Consumer

end NLW
