module

public import NLW.Acoustic.ShiftedPeriodicFormIdentification

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Physical chart readback for shifted periodic form identification

Proposition 5.3 and Section 6.5, Theorem 3(i). Constructs the objects and discharges `hball`,
`hshell`, `hLnorm`, `hFnorm`, `hfull`, `hcomp`, and `hid` for
`ShiftedPeriodicFormIdentification.exists_orderIndexed_periodicEnergySolvers_of_formIdentification`:

* pushforward restriction lemmas turning chart Jacobian measure identities
  (both setwise and Lebesgue-integral forms) into `hball` and `hshell` on a
  measurable region `s` and its complement `sᶜ`;
* simultaneous operator-norm approximation of `(L₀ n v, F₀ n v)` from density
  in the product dual space of the paired modal tests `(lhs n q, rhs n q)`,
  constructing a single `combine` array that gives both `hLnorm` and `hFnorm`;
* Riesz representation of the native source test on the Hilbert product
  `JoinedL2Source R a b S ρb 1`, yielding operator-norm convergence `hfull` of
  the full regularized source test from strong convergence of the ball and
  shell regularizer adjoints applied to the fixed core test;
* left-inverse readback identity `hcomp` verified on a dense subset of the
  joined Dirichlet energy subspace;
* domain-partition splitting of the periodic energy form integral across the
  ball and shell charts, together with `L¹` integrability of every `L∞`-times-
  `L²`-times-`L²` form entry, proving `hid` from the matched chart identities.

The physical chart Jacobian formulas, density of paired modal tests, strong
adjoint convergence of the native regularizer, dense left-inverse property of
the chart readback, and the matched ball/shell weak identities remain
explicit hypotheses of the consumer restatement.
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

/-- Pushforward restriction from setwise chart Jacobian equality on a
measurable region covering the image of `c`. -/
theorem shiftedPeriodicReadback_measure_eq_restrict
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure Domain}
    {c : X → Domain} (hc : Measurable c) {s : Set Domain} (hs : MeasurableSet s)
    (hcov : ∀ x, c x ∈ s)
    (hjac : ∀ A, MeasurableSet A → A ⊆ s → μ (c ⁻¹' A) = ν A) :
    μ.map c = ν.restrict s := by
  ext A hA
  rw [Measure.map_apply hc hA, Measure.restrict_apply hA]
  have hpre : c ⁻¹' A = c ⁻¹' (A ∩ s) := by
    ext x
    exact ⟨fun hx => ⟨hx, hcov x⟩, fun hx => hx.1⟩
  rw [hpre]
  exact hjac (A ∩ s) (hA.inter hs) inter_subset_right

/-- Pushforward restriction from the Lebesgue-integral change-of-variables
formula on a measurable region `s`. -/
theorem shiftedPeriodicReadback_measure_eq_restrict_of_lintegral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure Domain}
    {c : X → Domain} (hc : Measurable c) {s : Set Domain} (_hs : MeasurableSet s)
    (hlint : ∀ f : Domain → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (c x) ∂μ = ∫⁻ z in s, f z ∂ν) :
    μ.map c = ν.restrict s := by
  ext A hA
  rw [Measure.map_apply hc hA, Measure.restrict_apply hA]
  have h := hlint (A.indicator 1) (measurable_const.indicator hA)
  have hl : (∫⁻ x, A.indicator 1 (c x) ∂μ) = μ (c ⁻¹' A) := by
    change (∫⁻ x, (c ⁻¹' A).indicator 1 x ∂μ) = μ (c ⁻¹' A)
    exact lintegral_indicator_one (hc hA)
  have hr : (∫⁻ z in s, A.indicator 1 z ∂ν) = ν (A ∩ s) := by
    rw [lintegral_indicator_one hA, Measure.restrict_apply hA]
  rw [← hl, h, hr]

/-- Discharging `hball` for `ballForcingMeasure R ρb` from the physical ball
chart coverage and Jacobian identity. -/
theorem shiftedPeriodicReadback_hball
    (hb : Measurable cb) {s : Set Domain} (hs : MeasurableSet s)
    (hcov : ∀ x, cb x ∈ s)
    (hjac : ∀ A, MeasurableSet A → A ⊆ s →
      ballForcingMeasure R ρb (cb ⁻¹' A) = periodicEnergyMeasure R₀ A) :
    (ballForcingMeasure R ρb).map cb = (periodicEnergyMeasure R₀).restrict s :=
  shiftedPeriodicReadback_measure_eq_restrict hb hs hcov hjac

/-- Discharging `hshell` for `shellForcingMeasure a b S 1` from the physical
shell chart coverage and Jacobian identity on `sᶜ`. -/
theorem shiftedPeriodicReadback_hshell
    (hx : Measurable cx) {s : Set Domain} (hs : MeasurableSet s)
    (hcov : ∀ x, cx x ∈ sᶜ)
    (hjac : ∀ A, MeasurableSet A → A ⊆ sᶜ →
      shellForcingMeasure a b S 1 (cx ⁻¹' A) = periodicEnergyMeasure R₀ A) :
    (shellForcingMeasure a b S 1).map cx = (periodicEnergyMeasure R₀).restrict sᶜ :=
  shiftedPeriodicReadback_measure_eq_restrict hx hs.compl hcov hjac

end MeasurePartition

section DenseModalTests

variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Core" => periodicDirichletCore R₀

/-- If a paired target `(L, F)` lies in the operator-norm closure of the
linear span of paired modal tests `(lhs q, rhs q)`, there exists a single
sequence of finite linear combinations converging simultaneously to `L` and
to `F` in operator norm. -/
theorem shiftedPeriodicReadback_exists_combine_of_mem_closure {Q : Type*}
    (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (L : E →L[ℝ] ℝ) (F : Src →L[ℝ] ℝ)
    (hmem : (L, F) ∈ (Submodule.span ℝ (range fun q => (lhs q, rhs q))).topologicalClosure) :
    ∃ combine : ℕ → Q →₀ ℝ,
      Tendsto (fun j => (combine j).sum fun q c => c • lhs q) atTop (𝓝 L) ∧
      Tendsto (fun j => (combine j).sum fun q c => c • rhs q) atTop (𝓝 F) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hrep (j : ℕ) : ∃ c : Q →₀ ℝ, c.sum (fun q r => r • (lhs q, rhs q)) = u j :=
    (Finsupp.mem_span_range_iff_exists_finsupp).mp (hu j)
  choose combine hcombine using hrep
  have ht : Tendsto (fun j => (combine j).sum fun q r => r • (lhs q, rhs q)) atTop (𝓝 (L, F)) :=
    hlim.congr fun j => (hcombine j).symm
  rw [nhds_prod_eq] at ht
  refine ⟨combine, ?_, ?_⟩
  · have h1 := (tendsto_prod_iff'.mp ht).1
    refine h1.congr fun j => ?_
    change ((combine j).sum fun q r => r • (lhs q, rhs q)).1 = _
    simp only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst]
  · have h2 := (tendsto_prod_iff'.mp ht).2
    refine h2.congr fun j => ?_
    change ((combine j).sum fun q r => r • (lhs q, rhs q)).2 = _
    simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd]

/-- Construct a single order-and-core-indexed coefficient array `combine`
yielding both `hLnorm` and `hFnorm` from density of the paired modal tests. -/
theorem shiftedPeriodicReadback_exists_orderCombine {Q : Type*}
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (F₀ : Order → Core → Src →L[ℝ] ℝ)
    (hpairDense : ∀ n v, (L₀ n v, F₀ n v) ∈
      (Submodule.span ℝ (range fun q => (lhs n q, rhs n q))).topologicalClosure) :
    ∃ combine : Order → Core → ℕ → Q →₀ ℝ,
      (∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • lhs n q)
        atTop (𝓝 (L₀ n v))) ∧
      (∀ n v, Tendsto (fun j => (combine n v j).sum fun q c => c • rhs n q)
        atTop (𝓝 (F₀ n v))) := by
  have hex (n : Order) (v : Core) :=
    shiftedPeriodicReadback_exists_combine_of_mem_closure (lhs n) (rhs n) (L₀ n v) (F₀ n v)
      (hpairDense n v)
  choose combine hL hF using hex
  exact ⟨combine, hL, hF⟩

end DenseModalTests

section RegularizerLimit

variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Sb₂" => Lp ℝ 2 (ballForcingMeasure R ρb)
local notation "Sx₂" => Lp ℝ 2 (shellForcingMeasure a b S 1)

/-- Ball-chart component of a continuous linear functional on `Src`. -/
noncomputable def shiftedPeriodicReadbackBallFunctional (F : Src →L[ℝ] ℝ) : Sb₂ →L[ℝ] ℝ :=
  F.comp ((WithLp.prodContinuousLinearEquiv 1 ℝ Sb₂ Sx₂).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ Sb₂).prod 0))

/-- Shell-chart component of a continuous linear functional on `Src`. -/
noncomputable def shiftedPeriodicReadbackShellFunctional (F : Src →L[ℝ] ℝ) : Sx₂ →L[ℝ] ℝ :=
  F.comp ((WithLp.prodContinuousLinearEquiv 1 ℝ Sb₂ Sx₂).symm.toContinuousLinearMap.comp
    ((0 : Sx₂ →L[ℝ] Sb₂).prod (ContinuousLinearMap.id ℝ Sx₂)))

/-- Riesz representation of the ball-chart component of `F`. -/
noncomputable def shiftedPeriodicReadbackBallRiesz (F : Src →L[ℝ] ℝ) : Sb₂ :=
  (InnerProductSpace.toDual ℝ Sb₂).symm (shiftedPeriodicReadbackBallFunctional F)

/-- Riesz representation of the shell-chart component of `F`. -/
noncomputable def shiftedPeriodicReadbackShellRiesz (F : Src →L[ℝ] ℝ) : Sx₂ :=
  (InnerProductSpace.toDual ℝ Sx₂).symm (shiftedPeriodicReadbackShellFunctional F)

/-- Any functional `F : Src →L[ℝ] ℝ` composed with `B : E →L[ℝ] Src` equals
`innerSL ℝ` applied to the sum of the ball and shell adjoint images of the
Riesz representatives of `F`. -/
theorem shiftedPeriodicReadback_comp_eq_innerSL_adjoint
    (F : Src →L[ℝ] ℝ) (B : E →L[ℝ] Src) :
    F.comp B = innerSL ℝ
      (((WithLp.fstL 1 ℝ Sb₂ Sx₂).comp B).adjoint (shiftedPeriodicReadbackBallRiesz F) +
       ((WithLp.sndL 1 ℝ Sb₂ Sx₂).comp B).adjoint (shiftedPeriodicReadbackShellRiesz F)) := by
  ext u
  change F (B u) = ⟪((WithLp.fstL 1 ℝ Sb₂ Sx₂).comp B).adjoint
      (shiftedPeriodicReadbackBallRiesz F) +
    ((WithLp.sndL 1 ℝ Sb₂ Sx₂).comp B).adjoint
      (shiftedPeriodicReadbackShellRiesz F), u⟫_ℝ
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  change F (B u) = ⟪shiftedPeriodicReadbackBallRiesz F, (B u).fst⟫_ℝ +
    ⟪shiftedPeriodicReadbackShellRiesz F, (B u).snd⟫_ℝ
  rw [shiftedPeriodicReadbackBallRiesz, shiftedPeriodicReadbackShellRiesz,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  change F (B u) = F (WithLp.toLp 1 ((B u).fst, 0)) + F (WithLp.toLp 1 (0, (B u).snd))
  rw [← map_add]
  congr 1
  exact (WithLp.prodContinuousLinearEquiv 1 ℝ Sb₂ Sx₂).injective
    (Prod.ext (add_zero _).symm (zero_add _).symm)

/-- Strong convergence in `E` of the ball and shell regularizer adjoints
applied to the Riesz representatives of `F` implies operator-norm convergence
of `F.comp (B τ)` as `τ → 0⁺`. -/
theorem shiftedPeriodicReadback_tendsto_comp_of_adjoint
    (F : Src →L[ℝ] ℝ) (B : ℝ → E →L[ℝ] Src) (qb qx : E)
    (hbAdj : Tendsto (fun τ : ℝ =>
      ((WithLp.fstL 1 ℝ Sb₂ Sx₂).comp (B τ)).adjoint (shiftedPeriodicReadbackBallRiesz F))
      (𝓝[>] 0) (𝓝 qb))
    (hxAdj : Tendsto (fun τ : ℝ =>
      ((WithLp.sndL 1 ℝ Sb₂ Sx₂).comp (B τ)).adjoint (shiftedPeriodicReadbackShellRiesz F))
      (𝓝[>] 0) (𝓝 qx)) :
    Tendsto (fun τ : ℝ => F.comp (B τ)) (𝓝[>] 0) (𝓝 (innerSL ℝ (qb + qx))) := by
  have hsum := ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.tendsto (qb + qx)).comp
    (hbAdj.add hxAdj)
  refine hsum.congr fun τ => ?_
  exact (shiftedPeriodicReadback_comp_eq_innerSL_adjoint F (B τ)).symm

end RegularizerLimit

section ReadbackAndForm

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Core" => periodicDirichletCore R₀

/-- Extending a left-inverse chart readback identity from a dense subset of
the joined Dirichlet energy space yields `hcomp`. -/
theorem shiftedPeriodicReadback_hcomp {J : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ]
      (periodicDirichletEnergy dirs R₀ : Type _))
    (embed : Order → (periodicDirichletEnergy dirs R₀ : Type _) →L[ℝ] E)
    (D : ∀ n, Set (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)))
    (hD : ∀ n, Dense (D n))
    (hagree : ∀ n u, u ∈ D n → embed n (T n u) = u.val) :
    ∀ n, (embed n).comp (T n) =
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).subtypeL := by
  intro n
  refine ContinuousLinearMap.ext fun u => ?_
  have hcl : IsClosed {w : joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) |
      embed n (T n w) = w.val} :=
    isClosed_eq ((embed n).comp (T n)).continuous
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).subtypeL.continuous
  exact closure_minimal (fun w hw => hagree n w hw) hcl (hD n u)

/-- Every entry of the periodic energy form evaluated on smooth core pairs
is integrable against `periodicEnergyMeasure R₀` when the coefficient array
is in `L∞`. -/
theorem shiftedPeriodicReadback_integrable_entry
    (A : Option I → Option I → Domain → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ (periodicEnergyMeasure R₀))
    (u v : Core) (i j : Option I) :
    Integrable (fun z => A i j z *
      periodicEnergyJet dirs u.val z i *
      periodicEnergyJet dirs v.val z j) (periodicEnergyMeasure R₀) := by
  let μ := periodicEnergyMeasure R₀
  have hprod : Integrable (fun z =>
      periodicEnergyJet dirs u.val z i * periodicEnergyJet dirs v.val z j) μ :=
    (memLp_periodicEnergyJet dirs u i).integrable_mul (memLp_periodicEnergyJet dirs v j)
  have hlt : eLpNormEssSup (A i j) μ < ∞ := by
    have h := (hA i j).eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h
    exact h
    exact (hA i j).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂μ, ‖A i j z‖ ≤ (eLpNormEssSup (A i j) μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := A i j) (μ := μ)] with z hz
    simpa only [toReal_enorm] using ENNReal.toReal_mono hlt.ne hz
  have hmul : Integrable (fun z => A i j z *
      (periodicEnergyJet dirs u.val z i * periodicEnergyJet dirs v.val z j)) μ :=
    hprod.bdd_mul (hA i j).aestronglyMeasurable hbound
  exact hmul.congr (Eventually.of_forall fun z => (mul_assoc ..).symm)

/-- Under a ball/shell measure partition `hball`/`hshell`, any integrable
function on `periodicEnergyMeasure R₀` integrates to the sum of its pulled-back
ball and shell integrals. -/
theorem shiftedPeriodicReadback_integral_split
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    {s : Set Domain} (hs : MeasurableSet s)
    (hball : (ballForcingMeasure R ρb).map cb = (periodicEnergyMeasure R₀).restrict s)
    (hshell : (shellForcingMeasure a b S 1).map cx = (periodicEnergyMeasure R₀).restrict sᶜ)
    {f : Domain → ℝ} (hf : Integrable f (periodicEnergyMeasure R₀)) :
    (∫ x, f (cb x) ∂ballForcingMeasure R ρb) +
      (∫ x, f (cx x) ∂shellForcingMeasure a b S 1) =
        ∫ z, f z ∂periodicEnergyMeasure R₀ := by
  have hμ := shiftedPeriodicForm_measure_add_eq hs hball hshell
  have hb' : (ballForcingMeasure R ρb).map cb ≤ periodicEnergyMeasure R₀ :=
    hμ ▸ Measure.le_add_right le_rfl
  have hx' : (shellForcingMeasure a b S 1).map cx ≤ periodicEnergyMeasure R₀ :=
    hμ ▸ Measure.le_add_left le_rfl
  rw [← integral_map hb.aemeasurable (hf.aestronglyMeasurable.mono_measure hb'),
    ← integral_map hx.aemeasurable (hf.aestronglyMeasurable.mono_measure hx'),
    ← integral_add_measure (hf.mono_measure hb') (hf.mono_measure hx'), hμ]

/-- Discharging `hid` from matched ball-chart and shell-chart weak identities
using the Jacobian measure partition `hball`/`hshell`. -/
theorem shiftedPeriodicReadback_hid
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    {s : Set Domain} (hs : MeasurableSet s)
    (hball : (ballForcingMeasure R ρb).map cb = (periodicEnergyMeasure R₀).restrict s)
    (hshell : (shellForcingMeasure a b S 1).map cx = (periodicEnergyMeasure R₀).restrict sᶜ)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (Pfull₀ : Order → Core → E →L[ℝ] ℝ)
    (embed : Order → (periodicDirichletEnergy dirs R₀ : Type _) →L[ℝ] E)
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀))
    (hsplitId : ∀ n (u v : Core),
      (L₀ n v + Pfull₀ n v) (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        (∑ i, ∑ j, ∫ x, Afun n i j (cb x) *
          periodicEnergyJet dirs u.val (cb x) i *
          periodicEnergyJet dirs v.val (cb x) j ∂ballForcingMeasure R ρb) +
        (∑ i, ∑ j, ∫ x, Afun n i j (cx x) *
          periodicEnergyJet dirs u.val (cx x) i *
          periodicEnergyJet dirs v.val (cx x) j ∂shellForcingMeasure a b S 1)) :
    ∀ n (u v : Core),
      (L₀ n v + Pfull₀ n v) (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        ∑ i, ∑ j, ∫ z, Afun n i j z *
          periodicEnergyJet dirs u.val z i *
          periodicEnergyJet dirs v.val z j ∂periodicEnergyMeasure R₀ := by
  intro n u v
  rw [hsplitId n u v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact shiftedPeriodicReadback_integral_split hb hx hs hball hshell
    (shiftedPeriodicReadback_integrable_entry dirs (Afun n) (hA n) u v i j)

end ReadbackAndForm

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
`ShiftedPeriodicFormIdentification.exists_orderIndexed_periodicEnergySolvers_of_formIdentification`
with `hball`, `hshell`, `hLnorm`, `hFnorm`, `hfull`, `hcomp`, and `hid` discharged from:

* physical chart coverage and Jacobian measure identities on `s` and `sᶜ`;
* density of paired modal tests `(lhs n q, rhs n q)` in the product dual
  space (constructing a single `combine` array for both `hLnorm` and `hFnorm`);
* strong convergence of the ball and shell adjoints of the native regularizer
  applied to the Riesz representatives of `shiftedNativeSourceTest`;
* a left-inverse chart readback agreeing with the inclusion on a dense subset
  of the joined Dirichlet energy space;
* matched ball-chart and shell-chart weak form identities summed across the
  domain partition. -/
theorem exists_orderIndexed_periodicEnergySolvers_of_physicalReadback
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
    (hbcov : ∀ x, cb x ∈ s)
    (hbjac : ∀ A, MeasurableSet A → A ⊆ s →
      ballForcingMeasure R ρb (cb ⁻¹' A) = periodicEnergyMeasure R₀ A)
    (hxcov : ∀ x, cx x ∈ sᶜ)
    (hxjac : ∀ A, MeasurableSet A → A ⊆ sᶜ →
      shellForcingMeasure a b S 1 (cx ⁻¹' A) = periodicEnergyMeasure R₀ A)
    (L₀ : Order → Core → E →L[ℝ] ℝ)
    (hpairDense : ∀ n v,
      (L₀ n v, shiftedNativeSourceTest dirs hb hx
        (shiftedPeriodicForm_measure_add_eq hs
          (shiftedPeriodicReadback_hball hb hs hbcov hbjac)
          (shiftedPeriodicReadback_hshell hx hs hxcov hxjac)) v) ∈
      (Submodule.span ℝ (range fun q => (lhs n q, rhs n q))).topologicalClosure)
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
    (qb qx : Order → Core → E)
    (hbAdj : ∀ n v, Tendsto (fun τ : ℝ =>
      ((WithLp.fstL 1 ℝ _ _).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)).adjoint
        (shiftedPeriodicReadbackBallRiesz (shiftedNativeSourceTest dirs hb hx
          (shiftedPeriodicForm_measure_add_eq hs
            (shiftedPeriodicReadback_hball hb hs hbcov hbjac)
            (shiftedPeriodicReadback_hshell hx hs hxcov hxjac)) v)))
      (𝓝[>] 0) (𝓝 (qb n v)))
    (hxAdj : ∀ n v, Tendsto (fun τ : ℝ =>
      ((WithLp.sndL 1 ℝ _ _).comp
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ)).adjoint
        (shiftedPeriodicReadbackShellRiesz (shiftedNativeSourceTest dirs hb hx
          (shiftedPeriodicForm_measure_add_eq hs
            (shiftedPeriodicReadback_hball hb hs hbcov hbjac)
            (shiftedPeriodicReadback_hshell hx hs hxcov hxjac)) v)))
      (𝓝[>] 0) (𝓝 (qx n v)))
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E)
    (Dread : ∀ n, Set (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)))
    (hDread : ∀ n, Dense (Dread n))
    (hagree : ∀ n u, u ∈ Dread n → embed n (T n u) = u.val)
    (Afun : Order → Option I → Option I → Domain → ℝ)
    (hA : ∀ n i j, MemLp (Afun n i j) ∞ (periodicEnergyMeasure R₀))
    (hsplitId : ∀ n (u v : Core),
      (L₀ n v + innerSL ℝ (qb n v + qx n v))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        (∑ i, ∑ j, ∫ x, Afun n i j (cb x) *
          periodicEnergyJet dirs u.val (cb x) i *
          periodicEnergyJet dirs v.val (cb x) j ∂ballForcingMeasure R ρb) +
        (∑ i, ∑ j, ∫ x, Afun n i j (cx x) *
          periodicEnergyJet dirs u.val (cx x) i *
          periodicEnergyJet dirs v.val (cx x) j ∂shellForcingMeasure a b S 1)) :
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (shiftedPeriodicFormCoefficients Afun hA n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  let hball := shiftedPeriodicReadback_hball hb hs hbcov hbjac
  let hshell := shiftedPeriodicReadback_hshell hx hs hxcov hxjac
  let hμ := shiftedPeriodicForm_measure_add_eq hs hball hshell
  let F₀ := shiftedNativeSourceTest dirs hb hx hμ
  obtain ⟨combine, hLnorm, hFnorm⟩ :=
    shiftedPeriodicReadback_exists_orderCombine lhs rhs L₀ (fun _ => F₀) hpairDense
  let Pfull₀ := fun n v => innerSL ℝ (qb n v + qx n v)
  have hfull (n : Order) (v : Core) :
      Tendsto (fun τ : ℝ =>
        (F₀ v).comp (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
        (𝓝[>] 0) (𝓝 (Pfull₀ n v)) :=
    shiftedPeriodicReadback_tendsto_comp_of_adjoint (F₀ v)
      (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n)
      (qb n v) (qx n v) (hbAdj n v) (hxAdj n v)
  have hcomp := shiftedPeriodicReadback_hcomp dirs hab test T embed Dread hDread hagree
  have hid := shiftedPeriodicReadback_hid dirs hb hx hs hball hshell L₀ Pfull₀ embed Afun hA hsplitId
  exact exists_orderIndexed_periodicEnergySolvers_of_formIdentification
    dirs hab hH hε hα hL hδ hd hd₀ Kb Kx test lhs rhs G hG hb hx hs hball hshell
    L₀ combine hLnorm hFnorm Dsrc hDsrc lam K ρ Cb hlam hK hρ hCb S₀ hpair
    M w Pfull₀ hfull T embed hcomp Afun hA hid

end Consumer

end NLW
