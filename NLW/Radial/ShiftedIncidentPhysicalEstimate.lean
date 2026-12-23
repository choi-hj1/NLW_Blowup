module

public import NLW.Radial.ShiftedIncidentNativeSolve

import all NLW.Radial.JoinedCombinedError

/-! # Incident radial-shoot solver and width-uniform physical kernel bounds

Proposition 5.7, (5.40), and Section 6.5: construct the order-indexed Dirichlet energy solver `G` by
codomain-restricting bounded incident radial-shoot maps into `joinedDirichletEnergy`, prove `_hG`
directly from the shoot equation identity, establish width-uniform (`τ`-independent) `L²` estimates
for the native shell multiplier core `U + (MV + (ε * lam) • F)` and for both components of
`joinedNativeSignedChartPairings` from uniform pointwise bounds on the physical kernels `Kb`, `Kx`
and source scale factors, and restate
`ShiftedIncidentNativeSolve.eventually_exists_orderIndexed_periodicEnergySolvers_of_smoothModes`
with `G`, `_hG`, and `_hmode` discharged.

The remaining external inputs are the bounded incident radial-shoot operators
with smooth-mode realizations on the dense source cores, the uniform pointwise
bounds on the physical kernels and perturbation `q.snd`, the `1 / 8` baseline
signed ball/shell multiplier margin, and the radially averaged wave/damping
commutator estimate.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

section IncidentShootSolver

variable {R a b S : ℝ} {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1

/-- Proposition 5.7, (5.40): construct the order-indexed solver `G` by codomain-restricting bounded
incident radial-shoot operators into the joined Dirichlet energy subspace. -/
@[expose] noncomputable def incidentRadialShootSolver
    {J : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (shoot : Order → Src →L[ℝ] E)
    (hmem : ∀ n g, shoot n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (n : Order) :
    Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) :=
  { toLinearMap := (shoot n).toLinearMap.codRestrict
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)) (hmem n)
    cont := (shoot n).continuous.subtype_mk (hmem n) }

/-- Underlying value of `incidentRadialShootSolver` in `JoinedPhysicalModalL2`. -/
theorem coe_incidentRadialShootSolver
    {J : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (shoot : Order → Src →L[ℝ] E)
    (hmem : ∀ n g, shoot n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (n : Order) (g : Src) :
    (incidentRadialShootSolver hab test shoot hmem n g : E) = shoot n g := rfl

/-- Proposition 5.7, (5.40): discharge `_hG` for `incidentRadialShootSolver` from the equation
identity on the underlying shoot operators. -/
theorem incidentRadialShootSolver_hG
    {J Q : Type*} (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (shoot : Order → Src →L[ℝ] E)
    (hmem : ∀ n g, shoot n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hGshoot : ∀ n g q, lhs n q (shoot n g) = rhs n q g) :
    ∀ n g q, lhs n q (incidentRadialShootSolver hab test shoot hmem n g : E) = rhs n q g :=
  hGshoot

end IncidentShootSolver

section ShellMultiplierCore

variable {a b S : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): width-uniform `L²` norm bound on the unaveraged shell multiplier core
`U + (MV + (ε * lam) • F)` in terms of the shifted energy `E₀`. -/
theorem norm_shiftedNativeMultiplierCore_le
    {U Vx F MV : Hx} {ε lam K Ib A₀ : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hK : 0 < K) (hIb : 0 ≤ Ib)
    (hF : ‖F‖ ≤ 4 * K / ε * ‖U‖) (hMV : ‖MV‖ ≤ 5 * lam * ‖Vx‖) :
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2)
    ‖U + (MV + (ε * lam) • F)‖ ≤
      (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K)) *
        ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) := by
  intro E₀
  have hbase := norm_joinedShellAverage_source_test_le (a := a) (b := b) (S := S) (τ := 1)
    (S₀ := (0 : Hx →L[ℝ] Hx)) (U := U) (V := Vx) (F := F) (MV := MV) (A := A₀)
    hε hlam hK hF hMV
  dsimp only at hbase
  have hzero : joinedPairingMultiplier (joinedShellAverage a b S 1) (0 : Hx →L[ℝ] Hx) U = 0 := by
    change joinedShellAverage a b S 1 ((0 : Hx →L[ℝ] Hx) (joinedShellAverage a b S 1 U)) = 0
    simp
  rw [hzero, smul_zero, add_zero, norm_zero, mul_zero, add_zero] at hbase
  have hcoeff : 0 ≤ 1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) := by positivity
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrt : Real.sqrt (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2) ≤
      (Real.sqrt ε)⁻¹ * Real.sqrt E₀ := by
    apply (le_inv_mul_iff₀ hs).2
    rw [← Real.sqrt_mul hε.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hIb)
  exact hbase.trans (mul_le_mul_of_nonneg_left hsqrt hcoeff)

end ShellMultiplierCore

section PhysicalKernelBounds

/-- Cauchy-Schwarz pairing bound for a continuous real kernel on a compact
finite-measure space paired against an `L²` test function. -/
private theorem abs_integral_mul_lp_two_le_of_bound {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {k : X → ℝ} (hk : Continuous k) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, |k z| ≤ M) (f : Lp ℝ 2 μ) :
    |∫ z, k z * f z ∂μ| ≤ M * Real.sqrt (μ.real Set.univ) * ‖f‖ := by
  let hkLp : MemLp k 2 μ := ContinuousMap.memLp (p := 2) μ ℝ ⟨k, hk⟩
  have h1 : (∫ z, k z * f z ∂μ) = ⟪hkLp.toLp k, f⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hkLp.coeFn_toLp] with z hz
    rw [hz, Real.inner_apply, mul_comm]
  have h2 : ‖hkLp.toLp k‖ ^ 2 ≤ (M * Real.sqrt (μ.real Set.univ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ μ.real Set.univ from ENNReal.toReal_nonneg),
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      ∫ z, ⟪hkLp.toLp k z, hkLp.toLp k z⟫_ℝ ∂μ
        = ∫ z, k z ^ 2 ∂μ := by
            apply integral_congr_ae
            filter_upwards [hkLp.coeFn_toLp] with z hz
            rw [hz, Real.inner_apply, sq]
      _ ≤ ∫ _, M ^ 2 ∂μ := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg (k z))
              (integrable_const _) (Eventually.of_forall fun z => ?_)
            have hkz := abs_le.mp (hbound z)
            nlinarith only [hkz.1, hkz.2]
      _ = M ^ 2 * μ.real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
  have hnorm : ‖hkLp.toLp k‖ ≤ M * Real.sqrt (μ.real Set.univ) :=
    le_of_sq_le_sq h2 (mul_nonneg hM (Real.sqrt_nonneg _))
  rw [h1]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))

variable {R a b S α L δ ε : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1

/-- Proposition 5.7, (5.40): bound the first (ball-chart) component of
`joinedNativeSignedChartPairings` from uniform pointwise bounds on the physical ball kernel `B` and
the shell source transfer scale. -/
theorem abs_joinedNativeSignedChartPairings_fst_le
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E) (t : Src)
    {Mb Ms : ℝ} (hMb : 0 ≤ Mb) (hMs : 0 ≤ Ms)
    (hB : ∀ w : Annulus, |B w u| ≤ Mb)
    (hscale : ∀ z : ShellForcingDomain a b,
      |joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z| ≤ Ms) :
    |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε hα hL hδ hd hd₀ B O u t).1| ≤
      Ms * Mb * Real.sqrt ((shellForcingMeasure a b S 1).real Set.univ) * ‖t.snd‖ +
      Mb * Real.sqrt ((ballForcingMeasure R ρb).real Set.univ) * ‖t.fst‖ := by
  have hk₁ : Continuous (fun z : ShellForcingDomain a b =>
      joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z *
        B (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ
          (joinedNativeAnnularCoordinates z)) u) :=
    (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd).continuous.mul
      ((B.continuous.clm_apply continuous_const).comp
        ((joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).continuous.comp
          (joinedNativeAnnularCoordinates : C(ShellForcingDomain a b, Annulus)).continuous))
  have hk₂ : Continuous (fun z : BallForcingDomain R =>
      B (joinedNativeAnnularCoordinates z) u) :=
    (B.continuous.clm_apply continuous_const).comp
      (joinedNativeAnnularCoordinates : C(BallForcingDomain R, Annulus)).continuous
  have h₁ := abs_integral_mul_lp_two_le_of_bound (μ := shellForcingMeasure a b S 1)
    hk₁ (mul_nonneg hMs hMb) (fun z => by
      rw [abs_mul]
      exact mul_le_mul (hscale z) (hB _) (abs_nonneg _) hMs) t.snd
  have h₂ := abs_integral_mul_lp_two_le_of_bound (μ := ballForcingMeasure R ρb)
    hk₂ hMb (fun z => hB _) t.fst
  unfold joinedNativeSignedChartPairings
  dsimp only
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Proposition 5.7, (5.40): bound the second (outer-chart) component of
`joinedNativeSignedChartPairings` from uniform pointwise bounds on the physical outer kernel `O` and
the ball inverse source transfer scale. -/
theorem abs_joinedNativeSignedChartPairings_snd_le
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E) (t : Src)
    {Mo Mi : ℝ} (hMo : 0 ≤ Mo) (hMi : 0 ≤ Mi)
    (hO : ∀ w : Annulus, |O w u| ≤ Mo)
    (hinvScale : ∀ z : BallForcingDomain R,
      |joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z| ≤ Mi) :
    |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε hα hL hδ hd hd₀ B O u t).2| ≤
      Mo * Real.sqrt ((shellForcingMeasure a b S 1).real Set.univ) * ‖t.snd‖ +
      Mi * Mo * Real.sqrt ((ballForcingMeasure R ρb).real Set.univ) * ‖t.fst‖ := by
  have hk₁ : Continuous (fun z : ShellForcingDomain a b =>
      O (joinedNativeAnnularCoordinates z) u) :=
    (O.continuous.clm_apply continuous_const).comp
      (joinedNativeAnnularCoordinates : C(ShellForcingDomain a b, Annulus)).continuous
  have hk₂ : Continuous (fun z : BallForcingDomain R =>
      joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z *
        O (joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates z)) u) :=
    (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀).continuous.mul
      ((O.continuous.clm_apply continuous_const).comp
        ((continuous_joinedAnnularChart ε α L Ω hH).comp
          (joinedNativeAnnularCoordinates : C(BallForcingDomain R, Annulus)).continuous))
  have h₁ := abs_integral_mul_lp_two_le_of_bound (μ := shellForcingMeasure a b S 1)
    hk₁ hMo (fun z => hO _) t.snd
  have h₂ := abs_integral_mul_lp_two_le_of_bound (μ := ballForcingMeasure R ρb)
    hk₂ (mul_nonneg hMi hMo) (fun z => by
      rw [abs_mul]
      exact mul_le_mul (hinvScale z) (hO _) (abs_nonneg _) hMi) t.fst
  unfold joinedNativeSignedChartPairings
  dsimp only
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

end PhysicalKernelBounds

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
`ShiftedIncidentNativeSolve.eventually_exists_orderIndexed_periodicEnergySolvers_of_smoothModes`
with `G` constructed by `incidentRadialShootSolver`, `_hG` discharged by
`incidentRadialShootSolver_hG`, and `_hmode` assembled from smooth-mode realizations of the incident
shoots, the width-uniform shell multiplier core bound, and the pointwise physical kernel bounds on
`Kb` and `Kx`.

The bounded incident shoot operators with smooth-mode realizations, the
uniform pointwise kernel and perturbation bounds, the `1 / 8` baseline signed
multiplier margin, and the wave/damping commutator bound remain explicit
inputs. -/
theorem eventually_exists_orderIndexed_periodicEnergySolvers_of_incidentPhysicalEstimates
    {J Q : Type*} (hR : 0 < R) (hab : a < b)
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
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
    (shoot : Order → Src →L[ℝ] E)
    (_hmem : ∀ n g, shoot n g ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (_hGshoot : ∀ n g q, lhs n q (shoot n g) = rhs n q g)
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
    (_hshootMode : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
        ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (shoot n g)
      let Is := joinedShellForcingStripIsometry a b S
      ∃ (pm : JoinedSmoothJetMode R a b) (MV : Hx)
        (Ib Z Mb Mo Ms Mi Bw Cw rw : ℝ)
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
        u = shoot n g ∧
        U = joinedFluxSlot R a b S (shoot n g) ∧
        0 ≤ Ib ∧ ‖u.fst‖ ^ 2 ≤ Cb n * Ib ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        Real.sqrt E₀ ≤ Z ∧ Z ^ 2 ≤ ε ^ (-p) * E₀ ∧
        0 ≤ Mb ∧ 0 ≤ Mo ∧ 0 ≤ Ms ∧ 0 ≤ Mi ∧
        (∀ w : Annulus, |Kb n τ w u| ≤ Mb) ∧
        (∀ w : Annulus, |Kx n τ w u| ≤ Mo) ∧
        (∀ z : ShellForcingDomain a b,
          |joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z| ≤ Ms) ∧
        (∀ z : BallForcingDomain R,
          |joinedBallInverseSourceScale ε α L hε.1 hα hL hd hd₀ z| ≤ Mi) ∧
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
        (1 / 8) * E₀ ≤ (⟪g.fst, tb⟫_ℝ - ⟪Is g.snd, W⟫_ℝ) + err),
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (A n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  filter_upwards [eventually_exists_orderIndexed_periodicEnergySolvers_of_smoothModes
    dirs hR hab hH hα hL hδ hd hd₀ Kb Kx test lhs rhs hb hx hμ L₀ combine Dsrc hDsrc
    lam K ρ Cb hlam hK hρ hCb S₀ Snorm hSnorm hSnorm0 P P₀ hP M w embed A hform
    hCx hCbChart hCq hp] with ε hsolve
  intro hε hlen hρsq shoot hmem hGshoot hLcomb hF hsplit T hread hshootMode
  let G := incidentRadialShootSolver hab test shoot hmem
  have hG := incidentRadialShootSolver_hG hab test lhs rhs shoot hmem hGshoot
  refine hsolve hε hlen hρsq G hG hLcomb hF hsplit T hread ?_
  intro n τ hτ g hg
  obtain ⟨pm, MV, Ib, Z, Mb, Mo, Ms, Mi, Bw, Cw, rw, j, m, Nw, Wop, Lw, tb,
    hu_eq, hU_eq, hIb, hBall, hMV, htb, hZ, hZE,
    hMb, hMo, hMs, hMi, hKb, hKx, hscale, hinvScale, hCxBd, hCbBd, hqnorm,
    hCw, hrw, hjm, hsmall, hWave, hbase⟩ := hshootMode n τ hτ g hg
  let u := pm.jet ε Ω S hR hab
  let U := u.snd.fst 1
  let Vx := u.snd.fst 2
  let F := u.snd.fst 0
  let A₀ := ‖u.snd.snd‖
  let Is := joinedShellForcingStripIsometry a b S
  let Mv := U + (MV + (ε * lam n) • F)
  let t : Src := WithLp.toLp 1 (tb, Is.symm Mv)
  let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
  let km := 1 + 5 * Real.sqrt (lam n * K n) + 4 * (lam n * K n)
  let αx := Real.sqrt ((shellForcingMeasure a b S 1).real Set.univ)
  let αb := Real.sqrt ((ballForcingMeasure R ρb).real Set.univ)
  have hprim : ‖F‖ ≤ 4 * K n / ε * ‖U‖ :=
    pm.norm_shell_value_le_four_mul_div_eps (ε := ε) (Ω := Ω) (S := S) hR hab (hlen n)
  have hMv : ‖t.snd‖ ≤ km * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) := by
    change ‖Is.symm Mv‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact norm_shiftedNativeMultiplierCore_le hε.1 (hlam n).le (hK n) hIb hprim hMV
  have hJx :
      |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀
        (Kb n τ) (Kx n τ) u t).2| ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 := by
    refine (abs_joinedNativeSignedChartPairings_snd_le (Ω := Ω) hH hε.1 hα hL hδ hd hd₀
      (Kb n τ) (Kx n τ) u t hMo hMi hKx hinvScale).trans ?_
    calc
      Mo * αx * ‖t.snd‖ + Mi * Mo * αb * ‖t.fst‖
        ≤ Mo * αx * (km * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀)) +
          Mi * Mo * αb * (Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀)) := by
            have h1 : 0 ≤ Mo * αx := mul_nonneg hMo (Real.sqrt_nonneg _)
            have h2 : 0 ≤ Mi * Mo * αb := by positivity
            exact add_le_add (mul_le_mul_of_nonneg_left hMv h1) (mul_le_mul_of_nonneg_left htb h2)
      _ = (Mo * αx * km + Mi * Mo * αb * Cb n) * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) := by ring
      _ ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 := hCxBd
  have hJb :
      |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀
        (Kb n τ) (Kx n τ) u t).1| ≤ ε ^ B₀ * CbChart * (1 + ε⁻¹) ^ mb * Z ^ 2 := by
    refine (abs_joinedNativeSignedChartPairings_fst_le (Ω := Ω) hH hε.1 hα hL hδ hd hd₀
      (Kb n τ) (Kx n τ) u t hMb hMs hKb hscale).trans ?_
    calc
      Ms * Mb * αx * ‖t.snd‖ + Mb * αb * ‖t.fst‖
        ≤ Ms * Mb * αx * (km * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀)) +
          Mb * αb * (Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀)) := by
            have h1 : 0 ≤ Ms * Mb * αx := by positivity
            have h2 : 0 ≤ Mb * αb := mul_nonneg hMb (Real.sqrt_nonneg _)
            exact add_le_add (mul_le_mul_of_nonneg_left hMv h1) (mul_le_mul_of_nonneg_left htb h2)
      _ = (Ms * Mb * αx * km + Mb * αb * Cb n) * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) := by ring
      _ ≤ ε ^ B₀ * CbChart * (1 + ε⁻¹) ^ mb * Z ^ 2 := hCbBd
  exact ⟨pm, MV, Ib, Z, Bw, Cw, rw, j, m, Nw, Wop, Lw, tb,
    hu_eq, hU_eq, hIb, hBall, hMV, htb, hZ, hZE, hJx, hJb, hqnorm,
    hCw, hrw, hjm, hsmall, hWave, hbase⟩

end Consumer

end NLW
