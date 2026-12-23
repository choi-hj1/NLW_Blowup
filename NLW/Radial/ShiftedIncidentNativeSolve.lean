module

public import NLW.Radial.ShiftedNativeSignedEnergy

/-! # Width-uniform shell multiplier and smooth-mode bounds for shifted native solves

Proposition 5.7, (5.40), and Section 6.5: prove width-uniform (`τ`-independent) estimates for the
radially averaged shell multiplier `joinedPairingMultiplier (joinedShellAverage a b S τ) S₀` and its
pairing with the actual regularized perturbation `joinedNativeFixedWidthPerturbation`, combine the
wave and damping commutator bounds with a baseline signed margin to obtain the `1 / 16` unperturbed
margin, and collect the Dirichlet primitive and scaled energy norm estimates for
`JoinedSmoothJetMode`.

The final theorem instantiates
`eventually_exists_orderIndexed_periodicEnergySolvers_of_nativeChartBounds` with
these estimates discharged. The incident radial-shoot operator `G` with `_hG` and
the other ball/chart pairing bounds are hypotheses of this theorem.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

section WidthUniformMultiplier

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): the radially averaged shell pairing multiplier is bounded in norm
uniformly in the averaging width `τ`. -/
theorem norm_joinedPairingMultiplier_shellAverage_le
    (S₀ : Hx →L[ℝ] Hx) (U : Hx) :
    ‖joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U‖ ≤ ‖S₀‖ * ‖U‖ := by
  let avg := joinedShellAverage a b S τ
  have havg (v : Hx) : ‖avg v‖ ≤ ‖v‖ :=
    (avg.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v)
      (norm_joinedShellAverage_le a b S τ))
  change ‖avg (S₀ (avg U))‖ ≤ ‖S₀‖ * ‖U‖
  exact (havg _).trans ((S₀.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (havg U) (norm_nonneg S₀)))

/-- Proposition 5.7, (5.40): pairing any unweighted shell forcing element with the transported
`joinedPairingMultiplier` obeys a `τ`-uniform Cauchy-Schwarz bound. -/
theorem abs_inner_shellForcingStripIsometry_symm_multiplier_le
    (q : Lp ℝ 2 (shellForcingMeasure a b S 1)) (S₀ : Hx →L[ℝ] Hx) (U : Hx) :
    |⟪q, (joinedShellForcingStripIsometry a b S).symm
        (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)⟫_ℝ| ≤
      ‖S₀‖ * ‖q‖ * ‖U‖ := by
  calc
    |⟪q, (joinedShellForcingStripIsometry a b S).symm
        (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)⟫_ℝ|
      ≤ ‖q‖ * ‖(joinedShellForcingStripIsometry a b S).symm
          (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖q‖ * ‖joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖q‖ * (‖S₀‖ * ‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_joinedPairingMultiplier_shellAverage_le S₀ U)
          (norm_nonneg q)
    _ = ‖S₀‖ * ‖q‖ * ‖U‖ := by ring

/-- Proposition 5.7, (5.40): derive the shell-correction pairing budget of `_hnative` from a
width-uniform `L²` norm bound on the shell component of `joinedNativeFixedWidthPerturbation`.
-/
theorem abs_inner_shell_correction_le_of_norm_bound
    {ε B₀ Cq Z E₀ : ℝ} {mt : ℕ}
    (hε : 0 < ε) (hCq : 0 ≤ Cq) (hZ : Real.sqrt E₀ ≤ Z)
    (q : Lp ℝ 2 (shellForcingMeasure a b S 1)) (S₀ : Hx →L[ℝ] Hx) (U : Hx)
    (hU : ε * ‖U‖ ^ 2 ≤ E₀)
    (hq : ‖q‖ ≤ ε ^ B₀ * Cq * (1 + ε⁻¹) ^ mt * Real.sqrt ε * Z) :
    |⟪q, (joinedShellForcingStripIsometry a b S).symm
        (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)⟫_ℝ| ≤
      ε ^ B₀ * (‖S₀‖ * Cq) * (1 + ε⁻¹) ^ mt * Z ^ 2 := by
  have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqrtU : Real.sqrt ε * ‖U‖ ≤ Real.sqrt E₀ := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hε.le]
    exact hU
  have hZ0 : 0 ≤ Z := (Real.sqrt_nonneg E₀).trans hZ
  have hfac : 0 ≤ ε ^ B₀ * Cq * (1 + ε⁻¹) ^ mt := by positivity
  calc
    |⟪q, (joinedShellForcingStripIsometry a b S).symm
        (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)⟫_ℝ|
      ≤ ‖S₀‖ * ‖q‖ * ‖U‖ :=
        abs_inner_shellForcingStripIsometry_symm_multiplier_le q S₀ U
    _ ≤ ‖S₀‖ * (ε ^ B₀ * Cq * (1 + ε⁻¹) ^ mt * Real.sqrt ε * Z) * ‖U‖ := by
        gcongr
    _ = ε ^ B₀ * (‖S₀‖ * Cq) * (1 + ε⁻¹) ^ mt * Z * (Real.sqrt ε * ‖U‖) := by ring
    _ ≤ ε ^ B₀ * (‖S₀‖ * Cq) * (1 + ε⁻¹) ^ mt * Z * Z := by
        have h1 : 0 ≤ ε ^ B₀ * (‖S₀‖ * Cq) * (1 + ε⁻¹) ^ mt * Z := by positivity
        exact mul_le_mul_of_nonneg_left (hsqrtU.trans hZ) h1
    _ = ε ^ B₀ * (‖S₀‖ * Cq) * (1 + ε⁻¹) ^ mt * Z ^ 2 := by ring

/-- Proposition 5.7, (5.40): the shell radial slot norm is controlled by the shifted energy via `‖U‖
≤ (√ε)⁻¹ * √E₀`. -/
theorem norm_shell_radial_le_inv_sqrt_eps_mul_sqrt_energy
    {ε E₀ : ℝ} {U : Hx} (hε : 0 < ε) (hU : ε * ‖U‖ ^ 2 ≤ E₀) :
    ‖U‖ ≤ (Real.sqrt ε)⁻¹ * Real.sqrt E₀ := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  apply (le_inv_mul_iff₀ hs).2
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hε.le]
  exact hU

end WidthUniformMultiplier

section UnperturbedMargin

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): subtract the radially averaged wave and damping commutator error
(bounded by `abs_inner_joinedShellAverage_wave_add_damping_le`) from a `1 / 8` baseline margin to
yield the `1 / 16` unperturbed signed pairing margin used in `_hnative`. -/
theorem unperturbed_signedNativePairing_of_wave_damping_margin
    {S₀ W : Hx →L[ℝ] Hx} {U L : Hx}
    {ε B C r E₀ Pbase : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hr : 0 ≤ r) (hj : j ≤ m)
    (hU : ε * ‖U‖ ^ 2 ≤ E₀)
    (hsmall : C * (m + 1) / Real.sqrt N + r + |B| * ‖S₀‖ * ε ≤ 1 / 16)
    (hWave : let avg := joinedShellAverage a b S τ
      |⟪avg L, S₀ (avg U)⟫_ℝ + ((j : ℝ) + 1 / 2) * ⟪W (avg U), avg U⟫_ℝ| ≤
        (C * |(j : ℝ) + 1 / 2| / Real.sqrt N + r) * ‖avg U‖ ^ 2)
    (hbase : (1 / 8) * E₀ ≤ Pbase) :
    let avg := joinedShellAverage a b S τ
    let err := ⟪L + (-(ε * B)) • U, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ
    (1 / 16) * E₀ ≤ Pbase - err := by
  intro avg err
  have hwd := abs_inner_joinedShellAverage_wave_add_damping_le (a := a) (b := b) (S := S) (τ := τ)
    (B := B) hε hC hr hj hWave
  have hE₀ : 0 ≤ E₀ := (mul_nonneg hε (sq_nonneg ‖U‖)).trans hU
  have herr_le : err ≤ (1 / 16) * E₀ := by
    calc
      err ≤ |err| := le_abs_self err
      _ ≤ ε * (C * (m + 1) / Real.sqrt N + r + |B| * ‖S₀‖ * ε) * ‖U‖ ^ 2 := hwd
      _ = (C * (m + 1) / Real.sqrt N + r + |B| * ‖S₀‖ * ε) * (ε * ‖U‖ ^ 2) := by ring
      _ ≤ (1 / 16) * E₀ := by
          apply mul_le_mul hsmall hU (mul_nonneg hε (sq_nonneg ‖U‖)) (by norm_num)
  linarith only [hbase, herr_le]

end UnperturbedMargin

section SmoothModeBounds

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}

/-- Proposition 5.7, (5.40): collect the Dirichlet primitive bound, the scaled joined energy norm
bound, and the radial-slot energy estimate for an actual smooth joined jet mode
`JoinedSmoothJetMode`. -/
theorem JoinedSmoothJetMode.shiftedNative_mode_bounds
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    {Ib Cb lam K ρ : ℝ} (hε : 0 < ε) (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb)
    (hlam : 0 < lam) (hK : 0 < K) (hρ : 0 < ρ)
    (hlen : b - a ≤ 4 * K / ε)
    (hBall : ‖(p.jet ε Ω S hR hab).fst‖ ^ 2 ≤ Cb * Ib)
    (hρsq : ε * (Cb + (1 + (b - a) ^ 2) / ε + (ε * (lam / K))⁻¹ + (ε * lam)⁻¹) ≤ ρ ^ 2) :
    let u := p.jet ε Ω S hR hab
    let E₀ := Ib + ε * (‖u.snd.fst 1‖ ^ 2 + (lam / K) * ‖u.snd.fst 2‖ ^ 2 + lam * ‖u.snd.snd‖ ^ 2)
    ‖u.snd.fst 0‖ ≤ 4 * K / ε * ‖u.snd.fst 1‖ ∧
      ε * (‖u‖ / ρ) ^ 2 ≤ E₀ ∧
      ε * ‖u.snd.fst 1‖ ^ 2 ≤ E₀ ∧
      ‖u.snd.fst 1‖ ≤ (Real.sqrt ε)⁻¹ * Real.sqrt E₀ := by
  intro u E₀
  have hprim := p.norm_shell_value_le_four_mul_div_eps (ε := ε) (Ω := Ω) (S := S) hR hab hlen
  have hEn := p.eps_mul_norm_div_sq_le_shiftedEnergy (ε := ε) (Ω := Ω) (S := S) hR hab
    hε hIb hCb hlam hK hρ hBall hρsq
  have hU_le : ε * ‖u.snd.fst 1‖ ^ 2 ≤ E₀ := by
    dsimp only [E₀]
    have hq : 0 ≤ lam / K := div_nonneg hlam.le hK.le
    linarith only [hIb, mul_nonneg hε.le (mul_nonneg hq (sq_nonneg ‖u.snd.fst 2‖)),
      mul_nonneg hε.le (mul_nonneg hlam.le (sq_nonneg ‖u.snd.snd‖))]
  exact ⟨hprim, hEn, hU_le, norm_shell_radial_le_inv_sqrt_eps_mul_sqrt_energy hε hU_le⟩

end SmoothModeBounds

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
`eventually_exists_orderIndexed_periodicEnergySolvers_of_nativeChartBounds` by deriving the shell
primitive bound, the scaled energy norm bound, the width-uniform shell-correction pairing bound, and
the `1 / 16` unperturbed signed pairing margin from smooth joined jet modes, width-uniform bounds on
`joinedNativeFixedWidthPerturbation`, and wave/damping commutator control.

Constructing the incident radial-shoot solver `G` satisfying `_hG` and proving
the remaining ball/chart pairing bounds remain external inputs. -/
theorem eventually_exists_orderIndexed_periodicEnergySolvers_of_smoothModes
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
    (hlen : ∀ n, b - a ≤ 4 * K n / ε)
    (hρsq : ∀ n, ε * (Cb n + (1 + (b - a) ^ 2) / ε + (ε * (lam n / K n))⁻¹ + (ε * lam n)⁻¹) ≤
      ρ n ^ 2)
    (G : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (_hG : ∀ n g q, lhs n q (G n g : E) = rhs n q g)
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
    (_hmode : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
        ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (G n g : E)
      let Is := joinedShellForcingStripIsometry a b S
      ∃ (pm : JoinedSmoothJetMode R a b) (MV : Hx) (Ib Z Bw Cw rw : ℝ)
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
        let t : Src := WithLp.toLp 1 (tb, Is.symm Mv)
        let Jp := joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀
          (Kb n τ) (Kx n τ) u t
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        let err := ⟪Lw + (-(ε * Bw)) • U, ε • Tv⟫_ℝ +
          ε * ((j : ℝ) + 1 / 2) *
            ⟪joinedPairingMultiplier (joinedShellAverage a b S τ) Wop U, U⟫_ℝ
        u = (G n g : E) ∧
        U = joinedFluxSlot R a b S (G n g : E) ∧
        0 ≤ Ib ∧ ‖u.fst‖ ^ 2 ≤ Cb n * Ib ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        Real.sqrt E₀ ≤ Z ∧ Z ^ 2 ≤ ε ^ (-p) * E₀ ∧
        |Jp.2| ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 ∧
        |Jp.1| ≤ ε ^ B₀ * CbChart * (1 + ε⁻¹) ^ mb * Z ^ 2 ∧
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
  have hCt : 0 ≤ Snorm * Cq := mul_nonneg hSnorm0 hCq
  filter_upwards [eventually_exists_orderIndexed_periodicEnergySolvers_of_nativeChartBounds
    dirs hab hH hα hL hδ hd hd₀ Kb Kx test lhs rhs hb hx hμ L₀ combine Dsrc hDsrc
    lam K ρ Cb (fun n => (hlam n).le) hK hρ hCb S₀ P P₀ hP M w embed A hform
    hCx hCbChart hCt hp] with ε hsolve
  intro hε hlen hρsq G hG hLcomb hF hsplit T hread hmode
  refine hsolve hε G hG hLcomb hF hsplit T hread ?_
  intro n τ hτ g hg
  obtain ⟨pm, MV, Ib, Z, Bw, Cw, rw, j, m, Nw, Wop, Lw, tb,
    hu_eq, hU_eq, hIb, hBall, hMV, htb, hZ, hZE, hJx, hJb, hqnorm,
    hCw, hrw, hjm, hsmall, hWave, hbase⟩ := hmode n τ hτ g hg
  obtain ⟨hprim, hEn, hU_le, _⟩ := pm.shiftedNative_mode_bounds (ε := ε) (Ω := Ω) (S := S)
    hR hab hε.1 hIb (hCb n) (hlam n) (hK n) (hρ n) (hlen n) hBall (hρsq n)
  have hqpair :
      |⟪(joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
          ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (G n g : E)).snd,
        (joinedShellForcingStripIsometry a b S).symm
          (joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n)
            ((pm.jet ε Ω S hR hab).snd.fst 1))⟫_ℝ| ≤
      ε ^ B₀ * (Snorm * Cq) * (1 + ε⁻¹) ^ mt * Z ^ 2 := by
    refine (abs_inner_shell_correction_le_of_norm_bound (τ := τ) hε.1 hCq hZ _ (S₀ n) _ hU_le
      hqnorm).trans ?_
    have hfac : 0 ≤ ε ^ B₀ * (1 + ε⁻¹) ^ mt * Z ^ 2 := by
      have := hε.1
      positivity
    calc
      ε ^ B₀ * (‖S₀ n‖ * Cq) * (1 + ε⁻¹) ^ mt * Z ^ 2
        = ‖S₀ n‖ * (Cq * (ε ^ B₀ * (1 + ε⁻¹) ^ mt * Z ^ 2)) := by ring
      _ ≤ Snorm * (Cq * (ε ^ B₀ * (1 + ε⁻¹) ^ mt * Z ^ 2)) :=
          mul_le_mul_of_nonneg_right (hSnorm n) (mul_nonneg hCq hfac)
      _ = ε ^ B₀ * (Snorm * Cq) * (1 + ε⁻¹) ^ mt * Z ^ 2 := by ring
  have hunpert := unperturbed_signedNativePairing_of_wave_damping_margin (τ := τ)
    hε.1.le hCw hrw hjm hU_le hsmall hWave hbase
  have hunpert' :
      (1 / 16) * (Ib + ε * (‖(pm.jet ε Ω S hR hab).snd.fst 1‖ ^ 2 +
        (lam n / K n) * ‖(pm.jet ε Ω S hR hab).snd.fst 2‖ ^ 2 +
        lam n * ‖(pm.jet ε Ω S hR hab).snd.snd‖ ^ 2)) ≤
      ⟪g.fst, tb⟫_ℝ - ⟪joinedShellForcingStripIsometry a b S g.snd,
        (pm.jet ε Ω S hR hab).snd.fst 1 + (MV + (ε * lam n) • (pm.jet ε Ω S hR hab).snd.fst 0) +
          ε • joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n)
            ((pm.jet ε Ω S hR hab).snd.fst 1)⟫_ℝ := by
    linarith only [hunpert]
  rw [hU_eq] at hprim hEn htb hZE hJx hJb hqpair hunpert'
  rw [hu_eq] at hprim hMV hEn htb hZE hJx hJb hunpert'
  exact ⟨(G n g : E).snd.fst 2, (G n g : E).snd.fst 0, MV,
    Ib, ‖(G n g : E).snd.snd‖, Z, tb,
    hIb, hprim, hMV, hEn, htb, hZE, hJx, hJb, hqpair, hunpert'⟩

end Consumer

end NLW
