module

public import NLW.Acoustic.ShiftedOrderSolverActual
public import NLW.Radial.JoinedBaseAssembly
public import NLW.Radial.JoinedCombinedError
public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Acoustic.ShiftedOrderSolverActual

/-! # Signed native energy pairing for shifted order solves

Proposition 5.7, (5.40), and Section 6.5: assemble the native shell packet bounds, the radially
averaged wave and damping error estimates, and the width-uniform native chart error absorption to
discharge the `hpair` hypothesis of
`exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing`.

The remaining analytic inputs are the unperturbed native signed pairing
margin (from the actual ball bulk and projected-cone multiplier identity)
and the width-uniform chart and shell-correction bounds on the regularized
perturbation `joinedNativeFixedWidthPerturbation`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

section ShellPackets

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}

/-- Proposition 5.7, (5.40): for a smooth joined jet mode on a shell of length at most `4 * K / ε`,
the native shell value slot satisfies the Dirichlet primitive bound required by `hpair`. -/
theorem JoinedSmoothJetMode.norm_shell_value_le_four_mul_div_eps
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) {K : ℝ}
    (hlen : b - a ≤ 4 * K / ε) :
    let u := p.jet ε Ω S hR hab
    ‖u.snd.fst 0‖ ≤ 4 * K / ε * ‖u.snd.fst 1‖ := by
  intro u
  exact (p.norm_shell_value_le_length_mul_norm_radial (ε := ε) (Ω := Ω) (S := S) hR hab).trans
    (mul_le_mul_of_nonneg_right hlen (norm_nonneg _))

/-- Proposition 5.7, (5.40): convert a ball norm bound on a smooth joined jet mode into the scaled
norm bound `ε * (‖u‖ / ρ) ^ 2 ≤ E₀` used in `hpair`. -/
theorem JoinedSmoothJetMode.eps_mul_norm_div_sq_le_shiftedEnergy
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    {Ib Cb lam K ρ : ℝ} (hε : 0 < ε) (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb)
    (hlam : 0 < lam) (hK : 0 < K) (hρ : 0 < ρ)
    (hBall : ‖(p.jet ε Ω S hR hab).fst‖ ^ 2 ≤ Cb * Ib)
    (hρsq : ε * (Cb + (1 + (b - a) ^ 2) / ε + (ε * (lam / K))⁻¹ + (ε * lam)⁻¹) ≤ ρ ^ 2) :
    let u := p.jet ε Ω S hR hab
    ε * (‖u‖ / ρ) ^ 2 ≤
      Ib + ε * (‖u.snd.fst 1‖ ^ 2 + (lam / K) * ‖u.snd.fst 2‖ ^ 2 + lam * ‖u.snd.snd‖ ^ 2) := by
  intro u
  have hαU : 0 < ε := hε
  have hαV : 0 < ε * (lam / K) := mul_pos hε (div_pos hlam hK)
  have hαG : 0 < ε * lam := mul_pos hε hlam
  have hw := p.norm_jet_sq_le_weighted_energy (ε := ε) (Ω := Ω) (S := S) hR hab
    hIb hCb hαU hαV hαG hBall
  let C := Cb + (1 + (b - a) ^ 2) / ε + (ε * (lam / K))⁻¹ + (ε * lam)⁻¹
  let E₀ := Ib + ε * (‖u.snd.fst 1‖ ^ 2 + (lam / K) * ‖u.snd.fst 2‖ ^ 2 + lam * ‖u.snd.snd‖ ^ 2)
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hnorm : ‖u‖ ^ 2 ≤ C * E₀ := by
    refine hw.trans_eq ?_
    dsimp only [C, E₀]
    ring
  calc
    ε * (‖u‖ / ρ) ^ 2 = (ε / ρ ^ 2) * ‖u‖ ^ 2 := by
      rw [div_pow]
      ring
    _ ≤ (ε / ρ ^ 2) * (C * E₀) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (ε * C / ρ ^ 2) * E₀ := by ring
    _ ≤ 1 * E₀ := by
      apply mul_le_mul_of_nonneg_right _ hE₀
      exact (div_le_one (sq_pos_of_pos hρ)).mpr hρsq
    _ = E₀ := one_mul E₀

end ShellPackets

section WaveAndDamping

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): combine the radially averaged wave-commutator estimate and the damping
estimate on `joinedShellAverage a b S τ`. -/
theorem abs_inner_joinedShellAverage_wave_add_damping_le {S₀ W : Hx →L[ℝ] Hx}
    {U L : Hx} {ε B C r : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hr : 0 ≤ r) (hj : j ≤ m)
    (hWave : let avg := joinedShellAverage a b S τ
      |⟪avg L, S₀ (avg U)⟫_ℝ + ((j : ℝ) + 1 / 2) * ⟪W (avg U), avg U⟫_ℝ| ≤
        (C * |(j : ℝ) + 1 / 2| / Real.sqrt N + r) * ‖avg U‖ ^ 2) :
    let avg := joinedShellAverage a b S τ
    |⟪L + (-(ε * B)) • U, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (C * (m + 1) / Real.sqrt N + r + |B| * ‖S₀‖ * ε) * ‖U‖ ^ 2 := by
  intro avg
  have hw := abs_inner_joinedShellAverage_wave_le (a := a) (b := b) (S := S) (τ := τ)
    hε hC hr hj hWave
  have hd := abs_inner_joinedShellAverage_damping_le (a := a) (b := b) (S := S) (τ := τ) S₀ ε B U
  rw [inner_add_left, add_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add hw hd).trans_eq (by ring))

end WaveAndDamping

section NativeChartPairing

variable {R a b S α L δ ε₀ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1

/-- Proposition 5.7, (5.40): subtract the width-uniform regularized chart and correction error from
an unperturbed signed native pairing margin of `1 / 16` to obtain the `1 / 32` signed pairing
estimate of `hpair`. -/
theorem signedNativePairing_of_unperturbed_and_chart_error
    {ε τ lam K Ib A₀ : ℝ} (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀)
    (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ) (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E) (g : Src)
    (tb : Lp ℝ 2 (ballForcingMeasure R ρb)) (S₀ : Hx →L[ℝ] Hx)
    (U Vx F MV : Hx) :
    let I := joinedShellForcingStripIsometry a b S
    let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
      ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u
    let f : Src := g + q
    let M := U + (MV + (ε * lam) • F)
    let T := joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U
    let W := M + ε • T
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2)
    (1 / 16) * E₀ ≤ ⟪g.fst, tb⟫_ℝ - ⟪I g.snd, W⟫_ℝ →
    ⟪I q.snd, W⟫_ℝ - ⟪q.fst, tb⟫_ℝ ≤ E₀ / 32 →
    (1 / 32) * E₀ ≤ ⟪f.fst, tb⟫_ℝ - ⟪I f.snd, W⟫_ℝ := by
  intro I q f M T W E₀ hunpert hchart
  have hdiff :
      ⟪f.fst, tb⟫_ℝ - ⟪I f.snd, W⟫_ℝ =
        (⟪g.fst, tb⟫_ℝ - ⟪I g.snd, W⟫_ℝ) - (⟪I q.snd, W⟫_ℝ - ⟪q.fst, tb⟫_ℝ) := by
    change ⟪g.fst + q.fst, tb⟫_ℝ - ⟪I (g.snd + q.snd), W⟫_ℝ = _
    rw [map_add, inner_add_left, inner_add_left]
    ring
  rw [hdiff]
  linarith only [hunpert, hchart]

/-- Proposition 5.7, (5.40): for all sufficiently small positive `ε`, the width-uniform native chart
and shell-correction error budgets upgrade an unperturbed `1 / 16` signed native energy margin
directly to the `1 / 32` pairing inequality required by `hpair`. -/
theorem eventually_signedNativePairing_of_nativeChartBounds
    {B₀ p Cx Cb Ct : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct)
    (hp : p < B₀ - (max mx (max mb mt) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (hε : ε ∈ Ioo 0 ε₀)
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ))
    (u : E) (g : Src) (tb : Lp ℝ 2 (ballForcingMeasure R ρb)) (S₀ : Hx →L[ℝ] Hx)
    {U Vx F MV : Hx} {τ lam K Ib A₀ Z : ℝ},
    0 ≤ Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2) →
    Z ^ 2 ≤ ε ^ (-p) * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2)) →
    |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u
      (WithLp.toLp 1 (tb, (joinedShellForcingStripIsometry a b S).symm (U + (MV + (ε * lam) • F))))).2| ≤
      ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 →
    |(joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u
      (WithLp.toLp 1 (tb, (joinedShellForcingStripIsometry a b S).symm (U + (MV + (ε * lam) • F))))).1| ≤
      ε ^ B₀ * Cb * (1 + ε⁻¹) ^ mb * Z ^ 2 →
    |⟪(joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
        ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u).snd,
      (joinedShellForcingStripIsometry a b S).symm
        (joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U)⟫_ℝ| ≤
      ε ^ B₀ * Ct * (1 + ε⁻¹) ^ mt * Z ^ 2 →
    (1 / 16) * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2)) ≤
      ⟪g.fst, tb⟫_ℝ -
        ⟪joinedShellForcingStripIsometry a b S g.snd,
          U + (MV + (ε * lam) • F) +
            ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U⟫_ℝ →
    (1 / 32) * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖Vx‖ ^ 2 + lam * A₀ ^ 2)) ≤
      ⟪(g + joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
          ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u).fst, tb⟫_ℝ -
        ⟪joinedShellForcingStripIsometry a b S
            (g + joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
              ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u).snd,
          U + (MV + (ε * lam) • F) +
            ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U⟫_ℝ := by
  filter_upwards [@eventually_joined_integrated_wave_signed_error_of_native_chart_bounds
    (JoinedPhysicalModalL2 R a b S) _ _ α L δ R a b S Ω H d B₀ p Cx Cb Ct mx mb mt hCx hCb hCt hp]
    with ε hchart
  intro hε hH hα hL hδ hd hd₀ B O u g tb S₀ U Vx F MV τ lam K Ib A₀ Z
    hE hZE hx hb ht hunpert
  let I := joinedShellForcingStripIsometry a b S
  let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
    ρb 1 hH hε.1 hα hL hδ hd hd₀ B O u
  have hsub := hchart hε.1 ρb hH hα hL hδ hd hd₀ B O u tb S₀
    (U := U) (V := Vx) (F := F) (MV := MV) (Ex := I q.snd)
    (τ := τ) (lam := lam) (K := K) (Ib := Ib) (A := A₀)
    (pb := ⟪q.fst, tb⟫_ℝ) (pb₀ := 0) (Z := Z)
    rfl (sub_zero _) hE hZE hx hb ht
  rw [sub_zero] at hsub
  exact signedNativePairing_of_unperturbed_and_chart_error hH hε hα hL hδ hd hd₀
    B O u g tb S₀ U Vx F MV hunpert hsub

end NativeChartPairing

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

/-- Theorem 3 (Section 6.5), and Proposition 5.7, (5.40): discharge `hpair` in
`exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing` using the unperturbed native
signed pairing margin together with width-uniform native chart and shell-correction bounds on
`joinedNativeFixedWidthPerturbation`. -/
theorem eventually_exists_orderIndexed_periodicEnergySolvers_of_nativeChartBounds
    {J Q : Type*} (hab : a < b)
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
    (lam K ρ Cb : Order → ℝ) (hlam : ∀ n, 0 ≤ lam n) (hK : ∀ n, 0 < K n)
    (hρ : ∀ n, 0 < ρ n) (hCb : ∀ n, 0 ≤ Cb n) (S₀ : Order → Hx →L[ℝ] Hx)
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
    {B₀ p Cx CbChart Ct : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCbChart : 0 ≤ CbChart) (hCt : 0 ≤ Ct)
    (hp : p < B₀ - (max mx (max mb mt) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (hε : ε ∈ Ioo 0 ε₀)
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
    (_hnative : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let q := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
        ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (G n g : E)
      let U := joinedFluxSlot R a b S (G n g : E)
      let Is := joinedShellForcingStripIsometry a b S
      ∃ (Vx F MV : Hx) (Ib A₀ Z : ℝ) (tb : Lp ℝ 2 (ballForcingMeasure R ρb)),
        let Mv := U + (MV + (ε * lam n) • F)
        let Tv := joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n) U
        let W := Mv + ε • Tv
        let t : Src := WithLp.toLp 1 (tb, Is.symm Mv)
        let Jp := joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε.1 hα hL hδ hd hd₀
          (Kb n τ) (Kx n τ) (G n g : E) t
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        0 ≤ Ib ∧ ‖F‖ ≤ 4 * K n / ε * ‖U‖ ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ε * (‖(G n g : E)‖ / ρ n) ^ 2 ≤ E₀ ∧
        ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        Z ^ 2 ≤ ε ^ (-p) * E₀ ∧
        |Jp.2| ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 ∧
        |Jp.1| ≤ ε ^ B₀ * CbChart * (1 + ε⁻¹) ^ mb * Z ^ 2 ∧
        |⟪q.snd, Is.symm Tv⟫_ℝ| ≤ ε ^ B₀ * Ct * (1 + ε⁻¹) ^ mt * Z ^ 2 ∧
        (1 / 16) * E₀ ≤ ⟪g.fst, tb⟫_ℝ - ⟪Is g.snd, W⟫_ℝ),
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (A n) (G₀ n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  filter_upwards [eventually_signedNativePairing_of_nativeChartBounds hCx hCbChart hCt hp]
    with ε hpairStep
  intro hε G hG hLcomb hF hsplit T hread hnative
  refine exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing dirs hab hH hε hα hL hδ
    hd hd₀ Kb Kx test lhs rhs G hG hb hx hμ L₀ combine hLcomb hF Dsrc hDsrc lam K ρ Cb
    hlam hK hρ hCb S₀ ?_ P P₀ hP M w hsplit T embed hread A hform
  intro n τ hτ g hg
  obtain ⟨Vx, F, MV, Ib, A₀, Z, tb, hIb, hF', hMV, hEn, htb, hZE, hJx, hJb, hJt, hunpert⟩ :=
    hnative n τ hτ g hg
  have hE₀ : 0 ≤ Ib + ε * (‖joinedFluxSlot R a b S (G n g : E)‖ ^ 2 +
      (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2) := by
    have := hε.1
    have := hlam n
    have := (hK n).le
    positivity
  refine ⟨Vx, F, MV, Ib, A₀, tb, hIb, hF', hMV, hEn, htb, ?_⟩
  exact hpairStep hε hH hα hL hδ hd hd₀ (Kb n τ) (Kx n τ) (G n g : E) g tb (S₀ n)
    (U := joinedFluxSlot R a b S (G n g : E)) (Vx := Vx) (F := F) (MV := MV)
    (τ := τ) (lam := lam n) (K := K n) (Ib := Ib) (A₀ := A₀) (Z := Z)
    hE₀ hZE hJx hJb hJt hunpert

end Consumer

end NLW
