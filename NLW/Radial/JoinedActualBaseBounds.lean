module

public import NLW.Radial.JoinedIntegratedWave
public import NLW.Radial.OuterPairingConversion
public import NLW.Radial.JoinedPhysicalBudget

import NLW.Radial.OuterAveragedDivergenceEnergy

/-! # Native base bounds for the joined multiplier

The local temporal multiplier and radial smoothing are taken on the native
physical-area shell. The differentiated kernel is used before any comparison
with an unsmoothed derivative of the field.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

section Shell

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "avg" => joinedShellAverage a b S τ
local notation "avgD" => joinedShellAverageDeriv a b S τ

/-- Section 5.4, (5.40): the differentiated coefficient tested against the actual temporal and mass
multipliers, with a single constant for both costs. -/
theorem abs_inner_joinedShell_defect_local_le (c : OuterCoefficients)
    (he : 0 ≤ c.eps) (hK : 0 < c.K) (hlam : 0 ≤ c.lam)
    (hlen : c.eps * (c.xc - a) / c.K ≤ 4)
    (P' : JoinedPhysicalShellScalarL2 a c.xc S →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc S)
    {D C : ℝ} (hP' : ‖P'‖ ≤ D * c.eps) {j m : ℕ} (hj : j ≤ m)
    (hC : 5 * (m : ℝ) * D ≤ C)
    (U V F : JoinedPhysicalShellScalarL2 a c.xc S) :
    let J := (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a c.xc S τ) P' U
    |⟪J, joinedShellEta a c.xc S c V + (c.eps * c.lam) • F⟫_ℝ| ≤
      C * c.eps * c.lam * ‖U‖ * ‖V‖ + C * c.eps ^ 2 * c.lam * ‖U‖ * ‖F‖ := by
  intro J
  have hD : 0 ≤ D * c.eps := (norm_nonneg _).trans hP'
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have hmD : (m : ℝ) * (D * c.eps) ≤ C * c.eps := by
    have h := mul_le_mul_of_nonneg_right hC he
    linarith only [h, mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hD]
  have hJn : ‖J‖ ≤ (m : ℝ) * (D * c.eps) * ‖U‖ := by
    dsimp only [J]
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)]
    have h := (norm_joinedSmoothedDefect_le (P' := P') (norm_joinedShellAverage_le a c.xc S τ)).trans hP'
    exact (mul_le_mul hj' ((joinedSmoothedDefect _ P').le_of_opNorm_le h U)
      (norm_nonneg _) (Nat.cast_nonneg m)).trans_eq (by ring)
  have hT : ‖joinedShellEta a c.xc S c V + (c.eps * c.lam) • F‖ ≤
      5 * c.lam * ‖V‖ + (c.eps * c.lam) * ‖F‖ := by
    refine (norm_add_le _ _).trans (add_le_add (norm_joinedShellEta_apply_le c he hK hlam hlen V) ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg he hlam)]
  calc
    _ ≤ ((m : ℝ) * (D * c.eps) * ‖U‖) * (5 * c.lam * ‖V‖ + (c.eps * c.lam) * ‖F‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hJn hT (norm_nonneg _) (by positivity))
    _ = ((5 * (m : ℝ) * D) * c.eps) * (c.lam * ‖U‖ * ‖V‖) +
        ((m : ℝ) * (D * c.eps)) * ((c.eps * c.lam) * ‖U‖ * ‖F‖) := by ring
    _ ≤ (C * c.eps) * (c.lam * ‖U‖ * ‖V‖) +
        (C * c.eps) * ((c.eps * c.lam) * ‖U‖ * ‖F‖) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC he) (by positivity))
        (mul_le_mul_of_nonneg_right hmD (by positivity))
    _ = _ := by ring

/-- Section 5.4, (5.40): mass pairing for the native differentiated kernel. Only the
coefficient-localized derivative identity is needed, so the field need not have a zero trace at the
joining end. -/
theorem abs_inner_joinedShell_divergence_mass_le {P : Hx →L[ℝ] Hx}
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) {U F : Hx}
    (hF : P (avgD F) = P (avg U)) {ε lam C : ℝ}
    (he : 0 ≤ ε) (hlam : 0 ≤ lam) (hPn : ‖P‖ ≤ C * ε) :
    |⟪avgD (P (avg U)), (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2 := by
  rw [real_inner_smul_right, joinedShellAverageDeriv_skew, hP, hF, abs_mul, abs_neg,
    abs_of_nonneg (mul_nonneg he hlam)]
  have hn := (avg).le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) U
  rw [one_mul] at hn
  have hp := (P.le_of_opNorm_le hPn (avg U)).trans
    (mul_le_mul_of_nonneg_left hn ((norm_nonneg _).trans hPn))
  calc
    _ ≤ (ε * lam) * (‖avg U‖ * ‖P (avg U)‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg he hlam)
    _ ≤ (ε * lam) * (‖U‖ * (C * ε * ‖U‖)) := by gcongr
    _ = _ := by ring

/-- Section 5.4, (5.40): the signed radial cancellation on the native shell. The derivative of the
zero-supported coefficient is taken in operator norm under translation on the line. -/
theorem abs_inner_joinedShell_radial_sub_le (hτ : τ ≠ 0) (P P' W : Hx →L[ℝ] Hx)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (hdP : let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
      let R := LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
      HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
        ((E.comp (P.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
        (E.comp (P'.comp R)) 0)
    {ε r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r) {j m : ℕ} (hj : j ≤ m)
    (hW : ‖P' - ε • W‖ ≤ ε * r) (U : Hx) :
    |⟪avgD (P (avg U)) + (j : ℝ) • joinedSmoothedDefect avg P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * r) * ‖U‖ ^ 2 := by
  have hs := joinedSmoothedDivergence_skew (j₀ := (j : ℝ)) (joinedShellAverage_symm a b S τ)
    hP hP' (joinedShellAverageDeriv_skew a b S τ)
    (joinedShellAverage_leibniz_of_hasDerivAt a b S τ hτ P P' hdP) U U
  change ⟪joinedSmoothedDivergence (j : ℝ) avg avgD P P' U, U⟫_ℝ =
    -⟪U, joinedSmoothedDivergence (j : ℝ) avg avgD P P' U⟫_ℝ +
      ⟪(1 + 2 * (j : ℝ)) • joinedSmoothedDefect avg P' U, U⟫_ℝ at hs
  rw [real_inner_smul_left] at hs
  have hc := real_inner_comm U (joinedSmoothedDivergence (j : ℝ) avg avgD P P' U)
  have hid : ⟪joinedSmoothedDivergence (j : ℝ) avg avgD P P' U, U⟫_ℝ =
      ((j : ℝ) + 1 / 2) * ⟪joinedSmoothedDefect avg P' U, U⟫_ℝ := by linarith only [hs, hc]
  change |⟪joinedSmoothedDivergence (j : ℝ) avg avgD P P' U, U⟫_ℝ - _| ≤ _
  rw [hid]
  have readback (Z : Hx →L[ℝ] Hx) : ⟪joinedPairingMultiplier avg Z U, U⟫_ℝ =
      ⟪Z (avg U), avg U⟫_ℝ := joinedShellAverage_symm a b S τ _ _
  change |((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg P' U, U⟫_ℝ - _| ≤ _
  rw [readback, readback]
  have hh : ((j : ℝ) + 1 / 2) * ⟪P' (avg U), avg U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪W (avg U), avg U⟫_ℝ =
      ((j : ℝ) + 1 / 2) * ⟪(P' - ε • W) (avg U), avg U⟫_ℝ := by
    change _ = ((j : ℝ) + 1 / 2) * ⟪P' (avg U) - ε • W (avg U), avg U⟫_ℝ
    rw [inner_sub_left, real_inner_smul_left]
    ring
  rw [hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1 / 2)]
  have hn := (avg).le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) U
  rw [one_mul] at hn
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  calc
    _ ≤ ((j : ℝ) + 1 / 2) * ((ε * r * ‖U‖) * ‖U‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hn (norm_nonneg _) (by positivity))
      exact ((P' - ε • W).le_of_opNorm_le hW _).trans
        (mul_le_mul_of_nonneg_left hn (mul_nonneg he hr))
    _ ≤ ((m : ℝ) + 1 / 2) * ((ε * r * ‖U‖) * ‖U‖) := by gcongr
    _ = _ := by ring

/-- Section 5.4, (5.40): temporal pairing for the actual affine multiplier. The phase Green identity
is needed only on the averaged radial field and its coefficient product. The remaining radial
commutator is bounded on the compressed shell, including at a nonzero width arbitrarily close to
zero. -/
theorem abs_inner_joinedShell_divergence_eta_le (c : OuterCoefficients)
    (he : 0 ≤ c.eps) (hK : 0 < c.K) (hlam : 0 ≤ c.lam)
    (hlen : c.eps * (c.xc - a) / c.K ≤ 4)
    (P : JoinedPhysicalShellScalarL2 a c.xc S →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc S)
    {D C : ℝ} (hPn : ‖P‖ ≤ D * c.eps) (hC₁ : D * 5 / 2 ≤ C)
    (hC₂ : D * (∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|) ≤ C)
    (U V YU YPU : JoinedPhysicalShellScalarL2 a c.xc S) :
    let Pi := joinedShellAverage a c.xc S τ
    let Kd := joinedShellAverageDeriv a c.xc S τ
    let M := joinedShellEta a c.xc S c
    (∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) →
    P.comp M = M.comp P →
    P (Kd V) = P YU →
    ⟪YPU, M (Pi U)⟫_ℝ = -⟪P (Pi U), M YU⟫_ℝ →
    ‖YPU - P YU‖ ≤ D * c.eps * ‖Pi U‖ →
    |⟪Kd (P (Pi U)), M V⟫_ℝ| ≤ C * c.eps * c.lam * ‖U‖ ^ 2 +
      C * c.eps * (c.eps * c.lam / c.K) * ‖U‖ * ‖V‖ := by
  intro Pi Kd M hP hPM hV hGreen hYP
  let L := c.eps * c.lam / c.K
  let I := ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|
  let Z := (Kd.comp M - M.comp Kd) V
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hZ : ‖Z‖ ≤ (L * I) * ‖V‖ := by
    have h := norm_joinedShellAverageDeriv_joinedShellEta_comm_le (a := a) (b := c.xc) (S := S) τ c
    change ‖Kd.comp M - M.comp Kd‖ ≤ |L| * I at h
    rw [abs_of_nonneg hL] at h
    exact (Kd.comp M - M.comp Kd).le_of_opNorm_le h V
  have hn := Pi.le_of_opNorm_le (norm_joinedShellAverage_le a c.xc S τ) U
  rw [one_mul] at hn
  have hd := (norm_nonneg _).trans hPn
  have hp := (P.le_of_opNorm_le hPn (Pi U)).trans (mul_le_mul_of_nonneg_left hn hd)
  have hcomm (w : JoinedPhysicalShellScalarL2 a c.xc S) : P (M w) = M (P w) :=
    congrArg (fun T : JoinedPhysicalShellScalarL2 a c.xc S →L[ℝ] _ => T w) hPM
  have hmain : 2 * ⟪P (Pi U), M YU⟫_ℝ = -⟪YPU - P YU, M (Pi U)⟫_ℝ := by
    have hsym : ⟪P YU, M (Pi U)⟫_ℝ = ⟪P (Pi U), M YU⟫_ℝ := by
      rw [hP, hcomm, ← real_inner_comm YU]
      change ⟪M (P (Pi U)), YU⟫_ℝ = _
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [joinedShellEta_ae c (P (Pi U)), joinedShellEta_ae c YU] with x hx hy
      rw [show M (P (Pi U)) x = _ from hx, show M YU x = _ from hy,
        real_inner_smul_left, real_inner_smul_right]
    rw [inner_sub_left, hGreen, hsym]
    ring
  have hmain' : |⟪P (Pi U), M YU⟫_ℝ| ≤ C * c.eps * c.lam * ‖U‖ ^ 2 := by
    have h := congrArg abs hmain
    change |2 * ⟪P (Pi U), M YU⟫_ℝ| = _ at h
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg] at h
    have hM := (norm_joinedShellEta_apply_le c he hK hlam hlen (Pi U)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
    have hh := (abs_real_inner_le_norm (YPU - P YU) (M (Pi U))).trans
      (mul_le_mul (hYP.trans (mul_le_mul_of_nonneg_left hn hd)) hM (norm_nonneg _) (by positivity))
    rw [← h] at hh
    calc
      _ ≤ (D * 5 / 2) * c.eps * c.lam * ‖U‖ ^ 2 := by
        linarith only [hh, show (D * c.eps * ‖U‖) * (5 * c.lam * ‖U‖) =
          2 * ((D * 5 / 2) * c.eps * c.lam * ‖U‖ ^ 2) by ring]
      _ ≤ _ := by gcongr
  have hsplit : Kd (M V) = M (Kd V) + Z := by
    change _ = M (Kd V) + (Kd (M V) - M (Kd V))
    abel
  have hpull : ⟪P (Pi U), M (Kd V)⟫_ℝ = ⟪P (Pi U), M YU⟫_ℝ := by
    calc
      _ = ⟪Pi U, M (P (Kd V))⟫_ℝ := by rw [hP, hcomm]
      _ = _ := by rw [hV, ← hcomm, ← hP]
  rw [joinedShellAverageDeriv_skew, abs_neg, hsplit, inner_add_right, hpull]
  refine (abs_add_le _ _).trans (add_le_add hmain' ?_)
  calc
    _ ≤ (D * c.eps * ‖U‖) * ((L * I) * ‖V‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hp hZ (norm_nonneg _) (by positivity))
    _ = (D * I) * (c.eps * L * ‖U‖ * ‖V‖) := by ring
    _ ≤ C * (c.eps * L * ‖U‖ * ‖V‖) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
    _ = _ := by dsimp only [L]; ring

end Shell

/-- The actual annulus length gives the temporal multiplier bound with the same factor `5` as in
step 5 of the proof of Proposition 5.7. -/
theorem norm_joinedShellEta_radialOuterCoefficients_le {ε ℓ α S : ℝ} (v : ℝ → ℝ)
    (he : 0 < ε) (hK : 1 ≤ radialCut ε) :
    let c := radialOuterCoefficients ε ℓ α v
    let a := -3 * radialCut ε / ε
    ∀ V : JoinedPhysicalShellScalarL2 a c.xc S,
      ‖joinedShellEta a c.xc S c V‖ ≤ 5 * c.lam * ‖V‖ := by
  intro c a V
  have hK₀ := zero_lt_one.trans_le hK
  have hl : c.eps * (c.xc - a) / c.K ≤ 4 := by
    change ε * ((radialCut ε - 1) / ε - (-3 * radialCut ε / ε)) / radialCut ε ≤ 4
    rw [← sub_div, mul_comm ε, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ hK₀).2
    linarith
  exact norm_joinedShellEta_apply_le c he.le hK₀ (Real.rpow_nonneg he.le _) hl V

/-- Section 5.4, (5.40): the cone count can be chosen before the slow constants, with simultaneous
absolute error absorption in the actual coefficient scales. `Z` is the physical first-order norm. -/
theorem eventually_joinedActual_base_budgets (m : ℕ) (Cwave : ℝ) :
    ∃ Nmin : ℕ, 1 ≤ Nmin ∧ ∀ N ≥ Nmin, ∀ (C D p q : ℝ) (rRadial rWave : ℝ → ℝ),
      p < q → Tendsto rRadial (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto rWave (𝓝[>] (0 : ℝ)) (𝓝 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (ℓ α : ℝ) (v : ℝ → ℝ),
        let c := radialOuterCoefficients ε ℓ α v
        0 < c.eps ∧ c.eps ≤ 1 ∧ 1 ≤ c.K ∧
        outerZeroOrderBudget c.eps c.lam c.K C Cwave (rRadial ε) (rWave ε) m N ≤ 1 / 16 ∧
        ∀ {err Z E : ℝ}, 0 ≤ E → 0 ≤ D →
          |err| ≤ D * ε ^ q * Z ^ 2 → Z ^ 2 ≤ ε ^ (-p) * E → |err| ≤ E / 32 := by
  obtain ⟨Nmin, hmin, h⟩ := eventually_joined_base_budgets m Cwave
  refine ⟨Nmin, hmin, fun N hN C D p q rRadial rWave hpq hr hw => ?_⟩
  filter_upwards [h N hN C D p q rRadial rWave hpq hr hw] with ε hε
  intro ℓ α v c
  obtain ⟨he, he₁, hK, hbudget, herr⟩ := hε
  refine ⟨he, he₁, hK, hbudget, fun {err Z E} hE hD heZ hZE => ?_⟩
  have hh := herr (err := |err|) hE hD (by rwa [abs_abs]) hZE
  linarith only [hh]

/-- Section 5.4, (5.40): convert the physical ball test estimate to the normalization of the
combined energy. The ball source is read back with its radial Jacobian in `ω`; the shell
contribution may be any nonnegative energy. -/
theorem abs_integral_joinedActual_ball_source_le {Y E : Type*} [MeasurableSpace Y]
    {μ : Measure (ℝ × Y)} {ε α c₀ Cρ C Ib Ix : ℝ} {ξ A₀ : ℝ → ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hc₀ : 0 < c₀) (hCρ : 0 ≤ Cρ) (hC : 0 ≤ C)
    (hIx : 0 ≤ Ix) {f : Y → BallFields E} {p : Y → BallWeights E}
    {ω d A v ξ₀ u fξ Df G source : ℝ × Y → ℝ}
    (hω : AEMeasurable ω μ) (hd : AEMeasurable d μ) (hA : AEMeasurable A μ)
    (hsource : AEMeasurable source μ)
    (hm : AEMeasurable (fun z => ballMultiplier (f z.2) (p z.2) z.1 0) μ) :
    let c := localizedBallCoefficients α ξ A₀
    let L := (2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)
    let J := Cρ * ε ^ (1 / 64 : ℝ)
    let P := 32 * (C / ε ^ 8) ^ 3
    let Cb := (32 * Cρ * Real.sqrt 3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3) * ε ^ (-817 / 32 : ℝ)
    (∀ᵐ z ∂μ, 0 < ω z ∧ 0 ≤ A z ∧ A z ≤ 1 ∧ 0 ≤ (p z.2).w z.1 ∧
      |(p z.2).a z.1| ≤ L * (p z.2).w z.1 ∧ |c.s - c.s ^ 2 * v z| ≤ 3 ∧
      ((p z.2).a z.1 ≠ 0 → |Real.coth (ξ₀ z) - c.B| ≤ 5) ∧
      d z ^ 2 * A z * (p z.2).w z.1 ≤ J * ω z) →
    (∀ᵐ z ∂μ,
      (f z.2).U z.1 0 = d z * (A z * fξ z + (c.s - c.s ^ 2 * v z) * Df z +
        (Real.coth (ξ₀ z) - c.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z) →
    (∀ᵐ z ∂μ, c.operator (f z.2) z.1 0 = d z * A z * source z) →
    Integrable (fun z => ω z * source z ^ 2) μ →
    let energy := fun z => ω z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    Integrable energy μ → (∫ z, energy z ∂μ) ≤ P ^ 2 * Ib →
    |∫ z, c.multiplierPairing (f z.2) (p z.2) z.1 0 ∂μ| ≤
      Cb * Real.sqrt (∫ z, ω z * source z ^ 2 ∂μ) *
        ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib + Ix)) := by
  intro c L J P Cb hbudget hfields hop hs energy henergy hphys
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨_, _, _, hb⟩ := ballMultiplier_norm_and_pairing_le (G := G) c
    hL (by norm_num) (by norm_num) hJ hP hω hd hA hsource hm hbudget hfields hop hs henergy hphys
  let B := J * Real.sqrt (3 * (L * (1 + 3 + 5) + 1) ^ 2) * P
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef : Real.sqrt ε * B ≤ Cb := joined_ball_source_coefficient_le he he₁ hc₀ hCρ hC
  let Sb := Real.sqrt (∫ z, ω z * source z ^ 2 ∂μ)
  have hεs := Real.sqrt_pos.2 he
  calc
    _ ≤ B * Sb * Real.sqrt Ib := hb
    _ ≤ B * Sb * Real.sqrt (Ib + Ix) := by gcongr; exact le_add_of_nonneg_right hIx
    _ = (Real.sqrt ε * B) * Sb * ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib + Ix)) := by
      field_simp [hεs.ne']
    _ ≤ _ := by gcongr

section Readback

variable {a b S : ℝ}
local notation "Tr" => OuterTorus × UnitSphere
local notation "μ" => joinedAngularArea S • outerTransverseMeasure
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40): the native local test, in the conjugated density, reads back to the
physical pairing. Only the operator load and the three scalar slots need representatives; no
derivative is taken after conjugation. -/
theorem inner_joinedShell_local_test_eq_integral (c : OuterCoefficients) (hab : a ≤ b)
    {X U V F : Hx} {x u v f : ℝ → Tr → ℝ} (ρ : UnitSphere → ℝ)
    (hρ : ∀ y, 0 ≤ ρ y)
    (hX : ∀ᵐ r ∂shellIntervalMeasure a b, X r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * x r z)
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b, U r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * u r z)
    (hV : ∀ᵐ r ∂shellIntervalMeasure a b, V r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * v r z)
    (hF : ∀ᵐ r ∂shellIntervalMeasure a b, F r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * f r z) :
    ⟪X, U + (joinedShellEta a b S c V + (c.eps * c.lam) • F)⟫_ℝ =
      ∫ r in a..b, ∫ z : Tr, ρ z.2 * (u r z + c.eta r * v r z + c.eps * c.lam * f r z) * x r z ∂μ := by
  let M := joinedShellEta a b S c V
  let N := (c.eps * c.lam) • F
  change ⟪X, U + (M + N)⟫_ℝ = _
  rw [L2.inner_def, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hX, hU, hV, hF, joinedShellEta_ae c V,
    Lp.coeFn_smul (c.eps * c.lam) F, Lp.coeFn_add M N, Lp.coeFn_add U (M + N)]
    with r hxr hur hvr hfr hmr hnr har htr
  rw [htr, Pi.add_apply, har, Pi.add_apply, show M r = _ from hmr,
    show N r = _ from hnr, Pi.smul_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hxr, hur, hvr, hfr, Lp.coeFn_smul (c.eta r) (V r),
    Lp.coeFn_smul (c.eps * c.lam) (F r),
    Lp.coeFn_add (c.eta r • V r) ((c.eps * c.lam) • F r),
    Lp.coeFn_add (U r) (c.eta r • V r + (c.eps * c.lam) • F r)] with z hx hu hv hf hm hn ha ht
  rw [ht, Pi.add_apply, ha, Pi.add_apply, hm, hn, Pi.smul_apply, Pi.smul_apply, hx, hu, hv, hf]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  linear_combination
    ((u r z + c.eta r * v r z + c.eps * c.lam * f r z) * x r z) * Real.sq_sqrt (hρ z.2)

/-- Section 5.4, (5.40): squared native shell norms retain the physical area and the complete
angular density, also for the rotation-gradient slot. -/
theorem norm_sq_joinedShell_weighted_readback {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hab : a ≤ b) {U : Lp (Lp H 2 μ) 2 (shellIntervalMeasure a b)}
    {u : ℝ → Tr → H} (ρ : UnitSphere → ℝ) (hρ : ∀ y, 0 ≤ ρ y)
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b, U r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) • u r z) :
    ‖U‖ ^ 2 = ∫ r in a..b, ∫ z : Tr, ρ z.2 * ‖u r z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hU] with r hr
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr] with z hz
  rw [hz, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hρ z.2)]

/-- Section 5.4, (5.40): the left Dirichlet primitive bound for the actual weighted shell variables,
without requiring a zero joining trace. -/
theorem norm_joinedActual_shell_value_le {ε ℓ α : ℝ} (v₀ : ℝ → ℝ)
    (he : 0 < ε) (hK : 1 ≤ radialCut ε) (N : ℕ) (ystar : UnitSphere)
    {f u : ℝ × Tr → ℝ} (hf : Continuous f) (hu : Continuous u) :
    let c := radialOuterCoefficients ε ℓ α v₀
    let a := -3 * radialCut ε / ε
    let ρ := radialOuterRho ε ℓ α N ystar
    ∀ (F U : JoinedPhysicalShellScalarL2 a c.xc S),
      (∀ z, f (a, z) = 0) →
      (∀ z x, x ∈ Ioo a c.xc → HasDerivAt (fun t => f (t, z)) (u (x, z)) x) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, F r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * f (r, z)) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, U r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * u (r, z)) →
      ‖F‖ ≤ (4 * c.K / c.eps) * ‖U‖ := by
  intro c a ρ F U hzero hder hF hU
  have hlen : c.xc - a ≤ 4 * c.K / c.eps := by
    change (radialCut ε - 1) / ε - (-3 * radialCut ε / ε) ≤ 4 * radialCut ε / ε
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hab : a ≤ c.xc := by
    change -3 * radialCut ε / ε ≤ (radialCut ε - 1) / ε
    exact div_le_div_of_nonneg_right (by linarith only [hK]) he.le
  have hρ : Continuous ρ := (contDiff_radialOuterRho ε ℓ α N ystar).continuous
  have hρ₀ (y : UnitSphere) : 0 ≤ ρ y := (radialOuterRho_pos ε ℓ α N ystar y).le
  have hread (g : ℝ × Tr → ℝ) (hg : Continuous g) (W : JoinedPhysicalShellScalarL2 a c.xc S)
      (hW : ∀ᵐ r ∂shellIntervalMeasure a c.xc, W r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * g (r, z)) :
      ‖W‖ = outerWeightedL2Norm a c.xc μ ρ g := by
    let G := fun q : ℝ × Tr => ρ q.2.2 * g q ^ 2
    have hG : Continuous G :=
      (hρ.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).mul (hg.pow 2)
    let instCompactSpaceJoinedActualBaseBounds : CompactSpace UnitSphere :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
    have hi : Integrable G ((volume.restrict (Ioc a c.xc)).prod μ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hs := norm_sq_joinedShell_weighted_readback hab (fun y : UnitSphere => ρ y) hρ₀
      (u := fun r z => g (r, z)) (U := W) (by simpa only [smul_eq_mul] using hW)
    simp only [Real.norm_eq_abs, sq_abs, intervalIntegral.integral_of_le hab] at hs
    change ‖W‖ ^ 2 = ∫ r in Ioc a c.xc, ∫ z, G (r, z) ∂μ at hs
    rw [outerWeightedL2Norm]
    simp only [intervalIntegral.integral_of_le hab]
    change ‖W‖ = Real.sqrt (∫ z, (∫ r in Ioc a c.xc, G (r, z)) ∂μ)
    rw [← integral_prod_symm G hi, integral_prod G hi, ← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [hread f hf F hF, hread u hu U hU]
  exact outerWeightedL2Norm_le_of_left_dirichlet (joinedAngularArea S) hab hlen hρ hρ₀ hf hu hzero hder

end Readback

section Additional

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "avg" => joinedShellAverage a b S τ
local notation "avgD" => joinedShellAverageDeriv a b S τ

/-- Section 5.4, (5.40): the additional test costs only the commutator of the radial operator with
the compressed correction and the symmetric part of the radial operator. The boundary Green identity
for `R` is used only on the radial field and the interior correction. For the sandwiched term the
symmetric part is computed by the differentiated-kernel identity. -/
theorem abs_inner_joinedShell_additional_radial_le
    (P P' S₀ : Hx →L[ℝ] Hx) (U R RZ : Hx)
    {ε C d b₀ k : ℝ} {j : ℕ} (he : 0 ≤ ε)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (hS₀ : ∀ x y, ⟪S₀ x, y⟫_ℝ = ⟪x, S₀ y⟫_ℝ)
    (hleib : (avgD).comp (P.comp (avg)) = (avg).comp (P'.comp (avg)) + (avg).comp (P.comp (avgD)))
    (hP'n : ‖P'‖ ≤ ε * d)
    (hC : (k + (b₀ + (1 + 2 * (j : ℝ)) * d) * ‖S₀‖) / 2 ≤ C) :
    let Z := joinedPairingMultiplier avg S₀
    let D := joinedSmoothedDivergence (j : ℝ) avg avgD P P'
    ∀ (Pb' : Hx),
      ⟪R, Z U⟫_ℝ = -⟪U, RZ⟫_ℝ + ⟪Pb', Z U⟫_ℝ →
      ‖Pb'‖ ≤ ε * b₀ * ‖U‖ →
      ‖Z (R + D U) - (RZ + D (Z U))‖ ≤ ε * k * ‖U‖ →
      |⟪R + (avgD (P (avg U)) + (j : ℝ) • joinedSmoothedDefect avg P' U), ε • Z U⟫_ℝ| ≤
        C * ε ^ 2 * ‖U‖ ^ 2 := by
  intro Z D Pb' hR hPb hc
  let n : ℝ := 1 + 2 * (j : ℝ)
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hZn : ‖Z U‖ ≤ ‖S₀‖ * ‖U‖ := by
    have ha (x : Hx) : ‖avg x‖ ≤ ‖x‖ := by
      simpa only [one_mul] using (avg).le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) x
    exact (ha _).trans ((S₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)))
  have hDs := joinedSmoothedDivergence_skew (j₀ := (j : ℝ)) (joinedShellAverage_symm a b S τ)
    hP hP' (joinedShellAverageDeriv_skew a b S τ) hleib U (Z U)
  change ⟪D U, Z U⟫_ℝ = -⟪U, D (Z U)⟫_ℝ +
    ⟪n • joinedSmoothedDefect avg P' U, Z U⟫_ℝ at hDs
  let f := R + D U
  let g := Z f - (RZ + D (Z U))
  let q := Pb' + n • joinedSmoothedDefect avg P' U
  have hidentity : 2 * ⟪f, Z U⟫_ℝ = ⟪U, g⟫_ℝ + ⟪q, Z U⟫_ℝ := by
    have hz := joinedPairingMultiplier_symm (joinedShellAverage_symm a b S τ) hS₀ U f
    change ⟪Z U, f⟫_ℝ = ⟪U, Z f⟫_ℝ at hz
    rw [real_inner_comm f (Z U)] at hz
    dsimp only [g, q]
    rw [inner_sub_right, ← hz, inner_add_right, inner_add_left Pb']
    have hf : ⟪f, Z U⟫_ℝ = ⟪R, Z U⟫_ℝ + ⟪D U, Z U⟫_ℝ := inner_add_left ..
    linarith only [hf, hR, hDs]
  have hq : ‖q‖ ≤ ε * (b₀ + n * d) * ‖U‖ := by
    have hd := (norm_joinedSmoothedDefect_le (P' := P') (norm_joinedShellAverage_le a b S τ)).trans hP'n
    have hdU := (joinedSmoothedDefect avg P').le_of_opNorm_le hd U
    calc
      _ ≤ ‖Pb'‖ + ‖n • joinedSmoothedDefect avg P' U‖ := norm_add_le _ _
      _ ≤ ε * b₀ * ‖U‖ + n * (ε * d * ‖U‖) := by
        rw [norm_smul, Real.norm_of_nonneg hn]
        exact add_le_add hPb (mul_le_mul_of_nonneg_left hdU hn)
      _ = _ := by ring
  have hp := (abs_real_inner_le_norm q (Z U)).trans
    (mul_le_mul hq hZn (norm_nonneg _) ((norm_nonneg _).trans hq))
  have hg := (abs_real_inner_le_norm U g).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have ht := congrArg abs hidentity
  change |2 * ⟪f, Z U⟫_ℝ| = _ at ht
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  have ht' := ht.le.trans ((abs_add_le _ _).trans (add_le_add hg hp))
  have hmain : |⟪f, Z U⟫_ℝ| ≤ ε * C * ‖U‖ ^ 2 := by
    calc
      _ ≤ ε * ((k + (b₀ + n * d) * ‖S₀‖) / 2) * ‖U‖ ^ 2 := by
        linarith only [ht', show ‖U‖ * (ε * k * ‖U‖) +
          (ε * (b₀ + n * d) * ‖U‖) * (‖S₀‖ * ‖U‖) =
          2 * (ε * ((k + (b₀ + n * d) * ‖S₀‖) / 2) * ‖U‖ ^ 2) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC he) (sq_nonneg _)
  change |⟪f, ε • Z U⟫_ℝ| ≤ _
  rw [real_inner_smul_right, abs_mul, abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left hmain he).trans_eq (by ring)

/-- Section 5.4, (5.40): the actual damping coefficient requires no loss in the constant multiplying
the norm of the wave correction. -/
theorem abs_radialOuterCoefficients_B_mul_norm_le
    (ε ℓ : ℝ) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4) (v : ℝ → ℝ)
    (S₀ : Hx →L[ℝ] Hx) : |(radialOuterCoefficients ε ℓ α v).B| * ‖S₀‖ ≤ ‖S₀‖ := by
  have hb : 0 ≤ radialConjugationB α :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hα₁])
  change |radialConjugationB α| * ‖S₀‖ ≤ _
  rw [abs_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialConjugationB_le_one hα hα₁)

/-- Width zero in the differentiated-kernel operator is algebraically zero.
The unsmoothed divergence must instead use the strong radial derivative. -/
theorem joinedShellAverageDeriv_zero_width (a b S : ℝ) (u : JoinedPhysicalShellScalarL2 a b S) :
    joinedShellAverageDeriv a b S 0 u = 0 := by
  unfold joinedShellAverageDeriv
  change LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
    (∫ v : ℝ, (- (0 : ℝ)⁻¹ * deriv joinedShellKernel v) •
      shellLineTranslate (0 * v) (shellZeroExtend (Ioc a b) measurableSet_Ioc u)) = 0
  simp only [inv_zero, neg_zero, zero_mul, zero_smul, integral_zero, map_zero]

end Additional

end NLW
