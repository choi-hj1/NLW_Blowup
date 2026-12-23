module

public import NLW.Acoustic.GraphJoinPotentialMoments
public import NLW.Acoustic.GraphJoinReservedJets

/-! # The potential used by the finite graph join

The normalized profile error controls the spatially varying remainder.
The periodic leading potential is kept separate from the coefficient
extensions, and both parts use the actual outer cutoff in the terminal step.
-/

public section

noncomputable section

namespace NLW

open Filter Function Metric Set
open scoped ContDiff Topology

local notation "ST" => ℝ × Space

private theorem contDiff_join_direction {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ST → F} (hf : ContDiff ℝ ∞ f) (v : ST) :
    ContDiff ℝ ∞ (fun q ↦ fderiv ℝ f q v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiff_join_slice_partial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : ST ↦ temporalSlicePartial i (fun x ↦ f (q.1, x)) q.2) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  convert contDiff_join_direction hf (0, v) using 1
  funext q
  have hL : HasFDerivAt (fun x : Space ↦ (q.1, x)) L q.2 := by
    simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      using (L.hasFDerivAt.const_add (q.1, 0))
  have he : fderiv ℝ (fun x ↦ f (q.1, x)) q.2 = (fderiv ℝ f q).comp L :=
    ((hf.differentiable (by simp) q).hasFDerivAt.comp q.2 hL).fderiv
  rw [temporalSlicePartial, he]
  rfl

/-- Every monomial coefficient of the time expansion is smooth when the
physical drift, spatial matrix, and multiplication remainder are smooth. -/
theorem JoinTemporalCoefficient.contDiff_coefficient (j : JoinTemporalCoefficient)
    (b : ℝ) {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun q : ST ↦ j.coefficient b B d (curry W) q.1 q.2) := by
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (fun q : ST ↦ B q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  have hβt (i : Fin 3) : ContDiff ℝ ∞ (fun q : ST ↦ (fderiv ℝ B q (1, 0)) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_join_direction hB (1, 0))
  have hdiv : ContDiff ℝ ∞ (fun q : ST ↦ joinDriftDiv B q.1 q.2) := by
    simp only [joinDriftDiv, Finset.sum_apply]
    exact ContDiff.sum fun i _ ↦ contDiff_join_slice_partial (hβ i) i
  have hshift : ContDiff ℝ ∞ (fun q : ST ↦ (1 / 2 : ℝ) * joinDriftDiv B q.1 q.2 + b) :=
    (contDiff_const.mul hdiv).add contDiff_const
  cases j <;> simp only [JoinTemporalCoefficient.coefficient, Function.curry,
    Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, Finset.sum_apply]
  case t1Drift i => exact contDiff_const.mul (hβ i)
  case t1Scalar => exact hdiv.add contDiff_const
  case dt1Drift i => exact contDiff_const.mul (hβt i)
  case dt1Scalar => exact ContDiff.sum fun i _ ↦ contDiff_join_slice_partial (hβt i) i
  case t2TimeDrift i => exact hβt i
  case t2TimeScalar =>
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_join_slice_partial (hβt i) i)
  case t2DriftPartial i k => exact (hβ i).mul (contDiff_join_slice_partial (hβ k) i)
  case t2DriftProduct i k => exact (hβ i).mul (hβ k)
  case t2ShiftPartial i => exact (hβ i).mul (contDiff_join_slice_partial hshift i)
  case t2DriftShift i => exact (hβ i).mul hshift
  case t2ShiftDrift i => exact hshift.mul (hβ i)
  case t2ShiftSquare => exact hshift.mul hshift
  case t2MetricPartial i k => exact contDiff_join_slice_partial (hd k i) i
  case t2Metric i k => exact hd k i
  case t2Potential => exact hW

/-- Smoothness of the first and second time-expansion tables, in the complex
form used by the finite branch construction. -/
theorem contDiff_join_coefficient_tables (b : ℝ)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hW : ContDiff ℝ ∞ W) :
    (∀ i, ContDiff ℝ ∞ (fun q : ST ↦
      ((joinT1JetIndex i).coefficient b B d (curry W) q.1 q.2 : ℂ))) ∧
    (∀ i, ContDiff ℝ ∞ (fun q : ST ↦
      (joinT2JetSlot (fun j ↦ j.coefficient b B d (curry W) q.1 q.2) i : ℂ))) := by
  have hs (j : JoinTemporalCoefficient) :=
    j.contDiff_coefficient b hB hd hW
  refine ⟨fun i ↦ Complex.ofRealCLM.contDiff.comp (hs (joinT1JetIndex i)), ?_⟩
  intro i
  apply Complex.ofRealCLM.contDiff.comp
  rcases i with _ | (_ | ⟨i, k⟩)
  · exact ((hs .t2TimeScalar).add (ContDiff.sum fun i _ ↦ hs (.t2ShiftPartial i))).add
      ((hs .t2ShiftSquare).add (hs .t2Potential))
  · exact ((hs (.t2TimeDrift _)).add
      (ContDiff.sum fun i _ ↦ (hs (.t2DriftPartial i _)).sub (hs (.t2MetricPartial i _)))).add
      ((hs (.t2DriftShift _)).add (hs (.t2ShiftDrift _)))
  · exact (hs (.t2DriftProduct i k)).sub (hs (.t2Metric i k))

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "ρ" => (fun s ↦ H s ^ (-(1 / 2) : ℝ))
local notation "Ω[" a "," r "]" => Set.prod (Ioi a) (ball (0 : Space) r)

variable (graph : RegularGraphTrial h δ t₀)

local notation "P₀" => (fun s ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s)))
local notation "err" => (fun z : ST ↦ (graph.V z - P₀ (Prod.fst z)) / H (Prod.fst z) ^ 2)
local notation "rpos" => (zero_lt_one.trans graph.one_lt_joinCoefficientRadius)
local notation "rlt" => graph.joinCoefficientRadius_lt

private theorem late_of_join {η a₀ s : ℝ} (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hs : s ∈ Ioi a₀) : t₀ < s :=
  (lt_add_of_pos_right t₀ (mul_pos (by norm_num) hη)).trans (ha₀.trans_lt hs)

private theorem join_profile_smooth_bounded (hh : 0 < h) (hδ : 0 < δ)
    (hP : ContDiff ℝ ∞ graph.P) :
    ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ P₀ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖P₀ s‖ ≤ M := by
  have hHs : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hlead : ContDiff ℝ ∞ P₀ := hP.comp (contDiff_const.div (contDiff_const.mul hHs)
    (fun s ↦ (mul_pos hδ (mul_pos hh (Real.exp_pos (-δ * s)))).ne'))
  obtain ⟨M, hM⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  exact ⟨hHs, hlead, M, (norm_nonneg _).trans (hM _ (mem_range_self 0)),
    fun s ↦ hM _ (mem_range_self (1 / (δ * H s)))⟩

/-- The physical remainder has uniform spatial jets through order 100 and
all higher spatial jets at cost one inverse square root of the scale per
derivative, with bounds valid after the actual time extension. -/
theorem joinGeometry_potential_global_jets
    (p : ℕ) {η : ℝ} (hη : 0 < η)
    (hH : ∀ s > t₀, H s ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    {M : ℝ} (hM : 0 ≤ M) (hPb : ∀ s > t₀, ‖P₀ s‖ ≤ M)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err)
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err) :
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 100 W₀ ∧
    GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤ W₀ := by
  intro W₀
  obtain ⟨h₀, h₁, _⟩ := graph_adjoint_extended_potential_bounds rpos rlt p hH hψ₀ hψ
    graph.min_slope_pos (pow_pos graph.gap_pos 2) (fun z hz ↦ (graph.slope_bounds z hz).1)
    (fun z hz ↦ sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
      (graph.spacelike_gap z hz)) hM
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hPb s hs) hV₀ he₀ hV he
  exact ⟨h₀.time_extend (m := 0) hη, h₁.time_extend (m := 0) hη⟩

/-- The actual remainder has reserve-zero coefficient data and zero exterior
value, with uniform low orders obtained from the order-100 estimate. -/
theorem joinGeometry_potential_jet_bounds (p : ℕ) {η a₀ : ℝ}
    (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hH : ∀ s > t₀, H s ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    {M : ℝ} (hM : 0 ≤ M) (hPb : ∀ s > t₀, ‖P₀ s‖ ≤ M)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err)
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err) :
    let K := tsupport (graphSourceCutoff rpos rlt)
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    JoinCoefficientJetBounds K (Ioi a₀) H 0 (curry W₀) 0 := by
  intro K W₀
  obtain ⟨g₀, g⟩ :=
    graph.joinGeometry_potential_global_jets p hη hH hψ₀ hψ hM hPb hV₀ he₀ hV he
  obtain ⟨A, hA, hbA⟩ := g₀.bounds
  obtain ⟨J, hJ, hbJ⟩ := g.bounds
  refine JoinCoefficientJetBounds.of_shifted_bounds (M := ∑ j ∈ Finset.range 21, A j)
    (fun s hs ↦ g.smooth s (ha₀.trans_lt hs))
    (fun s _ x hx ↦ (graph_global_coefficients_eq_exterior rpos rlt p graph.ψ graph.V H P₀
      (z := (s, x)) hx).2.2)
    (Finset.sum_nonneg fun j _ ↦ hA j) (fun s hs n hn x ↦ ?_)
    hJ (fun s hs n x ↦ ?_)
  · have hn' : (n : WithTop ℕ) ≤ 100 :=
      WithTop.coe_le_coe.mpr (show n ≤ (100 : ℕ) by omega)
    have hb := hbA n hn' s (ha₀.trans_lt hs) x
    simp only [one_pow, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun j _ ↦ hA j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · have hb := hbJ n le_top s (ha₀.trans_lt hs) x
    change _ ≤ J n * (H s ^ (-(1 / 2) : ℝ)) ^ n at hb
    rw [← Real.rpow_mul_natCast (hH s (late_of_join hη ha₀ hs)).1.le,
      show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring] at hb
    rw [Nat.add_zero]
    exact hb

/-- The actual extensions agree with the restricted trial on the equation
ball. On that ball the localized potential equals the full physical
multiplication coefficient, including the leading oscillator. -/
theorem joinPlateauTrial_potential_eqOn (p : ℕ) {η a : ℝ}
    (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    let B := graphGlobalDrift t₀ η rpos rlt graph.ψ
    let d := graphGlobalMatrix t₀ η rpos rlt graph.ψ
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
    let χ := fun x : Space ↦ (graph.joinGeometry.ψ x).re
    let g := graph.joinPlateauTrial
    let D := Ω[a, g.r]
    (∀ i, EqOn (fun q ↦ B q i) (graphTrialDrift g.ψ i) D) ∧
    (∀ i j, EqOn (d i j) (graphTrialSpatialMatrix g.ψ i j) D) ∧
    EqOn W₀ (graphTrialPotential p g.ψ g.V H
      (fun s ↦ g.P (1 / (δ * H s)))) D ∧
    EqOn (fun q : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2)
      (fun q ↦ ((graphTrialOscillatorPotential p H P₀ q +
        graphTrialPotential p g.ψ g.V H P₀ q : ℝ) : ℂ)) D := by
  intro B d W₀ V₀ χ g D
  obtain ⟨hB, hd, hW⟩ := graph.joinGeometry_coefficients_eqOn p hη ha
  have hsub : D ⊆ Ω[a, graph.joinCoefficientRadius] :=
    prod_mono_right (ball_subset_ball (graph.joinPlateauTrial_radius.le.trans
      graph.joinGeometry.r₁_lt_R.le))
  refine ⟨fun i ↦ (hB i).mono hsub, fun i j ↦ (hd i j).mono hsub, hW.mono hsub, ?_⟩
  intro q hq
  have hone : graph.joinGeometry.ψ q.2 = 1 :=
    interior_subset (graph.joinGeometry_outer_spec.2.2.1 (ball_subset_closedBall hq.2))
  have hχ : χ q.2 = 1 := by
    change (graph.joinGeometry.ψ q.2).re = 1
    rw [hone, Complex.one_re]
  have hWq := hW (hsub hq)
  change W₀ q = graphTrialPotential p g.ψ g.V H P₀ q at hWq
  change (↑(χ q.2 * (H q.1 ^ (-2 : ℤ) * V₀ q.1 + W₀ q)) : ℂ) =
    (↑(graphTrialOscillatorPotential p H P₀ q + graphTrialPotential p g.ψ g.V H P₀ q) : ℂ)
  rw [hχ, one_mul, hWq]
  apply congrArg Complex.ofReal
  change H q.1 ^ (-2 : ℤ) * V₀ q.1 + graphTrialPotential p g.ψ g.V H P₀ q =
    V₀ q.1 / H q.1 ^ (2 : ℕ) + graphTrialPotential p g.ψ g.V H P₀ q
  have hpow : H q.1 ^ (-2 : ℤ) = (H q.1 ^ (2 : ℕ))⁻¹ := by
    calc
      H q.1 ^ (-2 : ℤ) = (H q.1 ^ (2 : ℤ))⁻¹ := zpow_neg _ _
      _ = (H q.1 ^ (2 : ℕ))⁻¹ := congrArg Inv.inv (zpow_natCast (H q.1) 2)
  rw [hpow, div_eq_mul_inv, mul_comm ((H q.1 ^ (2 : ℕ))⁻¹)]

/-- Off the coefficient support the drift and its time derivative vanish,
the spatial matrix is the identity, and the remainder potential vanishes.
These identities hold through the entire time extension. -/
theorem joinGeometry_coefficients_exterior (p : ℕ) (η : ℝ) {q : ST}
    (hq : q.2 ∉ tsupport (graphSourceCutoff rpos rlt)) :
    let B := graphGlobalDrift t₀ η rpos rlt graph.ψ
    let d := graphGlobalMatrix t₀ η rpos rlt graph.ψ
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    B q = 0 ∧ fderiv ℝ B q (1, 0) = 0 ∧
      (∀ i j, d i j q = if i = j then 1 else 0) ∧ W₀ q = 0 := by
  intro B d W₀
  have he {z : ST} (hz : z.2 ∉ tsupport (graphSourceCutoff rpos rlt)) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) rpos rlt p graph.ψ graph.V H P₀ hz
  have hB : B =ᶠ[𝓝 q] fun _ ↦ 0 := by
    apply mem_of_superset ((isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hq)
    exact fun z hz ↦ (he (z := z) hz).1
  refine ⟨(he hq).1, ?_, (he hq).2⟩
  rw [hB.fderiv_eq, fderiv_const_apply]
  rfl

/-- The cut-off physical coefficient vanishes off the actual outer support.
Before this localization the spatial remainder vanishes off the coefficient
support, leaving the explicitly time-dependent oscillator. -/
theorem joinGeometry_potential_exterior (p : ℕ) (η : ℝ) (q : ST) :
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
    let χ := fun x : Space ↦ (graph.joinGeometry.ψ x).re
    (q.2 ∉ tsupport (graphSourceCutoff rpos rlt) →
      W₀ q = 0 ∧ W₀ q + H q.1 ^ (-2 : ℤ) * V₀ q.1 = H q.1 ^ (-2 : ℤ) * V₀ q.1) ∧
    (q.2 ∉ tsupport χ → joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 = 0) := by
  intro W₀ V₀ χ
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hw : W₀ q = 0 :=
      (graph.joinGeometry_coefficients_exterior p η hx).2.2.2
    exact ⟨hw, by rw [hw, zero_add]⟩
  · rw [joinWavePhysicalCoefficient, image_eq_zero_of_notMem_tsupport hx, zero_mul,
      Complex.ofReal_zero]

/-- The actual potential supplies the finite join's global smoothness,
reserve-zero remainder jets, smooth time-expansion tables, and terminal
coefficient bounds. The terminal constants are uniform on the later tails.
The same coefficient data give the physical exterior constants for every
monomial of the time expansion. -/
theorem joinGeometry_actual_potential (p : ℕ) {η a₀ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hHle : ∀ s > t₀, H s ≤ 1)
    (hP : ContDiff ℝ ∞ graph.P)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err)
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err) :
    let K := tsupport (graphSourceCutoff rpos rlt)
    let B := graphGlobalDrift t₀ η rpos rlt graph.ψ
    let d := graphGlobalMatrix t₀ η rpos rlt graph.ψ
    let W₀ := graphGlobalPotential t₀ η rpos rlt p graph.ψ graph.V H P₀
    let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
    let χ := fun x : Space ↦ (graph.joinGeometry.ψ x).re
    let b := -graphTrialDensityRate p δ
    IsCompact (tsupport χ) ∧ ContDiff ℝ ∞ W₀ ∧
    JoinCoefficientJetBounds K (Ioi a₀) H 0 (curry W₀) 0 ∧
    ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀ s) ∧
    (∀ i, ContDiff ℝ ∞ (fun q : ST ↦
      ((joinT1JetIndex i).coefficient b B d (curry W₀) q.1 q.2 : ℂ))) ∧
    (∀ i, ContDiff ℝ ∞ (fun q : ST ↦
      (joinT2JetSlot (fun j ↦ j.coefficient b B d (curry W₀) q.1 q.2) i : ℂ))) ∧
    (∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K (Ioi a₀) H 0 (j.coefficient b B d (curry W₀))
        (j.exteriorConstant b 0 0 (fun i k _ ↦ if i = k then 1 else 0) 0)) ∧
    ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧ ∀ a ≥ a₀,
      JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
        (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) := by
  intro K B d W₀ V₀ χ b
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hH s hs : H s ∈ Ioc (0 : ℝ) 1 := ⟨hHp s, hHle s hs⟩
  obtain ⟨hHs, hPs, M, hM, hPb⟩ := graph.join_profile_smooth_bounded hh hδ hP
  have hV₀s : ContDiff ℝ ∞ V₀ := contDiff_const.mul (hPs.pow _)
  have hlead : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀ s) := by
    simp only [zpow_neg, ← one_div]
    exact (contDiff_const.div (hHs.pow 2) (fun s ↦ pow_ne_zero _ (hHp s).ne')).mul hV₀s
  have hslope q hq := graph.slope_pos (z := q) hq
  have hrad q hq := (pow_pos graph.gap_pos 2).trans_le
    (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap q hq))
  have hWs : ContDiff ℝ ∞ W₀ :=
    contDiff_graph_global_potential hη rpos rlt p graph.phase_smooth graph.trial_smooth
      hHs.contDiffOn hPs.contDiffOn (fun s _ ↦ (hHp s).ne') hslope hrad
  obtain ⟨hBs, hds⟩ := contDiff_graph_global_metric hη rpos rlt graph.phase_smooth hslope hrad
  obtain ⟨hs₁, hs₂⟩ := contDiff_join_coefficient_tables b hBs hds hWs
  have hWj := graph.joinGeometry_potential_jet_bounds p hη ha₀ hH hψ₀ hψ hM
    (fun s _ ↦ hPb s) hV₀ he₀ hV he
  obtain ⟨hBj, hBtj, hdj⟩ := graph.joinGeometry_reserved_coefficient_jets hη ha₀ hH hψ₀ hψ
  have hj := join_temporal_coefficient_jets (K := K) isClosed_closure
    (fun s hs ↦ hH s (late_of_join hη ha₀ hs)) b hBj hBtj hdj hWj
  have hχs : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp graph.joinGeometry.ψ.smooth'
  have hχsub : tsupport χ ⊆ tsupport (graph.joinGeometry.ψ : Space → ℂ) :=
    tsupport_comp_subset (g := Complex.reCLM) rfl (graph.joinGeometry.ψ : Space → ℂ)
  have hχc : HasCompactSupport χ :=
    graph.joinGeometry.outer_compact.of_isClosed_subset isClosed_closure hχsub
  have hVb (s : ℝ) : ‖V₀ s‖ ≤ (p : ℝ) * M ^ (p - 1) := by
    dsimp only [V₀]
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hPb s) _)
      (Nat.cast_nonneg _)
  obtain ⟨A, hA, Ab⟩ := hWj.bound
  let M₁ := ∑ n ∈ Finset.range 9, A n
  have hWb (s : ℝ) (hs : s ∈ Ioi a₀) :
      ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁ := by
    refine ⟨(hWj.smooth s hs).of_le (by simp), fun n hn x ↦ ?_⟩
    have hb := Ab s hs n x
    have hn' : n ≤ 20 + 0 := by omega
    simp only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_left hn', Nat.cast_zero,
      neg_zero, zero_div, Real.rpow_zero, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ ↦ hA i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  obtain ⟨_, _, _, hb⟩ := exists_joinWavePhysicalPotential_bounds hχs hχc
    hV₀s.continuous.measurable hWs.continuous.measurable
    (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hM _)) (Finset.sum_nonneg fun n _ ↦ hA n)
    (fun s _ ↦ hVb s) hWb
  exact ⟨hχc, hWs, hWj, hlead, hs₁, hs₂, hj, hb⟩

end RegularGraphTrial

end NLW
