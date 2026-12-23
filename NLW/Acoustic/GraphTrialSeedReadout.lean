module

public import NLW.Radial.JoinedConcreteJets
public import NLW.Acoustic.SeedTorusSquareBounds
public import NLW.Acoustic.GraphTrialSeedFixedPoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Readout of compatible seed jets

The product of the joined `L²` slots is not itself a space of Sobolev jets.
Here a bounded smooth-jet readout extends to the closure of the compatible
jets. Equalities of concrete residual slots give pointwise equalities on
charts with full support. The chirp coefficient in the fixed-point equation
uses the acoustic damping parameter itself, not `(1 + 2 * α) * δ`.
-/

public section

open Filter Function Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

section Completion

variable {V W Y : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **The exact phase inside the cone** (Section 6.1): a bounded readout on the smooth jet image
extends to its graph-norm completion inside the slot space. The target may include jets of the
readout. -/
theorem exists_seedJet_readout_of_bound (jet : V →ₗ[ℝ] W) (val : V →ₗ[ℝ] Y)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, ‖val v‖ ≤ C * ‖jet v‖) :
    ∃ read : joinedHigherSource jet →L[ℝ] Y,
      ‖read‖ ≤ C ∧ ∀ v, read (joinedHigherSourceOf jet v) = val v := by
  let e := joinedHigherSourceOf jet
  have hd : DenseRange e := denseRange_joinedHigherSourceOf jet
  have hb' : ∀ v, ‖val v‖ ≤ C * ‖e v‖ := hb
  exact ⟨val.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd hC hb',
    fun v ↦ LinearMap.extendOfNorm_eq hd ⟨C, hb'⟩ v⟩

end Completion

section DerivativeCompletion

variable {V W E Y : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Extend a compact chart representative by zero; differentiation below is
only asserted on the interior. -/
@[expose] noncomputable def seedChartExtend {K : Set E} (f : C(K, Y)) (x : E) : Y :=
  open Classical in
  if h : x ∈ K then f ⟨x, h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [CompleteSpace Y] in
@[simp] theorem seedChartExtend_apply {K : Set E} (f : C(K, Y)) (x : K) :
    seedChartExtend f x = f x := by
  simp only [seedChartExtend, dite_eq_left x.property, Subtype.coe_eta]

/-- **The exact phase inside the cone** (Section 6.1): completing compatible chart values and their
derivatives preserves the Fréchet derivative identity on the interior, with the same norm bounds on
the two readout maps. This can also be applied to fields valued in spaces of continuous multilinear
maps. -/
theorem exists_seedChart_fderiv_readout_of_bounds (jet : V →ₗ[ℝ] W)
    {K : Set E} [CompactSpace K] (val : V →ₗ[ℝ] C(K, Y)) (der : V →ₗ[ℝ] C(K, E →L[ℝ] Y))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hval : ∀ v, ‖val v‖ ≤ C * ‖jet v‖) (hder : ∀ v, ‖der v‖ ≤ D * ‖jet v‖)
    (hdiff : ∀ v x, x ∈ interior K →
      HasFDerivAt (seedChartExtend (val v)) (seedChartExtend (der v) x) x) :
    ∃ (read : joinedHigherSource jet →L[ℝ] C(K, Y))
      (readD : joinedHigherSource jet →L[ℝ] C(K, E →L[ℝ] Y)),
      ‖read‖ ≤ C ∧ (∀ u, ‖readD u‖ ≤ D * ‖u‖) ∧
      (∀ v, read (joinedHigherSourceOf jet v) = val v ∧ readD (joinedHigherSourceOf jet v) = der v) ∧
      ∀ u x, x ∈ interior K →
        HasFDerivAt (seedChartExtend (read u)) (seedChartExtend (readD u) x) x := by
  obtain ⟨r, hr, hrval⟩ := exists_seedJet_readout_of_bound jet val hC hval
  obtain ⟨d, hd, hdval⟩ := exists_seedJet_readout_of_bound (Y := C(K, E →L[ℝ] Y)) jet der hD hder
  refine ⟨r, d, hr, fun u ↦ d.le_of_opNorm_le hd u, fun v ↦ ⟨hrval v, hdval v⟩, ?_⟩
  intro u x hx
  let e := joinedHigherSourceOf jet
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_joinedHigherSourceOf jet u)
  have hs' : ∀ j : ℕ, ∃ v, e v = s j := hs
  choose v hv using hs'
  have hl : Tendsto (fun j ↦ e (v j)) atTop (𝓝 u) := by
    simpa only [hv] using hlim
  have hrv : ∀ w, r (e w) = val w := hrval
  have hdv : ∀ w, d (e w) = der w := hdval
  have hu : TendstoUniformlyOn (fun j ↦ seedChartExtend (val (v j)))
      (seedChartExtend (r u)) atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def, seedChartExtend_apply, hrv] using
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp (r.continuous.continuousAt.tendsto.comp hl))
  have huD : TendstoUniformlyOn (fun j ↦ seedChartExtend (der (v j)))
      (seedChartExtend (d u)) atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def, seedChartExtend_apply, hdv] using
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp (d.continuous.continuousAt.tendsto.comp hl))
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (huD.mono interior_subset)
    (fun j y hy ↦ hdiff (v j) y hy) (fun y hy ↦ hu.tendsto_at (interior_subset hy)) hx

end DerivativeCompletion

section CompactChart

variable {S V X : Type*} [Fintype S] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Equal concrete `L²` slots have identical continuous representatives on
charts with full support, including at the boundary of the chart. -/
theorem eq_of_seedChart_toLp_eq [μ.IsOpenPosMeasure] {f g : C(X, ℝ)}
    (h : ContinuousMap.toLp (E := ℝ) 2 μ ℝ f = ContinuousMap.toLp (E := ℝ) 2 μ ℝ g) :
    f = g := by
  apply ContinuousMap.ext
  exact congrFun (Measure.eq_of_ae_eq
    ((ContinuousMap.coeFn_toLp μ f).symm.trans
      (h ▸ ContinuousMap.coeFn_toLp μ g)) f.continuous g.continuous)

/-- The completed chart readout still represents the selected zeroth slot,
not just a limit defined independently of the slot coordinates. -/
theorem exists_seedChart_readout_of_bound (rep : S → V →ₗ[ℝ] C(X, ℝ)) (j : S)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, ‖rep j v‖ ≤ C * ‖joinedConcreteJet μ rep v‖) :
    ∃ read : joinedHigherSource (joinedConcreteJet μ rep) →L[ℝ] C(X, ℝ),
      ‖read‖ ≤ C ∧ ∀ u, ContinuousMap.toLp (E := ℝ) 2 μ ℝ (read u) = u.val j := by
  obtain ⟨read, hn, hr⟩ := exists_seedJet_readout_of_bound (joinedConcreteJet μ rep) (rep j) hC hb
  refine ⟨read, hn, ?_⟩
  have hd := denseRange_joinedHigherSourceOf (joinedConcreteJet μ rep)
  have hl : Continuous (fun u ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (read u)) :=
    (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp read.continuous
  have hp : Continuous (fun u : joinedHigherSource (joinedConcreteJet μ rep) ↦ u.val j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal
  exact congrFun (hd.equalizer hl hp (funext fun v ↦ by
    simp only [Function.comp_apply, hr]; exact (joinedConcreteJet_apply rep v j).symm))

/-- The ambient product cannot in general be read as compatible jets: its
value slot can vanish while a slot determined by the value (e.g. a derivative)
is nonzero. This obstruction persists even when both slots have continuous
representatives. -/
theorem not_surjective_joinedChart_value_derivative [Nonempty X] [μ.IsOpenPosMeasure]
    (D : C(X, ℝ) → C(X, ℝ)) (hD : D 0 = 0) :
    ¬ Surjective (fun f : C(X, ℝ) ↦ (WithLp.toLp 2
      (fun j : Fin 2 ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (if j = 0 then f else D f)) :
      JoinedChartSlots (Fin 2) μ)) := by
  intro h
  let tp := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
  let u : JoinedChartSlots (Fin 2) μ :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ tp (if j = 0 then 0 else ContinuousMap.const X 1))
  obtain ⟨f, hf⟩ := h u
  have h0 : tp f = tp 0 := by
    simpa only [u, ite_true] using congrArg (fun z : JoinedChartSlots (Fin 2) μ ↦ z 0) hf
  have h1 : tp (D f) = tp (ContinuousMap.const X 1) := by
    simpa only [u, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      congrArg (fun z : JoinedChartSlots (Fin 2) μ ↦ z 1) hf
  rw [eq_of_seedChart_toLp_eq h0, hD] at h1
  have h01 := congrArg (fun g : C(X, ℝ) ↦ g (Classical.choice (inferInstance : Nonempty X)))
    (eq_of_seedChart_toLp_eq h1)
  exact zero_ne_one h01

end CompactChart

/-- **The exact phase inside the cone** (Section 6.1): the five-dimensional local chart estimate
continues to hold after completing compatible jets. The input `hL2` is a square-integral comparison
on smooth localized fields, before taking any completion. -/
theorem exists_seedLocalizedChart_readout
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (jet : V →ₗ[ℝ] W) (rep : V →ₗ[ℝ] C(X, ℂ))
    (pos : X → Fin 3 → ℝ) (ang : X → UnitAddTorus (Fin 2))
    (hpos : ∀ x i, pos x i ∈ Icc (0 : ℝ) 1)
    (f : V → (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (g : V → (Fin 3 ⊕ Fin 2) → Fin 3 → (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (hrep : ∀ v x, rep v x = f v (pos x, ang x))
    (hf : ∀ v, Continuous (f v)) (hg : ∀ v i j, Continuous (g v i j))
    {η D : ℝ} (hη : 0 < η) (hD : 0 ≤ D)
    (hz : ∀ v x θ j, x j < η ∨ 1 - η < x j →
      f v (x, θ) = 0 ∧ ∀ i k, g v i k (x, θ) = 0)
    (hd₀ : ∀ v i z, HasDerivAt (fun t : ℝ ↦ f v (seedChartShift i t z)) (g v i 0 z) 0)
    (hd : ∀ v i (j : Fin 2) z,
      HasDerivAt (fun t : ℝ ↦ g v i j.castSucc (seedChartShift i t z)) (g v i j.succ z) 0)
    (hL2 : ∀ v, Real.sqrt (64 * (seedChartSquareIntegral (f v) +
        ∑ i : Fin 3 ⊕ Fin 2, seedChartSquareIntegral (g v i 2))) ≤ D * ‖jet v‖) :
    let A := Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹)
    ∃ read : joinedHigherSource jet →L[ℝ] C(X, ℂ),
      ‖read‖ ≤ A * D ∧ ∀ v, read (joinedHigherSourceOf jet v) = rep v := by
  intro A
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine exists_seedJet_readout_of_bound jet rep (mul_nonneg hA hD) fun v ↦ ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hA hD) (norm_nonneg _))).2
  intro x
  rw [hrep]
  exact (norm_seed_localized_chart_le_three_derivatives (f v) (g v) (hf v) (hg v)
    hη (hz v) (hd₀ v) (hd v) (pos x) (ang x) (hpos x)).trans
    (by simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left (hL2 v) hA)

/-- **The phase equation with damping** (Lemma 3.1): in the Cartesian chart the two pointwise terms
normalized by the correction scale `c` give the damped acoustic residual. `δ` multiplies the unit
damping coefficient (which already includes `1 + 2 * α`). -/
theorem acousticInteriorResidual_zero_iff_seedTrialChirp
    {n : ℕ} {α δ c B w₀ W₀ : ℝ} {p v : SeedFirstJet n} (H K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    (seedTrialOperator α c p v v H K + δ *
        seedChirpCoefficient (interiorSeedChirp α) c 1 1 p v v =
      -seedResidual α p H / c + δ * seedChirpSource (interiorSeedChirp α) 1 (1 / c) p) ↔
    acousticInteriorResidual α δ (seedJetSegment p v c 1) (H + c • K) = 0 := by
  have hd := acousticInterior_seed_chirp_normalized_difference (α := α) (δ := δ) H K
    hc hw₀ hW₀ hwpos hWpos hB htime hspace hwBudget hWBudget
  have hs := interior_seed_chirp_source_eq α δ c 1 p H
  rw [one_mul, one_mul] at hs
  have hc' : seedChirpCoefficient (interiorSeedChirp α) c δ 1 p v v =
      δ * seedChirpCoefficient (interiorSeedChirp α) c 1 1 p v v := by
    simp only [seedChirpCoefficient, one_smul]
    rfl
  have hs' : seedChirpSource (interiorSeedChirp α) δ (1 / c) p =
      δ * seedChirpSource (interiorSeedChirp α) 1 (1 / c) p := by
    simp only [seedChirpSource, smul_eq_mul, one_mul]
  rw [hc'] at hd
  rw [hs'] at hs
  rw [← hs]
  exact seed_chirp_fixedPoint_residual_zero_iff hc hd

/-- **The phase equation with damping** (Section 6.1): the Cartesian part of a joined operator
equation implies the pointwise residual equation if the projection to this chart is realized by the
concrete uncut trial and source expressions. The two representative identifications are required
separately, before using the joined equation. -/
theorem acousticInteriorResidual_zero_of_joined_slot
    {X Q : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (π : Q → Lp ℝ 2 μ) {lhs rhs : Q} (hEq : lhs = rhs)
    {n : ℕ} {α δ c B w₀ W₀ : ℝ}
    (p v : X → SeedFirstJet n) (H K : X → SeedHessianJet n)
    (op src : C(X, ℝ))
    (hOp : π lhs = ContinuousMap.toLp (E := ℝ) 2 μ ℝ op)
    (hSrc : π rhs = ContinuousMap.toLp (E := ℝ) 2 μ ℝ src)
    (hOpEval : ∀ x, op x = seedTrialOperator α c (p x) (v x) (v x) (H x) (K x) +
      δ * seedChirpCoefficient (interiorSeedChirp α) c 1 1 (p x) (v x) (v x))
    (hSrcEval : ∀ x, src x = -seedResidual α (p x) (H x) / c +
      δ * seedChirpSource (interiorSeedChirp α) 1 (1 / c) (p x))
    (hc : c ≠ 0) (hw₀ : ∀ x, w₀ ≤ seedSlope (p x)) (hW₀ : ∀ x, W₀ ≤ seedSpacelike (p x))
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : ∀ x, |(v x).1| ≤ B) (hspace : ∀ x, ∑ i, (v x).2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    ∀ x, acousticInteriorResidual α δ (seedJetSegment (p x) (v x) c 1) (H x + c • K x) = 0 := by
  have hrep := eq_of_seedChart_toLp_eq (hOp.symm.trans ((congrArg π hEq).trans hSrc))
  intro x
  apply (acousticInteriorResidual_zero_iff_seedTrialChirp (H x) (K x) hc (hw₀ x) (hW₀ x)
    hwpos hWpos hB (htime x) (hspace x) hwBudget hWBudget).1
  rw [← hOpEval x, ← hSrcEval x, hrep]

/-- Convert a first-derivative bound on the angle cover to the two derivative bounds consumed by
`seedBall_correction_budget_of_sobolev` (Section 6.1). -/
theorem seedBall_readout_budget_of_fderiv
    {L₁ L₂ ε M R : ℝ} (f : (AddCircle L₁ × AddCircle L₂) × Space → ℝ)
    (Ω θ : ℝ × ℝ) (x : Space) (hx : ‖x‖ ≤ R) (hM : 0 ≤ M)
    (hf : DifferentiableAt ℝ (graphTrialSeedLift f) (θ, x))
    (hb : ‖fderiv ℝ (graphTrialSeedLift f) (θ, x)‖ ≤ M) :
    let corr := fun z : ℝ × Space ↦ graphTrialSeedLift f (z.1 • (ε⁻¹ • Ω) + θ, z.2)
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤
        max (1 + R) ‖ε⁻¹ • Ω‖ * M ∧
    |fderiv ℝ corr (0, x) (1, 0)| ≤ max (1 + R) ‖ε⁻¹ • Ω‖ * M := by
  intro corr
  let F := fderiv ℝ (graphTrialSeedLift f) (θ, x)
  let v := gradient (fun w ↦ graphTrialSeedLift f (θ, w)) x
  have hslice := hf.hasFDerivAt.comp x
    ((hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x))
  change HasFDerivAt (fun w ↦ graphTrialSeedLift f (θ, w)) _ x at hslice
  have hv : ‖v‖ ≤ M := by
    rw [← (InnerProductSpace.toDual ℝ Space).norm_map v, show _ = _ from
      toDual_gradient (𝕜 := ℝ) (f := fun w ↦ graphTrialSeedLift f (θ, w)) (x := x),
      hslice.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro w
    change ‖F (0, w)‖ ≤ M * ‖w‖
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w)] using
      F.le_of_opNorm_le hb (0, w)
  have hspace : ‖hyperboloidDualVector x v‖ ≤ (1 + R) * M := by
    have hi := (abs_real_inner_le_norm v x).trans (mul_le_mul hv hx (norm_nonneg _) hM)
    have hsum : ‖hyperboloidDualVector x v‖ ≤ ‖v‖ + |inner ℝ v x| := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1
      rw [norm_hyperboloidDualVector_sq]
      nlinarith only [mul_nonneg (norm_nonneg v) (abs_nonneg (inner ℝ v x)),
        sq_abs (inner ℝ v x)]
    calc
      _ ≤ ‖v‖ + |inner ℝ v x| := hsum
      _ ≤ M + M * R := add_le_add hv hi
      _ = _ := by ring
  have he : (fun w ↦ corr (0, w)) = fun w ↦ graphTrialSeedLift f (θ, w) := by
    funext w
    simp only [corr, zero_smul, zero_add]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hspace.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  · let T : (ℝ × Space) →L[ℝ] ((ℝ × ℝ) × Space) :=
      ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (ε⁻¹ • Ω)).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)
    have hT := T.hasFDerivAt.add (hasFDerivAt_const (θ, (0 : Space)) ((0 : ℝ), x))
    have hφ : HasFDerivAt (fun z : ℝ × Space ↦ (z.1 • (ε⁻¹ • Ω) + θ, z.2)) T (0, x) := by
      rw [add_zero] at hT
      change HasFDerivAt (fun z ↦ T z + (θ, (0 : Space))) T (0, x) at hT
      convert hT using 1
      funext z
      change (z.1 • (ε⁻¹ • Ω) + θ, z.2) = (_, z.2 + 0)
      rw [add_zero]
      rfl
    have hpoint : ((0 : ℝ) • (ε⁻¹ • Ω) + θ, x) = (θ, x) := by rw [zero_smul, zero_add]
    have hf' := hf.hasFDerivAt
    rw [← hpoint] at hf'
    have hc : HasFDerivAt corr (F.comp T) (0, x) := by
      simpa only [Function.comp_def, zero_smul, zero_add, F, corr] using hf'.comp (0, x) hφ
    rw [hc.fderiv]
    change |F ((1 : ℝ) • (ε⁻¹ • Ω), 0)| ≤ _
    rw [one_smul, ← Real.norm_eq_abs]
    calc
      _ ≤ M * ‖((ε⁻¹ • Ω), (0 : Space))‖ := F.le_of_opNorm_le hb _
      _ = ‖ε⁻¹ • Ω‖ * M := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM

end NLW
