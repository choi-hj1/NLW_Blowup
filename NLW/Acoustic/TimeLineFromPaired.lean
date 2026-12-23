module

public import NLW.Acoustic.GraphCarrierPairingAssembly
public import NLW.Acoustic.ShiftedPairedSolver

import all NLW.Acoustic.GraphCarrierPairingAssembly
import all NLW.Acoustic.ShiftedPairedSolver
import all NLW.Acoustic.AcousticTubeRealization
import all NLW.Acoustic.TransverseTubeResidual

/-! # From paired estimates to directional time-line solves

The compact step takes place on the source space. The weak limit takes
place in the directional jet space, without any transverse derivative.
These steps separate the paired estimate from identification of the
regularized operators and from the choice of the spatial solve domain.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section Paired

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The (5.40) paired inequality on the range of the radial solver. `g + B i (G g)` is the source of
the **full** regularized operator (radial part plus inserted perturbation), not the radial source
`g`. The constants are uniform over the index `i`, which may include both tube and smoothing widths.
For the higher-order version the norms and pairing are those of the entire commuted energy and
source families, not norms in the transverse direction. The order-zero joined specialization takes
`pair i` to be `shiftedJoinedPairing` with the width-dependent average. -/
def PairedEnergyInequality (G : F →L[ℝ] E) (B : ι → E →L[ℝ] F)
    (pair : ι → F → E → ℝ) (c K : ℝ) : Prop :=
  0 < c ∧ 0 ≤ K ∧
    (∀ i f u, pair i f u ≤ K * ‖f‖ * ‖u‖) ∧
    ∀ i g, c * ‖G g‖ ^ 2 ≤ pair i (g + B i (G g)) (G g)

/-- A perturbation with paired error at most `η` times the squared energy uses only `η` of the
coercivity margin. In the directional estimate (5.13) the inserted local principal error is one
contribution to this bound; the other terms in the joined pairing must be estimated as well.
-/
theorem PairedEnergyInequality.add_perturbation
    {G : F →L[ℝ] E} {B : ι → E →L[ℝ] F} {pair : ι → F → E → ℝ} {c K η : ℝ}
    (h : PairedEnergyInequality G B pair c K) (D : ι → E →L[ℝ] F) (hη : η < c)
    (hadd : ∀ i f g u, pair i (f + g) u = pair i f u + pair i g u)
    (herr : ∀ i g, |pair i (D i (G g)) (G g)| ≤ η * ‖G g‖ ^ 2) :
    PairedEnergyInequality G (fun i ↦ B i + D i) pair (c - η) K := by
  refine ⟨sub_pos.mpr hη, h.2.1, h.2.2.1, fun i g ↦ ?_⟩
  change (c - η) * ‖G g‖ ^ 2 ≤ pair i (g + (B i (G g) + D i (G g))) (G g)
  rw [← add_assoc, hadd, sub_mul]
  have hl := (neg_le_abs (pair i (D i (G g)) (G g))).trans (herr i g)
  linarith only [h.2.2.2 i g, hl]

/-- (5.40): compact inversion with a single bound for all widths. Only the perturbation, not the
radial solver, is required to be compact. -/
theorem exists_regularizedSourceSolver_of_pairedEnergyInequality [CompleteSpace F]
    (G : F →L[ℝ] E) (B : ι → E →L[ℝ] F) (hB : ∀ i, IsCompactOperator (B i))
    (pair : ι → F → E → ℝ) {c K : ℝ} (h : PairedEnergyInequality G B pair c K) :
    ∃ N : ι → F →L[ℝ] F, (∀ i f, N i f + B i (G (N i f)) = f) ∧
      ∀ i f, ‖G (N i f)‖ ≤ K / c * ‖f‖ := by
  obtain ⟨hc, hK, hup, hlo⟩ := h
  choose N he hb using fun i ↦ exists_compactRegularizedSourceSolver_of_pairing
    G (B i) (hB i) (pair i) hc hK (hup i) (hlo i)
  exact ⟨N, he, hb⟩

end Paired

section Joined

variable {R a b S ε : ℝ} {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Shell" => JoinedPhysicalShellScalarL2 a b S

/-- (5.40) on dense radial sources gives the completed paired-energy predicate for the actual signed
joined pairing, with the source bound independent of the smoothing width. -/
theorem pairedEnergyInequality_shiftedJoined_of_dense {ι : Type*}
    (G : Src →L[ℝ] Energy) (P : ι → Energy →L[ℝ] Src)
    (localPair : Src →L[ℝ] Energy →L[ℝ] ℝ) (Wf : Src →L[ℝ] Shell)
    (Wu S₀ : Shell →L[ℝ] Shell) (Pi : ι → Shell →L[ℝ] Shell) (hPi : ∀ i, ‖Pi i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) {T : Set Src} (hT : Dense T)
    (hbasic : ∀ i g, g ∈ T → c * ‖G g‖ ^ 2 ≤
      shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (g + P i (G g)) (G g)) :
    PairedEnergyInequality G P
      (fun i ↦ shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀) c
      (‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) := by
  refine ⟨hc, by positivity, fun i ↦ shiftedJoinedPairing_le localPair Wf Wu (Pi i) S₀ (hPi i), ?_⟩
  intro i g
  let good : Set Src := {f | c * ‖G f‖ ^ 2 ≤
    shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (f + P i (G f)) (G f)}
  have hcl : IsClosed good := isClosed_le (continuous_const.mul (G.continuous.norm.pow 2))
    ((continuous_shiftedJoinedPairing localPair Wf Wu (Pi i) S₀).comp
      ((continuous_id.add ((P i).continuous.comp G.continuous)).prodMk G.continuous))
  exact closure_minimal (fun f hf ↦ hbasic i f hf) hcl (hT g)

end Joined

section Commutation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem tubeDeriv_tubeJet_comm (d : ι → X) (v : X) {u : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (q : TubeJetIndex ι) :
    tubeDeriv v (tubeJet d u q) = tubeJet d (tubeDeriv v u) q := by
  rcases q with (_ | i | ⟨i, j⟩)
  · rfl
  · exact tubeDeriv_comm_realization hu v (d i)
  · change tubeDeriv v (tubeDeriv (d i) (tubeDeriv (d j) u)) = _
    rw [tubeDeriv_comm_realization (contDiff_tubeDeriv hu (d j)) v (d i),
      tubeDeriv_comm_realization hu v (d j)]
    rfl

/-- (5.13): commuting one fixed direction through the unsmoothed operator differentiates only
coefficients in the commutator. In particular this identity applies on a tube with no transverse
direction among `d` and with `v` longitudinal or spatial. -/
theorem tubeDeriv_tubeOperator (d : ι → X) (v : X) (a : TubeJetIndex ι → X → ℝ)
    (ha : ∀ q, ContDiff ℝ ∞ (a q)) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) :
    tubeDeriv v (tubeOperator d a u) =
      tubeOperator d a (tubeDeriv v u) + tubeOperator d (fun q ↦ tubeDeriv v (a q)) u := by
  ext x
  change fderiv ℝ (fun z ↦ ∑ q, a q z * tubeJet d u q z) x v = _
  have h₁ (q : TubeJetIndex ι) := (ha q).differentiable (by simp) x
  have h₂ (q : TubeJetIndex ι) := (contDiff_tubeJet d hu q).differentiable (by simp) x
  have hprod (q : TubeJetIndex ι) : DifferentiableAt ℝ (fun z ↦ a q z * tubeJet d u q z) x :=
    (h₁ q).mul (h₂ q)
  rw [fderiv_fun_sum (fun q _ ↦ hprod q), _root_.sum_apply]
  have hprod' (q : TubeJetIndex ι) :
      fderiv ℝ (fun z ↦ a q z * tubeJet d u q z) x v =
        a q x * tubeDeriv v (tubeJet d u q) x + tubeJet d u q x * tubeDeriv v (a q) x := by
    rw [fderiv_fun_mul (h₁ q) (h₂ q)]
    rfl
  simp only [hprod']
  rw [Finset.sum_add_distrib]
  simp only [tubeDeriv_tubeJet_comm d v hu, Pi.add_apply, tubeOperator, mul_comm]

/-- The directional derivative obtained by applying a word outermost first. -/
noncomputable def tubeDerivWord (d : ι → X) : List ι → (X → ℝ) → X → ℝ
  | [], u => u
  | i :: w, u => tubeDeriv (d i) (tubeDerivWord d w u)

omit [Fintype ι] in
private theorem contDiff_tubeDerivWord (d : ι → X) (w : List ι) {u : X → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (tubeDerivWord d w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact contDiff_tubeDeriv ih (d i)

/-- The recursively commuted source for the unsmoothed operator. In the
new error term the field carries the shorter word, followed by at most the
two derivatives of the original operator. -/
noncomputable def tubeCommutedSource (d : ι → X) (a : TubeJetIndex ι → X → ℝ)
    (u f : X → ℝ) : List ι → X → ℝ
  | [] => f
  | i :: w => tubeDeriv (d i) (tubeCommutedSource d a u f w) -
      tubeOperator d (fun q ↦ tubeDeriv (d i) (a q)) (tubeDerivWord d w u)

/-- (5.13): the exact commuted equation for smooth fields on the tube. This computes commutators of
the differential operator, not commutators with regularizing averages or with a radial cutoff. -/
theorem tubeOperator_tubeDerivWord (d : ι → X) (a : TubeJetIndex ι → X → ℝ)
    (ha : ∀ q, ContDiff ℝ ∞ (a q)) {u f : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hf : tubeOperator d a u = f) (w : List ι) :
    tubeOperator d a (tubeDerivWord d w u) = tubeCommutedSource d a u f w := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    simp only [tubeDerivWord, tubeCommutedSource, ← ih,
      tubeDeriv_tubeOperator d (d i) a ha (contDiff_tubeDerivWord d w hu), add_sub_cancel_right]

end Commutation

section TubeLimit

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
variable {I : Set ℝ} {B : Set Space} {J : Set ℝ} {ν : Measure ℝ}
local notation "μ" => (Measure.prod (Measure.restrict volume (Set.prod I B)) ν : Measure Tube)

private theorem inner_tubeTest [SFinite ν] {f : Tube → ℝ} (hf : MemLp f 2 μ)
    (u : Lp ℝ 2 μ) : ⟪hf.toLp f, u⟫_ℝ = ∫ z, u z * f z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with z hz
  simp only [hz, RCLike.inner_apply, conj_trivial]

private theorem hasWeakAcousticTubePartialOn_of_tendsto_weak
    {ι : Type*} {l : Filter ι} [l.NeBot] [IsLocallyFiniteMeasure ν]
    {k : ℕ} {u : ι → AcousticWeakTubeJet k I B ν} {x : AcousticWeakTubeJet k I B ν}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) l (𝓝 (toWeakSpace ℝ _ x)))
    {Ω : Set ST} {i : Fin 4} {a b : AcousticMultiIndex k}
    (h : ∀ᶠ n in l, HasWeakAcousticTubePartialOn Ω J i (u n a) (u n b)) :
    HasWeakAcousticTubePartialOn Ω J i (x a) (x b) := by
  intro φ hφ hc hs
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp (tubeDeriv (acousticTubeDirection i) φ) 2 μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (acousticTubeDirection i))
  have ha := tendsto_weakSpace_iff_inner.mp
    (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ a) hu) (hd₂.toLp _)
  have hb := tendsto_weakSpace_iff_inner.mp
    (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ b) hu) (hφ₂.toLp _)
  change Tendsto (fun n ↦ ⟪hd₂.toLp _, u n a⟫_ℝ) l (𝓝 (⟪hd₂.toLp _, x a⟫_ℝ)) at ha
  change Tendsto (fun n ↦ ⟪hφ₂.toLp _, u n b⟫_ℝ) l (𝓝 (⟪hφ₂.toLp _, x b⟫_ℝ)) at hb
  simp only [inner_tubeTest] at ha hb
  exact tendsto_nhds_unique (ha.congr' (h.mono fun n hn ↦ hn φ hφ hc hs)) hb.neg

/-- (5.13): passage to a weak limit of the directional jets on a fixed chart preserves both the
interior derivative identities and the lateral zero trace. No derivative of a transverse test is
needed. -/
theorem isAcousticDirichletTubeJet_of_tendsto_weak
    {ι : Type*} {l : Filter ι} [l.NeBot] [IsLocallyFiniteMeasure ν]
    {k : ℕ} {u : ι → AcousticWeakTubeJet k I B ν} {x : AcousticWeakTubeJet k I B ν}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) l (𝓝 (toWeakSpace ℝ _ x)))
    (h : ∀ᶠ n in l, IsAcousticDirichletTubeJet J (u n)) : IsAcousticDirichletTubeJet J x :=
  ⟨fun a b i hi ↦ hasWeakAcousticTubePartialOn_of_tendsto_weak hu
    (h.mono fun _ hn ↦ hn.1 a b i hi),
    fun b i hi hb ↦ hasWeakAcousticTubePartialOn_of_tendsto_weak hu
      (h.mono fun _ hn ↦ hn.2 b i hi hb)⟩

/-- (5.40) and (5.13): compact inversion followed by the limit of vanishing width of the averages in
the directional jet. `read` is the coordinate readback of the radial trial fields and `source`
inserts the normalized source. `htrial` identifies the tested **regularized** operator; `hlim` only
asks for convergence in the dual norm for each fixed test. The limit operator can be masked to the
tube core. The result applies at order 41 if the readback and paired estimates are supplied at that
order. -/
theorem exists_acousticDirichletTubeJet_of_pairedEnergyInequality
    {ι E F Y : Type*} {l : Filter ι} [l.NeBot] [IsLocallyFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {k : ℕ}
    (G : F →L[ℝ] E) (P : ι → E →L[ℝ] F) (hP : ∀ i, IsCompactOperator (P i))
    (pair : ι → F → E → ℝ) {c K : ℝ} (hpair : PairedEnergyInequality G P pair c K)
    (read : E →L[ℝ] AcousticWeakTubeJet k I B ν)
    (hDir : ∀ g, IsAcousticDirichletTubeJet J (read (G g)))
    (A : AcousticWeakTubeJet k I B ν →L[ℝ] Y)
    (test : ι → Y → AcousticWeakTubeJet k I B ν →L[ℝ] ℝ)
    (hlim : ∀ y, Tendsto (fun i ↦ test i y) l (𝓝 ((innerSL ℝ y).comp A)))
    (rhs : F →L[ℝ] Y)
    (htrial : ∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ)
    (f : F) :
    ∃ x, IsAcousticDirichletTubeJet J x ∧ A x = rhs f ∧ ‖x‖ ≤ ‖read‖ * (K / c) * ‖f‖ := by
  obtain ⟨N, hN, henergy⟩ := exists_regularizedSourceSolver_of_pairedEnergyInequality G P hP pair hpair
  let u (i : ι) := read (G (N i f))
  let M := ‖read‖ * (K / c) * ‖f‖
  have hb : ∀ i, ‖u i‖ ≤ M := fun i ↦ (read.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (henergy i f) (norm_nonneg read)).trans_eq (mul_assoc ..).symm)
  obtain ⟨g, x, hg, hgl, hx, hw⟩ := exists_weak_limit_of_eventually_norm_le (.of_forall hb :
    ∀ᶠ i in l, ‖u i‖ ≤ M)
  have timeLineFromPairedLimitNeBot : g.NeBot := hg
  refine ⟨x, isAcousticDirichletTubeJet_of_tendsto_weak hw (.of_forall fun i ↦ hDir (N i f)), ?_, hx⟩
  apply ext_inner_left ℝ
  intro y
  let L := (innerSL ℝ y).comp A
  have hweak := tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply A hw) y
  have herr : Tendsto (fun i ↦ (test i y - L) (u i)) g (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ((test i y - L).le_opNorm (u i)).trans
      (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))) ?_
    simpa only [zero_mul] using ((tendsto_iff_norm_sub_tendsto_zero.mp (hlim y)).mono_left hgl).mul_const M
  have htest : ∀ i, test i y (u i) = ⟪y, rhs f⟫_ℝ := fun i ↦ (htrial i y (N i f)).trans
    (congrArg (fun z ↦ ⟪y, rhs z⟫_ℝ) (hN i f))
  have ht := hweak.add herr
  rw [add_zero] at ht
  refine tendsto_nhds_unique (ht.congr' (.of_forall fun i ↦ ?_)) tendsto_const_nhds
  change L (u i) + (test i y (u i) - L (u i)) = ⟪y, rhs f⟫_ℝ
  rw [add_sub_cancel, htest]

local notation "Q" => TubeJetIndex (Fin 4)

/-- Ordered nondivergence operator on a directional tube jet. Coefficients
may be multiplied by the indicator of the core before forming this map. -/
noncomputable def acousticWeakTubeOperator {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b : Q → Lp ℝ ∞ μ) : AcousticWeakTubeJet k I B ν →L[ℝ] Lp ℝ 2 μ :=
  ∑ q, ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ 2 2 (b q)).comp
    (PiLp.proj (𝕜 := ℝ) 2 _ (acousticTubeJetMultiIndex hk q))

/-- Evaluation of the ordered operator uses only the corresponding jet slots. -/
theorem acousticWeakTubeOperator_apply_ae {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b : Q → Lp ℝ ∞ μ) (u : AcousticWeakTubeJet k I B ν) :
    (acousticWeakTubeOperator hk b u : Tube → ℝ) =ᵐ[μ]
      fun z ↦ ∑ q, b q z * u (acousticTubeJetMultiIndex hk q) z := by
  simp only [acousticWeakTubeOperator, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (q : Q) := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (b q)
    (u (acousticTubeJetMultiIndex hk q))
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact Finset.sum_congr rfl fun q _ ↦ hz q

/-- (5.13): a coefficient-derivative term in a commuted source has the same bound as the original
ordered operator, using the second-order jet of the shorter word and only the essential supremum of
the new coefficients. The estimate is independent of the chart measure. -/
theorem norm_acousticWeakTubeOperator_le {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b : Q → Lp ℝ ∞ μ) (u : AcousticWeakTubeJet k I B ν) :
    ‖acousticWeakTubeOperator hk b u‖ ≤
      (∑ q, ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b q‖) * ‖u‖ := by
  simp only [acousticWeakTubeOperator, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  exact ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (b q)
    (u (acousticTubeJetMultiIndex hk q))).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u _) (by positivity))

/-- (5.13): specialize the compact solve and weak passage to the core of a chart. The operator
 identification is required only for tested regularizations. In applications `coeff` is the
 pulled-back `acousticTubeCoefficientWithInsertion`, and `force` is the lifted source. -/
theorem exists_acousticTube_solution_on_core_of_pairedEnergyInequality
    {ι E F : Type*} {l : Filter ι} [l.NeBot] [IsLocallyFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} (hk : 2 ≤ k) (core : Set Tube) (coeff : Q → Tube → ℝ) (force : Tube → ℝ)
    (b : Q → Lp ℝ ∞ μ) (hb : ∀ q, (b q : Tube → ℝ) =ᵐ[μ] core.indicator (coeff q))
    (G : F →L[ℝ] E) (P : ι → E →L[ℝ] F) (hP : ∀ i, IsCompactOperator (P i))
    (pair : ι → F → E → ℝ) {c K : ℝ} (hpair : PairedEnergyInequality G P pair c K)
    (read : E →L[ℝ] AcousticWeakTubeJet k I B ν)
    (hDir : ∀ g, IsAcousticDirichletTubeJet J (read (G g)))
    (test : ι → Lp ℝ 2 μ → AcousticWeakTubeJet k I B ν →L[ℝ] ℝ)
    (hlim : ∀ y, Tendsto (fun i ↦ test i y) l
      (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator hk b))))
    (rhs : F →L[ℝ] Lp ℝ 2 μ)
    (htrial : ∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ)
    (f : F) (hf : (rhs f : Tube → ℝ) =ᵐ[μ] core.indicator force) :
    ∃ x : AcousticWeakTubeJet k I B ν, IsAcousticDirichletTubeJet J x ∧
      (∀ᵐ z ∂μ, z ∈ core → ∑ q, coeff q z * x (acousticTubeJetMultiIndex hk q) z = force z) ∧
      ‖x‖ ≤ ‖read‖ * (K / c) * ‖f‖ := by
  obtain ⟨x, hx, he, hn⟩ := exists_acousticDirichletTubeJet_of_pairedEnergyInequality
    G P hP pair hpair read hDir (acousticWeakTubeOperator hk b) test hlim rhs htrial f
  refine ⟨x, hx, ?_, hn⟩
  have he' := acousticWeakTubeOperator_apply_ae hk b x
  rw [he] at he'
  filter_upwards [he', hf, ae_all_iff.mpr hb] with z hez hfz hbz hz
  have hs : ∑ q, b q z * x (acousticTubeJetMultiIndex hk q) z =
      ∑ q, coeff q z * x (acousticTubeJetMultiIndex hk q) z := by
    apply Finset.sum_congr rfl
    intro q _
    rw [hbz q, Set.indicator_of_mem hz]
  rw [hfz, Set.indicator_of_mem hz, hs] at hez
  exact hez.symm

end TubeLimit

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- The Jacobian measure on a transverse time-line chart. -/
noncomputable abbrev timeLineChartMeasure (v e : ℝ × ℝ) (r : ℝ) : Measure ℝ :=
  (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]

/-- Theorem 3(ii), at order
40. This version is conditional on a compact regularization in the order-41 trial norm **on the
final spatial ball**. It turns the paired inequality for those regularizations into the line
estimate. In the paper the regularization by averages is on the ball `𝔹` of Section 5.1, and the
solution is continued beyond this ball by Lemma 6.5. -/
theorem graphCarrierTimeLineRightInverse_of_pairedTubeRealizations
    {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C c K : ℝ} (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      ∃ a₀ : Q → Tube → ℝ, (∀ q, Measurable (a₀ q)) ∧
        (∀ n : ℕ, ∀ q, ContinuousOn (a₀ q)
          ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ)) ∧
        (∀ q, Continuous (fun z ↦ a q z - a₀ q (z, 0))) ∧
        (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
        ∀ F : AcousticSegmentJet 40 univ B,
          (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i → AcousticSegmentIBP Ω i (F p) (F q)) →
          ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
          InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
          eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
          let ν := timeLineChartMeasure v e r
          let μ := (volume.restrict (I[n] ×ˢ B)).prod ν
          let core : Set Tube := {z | |z.2| < r / 2}
          let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀
            (fun q z ↦ a q z - a₀ q (z, 0))
          let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
          ∃ (b : Q → Lp ℝ ∞ μ) (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S)
            (pair : ι → S → E → ℝ) (read : E →L[ℝ] AcousticWeakTubeJet 41 I[n] B ν)
            (test : ι → Lp ℝ 2 μ → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] ℝ)
            (rhs : S →L[ℝ] Lp ℝ 2 μ) (f : S) (l : Filter ι),
            l.NeBot ∧ (∀ q, (b q : Tube → ℝ) =ᵐ[μ] core.indicator (a₁ q)) ∧
            (∀ i, IsCompactOperator (P i)) ∧ PairedEnergyInequality G P pair c K ∧
            (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
            (∀ y, Tendsto (fun i ↦ test i y) l
              (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b)))) ∧
            (∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ) ∧
            ((rhs f : Tube → ℝ) =ᵐ[μ] core.indicator
              (fun z ↦ χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1)) ∧
            ‖read‖ * (K / c) * ‖f‖ ≤ C * ‖Fs‖) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine ⟨δmax, hδ, γmax, hγ, ε, hε, C, hC, ?_⟩
  intro δ hδ' γ hγ' ψ hψ hclose F hF
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  have h := exists_graphTrial_timeLine_solution_of_directional_tube_solves hv hirr he
    (by decide : 2 ≤ 40 + 1) α δ γ ψ F a₀ ha₀ hcont hdiff hbound hC
  obtain ⟨φ, hφ, hn, heq⟩ := h (fun n r χ hr hi hχ hc hs hn ↦ by
    obtain ⟨b, G, P, pair, read, test, rhs, f, l, hl, hb, hP, hp, hd, ht, heq, hf, hbudget⟩ :=
      hchart F hF n r χ hr hi hχ hc hs hn
    let timeLineFromPairedFilterNeBot : l.NeBot := hl
    let timeLineFromPairedLocallyFinite : IsLocallyFiniteMeasure (timeLineChartMeasure v e r) := by
      let timeLineFromPairedScaled : IsLocallyFiniteMeasure
          (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
        (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
      unfold timeLineChartMeasure
      infer_instance
    obtain ⟨x, hx, he, hbnd⟩ := exists_acousticTube_solution_on_core_of_pairedEnergyInequality
      (by decide : 2 ≤ 41) _ _ _ b hb G P hP pair hp read hd test ht rhs heq f hf
    exact ⟨x, hx, he, hbnd.trans hbudget⟩)
  exact ⟨φ, hφ.1, heq, hn⟩

end TimeLine

end NLW
