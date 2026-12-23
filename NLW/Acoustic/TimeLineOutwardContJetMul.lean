module

public import NLW.Acoustic.TimeLineOutwardGluing
import all NLW.Acoustic.AcousticTubeLimit
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Multiplying weak jets by smooth coefficients

Theorem 3(ii), proof of the continuation part. The continuation multiplies the interior solution and
the source by radial cutoffs and by the coefficients of the linearized operator. This module
supplies the Leibniz rule for jets of weak derivatives on a cylinder: a coefficient with bounded
derivatives through order `k` times a jet of order `k` with all weak-derivative identities is again
such a jet, with norm bounded by a constant depending on `k` only times the coefficient bound times
the norm of the jet.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology Convolution

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (Ω[B])
local notation "σ" => Fin 4 ⊕ Fin 4

section TestExtension

private instance timeLineOutwardContJetMul_isAddHaar :
    (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

/-- A weak-derivative identity tested on smooth functions holds for every
continuously differentiable test with compact support in the open domain. -/
theorem acousticSegmentIBP_of_contDiff_one {I : Set ℝ} {B : Set Space} {Ω : Set ST}
    (hΩ : IsOpen Ω) {i : Fin 4} {u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP Ω i u v) {φ : ST → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ z, u z * spacetimeBasisPartial i φ z ∂volume.restrict (I ×ˢ B)) =
      -∫ z, v z * φ z ∂volume.restrict (I ×ˢ B) := by
  obtain ⟨d, hd, hdΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  let μ := volume.restrict (I ×ˢ B)
  let K := Metric.cthickening d (tsupport φ)
  have hK : IsCompact K := hc.isCompact.cthickening
  let r : ℕ → ℝ := fun n ↦ d / (n + 2)
  have hr (n : ℕ) : 0 < r n := by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hrd (n : ℕ) : r n ≤ d :=
    div_le_self hd.le (by have := n.cast_nonneg (α := ℝ); linarith)
  let bump : ℕ → ContDiffBump (0 : ST) := fun n ↦
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let m : ℕ → ℝ := fun n ↦ ∫ z, bump n z
  have hm (n : ℕ) : 0 < m n := (integral_pos_iff_support_of_nonneg (bump n).nonneg'
    ((bump n).continuous.integrable_of_hasCompactSupport (bump n).hasCompactSupport)).mpr (by
      rw [(bump n).support_eq]; exact Metric.measure_ball_pos volume _ (hr n))
  let ρ : ℕ → ST → ℝ := fun n z ↦ bump n z / m n
  have hρ (n : ℕ) : ContDiff ℝ ∞ (ρ n) := (bump n).contDiff.div_const _
  have hρ0 (n : ℕ) (z : ST) : 0 ≤ ρ n z := div_nonneg (bump n).nonneg (hm n).le
  have hρ1 (n : ℕ) : (∫ z, ρ n z) = 1 := by
    rw [show (∫ z, ρ n z) = m n / m n from integral_div (m n) _]
    exact div_self (hm n).ne'
  have hρs (n : ℕ) : Function.support (ρ n) ⊆ Metric.ball 0 (r n) := by
    intro z hz
    have : z ∈ Function.support (bump n) := (div_ne_zero_iff.mp hz).1
    rwa [(bump n).support_eq] at this
  have hρc (n : ℕ) : HasCompactSupport (ρ n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ST) (r n))
      ((hρs n).trans Metric.ball_subset_closedBall)
  have hρi (n : ℕ) : Integrable (ρ n) volume :=
    (hρ n).continuous.integrable_of_hasCompactSupport (hρc n)
  let φn : ℕ → ST → ℝ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hsupp (n : ℕ) : Function.support (φn n) ⊆ K := by
    refine (support_convolution_subset _).trans ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx' := mem_ball_zero_iff.mp (hρs n hx)
    refine Metric.mem_cthickening_of_dist_le _ y d _ (subset_tsupport _ hy) ?_
    change dist (x + y) y ≤ d
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hx'.le.trans (hrd n)
  have htsupp (n : ℕ) : tsupport (φn n) ⊆ K :=
    closure_minimal (hsupp n) hK.isClosed
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (hρc n).contDiff_convolution_left _ (hρ n) hφ.continuous.locallyIntegrable
  have hcn (n : ℕ) : HasCompactSupport (φn n) :=
    HasCompactSupport.of_support_subset_isCompact hK (hsupp n)
  have hn (n : ℕ) := h (φn n) (hsmooth n) (hcn n) ((htsupp n).trans hdΩ)
  have hderiv (n : ℕ) : spacetimeBasisPartial i (φn n) =
      ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        spacetimeBasisPartial i φ := by
    funext x
    have hfd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρi n).locallyIntegrable hφ x
    change fderiv ℝ (φn n) x (spacetimeBasisDirection i) = _
    rw [hfd.fderiv, convolution_precompR_apply _ (hρi n).locallyIntegrable (hc.fderiv ℝ)
      (hφ.continuous_fderiv one_ne_zero)]
    rfl
  -- uniform convergence of mollifications and passage to the limit
  have key : ∀ (w : Lp ℝ 2 μ) (g : ST → ℝ), Continuous g → HasCompactSupport g →
      Function.support g ⊆ K →
      (∀ n, Function.support (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ K) →
      Tendsto (fun n ↦ ∫ z, w z * (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z ∂μ)
        atTop (𝓝 (∫ z, w z * g z ∂μ)) := by
    intro w g hg hgc hgK hgn
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hwK : IntegrableOn (fun z ↦ (w z)) K μ := by
      have : IsFiniteMeasure (μ.restrict K) :=
        isFiniteMeasure_restrict.mpr
          (ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top))
      exact ((Lp.memLp w).restrict K).integrable one_le_two
    have hwC : IntegrableOn (fun z ↦ C * ‖w z‖) K μ := Integrable.const_mul hwK.norm C
    have hbound : Integrable (K.indicator fun z ↦ C * ‖w z‖) μ :=
      hwC.integrable_indicator hK.measurableSet
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hbound (fun n ↦ ?_) ?_
    · exact (Lp.aestronglyMeasurable w).mul
        (((hρc n).continuous_convolution_left _
          (hρ n).continuous hg.locallyIntegrable).aestronglyMeasurable)
    · refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [convolution_def]
        refine (norm_integral_le_of_norm_le ((hρi n).mul_const C)
          (Eventually.of_forall fun t ↦ ?_)).trans_eq ?_
        · simp only [ContinuousLinearMap.lsmul_apply, norm_smul]
          rw [Real.norm_of_nonneg (hρ0 n t)]
          exact mul_le_mul_of_nonneg_left (hC _) (hρ0 n t)
        · rw [integral_mul_const, hρ1 n, one_mul]
      · have h0 : (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z = 0 :=
          Function.notMem_support.mp fun h' ↦ hz (hgn n h')
        rw [indicator_of_notMem hz, h0, mul_zero, norm_zero]
    · refine Eventually.of_forall fun z ↦ tendsto_const_nhds.mul ?_
      have hsmall : Tendsto (fun n ↦ Function.support (ρ n)) atTop (𝓝 (0 : ST)).smallSets := by
        rw [tendsto_smallSets_iff]
        intro V hV
        obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp hV
        filter_upwards [hr0.eventually_lt_const he] with n hn'
        exact (hρs n).trans ((Metric.ball_subset_ball hn'.le).trans hsub)
      exact convolution_tendsto_right (μ := (volume : Measure ST))
        (Eventually.of_forall hρ0) (Eventually.of_forall hρ1) hsmall
        (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable)
        (hg.continuousAt.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := z))
  have h1 := key u (spacetimeBasisPartial i φ)
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ _)
    (fun z hz ↦ Metric.self_subset_cthickening _ (by
      by_contra hz'
      apply hz
      change fderiv ℝ φ z (spacetimeBasisDirection i) = 0
      rw [fderiv_of_notMem_tsupport ℝ hz']
      rfl))
    (fun n ↦ by
      rw [← hderiv n]
      intro z hz
      by_contra hz'
      apply hz
      change fderiv ℝ (φn n) z (spacetimeBasisDirection i) = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h' ↦ hz' (htsupp n h'))]
      rfl)
  have h2 := key v φ hφ.continuous hc
    ((subset_tsupport _).trans (Metric.self_subset_cthickening _)) hsupp
  simp_rw [← hderiv] at h1
  exact tendsto_nhds_unique (h1.congr hn) h2.neg

end TestExtension

section Derivatives

/-- Iterated coordinate derivatives along a list of directions, the first
direction applied last. -/
def timeLineOutwardContWordDeriv (l : List (Fin 4)) (f : ST → ℝ) : ST → ℝ :=
  l.foldr spacetimeBasisPartial f

/-- The canonical list of directions of a four-dimensional multiindex. -/
def timeLineOutwardContWord (g : Fin 4 → ℕ) : List (Fin 4) :=
  (∑ j, Multiset.replicate (g j) j).toList

theorem count_timeLineOutwardContWord (g : Fin 4 → ℕ) (j : Fin 4) :
    (timeLineOutwardContWord g).count j = g j := by
  rw [← Multiset.coe_count, timeLineOutwardContWord, Multiset.coe_toList,
    Multiset.count_sum']
  simp [Multiset.count_replicate]

theorem length_timeLineOutwardContWord (g : Fin 4 → ℕ) :
    (timeLineOutwardContWord g).length = ∑ j, g j := by
  rw [timeLineOutwardContWord, Multiset.length_toList, Multiset.card_sum]
  simp

/-- The multiindex derivative of a coefficient. -/
def timeLineOutwardContDeriv (g : Fin 4 → ℕ) (f : ST → ℝ) : ST → ℝ :=
  timeLineOutwardContWordDeriv (timeLineOutwardContWord g) f

theorem timeLineOutwardContDeriv_zero (f : ST → ℝ) : timeLineOutwardContDeriv 0 f = f := by
  have h : timeLineOutwardContWord 0 = [] := by
    rw [← List.length_eq_zero_iff, length_timeLineOutwardContWord]
    simp
  rw [timeLineOutwardContDeriv, h]
  rfl

private theorem norm_direction (i : Fin 4) : ‖spacetimeBasisDirection i‖ = 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [spacetimeBasisDirection_zero]
  · rw [spacetimeBasisDirection_succ, Prod.norm_def, norm_zero]
    simp

variable {O : Set ST} {f : ST → ℝ} {n : ℕ}

theorem timeLineOutwardContWordDeriv_eq_iteratedFDeriv (hO : IsOpen O)
    (hf : ContDiffOn ℝ (n : ℕ) f O) :
    ∀ l : List (Fin 4), l.length ≤ n → ∀ z ∈ O,
      timeLineOutwardContWordDeriv l f z =
        iteratedFDeriv ℝ l.length f z (fun j ↦ spacetimeBasisDirection (l.get j)) := by
  intro l
  induction l with
  | nil => intro _ z _; simp [timeLineOutwardContWordDeriv]
  | cons i l ih =>
    intro hl z hz
    have hl' : l.length < n := Nat.lt_of_succ_le hl
    have heq : timeLineOutwardContWordDeriv l f =ᶠ[𝓝 z]
        fun w ↦ iteratedFDeriv ℝ l.length f w (fun j ↦ spacetimeBasisDirection (l.get j)) :=
      eventually_of_mem (hO.mem_nhds hz) (ih hl'.le)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) z :=
      (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast hl')
    change fderiv ℝ (timeLineOutwardContWordDeriv l f) z (spacetimeBasisDirection i) = _
    rw [heq.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := z) (n := l.length)
      (fun j ↦ spacetimeBasisDirection ((i :: l).get j))).symm

theorem norm_timeLineOutwardContWordDeriv_le (hO : IsOpen O)
    (hf : ContDiffOn ℝ (n : ℕ) f O) (l : List (Fin 4)) (hl : l.length ≤ n) {z : ST}
    (hz : z ∈ O) :
    ‖timeLineOutwardContWordDeriv l f z‖ ≤ ‖iteratedFDeriv ℝ l.length f z‖ := by
  rw [timeLineOutwardContWordDeriv_eq_iteratedFDeriv hO hf l hl z hz]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp [norm_direction]

theorem contDiffOn_timeLineOutwardContWordDeriv (hO : IsOpen O) {m : ℕ}
    (l : List (Fin 4)) (hf : ContDiffOn ℝ (m + l.length : ℕ) f O) :
    ContDiffOn ℝ (m : ℕ) (timeLineOutwardContWordDeriv l f) O := by
  induction l generalizing m with
  | nil => simpa [timeLineOutwardContWordDeriv] using hf
  | cons i l ih =>
    have h : ContDiffOn ℝ (m + 1 : ℕ) (timeLineOutwardContWordDeriv l f) O :=
      ih (by
        have e : m + 1 + l.length = m + (i :: l).length := by rw [List.length_cons]; omega
        rw [e]; exact hf)
    have h' := h.fderiv_of_isOpen (m := (m : ℕ)) hO (by exact_mod_cast le_rfl)
    exact h'.clm_apply contDiffOn_const

private theorem eqOn_partial {g h : ST → ℝ} (hO : IsOpen O) (hgh : EqOn g h O) (i : Fin 4) :
    EqOn (spacetimeBasisPartial i g) (spacetimeBasisPartial i h) O := by
  intro z hz
  have : g =ᶠ[𝓝 z] h := eventually_of_mem (hO.mem_nhds hz) hgh
  change fderiv ℝ g z _ = fderiv ℝ h z _
  rw [this.fderiv_eq]

private theorem eqOn_partial_comm {g : ST → ℝ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ (2 : ℕ) g O) (i j : Fin 4) :
    EqOn (spacetimeBasisPartial i (spacetimeBasisPartial j g))
      (spacetimeBasisPartial j (spacetimeBasisPartial i g)) O := by
  intro z hz
  have hgz := hg.contDiffAt (hO.mem_nhds hz)
  have hsymm : IsSymmSndFDerivAt ℝ g z :=
    hgz.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hgz.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have key (a b : Fin 4) : spacetimeBasisPartial a (spacetimeBasisPartial b g) z =
      fderiv ℝ (fderiv ℝ g) z (spacetimeBasisDirection a) (spacetimeBasisDirection b) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection b)).hasFDerivAt.comp z
      hd.hasFDerivAt
    exact DFunLike.congr_fun h.fderiv (spacetimeBasisDirection a)
  rw [key, key]
  exact hsymm.eq _ _

theorem eqOn_timeLineOutwardContWordDeriv_perm (hO : IsOpen O)
    (hf : ContDiffOn ℝ (n : ℕ) f O) {l l' : List (Fin 4)} (h : l.Perm l')
    (hl : l.length ≤ n) :
    EqOn (timeLineOutwardContWordDeriv l f) (timeLineOutwardContWordDeriv l' f) O := by
  induction h with
  | nil => exact eqOn_refl _ _
  | cons i _ ih =>
    exact eqOn_partial hO (ih (Nat.le_of_succ_le hl)) i
  | swap i j l =>
    have h2 : ContDiffOn ℝ (2 : ℕ) (timeLineOutwardContWordDeriv l f) O :=
      contDiffOn_timeLineOutwardContWordDeriv hO l
        (hf.of_le (by
          simp only [List.length_cons] at hl
          exact_mod_cast (show 2 + l.length ≤ n by omega)))
    exact eqOn_partial_comm hO h2 j i
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ (h₁.length_eq ▸ hl))

theorem eqOn_partial_timeLineOutwardContDeriv (hO : IsOpen O)
    (hf : ContDiffOn ℝ (n : ℕ) f O) (g : Fin 4 → ℕ) (i : Fin 4)
    (h : ∑ j, g j < n) :
    EqOn (spacetimeBasisPartial i (timeLineOutwardContDeriv g f))
      (timeLineOutwardContDeriv (g + Pi.single i 1) f) O := by
  have hp : (i :: timeLineOutwardContWord g).Perm
      (timeLineOutwardContWord (g + Pi.single i 1)) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [List.count_cons, count_timeLineOutwardContWord, count_timeLineOutwardContWord,
      Pi.add_apply, Pi.single_apply]
    by_cases hij : j = i
    · simp [hij]
    · simp [hij, Ne.symm hij]
  exact eqOn_timeLineOutwardContWordDeriv_perm hO hf hp
    (by rw [List.length_cons, length_timeLineOutwardContWord]; omega)

/-- Derivatives of positive order of a function constant on an open set
vanish there. -/
theorem eqOn_zero_timeLineOutwardContWordDeriv (hO : IsOpen O) {c : ℝ}
    (hf : EqOn f (fun _ ↦ c) O) {l : List (Fin 4)} (hl : l ≠ []) :
    EqOn (timeLineOutwardContWordDeriv l f) 0 O := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    intro z hz
    obtain ⟨d, hd⟩ : ∃ d : ℝ, EqOn (timeLineOutwardContWordDeriv l f) (fun _ ↦ d) O := by
      rcases eq_or_ne l [] with rfl | h
      · exact ⟨c, hf⟩
      · exact ⟨0, ih h⟩
    have : timeLineOutwardContWordDeriv l f =ᶠ[𝓝 z] fun _ ↦ d :=
      eventually_of_mem (hO.mem_nhds hz) hd
    change fderiv ℝ (timeLineOutwardContWordDeriv l f) z _ = 0
    rw [this.fderiv_eq]
    simp

theorem eqOn_zero_timeLineOutwardContDeriv (hO : IsOpen O) {c : ℝ}
    (hf : EqOn f (fun _ ↦ c) O) {g : Fin 4 → ℕ} (hg : ∑ j, g j ≠ 0) :
    EqOn (timeLineOutwardContDeriv g f) 0 O :=
  eqOn_zero_timeLineOutwardContWordDeriv hO hf fun h ↦ hg (by
    rw [← length_timeLineOutwardContWord, h, List.length_nil])

end Derivatives

section Product

variable {k : ℕ} {B : Set Space}

/-- The entry of a jet at a multiindex given as a natural-number function,
zero above the order of the jet. -/
def timeLineOutwardContEntry (U : AcousticSegmentJet k univ B) (b : Fin 4 → ℕ) :
    Lp ℝ 2 (μ[B]) :=
  if h : ∑ j, b j ≤ k then
    U ⟨fun j ↦ ⟨b j, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h)⟩, h⟩
  else 0

theorem timeLineOutwardContEntry_coe (U : AcousticSegmentJet k univ B)
    (a : AcousticMultiIndex k) :
    timeLineOutwardContEntry U (fun j ↦ (a.val j : ℕ)) = U a := by
  rw [timeLineOutwardContEntry, dite_eq_left a.property]

theorem norm_timeLineOutwardContEntry_le (U : AcousticSegmentJet k univ B)
    (b : Fin 4 → ℕ) : ‖timeLineOutwardContEntry U b‖ ≤ ‖U‖ := by
  unfold timeLineOutwardContEntry
  split
  · exact PiLp.norm_apply_le U _
  · simp

/-- The pair of multiindices of a monomial: coefficient derivatives first. -/
private def leftPart (m : σ →₀ ℕ) : Fin 4 → ℕ := fun j ↦ m (Sum.inl j)

private def rightPart (m : σ →₀ ℕ) : Fin 4 → ℕ := fun j ↦ m (Sum.inr j)

open scoped Classical in
/-- The product term attached to a monomial. -/
private def mulTerm (f : ST → ℝ) (U : AcousticSegmentJet k univ B) (m : σ →₀ ℕ) :
    Lp ℝ 2 (μ[B]) :=
  if h : MemLp (fun z ↦ timeLineOutwardContDeriv (leftPart m) f z *
      timeLineOutwardContEntry U (rightPart m) z) 2 (μ[B]) then h.toLp _ else 0

/-- The Leibniz polynomial of a multiindex. -/
private def leibnizPoly (a : Fin 4 → ℕ) : MvPolynomial σ ℝ :=
  ∏ j, (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)) ^ a j

private def mulEval (f : ST → ℝ) (U : AcousticSegmentJet k univ B) :
    MvPolynomial σ ℝ →ₗ[ℝ] Lp ℝ 2 (μ[B]) :=
  (Finsupp.linearCombination ℝ (mulTerm f U)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- The jet of the product of a coefficient with a jet, by the Leibniz rule. -/
def timeLineOutwardContMulJet (f : ST → ℝ) (U : AcousticSegmentJet k univ B) :
    AcousticSegmentJet k univ B :=
  WithLp.toLp 2 fun a ↦ mulEval f U (leibnizPoly fun j ↦ (a.val j : ℕ))

private theorem mulEval_monomial (f : ST → ℝ) (U : AcousticSegmentJet k univ B)
    (m : σ →₀ ℕ) : mulEval f U (MvPolynomial.monomial m 1) = mulTerm f U m := by
  have h : AddMonoidAlgebra.coeffLinearEquiv ℝ (MvPolynomial.monomial m (1 : ℝ)) =
      Finsupp.single m 1 := rfl
  rw [mulEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Finsupp.linearCombination_single, one_smul]

private theorem mulEval_eq_sum (f : ST → ℝ) (U : AcousticSegmentJet k univ B)
    (P : MvPolynomial σ ℝ) :
    mulEval f U P = ∑ m ∈ P.support, P.coeff m • mulTerm f U m := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mulEval_monomial, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private theorem totalDegree_leibnizPoly_le (a : Fin 4 → ℕ) :
    (leibnizPoly a).totalDegree ≤ ∑ j, a j := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h : (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) :
      MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ h).trans_eq (mul_one _)

private theorem sum_parts_of_mem_support {a : Fin 4 → ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (leibnizPoly a).support) :
    (∑ j, leftPart m j) + ∑ j, rightPart m j ≤ ∑ j, a j := by
  have h := (MvPolynomial.le_totalDegree hm).trans (totalDegree_leibnizPoly_le a)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  simpa [Fintype.sum_sum_type, leftPart, rightPart] using h

private theorem leibnizPoly_succ (a : Fin 4 → ℕ) (i : Fin 4) :
    leibnizPoly (a + Pi.single i 1) =
      (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)) * leibnizPoly a := by
  have h : leibnizPoly (Pi.single i 1) =
      MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) := by
    rw [leibnizPoly, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [← h]
  simp only [leibnizPoly, Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]

private theorem leftPart_add (m m' : σ →₀ ℕ) :
    leftPart (m + m') = leftPart m + leftPart m' := rfl

private theorem rightPart_add (m m' : σ →₀ ℕ) :
    rightPart (m + m') = rightPart m + rightPart m' := rfl

private theorem leftPart_single_inl (i : Fin 4) :
    leftPart (Finsupp.single (Sum.inl i) 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [leftPart]
  · simp [leftPart, h]

private theorem leftPart_single_inr (i : Fin 4) :
    leftPart (Finsupp.single (Sum.inr i) 1) = 0 := by
  funext j
  simp [leftPart]

private theorem rightPart_single_inl (i : Fin 4) :
    rightPart (Finsupp.single (Sum.inl i) 1) = 0 := by
  funext j
  simp [rightPart]

private theorem rightPart_single_inr (i : Fin 4) :
    rightPart (Finsupp.single (Sum.inr i) 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [rightPart]
  · simp [rightPart, h]

variable {f : ST → ℝ} {M : ℝ}

private theorem memLp_mulTerm (hB : IsOpen B) (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) {g b : Fin 4 → ℕ} (hg : ∑ j, g j ≤ k) :
    MemLp (fun z ↦ timeLineOutwardContDeriv g f z * timeLineOutwardContEntry U b z) 2 (μ[B]) ∧
    ∀ᵐ z ∂μ[B], ‖timeLineOutwardContDeriv g f z‖ ≤ M := by
  have hO : IsOpen (Ω[B]) := isOpen_univ.prod hB
  have hbd : ∀ᵐ z ∂μ[B], ‖timeLineOutwardContDeriv g f z‖ ≤ M := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    have hlen := length_timeLineOutwardContWord g
    exact (norm_timeLineOutwardContWordDeriv_le hO hf _ (by omega) hz).trans
      (hM _ (by omega) z hz)
  have hcont : ContinuousOn (timeLineOutwardContDeriv g f) (Ω[B]) := by
    have h := contDiffOn_timeLineOutwardContWordDeriv (m := 0) hO (timeLineOutwardContWord g)
      (f := f) (hf.of_le (by
        rw [length_timeLineOutwardContWord]
        exact_mod_cast (show 0 + ∑ j, g j ≤ k + 1 by omega)))
    exact h.continuousOn
  refine ⟨?_, hbd⟩
  refine MemLp.of_le_mul (c := M) (Lp.memLp (timeLineOutwardContEntry U b))
    ((hcont.aestronglyMeasurable hO.measurableSet).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hbd] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

private theorem coeFn_mulTerm (hB : IsOpen B) (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) {m : σ →₀ ℕ} (hm : ∑ j, leftPart m j ≤ k) :
    mulTerm f U m =ᵐ[μ[B]] fun z ↦ timeLineOutwardContDeriv (leftPart m) f z *
      timeLineOutwardContEntry U (rightPart m) z := by
  rw [mulTerm, dite_eq_left (memLp_mulTerm hB hf hM U (b := rightPart m) hm).1]
  exact MemLp.coeFn_toLp _

private theorem norm_mulTerm_le (hB : IsOpen B) (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM0 : 0 ≤ M) (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) {m : σ →₀ ℕ} (hm : ∑ j, leftPart m j ≤ k) :
    ‖mulTerm f U m‖ ≤ M * ‖U‖ := by
  have h : ‖mulTerm f U m‖ ≤ M * ‖timeLineOutwardContEntry U (rightPart m)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_mulTerm hB hf hM U hm,
      (memLp_mulTerm hB hf hM U (b := rightPart m) hm).2] with z hz hz'
    rw [hz, norm_mul]
    exact mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (norm_timeLineOutwardContEntry_le _ _) hM0)

private theorem acousticSegmentIBP_entry (U : AcousticSegmentJet k univ B)
    (hU : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[B]) i (U a) (U b))
    (b : Fin 4 → ℕ) (i : Fin 4) (hb : ∑ j, b j < k) :
    AcousticSegmentIBP (Ω[B]) i (timeLineOutwardContEntry U b)
      (timeLineOutwardContEntry U (b + Pi.single i 1)) := by
  have hsum : ∑ j, (b + Pi.single i 1 : Fin 4 → ℕ) j = (∑ j, b j) + 1 := by
    simp [Finset.sum_add_distrib]
  rw [timeLineOutwardContEntry, timeLineOutwardContEntry, dite_eq_left hb.le,
    dite_eq_left (show ∑ j, (b + Pi.single i 1 : Fin 4 → ℕ) j ≤ k by omega)]
  refine hU _ _ i fun j ↦ ?_
  change (b + Pi.single i 1 : Fin 4 → ℕ) j = b j + if j = i then 1 else 0
  rw [Pi.add_apply, Pi.single_apply]

/-- The weak-derivative identity for one product term. -/
private theorem acousticSegmentIBP_mulTerm (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B)
    (hU : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[B]) i (U a) (U b))
    (m : σ →₀ ℕ) (i : Fin 4) (hm : (∑ j, leftPart m j) + ∑ j, rightPart m j < k) :
    AcousticSegmentIBP (Ω[B]) i (mulTerm f U m)
      (mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) +
        mulTerm f U (Finsupp.single (Sum.inr i) 1 + m)) := by
  have hO : IsOpen (Ω[B]) := isOpen_univ.prod hB
  set g := leftPart m
  set b := rightPart m
  have hg : ∑ j, g j < k := by omega
  have hb : ∑ j, b j < k := by omega
  have hg' : ∑ j, (g + Pi.single i 1 : Fin 4 → ℕ) j ≤ k := by
    rw [show ∑ j, (g + Pi.single i 1 : Fin 4 → ℕ) j = (∑ j, g j) + 1 by
      simp [Finset.sum_add_distrib]]
    omega
  set A := timeLineOutwardContDeriv g f with hAdef
  set A' := timeLineOutwardContDeriv (g + Pi.single i 1) f with hA'def
  set u := timeLineOutwardContEntry U b
  set v := timeLineOutwardContEntry U (b + Pi.single i 1)
  have huv : AcousticSegmentIBP (Ω[B]) i u v := acousticSegmentIBP_entry U hU b i hb
  have hAC : ContDiffOn ℝ 1 A (Ω[B]) := by
    have h := contDiffOn_timeLineOutwardContWordDeriv (m := 1) hO (timeLineOutwardContWord g)
      (f := f) (hf.of_le (by
        rw [length_timeLineOutwardContWord]
        exact_mod_cast (show 1 + ∑ j, g j ≤ k + 1 by omega)))
    exact_mod_cast h
  have hL₁ : leftPart (Finsupp.single (Sum.inl i) 1 + m) = g + Pi.single i 1 := by
    rw [leftPart_add, leftPart_single_inl, add_comm]
  have hR₁ : rightPart (Finsupp.single (Sum.inl i) 1 + m) = b := by
    rw [rightPart_add, rightPart_single_inl, zero_add]
  have hL₂ : leftPart (Finsupp.single (Sum.inr i) 1 + m) = g := by
    rw [leftPart_add, leftPart_single_inr, zero_add]
  have hR₂ : rightPart (Finsupp.single (Sum.inr i) 1 + m) = b + Pi.single i 1 := by
    rw [rightPart_add, rightPart_single_inr, add_comm]
  have h₀ := coeFn_mulTerm hB hf hM U (m := m) hg.le
  have h₁ := coeFn_mulTerm hB hf hM U (m := Finsupp.single (Sum.inl i) 1 + m)
    (by rw [hL₁]; exact hg')
  have h₂ := coeFn_mulTerm hB hf hM U (m := Finsupp.single (Sum.inr i) 1 + m)
    (by rw [hL₂]; exact hg.le)
  rw [hL₁, hR₁] at h₁
  rw [hL₂, hR₂] at h₂
  intro φ hφ hc hs
  have hAφ : ContDiff ℝ 1 (fun z ↦ A z * φ z) := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Ω[B]
    · exact (hAC.contDiffAt (hO.mem_nhds hz)).mul (hφ.of_le (by simp)).contDiffAt
    · have h0 : (fun z ↦ A z * φ z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h ↦ hz (hs h))]
          with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hcA : HasCompactSupport (fun z ↦ A z * φ z) := hc.mul_left
  have hsA : tsupport (fun z ↦ A z * φ z) ⊆ Ω[B] :=
    (tsupport_mul_subset_right).trans hs
  have key := acousticSegmentIBP_of_contDiff_one hO huv hAφ hcA hsA
  have hprod : ∀ z ∈ Ω[B], spacetimeBasisPartial i (fun z ↦ A z * φ z) z =
      A z * spacetimeBasisPartial i φ z + φ z * A' z := by
    intro z hz
    have hdA : DifferentiableAt ℝ A z :=
      (hAC.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have hdφ : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
    have hA'z : spacetimeBasisPartial i A z = A' z :=
      eqOn_partial_timeLineOutwardContDeriv hO hf g i (by omega) hz
    change fderiv ℝ (A * φ) z (spacetimeBasisDirection i) = _
    rw [fderiv_mul hdA hdφ, ← hA'z]
    rfl
  -- integrability of the three pairings
  have hint (w : ST → ℝ) (hw : MemLp w 2 (μ[B])) (ψ : ST → ℝ) (hψ : Continuous ψ)
      (hψc : HasCompactSupport ψ) : Integrable (fun z ↦ w z * ψ z) (μ[B]) :=
    MemLp.integrable_mul (p := 2) (q := 2) hw (hψ.memLp_of_hasCompactSupport hψc)
  have hdφc : Continuous (spacetimeBasisPartial i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport (spacetimeBasisPartial i φ) := hc.fderiv_apply ℝ _
  have hI₀ : Integrable (fun z ↦ mulTerm f U m z * spacetimeBasisPartial i φ z) (μ[B]) :=
    hint _ (Lp.memLp _) _ hdφc hdφs
  have hI₁ : Integrable (fun z ↦ mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) z * φ z)
      (μ[B]) := hint _ (Lp.memLp _) _ hφ.continuous hc
  have hI₂ : Integrable (fun z ↦ mulTerm f U (Finsupp.single (Sum.inr i) 1 + m) z * φ z)
      (μ[B]) := hint _ (Lp.memLp _) _ hφ.continuous hc
  have hsum : (∫ z, (mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) +
        mulTerm f U (Finsupp.single (Sum.inr i) 1 + m) : Lp ℝ 2 (μ[B])) z * φ z ∂μ[B]) =
      (∫ z, mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) z * φ z ∂μ[B]) +
        ∫ z, mulTerm f U (Finsupp.single (Sum.inr i) 1 + m) z * φ z ∂μ[B] := by
    rw [← integral_add hI₁ hI₂]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (mulTerm f U (Finsupp.single (Sum.inl i) 1 + m))
      (mulTerm f U (Finsupp.single (Sum.inr i) 1 + m))] with z hz
    rw [hz, Pi.add_apply, add_mul]
  have hleft : (∫ z, u z * spacetimeBasisPartial i (fun z ↦ A z * φ z) z ∂μ[B]) =
      (∫ z, mulTerm f U m z * spacetimeBasisPartial i φ z ∂μ[B]) +
        ∫ z, mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) z * φ z ∂μ[B] := by
    rw [← integral_add hI₀ hI₁]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hO.measurableSet, h₀, h₁] with z hz hz₀ hz₁
    rw [hprod z hz, hz₀, hz₁]
    ring
  have hright : (∫ z, v z * (A z * φ z) ∂μ[B]) =
      ∫ z, mulTerm f U (Finsupp.single (Sum.inr i) 1 + m) z * φ z ∂μ[B] := by
    refine integral_congr_ae ?_
    filter_upwards [h₂] with z hz
    rw [hz]
    ring
  rw [hleft, hright] at key
  rw [hsum]
  linarith

/-- Weak-derivative identities of the product jet. -/
theorem acousticSegmentIBP_timeLineOutwardContMulJet (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B)
    (hU : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[B]) i (U a) (U b))
    (a a' : AcousticMultiIndex k) (i : Fin 4) (h : a.IsSuccessor a' i) :
    AcousticSegmentIBP (Ω[B]) i (timeLineOutwardContMulJet f U a)
      (timeLineOutwardContMulJet f U a') := by
  set n : Fin 4 → ℕ := fun j ↦ (a.val j : ℕ) with hn
  have hn' : (fun j ↦ (a'.val j : ℕ)) = n + Pi.single i 1 := by
    funext j
    rw [Pi.add_apply, Pi.single_apply]
    exact h j
  have hlt : ∑ j, n j < k := by
    have h1 : ∑ j, (n + Pi.single i 1 : Fin 4 → ℕ) j ≤ k := hn' ▸ a'.property
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true] at h1
    omega
  intro φ hφ hc hs
  change (∫ z, mulEval f U (leibnizPoly n) z * spacetimeBasisPartial i φ z ∂μ[B]) =
    -∫ z, mulEval f U (leibnizPoly fun j ↦ (a'.val j : ℕ)) z * φ z ∂μ[B]
  rw [hn', leibnizPoly_succ]
  have hstep : mulEval f U
      ((MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)) * leibnizPoly n) =
      ∑ m ∈ (leibnizPoly n).support, (leibnizPoly n).coeff m •
        (mulTerm f U (Finsupp.single (Sum.inl i) 1 + m) +
          mulTerm f U (Finsupp.single (Sum.inr i) 1 + m)) := by
    conv_lhs => rw [(leibnizPoly n).as_sum]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have e (s : σ) : MvPolynomial.X s * MvPolynomial.monomial m ((leibnizPoly n).coeff m) =
        (leibnizPoly n).coeff m • MvPolynomial.monomial (Finsupp.single s 1 + m) (1 : ℝ) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [add_mul, e, e, map_add, map_smul, map_smul, mulEval_monomial, mulEval_monomial,
      smul_add]
  rw [hstep, mulEval_eq_sum]
  -- linearity of the identity in the pair
  have hdφc : Continuous (spacetimeBasisPartial i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφm : MemLp (spacetimeBasisPartial i φ) 2 (μ[B]) :=
    hdφc.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have hφm : MemLp φ 2 (μ[B]) := hφ.continuous.memLp_of_hasCompactSupport hc
  have pair (w : Lp ℝ 2 (μ[B])) (ψ : ST → ℝ) (hψ : MemLp ψ 2 (μ[B])) :
      (∫ z, w z * ψ z ∂μ[B]) = inner ℝ (hψ.toLp ψ) w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with z hz
    rw [hz]
    rfl
  rw [pair _ _ hdφm, pair _ _ hφm, inner_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg := sum_parts_of_mem_support hm
  have key := acousticSegmentIBP_mulTerm hB hf hM U hU m i (by omega) φ hφ hc hs
  rw [pair _ _ hdφm, pair _ _ hφm] at key
  rw [real_inner_smul_right, real_inner_smul_right, key, mul_neg]

/-- The constant in the product estimate, depending on the order only. -/
def timeLineOutwardContMulConstant (k : ℕ) : ℝ :=
  ∑ a : AcousticMultiIndex k, ∑ m ∈ (leibnizPoly fun j ↦ (a.val j : ℕ)).support,
    ‖(leibnizPoly fun j ↦ (a.val j : ℕ)).coeff m‖

theorem timeLineOutwardContMulConstant_nonneg (k : ℕ) :
    0 ≤ timeLineOutwardContMulConstant k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The product estimate: the norm of the product jet is bounded by
`timeLineOutwardContMulConstant k * M * ‖U‖`, where the order-dependent factor
`timeLineOutwardContMulConstant k` (the sum of the absolute values of the Leibniz
coefficients) is not 1 in general, for example at `k = 1`. -/
theorem norm_timeLineOutwardContMulJet_le (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B])) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) :
    ‖timeLineOutwardContMulJet f U‖ ≤ timeLineOutwardContMulConstant k * M * ‖U‖ := by
  have hsum : ‖timeLineOutwardContMulJet f U‖ ≤ ∑ a, ‖timeLineOutwardContMulJet f U a‖ := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  refine hsum.trans ?_
  rw [timeLineOutwardContMulConstant, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  change ‖mulEval f U (leibnizPoly _)‖ ≤ _
  rw [mulEval_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (norm_mulTerm_le hB hf hM0 hM U ?_) (norm_nonneg _)
  have hdeg := sum_parts_of_mem_support hm
  have := a.property
  omega

/-- The product jet vanishes where the coefficient vanishes on an open set. -/
theorem timeLineOutwardContMulJet_eq_zero_ae (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) {N : Set ST} (hN : IsOpen N) (h0 : EqOn f 0 N)
    (a : AcousticMultiIndex k) :
    ∀ᵐ z ∂μ[B], z ∈ N → timeLineOutwardContMulJet f U a z = 0 := by
  set P := leibnizPoly fun j ↦ (a.val j : ℕ) with hP
  have hdeg (m : σ →₀ ℕ) (hm : m ∈ P.support) : ∑ j, leftPart m j ≤ k := by
    have h1 := sum_parts_of_mem_support hm
    have h2 := a.property
    omega
  have hsum : timeLineOutwardContMulJet f U a =
      ∑ m ∈ P.support, P.coeff m • mulTerm f U m := mulEval_eq_sum f U P
  have hzero : ∀ m ∈ P.support, ∀ᵐ z ∂μ[B], z ∈ N →
      (P.coeff m • mulTerm f U m : Lp ℝ 2 (μ[B])) z = 0 := by
    intro m hm
    have hD : EqOn (timeLineOutwardContDeriv (leftPart m) f) 0 N := by
      rcases eq_or_ne (∑ j, leftPart m j) 0 with h | h
      · have : leftPart m = 0 := by
          funext j
          exact Finset.sum_eq_zero_iff.mp h j (Finset.mem_univ j)
        rw [this, timeLineOutwardContDeriv_zero]
        exact h0
      · exact eqOn_zero_timeLineOutwardContDeriv hN h0 h
    filter_upwards [Lp.coeFn_smul (P.coeff m) (mulTerm f U m),
      coeFn_mulTerm hB hf hM U (hdeg m hm)] with z hz hz' hzN
    rw [hz, Pi.smul_apply, hz', hD hzN, Pi.zero_apply, zero_mul, smul_zero]
  have hcoe : ∀ s ⊆ P.support, ∀ᵐ z ∂μ[B], z ∈ N →
      (∑ m ∈ s, P.coeff m • mulTerm f U m : Lp ℝ 2 (μ[B])) z = 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ[B])] with z hz _
      rw [hz, Pi.zero_apply]
    | cons m s hms ih =>
      intro hsub
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (P.coeff m • mulTerm f U m)
          (∑ x ∈ s, P.coeff x • mulTerm f U x),
        hzero m (hsub (Finset.mem_cons_self _ _)),
        ih ((Finset.subset_cons hms).trans hsub)] with z h1 h2 h3 hzN
      rw [h1, Pi.add_apply, h2 hzN, h3 hzN, add_zero]
  rw [hsum]
  exact hcoe _ subset_rfl

/-- The terms of the Leibniz rule at multiindices of order at most two, as an
almost-everywhere formula. -/
private theorem coeFn_mulEval_monomials (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) {s : List (σ →₀ ℕ)}
    (hs : ∀ m ∈ s, ∑ j, leftPart m j ≤ k) :
    ((s.map (mulTerm f U)).sum : Lp ℝ 2 (μ[B])) =ᵐ[μ[B]] fun z ↦
      (s.map fun m ↦ timeLineOutwardContDeriv (leftPart m) f z *
        timeLineOutwardContEntry U (rightPart m) z).sum := by
  induction s with
  | nil => exact Lp.coeFn_zero ℝ 2 (μ[B])
  | cons m s ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (mulTerm f U m) ((s.map (mulTerm f U)).sum),
      coeFn_mulTerm hB hf hM U (hs m List.mem_cons_self),
      ih fun m' hm' ↦ hs m' (List.mem_cons_of_mem _ hm')] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]

/-- The zeroth entry of the product jet. -/
theorem timeLineOutwardContMulJet_zero_ae (hB : IsOpen B)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) :
    timeLineOutwardContMulJet f U (AcousticMultiIndex.zero k) =ᵐ[μ[B]] fun z ↦
      f z * U (AcousticMultiIndex.zero k) z := by
  have h : timeLineOutwardContMulJet f U (AcousticMultiIndex.zero k) =
      ([0].map (mulTerm f U)).sum := by
    change mulEval f U (leibnizPoly fun _ ↦ 0) = _
    rw [show leibnizPoly (fun _ ↦ 0) = MvPolynomial.monomial (0 : σ →₀ ℕ) 1 by
      simp [leibnizPoly], mulEval_monomial]
    simp
  rw [h]
  refine (coeFn_mulEval_monomials hB hf hM U (by simp [leftPart])).trans
    (Eventually.of_forall fun z ↦ ?_)
  have h0 : leftPart (0 : σ →₀ ℕ) = 0 := rfl
  have h0' : rightPart (0 : σ →₀ ℕ) = fun j ↦ ((AcousticMultiIndex.zero k).val j : ℕ) := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0,
    timeLineOutwardContDeriv_zero]
  rw [h0', timeLineOutwardContEntry_coe]

/-- A first-order entry of the product jet. -/
theorem timeLineOutwardContMulJet_first_ae (hB : IsOpen B) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) (a : AcousticMultiIndex k) (i : Fin 4)
    (ha : (fun j ↦ (a.val j : ℕ)) = Pi.single i 1) :
    timeLineOutwardContMulJet f U a =ᵐ[μ[B]] fun z ↦
      f z * U a z + timeLineOutwardContDeriv (Pi.single i 1) f z *
        U (AcousticMultiIndex.zero k) z := by
  have h : timeLineOutwardContMulJet f U a =
      ([Finsupp.single (Sum.inr i) 1, Finsupp.single (Sum.inl i) 1].map (mulTerm f U)).sum := by
    change mulEval f U (leibnizPoly fun j ↦ (a.val j : ℕ)) = _
    have e : leibnizPoly (Pi.single i 1) =
        MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) 1 +
          MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) 1 := by
      have h0 := leibnizPoly_succ 0 i
      rw [zero_add, show leibnizPoly 0 = 1 by simp [leibnizPoly], mul_one] at h0
      rw [h0, add_comm]
      rfl
    rw [ha, e, map_add, mulEval_monomial, mulEval_monomial]
    simp
  have hleft : ∑ j, (Pi.single i 1 : Fin 4 → ℕ) j ≤ k := by simpa using hk
  rw [h]
  refine (coeFn_mulEval_monomials hB hf hM U ?_).trans (Eventually.of_forall fun z ↦ ?_)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [leftPart_single_inr]; simp
    · rw [leftPart_single_inl]; exact hleft
  have h0 : (0 : Fin 4 → ℕ) = fun j ↦ ((AcousticMultiIndex.zero k).val j : ℕ) := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    leftPart_single_inr, leftPart_single_inl, rightPart_single_inr, rightPart_single_inl,
    timeLineOutwardContDeriv_zero]
  rw [← ha, h0]
  simp only [timeLineOutwardContEntry_coe]

/-- A second-order entry of the product jet. -/
theorem timeLineOutwardContMulJet_second_ae (hB : IsOpen B) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Ω[B]))
    (hM : ∀ j ≤ k, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (U : AcousticSegmentJet k univ B) (a : AcousticMultiIndex k) (i l : Fin 4)
    (ha : (fun j ↦ (a.val j : ℕ)) = Pi.single i 1 + Pi.single l 1) :
    timeLineOutwardContMulJet f U a =ᵐ[μ[B]] fun z ↦
      f z * U a z +
        timeLineOutwardContDeriv (Pi.single i 1 + Pi.single l 1) f z *
          U (AcousticMultiIndex.zero k) z +
        timeLineOutwardContDeriv (Pi.single i 1) f z *
          timeLineOutwardContEntry U (Pi.single l 1) z +
        timeLineOutwardContDeriv (Pi.single l 1) f z *
          timeLineOutwardContEntry U (Pi.single i 1) z := by
  let L (s : Fin 4) : σ →₀ ℕ := Finsupp.single (Sum.inl s) 1
  let R (s : Fin 4) : σ →₀ ℕ := Finsupp.single (Sum.inr s) 1
  have h : timeLineOutwardContMulJet f U a =
      ([R l + R i, L l + L i, L i + R l, L l + R i].map (mulTerm f U)).sum := by
    change mulEval f U (leibnizPoly fun j ↦ (a.val j : ℕ)) = _
    have e : leibnizPoly (Pi.single i 1 + Pi.single l 1) =
        (MvPolynomial.monomial (R l + R i) 1 + MvPolynomial.monomial (L l + L i) 1) +
          (MvPolynomial.monomial (L i + R l) 1 + MvPolynomial.monomial (L l + R i) 1) := by
      have h0 := leibnizPoly_succ 0 i
      rw [zero_add, show leibnizPoly 0 = 1 by simp [leibnizPoly], mul_one] at h0
      have hm (s t : σ) : (MvPolynomial.monomial (Finsupp.single s 1 + Finsupp.single t 1) (1 : ℝ))
          = MvPolynomial.X s * MvPolynomial.X t := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [leibnizPoly_succ, h0]
      simp only [L, R, hm]
      ring
    rw [ha, e, map_add, map_add, map_add]
    simp only [mulEval_monomial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_assoc]
  have hL (s : Fin 4) : leftPart (L s) = Pi.single s 1 := leftPart_single_inl s
  have hL' (s : Fin 4) : leftPart (R s) = 0 := leftPart_single_inr s
  have hR (s : Fin 4) : rightPart (R s) = Pi.single s 1 := rightPart_single_inr s
  have hR' (s : Fin 4) : rightPart (L s) = 0 := rightPart_single_inl s
  have h1 (s : Fin 4) : ∑ j, (Pi.single s 1 : Fin 4 → ℕ) j = 1 := by simp
  rw [h]
  refine (coeFn_mulEval_monomials hB hf hM U ?_).trans (Eventually.of_forall fun z ↦ ?_)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp only [leftPart_add, hL, hL', Pi.add_apply, Finset.sum_add_distrib, h1,
        Pi.zero_apply, Finset.sum_const_zero] <;> omega
  have h0 : (0 : Fin 4 → ℕ) = fun j ↦ ((AcousticMultiIndex.zero k).val j : ℕ) := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    leftPart_add, rightPart_add, hL, hL', hR, hR', zero_add, timeLineOutwardContDeriv_zero]
  have hE : timeLineOutwardContEntry U (Pi.single l 1 + Pi.single i 1) = U a := by
    rw [add_comm, ← ha, timeLineOutwardContEntry_coe]
  have hZ : timeLineOutwardContEntry U 0 = U (AcousticMultiIndex.zero k) := by
    rw [h0, timeLineOutwardContEntry_coe]
  rw [hE, hZ, add_comm (Pi.single l 1 : Fin 4 → ℕ) (Pi.single i 1)]
  ring

end Product

end NLW
