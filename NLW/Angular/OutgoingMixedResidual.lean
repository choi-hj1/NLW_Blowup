module

public import NLW.Angular.OutgoingApproximation

import NLW.Angular.InwardSignMean
import NLW.Angular.LabelComposition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed jets for the outgoing approximation

Radial displacement is measured in units of `ε`. This rescaling leaves the
slow and torus coordinates unchanged and makes the free-wave estimates uniform
as the radial oscillations accelerate.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- Scaled radius, slow position, and common angular coordinates. -/
abbrev OutgoingJetPoint := ℝ × (ℝ × ℝ) × (ℝ × ℝ)

/-- Domain of scaled coordinates on the left of the matching radius. -/
@[expose] def outgoingJetDomain (ε κ : ℝ) : Set OutgoingJetPoint :=
  {x | κ + ε * x.1 < 1}

/-- The strict outgoing branch is open in the scaled coordinates. -/
theorem isOpen_outgoingJetDomain (ε κ : ℝ) : IsOpen (outgoingJetDomain ε κ) :=
  isOpen_lt (by fun_prop : Continuous (fun x : OutgoingJetPoint => κ + ε * x.1))
    continuous_const

private theorem convex_outgoingJetDomain (ε κ : ℝ) : Convex ℝ (outgoingJetDomain ε κ) := by
  intro x hx y hy a b ha hb hab
  change κ + ε * x.1 < 1 at hx
  change κ + ε * y.1 < 1 at hy
  change κ + ε * (a * x.1 + b * y.1) < 1
  have he : κ + ε * (a * x.1 + b * y.1) =
      a * (κ + ε * x.1) + b * (κ + ε * y.1) := by
    linear_combination -κ * hab
  rw [he]
  exact (show a * (κ + ε * x.1) + b * (κ + ε * y.1) < a + b by
    by_cases h : 0 < a
    · exact add_lt_add_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left hx h)
        (by simpa using mul_le_mul_of_nonneg_left hy.le hb)
    · have h' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hx.le ha)
        (by simpa using mul_lt_mul_of_pos_left hy h')).trans_le hab.le

private noncomputable def outgoingJetAngle (m : OutgoingLabel) : OutgoingJetPoint →L[ℝ] ℝ :=
  let L := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  (m.val.1 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L +
    (m.val.2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L

private theorem norm_outgoingJetAngle_le (m : OutgoingLabel) :
    ‖outgoingJetAngle m‖ ≤ quadHeight m.val := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold quadHeight; positivity)
  intro x
  change |(m.val.1 : ℝ) * x.2.2.1 + (m.val.2 : ℝ) * x.2.2.2| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ : |x.2.2.1| ≤ ‖x‖ :=
    (norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  have h₂ : |x.2.2.2| ≤ ‖x‖ :=
    (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  unfold quadHeight
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul (by linarith [abs_nonneg (m.val.2 : ℝ)]) h₂ (abs_nonneg _) (by positivity))

private theorem continuous_outgoingTraceRoot (P Λ : ℕ) (m : OutgoingLabel) :
    Continuous (outgoingTraceRoot P Λ m) := by
  unfold outgoingTraceRoot outgoingRoot outgoingDiscriminant
  by_cases h : quadValue m.val / (P : ℝ) = 0
  · simpa only [h, mul_zero, zero_mul, div_zero] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · apply continuous_const.div _ (fun t => ?_)
    · fun_prop
    · exact mul_ne_zero (mul_ne_zero two_ne_zero h)
        (ne_of_gt (by positivity))

private noncomputable def outgoingRadialPhase (P Λ : ℕ) (m : OutgoingLabel)
    (ε κ x : ℝ) : ℝ :=
  (∫ t in (1 : ℝ)..κ + ε * x, outgoingTraceRoot P Λ m t) / ε

private theorem deriv_outgoingRadialPhase {P Λ : ℕ} (m : OutgoingLabel)
    {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ) :
    deriv (outgoingRadialPhase P Λ m ε κ) =
      fun x => outgoingTraceRoot P Λ m (κ + ε * x) := by
  funext x
  have h := (((continuous_outgoingTraceRoot P Λ m).integral_hasStrictDerivAt 1
    (κ + ε * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul ε |>.const_add κ)).div_const ε
  have he : outgoingTraceRoot P Λ m (κ + ε * x) * (ε * 1) / ε =
      outgoingTraceRoot P Λ m (κ + ε * x) := by field_simp
  change deriv (fun v : ℝ => (∫ t in (1 : ℝ)..κ + ε * v,
    outgoingTraceRoot P Λ m t) / ε) x = _
  simpa only [Function.comp_apply, id, he] using h.deriv

private theorem contDiffOn_outgoingRadialPhase {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (m : OutgoingLabel) {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ) :
    ContDiffOn ℝ ∞ (outgoingRadialPhase P Λ m ε κ) {x | κ + ε * x < 1} := by
  have ho : IsOpen {x : ℝ | κ + ε * x < 1} :=
    isOpen_lt (by fun_prop : Continuous (fun x : ℝ => κ + ε * x)) continuous_const
  apply (contDiffOn_infty_iff_deriv_of_isOpen ho).2
  constructor
  · intro x _
    have h := (((continuous_outgoingTraceRoot P Λ m).integral_hasStrictDerivAt 1
      (κ + ε * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul ε |>.const_add κ)).div_const ε
    change DifferentiableWithinAt ℝ (fun v : ℝ => (∫ t in (1 : ℝ)..κ + ε * v,
      outgoingTraceRoot P Λ m t) / ε) _ x
    simpa only [Function.comp_apply, id] using
      h.differentiableAt.differentiableWithinAt
  · rw [deriv_outgoingRadialPhase m hε κ]
    intro x hx
    have h := contDiffAt_outgoing_root_lattice hP Λ m.property (le_of_lt hx) (j := ∞)
    exact (h.fun_comp (f := fun v : ℝ => κ + ε * v) x (by fun_prop)).contDiffWithinAt

private theorem norm_iteratedFDeriv_character (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) t‖ = 1 := by
  let f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)
  have hd (s : ℝ) : HasDerivAt f (f s * Complex.I) s := by
    simpa only [f, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const Complex.I).cexp
  have hj (k : ℕ) : iteratedDeriv k f = fun s => Complex.I ^ k * f s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      rw [((hd s).const_mul (Complex.I ^ k)).deriv, pow_succ]
      ring
  change ‖iteratedFDeriv ℝ n f t‖ = 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hj, Complex.norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]
  exact Complex.norm_exp_ofReal_mul_I t


private theorem norm_iteratedFDeriv_comp_clm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {f : F → G} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : L x ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hpre hx,
    L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen n hU hx]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

private theorem norm_iteratedFDeriv_clm_pos_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n + 1) L x‖ ≤ ‖L‖ := by
  cases n with
  | zero => rw [norm_iteratedFDeriv_one, L.fderiv]
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem abs_iteratedDeriv_outgoingRadialPhase_le {P : ℕ} (hP : 0 < P) (Λ n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (m : OutgoingLabel) (ε κ x : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      κ + ε * x < 1 →
      |iteratedDeriv (n + 1) (outgoingRadialPhase P Λ m ε κ) x| ≤
        C * (1 + quadHeight m.val) ^ (4 * n + 3) := by
  obtain ⟨C, hC, hroot⟩ := abs_iteratedDeriv_outgoing_trace_root_le P Λ n
  refine ⟨C, hC, fun m ε κ x hε hε₁ hx => ?_⟩
  rw [iteratedDeriv_succ', deriv_outgoingRadialPhase m hε κ]
  let f := outgoingTraceRoot P Λ m
  let L : ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    simpa [L, norm_smul, Real.norm_eq_abs] using hε₁
  let U : Set ℝ := {t | t + κ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_id.add continuous_const) continuous_const
  have hmem : L x ∈ U := by simpa [U, L, add_comm] using hx
  have hf : ContDiffOn ℝ ∞ (fun t => f (t + κ)) U := by
    intro t ht
    have ht' : t + κ ≤ 1 := le_of_lt ht
    have hf' : ContDiffAt ℝ ∞ f (t + κ) :=
      contDiffAt_outgoing_root_lattice hP Λ m.property ht'
    exact (hf'.fun_comp (f := fun s : ℝ => s + κ) t (by fun_prop)).contDiffWithinAt
  have hb := norm_iteratedFDeriv_comp_clm_le L hU hf hmem n
  rw [iteratedFDeriv_comp_add_right] at hb
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have he : L x + κ = κ + ε * x := by change ε * x + κ = _; ring
  rw [he] at hb
  change |iteratedDeriv n (fun t => f (κ + ε * t)) x| ≤ _
  have he' : (fun t => f (κ + ε * t)) = (fun t => f (t + κ)) ∘ L := by
    funext t
    change f (κ + ε * t) = f (ε * t + κ)
    rw [add_comm κ]
  rw [he']
  exact hb.trans ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    (hroot m _ hx.le))

/-- The actual outgoing free character in scaled radial coordinates has
polynomially bounded mixed jets, uniformly in the base radius, angles, and scale. -/
theorem exists_norm_iteratedFDeriv_outgoing_trace_mode_scaled_le
    {P : ℕ} (hP : 0 < P) (Λ n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (m : OutgoingLabel) (ε κ : ℝ) (x : OutgoingJetPoint),
      ε ≠ 0 → |ε| ≤ 1 → x ∈ outgoingJetDomain ε κ →
      ‖iteratedFDeriv ℝ n (fun p : OutgoingJetPoint =>
        outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2) x‖ ≤
        C * (1 + quadHeight m.val) ^ ((4 * n + 3) * n) := by
  choose A hA hroot using abs_iteratedDeriv_outgoingRadialPhase_le hP Λ
  let D := 1 + ∑ j ∈ Finset.range n, A j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA j)
  refine ⟨(n.factorial : ℝ) * D ^ n, by positivity, ?_⟩
  intro m ε κ x hε hε₁ hx
  let U := outgoingJetDomain ε κ
  have hU := isOpen_outgoingJetDomain ε κ
  let φ := outgoingRadialPhase P Λ m ε κ
  let L := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let S : Set ℝ := {t | κ + ε * t < 1}
  have hS : IsOpen S := isOpen_lt
    (by fun_prop : Continuous (fun t : ℝ => κ + ε * t)) continuous_const
  have hφ : ContDiffOn ℝ ∞ φ S := contDiffOn_outgoingRadialPhase hP Λ m hε κ
  have hφL : ContDiffOn ℝ ∞ (φ ∘ L) U := hφ.comp L.contDiff.contDiffOn (fun _ ht => ht)
  let phase := fun p => outgoingJetAngle m p - (φ ∘ L) p
  have hp : ContDiffOn ℝ ∞ phase U :=
    (outgoingJetAngle m).contDiff.contDiffOn.sub hφL
  let w := 1 + quadHeight m.val
  have hw : 1 ≤ w := le_add_of_nonneg_right (by unfold quadHeight; positivity)
  let χ := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)
  have hχ : ContDiff ℝ ∞ χ := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  change ‖iteratedFDeriv ℝ n (χ ∘ phase) x‖ ≤ _
  have hb := norm_iteratedFDerivWithin_comp_le hχ.contDiffOn hp (n := n) (by simp)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hx (C := 1) (D := D * w ^ (4 * n + 3))
  rw [iteratedFDerivWithin_of_isOpen n hU hx] at hb
  refine (hb (fun i _ => by rw [iteratedFDerivWithin_univ]; exact (norm_iteratedFDeriv_character i _).le)
    ?_).trans_eq ?_
  · intro i hi hi'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
    have hR := norm_iteratedFDeriv_comp_clm_le L hS hφ (show L x ∈ S from hx) (j + 1)
    have ha : A j ≤ ∑ k ∈ Finset.range n, A k :=
      Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (by omega))
    have hexp : 4 * j + 3 ≤ 4 * n + 3 := by omega
    have hφb : ‖iteratedFDeriv ℝ (j + 1) (φ ∘ L) x‖ ≤ A j * w ^ (4 * n + 3) := by
      refine hR.trans ((mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hL)).trans ?_)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (hroot j m ε κ x.1 hε hε₁ hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hexp) (hA j))
    have hW : w ≤ w ^ (4 * n + 3) := by
      simpa only [pow_one] using pow_le_pow_right₀ hw (show 1 ≤ 4 * n + 3 by omega)
    rw [iteratedFDerivWithin_of_isOpen _ hU hx]
    change ‖iteratedFDeriv ℝ (j + 1) (fun p => outgoingJetAngle m p - (φ ∘ L) p) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply (outgoingJetAngle m).contDiff.contDiffAt
      (((hφL.contDiffAt (hU.mem_nhds hx)).of_le (by simp)))]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (j + 1) (outgoingJetAngle m) x‖ +
          ‖iteratedFDeriv ℝ (j + 1) (φ ∘ L) x‖ := norm_sub_le _ _
      _ ≤ w ^ (4 * n + 3) + A j * w ^ (4 * n + 3) :=
        add_le_add ((norm_iteratedFDeriv_clm_pos_le _ _ _).trans
          ((norm_outgoingJetAngle_le m).trans ((le_add_of_nonneg_left zero_le_one).trans hW))) hφb
      _ = (1 + A j) * w ^ (4 * n + 3) := by ring
      _ ≤ D * w ^ (4 * n + 3) := mul_le_mul_of_nonneg_right (add_le_add_right ha _) (by positivity)
      _ ≤ (D * w ^ (4 * n + 3)) ^ (j + 1) := by
        have hk : 1 ≤ D * w ^ (4 * n + 3) := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hw)
        simpa only [pow_one] using pow_le_pow_right₀ hk (Nat.succ_le_succ (Nat.zero_le j))
  · rw [mul_one, mul_pow, ← pow_mul, mul_assoc]

private theorem iteratedFDerivWithin_outgoing_tsum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) {g : ι → E → ℂ} (hg : ∀ q, ContDiffOn ℝ ∞ (g q) s)
    {U : ℕ → ι → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n q z, z ∈ s → ‖iteratedFDerivWithin ℝ n (g q) s z‖ ≤ U n q) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑' q, g q z) s ∧
      ∀ n z, z ∈ s → iteratedFDerivWithin ℝ n (fun w ↦ ∑' q, g q w) s z =
        ∑' q, iteratedFDerivWithin ℝ n (g q) s z := by
  let P (q : ι) := ftaylorSeriesWithin ℝ (g q) s
  have hP (q : ι) : HasFTaylorSeriesUpToOn ∞ (g q) (P q) s :=
    (hg q).ftaylorSeriesWithin hu
  have habs (n : ℕ) (z : E) (hz : z ∈ s) : Summable (fun q ↦ ‖P q z n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ hb n q z hz)
  let T : E → FormalMultilinearSeries ℝ E ℂ := fun z n ↦ ∑' q, P q z n
  have hT : HasFTaylorSeriesUpToOn ∞ (fun z ↦ ∑' q, g q z) T s := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      let L := (continuousMultilinearCurryFin0 ℝ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      change L (∑' q, P q z 0) = _
      rw [L.map_tsum (habs 0 z hz).of_norm]
      exact tsum_congr fun q ↦ (hP q).zero_eq z hz
    · intro n hn z hz
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ
      let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
      change HasFDerivWithinAt (fun w ↦ ∑' q, P q w n) (L' (∑' q, P q z (n + 1))) s z
      rw [L'.map_tsum (habs (n + 1) z hz).of_norm]
      exact hasFDerivWithinAt_tsum_of_convex hs (hU (n + 1))
        (fun q w hw ↦ (hP q).fderivWithin n hn w hw)
        (fun q w hw ↦ (L.norm_map _).trans_le (hb (n + 1) q w hw)) (habs n) hz
    · intro n hn
      exact continuousOn_tsum (fun q ↦ (hP q).cont n hn) (hU n) (hb n)
  exact ⟨hT.contDiffOn, fun n z hz ↦ hT.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by simp) hu hz |>.symm⟩

private theorem exists_norm_iteratedFDeriv_outgoing_weighted_mode_sum_le
    {ι : Type*} {W : ℝ → ℝ → OutgoingLabel → OutgoingJetPoint → ℂ}
    (hW : ∀ ε κ m, ε ≠ 0 → ContDiffOn ℝ ∞ (W ε κ m) (outgoingJetDomain ε κ))
    {d : ℕ → ℕ} {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i)
    (hmode : ∀ n m ε κ x, ε ≠ 0 → |ε| ≤ 1 → x ∈ outgoingJetDomain ε κ →
      ‖iteratedFDeriv ℝ n (W ε κ m) x‖ ≤ A n * (1 + quadHeight m.val) ^ d n)
    {c : ι → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      let F := fun p : OutgoingJetPoint => ∑' m, W ε κ m p * c a p.2.1 m
      ContDiffOn ℝ ∞ F (outgoingJetDomain ε κ) ∧
        ∀ x ∈ outgoingJetDomain ε κ, ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  intro n
  let V := fun j m => ∑ i ∈ Finset.range (j + 1),
    ((j.choose i : ℝ) * A i) * M (j - i) (d i) m
  have hV (j : ℕ) : Summable (V j) :=
    summable_sum (fun i _ => (hM (j - i) (d i)).mul_left _)
  refine ⟨∑' m, V n m, tsum_nonneg (fun m => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hM₀ _ _ _)), ?_⟩
  intro a ε κ hε hε₁ F
  let U := outgoingJetDomain ε κ
  have hU : IsOpen U := isOpen_outgoingJetDomain ε κ
  let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  let coeff := fun m (p : OutgoingJetPoint) => c a (L p) m
  have ha (m) : ContDiff ℝ ∞ (coeff m) := (hc a m).comp L.contDiff
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
        (ContinuousLinearMap.norm_fst_le ..))
  have haJet (j : ℕ) (m : OutgoingLabel) (x : OutgoingJetPoint) :
      ‖iteratedFDeriv ℝ j (coeff m) x‖ ≤
        ‖iteratedFDeriv ℝ j (fun y => c a y m) (L x)‖ := by
    have ht := norm_iteratedFDeriv_comp_clm_le L isOpen_univ (hc a m).contDiffOn
      (mem_univ (L x)) j
    exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))
  have hjet (j : ℕ) (m : OutgoingLabel) (x : OutgoingJetPoint) (hx : x ∈ U) :
      ‖iteratedFDerivWithin ℝ j (fun p => W ε κ m p * coeff m p) U x‖ ≤ V j m := by
    refine (norm_iteratedFDerivWithin_mul_le (hW ε κ m hε) (ha m).contDiffOn hU.uniqueDiffOn hx
      (n := j) (by simp)).trans ?_
    simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_outgoingJetDomain ε κ)
      (show x ∈ outgoingJetDomain ε κ from hx), V]
    apply Finset.sum_le_sum
    intro i _
    let w := 1 + quadHeight m.val
    have hw : 0 ≤ w := by unfold w quadHeight; positivity
    calc
      _ ≤ (j.choose i : ℝ) * (A i * w ^ d i) *
          ‖iteratedFDeriv ℝ (j - i) (fun y => c a y m) (L x)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hmode i m ε κ x hε hε₁ hx)
          (Nat.cast_nonneg _)) (haJet _ _ _) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg hw _)))
      _ = ((j.choose i : ℝ) * A i) *
          (w ^ d i * ‖iteratedFDeriv ℝ (j - i) (fun y => c a y m) (L x)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb a _ _ _ _) (mul_nonneg (Nat.cast_nonneg _) (hA i))
  obtain ⟨hsmooth, hsum⟩ := iteratedFDerivWithin_outgoing_tsum
    (convex_outgoingJetDomain ε κ) hU.uniqueDiffOn
    (fun m => (hW ε κ m hε).mul (ha m).contDiffOn) hV hjet
  refine ⟨hsmooth, fun x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  change ‖iteratedFDerivWithin ℝ n (fun p => ∑' m, W ε κ m p * coeff m p) U x‖ ≤ _
  rw [hsum n x hx]
  have hs := (hV n).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hjet n m x hx)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun m => hjet n m x hx) (hV n))

private theorem contDiffOn_outgoing_trace_mode_scaled {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (ε κ : ℝ) (m : OutgoingLabel) (hε : ε ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint =>
      outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2) (outgoingJetDomain ε κ) := by
  let U := outgoingJetDomain ε κ
  let φ := outgoingRadialPhase P Λ m ε κ
  have hs : ContDiffOn ℝ ∞ (fun p : OutgoingJetPoint => φ p.1) U :=
    (contDiffOn_outgoingRadialPhase hP Λ m hε κ).comp contDiff_fst.contDiffOn
      (fun _ ht => ht)
  have hp : ContDiffOn ℝ ∞ (fun p => outgoingJetAngle m p - φ p.1) U :=
    (outgoingJetAngle m).contDiff.contDiffOn.sub hs
  exact (Complex.ofRealCLM.contDiff.contDiffOn.comp hp (mapsTo_univ _ _) |>.mul
    contDiffOn_const).cexp

/-- The evaluated free trace series has bounded mixed jets whenever the slow
coefficient jets have summable polynomial moments. The constants are uniform
in the base radius, the actual angles, and the nonzero radial scale. -/
theorem exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le
    {ι : Type*} {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {c : ι → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      let F := fun p : OutgoingJetPoint => outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c a p.2.1)
      ContDiffOn ℝ ∞ F (outgoingJetDomain ε κ) ∧
        ∀ x ∈ outgoingJetDomain ε κ, ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  choose A hA hmode using exists_norm_iteratedFDeriv_outgoing_trace_mode_scaled_le hP Λ
  exact exists_norm_iteratedFDeriv_outgoing_weighted_mode_sum_le
    (contDiffOn_outgoing_trace_mode_scaled hP Λ) hA hmode hc hM hM₀ hb

/-- Mixed slow and angular bounds for a potential trace yield summable
majorants for every polynomial moment of its canonical nonzero coefficients. -/
theorem outgoing_potential_trace_coeff_jet_majorant
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper₁ : ∀ y t, Function.Periodic (fun s => F (y, s, t)) (2 * Real.pi))
    (hper₂ : ∀ y s, Function.Periodic (fun t => F (y, s, t)) (2 * Real.pi))
    (j d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y, ∀ r ∈ ({0, d + 8} : Set ℕ), ∀ u ∈ ({0, d + 8} : Set ℕ),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ v : Fin j → ℝ × ℝ,
        ‖torusTiltAngularJet r u
          (fun α => iteratedFDeriv ℝ j (fun z => (F (z, α) : ℂ)) y v) θ‖ ≤
          B * ∏ i, ‖v i‖) :
    let C := (2 : ℝ) ^ (3 * (d + 8)) * B
    let M := fun m : OutgoingLabel => C * (1 + quadHeight m.val)⁻¹ ^ 8
    Summable M ∧ ∀ (m : OutgoingLabel) y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => outgoingPotentialTraceCoeff (fun θ => F (z, θ)) m) y‖ ≤ M m := by
  intro C M
  let J : OutgoingLabel → WaveLattice := fun m => (m.val, 0)
  have hJ : Function.Injective J := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have hw (m : OutgoingLabel) : latticeWeight (J m) = 1 + quadHeight m.val := by
    simp only [latticeWeight, J, quad_height_zero, add_zero]
  have hs : Summable (fun m : OutgoingLabel => (1 + quadHeight m.val)⁻¹ ^ 8) := by
    simpa only [Function.comp_def, hw] using summable_inv_lattice_weight_pow_eight.comp_injective hJ
  refine ⟨hs.mul_left C, fun m y => ?_⟩
  let G := fun p => (F p : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  have hc := weighted_iteratedFDeriv_torusTiltLatticeCoeff_le (F := G) hG
    (fun y t s => congrArg Complex.ofReal (hper₁ y t s))
    (fun y s t => congrArg Complex.ofReal (hper₂ y s t)) j (d + 8) y hB (hb y) (J m)
  have hc' : (1 + quadHeight m.val) ^ (d + 8) *
      ‖iteratedFDeriv ℝ j (fun z => outgoingPotentialTraceCoeff (fun θ => F (z, θ)) m) y‖ ≤ C := by
    have hexp : (d + 8) + ((d + 8) + (d + 8)) = 3 * (d + 8) := by omega
    simpa only [hw, torusTiltLatticeCoeff, J, ite_true, G, outgoingPotentialTraceCoeff,
      C, ← mul_assoc, ← pow_add, hexp] using hc
  have hpos : 0 < 1 + quadHeight m.val := by unfold quadHeight; positivity
  have hcancel : (1 + quadHeight m.val)⁻¹ ^ 8 * (1 + quadHeight m.val) ^ (d + 8) =
      (1 + quadHeight m.val) ^ d := by
    rw [add_comm d 8, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, one_mul]
  calc
    _ = (1 + quadHeight m.val)⁻¹ ^ 8 * ((1 + quadHeight m.val) ^ (d + 8) *
        ‖iteratedFDeriv ℝ j (fun z => outgoingPotentialTraceCoeff (fun θ => F (z, θ)) m) y‖) := by
      rw [← mul_assoc, hcancel]
    _ ≤ M m := by
      rw [show M m = (1 + quadHeight m.val)⁻¹ ^ 8 * C by unfold M; ring]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)

/-- The canonical potential trace coefficients reconstruct a uniformly controlled
outgoing series for an arbitrary family of traces with common mixed bounds.
The same estimate applies to both trace adjustments and to scale-dependent data. -/
theorem exists_norm_iteratedFDeriv_outgoing_canonical_trace_scaled_le
    {ι : Type*} {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ∀ a, ContDiff ℝ ∞ (F a))
    (hper₁ : ∀ a y t, Function.Periodic (fun s => F a (y, s, t)) (2 * Real.pi))
    (hper₂ : ∀ a y s, Function.Periodic (fun t => F a (y, s, t)) (2 * Real.pi))
    {B : ℕ → ℕ → ℝ} (hB : ∀ j d, 0 ≤ B j d)
    (hb : ∀ a j d y, ∀ r ∈ ({0, d + 8} : Set ℕ), ∀ u ∈ ({0, d + 8} : Set ℕ),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ v : Fin j → ℝ × ℝ,
        ‖torusTiltAngularJet r u
          (fun α => iteratedFDeriv ℝ j (fun z => (F a (z, α) : ℂ)) y v) θ‖ ≤
          B j d * ∏ i, ‖v i‖) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      let f := fun p : OutgoingJetPoint => outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2
        (outgoingPotentialTraceCoeff (fun θ => F a (p.2.1, θ)))
      ContDiffOn ℝ ∞ f (outgoingJetDomain ε κ) ∧
        ∀ x ∈ outgoingJetDomain ε κ, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  let c := fun a y => outgoingPotentialTraceCoeff (fun θ => F a (y, θ))
  let M := fun j d (m : OutgoingLabel) =>
    ((2 : ℝ) ^ (3 * (d + 8)) * B j d) * (1 + quadHeight m.val)⁻¹ ^ 8
  have hc (a : ι) (m : OutgoingLabel) : ContDiff ℝ ∞ (fun y => c a y m) :=
    contDiff_torusTiltCoeff (Complex.ofRealCLM.contDiff.comp (hF a)) m.val
  have hM (j d : ℕ) : Summable (M j d) := by
    let J : OutgoingLabel → WaveLattice := fun m => (m.val, 0)
    have hJ : Function.Injective J := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    have hs := (summable_inv_lattice_weight_pow_eight.comp_injective hJ).mul_left
      ((2 : ℝ) ^ (3 * (d + 8)) * B j d)
    simpa only [M, Function.comp_def, J, latticeWeight, quad_height_zero, add_zero] using hs
  have hM₀ (j d : ℕ) (m : OutgoingLabel) : 0 ≤ M j d m := by
    exact mul_nonneg (mul_nonneg (by positivity) (hB j d))
      (pow_nonneg (inv_nonneg.mpr (by unfold quadHeight; positivity)) _)
  exact exists_norm_iteratedFDeriv_outgoing_trace_series_scaled_le hP Λ hc hM hM₀
    (fun a j d m y => (outgoing_potential_trace_coeff_jet_majorant (hF a)
      (hper₁ a) (hper₂ a) j d (hB j d) (hb a j d)).2 m y)

private theorem contDiff_outgoing_period_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..(2 * Real.pi), F (p, t)) := by
  rw [← contDiffOn_univ]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact ContDiffOn.parametric_integral (μ := MeasureTheory.volume) isOpen_univ
    isCompact_Icc Ioc_subset_Icc_self hF.contDiffOn measure_Ioc_lt_top.ne

private theorem contDiff_outgoing_angularMean {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => angularMean (fun θ => f (p, θ))) := by
  have hi : ContDiff ℝ ∞ (fun p : E × ℝ =>
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (p.1, p.2, t)) :=
    contDiff_outgoing_period_integral (F := fun z : (E × ℝ) × ℝ => f (z.1.1, z.1.2, z.2))
      (hf.comp (by fun_prop))
  exact (contDiff_outgoing_period_integral hi).div_const _

/-- Angular averaging of the inward potential at one inherits the slow trace
bounds without any loss. The lifted mean has the same mixed-jet bound in scaled
radius and angles. -/
theorem norm_iteratedFDeriv_outgoing_inward_mean_le
    {G : OutgoingJetPoint → ℝ} (hG : ContDiff ℝ ∞ G)
    (j : ℕ) (x : OutgoingJetPoint) {B : ℝ}
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ j (fun y => G (1, y, θ)) x.2.1‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun p : OutgoingJetPoint =>
      angularMean (fun θ => G (1, p.2.1, θ))) x‖ ≤ B := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => G (1, p.2, p.1)
  have hf : ContDiff ℝ ∞ f := hG.comp (by fun_prop)
  let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
        (ContinuousLinearMap.norm_fst_le ..))
  let g := fun y => angularMean (fun θ => f (θ, y))
  have hg : ContDiff ℝ ∞ g := by
    exact contDiff_outgoing_angularMean
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f (p.2, p.1)) (hf.comp (by fun_prop))
  have h := norm_iteratedFDeriv_comp_clm_le L isOpen_univ hg.contDiffOn (mem_univ (L x)) j
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    (norm_iteratedFDeriv_angularMean_slices_le hf j x.2.1
      (fun a b ha hb' => hb (a, b) ⟨ha, hb'⟩)))

/-- Pulling a bounded family of scaled jets back by a smooth moving graph costs
only the jets of the graph in scaled radial coordinates. -/
theorem exists_norm_iteratedFDeriv_outgoing_graph_pullback_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : OutgoingJetPoint → G} {Z : E → OutgoingJetPoint} {V : Set E} {ε κ : ℝ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F (outgoingJetDomain ε κ))
    (hZ : ContDiffOn ℝ ∞ Z V) (hmap : MapsTo Z V (outgoingJetDomain ε κ))
    {A C : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n) (hC : ∀ n, 0 ≤ C n)
    (hFjet : ∀ n x, x ∈ outgoingJetDomain ε κ → ‖iteratedFDeriv ℝ n F x‖ ≤ A n)
    (hZjet : ∀ n x, x ∈ V → 0 < n → ‖iteratedFDeriv ℝ n Z x‖ ≤ C n)
    (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ x ∈ V, ‖iteratedFDeriv ℝ n (F ∘ Z) x‖ ≤ D := by
  let U := outgoingJetDomain ε κ
  have hU := isOpen_outgoingJetDomain ε κ
  obtain ⟨D, hD, hb⟩ := exists_bound_iteratedFDerivWithin_comp_of_weight
    (n := n) (hF.of_le (by simp)) (hZ.of_le (by simp)) hU.uniqueDiffOn hV.uniqueDiffOn hmap
    (w := fun _ => 1) (v := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun i _ => hA i) (fun i _ _ => hC i)
    (fun i _ x hx => by simpa only [iteratedFDerivWithin_of_isOpen _ hU hx, mul_one] using hFjet i x hx)
    (fun i hi _ x hx => by simpa only [iteratedFDerivWithin_of_isOpen _ hV hx, mul_one] using hZjet i x hx hi)
  exact ⟨D, hD, fun x hx => by
    simpa only [iteratedFDerivWithin_of_isOpen _ hV hx, one_pow, mul_one] using hb x hx⟩

/-- Complete first-order coefficient of the flat residual of the incident
family plus the particular pair correction, evaluated at the outgoing angles. -/
@[expose] noncomputable def outgoingOrderOneCoefficient (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  let n := angularTemporal N
  let k := angularWaveVector N Λ
  let A := incidentAmplitude N Λ lam
  let a := fun i => outgoingAngularPhase N Λ ε i κ θ
  let μ := fun i => outgoingRoot (n i) (planarNormSq (k i)) κ
  let q := fun i z => outgoingIncidentWave (n i) (k i) A (κ, y, z)
  (∑ i : AngularIndex N, outgoingIncidentOrderOneLinear κ (n i) (k i) A y (a i)) +
    (∑ i : AngularIndex N, q i (a i)) * (∑ i : AngularIndex N, -(μ i * deriv (q i) (a i))) +
    (∑ p ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
      (-outgoingCrossSymbol κ (n p.1) (n p.2) (k p.1) (k p.2) (μ p.1) (μ p.2)) *
        deriv (fun x => deriv (fun z =>
          outgoingPairCorrection κ (n p.1) (n p.2) (k p.1) (k p.2) A A y x z) (a p.2))
          (a p.1)) / 2

/-- Every jet of the evaluated order-one coefficient vanishes on the open
outgoing side, including after any continuous subcritical graph substitution. -/
theorem iteratedFDeriv_outgoing_order_one_coefficient_eq_zero
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → ℝ} (y θ : E → ℝ × ℝ) (ε : ℝ) {x : E}
    (hB : ContinuousAt B x) (hx : B x < 1) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => outgoingOrderOneCoefficient N Λ lam ε (B z) (y z) (θ z)) x = 0 := by
  have h : (fun z => outgoingOrderOneCoefficient N Λ lam ε (B z) (y z) (θ z)) =ᶠ[nhds x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hB (Iio_mem_nhds hx)] with z hz
    exact outgoing_angular_order_one_cancelled hN hΛ hlam hrange (le_of_lt hz) ε (y z) (θ z)
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n <;> simp


private theorem norm_iteratedFDeriv_outgoing_direction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (v x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => fderiv ℝ f p v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const
    (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)

/-- The slow Laplacian of the inward mean contributes at order two to the
flat residual, with two spare slow derivatives of the inward trace. -/
theorem norm_iteratedFDeriv_outgoing_inward_mean_laplacian_le
    {G : OutgoingJetPoint → ℝ} (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (x : OutgoingJetPoint) {ε C : ℝ}
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ (n + 2) (fun y => G (1, y, θ)) x.2.1‖ ≤ C * ε ^ 2) :
    let g := fun p : OutgoingJetPoint => angularMean (fun θ => G (1, p.2.1, θ))
    let e₁ : OutgoingJetPoint := (0, (1, 0), 0)
    let e₂ : OutgoingJetPoint := (0, (0, 1), 0)
    ‖iteratedFDeriv ℝ n (fun p =>
      (fderiv ℝ (fun z => fderiv ℝ g z e₁) p e₁ +
        fderiv ℝ (fun z => fderiv ℝ g z e₂) p e₂) / 2) x‖ ≤ C * ε ^ 2 := by
  intro g e₁ e₂
  have hg : ContDiff ℝ ∞ g := by
    exact contDiff_outgoing_angularMean
      (f := fun p : OutgoingJetPoint × (ℝ × ℝ) => G (1, p.1.2.1, p.2))
      (hG.comp (by fun_prop))
  have hD {f : OutgoingJetPoint → ℝ} (hf : ContDiff ℝ ∞ f) (e : OutgoingJetPoint) :
      ContDiff ℝ ∞ (fun p => fderiv ℝ f p e) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hmean : ‖iteratedFDeriv ℝ (n + 2) g x‖ ≤ C * ε ^ 2 :=
    norm_iteratedFDeriv_outgoing_inward_mean_le hG (n + 2) x hb
  have hsecond (e : OutgoingJetPoint) (he : ‖e‖ = 1) :
      ‖iteratedFDeriv ℝ n (fun p => fderiv ℝ (fun z => fderiv ℝ g z e) p e) x‖ ≤ C * ε ^ 2 := by
    have h₁ := norm_iteratedFDeriv_outgoing_direction_le (hD hg e) e x n
    have h₂ := norm_iteratedFDeriv_outgoing_direction_le hg e x (n + 1)
    rw [he, one_mul] at h₁ h₂
    exact h₁.trans (h₂.trans hmean)
  have he₁ : ‖e₁‖ = 1 := by norm_num [e₁, Prod.norm_def]
  have he₂ : ‖e₂‖ = 1 := by norm_num [e₂, Prod.norm_def]
  let A := fun p => fderiv ℝ (fun z => fderiv ℝ g z e₁) p e₁
  let B := fun p => fderiv ℝ (fun z => fderiv ℝ g z e₂) p e₂
  have hA := hD (hD hg e₁) e₁
  have hB := hD (hD hg e₂) e₂
  have hEq : (fun p => (A p + B p) / 2) = (2 : ℝ)⁻¹ • (fun p => A p + B p) := by
    funext p
    change _ = (2 : ℝ)⁻¹ * (A p + B p)
    ring
  change ‖iteratedFDeriv ℝ n (fun p => (A p + B p) / 2) x‖ ≤ _
  rw [hEq, iteratedFDeriv_const_smul_apply ((hA.add hB).of_le (by simp)).contDiffAt,
    norm_smul, fun_iteratedFDeriv_add_apply (hA.of_le (by simp)).contDiffAt
      (hB.of_le (by simp)).contDiffAt]
  rw [show ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ from abs_of_pos (by positivity)]
  calc
    _ ≤ (2 : ℝ)⁻¹ * (‖iteratedFDeriv ℝ n A x‖ + ‖iteratedFDeriv ℝ n B x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (C * ε ^ 2 + C * ε ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsecond e₁ he₁) (hsecond e₂ he₂)) (by positivity)
    _ = _ := by ring


private abbrev OutgoingRemainderPoint := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private noncomputable def outgoingRemainderVelocity : OutgoingRemainderPoint → ℝ :=
  fun p => 1 + p.1 * p.2.2.1 + p.1 ^ 2 * p.2.2.2.1

private noncomputable def outgoingResidualRemainder (p : OutgoingRemainderPoint) : ℝ :=
  let (ε, ℓ, q, u, z, v, a₂) := p
  2 * ℓ + a₂ + q * v + (u - q * (q + ε * u)) * (z + ε * v) / outgoingRemainderVelocity p

/-- Uniform differentiated quadratic estimate for the normalized flat equation.
The constant depends only on the finite jet budget and the derivative order.
The two exact cancellation identities eliminate all dependence on the jets of
their individual summands. -/
theorem exists_uniform_norm_iteratedFDeriv_outgoing_flat_residual_le_of_cancelled
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (A D : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {U : Set E}, IsOpen U → ∀ {ε : ℝ}, ε ≠ 0 →
      ∀ {κ ℓ q u z v d₀ d₁ a₀ a₁ a₂ : E → ℝ} {x : E}, x ∈ U →
      let F : E → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
        fun p => (ε, ℓ p, q p, u p, z p, v p, a₂ p)
      ContDiffOn ℝ ∞ F U → ‖F x‖ ≤ A →
      (∀ i, 0 < i → i ≤ n → ‖iteratedFDeriv ℝ i F x‖ ≤ D ^ i) →
      1 / 2 ≤ 1 + ε * q x + ε ^ 2 * u x →
      (∀ p ∈ U, d₀ p + (κ p - 1) * z p + a₀ p = 0) →
      (∀ p ∈ U, d₁ p + (κ p - 1) * v p + q p * z p + a₁ p = 0) →
      ‖iteratedFDeriv ℝ n (fun p =>
        flatGraphResidual ε (κ p) (1 + ε * q p + ε ^ 2 * u p) (z p + ε * v p)
          (ε ^ 2 * ℓ p) (ε * (d₀ p + ε * d₁ p))
          (2 * ε ^ 2 * (a₀ p + ε * a₁ p + ε ^ 2 * a₂ p))) x‖ ≤ C * ε ^ 2 := by
  let T : Set OutgoingRemainderPoint := {p | 0 < outgoingRemainderVelocity p}
  let K := Metric.closedBall (0 : OutgoingRemainderPoint) A ∩
    {p | 1 / 2 ≤ outgoingRemainderVelocity p}
  have hR : ContDiff ℝ ∞ outgoingRemainderVelocity := by unfold outgoingRemainderVelocity; fun_prop
  have hT : IsOpen T := isOpen_lt continuous_const hR.continuous
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hR.continuous)
  have hKT : K ⊆ T := fun p hp =>
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp.2
  have hW : ContDiffOn ℝ ∞ outgoingResidualRemainder T := by
    intro p hp
    have hpos : 0 < outgoingRemainderVelocity p := hp
    have hInv : ContDiffAt ℝ ∞ (fun a => (outgoingRemainderVelocity a)⁻¹) p :=
      hR.contDiffAt.inv hpos.ne'
    unfold outgoingResidualRemainder
    simp only [div_eq_mul_inv]
    apply ContDiffAt.contDiffWithinAt
    fun_prop
  have hbound (i : ℕ) : ∃ M ≥ (0 : ℝ), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ i outgoingResidualRemainder p‖ ≤ M := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ i outgoingResidualRemainder) K := by
      intro p hp
      exact (((hW.contDiffAt (hT.mem_nhds (hKT hp))).differentiableAt_iteratedFDeriv
        (by simp)).continuousAt).continuousWithinAt
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun p hp => (hM p hp).trans (le_max_left _ _)⟩
  choose M hM hb using hbound
  let J := ∑ i ∈ Finset.range (n + 1), M i
  let D' := max 1 |D|
  refine ⟨(n.factorial : ℝ) * J * D' ^ n,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hM i))
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _), ?_⟩
  intro U hU ε hε κ ℓ q u z v d₀ d₁ a₀ a₁ a₂ x hx F hF hsize hjet hvel h₀ h₁
  have hxK : F x ∈ K := ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hsize, hvel⟩
  let V := U ∩ F ⁻¹' T
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU hT
  have hxV : x ∈ V := ⟨hx, hKT hxK⟩
  have hmap : MapsTo F V T := fun _ hp => hp.2
  have hFV := hF.mono (inter_subset_left : V ⊆ U)
  have hcomp := norm_iteratedFDerivWithin_comp_le hW hFV (n := n) (by simp)
    hT.uniqueDiffOn hV.uniqueDiffOn hmap hxV (C := J) (D := D')
  rw [iteratedFDerivWithin_of_isOpen n hV hxV] at hcomp
  have hcomp' := hcomp
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hT (hKT hxK)]
      exact (hb i _ hxK).trans
        (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range_succ_iff.mpr hi)))
    (fun i hi hn => by
      rw [iteratedFDerivWithin_of_isOpen i hV hxV]
      refine (hjet i hi hn).trans ((le_abs_self _).trans ?_)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg D) (le_max_right _ _) i)
  let W := outgoingResidualRemainder ∘ F
  have hEq : (fun p =>
      flatGraphResidual ε (κ p) (1 + ε * q p + ε ^ 2 * u p) (z p + ε * v p)
        (ε ^ 2 * ℓ p) (ε * (d₀ p + ε * d₁ p)) (2 * ε ^ 2 * (a₀ p + ε * a₁ p + ε ^ 2 * a₂ p))) =ᶠ[nhds x]
      (ε ^ 2) • W := by
    filter_upwards [hV.mem_nhds hxV] with p hp
    have hr : 0 < 1 + ε * q p + ε ^ 2 * u p := hp.2
    rw [outgoing_flat_residual_expansion hε _ _ _ _ _ _ _ _ _ _ _ hr.ne',
      h₀ p hp.1, h₁ p hp.1, mul_zero, add_zero, zero_add]
    rfl
  have hsmooth := (hW.comp hFV hmap).contDiffAt (hV.mem_nhds hxV)
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (hsmooth.of_le (by simp)), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ε), mul_comm]
  exact mul_le_mul_of_nonneg_right hcomp' (sq_nonneg ε)


/-- The evaluated leading residual coefficient is the sum of the null symbol
applied to each incident primitive. -/
@[expose] noncomputable def outgoingPrincipalCoefficient (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N,
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let μ := outgoingAngularRoot N Λ i κ
    2 * (((κ - 1) * μ ^ 2 - n * μ + planarNormSq k / 4) *
      deriv (deriv (fun a => outgoingAngularPrimitive N Λ lam i (κ, y, a)))
        (outgoingAngularPhase N Λ ε i κ θ))

/-- The principal coefficient and all its mixed jets vanish on a continuous
pullback to the strict outgoing branch. -/
theorem iteratedFDeriv_outgoing_principal_coefficient_eq_zero
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → ℝ} (y θ : E → ℝ × ℝ) (ε : ℝ) {x : E}
    (hB : ContinuousAt B x) (hx : B x < 1) (r : ℕ) :
    iteratedFDeriv ℝ r (fun z => outgoingPrincipalCoefficient N Λ lam ε (B z) (y z) (θ z)) x = 0 := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have h : (fun z => outgoingPrincipalCoefficient N Λ lam ε (B z) (y z) (θ z)) =ᶠ[nhds x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hB (Iio_mem_nhds hx)] with z hz
    unfold outgoingPrincipalCoefficient
    apply Finset.sum_eq_zero
    intro i _
    have hn := zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
    have hp := mem_outgoingPrimitiveRegion_of_angular (y := y z)
      (θ := outgoingAngularPhase N Λ ε i (B z) (θ z)) hN (Nat.cast_pos.mpr hΛ) hrange i (le_of_lt hz)
    have hnull := outgoingIncidentPrimitive_principal_eq_zero hn hp
    change 2 * _ = 0
    rw [show (((B z - 1) * outgoingAngularRoot N Λ i (B z) ^ 2 -
      angularTemporal N i * outgoingAngularRoot N Λ i (B z) +
        planarNormSq (angularWaveVector N Λ i) / 4) *
      deriv (deriv (fun a => outgoingAngularPrimitive N Λ lam i (B z, y z, a)))
        (outgoingAngularPhase N Λ ε i (B z) (θ z))) = 0 from hnull, mul_zero]
  rw [(h.iteratedFDeriv ℝ r).eq_of_nhds]
  cases r <;> simp


/-- Taking the real part and applying the explicit scale in the outgoing
potential preserves the mixed-jet bound of the normalized complex series. -/
theorem norm_iteratedFDeriv_outgoing_scaled_real_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (ε : ℝ) (j n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => (((ε : ℂ) ^ j) * f p).re) x‖ ≤
      |ε| ^ j * ‖iteratedFDeriv ℝ n f x‖ := by
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by simpa only [L, Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using
      Complex.abs_re_le_norm z)
  have hL := (L.norm_iteratedFDeriv_comp_left hf (n := n) (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hLn)
  have he : (fun p => (((ε : ℂ) ^ j) * f p).re) =
      (ε ^ j) • (L ∘ f) := by
    funext p
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rfl
  have hs : ContDiffAt ℝ ∞ (L ∘ f) x := L.contDiff.contDiffAt.comp x hf
  rw [he, iteratedFDeriv_const_smul_apply (hs.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg (abs_nonneg _) _)


/-- The two real free-trace terms of the outgoing approximate potential retain
their respective cubic and quartic scales in every mixed jet. -/
theorem norm_iteratedFDeriv_outgoing_two_trace_terms_le
    {P Λ : ℕ} {ε κ C₁ C₂ : ℝ} {x : OutgoingJetPoint}
    {c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ} (n : ℕ) :
    let F₁ := fun p : OutgoingJetPoint =>
      outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c₁ p.2.1)
    let F₂ := fun p : OutgoingJetPoint =>
      outgoingTraceSeries P Λ ε (κ + ε * p.1) p.2.2 (c₂ p.2.1)
    ContDiffAt ℝ ∞ F₁ x → ContDiffAt ℝ ∞ F₂ x →
    ‖iteratedFDeriv ℝ n F₁ x‖ ≤ C₁ → ‖iteratedFDeriv ℝ n F₂ x‖ ≤ C₂ →
    ‖iteratedFDeriv ℝ n (fun p => (((ε : ℂ) ^ 3) * F₁ p).re +
        (((ε : ℂ) ^ 4) * F₂ p).re) x‖ ≤ |ε| ^ 3 * C₁ + |ε| ^ 4 * C₂ := by
  intro F₁ F₂ hF₁ hF₂ h₁ h₂
  have hs (j : ℕ) {F : OutgoingJetPoint → ℂ} (hF : ContDiffAt ℝ ∞ F x) :
      ContDiffAt ℝ ∞ (fun p => (((ε : ℂ) ^ j) * F p).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hF)
  rw [fun_iteratedFDeriv_add_apply ((hs 3 hF₁).of_le (by simp)) ((hs 4 hF₂).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_iteratedFDeriv_outgoing_scaled_real_le hF₁ ε 3 n).trans
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (abs_nonneg _) _)))
    ((norm_iteratedFDeriv_outgoing_scaled_real_le hF₂ ε 4 n).trans
      (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (abs_nonneg _) _))))


private theorem contDiffOn_deriv_outgoing_trace_root {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (m : OutgoingLabel) :
    ContDiffOn ℝ ∞ (deriv (outgoingTraceRoot P Λ m)) (Iio 1) := by
  have h : ContDiffOn ℝ ∞ (outgoingTraceRoot P Λ m) (Iio 1) :=
    fun _ hx => (contDiffAt_outgoing_root_lattice hP Λ m.property (le_of_lt hx)).contDiffWithinAt
  exact h.deriv_of_isOpen isOpen_Iio (by simp)

private theorem norm_iteratedFDeriv_outgoing_trace_root_deriv_scaled_le
    {P : ℕ} (hP : 0 < P) (Λ n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (m : OutgoingLabel) (ε κ : ℝ) (x : OutgoingJetPoint),
      |ε| ≤ 1 → x ∈ outgoingJetDomain ε κ →
      ‖iteratedFDeriv ℝ n (fun p : OutgoingJetPoint =>
        deriv (outgoingTraceRoot P Λ m) (κ + ε * p.1)) x‖ ≤
        C * (1 + quadHeight m.val) ^ (4 * (n + 1) + 3) := by
  obtain ⟨C, hC, hr⟩ := abs_iteratedDeriv_outgoing_trace_root_le P Λ (n + 1)
  refine ⟨C, hC, fun m ε κ x hε hx => ?_⟩
  let U : Set ℝ := {r | r + κ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_id.add continuous_const) continuous_const
  let L := ε • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  have hL : ‖L‖ ≤ 1 := by
    rw [show L = ε • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)) from rfl,
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg ε) (ContinuousLinearMap.norm_fst_le ..)).trans hε
  have hxU : L x ∈ U := by
    change ε * x.1 + κ < 1
    rw [add_comm]
    exact hx
  let f := outgoingTraceRoot P Λ m
  have hf : ContDiffOn ℝ ∞ (fun r => deriv f (r + κ)) U := by
    exact (contDiffOn_deriv_outgoing_trace_root hP Λ m).comp (by fun_prop) (fun _ hr => hr)
  have hcomp := norm_iteratedFDeriv_comp_clm_le L hU hf hxU n
  have he : (fun p : OutgoingJetPoint => deriv f (κ + ε * p.1)) =
      (fun r : ℝ => deriv f (r + κ)) ∘ L := by
    funext p
    change deriv f (κ + ε * p.1) = deriv f (ε * p.1 + κ)
    rw [add_comm κ]
  rw [he]
  refine hcomp.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL)).trans ?_)
  rw [iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    ← iteratedDeriv_succ']
  have he' : L x + κ = κ + ε * x.1 := by change ε * x.1 + κ = _; ring
  rw [he']
  exact hr m _ (le_of_lt hx)

/-- The exact fast linear defect of a cubic free trace mode with its slow
coefficient held fixed. In the physical flat equation the two radial
derivatives cost two powers of the small scale. -/
theorem outgoing_cubic_trace_mode_fast_defect
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) (m : OutgoingLabel)
    {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≤ 1) (θ : ℝ × ℝ) (c : ℂ) :
    let n := quadValue m.val / P
    let k := ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
    let W := fun t => outgoingTraceMode P Λ m ε t θ
    let V := fun t => (ε : ℂ) ^ 3 * (W t * c)
    2 * ((κ - 1 : ℝ) : ℂ) * deriv (deriv V) κ +
      2 * Complex.I * (n : ℂ) / (ε : ℂ) * deriv V κ -
      (planarNormSq k : ℂ) / (2 * (ε : ℂ) ^ 2) * V κ =
      (ε : ℂ) ^ 2 *
        (-(2 * Complex.I * ((κ - 1 : ℝ) : ℂ) * ((deriv (outgoingTraceRoot P Λ m) κ : ℝ) : ℂ))
          * (W κ * c)) := by
  intro n k W V
  have hW : ∀ t, deriv W t =
      W t * ((↑(-(outgoingTraceRoot P Λ m t / ε)) : ℂ) * Complex.I) :=
    fun t => (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).deriv
  have hV : deriv V = fun t => (ε : ℂ) ^ 3 * (deriv W t * c) := by
    funext t
    exact (((hasDerivAt_outgoing_trace_mode P Λ m ε t θ).mul_const c).const_mul
      ((ε : ℂ) ^ 3)).deriv.trans (by rw [hW t])
  have hroot := (contDiffAt_outgoing_root_lattice hP Λ m.property hκ (j := 1)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (deriv W) κ := by
    rw [funext hW]
    exact (hasDerivAt_outgoing_trace_mode P Λ m ε κ θ).differentiableAt.mul
      ((((hroot.hasDerivAt.div_const ε).neg.ofReal_comp).mul_const Complex.I).differentiableAt)
  have hV₂ : deriv (deriv V) κ = (ε : ℂ) ^ 3 * (deriv (deriv W) κ * c) := by
    rw [hV]
    exact ((hd.hasDerivAt.mul_const c).const_mul ((ε : ℂ) ^ 3)).deriv
  have h := outgoing_trace_mode_linear_residual hP Λ m hε hκ θ
  change 2 * ((κ - 1 : ℝ) : ℂ) * (ε : ℂ) ^ 2 * deriv (deriv W) κ +
    2 * Complex.I * (n : ℂ) * (ε : ℂ) * deriv W κ -
    (planarNormSq k : ℂ) * W κ / 2 = _ at h
  rw [hV₂, hV]
  change _ - (planarNormSq k : ℂ) / (2 * (ε : ℂ) ^ 2) * ((ε : ℂ) ^ 3 * (W κ * c)) = _
  calc
    _ = (ε : ℂ) * c *
        (2 * ((κ - 1 : ℝ) : ℂ) * (ε : ℂ) ^ 2 * deriv (deriv W) κ +
          2 * Complex.I * (n : ℂ) * (ε : ℂ) * deriv W κ -
          (planarNormSq k : ℂ) * W κ / 2) := by
      field_simp [Complex.ofReal_ne_zero.mpr hε]
    _ = _ := by rw [h]; ring

/-- The actual outgoing Fourier sum weighted by the differentiated radial root
has bounded mixed jets. This is the series in the fast linear defect after
removing its common factors `-2i ε² (κ - 1)` for the cubic correction. -/
theorem exists_norm_iteratedFDeriv_outgoing_trace_root_deriv_series_scaled_le
    {ι : Type*} {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {c : ι → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (a : ι) (ε κ : ℝ), ε ≠ 0 → |ε| ≤ 1 →
      let F := fun p : OutgoingJetPoint =>
        ∑' m, ((deriv (outgoingTraceRoot P Λ m) (κ + ε * p.1) : ℝ) : ℂ) *
          outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2 * c a p.2.1 m
      ContDiffOn ℝ ∞ F (outgoingJetDomain ε κ) ∧
        ∀ x ∈ outgoingJetDomain ε κ, ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  let R := fun ε κ (m : OutgoingLabel) (p : OutgoingJetPoint) =>
    deriv (outgoingTraceRoot P Λ m) (κ + ε * p.1)
  let W := fun ε κ m (p : OutgoingJetPoint) =>
    outgoingTraceMode P Λ m ε (κ + ε * p.1) p.2.2
  have hR ε κ m : ContDiffOn ℝ ∞ (R ε κ m) (outgoingJetDomain ε κ) := by
    exact (contDiffOn_deriv_outgoing_trace_root hP Λ m).comp (by fun_prop) (fun _ hp => hp)
  have hW ε κ m (hε : ε ≠ 0) :
      ContDiffOn ℝ ∞ (W ε κ m) (outgoingJetDomain ε κ) :=
    contDiffOn_outgoing_trace_mode_scaled hP Λ ε κ m hε
  have hC : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simp only [Complex.ofRealCLM_apply, Complex.norm_real, one_mul, Real.norm_eq_abs, le_refl])
  let T := fun ε κ m p => (R ε κ m p : ℂ) * W ε κ m p
  have hT ε κ m hε : ContDiffOn ℝ ∞ (T ε κ m) (outgoingJetDomain ε κ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hR ε κ m)).mul (hW ε κ m hε)
  choose A hA hr using norm_iteratedFDeriv_outgoing_trace_root_deriv_scaled_le hP Λ
  choose B hB hw using exists_norm_iteratedFDeriv_outgoing_trace_mode_scaled_le hP Λ
  let D := fun n => (4 * (n + 1) + 3) + (4 * n + 3) * n
  let C := fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  have hC₀ n : 0 ≤ C n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (n - i))
  refine exists_norm_iteratedFDeriv_outgoing_weighted_mode_sum_le hT hC₀
    (d := D) (fun n m ε κ x hε hε₁ hx => ?_) hc hM hM₀ hb
  have hU := isOpen_outgoingJetDomain ε κ
  have hRc := Complex.ofRealCLM.contDiff.comp_contDiffOn (hR ε κ m)
  have hp := norm_iteratedFDerivWithin_mul_le hRc (hW ε κ m hε)
    hU.uniqueDiffOn hx (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hp
  refine hp.trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  let w := 1 + quadHeight m.val
  have hw₁ : 1 ≤ w := le_add_of_nonneg_right (by unfold quadHeight; positivity)
  have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have ha : ‖iteratedFDeriv ℝ i (fun p => (R ε κ m p : ℂ)) x‖ ≤
      A i * w ^ (4 * (i + 1) + 3) := by
    have hJ := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      ((hR ε κ m).contDiffAt (hU.mem_nhds hx)) (n := i) (by simp)
    exact (hJ.trans (mul_le_of_le_one_left (norm_nonneg _) hC)).trans (hr i m ε κ x hε₁ hx)
  have he : (4 * (i + 1) + 3) + (4 * (n - i) + 3) * (n - i) ≤ D n := by
    unfold D
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (Nat.sub_le ..))
  calc
    _ ≤ (n.choose i : ℝ) * (A i * w ^ (4 * (i + 1) + 3)) *
        (B (n - i) * w ^ ((4 * (n - i) + 3) * (n - i))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) (hw _ m ε κ x hε hε₁ hx)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hA _) (pow_nonneg (zero_le_one.trans hw₁) _)))
    _ = ((n.choose i : ℝ) * A i * B (n - i)) *
        w ^ ((4 * (i + 1) + 3) + (4 * (n - i) + 3) * (n - i)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw₁ he)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (n - i)))


/-- Summing the exact fast linear defects of the cubic adjustment exposes its
common quadratic factor and the evaluated root-derivative series. -/
theorem outgoing_cubic_trace_fast_defect_tsum
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) {ε κ : ℝ} (hε : ε ≠ 0) (hκ : κ ≤ 1)
    (θ : ℝ × ℝ) (c : OutgoingLabel → ℂ) :
    (∑' m : OutgoingLabel,
      let n := quadValue m.val / P
      let k := ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
      let V := fun t => (ε : ℂ) ^ 3 * (outgoingTraceMode P Λ m ε t θ * c m)
      2 * ((κ - 1 : ℝ) : ℂ) * deriv (deriv V) κ +
        2 * Complex.I * (n : ℂ) / (ε : ℂ) * deriv V κ -
        (planarNormSq k : ℂ) / (2 * (ε : ℂ) ^ 2) * V κ) =
      (ε : ℂ) ^ 2 * (-(2 * Complex.I * ((κ - 1 : ℝ) : ℂ))) *
        ∑' m : OutgoingLabel, ((deriv (outgoingTraceRoot P Λ m) κ : ℝ) : ℂ) *
          outgoingTraceMode P Λ m ε κ θ * c m := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [outgoing_cubic_trace_mode_fast_defect hP Λ m hε hκ θ (c m)]
  ring

end NLW
